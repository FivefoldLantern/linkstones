import Choices

/-! The general path criterion, also for graphs other than grids.
The path is indexed from d₁ at index zero. Reachability permits
pauses, so reach n means graph distance at most n. -/
namespace LinkStones.Support.Game
set_option maxHeartbeats 1000000
variable {V : Type} (g : Game V) {w b s a : Region V}

def reach (g : Game V) (x : V) : Nat → V → Prop
  | 0,y => x = y
  | n+1,y => g.reach x n y ∨ ∃ z, g.reach x n z ∧ g.edge z y

theorem self (x : V) (n : Nat) : g.reach x n x := by
  induction n with
  | zero => exact rfl
  | succ n ih => exact Or.inl ih

def Far (w : Region V) (d : Nat → V) (n : Nat) :=
  ∀ i, i ≤ n → ∀ x, g.reach (d i) i x → w x
def Apart (d : Nat → V) (n : Nat) :=
  ∀ i, i ≤ n → ∀ j, j < i → ¬ g.reach (d i) (i-j) (d j)
def Guide (w : Region V) (d : Nat → V) (n : Nat) :=
  ∀ i, i ≤ n → ∀ x, w x → g.edge (d i) x →
    (∀ j, j < i → x ≠ d j ∧ ¬g.edge (d j) x) → i < n ∧ g.edge (d (i+1)) x

def single (x : V) : Region V := fun z => z = x
def shift (d : Nat → V) (i : Nat) := d (i+1)

theorem ahead {n d} (c : Clear w b) (m : Move b s) (r : g.Far w d (n+1))
    (e : g.Apart d (n+1)) :
    g.Far (g.W (g.W w s) (single (d 0))) (shift d) n := by
  intro i hi x l
  have f := r (i+1) (by omega)
  refine ⟨⟨f x (.inl l),?_⟩,?_⟩
  · rintro ⟨y,t,xy⟩
    exact c _ (m.2 _ t) (f y (.inr ⟨x,l,g.symm xy⟩))
  · rintro ⟨y,t,xy⟩
    have k := e (i+1) (by omega) 0 (by omega)
    rw [Nat.sub_zero] at k
    exact k (.inr ⟨x,l,(show y = d 0 from t) ▸ g.symm xy⟩)

theorem forward {n d} (guide : g.Guide w d (n+1)) (hit : g.near s (d 0)) :
    g.Guide (g.W (g.W w s) (single (d 0))) (shift d) n := by
  intro i hi x hx e prev
  have o := guide (i+1) (by omega) x hx.1.1 e
  have p : ∀ j, j < i+1 → x ≠ d j ∧ ¬g.edge (d j) x := by
    intro j hj
    cases j with
    | zero =>
      exact ⟨fun r => hx.1.2 (r.symm ▸ hit),fun k => hx.2 ⟨_,rfl,k⟩⟩
    | succ j => exact prev j (by omega)
  exact ⟨Nat.lt_of_succ_lt_succ (o p).1,(o p).2⟩

theorem path {d : Nat → V} {n : Nat} (c : Clear w b) (r : g.Far w d n)
    (e : g.Apart d n) (guide : g.Guide w d n)
    (m : Move b s) (hit : g.near s (d 0)) : ¬g.P (g.W w s) (g.B w b s) := by
  induction n generalizing d w b s with
  | zero =>
    have zero : g.B w b s (d 0) := Or.inr ⟨r 0 (by decide) _ (g.self _ _),hit⟩
    apply g.idle (g.clear c s) zero
    intro y hy t
    exact Nat.lt_irrefl 0 (guide 0 (by decide) y hy.1 t (by intro j hj; omega)).1
  | succ n ih =>
    have ready : g.B w b s (d 0) := Or.inr ⟨r 0 (by omega) _ (g.self _ _),hit⟩
    have v : Move (g.B w b s) (single (d 0)) :=
      ⟨⟨d 0,rfl⟩,fun x h => (show x = d 0 from h).symm ▸ ready⟩
    apply g.combine (g.clear c s) v
    rintro t mt ⟨y,ty,wy,x,hx,xy⟩
    have k := guide 0 (by omega) y wy.1 ((show x = d 0 from hx) ▸ xy)
      (by intro j hj; omega)
    have gap : g.Apart (shift d) n := by
      intro i hi j hj
      simpa [shift] using e (i+1) (by omega) (j+1) (by omega)
    exact ih (g.clear (g.clear c s) _) (g.ahead c m r e) gap (g.forward guide hit) mt
      ⟨y,ty,g.symm k.2⟩

def white (a : Region V) : Region V := fun y => ¬a y ∧ ¬g.near a y
def black (a : Region V) : Region V := fun y => ¬a y ∧ g.near a y

theorem path_lemma {n : Nat} {d : Nat → V}
    (far : ∀ i, i ≤ n → ∀ x, a x → ¬ g.reach (d i) (i+1) x)
    (apart : g.Apart d n) (guide : g.Guide (g.white a) d n)
    (m : Move (g.black a) s) (hit : g.near s (d 0)) :
    ¬g.P (g.W (g.white a) s) (g.B (g.white a) (g.black a) s) := by
  refine g.path (fun x b w => w.2 b.2) ?_ apart guide m hit
  intro i hi y r
  refine ⟨fun ay => far _ hi _ ay (.inl r),?_⟩
  rintro ⟨x,ax,e⟩
  exact far _ hi _ ax (.inr ⟨y,r,g.symm e⟩)

#print axioms ahead
#print axioms forward
#print axioms path
#print axioms path_lemma
end LinkStones.Support.Game

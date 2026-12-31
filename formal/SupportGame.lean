import Std

/-! The reductions apply to arbitrary finite graphs. W and B are
predicates on a common vertex type. A list covering that type is used
only to justify the recursion. Edges between two black vertices never
enter an update. -/
namespace LinkStones.Support
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000
variable {V : Type}
abbrev Region (V : Type) := V → Prop
structure Game (V : Type) where
  vertices : List V
  covers : ∀ v, v ∈ vertices
  edge : V → V → Prop
  symm : ∀ {x y}, edge x y → edge y x

def Clear (w b : Region V) := ∀ x, b x → ¬w x
def Move (b s : Region V) := (∃ x, s x) ∧ ∀ x, s x → b x

namespace Game
variable (g : Game V)
variable {w b s : Region V}
def near (s : Region V) (x : V) := ∃ a, s a ∧ g.edge a x
def W (w s : Region V) (x : V) := w x ∧ ¬g.near s x
def B (w b s : Region V) (x : V) := (b x ∧ ¬s x) ∨ (w x ∧ g.near s x)

theorem clear (h : Clear w b) (s) : Clear (g.W w s) (g.B w b s) := by
  rintro x (⟨u,_⟩|⟨_,v⟩) ⟨a,d⟩
  · exact h _ u a
  · exact d v

open Classical in
noncomputable def count (p : Region V) (l : List V) :=
  (l.filter (fun x => decide (p x))).length

theorem weak {p q : Region V} (h : ∀ x, p x → q x) (l : List V) : count p l ≤ count q l := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons x l ih =>
    by_cases e : p x
    · simpa [count, e, h x e] using Nat.succ_le_succ ih
    by_cases f : q x
    · simpa [count,e,f] using Nat.le.step ih
    · simpa [count,e,f] using ih

theorem strict {p q : Region V} (h : ∀ x, p x → q x) {x : V} (hx : ¬p x) (hy : q x)
    {l : List V} (i : x ∈ l) : count p l < count q l := by
  induction l with
  | nil => contradiction
  | cons y l ih =>
    rcases List.mem_cons.mp i with rfl|m
    · simpa [count,hx,hy] using Nat.lt_succ_of_le (weak h l)
    specialize ih m
    by_cases e : p y
    · simpa [count,e,h y e] using Nat.succ_lt_succ ih
    by_cases f : q y
    · simpa [count,e,f] using Nat.lt_succ_of_lt ih
    · simpa [count,e,f] using ih

noncomputable def measure (w b : Region V) :=
  count (fun x => w x ∨ b x) g.vertices

theorem decreases (h : Clear w b) (m : Move b s) :
    g.measure (g.W w s) (g.B w b s) < g.measure w b := by
  obtain ⟨x,hx⟩ := m.1
  have hb := m.2 x hx
  unfold measure
  refine strict (p:=fun x => g.W w s x ∨ g.B w b s x) (q:=fun x => w x ∨ b x)
    ?_ ?_ (Or.inr hb) (g.covers x)
  · rintro y (⟨u,_⟩|⟨u,_⟩|⟨u,_⟩)
    · exact .inl u
    · exact .inr u
    · exact .inl u
  · rintro (⟨u,_⟩|⟨_,v⟩|⟨u,_⟩)
    · exact h _ hb u
    · exact v hx
    · exact h _ hb u

def P (g : Game V) (w b : Region V) : Prop :=
  ∀ (_ : Clear w b) (s : Region V) (_ : Move b s), ¬g.P (g.W w s) (g.B w b s)
termination_by g.measure w b
decreasing_by exact g.decreases (by assumption) (by assumption)

theorem minimax (h : Clear w b) :
    g.P w b ↔ ∀ s, Move b s → ¬g.P (g.W w s) (g.B w b s) := by
  rw [P]
  exact ⟨fun u => u h,fun u _ => u⟩

theorem winning (h : Clear w b) (e : ¬g.P w b) :
    ∃ s, Move b s ∧ g.P (g.W w s) (g.B w b s) := by
  apply Classical.byContradiction
  intro k
  exact e ((g.minimax h).mpr fun s hs hp => k ⟨s,hs,hp⟩)

theorem idle (h : Clear w b) {v} (a : b v)
    (z : ∀ x, w x → ¬g.edge v x) : ¬g.P w b := by
  intro hp
  let r := fun x => x = v
  have m : Move b r := ⟨⟨v,rfl⟩,fun x h => (show x = v from h).symm ▸ a⟩
  have d := (g.minimax h).mp hp r m
  have ne : ∀ x, w x → ¬g.near r x := by
    rintro x hx ⟨y,hy,e⟩
    exact z x hx ((show y = v from hy) ▸ e)
  have w0 : g.W w r = w := by funext x; exact propext ⟨And.left, fun i => ⟨i,ne x i⟩⟩
  have b0 : g.B w b r = fun x => b x ∧ ¬r x := by
    funext x
    exact propext ⟨fun i => i.resolve_right (fun ⟨u,t⟩ => ne x u t),Or.inl⟩
  rw [w0,b0] at d
  obtain ⟨s,ms,ps⟩ := g.winning (fun x hx => h x hx.1) d
  let u := fun x => r x ∨ s x
  have mu : Move b u :=
    ⟨⟨v,Or.inl rfl⟩,fun x i => i.elim (m.2 x) (fun q => (ms.2 x q).1)⟩
  have eq : ∀ x, w x → (g.near u x ↔ g.near s x) := by
    intro x hx
    constructor
    · rintro ⟨y,a|a,e⟩
      · exact (ne x hx ⟨y,a,e⟩).elim
      · exact ⟨y,a,e⟩
    · rintro ⟨y,a,e⟩
      exact ⟨y,Or.inr a,e⟩
  apply (g.minimax h).mp hp u mu
  have ew : g.W w u = g.W w s := by
    funext x
    exact propext (and_congr_right fun a => not_congr (eq x a))
  have eb : g.B w b u = g.B w (fun x => b x ∧ ¬r x) s := by
    funext x
    apply propext
    exact or_congr (by unfold u; simp [not_or,and_assoc]) (and_congr_right (eq x))
  rwa [ew,eb]

#print axioms minimax
#print axioms idle
end Game
end LinkStones.Support

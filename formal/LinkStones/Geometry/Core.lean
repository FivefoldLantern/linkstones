import Std

/-! The two coordinates are one-based. A state is the entire occupied set.
A move quantifies over all successor sets, with no bound on the number of
simultaneous additions except that each must already be playable. -/
namespace LinkStones.Geometry

abbrev Cell := Nat × Nat
abbrev State := Cell → Prop

def Inside (m n : Nat) (p : Cell) : Prop :=
  1 ≤ p.1 ∧ p.1 ≤ m ∧ 1 ≤ p.2 ∧ p.2 ≤ n

def Adj (p q : Cell) : Prop :=
  (p.1 = q.1 ∧ (p.2 + 1 = q.2 ∨ q.2 + 1 = p.2)) ∨
  (p.2 = q.2 ∧ (p.1 + 1 = q.1 ∨ q.1 + 1 = p.1))

def Valid (m n : Nat) (a : State) : Prop := ∀ p, a p → Inside m n p
def Near (a : State) (p : Cell) : Prop := ∃ q, a q ∧ Adj q p
def Playable (m n : Nat) (a : State) (p : Cell) : Prop :=
  Inside m n p ∧ ¬a p ∧ Near a p

def Move (m n : Nat) (a x : State) : Prop :=
  (∀ p, a p → x p) ∧ (∃ p, x p ∧ ¬a p) ∧
  ∀ p, x p → ¬a p → Playable m n a p

mutual
  inductive Losing (m n : Nat) : State → Prop where
    | mk {a} : (∀ x, Move m n a x → Reply m n x) → Losing m n a
  inductive Reply (m n : Nat) : State → Prop where
    | mk {x y} : Move m n x y → Losing m n y → Reply m n x
end

def Winning (m n : Nat) (x : State) : Prop := ∃ y, Move m n x y ∧ Losing m n y
def Opening (m n : Nat) (p : Cell) : Prop :=
  Inside m n p ∧ Losing m n (fun q => q = p)

def BottomTail : Prop :=
  ∀ c : Nat, 1 ≤ c → ∀ a : State, Valid 5 (c+6) a → a (5,c) →
    (∀ p, a p → p ≠ (5,c) → p.2 < c) →
    ∀ x : State, Move 5 (c+6) a x → x (4,c) → ¬x (5,c+1) → Winning 5 (c+6) x

def Tail : Prop :=
  ∀ c r : Nat, 1 ≤ c → (r = 1 ∨ r = 5) →
    ∀ a : State, Valid 5 (c+6) a → a (r,c) → (∀ p, a p → p ≠ (r,c) → p.2 < c) →
    ∀ x : State, Move 5 (c+6) a x → x ((if r = 1 then 2 else 4),c) →
      ¬x (r,c+1) → Winning 5 (c+6) x

variable {m n : Nat} {a x y : State} {p q : Cell}

theorem Adj.symm (h : Adj p q) : Adj q p := by unfold Adj at *; omega

theorem Move.valid (h : Move m n a x) (v : Valid m n a) : Valid m n x := by
  intro z hz
  by_cases ha : a z
  · exact v z ha
  · exact (h.2.2 z hz ha).1

theorem Move.reach (h : Move m n a x) (hz : x p) : a p ∨ Near a p := by
  by_cases ha : a p
  · exact .inl ha
  · exact .inr (h.2.2 p hz ha).2.2

theorem Losing.intro (h : ∀ x, Move m n a x → Winning m n x) : Losing m n a := by
  apply Losing.mk
  intro x hx
  obtain ⟨y,hy,l⟩ := h x hx
  exact .mk hy l

theorem Losing.respond (l : Losing m n a) (h : Move m n a x) : Winning m n x := by
  cases l with
  | mk f => cases f x h with | mk hy ly => exact ⟨_,hy,ly⟩

private def cells (m n : Nat) : List Cell :=
  (List.range (m+1)).flatMap fun i => (List.range (n+1)).map fun j => (i,j)

open Classical in
private noncomputable def left (m n : Nat) (a : State) :=
  ((cells m n).filter fun p => decide (¬a p)).length

open Classical in
private theorem decreases (h : Move m n a x) : left m n x < left m n a := by
  have step : ∀ l : List Cell,
      (l.filter fun p => decide (¬x p)).length ≤ (l.filter fun p => decide (¬a p)).length ∧
      ((∃ p ∈ l, x p ∧ ¬a p) →
      (l.filter fun p => decide (¬x p)).length < (l.filter fun p => decide (¬a p)).length) := by
    intro l
    induction l with
    | nil => simp
    | cons b l ih =>
      have small : (l.filter fun p => decide (¬x p)).length ≤
          (l.filter fun p => decide (¬a p)).length := ih.1
      simp only [List.filter_cons, decide_eq_true_eq]
      split <;> split <;> (try simp only [List.length_cons]) <;> (try omega)
      all_goals
        try exact (by grind)
      rename_i neg pos
      exact False.elim (pos fun hb => neg (h.1 b hb))
  obtain ⟨b, hx, ha⟩ := h.2.1
  have hb := (h.2.2 b hx ha).1
  unfold Inside at hb
  exact (step _).2 ⟨b, by simp [cells]; exact ⟨b.1,by omega,b.2,by omega,rfl⟩, hx, ha⟩

theorem outcome (m n : Nat) (a : State) : Losing m n a ∨ Winning m n a := by
  by_cases w : Winning m n a
  · exact .inr w
  left
  apply Losing.intro
  intro x h
  exact (outcome m n x).resolve_left (fun l => w ⟨x,h,l⟩)
termination_by left m n a
decreasing_by exact decreases h

theorem Losing.exclusive {a : State} (l : Losing m n a) : ¬Winning m n a := by
  rintro ⟨x, h, lx⟩
  exact Losing.exclusive lx (l.respond h)
termination_by left m n a
decreasing_by exact decreases h

theorem combine (h : Move m n x y)
    (hw : ∀ z, Move m n y z → ∀ p, z p → ¬y p → ¬Playable m n x p → Winning m n z) :
    Winning m n x := by
  rcases outcome m n y with l | ⟨z, hz, l⟩
  · exact ⟨y,h,l⟩
  refine ⟨z, ⟨fun p hp => hz.1 p (h.1 p hp), ?_, ?_⟩,l⟩
  · obtain ⟨p,hp,hn⟩ := h.2.1
    exact ⟨p,hz.1 p hp,hn⟩
  intro p hp hn
  by_cases hy : y p
  · exact h.2.2 p hy hn
  exact Classical.byContradiction fun bad => l.exclusive (hw z hz p hp hy bad)

end LinkStones.Geometry

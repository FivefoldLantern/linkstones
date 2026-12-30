import LinkStones.Geometry.Core

/-!
The leading column replaces all the distance bounds on an ordinary traverse.
Among stones in that column, none lies ahead of the marker in the
vertical direction. One attack can advance at most one column, and then
only by keeping the row unchanged. A two-column skip restores a strictly
leading marker, allowing the vertical direction to be reversed.
-/
namespace LinkStones.Geometry

def Put (x : State) (p : Cell) : State := fun q => x q ∨ q = p

def Hit (m n : Nat) (a : State) (f : Cell → Prop) : Prop :=
  ∀ x, Move m n a x → ∀ q, x q → f q → Winning m n x

def Fresh (m n : Nat) (x : State) (p q : Cell) : Prop :=
  Inside m n q ∧ Adj p q ∧ ¬Near x q

variable {m n : Nat} {a x : State} {p q : Cell}

theorem place (hp : Playable m n x p) : Move m n x (Put x p) := by
  refine ⟨fun _ h => .inl h, ⟨p,.inr rfl,hp.2.1⟩,?_⟩
  rintro q (h|rfl) hn
  · exact (hn h).elim
  · exact hp

theorem virtual (hp : Playable m n x p)
    (h : Hit m n (Put x p) (Fresh m n x p)) : Winning m n x := by
  apply combine (place hp)
  intro z hz q hq nq np
  obtain ⟨i,_,b,(hb|rfl),hAdj⟩ := hz.2.2 q hq nq
  · exact (np ⟨i,fun hx => nq (.inl hx),b,hb,hAdj⟩).elim
  exact h z hz q hq ⟨i,hAdj,fun hn => np ⟨i,fun hx => nq (.inl hx),hn⟩⟩

def Before (d : Bool) (i j : Nat) : Prop := if d then i ≤ j else j ≤ i

def Ahead (d : Bool) (i j : Nat) : Prop := if d then i + 1 = j else j + 1 = i

def Advance (d : Bool) (i k : Nat) := if d then i+k else i-k

def Distance (d : Bool) (l i : Nat) := if d then l-i else i-1

/-- The first Boolean selects south (true) or north, the second east or west. -/
def Forward (v d : Bool) (p q : Cell) : Prop :=
  (q.1 = p.1 ∧ Ahead d p.2 q.2) ∨ (q.2 = p.2 ∧ Ahead v p.1 q.1)

def Behind (v d : Bool) (p b : Cell) : Prop :=
  Before d b.2 p.2 ∧ (b.2 = p.2 → Before v b.1 p.1)

structure Leader (m n : Nat) (a : State) (v d : Bool) (p : Cell) : Prop where
  valid : Valid m n a
  stone : a p
  bound : ∀ b, a b → Behind v d p b

def Diagonal (v d : Bool) (p : Cell) : Cell := (Advance v p.1 1, Advance d p.2 1)
def Skip (d : Bool) (p : Cell) : Cell := (p.1, Advance d p.2 2)

variable {v d : Bool}

theorem Leader.inside (h : Leader m n a v d p) : Inside m n p := h.valid p h.stone

theorem start (i : Inside m n p) (v d : Bool) :
    Leader m n (fun q => q = p) v d p := by
  refine ⟨?_,rfl,?_⟩
  · rintro _ rfl; exact i
  · rintro _ rfl
    simp [Behind, Before]

theorem Leader.step (h : Leader m n a v d p) (mx : Move m n a x)
    {b : Cell} (hb : x b) : Before d b.2 (Advance d p.2 1) ∧
      (Ahead d p.2 b.2 → Before v b.1 p.1) := by
  rcases mx.reach hb with hb | ⟨q,hq,hb⟩
  · have H := h.bound _ hb
    cases d <;> simp [Behind, Before, Advance, Ahead] at H ⊢ <;> omega
  · have H := h.bound _ hq
    cases d <;> cases v <;>
      simp [Behind, Before, Advance, Ahead, Adj] at H hb ⊢ <;> omega

theorem diag_spec (i : Inside m n p) (r : 0 < Distance v m p.1)
    (c : 0 < Distance d n p.2) :
    Inside m n (Diagonal v d p) ∧
    Distance v m (Diagonal v d p).1 + 1 = Distance v m p.1 ∧
    Distance d n (Diagonal v d p).2 + 1 = Distance d n p.2 ∧
    (∀ q, Forward v d p q → Adj q (Diagonal v d p)) ∧
    (∀ q, Adj (Diagonal v d p) q → ¬Adj p q → Forward v d (Diagonal v d p) q) := by
  cases v <;> cases d <;>
    simp only [Diagonal, Advance, Forward, Adj, Ahead, Distance, Inside, Bool.false_eq_true,
      ↓reduceIte] at * <;>
    refine ⟨by omega, by omega, by omega, fun q h => ?_, fun q h hn => ?_⟩ <;> omega

theorem diag_step (h : Leader m n a v d p) (r : 0 < Distance v m p.1)
    (c : 0 < Distance d n p.2)
    (next : ∀ y, Leader m n y v d (Diagonal v d p) →
      Hit m n y (Forward v d (Diagonal v d p))) :
    Hit m n a (Forward v d p) := by
  intro x mx q hq fq
  obtain ⟨i,_,_,cover,new⟩ := diag_spec h.inside r c
  have far : ∀ b, x b → Behind v d (Diagonal v d p) b ∧ b ≠ Diagonal v d p := by
    intro b hb
    obtain ⟨l,u⟩ := h.step mx hb
    constructor
    · cases v <;> cases d <;>
        simp [Diagonal, Behind, Before, Advance, Ahead, Distance] at r c l u ⊢ <;> omega
    · rintro rfl
      cases v <;> cases d <;>
        simp [Diagonal, Before, Advance, Ahead, Distance] at r c u <;> omega
  have hp : Playable m n x (Diagonal v d p) :=
    ⟨i,fun b => (far _ b).2 rfl, q, hq, cover q fq⟩
  apply virtual hp
  have lead : Leader m n (Put x (Diagonal v d p)) v d (Diagonal v d p) := by
    refine ⟨(place hp).valid (mx.valid h.valid), .inr rfl, ?_⟩
    rintro b (hb|rfl)
    · exact (far b hb).1
    · simp [Behind, Before]
  intro z hz b hb fresh
  exact next _ lead z hz b hb (new _ fresh.2.1 fun ad => fresh.2.2 ⟨_,mx.1 _ h.stone,ad⟩)

end LinkStones.Geometry

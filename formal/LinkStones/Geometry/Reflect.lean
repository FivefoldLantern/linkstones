import LinkStones.Geometry.Path

namespace LinkStones.Geometry
variable {m n : Nat} {a : State} {p : Cell} {v d : Bool}

theorem skip_spec (i : Inside m n p) (r : Distance v m p.1 = 0)
    (c : 2 ≤ Distance d n p.2) :
    Inside m n (Skip d p) ∧
    Distance (!v) m (Skip d p).1 + 1 = m ∧
    Distance d n (Skip d p).2 + 2 = Distance d n p.2 ∧
    (∀ q, Inside m n q → Forward v d p q → Adj q (Skip d p)) ∧
    (∀ q, Inside m n q → Adj (Skip d p) q → ¬Adj p q → Forward (!v) d (Skip d p) q) := by
  cases v <;> cases d <;>
    simp [Skip, Advance, Forward, Adj, Ahead, Distance, Inside] at * <;>
    refine ⟨by omega, by omega, by omega, fun q hi h => ?_, fun q hi h hn => ?_⟩ <;> omega

theorem skip_step (h : Leader m n a v d p) (r : Distance v m p.1 = 0)
    (c : 2 ≤ Distance d n p.2)
    (next : ∀ y, Leader m n y (!v) d (Skip d p) →
      (∀ b, y b → b ≠ Skip d p → b.2 ≠ (Skip d p).2) →
      Hit m n y (Forward (!v) d (Skip d p))) :
    Hit m n a (Forward v d p) := by
  intro x mx q hq fq
  obtain ⟨i,_,_,cover,new⟩ := skip_spec h.inside r c
  have far : ∀ b, x b → Behind (!v) d (Skip d p) b ∧ b.2 ≠ (Skip d p).2 := by
    intro b hb
    have l := (h.step mx hb).1
    cases d <;> simp [Skip, Behind, Before, Advance, Distance] at c l ⊢ <;> omega
  have hp : Playable m n x (Skip d p) :=
    ⟨i,fun b => (far _ b).2 rfl, q,hq,cover q (mx.valid h.valid _ hq) fq⟩
  apply virtual hp
  have lead : Leader m n (Put x (Skip d p)) (!v) d (Skip d p) := by
    refine ⟨(place hp).valid (mx.valid h.valid), .inr rfl, ?_⟩
    rintro b (hb|rfl)
    · exact (far b hb).1
    · simp [Behind, Before]
  have strict : ∀ b, Put x (Skip d p) b → b ≠ Skip d p → b.2 ≠ (Skip d p).2 := by
    rintro b (hb|he) ne
    · exact (far b hb).2
    · exact (ne he).elim
  intro z hz b hb fresh
  exact next _ lead strict z hz b hb
    (new _ fresh.1 fresh.2.1 fun ad => fresh.2.2 ⟨_,mx.1 _ h.stone,ad⟩)

/-- A reflected path of zero remaining length is allowed. In that case
there is no attack in the indicated directions. -/
theorem reflected {a : State} {v : Bool} {p : Cell} (h : Leader m n a v d p) (k : Nat)
    (len : Distance d n p.2 = Distance v m p.1 + k * (m+1)) :
    Hit m n a (Forward v d p) := by
  by_cases r : 0 < Distance v m p.1
  · have c : 0 < Distance d n p.2 := by omega
    obtain ⟨_,r',c',_⟩ := diag_spec h.inside r c
    apply diag_step h r c
    intro y hy
    exact reflected hy k (by omega)
  have rz : Distance v m p.1 = 0 := by omega
  cases k with
  | zero =>
    intro x hx q hq f
    have i := hx.valid h.valid _ hq
    have j := h.inside
    cases v <;> cases d <;>
      simp [Distance, Forward, Ahead, Inside] at len rz f i j <;> omega
  | succ k =>
    rw [Nat.succ_mul] at len
    have i := h.inside
    have c : 2 ≤ Distance d n p.2 := by unfold Inside at i; omega
    obtain ⟨_,r',c',_⟩ := skip_spec i rz c
    apply skip_step h rz c
    intro y hy _
    exact reflected hy k (by omega)
termination_by Distance d n p.2
decreasing_by all_goals omega

end LinkStones.Geometry

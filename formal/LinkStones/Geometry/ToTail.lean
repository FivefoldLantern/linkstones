import LinkStones.Geometry.Reflect

namespace LinkStones.Geometry
variable {n : Nat} {a : State} {p : Cell} {v : Bool}

theorem at_tail (tail : Tail) (h : Leader 5 n a v true p)
    (row : Distance v 5 p.1 = 4) (col : n = p.2+6)
    (lead : ∀ b, a b → b ≠ p → b.2 ≠ p.2) :
    Hit 5 n a (Forward v true p) := by
  have hi := h.inside
  have r : p.1 = 1 ∨ p.1 = 5 := by
    cases v <;> simp [Distance, Inside] at row hi <;> omega
  have strict : ∀ b, a b → b ≠ p → b.2 < p.2 := by
    intro b hb ne
    have hc := (h.bound b hb).1
    exact Nat.lt_of_le_of_ne hc (lead b hb ne)
  intro x mx q hq f
  by_cases right : x (p.1,p.2+1)
  · have rev : Leader 5 n a (!v) true p := by
      refine ⟨h.valid,h.stone,?_⟩
      intro b hb
      by_cases e : b = p
      · subst b; simp [Behind, Before]
      exact ⟨(h.bound _ hb).1, fun eq => (lead b hb e eq).elim⟩
    apply reflected rev 1 _ x mx _ right
    · exact .inl ⟨rfl,rfl⟩
    · cases v <;> simp [Distance, Inside] at row hi ⊢ <;> omega
  have e : q = ((if p.1 = 1 then 2 else 4),p.2) := by
    rcases f with ⟨h1,h2⟩|⟨h1,h2⟩
    · have e : q = (p.1,p.2+1) := Prod.ext h1 (Eq.symm h2)
      exact (right (e ▸ hq)).elim
    · refine Prod.ext ?_ h1
      cases v <;> simp [Distance, Inside, Ahead] at row hi h2 ⊢ <;> split <;> omega
  subst q
  subst n
  exact tail _ _ hi.2.2.1 r a h.valid h.stone strict x mx hq right

/-- Stop after a skip rather than at a corner. The skip ensures the
strict leading-column hypothesis required by the terminal lemma. -/
theorem to_tail (tail : Tail) {a : State} {v : Bool} {p : Cell}
    (h : Leader 5 n a v true p) (k : Nat)
    (len : n = p.2 + Distance v 5 p.1 + 8 + 6*k) :
    Hit 5 n a (Forward v true p) := by
  by_cases r : 0 < Distance v 5 p.1
  · have c : 0 < Distance true n p.2 := by simp [Distance]; omega
    obtain ⟨_,r',_,_⟩ := diag_spec h.inside r c
    apply diag_step h r c
    intro y hy
    exact to_tail tail hy k (by simp [Diagonal,Advance] at r' ⊢; omega)
  have rz : Distance v 5 p.1 = 0 := by omega
  have c : 2 ≤ Distance true n p.2 := by simp [Distance]; omega
  obtain ⟨_,r',_,_⟩ := skip_spec h.inside rz c
  apply skip_step h rz c
  intro y hy lead
  cases k with
  | zero => exact at_tail tail hy (by omega) (by simp [Skip,Advance]; omega) lead
  | succ k => exact to_tail tail hy k (by simp [Skip,Advance] at r' ⊢; omega)
termination_by n - p.2
decreasing_by all_goals simp [Diagonal,Skip,Advance] <;> omega

end LinkStones.Geometry

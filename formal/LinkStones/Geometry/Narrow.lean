import LinkStones.Geometry.Openings

namespace LinkStones.Geometry

variable {m n r c : Nat} {p b : Cell}

/-- Virtual play next to the opening. When looking at the neighbors of
the new stone we can discard the opening itself, which is occupied. -/
private theorem reply_to_opening
    (ib : Inside m n b) (ad : Adj p b)
    (next : ∀ z, Move m n (Put (fun q => q = p) b) z →
      ∀ q, z q → Inside m n q → Adj b q → q ≠ p → Winning m n z) :
    ¬Opening m n p := by
  rintro ⟨_,loss⟩
  have ne : b ≠ p := by
    rintro rfl
    unfold Adj at ad
    omega
  have hp : Playable m n (fun q => q = p) b := ⟨ib,ne,_,rfl,ad⟩
  apply loss.exclusive
  apply combine (place hp)
  intro z mz q hq fresh bad
  obtain ⟨i,_,a,ha|rfl,h⟩ := mz.2.2 q hq fresh
  · exact (bad ⟨i,fun e => fresh (.inl e),a,ha,h⟩).elim
  exact next z mz q hq i h (fun e => fresh (.inl e))

private theorem pair_leader {v d : Bool}
    (ip : Inside m n p) (ib : Inside m n b) (behind : Behind v d b p) :
    Leader m n (Put (fun q => q = p) b) v d b := by
  refine ⟨?_,.inr rfl,?_⟩
  · rintro q (rfl|rfl)
    · exact ip
    exact ib
  · rintro q (rfl|rfl)
    · exact behind
    simp [Behind,Before]

/-- On either narrow strip a horizontal move reduces the gap to the
vertical distance plus a multiple of the reflection period. -/
private theorem horizontal_reply (hm : m ≤ 2) (ip : Inside m n (r,c))
    (d : Bool) (k : Nat) (gap : Distance d n c = m + k*(m+1)) :
    ¬Opening m n (r,c) := by
  let b : Cell := (r,Advance d c 1)
  have ib : Inside m n b := by
    cases d <;> simp [b,Inside,Advance,Distance] at ip gap ⊢ <;> omega
  have ad : Adj (r,c) b := by
    cases d <;> simp [b,Inside,Advance,Distance,Adj] at ip gap ⊢ <;> omega
  apply reply_to_opening ib ad
  intro z mz q hq i adj ne
  have lead : Leader m n (Put (fun q => q = (r,c)) b) (r == 1) d b := by
    apply pair_leader ip ib
    cases d <;> simp [b,Inside,Advance,Distance,Behind,Before] at ip gap ⊢ <;> omega
  apply reflected lead k _ z mz q hq
  · have neq : q.1 ≠ r ∨ q.2 ≠ c := by
      by_cases e : q.1 = r
      · exact .inr fun h => ne (Prod.ext e h)
      exact .inl e
    cases d <;> simp [b,Inside,Adj,Forward,Ahead,Advance] at i ip ib adj ⊢ <;>
      split <;> omega
  · cases d <;> simp [b,Inside,Distance,Advance] at ip ib gap ⊢ <;>
      split <;> omega

/-- In the remaining case the two horizontal distances are both
multiples of three. The vertical response permits a skip either way. -/
private theorem vertical_reply (ip : Inside 2 n (r,c)) (hn : n%3 = 1) (hc : c%3 = 1) :
    ¬Opening 2 n (r,c) := by
  have ib : Inside 2 n (3-r,c) := by simp [Inside] at ip ⊢; omega
  have ad : Adj (r,c) (3-r,c) := by simp [Inside,Adj] at ip ⊢; omega
  apply reply_to_opening ib ad
  intro z mz q hq i adj ne
  have lead (d : Bool) :
      Leader 2 n (Put (fun q => q = (r,c)) (3-r,c)) (r == 1) d (3-r,c) := by
    apply pair_leader ip ib
    simp [Behind,Before,Inside] at ip ⊢
    split <;> omega
  have dr : Distance (r == 1) 2 (3-r) = 0 := by
    simp [Inside,Distance] at ip ⊢
    split <;> omega
  have neq : q.1 ≠ r ∨ q.2 ≠ c := by
    by_cases e : q.1 = r
    · exact .inr fun h => ne (Prod.ext e h)
    exact .inl e
  by_cases left : q.2 < c
  · apply reflected (lead false) ((c-1)/3) _ z mz q hq
    · left; simp [Ahead,Adj] at adj ⊢; omega
    · rw [dr]; simp [Distance,Inside] at ip ⊢; omega
  · apply reflected (lead true) ((n-c)/3) _ z mz q hq
    · left; simp [Inside,Ahead,Adj] at i ip adj ⊢; omega
    · rw [dr]; simp [Distance,Inside] at ip ⊢; omega

theorem one_row (n : Nat) (hn : 0 < n) :
    (∃ p, Opening 1 n p) ↔ n%2 = 1 := by
  constructor
  · rintro ⟨⟨r,c⟩,op⟩
    have i := op.1
    have b := i
    simp [Inside] at b
    by_cases odd : n%2 = 1
    · exact odd
    exfalso
    by_cases hc : c%2 = 0
    · exact horizontal_reply (by decide) i false ((c-1)/2) (by simp [Distance]; omega) op
    exact horizontal_reply (by decide) i true ((n-c)/2) (by simp [Distance]; omega) op
  · intro odd
    refine ⟨(1,1),?_⟩
    apply cover_opening (by simp [Inside]; omega) false false true true 0 (n/2) <;>
      simp [Distance,Forward,Ahead,Adj,Inside] <;> intros <;> omega

theorem two_rows (n : Nat) (hn : 0 < n) :
    (∃ p, Opening 2 n p) ↔ n%3 ≠ 1 := by
  constructor
  · rintro ⟨⟨r,c⟩,op⟩ h
    have i := op.1
    have b := i
    simp [Inside] at b
    by_cases hc : c%3 = 1
    · exact vertical_reply i h hc op
    by_cases zero : c%3 = 0
    · exact horizontal_reply (by decide) i false ((c-1)/3) (by simp [Distance]; omega) op
    exact horizontal_reply (by decide) i true ((n-c)/3) (by simp [Distance]; omega) op
  · intro h
    by_cases zero : n%3 = 0
    · refine ⟨(1,2),?_⟩
      apply cover_opening (by simp [Inside]; omega) true false true true 0 (n/3-1) <;>
        simp [Distance,Forward,Ahead,Adj,Inside] <;> intros <;> omega
    refine ⟨(1,1),?_⟩
    apply cover_opening (by simp [Inside]; omega) false false true true 0 (n/3) <;>
      simp [Distance,Forward,Ahead,Adj,Inside] <;> intros <;> omega

end LinkStones.Geometry

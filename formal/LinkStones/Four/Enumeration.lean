import LinkStones.Four.Game

namespace LinkStones.Four

/-- Branch only at bits of the mask. An exhausted cutoff always fails. -/
def scan (f : Nat → Bool) : Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _ => false
  | k+1, m, b, s =>
    if m == 0 then f s else
      scan f k (m / 2) (2*b) s &&
        (m % 2 == 0 || scan f k (m / 2) (2*b) (s+b))

theorem scan_ok (f : Nat → Bool) (k m b s : Nat) (h : scan f k m b s = true)
    (t : Nat) (ht : t ⊑ m) : f (s+b*t) = true := by
  induction k generalizing m b s t with
  | zero => simp [scan] at h
  | succ k ih =>
    rw [scan] at h
    split at h
    · rename_i h0
      simp only [beq_iff_eq] at h0
      have hm := ht.le
      have : t = 0 := by omega
      simpa [this] using h
    simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at h
    have hu : (t/2) ⊑ (m/2) := by
      apply sub_iff.mpr
      intro i
      simpa only [Nat.testBit_succ] using sub_iff.mp ht (i+1)
    have eq : b*t = 2*b*(t/2) + b*(t%2) := by
      rw [Nat.mul_comm 2 b, Nat.mul_assoc, ← Nat.mul_add]
      congr 1
      omega
    rw [eq]
    by_cases even : t%2=0
    · simpa [even] using ih _ _ _ h.1 _ hu
    · have odd : t%2=1 := by omega
      have hm := sub_iff.mp ht 0
      simp [Nat.testBit_zero,odd] at hm
      have e := ih _ _ _ (h.2.resolve_left (by omega)) _ hu
      rw [odd,Nat.mul_one,Nat.add_comm _ b,← Nat.add_assoc]
      exact e

def every (m : Nat) (f : Nat → Bool) := scan f 64 m 1 0

theorem every_ok {m : Nat} {f : Nat → Bool} (h : every m f = true)
    (t : Nat) (ht : t ⊑ m) : f t = true := by
  simpa using scan_ok _ _ _ _ _ h t ht

theorem adj_symm {s t : Nat} (h : s &&& near t = 0) : t &&& near s = 0 := by
  apply ez.mpr
  intro i hi
  have a := ez.mp h (i+1)
  have b := ez.mp h (i+5)
  have c := ez.mp h (i-1)
  have d := ez.mp h (i-5)
  simp only [near,Nat.testBit_and,Nat.testBit_or,Nat.testBit_shiftLeft,
    Nat.testBit_shiftRight,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at *
  grind

end LinkStones.Four

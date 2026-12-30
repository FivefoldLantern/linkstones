import LinkStones.Four.Game

/-! Each certificate checks an interval of opposing choices. A leaf
either excludes the required hit, certifies a playable vertex without a
white neighbor throughout the interval, or cites an exact earlier result.
The split operation covers every subset of the available cells. -/
namespace LinkStones.Four
namespace Short

variable {w b s lo hi f t : Nat}

theorem near_symm {a b : Nat} (h : a &&& near b = 0) : b &&& near a = 0 := by
  apply ez.mpr
  intro i hi
  have bad := ez.mp h
  have a1 := bad (i-1)
  have a2 := bad (i+1)
  have a3 := bad (i-5)
  have a4 := bad (i+5)
  simp only [near, Nat.testBit_and, Nat.testBit_or, Bool.and_eq_true, Bool.or_eq_true,
    Nat.testBit_shiftLeft, Nat.testBit_shiftRight, decide_eq_true_eq] at hi a1 a2 a3 a4
  rcases hi with ⟨bi,(((⟨h₁,h₂⟩|h₂)|⟨h₁,h₂⟩)|h₂)⟩
  · exact a1 ⟨h₂,.inl (.inl (.inr (by rwa [Nat.add_comm, Nat.sub_add_cancel h₁])))⟩
  · exact a2 ⟨by rwa [Nat.add_comm],.inl (.inl (.inl ⟨by omega,by simpa using bi⟩))⟩
  · exact a3 ⟨h₂,.inr (by rwa [Nat.add_comm, Nat.sub_add_cancel h₁])⟩
  · exact a4 ⟨by rwa [Nat.add_comm],.inl (.inr ⟨by omega,by simpa using bi⟩)⟩

/-- Over the interval lo ⊆ s ⊆ hi, these cells must be playable and
their neighbors cannot still be white. -/
def exposed (w b lo hi : Nat) : Nat := diff (diff b hi ||| (w &&& near lo)) (near (W w lo))

theorem isolate (l : lo ⊑ s) (u : s ⊑ hi) (h : exposed w b lo hi ≠ 0) :
    ¬P (W w s) (B w b s) := by
  have sub : W w s ⊑ W w lo := by
    apply sub_iff.mpr
    intro i
    simp only [W,bitdiff]
    exact fun he => ⟨he.1,fun hh => he.2 (sub_iff.mp (near_mono l) _ hh)⟩
  have legal : Legal (B w b s) (exposed w b lo hi) := by
    refine ⟨h,sub_iff.mpr ?_⟩
    intro i
    have hl := sub_iff.mp (near_mono l) i
    have hu := sub_iff.mp u i
    simp only [exposed,B,bitdiff,Nat.testBit_or,Nat.testBit_and,Bool.and_eq_true,
      Bool.or_eq_true]
    grind
  apply virtual legal
  intro t _ hit
  have eq : W w s &&& near (exposed w b lo hi) = 0 := by
    apply near_symm
    apply ez.mpr
    intro i
    simp only [Nat.testBit_and, Bool.and_eq_true,exposed,bitdiff]
    exact fun e => e.1.2 (sub_iff.mp (near_mono sub) i e.2)
  exact (hit (by rw [eq,Nat.and_zero])).elim

inductive Cert where
  | skip
  | isolated
  | cite {w b : Nat} (h : ¬P w b)
  | split (i : Nat) (yes no : Cert)

def review (w b f lo hi : Nat) : Cert → Bool
  | .skip => hi &&& f == 0
  | .isolated => exposed w b lo hi != 0
  | .cite (w:=w') (b:=b') _ => lo == hi && W w lo == w' && B w b lo == b'
  | .split i y n => review w b f (lo ||| (2^i)) hi y && review w b f lo (diff hi (2^i)) n

theorem sound (c : Cert) (h : review w b f lo hi c)
    (l : lo ⊑ s) (u : s ⊑ hi) (hit : s &&& f ≠ 0) :
    ¬P (W w s) (B w b s) := by
  induction c generalizing lo hi with
  | skip =>
    simp only [review,beq_iff_eq] at h
    apply False.elim
    apply hit
    apply ez.mpr
    intro i
    have bad := ez.mp h i
    simp only [Nat.testBit_and,Bool.and_eq_true] at bad ⊢
    exact fun x => bad ⟨sub_iff.mp u i x.1,x.2⟩
  | isolated => exact isolate l u (by simpa [review] using h)
  | cite h' =>
    simp only [review,Bool.and_eq_true,beq_iff_eq] at h
    have e : s = lo := Nat.le_antisymm (h.1.1 ▸ u.le : s ≤ lo) l.le
    rw [e,h.1.2,h.2]
    exact h'
  | split i y n ih jh =>
    simp only [review,Bool.and_eq_true] at h
    by_cases bit : s.testBit i = true
    · apply ih h.1 _ u
      apply sub_iff.mpr
      intro j
      simp only [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq]
      rintro (hlo|rfl)
      · exact sub_iff.mp l _ hlo
      exact bit
    apply jh h.2 l
    apply sub_iff.mpr
    intro j hs
    refine (bitdiff ..).mpr ⟨sub_iff.mp u j hs, ?_⟩
    simp only [Nat.testBit_two_pow,decide_eq_true_eq]
    rintro rfl
    exact bit hs

def wins (w b s : Nat) (c : Cert) :=
  s != 0 && (s &&& b == s) && review (W w s) (B w b s) (w &&& near s) 0 (B w b s) c

theorem win (s : Nat) (c : Cert) (h : wins w b s c) : ¬P w b := by
  simp only [wins,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at h
  apply virtual (s:=s) ⟨h.1.1,h.1.2⟩
  intro t ht hit
  exact sound c h.2 (sub_zero _) ht.2 hit

theorem lose (c : Cert) (h : review w b b 0 b c) : P w b := by
  apply (unfoldP ..).mpr
  intro t ht
  exact sound c h (sub_zero _) ht.2 (by rw [show t &&& b = t from ht.2]; exact ht.1)

end Short
end LinkStones.Four

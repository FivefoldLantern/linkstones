import Std
/-!
Four rows use the low four bits in each block of five. The unused
bit separates the top and bottom of successive columns. Indices
at distance one or five are adjacent. All masks are unbounded.
-/
namespace LinkStones.Four

def near (s : Nat) := (s <<< 1) ||| (s >>> 1) ||| (s <<< 5) ||| (s >>> 5)
def diff (a b : Nat) := a ^^^ (a &&& b)
def Sub (a b : Nat) := a &&& b = a
infix:50 " ⊑ " => Sub
def Legal (b s : Nat) := s ≠ 0 ∧ s ⊑ b
def W (w s : Nat) := diff w (near s)
def B (w b s : Nat) := diff b s ||| (w &&& near s)

theorem ext {a b : Nat} (h : ∀ i : Nat, a.testBit i = true ↔ b.testBit i = true) :
    a = b := Nat.eq_of_testBit_eq (fun i => Bool.eq_iff_iff.mpr (h i))

theorem bitdiff (a b i : Nat) :
    (diff a b).testBit i = true ↔ a.testBit i = true ∧ ¬ b.testBit i = true := by
  simp only [diff, Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> decide

theorem sub_iff {a b : Nat} :
    a ⊑ b ↔ ∀ i : Nat, a.testBit i = true → b.testBit i = true := by
  constructor
  · intro h i hi
    have he := congrArg (fun t : Nat => t.testBit i) h
    simp [Nat.testBit_and, hi] at he
    exact he
  · intro h
    apply ext
    intro i
    simp [Nat.testBit_and]
    exact h i

theorem Sub.le {a b : Nat} (h : a ⊑ b) : a ≤ b :=
  h ▸ (Nat.and_le_right (n:=a) (m:=b))

theorem sub_self (a : Nat) : a ⊑ a := sub_iff.mpr fun _ h => h
theorem sub_zero (a : Nat) : 0 ⊑ a := by simp [Sub]
theorem ez {a : Nat} : a = 0 ↔ ∀ i : Nat, ¬ a.testBit i = true := by
  constructor
  · simp +contextual
  · intro h
    apply ext
    intro i
    simp [h i]

theorem near_zero : near 0 = 0 := by decide
theorem near_or (a b : Nat) : near (a ||| b) = near a ||| near b := by
  apply ext
  intro i
  simp only [near,Nat.testBit_shiftLeft,Nat.testBit_shiftRight,Nat.testBit_or,
    Bool.and_eq_true,Bool.or_eq_true]
  grind

theorem near_mono {a b : Nat} (h : a ⊑ b) : near a ⊑ near b := by
  have he : a ||| b = b := by
    apply ext
    intro i
    simp only [Nat.testBit_or,Bool.or_eq_true]
    have := sub_iff.mp h i
    grind
  have hn := congrArg near he
  rw [near_or] at hn
  apply sub_iff.mpr
  intro i hi
  rw [← hn, Nat.testBit_or,hi]
  rfl

theorem diff_sub (a b : Nat) : diff a b ⊑ a :=
  sub_iff.mpr fun _ h => ((bitdiff _ _ _).mp h).1

theorem diff_eq {a b : Nat} : diff a b = a ↔ a &&& b = 0 := by
  constructor
  · intro h
    apply ez.mpr
    intro i hi
    have h' := congrArg (fun t : Nat => t.testBit i) h
    simp [Nat.testBit_and] at hi
    exact ((bitdiff a b i).mp (h'.trans hi.1)).2 hi.2
  · intro h
    simp [diff,h]

theorem drop_lt {s b : Nat} (h : Legal b s) : diff b s < b := by
  exact Nat.lt_of_le_of_ne (diff_sub b s).le (fun e => h.1 (by
    rw [← h.2, Nat.and_comm]
    exact diff_eq.mp e))

theorem dec {s b : Nat} (w : Nat) (h : Legal b s) :
    Prod.Lex (· < ·) (· < ·) (W w s, B w b s) (w,b) := by
  rcases Nat.lt_or_eq_of_le (diff_sub w (near s)).le with x|x
  · exact .left _ _ x
  · unfold W B
    rw [x, diff_eq.mp x, Nat.or_zero]
    exact .right _ (drop_lt h)

/-- Normal-play recursion. All the bits of s have to be black before the move. -/
def P (w b : Nat) : Prop :=
  ∀ s : Nat, (h : Legal b s) → ¬ P (W w s) (B w b s)
termination_by (w,b)
decreasing_by exact dec w h

theorem unfoldP (w b : Nat) : P w b ↔ ∀ s, Legal b s → ¬P (W w s) (B w b s) :=
  by rw [P]

theorem winning {w b : Nat} (h : ¬P w b) : ∃ s, Legal b s ∧ P (W w s) (B w b s) := by
  rw [unfoldP] at h
  exact Classical.byContradiction fun hn => h fun s hs p => hn ⟨s,hs,p⟩

theorem virtual {w b s : Nat} (h : Legal b s)
    (k : ∀ t, Legal (B w b s) t → t &&& (w &&& near s) ≠ 0 →
      ¬P (W (W w s) t) (B (W w s) (B w b s) t)) : ¬P w b := by
  intro hp
  obtain ⟨t,ht,pt⟩ := winning ((unfoldP _ _).mp hp s h)
  have ha : t &&& (w &&& near s) = 0 := Classical.byContradiction (fun he => k t ht he pt)
  have legal : Legal b (s ||| t) := by
    constructor
    · intro h0
      exact h.1 (by
        apply ez.mpr
        intro i hi
        exact ez.mp h0 i (by simp [Nat.testBit_or,hi]))
    apply sub_iff.mpr
    intro i
    have ht' := sub_iff.mp ht.2 i
    have hs' := sub_iff.mp h.2 i
    have hh := ez.mp ha i
    simp only [B,bitdiff,Nat.testBit_and,Nat.testBit_or,Bool.and_eq_true,Bool.or_eq_true] at *
    grind
  apply (unfoldP _ _).mp hp _ legal
  have u : W w (s ||| t) = W (W w s) t := by
    apply ext
    intro i
    simp only [W,near_or,bitdiff,Nat.testBit_or,Bool.or_eq_true]
    grind
  have v : B w b (s ||| t) = B (W w s) (B w b s) t := by
    apply ext
    intro i
    have hh := ez.mp ha i
    simp only [B,W,near_or,bitdiff,Nat.testBit_and,Nat.testBit_or,
      Bool.and_eq_true,Bool.or_eq_true] at hh ⊢
    grind
  rwa [u,v]

end LinkStones.Four

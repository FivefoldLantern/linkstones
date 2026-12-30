import LinkStones.Four.Verifier

namespace LinkStones.Four

def Pos.lift (p : Pos) (k : Nat) : Pos := ⟨p.w <<< k, p.b <<< k⟩
def Pos.pad (p : Pos) (k t : Nat) : Pos := ⟨p.w ||| (t <<< k),p.b⟩

theorem high_bits {x k : Nat} (h : x < 2^k) (t : Nat) : x &&& (t <<< k) = 0 := by
  apply ez.mpr
  intro i hi
  simp only [Nat.testBit_and,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at hi
  have he := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide : 0 < 2) hi.2.1))
  exact Bool.noConfusion (he.symm.trans hi.1)

theorem Fits.pad {e g : Nat} {p u : Pos} (h : Fits e g p u) {k : Nat}
    (h1 : p.live < 2^k) (h2 : near p.live < 2^k) (t : Nat) :
    Fits e g p (u.pad k t) := by
  have x := high_bits h1 t
  have y := high_bits h2 t
  have z := adj_symm (by rw [Nat.and_comm]; exact y : (t <<< k) &&& near p.live = 0)
  have eq : (u.pad k t).live = u.live ||| (t <<< k) := by
    simp only [Pos.live,Pos.pad,Nat.or_assoc]
    rw [Nat.or_comm (t <<< k)]
  refine ⟨ez.mpr ?_,sub_iff.mpr ?_,sub_iff.mpr ?_⟩
  · intro i
    rw [eq]
    have a := ez.mp x i
    have b := ez.mp h.1 i
    simp only [Nat.testBit_and,Nat.testBit_or,Bool.or_eq_true,Bool.and_eq_true] at *
    grind
  · intro i
    rw [eq,near_or]
    have a := ez.mp z i
    have b := sub_iff.mp h.2.1 i
    simp only [Pos.live,Nat.testBit_and,Nat.testBit_or,Bool.or_eq_true,Bool.and_eq_true] at *
    grind
  · intro i
    have a := ez.mp y i
    have b := sub_iff.mp h.2.2 i
    simp only [Pos.pad,Nat.testBit_and,Nat.testBit_or,Bool.or_eq_true,Bool.and_eq_true] at *
    grind

theorem Pos.pad_act {s k : Nat} (p : Pos) (h : near s < 2^k) (t : Nat) :
    (p.pad k t).act s 0 = (p.act s 0).pad k t := by
  apply Pos.mk.injEq _ _ _ _ |>.mpr
  constructor <;> apply ext <;> intro i <;> have hh := ez.mp (high_bits h t) i <;>
    simp only [Pos.act,Pos.pad,Nat.or_zero,Nat.testBit_and,Nat.testBit_or,bitdiff,
      Bool.or_eq_true,Bool.and_eq_true] at hh ⊢ <;> grind

theorem shift_twice (x k d : Nat) : (x <<< k) <<< d = x <<< (k+d) := by
  simp [Nat.shiftLeft_eq,Nat.pow_add,Nat.mul_assoc]

theorem shift_or (a b k : Nat) : (a ||| b) <<< k = (a <<< k) ||| (b <<< k) := by
  apply ext
  intro i
  simp only [Nat.testBit_shiftLeft,Nat.testBit_or,Bool.or_eq_true,Bool.and_eq_true]
  grind

theorem shift_and (a b k : Nat) : (a &&& b) <<< k = (a <<< k) &&& (b <<< k) := by
  apply ext
  intro i
  simp only [Nat.testBit_shiftLeft,Nat.testBit_and,Bool.and_eq_true]
  grind

theorem shift_diff (a b k : Nat) : diff a b <<< k = diff (a <<< k) (b <<< k) := by
  apply ext
  intro i
  simp only [Nat.testBit_shiftLeft,bitdiff,Bool.and_eq_true]
  grind

theorem shift_near (a s k : Nat) :
    (a <<< k) &&& near (s <<< k) = (a &&& near s) <<< k := by
  apply ext
  intro i
  simp only [near,Nat.testBit_and,Nat.testBit_or,Nat.testBit_shiftLeft,
    Nat.testBit_shiftRight,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]
  by_cases h : i ≥ k
  · have eq1 : 1 + i - k = 1 + (i-k) := by omega
    have eq5 : 5 + i - k = 5 + (i-k) := by omega
    have e1 : i - 1 - k = i - k - 1 := by omega
    have e5 : i - 5 - k = i - k - 5 := by omega
    rw [eq1,eq5,e1,e5]
    grind
  grind

theorem Pos.act_lift (p : Pos) (s k : Nat) :
    (p.lift k).act (s <<< k) 0 = (p.act s 0).lift k := by
  simp only [Pos.act,Pos.lift,Nat.or_zero,shift_or,shift_diff,shift_near]
  have eq : diff (p.w <<< k) (near (s <<< k)) = diff (p.w <<< k) (near s <<< k) := by
    unfold diff
    rw [shift_near,shift_and]
  rw [eq]

theorem lift_legal {b s : Nat} (h : Legal b s) (k : Nat) : Legal (b <<< k) (s <<< k) := by
  constructor
  · rw [Nat.shiftLeft_eq]
    exact Nat.ne_zero_of_lt (Nat.mul_pos (Nat.pos_of_ne_zero h.1) (by exact Nat.two_pow_pos k))
  · unfold Sub
    rw [← shift_and,h.2]

theorem unlift_legal {b s k : Nat} (h : Legal (b <<< k) s) :
    ∃ t, Legal b t ∧ s = t <<< k := by
  have eq : s = (s >>> k) <<< k := by
    apply ext
    intro i
    have h1 := sub_iff.mp h.2 i
    simp only [Nat.testBit_shiftLeft,Nat.testBit_shiftRight,
      Bool.and_eq_true,decide_eq_true_eq] at *
    by_cases hi : i ≥ k
    · rw [Nat.add_sub_of_le hi]
      simp [hi]
    grind
  refine ⟨_,⟨fun ht => h.1 (by simpa [ht] using eq),sub_iff.mpr ?_⟩,eq⟩
  intro i
  have e := sub_iff.mp h.2 (k+i)
  simpa [Nat.testBit_shiftRight,Nat.testBit_shiftLeft] using e

theorem lift_iff (p : Pos) (k : Nat) : p.loss ↔ (p.lift k).loss := by
  constructor
  · intro h
    apply Pos.mk_loss
    intro s hs
    obtain ⟨t,ht,rfl⟩ := unlift_legal (b:=p.b) hs
    rw [Pos.act_lift]
    exact fun hp => Pos.stop h t ht ((lift_iff (p.act t 0) k).mpr hp)
  · intro h
    apply Pos.mk_loss
    intro t ht hp
    have bad := Pos.stop h _ (lift_legal ht k)
    rw [Pos.act_lift] at bad
    exact bad ((lift_iff (p.act t 0) k).mp hp)
termination_by (p.w,p.b)
decreasing_by all_goals simpa only [Pos.act,Nat.or_zero,W,B] using dec p.w ht

end LinkStones.Four

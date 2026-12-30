import LinkStones.Four.Program
import LinkStones.Geometry.Core
/-! Exact correspondence with the occupied-set game of the second paper. -/
namespace LinkStones.Four
open Geometry
variable {m : Nat}

def idx (p : Cell) := 5*(p.2-1) + (p.1-1)
def coord (i : Nat) : Cell := (i%5+1, i/5+1)
def real (m n x : Nat) : State := fun p => Inside m n p ∧ x.testBit (idx p) = true

theorem inv (hm : m ≤ 4) {p : Cell} {n : Nat} (h : Inside m n p) : coord (idx p) = p := by
  apply Prod.ext <;> simp only [Inside,coord,idx] at * <;> omega

theorem right_inv (i : Nat) : idx (coord i) = i := by simp only [coord,idx]; omega

theorem bit_strip (hm : m ≤ 4) (n i : Nat) : (strip m n).testBit i = true ↔ Inside m n (coord i) := by
  induction n generalizing i with
  | zero => simp [Inside,strip,coord]
  | succ n ih =>
    have hb : (2^m-1:Nat).testBit i = true ↔ i < m := by
      simp only [Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
    rw [strip,Nat.testBit_or,Nat.testBit_shiftLeft,Bool.or_eq_true,Bool.and_eq_true,
      decide_eq_true_eq,hb,ih]
    simp only [Inside,coord]
    omega

theorem inside_bit (hm : m ≤ 4) {p : Cell} {n : Nat} (h : Inside m n p) :
    (strip m n).testBit (idx p) = true := (bit_strip hm _ _).mpr (by rwa [inv hm h])

theorem real_coord (hm : m ≤ 4) {n x : Nat} (h : x ⊑ strip m n) (i : Nat) :
    real m n x (coord i) ↔ x.testBit i = true := by
  rw [real,right_inv]
  exact and_iff_right_of_imp (fun hx => (bit_strip hm _ _).mp (sub_iff.mp h i hx))

theorem grid_adj (hm : m ≤ 4) {n : Nat} {p q : Cell} (hp : Inside m n p) (hq : Inside m n q) :
    Adj q p ↔ (idx p = idx q+1 ∨ idx q = idx p+1 ∨ idx p = idx q+5 ∨ idx q = idx p+5) := by
  simp only [Inside,Adj,idx] at *
  omega

theorem bit_near (hm : m ≤ 4) {n x : Nat} {p : Cell} (h : x ⊑ strip m n) (hi : Inside m n p) :
    (near x).testBit (idx p) = true ↔ Near (real m n x) p := by
  have get (i : Nat) (he : x.testBit i = true)
      (d : idx p = i+1 ∨ i = idx p+1 ∨ idx p = i+5 ∨ i = idx p+5) :
      Near (real m n x) p := by
    have cell := (real_coord hm h i).mpr he
    exact ⟨_,cell,(grid_adj hm hi cell.1).mpr (by rw [right_inv]; exact d)⟩
  simp only [near,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_shiftRight,
    Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]
  constructor
  · rintro (((⟨h1,h2⟩|h2)|⟨h1,h2⟩)|h2) <;> exact get _ h2 (by omega)
  · rintro ⟨q,⟨hq,hx⟩,adj⟩
    rcases (grid_adj hm hi hq).mp adj with e|e|e|e
    · exact .inl (.inl (.inl ⟨by omega,by rwa [show idx p-1=idx q by omega]⟩))
    · exact .inl (.inl (.inr (by rwa [show 1+idx p=idx q by omega])))
    · exact .inl (.inr ⟨by omega,by rwa [show idx p-5=idx q by omega]⟩)
    · exact .inr (by rwa [show 5+idx p=idx q by omega])

def color (m n x : Nat) : Pos :=
  ⟨diff (strip m n) (x ||| near x), diff (strip m n) x &&& near x⟩

theorem playable_bit (hm : m ≤ 4) {x n : Nat} {p : Cell} (h : x ⊑ strip m n) (hi : Inside m n p) :
    (color m n x).b.testBit (idx p) = true ↔ Playable m n (real m n x) p := by
  simp only [color,Nat.testBit_and,Bool.and_eq_true,bitdiff,inside_bit hm hi,
    bit_near hm h hi,Playable,real,hi,true_and]

theorem frontier_sub (m n x : Nat) : (color m n x).b ⊑ strip m n := by
  apply sub_iff.mpr
  intro i hi
  simp only [color,Nat.testBit_and,bitdiff,Bool.and_eq_true] at hi
  exact hi.1.1

theorem color_step {x s n : Nat} (h : Legal (color m n x).b s) :
    color m n (x ||| s) = (color m n x).act s 0 := by
  apply Pos.mk.injEq _ _ _ _ |>.mpr
  constructor <;> apply ext <;> intro i <;> have hh := sub_iff.mp h.2 i <;>
    simp only [color,Nat.or_zero,bitdiff,near_or,Nat.testBit_or,Nat.testBit_and,
      Bool.and_eq_true,Bool.or_eq_true] at hh ⊢ <;> grind

theorem mask_exists (m : Nat) (f : Nat → Prop) :
    ∃ s : Nat, ∀ i, s.testBit i = true ↔ i < m ∧ f i := by
  induction m with
  | zero => exact ⟨0,by simp⟩
  | succ m ih =>
    obtain ⟨s,hs⟩ := ih
    by_cases h : f m
    · refine ⟨s ||| (2^m),fun i => ?_⟩
      rw [Nat.testBit_or,Bool.or_eq_true,hs,Nat.testBit_two_pow,decide_eq_true_eq]
      grind
    · exact ⟨s,fun i => by rw [hs]; grind⟩

theorem step_forward (hm : m ≤ 4) {n x s : Nat} (h : x ⊑ strip m n) (hs : Legal (color m n x).b s) :
    Move m n (real m n x) (real m n (x ||| s)) ∧ (x ||| s) ⊑ strip m n := by
  have add (i : Nat) (hi : s.testBit i = true) :=
    sub_iff.mp (frontier_sub m n x) i (sub_iff.mp hs.2 i hi)
  refine ⟨⟨fun p hp => ⟨hp.1,by simp [Nat.testBit_or,hp.2]⟩,?_,?_⟩,sub_iff.mpr ?_⟩
  · have hn : ∃ i : Nat, s.testBit i = true := Classical.byContradiction
      fun bad => hs.1 (ez.mpr fun i hi => bad ⟨i,hi⟩)
    obtain ⟨i,hi⟩ := hn
    have hp := (bit_strip hm _ _).mp (add i hi)
    refine ⟨coord i,⟨hp,by simp [Nat.testBit_or,right_inv,hi]⟩,?_⟩
    exact ((playable_bit hm h hp).mp (by rw [right_inv]; exact sub_iff.mp hs.2 i hi)).2.1
  · intro p hp ha
    apply (playable_bit hm h hp.1).mp
    apply sub_iff.mp hs.2
    exact (Bool.or_eq_true_iff.mp ((Nat.testBit_or _ _ _).symm.trans hp.2)).resolve_left
      (fun hx => ha ⟨hp.1,hx⟩)
  · intro i hi
    rw [Nat.testBit_or,Bool.or_eq_true] at hi
    exact hi.elim (sub_iff.mp h i) (add i)

theorem step_back (hm : m ≤ 4) {n x : Nat} {y : State} (h : x ⊑ strip m n) (move : Move m n (real m n x) y) :
    ∃ s, Legal (color m n x).b s ∧ y = real m n (x ||| s) := by
  obtain ⟨s,hs⟩ := mask_exists (5*n) (fun i => y (coord i) ∧ ¬real m n x (coord i))
  have encode (p : Cell) (hp : Inside m n p) :
      s.testBit (idx p) = true ↔ y p ∧ ¬real m n x p := by
    rw [hs,inv hm hp,and_iff_right (by simp only [idx,Inside] at *; omega : idx p < 5*n)]
  refine ⟨s,⟨?_,sub_iff.mpr ?_⟩,?_⟩
  · obtain ⟨p,hy,hx⟩ := move.2.1
    exact fun h0 => ez.mp h0 _ ((encode p (move.2.2 p hy hx).1).mpr ⟨hy,hx⟩)
  · intro i hi
    obtain ⟨_,hy,hx⟩ := (hs i).mp hi
    have legal := move.2.2 _ hy hx
    have hh := (playable_bit hm h legal.1).mpr legal
    rwa [right_inv] at hh
  funext p
  apply propext
  by_cases hp : Inside m n p
  · rw [real,Nat.testBit_or,Bool.or_eq_true,encode p hp]
    have hm := move.1 p
    simp only [real,hp,true_and] at *
    grind
  · exact iff_of_false (fun hy => hp (move.valid (fun _ ha => ha.1) _ hy))
      (fun hy => hp hy.1)

theorem grid_iff (hm : m ≤ 4) {n x : Nat} (h : x ⊑ strip m n) :
    (color m n x).loss ↔ Losing m n (real m n x) := by
  constructor
  · intro hl
    apply Losing.intro
    intro y move
    obtain ⟨s,hs,rfl⟩ := step_back hm h move
    rcases outcome m n (real m n (x ||| s)) with bad | win
    · have hx := (grid_iff hm (step_forward hm h hs).2).mpr bad
      rw [color_step hs] at hx
      exact False.elim (Pos.stop hl s hs hx)
    exact win
  · intro hl
    apply Pos.mk_loss
    intro s hs hnext
    obtain ⟨move,sub⟩ := step_forward hm h hs
    rw [← color_step hs] at hnext
    exact ((grid_iff hm sub).mp hnext).exclusive (hl.respond move)
termination_by ((color m n x).w, (color m n x).b)
decreasing_by
  all_goals
    rw [color_step hs]
    simpa only [Pos.act,Nat.or_zero,W,B] using dec (color m n x).w hs

def start (m n : Nat) (p : Cell) : Pos := color m n (2^idx p)

theorem opening_iff (hm : m ≤ 4) {n : Nat} {p : Cell} (h : Inside m n p) :
    Opening m n p ↔ (start m n p).loss := by
  have hs : (2^idx p) ⊑ strip m n := by
    apply sub_iff.mpr
    intro i hi
    simp [Nat.testBit_two_pow] at hi
    subst i
    exact inside_bit hm h
  have hp : real m n (2^idx p) = (fun q => q = p) := by
    funext q
    apply propext
    simp only [real,Nat.testBit_two_pow,decide_eq_true_eq]
    constructor
    · rintro ⟨hq,eq⟩
      exact (inv hm hq).symm.trans (by rw [← eq,inv hm h])
    · rintro rfl
      exact ⟨h,rfl⟩
  rw [start, grid_iff hm hs, hp,Opening,and_iff_right h]

theorem start_add {p : Cell} {j : Nat}
    (h : (2^idx p ||| near (2^idx p)) < 2^(5*j)) (t : Nat) :
    start m (j+t) p = (start m j p).pad (5*j) (strip m t) := by
  have ee := high_bits h (strip m t)
  apply Pos.mk.injEq _ _ _ _ |>.mpr
  constructor <;> apply ext <;> intro i <;> have he := ez.mp ee i <;>
    simp only [start,color,strip_add,bitdiff,Nat.testBit_or,Nat.testBit_and,
      Bool.or_eq_true,Bool.and_eq_true] at he ⊢ <;> grind

end LinkStones.Four

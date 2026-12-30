import LinkStones.Geometry.Core

/-! A 5 by 7 window, numbered down columns. Bits are predicates,
not a bound on the number of stones that may be played together. -/
namespace LinkStones.Seven
open Geometry
set_option maxHeartbeats 2000000

def Has (m i : Nat) : Prop := m.testBit i = true
def sub (m n : Nat) : Bool := m &&& n == m
def diff (m n : Nat) := m ^^^ (m &&& n)
def full : Nat := 2^35-1
def first : Nat := 2^5-1
def top : Nat := 1108378657

theorem subset {m n : Nat} : sub m n ↔ ∀ i, Has m i → Has n i := by
  simp only [sub, beq_iff_eq, Has]
  constructor
  · intro h i hi
    have e := congrArg (fun x : Nat => x.testBit i) h
    simpa [hi] using e
  intro h
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  cases e : m.testBit i
  · rfl
  simp [h i e]

@[simp] theorem andH (m n i : Nat) : Has (m &&& n) i ↔ Has m i ∧ Has n i := by
  simp [Has]
@[simp] theorem orH (m n i : Nat) : Has (m ||| n) i ↔ Has m i ∨ Has n i := by
  simp [Has]
@[simp] theorem diffH (m n i : Nat) : Has (diff m n) i ↔ Has m i ∧ ¬Has n i := by
  unfold diff Has
  simp only [Nat.testBit_xor, Nat.testBit_and]
  cases m.testBit i <;> cases n.testBit i <;> decide
@[simp] theorem fullH (i : Nat) : Has full i ↔ i < 35 := by simp only [Has,full,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
@[simp] theorem firstH (i : Nat) : Has first i ↔ i < 5 := by simp only [Has,first,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]

def atCell (c i : Nat) : Cell := (i%5+1, c+i/5)
def edge (m : Nat) : Nat :=
  let v := m &&& full
  ((v <<< 5) ||| (v >>> 5) ||| (diff v (top <<< 4) <<< 1) |||
    (diff v top >>> 1)) &&& full

private theorem topH (i : Nat) (h : i < 35) : Has top i ↔ i%5 = 0 := by
  have e : ∀ j : Fin 35, top.testBit j.val = decide (j.val%5 = 0) := by decide
  simpa [Has] using congrArg (fun b => b = true) (e ⟨i,h⟩)

private theorem botH (i : Nat) (h : i < 35) : Has (top <<< 4) i ↔ i%5 = 4 := by
  have e : ∀ j : Fin 35, (top <<< 4).testBit j.val = decide (j.val%5 = 4) := by decide
  simpa [Has] using congrArg (fun b => b = true) (e ⟨i,h⟩)

theorem leftH (m k i : Nat) : Has (m <<< k) i ↔ k ≤ i ∧ Has m (i-k) := by
  simp [Has]
theorem rightH (m k i : Nat) : Has (m >>> k) i ↔ Has m (k+i) := by simp [Has]

theorem edgeH {c m i : Nat} (hi : i < 35) :
    Has (edge m) i ↔ ∃ j, j < 35 ∧ Has m j ∧ Adj (atCell c j) (atCell c i) := by
  simp only [edge,andH,orH,fullH,leftH,rightH,diffH,hi,and_true]
  unfold Adj atCell
  dsimp
  constructor
  · rintro (((⟨_,h,_⟩ | ⟨h,_⟩) | ⟨_,⟨h,hl⟩,hn⟩) | ⟨⟨h,hl⟩,hn⟩)
    · exact ⟨i-5,by omega,h,by omega⟩
    · exact ⟨5+i,by omega,h,by omega⟩
    · rw [← leftH, botH _ hl] at hn
      exact ⟨i-1,hl,h,by omega⟩
    · rw [topH _ hl] at hn
      exact ⟨1+i,hl,h,by omega⟩
  rintro ⟨j,hj,h,hrel⟩
  rcases hrel with ⟨_,h|h⟩ | ⟨_,h|h⟩
  · have e : j = i-5 := by omega
    subst j
    exact .inl (.inl (.inl ⟨by omega,by assumption,by omega⟩))
  · have e : j = 5+i := by omega
    subst j
    exact .inl (.inl (.inr ⟨by assumption,by omega⟩))
  · have e : j = i-1 := by omega
    subst j
    exact .inl (.inr ⟨by omega,⟨by assumption,hj⟩,by rw [← leftH, botH _ hj]; omega⟩)
  · have e : j = 1+i := by omega
    subst j
    exact .inr ⟨⟨by assumption,hj⟩,by rw [topH _ hj]; omega⟩

/-! Mode 0 permits an arbitrary extension to the left.
Other modes encode complete boards of width at most seven. -/
def width (k : Nat) := if k = 0 then 7 else k
def domain (k : Nat) := 2^(5 * width k) - 1
def safe (k : Nat) := if k = 0 then diff full first else full

structure Window (k c n : Nat) : Prop where
  hc : 1 ≤ c
  hn : n + 1 = c + width k
  hk : k ≤ 7
  fixed : k ≠ 0 → c = 1

variable {k c n i j : Nat}

theorem domainH : Has (domain k) i ↔ i < 5 * width k := by
  simp only [domain,Has,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
theorem Window.bound (h : Window k c n) (hi : Has (domain k) i) : i < 35 := by
  rw [domainH] at hi
  have := h.hk
  unfold width at hi
  split at hi <;> omega

theorem Window.inBoard (h : Window k c n) :
    Has (domain k) i ↔ Inside 5 n (atCell c i) := by
  rw [domainH]
  unfold Inside atCell
  dsimp
  have := h.hc
  have := h.hn
  omega

theorem atCell_inj (he : atCell c i = atCell c j) : i = j := by
  simp [atCell] at he
  omega

theorem Window.cover {p : Cell} (h : Window k c n) (hp : Inside 5 n p)
    (hl : c ≤ p.2) : ∃ j, Has (domain k) j ∧ atCell c j = p := by
  refine ⟨(p.2-c)*5+(p.1-1),?_⟩
  rw [h.inBoard]
  suffices he : atCell c ((p.2-c)*5+(p.1-1)) = p by exact ⟨by rw [he]; exact hp, he⟩
  unfold Inside at hp
  apply Prod.ext <;> simp only [atCell] <;> omega

theorem Window.neighbor {p : Cell} (h : Window k c n) (hs : Has (safe k) i)
    (hp : Inside 5 n p) (ha : Adj (atCell c i) p) :
    ∃ j, Has (domain k) j ∧ atCell c j = p := by
  apply h.cover hp
  by_cases e : k = 0
  · simp [safe,e] at hs
    unfold Adj atCell at ha
    dsimp at ha
    omega
  rw [h.fixed e]
  exact hp.2.2.1

end LinkStones.Seven

import LinkStones.Four.Induction
import LinkStones.Four.Grid

namespace LinkStones.Four
open Geometry

def cell (n : Nat) : Cell :=
  match n % 5 with
  | 0 => (1,2)
  | 1 => (1,3)
  | 2 => (2,4)
  | 3 => (1,2)
  | _ => (1,1)

theorem residue4 (u : Nat) (h : u%5 = 0) :
    Opening 4 (4+u) (1,1) := by
  apply (opening_iff (m:=4) (by decide) (by simp [Inside]; omega)).mpr
  rw [start_add (m:=4) (by decide)]
  have e := certified .r14f (2+u) (by
    change 0 < 2+u ∧ (2+u)%5 = 2%5
    omega)
  rw [Family.append] at e
  exact e

theorem residue0 (u : Nat) (h : u%5 = 0) :
    Opening 4 (5+u) (1,2) := by
  apply (opening_iff (m:=4) (by decide) (by simp [Inside]; omega)).mpr
  rw [start_add (m:=4) (by decide)]
  have e := certified .r24f (2+u) (by
    change 0 < 2+u ∧ (2+u)%5 = 2%5
    omega)
  rw [Family.append] at e
  exact e

theorem residue1 (u : Nat) (h : u%5 = 0) :
    Opening 4 (6+u) (1,3) := by
  apply (opening_iff (m:=4) (by decide) (by simp [Inside]; omega)).mpr
  rw [start_add (m:=4) (by decide)]
  have e := certified .r34f (2+u) (by
    change 0 < 2+u ∧ (2+u)%5 = 2%5
    omega)
  rw [Family.append] at e
  exact e

theorem residue2 (u : Nat) (h : u%5 = 0) :
    Opening 4 (7+u) (2,4) := by
  apply (opening_iff (m:=4) (by decide) (by simp [Inside]; omega)).mpr
  rw [start_add (m:=4) (by decide)]
  have e := certified .r45f (2+u) (by
    change 0 < 2+u ∧ (2+u)%5 = 2%5
    omega)
  rw [Family.append] at e
  exact e

theorem residue3 (u : Nat) (h : u%5 = 0) :
    Opening 4 (8+u) (1,2) := by
  apply (opening_iff (m:=4) (by decide) (by simp [Inside]; omega)).mpr
  rw [start_add (m:=4) (by decide)]
  have e := certified .r25f (5+u) (by
    change 0 < 5+u ∧ (5+u)%5 = 5%5
    omega)
  rw [Family.append] at e
  exact e

theorem table (n : Nat) (h : 3 ≤ n) : Opening 4 n (cell n) := by
  have h3 : n=3 ∨ n%5 = 0 ∨ n%5 = 1 ∨ n%5 = 2 ∨ (n%5 = 3 ∧ 8 ≤ n) ∨ n%5 = 4 := by omega
  unfold cell
  rcases h3 with rfl|h0|h1|h2|⟨h3,le⟩|h4
  · exact (opening_iff (m:=4) (by decide) (p:=(1,2)) (by unfold Inside; decide)).mpr board3_1_2
  · rw [h0]
    simpa only [show 5+(n-5)=n by omega] using residue0 (n-5) (by omega)
  · rw [h1]
    simpa only [show 6+(n-6)=n by omega] using residue1 (n-6) (by omega)
  · rw [h2]
    simpa only [show 7+(n-7)=n by omega] using residue2 (n-7) (by omega)
  · rw [h3]
    simpa only [show 8+(n-8)=n by omega] using residue3 (n-8) (by omega)
  · rw [h4]
    simpa only [show 4+(n-4)=n by omega] using residue4 (n-4) (by omega)

theorem restrict1 {p : Cell} (hp : Opening 4 1 p) : False := by
  obtain ⟨r,c⟩ := p
  have hi := hp.1
  have hs := (opening_iff (m:=4) (by decide) hi).mp hp
  simp only [Inside] at hi
  have hc : c = 1 := by omega
  have hr : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
  rcases hc with rfl <;> rcases hr with rfl|rfl|rfl|rfl
  · exact board1_1_1 hs
  · exact board1_2_1 hs
  · exact board1_3_1 hs
  · exact board1_4_1 hs

theorem restrict2 {p : Cell} (hp : Opening 4 2 p) : False := by
  obtain ⟨r,c⟩ := p
  have hi := hp.1
  have hs := (opening_iff (m:=4) (by decide) hi).mp hp
  simp only [Inside] at hi
  have hc : c = 1 ∨ c = 2 := by omega
  have hr : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
  rcases hc with rfl|rfl <;> rcases hr with rfl|rfl|rfl|rfl
  · exact board2_1_1 hs
  · exact board2_2_1 hs
  · exact board2_3_1 hs
  · exact board2_4_1 hs
  · exact board2_1_2 hs
  · exact board2_2_2 hs
  · exact board2_3_2 hs
  · exact board2_4_2 hs

theorem restrict3 {p : Cell} (hp : Opening 4 3 p) : p.2 = 2 := by
  obtain ⟨r,c⟩ := p
  have hi := hp.1
  have hs := (opening_iff (m:=4) (by decide) hi).mp hp
  simp only [Inside] at hi
  apply Classical.byContradiction
  intro bad
  dsimp only at bad
  have hc : c = 1 ∨ c = 3 := by omega
  have hr : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
  rcases hc with rfl|rfl <;> rcases hr with rfl|rfl|rfl|rfl
  · exact board3_1_1 hs
  · exact board3_2_1 hs
  · exact board3_3_1 hs
  · exact board3_4_1 hs
  · exact board3_1_3 hs
  · exact board3_2_3 hs
  · exact board3_3_3 hs
  · exact board3_4_3 hs

theorem restrict6 {p : Cell} (hp : Opening 4 6 p) : p.2 ≠ 2 := by
  obtain ⟨r,c⟩ := p
  have hi := hp.1
  have hs := (opening_iff (m:=4) (by decide) hi).mp hp
  simp only [Inside] at hi
  apply Classical.byContradiction
  intro bad
  dsimp only at bad
  have hc : c = 2 := by omega
  have hr : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
  rcases hc with rfl <;> rcases hr with rfl|rfl|rfl|rfl
  · exact board6_1_2 hs
  · exact board6_2_2 hs
  · exact board6_3_2 hs
  · exact board6_4_2 hs

theorem restrict7 {p : Cell} (hp : Opening 4 7 p) : 4 ≤ p.2 := by
  obtain ⟨r,c⟩ := p
  have hi := hp.1
  have hs := (opening_iff (m:=4) (by decide) hi).mp hp
  simp only [Inside] at hi
  apply Classical.byContradiction
  intro bad
  dsimp only at bad
  have hc : c = 1 ∨ c = 2 ∨ c = 3 := by omega
  have hr : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
  rcases hc with rfl|rfl|rfl <;> rcases hr with rfl|rfl|rfl|rfl
  · exact board7_1_1 hs
  · exact board7_2_1 hs
  · exact board7_3_1 hs
  · exact board7_4_1 hs
  · exact board7_1_2 hs
  · exact board7_2_2 hs
  · exact board7_3_2 hs
  · exact board7_4_2 hs
  · exact board7_1_3 hs
  · exact board7_2_3 hs
  · exact board7_3_3 hs
  · exact board7_4_3 hs

theorem second (n : Nat) (hn : n = 1 ∨ n = 2) (p : Cell) (hp : Inside 4 n p) :
    Winning 4 n (fun q => q = p) := by
  apply (outcome _ _ _).resolve_left
  intro l
  rcases hn with rfl|rfl
  · exact restrict1 ⟨hp,l⟩
  · exact restrict2 ⟨hp,l⟩

theorem winner (n : Nat) (hn : 0 < n) : (∃ p, Opening 4 n p) ↔ 3 ≤ n := by
  constructor
  · rintro ⟨p,hp⟩
    by_cases h : 3 ≤ n
    · exact h
    exact False.elim (hp.2.exclusive (second n (by omega) p hp.1))
  exact fun h => ⟨_,table n h⟩

theorem column_bound (k : Nat) :
    (∀ n, 3 ≤ n → ∃ p, Opening 4 n p ∧ p.2 ≤ k) ↔ 4 ≤ k := by
  constructor
  · intro h
    obtain ⟨_,hp,hk⟩ := h 7 (by decide)
    exact Nat.le_trans (restrict7 hp) hk
  intro hk n hn
  refine ⟨_,table n hn,?_⟩
  unfold cell
  split <;> simp <;> omega

def Rule (p : Nat) (f : Nat → Cell) :=
  (∀ n, 3 ≤ n → Opening 4 n (f n)) ∧ ∀ n, 3 ≤ n → f (n+p) = f n

theorem period_five : Rule 5 cell := by
  refine ⟨table,fun n _ => ?_⟩
  unfold cell
  rw [show (n+5)%5=n%5 by omega]

/-- Even if only the column is periodic, no smaller period works. -/
theorem least_period {p : Nat} (hp : 0 < p) (f : Nat → Cell)
    (win : ∀ n, 3 ≤ n → Opening 4 n (f n))
    (cycle : ∀ n, 3 ≤ n → (f (n+p)).2 = (f n).2) : 5 ≤ p := by
  have a := restrict3 (win 3 (by decide))
  have b := restrict6 (win 6 (by decide))
  have c := restrict7 (win 7 (by decide))
  have e : p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ 5 ≤ p := by omega
  rcases e with rfl|rfl|rfl|rfl|ge
  · have h1 := cycle 3 (by decide)
    have h2 := cycle 4 (by decide)
    have h3 := cycle 5 (by decide)
    exact False.elim (b (h3.trans (h2.trans (h1.trans a))))
  · have h1 := cycle 3 (by decide)
    have h2 := cycle 5 (by decide)
    exact False.elim (Nat.not_le_of_lt (by decide : 2 < 4) ((h2.trans (h1.trans a)) ▸ c : 4 ≤ 2))
  · exact False.elim (b ((cycle 3 (by decide)).trans a))
  · have eq : (f 7).2 = 2 := (cycle 3 (by decide)).trans a
    omega
  exact ge

end LinkStones.Four

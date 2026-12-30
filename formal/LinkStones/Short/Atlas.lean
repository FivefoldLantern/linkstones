import LinkStones.Four.Grid
import LinkStones.Short.Results
import LinkStones.Short.AtlasProofs
import LinkStones.Short.AtlasSymmetry

namespace LinkStones.Four.Atlas
open Geometry

/-- Complete winning-opening lists on the first seven strips. Coordinates
are (row, column), numbered from one. -/
def cells : Nat → List Cell
  | 3 => [(1,2),(4,2)]
  | 4 => [(1,1),(1,2),(1,3),(1,4),(2,1),(2,2),(2,3),(2,4),
          (3,1),(3,2),(3,3),(3,4),(4,1),(4,2),(4,3),(4,4)]
  | 5 => [(1,2),(1,4),(2,3),(3,3),(4,2),(4,4)]
  | 6 => [(1,3),(1,4),(2,3),(2,4),(3,3),(3,4),(4,3),(4,4)]
  | 7 => [(1,4),(2,4),(3,4),(4,4)]
  | _ => []

theorem lengths : [1,2,3,4,5,6,7].map (fun n => (cells n).length) = [0,0,2,16,6,8,4] := by
  decide

private theorem sizes (n : Nat) (hn : 1 ≤ n) (le : n ≤ 7) :
    n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega

theorem nodup (n : Nat) (hn : 1 ≤ n) (le : n ≤ 7) : (cells n).Nodup := by
  rcases sizes n hn le with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

private theorem listed_inside (n : Nat) (hn : 1 ≤ n) (le : n ≤ 7)
    (p : Cell) (mem : p ∈ cells n) : Inside 4 n p := by
  have h : ∀ q ∈ cells n, 1 ≤ q.1 ∧ q.1 ≤ 4 ∧ 1 ≤ q.2 ∧ q.2 ≤ n := by
    rcases sizes n hn le with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  exact h p mem

private theorem width1 (p : Cell) (hi : Inside 4 1 p) :
    Opening 4 1 p ↔ p ∈ cells 1 := by
  rcases p with ⟨r,c⟩
  simp only [Inside] at hi
  have rows : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
  have cols : c = 1 := by omega
  rcases rows with rfl|rfl|rfl|rfl <;> rcases cols with rfl
  · apply Iff.trans (opening_iff (m:=4) (by decide) (by simp [Inside]))
    exact iff_of_false board1_1_1 (by decide)
  · apply Iff.trans (opening_iff (m:=4) (by decide) (by simp [Inside]))
    exact iff_of_false board1_2_1 (by decide)
  · apply Iff.trans (symmetry true (by simp [Inside]))
    apply Iff.trans (opening_iff (m:=4) (by decide) (by simp [Inside]))
    exact iff_of_false board1_2_1 (by decide)
  · apply Iff.trans (symmetry true (by simp [Inside]))
    apply Iff.trans (opening_iff (m:=4) (by decide) (by simp [Inside]))
    exact iff_of_false board1_1_1 (by decide)

private theorem width2 (p : Cell) (hi : Inside 4 2 p) :
    Opening 4 2 p ↔ p ∈ cells 2 := by
  rcases p with ⟨r,c⟩
  simp only [Inside] at hi
  have rows : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
  have cols : c = 1 ∨ c = 2 := by omega
  rcases rows with rfl|rfl|rfl|rfl <;> rcases cols with rfl|rfl
  · apply Iff.trans (opening_iff (m:=4) (by decide) (by simp [Inside]))
    exact iff_of_false board2_1_1 (by decide)
  · apply Iff.trans (symmetry false (by simp [Inside]))
    apply Iff.trans (opening_iff (m:=4) (by decide) (by simp [Inside]))
    exact iff_of_false board2_1_1 (by decide)
  · apply Iff.trans (opening_iff (m:=4) (by decide) (by simp [Inside]))
    exact iff_of_false board2_2_1 (by decide)
  · apply Iff.trans (symmetry false (by simp [Inside]))
    apply Iff.trans (opening_iff (m:=4) (by decide) (by simp [Inside]))
    exact iff_of_false board2_2_1 (by decide)
  · apply Iff.trans (symmetry true (by simp [Inside]))
    apply Iff.trans (opening_iff (m:=4) (by decide) (by simp [Inside]))
    exact iff_of_false board2_2_1 (by decide)
  · apply Iff.trans (symmetry true (by simp [Inside]))
    apply Iff.trans (symmetry false (by simp [Inside]))
    apply Iff.trans (opening_iff (m:=4) (by decide) (by simp [Inside]))
    exact iff_of_false board2_2_1 (by decide)
  · apply Iff.trans (symmetry true (by simp [Inside]))
    apply Iff.trans (opening_iff (m:=4) (by decide) (by simp [Inside]))
    exact iff_of_false board2_1_1 (by decide)
  · apply Iff.trans (symmetry true (by simp [Inside]))
    apply Iff.trans (symmetry false (by simp [Inside]))
    apply Iff.trans (opening_iff (m:=4) (by decide) (by simp [Inside]))
    exact iff_of_false board2_1_1 (by decide)

private theorem width3 (p : Cell) (hi : Inside 4 3 p) :
    Opening 4 3 p ↔ p ∈ cells 3 := by
  rcases p with ⟨r,c⟩
  simp only [Inside] at hi
  have rows : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
  have cols : c = 1 ∨ c = 2 ∨ c = 3 := by omega
  rcases rows with rfl|rfl|rfl|rfl <;> rcases cols with rfl|rfl|rfl
  · apply Iff.trans (opening_iff (m:=4) (by decide) (by simp [Inside]))
    exact iff_of_false board3_1_1 (by decide)
  · apply Iff.trans (opening_iff (m:=4) (by decide) (by simp [Inside]))
    exact iff_of_true board3_1_2 (by decide)
  · apply Iff.trans (symmetry false (by simp [Inside]))
    apply Iff.trans (opening_iff (m:=4) (by decide) (by simp [Inside]))
    exact iff_of_false board3_1_1 (by decide)
  · apply Iff.trans (opening_iff (m:=4) (by decide) (by simp [Inside]))
    exact iff_of_false board3_2_1 (by decide)
  · apply Iff.trans (opening_iff (m:=4) (by decide) (by simp [Inside]))
    exact iff_of_false board3_2_2 (by decide)
  · apply Iff.trans (symmetry false (by simp [Inside]))
    apply Iff.trans (opening_iff (m:=4) (by decide) (by simp [Inside]))
    exact iff_of_false board3_2_1 (by decide)
  · apply Iff.trans (symmetry true (by simp [Inside]))
    apply Iff.trans (opening_iff (m:=4) (by decide) (by simp [Inside]))
    exact iff_of_false board3_2_1 (by decide)
  · apply Iff.trans (symmetry true (by simp [Inside]))
    apply Iff.trans (opening_iff (m:=4) (by decide) (by simp [Inside]))
    exact iff_of_false board3_2_2 (by decide)
  · apply Iff.trans (symmetry true (by simp [Inside]))
    apply Iff.trans (symmetry false (by simp [Inside]))
    apply Iff.trans (opening_iff (m:=4) (by decide) (by simp [Inside]))
    exact iff_of_false board3_2_1 (by decide)
  · apply Iff.trans (symmetry true (by simp [Inside]))
    apply Iff.trans (opening_iff (m:=4) (by decide) (by simp [Inside]))
    exact iff_of_false board3_1_1 (by decide)
  · apply Iff.trans (symmetry true (by simp [Inside]))
    apply Iff.trans (opening_iff (m:=4) (by decide) (by simp [Inside]))
    exact iff_of_true board3_1_2 (by decide)
  · apply Iff.trans (symmetry true (by simp [Inside]))
    apply Iff.trans (symmetry false (by simp [Inside]))
    apply Iff.trans (opening_iff (m:=4) (by decide) (by simp [Inside]))
    exact iff_of_false board3_1_1 (by decide)

private theorem width4 (p : Cell) (hi : Inside 4 4 p) :
    Opening 4 4 p ↔ p ∈ cells 4 := by
  rcases p with ⟨r,c⟩
  simp only [Inside] at hi
  have rows : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
  have cols : c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 := by omega
  rcases rows with rfl|rfl|rfl|rfl <;> rcases cols with rfl|rfl|rfl|rfl
  · apply Iff.trans (opening_iff (m:=4) (by decide) (by simp [Inside]))
    exact iff_of_true board4_1_1 (by decide)
  · apply Iff.trans (opening_iff (m:=4) (by decide) (by simp [Inside]))
    exact iff_of_true board4_1_2 (by decide)
  · apply Iff.trans (symmetry false (by simp [Inside]))
    apply Iff.trans (opening_iff (m:=4) (by decide) (by simp [Inside]))
    exact iff_of_true board4_1_2 (by decide)
  · apply Iff.trans (symmetry false (by simp [Inside]))
    apply Iff.trans (opening_iff (m:=4) (by decide) (by simp [Inside]))
    exact iff_of_true board4_1_1 (by decide)
  · apply Iff.trans (opening_iff (m:=4) (by decide) (by simp [Inside]))
    exact iff_of_true board4_2_1 (by decide)
  · apply Iff.trans (opening_iff (m:=4) (by decide) (by simp [Inside]))
    exact iff_of_true board4_2_2 (by decide)
  · apply Iff.trans (symmetry false (by simp [Inside]))
    apply Iff.trans (opening_iff (m:=4) (by decide) (by simp [Inside]))
    exact iff_of_true board4_2_2 (by decide)
  · apply Iff.trans (symmetry false (by simp [Inside]))
    apply Iff.trans (opening_iff (m:=4) (by decide) (by simp [Inside]))
    exact iff_of_true board4_2_1 (by decide)
  · apply Iff.trans (symmetry true (by simp [Inside]))
    apply Iff.trans (opening_iff (m:=4) (by decide) (by simp [Inside]))
    exact iff_of_true board4_2_1 (by decide)
  · apply Iff.trans (symmetry true (by simp [Inside]))
    apply Iff.trans (opening_iff (m:=4) (by decide) (by simp [Inside]))
    exact iff_of_true board4_2_2 (by decide)
  · apply Iff.trans (symmetry true (by simp [Inside]))
    apply Iff.trans (symmetry false (by simp [Inside]))
    apply Iff.trans (opening_iff (m:=4) (by decide) (by simp [Inside]))
    exact iff_of_true board4_2_2 (by decide)
  · apply Iff.trans (symmetry true (by simp [Inside]))
    apply Iff.trans (symmetry false (by simp [Inside]))
    apply Iff.trans (opening_iff (m:=4) (by decide) (by simp [Inside]))
    exact iff_of_true board4_2_1 (by decide)
  · apply Iff.trans (symmetry true (by simp [Inside]))
    apply Iff.trans (opening_iff (m:=4) (by decide) (by simp [Inside]))
    exact iff_of_true board4_1_1 (by decide)
  · apply Iff.trans (symmetry true (by simp [Inside]))
    apply Iff.trans (opening_iff (m:=4) (by decide) (by simp [Inside]))
    exact iff_of_true board4_1_2 (by decide)
  · apply Iff.trans (symmetry true (by simp [Inside]))
    apply Iff.trans (symmetry false (by simp [Inside]))
    apply Iff.trans (opening_iff (m:=4) (by decide) (by simp [Inside]))
    exact iff_of_true board4_1_2 (by decide)
  · apply Iff.trans (symmetry true (by simp [Inside]))
    apply Iff.trans (symmetry false (by simp [Inside]))
    apply Iff.trans (opening_iff (m:=4) (by decide) (by simp [Inside]))
    exact iff_of_true board4_1_1 (by decide)

private theorem width5 (p : Cell) (hi : Inside 4 5 p) :
    Opening 4 5 p ↔ p ∈ cells 5 := by
  rcases p with ⟨r,c⟩
  simp only [Inside] at hi
  have rows : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
  have cols : c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 := by omega
  rcases rows with rfl|rfl|rfl|rfl <;> rcases cols with rfl|rfl|rfl|rfl|rfl
  · apply Iff.trans (opening_iff (m:=4) (by decide) (by simp [Inside]))
    exact iff_of_false board5_1_1 (by decide)
  · apply Iff.trans (opening_iff (m:=4) (by decide) (by simp [Inside]))
    exact iff_of_true board5_1_2 (by decide)
  · apply Iff.trans (opening_iff (m:=4) (by decide) (by simp [Inside]))
    exact iff_of_false board5_1_3 (by decide)
  · apply Iff.trans (symmetry false (by simp [Inside]))
    apply Iff.trans (opening_iff (m:=4) (by decide) (by simp [Inside]))
    exact iff_of_true board5_1_2 (by decide)
  · apply Iff.trans (symmetry false (by simp [Inside]))
    apply Iff.trans (opening_iff (m:=4) (by decide) (by simp [Inside]))
    exact iff_of_false board5_1_1 (by decide)
  · apply Iff.trans (opening_iff (m:=4) (by decide) (by simp [Inside]))
    exact iff_of_false board5_2_1 (by decide)
  · apply Iff.trans (opening_iff (m:=4) (by decide) (by simp [Inside]))
    exact iff_of_false board5_2_2 (by decide)
  · apply Iff.trans (opening_iff (m:=4) (by decide) (by simp [Inside]))
    exact iff_of_true board5_2_3 (by decide)
  · apply Iff.trans (symmetry false (by simp [Inside]))
    apply Iff.trans (opening_iff (m:=4) (by decide) (by simp [Inside]))
    exact iff_of_false board5_2_2 (by decide)
  · apply Iff.trans (symmetry false (by simp [Inside]))
    apply Iff.trans (opening_iff (m:=4) (by decide) (by simp [Inside]))
    exact iff_of_false board5_2_1 (by decide)
  · apply Iff.trans (symmetry true (by simp [Inside]))
    apply Iff.trans (opening_iff (m:=4) (by decide) (by simp [Inside]))
    exact iff_of_false board5_2_1 (by decide)
  · apply Iff.trans (symmetry true (by simp [Inside]))
    apply Iff.trans (opening_iff (m:=4) (by decide) (by simp [Inside]))
    exact iff_of_false board5_2_2 (by decide)
  · apply Iff.trans (symmetry true (by simp [Inside]))
    apply Iff.trans (opening_iff (m:=4) (by decide) (by simp [Inside]))
    exact iff_of_true board5_2_3 (by decide)
  · apply Iff.trans (symmetry true (by simp [Inside]))
    apply Iff.trans (symmetry false (by simp [Inside]))
    apply Iff.trans (opening_iff (m:=4) (by decide) (by simp [Inside]))
    exact iff_of_false board5_2_2 (by decide)
  · apply Iff.trans (symmetry true (by simp [Inside]))
    apply Iff.trans (symmetry false (by simp [Inside]))
    apply Iff.trans (opening_iff (m:=4) (by decide) (by simp [Inside]))
    exact iff_of_false board5_2_1 (by decide)
  · apply Iff.trans (symmetry true (by simp [Inside]))
    apply Iff.trans (opening_iff (m:=4) (by decide) (by simp [Inside]))
    exact iff_of_false board5_1_1 (by decide)
  · apply Iff.trans (symmetry true (by simp [Inside]))
    apply Iff.trans (opening_iff (m:=4) (by decide) (by simp [Inside]))
    exact iff_of_true board5_1_2 (by decide)
  · apply Iff.trans (symmetry true (by simp [Inside]))
    apply Iff.trans (opening_iff (m:=4) (by decide) (by simp [Inside]))
    exact iff_of_false board5_1_3 (by decide)
  · apply Iff.trans (symmetry true (by simp [Inside]))
    apply Iff.trans (symmetry false (by simp [Inside]))
    apply Iff.trans (opening_iff (m:=4) (by decide) (by simp [Inside]))
    exact iff_of_true board5_1_2 (by decide)
  · apply Iff.trans (symmetry true (by simp [Inside]))
    apply Iff.trans (symmetry false (by simp [Inside]))
    apply Iff.trans (opening_iff (m:=4) (by decide) (by simp [Inside]))
    exact iff_of_false board5_1_1 (by decide)

private theorem width6 (p : Cell) (hi : Inside 4 6 p) :
    Opening 4 6 p ↔ p ∈ cells 6 := by
  rcases p with ⟨r,c⟩
  simp only [Inside] at hi
  have rows : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
  have cols : c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 := by omega
  rcases rows with rfl|rfl|rfl|rfl <;> rcases cols with rfl|rfl|rfl|rfl|rfl|rfl
  · apply Iff.trans (opening_iff (m:=4) (by decide) (by simp [Inside]))
    exact iff_of_false board6_1_1 (by decide)
  · apply Iff.trans (opening_iff (m:=4) (by decide) (by simp [Inside]))
    exact iff_of_false board6_1_2 (by decide)
  · apply Iff.trans (opening_iff (m:=4) (by decide) (by simp [Inside]))
    exact iff_of_true board6_1_3 (by decide)
  · apply Iff.trans (symmetry false (by simp [Inside]))
    apply Iff.trans (opening_iff (m:=4) (by decide) (by simp [Inside]))
    exact iff_of_true board6_1_3 (by decide)
  · apply Iff.trans (symmetry false (by simp [Inside]))
    apply Iff.trans (opening_iff (m:=4) (by decide) (by simp [Inside]))
    exact iff_of_false board6_1_2 (by decide)
  · apply Iff.trans (symmetry false (by simp [Inside]))
    apply Iff.trans (opening_iff (m:=4) (by decide) (by simp [Inside]))
    exact iff_of_false board6_1_1 (by decide)
  · apply Iff.trans (opening_iff (m:=4) (by decide) (by simp [Inside]))
    exact iff_of_false board6_2_1 (by decide)
  · apply Iff.trans (opening_iff (m:=4) (by decide) (by simp [Inside]))
    exact iff_of_false board6_2_2 (by decide)
  · apply Iff.trans (opening_iff (m:=4) (by decide) (by simp [Inside]))
    exact iff_of_true board6_2_3 (by decide)
  · apply Iff.trans (symmetry false (by simp [Inside]))
    apply Iff.trans (opening_iff (m:=4) (by decide) (by simp [Inside]))
    exact iff_of_true board6_2_3 (by decide)
  · apply Iff.trans (symmetry false (by simp [Inside]))
    apply Iff.trans (opening_iff (m:=4) (by decide) (by simp [Inside]))
    exact iff_of_false board6_2_2 (by decide)
  · apply Iff.trans (symmetry false (by simp [Inside]))
    apply Iff.trans (opening_iff (m:=4) (by decide) (by simp [Inside]))
    exact iff_of_false board6_2_1 (by decide)
  · apply Iff.trans (symmetry true (by simp [Inside]))
    apply Iff.trans (opening_iff (m:=4) (by decide) (by simp [Inside]))
    exact iff_of_false board6_2_1 (by decide)
  · apply Iff.trans (symmetry true (by simp [Inside]))
    apply Iff.trans (opening_iff (m:=4) (by decide) (by simp [Inside]))
    exact iff_of_false board6_2_2 (by decide)
  · apply Iff.trans (symmetry true (by simp [Inside]))
    apply Iff.trans (opening_iff (m:=4) (by decide) (by simp [Inside]))
    exact iff_of_true board6_2_3 (by decide)
  · apply Iff.trans (symmetry true (by simp [Inside]))
    apply Iff.trans (symmetry false (by simp [Inside]))
    apply Iff.trans (opening_iff (m:=4) (by decide) (by simp [Inside]))
    exact iff_of_true board6_2_3 (by decide)
  · apply Iff.trans (symmetry true (by simp [Inside]))
    apply Iff.trans (symmetry false (by simp [Inside]))
    apply Iff.trans (opening_iff (m:=4) (by decide) (by simp [Inside]))
    exact iff_of_false board6_2_2 (by decide)
  · apply Iff.trans (symmetry true (by simp [Inside]))
    apply Iff.trans (symmetry false (by simp [Inside]))
    apply Iff.trans (opening_iff (m:=4) (by decide) (by simp [Inside]))
    exact iff_of_false board6_2_1 (by decide)
  · apply Iff.trans (symmetry true (by simp [Inside]))
    apply Iff.trans (opening_iff (m:=4) (by decide) (by simp [Inside]))
    exact iff_of_false board6_1_1 (by decide)
  · apply Iff.trans (symmetry true (by simp [Inside]))
    apply Iff.trans (opening_iff (m:=4) (by decide) (by simp [Inside]))
    exact iff_of_false board6_1_2 (by decide)
  · apply Iff.trans (symmetry true (by simp [Inside]))
    apply Iff.trans (opening_iff (m:=4) (by decide) (by simp [Inside]))
    exact iff_of_true board6_1_3 (by decide)
  · apply Iff.trans (symmetry true (by simp [Inside]))
    apply Iff.trans (symmetry false (by simp [Inside]))
    apply Iff.trans (opening_iff (m:=4) (by decide) (by simp [Inside]))
    exact iff_of_true board6_1_3 (by decide)
  · apply Iff.trans (symmetry true (by simp [Inside]))
    apply Iff.trans (symmetry false (by simp [Inside]))
    apply Iff.trans (opening_iff (m:=4) (by decide) (by simp [Inside]))
    exact iff_of_false board6_1_2 (by decide)
  · apply Iff.trans (symmetry true (by simp [Inside]))
    apply Iff.trans (symmetry false (by simp [Inside]))
    apply Iff.trans (opening_iff (m:=4) (by decide) (by simp [Inside]))
    exact iff_of_false board6_1_1 (by decide)

private theorem width7 (p : Cell) (hi : Inside 4 7 p) :
    Opening 4 7 p ↔ p ∈ cells 7 := by
  rcases p with ⟨r,c⟩
  simp only [Inside] at hi
  have rows : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
  have cols : c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 := by omega
  rcases rows with rfl|rfl|rfl|rfl <;> rcases cols with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply Iff.trans (opening_iff (m:=4) (by decide) (by simp [Inside]))
    exact iff_of_false board7_1_1 (by decide)
  · apply Iff.trans (opening_iff (m:=4) (by decide) (by simp [Inside]))
    exact iff_of_false board7_1_2 (by decide)
  · apply Iff.trans (opening_iff (m:=4) (by decide) (by simp [Inside]))
    exact iff_of_false board7_1_3 (by decide)
  · apply Iff.trans (opening_iff (m:=4) (by decide) (by simp [Inside]))
    exact iff_of_true board7_1_4 (by decide)
  · apply Iff.trans (symmetry false (by simp [Inside]))
    apply Iff.trans (opening_iff (m:=4) (by decide) (by simp [Inside]))
    exact iff_of_false board7_1_3 (by decide)
  · apply Iff.trans (symmetry false (by simp [Inside]))
    apply Iff.trans (opening_iff (m:=4) (by decide) (by simp [Inside]))
    exact iff_of_false board7_1_2 (by decide)
  · apply Iff.trans (symmetry false (by simp [Inside]))
    apply Iff.trans (opening_iff (m:=4) (by decide) (by simp [Inside]))
    exact iff_of_false board7_1_1 (by decide)
  · apply Iff.trans (opening_iff (m:=4) (by decide) (by simp [Inside]))
    exact iff_of_false board7_2_1 (by decide)
  · apply Iff.trans (opening_iff (m:=4) (by decide) (by simp [Inside]))
    exact iff_of_false board7_2_2 (by decide)
  · apply Iff.trans (opening_iff (m:=4) (by decide) (by simp [Inside]))
    exact iff_of_false board7_2_3 (by decide)
  · apply Iff.trans (opening_iff (m:=4) (by decide) (by simp [Inside]))
    exact iff_of_true board7_2_4 (by decide)
  · apply Iff.trans (symmetry false (by simp [Inside]))
    apply Iff.trans (opening_iff (m:=4) (by decide) (by simp [Inside]))
    exact iff_of_false board7_2_3 (by decide)
  · apply Iff.trans (symmetry false (by simp [Inside]))
    apply Iff.trans (opening_iff (m:=4) (by decide) (by simp [Inside]))
    exact iff_of_false board7_2_2 (by decide)
  · apply Iff.trans (symmetry false (by simp [Inside]))
    apply Iff.trans (opening_iff (m:=4) (by decide) (by simp [Inside]))
    exact iff_of_false board7_2_1 (by decide)
  · apply Iff.trans (symmetry true (by simp [Inside]))
    apply Iff.trans (opening_iff (m:=4) (by decide) (by simp [Inside]))
    exact iff_of_false board7_2_1 (by decide)
  · apply Iff.trans (symmetry true (by simp [Inside]))
    apply Iff.trans (opening_iff (m:=4) (by decide) (by simp [Inside]))
    exact iff_of_false board7_2_2 (by decide)
  · apply Iff.trans (symmetry true (by simp [Inside]))
    apply Iff.trans (opening_iff (m:=4) (by decide) (by simp [Inside]))
    exact iff_of_false board7_2_3 (by decide)
  · apply Iff.trans (symmetry true (by simp [Inside]))
    apply Iff.trans (opening_iff (m:=4) (by decide) (by simp [Inside]))
    exact iff_of_true board7_2_4 (by decide)
  · apply Iff.trans (symmetry true (by simp [Inside]))
    apply Iff.trans (symmetry false (by simp [Inside]))
    apply Iff.trans (opening_iff (m:=4) (by decide) (by simp [Inside]))
    exact iff_of_false board7_2_3 (by decide)
  · apply Iff.trans (symmetry true (by simp [Inside]))
    apply Iff.trans (symmetry false (by simp [Inside]))
    apply Iff.trans (opening_iff (m:=4) (by decide) (by simp [Inside]))
    exact iff_of_false board7_2_2 (by decide)
  · apply Iff.trans (symmetry true (by simp [Inside]))
    apply Iff.trans (symmetry false (by simp [Inside]))
    apply Iff.trans (opening_iff (m:=4) (by decide) (by simp [Inside]))
    exact iff_of_false board7_2_1 (by decide)
  · apply Iff.trans (symmetry true (by simp [Inside]))
    apply Iff.trans (opening_iff (m:=4) (by decide) (by simp [Inside]))
    exact iff_of_false board7_1_1 (by decide)
  · apply Iff.trans (symmetry true (by simp [Inside]))
    apply Iff.trans (opening_iff (m:=4) (by decide) (by simp [Inside]))
    exact iff_of_false board7_1_2 (by decide)
  · apply Iff.trans (symmetry true (by simp [Inside]))
    apply Iff.trans (opening_iff (m:=4) (by decide) (by simp [Inside]))
    exact iff_of_false board7_1_3 (by decide)
  · apply Iff.trans (symmetry true (by simp [Inside]))
    apply Iff.trans (opening_iff (m:=4) (by decide) (by simp [Inside]))
    exact iff_of_true board7_1_4 (by decide)
  · apply Iff.trans (symmetry true (by simp [Inside]))
    apply Iff.trans (symmetry false (by simp [Inside]))
    apply Iff.trans (opening_iff (m:=4) (by decide) (by simp [Inside]))
    exact iff_of_false board7_1_3 (by decide)
  · apply Iff.trans (symmetry true (by simp [Inside]))
    apply Iff.trans (symmetry false (by simp [Inside]))
    apply Iff.trans (opening_iff (m:=4) (by decide) (by simp [Inside]))
    exact iff_of_false board7_1_2 (by decide)
  · apply Iff.trans (symmetry true (by simp [Inside]))
    apply Iff.trans (symmetry false (by simp [Inside]))
    apply Iff.trans (opening_iff (m:=4) (by decide) (by simp [Inside]))
    exact iff_of_false board7_1_1 (by decide)

/-- Equivalence even for pairs outside the board. -/
theorem exact_list (n : Nat) (hn : 1 ≤ n) (le : n ≤ 7) (p : Cell) :
    Opening 4 n p ↔ p ∈ cells n := by
  by_cases hi : Inside 4 n p
  · rcases sizes n hn le with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact width1 p hi
    · exact width2 p hi
    · exact width3 p hi
    · exact width4 p hi
    · exact width5 p hi
    · exact width6 p hi
    · exact width7 p hi
  exact iff_of_false (fun h => hi h.1) (fun h => hi (listed_inside n hn le p h))

end LinkStones.Four.Atlas

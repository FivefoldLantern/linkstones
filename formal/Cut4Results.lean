import Cut4Part0
import Cut4Part1
import Cut4Part2
import Cut4Part3
import Cut4Part4
import Cut4Part5
import Cut4Part6

namespace LinkStones.Interface
set_option maxHeartbeats 0
set_option maxRecDepth 45000
set_option Elab.async false
def bound4 := 733

/-- A replacement is the deletion Z or a smaller decorated word.
Lengths are numbers of cells, and the port is in the top row
of the final column. -/
structure Word where
  len : Nat
  w : Nat
  b : Nat
  row : Nat
def Word.port (a : Word) := 1 <<< (a.len - 4)
def Word.test (a : Word) :=
  let f := if hit a.port a.b then 1 else 2
  let k := board (a.w ^^^ (a.w &&& a.port)) (a.b ^^^ (a.b &&& a.port)) a.port f
  a.len % 4 == 0 && 4 ≤ a.len && 0 < a.row && a.row ≤ bound4 &&
  hit (a.w ||| a.b) a.port && key (deck4.card a.row) == k && tag (deck4.card a.row) != 0 &&
  (if f == 1 then (a.w ||| a.b) >>> (a.len - 4) == 1 else a.w >>> (a.len-4) == 1)
def Word.code (a : Word) := tag (deck4.card a.row)

def catalog : List (Word × Word) := [
  (⟨8,16,1,3⟩, ⟨4,1,2,5⟩),
  (⟨20,78608,148481,41⟩, ⟨12,307,580,57⟩),
  (⟨24,78608,1197057,86⟩, ⟨0,0,0,0⟩),
  (⟨12,305,576,94⟩, ⟨4,1,0,95⟩),
  (⟨16,305,4672,102⟩, ⟨0,0,0,0⟩),
  (⟨20,78129,148032,136⟩, ⟨4,1,0,95⟩),
  (⟨24,78129,1196608,163⟩, ⟨0,0,0,0⟩),
  (⟨28,20001073,37896768,321⟩, ⟨4,1,0,95⟩),
  (⟨24,1257777,2376258,421⟩, ⟨12,307,580,57⟩),
  (⟨28,1257777,19153474,516⟩, ⟨0,0,0,0⟩),
  (⟨16,4913,9282,544⟩, ⟨12,307,580,57⟩),
  (⟨20,4913,74818,563⟩, ⟨0,0,0,0⟩),
  (⟨16,307,4676,571⟩, ⟨0,0,0,0⟩),
  (⟨20,78131,148036,621⟩, ⟨12,307,580,57⟩),
  (⟨16,319,4800,639⟩, ⟨4,0,1,4⟩),
  (⟨16,4415,8896,652⟩, ⟨4,1,2,5⟩),
  (⟨20,4415,74432,676⟩, ⟨0,0,0,0⟩),
  (⟨16,7167,41984,733⟩, ⟨4,1,0,95⟩)]

theorem exchanges :
    catalog.length = 18 ∧
    (catalog.all fun (a,b) => a.test && a.len > 4 &&
      (if b.len == 0 then
        hit a.b a.port && a.code == 1 && deck4.record 1 == 0 && b.w == 0 && b.b == 0
      else b.test && hit a.b a.port == hit b.b b.port && a.code == b.code)) = true := by
  decide +kernel
theorem comparison_count : (5*4/2 : Nat) = 10 ∧
    catalog.length * 2^10 * 2^4 = 294912 := by decide +kernel
#print axioms exchanges
#print axioms comparison_count
end LinkStones.Interface

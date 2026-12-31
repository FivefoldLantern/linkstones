import AtlasData

namespace LinkStones.Atlas

open Lean Elab Term

elab "rowData " k:num s:str : term => do
  let text := s.getString.map fun ch => if ch == '-' then 'X' else if ch == '~' then 'x' else ch
  return decode k.getNat (unpack text)

def ValidRow (n : Nat) := ∃ h, certify index n h = true
def Range (a b : Nat) := ∀ i, a ≤ i → i < b → ValidRow i

theorem concat {a b c : Nat} (x : Range a b) (y : Range b c) : Range a c := by
  intro i hi hj
  by_cases h : i < b
  · exact x i hi h
  · exact y i (by omega) hj

def run : Nat → Nat → Prop
  | _,0 => True
  | i,k+1 => ValidRow i ∧ run (i+1) k

theorem interval {a n b : Nat} (h : run a n) (e : a+n=b) : Range a b := by
  induction n generalizing a with
  | zero => intro i l r; omega
  | succ n ih =>
    intro i l r
    rw [run] at h
    rcases Nat.eq_or_lt_of_le l with h'|h'
    · exact h' ▸ h.1
    · exact ih h.2 (by omega) i h' r

end LinkStones.Atlas

import InterfaceTest

/-! Masks run down columns from the top left of the seven-column window.
Each output records a histogram with 16-bit fields, and a bitset of
indices into the list of distinct right inputs. A bad cut, an illegal
virtual move or an unknown input sets the error field. -/
namespace LinkStones.Interface.Tail
set_option maxHeartbeats 0
set_option maxRecDepth 30000
set_option Elab.async false

def full := 2^35-1
def diff (a b : Nat) := a ^^^ (a &&& b)
def cell (rc : Nat) := 1 <<< (5*(rc%10-1) + (rc/10-1))
def frontier (o : Nat) := diff (near 5 o &&& full) o
def fresh (o s : Nat) := diff (frontier (o ||| s)) (frontier o)
def legal (o s : Nat) := s != 0 && part s (frontier o)
def choices (o d : Nat) :=
  let m := diff (frontier o ||| 7) o
  (moves m 65536 m).filter (hit d)

abbrev Totals := Nat × Nat
def plus (p q : Totals) : Totals := (p.1+q.1,p.2 ||| q.2)
def zero : Totals := (0,0)
def fail : Totals := (2^80,0)
def right (early shift : Bool) :=
  let endFive := full ^^^ 1023
  if early then endFive ||| cell 22 ||| cell 32 ||| cell 52 else
  if shift then diff endFive (cell 23) else endFive
def port (early : Bool) := if early then cell 22 else cell 13

def piece (lookup : Nat → Nat) (o : Nat) (early shift : Bool) : Totals :=
  let x := port early
  let r := diff (right early shift) o
  let b := frontier o
  let w := diff full (o ||| b)
  let inside := diff r x
  let outside := diff full (o ||| r)
  let tag := if hit o x then 0 else if hit b x then 1 else 2
  let k := board (w &&& inside) (b &&& inside) (if tag == 0 then 0 else x) tag
  let slot := lookup k
  if (shift && (hit o (cell 23) || !hit o (cell 34))) ||
     hit (near 5 (w &&& inside)) outside || hit (near 5 (b &&& inside)) (w &&& outside) ||
     slot >= 38 then fail else
    (if early then 1 else if shift then 2^48 else 2^32, 1 <<< slot)

def after (lookup : Nat → Nat) (o : Nat) : Totals :=
  if hit o (cell 12) then piece lookup o true false else
  if !hit o (cell 32) && !hit o (cell 43) then fail else
  if !hit o (cell 32 ||| cell 52) then
    let b := frontier o
    if hit b (cell 52) && !hit (near 5 (diff full (o ||| b))) (cell 52) then (2^16,0) else fail
  else
    let m := diff (cell 33 ||| cell 43 ||| cell 52) o
    let d := fresh o m
    let u := o ||| m
    let short := cell 23 ||| cell 34
    if !legal o m || !part d (short ||| cell 44 ||| cell 53) ||
       (!hit o (cell 32) && !part d short) then fail else
    (choices u d).foldl (fun p t =>
      plus p (piece lookup (u ||| t) false (!(hit o (cell 32) || hit t (cell 23))))) zero

def inspect (lookup : Nat → Nat) (rest : Nat) :=
  let a := cell 51 ||| cell 41 ||| rest
  let m := cell 42
  if !legal a m then fail else
  (choices (a ||| m) (fresh a m)).foldl (fun p s =>
    plus p (after lookup (a ||| m ||| s))) zero

theorem shading :
    right true false = 34359738048 ∧ right false false = 34359737344 ∧
    right false true = 34359735296 ∧ port true = 64 ∧ port false = 1024 := by decide +kernel

#print axioms shading
end LinkStones.Interface.Tail

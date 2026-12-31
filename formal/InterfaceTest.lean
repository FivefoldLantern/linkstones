import Lean.Elab.Command

/-! Finite, acyclic port certificates. The height h is four or five.
Index 0 abbreviates an immediate private win by isolation. Each positive
index stores a position and the number of its reduced record. Record
number 0 is omission, while record 1 at a black port is Z. With no
port the number is the losing bit. The three fields of a record are
G, H and C at a white port, and take, zero and C at a black one.
The digit triples are decoded by closed kernel computations. -/
namespace LinkStones.Interface
open Lean Elab Term
set_option maxHeartbeats 0
set_option maxRecDepth 40000
set_option Elab.async false

def fork (l r : Nat → Nat) (i : Nat) := if i%2 == 0 then l (i/2) else r (i/2)
def leaf (v : Nat) (_ : Nat) := v
def tree : Nat → (Nat → Nat) → Expr
  | 0,f => mkApp (mkConst ``leaf) (mkRawNatLit (f 0))
  | k+1,f => mkApp2 (mkConst ``fork) (tree k (fun i => f (2*i))) (tree k (fun i => f (2*i+1)))
elab "portTable " n:num s:str : term => do
  let xs := ((s.getString.splitOn " ").map String.toNat!).toArray
  return tree n.getNat (fun i => xs[i]?.getD 0)

def near (h m : Nat) :=
  let top := (2^40-1)/(2^h-1)
  (m <<< h) ||| (m >>> h) ||| ((m &&& (top * (2^h-2))) >>> 1) |||
    ((m &&& (top * (2^(h-1)-1))) <<< 1)

def board (w b x f : Nat) := w + (b <<< 40) + (x <<< 80) + (f <<< 120)
def key (v : Nat) := v % (2^122)
def tag (v : Nat) := v >>> 122
def bad (h w b x f : Nat) :=
  b &&& near h (if f == 2 then w ||| x else w) != b

structure Deck where
  h : Nat
  card : Nat → Nat
  record : Nat → Nat

def hit (a b : Nat) := a &&& b != 0
def part (a b : Nat) := a &&& b == a
def invalid := 2^120

/-- g = 0 enters a detached game. At a black port this takes the port.
g = 1 or 3 enters a black-port game, with 3 a genuine exposure at white.
g = 2 keeps the port white. -/
def entry (s : Deck) (i w b x f t j : Nat) :=
  let m := t / 4
  let g := t % 4
  let a := near s.h m
  let legal := part m b &&
    (if f == 0 then g == 0 && m != 0
     else if f == 1 then g == 0 || (g == 1 && m != 0)
     else if hit a x then g == 3
     else g == 1 || (g == 2 && m != 0))
  let d := w &&& (if f == 1 && g == 0 then near s.h (m ||| x) else a)
  let w' := w ^^^ d
  let b' := (b ^^^ m) ||| d
  let x' := if g == 0 then 0 else x
  let f' := if g == 3 then 1 else g
  if !legal then invalid else
  if j == 0 then if bad s.h w' b' x' f' then 0 else invalid else
  let v := s.card j
  if j >= i || key v != board w' b' x' f' || tag v >= 32 then invalid else
  let c := tag v
  if c == 0 then 0 else
  if g == 0 then 1 else
  if f == g then 1 <<< (64+c) else
  if g == 3 then (1 <<< c) ||| (1 <<< (32+c)) else 1 <<< c

def moves (b : Nat) : Nat → Nat → List Nat
  | 0,m => if m == 0 then [] else [b+1]
  | n+1,m => if m == 0 then [] else m :: moves b n ((m-1) &&& b)

def tasks (h b x f claim pick : Nat) :=
  let l := moves b 65536 b
  if f == 0 then l.map (4*·) else
  if f == 1 then l.map (fun m => 4*m+1) ++
    (if claim.testBit 0 then [4*pick] else (0::l).map (4*·)) else
  1 :: l.flatMap (fun m => if hit x (near h m) then [4*m+3] else [4*m+1,4*m+2])

def exactBits (e : Nat → Nat → Nat) : List Nat → Nat → Nat
  | [],_ => 0
  | t::ts,v => e t (v % 65536) ||| exactBits e ts (v >>> 16)

def sample (e : Nat → Nat → Nat) : Nat → Nat → Nat
  | 0,v => if v == 0 then 0 else invalid
  | n+1,v => if v == 0 then 0 else
    e ((v >>> 16) % (2^42)) (v % 65536) ||| sample e n (v >>> 58)

/-- In a drop proof only a witnessing child and matches for the
components of its record are needed. Full records check all children. -/
def check (s : Deck) (i hints : Nat) :=
  let v := s.card i
  let w := v % (2^40)
  let b := (v >>> 40) % (2^40)
  let x := (v >>> 80) % (2^40)
  let f := (v >>> 120) % 4
  let c := tag v
  let e := entry s i w b x f
  (w ||| b ||| x) < 2^40 && !(hit w b || hit (w ||| b) x) &&
  ((f == 0 && x == 0) || ((f == 1 || f == 2) && x != 0 && x &&& (x-1) == 0)) &&
  !(bad s.h w b x f) && c < 32 &&
  (if c == 0 then
    let u := sample e 128 hints
    u < invalid && (if f == 0 then u == 1 else
      (f == 2 && u.testBit 33 && s.record 1 == 0) ||
      ((List.range 31).any fun j => u.testBit (65+j) && part (s.record (j+1)) u))
  else
    let desc := if f == 0 then 0 else s.record c
    let ts := tasks s.h b x f desc (hints % (2^40))
    (if f == 0 then c == 1 else true) && desc < 2^96 &&
      exactBits e ts (hints >>> 40) == desc)

def proves (s : Deck) (n w b x f j : Nat) :=
  if j == 0 then bad s.h w b x f else
  j ≤ n && key (s.card j) == board w b x f && tag (s.card j) == 0

end LinkStones.Interface

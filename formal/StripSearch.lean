import Lean.Elab.Command

/-! A proof certificate for the four-row opening checks. In a layer, bit j
describes the jth subset of the playable cells. The all-zero subset is
ignored. A certificate for a winning position isolates one component and
gives an attainable nonempty exposure in it, together with references to
earlier losing components after that exposure. -/
namespace LinkStones.Column
open Lean Elab Term
set_option maxHeartbeats 0
set_option maxRecDepth 40000
set_option Elab.async false

abbrev Plane := Nat → Nat
def minus (a b : Nat) := a ^^^ (a &&& b)
def sub (a b : Nat) := (a &&& b) == a
def adjacent (x : Nat) :=
  ((x <<< 4) &&& 0xffffffffffffffff) ||| (x >>> 4) |||
  ((x <<< 1) &&& 0xeeeeeeeeeeeeeeee) ||| ((x >>> 1) &&& 0x7777777777777777)

def ref (x : Nat) :=
  let a := 0x5555555555555555
  let b := 0x3333333333333333
  let u := ((x &&& a) <<< 1) ||| ((x >>> 1) &&& a)
  let v := ((u &&& b) <<< 2) ||| ((u >>> 2) &&& b)
  v
def place (n x : Nat) := (if n.testBit 4 then ref x else x) <<< (4*(n%16))

/- Each cell occupies n bits. The entire collection of positions is one
natural number. A column shift moves 4n bits, a row shift n bits. -/
def ones (n : Nat) := (1 <<< n) - 1
def repeatWord (w : Nat) (x : Nat) : Nat → Nat
  | 0 => x
  | k+1 =>
    let v := repeatWord w x k
    v ||| (v <<< (w*2^k))

def dilate (n x : Nat) : Nat → Nat
  | 0 => x
  | k+1 =>
    let y := dilate n x k
    let group := 32 >>> k
    let sel := repeatWord (n*group) (ones group) (k+1)
    (y ||| (y <<< (group*(n-1)))) &&& sel
def expand (n x : Nat) := dilate n x 6 * ones n
def east (n x : Nat) := (x >>> n) &&& expand n 0x7777777777777777
def west (n x : Nat) := (x <<< n) &&& expand n 0xeeeeeeeeeeeeeeee
def south (n x : Nat) := x >>> (4*n)
def north (n x : Nat) := (x <<< (4*n)) &&& ones (64*n)
def near (n x : Nat) := east n x ||| west n x ||| north n x ||| south n x
def single (n w b : Nat) :=
  let l := west n w
  let r := east n w
  let u := south n w
  let d := north n w
  minus (b &&& (l ||| r ||| u ||| d)) ((l &&& r) ||| (u &&& d) ||| ((l ||| r) &&& (u ||| d)))

def union64 (n x : Nat) :=
  let a := x ||| (x >>> (n*32))
  let b := a ||| (a >>> (n*16))
  let c := b ||| (b >>> (n*8))
  let d := c ||| (c >>> (n*4))
  let e := d ||| (d >>> (n*2))
  (e ||| (e >>> n)) &&& ones n
def cleanW (n w : Nat) := w &&& near n w
def cleanB (n w b : Nat) := minus b (near n (minus w (near n w)))

structure Pile where
  valid : Bool
  w : Nat
  b : Nat

def glue (index : Nat → Nat) (rank : Nat) : List Nat → Pile
 | [] => ⟨true,0,0⟩
 | key::ks =>
   let h := glue index rank ks
   let v := index (key / 32)
   let w := place key (v % (2^64))
   let b := place key (v >>> 64)
   let ok := h.valid && key/32 < rank && (w ||| b) < 2^64 &&
     ((w ||| b) &&& (h.w ||| h.b) == 0) &&
     (adjacent w &&& (h.w ||| h.b) == 0) && (adjacent b &&& h.w == 0)
   ⟨ok,w ||| h.w,b ||| h.b⟩

abbrev Piece := Nat × List Nat
abbrev Paint := List (Nat × Pile)

def ready (c : Paint) := (c.foldl (fun p h =>
  ((p.1 && h.2.valid && (p.2 &&& h.1 == 0)), p.2 ||| h.1)) (true,0)).1

def colour (n : Nat) (c : Paint) (pick : Pile → Nat) :=
  c.foldl (fun x p => x ||| (dilate n (pick p.2) 6)*p.1) 0

def badCover (n w b u v : Nat) :=
  let ww := cleanW n w
  let bb := cleanB n w b
  let unused := minus ww u
  let alone := near n (single n ww v)
  minus u ww ||| minus v bb ||| minus b (near n w) |||
    ((u ||| v) &&& near n unused) |||
    (minus bb v &&& near n (minus ww alone))

def answer (n w b area exposed tw tb active : Nat) :=
  let live := minus active (union64 n (minus b (near n w)))
  let a := cleanW n w
  let c := cleanB n w b
  let other := minus a area
  let outside := near n other
  let free := near n (single n a c)
  let next := minus area exposed
  let moves := minus c (near n (minus a exposed))
  let tail := exposed ||| (minus c outside &&& near n next)
  let errors := minus area a ||| (area &&& outside) |||
    (c &&& outside &&& near n area &&& near n (minus a free)) |||
    minus exposed area ||| minus exposed (near n moves)
  sub live (union64 n exposed) &&
    (live &&& union64 n (errors ||| badCover n next tail tw tb)) == 0

def stripe (k : Nat) : Nat → Nat
  | 0 => 0
  | n+1 =>
    if k == n then ones (2^n) <<< 2^n
    else let s := stripe k n
         s ||| (s <<< 2^n)

def spots (b : Nat) := (List.range 64).filter b.testBit

def attack (loc : List Nat) := ((List.range loc.length).map fun j =>
  stripe j loc.length <<< ((loc[j]?.getD 0) * 2^loc.length)).sum

structure Clue where
  n : Nat
  area : Nat
  exposed : Nat
  targets : List Piece

def response (index : Nat → Nat) (rank : Nat) (w b active : Nat) (h : Clue) :=
  let c := h.targets.map (fun u => (u.1,glue index rank u.2))
  ready c && c.all (fun u => u.1 ≤ ones h.n) &&
  h.area ≤ ones (64*h.n) && h.exposed ≤ ones (64*h.n) &&
  answer h.n w b h.area h.exposed (colour h.n c Pile.w) (colour h.n c Pile.b) active

def certify (index : Nat → Nat) (rank : Nat) (h : Clue) : Bool :=
  let p := index rank
  let w := p % (2^64)
  let b := p >>> 64
  let loc := spots b
  let n := 2^loc.length
  let act := attack loc
  let d := expand n w &&& near n act
  w &&& b == 0 && b < 2^64 && loc.length ≤ 16 && h.n == n &&
    response index rank (minus (expand n w) d) (minus (expand n b) act ||| d) ((ones n)-1) h

def fork (l r : Nat → Nat) (i : Nat) := if i%2 == 0 then l (i/2) else r (i/2)
def const (k : Nat) (_ : Nat) := k
def table : Nat → (Nat → Nat) → Expr
  | 0,f => mkApp (mkConst ``const) (mkRawNatLit (f 0))
  | k+1,f => mkApp2 (mkConst ``fork) (table k (fun i => f (2*i))) (table k (fun i => f (2*i+1)))

def numbers (s : String) : Array Nat := ((s.splitOn " ").map String.toNat!).toArray
elab "stripTable " s:str : term => do
  let xs := numbers s.getString
  return table 9 (fun i => xs[i]?.getD 0)

/-! The textual hints store duplicate blocks of bits once per level.
The elaborator only supplies witnesses, which are then tested in the kernel. -/
def unpack (s : String) : Array Nat := Id.run do
  let mut acc := 0
  let mut out := #[]
  for c in s.toList do
    let n := c.toNat
    let v := if 48 ≤ n && n ≤ 57 then n-48 else if 65 ≤ n && n ≤ 90 then n-55
      else if 97 ≤ n && n ≤ 122 then n-61 else if n == 46 then 62 else 63
    acc := acc * 32 + v%32
    if v < 32 then
      out := out.push acc
      acc := 0
  return out

def decode (n : Nat) (xs : Array Nat) : Expr := Id.run do
  let groups := xs[0]!
  let mut keys : Array (List Nat) := #[]
  let mut j := 1
  for _ in [:groups] do
    let k := xs[j]!
    keys := keys.push (xs.extract (j+1) (j+1+k)).toList
    j := j+1+k
  let steps := xs[j]!
  j := j+1
  let mut words := (List.range 256).toArray
  let mut stride := 8
  for _ in [:steps] do
    let n := xs[j]!
    j := j+1
    let mut next := #[]
    for _ in [:n] do
      next := next.push (words[xs[j]!]! ||| (words[xs[j+1]!]! <<< stride))
      j := j+2
    stride := stride*2
    words := next
  let r := j
  let cols := words
  let mut data : Array Piece := #[]
  for i in [:groups] do
    data := data.push (cols[xs[r+128+i]!]!,keys[i]!)
  let mut w := 0
  let mut b := 0
  for i in [:64] do
    w := w ||| (cols[xs[r+i]!]! <<< (n*i))
    b := b ||| (cols[xs[r+64+i]!]! <<< (n*i))
  return mkApp4 (mkConst ``Clue.mk) (mkRawNatLit n) (mkRawNatLit w)
    (mkRawNatLit b) (toExpr data.toList)

elab "stripHint " k:num s:str : term => return decode k.getNat (unpack (s.getString.map fun c => if c == '-' then 'X' else if c == '~' then 'x' else c))
end LinkStones.Column

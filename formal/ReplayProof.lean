import Cut4Results
import StripAtlas

/-! Four bits per column, as in the independent replay. Each triple
contains a supplied reply with two rewrite paths and the reply found
from the printed tables with its own path. The attack is determined
by its index in the list of all nonempty subsets. -/
namespace LinkStones.Replay
open Interface
set_option maxHeartbeats 0
set_option maxRecDepth 40000
set_option Elab.async false

abbrev Board := Nat × Nat
def bits (n : Nat) := 2^n-1
def diff (a b : Nat) := a ^^^ (a &&& b)
def low (a : Nat) := a ^^^ (a &&& (a-1))
def adj := Column.adjacent
def flip (p : Board) : Board := (Column.ref p.1,Column.ref p.2)
def play (p : Board) (s : Nat) : Board :=
  let d := p.1 &&& adj s
  (p.1 ^^^ d,(p.2 ^^^ s) ||| d)
def legal (p : Board) (s : Nat) := s != 0 && part s p.2

def singletons (w : Nat) : Nat → Nat → Board → Board
  | 0,_,q => q
  | n+1,b,q => if b == 0 then q else
    let x := low b
    let u := w &&& adj x
    let keep := u != 0 && u == low u && !hit u q.1
    singletons w n (b ^^^ x) (if keep then (q.1 ||| u,q.2 ||| x) else q)

def connected (w b : Nat) : Nat → Nat → Nat
  | 0,_ => 0
  | n+1,q =>
    let t := q ||| (w &&& adj q) ||| (b &&& adj (q &&& w))
    if t == q then q else connected w b n t

def width : Nat → Nat → Nat
  | 0,_ => 0
  | n+1,m => if m == 0 then 0 else 4 + width n (m >>> 4)

def trim : Nat → Board → Board
  | 0,p => p
  | n+1,p => if p == (0,0) || (p.1 ||| p.2) % 16 != 0 then p else
    trim n (p.1 >>> 4,p.2 >>> 4)

def normalize (p : Board) : Board :=
  if p.2 == 0 || !part p.2 (adj p.1) || (p.1 ||| p.2) >= 2^64 then (0,0) else
  let isolated := diff p.1 (adj p.1)
  let w := diff p.1 isolated
  let bs := diff p.2 (adj isolated)
  let one := singletons w 64 bs (0,0)
  let b := one.2 ||| (bs &&& adj (diff w one.1))
  let k := width 16 (w ||| b)
  if b == 0 || k < 4 || w >>> (k-4) != 15 then (0,0) else
  let q := connected w b 65 (15 <<< (k-4))
  if q == 0 || !Column.detached.contains (diff w q,diff b q) then (0,0) else
  trim 16 (w &&& q,b &&& q)

def cut (p : Board) (r : Nat) : Board :=
  match catalog[r-1]? with
  | none => (0,0)
  | some (a,b) =>
    let w := p.1 >>> a.len
    let z := p.2 >>> a.len
    let contact := ((a.b >>> (a.len-4)) ||| (b.b >>> (b.len-4))) &&& 14
    if r == 0 || p.1 &&& bits a.len != a.w || p.2 &&& bits a.len != a.b ||
      (w ||| z) == 0 || (hit a.w a.port && hit contact w) then (0,0) else
    trim 16 (b.w ||| (w <<< b.len), b.b ||| (z <<< b.len))

def follow : List Nat → Board → Board
  | [],p => normalize p
  | r::rs,p => follow rs (cut (normalize p) r)

structure Family where
  w : Nat
  b : Nat
  len : Nat
  residue : Nat

def Family.pad (f : Family) (k : Nat) : Board :=
  (f.w ||| (bits (4*k) <<< f.len),f.b)

def printed : List Nat := [1,2,4,6,8,9,11,13,14,15,16,18]
def applied (l : List Nat) := l.foldl (fun z i => z ||| (1 <<< (i-1))) (0 : Nat)
def codes (a : Nat) := if a == 0 then [] else
  if a < 32 then [a] else [a%32,a/32]
def size (p : Board) := (Column.spots (p.1 ||| p.2)).length

def matchPath (fs : List Family) (f : Family) (p : Board) (j d : Nat) (path : List Nat) :=
  match fs[j-1]? with
  | none => false
  | some g =>
    let q := g.pad (3-d)
    let r := follow path p
    j != 0 && d ≤ 2 && f.residue % 5 == (g.residue+d) % 5 &&
    (q == r || flip q == r) && size q ≤ size p && size p < size (f.pad 3)

def row (fs : List Family) (f : Family) (a v : Nat) :=
  let start := f.pad 3
  let mid := play start a
  let b := v % (2^48)
  let c := (v >>> 48) % (2^48)
  let j := (v >>> 96) % 64
  let d := (v >>> 102) % 4
  let l := (v >>> 104) % 64
  let e := (v >>> 110) % 4
  let u := codes ((v >>> 112) % 1024)
  let y := codes ((v >>> 122) % 1024)
  let z := codes (v >>> 132)
  legal start a && legal mid b && legal mid c &&
  y.all printed.contains && z.all printed.contains &&
  matchPath fs f (play mid b) j d u &&
  matchPath fs f (play mid b) j d y &&
  matchPath fs f (play mid c) l e z

def checkRows (fs : List Family) (i : Nat) (ls : List Nat) :=
  match fs[i-1]? with
  | none => false
  | some f =>
    let attacks := moves f.b 65536 f.b
    ls.length == attacks.length && (attacks.zip ls).all fun (a,v) => row fs f a v

/-- Six bins for the two sets of costs, then the counts for both
replays of the supplied replies. The last three masks track rule IDs. -/
abbrev Stats := Nat × Nat × Nat × Nat
def add (a b : Stats) : Stats :=
  (a.1+b.1,a.2.1 ||| b.2.1,a.2.2.1 ||| b.2.2.1,a.2.2.2 ||| b.2.2.2)
def stat (v : Nat) : Stats :=
  let d := (v >>> 102) % 4
  let e := (v >>> 110) % 4
  let u := codes ((v >>> 112) % 1024)
  let y := codes ((v >>> 122) % 1024)
  let z := codes (v >>> 132)
  ((1 <<< (16*d)) + (1 <<< (48+16*e)) + (u.length <<< 96) + (y.length <<< 112),
    applied u, applied y, applied z)
def tally (ls : List Nat) : Stats :=
  ls.foldl (fun s v => add s (stat v)) (0,0,0,0)
end LinkStones.Replay

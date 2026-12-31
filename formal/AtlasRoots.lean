import AtlasData

/-! The ten dihedral representatives and all seven replies to each of the
three responses to the corner. References are to the checked opening rows. -/
namespace LinkStones.Atlas
set_option maxHeartbeats 0
set_option maxRecDepth 10000
set_option Elab.async false

structure Root where
  losing : Bool
  area : Nat
  exposed : Nat
  refs : List Nat

def rootHints : List Root := [
  ⟨true,0,0,[108680]⟩,
  ⟨false,18446744073709551096,132352,[108584]⟩,
  ⟨false,18446744073709550577,264721,[108536]⟩,
  ⟨false,18446744073709549539,529442,[108552]⟩,
  ⟨true,0,0,[108600]⟩,
  ⟨true,0,0,[108648]⟩,
  ⟨true,0,0,[108664]⟩,
  ⟨true,0,0,[108632]⟩,
  ⟨false,18446744073573496831,34697516040,[108408]⟩,
  ⟨true,0,0,[108616]⟩,
  ⟨true,0,0,[108520]⟩,
  ⟨false,18446744073692575992,8,[108520]⟩,
  ⟨false,0,0,[]⟩,
  ⟨false,18446744073692577016,1032,[108520]⟩,
  ⟨false,18446744073709353200,2064,[108488]⟩,
  ⟨false,18446744073709353208,16777224,[108520]⟩,
  ⟨false,18446744073709484272,264208,[108504]⟩,
  ⟨false,18446744073692575992,8,[108520]⟩,
  ⟨false,18446744073692575996,4328521732,[108472]⟩,
  ⟨false,18446744073692577016,1032,[108520]⟩,
  ⟨false,18446744073692577020,4328522756,[108472]⟩,
  ⟨false,18446744073709353208,16777224,[108520]⟩,
  ⟨true,0,0,[108568]⟩,
  ⟨false,18446744073709485304,16909320,[108520]⟩,
  ⟨false,18446744073709353200,2064,[108488]⟩,
  ⟨false,18446744073709353208,16777224,[108520]⟩,
  ⟨false,18446744073709418736,67600,[108488]⟩,
  ⟨true,0,0,[108584]⟩,
  ⟨false,18446744073709484272,264208,[108504]⟩,
  ⟨false,18446744073709485304,16909320,[108520]⟩,
  ⟨false,18446744073709549808,329744,[108504]⟩]

abbrev Board := Nat × Nat
def start (i j : Nat) : Board :=
  let s := 1 <<< (8*i+j)
  (minus (ones 64) (s ||| adjacent s),adjacent s)

def play (p : Board) (s : Nat) : Board :=
  let d := p.1 &&& adjacent s
  (p.1 ^^^ d,(p.2 ^^^ s) ||| d)

def subsets (b : Nat) : List Nat :=
  let l := spots b
  (((List.range l.length).foldl (fun v j =>
    v ++ v.map (fun u => u ||| (1 <<< (l[j]?.getD 0)))) [0]).drop 1).reverse

def checkRoot (p : Board) (r : Root) : Bool :=
  let target := glue index 6793 r.refs
  target.valid && (if r.losing then
    badCover 1 p.1 p.2 target.w target.b == 0
  else
    r.area < 2^64 && r.exposed < 2^64 &&
      answer 1 p.1 p.2 r.area r.exposed target.w target.b 1)

def reps := (List.range 4).flatMap fun i => ((List.range 4).filter (i ≤ ·)).map fun j => (i,j)
def replies :=
  let first := start 0 0
  (subsets first.2).flatMap fun s =>
    let p := play first s
    (subsets p.2).map fun r => (s,r,play p r)
def cases8 := (reps.map fun p => start p.1 p.2) ++ replies.map (fun x => x.2.2)
def canonical (i j : Nat) :=
  let a := min i (7-i)
  let b := min j (7-j)
  (min a b,max a b)
def success (p : Nat × Nat) :=
  ((rootHints[reps.idxOf (canonical p.1 p.2)]?).map Root.losing).getD false
def diagram := (List.range 8).map fun i =>
  ((List.range 8).filter fun j => success (i,j)).map (· + 1)

def cornerWins :=
  ((replies.zip (rootHints.drop reps.length)).filter (fun p => p.2.losing)).map
    fun p => (p.1.1,p.1.2.1)

theorem roots_checked :
    reps.length = 10 ∧ replies.length = 21 ∧ cases8.length = rootHints.length ∧
    (cases8.zip rootHints).all (fun p => checkRoot p.1 p.2) = true := by decide +kernel

theorem winning_diagram :
    diagram = [[1,8],[2,3,4,5,6,7],[2,3,6,7],[2,4,5,7],[2,4,5,7],[2,3,6,7],[2,3,4,5,6,7],[1,8]] ∧
    (diagram.map List.length).sum = 32 ∧
    ((List.range 8).all fun i => (List.range 8).all fun j => (reps.contains (canonical i j))) = true :=
  by decide +kernel

/-- Bits 1 and 8 are the two neighbours. Bits 2, 9 and 16 represent
(1,3), (2,2) and (3,1) in the paper. -/
theorem unique_corner :
    cornerWins = [(258,2^2+2^9+2^16),(256,2^9),(2,2^9)] := by decide +kernel

#print axioms roots_checked
#print axioms winning_diagram
#print axioms unique_corner
end LinkStones.Atlas

import LinkStones
import ReplayTotals

namespace LinkStones.Figures
set_option maxHeartbeats 0
set_option maxRecDepth 40000
set_option Elab.async false
open Geometry

/-! The path on 5 by 11 and the exceptional distances.
Cells here have one-based row and column coordinates. -/
def distance (p q : Cell) :=
  p.1 - q.1 + (q.1 - p.1) + (p.2 - q.2) + (q.2 - p.2)
def dots : List Cell :=
  [(1,1),(2,2),(3,3),(4,4),(5,5),(5,7),(4,8),(3,9),(2,10),(1,11)]
def cells : List Cell :=
  (List.range 5).flatMap fun i => (List.range 11).map fun j => (i+1,j+1)
def spaced (l : List Cell) :=
  l.zipIdx.all fun (p,i) =>
    (l.take i).zipIdx.all fun (q,j) => decide (i-j < distance p q)
def directed (l : List Cell) :=
  l.zipIdx.all fun (p,i) =>
    cells.all fun q =>
      distance p q != 1 || ((l.take i).any fun r => decide (distance r q ≤ 1)) ||
      (match l[i+1]? with | none => false | some r => distance r q == 1)

theorem drawing : dots.Nodup ∧ dots.length = 10 ∧
    dots.all cells.contains = true ∧ (5,6) ∉ dots ∧ spaced dots = true ∧ directed dots = true :=
  by decide +kernel
theorem picture_wins : Opening 5 11 (1,1) :=
  family_A (r:=1) (m:=5) (t:=2) (j:=0) (by decide) (by decide) (by decide)

def minimum (l : List Cell) (p : Cell) :=
  (l.map (distance p)).foldl min 100
def markers : List Cell := [(4,3),(5,4),(5,6),(4,7),(3,8),(2,9),(1,10)]
def prior : List Cell := [(2,1),(1,1),(1,2),(1,3),(2,2),(3,2)]

theorem distances :
    (markers.take 2).map (minimum [(1,2),(1,1),(2,1),(3,1),(3,2)]) = [2,4] ∧
    markers.map (minimum prior) = [2,4,6,6,6,7,7] ∧
    markers.map (minimum ((3,1)::prior)) = [2,4,6,6,6,7,7] ∧
    (markers.zipIdx.filter fun (p,i) => minimum prior p == i+1) = [((1,10),6)] ∧
    ((cells.filter fun q => minimum ((3,1)::prior) q ≤ 2 && distance q (1,10) ≤ 5)) =
      [(1,5)] := by decide +kernel

theorem tail_path :
    let l : List Cell := [(5,1),(5,3),(4,4),(3,5),(2,6),(1,7)]
    spaced l = true ∧
    (l.zipIdx.all fun (p,i) => i == 0 || cells.all fun q =>
      q.2 > 7 || distance p q != 1 || ((l.take i).any fun r => decide (distance r q ≤ 1)) ||
      (match l[i+1]? with | none => false | some r => distance r q == 1)) = true :=
  by decide +kernel

theorem six_residues :
    ([6,7,8,9,10,11].map fiveCell) = [(1,2),(3,3),(2,1),(3,1),(2,1),(1,1)] := by decide

def pairs := [Replay.lines1,Replay.lines2,Replay.lines3,Replay.lines4,Replay.lines5,Replay.lines6,Replay.lines7,Replay.lines8,Replay.lines9,Replay.lines10,Replay.lines11,Replay.lines12,Replay.lines13,Replay.lines14,Replay.lines15,Replay.lines16,Replay.lines17,Replay.lines18,Replay.lines19,Replay.lines20,Replay.lines21,Replay.lines22,Replay.lines23,Replay.lines24,Replay.lines25,Replay.lines26,Replay.lines27,Replay.lines28,Replay.lines29,Replay.lines30,Replay.lines31,Replay.lines32,Replay.lines33,Replay.lines34,Replay.lines35,Replay.lines36,Replay.lines37,Replay.lines38,Replay.lines39,Replay.lines40,Replay.lines41,Replay.lines42,Replay.lines43,Replay.lines44,Replay.lines45,Replay.lines46,Replay.lines47,Replay.lines48,Replay.lines49,Replay.lines50,Replay.lines51,Replay.lines52,Replay.lines53,Replay.lines54,Replay.lines55,Replay.lines56].flatten
theorem alternatives : pairs.length = 1944 ∧
    (pairs.filter fun x => x % (2^48) != (x >>> 48) % (2^48)).length = 819 := by
  decide +kernel

#print axioms drawing
#print axioms picture_wins
#print axioms distances
#print axioms tail_path
#print axioms six_residues
#print axioms alternatives
#print axioms Geometry.family_A
#print axioms Geometry.family_B
#print axioms Geometry.family_C
#print axioms Geometry.family_D
#print axioms Geometry.family_E
#print axioms Geometry.branch_first
#print axioms Geometry.branch_second
#print axioms Geometry.branch_skip
#print axioms Geometry.reflected
#print axioms Geometry.combine
#print axioms Geometry.virtual
#print axioms Seven.bottomTail
#print axioms Seven.entry
#print axioms shortFive
#print axioms five_opening
#print axioms sixteen
#print axioms Eight.mustInclude
#print axioms Eight.cornerReplies8
end LinkStones.Figures

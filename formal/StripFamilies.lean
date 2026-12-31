import ReplayProof

namespace LinkStones.Replay
open Interface
set_option maxHeartbeats 0
set_option maxRecDepth 40000
set_option Elab.async false
def families : List Family := [
  ⟨0,15,4,4⟩,
  ⟨1,14,4,4⟩,
  ⟨96,150,8,1⟩,
  ⟨144,97,8,5⟩,
  ⟨144,105,8,5⟩,
  ⟨80,165,8,5⟩,
  ⟨176,75,8,1⟩,
  ⟨112,135,8,2⟩,
  ⟨49,192,8,4⟩,
  ⟨49,194,8,1⟩,
  ⟨49,194,8,4⟩,
  ⟨177,74,8,2⟩,
  ⟨113,134,8,2⟩,
  ⟨115,132,8,2⟩,
  ⟨1824,2130,12,4⟩,
  ⟨784,3105,12,4⟩,
  ⟨2832,1185,12,2⟩,
  ⟨1840,2115,12,5⟩,
  ⟨785,3104,12,1⟩,
  ⟨1841,2112,12,2⟩,
  ⟨1841,2112,12,5⟩,
  ⟨785,3106,12,1⟩,
  ⟨1841,2114,12,2⟩,
  ⟨1847,2120,12,2⟩,
  ⟨1847,2120,12,5⟩,
  ⟨29472,33810,16,2⟩,
  ⟨29456,33825,16,2⟩,
  ⟨12593,49728,16,4⟩,
  ⟨29489,33856,16,2⟩,
  ⟨29489,33858,16,4⟩,
  ⟨12595,49732,16,1⟩,
  ⟨12595,49732,16,4⟩,
  ⟨29491,33860,16,2⟩,
  ⟨29567,33920,16,2⟩,
  ⟨471824,541697,20,4⟩,
  ⟨471825,541728,20,4⟩,
  ⟨471345,541248,20,5⟩,
  ⟨201521,795714,20,1⟩,
  ⟨471857,541762,20,2⟩,
  ⟨590131,430660,20,5⟩,
  ⟨201011,795204,20,1⟩,
  ⟨725299,303684,20,2⟩,
  ⟨201023,795328,20,1⟩,
  ⟨725311,303808,20,2⟩,
  ⟨728063,304128,20,2⟩,
  ⟨3224336,12731393,24,1⟩,
  ⟨7549712,8668161,24,2⟩,
  ⟨3223857,12730944,24,4⟩,
  ⟨7549233,8667712,24,2⟩,
  ⟨7549233,8667714,24,4⟩,
  ⟨7549235,8667716,24,2⟩,
  ⟨120787728,138683393,28,4⟩,
  ⟨51589425,203702850,28,1⟩,
  ⟨120787251,138682948,28,4⟩,
  ⟨120787263,138683072,28,4⟩,
  ⟨1932603697,2218934848,32,2⟩]

def populations := [2,3,4,5,6,7,8].map fun k =>
  (families.filter fun f => (Column.spots f.b).length == k).length

def obligations := [2,3,4,5,6,7,8].zipWith (fun k n => n * (2^k-1)) populations

theorem families_checked : families.length = 56 ∧
    (families.filter fun f => f.residue < 3).length = 32 ∧
    (families.map fun f => (f.w,f.b,f.residue)).Nodup ∧
    (families.all fun f => 1 ≤ f.residue && f.residue ≤ 5 && f.b != 0 &&
      f.len % 4 == 0 && width 16 (f.w ||| f.b) == f.len &&
      f.w &&& f.b == 0 && f.w >>> (f.len-4) != 15) = true ∧
    populations = [4,12,20,5,10,4,1] ∧
    obligations = [12,84,300,155,630,508,255] ∧ obligations.sum = 1944 := by decide +kernel

def starts : List (Nat × Nat × Nat) :=
  [(4,14,0),(5,24,4),(6,34,8),(7,45,13),(8,25,4)]

theorem representatives : (starts.all fun (n,j,a) =>
    match families[j-1]? with
    | none => false
    | some g => Column.start n a == flip (g.pad g.residue)) = true := by decide +kernel

def blockResponse (i h m : Nat) :=
  match families[i-1]?,families[21]? with
  | some f,some g =>
    let p := f.pad h
    (i == 14 && p.2 == 132 && legal p m &&
     let t := diff 196 m
     legal (play p m) t && play (play p m) t == g.pad (h-1))
  | _,_ => false

theorem family14 : (moves 132 7 132).length = 3 ∧
    ((moves 132 7 132).all (blockResponse 14 3)) = true := by decide +kernel

theorem diagram : Column.start 9 0 = (68719476716,18) ∧
    (match families[21]? with
     | none => false
     | some g => (moves 18 7 18).all fun m =>
       let p := play (Column.start 9 0) m
       let t := diff 50 m
       legal p t && play p t == flip (g.pad 6) &&
       (1 ||| m ||| t) == 51 && (play p t).2 == 836) = true := by decide +kernel

#print axioms families_checked
#print axioms representatives
#print axioms family14
#print axioms diagram
end LinkStones.Replay

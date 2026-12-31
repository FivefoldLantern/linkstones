import StripRun0
import StripRun48
import StripRun96
import StripRun144
import StripRun192
import StripRun240
import StripRun288
import StripRun336

namespace LinkStones.Column
set_option maxHeartbeats 0
set_option maxRecDepth 40000
set_option Elab.async false
theorem rows : Range 0 362 := (concat range0 (concat range48 (concat range96 (concat range144 (concat range192 (concat range240 (concat range288 range336)))))))
#print axioms rows

structure Root where
  losing : Bool
  area : Nat
  exposed : Nat
  refs : List Nat

abbrev Board := Nat × Nat

def start (n i : Nat) : Board :=
  let s := 1 <<< i
  let mask := ones (4*n)
  let b := mask &&& adjacent s
  (minus mask (s ||| b),b)
def checkRoot (p : Board) (r : Root) : Bool :=
  let target := glue index 362 r.refs
  target.valid && (if r.losing then
    badCover 1 p.1 p.2 target.w target.b == 0
  else
    r.area < 2^64 && r.exposed < 2^64 &&
      answer 1 p.1 p.2 r.area r.exposed target.w target.b 1)


def tests (n win : Nat) (rs : List Root) :=
  rs.length == 4*n && win < (2^(4*n) : Nat) &&
  (rs.zipIdx.all fun (r,i) => r.losing == win.testBit i && checkRoot (start n i) r)

def masks : List Nat := [0,0,144,65535,38544,65280,61440,150995088,68718493695,40416351888]

def examples1 : List Root := [
  ⟨false,12,4,[]⟩,
  ⟨false,0,0,[]⟩,
  ⟨false,0,0,[]⟩,
  ⟨false,3,2,[]⟩]
theorem sample1 : tests 1 (masks[0]?.getD 0) examples1 = true := by decide +kernel
#print axioms sample1

def examples2 : List Root := [
  ⟨false,236,32,[16]⟩,
  ⟨false,200,72,[]⟩,
  ⟨false,49,33,[]⟩,
  ⟨false,115,64,[0]⟩,
  ⟨false,206,2,[16]⟩,
  ⟨false,140,132,[]⟩,
  ⟨false,19,18,[]⟩,
  ⟨false,55,4,[0]⟩]
theorem sample2 : tests 2 (masks[1]?.getD 0) examples2 = true := by decide +kernel
#print axioms sample2

def examples3 : List Root := [
  ⟨false,4076,36,[752]⟩,
  ⟨false,4056,16,[752]⟩,
  ⟨false,4017,128,[736]⟩,
  ⟨false,3955,66,[736]⟩,
  ⟨true,0,0,[944]⟩,
  ⟨false,3212,1156,[]⟩,
  ⟨false,787,530,[]⟩,
  ⟨true,0,0,[928]⟩,
  ⟨false,3311,1056,[720]⟩,
  ⟨false,2271,16,[720]⟩,
  ⟨false,447,128,[704]⟩,
  ⟨false,895,576,[704]⟩]
theorem sample3 : tests 3 (masks[2]?.getD 0) examples3 = true := by decide +kernel
#print axioms sample3

def examples4 : List Root := [
  ⟨true,0,0,[3184]⟩,
  ⟨true,0,0,[2736]⟩,
  ⟨true,0,0,[2720]⟩,
  ⟨true,0,0,[3168]⟩,
  ⟨true,0,0,[2672]⟩,
  ⟨true,0,0,[1808]⟩,
  ⟨true,0,0,[1792]⟩,
  ⟨true,0,0,[2656]⟩,
  ⟨true,0,0,[2640]⟩,
  ⟨true,0,0,[1776]⟩,
  ⟨true,0,0,[1760]⟩,
  ⟨true,0,0,[2624]⟩,
  ⟨true,0,0,[3152]⟩,
  ⟨true,0,0,[2576]⟩,
  ⟨true,0,0,[2560]⟩,
  ⟨true,0,0,[3136]⟩]
theorem sample4 : tests 4 (masks[3]?.getD 0) examples4 = true := by decide +kernel
#print axioms sample4

def examples5 : List Root := [
  ⟨false,1048556,292,[3856]⟩,
  ⟨false,1048536,600,[2768]⟩,
  ⟨false,1048497,1185,[2752]⟩,
  ⟨false,1048435,2114,[3840]⟩,
  ⟨true,0,0,[4816]⟩,
  ⟨false,1047948,1156,[1730]⟩,
  ⟨false,1047315,530,[1730]⟩,
  ⟨true,0,0,[4800]⟩,
  ⟨false,1043695,74785,[2000]⟩,
  ⟨true,0,0,[4240]⟩,
  ⟨true,0,0,[4224]⟩,
  ⟨false,1012607,541256,[1984]⟩,
  ⟨true,0,0,[4784]⟩,
  ⟨false,822783,295936,[1696]⟩,
  ⟨false,203775,135680,[1696]⟩,
  ⟨true,0,0,[4768]⟩,
  ⟨false,847871,270592,[3728]⟩,
  ⟨false,581631,545280,[2608]⟩,
  ⟨false,114687,107520,[2592]⟩,
  ⟨false,229375,149504,[3712]⟩]
theorem sample5 : tests 5 (masks[4]?.getD 0) examples5 = true := by decide +kernel
#print axioms sample5

def examples6 : List Root := [
  ⟨false,16777196,36,[6512]⟩,
  ⟨false,16777176,16,[6512]⟩,
  ⟨false,16777137,128,[6496]⟩,
  ⟨false,16777075,66,[6496]⟩,
  ⟨false,16776910,4610,[5328]⟩,
  ⟨false,16776588,9604,[2738]⟩,
  ⟨false,16775955,18962,[2722]⟩,
  ⟨false,16774967,33796,[5312]⟩,
  ⟨true,0,0,[7056]⟩,
  ⟨true,0,0,[6448]⟩,
  ⟨true,0,0,[6432]⟩,
  ⟨true,0,0,[7040]⟩,
  ⟨true,0,0,[7024]⟩,
  ⟨true,0,0,[6416]⟩,
  ⟨true,0,0,[6400]⟩,
  ⟨true,0,0,[7008]⟩,
  ⟨false,15527935,2105600,[5296]⟩,
  ⟨false,13164543,4739584,[2576]⟩,
  ⟨false,3260415,2204672,[2560]⟩,
  ⟨false,7569407,4212736,[5280]⟩,
  ⟨false,13565951,4325376,[6352]⟩,
  ⟨false,9306111,65536,[6352]⟩,
  ⟨false,1835007,524288,[6336]⟩,
  ⟨false,3670015,2359296,[6336]⟩]
theorem sample6 : tests 6 (masks[5]?.getD 0) examples6 = true := by decide +kernel
#print axioms sample6

def examples7 : List Root := [
  ⟨false,268435436,288,[8336]⟩,
  ⟨false,268435416,72,[8064]⟩,
  ⟨false,268435377,33,[8064]⟩,
  ⟨false,268435315,2112,[8320]⟩,
  ⟨false,268435150,2,[8336]⟩,
  ⟨false,268434828,1156,[5826]⟩,
  ⟨false,268434195,530,[5826]⟩,
  ⟨false,268433207,4,[8320]⟩,
  ⟨false,268430575,74784,[7120]⟩,
  ⟨false,268425439,151568,[6576]⟩,
  ⟨false,268415423,303232,[6560]⟩,
  ⟨false,268399487,541248,[7104]⟩,
  ⟨true,0,0,[8560]⟩,
  ⟨true,0,0,[8304]⟩,
  ⟨true,0,0,[8288]⟩,
  ⟨true,0,0,[8544]⟩,
  ⟨false,267186175,2367744,[7088]⟩,
  ⟨false,265871359,1069568,[6544]⟩,
  ⟨false,263307263,8430592,[6528]⟩,
  ⟨false,259227647,4343808,[7072]⟩,
  ⟨false,248446975,33554432,[8272]⟩,
  ⟨false,210632703,75759616,[5792]⟩,
  ⟨false,52166655,34734080,[5792]⟩,
  ⟨false,121110527,67108864,[8256]⟩,
  ⟨false,217055231,2162688,[8272]⟩,
  ⟨false,148897791,138412032,[7936]⟩,
  ⟨false,29360127,18874368,[7936]⟩,
  ⟨false,58720255,4718592,[8256]⟩]
theorem sample7 : tests 7 (masks[6]?.getD 0) examples7 = true := by decide +kernel
#print axioms sample7

def examples8 : List Root := [
  ⟨false,4294967276,36,[9808]⟩,
  ⟨false,4294967256,16,[9808]⟩,
  ⟨false,4294967217,128,[9792]⟩,
  ⟨false,4294967155,66,[9792]⟩,
  ⟨true,0,0,[10064]⟩,
  ⟨false,4294966668,1156,[7970]⟩,
  ⟨false,4294966035,530,[7970]⟩,
  ⟨true,0,0,[10048]⟩,
  ⟨false,4294962415,9248,[8976]⟩,
  ⟨false,4294957279,4112,[8976]⟩,
  ⟨false,4294947263,32896,[8960]⟩,
  ⟨false,4294931327,16960,[8960]⟩,
  ⟨false,4294889215,1179648,[9232]⟩,
  ⟨false,4294807039,2424832,[8656]⟩,
  ⟨false,4294646783,4849664,[8640]⟩,
  ⟨false,4294391807,8650752,[9216]⟩,
  ⟨false,4293718015,8448,[9232]⟩,
  ⟨false,4292403199,20992,[8656]⟩,
  ⟨false,4289839103,41984,[8640]⟩,
  ⟨false,4285759487,18432,[9216]⟩,
  ⟨false,4274978815,37879808,[8944]⟩,
  ⟨false,4253941759,16842752,[8944]⟩,
  ⟨false,4212916223,134742016,[8928]⟩,
  ⟨false,4147642367,69468160,[8928]⟩,
  ⟨true,0,0,[10032]⟩,
  ⟨false,3370123263,1212153856,[7872]⟩,
  ⟨false,834666495,555745280,[7872]⟩,
  ⟨true,0,0,[10016]⟩,
  ⟨false,3472883711,1107296256,[9776]⟩,
  ⟨false,2382364671,16777216,[9776]⟩,
  ⟨false,469762047,134217728,[9760]⟩,
  ⟨false,939524095,603979776,[9760]⟩]
theorem sample8 : tests 8 (masks[7]?.getD 0) examples8 = true := by decide +kernel
#print axioms sample8

def examples9 : List Root := [
  ⟨true,0,0,[11312]⟩,
  ⟨true,0,0,[11088]⟩,
  ⟨true,0,0,[11072]⟩,
  ⟨true,0,0,[11296]⟩,
  ⟨true,0,0,[11056]⟩,
  ⟨true,0,0,[10416]⟩,
  ⟨true,0,0,[10400]⟩,
  ⟨true,0,0,[11040]⟩,
  ⟨true,0,0,[11024]⟩,
  ⟨true,0,0,[10640]⟩,
  ⟨true,0,0,[10624]⟩,
  ⟨true,0,0,[11008]⟩,
  ⟨true,0,0,[10992]⟩,
  ⟨true,0,0,[10608]⟩,
  ⟨true,0,0,[10592]⟩,
  ⟨true,0,0,[10976]⟩,
  ⟨false,68718227455,19144960,[9872]⟩,
  ⟨false,68716912639,39342592,[8784]⟩,
  ⟨false,68714348543,77702144,[8768]⟩,
  ⟨false,68710268927,138561536,[9856]⟩,
  ⟨true,0,0,[10960]⟩,
  ⟨true,0,0,[10576]⟩,
  ⟨true,0,0,[10560]⟩,
  ⟨true,0,0,[10944]⟩,
  ⟨true,0,0,[10928]⟩,
  ⟨true,0,0,[10544]⟩,
  ⟨true,0,0,[10528]⟩,
  ⟨true,0,0,[10912]⟩,
  ⟨true,0,0,[10896]⟩,
  ⟨true,0,0,[10384]⟩,
  ⟨true,0,0,[10368]⟩,
  ⟨true,0,0,[10880]⟩,
  ⟨true,0,0,[11280]⟩,
  ⟨true,0,0,[10832]⟩,
  ⟨true,0,0,[10816]⟩,
  ⟨true,0,0,[11264]⟩]
theorem sample9 : tests 9 (masks[8]?.getD 0) examples9 = true := by decide +kernel
#print axioms sample9

def examples10 : List Root := [
  ⟨false,1099511627756,292,[11376]⟩,
  ⟨false,1099511627736,600,[11248]⟩,
  ⟨false,1099511627697,1185,[11232]⟩,
  ⟨false,1099511627635,2114,[11360]⟩,
  ⟨true,0,0,[11568]⟩,
  ⟨false,1099511627148,1156,[10338]⟩,
  ⟨false,1099511626515,530,[10338]⟩,
  ⟨true,0,0,[11552]⟩,
  ⟨false,1099511622895,74785,[10768]⟩,
  ⟨true,0,0,[11440]⟩,
  ⟨true,0,0,[11424]⟩,
  ⟨false,1099511591807,541256,[10752]⟩,
  ⟨true,0,0,[11536]⟩,
  ⟨false,1099511467519,295936,[11200]⟩,
  ⟨false,1099511307263,135680,[11200]⟩,
  ⟨true,0,0,[11520]⟩,
  ⟨false,1099510378495,2367744,[11184]⟩,
  ⟨false,1099509063679,5788160,[10256]⟩,
  ⟨false,1099506499583,10593280,[10240]⟩,
  ⟨false,1099502419967,4343808,[11168]⟩,
  ⟨false,1099491639295,306315264,[11120]⟩,
  ⟨false,1099470602239,629473280,[10224]⟩,
  ⟨false,1099429576703,1243217920,[10208]⟩,
  ⟨false,1099364302847,2216951808,[11104]⟩,
  ⟨true,0,0,[11504]⟩,
  ⟨false,1098855219199,1212153856,[11136]⟩,
  ⟨false,1098198810623,555745280,[11136]⟩,
  ⟨true,0,0,[11488]⟩,
  ⟨false,1094394576895,78417756160,[10736]⟩,
  ⟨true,0,0,[11408]⟩,
  ⟨true,0,0,[11392]⟩,
  ⟨false,1061796446207,567548051456,[10720]⟩,
  ⟨true,0,0,[11472]⟩,
  ⟨false,862751555583,310311387136,[10304]⟩,
  ⟨false,213674622975,142270791680,[10304]⟩,
  ⟨true,0,0,[11456]⟩,
  ⟨false,889058230271,283736276992,[11344]⟩,
  ⟨false,609885356031,571767521280,[10864]⟩,
  ⟨false,120259084287,112742891520,[10848]⟩,
  ⟨false,240518168575,156766306304,[11328]⟩]
theorem sample10 : tests 10 (masks[9]?.getD 0) examples10 = true := by decide +kernel
#print axioms sample10

def detached : List Board := [(55,776),(0,0),(223,3360),(191,2880),(319,704),(4415,8896),(307,580),(307,4164),(305,576),(305,4160)]
def detachedHints : List Root := [⟨true,0,0,[160]⟩,⟨true,0,0,[]⟩,⟨true,0,0,[688]⟩,⟨true,0,0,[672]⟩,⟨true,0,0,[704]⟩,⟨true,0,0,[992]⟩,⟨true,0,0,[192]⟩,⟨true,0,0,[224]⟩,⟨true,0,0,[64]⟩,⟨true,0,0,[96]⟩]

theorem resolved : detachedHints.length = detached.length ∧
    ((detached.zip detachedHints).all fun (p,r) => r.losing && checkRoot p r) = true := by
  decide +kernel

def columns (m : Nat) :=
  ((List.range 10).filter fun i => ((m >>> (4*i)) &&& 15) != 0).map (·+1)
theorem totals :
    (masks.map (fun x => (spots x).length)) = [0,0,2,16,6,8,4,4,32,12] ∧
    (masks.take 7).map columns = [[],[],[2],[1,2,3,4],[2,3,4],[3,4],[4]] ∧
    (List.range 10).map (fun i => 4*(i+1)) = [4,8,12,16,20,24,28,32,36,40] ∧
    ((List.range 10).map (fun i => 4*(i+1))).sum = 220 := by decide +kernel

#print axioms resolved
#print axioms totals
end LinkStones.Column

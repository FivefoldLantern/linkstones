import CheckFamily8
import CheckFamily18
import CheckFamily28
import CheckFamily33
import CheckFamily38
import CheckFamily40
import CheckFamily42
import CheckFamily44
import CheckFamily47
import CheckFamily49
import CheckFamily51
import CheckFamily53
import CheckFamily54
import CheckFamily55
import CheckFamily56

namespace LinkStones.Replay
open Interface
set_option maxHeartbeats 0
set_option maxRecDepth 40000
set_option Elab.async false
def census := [count1, count2, count3, count4, count5, count6, count7, count8, count9, count10, count11, count12, count13, count14, count15, count16, count17, count18, count19, count20, count21, count22, count23, count24, count25, count26, count27, count28, count29, count30, count31, count32, count33, count34, count35, count36, count37, count38, count39, count40, count41, count42, count43, count44, count45, count46, count47, count48, count49, count50, count51, count52, count53, count54, count55, count56].foldl add (0,0,0,0)

def costs (xs : List Nat) :=
  xs.zipIdx.foldl (fun a p => a + (p.1 <<< (16*p.2))) (0 : Nat)

theorem reply_totals :
    census = (costs [407,955,582,404,941,599,240,246],2^18-1,applied printed,applied printed) ∧
    printed.length = 12 ∧ printed.Nodup ∧
    407+955+582 = 1944 ∧ 404+941+599 = 1944 := by decide +kernel
#print axioms reply_totals
end LinkStones.Replay

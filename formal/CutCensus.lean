import Terminal0
import Terminal1
import Terminal2
import Terminal3
import Terminal4
import Terminal5
import Terminal6
import Terminal7
import Cut5Results

namespace LinkStones.Interface.Tail
set_option maxHeartbeats 0
set_option maxRecDepth 40000
set_option Elab.async false

theorem same_inputs :
    (rightInputs.map fun (w,b,x,f,_) => board w b x f) = codes := by decide +kernel

def terminal := [row0,row1,row2,row3,row4,row5,row6,row7].foldl plus zero
theorem histogram : terminal = (64 + 36*2^16 + 12480*2^32 + 1408*2^48, 2^38-1) := by
  decide +kernel

theorem checked_rows : ((List.range 8).map (inspect lookup)).foldl plus zero =
    (64 + 36*2^16 + 12480*2^32 + 1408*2^48, 2^38-1) := by
  change [inspect lookup 0,inspect lookup 1,inspect lookup 2,inspect lookup 3,
    inspect lookup 4,inspect lookup 5,inspect lookup 6,inspect lookup 7].foldl plus zero = _
  rw [row0_ok,row1_ok,row2_ok,row3_ok,row4_ok,row5_ok,row6_ok,row7_ok]
  exact histogram
#print axioms same_inputs
#print axioms histogram
#print axioms checked_rows
end LinkStones.Interface.Tail

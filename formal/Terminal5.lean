import RightIndex

namespace LinkStones.Interface.Tail
set_option maxHeartbeats 0
set_option maxRecDepth 40000
set_option Elab.async false

def row5 : Totals := (18016185216008200,2045239103)
theorem row5_ok : inspect lookup 5 = row5 := by decide +kernel
#print axioms row5_ok
end LinkStones.Interface.Tail

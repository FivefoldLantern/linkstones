import RightIndex

namespace LinkStones.Interface.Tail
set_option maxHeartbeats 0
set_option maxRecDepth 40000
set_option Elab.async false

def row1 : Totals := (54053039593750552,4294967295)
theorem row1_ok : inspect lookup 1 = row1 := by decide +kernel
#print axioms row1_ok
end LinkStones.Interface.Tail

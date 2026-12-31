import RightIndex

namespace LinkStones.Interface.Tail
set_option maxHeartbeats 0
set_option maxRecDepth 40000
set_option Elab.async false

def row6 : Totals := (31527190256680960,2044747583)
theorem row6_ok : inspect lookup 6 = row6 := by decide +kernel
#print axioms row6_ok
end LinkStones.Interface.Tail

import RightIndex

namespace LinkStones.Interface.Tail
set_option maxHeartbeats 0
set_option maxRecDepth 40000
set_option Elab.async false

def row3 : Totals := (40537241369706520,274877906943)
theorem row3_ok : inspect lookup 3 = row3 := by decide +kernel
#print axioms row3_ok
end LinkStones.Interface.Tail

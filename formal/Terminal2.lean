import RightIndex

namespace LinkStones.Interface.Tail
set_option maxHeartbeats 0
set_option maxRecDepth 40000
set_option Elab.async false

def row2 : Totals := (94586570111713280,4292902911)
theorem row2_ok : inspect lookup 2 = row2 := by decide +kernel
#print axioms row2_ok
end LinkStones.Interface.Tail

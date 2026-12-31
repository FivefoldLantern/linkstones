import RightIndex

namespace LinkStones.Interface.Tail
set_option maxHeartbeats 0
set_option maxRecDepth 40000
set_option Elab.async false

def row0 : Totals := (108106079187501056,4292902911)
theorem row0_ok : inspect lookup 0 = row0 := by decide +kernel
#print axioms row0_ok
end LinkStones.Interface.Tail

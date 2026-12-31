import RightIndex

namespace LinkStones.Interface.Tail
set_option maxHeartbeats 0
set_option maxRecDepth 40000
set_option Elab.async false

def row7 : Totals := (13511692235440136,66469748543)
theorem row7_ok : inspect lookup 7 = row7 := by decide +kernel
#print axioms row7_ok
end LinkStones.Interface.Tail

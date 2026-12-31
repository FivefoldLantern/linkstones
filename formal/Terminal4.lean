import RightIndex

namespace LinkStones.Interface.Tail
set_option maxHeartbeats 0
set_option maxRecDepth 40000
set_option Elab.async false

def row4 : Totals := (36032370432016384,2044747583)
theorem row4_ok : inspect lookup 4 = row4 := by decide +kernel
#print axioms row4_ok
end LinkStones.Interface.Tail

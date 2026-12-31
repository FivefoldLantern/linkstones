import Cut5Data

namespace LinkStones.Interface
set_option maxHeartbeats 0
set_option maxRecDepth 45000
set_option Elab.async false
def hints5p17 : Nat → Nat := portTable 3 "1213860837065969 0 1213860837065971 1214410592879857 0"
theorem pass5p17 : ((List.range 5).all fun i => check deck5 (1266+i) (hints5p17 i)) = true := by decide +kernel
#print axioms pass5p17
end LinkStones.Interface

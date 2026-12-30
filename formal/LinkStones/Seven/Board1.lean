import LinkStones.Seven.Check

/-! Local virtual moves and their complete reply partitions.
In each branch b i yes no, i is a zero-based bit index. -/
namespace LinkStones.Seven
open Proof
local notation "b" => Proof.branch
local notation "u" => Proof.stone
local notation "e" => Proof.skip
local notation "v" => Proof.ref
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

theorem c1_0 : Forces 1 ⟨24,4,902⟩ :=
  certify 4 (b 3 (u 16) e) (by decide +kernel)

end LinkStones.Seven

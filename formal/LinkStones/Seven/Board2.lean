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

theorem c2_1 : Forces 2 ⟨528,264,24972⟩ :=
  certify 256 (b 9 (u 16) e) (by decide +kernel)

theorem c2_2 : Forces 2 ⟨536,260,24966⟩ :=
  certify 260 (b 3 (u 16) (b 9 (u 8) e)) (by decide +kernel)

theorem c2_3 : Forces 2 ⟨920,68,30822⟩ :=
  certify 64 (b 7 (b 2 (v c2_1) (v c2_2)) e) (by decide +kernel)

theorem c2_4 : Forces 2 ⟨924,66,30819⟩ :=
  certify 64 (b 7 (v c2_2) e) (by decide +kernel)

theorem c2_5 : Forces 2 ⟨920,100,31847⟩ :=
  certify 32 e (by decide +kernel)

end LinkStones.Seven

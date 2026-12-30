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

theorem c3_6 : Forces 3 ⟨29184,2448,986588⟩ :=
  certify 272 (b 9 (u 16384) (b 13 (u 512) e)) (by decide +kernel)

theorem c3_7 : Forces 3 ⟨27136,5456,1021434⟩ :=
  certify 272 (b 9 (u 16384) (b 13 (u 512) e)) (by decide +kernel)

theorem c3_8 : Forces 3 ⟨24576,4864,924568⟩ :=
  certify 4352 (b 13 (u 16384) e) (by decide +kernel)

theorem c3_9 : Forces 3 ⟨25088,4368,924056⟩ :=
  certify 4368 (b 9 (u 16384) (b 13 (u 512) e)) (by decide +kernel)

theorem c3_10 : Forces 3 ⟨31232,1488,1017342⟩ :=
  certify 1088 (b 11 (b 4 (b 7 (b 8 (u 4096) (v c3_8)) (u 128)) (b 7 (b 8 (u 16) (v c3_9)) (u 128))) e) (by decide +kernel)

theorem c3_11 : Forces 3 ⟨27152,5448,1021422⟩ :=
  certify 256 (b 9 (u 16) (b 13 (u 16384) e)) (by decide +kernel)

theorem c3_12 : Forces 3 ⟨31640,1092,1016934⟩ :=
  certify 4 (b 3 (b 6 (b 7 (u 2048) (v c3_6)) (b 7 (b 10 (u 64) (v c3_7)) (b 10 (u 64) (v c3_10)))) (b 7 (b 6 (u 2048) (b 10 (u 64) (v c3_11))) e)) (by decide +kernel)

theorem c3_13 : Forces 3 ⟨528,16648,549260⟩ :=
  certify 16640 (b 9 (u 16) e) (by decide +kernel)

theorem c3_14 : Forces 3 ⟨536,16644,549254⟩ :=
  certify 16644 (b 3 (u 16) (b 9 (u 8) e)) (by decide +kernel)

theorem c3_15 : Forces 3 ⟨25368,4228,923846⟩ :=
  certify 4096 (b 13 (b 2 (v c3_13) (v c3_14)) e) (by decide +kernel)

theorem c3_16 : Forces 3 ⟨16912,8456,799116⟩ :=
  certify 256 (b 9 (u 16) e) (by decide +kernel)

theorem c3_17 : Forces 3 ⟨25104,4360,924044⟩ :=
  certify 4352 (b 9 (u 16) (b 13 (u 16384) e)) (by decide +kernel)

theorem c3_18 : Forces 3 ⟨16920,8452,799110⟩ :=
  certify 260 (b 3 (u 16) (b 9 (u 8) e)) (by decide +kernel)

theorem c3_19 : Forces 3 ⟨25112,4356,924038⟩ :=
  certify 4096 (b 13 (b 2 (b 8 (u 16384) (v c3_13)) (b 8 (u 4) (v c3_14))) e) (by decide +kernel)

theorem c3_20 : Forces 3 ⟨25496,4164,923750⟩ :=
  certify 64 (b 7 (b 2 (b 12 (v c3_16) (v c3_17)) (b 12 (v c3_18) (v c3_19))) e) (by decide +kernel)

theorem c3_21 : Forces 3 ⟨540,16770,553411⟩ :=
  certify 16640 (b 3 (u 4) (b 9 (u 16) e)) (by decide +kernel)

theorem c3_22 : Forces 3 ⟨25372,4226,923843⟩ :=
  certify 4096 (b 13 (b 1 (v c3_14) (b 7 (u 2) (v c3_21))) e) (by decide +kernel)

theorem c3_23 : Forces 3 ⟨25500,4162,923747⟩ :=
  certify 64 (b 7 (b 1 (b 12 (v c3_18) (v c3_19)) (u 2)) e) (by decide +kernel)

theorem c3_24 : Forces 3 ⟨31644,1090,1016931⟩ :=
  certify 1024 (b 11 (b 1 (b 6 (v c3_15) (v c3_20)) (b 6 (v c3_22) (v c3_23))) e) (by decide +kernel)

theorem c3_25 : Forces 3 ⟨16896,8464,799128⟩ :=
  certify 272 (b 9 (u 16384) e) (by decide +kernel)

theorem c3_26 : Forces 3 ⟨17168,8328,798924⟩ :=
  certify 8328 (b 4 (u 512) (b 8 (u 16) (b 14 (u 16) e))) (by decide +kernel)

theorem c3_27 : Forces 3 ⟨29456,2184,986316⟩ :=
  certify 2048 (b 12 (b 3 (v c3_25) (b 7 (v c3_16) (v c3_26))) e) (by decide +kernel)

theorem c3_28 : Forces 3 ⟨29464,2180,986310⟩ :=
  certify 4 (b 3 (b 7 (v c3_9) (b 11 (u 128) (v c3_6))) e) (by decide +kernel)

theorem c3_29 : Forces 3 ⟨29592,2116,986214⟩ :=
  certify 64 (b 7 (b 2 (v c3_17) (v c3_19)) e) (by decide +kernel)

theorem c3_30 : Forces 3 ⟨32664,100,1015911⟩ :=
  certify 32 (b 10 (b 2 (v c3_27) (b 6 (v c3_28) (v c3_29))) e) (by decide +kernel)

end LinkStones.Seven

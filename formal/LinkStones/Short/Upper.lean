import LinkStones.Short.Check

namespace LinkStones.Four
open Short
local notation "o" => Cert.skip
local notation "z" => Cert.isolated
local notation "r" => Cert.cite
local notation "j" => Cert.split
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

/- Kernel-checked certificates. The local notation abbreviates
o = no frontier hit, z = isolated playable bit, r = previous theorem,
j = split on the indexed bit. No search code is trusted. -/
private theorem u0 : ¬P 6144 9408 :=
  win 8320 (j 12 z o) (by decide +kernel)
private theorem u1 : ¬P 14336 1472 :=
  win 128 (j 12 z o) (by decide +kernel)
private theorem u2 : ¬P 14464 1348 :=
  win 1348 (j 7 z (j 11 z (j 13 z o))) (by decide +kernel)
private theorem u3 : ¬P 7168 8416 :=
  win 64 (j 11 z o) (by decide +kernel)
private theorem u4 : ¬P 7232 8354 :=
  win 8354 (j 6 z (j 10 z (j 12 z o))) (by decide +kernel)
private theorem u5 : ¬P 15360 480 :=
  win 128 (j 12 z o) (by decide +kernel)
private theorem u6 : ¬P 15488 356 :=
  win 324 (j 11 z (j 7 z (j 13 z o))) (by decide +kernel)
private theorem u7 : ¬P 15424 418 :=
  win 162 (j 12 z (j 6 z (j 10 z o))) (by decide +kernel)
private theorem u8 : P 15552 294 :=
  lose (j 5 (j 1 (j 8 (j 2 (r u0) z) (j 2 (r u1) (r u2))) z) (j 8 (j 2 (j 1 (r u3) (r u4)) z) (j 1 (j 2 (r u5) (r u6)) (j 2 (r u7) o)))) (by decide +kernel)
private theorem u9 : ¬P 11264 4448 :=
  win 64 (j 11 z o) (by decide +kernel)
private theorem u10 : ¬P 11296 4417 :=
  win 65 (j 5 z (j 11 z o)) (by decide +kernel)
private theorem u11 : ¬P 15616 232 :=
  win 64 (j 11 z o) (by decide +kernel)
private theorem u12 : ¬P 15680 170 :=
  win 170 (j 12 z (j 6 z (j 8 z (j 10 z o)))) (by decide +kernel)
private theorem u13 : ¬P 15392 449 :=
  win 128 (j 12 z o) (by decide +kernel)
private theorem u14 : ¬P 15648 201 :=
  win 136 (j 12 z (j 8 z o)) (by decide +kernel)
private theorem u15 : ¬P 3072 4192 :=
  win 4160 (j 11 z o) (by decide +kernel)
private theorem u16 : ¬P 3136 4258 :=
  win 4096 (j 11 z o) (by decide +kernel)
private theorem u17 : ¬P 3104 4161 :=
  win 4161 (j 5 z (j 11 z o)) (by decide +kernel)
private theorem u18 : ¬P 3168 4227 :=
  win 4097 (j 5 z (j 11 z o)) (by decide +kernel)
private theorem u19 : ¬P 15456 387 :=
  win 256 (j 13 (j 0 (j 1 (j 7 (r u15) z) (j 7 z (r u16))) (j 1 (j 7 (r u17) z) (j 7 z (r u18)))) o) (by decide +kernel)
private theorem u20 : P 15712 139 :=
  lose (j 7 (j 1 (j 3 (j 0 (r u9) (r u10)) z) z) (j 0 (j 1 (j 3 (r u5) (r u11)) (j 3 (r u7) (r u12))) (j 1 (j 3 (r u13) (r u14)) (j 3 (r u19) o)))) (by decide +kernel)
private theorem u21 : ¬P 196608 301056 :=
  win 266240 (j 17 z o) (by decide +kernel)
private theorem u22 : ¬P 458752 47104 :=
  win 4096 (j 17 z o) (by decide +kernel)
private theorem u23 : ¬P 462848 43136 :=
  win 43136 (j 12 z (j 16 z (j 18 z o))) (by decide +kernel)
private theorem u24 : ¬P 498688 8416 :=
  win 32 (j 10 (j 6 (j 13 (j 7 (r u21) z) (j 7 (r u22) (r u23))) z) o) (by decide +kernel)
private theorem u25 : ¬P 98304 134144 :=
  win 133120 (j 16 z o) (by decide +kernel)
private theorem u26 : ¬P 99328 133152 :=
  win 133152 (j 10 z (j 16 z o)) (by decide +kernel)
private theorem u27 : ¬P 229376 269312 :=
  win 2048 (j 16 z o) (by decide +kernel)
private theorem u28 : ¬P 230400 268320 :=
  win 2080 (j 16 z (j 10 z o)) (by decide +kernel)
private theorem u29 : ¬P 100352 136256 :=
  win 131072 (j 16 z o) (by decide +kernel)
private theorem u30 : ¬P 101376 135264 :=
  win 131104 (j 10 z (j 16 z o)) (by decide +kernel)
private theorem u31 : ¬P 498752 8354 :=
  win 8322 (j 12 (j 6 (j 18 (j 5 (r u25) (r u26)) z) z) (j 6 (j 18 z (j 5 (r u27) (r u28))) (j 18 (j 5 (r u29) (r u30)) o))) (by decide +kernel)
private theorem u32 : ¬P 231424 267328 :=
  win 267328 (j 11 z (j 15 z (j 17 z o))) (by decide +kernel)
private theorem u33 : ¬P 498720 8385 :=
  win 8321 (j 12 (j 6 (j 18 (j 5 (r u25) (r u26)) z) z) (j 5 (j 6 (j 18 z (r u27)) (j 18 (r u29) (r u32))) (j 18 (j 6 z (r u30)) o))) (by decide +kernel)
private theorem u34 : ¬P 492544 14368 :=
  win 4096 (j 17 z o) (by decide +kernel)
private theorem u35 : ¬P 496640 10400 :=
  win 10400 (j 16 z (j 10 z (j 12 z (j 18 z o)))) (by decide +kernel)
private theorem u36 : ¬P 498784 8323 :=
  win 2 (j 6 (j 0 (j 13 (j 7 (r u28) z) (j 7 (r u34) (r u35))) z) o) (by decide +kernel)
private theorem u37 : ¬P 360448 142336 :=
  win 2048 (j 16 z o) (by decide +kernel)
private theorem u38 : ¬P 361472 141344 :=
  win 2080 (j 10 z (j 16 z o)) (by decide +kernel)
private theorem u39 : ¬P 506880 480 :=
  win 128 (j 12 (j 6 (j 8 (j 5 (r u37) (r u38)) z) z) o) (by decide +kernel)
private theorem u40 : ¬P 425984 78848 :=
  win 8192 (j 18 z o) (by decide +kernel)
private theorem u41 : ¬P 434176 70912 :=
  win 4352 (j 13 z (j 17 z o)) (by decide +kernel)
private theorem u42 : ¬P 491520 15360 :=
  win 4096 (j 17 z o) (by decide +kernel)
private theorem u43 : ¬P 499712 7424 :=
  win 2048 (j 16 z o) (by decide +kernel)
private theorem u44 : ¬P 500736 6432 :=
  win 4352 (j 17 z (j 13 z o)) (by decide +kernel)
private theorem u45 : ¬P 507008 356 :=
  win 68 (j 11 (j 5 (j 7 (j 8 (r u40) (r u41)) z) z) (j 7 (j 5 (j 8 (r u42) (r u43)) (j 8 (r u34) (r u44))) o)) (by decide +kernel)
private theorem u46 : ¬P 506944 418 :=
  win 130 (j 12 (j 6 (j 8 (j 5 (r u37) (r u38)) z) z) (j 6 (j 5 (j 8 (r u42) (r u43)) (j 8 (r u34) (r u44))) o)) (by decide +kernel)
private theorem u47 : ¬P 495616 11392 :=
  win 10368 (j 16 z (j 12 z (j 18 z o))) (by decide +kernel)
private theorem u48 : ¬P 493568 13376 :=
  win 5184 (j 17 z (j 11 z (j 15 z o))) (by decide +kernel)
private theorem u49 : ¬P 507072 294 :=
  win 294 (j 10 (j 6 (j 13 (j 7 (r u21) z) (j 7 (r u22) (r u23))) z) (j 13 (j 7 (j 6 (r u27) (r u32)) z) (j 6 (j 7 (r u42) (r u47)) (j 7 (r u48) o)))) (by decide +kernel)
private theorem u50 : ¬P 361504 141377 :=
  win 2048 (j 10 z (j 16 z o)) (by decide +kernel)
private theorem u51 : ¬P 506912 449 :=
  win 128 (j 12 (j 8 (j 0 (j 6 (r u38) z) (j 6 z (r u50))) z) o) (by decide +kernel)
private theorem u52 : ¬P 393216 77824 :=
  win 69632 (j 17 z o) (by decide +kernel)
private theorem u53 : ¬P 401408 69888 :=
  win 69888 (j 13 z (j 17 z o)) (by decide +kernel)
private theorem u54 : ¬P 397312 75904 :=
  win 65536 (j 17 z o) (by decide +kernel)
private theorem u55 : ¬P 405504 67968 :=
  win 65792 (j 13 z (j 17 z o)) (by decide +kernel)
private theorem u56 : ¬P 503808 3456 :=
  win 1024 (j 15 (j 7 (j 11 (j 8 (r u52) (r u53)) z) (j 11 z (j 8 (r u54) (r u55)))) o) (by decide +kernel)
private theorem u57 : ¬P 507040 325 :=
  win 69 (j 11 (j 5 (j 7 (j 8 (r u40) (r u41)) z) z) (j 5 (j 7 (j 8 (r u42) (r u43)) (j 8 (r u47) (r u56))) (j 7 (j 8 (r u34) (r u44)) o))) (by decide +kernel)
private theorem u58 : ¬P 506976 387 :=
  win 130 (j 12 (j 8 (j 0 (j 6 (r u38) z) (j 6 z (r u50))) z) (j 6 (j 0 (j 8 (r u34) (r u44)) z) o)) (by decide +kernel)
private theorem u59 : P 507104 263 :=
  lose (j 8 (j 2 (j 0 (j 1 (r u24) (r u31)) (j 1 (r u33) (r u36))) z) (j 0 (j 1 (j 2 (r u39) (r u45)) (j 2 (r u46) (r u49))) (j 1 (j 2 (r u51) (r u57)) (j 2 (r u58) o)))) (by decide +kernel)
private theorem u60 : ¬P 7200 8385 :=
  win 65 (j 11 z (j 5 z o)) (by decide +kernel)
private theorem u61 : ¬P 11297 4418 :=
  win 64 (j 5 z (j 11 z o)) (by decide +kernel)
private theorem u62 : ¬P 1056 2113 :=
  win 2048 (j 10 z o) (by decide +kernel)
private theorem u63 : ¬P 1057 2114 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u64 : ¬P 1121 2178 :=
  win 2178 (j 0 z (j 6 z (j 10 z o))) (by decide +kernel)
private theorem u65 : ¬P 7265 8322 :=
  win 8192 (j 12 (j 1 (j 7 (r u62) z) (j 7 (r u63) (r u64))) o) (by decide +kernel)
private theorem u66 : P 15457 386 :=
  lose (j 1 (j 7 (j 8 z (r u10)) (j 8 (r u60) (r u13))) (j 7 (j 8 z (r u61)) (j 8 (r u65) o))) (by decide +kernel)
private theorem u67 : ¬P 501760 5440 :=
  win 5440 (j 17 z (j 11 z (j 13 z (j 15 z o)))) (by decide +kernel)
private theorem u68 : ¬P 502816 4417 :=
  win 1 (j 5 (j 12 (j 6 (j 8 (r u37) z) z) (j 6 (j 8 (r u42) (r u43)) (j 8 (r u48) (r u67)))) o) (by decide +kernel)
private theorem u69 : ¬P 230401 268322 :=
  win 2048 (j 16 z (j 10 z o)) (by decide +kernel)
private theorem u70 : ¬P 232480 266305 :=
  win 1 (j 5 (j 12 (j 6 (j 18 (r u25) z) z) (j 6 (j 18 z (r u27)) (j 18 (r u29) (r u32)))) o) (by decide +kernel)
private theorem u71 : ¬P 33793 67618 :=
  win 65536 (j 15 z o) (by decide +kernel)
private theorem u72 : ¬P 33824 67649 :=
  win 2048 (j 10 z o) (by decide +kernel)
private theorem u73 : ¬P 35872 69697 :=
  win 69697 (j 5 z (j 11 z (j 15 z o))) (by decide +kernel)
private theorem u74 : ¬P 33825 67650 :=
  win 2048 (j 10 z o) (by decide +kernel)
private theorem u75 : ¬P 35873 69698 :=
  win 69696 (j 5 z (j 11 z (j 15 z o))) (by decide +kernel)
private theorem u76 : ¬P 232481 266306 :=
  win 262144 (j 17 (j 6 (j 1 z (j 12 (r u71) z)) (j 1 (j 12 (r u72) (r u73)) (j 12 (r u74) (r u75)))) o) (by decide +kernel)
private theorem u77 : ¬P 502817 4418 :=
  win 256 (j 13 (j 12 z (j 6 (j 1 z (r u69)) (j 1 (r u70) (r u76)))) o) (by decide +kernel)
private theorem u78 : ¬P 494592 12384 :=
  win 8192 (j 18 (j 5 (j 6 (j 12 (r u25) z) (j 12 z (r u29))) (j 6 (j 12 (r u26) z) (j 12 z (r u30)))) o) (by decide +kernel)
private theorem u79 : ¬P 507168 201 :=
  win 137 (j 12 (j 6 (j 8 (j 5 (r u37) (r u38)) z) z) (j 5 (j 6 (j 8 (r u42) (r u43)) (j 8 (r u48) (r u67))) (j 8 (j 6 (r u34) (r u78)) o))) (by decide +kernel)
private theorem u80 : ¬P 33792 67616 :=
  win 65536 (j 15 z o) (by decide +kernel)
private theorem u81 : ¬P 35840 69728 :=
  win 32 (j 10 z o) (by decide +kernel)
private theorem u82 : ¬P 232545 266370 :=
  win 262274 (j 6 (j 0 (j 12 (j 17 (r u80) (r u26)) z) z) (j 0 (j 12 z (j 17 (r u81) (r u30))) (j 17 (j 12 (r u72) (r u73)) o))) (by decide +kernel)
private theorem u83 : ¬P 506977 386 :=
  win 256 (j 13 (j 1 (j 7 (r u70) z) (j 7 (r u76) (r u82))) o) (by decide +kernel)
private theorem u84 : P 507233 138 :=
  lose (j 7 (j 3 (j 1 (r u68) (r u77)) z) (j 1 (j 3 (r u51) (r u79)) (j 3 (r u83) o))) (by decide +kernel)
private theorem u85 : ¬P 361473 141346 :=
  win 2048 (j 10 z (j 16 z o)) (by decide +kernel)
private theorem u86 : ¬P 492545 14370 :=
  win 4096 (j 17 z o) (by decide +kernel)
private theorem u87 : ¬P 361505 141378 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u88 : ¬P 498785 8322 :=
  win 128 (j 6 (j 1 z (j 12 (j 13 z (r u85)) (j 13 (r u69) (r u86)))) (j 12 (j 13 z (j 1 (r u50) (r u87))) o)) (by decide +kernel)
private theorem u89 : P 507105 262 :=
  lose (j 1 (j 8 (j 2 (r u33) z) (j 2 (r u51) (r u57))) (j 8 (j 2 (r u88) z) (j 2 (r u83) o))) (by decide +kernel)
private theorem u90 : ¬P 494624 12353 :=
  win 8193 (j 5 (j 12 (j 6 (j 18 (r u25) z) z) (j 6 (j 18 z (r u27)) (j 18 (r u29) (r u32)))) (j 18 (j 6 (j 12 (r u26) z) (j 12 z (r u30))) o)) (by decide +kernel)
private theorem u91 : ¬P 498787 8324 :=
  win 4 (j 1 (j 13 (j 7 (r u70) z) (j 7 (r u90) (r u33))) o) (by decide +kernel)
private theorem u92 : P 507107 260 :=
  lose (j 2 (j 8 (r u88) (r u83)) (j 8 (r u91) o)) (by decide +kernel)
private theorem u93 : ¬P 11534336 4554752 :=
  win 65536 (j 21 z o) (by decide +kernel)
private theorem u94 : ¬P 15728640 491520 :=
  win 131072 (j 22 z o) (by decide +kernel)
private theorem u95 : ¬P 15990784 237568 :=
  win 65536 (j 21 z o) (by decide +kernel)
private theorem u96 : ¬P 15794176 428032 :=
  win 165888 (j 22 z (j 16 z (j 20 z o))) (by decide +kernel)
private theorem u97 : ¬P 16056320 174080 :=
  win 174080 (j 22 z (j 16 z (j 18 z (j 20 z o)))) (by decide +kernel)
private theorem u98 : ¬P 16090112 141344 :=
  win 32 (j 10 (j 17 (j 11 (j 13 (r u93) z) z) (j 11 (j 13 (r u94) (r u95)) (j 13 (r u96) (r u97)))) o) (by decide +kernel)
private theorem u99 : ¬P 7372832 8586305 :=
  win 65536 (j 21 z (j 15 z o)) (by decide +kernel)
private theorem u100 : ¬P 3145728 4292608 :=
  win 4259840 (j 21 z o) (by decide +kernel)
private theorem u101 : ¬P 7340032 8617984 :=
  win 65536 (j 21 z o) (by decide +kernel)
private theorem u102 : ¬P 3211264 4360192 :=
  win 4194304 (j 21 z o) (by decide +kernel)
private theorem u103 : ¬P 7405568 8554496 :=
  win 8554496 (j 16 z (j 20 z (j 22 z o))) (by decide +kernel)
private theorem u104 : ¬P 7439360 8521760 :=
  win 32 (j 10 (j 17 (j 11 (j 23 (r u100) z) z) (j 11 (j 23 z (r u101)) (j 23 (r u102) (r u103)))) o) (by decide +kernel)
private theorem u105 : ¬P 1081344 2163712 :=
  win 2097152 (j 20 z o) (by decide +kernel)
private theorem u106 : ¬P 3178496 4260864 :=
  win 4260864 (j 15 z (j 21 z o)) (by decide +kernel)
private theorem u107 : ¬P 1146880 2231296 :=
  win 1024 (j 15 z o) (by decide +kernel)
private theorem u108 : ¬P 3244032 4328448 :=
  win 4195328 (j 15 z (j 21 z o)) (by decide +kernel)
private theorem u109 : ¬P 1082368 2164768 :=
  win 65536 (j 15 z o) (by decide +kernel)
private theorem u110 : ¬P 1147904 2230304 :=
  win 2230304 (j 10 z (j 16 z (j 20 z o))) (by decide +kernel)
private theorem u111 : ¬P 7439392 8521793 :=
  win 8388673 (j 5 (j 11 (j 17 (j 22 (r u105) (r u106)) z) (j 17 z (j 22 (r u107) (r u108)))) (j 22 (j 11 z (j 17 (r u109) (r u110))) o)) (by decide +kernel)
private theorem u112 : ¬P 16090144 141377 :=
  win 8192 (j 18 (j 17 z (j 11 (j 0 z (j 6 z (r u99))) (j 0 (j 6 (r u104) z) (j 6 z (r u111))))) o) (by decide +kernel)
private theorem u113 : ¬P 11567104 4523008 :=
  win 66560 (j 15 z (j 21 z o)) (by decide +kernel)
private theorem u114 : ¬P 11568128 4524064 :=
  win 65536 (j 15 z (j 21 z o)) (by decide +kernel)
private theorem u115 : ¬P 16221184 14368 :=
  win 4096 (j 17 (j 13 (j 5 (j 11 (r u113) z) (j 11 z (r u114))) z) o) (by decide +kernel)
private theorem u116 : ¬P 15761408 459776 :=
  win 131072 (j 22 z o) (by decide +kernel)
private theorem u117 : ¬P 15826944 396288 :=
  win 262144 (j 23 (j 10 (j 11 (j 17 (r u100) z) (j 17 z (r u102))) (j 11 (j 17 (r u106) z) (j 17 z (r u108)))) o) (by decide +kernel)
private theorem u118 : ¬P 16229376 6432 :=
  win 4384 (j 17 (j 11 (j 13 (j 10 (r u93) (r u113)) z) z) (j 10 (j 11 (j 13 (r u94) (r u95)) (j 13 (r u96) (r u97))) (j 13 (j 11 (r u116) (r u117)) o))) (by decide +kernel)
private theorem u119 : ¬P 16023552 205824 :=
  win 139264 (j 22 z (j 18 z o)) (by decide +kernel)
private theorem u120 : ¬P 16223232 12384 :=
  win 4160 (j 17 (j 13 (j 5 (j 11 (r u113) z) (j 11 z (r u114))) z) (j 11 (j 5 (j 13 (r u116) (r u119)) z) o)) (by decide +kernel)
private theorem u121 : ¬P 6291456 9633792 :=
  win 8519680 (j 22 z o) (by decide +kernel)
private theorem u122 : ¬P 16187392 47104 :=
  win 8192 (j 18 (j 12 (j 15 (j 11 (r u121) z) (j 11 (r u101) (r u103))) z) o) (by decide +kernel)
private theorem u123 : ¬P 12582912 2490368 :=
  win 2228224 (j 22 z o) (by decide +kernel)
private theorem u124 : ¬P 12845056 2236416 :=
  win 2236416 (j 18 z (j 22 z o)) (by decide +kernel)
private theorem u125 : ¬P 14680064 1507328 :=
  win 131072 (j 22 z o) (by decide +kernel)
private theorem u126 : ¬P 12713984 2428928 :=
  win 2097152 (j 22 z o) (by decide +kernel)
private theorem u127 : ¬P 14811136 1380352 :=
  win 1380352 (j 17 z (j 21 z (j 23 z o))) (by decide +kernel)
private theorem u128 : ¬P 12976128 2174976 :=
  win 2105344 (j 18 z (j 22 z o)) (by decide +kernel)
private theorem u129 : ¬P 16195584 39168 :=
  win 35072 (j 16 (j 12 (j 20 (j 13 (r u123) (r u124)) z) z) (j 13 (j 12 (j 20 z (r u125)) (j 20 (r u126) (r u127))) (j 20 (j 12 z (r u128)) o))) (by decide +kernel)
private theorem u130 : ¬P 16231424 4448 :=
  win 32 (j 10 (j 6 (j 12 (j 8 (r u97) z) (j 8 (r u122) (r u129))) z) o) (by decide +kernel)
private theorem u131 : ¬P 7372800 8586240 :=
  win 66560 (j 21 z (j 15 z o)) (by decide +kernel)
private theorem u132 : ¬P 7441408 8523872 :=
  win 4160 (j 11 (j 5 (j 17 (j 23 (r u106) z) (j 23 z (r u131))) z) o) (by decide +kernel)
private theorem u133 : ¬P 7441440 8523841 :=
  win 8392769 (j 11 (j 5 (j 17 (j 22 (r u105) (r u106)) z) z) (j 5 (j 17 z (j 22 (r u107) (r u108))) (j 22 (j 17 (r u109) (r u110)) o))) (by decide +kernel)
private theorem u134 : ¬P 16223264 12353 :=
  win 8192 (j 18 (j 6 (j 0 (j 12 (r u104) z) z) (j 0 (j 12 z (r u132)) (j 12 (r u111) (r u133)))) o) (by decide +kernel)
private theorem u135 : P 16231456 4417 :=
  lose (j 12 (j 8 (j 0 (j 6 (r u98) z) (j 6 z (r u112))) z) (j 6 (j 0 (j 8 (r u115) (r u118)) z) (j 0 (j 8 (r u120) (r u130)) (j 8 (r u134) o)))) (by decide +kernel)
private theorem u136 : ¬P 361473 141344 :=
  win 2048 (j 10 z (j 16 z o)) (by decide +kernel)
private theorem u137 : ¬P 230401 268320 :=
  win 2048 (j 16 z (j 10 z o)) (by decide +kernel)
private theorem u138 : ¬P 492545 14368 :=
  win 4096 (j 17 z o) (by decide +kernel)
private theorem u139 : ¬P 361505 141376 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u140 : ¬P 33793 67616 :=
  win 65536 (j 15 z o) (by decide +kernel)
private theorem u141 : ¬P 33 1088 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u142 : ¬P 33825 67648 :=
  win 65536 (j 15 (j 6 z (j 11 (r u141) z)) o) (by decide +kernel)
private theorem u143 : ¬P 35873 69696 :=
  win 69632 (j 11 (j 6 z (j 15 (r u141) z)) (j 15 z o)) (by decide +kernel)
private theorem u144 : ¬P 232481 266304 :=
  win 262144 (j 17 (j 6 (j 12 (r u140) z) (j 12 (r u142) (r u143))) o) (by decide +kernel)
private theorem u145 : P 494625 12352 :=
  lose (j 6 (j 12 (j 13 z (r u136)) (j 13 (r u137) (r u138))) (j 12 (j 13 z (r u139)) (j 13 (r u144) o))) (by decide +kernel)
private theorem u146 : ¬P 7372801 8586272 :=
  win 66560 (j 21 z (j 15 z o)) (by decide +kernel)
private theorem u147 : ¬P 15761409 459808 :=
  win 131072 (j 22 z o) (by decide +kernel)
private theorem u148 : ¬P 15892481 332832 :=
  win 332800 (j 21 z (j 15 z (j 17 z (j 23 z o)))) (by decide +kernel)
private theorem u149 : ¬P 15961121 266304 :=
  win 64 (j 5 z (j 11 (j 18 (j 12 (r u146) z) (j 12 (r u147) (r u148))) o)) (by decide +kernel)
private theorem u150 : ¬P 1081345 2163744 :=
  win 2097152 (j 20 z o) (by decide +kernel)
private theorem u151 : ¬P 1082369 2164768 :=
  win 65536 (j 15 z o) (by decide +kernel)
private theorem u152 : ¬P 1147905 2230304 :=
  win 2230272 (j 10 z (j 16 z (j 20 z o))) (by decide +kernel)
private theorem u153 : ¬P 7439361 8521760 :=
  win 8388608 (j 22 (j 5 z (j 11 (j 17 (r u150) z) (j 17 (r u151) (r u152)))) o) (by decide +kernel)
private theorem u154 : ¬P 7439393 8521792 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u155 : ¬P 3178497 4260896 :=
  win 4260864 (j 15 z (j 21 z o)) (by decide +kernel)
private theorem u156 : ¬P 7441441 8523840 :=
  win 4160 (j 5 z (j 11 (j 17 (j 23 (r u155) z) (j 23 z (r u146))) o)) (by decide +kernel)
private theorem u157 : ¬P 16223265 12352 :=
  win 8192 (j 18 (j 6 (j 12 (r u153) z) (j 12 (r u154) (r u156))) o) (by decide +kernel)
private theorem u158 : ¬P 3178529 4260928 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u159 : ¬P 7372833 8586304 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u160 : ¬P 3179553 4261952 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u161 : ¬P 3179617 4262016 :=
  win 4259840 (j 15 z (j 21 z o)) (by decide +kernel)
private theorem u162 : ¬P 3245089 4327488 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u163 : ¬P 32801 1115200 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u164 : ¬P 33825 1116224 :=
  win 1114112 (j 15 (j 6 z (j 11 (r u141) z)) o) (by decide +kernel)
private theorem u165 : ¬P 97 3200 :=
  win 1024 (j 5 z o) (by decide +kernel)
private theorem u166 : ¬P 33889 1116288 :=
  win 1114112 (j 15 (j 7 (j 11 (r u141) z) (j 11 z (r u165))) o) (by decide +kernel)
private theorem u167 : ¬P 3245153 4327552 :=
  win 4194304 (j 21 (j 17 (j 11 (j 7 (r u163) z) (j 7 (r u164) (r u166))) z) o) (by decide +kernel)
private theorem u168 : ¬P 15961185 266368 :=
  win 266240 (j 11 (j 7 (j 17 (j 23 (r u158) z) (j 23 z (r u159))) z) (j 17 (j 23 (j 7 (r u160) (r u161)) z) (j 23 (j 7 (r u162) (r u167)) o))) (by decide +kernel)
private theorem u169 : P 16227425 8320 :=
  lose (j 7 (j 13 (r u149) (r u157)) (j 13 (r u168) o)) (by decide +kernel)
private theorem u170 : P 494625 12354 :=
  lose (j 6 (j 1 z (j 12 (j 13 z (r u85)) (j 13 (r u69) (r u86)))) (j 12 (j 13 z (j 1 (r u50) (r u87))) (j 1 (j 13 (r u70) (r u90)) (j 13 (r u76) o)))) (by decide +kernel)
private theorem u171 : ¬P 11567136 4523073 :=
  win 65536 (j 15 z (j 21 z o)) (by decide +kernel)
private theorem u172 : ¬P 15761440 459841 :=
  win 131072 (j 22 z o) (by decide +kernel)
private theorem u173 : ¬P 11568160 4524097 :=
  win 65 (j 5 (j 16 z (j 22 z (j 18 z (j 11 (r u113) z)))) o) (by decide +kernel)
private theorem u174 : ¬P 15961120 266305 :=
  win 4096 (j 11 (j 0 z (j 6 z (j 17 (j 18 z (r u171)) (j 18 (r u99) (r u172))))) (j 17 (j 18 z (j 0 (j 6 (r u114) z) (j 6 z (r u173)))) o)) (by decide +kernel)
private theorem u175 : ¬P 15958016 269312 :=
  win 1024 (j 15 (j 11 (j 18 (j 12 (r u121) z) (j 12 (r u125) (r u127))) z) o) (by decide +kernel)
private theorem u176 : ¬P 15960064 267328 :=
  win 266304 (j 17 (j 11 (j 23 (j 10 (r u100) (r u106)) z) z) (j 11 (j 23 z (j 10 (r u101) (r u131))) (j 23 (j 10 (r u102) (r u108)) o))) (by decide +kernel)
private theorem u177 : ¬P 16220160 15360 :=
  win 4096 (j 17 (j 11 (j 13 (j 10 (r u93) (r u113)) z) z) o) (by decide +kernel)
private theorem u178 : ¬P 13631488 2523136 :=
  win 262144 (j 23 z o) (by decide +kernel)
private theorem u179 : ¬P 13893632 2269184 :=
  win 139264 (j 18 z (j 22 z o)) (by decide +kernel)
private theorem u180 : ¬P 16224256 11392 :=
  win 2176 (j 16 (j 10 (j 12 (j 13 (r u178) (r u179)) z) z) (j 12 (j 10 (j 13 (r u94) (r u95)) (j 13 (r u116) (r u119))) o)) (by decide +kernel)
private theorem u181 : ¬P 16222208 13376 :=
  win 4160 (j 17 (j 11 (j 13 (j 10 (r u93) (r u113)) z) z) (j 11 (j 10 (j 13 (r u94) (r u95)) (j 13 (r u116) (r u119))) o)) (by decide +kernel)
private theorem u182 : ¬P 15859712 364544 :=
  win 331776 (j 21 z (j 17 z (j 23 z o))) (by decide +kernel)
private theorem u183 : ¬P 16226304 9408 :=
  win 9408 (j 15 (j 11 (j 18 (j 12 (r u121) z) (j 12 (r u125) (r u127))) z) (j 18 (j 12 (j 11 (r u101) (r u103)) z) (j 11 (j 12 (r u94) (r u182)) (j 12 (r u96) o)))) (by decide +kernel)
private theorem u184 : ¬P 16227360 8385 :=
  win 1 (j 5 (j 13 (j 7 (j 6 (r u175) (r u176)) z) (j 6 (j 7 (r u177) (r u180)) (j 7 (r u181) (r u183)))) o) (by decide +kernel)
private theorem u185 : ¬P 7372801 8586274 :=
  win 66560 (j 21 z (j 15 z o)) (by decide +kernel)
private theorem u186 : ¬P 15761409 459810 :=
  win 131072 (j 22 z o) (by decide +kernel)
private theorem u187 : ¬P 15892481 332834 :=
  win 332800 (j 21 z (j 15 z (j 17 z (j 23 z o)))) (by decide +kernel)
private theorem u188 : ¬P 15961121 266306 :=
  win 64 (j 5 z (j 11 (j 1 z (j 18 (j 12 (r u185) z) (j 12 (r u186) (r u187)))) o)) (by decide +kernel)
private theorem u189 : ¬P 1081345 2163746 :=
  win 66560 (j 15 z o) (by decide +kernel)
private theorem u190 : ¬P 1082369 2164770 :=
  win 65536 (j 15 z o) (by decide +kernel)
private theorem u191 : ¬P 1147905 2230306 :=
  win 2230272 (j 10 z (j 16 z (j 20 z o))) (by decide +kernel)
private theorem u192 : ¬P 7439361 8521762 :=
  win 8388608 (j 22 (j 5 z (j 1 z (j 11 (j 17 (r u189) z) (j 17 (r u190) (r u191))))) o) (by decide +kernel)
private theorem u193 : ¬P 16223265 12354 :=
  win 8256 (j 5 z (j 11 (j 1 z (j 18 (j 12 (r u185) z) (j 12 (r u186) (r u187)))) (j 18 (j 1 z (j 12 (r u192) z)) o))) (by decide +kernel)
private theorem u194 : ¬P 15827968 395296 :=
  win 262176 (j 10 (j 17 (j 11 (j 23 (r u100) z) z) (j 11 (j 23 z (r u101)) (j 23 (r u102) (r u103)))) (j 23 (j 11 (j 17 (r u106) z) (j 17 z (r u108))) o)) (by decide +kernel)
private theorem u195 : ¬P 15959040 268320 :=
  win 266272 (j 17 (j 11 (j 23 (j 10 (r u100) (r u106)) z) z) (j 10 (j 11 (j 23 z (r u101)) (j 23 (r u102) (r u103))) (j 23 (j 11 z (r u108)) o))) (by decide +kernel)
private theorem u196 : ¬P 15892480 332800 :=
  win 332800 (j 21 z (j 15 z (j 17 z (j 23 z o)))) (by decide +kernel)
private theorem u197 : ¬P 15961088 266336 :=
  win 64 (j 11 (j 5 (j 18 (j 12 (r u131) z) (j 12 (r u116) (r u196))) z) o) (by decide +kernel)
private theorem u198 : ¬P 15961185 266370 :=
  win 130 (j 6 (j 0 (j 18 (j 12 (r u104) z) (j 12 (r u194) (r u195))) z) (j 0 (j 12 z (j 18 (r u132) (r u197))) o)) (by decide +kernel)
private theorem u199 : P 16227425 8322 :=
  lose (j 1 (j 13 (j 7 (r u174) z) (j 7 (r u134) (r u184))) (j 7 (j 13 (r u188) (r u193)) (j 13 (r u198) o))) (by decide +kernel)
private theorem u200 : ¬P 15961123 266308 :=
  win 68 (j 5 z (j 1 z (j 11 (j 18 (j 12 (r u185) z) (j 12 (r u186) (r u187))) o))) (by decide +kernel)
private theorem u201 : ¬P 16223267 12356 :=
  win 8260 (j 5 z (j 1 z (j 11 (j 18 (j 12 (r u185) z) (j 12 (r u186) (r u187))) (j 18 (j 12 (r u192) z) o)))) (by decide +kernel)
private theorem u202 : ¬P 11567137 4523074 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u203 : ¬P 7372833 8586306 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u204 : ¬P 15761441 459842 :=
  win 131072 (j 22 z o) (by decide +kernel)
private theorem u205 : ¬P 11567139 4523076 :=
  win 68 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u206 : ¬P 7372835 8586308 :=
  win 68 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u207 : ¬P 15761443 459844 :=
  win 131072 (j 22 z o) (by decide +kernel)
private theorem u208 : ¬P 11568161 4524098 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u209 : ¬P 11568225 4524162 :=
  win 2178 (j 10 z (j 0 z (j 6 z o))) (by decide +kernel)
private theorem u210 : ¬P 11568163 4524100 :=
  win 68 (j 5 z (j 1 z o)) (by decide +kernel)
private theorem u211 : ¬P 11568227 4524164 :=
  win 65536 (j 15 z (j 21 z o)) (by decide +kernel)
private theorem u212 : ¬P 15961187 266372 :=
  win 4096 (j 11 (j 7 (j 2 (j 17 (j 18 z (r u202)) (j 18 (r u203) (r u204))) (j 17 (j 18 z (r u205)) (j 18 (r u206) (r u207)))) z) (j 17 (j 18 z (j 2 (j 7 (r u208) (r u209)) (j 7 (r u210) (r u211)))) o)) (by decide +kernel)
private theorem u213 : ¬P 3178531 4260932 :=
  win 4260932 (j 1 z (j 5 z (j 15 z (j 21 z o)))) (by decide +kernel)
private theorem u214 : ¬P 3178535 4261064 :=
  win 4259840 (j 15 z (j 21 z o)) (by decide +kernel)
private theorem u215 : ¬P 7372839 8586440 :=
  win 65536 (j 21 z (j 15 z o)) (by decide +kernel)
private theorem u216 : ¬P 3179555 4261956 :=
  win 4259840 (j 15 z (j 21 z o)) (by decide +kernel)
private theorem u217 : ¬P 3179619 4262020 :=
  win 4259840 (j 15 z (j 21 z o)) (by decide +kernel)
private theorem u218 : ¬P 3179623 4262024 :=
  win 4259840 (j 15 z (j 21 z o)) (by decide +kernel)
private theorem u219 : ¬P 3245091 4327492 :=
  win 68 (j 5 z (j 1 z o)) (by decide +kernel)
private theorem u220 : ¬P 32801 1115202 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u221 : ¬P 32803 1115204 :=
  win 68 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u222 : ¬P 33825 1116226 :=
  win 1114176 (j 5 z (j 15 z o)) (by decide +kernel)
private theorem u223 : ¬P 33889 1116290 :=
  win 2178 (j 10 z (j 0 z (j 6 z o))) (by decide +kernel)
private theorem u224 : ¬P 33 1090 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u225 : ¬P 35 1092 :=
  win 1092 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u226 : ¬P 33827 1116228 :=
  win 1114112 (j 15 (j 6 z (j 11 (j 2 (r u224) (r u225)) z)) o) (by decide +kernel)
private theorem u227 : ¬P 97 3202 :=
  win 1024 (j 5 z o) (by decide +kernel)
private theorem u228 : ¬P 99 3204 :=
  win 1028 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u229 : ¬P 33891 1116292 :=
  win 1114112 (j 15 (j 2 (j 7 (j 11 (r u224) z) (j 11 z (r u227))) (j 7 (j 11 (r u225) z) (j 11 z (r u228)))) o) (by decide +kernel)
private theorem u230 : ¬P 3245155 4327556 :=
  win 4194304 (j 21 (j 17 (j 11 (j 7 (j 2 (r u220) (r u221)) z) (j 2 (j 7 (r u222) (r u223)) (j 7 (r u226) (r u229)))) z) o) (by decide +kernel)
private theorem u231 : ¬P 32807 1115336 :=
  win 64 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u232 : ¬P 1057 34882 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u233 : ¬P 1121 34946 :=
  win 34946 (j 0 z (j 6 z (j 10 z o))) (by decide +kernel)
private theorem u234 : ¬P 33895 1116296 :=
  win 1114120 (j 2 (j 11 (j 7 (j 15 (r u224) z) z) (j 7 (j 15 z (r u232)) (j 15 (r u227) (r u233)))) (j 15 (j 7 (j 11 (r u225) z) (j 11 z (r u228))) o)) (by decide +kernel)
private theorem u235 : ¬P 3245159 4327560 :=
  win 4194304 (j 21 (j 17 (j 7 (j 3 (j 11 (r u221) (r u226)) z) (j 11 (j 3 z (r u231)) (j 3 (r u229) (r u234)))) z) o) (by decide +kernel)
private theorem u236 : ¬P 15961191 266376 :=
  win 266240 (j 11 (j 3 (j 7 (j 17 (j 23 (r u213) z) (j 23 z (r u206))) z) (j 7 z (j 17 (j 23 (r u214) z) (j 23 z (r u215))))) (j 17 (j 23 (j 7 (j 3 (r u216) z) (j 3 (r u217) (r u218))) z) (j 23 (j 7 (j 3 (r u219) z) (j 3 (r u230) (r u235))) o))) (by decide +kernel)
private theorem u237 : ¬P 16227427 8324 :=
  win 4 (j 1 (j 13 (j 7 (r u174) z) (j 7 (r u134) (r u184))) o) (by decide +kernel)
private theorem u238 : P 16227431 8328 :=
  lose (j 7 (j 3 (j 13 (r u200) (r u201)) z) (j 13 (j 3 (r u212) (r u236)) (j 3 (r u237) o))) (by decide +kernel)
private theorem u239 : ¬P 1083392 35722304 :=
  win 35651584 (j 20 z o) (by decide +kernel)
private theorem u240 : ¬P 101746688 136385600 :=
  win 134217728 (j 26 (j 10 z (j 16 z (j 6 z (j 12 z (j 21 z (r u239)))))) o) (by decide +kernel)
private theorem u241 : ¬P 103843840 138482752 :=
  win 134217728 (j 26 (j 10 z (j 16 z (j 6 z (j 12 z (j 22 (r u239) z))))) o) (by decide +kernel)
private theorem u242 : ¬P 510756864 8524864 :=
  win 8519680 (j 16 z (j 22 (j 10 z (j 6 z (j 12 z (j 28 (r u240) z)))) (j 28 (j 10 z (j 6 z (j 12 z (r u241)))) o))) (by decide +kernel)
private theorem u243 : ¬P 201326592 308281344 :=
  win 272629760 (j 27 z o) (by decide +kernel)
private theorem u244 : ¬P 469762048 48234496 :=
  win 4194304 (j 27 z o) (by decide +kernel)
private theorem u245 : ¬P 473956352 44171264 :=
  win 44171264 (j 22 z (j 26 z (j 28 z o))) (by decide +kernel)
private theorem u246 : ¬P 510656512 8617984 :=
  win 32768 (j 20 (j 16 (j 23 (j 17 (r u243) z) (j 17 (r u244) (r u245))) z) o) (by decide +kernel)
private theorem u247 : ¬P 100663296 137363456 :=
  win 136314880 (j 26 z o) (by decide +kernel)
private theorem u248 : ¬P 101711872 136347648 :=
  win 136347648 (j 20 z (j 26 z o)) (by decide +kernel)
private theorem u249 : ¬P 234881024 275775488 :=
  win 2097152 (j 26 z o) (by decide +kernel)
private theorem u250 : ¬P 102760448 139526144 :=
  win 134217728 (j 26 z o) (by decide +kernel)
private theorem u251 : ¬P 236978176 273743872 :=
  win 273743872 (j 21 z (j 25 z (j 27 z o))) (by decide +kernel)
private theorem u252 : ¬P 103809024 138510336 :=
  win 134250496 (j 20 z (j 26 z o)) (by decide +kernel)
private theorem u253 : ¬P 510689280 8586240 :=
  win 8520704 (j 22 (j 16 (j 28 (j 15 (r u247) (r u248)) z) z) (j 15 (j 16 (j 28 z (r u249)) (j 28 (r u250) (r u251))) (j 28 (j 16 z (r u252)) o))) (by decide +kernel)
private theorem u254 : ¬P 369098752 145752064 :=
  win 2097152 (j 26 z o) (by decide +kernel)
private theorem u255 : ¬P 370147328 144736256 :=
  win 2129920 (j 20 z (j 26 z o)) (by decide +kernel)
private theorem u256 : ¬P 519045120 491520 :=
  win 131072 (j 22 (j 16 (j 18 (j 15 (r u254) (r u255)) z) z) o) (by decide +kernel)
private theorem u257 : ¬P 436207616 80740352 :=
  win 8388608 (j 28 z o) (by decide +kernel)
private theorem u258 : ¬P 444596224 72613888 :=
  win 4456448 (j 23 z (j 27 z o)) (by decide +kernel)
private theorem u259 : ¬P 503316480 15728640 :=
  win 4194304 (j 27 z o) (by decide +kernel)
private theorem u260 : ¬P 511705088 7602176 :=
  win 2097152 (j 26 z o) (by decide +kernel)
private theorem u261 : ¬P 504365056 14712832 :=
  win 4194304 (j 27 z o) (by decide +kernel)
private theorem u262 : ¬P 512753664 6586368 :=
  win 4456448 (j 27 z (j 23 z o)) (by decide +kernel)
private theorem u263 : ¬P 519176192 364544 :=
  win 69632 (j 21 (j 15 (j 17 (j 18 (r u257) (r u258)) z) z) (j 17 (j 15 (j 18 (r u259) (r u260)) (j 18 (r u261) (r u262))) o)) (by decide +kernel)
private theorem u264 : ¬P 370180096 144770048 :=
  win 2097152 (j 20 z (j 26 z o)) (by decide +kernel)
private theorem u265 : ¬P 519077888 459776 :=
  win 131072 (j 22 (j 18 (j 10 (j 16 (r u255) z) (j 16 z (r u264))) z) o) (by decide +kernel)
private theorem u266 : ¬P 507510784 11665408 :=
  win 10616832 (j 26 z (j 22 z (j 28 z o))) (by decide +kernel)
private theorem u267 : ¬P 402653184 79691776 :=
  win 71303168 (j 27 z o) (by decide +kernel)
private theorem u268 : ¬P 411041792 71565312 :=
  win 71565312 (j 23 z (j 27 z o)) (by decide +kernel)
private theorem u269 : ¬P 406847488 77725696 :=
  win 67108864 (j 27 z o) (by decide +kernel)
private theorem u270 : ¬P 415236096 69599232 :=
  win 67371008 (j 23 z (j 27 z o)) (by decide +kernel)
private theorem u271 : ¬P 515899392 3538944 :=
  win 1048576 (j 25 (j 17 (j 21 (j 18 (r u267) (r u268)) z) (j 21 z (j 18 (r u269) (r u270)))) o) (by decide +kernel)
private theorem u272 : ¬P 519208960 332800 :=
  win 70656 (j 21 (j 15 (j 17 (j 18 (r u257) (r u258)) z) z) (j 15 (j 17 (j 18 (r u259) (r u260)) (j 18 (r u266) (r u271))) (j 17 (j 18 (r u261) (r u262)) o))) (by decide +kernel)
private theorem u273 : ¬P 519276544 267328 :=
  win 64 (j 11 (j 18 (j 12 (j 10 (r u246) (r u253)) z) (j 10 (j 12 (r u256) (r u263)) (j 12 (r u265) (r u272)))) o) (by decide +kernel)
private theorem u274 : ¬P 370148416 144738338 :=
  win 2097152 (j 20 z (j 26 z o)) (by decide +kernel)
private theorem u275 : ¬P 235930688 274761762 :=
  win 2097152 (j 26 z (j 20 z o)) (by decide +kernel)
private theorem u276 : ¬P 504366144 14714914 :=
  win 4194304 (j 27 z o) (by decide +kernel)
private theorem u277 : ¬P 370181184 144771106 :=
  win 65536 (j 15 z o) (by decide +kernel)
private theorem u278 : ¬P 510755904 8521762 :=
  win 131072 (j 16 (j 5 z (j 11 z (j 1 z (j 22 (j 23 z (r u274)) (j 23 (r u275) (r u276)))))) (j 22 (j 5 z (j 11 z (j 1 z (j 23 z (r u277))))) o)) (by decide +kernel)
private theorem u279 : ¬P 34604096 69240866 :=
  win 67108864 (j 25 z o) (by decide +kernel)
private theorem u280 : ¬P 34636864 69273634 :=
  win 2097152 (j 20 z o) (by decide +kernel)
private theorem u281 : ¬P 33856 1116194 :=
  win 1114112 (j 15 z o) (by decide +kernel)
private theorem u282 : ¬P 36734016 71370786 :=
  win 71303168 (j 21 (j 5 z (j 11 z (j 1 z (j 16 z (j 25 (r u281) z))))) (j 25 z o)) (by decide +kernel)
private theorem u283 : ¬P 238060608 272697378 :=
  win 268435456 (j 27 (j 5 z (j 11 z (j 1 z (j 16 (j 22 (r u279) z) (j 22 (r u280) (r u282)))))) o) (by decide +kernel)
private theorem u284 : ¬P 33588288 68225058 :=
  win 65536 (j 15 z o) (by decide +kernel)
private theorem u285 : ¬P 99392 3278882 :=
  win 1048576 (j 15 z o) (by decide +kernel)
private theorem u286 : ¬P 34702400 69339170 :=
  win 67108864 (j 25 (j 11 z (j 5 z (j 1 z (j 17 (j 21 (r u281) z) (j 21 z (r u285)))))) o) (by decide +kernel)
private theorem u287 : ¬P 238126144 272762914 :=
  win 272629760 (j 21 (j 5 z (j 11 z (j 1 z (j 17 (j 27 (r u284) z) z)))) (j 27 (j 11 z (j 5 z (j 1 z (j 17 (r u280) (r u286))))) o)) (by decide +kernel)
private theorem u288 : ¬P 519144512 395298 :=
  win 262144 (j 23 (j 11 z (j 5 z (j 1 z (j 17 (r u283) (r u287))))) o) (by decide +kernel)
private theorem u289 : ¬P 235929600 274759680 :=
  win 2129920 (j 26 z (j 20 z o)) (by decide +kernel)
private theorem u290 : ¬P 238092288 272795648 :=
  win 133120 (j 16 (j 15 (j 22 (j 28 (r u247) z) (j 28 z (r u249))) (j 22 (j 28 (r u248) z) (j 28 z (r u289)))) o) (by decide +kernel)
private theorem u291 : ¬P 510722048 8554496 :=
  win 8521728 (j 22 (j 16 (j 28 (j 15 (r u247) (r u248)) z) z) (j 16 (j 28 z (j 15 (r u249) (r u289))) (j 28 (j 15 (r u250) (r u252)) o))) (by decide +kernel)
private theorem u292 : ¬P 510757888 8523872 :=
  win 32 (j 10 (j 17 z (j 6 (j 12 (j 23 (r u290) (r u291)) z) z)) o) (by decide +kernel)
private theorem u293 : ¬P 510757952 8523810 :=
  win 4096 (j 11 z o) (by decide +kernel)
private theorem u294 : ¬P 519110656 428032 :=
  win 133120 (j 22 (j 16 (j 18 (j 15 (r u254) (r u255)) z) z) (j 16 (j 15 (j 18 (r u259) (r u260)) (j 18 (r u261) (r u262))) o)) (by decide +kernel)
private theorem u295 : ¬P 505413632 13697024 :=
  win 5308416 (j 27 z (j 21 z (j 25 z o))) (by decide +kernel)
private theorem u296 : ¬P 519241728 301056 :=
  win 301056 (j 20 (j 16 (j 23 (j 17 (r u243) z) (j 17 (r u244) (r u245))) z) (j 23 (j 17 (j 16 (r u249) (r u251)) z) (j 16 (j 17 (r u259) (r u266)) (j 17 (r u295) o)))) (by decide +kernel)
private theorem u297 : ¬P 519277568 266336 :=
  win 32 (j 10 (j 6 (j 18 (j 12 (r u291) z) (j 12 (r u294) (r u296))) z) o) (by decide +kernel)
private theorem u298 : P 519277632 266274 :=
  lose (j 5 (j 12 z (j 1 (j 18 (r u242) (r u273)) z)) (j 12 (j 1 z (j 18 (r u278) (r u288))) (j 18 (j 1 (r u292) (r u293)) (j 1 (r u297) o)))) (by decide +kernel)
private theorem u299 : ¬P 370148352 144738336 :=
  win 2097152 (j 20 z (j 26 z o)) (by decide +kernel)
private theorem u300 : ¬P 235930624 274761760 :=
  win 2097152 (j 26 z (j 20 z o)) (by decide +kernel)
private theorem u301 : ¬P 504366080 14714912 :=
  win 4194304 (j 27 z o) (by decide +kernel)
private theorem u302 : ¬P 370181120 144771104 :=
  win 2080 (j 10 (j 21 z (j 27 z (j 23 z (j 16 (r u255) z)))) o) (by decide +kernel)
private theorem u303 : ¬P 510755840 8521760 :=
  win 131072 (j 16 (j 5 z (j 11 z (j 22 (j 23 z (r u299)) (j 23 (r u300) (r u301))))) (j 22 (j 23 z (j 5 (j 11 (r u264) z) (j 11 z (r u302)))) o)) (by decide +kernel)
private theorem u304 : ¬P 238059520 272696320 :=
  win 1024 (j 15 (j 22 (j 16 (j 28 (r u247) z) z) (j 16 (j 28 z (r u249)) (j 28 (r u250) (r u251)))) o) (by decide +kernel)
private theorem u305 : ¬P 238125056 272763904 :=
  win 133120 (j 16 (j 10 (j 22 (j 28 (r u248) z) (j 28 z (r u289))) z) o) (by decide +kernel)
private theorem u306 : ¬P 34603008 69238784 :=
  win 67108864 (j 25 z o) (by decide +kernel)
private theorem u307 : ¬P 36700160 71401472 :=
  win 32768 (j 20 z o) (by decide +kernel)
private theorem u308 : ¬P 34635776 69272576 :=
  win 2097152 (j 20 z o) (by decide +kernel)
private theorem u309 : ¬P 36732928 71369728 :=
  win 71369728 (j 15 z (j 21 z (j 25 z o))) (by decide +kernel)
private theorem u310 : ¬P 238060544 272697376 :=
  win 268437536 (j 10 (j 16 (j 22 (j 27 (r u306) (r u248)) z) (j 22 z (j 27 (r u307) (r u252)))) (j 27 (j 16 z (j 22 (r u308) (r u309))) o)) (by decide +kernel)
private theorem u311 : ¬P 238126080 272762912 :=
  win 268568608 (j 16 (j 10 (j 22 (j 27 (r u306) (r u248)) z) z) (j 10 (j 22 z (j 27 (r u307) (r u252))) (j 27 (j 22 (r u308) (r u309)) o))) (by decide +kernel)
private theorem u312 : ¬P 519144448 395296 :=
  win 262144 (j 23 (j 11 (j 5 (j 17 (r u304) z) z) (j 5 (j 17 z (r u305)) (j 17 (r u310) (r u311)))) o) (by decide +kernel)
private theorem u313 : ¬P 519275520 268320 :=
  win 32 (j 10 (j 18 (j 12 (j 11 (r u246) (r u291)) z) (j 11 (j 12 (r u256) (r u263)) (j 12 (r u294) (r u296)))) o) (by decide +kernel)
private theorem u314 : ¬P 506494976 12649472 :=
  win 8389632 (j 15 (j 22 (j 16 (j 28 (r u247) z) z) (j 16 (j 28 z (r u249)) (j 28 (r u250) (r u251)))) (j 28 (j 16 (j 22 (r u248) z) (j 22 z (r u252))) o)) (by decide +kernel)
private theorem u315 : ¬P 508559360 10649600 :=
  win 10649600 (j 26 z (j 20 z (j 22 z (j 28 z o)))) (by decide +kernel)
private theorem u316 : ¬P 510754816 8522752 :=
  win 2048 (j 16 (j 10 (j 23 (j 17 (r u289) z) (j 17 (r u261) (r u315))) z) o) (by decide +kernel)
private theorem u317 : ¬P 510755872 8521793 :=
  win 65 (j 5 (j 17 (j 11 (j 23 (r u304) (r u314)) z) (j 23 (j 11 z (r u305)) (j 11 (r u253) (r u316)))) o) (by decide +kernel)
private theorem u318 : ¬P 519144480 395329 :=
  win 262209 (j 23 (j 11 (j 5 (j 17 (r u304) z) z) (j 5 (j 17 z (r u305)) (j 17 (r u310) (r u311)))) (j 5 (j 17 (j 11 (r u314) z) (j 11 (r u253) (r u316))) o)) (by decide +kernel)
private theorem u319 : ¬P 510757920 8523841 :=
  win 4161 (j 11 (j 5 (j 23 (j 17 (r u304) z) (j 17 (r u314) (r u253))) z) (j 5 (j 17 z (j 23 (r u305) (r u316))) o)) (by decide +kernel)
private theorem u320 : P 519277600 266305 :=
  lose (j 6 (j 0 (j 18 (j 12 (r u303) z) (j 12 (r u312) (r u313))) z) (j 12 (j 0 z (j 18 (r u317) (r u318))) (j 18 (j 0 (r u292) (r u319)) (j 0 (r u297) o)))) (by decide +kernel)
private theorem u321 : ¬P 510755873 8521792 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u322 : ¬P 519144481 395328 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u323 : ¬P 370147361 144737344 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u324 : ¬P 235929633 274760768 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u325 : ¬P 504365089 14713920 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u326 : ¬P 370148385 144738368 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u327 : ¬P 235930657 274761792 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u328 : ¬P 504366113 14714944 :=
  win 4194304 (j 27 z o) (by decide +kernel)
private theorem u329 : ¬P 370148449 144738432 :=
  win 2097152 (j 20 z (j 26 z o)) (by decide +kernel)
private theorem u330 : ¬P 235930721 274761856 :=
  win 2097152 (j 26 z (j 20 z o)) (by decide +kernel)
private theorem u331 : ¬P 504366177 14715008 :=
  win 4194304 (j 27 z o) (by decide +kernel)
private theorem u332 : ¬P 370180129 144770112 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u333 : ¬P 370181153 144771136 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u334 : ¬P 370181217 144771200 :=
  win 2097152 (j 20 z (j 26 z o)) (by decide +kernel)
private theorem u335 : ¬P 510755937 8521856 :=
  win 131072 (j 16 (j 11 (j 7 (j 22 (j 23 z (r u323)) (j 23 (r u324) (r u325))) z) (j 7 (j 22 (j 23 z (r u326)) (j 23 (r u327) (r u328))) (j 22 (j 23 z (r u329)) (j 23 (r u330) (r u331))))) (j 22 (j 23 z (j 11 (j 7 (r u332) z) (j 7 (r u333) (r u334)))) o)) (by decide +kernel)
private theorem u336 : ¬P 238059553 272696384 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u337 : ¬P 238060577 272697408 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u338 : ¬P 238126113 272762944 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u339 : ¬P 34603041 69239872 :=
  win 2129920 (j 20 z o) (by decide +kernel)
private theorem u340 : ¬P 34635809 69272640 :=
  win 67175488 (j 5 z (j 15 z (j 25 z o))) (by decide +kernel)
private theorem u341 : ¬P 36732961 71369792 :=
  win 71369792 (j 5 z (j 15 z (j 21 z (j 25 z o)))) (by decide +kernel)
private theorem u342 : ¬P 34604065 69240896 :=
  win 67108864 (j 25 z o) (by decide +kernel)
private theorem u343 : ¬P 34604129 69240960 :=
  win 67108864 (j 25 z o) (by decide +kernel)
private theorem u344 : ¬P 34636833 69273664 :=
  win 2097152 (j 20 z o) (by decide +kernel)
private theorem u345 : ¬P 36733985 71370816 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u346 : ¬P 34636897 69273728 :=
  win 2097152 (j 20 z o) (by decide +kernel)
private theorem u347 : ¬P 36734049 71370880 :=
  win 71368704 (j 15 z (j 21 z (j 25 z o))) (by decide +kernel)
private theorem u348 : ¬P 238060641 272697472 :=
  win 268435456 (j 27 (j 11 (j 7 (j 16 (j 22 (r u339) z) (j 22 (r u340) (r u341))) z) (j 16 (j 22 (j 7 (r u342) (r u343)) z) (j 7 (j 22 (r u344) (r u345)) (j 22 (r u346) (r u347))))) o) (by decide +kernel)
private theorem u349 : ¬P 101711905 136348736 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u350 : ¬P 101712929 136349760 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u351 : ¬P 101712993 136349824 :=
  win 136314880 (j 20 z (j 26 z o)) (by decide +kernel)
private theorem u352 : ¬P 238126177 272763008 :=
  win 131072 (j 16 (j 11 (j 7 (j 22 (j 28 (r u349) z) (j 28 z (r u324))) z) (j 7 (j 22 (j 28 (r u350) z) (j 28 z (r u327))) (j 22 (j 28 (r u351) z) (j 28 z (r u330))))) o) (by decide +kernel)
private theorem u353 : ¬P 519144545 395392 :=
  win 262144 (j 23 (j 11 (j 7 (j 17 (r u336) z) z) (j 7 (j 17 (r u337) (r u338)) (j 17 (r u348) (r u352)))) o) (by decide +kernel)
private theorem u354 : ¬P 100663297 137363488 :=
  win 136314880 (j 26 z o) (by decide +kernel)
private theorem u355 : ¬P 234881025 275775520 :=
  win 273678336 (j 25 z (j 27 z o)) (by decide +kernel)
private theorem u356 : ¬P 102760449 139526176 :=
  win 5308416 (j 21 z (j 25 z o)) (by decide +kernel)
private theorem u357 : ¬P 236978177 273743904 :=
  win 273743872 (j 21 z (j 25 z (j 27 z o))) (by decide +kernel)
private theorem u358 : ¬P 238059521 272696352 :=
  win 1024 (j 15 (j 5 z (j 22 (j 16 (j 28 (r u354) z) z) (j 16 (j 28 z (r u355)) (j 28 (r u356) (r u357))))) o) (by decide +kernel)
private theorem u359 : ¬P 101711873 136347680 :=
  win 136347648 (j 20 z (j 26 z o)) (by decide +kernel)
private theorem u360 : ¬P 103809025 138510368 :=
  win 134250496 (j 20 z (j 26 z o)) (by decide +kernel)
private theorem u361 : ¬P 506494977 12649504 :=
  win 8389632 (j 15 (j 5 z (j 22 (j 16 (j 28 (r u354) z) z) (j 16 (j 28 z (r u355)) (j 28 (r u356) (r u357))))) (j 28 (j 5 z (j 16 (j 22 (r u359) z) (j 22 z (r u360)))) o)) (by decide +kernel)
private theorem u362 : ¬P 510689281 8586272 :=
  win 8520704 (j 22 (j 5 z (j 16 (j 28 (j 15 (r u354) (r u359)) z) z)) (j 15 (j 5 z (j 16 (j 28 z (r u355)) (j 28 (r u356) (r u357)))) (j 28 (j 5 z (j 16 z (r u360))) o))) (by decide +kernel)
private theorem u363 : ¬P 510757921 8523840 :=
  win 4160 (j 5 z (j 11 (j 23 (j 17 (r u358) z) (j 17 (r u361) (r u362))) o)) (by decide +kernel)
private theorem u364 : ¬P 506495009 12649536 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u365 : ¬P 510689313 8586304 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u366 : ¬P 510757985 8523904 :=
  win 4096 (j 11 (j 7 (j 23 (j 17 (r u336) z) (j 17 (r u364) (r u365))) z) o) (by decide +kernel)
private theorem u367 : ¬P 370147329 144736288 :=
  win 2129920 (j 20 z (j 26 z o)) (by decide +kernel)
private theorem u368 : ¬P 370180097 144770080 :=
  win 2097152 (j 20 z (j 26 z o)) (by decide +kernel)
private theorem u369 : ¬P 519077889 459808 :=
  win 131072 (j 22 (j 5 z (j 18 (j 10 (j 16 (r u367) z) (j 16 z (r u368))) z)) o) (by decide +kernel)
private theorem u370 : ¬P 436207617 80740384 :=
  win 8388608 (j 28 z o) (by decide +kernel)
private theorem u371 : ¬P 444596225 72613920 :=
  win 4456448 (j 23 z (j 27 z o)) (by decide +kernel)
private theorem u372 : ¬P 503316481 15728672 :=
  win 4194304 (j 27 z o) (by decide +kernel)
private theorem u373 : ¬P 511705089 7602208 :=
  win 2097152 (j 26 z o) (by decide +kernel)
private theorem u374 : ¬P 507510785 11665440 :=
  win 10616832 (j 26 z (j 22 z (j 28 z o))) (by decide +kernel)
private theorem u375 : ¬P 402653185 79691808 :=
  win 71303168 (j 27 z o) (by decide +kernel)
private theorem u376 : ¬P 411041793 71565344 :=
  win 71565312 (j 23 z (j 27 z o)) (by decide +kernel)
private theorem u377 : ¬P 406847489 77725728 :=
  win 10616832 (j 22 z (j 28 z o)) (by decide +kernel)
private theorem u378 : ¬P 415236097 69599264 :=
  win 67371008 (j 23 z (j 27 z o)) (by decide +kernel)
private theorem u379 : ¬P 515899393 3538976 :=
  win 1048576 (j 25 (j 5 z (j 17 (j 21 (j 18 (r u375) (r u376)) z) (j 21 z (j 18 (r u377) (r u378))))) o) (by decide +kernel)
private theorem u380 : ¬P 504365057 14712864 :=
  win 4194304 (j 27 z o) (by decide +kernel)
private theorem u381 : ¬P 512753665 6586400 :=
  win 4456448 (j 27 z (j 23 z o)) (by decide +kernel)
private theorem u382 : ¬P 519208961 332832 :=
  win 70656 (j 21 (j 5 z (j 15 (j 17 (j 18 (r u370) (r u371)) z) z)) (j 15 (j 5 z (j 17 (j 18 (r u372) (r u373)) (j 18 (r u374) (r u379)))) (j 17 (j 5 z (j 18 (r u380) (r u381))) o))) (by decide +kernel)
private theorem u383 : ¬P 519277601 266304 :=
  win 64 (j 5 z (j 11 (j 18 (j 12 (r u362) z) (j 12 (r u369) (r u382))) o)) (by decide +kernel)
private theorem u384 : P 519277665 266368 :=
  lose (j 12 (j 7 (j 18 (r u321) (r u322)) (j 18 (r u335) (r u353))) (j 18 (j 7 (r u363) (r u366)) (j 7 (r u383) o))) (by decide +kernel)
private theorem u385 : ¬P 7439393 8521794 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u386 : ¬P 15828001 395330 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u387 : ¬P 1081376 2163777 :=
  win 2097152 (j 20 z o) (by decide +kernel)
private theorem u388 : ¬P 1081377 2163778 :=
  win 66624 (j 5 z (j 15 z o)) (by decide +kernel)
private theorem u389 : ¬P 1082400 2164801 :=
  win 65601 (j 15 z (j 5 z o)) (by decide +kernel)
private theorem u390 : ¬P 1147936 2230337 :=
  win 2230272 (j 10 z (j 16 z (j 20 z o))) (by decide +kernel)
private theorem u391 : ¬P 1082401 2164802 :=
  win 65536 (j 15 z o) (by decide +kernel)
private theorem u392 : ¬P 1147937 2230338 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u393 : ¬P 1082465 2164866 :=
  win 65536 (j 15 z o) (by decide +kernel)
private theorem u394 : ¬P 1148001 2230402 :=
  win 2230402 (j 10 z (j 0 z (j 6 z (j 16 z (j 20 z o))))) (by decide +kernel)
private theorem u395 : ¬P 7439457 8521858 :=
  win 8388608 (j 22 (j 11 (j 7 (j 17 (j 1 (r u387) (r u388)) z) z) (j 1 (j 7 (j 17 (r u389) (r u390)) z) (j 7 (j 17 (r u391) (r u392)) (j 17 (r u393) (r u394))))) o) (by decide +kernel)
private theorem u396 : ¬P 15828065 395394 :=
  win 130 (j 0 (j 11 z (j 6 (j 17 (j 18 z (r u114)) (j 18 (r u104) (r u194))) z)) (j 6 z o)) (by decide +kernel)
private theorem u397 : ¬P 7439395 8521796 :=
  win 68 (j 5 z (j 1 z o)) (by decide +kernel)
private theorem u398 : ¬P 15828003 395332 :=
  win 68 (j 5 z (j 1 z o)) (by decide +kernel)
private theorem u399 : ¬P 3178528 4260929 :=
  win 4259840 (j 15 z (j 21 z o)) (by decide +kernel)
private theorem u400 : ¬P 3179552 4261953 :=
  win 4259905 (j 15 z (j 5 z (j 21 z o))) (by decide +kernel)
private theorem u401 : ¬P 3245088 4327489 :=
  win 65 (j 5 (j 11 (j 17 (j 22 (r u105) (r u106)) z) (j 17 z (j 22 (r u107) (r u108)))) o) (by decide +kernel)
private theorem u402 : ¬P 7439459 8521860 :=
  win 4 (j 1 (j 7 (j 11 (j 17 (j 23 (r u399) z) (j 23 z (r u99))) (j 17 (j 23 (r u400) z) (j 23 (r u401) (r u111)))) z) o) (by decide +kernel)
private theorem u403 : P 15828067 395396 :=
  lose (j 11 (j 7 (j 2 (j 17 (j 18 z (r u202)) (j 18 (r u203) (r u204))) (j 17 (j 18 z (r u205)) (j 18 (r u206) (r u207)))) z) (j 17 (j 18 z (j 2 (j 7 (r u208) (r u209)) (j 7 (r u210) (r u211)))) (j 2 (j 7 (j 18 (r u385) (r u386)) (j 18 (r u395) (r u396))) (j 7 (j 18 (r u397) (r u398)) (j 18 (r u402) o))))) (by decide +kernel)
private theorem u404 : ¬P 510755873 8521794 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u405 : ¬P 519144481 395330 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u406 : ¬P 235929632 274760769 :=
  win 2129920 (j 26 z (j 20 z o)) (by decide +kernel)
private theorem u407 : ¬P 504365088 14713921 :=
  win 4194304 (j 27 z o) (by decide +kernel)
private theorem u408 : ¬P 508559392 10650689 :=
  win 10649600 (j 26 z (j 20 z (j 22 z (j 28 z o)))) (by decide +kernel)
private theorem u409 : ¬P 510755937 8521858 :=
  win 2178 (j 10 z (j 0 z (j 6 z (j 16 (j 23 (j 17 (r u406) z) (j 17 (r u407) (r u408))) o)))) (by decide +kernel)
private theorem u410 : ¬P 34603040 69239873 :=
  win 2129920 (j 20 z o) (by decide +kernel)
private theorem u411 : ¬P 34635808 69272641 :=
  win 2097152 (j 20 z o) (by decide +kernel)
private theorem u412 : ¬P 36732960 71369793 :=
  win 71368704 (j 15 z (j 21 z (j 25 z o))) (by decide +kernel)
private theorem u413 : ¬P 238059552 272696385 :=
  win 268435456 (j 27 (j 10 z (j 0 z (j 6 z (j 16 (j 22 (r u410) z) (j 22 (r u411) (r u412)))))) o) (by decide +kernel)
private theorem u414 : ¬P 519144545 395394 :=
  win 264322 (j 10 z (j 0 z (j 6 z (j 16 (j 23 (j 17 (r u406) z) (j 17 (r u407) (r u408))) (j 23 (j 17 (r u413) z) o))))) (by decide +kernel)
private theorem u415 : ¬P 510755875 8521796 :=
  win 68 (j 5 z (j 1 z o)) (by decide +kernel)
private theorem u416 : ¬P 519144483 395332 :=
  win 68 (j 5 z (j 1 z o)) (by decide +kernel)
private theorem u417 : ¬P 370147361 144737346 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u418 : ¬P 235929633 274760770 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u419 : ¬P 504365089 14713922 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u420 : ¬P 370147363 144737348 :=
  win 1092 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u421 : ¬P 235929635 274760772 :=
  win 1092 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u422 : ¬P 504365091 14713924 :=
  win 1092 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u423 : ¬P 370148385 144738370 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u424 : ¬P 235930657 274761794 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u425 : ¬P 504366113 14714946 :=
  win 4194304 (j 27 z o) (by decide +kernel)
private theorem u426 : ¬P 370148449 144738434 :=
  win 2178 (j 0 z (j 6 z (j 10 z o))) (by decide +kernel)
private theorem u427 : ¬P 235930721 274761858 :=
  win 2178 (j 0 z (j 6 z (j 10 z o))) (by decide +kernel)
private theorem u428 : ¬P 504366177 14715010 :=
  win 4194304 (j 27 z o) (by decide +kernel)
private theorem u429 : ¬P 370148387 144738372 :=
  win 68 (j 5 z (j 1 z o)) (by decide +kernel)
private theorem u430 : ¬P 235930659 274761796 :=
  win 68 (j 5 z (j 1 z o)) (by decide +kernel)
private theorem u431 : ¬P 504366115 14714948 :=
  win 4194304 (j 27 z o) (by decide +kernel)
private theorem u432 : ¬P 370148451 144738436 :=
  win 2097152 (j 20 z (j 26 z o)) (by decide +kernel)
private theorem u433 : ¬P 235930723 274761860 :=
  win 2097152 (j 26 z (j 20 z o)) (by decide +kernel)
private theorem u434 : ¬P 504366179 14715012 :=
  win 4194304 (j 27 z o) (by decide +kernel)
private theorem u435 : ¬P 370180129 144770114 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u436 : ¬P 370180131 144770116 :=
  win 68 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u437 : ¬P 370181153 144771138 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u438 : ¬P 370181217 144771202 :=
  win 2178 (j 10 z (j 0 z (j 6 z o))) (by decide +kernel)
private theorem u439 : ¬P 370181155 144771140 :=
  win 68 (j 5 z (j 1 z o)) (by decide +kernel)
private theorem u440 : ¬P 370181219 144771204 :=
  win 2097152 (j 20 z (j 26 z o)) (by decide +kernel)
private theorem u441 : ¬P 510755939 8521860 :=
  win 131072 (j 16 (j 11 (j 7 (j 2 (j 22 (j 23 z (r u417)) (j 23 (r u418) (r u419))) (j 22 (j 23 z (r u420)) (j 23 (r u421) (r u422)))) z) (j 2 (j 7 (j 22 (j 23 z (r u423)) (j 23 (r u424) (r u425))) (j 22 (j 23 z (r u426)) (j 23 (r u427) (r u428)))) (j 7 (j 22 (j 23 z (r u429)) (j 23 (r u430) (r u431))) (j 22 (j 23 z (r u432)) (j 23 (r u433) (r u434)))))) (j 22 (j 23 z (j 11 (j 7 (j 2 (r u435) (r u436)) z) (j 2 (j 7 (r u437) (r u438)) (j 7 (r u439) (r u440))))) o)) (by decide +kernel)
private theorem u442 : ¬P 238059553 272696386 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u443 : ¬P 238059555 272696388 :=
  win 68 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u444 : ¬P 238060577 272697410 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u445 : ¬P 238126113 272762946 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u446 : ¬P 238060641 272697474 :=
  win 2178 (j 10 z (j 0 z (j 6 z o))) (by decide +kernel)
private theorem u447 : ¬P 101711904 136348737 :=
  win 136347648 (j 20 z (j 26 z o)) (by decide +kernel)
private theorem u448 : ¬P 238126177 272763010 :=
  win 133250 (j 10 z (j 0 z (j 6 z (j 16 (j 22 (j 28 (r u447) z) (j 28 z (r u406))) o)))) (by decide +kernel)
private theorem u449 : ¬P 238060579 272697412 :=
  win 68 (j 5 z (j 1 z o)) (by decide +kernel)
private theorem u450 : ¬P 238126115 272762948 :=
  win 68 (j 5 z (j 1 z o)) (by decide +kernel)
private theorem u451 : ¬P 34603041 69239874 :=
  win 2131008 (j 5 z (j 20 z o)) (by decide +kernel)
private theorem u452 : ¬P 34603043 69239876 :=
  win 2131012 (j 1 z (j 5 z (j 20 z o))) (by decide +kernel)
private theorem u453 : ¬P 34635809 69272642 :=
  win 67175488 (j 5 z (j 15 z (j 25 z o))) (by decide +kernel)
private theorem u454 : ¬P 36732961 71369794 :=
  win 71369792 (j 5 z (j 15 z (j 21 z (j 25 z o)))) (by decide +kernel)
private theorem u455 : ¬P 34635811 69272644 :=
  win 67175492 (j 1 z (j 5 z (j 15 z (j 25 z o)))) (by decide +kernel)
private theorem u456 : ¬P 36732963 71369796 :=
  win 71369796 (j 1 z (j 5 z (j 15 z (j 21 z (j 25 z o))))) (by decide +kernel)
private theorem u457 : ¬P 34604065 69240898 :=
  win 2131970 (j 0 z (j 10 z (j 20 z o))) (by decide +kernel)
private theorem u458 : ¬P 34604129 69240962 :=
  win 2132098 (j 0 z (j 6 z (j 10 z (j 20 z o)))) (by decide +kernel)
private theorem u459 : ¬P 34604067 69240900 :=
  win 67108864 (j 25 z o) (by decide +kernel)
private theorem u460 : ¬P 34604131 69240964 :=
  win 67108864 (j 25 z o) (by decide +kernel)
private theorem u461 : ¬P 34636833 69273666 :=
  win 2097152 (j 20 z o) (by decide +kernel)
private theorem u462 : ¬P 36733985 71370818 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u463 : ¬P 34636897 69273730 :=
  win 2097152 (j 20 z o) (by decide +kernel)
private theorem u464 : ¬P 36734049 71370882 :=
  win 71368704 (j 15 z (j 21 z (j 25 z o))) (by decide +kernel)
private theorem u465 : ¬P 34636835 69273668 :=
  win 2097152 (j 20 z o) (by decide +kernel)
private theorem u466 : ¬P 36733987 71370820 :=
  win 68 (j 5 z (j 1 z o)) (by decide +kernel)
private theorem u467 : ¬P 34636899 69273732 :=
  win 2097152 (j 20 z o) (by decide +kernel)
private theorem u468 : ¬P 36734051 71370884 :=
  win 71368704 (j 15 z (j 21 z (j 25 z o))) (by decide +kernel)
private theorem u469 : ¬P 238060643 272697476 :=
  win 268435456 (j 27 (j 11 (j 7 (j 16 (j 22 (j 2 (r u451) (r u452)) z) (j 2 (j 22 (r u453) (r u454)) (j 22 (r u455) (r u456)))) z) (j 16 (j 22 (j 2 (j 7 (r u457) (r u458)) (j 7 (r u459) (r u460))) z) (j 2 (j 7 (j 22 (r u461) (r u462)) (j 22 (r u463) (r u464))) (j 7 (j 22 (r u465) (r u466)) (j 22 (r u467) (r u468)))))) o) (by decide +kernel)
private theorem u470 : ¬P 101711905 136348738 :=
  win 136348736 (j 5 z (j 20 z (j 26 z o))) (by decide +kernel)
private theorem u471 : ¬P 101711907 136348740 :=
  win 136348740 (j 1 z (j 5 z (j 20 z (j 26 z o)))) (by decide +kernel)
private theorem u472 : ¬P 101712929 136349762 :=
  win 136349698 (j 0 z (j 10 z (j 20 z (j 26 z o)))) (by decide +kernel)
private theorem u473 : ¬P 101712993 136349826 :=
  win 136349826 (j 0 z (j 6 z (j 10 z (j 20 z (j 26 z o))))) (by decide +kernel)
private theorem u474 : ¬P 101712931 136349764 :=
  win 136314880 (j 20 z (j 26 z o)) (by decide +kernel)
private theorem u475 : ¬P 101712995 136349828 :=
  win 136314880 (j 20 z (j 26 z o)) (by decide +kernel)
private theorem u476 : ¬P 238126179 272763012 :=
  win 131072 (j 16 (j 11 (j 7 (j 2 (j 22 (j 28 (r u470) z) (j 28 z (r u418))) (j 22 (j 28 (r u471) z) (j 28 z (r u421)))) z) (j 2 (j 7 (j 22 (j 28 (r u472) z) (j 28 z (r u424))) (j 22 (j 28 (r u473) z) (j 28 z (r u427)))) (j 7 (j 22 (j 28 (r u474) z) (j 28 z (r u430))) (j 22 (j 28 (r u475) z) (j 28 z (r u433)))))) o) (by decide +kernel)
private theorem u477 : ¬P 519144547 395396 :=
  win 262144 (j 23 (j 11 (j 7 (j 17 (j 2 (r u442) (r u443)) z) z) (j 2 (j 7 (j 17 (r u444) (r u445)) (j 17 (r u446) (r u448))) (j 7 (j 17 (r u449) (r u450)) (j 17 (r u469) (r u476))))) o) (by decide +kernel)
private theorem u478 : ¬P 34603009 69238818 :=
  win 2129920 (j 20 z o) (by decide +kernel)
private theorem u479 : ¬P 36700161 71401506 :=
  win 71368704 (j 21 z (j 25 z o)) (by decide +kernel)
private theorem u480 : ¬P 34635777 69272610 :=
  win 67175424 (j 15 z (j 25 z o)) (by decide +kernel)
private theorem u481 : ¬P 36732929 71369762 :=
  win 71369728 (j 15 z (j 21 z (j 25 z o))) (by decide +kernel)
private theorem u482 : ¬P 238059521 272696354 :=
  win 268435456 (j 27 (j 1 z (j 5 z (j 16 (j 10 (j 22 (r u478) z) z) (j 10 (j 22 z (r u479)) (j 22 (r u480) (r u481)))))) o) (by decide +kernel)
private theorem u483 : ¬P 100663297 137363490 :=
  win 136314880 (j 26 z o) (by decide +kernel)
private theorem u484 : ¬P 234881025 275775522 :=
  win 273678336 (j 25 z (j 27 z o)) (by decide +kernel)
private theorem u485 : ¬P 102760449 139526178 :=
  win 5308416 (j 21 z (j 25 z o)) (by decide +kernel)
private theorem u486 : ¬P 236978177 273743906 :=
  win 273743872 (j 21 z (j 25 z (j 27 z o))) (by decide +kernel)
private theorem u487 : ¬P 101711873 136347682 :=
  win 136347648 (j 20 z (j 26 z o)) (by decide +kernel)
private theorem u488 : ¬P 103809025 138510370 :=
  win 134250496 (j 20 z (j 26 z o)) (by decide +kernel)
private theorem u489 : ¬P 506494977 12649506 :=
  win 8389632 (j 15 (j 1 z (j 5 z (j 22 (j 16 (j 28 (r u483) z) z) (j 16 (j 28 z (r u484)) (j 28 (r u485) (r u486)))))) (j 28 (j 1 z (j 5 z (j 16 (j 22 (r u487) z) (j 22 z (r u488))))) o)) (by decide +kernel)
private theorem u490 : ¬P 510689281 8586274 :=
  win 8520704 (j 22 (j 1 z (j 5 z (j 16 (j 28 (j 15 (r u483) (r u487)) z) z))) (j 15 (j 1 z (j 5 z (j 16 (j 28 z (r u484)) (j 28 (r u485) (r u486))))) (j 28 (j 1 z (j 5 z (j 16 z (r u488)))) o))) (by decide +kernel)
private theorem u491 : ¬P 510757921 8523842 :=
  win 4160 (j 5 z (j 11 (j 1 z (j 23 (j 17 (r u482) z) (j 17 (r u489) (r u490)))) o)) (by decide +kernel)
private theorem u492 : ¬P 370148384 144738369 :=
  win 65 (j 5 z o) (by decide +kernel)
private theorem u493 : ¬P 235930656 274761793 :=
  win 65 (j 5 z o) (by decide +kernel)
private theorem u494 : ¬P 504366112 14714945 :=
  win 65 (j 5 z o) (by decide +kernel)
private theorem u495 : ¬P 370181152 144771137 :=
  win 65601 (j 15 z (j 5 z o)) (by decide +kernel)
private theorem u496 : ¬P 370183200 144773185 :=
  win 69697 (j 15 z (j 5 z (j 11 z o))) (by decide +kernel)
private theorem u497 : ¬P 370183201 144773186 :=
  win 69696 (j 5 z (j 15 z (j 11 z o))) (by decide +kernel)
private theorem u498 : ¬P 370183265 144773250 :=
  win 2097152 (j 20 z (j 26 z o)) (by decide +kernel)
private theorem u499 : ¬P 510757985 8523906 :=
  win 131072 (j 16 (j 12 (j 1 (j 7 (j 22 (j 23 z (r u492)) (j 23 (r u493) (r u494))) z) (j 7 (j 22 (j 23 z (r u423)) (j 23 (r u424) (r u425))) (j 22 (j 23 z (r u426)) (j 23 (r u427) (r u428))))) z) (j 22 (j 23 z (j 1 (j 7 (j 12 (r u495) (r u496)) z) (j 7 (j 12 (r u437) (r u497)) (j 12 (r u438) (r u498))))) o)) (by decide +kernel)
private theorem u500 : ¬P 510757923 8523844 :=
  win 4164 (j 5 z (j 1 z (j 11 (j 23 (j 17 (r u482) z) (j 17 (r u489) (r u490))) o))) (by decide +kernel)
private theorem u501 : ¬P 506495009 12649538 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u502 : ¬P 510689313 8586306 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u503 : ¬P 506495011 12649540 :=
  win 68 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u504 : ¬P 510689315 8586308 :=
  win 68 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u505 : ¬P 510757987 8523908 :=
  win 4096 (j 11 (j 7 (j 23 (j 17 (j 2 (r u442) (r u443)) z) (j 2 (j 17 (r u501) (r u502)) (j 17 (r u503) (r u504)))) z) o) (by decide +kernel)
private theorem u506 : ¬P 370147329 144736290 :=
  win 2129920 (j 20 z (j 26 z o)) (by decide +kernel)
private theorem u507 : ¬P 370180097 144770082 :=
  win 2097152 (j 20 z (j 26 z o)) (by decide +kernel)
private theorem u508 : ¬P 519077889 459810 :=
  win 131072 (j 22 (j 1 z (j 5 z (j 18 (j 10 (j 16 (r u506) z) (j 16 z (r u507))) z))) o) (by decide +kernel)
private theorem u509 : ¬P 436207617 80740386 :=
  win 8388608 (j 28 z o) (by decide +kernel)
private theorem u510 : ¬P 444596225 72613922 :=
  win 4456448 (j 23 z (j 27 z o)) (by decide +kernel)
private theorem u511 : ¬P 503316481 15728674 :=
  win 4194304 (j 27 z o) (by decide +kernel)
private theorem u512 : ¬P 511705089 7602210 :=
  win 2097152 (j 26 z o) (by decide +kernel)
private theorem u513 : ¬P 507510785 11665442 :=
  win 10616832 (j 26 z (j 22 z (j 28 z o))) (by decide +kernel)
private theorem u514 : ¬P 402653185 79691810 :=
  win 71303168 (j 27 z o) (by decide +kernel)
private theorem u515 : ¬P 411041793 71565346 :=
  win 71565312 (j 23 z (j 27 z o)) (by decide +kernel)
private theorem u516 : ¬P 406847489 77725730 :=
  win 10616832 (j 22 z (j 28 z o)) (by decide +kernel)
private theorem u517 : ¬P 415236097 69599266 :=
  win 67371008 (j 23 z (j 27 z o)) (by decide +kernel)
private theorem u518 : ¬P 515899393 3538978 :=
  win 1048576 (j 25 (j 1 z (j 5 z (j 17 (j 21 (j 18 (r u514) (r u515)) z) (j 21 z (j 18 (r u516) (r u517)))))) o) (by decide +kernel)
private theorem u519 : ¬P 504365057 14712866 :=
  win 4194304 (j 27 z o) (by decide +kernel)
private theorem u520 : ¬P 512753665 6586402 :=
  win 4456448 (j 27 z (j 23 z o)) (by decide +kernel)
private theorem u521 : ¬P 519208961 332834 :=
  win 70656 (j 21 (j 1 z (j 5 z (j 15 (j 17 (j 18 (r u509) (r u510)) z) z))) (j 15 (j 1 z (j 5 z (j 17 (j 18 (r u511) (r u512)) (j 18 (r u513) (r u518))))) (j 17 (j 1 z (j 5 z (j 18 (r u519) (r u520)))) o))) (by decide +kernel)
private theorem u522 : ¬P 519277601 266306 :=
  win 64 (j 5 z (j 11 (j 1 z (j 18 (j 12 (r u490) z) (j 12 (r u508) (r u521)))) o)) (by decide +kernel)
private theorem u523 : ¬P 519277665 266370 :=
  win 130 (j 6 (j 0 (j 18 (j 12 (r u303) z) (j 12 (r u312) (r u313))) z) (j 0 (j 12 z (j 18 (r u292) (r u297))) o)) (by decide +kernel)
private theorem u524 : ¬P 519277603 266308 :=
  win 68 (j 5 z (j 1 z (j 11 (j 18 (j 12 (r u490) z) (j 12 (r u508) (r u521))) o))) (by decide +kernel)
private theorem u525 : P 519277667 266372 :=
  lose (j 12 (j 2 (j 7 (j 18 (r u404) (r u405)) (j 18 (r u409) (r u414))) (j 7 (j 18 (r u415) (r u416)) (j 18 (r u441) (r u477)))) (j 18 (j 2 (j 7 (r u491) (r u499)) (j 7 (r u500) (r u505))) (j 2 (j 7 (r u522) (r u523)) (j 7 (r u524) o)))) (by decide +kernel)
private theorem u526 : ¬P 506496033 12650562 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u527 : ¬P 506496097 12650626 :=
  win 2178 (j 10 z (j 0 z (j 6 z o))) (by decide +kernel)
private theorem u528 : ¬P 510755943 8521864 :=
  win 8 (j 2 (j 11 (j 7 (j 23 (j 17 (r u442) z) (j 17 (r u501) (r u502))) z) (j 17 (j 7 (j 23 (r u444) (r u526)) (j 23 (r u446) (r u527))) (j 23 (j 7 (r u445) (r u448)) (j 7 (r u404) (r u409))))) o) (by decide +kernel)
private theorem u529 : ¬P 514883617 4523074 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u530 : ¬P 519077921 459842 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u531 : ¬P 514884641 4524098 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u532 : ¬P 514884705 4524162 :=
  win 2178 (j 10 z (j 0 z (j 6 z o))) (by decide +kernel)
private theorem u533 : ¬P 519144551 395400 :=
  win 8 (j 2 (j 11 (j 7 (j 17 (j 18 (r u501) (r u529)) (j 18 (r u502) (r u530))) z) (j 17 (j 7 (j 18 (r u526) (r u531)) (j 18 (r u527) (r u532))) (j 7 (j 18 (r u404) (r u405)) (j 18 (r u409) (r u414))))) o) (by decide +kernel)
private theorem u534 : ¬P 370147371 144737604 :=
  win 2129920 (j 20 z (j 26 z o)) (by decide +kernel)
private theorem u535 : ¬P 235929643 274761028 :=
  win 2129920 (j 26 z (j 20 z o)) (by decide +kernel)
private theorem u536 : ¬P 504365099 14714180 :=
  win 4194304 (j 27 z o) (by decide +kernel)
private theorem u537 : ¬P 370148395 144738628 :=
  win 2097152 (j 20 z (j 26 z o)) (by decide +kernel)
private theorem u538 : ¬P 235930667 274762052 :=
  win 2097152 (j 26 z (j 20 z o)) (by decide +kernel)
private theorem u539 : ¬P 504366123 14715204 :=
  win 4194304 (j 27 z o) (by decide +kernel)
private theorem u540 : ¬P 370147367 144737480 :=
  win 2129920 (j 20 z (j 26 z o)) (by decide +kernel)
private theorem u541 : ¬P 235929639 274760904 :=
  win 2129920 (j 26 z (j 20 z o)) (by decide +kernel)
private theorem u542 : ¬P 504365095 14714056 :=
  win 4194304 (j 27 z o) (by decide +kernel)
private theorem u543 : ¬P 370147375 144737728 :=
  win 128 (j 2 z o) (by decide +kernel)
private theorem u544 : ¬P 235929647 274761152 :=
  win 128 (j 2 z o) (by decide +kernel)
private theorem u545 : ¬P 504365103 14714304 :=
  win 4194304 (j 27 z o) (by decide +kernel)
private theorem u546 : ¬P 370148455 144738440 :=
  win 2097152 (j 20 z (j 26 z o)) (by decide +kernel)
private theorem u547 : ¬P 235930727 274761864 :=
  win 2097152 (j 26 z (j 20 z o)) (by decide +kernel)
private theorem u548 : ¬P 504366183 14715016 :=
  win 4194304 (j 27 z o) (by decide +kernel)
private theorem u549 : ¬P 370148463 144738688 :=
  win 2097152 (j 20 z (j 26 z o)) (by decide +kernel)
private theorem u550 : ¬P 235930735 274762112 :=
  win 2097152 (j 26 z (j 20 z o)) (by decide +kernel)
private theorem u551 : ¬P 504366191 14715264 :=
  win 4194304 (j 27 z o) (by decide +kernel)
private theorem u552 : ¬P 370180139 144770372 :=
  win 2097152 (j 20 z (j 26 z o)) (by decide +kernel)
private theorem u553 : ¬P 370181163 144771396 :=
  win 2097152 (j 20 z (j 26 z o)) (by decide +kernel)
private theorem u554 : ¬P 370180135 144770248 :=
  win 2097152 (j 20 z (j 26 z o)) (by decide +kernel)
private theorem u555 : ¬P 370180143 144770496 :=
  win 128 (j 2 z o) (by decide +kernel)
private theorem u556 : ¬P 370181223 144771208 :=
  win 2097152 (j 20 z (j 26 z o)) (by decide +kernel)
private theorem u557 : ¬P 370181231 144771456 :=
  win 2097152 (j 20 z (j 26 z o)) (by decide +kernel)
private theorem u558 : ¬P 510755951 8522112 :=
  win 131072 (j 16 (j 7 (j 8 z (j 11 (j 22 (j 23 z (r u534)) (j 23 (r u535) (r u536))) (j 22 (j 23 z (r u537)) (j 23 (r u538) (r u539))))) (j 11 (j 8 (j 22 (j 23 z (r u540)) (j 23 (r u541) (r u542))) (j 22 (j 23 z (r u543)) (j 23 (r u544) (r u545)))) (j 8 (j 22 (j 23 z (r u546)) (j 23 (r u547) (r u548))) (j 22 (j 23 z (r u549)) (j 23 (r u550) (r u551)))))) (j 22 (j 23 z (j 7 (j 8 z (j 11 (r u552) (r u553))) (j 11 (j 8 (r u554) (r u555)) (j 8 (r u556) (r u557))))) o)) (by decide +kernel)
private theorem u559 : ¬P 512753707 6587716 :=
  win 4456448 (j 27 z (j 23 z o)) (by decide +kernel)
private theorem u560 : ¬P 512754731 6588740 :=
  win 4456448 (j 27 z (j 23 z o)) (by decide +kernel)
private theorem u561 : ¬P 512753703 6587592 :=
  win 4456448 (j 27 z (j 23 z o)) (by decide +kernel)
private theorem u562 : ¬P 512753711 6587840 :=
  win 128 (j 2 z o) (by decide +kernel)
private theorem u563 : ¬P 512754791 6588552 :=
  win 4456448 (j 27 z (j 23 z o)) (by decide +kernel)
private theorem u564 : ¬P 512754799 6588800 :=
  win 4456448 (j 27 z (j 23 z o)) (by decide +kernel)
private theorem u565 : ¬P 519144559 395648 :=
  win 131072 (j 22 (j 18 (j 7 (j 8 z (j 11 (j 16 (r u534) (r u552)) (j 16 (r u537) (r u553)))) (j 11 (j 8 (j 16 (r u540) (r u554)) (j 16 (r u543) (r u555))) (j 8 (j 16 (r u546) (r u556)) (j 16 (r u549) (r u557))))) z) (j 16 (j 7 (j 8 z (j 11 (j 18 (r u536) (r u559)) (j 18 (r u539) (r u560)))) (j 11 (j 8 (j 18 (r u542) (r u561)) (j 18 (r u545) (r u562))) (j 8 (j 18 (r u548) (r u563)) (j 18 (r u551) (r u564))))) o)) (by decide +kernel)
private theorem u566 : ¬P 238059559 272696520 :=
  win 64 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u567 : ¬P 506495015 12649672 :=
  win 64 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u568 : ¬P 510689319 8586440 :=
  win 64 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u569 : ¬P 510757991 8523912 :=
  win 4096 (j 11 (j 23 (j 17 (j 3 (j 7 (r u443) z) (j 7 z (r u566))) z) (j 3 (j 7 (j 17 (r u503) (r u504)) z) (j 7 z (j 17 (r u567) (r u568))))) o) (by decide +kernel)
private theorem u570 : ¬P 519277671 266376 :=
  win 8 (j 2 (j 12 (j 7 (j 18 (r u404) (r u405)) (j 18 (r u409) (r u414))) (j 18 (j 7 (r u491) (r u499)) (j 7 (r u522) (r u523)))) o) (by decide +kernel)
private theorem u571 : ¬P 370148591 144742656 :=
  win 2097152 (j 20 z (j 26 z o)) (by decide +kernel)
private theorem u572 : ¬P 235930863 274766080 :=
  win 2097152 (j 26 z (j 20 z o)) (by decide +kernel)
private theorem u573 : ¬P 504366319 14719232 :=
  win 4194304 (j 27 z o) (by decide +kernel)
private theorem u574 : ¬P 370183271 144773256 :=
  win 2097152 (j 20 z (j 26 z o)) (by decide +kernel)
private theorem u575 : ¬P 370183407 144773376 :=
  win 2097152 (j 20 z (j 26 z o)) (by decide +kernel)
private theorem u576 : ¬P 510758127 8524032 :=
  win 131072 (j 16 (j 8 (j 12 (j 22 (j 23 z (r u546)) (j 23 (r u547) (r u548))) z) (j 12 (j 22 (j 23 z (r u549)) (j 23 (r u550) (r u551))) (j 22 (j 23 z (r u571)) (j 23 (r u572) (r u573))))) (j 22 (j 23 z (j 8 (j 12 (r u556) (r u574)) (j 12 (r u557) (r u575)))) o)) (by decide +kernel)
private theorem u577 : P 519277807 266496 :=
  lose (j 12 (j 8 (j 18 (r u528) (r u533)) (j 18 (r u558) (r u565))) (j 8 (j 18 (r u569) (r u570)) (j 18 (r u576) o))) (by decide +kernel)
private theorem u578 : ¬P 238060576 272697409 :=
  win 2048 (j 10 z o) (by decide +kernel)
private theorem u579 : ¬P 506496032 12650561 :=
  win 2048 (j 10 z o) (by decide +kernel)
private theorem u580 : ¬P 34604032 69240864 :=
  win 67108864 (j 25 z o) (by decide +kernel)
private theorem u581 : ¬P 34604064 69240897 :=
  win 65 (j 5 z o) (by decide +kernel)
private theorem u582 : ¬P 34636800 69273632 :=
  win 2099232 (j 20 z (j 10 z o)) (by decide +kernel)
private theorem u583 : ¬P 36733952 71370784 :=
  win 71368704 (j 15 z (j 21 z (j 25 z o))) (by decide +kernel)
private theorem u584 : ¬P 34638848 69275744 :=
  win 69696 (j 15 z (j 11 z o)) (by decide +kernel)
private theorem u585 : ¬P 36736000 71372896 :=
  win 71372864 (j 15 z (j 11 z (j 21 z (j 25 z o)))) (by decide +kernel)
private theorem u586 : ¬P 34636832 69273665 :=
  win 65601 (j 15 z (j 5 z o)) (by decide +kernel)
private theorem u587 : ¬P 36733984 71370817 :=
  win 71368769 (j 15 z (j 5 z (j 21 z (j 25 z o)))) (by decide +kernel)
private theorem u588 : ¬P 34638880 69275713 :=
  win 69697 (j 15 z (j 5 z (j 11 z o))) (by decide +kernel)
private theorem u589 : ¬P 36736032 71372865 :=
  win 71372865 (j 15 z (j 5 z (j 11 z (j 21 z (j 25 z o))))) (by decide +kernel)
private theorem u590 : ¬P 238062624 272699457 :=
  win 268435456 (j 27 (j 16 (j 12 (j 22 (j 0 (j 6 (r u580) z) (j 6 z (r u581))) z) z) (j 6 (j 0 (j 12 (j 22 (r u582) (r u583)) z) z) (j 0 (j 12 z (j 22 (r u584) (r u585))) (j 12 (j 22 (r u586) (r u587)) (j 22 (r u588) (r u589)))))) o) (by decide +kernel)
private theorem u591 : ¬P 506498080 12652609 :=
  win 4161 (j 5 (j 16 z (j 11 (j 22 (j 23 z (r u264)) (j 23 (r u304) (r u314))) z)) (j 11 z o)) (by decide +kernel)
private theorem u592 : ¬P 101712896 136349728 :=
  win 136314880 (j 20 z (j 26 z o)) (by decide +kernel)
private theorem u593 : ¬P 101745664 136382496 :=
  win 136316960 (j 20 z (j 10 z (j 26 z o))) (by decide +kernel)
private theorem u594 : ¬P 101747712 136384608 :=
  win 69696 (j 15 z (j 11 z o)) (by decide +kernel)
private theorem u595 : ¬P 103842816 138479648 :=
  win 2080 (j 10 (j 16 (j 22 (j 27 (r u306) (r u248)) z) (j 22 z (j 27 (r u307) (r u252)))) o) (by decide +kernel)
private theorem u596 : ¬P 103844864 138481760 :=
  win 32 (j 10 z o) (by decide +kernel)
private theorem u597 : ¬P 238062592 272699488 :=
  win 32 (j 10 z o) (by decide +kernel)
private theorem u598 : ¬P 238062625 272699458 :=
  win 2 (j 0 (j 16 (j 6 (j 12 (j 22 (j 28 (r u592) z) (j 28 z (r u300))) z) z) (j 22 (j 28 (j 6 (j 12 (r u593) z) (j 12 z (r u594))) z) (j 6 (j 12 (j 28 (r u595) (r u310)) z) (j 12 z (j 28 (r u596) (r u597)))))) o) (by decide +kernel)
private theorem u599 : ¬P 506498081 12652610 :=
  win 4160 (j 5 z (j 11 (j 16 z (j 1 z (j 22 (j 23 z (r u507)) (j 23 (r u482) (r u489))))) o)) (by decide +kernel)
private theorem u600 : ¬P 238062689 272699522 :=
  win 130 (j 6 (j 0 (j 12 (j 16 (j 22 (j 28 (r u592) z) (j 28 z (r u300))) (j 22 (j 28 (r u593) z) (j 28 (r u595) (r u310)))) z) z) (j 0 (j 16 z (j 12 z (j 22 (j 28 (r u594) z) (j 28 (r u596) (r u597))))) o)) (by decide +kernel)
private theorem u601 : P 506498145 12652674 :=
  lose (j 16 (j 12 (j 1 (j 7 (j 22 (j 23 z (r u492)) (j 23 (r u493) (r u494))) z) (j 7 (j 22 (j 23 z (r u423)) (j 23 (r u424) (r u425))) (j 22 (j 23 z (r u426)) (j 23 (r u427) (r u428))))) z) (j 1 (j 7 (j 22 (j 23 z (j 12 (r u495) (r u496))) (j 12 (j 23 (r u578) (r u579)) (j 23 (r u590) (r u591)))) z) (j 22 (j 23 z (j 7 (j 12 (r u437) (r u497)) (j 12 (r u438) (r u498)))) (j 7 (j 12 (j 23 (r u444) (r u526)) (j 23 (r u598) (r u599))) (j 12 (j 23 (r u446) (r u527)) (j 23 (r u600) o)))))) (by decide +kernel)
private theorem u602 : ¬P 16344187936 272697409 :=
  win 2048 (j 10 z o) (by decide +kernel)
private theorem u603 : ¬P 16612623392 12650561 :=
  win 2048 (j 10 z o) (by decide +kernel)
private theorem u604 : ¬P 7549748224 8792344608 :=
  win 68157440 (j 31 z (j 25 z o)) (by decide +kernel)
private theorem u605 : ¬P 16139682816 470845472 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem u606 : ¬P 16273900544 340822048 :=
  win 340787200 (j 31 z (j 25 z (j 27 z (j 33 z o)))) (by decide +kernel)
private theorem u607 : ¬P 16344189984 272699457 :=
  win 69697 (j 15 z (j 5 z (j 11 z (j 21 (j 28 (j 22 (r u604) z) (j 22 (r u605) (r u606))) o)))) (by decide +kernel)
private theorem u608 : ¬P 1107297280 2215675936 :=
  win 68157440 (j 25 z o) (by decide +kernel)
private theorem u609 : ¬P 1108345856 2216724512 :=
  win 67108864 (j 25 z o) (by decide +kernel)
private theorem u610 : ¬P 1175454720 2283833376 :=
  win 2283798528 (j 20 z (j 26 z (j 30 z o))) (by decide +kernel)
private theorem u611 : ¬P 7617905664 8726284320 :=
  win 8589934592 (j 32 (j 15 z (j 5 z (j 11 z (j 21 (j 27 (r u608) z) (j 27 (r u609) (r u610)))))) o) (by decide +kernel)
private theorem u612 : ¬P 16612625440 12652609 :=
  win 8458305 (j 15 z (j 5 z (j 11 z (j 21 (j 28 (j 22 (r u604) z) (j 22 (r u605) (r u606))) (j 28 (j 22 (r u611) z) o))))) (by decide +kernel)
private theorem u613 : ¬P 1107296288 2215642177 :=
  win 68157440 (j 25 z o) (by decide +kernel)
private theorem u614 : ¬P 1174405152 2284848193 :=
  win 2283798528 (j 26 z (j 30 z o)) (by decide +kernel)
private theorem u615 : ¬P 1108344864 2216723521 :=
  win 2149613568 (j 20 z (j 30 z o)) (by decide +kernel)
private theorem u616 : ¬P 1175453728 2283832385 :=
  win 2283831296 (j 20 z (j 26 z (j 30 z o))) (by decide +kernel)
private theorem u617 : ¬P 7617904672 8726283329 :=
  win 8589934592 (j 32 (j 0 z (j 6 z (j 10 z (j 21 (j 15 (j 27 (r u613) z) z) (j 15 (j 27 z (r u614)) (j 27 (r u615) (r u616))))))) o) (by decide +kernel)
private theorem u618 : ¬P 3221225504 4395631681 :=
  win 4362076160 (j 31 z o) (by decide +kernel)
private theorem u619 : ¬P 7516192800 8824816705 :=
  win 8757706752 (j 30 z (j 32 z o)) (by decide +kernel)
private theorem u620 : ¬P 3288334368 4464837697 :=
  win 169869312 (j 26 z (j 30 z o)) (by decide +kernel)
private theorem u621 : ¬P 7583301664 8759804993 :=
  win 8759803904 (j 26 z (j 30 z (j 32 z o))) (by decide +kernel)
private theorem u622 : ¬P 3254779936 4363125825 :=
  win 4363124736 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u623 : ¬P 3321888800 4432331841 :=
  win 4296015872 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u624 : ¬P 16207839264 404784193 :=
  win 268468224 (j 20 (j 0 z (j 6 z (j 10 z (j 27 (j 21 (j 33 (r u618) z) z) (j 21 (j 33 z (r u619)) (j 33 (r u620) (r u621))))))) (j 33 (j 0 z (j 6 z (j 10 z (j 21 (j 27 (r u622) z) (j 27 z (r u623)))))) o)) (by decide +kernel)
private theorem u625 : ¬P 16342056992 274760769 :=
  win 272662528 (j 27 (j 0 z (j 6 z (j 10 z (j 21 (j 33 (j 20 (r u618) (r u622)) z) z)))) (j 20 (j 0 z (j 6 z (j 10 z (j 21 (j 33 z (r u619)) (j 33 (r u620) (r u621)))))) (j 33 (j 0 z (j 6 z (j 10 z (j 21 z (r u623))))) o))) (by decide +kernel)
private theorem u626 : ¬P 16344253472 272762945 :=
  win 133120 (j 10 z (j 16 (j 0 z (j 6 z (j 28 (j 22 (r u617) z) (j 22 (r u624) (r u625))))) o)) (by decide +kernel)
private theorem u627 : ¬P 11844748288 4631627808 :=
  win 2080 (j 10 z o) (by decide +kernel)
private theorem u628 : ¬P 7549780992 8792377376 :=
  win 2080 (j 10 z o) (by decide +kernel)
private theorem u629 : ¬P 16139715584 470878240 :=
  win 2080 (j 10 z o) (by decide +kernel)
private theorem u630 : ¬P 11844750336 4631629920 :=
  win 69696 (j 11 z (j 15 z o)) (by decide +kernel)
private theorem u631 : ¬P 7549783040 8792379488 :=
  win 69696 (j 11 z (j 15 z o)) (by decide +kernel)
private theorem u632 : ¬P 16139717632 470880352 :=
  win 69696 (j 11 z (j 15 z o)) (by decide +kernel)
private theorem u633 : ¬P 11844748320 4631627841 :=
  win 65601 (j 5 z (j 15 z o)) (by decide +kernel)
private theorem u634 : ¬P 7549781024 8792377409 :=
  win 65601 (j 5 z (j 15 z o)) (by decide +kernel)
private theorem u635 : ¬P 16139715616 470878273 :=
  win 65601 (j 5 z (j 15 z o)) (by decide +kernel)
private theorem u636 : ¬P 11844750368 4631629889 :=
  win 69697 (j 5 z (j 11 z (j 15 z o))) (by decide +kernel)
private theorem u637 : ¬P 7549783072 8792379457 :=
  win 69697 (j 5 z (j 11 z (j 15 z o))) (by decide +kernel)
private theorem u638 : ¬P 16139717664 470880321 :=
  win 69697 (j 5 z (j 11 z (j 15 z o))) (by decide +kernel)
private theorem u639 : ¬P 11845796864 4632676384 :=
  win 2099232 (j 20 z (j 10 z o)) (by decide +kernel)
private theorem u640 : ¬P 11845862400 4632741920 :=
  win 2230304 (j 20 z (j 10 z (j 16 z o))) (by decide +kernel)
private theorem u641 : ¬P 11845798912 4632678496 :=
  win 69696 (j 15 z (j 11 z o)) (by decide +kernel)
private theorem u642 : ¬P 11845864448 4632744032 :=
  win 131104 (j 10 z (j 16 z o)) (by decide +kernel)
private theorem u643 : ¬P 11845796896 4632676417 :=
  win 65601 (j 15 z (j 5 z o)) (by decide +kernel)
private theorem u644 : ¬P 11845862432 4632741953 :=
  win 2230272 (j 10 z (j 20 z (j 16 z o))) (by decide +kernel)
private theorem u645 : ¬P 11845798944 4632678465 :=
  win 69697 (j 15 z (j 5 z (j 11 z o))) (by decide +kernel)
private theorem u646 : ¬P 11845864480 4632744001 :=
  win 67108864 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u647 : ¬P 16344255520 272764993 :=
  win 4194304 (j 21 (j 17 (j 6 (j 0 (j 12 (j 27 (j 28 z (r u627)) (j 28 (r u628) (r u629))) z) z) (j 0 (j 12 z (j 27 (j 28 z (r u630)) (j 28 (r u631) (r u632)))) (j 12 (j 27 (j 28 z (r u633)) (j 28 (r u634) (r u635))) (j 27 (j 28 z (r u636)) (j 28 (r u637) (r u638)))))) z) (j 27 (j 28 z (j 6 (j 0 (j 12 (j 17 (r u639) (r u640)) z) z) (j 0 (j 12 z (j 17 (r u641) (r u642))) (j 12 (j 17 (r u643) (r u644)) (j 17 (r u645) (r u646)))))) o)) (by decide +kernel)
private theorem u648 : ¬P 11844747264 4631626752 :=
  win 67108864 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u649 : ¬P 7549779968 8792376320 :=
  win 67108864 (j 31 z (j 25 z o)) (by decide +kernel)
private theorem u650 : ¬P 16139714560 470877184 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem u651 : ¬P 11845763072 4632641536 :=
  win 67108864 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u652 : ¬P 11844714496 4631560192 :=
  win 68157440 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u653 : ¬P 11845795840 4632675328 :=
  win 66560 (j 15 (j 26 z (j 32 z (j 28 z (j 21 (r u652) z)))) o) (by decide +kernel)
private theorem u654 : ¬P 16344186880 272696320 :=
  win 4194304 (j 21 (j 10 z (j 16 z (j 27 (j 28 z (r u648)) (j 28 (r u649) (r u650))))) (j 27 (j 28 z (j 10 (j 16 (r u651) z) (j 16 z (r u653)))) o)) (by decide +kernel)
private theorem u655 : ¬P 3221225472 4395630592 :=
  win 4362076160 (j 31 z o) (by decide +kernel)
private theorem u656 : ¬P 7516192768 8824815616 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem u657 : ¬P 3288334336 4464836608 :=
  win 4294967296 (j 31 z o) (by decide +kernel)
private theorem u658 : ¬P 7583301632 8759803904 :=
  win 8759803904 (j 26 z (j 30 z (j 32 z o))) (by decide +kernel)
private theorem u659 : ¬P 7617904640 8726282240 :=
  win 32768 (j 20 (j 27 (j 21 (j 33 (r u655) z) z) (j 21 (j 33 z (r u656)) (j 33 (r u657) (r u658)))) o) (by decide +kernel)
private theorem u660 : ¬P 3254779904 4363124736 :=
  win 4363124736 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u661 : ¬P 7549747200 8792309760 :=
  win 68157440 (j 31 z (j 25 z o)) (by decide +kernel)
private theorem u662 : ¬P 7620001792 8728444928 :=
  win 4259840 (j 21 (j 15 (j 27 (j 33 (r u660) z) (j 33 z (r u661))) z) o) (by decide +kernel)
private theorem u663 : ¬P 1107296256 2215641088 :=
  win 2147483648 (j 30 z o) (by decide +kernel)
private theorem u664 : ¬P 1174405120 2284847104 :=
  win 1048576 (j 25 z o) (by decide +kernel)
private theorem u665 : ¬P 3321888768 4432330752 :=
  win 4296015872 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u666 : ¬P 1108344832 2216722432 :=
  win 67108864 (j 25 z o) (by decide +kernel)
private theorem u667 : ¬P 1175453696 2283831296 :=
  win 2283831296 (j 20 z (j 26 z (j 30 z o))) (by decide +kernel)
private theorem u668 : ¬P 7617937408 8726316032 :=
  win 8590001152 (j 15 (j 21 (j 27 (j 32 (r u663) (r u660)) z) (j 27 z (j 32 (r u664) (r u665)))) (j 32 (j 21 z (j 27 (r u666) (r u667))) o)) (by decide +kernel)
private theorem u669 : ¬P 7620034560 8728413184 :=
  win 8594195456 (j 21 (j 15 (j 27 (j 32 (r u663) (r u660)) z) z) (j 15 (j 27 z (j 32 (r u664) (r u665))) (j 32 (j 27 (r u666) (r u667)) o))) (by decide +kernel)
private theorem u670 : ¬P 16612622336 12649472 :=
  win 8388608 (j 28 (j 16 (j 10 (j 22 (r u659) z) z) (j 10 (j 22 z (r u662)) (j 22 (r u668) (r u669)))) o) (by decide +kernel)
private theorem u671 : ¬P 7618953216 8729460736 :=
  win 4259840 (j 21 (j 20 (j 27 (j 33 (r u655) z) (j 33 z (r u656))) (j 27 (j 33 (r u660) z) (j 33 z (r u661)))) o) (by decide +kernel)
private theorem u672 : ¬P 16343105536 273743872 :=
  win 272695296 (j 27 (j 21 (j 33 (j 20 (r u655) (r u660)) z) z) (j 21 (j 33 z (j 20 (r u656) (r u661))) (j 33 (j 20 (r u657) (r u665)) o))) (by decide +kernel)
private theorem u673 : ¬P 16344252416 272763904 :=
  win 1024 (j 15 (j 22 z (j 11 (j 17 (j 28 (r u671) (r u672)) z) z)) o) (by decide +kernel)
private theorem u674 : ¬P 6442450944 9865003008 :=
  win 8724152320 (j 32 z o) (by decide +kernel)
private theorem u675 : ¬P 15032385536 1543503872 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem u676 : ¬P 15166603264 1413480448 :=
  win 1413480448 (j 27 z (j 31 z (j 33 z o))) (by decide +kernel)
private theorem u677 : ¬P 16341008384 275775488 :=
  win 1048576 (j 25 (j 21 (j 28 (j 22 (r u674) z) (j 22 (r u675) (r u676))) z) o) (by decide +kernel)
private theorem u678 : ¬P 11811160064 4664066048 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem u679 : ¬P 16609443840 15728640 :=
  win 4194304 (j 27 (j 21 (j 23 (j 20 (r u678) (r u652)) z) z) o) (by decide +kernel)
private theorem u680 : ¬P 13958643712 2583691264 :=
  win 268435456 (j 33 z o) (by decide +kernel)
private theorem u681 : ¬P 14227079168 2323644416 :=
  win 142606336 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u682 : ¬P 16106127360 503316480 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem u683 : ¬P 16374562816 243269632 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem u684 : ¬P 16139681792 470810624 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem u685 : ¬P 16408117248 210763776 :=
  win 142606336 (j 32 z (j 28 z o)) (by decide +kernel)
private theorem u686 : ¬P 16613638144 11665408 :=
  win 2228224 (j 26 (j 20 (j 22 (j 23 (r u680) (r u681)) z) z) (j 22 (j 20 (j 23 (r u682) (r u683)) (j 23 (r u684) (r u685))) o)) (by decide +kernel)
private theorem u687 : ¬P 16611540992 13697024 :=
  win 4259840 (j 27 (j 21 (j 23 (j 20 (r u678) (r u652)) z) z) (j 21 (j 20 (j 23 (r u682) (r u683)) (j 23 (r u684) (r u685))) o)) (by decide +kernel)
private theorem u688 : ¬P 16240345088 373293056 :=
  win 339738624 (j 31 z (j 27 z (j 33 z o))) (by decide +kernel)
private theorem u689 : ¬P 16173236224 438304768 :=
  win 169869312 (j 32 z (j 26 z (j 30 z o))) (by decide +kernel)
private theorem u690 : ¬P 16615735296 9633792 :=
  win 9633792 (j 25 (j 21 (j 28 (j 22 (r u674) z) (j 22 (r u675) (r u676))) z) (j 28 (j 22 (j 21 (r u656) (r u658)) z) (j 21 (j 22 (r u682) (r u688)) (j 22 (r u689) o)))) (by decide +kernel)
private theorem u691 : ¬P 16616816640 8586240 :=
  win 1024 (j 15 (j 23 (j 17 (j 16 (r u677) (r u672)) z) (j 16 (j 17 (r u679) (r u686)) (j 17 (r u687) (r u690)))) o) (by decide +kernel)
private theorem u692 : ¬P 16616882176 8522752 :=
  win 1024 (j 15 (j 11 (j 23 (j 17 (r u672) z) (j 17 (r u687) (r u690))) z) o) (by decide +kernel)
private theorem u693 : ¬P 16616883232 8521793 :=
  win 65 (j 5 (j 17 (j 11 (j 23 (r u654) (r u670)) z) (j 23 (j 11 z (r u673)) (j 11 (r u691) (r u692)))) o) (by decide +kernel)
private theorem u694 : ¬P 16616885280 8523841 :=
  win 4161 (j 11 (j 5 (j 23 (j 17 (r u654) z) (j 17 (r u670) (r u691))) z) (j 5 (j 17 z (j 23 (r u673) (r u692))) o)) (by decide +kernel)
private theorem u695 : ¬P 16344187937 272697410 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u696 : ¬P 16612623393 12650562 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u697 : ¬P 7549748225 8792344610 :=
  win 68157440 (j 31 z (j 25 z o)) (by decide +kernel)
private theorem u698 : ¬P 16139682817 470845474 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem u699 : ¬P 16273900545 340822050 :=
  win 340787200 (j 31 z (j 25 z (j 27 z (j 33 z o)))) (by decide +kernel)
private theorem u700 : ¬P 16344189985 272699458 :=
  win 69696 (j 5 z (j 15 z (j 11 z (j 21 (j 1 z (j 28 (j 22 (r u697) z) (j 22 (r u698) (r u699)))) o)))) (by decide +kernel)
private theorem u701 : ¬P 1107297281 2215675938 :=
  win 68157440 (j 25 z o) (by decide +kernel)
private theorem u702 : ¬P 1108345857 2216724514 :=
  win 67108864 (j 25 z o) (by decide +kernel)
private theorem u703 : ¬P 1175454721 2283833378 :=
  win 2283798528 (j 20 z (j 26 z (j 30 z o))) (by decide +kernel)
private theorem u704 : ¬P 7617905665 8726284322 :=
  win 8589934592 (j 32 (j 5 z (j 15 z (j 1 z (j 11 z (j 21 (j 27 (r u701) z) (j 27 (r u702) (r u703))))))) o) (by decide +kernel)
private theorem u705 : ¬P 16612625441 12652610 :=
  win 8458304 (j 5 z (j 15 z (j 11 z (j 21 (j 1 z (j 28 (j 22 (r u697) z) (j 22 (r u698) (r u699)))) (j 28 (j 1 z (j 22 (r u704) z)) o))))) (by decide +kernel)
private theorem u706 : ¬P 16344188001 272697474 :=
  win 2178 (j 10 z (j 0 z (j 6 z o))) (by decide +kernel)
private theorem u707 : ¬P 16612623457 12650626 :=
  win 2178 (j 10 z (j 0 z (j 6 z o))) (by decide +kernel)
private theorem u708 : ¬P 11844715552 4631595073 :=
  win 34816 (j 10 z o) (by decide +kernel)
private theorem u709 : ¬P 7549748256 8792344641 :=
  win 34816 (j 10 z o) (by decide +kernel)
private theorem u710 : ¬P 16139682848 470845505 :=
  win 34816 (j 10 z o) (by decide +kernel)
private theorem u711 : ¬P 11844715553 4631595074 :=
  win 34818 (j 0 z (j 10 z o)) (by decide +kernel)
private theorem u712 : ¬P 7549748257 8792344642 :=
  win 34818 (j 0 z (j 10 z o)) (by decide +kernel)
private theorem u713 : ¬P 16139682849 470845506 :=
  win 34818 (j 0 z (j 10 z o)) (by decide +kernel)
private theorem u714 : ¬P 11844715617 4631595138 :=
  win 34946 (j 0 z (j 6 z (j 10 z o))) (by decide +kernel)
private theorem u715 : ¬P 7549748321 8792344706 :=
  win 34946 (j 0 z (j 6 z (j 10 z o))) (by decide +kernel)
private theorem u716 : ¬P 16139682913 470845570 :=
  win 34946 (j 0 z (j 6 z (j 10 z o))) (by decide +kernel)
private theorem u717 : ¬P 11844748321 4631627842 :=
  win 2048 (j 10 z o) (by decide +kernel)
private theorem u718 : ¬P 7549781025 8792377410 :=
  win 2048 (j 10 z o) (by decide +kernel)
private theorem u719 : ¬P 16139715617 470878274 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem u720 : ¬P 11844750369 4631629890 :=
  win 69696 (j 5 z (j 11 z (j 15 z o))) (by decide +kernel)
private theorem u721 : ¬P 7549783073 8792379458 :=
  win 69696 (j 5 z (j 11 z (j 15 z o))) (by decide +kernel)
private theorem u722 : ¬P 16139717665 470880322 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem u723 : ¬P 11844748385 4631627906 :=
  win 2178 (j 10 z (j 0 z (j 6 z o))) (by decide +kernel)
private theorem u724 : ¬P 7549781089 8792377474 :=
  win 2178 (j 10 z (j 0 z (j 6 z o))) (by decide +kernel)
private theorem u725 : ¬P 16139715681 470878338 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem u726 : ¬P 11844750433 4631629954 :=
  win 67108864 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u727 : ¬P 7549783137 8792379522 :=
  win 67108864 (j 31 z (j 25 z o)) (by decide +kernel)
private theorem u728 : ¬P 16139717729 470880386 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem u729 : ¬P 11845764128 4632643649 :=
  win 65 (j 5 z o) (by decide +kernel)
private theorem u730 : ¬P 11845764129 4632643650 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u731 : ¬P 11845764193 4632643714 :=
  win 2178 (j 0 z (j 6 z (j 10 z o))) (by decide +kernel)
private theorem u732 : ¬P 11845796897 4632676418 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u733 : ¬P 11845798945 4632678466 :=
  win 69696 (j 5 z (j 15 z (j 11 z o))) (by decide +kernel)
private theorem u734 : ¬P 11845796961 4632676482 :=
  win 2178 (j 10 z (j 0 z (j 6 z o))) (by decide +kernel)
private theorem u735 : ¬P 11845799009 4632678530 :=
  win 67108864 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u736 : ¬P 16344190049 272699522 :=
  win 4194304 (j 21 (j 1 (j 7 (j 16 (j 12 (j 27 (j 28 z (r u708)) (j 28 (r u709) (r u710))) z) (j 12 (j 27 (j 28 z (r u633)) (j 28 (r u634) (r u635))) (j 27 (j 28 z (r u636)) (j 28 (r u637) (r u638))))) z) (j 16 (j 12 (j 7 (j 27 (j 28 z (r u711)) (j 28 (r u712) (r u713))) (j 27 (j 28 z (r u714)) (j 28 (r u715) (r u716)))) z) (j 7 (j 12 (j 27 (j 28 z (r u717)) (j 28 (r u718) (r u719))) (j 27 (j 28 z (r u720)) (j 28 (r u721) (r u722)))) (j 12 (j 27 (j 28 z (r u723)) (j 28 (r u724) (r u725))) (j 27 (j 28 z (r u726)) (j 28 (r u727) (r u728))))))) (j 27 (j 28 z (j 1 (j 7 (j 16 (j 12 (r u729) z) (j 12 (r u643) (r u645))) z) (j 16 (j 12 (j 7 (r u730) (r u731)) z) (j 7 (j 12 (r u732) (r u733)) (j 12 (r u734) (r u735)))))) o)) (by decide +kernel)
private theorem u737 : ¬P 7617905696 8726284353 :=
  win 65 (j 5 z o) (by decide +kernel)
private theorem u738 : ¬P 7617905697 8726284354 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u739 : ¬P 7617905761 8726284418 :=
  win 2178 (j 0 z (j 6 z (j 10 z o))) (by decide +kernel)
private theorem u740 : ¬P 7617938464 8726317121 :=
  win 65601 (j 15 z (j 5 z o)) (by decide +kernel)
private theorem u741 : ¬P 7620035616 8728414273 :=
  win 2048 (j 10 z o) (by decide +kernel)
private theorem u742 : ¬P 7617940512 8726319169 :=
  win 69697 (j 15 z (j 5 z (j 11 z o))) (by decide +kernel)
private theorem u743 : ¬P 3254780928 4363159584 :=
  win 4363124736 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u744 : ¬P 7620037664 8728416321 :=
  win 4264001 (j 15 z (j 5 z (j 11 z (j 21 (j 27 (j 33 (r u743) z) (j 33 z (r u604))) o)))) (by decide +kernel)
private theorem u745 : ¬P 7617938465 8726317122 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u746 : ¬P 7620035617 8728414274 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u747 : ¬P 7617940513 8726319170 :=
  win 69696 (j 5 z (j 15 z (j 11 z o))) (by decide +kernel)
private theorem u748 : ¬P 3254780929 4363159586 :=
  win 4363124736 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u749 : ¬P 7620037665 8728416322 :=
  win 4264000 (j 5 z (j 15 z (j 11 z (j 21 (j 1 z (j 27 (j 33 (r u748) z) (j 33 z (r u697)))) o)))) (by decide +kernel)
private theorem u750 : ¬P 7617938529 8726317186 :=
  win 2178 (j 10 z (j 0 z (j 6 z o))) (by decide +kernel)
private theorem u751 : ¬P 7620035681 8728414338 :=
  win 2178 (j 10 z (j 0 z (j 6 z o))) (by decide +kernel)
private theorem u752 : ¬P 1107297312 2215675969 :=
  win 68192256 (j 10 z (j 25 z o)) (by decide +kernel)
private theorem u753 : ¬P 1108345888 2216724545 :=
  win 65 (j 5 z o) (by decide +kernel)
private theorem u754 : ¬P 1175454752 2283833409 :=
  win 65 (j 5 z o) (by decide +kernel)
private theorem u755 : ¬P 1107330080 2215708737 :=
  win 68223041 (j 5 z (j 15 z (j 25 z o))) (by decide +kernel)
private theorem u756 : ¬P 1107332128 2215710785 :=
  win 68227137 (j 5 z (j 11 z (j 15 z (j 25 z o)))) (by decide +kernel)
private theorem u757 : ¬P 1108378656 2216757313 :=
  win 65601 (j 15 z (j 5 z o)) (by decide +kernel)
private theorem u758 : ¬P 1175487520 2283866177 :=
  win 65601 (j 15 z (j 5 z o)) (by decide +kernel)
private theorem u759 : ¬P 1108380704 2216759361 :=
  win 69697 (j 15 z (j 5 z (j 11 z o))) (by decide +kernel)
private theorem u760 : ¬P 1175489568 2283868225 :=
  win 69697 (j 15 z (j 5 z (j 11 z o))) (by decide +kernel)
private theorem u761 : ¬P 1107297313 2215675970 :=
  win 68192258 (j 0 z (j 10 z (j 25 z o))) (by decide +kernel)
private theorem u762 : ¬P 1107297377 2215676034 :=
  win 68192386 (j 0 z (j 6 z (j 10 z (j 25 z o)))) (by decide +kernel)
private theorem u763 : ¬P 1108345889 2216724546 :=
  win 2149615618 (j 0 z (j 10 z (j 20 z (j 30 z o)))) (by decide +kernel)
private theorem u764 : ¬P 1175454753 2283833410 :=
  win 2283833346 (j 0 z (j 10 z (j 20 z (j 26 z (j 30 z o))))) (by decide +kernel)
private theorem u765 : ¬P 1108345953 2216724610 :=
  win 2149615746 (j 0 z (j 6 z (j 10 z (j 20 z (j 30 z o))))) (by decide +kernel)
private theorem u766 : ¬P 1175454817 2283833474 :=
  win 2283833474 (j 0 z (j 6 z (j 10 z (j 20 z (j 26 z (j 30 z o)))))) (by decide +kernel)
private theorem u767 : ¬P 1107330081 2215708738 :=
  win 68223040 (j 5 z (j 15 z (j 25 z o))) (by decide +kernel)
private theorem u768 : ¬P 1107332129 2215710786 :=
  win 68227136 (j 5 z (j 11 z (j 15 z (j 25 z o)))) (by decide +kernel)
private theorem u769 : ¬P 1107330145 2215708802 :=
  win 2147483648 (j 30 z o) (by decide +kernel)
private theorem u770 : ¬P 1107332193 2215710850 :=
  win 2147483648 (j 30 z o) (by decide +kernel)
private theorem u771 : ¬P 1108378657 2216757314 :=
  win 67108864 (j 25 z o) (by decide +kernel)
private theorem u772 : ¬P 1175487521 2283866178 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u773 : ¬P 1108380705 2216759362 :=
  win 67108864 (j 25 z o) (by decide +kernel)
private theorem u774 : ¬P 1175489569 2283868226 :=
  win 2283798528 (j 20 z (j 26 z (j 30 z o))) (by decide +kernel)
private theorem u775 : ¬P 1108378721 2216757378 :=
  win 67108864 (j 25 z o) (by decide +kernel)
private theorem u776 : ¬P 1175487585 2283866242 :=
  win 2283798528 (j 20 z (j 26 z (j 30 z o))) (by decide +kernel)
private theorem u777 : ¬P 1108380769 2216759426 :=
  win 67108864 (j 25 z o) (by decide +kernel)
private theorem u778 : ¬P 1175489633 2283868290 :=
  win 2283798528 (j 20 z (j 26 z (j 30 z o))) (by decide +kernel)
private theorem u779 : ¬P 7617940577 8726319234 :=
  win 8589934592 (j 32 (j 1 (j 7 (j 16 (j 12 (j 21 (j 27 (r u752) z) (j 27 (r u753) (r u754))) z) (j 21 (j 27 (j 12 (r u755) (r u756)) z) (j 12 (j 27 (r u757) (r u758)) (j 27 (r u759) (r u760))))) z) (j 16 (j 12 (j 21 (j 27 (j 7 (r u761) (r u762)) z) (j 7 (j 27 (r u763) (r u764)) (j 27 (r u765) (r u766)))) z) (j 21 (j 27 (j 7 (j 12 (r u767) (r u768)) (j 12 (r u769) (r u770))) z) (j 7 (j 12 (j 27 (r u771) (r u772)) (j 27 (r u773) (r u774))) (j 12 (j 27 (r u775) (r u776)) (j 27 (r u777) (r u778))))))) o) (by decide +kernel)
private theorem u780 : ¬P 3254780960 4363159617 :=
  win 4363159552 (j 10 z (j 25 z (j 31 z o))) (by decide +kernel)
private theorem u781 : ¬P 3254813728 4363192385 :=
  win 4363190337 (j 5 z (j 15 z (j 25 z (j 31 z o)))) (by decide +kernel)
private theorem u782 : ¬P 3254815776 4363194433 :=
  win 4363194433 (j 5 z (j 11 z (j 15 z (j 25 z (j 31 z o))))) (by decide +kernel)
private theorem u783 : ¬P 3254780961 4363159618 :=
  win 4363159554 (j 0 z (j 10 z (j 25 z (j 31 z o)))) (by decide +kernel)
private theorem u784 : ¬P 3254781025 4363159682 :=
  win 4363159682 (j 0 z (j 6 z (j 10 z (j 25 z (j 31 z o))))) (by decide +kernel)
private theorem u785 : ¬P 3254813729 4363192386 :=
  win 4363190336 (j 5 z (j 15 z (j 25 z (j 31 z o)))) (by decide +kernel)
private theorem u786 : ¬P 3254815777 4363194434 :=
  win 4363194432 (j 5 z (j 11 z (j 15 z (j 25 z (j 31 z o))))) (by decide +kernel)
private theorem u787 : ¬P 3254813793 4363192450 :=
  win 4362076160 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u788 : ¬P 3254815841 4363194498 :=
  win 4362076160 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u789 : ¬P 7620037729 8728416386 :=
  win 4194304 (j 21 (j 1 (j 7 (j 16 (j 12 (j 27 (j 33 (r u780) z) (j 33 z (r u709))) z) (j 12 (j 27 (j 33 (r u781) z) (j 33 z (r u634))) (j 27 (j 33 (r u782) z) (j 33 z (r u637))))) z) (j 16 (j 12 (j 7 (j 27 (j 33 (r u783) z) (j 33 z (r u712))) (j 27 (j 33 (r u784) z) (j 33 z (r u715)))) z) (j 7 (j 12 (j 27 (j 33 (r u785) z) (j 33 z (r u718))) (j 27 (j 33 (r u786) z) (j 33 z (r u721)))) (j 12 (j 27 (j 33 (r u787) z) (j 33 z (r u724))) (j 27 (j 33 (r u788) z) (j 33 z (r u727))))))) o) (by decide +kernel)
private theorem u790 : ¬P 16612625505 12652674 :=
  win 8388608 (j 28 (j 16 (j 12 (j 22 (j 1 (j 7 (r u737) z) (j 7 (r u738) (r u739))) z) z) (j 1 (j 7 (j 12 (j 22 (r u740) (r u741)) (j 22 (r u742) (r u744))) z) (j 7 (j 12 (j 22 (r u745) (r u746)) (j 22 (r u747) (r u749))) (j 12 (j 22 (r u750) (r u751)) (j 22 (r u779) (r u789)))))) o) (by decide +kernel)
private theorem u791 : ¬P 16344253473 272762946 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u792 : ¬P 7617938432 8726317088 :=
  win 65536 (j 15 z o) (by decide +kernel)
private theorem u793 : ¬P 16207873024 404817952 :=
  win 65536 (j 15 z o) (by decide +kernel)
private theorem u794 : ¬P 1107329024 2215707648 :=
  win 2147483648 (j 30 z o) (by decide +kernel)
private theorem u795 : ¬P 1107330048 2215708704 :=
  win 2080 (j 10 z o) (by decide +kernel)
private theorem u796 : ¬P 1108377600 2216756224 :=
  win 67175424 (j 25 z (j 15 z o)) (by decide +kernel)
private theorem u797 : ¬P 1175486464 2283865088 :=
  win 2283798528 (j 20 z (j 26 z (j 30 z o))) (by decide +kernel)
private theorem u798 : ¬P 1108443136 2216823808 :=
  win 2230272 (j 20 z (j 16 z o)) (by decide +kernel)
private theorem u799 : ¬P 1175552000 2283932672 :=
  win 2283931648 (j 20 z (j 16 z (j 26 z (j 30 z o)))) (by decide +kernel)
private theorem u800 : ¬P 1108378624 2216757280 :=
  win 2099232 (j 20 z (j 10 z o)) (by decide +kernel)
private theorem u801 : ¬P 1175487488 2283866144 :=
  win 2283800608 (j 20 z (j 10 z (j 26 z (j 30 z o)))) (by decide +kernel)
private theorem u802 : ¬P 1108444160 2216822816 :=
  win 2230304 (j 20 z (j 10 z (j 16 z o))) (by decide +kernel)
private theorem u803 : ¬P 1175553024 2283931680 :=
  win 2283931680 (j 20 z (j 10 z (j 16 z (j 26 z (j 30 z o))))) (by decide +kernel)
private theorem u804 : ¬P 7618003968 8726382624 :=
  win 8589934592 (j 32 (j 21 (j 17 (j 27 (j 5 (j 11 (r u794) z) (j 11 z (r u795))) z) z) (j 11 (j 5 (j 17 (j 27 (r u796) (r u797)) z) z) (j 5 (j 17 z (j 27 (r u798) (r u799))) (j 17 (j 27 (r u800) (r u801)) (j 27 (r u802) (r u803)))))) o) (by decide +kernel)
private theorem u805 : ¬P 16207839232 404783104 :=
  win 268468224 (j 20 (j 27 (j 21 (j 33 (r u655) z) z) (j 21 (j 33 z (r u656)) (j 33 (r u657) (r u658)))) (j 33 (j 21 (j 27 (r u660) z) (j 27 z (r u665))) o)) (by decide +kernel)
private theorem u806 : ¬P 16207938560 404883488 :=
  win 133152 (j 10 (j 21 z (j 16 (j 27 (j 28 z (r u651)) (j 28 (r u659) (r u805))) z)) (j 16 z o)) (by decide +kernel)
private theorem u807 : ¬P 7617940480 8726319200 :=
  win 69696 (j 15 z (j 11 z o)) (by decide +kernel)
private theorem u808 : ¬P 16207875072 404820064 :=
  win 69696 (j 15 z (j 11 z o)) (by decide +kernel)
private theorem u809 : ¬P 7618006016 8726384736 :=
  win 131104 (j 10 z (j 16 z o)) (by decide +kernel)
private theorem u810 : ¬P 16207940608 404885600 :=
  win 131104 (j 10 z (j 16 z o)) (by decide +kernel)
private theorem u811 : ¬P 7620035584 8728414240 :=
  win 4259840 (j 15 z (j 21 (j 5 z (j 11 z (j 27 (j 33 (r u743) z) (j 33 z (r u604))))) o)) (by decide +kernel)
private theorem u812 : ¬P 3254812672 4363191296 :=
  win 4362076160 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u813 : ¬P 3254813696 4363192352 :=
  win 2080 (j 10 z o) (by decide +kernel)
private theorem u814 : ¬P 7620101120 8728479776 :=
  win 4194304 (j 21 (j 17 (j 5 (j 11 (j 27 (j 33 (r u812) z) (j 33 z (r u649))) z) (j 11 z (j 27 (j 33 (r u813) z) (j 33 z (r u628))))) z) o) (by decide +kernel)
private theorem u815 : ¬P 7620037632 8728416352 :=
  win 32 (j 10 z o) (by decide +kernel)
private theorem u816 : ¬P 7620103168 8728481888 :=
  win 131104 (j 16 z (j 10 z o)) (by decide +kernel)
private theorem u817 : ¬P 16342056960 274759680 :=
  win 272662528 (j 27 (j 21 (j 33 (j 20 (r u655) (r u660)) z) z) (j 20 (j 21 (j 33 z (r u656)) (j 33 (r u657) (r u658))) (j 33 (j 21 z (r u665)) o))) (by decide +kernel)
private theorem u818 : ¬P 16273899520 340787200 :=
  win 340787200 (j 31 z (j 25 z (j 27 z (j 33 z o)))) (by decide +kernel)
private theorem u819 : ¬P 16344154112 272728064 :=
  win 65536 (j 21 (j 15 (j 28 (j 22 (r u661) z) (j 22 (r u684) (r u818))) z) o) (by decide +kernel)
private theorem u820 : ¬P 16344187904 272697376 :=
  win 2080 (j 10 (j 22 (j 16 (j 28 (r u659) (r u805)) z) (j 28 (j 16 z (r u662)) (j 16 (r u817) (r u819)))) o) (by decide +kernel)
private theorem u821 : ¬P 16344253440 272762912 :=
  win 133152 (j 16 (j 10 (j 28 (j 22 (r u659) z) (j 22 (r u805) (r u817))) z) (j 10 (j 22 z (j 28 (r u662) (r u819))) o)) (by decide +kernel)
private theorem u822 : ¬P 16344189952 272699488 :=
  win 32 (j 10 z o) (by decide +kernel)
private theorem u823 : ¬P 16344255488 272765024 :=
  win 131104 (j 16 z (j 10 z o)) (by decide +kernel)
private theorem u824 : ¬P 16344255521 272764994 :=
  win 2 (j 0 (j 22 (j 6 (j 12 (j 17 (j 28 (r u792) (r u793)) (j 28 (r u804) (r u806))) z) (j 12 z (j 17 (j 28 (r u807) (r u808)) (j 28 (r u809) (r u810))))) (j 28 (j 6 (j 12 (j 17 (r u811) (r u814)) z) (j 12 z (j 17 (r u815) (r u816)))) (j 6 (j 12 (j 17 (r u820) (r u821)) z) (j 12 z (j 17 (r u822) (r u823)))))) o) (by decide +kernel)
private theorem u825 : ¬P 16344253537 272763010 :=
  win 133250 (j 10 z (j 0 z (j 6 z (j 16 (j 28 (j 22 (r u617) z) (j 22 (r u624) (r u625))) o)))) (by decide +kernel)
private theorem u826 : ¬P 16207840288 404785217 :=
  win 65 (j 5 z o) (by decide +kernel)
private theorem u827 : ¬P 16342058016 274761793 :=
  win 65 (j 5 z o) (by decide +kernel)
private theorem u828 : ¬P 16207840289 404785218 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u829 : ¬P 16342058017 274761794 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u830 : ¬P 16207840353 404785282 :=
  win 2178 (j 0 z (j 6 z (j 10 z o))) (by decide +kernel)
private theorem u831 : ¬P 16342058081 274761858 :=
  win 2178 (j 0 z (j 6 z (j 10 z o))) (by decide +kernel)
private theorem u832 : ¬P 16344255585 272765058 :=
  win 131072 (j 16 (j 12 (j 1 (j 7 (j 28 (j 22 (r u737) z) (j 22 (r u826) (r u827))) z) (j 28 (j 22 (j 7 (r u738) (r u739)) z) (j 7 (j 22 (r u828) (r u829)) (j 22 (r u830) (r u831))))) z) o) (by decide +kernel)
private theorem u833 : ¬P 16616883233 8521794 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u834 : ¬P 11844747265 4631626786 :=
  win 67108864 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u835 : ¬P 7549779969 8792376354 :=
  win 67108864 (j 31 z (j 25 z o)) (by decide +kernel)
private theorem u836 : ¬P 16139714561 470877218 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem u837 : ¬P 11845763073 4632641570 :=
  win 67108864 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u838 : ¬P 11844714497 4631560226 :=
  win 68157440 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u839 : ¬P 11845795841 4632675362 :=
  win 66560 (j 15 (j 26 z (j 32 z (j 1 z (j 5 z (j 28 z (j 21 (r u838) z)))))) o) (by decide +kernel)
private theorem u840 : ¬P 16344186881 272696354 :=
  win 4194304 (j 21 (j 1 z (j 5 z (j 10 z (j 16 z (j 27 (j 28 z (r u834)) (j 28 (r u835) (r u836))))))) (j 27 (j 1 z (j 5 z (j 28 z (j 10 (j 16 (r u837) z) (j 16 z (r u839)))))) o)) (by decide +kernel)
private theorem u841 : ¬P 1107296257 2215641122 :=
  win 68157440 (j 25 z o) (by decide +kernel)
private theorem u842 : ¬P 1174405121 2284847138 :=
  win 2283798528 (j 26 z (j 30 z o)) (by decide +kernel)
private theorem u843 : ¬P 1108344833 2216722466 :=
  win 2149613568 (j 20 z (j 30 z o)) (by decide +kernel)
private theorem u844 : ¬P 1175453697 2283831330 :=
  win 2283831296 (j 20 z (j 26 z (j 30 z o))) (by decide +kernel)
private theorem u845 : ¬P 7617904641 8726282274 :=
  win 8589934592 (j 32 (j 1 z (j 5 z (j 21 (j 15 (j 27 (r u841) z) z) (j 15 (j 27 z (r u842)) (j 27 (r u843) (r u844)))))) o) (by decide +kernel)
private theorem u846 : ¬P 3254779905 4363124770 :=
  win 4363124736 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u847 : ¬P 7549747201 8792309794 :=
  win 68157440 (j 31 z (j 25 z o)) (by decide +kernel)
private theorem u848 : ¬P 7620001793 8728444962 :=
  win 4259840 (j 21 (j 1 z (j 5 z (j 15 (j 27 (j 33 (r u846) z) (j 33 z (r u847))) z))) o) (by decide +kernel)
private theorem u849 : ¬P 3321888769 4432330786 :=
  win 4296015872 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u850 : ¬P 7617937409 8726316066 :=
  win 8590001152 (j 15 (j 1 z (j 5 z (j 21 (j 27 (j 32 (r u841) (r u846)) z) (j 27 z (j 32 (r u842) (r u849)))))) (j 32 (j 21 z (j 1 z (j 5 z (j 27 (r u843) (r u844))))) o)) (by decide +kernel)
private theorem u851 : ¬P 7620034561 8728413218 :=
  win 8594195456 (j 21 (j 1 z (j 5 z (j 15 (j 27 (j 32 (r u841) (r u846)) z) z))) (j 15 (j 1 z (j 5 z (j 27 z (j 32 (r u842) (r u849))))) (j 32 (j 1 z (j 5 z (j 27 (r u843) (r u844)))) o))) (by decide +kernel)
private theorem u852 : ¬P 16612622337 12649506 :=
  win 8388608 (j 28 (j 1 z (j 5 z (j 16 (j 10 (j 22 (r u845) z) z) (j 10 (j 22 z (r u848)) (j 22 (r u850) (r u851)))))) o) (by decide +kernel)
private theorem u853 : ¬P 6442450945 9865003042 :=
  win 8724152320 (j 32 z o) (by decide +kernel)
private theorem u854 : ¬P 15032385537 1543503906 :=
  win 1409286144 (j 31 z (j 33 z o)) (by decide +kernel)
private theorem u855 : ¬P 15166603265 1413480482 :=
  win 1413480448 (j 27 z (j 31 z (j 33 z o))) (by decide +kernel)
private theorem u856 : ¬P 16341008385 275775522 :=
  win 1048576 (j 25 (j 1 z (j 5 z (j 21 (j 28 (j 22 (r u853) z) (j 22 (r u854) (r u855))) z))) o) (by decide +kernel)
private theorem u857 : ¬P 3221225473 4395630626 :=
  win 4362076160 (j 31 z o) (by decide +kernel)
private theorem u858 : ¬P 7516192769 8824815650 :=
  win 8757706752 (j 30 z (j 32 z o)) (by decide +kernel)
private theorem u859 : ¬P 3288334337 4464836642 :=
  win 169869312 (j 26 z (j 30 z o)) (by decide +kernel)
private theorem u860 : ¬P 16343105537 273743906 :=
  win 272695296 (j 27 (j 1 z (j 5 z (j 21 (j 33 (j 20 (r u857) (r u846)) z) z))) (j 21 (j 1 z (j 5 z (j 33 z (j 20 (r u858) (r u847))))) (j 33 (j 1 z (j 5 z (j 20 (r u859) (r u849)))) o))) (by decide +kernel)
private theorem u861 : ¬P 11811160065 4664066082 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem u862 : ¬P 16609443841 15728674 :=
  win 4194304 (j 27 (j 1 z (j 5 z (j 21 (j 23 (j 20 (r u861) (r u838)) z) z))) o) (by decide +kernel)
private theorem u863 : ¬P 7583301633 8759803938 :=
  win 8759803904 (j 26 z (j 30 z (j 32 z o))) (by decide +kernel)
private theorem u864 : ¬P 16106127361 503316514 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem u865 : ¬P 16173236225 438304802 :=
  win 169869312 (j 32 z (j 26 z (j 30 z o))) (by decide +kernel)
private theorem u866 : ¬P 16613638145 11665442 :=
  win 9568256 (j 25 (j 1 z (j 5 z (j 21 (j 28 (j 22 (r u853) z) (j 22 (r u854) (r u855))) z))) (j 28 (j 1 z (j 5 z (j 22 (j 21 (r u858) (r u863)) z))) (j 22 (j 1 z (j 5 z (j 21 (r u864) (r u865)))) o))) (by decide +kernel)
private theorem u867 : ¬P 16240345089 373293090 :=
  win 339738624 (j 31 z (j 27 z (j 33 z o))) (by decide +kernel)
private theorem u868 : ¬P 16611540993 13697058 :=
  win 9502720 (j 25 (j 1 z (j 5 z (j 21 (j 28 (j 22 (r u853) z) (j 22 (r u854) (r u855))) z))) (j 28 (j 1 z (j 5 z (j 22 (j 21 (r u858) (r u863)) z))) (j 21 (j 1 z (j 5 z (j 22 (r u864) (r u867)))) o))) (by decide +kernel)
private theorem u869 : ¬P 16615735297 9633826 :=
  win 9633792 (j 25 (j 1 z (j 5 z (j 21 (j 28 (j 22 (r u853) z) (j 22 (r u854) (r u855))) z))) (j 28 (j 1 z (j 5 z (j 22 (j 21 (r u858) (r u863)) z))) (j 21 (j 1 z (j 5 z (j 22 (r u864) (r u867)))) (j 22 (j 1 z (j 5 z (r u865))) o)))) (by decide +kernel)
private theorem u870 : ¬P 16616816641 8586274 :=
  win 1024 (j 15 (j 1 z (j 5 z (j 23 (j 17 (j 16 (r u856) (r u860)) z) (j 16 (j 17 (r u862) (r u866)) (j 17 (r u868) (r u869)))))) o) (by decide +kernel)
private theorem u871 : ¬P 16616885281 8523842 :=
  win 4160 (j 5 z (j 11 (j 1 z (j 23 (j 17 (r u840) z) (j 17 (r u852) (r u870)))) o)) (by decide +kernel)
private theorem u872 : ¬P 11844714528 4631561281 :=
  win 68157440 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u873 : ¬P 11845763104 4632642625 :=
  win 67108864 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u874 : ¬P 16610492448 14713921 :=
  win 4194304 (j 27 (j 0 z (j 6 z (j 10 z (j 23 (j 15 (j 21 (r u872) z) (j 21 z (r u873))) z)))) o) (by decide +kernel)
private theorem u875 : ¬P 13958643744 2583692353 :=
  win 268435456 (j 33 z o) (by decide +kernel)
private theorem u876 : ¬P 14227079200 2323645505 :=
  win 142606336 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u877 : ¬P 16106127392 503317569 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem u878 : ¬P 16374562848 243270721 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem u879 : ¬P 16240345120 373294145 :=
  win 339738624 (j 31 z (j 27 z (j 33 z o))) (by decide +kernel)
private theorem u880 : ¬P 12884901920 2550137921 :=
  win 2281701376 (j 32 z o) (by decide +kernel)
private theorem u881 : ¬P 13153337376 2290091073 :=
  win 2290089984 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u882 : ¬P 13019119648 2487223361 :=
  win 339738624 (j 27 z (j 33 z o)) (by decide +kernel)
private theorem u883 : ¬P 13287555104 2227176513 :=
  win 2155872256 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u884 : ¬P 16508780576 113247297 :=
  win 33554432 (j 30 (j 0 z (j 6 z (j 10 z (j 22 (j 26 (j 23 (r u880) (r u881)) z) (j 26 z (j 23 (r u882) (r u883))))))) o) (by decide +kernel)
private theorem u885 : ¬P 16139681824 470811713 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem u886 : ¬P 16408117280 210764865 :=
  win 142606336 (j 32 z (j 28 z o)) (by decide +kernel)
private theorem u887 : ¬P 16614686752 10650689 :=
  win 2260992 (j 26 (j 0 z (j 6 z (j 10 z (j 20 (j 22 (j 23 (r u875) (r u876)) z) z)))) (j 20 (j 0 z (j 6 z (j 10 z (j 22 (j 23 (r u877) (r u878)) (j 23 (r u879) (r u884)))))) (j 22 (j 0 z (j 6 z (j 10 z (j 23 (r u885) (r u886))))) o))) (by decide +kernel)
private theorem u888 : ¬P 16616883297 8521858 :=
  win 2178 (j 10 z (j 0 z (j 6 z (j 16 (j 23 (j 17 (r u625) z) (j 17 (r u874) (r u887))) o)))) (by decide +kernel)
private theorem u889 : P 16616885345 8523906 :=
  lose (j 1 (j 7 (j 17 (j 12 (j 23 (r u602) (r u603)) (j 23 (r u607) (r u612))) (j 23 (j 12 (r u626) (r u647)) (j 12 (r u693) (r u694)))) z) (j 17 (j 7 (j 12 (j 23 (r u695) (r u696)) (j 23 (r u700) (r u705))) (j 12 (j 23 (r u706) (r u707)) (j 23 (r u736) (r u790)))) (j 23 (j 7 (j 12 (r u791) (r u824)) (j 12 (r u825) (r u832))) (j 7 (j 12 (r u833) (r u871)) (j 12 (r u888) o))))) (by decide +kernel)
private theorem u890 : ¬P 506496035 12650564 :=
  win 68 (j 5 z (j 1 z o)) (by decide +kernel)
private theorem u891 : P 506496099 12650628 :=
  lose (j 11 (j 7 (j 16 (j 2 (j 22 (j 23 z (r u417)) (j 23 (r u418) (r u419))) (j 22 (j 23 z (r u420)) (j 23 (r u421) (r u422)))) (j 22 (j 23 z (j 2 (r u435) (r u436))) (j 2 (j 23 (r u442) (r u501)) (j 23 (r u443) (r u503))))) z) (j 16 (j 2 (j 7 (j 22 (j 23 z (r u423)) (j 23 (r u424) (r u425))) (j 22 (j 23 z (r u426)) (j 23 (r u427) (r u428)))) (j 7 (j 22 (j 23 z (r u429)) (j 23 (r u430) (r u431))) (j 22 (j 23 z (r u432)) (j 23 (r u433) (r u434))))) (j 22 (j 23 z (j 2 (j 7 (r u437) (r u438)) (j 7 (r u439) (r u440)))) (j 2 (j 7 (j 23 (r u444) (r u526)) (j 23 (r u446) (r u527))) (j 7 (j 23 (r u449) (r u890)) (j 23 (r u469) o)))))) (by decide +kernel)
private theorem u892 : ¬P 16476274721 144737346 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u893 : ¬P 16476307489 144770114 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u894 : ¬P 16476274723 144737348 :=
  win 1092 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u895 : ¬P 16476307491 144770116 :=
  win 68 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u896 : ¬P 16476275745 144738370 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u897 : ¬P 16476308513 144771138 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u898 : ¬P 16476275809 144738434 :=
  win 2178 (j 0 z (j 6 z (j 10 z o))) (by decide +kernel)
private theorem u899 : ¬P 16476308577 144771202 :=
  win 2178 (j 10 z (j 0 z (j 6 z o))) (by decide +kernel)
private theorem u900 : ¬P 16476275747 144738372 :=
  win 68 (j 5 z (j 1 z o)) (by decide +kernel)
private theorem u901 : ¬P 16476308515 144771140 :=
  win 68 (j 5 z (j 1 z o)) (by decide +kernel)
private theorem u902 : ¬P 7549747233 8792310850 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u903 : ¬P 7549747235 8792310852 :=
  win 1092 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u904 : ¬P 7616856097 8727299138 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u905 : ¬P 7617904673 8726283330 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u906 : ¬P 7616856099 8727299140 :=
  win 1092 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u907 : ¬P 7617904675 8726283332 :=
  win 1092 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u908 : ¬P 7549747297 8792312962 :=
  win 2178 (j 0 z (j 6 z o)) (by decide +kernel)
private theorem u909 : ¬P 7616856161 8727301250 :=
  win 2178 (j 0 z (j 6 z o)) (by decide +kernel)
private theorem u910 : ¬P 7549747299 8792312964 :=
  win 68157440 (j 31 z (j 25 z o)) (by decide +kernel)
private theorem u911 : ¬P 7616856163 8727301252 :=
  win 1028 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u912 : ¬P 7549748259 8792344644 :=
  win 68157440 (j 31 z (j 25 z o)) (by decide +kernel)
private theorem u913 : ¬P 7549748323 8792344708 :=
  win 68157440 (j 31 z (j 25 z o)) (by decide +kernel)
private theorem u914 : ¬P 7617905699 8726284356 :=
  win 68 (j 5 z (j 1 z o)) (by decide +kernel)
private theorem u915 : ¬P 1107296289 2215642178 :=
  win 68158528 (j 5 z (j 25 z o)) (by decide +kernel)
private theorem u916 : ¬P 1107296291 2215642180 :=
  win 68158532 (j 1 z (j 5 z (j 25 z o))) (by decide +kernel)
private theorem u917 : ¬P 1174405153 2284848194 :=
  win 2283799616 (j 5 z (j 26 z (j 30 z o))) (by decide +kernel)
private theorem u918 : ¬P 1108344865 2216723522 :=
  win 2149614656 (j 5 z (j 20 z (j 30 z o))) (by decide +kernel)
private theorem u919 : ¬P 1175453729 2283832386 :=
  win 2283832384 (j 5 z (j 20 z (j 26 z (j 30 z o)))) (by decide +kernel)
private theorem u920 : ¬P 1174405155 2284848196 :=
  win 2283799620 (j 1 z (j 5 z (j 26 z (j 30 z o)))) (by decide +kernel)
private theorem u921 : ¬P 1108344867 2216723524 :=
  win 2149614660 (j 1 z (j 5 z (j 20 z (j 30 z o)))) (by decide +kernel)
private theorem u922 : ¬P 1175453731 2283832388 :=
  win 2283832388 (j 1 z (j 5 z (j 20 z (j 26 z (j 30 z o))))) (by decide +kernel)
private theorem u923 : ¬P 1107296353 2215644290 :=
  win 68159618 (j 0 z (j 6 z (j 25 z o))) (by decide +kernel)
private theorem u924 : ¬P 1174405217 2284850306 :=
  win 2283800706 (j 0 z (j 6 z (j 26 z (j 30 z o)))) (by decide +kernel)
private theorem u925 : ¬P 1107296355 2215644292 :=
  win 68157440 (j 25 z o) (by decide +kernel)
private theorem u926 : ¬P 1174405219 2284850308 :=
  win 2283798528 (j 26 z (j 30 z o)) (by decide +kernel)
private theorem u927 : ¬P 1107297315 2215675972 :=
  win 68157440 (j 25 z o) (by decide +kernel)
private theorem u928 : ¬P 1107297379 2215676036 :=
  win 68157440 (j 25 z o) (by decide +kernel)
private theorem u929 : ¬P 1108345891 2216724548 :=
  win 67108864 (j 25 z o) (by decide +kernel)
private theorem u930 : ¬P 1175454755 2283833412 :=
  win 68 (j 5 z (j 1 z o)) (by decide +kernel)
private theorem u931 : ¬P 1108345955 2216724612 :=
  win 67108864 (j 25 z o) (by decide +kernel)
private theorem u932 : ¬P 1175454819 2283833476 :=
  win 2283798528 (j 20 z (j 26 z (j 30 z o))) (by decide +kernel)
private theorem u933 : ¬P 7617905763 8726284420 :=
  win 8589934592 (j 32 (j 11 (j 7 (j 21 (j 15 (j 27 (j 2 (r u915) (r u916)) z) z) (j 2 (j 15 (j 27 z (r u917)) (j 27 (r u918) (r u919))) (j 15 (j 27 z (r u920)) (j 27 (r u921) (r u922))))) z) (j 15 (j 7 z (j 2 (j 21 (j 27 (r u923) z) (j 27 z (r u924))) (j 21 (j 27 (r u925) z) (j 27 z (r u926))))) (j 21 (j 27 (j 2 (j 7 (r u761) (r u762)) (j 7 (r u927) (r u928))) z) (j 2 (j 7 (j 27 (r u763) (r u764)) (j 27 (r u765) (r u766))) (j 7 (j 27 (r u929) (r u930)) (j 27 (r u931) (r u932))))))) o) (by decide +kernel)
private theorem u934 : ¬P 16476275811 144738436 :=
  win 8388608 (j 28 (j 27 z (j 11 (j 7 (j 21 (j 15 (j 2 (r u902) (r u903)) z) (j 2 (j 15 (r u904) (r u905)) (j 15 (r u906) (r u907)))) z) (j 15 (j 7 z (j 2 (j 21 (r u908) (r u909)) (j 21 (r u910) (r u911)))) (j 21 (j 2 (j 7 (r u712) (r u715)) (j 7 (r u912) (r u913))) (j 2 (j 7 (r u738) (r u739)) (j 7 (r u914) (r u933))))))) o) (by decide +kernel)
private theorem u935 : ¬P 11844714529 4631561282 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u936 : ¬P 11844714593 4631563394 :=
  win 2178 (j 0 z (j 6 z o)) (by decide +kernel)
private theorem u937 : ¬P 11844714531 4631561284 :=
  win 1092 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u938 : ¬P 11844714595 4631563396 :=
  win 68157440 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u939 : ¬P 16139681825 470811714 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u940 : ¬P 16408117281 210764866 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u941 : ¬P 16206790689 405800002 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u942 : ¬P 16475226145 145753154 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u943 : ¬P 16139681889 470813826 :=
  win 2178 (j 0 z (j 6 z o)) (by decide +kernel)
private theorem u944 : ¬P 16408117345 210766978 :=
  win 2178 (j 0 z (j 6 z o)) (by decide +kernel)
private theorem u945 : ¬P 16206790753 405802114 :=
  win 2178 (j 0 z (j 6 z o)) (by decide +kernel)
private theorem u946 : ¬P 16475226209 145755266 :=
  win 2178 (j 0 z (j 6 z o)) (by decide +kernel)
private theorem u947 : ¬P 16139681827 470811716 :=
  win 1092 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u948 : ¬P 16408117283 210764868 :=
  win 1092 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u949 : ¬P 16206790691 405800004 :=
  win 1092 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u950 : ¬P 16475226147 145753156 :=
  win 1092 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u951 : ¬P 16139681891 470813828 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem u952 : ¬P 16408117347 210766980 :=
  win 142606336 (j 32 z (j 28 z o)) (by decide +kernel)
private theorem u953 : ¬P 16206790755 405802116 :=
  win 1028 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u954 : ¬P 16475226211 145755268 :=
  win 1028 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u955 : ¬P 16476308579 144771204 :=
  win 65536 (j 15 (j 27 (j 21 (j 23 (j 2 (j 7 (j 11 (r u935) z) (j 11 z (r u936))) (j 7 (j 11 (r u937) z) (j 11 z (r u938)))) z) z) (j 2 (j 7 (j 11 (j 21 (j 23 (r u939) (r u940)) (j 23 (r u941) (r u942))) z) (j 11 z (j 21 (j 23 (r u943) (r u944)) (j 23 (r u945) (r u946))))) (j 7 (j 11 (j 21 (j 23 (r u947) (r u948)) (j 23 (r u949) (r u950))) z) (j 11 z (j 21 (j 23 (r u951) (r u952)) (j 23 (r u953) (r u954))))))) o) (by decide +kernel)
private theorem u956 : ¬P 16610492449 14713922 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u957 : ¬P 16618881057 6587458 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u958 : ¬P 16610492451 14713924 :=
  win 1092 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u959 : ¬P 16618881059 6587460 :=
  win 1092 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u960 : ¬P 16612622369 12649538 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u961 : ¬P 16621010977 4523074 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u962 : ¬P 16612622371 12649540 :=
  win 68 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u963 : ¬P 16621010979 4523076 :=
  win 68 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u964 : ¬P 16610493473 14714946 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u965 : ¬P 16618882081 6588482 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u966 : ¬P 16610493537 14715010 :=
  win 2178 (j 0 z (j 6 z (j 10 z o))) (by decide +kernel)
private theorem u967 : ¬P 16618882145 6588546 :=
  win 2178 (j 0 z (j 6 z (j 10 z o))) (by decide +kernel)
private theorem u968 : ¬P 16610493475 14714948 :=
  win 68 (j 5 z (j 1 z o)) (by decide +kernel)
private theorem u969 : ¬P 16618882083 6588484 :=
  win 68 (j 5 z (j 1 z o)) (by decide +kernel)
private theorem u970 : ¬P 11845763105 4632642626 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u971 : ¬P 11845763107 4632642628 :=
  win 1092 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u972 : ¬P 11844715555 4631595076 :=
  win 68157440 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u973 : ¬P 11845764131 4632643652 :=
  win 68 (j 5 z (j 1 z o)) (by decide +kernel)
private theorem u974 : ¬P 11844715619 4631595140 :=
  win 68157440 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u975 : ¬P 11845764195 4632643716 :=
  win 67108864 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u976 : ¬P 16610493539 14715012 :=
  win 4194304 (j 27 (j 23 (j 11 (j 7 (j 2 (j 15 (j 21 (r u935) z) (j 21 z (r u970))) (j 15 (j 21 (r u937) z) (j 21 z (r u971)))) z) (j 15 (j 7 z (j 21 (j 2 (r u936) (r u938)) z)) (j 2 (j 7 (j 21 (r u711) (r u730)) (j 21 (r u714) (r u731))) (j 7 (j 21 (r u972) (r u973)) (j 21 (r u974) (r u975)))))) z) o) (by decide +kernel)
private theorem u977 : ¬P 13958643745 2583692354 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u978 : ¬P 14227079201 2323645506 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u979 : ¬P 13958643747 2583692356 :=
  win 1092 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u980 : ¬P 14227079203 2323645508 :=
  win 1092 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u981 : ¬P 13958644769 2583726146 :=
  win 34818 (j 0 z (j 10 z o)) (by decide +kernel)
private theorem u982 : ¬P 14227080225 2323679298 :=
  win 34818 (j 0 z (j 10 z o)) (by decide +kernel)
private theorem u983 : ¬P 13958643809 2583694466 :=
  win 2178 (j 0 z (j 6 z o)) (by decide +kernel)
private theorem u984 : ¬P 14227079265 2323647618 :=
  win 2178 (j 0 z (j 6 z o)) (by decide +kernel)
private theorem u985 : ¬P 13958644833 2583726210 :=
  win 34946 (j 0 z (j 6 z (j 10 z o))) (by decide +kernel)
private theorem u986 : ¬P 14227080289 2323679362 :=
  win 34946 (j 0 z (j 6 z (j 10 z o))) (by decide +kernel)
private theorem u987 : ¬P 13958644771 2583726148 :=
  win 268435456 (j 33 z o) (by decide +kernel)
private theorem u988 : ¬P 14227080227 2323679300 :=
  win 142606336 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u989 : ¬P 13958643811 2583694468 :=
  win 268435456 (j 33 z o) (by decide +kernel)
private theorem u990 : ¬P 14227079267 2323647620 :=
  win 142606336 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u991 : ¬P 13958644835 2583726212 :=
  win 268435456 (j 33 z o) (by decide +kernel)
private theorem u992 : ¬P 14227080291 2323679364 :=
  win 142606336 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u993 : ¬P 16106127393 503317570 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u994 : ¬P 16374562849 243270722 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u995 : ¬P 16240345121 373294146 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u996 : ¬P 16508780577 113247298 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u997 : ¬P 16106127395 503317572 :=
  win 1092 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u998 : ¬P 16374562851 243270724 :=
  win 1092 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u999 : ¬P 16240345123 373294148 :=
  win 1092 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u1000 : ¬P 16508780579 113247300 :=
  win 1092 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u1001 : ¬P 16106128417 503351362 :=
  win 34818 (j 0 z (j 10 z o)) (by decide +kernel)
private theorem u1002 : ¬P 16374563873 243304514 :=
  win 34818 (j 0 z (j 10 z o)) (by decide +kernel)
private theorem u1003 : ¬P 16240346145 373327938 :=
  win 34818 (j 0 z (j 10 z o)) (by decide +kernel)
private theorem u1004 : ¬P 16508781601 113281090 :=
  win 34818 (j 0 z (j 10 z o)) (by decide +kernel)
private theorem u1005 : ¬P 16106127457 503319682 :=
  win 2178 (j 0 z (j 6 z o)) (by decide +kernel)
private theorem u1006 : ¬P 16374562913 243272834 :=
  win 2178 (j 0 z (j 6 z o)) (by decide +kernel)
private theorem u1007 : ¬P 16240345185 373296258 :=
  win 2178 (j 0 z (j 6 z o)) (by decide +kernel)
private theorem u1008 : ¬P 16508780641 113249410 :=
  win 2178 (j 0 z (j 6 z o)) (by decide +kernel)
private theorem u1009 : ¬P 16106128481 503351426 :=
  win 34946 (j 0 z (j 6 z (j 10 z o))) (by decide +kernel)
private theorem u1010 : ¬P 16374563937 243304578 :=
  win 34946 (j 0 z (j 6 z (j 10 z o))) (by decide +kernel)
private theorem u1011 : ¬P 16240346209 373328002 :=
  win 34946 (j 0 z (j 6 z (j 10 z o))) (by decide +kernel)
private theorem u1012 : ¬P 16508781665 113281154 :=
  win 34946 (j 0 z (j 6 z (j 10 z o))) (by decide +kernel)
private theorem u1013 : ¬P 16106128419 503351364 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem u1014 : ¬P 16374563875 243304516 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem u1015 : ¬P 16240346147 373327940 :=
  win 68 (j 5 z (j 1 z o)) (by decide +kernel)
private theorem u1016 : ¬P 16508781603 113281092 :=
  win 68 (j 5 z (j 1 z o)) (by decide +kernel)
private theorem u1017 : ¬P 16106127459 503319684 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem u1018 : ¬P 16374562915 243272836 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem u1019 : ¬P 16240345187 373296260 :=
  win 1028 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u1020 : ¬P 16508780643 113249412 :=
  win 1028 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u1021 : ¬P 16106128483 503351428 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem u1022 : ¬P 16374563939 243304580 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem u1023 : ¬P 16240346211 373328004 :=
  win 339738624 (j 31 z (j 27 z (j 33 z o))) (by decide +kernel)
private theorem u1024 : ¬P 12884901921 2550137922 :=
  win 2281702464 (j 5 z (j 32 z o)) (by decide +kernel)
private theorem u1025 : ¬P 13153337377 2290091074 :=
  win 2290091072 (j 5 z (j 28 z (j 32 z o))) (by decide +kernel)
private theorem u1026 : ¬P 13019119649 2487223362 :=
  win 339739712 (j 5 z (j 27 z (j 33 z o))) (by decide +kernel)
private theorem u1027 : ¬P 13287555105 2227176514 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u1028 : ¬P 12884901923 2550137924 :=
  win 2281702468 (j 1 z (j 5 z (j 32 z o))) (by decide +kernel)
private theorem u1029 : ¬P 13153337379 2290091076 :=
  win 2290091076 (j 1 z (j 5 z (j 28 z (j 32 z o)))) (by decide +kernel)
private theorem u1030 : ¬P 13019119651 2487223364 :=
  win 339739716 (j 1 z (j 5 z (j 27 z (j 33 z o)))) (by decide +kernel)
private theorem u1031 : ¬P 13287555107 2227176516 :=
  win 1092 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u1032 : ¬P 12884902945 2550171714 :=
  win 2281736194 (j 0 z (j 10 z (j 32 z o))) (by decide +kernel)
private theorem u1033 : ¬P 13153338401 2290124866 :=
  win 2290124802 (j 0 z (j 10 z (j 28 z (j 32 z o)))) (by decide +kernel)
private theorem u1034 : ¬P 13019120673 2487257154 :=
  win 339773442 (j 0 z (j 10 z (j 27 z (j 33 z o)))) (by decide +kernel)
private theorem u1035 : ¬P 13287556129 2227210306 :=
  win 34818 (j 0 z (j 10 z o)) (by decide +kernel)
private theorem u1036 : ¬P 12884901985 2550140034 :=
  win 2281703554 (j 0 z (j 6 z (j 32 z o))) (by decide +kernel)
private theorem u1037 : ¬P 13153337441 2290093186 :=
  win 2290092162 (j 0 z (j 6 z (j 28 z (j 32 z o)))) (by decide +kernel)
private theorem u1038 : ¬P 13019119713 2487225474 :=
  win 339740802 (j 0 z (j 6 z (j 27 z (j 33 z o)))) (by decide +kernel)
private theorem u1039 : ¬P 13287555169 2227178626 :=
  win 2178 (j 0 z (j 6 z o)) (by decide +kernel)
private theorem u1040 : ¬P 12884903009 2550171778 :=
  win 2281736322 (j 0 z (j 6 z (j 10 z (j 32 z o)))) (by decide +kernel)
private theorem u1041 : ¬P 13153338465 2290124930 :=
  win 2290124930 (j 0 z (j 6 z (j 10 z (j 28 z (j 32 z o))))) (by decide +kernel)
private theorem u1042 : ¬P 13019120737 2487257218 :=
  win 339773570 (j 0 z (j 6 z (j 10 z (j 27 z (j 33 z o))))) (by decide +kernel)
private theorem u1043 : ¬P 13287556193 2227210370 :=
  win 34946 (j 0 z (j 6 z (j 10 z o))) (by decide +kernel)
private theorem u1044 : ¬P 12884902947 2550171716 :=
  win 2281701376 (j 32 z o) (by decide +kernel)
private theorem u1045 : ¬P 13153338403 2290124868 :=
  win 2290089984 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u1046 : ¬P 13019120675 2487257156 :=
  win 339738624 (j 27 z (j 33 z o)) (by decide +kernel)
private theorem u1047 : ¬P 13287556131 2227210308 :=
  win 2155872256 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u1048 : ¬P 12884901987 2550140036 :=
  win 2281701376 (j 32 z o) (by decide +kernel)
private theorem u1049 : ¬P 13153337443 2290093188 :=
  win 2290089984 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u1050 : ¬P 13019119715 2487225476 :=
  win 339738624 (j 27 z (j 33 z o)) (by decide +kernel)
private theorem u1051 : ¬P 13287555171 2227178628 :=
  win 2155872256 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u1052 : ¬P 12884903011 2550171780 :=
  win 2281701376 (j 32 z o) (by decide +kernel)
private theorem u1053 : ¬P 13153338467 2290124932 :=
  win 2290089984 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u1054 : ¬P 13019120739 2487257220 :=
  win 339738624 (j 27 z (j 33 z o)) (by decide +kernel)
private theorem u1055 : ¬P 13287556195 2227210372 :=
  win 2155872256 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u1056 : ¬P 16508781667 113281156 :=
  win 33554432 (j 30 (j 11 (j 7 (j 15 (j 2 (j 22 (j 26 (j 23 (r u1024) (r u1025)) z) (j 26 z (j 23 (r u1026) (r u1027)))) (j 22 (j 26 (j 23 (r u1028) (r u1029)) z) (j 26 z (j 23 (r u1030) (r u1031))))) z) z) (j 2 (j 7 (j 15 z (j 22 (j 26 (j 23 (r u1032) (r u1033)) z) (j 26 z (j 23 (r u1034) (r u1035))))) (j 15 (j 22 (j 26 (j 23 (r u1036) (r u1037)) z) (j 26 z (j 23 (r u1038) (r u1039)))) (j 22 (j 26 (j 23 (r u1040) (r u1041)) z) (j 26 z (j 23 (r u1042) (r u1043)))))) (j 7 (j 15 z (j 22 (j 26 (j 23 (r u1044) (r u1045)) z) (j 26 z (j 23 (r u1046) (r u1047))))) (j 15 (j 22 (j 26 (j 23 (r u1048) (r u1049)) z) (j 26 z (j 23 (r u1050) (r u1051)))) (j 22 (j 26 (j 23 (r u1052) (r u1053)) z) (j 26 z (j 23 (r u1054) (r u1055)))))))) o) (by decide +kernel)
private theorem u1057 : ¬P 16273899553 340788290 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u1058 : ¬P 16273899555 340788292 :=
  win 1092 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u1059 : ¬P 16273900577 340822082 :=
  win 34818 (j 0 z (j 10 z o)) (by decide +kernel)
private theorem u1060 : ¬P 16273899617 340790402 :=
  win 2178 (j 0 z (j 6 z o)) (by decide +kernel)
private theorem u1061 : ¬P 16273900641 340822146 :=
  win 34946 (j 0 z (j 6 z (j 10 z o))) (by decide +kernel)
private theorem u1062 : ¬P 16139682851 470845508 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem u1063 : ¬P 16273900579 340822084 :=
  win 68 (j 5 z (j 1 z o)) (by decide +kernel)
private theorem u1064 : ¬P 16273899619 340790404 :=
  win 1028 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u1065 : ¬P 16139682915 470845572 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem u1066 : ¬P 16273900643 340822148 :=
  win 340787200 (j 31 z (j 25 z (j 27 z (j 33 z o)))) (by decide +kernel)
private theorem u1067 : ¬P 16618882147 6588548 :=
  win 2359296 (j 26 (j 20 (j 22 (j 11 (j 7 (j 15 (j 2 (j 23 (r u977) (r u978)) (j 23 (r u979) (r u980))) z) z) (j 2 (j 7 (j 15 z (j 23 (r u981) (r u982))) (j 15 (j 23 (r u983) (r u984)) (j 23 (r u985) (r u986)))) (j 7 (j 15 z (j 23 (r u987) (r u988))) (j 15 (j 23 (r u989) (r u990)) (j 23 (r u991) (r u992)))))) z) z) (j 20 (j 11 (j 7 (j 15 (j 2 (j 22 (j 23 (r u993) (r u994)) (j 23 (r u995) (r u996))) (j 22 (j 23 (r u997) (r u998)) (j 23 (r u999) (r u1000)))) z) z) (j 2 (j 7 (j 15 z (j 22 (j 23 (r u1001) (r u1002)) (j 23 (r u1003) (r u1004)))) (j 15 (j 22 (j 23 (r u1005) (r u1006)) (j 23 (r u1007) (r u1008))) (j 22 (j 23 (r u1009) (r u1010)) (j 23 (r u1011) (r u1012))))) (j 7 (j 15 z (j 22 (j 23 (r u1013) (r u1014)) (j 23 (r u1015) (r u1016)))) (j 15 (j 22 (j 23 (r u1017) (r u1018)) (j 23 (r u1019) (r u1020))) (j 22 (j 23 (r u1021) (r u1022)) (j 23 (r u1023) (r u1056))))))) (j 23 (j 11 (j 7 (j 15 (j 2 (j 22 (r u939) (r u1057)) (j 22 (r u947) (r u1058))) z) z) (j 2 (j 7 (j 15 z (j 22 (r u713) (r u1059))) (j 15 (j 22 (r u943) (r u1060)) (j 22 (r u716) (r u1061)))) (j 7 (j 15 z (j 22 (r u1062) (r u1063))) (j 15 (j 22 (r u951) (r u1064)) (j 22 (r u1065) (r u1066)))))) o))) (by decide +kernel)
private theorem u1068 : ¬P 16621012001 4524098 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u1069 : ¬P 16621012065 4524162 :=
  win 2178 (j 10 z (j 0 z (j 6 z o))) (by decide +kernel)
private theorem u1070 : ¬P 16612623395 12650564 :=
  win 68 (j 5 z (j 1 z o)) (by decide +kernel)
private theorem u1071 : ¬P 16621012003 4524100 :=
  win 68 (j 5 z (j 1 z o)) (by decide +kernel)
private theorem u1072 : ¬P 16408118305 210798658 :=
  win 34818 (j 0 z (j 10 z o)) (by decide +kernel)
private theorem u1073 : ¬P 16408118369 210798722 :=
  win 34946 (j 0 z (j 6 z (j 10 z o))) (by decide +kernel)
private theorem u1074 : ¬P 16408118307 210798660 :=
  win 142606336 (j 32 z (j 28 z o)) (by decide +kernel)
private theorem u1075 : ¬P 16408118371 210798724 :=
  win 142606336 (j 32 z (j 28 z o)) (by decide +kernel)
private theorem u1076 : ¬P 16612623459 12650628 :=
  win 4259840 (j 27 (j 23 (j 11 (j 7 (j 2 (j 15 (j 21 (r u935) z) (j 21 z (r u970))) (j 15 (j 21 (r u937) z) (j 21 z (r u971)))) z) (j 15 (j 7 z (j 21 (j 2 (r u936) (r u938)) z)) (j 2 (j 7 (j 21 (r u711) (r u730)) (j 21 (r u714) (r u731))) (j 7 (j 21 (r u972) (r u973)) (j 21 (r u974) (r u975)))))) z) (j 15 (j 2 (j 7 (j 11 (j 21 (j 23 (r u939) (r u940)) (j 23 (r u941) (r u942))) z) (j 11 z (j 21 (j 23 (r u943) (r u944)) (j 23 (r u945) (r u946))))) (j 7 (j 11 (j 21 (j 23 (r u947) (r u948)) (j 23 (r u949) (r u950))) z) (j 11 z (j 21 (j 23 (r u951) (r u952)) (j 23 (r u953) (r u954)))))) (j 21 (j 11 z (j 2 (j 7 (j 23 (r u713) (r u1072)) (j 23 (r u716) (r u1073))) (j 7 (j 23 (r u1062) (r u1074)) (j 23 (r u1065) (r u1075))))) o))) (by decide +kernel)
private theorem u1077 : P 16621012067 4524164 :=
  lose (j 22 (j 18 (j 11 (j 7 (j 2 (j 16 (r u892) (r u893)) (j 16 (r u894) (r u895))) z) (j 2 (j 7 (j 16 (r u896) (r u897)) (j 16 (r u898) (r u899))) (j 7 (j 16 (r u900) (r u901)) (j 16 (r u934) (r u955))))) z) (j 11 (j 7 (j 16 (j 2 (j 18 (r u956) (r u957)) (j 18 (r u958) (r u959))) (j 2 (j 18 (r u960) (r u961)) (j 18 (r u962) (r u963)))) z) (j 16 (j 2 (j 7 (j 18 (r u964) (r u965)) (j 18 (r u966) (r u967))) (j 7 (j 18 (r u968) (r u969)) (j 18 (r u976) (r u1067)))) (j 2 (j 7 (j 18 (r u696) (r u1068)) (j 18 (r u707) (r u1069))) (j 7 (j 18 (r u1070) (r u1071)) (j 18 (r u1076) o)))))) (by decide +kernel)
private theorem u1078 : ¬P 238059563 272696644 :=
  win 64 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u1079 : ¬P 506495019 12649796 :=
  win 64 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u1080 : ¬P 238060587 272697668 :=
  win 64 (j 5 z (j 1 z o)) (by decide +kernel)
private theorem u1081 : ¬P 506496043 12650820 :=
  win 64 (j 5 z (j 1 z o)) (by decide +kernel)
private theorem u1082 : ¬P 238059567 272696768 :=
  win 128 (j 2 z o) (by decide +kernel)
private theorem u1083 : ¬P 506495023 12649920 :=
  win 128 (j 2 z o) (by decide +kernel)
private theorem u1084 : ¬P 34603047 69240008 :=
  win 2129920 (j 20 z o) (by decide +kernel)
private theorem u1085 : ¬P 34635815 69272776 :=
  win 2097152 (j 20 z o) (by decide +kernel)
private theorem u1086 : ¬P 36732967 71369928 :=
  win 71368704 (j 15 z (j 21 z (j 25 z o))) (by decide +kernel)
private theorem u1087 : ¬P 34604135 69240968 :=
  win 67108864 (j 25 z o) (by decide +kernel)
private theorem u1088 : ¬P 34636903 69273736 :=
  win 2097152 (j 20 z o) (by decide +kernel)
private theorem u1089 : ¬P 36734055 71370888 :=
  win 71368704 (j 15 z (j 21 z (j 25 z o))) (by decide +kernel)
private theorem u1090 : ¬P 238060647 272697480 :=
  win 268435456 (j 27 (j 7 (j 3 (j 16 (j 22 (j 11 (r u452) (r u459)) z) (j 11 (j 22 (r u455) (r u456)) (j 22 (r u465) (r u466)))) z) (j 11 (j 3 z (j 16 (j 22 (r u1084) z) (j 22 (r u1085) (r u1086)))) (j 16 (j 22 (j 3 (r u460) (r u1087)) z) (j 3 (j 22 (r u467) (r u468)) (j 22 (r u1088) (r u1089)))))) o) (by decide +kernel)
private theorem u1091 : ¬P 506496103 12650632 :=
  win 8 (j 2 (j 11 (j 7 (j 16 (j 22 (j 23 z (r u417)) (j 23 (r u418) (r u419))) (j 22 (j 23 z (r u435)) (j 23 (r u442) (r u501)))) z) (j 16 (j 7 (j 22 (j 23 z (r u423)) (j 23 (r u424) (r u425))) (j 22 (j 23 z (r u426)) (j 23 (r u427) (r u428)))) (j 22 (j 23 z (j 7 (r u437) (r u438))) (j 7 (j 23 (r u444) (r u526)) (j 23 (r u446) (r u527)))))) o) (by decide +kernel)
private theorem u1092 : ¬P 34603051 69240132 :=
  win 2129920 (j 20 z o) (by decide +kernel)
private theorem u1093 : ¬P 34604075 69241156 :=
  win 67108864 (j 25 z o) (by decide +kernel)
private theorem u1094 : ¬P 34635819 69272900 :=
  win 2097152 (j 20 z o) (by decide +kernel)
private theorem u1095 : ¬P 36732971 71370052 :=
  win 71368704 (j 15 z (j 21 z (j 25 z o))) (by decide +kernel)
private theorem u1096 : ¬P 34636843 69273924 :=
  win 2097152 (j 20 z o) (by decide +kernel)
private theorem u1097 : ¬P 36733995 71371076 :=
  win 71368704 (j 15 z (j 21 z (j 25 z o))) (by decide +kernel)
private theorem u1098 : ¬P 34603055 69240256 :=
  win 2129920 (j 20 z o) (by decide +kernel)
private theorem u1099 : ¬P 34635823 69273024 :=
  win 2097152 (j 20 z o) (by decide +kernel)
private theorem u1100 : ¬P 36732975 71370176 :=
  win 128 (j 2 z o) (by decide +kernel)
private theorem u1101 : ¬P 34604143 69241216 :=
  win 67108864 (j 25 z o) (by decide +kernel)
private theorem u1102 : ¬P 34636911 69273984 :=
  win 2097152 (j 20 z o) (by decide +kernel)
private theorem u1103 : ¬P 36734063 71371136 :=
  win 71368704 (j 15 z (j 21 z (j 25 z o))) (by decide +kernel)
private theorem u1104 : ¬P 238060655 272697728 :=
  win 268435456 (j 27 (j 7 (j 8 z (j 16 (j 22 (j 11 (r u1092) (r u1093)) z) (j 11 (j 22 (r u1094) (r u1095)) (j 22 (r u1096) (r u1097))))) (j 11 (j 16 (j 22 (j 8 (r u1084) (r u1098)) z) (j 8 (j 22 (r u1085) (r u1086)) (j 22 (r u1099) (r u1100)))) (j 16 (j 22 (j 8 (r u1087) (r u1101)) z) (j 8 (j 22 (r u1088) (r u1089)) (j 22 (r u1102) (r u1103)))))) o) (by decide +kernel)
private theorem u1105 : P 506496111 12650880 :=
  lose (j 7 (j 8 z (j 16 (j 11 (j 22 (j 23 z (r u534)) (j 23 (r u535) (r u536))) (j 22 (j 23 z (r u537)) (j 23 (r u538) (r u539)))) (j 22 (j 23 z (j 11 (r u552) (r u553))) (j 11 (j 23 (r u1078) (r u1079)) (j 23 (r u1080) (r u1081)))))) (j 11 (j 16 (j 8 (j 22 (j 23 z (r u540)) (j 23 (r u541) (r u542))) (j 22 (j 23 z (r u543)) (j 23 (r u544) (r u545)))) (j 22 (j 23 z (j 8 (r u554) (r u555))) (j 8 (j 23 (r u566) (r u567)) (j 23 (r u1082) (r u1083))))) (j 16 (j 8 (j 22 (j 23 z (r u546)) (j 23 (r u547) (r u548))) (j 22 (j 23 z (r u549)) (j 23 (r u550) (r u551)))) (j 22 (j 23 z (j 8 (r u556) (r u557))) (j 8 (j 23 (r u1090) (r u1091)) (j 23 (r u1104) o)))))) (by decide +kernel)
private theorem u1106 : ¬P 16476274731 144737604 :=
  win 1088 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u1107 : ¬P 16476307499 144770372 :=
  win 64 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u1108 : ¬P 16476275755 144738628 :=
  win 64 (j 5 z (j 1 z o)) (by decide +kernel)
private theorem u1109 : ¬P 16476308523 144771396 :=
  win 64 (j 5 z (j 1 z o)) (by decide +kernel)
private theorem u1110 : ¬P 16476274727 144737480 :=
  win 1088 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u1111 : ¬P 16476307495 144770248 :=
  win 64 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u1112 : ¬P 16476274735 144737728 :=
  win 128 (j 2 z o) (by decide +kernel)
private theorem u1113 : ¬P 16476307503 144770496 :=
  win 128 (j 2 z o) (by decide +kernel)
private theorem u1114 : ¬P 16207839265 404784194 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u1115 : ¬P 16476275815 144738440 :=
  win 8 (j 2 (j 27 (j 23 (j 11 (j 7 (j 15 (j 21 (r u935) z) (j 21 z (r u970))) z) (j 15 (j 7 z (j 21 (r u936) z)) (j 7 (j 21 (r u711) (r u730)) (j 21 (r u714) (r u731))))) z) (j 11 (j 7 (j 21 (j 15 (j 23 (r u939) (r u940)) z) (j 15 (j 23 (r u941) (r u942)) (j 23 (r u1114) (r u892)))) z) (j 15 (j 7 z (j 21 (j 23 (r u943) (r u944)) (j 23 (r u945) (r u946)))) (j 21 (j 7 (j 23 (r u713) (r u1072)) (j 23 (r u716) (r u1073))) (j 7 (j 23 (r u828) (r u896)) (j 23 (r u830) (r u898))))))) o) (by decide +kernel)
private theorem u1116 : ¬P 16476308583 144771208 :=
  win 65544 (j 15 (j 27 (j 21 (j 23 (j 2 (j 7 (j 11 (r u935) z) (j 11 z (r u936))) (j 7 (j 11 (r u937) z) (j 11 z (r u938)))) z) z) (j 2 (j 7 (j 11 (j 21 (j 23 (r u939) (r u940)) (j 23 (r u941) (r u942))) z) (j 11 z (j 21 (j 23 (r u943) (r u944)) (j 23 (r u945) (r u946))))) (j 7 (j 11 (j 21 (j 23 (r u947) (r u948)) (j 23 (r u949) (r u950))) z) (j 11 z (j 21 (j 23 (r u951) (r u952)) (j 23 (r u953) (r u954))))))) (j 2 (j 27 (j 23 (j 11 (j 21 z (j 7 (r u970) z)) (j 7 (j 21 (r u711) (r u730)) (j 21 (r u714) (r u731)))) z) (j 11 (j 21 z (j 7 (j 23 (r u1114) (r u892)) z)) (j 21 (j 7 (j 23 (r u713) (r u1072)) (j 23 (r u716) (r u1073))) (j 7 (j 23 (r u828) (r u896)) (j 23 (r u830) (r u898)))))) o)) (by decide +kernel)
private theorem u1117 : ¬P 11811160067 4664066148 :=
  win 68 (j 1 z o) (by decide +kernel)
private theorem u1118 : ¬P 11844714499 4631560292 :=
  win 68 (j 1 z o) (by decide +kernel)
private theorem u1119 : ¬P 11811160099 4664067140 :=
  win 1092 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u1120 : ¬P 11811160131 4664068260 :=
  win 2208 (j 0 z (j 6 z o)) (by decide +kernel)
private theorem u1121 : ¬P 11844714563 4631562404 :=
  win 2208 (j 0 z (j 6 z o)) (by decide +kernel)
private theorem u1122 : ¬P 11811160163 4664069252 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem u1123 : ¬P 16106127363 503316580 :=
  win 68 (j 1 z o) (by decide +kernel)
private theorem u1124 : ¬P 16374562819 243269732 :=
  win 68 (j 1 z o) (by decide +kernel)
private theorem u1125 : ¬P 16173236227 438304868 :=
  win 68 (j 1 z o) (by decide +kernel)
private theorem u1126 : ¬P 16441671683 178258020 :=
  win 68 (j 1 z o) (by decide +kernel)
private theorem u1127 : ¬P 16139681795 470810724 :=
  win 68 (j 1 z o) (by decide +kernel)
private theorem u1128 : ¬P 16408117251 210763876 :=
  win 68 (j 1 z o) (by decide +kernel)
private theorem u1129 : ¬P 16206790659 405799012 :=
  win 68 (j 1 z o) (by decide +kernel)
private theorem u1130 : ¬P 16475226115 145752164 :=
  win 68 (j 1 z o) (by decide +kernel)
private theorem u1131 : ¬P 16173236259 438305860 :=
  win 1092 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u1132 : ¬P 16441671715 178259012 :=
  win 1092 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u1133 : ¬P 16106127427 503318692 :=
  win 2208 (j 0 z (j 6 z o)) (by decide +kernel)
private theorem u1134 : ¬P 16374562883 243271844 :=
  win 2208 (j 0 z (j 6 z o)) (by decide +kernel)
private theorem u1135 : ¬P 16173236291 438306980 :=
  win 2208 (j 0 z (j 6 z o)) (by decide +kernel)
private theorem u1136 : ¬P 16441671747 178260132 :=
  win 2208 (j 0 z (j 6 z o)) (by decide +kernel)
private theorem u1137 : ¬P 16139681859 470812836 :=
  win 2208 (j 0 z (j 6 z o)) (by decide +kernel)
private theorem u1138 : ¬P 16408117315 210765988 :=
  win 2208 (j 0 z (j 6 z o)) (by decide +kernel)
private theorem u1139 : ¬P 16206790723 405801124 :=
  win 2208 (j 0 z (j 6 z o)) (by decide +kernel)
private theorem u1140 : ¬P 16475226179 145754276 :=
  win 2208 (j 0 z (j 6 z o)) (by decide +kernel)
private theorem u1141 : ¬P 16173236323 438307972 :=
  win 1028 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u1142 : ¬P 16441671779 178261124 :=
  win 1028 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u1143 : ¬P 11811160071 4664066280 :=
  win 168 (j 0 z (j 2 z o)) (by decide +kernel)
private theorem u1144 : ¬P 11844714503 4631560424 :=
  win 168 (j 0 z (j 2 z o)) (by decide +kernel)
private theorem u1145 : ¬P 11811160135 4664068264 :=
  win 2216 (j 0 z (j 2 z (j 6 z o))) (by decide +kernel)
private theorem u1146 : ¬P 11844714567 4631562408 :=
  win 2216 (j 0 z (j 2 z (j 6 z o))) (by decide +kernel)
private theorem u1147 : ¬P 16106127367 503316712 :=
  win 168 (j 0 z (j 2 z o)) (by decide +kernel)
private theorem u1148 : ¬P 16374562823 243269864 :=
  win 168 (j 0 z (j 2 z o)) (by decide +kernel)
private theorem u1149 : ¬P 16173236231 438305000 :=
  win 168 (j 0 z (j 2 z o)) (by decide +kernel)
private theorem u1150 : ¬P 16441671687 178258152 :=
  win 168 (j 0 z (j 2 z o)) (by decide +kernel)
private theorem u1151 : ¬P 16139681799 470810856 :=
  win 168 (j 0 z (j 2 z o)) (by decide +kernel)
private theorem u1152 : ¬P 16408117255 210764008 :=
  win 168 (j 0 z (j 2 z o)) (by decide +kernel)
private theorem u1153 : ¬P 16206790663 405799144 :=
  win 168 (j 0 z (j 2 z o)) (by decide +kernel)
private theorem u1154 : ¬P 16475226119 145752296 :=
  win 168 (j 0 z (j 2 z o)) (by decide +kernel)
private theorem u1155 : ¬P 16106127431 503318696 :=
  win 2216 (j 0 z (j 2 z (j 6 z o))) (by decide +kernel)
private theorem u1156 : ¬P 16374562887 243271848 :=
  win 2216 (j 0 z (j 2 z (j 6 z o))) (by decide +kernel)
private theorem u1157 : ¬P 16173236295 438306984 :=
  win 2216 (j 0 z (j 2 z (j 6 z o))) (by decide +kernel)
private theorem u1158 : ¬P 16441671751 178260136 :=
  win 2216 (j 0 z (j 2 z (j 6 z o))) (by decide +kernel)
private theorem u1159 : ¬P 16139681863 470812840 :=
  win 2216 (j 0 z (j 2 z (j 6 z o))) (by decide +kernel)
private theorem u1160 : ¬P 16408117319 210765992 :=
  win 2216 (j 0 z (j 2 z (j 6 z o))) (by decide +kernel)
private theorem u1161 : ¬P 16206790727 405801128 :=
  win 2216 (j 0 z (j 2 z (j 6 z o))) (by decide +kernel)
private theorem u1162 : ¬P 16475226183 145754280 :=
  win 2216 (j 0 z (j 2 z (j 6 z o))) (by decide +kernel)
private theorem u1163 : ¬P 11811160103 4664067272 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem u1164 : ¬P 11811160167 4664069256 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem u1165 : ¬P 16106127399 503317704 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem u1166 : ¬P 16374562855 243270856 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem u1167 : ¬P 16173236263 438305992 :=
  win 1088 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u1168 : ¬P 16441671719 178259144 :=
  win 1088 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u1169 : ¬P 16106127463 503319688 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem u1170 : ¬P 16374562919 243272840 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem u1171 : ¬P 16173236327 438307976 :=
  win 169869312 (j 32 z (j 26 z (j 30 z o))) (by decide +kernel)
private theorem u1172 : ¬P 16441671783 178261128 :=
  win 178257920 (j 32 z (j 26 z (j 28 z (j 30 z o)))) (by decide +kernel)
private theorem u1173 : ¬P 16476275823 144738688 :=
  win 33024 (j 3 (j 27 (j 21 (j 23 (j 7 (j 11 (j 10 (j 20 (r u1117) (r u1118)) (j 20 (r u1119) (r u937))) z) (j 11 z (j 10 (j 20 (r u1120) (r u1121)) (j 20 (r u1122) (r u938))))) z) z) (j 7 (j 11 (j 10 (j 20 (j 21 (j 23 (r u1123) (r u1124)) (j 23 (r u1125) (r u1126))) (j 21 (j 23 (r u1127) (r u1128)) (j 23 (r u1129) (r u1130)))) (j 20 (j 21 (j 23 (r u997) (r u998)) (j 23 (r u1131) (r u1132))) (j 21 (j 23 (r u947) (r u948)) (j 23 (r u949) (r u950))))) z) (j 11 z (j 10 (j 20 (j 21 (j 23 (r u1133) (r u1134)) (j 23 (r u1135) (r u1136))) (j 21 (j 23 (r u1137) (r u1138)) (j 23 (r u1139) (r u1140)))) (j 20 (j 21 (j 23 (r u1017) (r u1018)) (j 23 (r u1141) (r u1142))) (j 21 (j 23 (r u951) (r u952)) (j 23 (r u953) (r u954)))))))) (j 10 (j 7 z (j 27 (j 21 (j 23 (j 11 (j 20 (r u1143) (r u1144)) (j 20 (r u1145) (r u1146))) z) z) (j 11 (j 20 (j 21 (j 23 (r u1147) (r u1148)) (j 23 (r u1149) (r u1150))) (j 21 (j 23 (r u1151) (r u1152)) (j 23 (r u1153) (r u1154)))) (j 20 (j 21 (j 23 (r u1155) (r u1156)) (j 23 (r u1157) (r u1158))) (j 21 (j 23 (r u1159) (r u1160)) (j 23 (r u1161) (r u1162))))))) (j 20 (j 7 z (j 27 (j 21 (j 23 (j 11 (r u1163) (r u1164)) z) z) (j 11 (j 21 (j 23 (r u1165) (r u1166)) (j 23 (r u1167) (r u1168))) (j 21 (j 23 (r u1169) (r u1170)) (j 23 (r u1171) (r u1172)))))) o))) (by decide +kernel)
private theorem u1174 : ¬P 7549780011 8792376644 :=
  win 67108864 (j 31 z (j 25 z o)) (by decide +kernel)
private theorem u1175 : ¬P 7549748267 8792344900 :=
  win 68157440 (j 31 z (j 25 z o)) (by decide +kernel)
private theorem u1176 : ¬P 7549781035 8792377668 :=
  win 2048 (j 10 z o) (by decide +kernel)
private theorem u1177 : ¬P 7617904683 8726283588 :=
  win 1088 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u1178 : ¬P 7617937451 8726316356 :=
  win 64 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u1179 : ¬P 7617905707 8726284612 :=
  win 64 (j 5 z (j 1 z o)) (by decide +kernel)
private theorem u1180 : ¬P 7617938475 8726317380 :=
  win 64 (j 5 z (j 1 z o)) (by decide +kernel)
private theorem u1181 : ¬P 7549780007 8792376520 :=
  win 67108864 (j 31 z (j 25 z o)) (by decide +kernel)
private theorem u1182 : ¬P 7549780015 8792376768 :=
  win 128 (j 2 z o) (by decide +kernel)
private theorem u1183 : ¬P 7617904679 8726283464 :=
  win 1088 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u1184 : ¬P 7617937447 8726316232 :=
  win 64 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u1185 : ¬P 7617904687 8726283712 :=
  win 128 (j 2 z o) (by decide +kernel)
private theorem u1186 : ¬P 7617937455 8726316480 :=
  win 128 (j 2 z o) (by decide +kernel)
private theorem u1187 : ¬P 7549748327 8792344712 :=
  win 68157440 (j 31 z (j 25 z o)) (by decide +kernel)
private theorem u1188 : ¬P 7549781095 8792377480 :=
  win 67108864 (j 31 z (j 25 z o)) (by decide +kernel)
private theorem u1189 : ¬P 7549748335 8792344960 :=
  win 68157440 (j 31 z (j 25 z o)) (by decide +kernel)
private theorem u1190 : ¬P 7549781103 8792377728 :=
  win 67108864 (j 31 z (j 25 z o)) (by decide +kernel)
private theorem u1191 : ¬P 1107296295 2215642312 :=
  win 68157440 (j 25 z o) (by decide +kernel)
private theorem u1192 : ¬P 1174405159 2284848328 :=
  win 2283798528 (j 26 z (j 30 z o)) (by decide +kernel)
private theorem u1193 : ¬P 1108344871 2216723656 :=
  win 2149613568 (j 20 z (j 30 z o)) (by decide +kernel)
private theorem u1194 : ¬P 1175453735 2283832520 :=
  win 2283831296 (j 20 z (j 26 z (j 30 z o))) (by decide +kernel)
private theorem u1195 : ¬P 1107296359 2215644296 :=
  win 68157440 (j 25 z o) (by decide +kernel)
private theorem u1196 : ¬P 1174405223 2284850312 :=
  win 2283798528 (j 26 z (j 30 z o)) (by decide +kernel)
private theorem u1197 : ¬P 1107297383 2215676040 :=
  win 68157440 (j 25 z o) (by decide +kernel)
private theorem u1198 : ¬P 1108345959 2216724616 :=
  win 67108864 (j 25 z o) (by decide +kernel)
private theorem u1199 : ¬P 1175454823 2283833480 :=
  win 2283798528 (j 20 z (j 26 z (j 30 z o))) (by decide +kernel)
private theorem u1200 : ¬P 7617905767 8726284424 :=
  win 8589934592 (j 32 (j 7 (j 3 (j 15 (j 11 (j 21 (j 27 (r u916) z) (j 27 z (r u920))) z) (j 21 (j 11 z (j 27 (r u927) z)) (j 11 (j 27 (r u921) (r u922)) (j 27 (r u929) (r u930))))) z) (j 11 (j 3 z (j 21 (j 15 (j 27 (r u1191) z) z) (j 15 (j 27 z (r u1192)) (j 27 (r u1193) (r u1194))))) (j 15 (j 3 (j 21 (j 27 (r u925) z) (j 27 z (r u926))) (j 21 (j 27 (r u1195) z) (j 27 z (r u1196)))) (j 21 (j 27 (j 3 (r u928) (r u1197)) z) (j 3 (j 27 (r u931) (r u932)) (j 27 (r u1198) (r u1199))))))) o) (by decide +kernel)
private theorem u1201 : ¬P 3254779937 4363125826 :=
  win 4363125824 (j 5 z (j 25 z (j 31 z o))) (by decide +kernel)
private theorem u1202 : ¬P 3321888801 4432331842 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u1203 : ¬P 3254780001 4363127938 :=
  win 4363126914 (j 0 z (j 6 z (j 25 z (j 31 z o)))) (by decide +kernel)
private theorem u1204 : ¬P 3321888865 4432333954 :=
  win 2178 (j 0 z (j 6 z o)) (by decide +kernel)
private theorem u1205 : ¬P 3254779939 4363125828 :=
  win 4363125828 (j 1 z (j 5 z (j 25 z (j 31 z o)))) (by decide +kernel)
private theorem u1206 : ¬P 3321888803 4432331844 :=
  win 1092 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u1207 : ¬P 3254780003 4363127940 :=
  win 4363124736 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u1208 : ¬P 3321888867 4432333956 :=
  win 4296015872 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u1209 : ¬P 3255828513 4364207170 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u1210 : ¬P 3322937377 4431316034 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u1211 : ¬P 3255829537 4364208194 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u1212 : ¬P 3322938401 4431317058 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u1213 : ¬P 3255829601 4364208258 :=
  win 4362076160 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u1214 : ¬P 3322938465 4431317122 :=
  win 2178 (j 0 z (j 6 z (j 10 z o))) (by decide +kernel)
private theorem u1215 : ¬P 7617938535 8726317192 :=
  win 8590000136 (j 15 (j 2 (j 7 (j 11 (j 21 (j 27 (j 32 (r u915) (r u1201)) z) (j 27 z (j 32 (r u917) (r u1202)))) z) (j 11 z (j 21 (j 27 (j 32 (r u923) (r u1203)) z) (j 27 z (j 32 (r u924) (r u1204)))))) (j 7 (j 11 (j 21 (j 27 (j 32 (r u916) (r u1205)) z) (j 27 z (j 32 (r u920) (r u1206)))) z) (j 11 z (j 21 (j 27 (j 32 (r u925) (r u1207)) z) (j 27 z (j 32 (r u926) (r u1208))))))) (j 2 (j 11 (j 21 z (j 7 (j 27 (j 32 (r u918) (r u1209)) (j 32 (r u919) (r u1210))) z)) (j 21 (j 27 (j 7 (j 32 (r u761) (r u783)) (j 32 (r u762) (r u784))) z) (j 7 (j 27 (j 32 (r u763) (r u1211)) (j 32 (r u764) (r u1212))) (j 27 (j 32 (r u765) (r u1213)) (j 32 (r u766) (r u1214)))))) (j 32 (j 11 (j 21 z (j 7 (j 27 (r u921) (r u922)) z)) (j 21 (j 27 (j 7 (r u927) (r u928)) z) (j 7 (j 27 (r u929) (r u930)) (j 27 (r u931) (r u932))))) o))) (by decide +kernel)
private theorem u1216 : ¬P 1107296299 2215642436 :=
  win 68157440 (j 25 z o) (by decide +kernel)
private theorem u1217 : ¬P 1174405163 2284848452 :=
  win 2283798528 (j 26 z (j 30 z o)) (by decide +kernel)
private theorem u1218 : ¬P 1107297323 2215676228 :=
  win 68157440 (j 25 z o) (by decide +kernel)
private theorem u1219 : ¬P 1108344875 2216723780 :=
  win 2149613568 (j 20 z (j 30 z o)) (by decide +kernel)
private theorem u1220 : ¬P 1175453739 2283832644 :=
  win 2283831296 (j 20 z (j 26 z (j 30 z o))) (by decide +kernel)
private theorem u1221 : ¬P 1108345899 2216724804 :=
  win 67108864 (j 25 z o) (by decide +kernel)
private theorem u1222 : ¬P 1175454763 2283833668 :=
  win 2283798528 (j 20 z (j 26 z (j 30 z o))) (by decide +kernel)
private theorem u1223 : ¬P 1107296303 2215642560 :=
  win 68157440 (j 25 z o) (by decide +kernel)
private theorem u1224 : ¬P 1174405167 2284848576 :=
  win 2283798528 (j 26 z (j 30 z o)) (by decide +kernel)
private theorem u1225 : ¬P 1108344879 2216723904 :=
  win 2149613568 (j 20 z (j 30 z o)) (by decide +kernel)
private theorem u1226 : ¬P 1175453743 2283832768 :=
  win 2283831296 (j 20 z (j 26 z (j 30 z o))) (by decide +kernel)
private theorem u1227 : ¬P 1107296367 2215644544 :=
  win 68157440 (j 25 z o) (by decide +kernel)
private theorem u1228 : ¬P 1174405231 2284850560 :=
  win 2283798528 (j 26 z (j 30 z o)) (by decide +kernel)
private theorem u1229 : ¬P 1107297391 2215676288 :=
  win 68157440 (j 25 z o) (by decide +kernel)
private theorem u1230 : ¬P 1108345967 2216724864 :=
  win 67108864 (j 25 z o) (by decide +kernel)
private theorem u1231 : ¬P 1175454831 2283833728 :=
  win 2283798528 (j 20 z (j 26 z (j 30 z o))) (by decide +kernel)
private theorem u1232 : ¬P 7617905775 8726284672 :=
  win 8589934592 (j 32 (j 7 (j 8 z (j 15 (j 11 (j 21 (j 27 (r u1216) z) (j 27 z (r u1217))) z) (j 21 (j 11 z (j 27 (r u1218) z)) (j 11 (j 27 (r u1219) (r u1220)) (j 27 (r u1221) (r u1222)))))) (j 11 (j 21 (j 15 (j 27 (j 8 (r u1191) (r u1223)) z) z) (j 8 (j 15 (j 27 z (r u1192)) (j 27 (r u1193) (r u1194))) (j 15 (j 27 z (r u1224)) (j 27 (r u1225) (r u1226))))) (j 15 (j 8 (j 21 (j 27 (r u1195) z) (j 27 z (r u1196))) (j 21 (j 27 (r u1227) z) (j 27 z (r u1228)))) (j 21 (j 27 (j 8 (r u1197) (r u1229)) z) (j 8 (j 27 (r u1198) (r u1199)) (j 27 (r u1230) (r u1231))))))) o) (by decide +kernel)
private theorem u1233 : ¬P 3254779947 4363126084 :=
  win 4363124736 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u1234 : ¬P 3321888811 4432332100 :=
  win 4296015872 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u1235 : ¬P 3254779943 4363125960 :=
  win 4363124736 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u1236 : ¬P 3321888807 4432331976 :=
  win 4296015872 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u1237 : ¬P 3254780007 4363127944 :=
  win 4363124736 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u1238 : ¬P 3321888871 4432333960 :=
  win 4296015872 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u1239 : ¬P 3254779951 4363126208 :=
  win 4363124736 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u1240 : ¬P 3321888815 4432332224 :=
  win 128 (j 2 z o) (by decide +kernel)
private theorem u1241 : ¬P 3254780015 4363128192 :=
  win 4363124736 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u1242 : ¬P 3321888879 4432334208 :=
  win 4296015872 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u1243 : ¬P 7617938543 8726317440 :=
  win 8590000128 (j 15 (j 7 (j 8 z (j 11 (j 21 (j 27 (j 32 (r u1216) (r u1233)) z) (j 27 z (j 32 (r u1217) (r u1234)))) z)) (j 8 (j 11 (j 21 (j 27 (j 32 (r u1191) (r u1235)) z) (j 27 z (j 32 (r u1192) (r u1236)))) (j 21 (j 27 (j 32 (r u1195) (r u1237)) z) (j 27 z (j 32 (r u1196) (r u1238))))) (j 11 (j 21 (j 27 (j 32 (r u1223) (r u1239)) z) (j 27 z (j 32 (r u1224) (r u1240)))) (j 21 (j 27 (j 32 (r u1227) (r u1241)) z) (j 27 z (j 32 (r u1228) (r u1242))))))) (j 32 (j 7 (j 8 z (j 21 (j 11 z (j 27 (r u1218) z)) (j 11 (j 27 (r u1219) (r u1220)) (j 27 (r u1221) (r u1222))))) (j 11 (j 21 z (j 8 (j 27 (r u1193) (r u1194)) (j 27 (r u1225) (r u1226)))) (j 21 (j 27 (j 8 (r u1197) (r u1229)) z) (j 8 (j 27 (r u1198) (r u1199)) (j 27 (r u1230) (r u1231)))))) o)) (by decide +kernel)
private theorem u1244 : ¬P 16476308591 144771456 :=
  win 8388608 (j 28 (j 27 z (j 7 (j 8 z (j 21 (j 11 (j 16 z (r u1174)) (j 16 (r u1175) (r u1176))) (j 11 (j 16 (r u1177) (r u1178)) (j 16 (r u1179) (r u1180))))) (j 11 (j 21 (j 16 z (j 8 (r u1181) (r u1182))) (j 8 (j 16 (r u1183) (r u1184)) (j 16 (r u1185) (r u1186)))) (j 21 (j 8 (j 16 (r u1187) (r u1188)) (j 16 (r u1189) (r u1190))) (j 8 (j 16 (r u1200) (r u1215)) (j 16 (r u1232) (r u1243))))))) o) (by decide +kernel)
private theorem u1245 : ¬P 16610492459 14714180 :=
  win 1088 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u1246 : ¬P 16618881067 6587716 :=
  win 1088 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u1247 : ¬P 16610493483 14715204 :=
  win 64 (j 5 z (j 1 z o)) (by decide +kernel)
private theorem u1248 : ¬P 16618882091 6588740 :=
  win 64 (j 5 z (j 1 z o)) (by decide +kernel)
private theorem u1249 : ¬P 16612622379 12649796 :=
  win 64 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u1250 : ¬P 16621010987 4523332 :=
  win 64 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u1251 : ¬P 16612623403 12650820 :=
  win 64 (j 5 z (j 1 z o)) (by decide +kernel)
private theorem u1252 : ¬P 16621012011 4524356 :=
  win 64 (j 5 z (j 1 z o)) (by decide +kernel)
private theorem u1253 : ¬P 16610492455 14714056 :=
  win 1088 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u1254 : ¬P 16618881063 6587592 :=
  win 1088 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u1255 : ¬P 16610492463 14714304 :=
  win 128 (j 2 z o) (by decide +kernel)
private theorem u1256 : ¬P 16618881071 6587840 :=
  win 128 (j 2 z o) (by decide +kernel)
private theorem u1257 : ¬P 16612622375 12649672 :=
  win 64 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u1258 : ¬P 16621010983 4523208 :=
  win 64 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u1259 : ¬P 16612622383 12649920 :=
  win 128 (j 2 z o) (by decide +kernel)
private theorem u1260 : ¬P 16621010991 4523456 :=
  win 128 (j 2 z o) (by decide +kernel)
private theorem u1261 : ¬P 11844714535 4631561416 :=
  win 68157440 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u1262 : ¬P 11845763111 4632642760 :=
  win 1088 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u1263 : ¬P 11844714599 4631563400 :=
  win 68157440 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u1264 : ¬P 11844715623 4631595144 :=
  win 68157440 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u1265 : ¬P 11845764199 4632643720 :=
  win 67108864 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u1266 : ¬P 16610493543 14715016 :=
  win 4194304 (j 27 (j 23 (j 7 (j 3 (j 15 (j 11 (j 21 (r u937) z) z) (j 11 (j 21 z (r u971)) (j 21 (r u972) (r u973)))) z) (j 11 (j 3 z (j 15 (j 21 (r u1261) z) (j 21 z (r u1262)))) (j 15 (j 21 (j 3 (r u938) (r u1263)) z) (j 3 (j 21 (r u974) (r u975)) (j 21 (r u1264) (r u1265)))))) z) o) (by decide +kernel)
private theorem u1267 : ¬P 16542335009 80741442 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u1268 : ¬P 16550723617 72614978 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u1269 : ¬P 16609443873 15729730 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u1270 : ¬P 16617832481 7603266 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u1271 : ¬P 16542335073 80743554 :=
  win 2178 (j 0 z (j 6 z o)) (by decide +kernel)
private theorem u1272 : ¬P 16609443937 15731842 :=
  win 2178 (j 0 z (j 6 z o)) (by decide +kernel)
private theorem u1273 : ¬P 16550723681 72617090 :=
  win 2178 (j 0 z (j 6 z o)) (by decide +kernel)
private theorem u1274 : ¬P 16617832545 7605378 :=
  win 2178 (j 0 z (j 6 z o)) (by decide +kernel)
private theorem u1275 : ¬P 16542336033 80775234 :=
  win 34818 (j 0 z (j 10 z o)) (by decide +kernel)
private theorem u1276 : ¬P 16550724641 72648770 :=
  win 34818 (j 0 z (j 10 z o)) (by decide +kernel)
private theorem u1277 : ¬P 16542336097 80775298 :=
  win 34946 (j 0 z (j 6 z (j 10 z o))) (by decide +kernel)
private theorem u1278 : ¬P 16550724705 72648834 :=
  win 34946 (j 0 z (j 6 z (j 10 z o))) (by decide +kernel)
private theorem u1279 : ¬P 16618882151 6588552 :=
  win 8 (j 2 (j 11 (j 7 (j 21 (j 15 (j 22 (j 18 (r u940) z) (j 18 (r u1267) (r u1268))) z) (j 22 (j 18 (j 15 (r u942) (r u892)) z) (j 15 (j 18 (r u1269) (r u1270)) (j 18 (r u956) (r u957))))) z) (j 15 (j 7 z (j 22 (j 18 (j 21 (r u944) (r u946)) z) (j 18 (j 21 (r u1271) (r u1272)) (j 21 (r u1273) (r u1274))))) (j 21 (j 22 (j 18 (j 7 (r u1072) (r u1073)) z) (j 7 (j 18 (r u1275) (r u1276)) (j 18 (r u1277) (r u1278)))) (j 22 (j 18 (j 7 (r u896) (r u898)) z) (j 7 (j 18 (r u964) (r u965)) (j 18 (r u966) (r u967))))))) o) (by decide +kernel)
private theorem u1280 : ¬P 11844714539 4631561540 :=
  win 68157440 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u1281 : ¬P 11845763115 4632642884 :=
  win 1088 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u1282 : ¬P 11844715563 4631595332 :=
  win 68157440 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u1283 : ¬P 11845764139 4632643908 :=
  win 67108864 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u1284 : ¬P 11844714543 4631561664 :=
  win 128 (j 2 z o) (by decide +kernel)
private theorem u1285 : ¬P 11845763119 4632643008 :=
  win 128 (j 2 z o) (by decide +kernel)
private theorem u1286 : ¬P 11844714607 4631563648 :=
  win 68157440 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u1287 : ¬P 11844715631 4631595392 :=
  win 68157440 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u1288 : ¬P 11845764207 4632643968 :=
  win 67108864 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u1289 : ¬P 16610493551 14715264 :=
  win 4194304 (j 27 (j 23 (j 7 (j 8 z (j 15 (j 11 (j 21 (r u1280) z) z) (j 11 (j 21 z (r u1281)) (j 21 (r u1282) (r u1283))))) (j 11 (j 8 (j 15 (j 21 (r u1261) z) (j 21 z (r u1262))) (j 15 (j 21 (r u1284) z) (j 21 z (r u1285)))) (j 15 (j 21 (j 8 (r u1263) (r u1286)) z) (j 8 (j 21 (r u1264) (r u1265)) (j 21 (r u1287) (r u1288)))))) z) o) (by decide +kernel)
private theorem u1290 : ¬P 16139681831 470811848 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem u1291 : ¬P 16206790695 405800136 :=
  win 1088 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u1292 : ¬P 16139681895 470813832 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem u1293 : ¬P 3221225475 4395630692 :=
  win 4362076228 (j 1 z (j 31 z o)) (by decide +kernel)
private theorem u1294 : ¬P 3288334339 4464836708 :=
  win 169869380 (j 1 z (j 26 z (j 30 z o))) (by decide +kernel)
private theorem u1295 : ¬P 3254779907 4363124836 :=
  win 4363124804 (j 1 z (j 25 z (j 31 z o))) (by decide +kernel)
private theorem u1296 : ¬P 3321888771 4432330852 :=
  win 68 (j 1 z o) (by decide +kernel)
private theorem u1297 : ¬P 3221225507 4395631684 :=
  win 4362077252 (j 1 z (j 5 z (j 31 z o))) (by decide +kernel)
private theorem u1298 : ¬P 3288334371 4464837700 :=
  win 169870404 (j 1 z (j 5 z (j 26 z (j 30 z o)))) (by decide +kernel)
private theorem u1299 : ¬P 3221225539 4395632804 :=
  win 4362078368 (j 0 z (j 6 z (j 31 z o))) (by decide +kernel)
private theorem u1300 : ¬P 3288334403 4464838820 :=
  win 169871520 (j 0 z (j 6 z (j 26 z (j 30 z o)))) (by decide +kernel)
private theorem u1301 : ¬P 3254779971 4363126948 :=
  win 4363126944 (j 0 z (j 6 z (j 25 z (j 31 z o)))) (by decide +kernel)
private theorem u1302 : ¬P 3321888835 4432332964 :=
  win 2208 (j 0 z (j 6 z o)) (by decide +kernel)
private theorem u1303 : ¬P 3221225571 4395633796 :=
  win 4362076160 (j 31 z o) (by decide +kernel)
private theorem u1304 : ¬P 3288334435 4464839812 :=
  win 169869312 (j 26 z (j 30 z o)) (by decide +kernel)
private theorem u1305 : ¬P 3221225479 4395630824 :=
  win 4362076328 (j 0 z (j 2 z (j 31 z o))) (by decide +kernel)
private theorem u1306 : ¬P 3288334343 4464836840 :=
  win 169869480 (j 0 z (j 2 z (j 26 z (j 30 z o)))) (by decide +kernel)
private theorem u1307 : ¬P 3254779911 4363124968 :=
  win 4363124904 (j 0 z (j 2 z (j 25 z (j 31 z o)))) (by decide +kernel)
private theorem u1308 : ¬P 3321888775 4432330984 :=
  win 168 (j 0 z (j 2 z o)) (by decide +kernel)
private theorem u1309 : ¬P 3221225543 4395632808 :=
  win 4362078376 (j 0 z (j 2 z (j 6 z (j 31 z o)))) (by decide +kernel)
private theorem u1310 : ¬P 3288334407 4464838824 :=
  win 169871528 (j 0 z (j 2 z (j 6 z (j 26 z (j 30 z o))))) (by decide +kernel)
private theorem u1311 : ¬P 3254779975 4363126952 :=
  win 4363126952 (j 0 z (j 2 z (j 6 z (j 25 z (j 31 z o))))) (by decide +kernel)
private theorem u1312 : ¬P 3321888839 4432332968 :=
  win 2216 (j 0 z (j 2 z (j 6 z o))) (by decide +kernel)
private theorem u1313 : ¬P 3221225511 4395631816 :=
  win 4362076160 (j 31 z o) (by decide +kernel)
private theorem u1314 : ¬P 3288334375 4464837832 :=
  win 169869312 (j 26 z (j 30 z o)) (by decide +kernel)
private theorem u1315 : ¬P 3221225575 4395633800 :=
  win 4362076160 (j 31 z o) (by decide +kernel)
private theorem u1316 : ¬P 3288334439 4464839816 :=
  win 169869312 (j 26 z (j 30 z o)) (by decide +kernel)
private theorem u1317 : ¬P 16206790759 405802120 :=
  win 268435456 (j 33 (j 7 (j 3 (j 11 (j 10 (j 20 (j 21 (j 27 (r u1293) z) (j 27 z (r u1294))) (j 21 (j 27 (r u1295) z) (j 27 z (r u1296)))) (j 20 (j 21 (j 27 (r u1297) z) (j 27 z (r u1298))) (j 21 (j 27 (r u1205) z) (j 27 z (r u1206))))) z) z) (j 3 (j 11 z (j 10 (j 20 (j 21 (j 27 (r u1299) z) (j 27 z (r u1300))) (j 21 (j 27 (r u1301) z) (j 27 z (r u1302)))) (j 20 (j 21 (j 27 (r u1303) z) (j 27 z (r u1304))) (j 21 (j 27 (r u1207) z) (j 27 z (r u1208)))))) (j 10 (j 11 (j 20 (j 21 (j 27 (r u1305) z) (j 27 z (r u1306))) (j 21 (j 27 (r u1307) z) (j 27 z (r u1308)))) (j 20 (j 21 (j 27 (r u1309) z) (j 27 z (r u1310))) (j 21 (j 27 (r u1311) z) (j 27 z (r u1312))))) (j 11 (j 20 (j 21 (j 27 (r u1313) z) (j 27 z (r u1314))) (j 21 (j 27 (r u1235) z) (j 27 z (r u1236)))) (j 20 (j 21 (j 27 (r u1315) z) (j 27 z (r u1316))) (j 21 (j 27 (r u1237) z) (j 27 z (r u1238)))))))) o) (by decide +kernel)
private theorem u1318 : ¬P 16618882159 6588800 :=
  win 4489472 (j 27 (j 21 (j 23 (j 7 (j 3 (j 11 (j 10 (j 20 (r u1117) (r u1118)) (j 20 (r u1119) (r u937))) z) z) (j 3 (j 11 z (j 10 (j 20 (r u1120) (r u1121)) (j 20 (r u1122) (r u938)))) (j 10 (j 11 (j 20 (r u1143) (r u1144)) (j 20 (r u1145) (r u1146))) (j 11 (j 20 (r u1163) (r u1261)) (j 20 (r u1164) (r u1263)))))) z) z) (j 3 (j 7 (j 11 (j 10 (j 20 (j 21 (j 23 (r u1123) (r u1124)) (j 23 (r u1125) (r u1126))) (j 21 (j 23 (r u1127) (r u1128)) (j 23 (r u1129) (r u1130)))) (j 20 (j 21 (j 23 (r u997) (r u998)) (j 23 (r u1131) (r u1132))) (j 21 (j 23 (r u947) (r u948)) (j 23 (r u949) (r u950))))) z) (j 11 z (j 10 (j 20 (j 21 (j 23 (r u1133) (r u1134)) (j 23 (r u1135) (r u1136))) (j 21 (j 23 (r u1137) (r u1138)) (j 23 (r u1139) (r u1140)))) (j 20 (j 21 (j 23 (r u1017) (r u1018)) (j 23 (r u1141) (r u1142))) (j 21 (j 23 (r u951) (r u952)) (j 23 (r u953) (r u954))))))) (j 10 (j 7 z (j 11 (j 20 (j 21 (j 23 (r u1147) (r u1148)) (j 23 (r u1149) (r u1150))) (j 21 (j 23 (r u1151) (r u1152)) (j 23 (r u1153) (r u1154)))) (j 20 (j 21 (j 23 (r u1155) (r u1156)) (j 23 (r u1157) (r u1158))) (j 21 (j 23 (r u1159) (r u1160)) (j 23 (r u1161) (r u1162)))))) (j 20 (j 7 z (j 11 (j 21 (j 23 (r u1165) (r u1166)) (j 23 (r u1167) (r u1168))) (j 21 (j 23 (r u1169) (r u1170)) (j 23 (r u1171) (r u1172))))) (j 23 (j 7 z (j 11 (j 21 (r u1290) (r u1291)) (j 21 (r u1292) (r u1317)))) o))))) (by decide +kernel)
private theorem u1319 : ¬P 16342056993 274760770 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u1320 : ¬P 16207872033 404816962 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u1321 : ¬P 16344186913 272696386 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u1322 : ¬P 16207873057 404817986 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u1323 : ¬P 16207873121 404818050 :=
  win 2178 (j 10 z (j 0 z (j 6 z o))) (by decide +kernel)
private theorem u1324 : ¬P 16612623463 12650632 :=
  win 8 (j 2 (j 11 (j 7 (j 16 (j 22 (j 23 (r u1114) (r u892)) (j 23 (r u1319) (r u956))) (j 22 (j 23 (r u1320) (r u893)) (j 23 (r u1321) (r u960)))) z) (j 16 (j 7 (j 22 (j 23 (r u828) (r u896)) (j 23 (r u829) (r u964))) (j 22 (j 23 (r u830) (r u898)) (j 23 (r u831) (r u966)))) (j 22 (j 7 (j 23 (r u1322) (r u897)) (j 23 (r u1323) (r u899))) (j 7 (j 23 (r u695) (r u696)) (j 23 (r u706) (r u707)))))) o) (by decide +kernel)
private theorem u1325 : ¬P 16621012071 4524168 :=
  win 8 (j 2 (j 22 (j 18 (j 11 (j 7 (j 16 (r u892) (r u893)) z) (j 7 (j 16 (r u896) (r u897)) (j 16 (r u898) (r u899)))) z) (j 11 (j 7 (j 16 (j 18 (r u956) (r u957)) (j 18 (r u960) (r u961))) z) (j 16 (j 7 (j 18 (r u964) (r u965)) (j 18 (r u966) (r u967))) (j 7 (j 18 (r u696) (r u1068)) (j 18 (r u707) (r u1069)))))) o) (by decide +kernel)
private theorem u1326 : ¬P 11844747307 4631627076 :=
  win 67108864 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u1327 : ¬P 11845795883 4632675652 :=
  win 2097152 (j 20 z o) (by decide +kernel)
private theorem u1328 : ¬P 11844748331 4631628100 :=
  win 2048 (j 10 z o) (by decide +kernel)
private theorem u1329 : ¬P 11845796907 4632676676 :=
  win 2099200 (j 10 z (j 20 z o)) (by decide +kernel)
private theorem u1330 : ¬P 11844747303 4631626952 :=
  win 67108864 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u1331 : ¬P 11845795879 4632675528 :=
  win 2097152 (j 20 z o) (by decide +kernel)
private theorem u1332 : ¬P 11844747311 4631627200 :=
  win 128 (j 2 z o) (by decide +kernel)
private theorem u1333 : ¬P 11845795887 4632675776 :=
  win 2097152 (j 20 z o) (by decide +kernel)
private theorem u1334 : ¬P 11844748391 4631627912 :=
  win 67108864 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u1335 : ¬P 11845796967 4632676488 :=
  win 67108864 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u1336 : ¬P 11844748399 4631628160 :=
  win 67108864 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u1337 : ¬P 11845796975 4632676736 :=
  win 67108864 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u1338 : ¬P 16139714603 470877508 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem u1339 : ¬P 16408150059 210830660 :=
  win 142606336 (j 32 z (j 28 z o)) (by decide +kernel)
private theorem u1340 : ¬P 16139682859 470845764 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem u1341 : ¬P 16408118315 210798916 :=
  win 142606336 (j 32 z (j 28 z o)) (by decide +kernel)
private theorem u1342 : ¬P 16139715627 470878532 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem u1343 : ¬P 16408151083 210831684 :=
  win 2048 (j 10 z o) (by decide +kernel)
private theorem u1344 : ¬P 16139714599 470877384 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem u1345 : ¬P 16408150055 210830536 :=
  win 142606336 (j 32 z (j 28 z o)) (by decide +kernel)
private theorem u1346 : ¬P 16139714607 470877632 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem u1347 : ¬P 16408150063 210830784 :=
  win 128 (j 2 z o) (by decide +kernel)
private theorem u1348 : ¬P 16139682919 470845576 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem u1349 : ¬P 16408118375 210798728 :=
  win 142606336 (j 32 z (j 28 z o)) (by decide +kernel)
private theorem u1350 : ¬P 16139715687 470878344 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem u1351 : ¬P 16408151143 210831496 :=
  win 142606336 (j 32 z (j 28 z o)) (by decide +kernel)
private theorem u1352 : ¬P 16139682927 470845824 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem u1353 : ¬P 16408118383 210798976 :=
  win 142606336 (j 32 z (j 28 z o)) (by decide +kernel)
private theorem u1354 : ¬P 16139715695 470878592 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem u1355 : ¬P 16408151151 210831744 :=
  win 142606336 (j 32 z (j 28 z o)) (by decide +kernel)
private theorem u1356 : ¬P 16612623471 12650880 :=
  win 4194304 (j 27 (j 23 (j 7 (j 8 z (j 11 (j 16 (j 21 z (r u1281)) (j 21 (r u1326) (r u1327))) (j 16 (j 21 (r u1282) (r u1283)) (j 21 (r u1328) (r u1329))))) (j 11 (j 8 (j 16 (j 21 z (r u1262)) (j 21 (r u1330) (r u1331))) (j 16 (j 21 z (r u1285)) (j 21 (r u1332) (r u1333)))) (j 8 (j 16 (j 21 (r u1264) (r u1265)) (j 21 (r u1334) (r u1335))) (j 16 (j 21 (r u1287) (r u1288)) (j 21 (r u1336) (r u1337)))))) z) (j 21 (j 7 (j 8 z (j 11 (j 16 z (j 23 (r u1338) (r u1339))) (j 16 (j 23 (r u1340) (r u1341)) (j 23 (r u1342) (r u1343))))) (j 11 (j 16 z (j 8 (j 23 (r u1344) (r u1345)) (j 23 (r u1346) (r u1347)))) (j 8 (j 16 (j 23 (r u1348) (r u1349)) (j 23 (r u1350) (r u1351))) (j 16 (j 23 (r u1352) (r u1353)) (j 23 (r u1354) (r u1355)))))) o)) (by decide +kernel)
private theorem u1357 : P 16621012079 4524416 :=
  lose (j 22 (j 18 (j 7 (j 8 z (j 11 (j 16 (r u1106) (r u1107)) (j 16 (r u1108) (r u1109)))) (j 11 (j 8 (j 16 (r u1110) (r u1111)) (j 16 (r u1112) (r u1113))) (j 8 (j 16 (r u1115) (r u1116)) (j 16 (r u1173) (r u1244))))) z) (j 7 (j 8 z (j 16 (j 11 (j 18 (r u1245) (r u1246)) (j 18 (r u1247) (r u1248))) (j 11 (j 18 (r u1249) (r u1250)) (j 18 (r u1251) (r u1252))))) (j 11 (j 16 (j 8 (j 18 (r u1253) (r u1254)) (j 18 (r u1255) (r u1256))) (j 8 (j 18 (r u1257) (r u1258)) (j 18 (r u1259) (r u1260)))) (j 16 (j 8 (j 18 (r u1266) (r u1279)) (j 18 (r u1289) (r u1318))) (j 8 (j 18 (r u1324) (r u1325)) (j 18 (r u1356) o)))))) (by decide +kernel)
private theorem u1358 : ¬P 11811160075 4664066404 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem u1359 : ¬P 11844714507 4631560548 :=
  win 64 (j 1 z o) (by decide +kernel)
private theorem u1360 : ¬P 16106127371 503316836 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem u1361 : ¬P 16374562827 243269988 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem u1362 : ¬P 16173236235 438305124 :=
  win 64 (j 1 z o) (by decide +kernel)
private theorem u1363 : ¬P 16441671691 178258276 :=
  win 64 (j 1 z o) (by decide +kernel)
private theorem u1364 : ¬P 16139681803 470810980 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem u1365 : ¬P 16408117259 210764132 :=
  win 64 (j 1 z o) (by decide +kernel)
private theorem u1366 : ¬P 16206790667 405799268 :=
  win 64 (j 1 z o) (by decide +kernel)
private theorem u1367 : ¬P 16475226123 145752420 :=
  win 64 (j 1 z o) (by decide +kernel)
private theorem u1368 : ¬P 11811160079 4664066528 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem u1369 : ¬P 11844714511 4631560672 :=
  win 128 (j 2 z o) (by decide +kernel)
private theorem u1370 : ¬P 11811160335 4664074464 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem u1371 : ¬P 11844714767 4631568608 :=
  win 64 (j 1 z o) (by decide +kernel)
private theorem u1372 : ¬P 11811160143 4664068512 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem u1373 : ¬P 11844714575 4631562656 :=
  win 68157440 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u1374 : ¬P 11811160399 4664076448 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem u1375 : ¬P 11844714831 4631570592 :=
  win 68157440 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u1376 : ¬P 16106127375 503316960 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem u1377 : ¬P 16374562831 243270112 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem u1378 : ¬P 16173236239 438305248 :=
  win 128 (j 2 z o) (by decide +kernel)
private theorem u1379 : ¬P 16441671695 178258400 :=
  win 128 (j 2 z o) (by decide +kernel)
private theorem u1380 : ¬P 16139681807 470811104 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem u1381 : ¬P 16408117263 210764256 :=
  win 128 (j 2 z o) (by decide +kernel)
private theorem u1382 : ¬P 16206790671 405799392 :=
  win 128 (j 2 z o) (by decide +kernel)
private theorem u1383 : ¬P 16475226127 145752544 :=
  win 128 (j 2 z o) (by decide +kernel)
private theorem u1384 : ¬P 16106127631 503324896 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem u1385 : ¬P 16374563087 243278048 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem u1386 : ¬P 16173236495 438313184 :=
  win 64 (j 1 z o) (by decide +kernel)
private theorem u1387 : ¬P 16441671951 178266336 :=
  win 64 (j 1 z o) (by decide +kernel)
private theorem u1388 : ¬P 16139682063 470819040 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem u1389 : ¬P 16408117519 210772192 :=
  win 64 (j 1 z o) (by decide +kernel)
private theorem u1390 : ¬P 16206790927 405807328 :=
  win 64 (j 1 z o) (by decide +kernel)
private theorem u1391 : ¬P 16475226383 145760480 :=
  win 64 (j 1 z o) (by decide +kernel)
private theorem u1392 : ¬P 16106127439 503318944 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem u1393 : ¬P 16374562895 243272096 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem u1394 : ¬P 16173236303 438307232 :=
  win 169869312 (j 32 z (j 26 z (j 30 z o))) (by decide +kernel)
private theorem u1395 : ¬P 16441671759 178260384 :=
  win 2208 (j 2 z (j 0 z (j 6 z o))) (by decide +kernel)
private theorem u1396 : ¬P 16139681871 470813088 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem u1397 : ¬P 16408117327 210766240 :=
  win 142606336 (j 32 z (j 28 z o)) (by decide +kernel)
private theorem u1398 : ¬P 16206790735 405801376 :=
  win 2208 (j 2 z (j 0 z (j 6 z o))) (by decide +kernel)
private theorem u1399 : ¬P 16475226191 145754528 :=
  win 2208 (j 2 z (j 0 z (j 6 z o))) (by decide +kernel)
private theorem u1400 : ¬P 16106127695 503326880 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem u1401 : ¬P 16374563151 243280032 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem u1402 : ¬P 16173236559 438315168 :=
  win 169869312 (j 32 z (j 26 z (j 30 z o))) (by decide +kernel)
private theorem u1403 : ¬P 16441672015 178268320 :=
  win 178257920 (j 32 z (j 26 z (j 28 z (j 30 z o)))) (by decide +kernel)
private theorem u1404 : ¬P 16139682127 470821024 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem u1405 : ¬P 16408117583 210774176 :=
  win 142606336 (j 32 z (j 28 z o)) (by decide +kernel)
private theorem u1406 : ¬P 16206790991 405809312 :=
  win 10400 (j 2 z (j 0 z (j 6 z (j 8 z o)))) (by decide +kernel)
private theorem u1407 : ¬P 16475226447 145762464 :=
  win 10400 (j 2 z (j 0 z (j 6 z (j 8 z o)))) (by decide +kernel)
private theorem u1408 : ¬P 11811160107 4664067396 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem u1409 : ¬P 16106127403 503317828 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem u1410 : ¬P 16374562859 243270980 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem u1411 : ¬P 16173236267 438306116 :=
  win 1088 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u1412 : ¬P 16441671723 178259268 :=
  win 1088 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u1413 : ¬P 11811160111 4664067520 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem u1414 : ¬P 11811160367 4664075456 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem u1415 : ¬P 11811160175 4664069504 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem u1416 : ¬P 11811160431 4664077440 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem u1417 : ¬P 16106127407 503317952 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem u1418 : ¬P 16374562863 243271104 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem u1419 : ¬P 16173236271 438306240 :=
  win 128 (j 2 z o) (by decide +kernel)
private theorem u1420 : ¬P 16441671727 178259392 :=
  win 128 (j 2 z o) (by decide +kernel)
private theorem u1421 : ¬P 16106127663 503325888 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem u1422 : ¬P 16374563119 243279040 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem u1423 : ¬P 16173236527 438314176 :=
  win 8320 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u1424 : ¬P 16441671983 178267328 :=
  win 8320 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u1425 : ¬P 16106127471 503319936 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem u1426 : ¬P 16374562927 243273088 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem u1427 : ¬P 16173236335 438308224 :=
  win 169869312 (j 32 z (j 26 z (j 30 z o))) (by decide +kernel)
private theorem u1428 : ¬P 16441671791 178261376 :=
  win 178257920 (j 32 z (j 26 z (j 28 z (j 30 z o)))) (by decide +kernel)
private theorem u1429 : ¬P 16106127727 503327872 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem u1430 : ¬P 16374563183 243281024 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem u1431 : ¬P 16173236591 438316160 :=
  win 169869312 (j 32 z (j 26 z (j 30 z o))) (by decide +kernel)
private theorem u1432 : ¬P 16441672047 178269312 :=
  win 178257920 (j 32 z (j 26 z (j 28 z (j 30 z o)))) (by decide +kernel)
private theorem u1433 : ¬P 16476276079 144746624 :=
  win 32768 (j 10 (j 7 (j 11 (j 13 (j 27 (j 21 (j 23 (j 20 (r u1358) (r u1359)) z) z) (j 20 (j 21 (j 23 (r u1360) (r u1361)) (j 23 (r u1362) (r u1363))) (j 21 (j 23 (r u1364) (r u1365)) (j 23 (r u1366) (r u1367))))) z) z) (j 27 (j 21 (j 23 (j 11 (j 13 (j 20 (r u1368) (r u1369)) (j 20 (r u1370) (r u1371))) (j 13 (j 20 (r u1372) (r u1373)) (j 20 (r u1374) (r u1375)))) z) z) (j 11 (j 13 (j 20 (j 21 (j 23 (r u1376) (r u1377)) (j 23 (r u1378) (r u1379))) (j 21 (j 23 (r u1380) (r u1381)) (j 23 (r u1382) (r u1383)))) (j 20 (j 21 (j 23 (r u1384) (r u1385)) (j 23 (r u1386) (r u1387))) (j 21 (j 23 (r u1388) (r u1389)) (j 23 (r u1390) (r u1391))))) (j 13 (j 20 (j 21 (j 23 (r u1392) (r u1393)) (j 23 (r u1394) (r u1395))) (j 21 (j 23 (r u1396) (r u1397)) (j 23 (r u1398) (r u1399)))) (j 20 (j 21 (j 23 (r u1400) (r u1401)) (j 23 (r u1402) (r u1403))) (j 21 (j 23 (r u1404) (r u1405)) (j 23 (r u1406) (r u1407)))))))) (j 20 (j 7 (j 11 (j 13 (j 27 (j 21 (j 23 (r u1408) z) z) (j 21 (j 23 (r u1409) (r u1410)) (j 23 (r u1411) (r u1412)))) z) z) (j 27 (j 21 (j 23 (j 11 (j 13 (r u1413) (r u1414)) (j 13 (r u1415) (r u1416))) z) z) (j 11 (j 13 (j 21 (j 23 (r u1417) (r u1418)) (j 23 (r u1419) (r u1420))) (j 21 (j 23 (r u1421) (r u1422)) (j 23 (r u1423) (r u1424)))) (j 13 (j 21 (j 23 (r u1425) (r u1426)) (j 23 (r u1427) (r u1428))) (j 21 (j 23 (r u1429) (r u1430)) (j 23 (r u1431) (r u1432))))))) o)) (by decide +kernel)
private theorem u1434 : ¬P 7549780271 8792384704 :=
  win 8320 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u1435 : ¬P 7617904943 8726291648 :=
  win 8320 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u1436 : ¬P 7617937711 8726324416 :=
  win 8320 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u1437 : ¬P 7549748591 8792352896 :=
  win 68157440 (j 31 z (j 25 z o)) (by decide +kernel)
private theorem u1438 : ¬P 7549781359 8792385664 :=
  win 67108864 (j 31 z (j 25 z o)) (by decide +kernel)
private theorem u1439 : ¬P 1107296559 2215650496 :=
  win 68157440 (j 25 z o) (by decide +kernel)
private theorem u1440 : ¬P 1174405423 2284856512 :=
  win 2283798528 (j 26 z (j 30 z o)) (by decide +kernel)
private theorem u1441 : ¬P 1108345135 2216731840 :=
  win 2149613568 (j 20 z (j 30 z o)) (by decide +kernel)
private theorem u1442 : ¬P 1175453999 2283840704 :=
  win 2283831296 (j 20 z (j 26 z (j 30 z o))) (by decide +kernel)
private theorem u1443 : ¬P 1107296623 2215652480 :=
  win 68157440 (j 25 z o) (by decide +kernel)
private theorem u1444 : ¬P 1174405487 2284858496 :=
  win 2283798528 (j 26 z (j 30 z o)) (by decide +kernel)
private theorem u1445 : ¬P 1107297647 2215684224 :=
  win 68157440 (j 25 z o) (by decide +kernel)
private theorem u1446 : ¬P 1108346223 2216732800 :=
  win 67108864 (j 25 z o) (by decide +kernel)
private theorem u1447 : ¬P 1175455087 2283841664 :=
  win 2283798528 (j 20 z (j 26 z (j 30 z o))) (by decide +kernel)
private theorem u1448 : ¬P 7617906031 8726292608 :=
  win 8589934592 (j 32 (j 7 (j 13 (j 15 (j 11 (j 21 (j 27 (r u1216) z) (j 27 z (r u1217))) z) (j 21 (j 11 z (j 27 (r u1218) z)) (j 11 (j 27 (r u1219) (r u1220)) (j 27 (r u1221) (r u1222))))) z) (j 11 (j 21 (j 15 (j 27 (j 13 (r u1223) (r u1439)) z) z) (j 13 (j 15 (j 27 z (r u1224)) (j 27 (r u1225) (r u1226))) (j 15 (j 27 z (r u1440)) (j 27 (r u1441) (r u1442))))) (j 15 (j 13 (j 21 (j 27 (r u1227) z) (j 27 z (r u1228))) (j 21 (j 27 (r u1443) z) (j 27 z (r u1444)))) (j 21 (j 27 (j 13 (r u1229) (r u1445)) z) (j 13 (j 27 (r u1230) (r u1231)) (j 27 (r u1446) (r u1447))))))) o) (by decide +kernel)
private theorem u1449 : ¬P 3254780207 4363134144 :=
  win 4363124736 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u1450 : ¬P 3321889071 4432340160 :=
  win 4296015872 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u1451 : ¬P 3254780271 4363136128 :=
  win 4363124736 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u1452 : ¬P 3321889135 4432342144 :=
  win 4296015872 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u1453 : ¬P 7617938799 8726325376 :=
  win 8590000128 (j 15 (j 7 (j 11 (j 13 (j 21 (j 27 (j 32 (r u1216) (r u1233)) z) (j 27 z (j 32 (r u1217) (r u1234)))) z) z) (j 11 (j 13 (j 21 (j 27 (j 32 (r u1223) (r u1239)) z) (j 27 z (j 32 (r u1224) (r u1240)))) (j 21 (j 27 (j 32 (r u1439) (r u1449)) z) (j 27 z (j 32 (r u1440) (r u1450))))) (j 13 (j 21 (j 27 (j 32 (r u1227) (r u1241)) z) (j 27 z (j 32 (r u1228) (r u1242)))) (j 21 (j 27 (j 32 (r u1443) (r u1451)) z) (j 27 z (j 32 (r u1444) (r u1452))))))) (j 32 (j 7 (j 13 (j 21 (j 11 z (j 27 (r u1218) z)) (j 11 (j 27 (r u1219) (r u1220)) (j 27 (r u1221) (r u1222)))) z) (j 11 (j 21 z (j 13 (j 27 (r u1225) (r u1226)) (j 27 (r u1441) (r u1442)))) (j 21 (j 27 (j 13 (r u1229) (r u1445)) z) (j 13 (j 27 (r u1230) (r u1231)) (j 27 (r u1446) (r u1447)))))) o)) (by decide +kernel)
private theorem u1454 : ¬P 16476308847 144779392 :=
  win 8388608 (j 28 (j 27 z (j 7 (j 13 (j 21 (j 11 (j 16 z (r u1174)) (j 16 (r u1175) (r u1176))) (j 11 (j 16 (r u1177) (r u1178)) (j 16 (r u1179) (r u1180)))) z) (j 11 (j 21 (j 16 z (j 13 (r u1182) (r u1434))) (j 13 (j 16 (r u1185) (r u1186)) (j 16 (r u1435) (r u1436)))) (j 21 (j 13 (j 16 (r u1189) (r u1190)) (j 16 (r u1437) (r u1438))) (j 13 (j 16 (r u1232) (r u1243)) (j 16 (r u1448) (r u1453))))))) o) (by decide +kernel)
private theorem u1455 : ¬P 11844714799 4631569600 :=
  win 68157440 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u1456 : ¬P 11845763375 4632650944 :=
  win 8320 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u1457 : ¬P 11844714863 4631571584 :=
  win 68157440 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u1458 : ¬P 11844715887 4631603328 :=
  win 68157440 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u1459 : ¬P 11845764463 4632651904 :=
  win 67108864 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u1460 : ¬P 16610493807 14723200 :=
  win 4194304 (j 27 (j 23 (j 7 (j 13 (j 15 (j 11 (j 21 (r u1280) z) z) (j 11 (j 21 z (r u1281)) (j 21 (r u1282) (r u1283)))) z) (j 11 (j 13 (j 15 (j 21 (r u1284) z) (j 21 z (r u1285))) (j 15 (j 21 (r u1455) z) (j 21 z (r u1456)))) (j 15 (j 21 (j 13 (r u1286) (r u1457)) z) (j 13 (j 21 (r u1287) (r u1288)) (j 21 (r u1458) (r u1459)))))) z) o) (by decide +kernel)
private theorem u1461 : ¬P 16139681835 470811972 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem u1462 : ¬P 16206790699 405800260 :=
  win 1088 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u1463 : ¬P 16139681839 470812096 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem u1464 : ¬P 16206790703 405800384 :=
  win 128 (j 2 z o) (by decide +kernel)
private theorem u1465 : ¬P 16139682095 470820032 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem u1466 : ¬P 16206790959 405808320 :=
  win 8320 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u1467 : ¬P 16139681903 470814080 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem u1468 : ¬P 3221225483 4395630948 :=
  win 4362076160 (j 31 z o) (by decide +kernel)
private theorem u1469 : ¬P 3288334347 4464836964 :=
  win 169869312 (j 26 z (j 30 z o)) (by decide +kernel)
private theorem u1470 : ¬P 3254779915 4363125092 :=
  win 4363124736 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u1471 : ¬P 3321888779 4432331108 :=
  win 64 (j 1 z o) (by decide +kernel)
private theorem u1472 : ¬P 3221225515 4395631940 :=
  win 4362076160 (j 31 z o) (by decide +kernel)
private theorem u1473 : ¬P 3288334379 4464837956 :=
  win 169869312 (j 26 z (j 30 z o)) (by decide +kernel)
private theorem u1474 : ¬P 3221225487 4395631072 :=
  win 4362076160 (j 31 z o) (by decide +kernel)
private theorem u1475 : ¬P 3288334351 4464837088 :=
  win 169869312 (j 26 z (j 30 z o)) (by decide +kernel)
private theorem u1476 : ¬P 3254779919 4363125216 :=
  win 4363124736 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u1477 : ¬P 3321888783 4432331232 :=
  win 128 (j 2 z o) (by decide +kernel)
private theorem u1478 : ¬P 3221225551 4395633056 :=
  win 4362076160 (j 31 z o) (by decide +kernel)
private theorem u1479 : ¬P 3288334415 4464839072 :=
  win 169869312 (j 26 z (j 30 z o)) (by decide +kernel)
private theorem u1480 : ¬P 3254779983 4363127200 :=
  win 4363124736 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u1481 : ¬P 3321888847 4432333216 :=
  win 4296015872 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u1482 : ¬P 3221225519 4395632064 :=
  win 4362076160 (j 31 z o) (by decide +kernel)
private theorem u1483 : ¬P 3288334383 4464838080 :=
  win 169869312 (j 26 z (j 30 z o)) (by decide +kernel)
private theorem u1484 : ¬P 3221225583 4395634048 :=
  win 4362076160 (j 31 z o) (by decide +kernel)
private theorem u1485 : ¬P 3288334447 4464840064 :=
  win 169869312 (j 26 z (j 30 z o)) (by decide +kernel)
private theorem u1486 : ¬P 16206790767 405802368 :=
  win 268435456 (j 33 (j 7 (j 8 z (j 11 (j 10 (j 20 (j 21 (j 27 (r u1468) z) (j 27 z (r u1469))) (j 21 (j 27 (r u1470) z) (j 27 z (r u1471)))) (j 20 (j 21 (j 27 (r u1472) z) (j 27 z (r u1473))) (j 21 (j 27 (r u1233) z) (j 27 z (r u1234))))) z)) (j 8 (j 10 (j 11 (j 20 (j 21 (j 27 (r u1305) z) (j 27 z (r u1306))) (j 21 (j 27 (r u1307) z) (j 27 z (r u1308)))) (j 20 (j 21 (j 27 (r u1309) z) (j 27 z (r u1310))) (j 21 (j 27 (r u1311) z) (j 27 z (r u1312))))) (j 11 (j 20 (j 21 (j 27 (r u1313) z) (j 27 z (r u1314))) (j 21 (j 27 (r u1235) z) (j 27 z (r u1236)))) (j 20 (j 21 (j 27 (r u1315) z) (j 27 z (r u1316))) (j 21 (j 27 (r u1237) z) (j 27 z (r u1238)))))) (j 10 (j 11 (j 20 (j 21 (j 27 (r u1474) z) (j 27 z (r u1475))) (j 21 (j 27 (r u1476) z) (j 27 z (r u1477)))) (j 20 (j 21 (j 27 (r u1478) z) (j 27 z (r u1479))) (j 21 (j 27 (r u1480) z) (j 27 z (r u1481))))) (j 11 (j 20 (j 21 (j 27 (r u1482) z) (j 27 z (r u1483))) (j 21 (j 27 (r u1239) z) (j 27 z (r u1240)))) (j 20 (j 21 (j 27 (r u1484) z) (j 27 z (r u1485))) (j 21 (j 27 (r u1241) z) (j 27 z (r u1242)))))))) o) (by decide +kernel)
private theorem u1487 : ¬P 16139682159 470822016 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem u1488 : ¬P 3221225743 4395639008 :=
  win 4362076160 (j 31 z o) (by decide +kernel)
private theorem u1489 : ¬P 3288334607 4464845024 :=
  win 169869312 (j 26 z (j 30 z o)) (by decide +kernel)
private theorem u1490 : ¬P 3254780175 4363133152 :=
  win 4363124736 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u1491 : ¬P 3321889039 4432339168 :=
  win 64 (j 1 z o) (by decide +kernel)
private theorem u1492 : ¬P 3221225807 4395640992 :=
  win 4362076160 (j 31 z o) (by decide +kernel)
private theorem u1493 : ¬P 3288334671 4464847008 :=
  win 169869312 (j 26 z (j 30 z o)) (by decide +kernel)
private theorem u1494 : ¬P 3254780239 4363135136 :=
  win 4363124736 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u1495 : ¬P 3321889103 4432341152 :=
  win 4296015872 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u1496 : ¬P 3221225775 4395640000 :=
  win 4362076160 (j 31 z o) (by decide +kernel)
private theorem u1497 : ¬P 3288334639 4464846016 :=
  win 169869312 (j 26 z (j 30 z o)) (by decide +kernel)
private theorem u1498 : ¬P 3221225839 4395641984 :=
  win 4362076160 (j 31 z o) (by decide +kernel)
private theorem u1499 : ¬P 3288334703 4464848000 :=
  win 169869312 (j 26 z (j 30 z o)) (by decide +kernel)
private theorem u1500 : ¬P 16206791023 405810304 :=
  win 268435456 (j 33 (j 7 (j 11 (j 13 (j 10 (j 20 (j 21 (j 27 (r u1468) z) (j 27 z (r u1469))) (j 21 (j 27 (r u1470) z) (j 27 z (r u1471)))) (j 20 (j 21 (j 27 (r u1472) z) (j 27 z (r u1473))) (j 21 (j 27 (r u1233) z) (j 27 z (r u1234))))) z) z) (j 10 (j 11 (j 13 (j 20 (j 21 (j 27 (r u1474) z) (j 27 z (r u1475))) (j 21 (j 27 (r u1476) z) (j 27 z (r u1477)))) (j 20 (j 21 (j 27 (r u1488) z) (j 27 z (r u1489))) (j 21 (j 27 (r u1490) z) (j 27 z (r u1491))))) (j 13 (j 20 (j 21 (j 27 (r u1478) z) (j 27 z (r u1479))) (j 21 (j 27 (r u1480) z) (j 27 z (r u1481)))) (j 20 (j 21 (j 27 (r u1492) z) (j 27 z (r u1493))) (j 21 (j 27 (r u1494) z) (j 27 z (r u1495)))))) (j 11 (j 13 (j 20 (j 21 (j 27 (r u1482) z) (j 27 z (r u1483))) (j 21 (j 27 (r u1239) z) (j 27 z (r u1240)))) (j 20 (j 21 (j 27 (r u1496) z) (j 27 z (r u1497))) (j 21 (j 27 (r u1449) z) (j 27 z (r u1450))))) (j 13 (j 20 (j 21 (j 27 (r u1484) z) (j 27 z (r u1485))) (j 21 (j 27 (r u1241) z) (j 27 z (r u1242)))) (j 20 (j 21 (j 27 (r u1498) z) (j 27 z (r u1499))) (j 21 (j 27 (r u1451) z) (j 27 z (r u1452)))))))) o) (by decide +kernel)
private theorem u1501 : ¬P 16618882415 6596736 :=
  win 4489216 (j 27 (j 21 (j 23 (j 7 (j 11 (j 13 (j 10 (j 20 (r u1358) (r u1359)) (j 20 (r u1408) (r u1280))) z) z) (j 10 (j 11 (j 13 (j 20 (r u1368) (r u1369)) (j 20 (r u1370) (r u1371))) (j 13 (j 20 (r u1372) (r u1373)) (j 20 (r u1374) (r u1375)))) (j 11 (j 13 (j 20 (r u1413) (r u1284)) (j 20 (r u1414) (r u1455))) (j 13 (j 20 (r u1415) (r u1286)) (j 20 (r u1416) (r u1457)))))) z) z) (j 10 (j 7 (j 11 (j 13 (j 20 (j 21 (j 23 (r u1360) (r u1361)) (j 23 (r u1362) (r u1363))) (j 21 (j 23 (r u1364) (r u1365)) (j 23 (r u1366) (r u1367)))) z) z) (j 11 (j 13 (j 20 (j 21 (j 23 (r u1376) (r u1377)) (j 23 (r u1378) (r u1379))) (j 21 (j 23 (r u1380) (r u1381)) (j 23 (r u1382) (r u1383)))) (j 20 (j 21 (j 23 (r u1384) (r u1385)) (j 23 (r u1386) (r u1387))) (j 21 (j 23 (r u1388) (r u1389)) (j 23 (r u1390) (r u1391))))) (j 13 (j 20 (j 21 (j 23 (r u1392) (r u1393)) (j 23 (r u1394) (r u1395))) (j 21 (j 23 (r u1396) (r u1397)) (j 23 (r u1398) (r u1399)))) (j 20 (j 21 (j 23 (r u1400) (r u1401)) (j 23 (r u1402) (r u1403))) (j 21 (j 23 (r u1404) (r u1405)) (j 23 (r u1406) (r u1407))))))) (j 20 (j 7 (j 11 (j 13 (j 21 (j 23 (r u1409) (r u1410)) (j 23 (r u1411) (r u1412))) z) z) (j 11 (j 13 (j 21 (j 23 (r u1417) (r u1418)) (j 23 (r u1419) (r u1420))) (j 21 (j 23 (r u1421) (r u1422)) (j 23 (r u1423) (r u1424)))) (j 13 (j 21 (j 23 (r u1425) (r u1426)) (j 23 (r u1427) (r u1428))) (j 21 (j 23 (r u1429) (r u1430)) (j 23 (r u1431) (r u1432)))))) (j 23 (j 7 (j 11 (j 13 (j 21 (r u1461) (r u1462)) z) z) (j 11 (j 13 (j 21 (r u1463) (r u1464)) (j 21 (r u1465) (r u1466))) (j 13 (j 21 (r u1467) (r u1486)) (j 21 (r u1487) (r u1500))))) o)))) (by decide +kernel)
private theorem u1502 : ¬P 11844747567 4631635136 :=
  win 8320 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u1503 : ¬P 11845796143 4632683712 :=
  win 2097152 (j 20 z o) (by decide +kernel)
private theorem u1504 : ¬P 11844748655 4631636096 :=
  win 67108864 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u1505 : ¬P 11845797231 4632684672 :=
  win 67108864 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u1506 : ¬P 16139714863 470885568 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem u1507 : ¬P 16408150319 210838720 :=
  win 142606336 (j 32 z (j 28 z o)) (by decide +kernel)
private theorem u1508 : ¬P 16139683183 470853760 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem u1509 : ¬P 16408118639 210806912 :=
  win 142606336 (j 32 z (j 28 z o)) (by decide +kernel)
private theorem u1510 : ¬P 16139715951 470886528 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem u1511 : ¬P 16408151407 210839680 :=
  win 142606336 (j 32 z (j 28 z o)) (by decide +kernel)
private theorem u1512 : ¬P 16612623727 12658816 :=
  win 4194304 (j 27 (j 23 (j 7 (j 13 (j 11 (j 16 (j 21 z (r u1281)) (j 21 (r u1326) (r u1327))) (j 16 (j 21 (r u1282) (r u1283)) (j 21 (r u1328) (r u1329)))) z) (j 11 (j 13 (j 16 (j 21 z (r u1285)) (j 21 (r u1332) (r u1333))) (j 16 (j 21 z (r u1456)) (j 21 (r u1502) (r u1503)))) (j 13 (j 16 (j 21 (r u1287) (r u1288)) (j 21 (r u1336) (r u1337))) (j 16 (j 21 (r u1458) (r u1459)) (j 21 (r u1504) (r u1505)))))) z) (j 21 (j 7 (j 13 (j 11 (j 16 z (j 23 (r u1338) (r u1339))) (j 16 (j 23 (r u1340) (r u1341)) (j 23 (r u1342) (r u1343)))) z) (j 11 (j 16 z (j 13 (j 23 (r u1346) (r u1347)) (j 23 (r u1506) (r u1507)))) (j 13 (j 16 (j 23 (r u1352) (r u1353)) (j 23 (r u1354) (r u1355))) (j 16 (j 23 (r u1508) (r u1509)) (j 23 (r u1510) (r u1511)))))) o)) (by decide +kernel)
private theorem u1513 : ¬P 16621012335 4532352 :=
  win 8192 (j 8 (j 7 z (j 22 (j 18 (j 11 (j 16 (r u1110) (r u1111)) (j 16 (r u1115) (r u1116))) z) (j 11 (j 16 (j 18 (r u1253) (r u1254)) (j 18 (r u1257) (r u1258))) (j 16 (j 18 (r u1266) (r u1279)) (j 18 (r u1324) (r u1325)))))) o) (by decide +kernel)
private theorem u1514 : ¬P 16408117291 210765124 :=
  win 142606336 (j 32 z (j 28 z o)) (by decide +kernel)
private theorem u1515 : ¬P 16475226155 145753412 :=
  win 1088 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u1516 : ¬P 16207839275 404784452 :=
  win 1088 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u1517 : ¬P 16207840299 404785476 :=
  win 64 (j 5 z (j 1 z o)) (by decide +kernel)
private theorem u1518 : ¬P 16476276207 144750592 :=
  win 4096 (j 7 (j 13 (j 27 (j 23 (j 15 (j 11 (j 21 (r u1280) z) z) (j 11 (j 21 z (r u1281)) (j 21 (r u1282) (r u1283)))) z) (j 15 (j 11 (j 21 (j 23 (r u1461) (r u1514)) (j 23 (r u1462) (r u1515))) z) (j 21 (j 11 z (j 23 (r u1340) (r u1341))) (j 11 (j 23 (r u1516) (r u1106)) (j 23 (r u1517) (r u1108)))))) z) o) (by decide +kernel)
private theorem u1519 : ¬P 11844714671 4631565632 :=
  win 68157440 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u1520 : ¬P 11845763247 4632646976 :=
  win 5440 (j 1 z (j 3 z (j 5 z (j 7 z o)))) (by decide +kernel)
private theorem u1521 : ¬P 11844714927 4631573568 :=
  win 68157440 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u1522 : ¬P 11845763503 4632654912 :=
  win 67108864 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u1523 : ¬P 11844714735 4631567616 :=
  win 68157440 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u1524 : ¬P 11844714991 4631575552 :=
  win 68157440 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u1525 : ¬P 11844715759 4631599360 :=
  win 68157440 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u1526 : ¬P 11845764335 4632647936 :=
  win 67108864 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u1527 : ¬P 11844716015 4631607296 :=
  win 68157440 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u1528 : ¬P 11845764591 4632655872 :=
  win 67108864 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u1529 : ¬P 16610493935 14727168 :=
  win 4194304 (j 27 (j 23 (j 11 (j 12 (j 13 (j 15 (j 21 (r u1284) z) (j 21 z (r u1285))) (j 15 (j 21 (r u1455) z) (j 21 z (r u1456)))) (j 13 (j 15 (j 21 (r u1519) z) (j 21 z (r u1520))) (j 15 (j 21 (r u1521) z) (j 21 z (r u1522))))) (j 15 (j 21 (j 12 (j 13 (r u1286) (r u1457)) (j 13 (r u1523) (r u1524))) z) (j 12 (j 13 (j 21 (r u1287) (r u1288)) (j 21 (r u1458) (r u1459))) (j 13 (j 21 (r u1525) (r u1526)) (j 21 (r u1527) (r u1528)))))) z) o) (by decide +kernel)
private theorem u1530 : ¬P 16408117295 210765248 :=
  win 128 (j 2 z o) (by decide +kernel)
private theorem u1531 : ¬P 16475226159 145753536 :=
  win 128 (j 2 z o) (by decide +kernel)
private theorem u1532 : ¬P 16408117359 210767232 :=
  win 142606336 (j 32 z (j 28 z o)) (by decide +kernel)
private theorem u1533 : ¬P 16475226223 145755520 :=
  win 256 (j 3 (j 27 (j 21 (j 23 (j 7 (j 11 (j 10 (j 20 (r u1117) (r u1118)) (j 20 (r u1119) (r u937))) z) (j 11 z (j 10 (j 20 (r u1120) (r u1121)) (j 20 (r u1122) (r u938))))) z) z) (j 7 (j 11 (j 10 (j 20 (j 21 (j 23 (r u1123) (r u1124)) (j 23 (r u1125) (r u1126))) (j 21 (j 23 (r u1127) (r u1128)) (j 23 (r u1129) (r u1130)))) (j 20 (j 21 (j 23 (r u997) (r u998)) (j 23 (r u1131) (r u1132))) (j 21 (j 23 (r u947) (r u948)) (j 23 (r u949) (r u950))))) z) (j 11 z (j 10 (j 20 (j 21 (j 23 (r u1133) (r u1134)) (j 23 (r u1135) (r u1136))) (j 21 (j 23 (r u1137) (r u1138)) (j 23 (r u1139) (r u1140)))) (j 20 (j 21 (j 23 (r u1017) (r u1018)) (j 23 (r u1141) (r u1142))) (j 21 (j 23 (r u951) (r u952)) (j 23 (r u953) (r u954)))))))) o) (by decide +kernel)
private theorem u1534 : ¬P 16476284399 145004544 :=
  win 299008 (j 7 (j 11 (j 13 (j 27 (j 21 (j 23 (j 10 (j 20 (r u1358) (r u1359)) (j 20 (r u1408) (r u1280))) z) z) (j 10 (j 20 (j 21 (j 23 (r u1360) (r u1361)) (j 23 (r u1362) (r u1363))) (j 21 (j 23 (r u1364) (r u1365)) (j 23 (r u1366) (r u1367)))) (j 20 (j 21 (j 23 (r u1409) (r u1410)) (j 23 (r u1411) (r u1412))) (j 21 (j 23 (r u1461) (r u1514)) (j 23 (r u1462) (r u1515)))))) z) z) (j 10 (j 27 (j 21 (j 23 (j 11 (j 13 (j 20 (r u1368) (r u1369)) (j 20 (r u1370) (r u1371))) (j 13 (j 20 (r u1372) (r u1373)) (j 20 (r u1374) (r u1375)))) z) z) (j 11 (j 13 (j 20 (j 21 (j 23 (r u1376) (r u1377)) (j 23 (r u1378) (r u1379))) (j 21 (j 23 (r u1380) (r u1381)) (j 23 (r u1382) (r u1383)))) (j 20 (j 21 (j 23 (r u1384) (r u1385)) (j 23 (r u1386) (r u1387))) (j 21 (j 23 (r u1388) (r u1389)) (j 23 (r u1390) (r u1391))))) (j 13 (j 20 (j 21 (j 23 (r u1392) (r u1393)) (j 23 (r u1394) (r u1395))) (j 21 (j 23 (r u1396) (r u1397)) (j 23 (r u1398) (r u1399)))) (j 20 (j 21 (j 23 (r u1400) (r u1401)) (j 23 (r u1402) (r u1403))) (j 21 (j 23 (r u1404) (r u1405)) (j 23 (r u1406) (r u1407))))))) (j 13 (j 27 (j 21 (j 23 (j 11 (j 20 (r u1413) (r u1284)) (j 20 (r u1415) (r u1286))) z) z) (j 11 (j 20 (j 21 (j 23 (r u1417) (r u1418)) (j 23 (r u1419) (r u1420))) (j 21 (j 23 (r u1463) (r u1530)) (j 23 (r u1464) (r u1531)))) (j 20 (j 21 (j 23 (r u1425) (r u1426)) (j 23 (r u1427) (r u1428))) (j 21 (j 23 (r u1467) (r u1532)) (j 23 (r u1486) (r u1533)))))) (j 20 (j 27 (j 21 (j 23 (j 11 (r u1414) (r u1416)) z) z) (j 11 (j 21 (j 23 (r u1421) (r u1422)) (j 23 (r u1423) (r u1424))) (j 21 (j 23 (r u1429) (r u1430)) (j 23 (r u1431) (r u1432))))) o)))) (by decide +kernel)
private theorem u1535 : ¬P 16618890735 6592512 :=
  win 4493312 (j 7 (j 11 (j 13 (j 27 (j 21 (j 23 (j 10 (j 20 (r u1358) (r u1359)) (j 20 (r u1408) (r u1280))) z) z) (j 10 (j 20 (j 21 (j 23 (r u1360) (r u1361)) (j 23 (r u1362) (r u1363))) (j 21 (j 23 (r u1364) (r u1365)) (j 23 (r u1366) (r u1367)))) (j 20 (j 21 (j 23 (r u1409) (r u1410)) (j 23 (r u1411) (r u1412))) (j 21 (j 23 (r u1461) (r u1514)) (j 23 (r u1462) (r u1515)))))) z) z) (j 27 (j 21 (j 23 (j 10 (j 11 (j 13 (j 20 (r u1368) (r u1369)) (j 20 (r u1370) (r u1371))) (j 13 (j 20 (r u1372) (r u1373)) (j 20 (r u1374) (r u1375)))) (j 11 (j 13 (j 20 (r u1413) (r u1284)) (j 20 (r u1414) (r u1455))) (j 13 (j 20 (r u1415) (r u1286)) (j 20 (r u1416) (r u1457))))) z) z) (j 10 (j 11 (j 13 (j 20 (j 21 (j 23 (r u1376) (r u1377)) (j 23 (r u1378) (r u1379))) (j 21 (j 23 (r u1380) (r u1381)) (j 23 (r u1382) (r u1383)))) (j 20 (j 21 (j 23 (r u1384) (r u1385)) (j 23 (r u1386) (r u1387))) (j 21 (j 23 (r u1388) (r u1389)) (j 23 (r u1390) (r u1391))))) (j 13 (j 20 (j 21 (j 23 (r u1392) (r u1393)) (j 23 (r u1394) (r u1395))) (j 21 (j 23 (r u1396) (r u1397)) (j 23 (r u1398) (r u1399)))) (j 20 (j 21 (j 23 (r u1400) (r u1401)) (j 23 (r u1402) (r u1403))) (j 21 (j 23 (r u1404) (r u1405)) (j 23 (r u1406) (r u1407)))))) (j 13 (j 11 (j 20 (j 21 (j 23 (r u1417) (r u1418)) (j 23 (r u1419) (r u1420))) (j 21 (j 23 (r u1463) (r u1530)) (j 23 (r u1464) (r u1531)))) (j 20 (j 21 (j 23 (r u1425) (r u1426)) (j 23 (r u1427) (r u1428))) (j 21 (j 23 (r u1467) (r u1532)) (j 23 (r u1486) (r u1533))))) (j 20 (j 11 (j 21 (j 23 (r u1421) (r u1422)) (j 23 (r u1423) (r u1424))) (j 21 (j 23 (r u1429) (r u1430)) (j 23 (r u1431) (r u1432)))) (j 23 (j 11 (j 21 (r u1465) (r u1466)) (j 21 (r u1487) (r u1500))) o)))))) (by decide +kernel)
private theorem u1536 : ¬P 16207872043 404817220 :=
  win 64 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u1537 : ¬P 16207873067 404818244 :=
  win 64 (j 5 z (j 1 z o)) (by decide +kernel)
private theorem u1538 : ¬P 16207839279 404784576 :=
  win 128 (j 2 z o) (by decide +kernel)
private theorem u1539 : ¬P 16207872047 404817344 :=
  win 128 (j 2 z o) (by decide +kernel)
private theorem u1540 : ¬P 16207839535 404792512 :=
  win 8320 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u1541 : ¬P 16476274991 144745664 :=
  win 8320 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u1542 : ¬P 16207872303 404825280 :=
  win 8320 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u1543 : ¬P 16476307759 144778432 :=
  win 8320 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u1544 : ¬P 16476311023 144781312 :=
  win 4096 (j 7 (j 13 (j 27 (j 23 (j 11 (j 16 (j 21 z (r u1281)) (j 21 (r u1326) (r u1327))) (j 16 (j 21 (r u1282) (r u1283)) (j 21 (r u1328) (r u1329)))) z) (j 21 (j 11 (j 16 z (j 23 (r u1338) (r u1339))) (j 16 (j 23 (r u1340) (r u1341)) (j 23 (r u1342) (r u1343)))) (j 11 (j 16 (j 23 (r u1516) (r u1106)) (j 23 (r u1536) (r u1107))) (j 16 (j 23 (r u1517) (r u1108)) (j 23 (r u1537) (r u1109)))))) z) (j 11 (j 27 (j 23 (j 13 (j 16 (j 21 z (r u1285)) (j 21 (r u1332) (r u1333))) (j 16 (j 21 z (r u1456)) (j 21 (r u1502) (r u1503)))) z) (j 21 (j 16 z (j 13 (j 23 (r u1346) (r u1347)) (j 23 (r u1506) (r u1507)))) (j 13 (j 16 (j 23 (r u1538) (r u1112)) (j 23 (r u1539) (r u1113))) (j 16 (j 23 (r u1540) (r u1541)) (j 23 (r u1542) (r u1543)))))) o)) (by decide +kernel)
private theorem u1545 : ¬P 7549748719 8792356864 :=
  win 68157440 (j 31 z (j 25 z o)) (by decide +kernel)
private theorem u1546 : ¬P 7549756911 8792610816 :=
  win 68157440 (j 31 z (j 25 z o)) (by decide +kernel)
private theorem u1547 : ¬P 7549747243 8792311108 :=
  win 68157440 (j 31 z (j 25 z o)) (by decide +kernel)
private theorem u1548 : ¬P 7616856107 8727299396 :=
  win 1088 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u1549 : ¬P 3254780971 4363159876 :=
  win 4363124736 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u1550 : ¬P 3255828523 4364207428 :=
  win 4362076160 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u1551 : ¬P 3255829547 4364208452 :=
  win 4362076160 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u1552 : ¬P 3322937387 4431316292 :=
  win 1088 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u1553 : ¬P 3322938411 4431317316 :=
  win 64 (j 5 z (j 1 z o)) (by decide +kernel)
private theorem u1554 : ¬P 7617906159 8726296576 :=
  win 4096 (j 7 (j 13 (j 15 (j 11 (j 27 (j 21 (j 33 (r u1233) z) z) (j 21 (j 33 z (r u1547)) (j 33 (r u1234) (r u1548)))) z) (j 21 (j 11 z (j 27 (j 33 (r u1549) z) (j 33 z (r u1175)))) (j 27 (j 33 (j 11 (r u1550) (r u1551)) z) (j 11 (j 33 (r u1552) (r u1177)) (j 33 (r u1553) (r u1179)))))) z) o) (by decide +kernel)
private theorem u1555 : ¬P 1107296687 2215654464 :=
  win 68157440 (j 25 z o) (by decide +kernel)
private theorem u1556 : ¬P 1107304879 2215908416 :=
  win 68157440 (j 25 z o) (by decide +kernel)
private theorem u1557 : ¬P 1174405551 2284860480 :=
  win 2283798528 (j 26 z (j 30 z o)) (by decide +kernel)
private theorem u1558 : ¬P 1174413743 2285114432 :=
  win 2283798528 (j 26 z (j 30 z o)) (by decide +kernel)
private theorem u1559 : ¬P 1108345263 2216735808 :=
  win 2149613568 (j 20 z (j 30 z o)) (by decide +kernel)
private theorem u1560 : ¬P 1175454127 2283844672 :=
  win 2283831296 (j 20 z (j 26 z (j 30 z o))) (by decide +kernel)
private theorem u1561 : ¬P 1108353455 2216989760 :=
  win 2149613568 (j 20 z (j 30 z o)) (by decide +kernel)
private theorem u1562 : ¬P 1175462319 2284098624 :=
  win 2283831296 (j 20 z (j 26 z (j 30 z o))) (by decide +kernel)
private theorem u1563 : ¬P 1107296751 2215656448 :=
  win 68157440 (j 25 z o) (by decide +kernel)
private theorem u1564 : ¬P 1174405615 2284862464 :=
  win 2283798528 (j 26 z (j 30 z o)) (by decide +kernel)
private theorem u1565 : ¬P 1107304943 2215910400 :=
  win 68157440 (j 25 z o) (by decide +kernel)
private theorem u1566 : ¬P 1174413807 2285116416 :=
  win 2283798528 (j 26 z (j 30 z o)) (by decide +kernel)
private theorem u1567 : ¬P 1107297775 2215688192 :=
  win 68157440 (j 25 z o) (by decide +kernel)
private theorem u1568 : ¬P 1107305967 2215942144 :=
  win 68157440 (j 25 z o) (by decide +kernel)
private theorem u1569 : ¬P 1108346351 2216736768 :=
  win 67108864 (j 25 z o) (by decide +kernel)
private theorem u1570 : ¬P 1175455215 2283845632 :=
  win 2283798528 (j 20 z (j 26 z (j 30 z o))) (by decide +kernel)
private theorem u1571 : ¬P 1108354543 2216990720 :=
  win 67108864 (j 25 z o) (by decide +kernel)
private theorem u1572 : ¬P 1175463407 2284099584 :=
  win 2283798528 (j 20 z (j 26 z (j 30 z o))) (by decide +kernel)
private theorem u1573 : ¬P 7617914351 8726550528 :=
  win 8589934592 (j 32 (j 11 (j 12 (j 18 (j 21 (j 15 (j 27 (r u1439) z) z) (j 15 (j 27 z (r u1440)) (j 27 (r u1441) (r u1442)))) z) (j 21 (j 15 (j 27 (j 18 (r u1555) (r u1556)) z) z) (j 15 (j 27 z (j 18 (r u1557) (r u1558))) (j 18 (j 27 (r u1559) (r u1560)) (j 27 (r u1561) (r u1562)))))) (j 12 (j 18 (j 15 (j 21 (j 27 (r u1443) z) (j 27 z (r u1444))) (j 21 (j 27 (r u1445) z) (j 27 (r u1446) (r u1447)))) z) (j 15 (j 18 (j 21 (j 27 (r u1563) z) (j 27 z (r u1564))) (j 21 (j 27 (r u1565) z) (j 27 z (r u1566)))) (j 21 (j 27 (j 18 (r u1567) (r u1568)) z) (j 18 (j 27 (r u1569) (r u1570)) (j 27 (r u1571) (r u1572))))))) o) (by decide +kernel)
private theorem u1574 : ¬P 7549783535 8792387584 :=
  win 67108864 (j 31 z (j 25 z o)) (by decide +kernel)
private theorem u1575 : ¬P 7549791727 8792641536 :=
  win 67108864 (j 31 z (j 25 z o)) (by decide +kernel)
private theorem u1576 : ¬P 1107330159 2215709056 :=
  win 2147483648 (j 30 z o) (by decide +kernel)
private theorem u1577 : ¬P 1107330415 2215716992 :=
  win 2147483648 (j 30 z o) (by decide +kernel)
private theorem u1578 : ¬P 1108378735 2216757632 :=
  win 67108864 (j 25 z o) (by decide +kernel)
private theorem u1579 : ¬P 1175487599 2283866496 :=
  win 2283798528 (j 20 z (j 26 z (j 30 z o))) (by decide +kernel)
private theorem u1580 : ¬P 1108378991 2216765568 :=
  win 67108864 (j 25 z o) (by decide +kernel)
private theorem u1581 : ¬P 1175487855 2283874432 :=
  win 2283798528 (j 20 z (j 26 z (j 30 z o))) (by decide +kernel)
private theorem u1582 : ¬P 1107297519 2215680256 :=
  win 68157440 (j 25 z o) (by decide +kernel)
private theorem u1583 : ¬P 1108346095 2216728832 :=
  win 67108864 (j 25 z o) (by decide +kernel)
private theorem u1584 : ¬P 1175454959 2283837696 :=
  win 2283798528 (j 20 z (j 26 z (j 30 z o))) (by decide +kernel)
private theorem u1585 : ¬P 1107332335 2215710976 :=
  win 2147483648 (j 30 z o) (by decide +kernel)
private theorem u1586 : ¬P 1107332591 2215718912 :=
  win 2147483648 (j 30 z o) (by decide +kernel)
private theorem u1587 : ¬P 1108380911 2216759552 :=
  win 67108864 (j 25 z o) (by decide +kernel)
private theorem u1588 : ¬P 1175489775 2283868416 :=
  win 2283798528 (j 20 z (j 26 z (j 30 z o))) (by decide +kernel)
private theorem u1589 : ¬P 1108381167 2216767488 :=
  win 67108864 (j 25 z o) (by decide +kernel)
private theorem u1590 : ¬P 1175490031 2283876352 :=
  win 2283798528 (j 20 z (j 26 z (j 30 z o))) (by decide +kernel)
private theorem u1591 : ¬P 7617940975 8726327296 :=
  win 8589934592 (j 32 (j 12 (j 21 (j 27 (j 13 (j 16 (r u1229) (r u1576)) (j 16 (r u1445) (r u1577))) z) (j 13 (j 16 (j 27 (r u1230) (r u1231)) (j 27 (r u1578) (r u1579))) (j 16 (j 27 (r u1446) (r u1447)) (j 27 (r u1580) (r u1581))))) (j 16 (j 21 (j 27 (j 13 (r u1582) (r u1567)) z) (j 13 (j 27 (r u1583) (r u1584)) (j 27 (r u1569) (r u1570)))) (j 21 (j 27 (j 13 (r u1585) (r u1586)) z) (j 13 (j 27 (r u1587) (r u1588)) (j 27 (r u1589) (r u1590)))))) o) (by decide +kernel)
private theorem u1592 : ¬P 1107340783 2215972864 :=
  win 2147483648 (j 30 z o) (by decide +kernel)
private theorem u1593 : ¬P 1108389359 2217021440 :=
  win 67108864 (j 25 z o) (by decide +kernel)
private theorem u1594 : ¬P 1175498223 2284130304 :=
  win 2283798528 (j 20 z (j 26 z (j 30 z o))) (by decide +kernel)
private theorem u1595 : ¬P 7617949167 8726581248 :=
  win 8589934592 (j 32 (j 12 (j 18 (j 21 (j 27 (j 16 (r u1445) (r u1577)) z) (j 16 (j 27 (r u1446) (r u1447)) (j 27 (r u1580) (r u1581)))) z) (j 16 (j 21 (j 27 (j 18 (r u1567) (r u1568)) z) (j 18 (j 27 (r u1569) (r u1570)) (j 27 (r u1571) (r u1572)))) (j 21 (j 27 (j 18 (r u1586) (r u1592)) z) (j 18 (j 27 (r u1589) (r u1590)) (j 27 (r u1593) (r u1594)))))) o) (by decide +kernel)
private theorem u1596 : ¬P 16476319215 145035264 :=
  win 8388608 (j 28 (j 27 z (j 12 (j 18 (j 21 (j 16 (r u1437) (r u1438)) (j 16 (r u1448) (r u1453))) z) (j 16 (j 21 (j 18 (r u1545) (r u1546)) (j 18 (r u1554) (r u1573))) (j 21 (j 18 (r u1574) (r u1575)) (j 18 (r u1591) (r u1595)))))) o) (by decide +kernel)
private theorem u1597 : ¬P 11844750575 4631630080 :=
  win 67108864 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u1598 : ¬P 11845799151 4632678656 :=
  win 67108864 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u1599 : ¬P 11844750831 4631638016 :=
  win 67108864 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u1600 : ¬P 11845799407 4632686592 :=
  win 67108864 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u1601 : ¬P 16139683055 470849792 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem u1602 : ¬P 16408118511 210802944 :=
  win 142606336 (j 32 z (j 28 z o)) (by decide +kernel)
private theorem u1603 : ¬P 16139683311 470857728 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem u1604 : ¬P 16408118767 210810880 :=
  win 142606336 (j 32 z (j 28 z o)) (by decide +kernel)
private theorem u1605 : ¬P 16139717871 470880512 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem u1606 : ¬P 16408153327 210833664 :=
  win 142606336 (j 32 z (j 28 z o)) (by decide +kernel)
private theorem u1607 : ¬P 16139718127 470888448 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem u1608 : ¬P 16408153583 210841600 :=
  win 142606336 (j 32 z (j 28 z o)) (by decide +kernel)
private theorem u1609 : ¬P 16612625903 12660736 :=
  win 4194304 (j 27 (j 23 (j 12 (j 13 (j 16 (j 21 (r u1287) (r u1288)) (j 21 (r u1336) (r u1337))) (j 16 (j 21 (r u1458) (r u1459)) (j 21 (r u1504) (r u1505)))) (j 16 (j 13 (j 21 (r u1525) (r u1526)) (j 21 (r u1527) (r u1528))) (j 13 (j 21 (r u1597) (r u1598)) (j 21 (r u1599) (r u1600))))) z) (j 21 (j 12 (j 13 (j 16 (j 23 (r u1352) (r u1353)) (j 23 (r u1354) (r u1355))) (j 16 (j 23 (r u1508) (r u1509)) (j 23 (r u1510) (r u1511)))) (j 16 (j 13 (j 23 (r u1601) (r u1602)) (j 23 (r u1603) (r u1604))) (j 13 (j 23 (r u1605) (r u1606)) (j 23 (r u1607) (r u1608))))) o)) (by decide +kernel)
private theorem u1610 : P 16621022703 4526080 :=
  lose (j 12 (j 22 (j 18 (j 16 (r u1433) (r u1454)) z) (j 16 (j 18 (r u1460) (r u1501)) (j 18 (r u1512) (r u1513)))) (j 16 (j 18 (j 22 (r u1518) (r u1529)) (j 22 (r u1534) (r u1535))) (j 22 (j 18 (r u1544) (r u1596)) (j 18 (r u1609) o)))) (by decide +kernel)
private theorem u1611 : ¬P 11844750336 4631629856 :=
  win 32 (j 10 z o) (by decide +kernel)
private theorem u1612 : ¬P 7549783040 8792379424 :=
  win 32 (j 10 z o) (by decide +kernel)
private theorem u1613 : ¬P 16139717632 470880288 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem u1614 : ¬P 11844748320 4631627777 :=
  win 2048 (j 10 z o) (by decide +kernel)
private theorem u1615 : ¬P 7549781024 8792377345 :=
  win 2048 (j 10 z o) (by decide +kernel)
private theorem u1616 : ¬P 16139715616 470878209 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem u1617 : ¬P 11844750368 4631629825 :=
  win 69633 (j 5 z (j 11 z (j 15 z o))) (by decide +kernel)
private theorem u1618 : ¬P 7549783072 8792379393 :=
  win 69633 (j 5 z (j 11 z (j 15 z o))) (by decide +kernel)
private theorem u1619 : ¬P 16139717664 470880257 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem u1620 : ¬P 11845798912 4632678432 :=
  win 32 (j 10 z o) (by decide +kernel)
private theorem u1621 : ¬P 11845864448 4632743968 :=
  win 131104 (j 10 z (j 16 z o)) (by decide +kernel)
private theorem u1622 : ¬P 11845796896 4632676353 :=
  win 2048 (j 10 z o) (by decide +kernel)
private theorem u1623 : ¬P 11845862432 4632741889 :=
  win 2230272 (j 10 z (j 20 z (j 16 z o))) (by decide +kernel)
private theorem u1624 : ¬P 11845798944 4632678401 :=
  win 69633 (j 15 z (j 5 z (j 11 z o))) (by decide +kernel)
private theorem u1625 : ¬P 11845864480 4632743937 :=
  win 67108864 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u1626 : ¬P 7617940480 8726319136 :=
  win 32 (j 10 z o) (by decide +kernel)
private theorem u1627 : ¬P 16207875072 404820000 :=
  win 32 (j 10 z o) (by decide +kernel)
private theorem u1628 : ¬P 7618006016 8726384672 :=
  win 131104 (j 10 z (j 16 z o)) (by decide +kernel)
private theorem u1629 : ¬P 16207940608 404885536 :=
  win 131104 (j 10 z (j 16 z o)) (by decide +kernel)
private theorem u1630 : ¬P 7617938464 8726317057 :=
  win 2048 (j 10 z o) (by decide +kernel)
private theorem u1631 : ¬P 16207873056 404817921 :=
  win 2048 (j 10 z o) (by decide +kernel)
private theorem u1632 : ¬P 3255861248 4364239872 :=
  win 4362142720 (j 25 z (j 15 z (j 31 z o))) (by decide +kernel)
private theorem u1633 : ¬P 3255926784 4364307456 :=
  win 2230272 (j 20 z (j 16 z o)) (by decide +kernel)
private theorem u1634 : ¬P 3322970112 4431348736 :=
  win 66560 (j 15 (j 21 (j 27 (j 32 (r u663) (r u660)) z) (j 27 z (j 32 (r u664) (r u665)))) o) (by decide +kernel)
private theorem u1635 : ¬P 3323035648 4431416320 :=
  win 1024 (j 15 z o) (by decide +kernel)
private theorem u1636 : ¬P 7618002944 8726383616 :=
  win 1024 (j 15 z o) (by decide +kernel)
private theorem u1637 : ¬P 7618004000 8726382593 :=
  win 1 (j 5 (j 21 (j 11 (j 17 (j 27 (j 33 (r u812) z) (j 33 z (r u649))) z) z) (j 27 (j 33 (j 11 (j 17 (r u1632) z) (j 17 z (r u1633))) z) (j 11 (j 17 (j 33 (r u1634) (r u668)) z) (j 17 z (j 33 (r u1635) (r u1636)))))) o) (by decide +kernel)
private theorem u1638 : ¬P 11845763104 4632642561 :=
  win 67108864 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u1639 : ¬P 1107296288 2215642113 :=
  win 68157440 (j 25 z o) (by decide +kernel)
private theorem u1640 : ¬P 1174405152 2284848129 :=
  win 2283798528 (j 26 z (j 30 z o)) (by decide +kernel)
private theorem u1641 : ¬P 1108344864 2216723457 :=
  win 2149613568 (j 20 z (j 30 z o)) (by decide +kernel)
private theorem u1642 : ¬P 1175453728 2283832321 :=
  win 2283831296 (j 20 z (j 26 z (j 30 z o))) (by decide +kernel)
private theorem u1643 : ¬P 7617904672 8726283265 :=
  win 8589934592 (j 32 (j 0 z (j 10 z (j 21 (j 15 (j 27 (r u1639) z) z) (j 15 (j 27 z (r u1640)) (j 27 (r u1641) (r u1642)))))) o) (by decide +kernel)
private theorem u1644 : ¬P 3221225504 4395631617 :=
  win 4362076160 (j 31 z o) (by decide +kernel)
private theorem u1645 : ¬P 7516192800 8824816641 :=
  win 8757706752 (j 30 z (j 32 z o)) (by decide +kernel)
private theorem u1646 : ¬P 3288334368 4464837633 :=
  win 169869312 (j 26 z (j 30 z o)) (by decide +kernel)
private theorem u1647 : ¬P 7583301664 8759804929 :=
  win 8759803904 (j 26 z (j 30 z (j 32 z o))) (by decide +kernel)
private theorem u1648 : ¬P 3254779936 4363125761 :=
  win 4363124736 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u1649 : ¬P 3321888800 4432331777 :=
  win 4296015872 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u1650 : ¬P 16207839264 404784129 :=
  win 268468224 (j 20 (j 0 z (j 10 z (j 27 (j 21 (j 33 (r u1644) z) z) (j 21 (j 33 z (r u1645)) (j 33 (r u1646) (r u1647)))))) (j 33 (j 0 z (j 10 z (j 21 (j 27 (r u1648) z) (j 27 z (r u1649))))) o)) (by decide +kernel)
private theorem u1651 : ¬P 16207938592 404883457 :=
  win 133120 (j 10 z (j 16 (j 21 z (j 0 z (j 27 (j 28 z (r u1638)) (j 28 (r u1643) (r u1650))))) o)) (by decide +kernel)
private theorem u1652 : ¬P 7617940512 8726319105 :=
  win 69633 (j 15 z (j 5 z (j 11 z o))) (by decide +kernel)
private theorem u1653 : ¬P 16207875104 404819969 :=
  win 69633 (j 15 z (j 5 z (j 11 z o))) (by decide +kernel)
private theorem u1654 : ¬P 7618006048 8726384641 :=
  win 4097 (j 11 (j 5 (j 17 (j 21 (j 27 (j 33 (r u812) z) (j 33 z (r u649))) (j 27 (j 33 (r u1632) z) (j 33 (r u1634) (r u668)))) z) z) (j 5 (j 21 z (j 17 z (j 27 (j 33 (r u1633) z) (j 33 (r u1635) (r u1636))))) o)) (by decide +kernel)
private theorem u1655 : P 16207940640 404885505 :=
  lose (j 21 (j 17 (j 0 (j 12 (j 27 (j 28 z (r u627)) (j 28 (r u628) (r u629))) (j 27 (j 28 z (r u1611)) (j 28 (r u1612) (r u1613)))) (j 12 (j 27 (j 28 z (r u1614)) (j 28 (r u1615) (r u1616))) (j 27 (j 28 z (r u1617)) (j 28 (r u1618) (r u1619))))) z) (j 27 (j 28 z (j 0 (j 12 (j 17 (r u639) (r u640)) (j 17 (r u1620) (r u1621))) (j 12 (j 17 (r u1622) (r u1623)) (j 17 (r u1624) (r u1625))))) (j 0 (j 12 (j 17 (j 28 (r u792) (r u793)) (j 28 (r u804) (r u806))) (j 17 (j 28 (r u1626) (r u1627)) (j 28 (r u1628) (r u1629)))) (j 12 (j 17 (j 28 (r u1630) (r u1631)) (j 28 (r u1637) (r u1651))) (j 17 (j 28 (r u1652) (r u1653)) (j 28 (r u1654) o)))))) (by decide +kernel)
private theorem u1656 : ¬P 523014013952 8726317088 :=
  win 65536 (j 15 z o) (by decide +kernel)
private theorem u1657 : ¬P 531603948544 404817952 :=
  win 65536 (j 15 z o) (by decide +kernel)
private theorem u1658 : ¬P 241591943168 281355027456 :=
  win 2181038080 (j 36 z (j 30 z o)) (by decide +kernel)
private theorem u1659 : ¬P 516469850112 15067055104 :=
  win 4294967296 (j 37 z o) (by decide +kernel)
private theorem u1660 : ¬P 520764817408 10906305536 :=
  win 10905190400 (j 36 z (j 30 z (j 32 z (j 38 z o)))) (by decide +kernel)
private theorem u1661 : ¬P 523014079488 8726382624 :=
  win 2230304 (j 20 z (j 10 z (j 16 z (j 26 (j 33 (j 27 (r u1658) z) (j 27 (r u1659) (r u1660))) o)))) (by decide +kernel)
private theorem u1662 : ¬P 35433512960 70901629952 :=
  win 2181038080 (j 30 z o) (by decide +kernel)
private theorem u1663 : ¬P 35467067392 70935184384 :=
  win 2147483648 (j 30 z o) (by decide +kernel)
private theorem u1664 : ¬P 37614551040 73082668032 :=
  win 73081552896 (j 25 z (j 31 z (j 35 z o))) (by decide +kernel)
private theorem u1665 : ¬P 243772981248 279241098240 :=
  win 274877906944 (j 37 (j 20 z (j 10 z (j 16 z (j 26 (j 32 (r u1662) z) (j 32 (r u1663) (r u1664)))))) o) (by decide +kernel)
private theorem u1666 : ¬P 531604014080 404883488 :=
  win 270665760 (j 20 z (j 10 z (j 16 z (j 26 (j 33 (j 27 (r u1658) z) (j 27 (r u1659) (r u1660))) (j 33 (j 27 (r u1665) z) o))))) (by decide +kernel)
private theorem u1667 : ¬P 523014016000 8726319136 :=
  win 32 (j 10 z o) (by decide +kernel)
private theorem u1668 : ¬P 531603950592 404820000 :=
  win 32 (j 10 z o) (by decide +kernel)
private theorem u1669 : ¬P 523014081536 8726384672 :=
  win 131104 (j 10 z (j 16 z o)) (by decide +kernel)
private theorem u1670 : ¬P 531604016128 404885536 :=
  win 131104 (j 10 z (j 16 z o)) (by decide +kernel)
private theorem u1671 : ¬P 523014013984 8726317057 :=
  win 2048 (j 10 z o) (by decide +kernel)
private theorem u1672 : ¬P 531603948576 404817921 :=
  win 2048 (j 10 z o) (by decide +kernel)
private theorem u1673 : ¬P 241591943200 281355027457 :=
  win 2181038080 (j 36 z (j 30 z o)) (by decide +kernel)
private theorem u1674 : ¬P 516469850144 15067055105 :=
  win 4294967296 (j 37 z o) (by decide +kernel)
private theorem u1675 : ¬P 520764817440 10906305537 :=
  win 10905190400 (j 36 z (j 30 z (j 32 z (j 38 z o)))) (by decide +kernel)
private theorem u1676 : ¬P 523014079520 8726382593 :=
  win 2230272 (j 10 z (j 20 z (j 16 z (j 26 (j 0 z (j 33 (j 27 (r u1673) z) (j 27 (r u1674) (r u1675)))) o)))) (by decide +kernel)
private theorem u1677 : ¬P 35433512992 70901629953 :=
  win 2181038080 (j 30 z o) (by decide +kernel)
private theorem u1678 : ¬P 35467067424 70935184385 :=
  win 2147483648 (j 30 z o) (by decide +kernel)
private theorem u1679 : ¬P 37614551072 73082668033 :=
  win 73081552896 (j 25 z (j 31 z (j 35 z o))) (by decide +kernel)
private theorem u1680 : ¬P 243772981280 279241098241 :=
  win 274877906944 (j 37 (j 10 z (j 20 z (j 0 z (j 16 z (j 26 (j 32 (r u1677) z) (j 32 (r u1678) (r u1679))))))) o) (by decide +kernel)
private theorem u1681 : ¬P 531604014112 404883457 :=
  win 270665728 (j 10 z (j 20 z (j 16 z (j 26 (j 0 z (j 33 (j 27 (r u1673) z) (j 27 (r u1674) (r u1675)))) (j 33 (j 0 z (j 27 (r u1680) z)) o))))) (by decide +kernel)
private theorem u1682 : ¬P 523014016032 8726319105 :=
  win 69633 (j 15 z (j 5 z (j 11 z o))) (by decide +kernel)
private theorem u1683 : ¬P 531603950624 404819969 :=
  win 69633 (j 15 z (j 5 z (j 11 z o))) (by decide +kernel)
private theorem u1684 : ¬P 379030897664 148211042336 :=
  win 1114112 (j 15 z o) (by decide +kernel)
private theorem u1685 : ¬P 241591944192 281355028512 :=
  win 1114112 (j 15 z o) (by decide +kernel)
private theorem u1686 : ¬P 516469851136 15067056160 :=
  win 1114112 (j 15 z o) (by decide +kernel)
private theorem u1687 : ¬P 379030899712 148211044384 :=
  win 1118208 (j 11 z (j 15 z o)) (by decide +kernel)
private theorem u1688 : ¬P 241591946240 281355030560 :=
  win 1118208 (j 11 z (j 15 z o)) (by decide +kernel)
private theorem u1689 : ¬P 516469853184 15067058208 :=
  win 1118208 (j 11 z (j 15 z o)) (by decide +kernel)
private theorem u1690 : ¬P 379030897696 148211042305 :=
  win 1114113 (j 5 z (j 15 z o)) (by decide +kernel)
private theorem u1691 : ¬P 241591944224 281355028481 :=
  win 1114113 (j 5 z (j 15 z o)) (by decide +kernel)
private theorem u1692 : ¬P 516469851168 15067056129 :=
  win 1114113 (j 5 z (j 15 z o)) (by decide +kernel)
private theorem u1693 : ¬P 379030899744 148211044353 :=
  win 1118209 (j 5 z (j 11 z (j 15 z o))) (by decide +kernel)
private theorem u1694 : ¬P 241591946272 281355030529 :=
  win 1118209 (j 5 z (j 11 z (j 15 z o))) (by decide +kernel)
private theorem u1695 : ¬P 516469853216 15067058177 :=
  win 1118209 (j 5 z (j 11 z (j 15 z o))) (by decide +kernel)
private theorem u1696 : ¬P 379031946240 148212090912 :=
  win 2099232 (j 10 z (j 20 z o)) (by decide +kernel)
private theorem u1697 : ¬P 241592992768 281356077088 :=
  win 2099232 (j 10 z (j 20 z o)) (by decide +kernel)
private theorem u1698 : ¬P 516470899712 15068104736 :=
  win 2099232 (j 10 z (j 20 z o)) (by decide +kernel)
private theorem u1699 : ¬P 379032011776 148212156448 :=
  win 2230304 (j 10 z (j 16 z (j 20 z o))) (by decide +kernel)
private theorem u1700 : ¬P 241593058304 281356142624 :=
  win 2230304 (j 10 z (j 16 z (j 20 z o))) (by decide +kernel)
private theorem u1701 : ¬P 516470965248 15068170272 :=
  win 2230304 (j 10 z (j 16 z (j 20 z o))) (by decide +kernel)
private theorem u1702 : ¬P 379031948288 148212092960 :=
  win 32 (j 10 z o) (by decide +kernel)
private theorem u1703 : ¬P 241592994816 281356079136 :=
  win 32 (j 10 z o) (by decide +kernel)
private theorem u1704 : ¬P 516470901760 15068106784 :=
  win 4294967296 (j 37 z o) (by decide +kernel)
private theorem u1705 : ¬P 379032013824 148212158496 :=
  win 131104 (j 10 z (j 16 z o)) (by decide +kernel)
private theorem u1706 : ¬P 241593060352 281356144672 :=
  win 131104 (j 10 z (j 16 z o)) (by decide +kernel)
private theorem u1707 : ¬P 516470967296 15068172320 :=
  win 4294967296 (j 37 z o) (by decide +kernel)
private theorem u1708 : ¬P 379031946272 148212090881 :=
  win 65536 (j 15 z o) (by decide +kernel)
private theorem u1709 : ¬P 241592992800 281356077057 :=
  win 65536 (j 15 z o) (by decide +kernel)
private theorem u1710 : ¬P 516470899744 15068104705 :=
  win 4294967296 (j 37 z o) (by decide +kernel)
private theorem u1711 : ¬P 379032011808 148212156417 :=
  win 2230272 (j 10 z (j 16 z (j 20 z o))) (by decide +kernel)
private theorem u1712 : ¬P 241593058336 281356142593 :=
  win 2230272 (j 10 z (j 16 z (j 20 z o))) (by decide +kernel)
private theorem u1713 : ¬P 516470965280 15068170241 :=
  win 4294967296 (j 37 z o) (by decide +kernel)
private theorem u1714 : ¬P 379031948320 148212092929 :=
  win 69633 (j 15 z (j 5 z (j 11 z o))) (by decide +kernel)
private theorem u1715 : ¬P 241592994848 281356079105 :=
  win 69633 (j 15 z (j 5 z (j 11 z o))) (by decide +kernel)
private theorem u1716 : ¬P 516470901792 15068106753 :=
  win 4294967296 (j 37 z o) (by decide +kernel)
private theorem u1717 : ¬P 379032013856 148212158465 :=
  win 2147483648 (j 30 z (j 36 z o)) (by decide +kernel)
private theorem u1718 : ¬P 241593060384 281356144641 :=
  win 2147483648 (j 36 z (j 30 z o)) (by decide +kernel)
private theorem u1719 : ¬P 516470967328 15068172289 :=
  win 4294967296 (j 37 z o) (by decide +kernel)
private theorem u1720 : ¬P 379064452096 148244596768 :=
  win 2080 (j 10 z o) (by decide +kernel)
private theorem u1721 : ¬P 379064454144 148244598816 :=
  win 32 (j 10 z o) (by decide +kernel)
private theorem u1722 : ¬P 379064452128 148244596737 :=
  win 2048 (j 10 z o) (by decide +kernel)
private theorem u1723 : ¬P 379064454176 148244598785 :=
  win 69633 (j 5 z (j 11 z (j 15 z o))) (by decide +kernel)
private theorem u1724 : ¬P 379065500672 148245645344 :=
  win 2099232 (j 20 z (j 10 z o)) (by decide +kernel)
private theorem u1725 : ¬P 379065566208 148245710880 :=
  win 2230304 (j 20 z (j 10 z (j 16 z o))) (by decide +kernel)
private theorem u1726 : ¬P 379065502720 148245647392 :=
  win 32 (j 10 z o) (by decide +kernel)
private theorem u1727 : ¬P 379065568256 148245712928 :=
  win 131104 (j 10 z (j 16 z o)) (by decide +kernel)
private theorem u1728 : ¬P 379065500704 148245645313 :=
  win 2048 (j 10 z o) (by decide +kernel)
private theorem u1729 : ¬P 379065566240 148245710849 :=
  win 2230272 (j 10 z (j 20 z (j 16 z o))) (by decide +kernel)
private theorem u1730 : ¬P 379065502752 148245647361 :=
  win 69633 (j 15 z (j 5 z (j 11 z o))) (by decide +kernel)
private theorem u1731 : ¬P 379065568288 148245712897 :=
  win 2147483648 (j 30 z (j 36 z o)) (by decide +kernel)
private theorem u1732 : ¬P 523014081568 8726384641 :=
  win 134217728 (j 26 (j 21 (j 17 (j 0 (j 12 (j 32 (j 33 z (r u1684)) (j 33 (r u1685) (r u1686))) (j 32 (j 33 z (r u1687)) (j 33 (r u1688) (r u1689)))) (j 12 (j 32 (j 33 z (r u1690)) (j 33 (r u1691) (r u1692))) (j 32 (j 33 z (r u1693)) (j 33 (r u1694) (r u1695))))) z) (j 0 (j 12 (j 17 (j 32 (j 33 z (r u1696)) (j 33 (r u1697) (r u1698))) (j 32 (j 33 z (r u1699)) (j 33 (r u1700) (r u1701)))) (j 17 (j 32 (j 33 z (r u1702)) (j 33 (r u1703) (r u1704))) (j 32 (j 33 z (r u1705)) (j 33 (r u1706) (r u1707))))) (j 12 (j 17 (j 32 (j 33 z (r u1708)) (j 33 (r u1709) (r u1710))) (j 32 (j 33 z (r u1711)) (j 33 (r u1712) (r u1713)))) (j 17 (j 32 (j 33 z (r u1714)) (j 33 (r u1715) (r u1716))) (j 32 (j 33 z (r u1717)) (j 33 (r u1718) (r u1719))))))) (j 32 (j 33 z (j 21 (j 17 (j 0 (j 12 (r u1720) (r u1721)) (j 12 (r u1722) (r u1723))) z) (j 0 (j 12 (j 17 (r u1724) (r u1725)) (j 17 (r u1726) (r u1727))) (j 12 (j 17 (r u1728) (r u1729)) (j 17 (r u1730) (r u1731)))))) o)) (by decide +kernel)
private theorem u1733 : ¬P 243772982272 279241099296 :=
  win 2080 (j 10 z o) (by decide +kernel)
private theorem u1734 : ¬P 243772984320 279241101344 :=
  win 32 (j 10 z o) (by decide +kernel)
private theorem u1735 : ¬P 243772982304 279241099265 :=
  win 2048 (j 10 z o) (by decide +kernel)
private theorem u1736 : ¬P 243772984352 279241101313 :=
  win 69633 (j 5 z (j 11 z (j 15 z o))) (by decide +kernel)
private theorem u1737 : ¬P 243774030848 279242147872 :=
  win 2099232 (j 20 z (j 10 z o)) (by decide +kernel)
private theorem u1738 : ¬P 243841139712 279309256736 :=
  win 65536 (j 15 z o) (by decide +kernel)
private theorem u1739 : ¬P 243774096384 279242213408 :=
  win 2230304 (j 20 z (j 10 z (j 16 z o))) (by decide +kernel)
private theorem u1740 : ¬P 104152989696 139621106688 :=
  win 139619991552 (j 30 z (j 36 z o)) (by decide +kernel)
private theorem u1741 : ¬P 243841205248 279309322272 :=
  win 136448032 (j 20 z (j 10 z (j 16 z (j 26 (j 32 (j 38 (r u1740) z) (j 38 z (r u1658))) o)))) (by decide +kernel)
private theorem u1742 : ¬P 243774032896 279242149920 :=
  win 32 (j 10 z o) (by decide +kernel)
private theorem u1743 : ¬P 243841141760 279309258784 :=
  win 32 (j 10 z o) (by decide +kernel)
private theorem u1744 : ¬P 243774098432 279242215456 :=
  win 131104 (j 10 z (j 16 z o)) (by decide +kernel)
private theorem u1745 : ¬P 243841207296 279309324320 :=
  win 131104 (j 10 z (j 16 z o)) (by decide +kernel)
private theorem u1746 : ¬P 243774030880 279242147841 :=
  win 2048 (j 10 z o) (by decide +kernel)
private theorem u1747 : ¬P 243841139744 279309256705 :=
  win 2048 (j 10 z o) (by decide +kernel)
private theorem u1748 : ¬P 243774096416 279242213377 :=
  win 2230272 (j 10 z (j 20 z (j 16 z o))) (by decide +kernel)
private theorem u1749 : ¬P 104152989728 139621106689 :=
  win 139619991552 (j 30 z (j 36 z o)) (by decide +kernel)
private theorem u1750 : ¬P 243841205280 279309322241 :=
  win 136448000 (j 10 z (j 20 z (j 16 z (j 26 (j 0 z (j 32 (j 38 (r u1749) z) (j 38 z (r u1673)))) o)))) (by decide +kernel)
private theorem u1751 : ¬P 243774032928 279242149889 :=
  win 69633 (j 15 z (j 5 z (j 11 z o))) (by decide +kernel)
private theorem u1752 : ¬P 243841141792 279309258753 :=
  win 69633 (j 15 z (j 5 z (j 11 z o))) (by decide +kernel)
private theorem u1753 : ¬P 35433513984 70901631008 :=
  win 2182152192 (j 15 z (j 30 z o)) (by decide +kernel)
private theorem u1754 : ¬P 35433516032 70901633056 :=
  win 2182156288 (j 11 z (j 15 z (j 30 z o))) (by decide +kernel)
private theorem u1755 : ¬P 35433514016 70901630977 :=
  win 2182152193 (j 5 z (j 15 z (j 30 z o))) (by decide +kernel)
private theorem u1756 : ¬P 35433516064 70901633025 :=
  win 2182156289 (j 5 z (j 11 z (j 15 z (j 30 z o)))) (by decide +kernel)
private theorem u1757 : ¬P 35467068416 70935185440 :=
  win 2080 (j 10 z o) (by decide +kernel)
private theorem u1758 : ¬P 37614552064 73082669088 :=
  win 2080 (j 10 z o) (by decide +kernel)
private theorem u1759 : ¬P 35467070464 70935187488 :=
  win 68787703808 (j 11 z (j 15 z (j 25 z (j 35 z o)))) (by decide +kernel)
private theorem u1760 : ¬P 37614554112 73082671136 :=
  win 73082671104 (j 11 z (j 15 z (j 25 z (j 31 z (j 35 z o))))) (by decide +kernel)
private theorem u1761 : ¬P 35467068448 70935185409 :=
  win 68787699713 (j 5 z (j 15 z (j 25 z (j 35 z o)))) (by decide +kernel)
private theorem u1762 : ¬P 37614552096 73082669057 :=
  win 73082667009 (j 5 z (j 15 z (j 25 z (j 31 z (j 35 z o))))) (by decide +kernel)
private theorem u1763 : ¬P 35467070496 70935187457 :=
  win 68787703809 (j 5 z (j 11 z (j 15 z (j 25 z (j 35 z o))))) (by decide +kernel)
private theorem u1764 : ¬P 37614554144 73082671105 :=
  win 73082671105 (j 5 z (j 11 z (j 15 z (j 25 z (j 31 z (j 35 z o)))))) (by decide +kernel)
private theorem u1765 : ¬P 35434562560 70902679584 :=
  win 2183137312 (j 10 z (j 20 z (j 30 z o))) (by decide +kernel)
private theorem u1766 : ¬P 35434628096 70902745120 :=
  win 2183268384 (j 10 z (j 16 z (j 20 z (j 30 z o)))) (by decide +kernel)
private theorem u1767 : ¬P 35434564608 70902681632 :=
  win 2183135264 (j 10 z (j 20 z (j 30 z o))) (by decide +kernel)
private theorem u1768 : ¬P 35434630144 70902747168 :=
  win 2183266336 (j 10 z (j 16 z (j 20 z (j 30 z o)))) (by decide +kernel)
private theorem u1769 : ¬P 35434562592 70902679553 :=
  win 2183137280 (j 10 z (j 20 z (j 30 z o))) (by decide +kernel)
private theorem u1770 : ¬P 35434628128 70902745089 :=
  win 2183268352 (j 10 z (j 16 z (j 20 z (j 30 z o)))) (by decide +kernel)
private theorem u1771 : ¬P 35434564640 70902681601 :=
  win 68719476736 (j 35 z o) (by decide +kernel)
private theorem u1772 : ¬P 35434630176 70902747137 :=
  win 68719476736 (j 35 z o) (by decide +kernel)
private theorem u1773 : ¬P 35468116992 70936234016 :=
  win 2099232 (j 20 z (j 10 z o)) (by decide +kernel)
private theorem u1774 : ¬P 37615600640 73083717664 :=
  win 2099232 (j 20 z (j 10 z o)) (by decide +kernel)
private theorem u1775 : ¬P 35468182528 70936299552 :=
  win 2230304 (j 20 z (j 10 z (j 16 z o))) (by decide +kernel)
private theorem u1776 : ¬P 37615666176 73083783200 :=
  win 2230304 (j 20 z (j 10 z (j 16 z o))) (by decide +kernel)
private theorem u1777 : ¬P 35468119040 70936236064 :=
  win 2147483648 (j 30 z o) (by decide +kernel)
private theorem u1778 : ¬P 37615602688 73083719712 :=
  win 32 (j 10 z o) (by decide +kernel)
private theorem u1779 : ¬P 35468184576 70936301600 :=
  win 2147483648 (j 30 z o) (by decide +kernel)
private theorem u1780 : ¬P 37615668224 73083785248 :=
  win 131104 (j 10 z (j 16 z o)) (by decide +kernel)
private theorem u1781 : ¬P 35468117024 70936233985 :=
  win 2147483648 (j 30 z o) (by decide +kernel)
private theorem u1782 : ¬P 37615600672 73083717633 :=
  win 2048 (j 10 z o) (by decide +kernel)
private theorem u1783 : ¬P 35468182560 70936299521 :=
  win 2147483648 (j 30 z o) (by decide +kernel)
private theorem u1784 : ¬P 37615666208 73083783169 :=
  win 73081552896 (j 25 z (j 31 z (j 35 z o))) (by decide +kernel)
private theorem u1785 : ¬P 35468119072 70936236033 :=
  win 2147483648 (j 30 z o) (by decide +kernel)
private theorem u1786 : ¬P 37615602720 73083719681 :=
  win 73081552896 (j 25 z (j 31 z (j 35 z o))) (by decide +kernel)
private theorem u1787 : ¬P 35468184608 70936301569 :=
  win 2147483648 (j 30 z o) (by decide +kernel)
private theorem u1788 : ¬P 37615668256 73083785217 :=
  win 73081552896 (j 25 z (j 31 z (j 35 z o))) (by decide +kernel)
private theorem u1789 : ¬P 243774098464 279242215425 :=
  win 274877906944 (j 37 (j 21 (j 17 (j 26 (j 32 (j 0 (j 12 (r u1753) (r u1754)) (j 12 (r u1755) (r u1756))) z) (j 0 (j 12 (j 32 (r u1757) (r u1758)) (j 32 (r u1759) (r u1760))) (j 12 (j 32 (r u1761) (r u1762)) (j 32 (r u1763) (r u1764))))) z) (j 26 (j 32 (j 0 (j 12 (j 17 (r u1765) (r u1766)) (j 17 (r u1767) (r u1768))) (j 12 (j 17 (r u1769) (r u1770)) (j 17 (r u1771) (r u1772)))) z) (j 0 (j 12 (j 17 (j 32 (r u1773) (r u1774)) (j 32 (r u1775) (r u1776))) (j 17 (j 32 (r u1777) (r u1778)) (j 32 (r u1779) (r u1780)))) (j 12 (j 17 (j 32 (r u1781) (r u1782)) (j 32 (r u1783) (r u1784))) (j 17 (j 32 (r u1785) (r u1786)) (j 32 (r u1787) (r u1788))))))) o) (by decide +kernel)
private theorem u1790 : ¬P 104152990720 139621107744 :=
  win 139621105664 (j 15 z (j 30 z (j 36 z o))) (by decide +kernel)
private theorem u1791 : ¬P 104152992768 139621109792 :=
  win 139621109760 (j 11 z (j 15 z (j 30 z (j 36 z o)))) (by decide +kernel)
private theorem u1792 : ¬P 104152990752 139621107713 :=
  win 139621105665 (j 5 z (j 15 z (j 30 z (j 36 z o)))) (by decide +kernel)
private theorem u1793 : ¬P 104152992800 139621109761 :=
  win 139621109761 (j 5 z (j 11 z (j 15 z (j 30 z (j 36 z o))))) (by decide +kernel)
private theorem u1794 : ¬P 104154039296 139622156320 :=
  win 139622090784 (j 10 z (j 20 z (j 30 z (j 36 z o)))) (by decide +kernel)
private theorem u1795 : ¬P 104154104832 139622221856 :=
  win 139622221856 (j 10 z (j 16 z (j 20 z (j 30 z (j 36 z o))))) (by decide +kernel)
private theorem u1796 : ¬P 104154041344 139622158368 :=
  win 139622088736 (j 10 z (j 20 z (j 30 z (j 36 z o)))) (by decide +kernel)
private theorem u1797 : ¬P 104154106880 139622223904 :=
  win 139622219808 (j 10 z (j 16 z (j 20 z (j 30 z (j 36 z o))))) (by decide +kernel)
private theorem u1798 : ¬P 104154039328 139622156289 :=
  win 139622090752 (j 10 z (j 20 z (j 30 z (j 36 z o)))) (by decide +kernel)
private theorem u1799 : ¬P 104154104864 139622221825 :=
  win 139622221824 (j 10 z (j 16 z (j 20 z (j 30 z (j 36 z o))))) (by decide +kernel)
private theorem u1800 : ¬P 104154041376 139622158337 :=
  win 139586437120 (j 30 z (j 36 z o)) (by decide +kernel)
private theorem u1801 : ¬P 104154106912 139622223873 :=
  win 139586437120 (j 30 z (j 36 z o)) (by decide +kernel)
private theorem u1802 : ¬P 243841207328 279309324289 :=
  win 134217728 (j 26 (j 21 (j 17 (j 0 (j 12 (j 32 (j 38 (r u1790) z) (j 38 z (r u1685))) (j 32 (j 38 (r u1791) z) (j 38 z (r u1688)))) (j 12 (j 32 (j 38 (r u1792) z) (j 38 z (r u1691))) (j 32 (j 38 (r u1793) z) (j 38 z (r u1694))))) z) (j 0 (j 12 (j 17 (j 32 (j 38 (r u1794) z) (j 38 z (r u1697))) (j 32 (j 38 (r u1795) z) (j 38 z (r u1700)))) (j 17 (j 32 (j 38 (r u1796) z) (j 38 z (r u1703))) (j 32 (j 38 (r u1797) z) (j 38 z (r u1706))))) (j 12 (j 17 (j 32 (j 38 (r u1798) z) (j 38 z (r u1709))) (j 32 (j 38 (r u1799) z) (j 38 z (r u1712)))) (j 17 (j 32 (j 38 (r u1800) z) (j 38 z (r u1715))) (j 32 (j 38 (r u1801) z) (j 38 z (r u1718))))))) o) (by decide +kernel)
private theorem u1803 : ¬P 531604016160 404885505 :=
  win 268435456 (j 33 (j 21 (j 17 (j 27 (j 0 (j 12 (r u1733) (r u1734)) (j 12 (r u1735) (r u1736))) z) z) (j 0 (j 12 (j 17 (j 27 (r u1737) (r u1738)) (j 27 (r u1739) (r u1741))) (j 17 (j 27 (r u1742) (r u1743)) (j 27 (r u1744) (r u1745)))) (j 12 (j 17 (j 27 (r u1746) (r u1747)) (j 27 (r u1748) (r u1750))) (j 17 (j 27 (r u1751) (r u1752)) (j 27 (r u1789) (r u1802)))))) o) (by decide +kernel)
private theorem u1804 : ¬P 35433481216 70900549664 :=
  win 2181038080 (j 30 z o) (by decide +kernel)
private theorem u1805 : ¬P 37580964864 73115142176 :=
  win 73081552896 (j 31 z (j 35 z o)) (by decide +kernel)
private theorem u1806 : ¬P 35467035648 70935152672 :=
  win 68787634176 (j 25 z (j 35 z o)) (by decide +kernel)
private theorem u1807 : ¬P 37614519296 73082636320 :=
  win 73082601472 (j 25 z (j 31 z (j 35 z o))) (by decide +kernel)
private theorem u1808 : ¬P 243772949504 279241066528 :=
  win 274877906944 (j 37 (j 5 z (j 11 z (j 15 z (j 26 (j 20 (j 32 (r u1804) z) z) (j 20 (j 32 z (r u1805)) (j 32 (r u1806) (r u1807))))))) o) (by decide +kernel)
private theorem u1809 : ¬P 103079216128 140660213792 :=
  win 139586437120 (j 36 z o) (by decide +kernel)
private theorem u1810 : ¬P 240518169600 282394134560 :=
  win 280246616064 (j 35 z (j 37 z o)) (by decide +kernel)
private theorem u1811 : ¬P 105226699776 142874806304 :=
  win 5435817984 (j 31 z (j 35 z o)) (by decide +kernel)
private theorem u1812 : ¬P 242665653248 280313759776 :=
  win 280313724928 (j 31 z (j 35 z (j 37 z o))) (by decide +kernel)
private theorem u1813 : ¬P 104152957952 139620026400 :=
  win 139619991552 (j 30 z (j 36 z o)) (by decide +kernel)
private theorem u1814 : ¬P 106300441600 141834618912 :=
  win 137472507904 (j 30 z (j 36 z o)) (by decide +kernel)
private theorem u1815 : ¬P 518650856448 12953094176 :=
  win 8590983168 (j 25 (j 5 z (j 11 z (j 15 z (j 32 (j 26 (j 38 (r u1809) z) z) (j 26 (j 38 z (r u1810)) (j 38 (r u1811) (r u1812))))))) (j 38 (j 5 z (j 11 z (j 15 z (j 26 (j 32 (r u1813) z) (j 32 z (r u1814)))))) o)) (by decide +kernel)
private theorem u1816 : ¬P 522945823744 8792344608 :=
  win 8725200896 (j 32 (j 5 z (j 11 z (j 15 z (j 26 (j 38 (j 25 (r u1809) (r u1813)) z) z)))) (j 25 (j 5 z (j 11 z (j 15 z (j 26 (j 38 z (r u1810)) (j 38 (r u1811) (r u1812)))))) (j 38 (j 5 z (j 11 z (j 15 z (j 26 z (r u1814))))) o))) (by decide +kernel)
private theorem u1817 : ¬P 523016111104 8728414240 :=
  win 4259840 (j 15 z (j 21 (j 5 z (j 11 z (j 33 (j 27 (r u1808) z) (j 27 (r u1815) (r u1816))))) o)) (by decide +kernel)
private theorem u1818 : ¬P 379031945216 148212089856 :=
  win 66560 (j 15 z o) (by decide +kernel)
private theorem u1819 : ¬P 241592991744 281356076032 :=
  win 66560 (j 15 z o) (by decide +kernel)
private theorem u1820 : ¬P 516470898688 15068103680 :=
  win 66560 (j 15 z o) (by decide +kernel)
private theorem u1821 : ¬P 379032010752 148212157440 :=
  win 2230272 (j 16 z (j 20 z o)) (by decide +kernel)
private theorem u1822 : ¬P 241593057280 281356143616 :=
  win 2230272 (j 16 z (j 20 z o)) (by decide +kernel)
private theorem u1823 : ¬P 516470964224 15068171264 :=
  win 2230272 (j 16 z (j 20 z o)) (by decide +kernel)
private theorem u1824 : ¬P 379065499648 148245644288 :=
  win 67175424 (j 25 z (j 15 z o)) (by decide +kernel)
private theorem u1825 : ¬P 379067596800 148247741440 :=
  win 71369728 (j 25 z (j 15 z (j 21 z o))) (by decide +kernel)
private theorem u1826 : ¬P 379065565184 148245711872 :=
  win 2230272 (j 20 z (j 16 z o)) (by decide +kernel)
private theorem u1827 : ¬P 379067662336 148247809024 :=
  win 4195328 (j 15 z (j 21 z o)) (by decide +kernel)
private theorem u1828 : ¬P 379067597824 148247742496 :=
  win 71368704 (j 15 z (j 25 z (j 21 z o))) (by decide +kernel)
private theorem u1829 : ¬P 379067663360 148247808032 :=
  win 2147483648 (j 30 z (j 36 z o)) (by decide +kernel)
private theorem u1830 : ¬P 523016176640 8728479776 :=
  win 134217728 (j 26 (j 22 (j 11 (j 5 (j 17 (j 32 (j 33 z (r u1818)) (j 33 (r u1819) (r u1820))) z) z) (j 5 (j 17 z (j 32 (j 33 z (r u1821)) (j 33 (r u1822) (r u1823)))) (j 17 (j 32 (j 33 z (r u1696)) (j 33 (r u1697) (r u1698))) (j 32 (j 33 z (r u1699)) (j 33 (r u1700) (r u1701)))))) z) (j 32 (j 33 z (j 11 (j 5 (j 17 (j 22 (r u1824) (r u1825)) z) z) (j 5 (j 17 z (j 22 (r u1826) (r u1827))) (j 17 (j 22 (r u1724) (r u1828)) (j 22 (r u1725) (r u1829)))))) o)) (by decide +kernel)
private theorem u1831 : ¬P 523016113152 8728416288 :=
  win 32 (j 10 z o) (by decide +kernel)
private theorem u1832 : ¬P 523016178688 8728481824 :=
  win 131104 (j 16 z (j 10 z o)) (by decide +kernel)
private theorem u1833 : ¬P 523016111136 8728414209 :=
  win 2048 (j 10 z o) (by decide +kernel)
private theorem u1834 : ¬P 243774029824 279242146816 :=
  win 2097152 (j 20 z o) (by decide +kernel)
private theorem u1835 : ¬P 518651936768 12954174464 :=
  win 2097152 (j 20 z o) (by decide +kernel)
private theorem u1836 : ¬P 35434528768 70902644736 :=
  win 68719476736 (j 35 z o) (by decide +kernel)
private theorem u1837 : ¬P 35434561536 70902678528 :=
  win 66560 (j 15 z o) (by decide +kernel)
private theorem u1838 : ¬P 35468083200 70936199168 :=
  win 2149613568 (j 30 z (j 20 z o)) (by decide +kernel)
private theorem u1839 : ¬P 37615566848 73083682816 :=
  win 73081552896 (j 25 z (j 31 z (j 35 z o))) (by decide +kernel)
private theorem u1840 : ¬P 35470180352 70938361856 :=
  win 71368704 (j 25 z (j 21 z o)) (by decide +kernel)
private theorem u1841 : ¬P 37617664000 73085845504 :=
  win 73085812736 (j 25 z (j 21 z (j 31 z (j 35 z o)))) (by decide +kernel)
private theorem u1842 : ¬P 35468115968 70936232960 :=
  win 67175424 (j 25 z (j 15 z o)) (by decide +kernel)
private theorem u1843 : ¬P 37615599616 73083716608 :=
  win 73081619456 (j 25 z (j 15 z (j 31 z (j 35 z o)))) (by decide +kernel)
private theorem u1844 : ¬P 35470213120 70938330112 :=
  win 71369728 (j 25 z (j 15 z (j 21 z o))) (by decide +kernel)
private theorem u1845 : ¬P 37617696768 73085813760 :=
  win 73085813760 (j 25 z (j 15 z (j 21 z (j 31 z (j 35 z o))))) (by decide +kernel)
private theorem u1846 : ¬P 243776126976 279244243968 :=
  win 274877906944 (j 37 (j 26 (j 22 (j 32 (j 10 (j 16 (r u1836) z) (j 16 z (r u1837))) z) z) (j 16 (j 10 (j 22 (j 32 (r u1838) (r u1839)) z) z) (j 10 (j 22 z (j 32 (r u1840) (r u1841))) (j 22 (j 32 (r u1842) (r u1843)) (j 32 (r u1844) (r u1845)))))) o) (by decide +kernel)
private theorem u1847 : ¬P 379064418304 148244529152 :=
  win 2147483648 (j 30 z (j 36 z o)) (by decide +kernel)
private theorem u1848 : ¬P 103079215104 140660178944 :=
  win 139586437120 (j 36 z o) (by decide +kernel)
private theorem u1849 : ¬P 240518168576 282394099712 :=
  win 2147483648 (j 36 z o) (by decide +kernel)
private theorem u1850 : ¬P 105226698752 142874771456 :=
  win 137438953472 (j 36 z o) (by decide +kernel)
private theorem u1851 : ¬P 242665652224 280313724928 :=
  win 280313724928 (j 31 z (j 35 z (j 37 z o))) (by decide +kernel)
private theorem u1852 : ¬P 243772948480 279241031680 :=
  win 1048576 (j 25 (j 32 (j 26 (j 38 (r u1848) z) z) (j 26 (j 38 z (r u1849)) (j 38 (r u1850) (r u1851)))) o) (by decide +kernel)
private theorem u1853 : ¬P 104152956928 139619991552 :=
  win 139619991552 (j 30 z (j 36 z o)) (by decide +kernel)
private theorem u1854 : ¬P 106300440576 141834584064 :=
  win 137472507904 (j 30 z (j 36 z o)) (by decide +kernel)
private theorem u1855 : ¬P 518650855424 12953059328 :=
  win 8590983168 (j 25 (j 32 (j 26 (j 38 (r u1848) z) z) (j 26 (j 38 z (r u1849)) (j 38 (r u1850) (r u1851)))) (j 38 (j 26 (j 32 (r u1853) z) (j 32 z (r u1854))) o)) (by decide +kernel)
private theorem u1856 : ¬P 518654033920 12956271616 :=
  win 4260864 (j 15 (j 26 z (j 21 (j 32 (j 33 z (r u1847)) (j 33 (r u1852) (r u1855))) z)) (j 21 z o)) (by decide +kernel)
private theorem u1857 : ¬P 243774095360 279242214400 :=
  win 2230272 (j 20 z (j 16 z o)) (by decide +kernel)
private theorem u1858 : ¬P 518652002304 12954242048 :=
  win 2230272 (j 20 z (j 16 z o)) (by decide +kernel)
private theorem u1859 : ¬P 243776192512 279244311552 :=
  win 4195328 (j 15 z (j 21 z o)) (by decide +kernel)
private theorem u1860 : ¬P 518654099456 12956339200 :=
  win 4195328 (j 15 z (j 21 z o)) (by decide +kernel)
private theorem u1861 : ¬P 243841138688 279309255680 :=
  win 136314880 (j 20 z (j 26 (j 10 z (j 16 z (j 32 (j 38 (r u1740) z) (j 38 z (r u1658))))) o)) (by decide +kernel)
private theorem u1862 : ¬P 104154005504 139622121472 :=
  win 139586437120 (j 30 z (j 36 z o)) (by decide +kernel)
private theorem u1863 : ¬P 241592958976 281356042240 :=
  win 2147483648 (j 36 z (j 30 z o)) (by decide +kernel)
private theorem u1864 : ¬P 104154038272 139622155264 :=
  win 66560 (j 15 z o) (by decide +kernel)
private theorem u1865 : ¬P 243843235840 279311352832 :=
  win 134217728 (j 26 (j 22 (j 10 (j 16 (j 32 (j 38 (r u1862) z) (j 38 z (r u1863))) z) (j 16 z (j 32 (j 38 (r u1864) z) (j 38 z (r u1819))))) z) o) (by decide +kernel)
private theorem u1866 : ¬P 243841204224 279309323264 :=
  win 1024 (j 15 z o) (by decide +kernel)
private theorem u1867 : ¬P 243843301376 279311420416 :=
  win 4195328 (j 21 z (j 15 z o)) (by decide +kernel)
private theorem u1868 : ¬P 241591910400 281353912320 :=
  win 2181038080 (j 36 z (j 30 z o)) (by decide +kernel)
private theorem u1869 : ¬P 243840057344 279310237696 :=
  win 136314880 (j 26 (j 20 (j 32 (j 38 (r u1853) z) (j 38 z (r u1868))) z) o) (by decide +kernel)
private theorem u1870 : ¬P 522945822720 8792309760 :=
  win 8725200896 (j 32 (j 26 (j 38 (j 25 (r u1848) (r u1853)) z) z) (j 25 (j 26 (j 38 z (r u1849)) (j 38 (r u1850) (r u1851))) (j 38 (j 26 z (r u1854)) o))) (by decide +kernel)
private theorem u1871 : ¬P 516469817344 15065939968 :=
  win 4294967296 (j 37 z o) (by decide +kernel)
private theorem u1872 : ¬P 520764784640 10905190400 :=
  win 10905190400 (j 36 z (j 30 z (j 32 z (j 38 z o)))) (by decide +kernel)
private theorem u1873 : ¬P 523012931584 8727298048 :=
  win 2097152 (j 26 (j 20 (j 33 (j 27 (r u1868) z) (j 27 (r u1871) (r u1872))) z) o) (by decide +kernel)
private theorem u1874 : ¬P 523014012928 8726316032 :=
  win 66560 (j 15 (j 27 (j 21 (j 33 (r u1852) (r u1855)) z) (j 33 (j 21 z (r u1869)) (j 21 (r u1870) (r u1873)))) o) (by decide +kernel)
private theorem u1875 : ¬P 523016110080 8728413184 :=
  win 4260864 (j 21 (j 15 (j 33 (j 27 (r u1852) z) (j 27 (r u1855) (r u1870))) z) (j 15 (j 27 z (j 33 (r u1869) (r u1873))) o)) (by decide +kernel)
private theorem u1876 : ¬P 523014078464 8726383616 :=
  win 1024 (j 15 z o) (by decide +kernel)
private theorem u1877 : ¬P 523016175616 8728480768 :=
  win 4195328 (j 21 z (j 15 z o)) (by decide +kernel)
private theorem u1878 : ¬P 523016176672 8728479745 :=
  win 1 (j 5 (j 27 (j 11 (j 17 (j 22 (j 33 (r u1834) (r u1835)) (j 33 (r u1846) (r u1856))) z) (j 17 z (j 22 (j 33 (r u1857) (r u1858)) (j 33 (r u1859) (r u1860))))) (j 33 (j 11 (j 17 (j 22 (r u1861) (r u1865)) z) (j 17 z (j 22 (r u1866) (r u1867)))) (j 11 (j 17 (j 22 (r u1874) (r u1875)) z) (j 17 z (j 22 (r u1876) (r u1877)))))) o) (by decide +kernel)
private theorem u1879 : ¬P 523016113184 8728416257 :=
  win 4263937 (j 15 z (j 5 z (j 11 z (j 21 (j 33 (j 27 (r u1808) z) (j 27 (r u1815) (r u1816))) o)))) (by decide +kernel)
private theorem u1880 : ¬P 518650889216 12953126944 :=
  win 2080 (j 10 z o) (by decide +kernel)
private theorem u1881 : ¬P 522945856512 8792377376 :=
  win 2080 (j 10 z o) (by decide +kernel)
private theorem u1882 : ¬P 518650891264 12953128992 :=
  win 32 (j 10 z o) (by decide +kernel)
private theorem u1883 : ¬P 522945858560 8792379424 :=
  win 32 (j 10 z o) (by decide +kernel)
private theorem u1884 : ¬P 518650889248 12953126913 :=
  win 2048 (j 10 z o) (by decide +kernel)
private theorem u1885 : ¬P 522945856544 8792377345 :=
  win 2048 (j 10 z o) (by decide +kernel)
private theorem u1886 : ¬P 518650891296 12953128961 :=
  win 69633 (j 5 z (j 11 z (j 15 z o))) (by decide +kernel)
private theorem u1887 : ¬P 522945858592 8792379393 :=
  win 69633 (j 5 z (j 11 z (j 15 z o))) (by decide +kernel)
private theorem u1888 : ¬P 523016178720 8728481793 :=
  win 4194304 (j 21 (j 17 (j 33 (j 27 (j 0 (j 12 (r u1733) (r u1734)) (j 12 (r u1735) (r u1736))) z) (j 0 (j 12 (j 27 (r u1880) (r u1881)) (j 27 (r u1882) (r u1883))) (j 12 (j 27 (r u1884) (r u1885)) (j 27 (r u1886) (r u1887))))) z) o) (by decide +kernel)
private theorem u1889 : ¬P 379031912448 148212056064 :=
  win 2147483648 (j 30 z (j 36 z o)) (by decide +kernel)
private theorem u1890 : ¬P 516470865920 15068069888 :=
  win 4294967296 (j 37 z o) (by decide +kernel)
private theorem u1891 : ¬P 379030863872 148209926144 :=
  win 2181038080 (j 30 z (j 36 z o)) (by decide +kernel)
private theorem u1892 : ¬P 379065466880 148245610496 :=
  win 2129920 (j 20 (j 31 z (j 37 z (j 33 z (j 26 (r u1891) z)))) o) (by decide +kernel)
private theorem u1893 : ¬P 523013980160 8726282240 :=
  win 134217728 (j 26 (j 15 z (j 21 z (j 32 (j 33 z (r u1889)) (j 33 (r u1863) (r u1890))))) (j 32 (j 33 z (j 15 (j 21 (r u1847) z) (j 21 z (r u1892)))) o)) (by decide +kernel)
private theorem u1894 : ¬P 35433480192 70900514816 :=
  win 68719476736 (j 35 z o) (by decide +kernel)
private theorem u1895 : ¬P 37580963840 73115107328 :=
  win 33554432 (j 30 z o) (by decide +kernel)
private theorem u1896 : ¬P 35467034624 70935117824 :=
  win 2147483648 (j 30 z o) (by decide +kernel)
private theorem u1897 : ¬P 37614518272 73082601472 :=
  win 73082601472 (j 25 z (j 31 z (j 35 z o))) (by decide +kernel)
private theorem u1898 : ¬P 243773997056 279242113024 :=
  win 274880036864 (j 20 (j 26 (j 32 (j 37 (r u1894) (r u1853)) z) (j 32 z (j 37 (r u1895) (r u1854)))) (j 37 (j 26 z (j 32 (r u1896) (r u1897))) o)) (by decide +kernel)
private theorem u1899 : ¬P 243841105920 279309221888 :=
  win 275014254592 (j 26 (j 20 (j 32 (j 37 (r u1894) (r u1853)) z) z) (j 20 (j 32 z (j 37 (r u1895) (r u1854))) (j 37 (j 32 (r u1896) (r u1897)) o))) (by decide +kernel)
private theorem u1900 : ¬P 531603914752 404783104 :=
  win 268435456 (j 33 (j 21 (j 15 (j 27 (r u1852) z) z) (j 15 (j 27 z (r u1869)) (j 27 (r u1898) (r u1899)))) o) (by decide +kernel)
private theorem u1901 : ¬P 243806502912 279342743552 :=
  win 136314880 (j 26 (j 25 (j 32 (j 38 (r u1848) z) (j 38 z (r u1849))) (j 32 (j 38 (r u1853) z) (j 38 z (r u1868)))) o) (by decide +kernel)
private theorem u1902 : ¬P 522979377152 8759803904 :=
  win 8726249472 (j 32 (j 26 (j 38 (j 25 (r u1848) (r u1853)) z) z) (j 26 (j 38 z (j 25 (r u1849) (r u1868))) (j 38 (j 25 (r u1850) (r u1854)) o))) (by decide +kernel)
private theorem u1903 : ¬P 523016077312 8728444928 :=
  win 32768 (j 20 (j 27 z (j 16 (j 22 (j 33 (r u1901) (r u1902)) z) z)) o) (by decide +kernel)
private theorem u1904 : ¬P 206158430208 315680096256 :=
  win 279172874240 (j 37 z o) (by decide +kernel)
private theorem u1905 : ¬P 481036337152 49392123904 :=
  win 4294967296 (j 37 z o) (by decide +kernel)
private theorem u1906 : ¬P 485331304448 45231374336 :=
  win 45231374336 (j 32 z (j 36 z (j 38 z o))) (by decide +kernel)
private theorem u1907 : ¬P 522912268288 8824815616 :=
  win 33554432 (j 30 (j 26 (j 33 (j 27 (r u1904) z) (j 27 (r u1905) (r u1906))) z) o) (by decide +kernel)
private theorem u1908 : ¬P 377957122048 149250113536 :=
  win 2147483648 (j 36 z o) (by decide +kernel)
private theorem u1909 : ¬P 531502202880 503316480 :=
  win 134217728 (j 32 (j 26 (j 28 (j 25 (r u1908) (r u1891)) z) z) o) (by decide +kernel)
private theorem u1910 : ¬P 446676598784 82678120448 :=
  win 8589934592 (j 38 z o) (by decide +kernel)
private theorem u1911 : ¬P 455266533376 74356621312 :=
  win 4563402752 (j 33 z (j 37 z o)) (by decide +kernel)
private theorem u1912 : ¬P 515396075520 16106127360 :=
  win 4294967296 (j 37 z o) (by decide +kernel)
private theorem u1913 : ¬P 523986010112 7784628224 :=
  win 2147483648 (j 36 z o) (by decide +kernel)
private theorem u1914 : ¬P 525059751936 6744440832 :=
  win 4563402752 (j 37 z (j 33 z o)) (by decide +kernel)
private theorem u1915 : ¬P 531636420608 373293056 :=
  win 71303168 (j 31 (j 25 (j 27 (j 28 (r u1910) (r u1911)) z) z) (j 27 (j 25 (j 28 (r u1912) (r u1913)) (j 28 (r u1871) (r u1914))) o)) (by decide +kernel)
private theorem u1916 : ¬P 531569311744 438304768 :=
  win 136314880 (j 32 (j 26 (j 28 (j 25 (r u1908) (r u1891)) z) z) (j 26 (j 25 (j 28 (r u1912) (r u1913)) (j 28 (r u1871) (r u1914))) o)) (by decide +kernel)
private theorem u1917 : ¬P 519691042816 11945377792 :=
  win 10871635968 (j 36 z (j 32 z (j 38 z o))) (by decide +kernel)
private theorem u1918 : ¬P 517543559168 14025752576 :=
  win 5435817984 (j 37 z (j 31 z (j 35 z o))) (by decide +kernel)
private theorem u1919 : ¬P 531703529472 308281344 :=
  win 308281344 (j 30 (j 26 (j 33 (j 27 (r u1904) z) (j 27 (r u1905) (r u1906))) z) (j 33 (j 27 (j 26 (r u1849) (r u1851)) z) (j 26 (j 27 (r u1912) (r u1917)) (j 27 (r u1918) o)))) (by decide +kernel)
private theorem u1920 : ¬P 531738132480 274759680 :=
  win 32768 (j 20 (j 28 (j 22 (j 21 (r u1907) (r u1902)) z) (j 21 (j 22 (r u1909) (r u1915)) (j 22 (r u1916) (r u1919)))) o) (by decide +kernel)
private theorem u1921 : ¬P 531740229632 272728064 :=
  win 32768 (j 20 (j 16 (j 28 (j 22 (r u1902) z) (j 22 (r u1916) (r u1919))) z) o) (by decide +kernel)
private theorem u1922 : ¬P 531740263424 272697376 :=
  win 2080 (j 10 (j 22 (j 16 (j 28 (r u1893) (r u1900)) z) (j 28 (j 16 z (r u1903)) (j 16 (r u1920) (r u1921)))) o) (by decide +kernel)
private theorem u1923 : ¬P 531740328960 272762912 :=
  win 133152 (j 16 (j 10 (j 28 (j 22 (r u1893) z) (j 22 (r u1900) (r u1920))) z) (j 10 (j 22 z (j 28 (r u1903) (r u1921))) o)) (by decide +kernel)
private theorem u1924 : ¬P 531740265472 272699424 :=
  win 32 (j 10 z o) (by decide +kernel)
private theorem u1925 : ¬P 531740331008 272764960 :=
  win 131104 (j 16 z (j 10 z o)) (by decide +kernel)
private theorem u1926 : ¬P 531740263456 272697345 :=
  win 2048 (j 10 z o) (by decide +kernel)
private theorem u1927 : ¬P 379031912480 148212057089 :=
  win 2147483648 (j 30 z (j 36 z o)) (by decide +kernel)
private theorem u1928 : ¬P 241592959008 281356043265 :=
  win 2147483648 (j 36 z (j 30 z o)) (by decide +kernel)
private theorem u1929 : ¬P 516470865952 15068070913 :=
  win 4294967296 (j 37 z o) (by decide +kernel)
private theorem u1930 : ¬P 379064418336 148244530177 :=
  win 2147483648 (j 30 z (j 36 z o)) (by decide +kernel)
private theorem u1931 : ¬P 379030863904 148209927169 :=
  win 2181038080 (j 30 z (j 36 z o)) (by decide +kernel)
private theorem u1932 : ¬P 379065466912 148245611521 :=
  win 2129920 (j 20 (j 31 z (j 37 z (j 0 z (j 10 z (j 33 z (j 26 (r u1931) z)))))) o) (by decide +kernel)
private theorem u1933 : ¬P 523013980192 8726283265 :=
  win 134217728 (j 26 (j 0 z (j 10 z (j 15 z (j 21 z (j 32 (j 33 z (r u1927)) (j 33 (r u1928) (r u1929))))))) (j 32 (j 0 z (j 10 z (j 33 z (j 15 (j 21 (r u1930) z) (j 21 z (r u1932)))))) o)) (by decide +kernel)
private theorem u1934 : ¬P 35433480224 70900515841 :=
  win 2181038080 (j 30 z o) (by decide +kernel)
private theorem u1935 : ¬P 37580963872 73115108353 :=
  win 73081552896 (j 31 z (j 35 z o)) (by decide +kernel)
private theorem u1936 : ¬P 35467034656 70935118849 :=
  win 68787634176 (j 25 z (j 35 z o)) (by decide +kernel)
private theorem u1937 : ¬P 37614518304 73082602497 :=
  win 73082601472 (j 25 z (j 31 z (j 35 z o))) (by decide +kernel)
private theorem u1938 : ¬P 243772948512 279241032705 :=
  win 274877906944 (j 37 (j 0 z (j 10 z (j 26 (j 20 (j 32 (r u1934) z) z) (j 20 (j 32 z (r u1935)) (j 32 (r u1936) (r u1937)))))) o) (by decide +kernel)
private theorem u1939 : ¬P 104152956960 139619992577 :=
  win 139619991552 (j 30 z (j 36 z o)) (by decide +kernel)
private theorem u1940 : ¬P 241591910432 281353913345 :=
  win 2181038080 (j 36 z (j 30 z o)) (by decide +kernel)
private theorem u1941 : ¬P 243840057376 279310238721 :=
  win 136314880 (j 26 (j 0 z (j 10 z (j 20 (j 32 (j 38 (r u1939) z) (j 38 z (r u1940))) z))) o) (by decide +kernel)
private theorem u1942 : ¬P 106300440608 141834585089 :=
  win 137472507904 (j 30 z (j 36 z o)) (by decide +kernel)
private theorem u1943 : ¬P 243773997088 279242114049 :=
  win 274880036864 (j 20 (j 0 z (j 10 z (j 26 (j 32 (j 37 (r u1934) (r u1939)) z) (j 32 z (j 37 (r u1935) (r u1942)))))) (j 37 (j 26 z (j 0 z (j 10 z (j 32 (r u1936) (r u1937))))) o)) (by decide +kernel)
private theorem u1944 : ¬P 243841105952 279309222913 :=
  win 275014254592 (j 26 (j 0 z (j 10 z (j 20 (j 32 (j 37 (r u1934) (r u1939)) z) z))) (j 20 (j 0 z (j 10 z (j 32 z (j 37 (r u1935) (r u1942))))) (j 37 (j 0 z (j 10 z (j 32 (r u1936) (r u1937)))) o))) (by decide +kernel)
private theorem u1945 : ¬P 531603914784 404784129 :=
  win 268435456 (j 33 (j 0 z (j 10 z (j 21 (j 15 (j 27 (r u1938) z) z) (j 15 (j 27 z (r u1941)) (j 27 (r u1943) (r u1944)))))) o) (by decide +kernel)
private theorem u1946 : ¬P 206158430240 315680097281 :=
  win 279172874240 (j 37 z o) (by decide +kernel)
private theorem u1947 : ¬P 481036337184 49392124929 :=
  win 45097156608 (j 36 z (j 38 z o)) (by decide +kernel)
private theorem u1948 : ¬P 485331304480 45231375361 :=
  win 45231374336 (j 32 z (j 36 z (j 38 z o))) (by decide +kernel)
private theorem u1949 : ¬P 522912268320 8824816641 :=
  win 33554432 (j 30 (j 0 z (j 10 z (j 26 (j 33 (j 27 (r u1946) z) (j 27 (r u1947) (r u1948))) z))) o) (by decide +kernel)
private theorem u1950 : ¬P 103079215136 140660179969 :=
  win 139586437120 (j 36 z o) (by decide +kernel)
private theorem u1951 : ¬P 240518168608 282394100737 :=
  win 280246616064 (j 35 z (j 37 z o)) (by decide +kernel)
private theorem u1952 : ¬P 105226698784 142874772481 :=
  win 5435817984 (j 31 z (j 35 z o)) (by decide +kernel)
private theorem u1953 : ¬P 522979377184 8759804929 :=
  win 8726249472 (j 32 (j 0 z (j 10 z (j 26 (j 38 (j 25 (r u1950) (r u1939)) z) z))) (j 26 (j 0 z (j 10 z (j 38 z (j 25 (r u1951) (r u1940))))) (j 38 (j 0 z (j 10 z (j 25 (r u1952) (r u1942)))) o))) (by decide +kernel)
private theorem u1954 : ¬P 377957122080 149250114561 :=
  win 2147483648 (j 36 z o) (by decide +kernel)
private theorem u1955 : ¬P 531502202912 503317505 :=
  win 134217728 (j 32 (j 0 z (j 10 z (j 26 (j 28 (j 25 (r u1954) (r u1931)) z) z))) o) (by decide +kernel)
private theorem u1956 : ¬P 242665652256 280313725953 :=
  win 280313724928 (j 31 z (j 35 z (j 37 z o))) (by decide +kernel)
private theorem u1957 : ¬P 515396075552 16106128385 :=
  win 4294967296 (j 37 z o) (by decide +kernel)
private theorem u1958 : ¬P 517543559200 14025753601 :=
  win 5435817984 (j 37 z (j 31 z (j 35 z o))) (by decide +kernel)
private theorem u1959 : ¬P 531636420640 373294081 :=
  win 306184192 (j 30 (j 0 z (j 10 z (j 26 (j 33 (j 27 (r u1946) z) (j 27 (r u1947) (r u1948))) z))) (j 33 (j 0 z (j 10 z (j 27 (j 26 (r u1951) (r u1956)) z))) (j 27 (j 0 z (j 10 z (j 26 (r u1957) (r u1958)))) o))) (by decide +kernel)
private theorem u1960 : ¬P 519691042848 11945378817 :=
  win 10871635968 (j 36 z (j 32 z (j 38 z o))) (by decide +kernel)
private theorem u1961 : ¬P 531569311776 438305793 :=
  win 304087040 (j 30 (j 0 z (j 10 z (j 26 (j 33 (j 27 (r u1946) z) (j 27 (r u1947) (r u1948))) z))) (j 33 (j 0 z (j 10 z (j 27 (j 26 (r u1951) (r u1956)) z))) (j 26 (j 0 z (j 10 z (j 27 (r u1957) (r u1960)))) o))) (by decide +kernel)
private theorem u1962 : ¬P 531703529504 308282369 :=
  win 308281344 (j 30 (j 0 z (j 10 z (j 26 (j 33 (j 27 (r u1946) z) (j 27 (r u1947) (r u1948))) z))) (j 33 (j 0 z (j 10 z (j 27 (j 26 (r u1951) (r u1956)) z))) (j 26 (j 0 z (j 10 z (j 27 (r u1957) (r u1960)))) (j 27 (j 0 z (j 10 z (r u1958))) o)))) (by decide +kernel)
private theorem u1963 : ¬P 531738132512 274760705 :=
  win 32768 (j 20 (j 0 z (j 10 z (j 28 (j 22 (j 21 (r u1949) (r u1953)) z) (j 21 (j 22 (r u1955) (r u1959)) (j 22 (r u1961) (r u1962)))))) o) (by decide +kernel)
private theorem u1964 : ¬P 531740328992 272762881 :=
  win 133120 (j 10 z (j 16 (j 0 z (j 28 (j 22 (r u1933) z) (j 22 (r u1945) (r u1963)))) o)) (by decide +kernel)
private theorem u1965 : ¬P 379030864896 148209960992 :=
  win 2181038080 (j 30 z (j 36 z o)) (by decide +kernel)
private theorem u1966 : ¬P 379064419328 148244564000 :=
  win 2147483648 (j 30 z (j 36 z o)) (by decide +kernel)
private theorem u1967 : ¬P 531535758336 470845472 :=
  win 134217728 (j 32 (j 5 z (j 11 z (j 15 z (j 28 (j 20 (j 26 (r u1965) z) (j 26 z (r u1966))) z)))) o) (by decide +kernel)
private theorem u1968 : ¬P 446676599808 82678155296 :=
  win 8589934592 (j 38 z o) (by decide +kernel)
private theorem u1969 : ¬P 455266534400 74356656160 :=
  win 4563402752 (j 33 z (j 37 z o)) (by decide +kernel)
private theorem u1970 : ¬P 515396076544 16106162208 :=
  win 4294967296 (j 37 z o) (by decide +kernel)
private theorem u1971 : ¬P 523986011136 7784663072 :=
  win 2147483648 (j 36 z o) (by decide +kernel)
private theorem u1972 : ¬P 519691043840 11945412640 :=
  win 10871635968 (j 36 z (j 32 z (j 38 z o))) (by decide +kernel)
private theorem u1973 : ¬P 412316861440 81604413472 :=
  win 73014444032 (j 37 z o) (by decide +kernel)
private theorem u1974 : ¬P 420906796032 73282914336 :=
  win 73282879488 (j 33 z (j 37 z o)) (by decide +kernel)
private theorem u1975 : ¬P 416611828736 79591147552 :=
  win 10871635968 (j 32 z (j 38 z o)) (by decide +kernel)
private theorem u1976 : ¬P 425201763328 71269648416 :=
  win 68987912192 (j 33 z (j 37 z o)) (by decide +kernel)
private theorem u1977 : ¬P 528280978432 3623913504 :=
  win 1073741824 (j 35 (j 5 z (j 11 z (j 15 z (j 27 (j 31 (j 28 (r u1973) (r u1974)) z) (j 31 z (j 28 (r u1975) (r u1976))))))) o) (by decide +kernel)
private theorem u1978 : ¬P 516469818368 15065974816 :=
  win 4294967296 (j 37 z o) (by decide +kernel)
private theorem u1979 : ¬P 525059752960 6744475680 :=
  win 4563402752 (j 37 z (j 33 z o)) (by decide +kernel)
private theorem u1980 : ¬P 531669976064 340822048 :=
  win 72351744 (j 31 (j 5 z (j 11 z (j 15 z (j 25 (j 27 (j 28 (r u1968) (r u1969)) z) z)))) (j 25 (j 5 z (j 11 z (j 15 z (j 27 (j 28 (r u1970) (r u1971)) (j 28 (r u1972) (r u1977)))))) (j 27 (j 5 z (j 11 z (j 15 z (j 28 (r u1978) (r u1979))))) o))) (by decide +kernel)
private theorem u1981 : ¬P 531740265504 272699393 :=
  win 69633 (j 15 z (j 5 z (j 11 z (j 21 (j 28 (j 22 (r u1816) z) (j 22 (r u1967) (r u1980))) o)))) (by decide +kernel)
private theorem u1982 : P 531740331040 272764929 :=
  lose (j 22 (j 0 (j 12 (j 17 (j 28 (r u1656) (r u1657)) (j 28 (r u1661) (r u1666))) (j 17 (j 28 (r u1667) (r u1668)) (j 28 (r u1669) (r u1670)))) (j 12 (j 17 (j 28 (r u1671) (r u1672)) (j 28 (r u1676) (r u1681))) (j 17 (j 28 (r u1682) (r u1683)) (j 28 (r u1732) (r u1803))))) (j 28 (j 0 (j 12 (j 17 (r u1817) (r u1830)) (j 17 (r u1831) (r u1832))) (j 12 (j 17 (r u1833) (r u1878)) (j 17 (r u1879) (r u1888)))) (j 0 (j 12 (j 17 (r u1922) (r u1923)) (j 17 (r u1924) (r u1925))) (j 12 (j 17 (r u1926) (r u1964)) (j 17 (r u1981) o))))) (by decide +kernel)
private theorem u1983 : ¬P 523014012961 8726316096 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u1984 : ¬P 531603947553 404816960 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u1985 : ¬P 523016110113 8728413248 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u1986 : ¬P 531740262433 272696384 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u1987 : ¬P 523014013985 8726317120 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u1988 : ¬P 531603948577 404817984 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u1989 : ¬P 523014079521 8726382656 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u1990 : ¬P 531604014113 404883520 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u1991 : ¬P 243772948513 279241032768 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u1992 : ¬P 518650855457 12953060416 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u1993 : ¬P 243772948577 279241034880 :=
  win 1024 (j 5 z o) (by decide +kernel)
private theorem u1994 : ¬P 518650855521 12953062528 :=
  win 1024 (j 5 z o) (by decide +kernel)
private theorem u1995 : ¬P 243840057377 279310238784 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u1996 : ¬P 243840057441 279310240896 :=
  win 1024 (j 5 z o) (by decide +kernel)
private theorem u1997 : ¬P 522945822753 8792310848 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u1998 : ¬P 523012931617 8727299136 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u1999 : ¬P 522945822817 8792312960 :=
  win 1024 (j 5 z o) (by decide +kernel)
private theorem u2000 : ¬P 523012931681 8727301248 :=
  win 1024 (j 5 z o) (by decide +kernel)
private theorem u2001 : ¬P 523014014049 8726317184 :=
  win 65536 (j 15 (j 27 (j 21 (j 7 (j 11 (j 33 (r u1991) (r u1992)) z) (j 11 z (j 33 (r u1993) (r u1994)))) z) (j 33 (j 21 z (j 7 (j 11 (r u1995) z) (j 11 z (r u1996)))) (j 7 (j 11 (j 21 (r u1997) (r u1998)) z) (j 11 z (j 21 (r u1999) (r u2000)))))) o) (by decide +kernel)
private theorem u2002 : ¬P 527240790049 4631561280 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u2003 : ¬P 527240790113 4631563392 :=
  win 1024 (j 5 z o) (by decide +kernel)
private theorem u2004 : ¬P 531535757345 470811712 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u2005 : ¬P 531602866209 405800000 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u2006 : ¬P 531535757409 470813824 :=
  win 1024 (j 5 z o) (by decide +kernel)
private theorem u2007 : ¬P 531602866273 405802112 :=
  win 1024 (j 5 z o) (by decide +kernel)
private theorem u2008 : ¬P 531603948641 404818048 :=
  win 65536 (j 15 (j 27 (j 21 (j 7 (j 11 (j 28 (r u1992) (r u2002)) z) (j 11 z (j 28 (r u1994) (r u2003)))) z) (j 7 (j 11 (j 21 (j 28 (r u1997) (r u2004)) (j 28 (r u1998) (r u2005))) z) (j 11 z (j 21 (j 28 (r u1999) (r u2006)) (j 28 (r u2000) (r u2007)))))) o) (by decide +kernel)
private theorem u2009 : ¬P 379030896673 148211041344 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u2010 : ¬P 241591943201 281355027520 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u2011 : ¬P 516469850145 15067055168 :=
  win 4294967296 (j 37 z o) (by decide +kernel)
private theorem u2012 : ¬P 379031945249 148212089920 :=
  win 66624 (j 5 z (j 15 z o)) (by decide +kernel)
private theorem u2013 : ¬P 241592991777 281356076096 :=
  win 66624 (j 5 z (j 15 z o)) (by decide +kernel)
private theorem u2014 : ¬P 516470898721 15068103744 :=
  win 66624 (j 5 z (j 15 z o)) (by decide +kernel)
private theorem u2015 : ¬P 379030897697 148211042368 :=
  win 1114176 (j 5 z (j 15 z o)) (by decide +kernel)
private theorem u2016 : ¬P 241591944225 281355028544 :=
  win 1114176 (j 5 z (j 15 z o)) (by decide +kernel)
private theorem u2017 : ¬P 516469851169 15067056192 :=
  win 1114176 (j 5 z (j 15 z o)) (by decide +kernel)
private theorem u2018 : ¬P 379030897761 148211042432 :=
  win 2181038080 (j 30 z (j 36 z o)) (by decide +kernel)
private theorem u2019 : ¬P 241591944289 281355028608 :=
  win 2181038080 (j 36 z (j 30 z o)) (by decide +kernel)
private theorem u2020 : ¬P 516469851233 15067056256 :=
  win 4294967296 (j 37 z o) (by decide +kernel)
private theorem u2021 : ¬P 379031946273 148212090944 :=
  win 65536 (j 15 z o) (by decide +kernel)
private theorem u2022 : ¬P 241592992801 281356077120 :=
  win 65536 (j 15 z o) (by decide +kernel)
private theorem u2023 : ¬P 516470899745 15068104768 :=
  win 4294967296 (j 37 z o) (by decide +kernel)
private theorem u2024 : ¬P 379032011809 148212156480 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u2025 : ¬P 241593058337 281356142656 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u2026 : ¬P 516470965281 15068170304 :=
  win 4294967296 (j 37 z o) (by decide +kernel)
private theorem u2027 : ¬P 379031946337 148212091008 :=
  win 65536 (j 15 z o) (by decide +kernel)
private theorem u2028 : ¬P 241592992865 281356077184 :=
  win 65536 (j 15 z o) (by decide +kernel)
private theorem u2029 : ¬P 516470899809 15068104832 :=
  win 4294967296 (j 37 z o) (by decide +kernel)
private theorem u2030 : ¬P 379032011873 148212156544 :=
  win 2147483648 (j 30 z (j 36 z o)) (by decide +kernel)
private theorem u2031 : ¬P 241593058401 281356142720 :=
  win 2147483648 (j 36 z (j 30 z o)) (by decide +kernel)
private theorem u2032 : ¬P 516470965345 15068170368 :=
  win 4294967296 (j 37 z o) (by decide +kernel)
private theorem u2033 : ¬P 379064451105 148244595776 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u2034 : ¬P 379065499681 148245644352 :=
  win 67175488 (j 25 z (j 5 z (j 15 z o))) (by decide +kernel)
private theorem u2035 : ¬P 379064452129 148244596800 :=
  win 2048 (j 10 z o) (by decide +kernel)
private theorem u2036 : ¬P 379064452193 148244596864 :=
  win 2147483648 (j 30 z (j 36 z o)) (by decide +kernel)
private theorem u2037 : ¬P 379065500705 148245645376 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u2038 : ¬P 379065566241 148245710912 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u2039 : ¬P 379065500769 148245645440 :=
  win 67174400 (j 15 z (j 25 z o)) (by decide +kernel)
private theorem u2040 : ¬P 379065566305 148245710976 :=
  win 2147483648 (j 30 z (j 36 z o)) (by decide +kernel)
private theorem u2041 : ¬P 523014079585 8726382720 :=
  win 134217728 (j 26 (j 11 (j 7 (j 17 (j 21 (j 32 (j 33 z (r u2009)) (j 33 (r u2010) (r u2011))) (j 32 (j 33 z (r u2012)) (j 33 (r u2013) (r u2014)))) z) z) (j 21 (j 17 (j 7 (j 32 (j 33 z (r u2015)) (j 33 (r u2016) (r u2017))) (j 32 (j 33 z (r u2018)) (j 33 (r u2019) (r u2020)))) z) (j 7 (j 17 (j 32 (j 33 z (r u2021)) (j 33 (r u2022) (r u2023))) (j 32 (j 33 z (r u2024)) (j 33 (r u2025) (r u2026)))) (j 17 (j 32 (j 33 z (r u2027)) (j 33 (r u2028) (r u2029))) (j 32 (j 33 z (r u2030)) (j 33 (r u2031) (r u2032))))))) (j 32 (j 33 z (j 11 (j 7 (j 17 (j 21 (r u2033) (r u2034)) z) z) (j 21 (j 17 (j 7 (r u2035) (r u2036)) z) (j 7 (j 17 (r u2037) (r u2038)) (j 17 (r u2039) (r u2040)))))) o)) (by decide +kernel)
private theorem u2042 : ¬P 525059784737 6745556032 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u2043 : ¬P 525060833313 6746604608 :=
  win 66624 (j 5 z (j 15 z o)) (by decide +kernel)
private theorem u2044 : ¬P 525059785761 6745557056 :=
  win 1114176 (j 5 z (j 15 z o)) (by decide +kernel)
private theorem u2045 : ¬P 525059785825 6745557120 :=
  win 4563402752 (j 37 z (j 33 z o)) (by decide +kernel)
private theorem u2046 : ¬P 525060834337 6746605632 :=
  win 65536 (j 15 z o) (by decide +kernel)
private theorem u2047 : ¬P 525060899873 6746671168 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u2048 : ¬P 525060834401 6746605696 :=
  win 65536 (j 15 z o) (by decide +kernel)
private theorem u2049 : ¬P 525060899937 6746671232 :=
  win 4563402752 (j 37 z (j 33 z o)) (by decide +kernel)
private theorem u2050 : ¬P 531604014177 404883584 :=
  win 134217728 (j 32 (j 28 (j 11 (j 7 (j 17 (j 21 (j 26 (r u2009) (r u2033)) (j 26 (r u2012) (r u2034))) z) z) (j 21 (j 17 (j 7 (j 26 (r u2015) (r u2035)) (j 26 (r u2018) (r u2036))) z) (j 7 (j 17 (j 26 (r u2021) (r u2037)) (j 26 (r u2024) (r u2038))) (j 17 (j 26 (r u2027) (r u2039)) (j 26 (r u2030) (r u2040)))))) z) (j 26 (j 11 (j 7 (j 17 (j 21 (j 28 (r u2011) (r u2042)) (j 28 (r u2014) (r u2043))) z) z) (j 21 (j 17 (j 7 (j 28 (r u2017) (r u2044)) (j 28 (r u2020) (r u2045))) z) (j 7 (j 17 (j 28 (r u2023) (r u2046)) (j 28 (r u2026) (r u2047))) (j 17 (j 28 (r u2029) (r u2048)) (j 28 (r u2032) (r u2049)))))) o)) (by decide +kernel)
private theorem u2051 : ¬P 523016111137 8728414272 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u2052 : ¬P 523016176673 8728479808 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u2053 : ¬P 243772949537 279241066560 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u2054 : ¬P 35433480225 70900515904 :=
  win 2181038080 (j 30 z o) (by decide +kernel)
private theorem u2055 : ¬P 37580963873 73115108416 :=
  win 73081553984 (j 5 z (j 31 z (j 35 z o))) (by decide +kernel)
private theorem u2056 : ¬P 35467034657 70935118912 :=
  win 68787635264 (j 5 z (j 25 z (j 35 z o))) (by decide +kernel)
private theorem u2057 : ¬P 37614518305 73082602560 :=
  win 73082602560 (j 5 z (j 25 z (j 31 z (j 35 z o)))) (by decide +kernel)
private theorem u2058 : ¬P 35433481249 70900549696 :=
  win 2181038080 (j 30 z o) (by decide +kernel)
private theorem u2059 : ¬P 35433480289 70900518016 :=
  win 2181038080 (j 30 z o) (by decide +kernel)
private theorem u2060 : ¬P 35433481313 70900549760 :=
  win 2181038080 (j 30 z o) (by decide +kernel)
private theorem u2061 : ¬P 37580964897 73115142208 :=
  win 73081552896 (j 31 z (j 35 z o)) (by decide +kernel)
private theorem u2062 : ¬P 35467035681 70935152704 :=
  win 68787634176 (j 25 z (j 35 z o)) (by decide +kernel)
private theorem u2063 : ¬P 37614519329 73082636352 :=
  win 73082601472 (j 25 z (j 31 z (j 35 z o))) (by decide +kernel)
private theorem u2064 : ¬P 37580963937 73115110528 :=
  win 73081552896 (j 31 z (j 35 z o)) (by decide +kernel)
private theorem u2065 : ¬P 35467034721 70935121024 :=
  win 68787634176 (j 25 z (j 35 z o)) (by decide +kernel)
private theorem u2066 : ¬P 37614518369 73082604672 :=
  win 73082601472 (j 25 z (j 31 z (j 35 z o))) (by decide +kernel)
private theorem u2067 : ¬P 37580964961 73115142272 :=
  win 73081552896 (j 31 z (j 35 z o)) (by decide +kernel)
private theorem u2068 : ¬P 35467035745 70935152768 :=
  win 68787634176 (j 25 z (j 35 z o)) (by decide +kernel)
private theorem u2069 : ¬P 37614519393 73082636416 :=
  win 73082601472 (j 25 z (j 31 z (j 35 z o))) (by decide +kernel)
private theorem u2070 : ¬P 243772949601 279241066624 :=
  win 274877906944 (j 37 (j 11 (j 7 (j 15 (j 26 (j 20 (j 32 (r u2054) z) z) (j 20 (j 32 z (r u2055)) (j 32 (r u2056) (r u2057)))) z) z) (j 26 (j 20 (j 32 (j 7 (j 15 z (r u2058)) (j 15 (r u2059) (r u2060))) z) z) (j 7 (j 15 z (j 20 (j 32 z (r u2061)) (j 32 (r u2062) (r u2063)))) (j 15 (j 20 (j 32 z (r u2064)) (j 32 (r u2065) (r u2066))) (j 20 (j 32 z (r u2067)) (j 32 (r u2068) (r u2069))))))) o) (by decide +kernel)
private theorem u2071 : ¬P 518650856481 12953094208 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u2072 : ¬P 522945823777 8792344640 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u2073 : ¬P 103079215137 140660180032 :=
  win 139586437120 (j 36 z o) (by decide +kernel)
private theorem u2074 : ¬P 240518168609 282394100800 :=
  win 280246617152 (j 5 z (j 35 z (j 37 z o))) (by decide +kernel)
private theorem u2075 : ¬P 105226698785 142874772544 :=
  win 5435819072 (j 5 z (j 31 z (j 35 z o))) (by decide +kernel)
private theorem u2076 : ¬P 242665652257 280313726016 :=
  win 280313726016 (j 5 z (j 31 z (j 35 z (j 37 z o)))) (by decide +kernel)
private theorem u2077 : ¬P 103079216161 140660213824 :=
  win 139586437120 (j 36 z o) (by decide +kernel)
private theorem u2078 : ¬P 103079215201 140660182144 :=
  win 139586437120 (j 36 z o) (by decide +kernel)
private theorem u2079 : ¬P 103079216225 140660213888 :=
  win 139586437120 (j 36 z o) (by decide +kernel)
private theorem u2080 : ¬P 240518169633 282394134592 :=
  win 280246616064 (j 35 z (j 37 z o)) (by decide +kernel)
private theorem u2081 : ¬P 105226699809 142874806336 :=
  win 5435817984 (j 31 z (j 35 z o)) (by decide +kernel)
private theorem u2082 : ¬P 242665653281 280313759808 :=
  win 280313724928 (j 31 z (j 35 z (j 37 z o))) (by decide +kernel)
private theorem u2083 : ¬P 240518168673 282394102912 :=
  win 280246616064 (j 35 z (j 37 z o)) (by decide +kernel)
private theorem u2084 : ¬P 105226698849 142874774656 :=
  win 5435817984 (j 31 z (j 35 z o)) (by decide +kernel)
private theorem u2085 : ¬P 242665652321 280313728128 :=
  win 280313724928 (j 31 z (j 35 z (j 37 z o))) (by decide +kernel)
private theorem u2086 : ¬P 240518169697 282394134656 :=
  win 280246616064 (j 35 z (j 37 z o)) (by decide +kernel)
private theorem u2087 : ¬P 105226699873 142874806400 :=
  win 5435817984 (j 31 z (j 35 z o)) (by decide +kernel)
private theorem u2088 : ¬P 242665653345 280313759872 :=
  win 280313724928 (j 31 z (j 35 z (j 37 z o))) (by decide +kernel)
private theorem u2089 : ¬P 104152956961 139619992640 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u2090 : ¬P 106300440609 141834585152 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u2091 : ¬P 104152957985 139620026432 :=
  win 139619991552 (j 30 z (j 36 z o)) (by decide +kernel)
private theorem u2092 : ¬P 106300441633 141834618944 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u2093 : ¬P 104152957025 139619994752 :=
  win 139619991552 (j 30 z (j 36 z o)) (by decide +kernel)
private theorem u2094 : ¬P 106300440673 141834587264 :=
  win 1024 (j 5 z o) (by decide +kernel)
private theorem u2095 : ¬P 104152958049 139620026496 :=
  win 139619991552 (j 30 z (j 36 z o)) (by decide +kernel)
private theorem u2096 : ¬P 106300441697 141834619008 :=
  win 137472507904 (j 30 z (j 36 z o)) (by decide +kernel)
private theorem u2097 : ¬P 518650856545 12953094272 :=
  win 8590983168 (j 25 (j 11 (j 7 (j 15 (j 32 (j 26 (j 38 (r u2073) z) z) (j 26 (j 38 z (r u2074)) (j 38 (r u2075) (r u2076)))) z) z) (j 32 (j 26 (j 38 (j 7 (j 15 z (r u2077)) (j 15 (r u2078) (r u2079))) z) z) (j 7 (j 15 z (j 26 (j 38 z (r u2080)) (j 38 (r u2081) (r u2082)))) (j 15 (j 26 (j 38 z (r u2083)) (j 38 (r u2084) (r u2085))) (j 26 (j 38 z (r u2086)) (j 38 (r u2087) (r u2088))))))) (j 38 (j 11 (j 7 (j 15 (j 26 (j 32 (r u2089) z) (j 32 z (r u2090))) z) z) (j 7 (j 15 z (j 26 (j 32 (r u2091) z) (j 32 z (r u2092)))) (j 15 (j 26 (j 32 (r u2093) z) (j 32 z (r u2094))) (j 26 (j 32 (r u2095) z) (j 32 z (r u2096)))))) o)) (by decide +kernel)
private theorem u2098 : ¬P 379030863905 148209927232 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u2099 : ¬P 379064418337 148244530240 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u2100 : ¬P 379030864929 148209961024 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u2101 : ¬P 379064419361 148244564032 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u2102 : ¬P 379030863969 148209929344 :=
  win 1024 (j 5 z o) (by decide +kernel)
private theorem u2103 : ¬P 379064418401 148244532352 :=
  win 1024 (j 5 z o) (by decide +kernel)
private theorem u2104 : ¬P 379030864993 148209961088 :=
  win 2181038080 (j 30 z (j 36 z o)) (by decide +kernel)
private theorem u2105 : ¬P 379064419425 148244564096 :=
  win 2147483648 (j 30 z (j 36 z o)) (by decide +kernel)
private theorem u2106 : ¬P 522945823841 8792344704 :=
  win 134217728 (j 32 (j 33 z (j 11 (j 7 (j 15 (j 20 (j 26 (r u2098) z) (j 26 z (r u2099))) z) z) (j 7 (j 15 z (j 20 (j 26 (r u2100) z) (j 26 z (r u2101)))) (j 15 (j 20 (j 26 (r u2102) z) (j 26 z (r u2103))) (j 20 (j 26 (r u2104) z) (j 26 z (r u2105))))))) o) (by decide +kernel)
private theorem u2107 : ¬P 523016111201 8728414336 :=
  win 4259840 (j 15 (j 27 (j 21 (j 7 (j 11 (j 33 (r u1991) (r u1992)) z) (j 11 z (j 33 (r u1993) (r u1994)))) z) (j 33 (j 21 z (j 7 (j 11 (r u1995) z) (j 11 z (r u1996)))) (j 7 (j 11 (j 21 (r u1997) (r u1998)) z) (j 11 z (j 21 (r u1999) (r u2000)))))) (j 21 (j 11 z (j 33 (j 27 (j 7 (r u2053) (r u2070)) z) (j 7 (j 27 (r u2071) (r u2072)) (j 27 (r u2097) (r u2106))))) o)) (by decide +kernel)
private theorem u2108 : ¬P 243772981281 279241098304 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u2109 : ¬P 518650888225 12953125952 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u2110 : ¬P 522945855521 8792376384 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u2111 : ¬P 243772982305 279241099328 :=
  win 2048 (j 10 z o) (by decide +kernel)
private theorem u2112 : ¬P 241591910433 281353913408 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u2113 : ¬P 241591910497 281353915520 :=
  win 1024 (j 5 z o) (by decide +kernel)
private theorem u2114 : ¬P 104186511393 139654595648 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u2115 : ¬P 104186511457 139654597760 :=
  win 1024 (j 5 z o) (by decide +kernel)
private theorem u2116 : ¬P 243739394081 279273538624 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u2117 : ¬P 106333995041 141802079296 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u2118 : ¬P 243739394145 279273540736 :=
  win 1024 (j 5 z o) (by decide +kernel)
private theorem u2119 : ¬P 106333995105 141802081408 :=
  win 1024 (j 5 z o) (by decide +kernel)
private theorem u2120 : ¬P 243772982369 279241099392 :=
  win 65536 (j 15 (j 26 (j 20 (j 7 (j 11 (j 32 (j 38 (r u2089) z) (j 38 z (r u2112))) z) (j 11 z (j 32 (j 38 (r u2093) z) (j 38 z (r u2113))))) z) (j 32 (j 20 z (j 38 (j 7 (j 11 (r u2114) z) (j 11 z (r u2115))) z)) (j 7 (j 11 (j 20 (j 38 (r u2090) (r u2116)) (j 38 (r u2117) (r u1991))) z) (j 11 z (j 20 (j 38 (r u2094) (r u2118)) (j 38 (r u2119) (r u1993))))))) o) (by decide +kernel)
private theorem u2121 : ¬P 518650889249 12953126976 :=
  win 2048 (j 10 z o) (by decide +kernel)
private theorem u2122 : ¬P 522945856545 8792377408 :=
  win 2048 (j 10 z o) (by decide +kernel)
private theorem u2123 : ¬P 516469817377 15065941056 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u2124 : ¬P 516469817441 15065943168 :=
  win 4294967296 (j 37 z o) (by decide +kernel)
private theorem u2125 : ¬P 518617301025 12985566272 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u2126 : ¬P 518617301089 12985568384 :=
  win 1024 (j 5 z o) (by decide +kernel)
private theorem u2127 : ¬P 518650889313 12953127040 :=
  win 65536 (j 15 (j 26 (j 20 (j 7 (j 11 (j 32 (j 33 z (r u2098)) (j 33 (r u2112) (r u2123))) z) (j 11 z (j 32 (j 33 z (r u2102)) (j 33 (r u2113) (r u2124))))) z) (j 32 (j 20 z (j 33 z (j 7 (j 11 (r u2099) z) (j 11 z (r u2103))))) (j 7 (j 11 (j 20 (j 33 (r u2116) (r u2125)) (j 33 (r u1991) (r u1992))) z) (j 11 z (j 20 (j 33 (r u2118) (r u2126)) (j 33 (r u1993) (r u1994))))))) o) (by decide +kernel)
private theorem u2128 : ¬P 520764784673 10905191488 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u2129 : ¬P 520764784737 10905193600 :=
  win 1024 (j 5 z o) (by decide +kernel)
private theorem u2130 : ¬P 522912268321 8824816704 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u2131 : ¬P 522912268385 8824818816 :=
  win 1024 (j 5 z o) (by decide +kernel)
private theorem u2132 : ¬P 522945856609 8792377472 :=
  win 65536 (j 15 (j 26 (j 20 (j 33 (j 27 (j 7 (j 11 (r u2112) z) (j 11 z (r u2113))) z) (j 7 (j 11 (j 27 (r u2123) (r u2128)) z) (j 11 z (j 27 (r u2124) (r u2129))))) z) (j 33 (j 27 (j 7 (j 11 (j 20 (r u2116) (r u1991)) z) (j 11 z (j 20 (r u2118) (r u1993)))) z) (j 7 (j 11 (j 20 (j 27 (r u2125) (r u2130)) (j 27 (r u1992) (r u1997))) z) (j 11 z (j 20 (j 27 (r u2126) (r u2131)) (j 27 (r u1994) (r u1999))))))) o) (by decide +kernel)
private theorem u2133 : ¬P 523016176737 8728479872 :=
  win 4194304 (j 21 (j 17 (j 11 (j 7 (j 33 (j 27 (r u2108) z) (j 27 (r u2109) (r u2110))) z) (j 33 (j 27 (j 7 (r u2111) (r u2120)) z) (j 7 (j 27 (r u2121) (r u2122)) (j 27 (r u2127) (r u2132))))) z) o) (by decide +kernel)
private theorem u2134 : ¬P 531740263457 272697408 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u2135 : ¬P 531740328993 272762944 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u2136 : ¬P 531669975073 340788288 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u2137 : ¬P 531737083937 275776576 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u2138 : ¬P 531669975137 340790400 :=
  win 1024 (j 5 z o) (by decide +kernel)
private theorem u2139 : ¬P 531737084001 275778688 :=
  win 1024 (j 5 z o) (by decide +kernel)
private theorem u2140 : ¬P 531535758369 470845504 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u2141 : ¬P 531669976097 340822080 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u2142 : ¬P 531535758433 470845568 :=
  win 134217728 (j 32 (j 28 (j 11 (j 7 (j 15 (j 20 (j 26 (r u2098) z) (j 26 z (r u2099))) z) z) (j 7 (j 15 z (j 20 (j 26 (r u2100) z) (j 26 z (r u2101)))) (j 15 (j 20 (j 26 (r u2102) z) (j 26 z (r u2103))) (j 20 (j 26 (r u2104) z) (j 26 z (r u2105)))))) z) o) (by decide +kernel)
private theorem u2143 : ¬P 446676598817 82678121536 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u2144 : ¬P 455266533409 74356622400 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u2145 : ¬P 446676599841 82678155328 :=
  win 8589934592 (j 38 z o) (by decide +kernel)
private theorem u2146 : ¬P 455266534433 74356656192 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u2147 : ¬P 446676598881 82678123648 :=
  win 8589934592 (j 38 z o) (by decide +kernel)
private theorem u2148 : ¬P 455266533473 74356624512 :=
  win 1024 (j 5 z o) (by decide +kernel)
private theorem u2149 : ¬P 446676599905 82678155392 :=
  win 8589934592 (j 38 z o) (by decide +kernel)
private theorem u2150 : ¬P 455266534497 74356656256 :=
  win 4563402752 (j 33 z (j 37 z o)) (by decide +kernel)
private theorem u2151 : ¬P 515396075553 16106128448 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u2152 : ¬P 523986010145 7784629312 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u2153 : ¬P 519691042849 11945378880 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u2154 : ¬P 528280977441 3623879744 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u2155 : ¬P 515396076577 16106162240 :=
  win 4294967296 (j 37 z o) (by decide +kernel)
private theorem u2156 : ¬P 523986011169 7784663104 :=
  win 2147483648 (j 36 z o) (by decide +kernel)
private theorem u2157 : ¬P 519691043873 11945412672 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u2158 : ¬P 528280978465 3623913536 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u2159 : ¬P 515396075617 16106130560 :=
  win 4294967296 (j 37 z o) (by decide +kernel)
private theorem u2160 : ¬P 523986010209 7784631424 :=
  win 2147483648 (j 36 z o) (by decide +kernel)
private theorem u2161 : ¬P 519691042913 11945380992 :=
  win 1024 (j 5 z o) (by decide +kernel)
private theorem u2162 : ¬P 528280977505 3623881856 :=
  win 1024 (j 5 z o) (by decide +kernel)
private theorem u2163 : ¬P 515396076641 16106162304 :=
  win 4294967296 (j 37 z o) (by decide +kernel)
private theorem u2164 : ¬P 523986011233 7784663168 :=
  win 2147483648 (j 36 z o) (by decide +kernel)
private theorem u2165 : ¬P 519691043937 11945412736 :=
  win 10871635968 (j 36 z (j 32 z (j 38 z o))) (by decide +kernel)
private theorem u2166 : ¬P 412316860449 81604379712 :=
  win 73014444032 (j 37 z o) (by decide +kernel)
private theorem u2167 : ¬P 420906795041 73282880576 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u2168 : ¬P 416611827745 79591113792 :=
  win 10871637056 (j 5 z (j 32 z (j 38 z o))) (by decide +kernel)
private theorem u2169 : ¬P 425201762337 71269614656 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u2170 : ¬P 412316861473 81604413504 :=
  win 73014444032 (j 37 z o) (by decide +kernel)
private theorem u2171 : ¬P 420906796065 73282914368 :=
  win 73282879488 (j 33 z (j 37 z o)) (by decide +kernel)
private theorem u2172 : ¬P 416611828769 79591147584 :=
  win 10871635968 (j 32 z (j 38 z o)) (by decide +kernel)
private theorem u2173 : ¬P 425201763361 71269648448 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u2174 : ¬P 412316860513 81604381824 :=
  win 73014444032 (j 37 z o) (by decide +kernel)
private theorem u2175 : ¬P 420906795105 73282882688 :=
  win 73282879488 (j 33 z (j 37 z o)) (by decide +kernel)
private theorem u2176 : ¬P 416611827809 79591115904 :=
  win 10871635968 (j 32 z (j 38 z o)) (by decide +kernel)
private theorem u2177 : ¬P 425201762401 71269616768 :=
  win 1024 (j 5 z o) (by decide +kernel)
private theorem u2178 : ¬P 412316861537 81604413568 :=
  win 73014444032 (j 37 z o) (by decide +kernel)
private theorem u2179 : ¬P 420906796129 73282914432 :=
  win 73282879488 (j 33 z (j 37 z o)) (by decide +kernel)
private theorem u2180 : ¬P 416611828833 79591147648 :=
  win 10871635968 (j 32 z (j 38 z o)) (by decide +kernel)
private theorem u2181 : ¬P 425201763425 71269648512 :=
  win 68987912192 (j 33 z (j 37 z o)) (by decide +kernel)
private theorem u2182 : ¬P 528280978529 3623913600 :=
  win 1073741824 (j 35 (j 11 (j 7 (j 15 (j 27 (j 31 (j 28 (r u2166) (r u2167)) z) (j 31 z (j 28 (r u2168) (r u2169)))) z) z) (j 7 (j 15 z (j 27 (j 31 (j 28 (r u2170) (r u2171)) z) (j 31 z (j 28 (r u2172) (r u2173))))) (j 15 (j 27 (j 31 (j 28 (r u2174) (r u2175)) z) (j 31 z (j 28 (r u2176) (r u2177)))) (j 27 (j 31 (j 28 (r u2178) (r u2179)) z) (j 31 z (j 28 (r u2180) (r u2181))))))) o) (by decide +kernel)
private theorem u2183 : ¬P 525059751969 6744441920 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u2184 : ¬P 516469818401 15065974848 :=
  win 4294967296 (j 37 z o) (by decide +kernel)
private theorem u2185 : ¬P 525059752993 6744475712 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u2186 : ¬P 525059752033 6744444032 :=
  win 1024 (j 5 z o) (by decide +kernel)
private theorem u2187 : ¬P 516469818465 15065974912 :=
  win 4294967296 (j 37 z o) (by decide +kernel)
private theorem u2188 : ¬P 525059753057 6744475776 :=
  win 4563402752 (j 37 z (j 33 z o)) (by decide +kernel)
private theorem u2189 : ¬P 531669976161 340822144 :=
  win 72351744 (j 31 (j 25 (j 27 (j 11 (j 7 (j 15 (j 28 (r u2143) (r u2144)) z) z) (j 7 (j 15 z (j 28 (r u2145) (r u2146))) (j 15 (j 28 (r u2147) (r u2148)) (j 28 (r u2149) (r u2150))))) z) z) (j 25 (j 11 (j 7 (j 15 (j 27 (j 28 (r u2151) (r u2152)) (j 28 (r u2153) (r u2154))) z) z) (j 7 (j 15 z (j 27 (j 28 (r u2155) (r u2156)) (j 28 (r u2157) (r u2158)))) (j 15 (j 27 (j 28 (r u2159) (r u2160)) (j 28 (r u2161) (r u2162))) (j 27 (j 28 (r u2163) (r u2164)) (j 28 (r u2165) (r u2182)))))) (j 27 (j 11 (j 7 (j 15 (j 28 (r u2123) (r u2183)) z) z) (j 7 (j 15 z (j 28 (r u2184) (r u2185))) (j 15 (j 28 (r u2124) (r u2186)) (j 28 (r u2187) (r u2188))))) o))) (by decide +kernel)
private theorem u2190 : ¬P 531740263521 272697472 :=
  win 65536 (j 15 (j 28 (j 22 (j 7 (j 11 (j 21 (r u1997) (r u1998)) z) (j 11 z (j 21 (r u1999) (r u2000)))) z) (j 7 (j 11 (j 21 (j 22 (r u2004) (r u2136)) (j 22 (r u2005) (r u2137))) z) (j 11 z (j 21 (j 22 (r u2006) (r u2138)) (j 22 (r u2007) (r u2139)))))) (j 21 (j 11 z (j 28 (j 22 (j 7 (r u2072) (r u2106)) z) (j 7 (j 22 (r u2140) (r u2141)) (j 22 (r u2142) (r u2189))))) o)) (by decide +kernel)
private theorem u2191 : P 531740329057 272763008 :=
  lose (j 11 (j 7 (j 17 (j 22 (j 28 (r u1983) (r u1984)) (j 28 (r u1985) (r u1986))) z) z) (j 22 (j 7 (j 17 (j 28 (r u1987) (r u1988)) (j 28 (r u1989) (r u1990))) (j 17 (j 28 (r u2001) (r u2008)) (j 28 (r u2041) (r u2050)))) (j 28 (j 7 (j 17 (r u2051) (r u2052)) (j 17 (r u2107) (r u2133))) (j 7 (j 17 (r u2134) (r u2135)) (j 17 (r u2190) o))))) (by decide +kernel)
private theorem u2192 : ¬P 523014012961 8726316098 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u2193 : ¬P 531603947553 404816962 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u2194 : ¬P 523014012963 8726316100 :=
  win 68 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u2195 : ¬P 531603947555 404816964 :=
  win 68 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u2196 : ¬P 523016110113 8728413250 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u2197 : ¬P 523016110115 8728413252 :=
  win 68 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u2198 : ¬P 531740262433 272696386 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u2199 : ¬P 531740262435 272696388 :=
  win 68 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u2200 : ¬P 523014013985 8726317122 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u2201 : ¬P 531603948577 404817986 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u2202 : ¬P 523014079521 8726382658 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u2203 : ¬P 531604014113 404883522 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u2204 : ¬P 523014014049 8726317186 :=
  win 2178 (j 10 z (j 0 z (j 6 z o))) (by decide +kernel)
private theorem u2205 : ¬P 531603948641 404818050 :=
  win 2178 (j 10 z (j 0 z (j 6 z o))) (by decide +kernel)
private theorem u2206 : ¬P 518651937792 12954175520 :=
  win 2099232 (j 20 z (j 10 z o)) (by decide +kernel)
private theorem u2207 : ¬P 518652003328 12954241056 :=
  win 2230304 (j 20 z (j 10 z (j 16 z o))) (by decide +kernel)
private theorem u2208 : ¬P 523014079585 8726382722 :=
  win 130 (j 0 (j 11 z (j 6 (j 21 (j 17 (j 33 (j 27 (r u1733) z) (j 27 (r u1880) (r u1881))) z) (j 27 (j 17 (j 33 (r u1737) (r u2206)) (j 33 (r u1739) (r u2207))) (j 33 (j 17 (r u1738) (r u1741)) (j 17 (r u1656) (r u1661))))) z)) (j 6 z o)) (by decide +kernel)
private theorem u2209 : ¬P 527240823808 4631627808 :=
  win 2080 (j 10 z o) (by decide +kernel)
private theorem u2210 : ¬P 531535791104 470878240 :=
  win 2080 (j 10 z o) (by decide +kernel)
private theorem u2211 : ¬P 527241872384 4632676384 :=
  win 2099232 (j 20 z (j 10 z o)) (by decide +kernel)
private theorem u2212 : ¬P 527241937920 4632741920 :=
  win 2230304 (j 20 z (j 10 z (j 16 z o))) (by decide +kernel)
private theorem u2213 : ¬P 531604014177 404883586 :=
  win 130 (j 0 (j 11 z (j 6 (j 21 (j 17 (j 27 (j 28 (r u1880) (r u2209)) (j 28 (r u1881) (r u2210))) z) (j 27 (j 17 (j 28 (r u2206) (r u2211)) (j 28 (r u2207) (r u2212))) (j 17 (j 28 (r u1656) (r u1657)) (j 28 (r u1661) (r u1666))))) z)) (j 6 z o)) (by decide +kernel)
private theorem u2214 : ¬P 523014013987 8726317124 :=
  win 68 (j 5 z (j 1 z o)) (by decide +kernel)
private theorem u2215 : ¬P 531603948579 404817988 :=
  win 68 (j 5 z (j 1 z o)) (by decide +kernel)
private theorem u2216 : ¬P 523014079523 8726382660 :=
  win 68 (j 5 z (j 1 z o)) (by decide +kernel)
private theorem u2217 : ¬P 531604014115 404883524 :=
  win 68 (j 5 z (j 1 z o)) (by decide +kernel)
private theorem u2218 : ¬P 243772948513 279241032770 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u2219 : ¬P 518650855457 12953060418 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u2220 : ¬P 243772948577 279241034882 :=
  win 2178 (j 0 z (j 6 z o)) (by decide +kernel)
private theorem u2221 : ¬P 518650855521 12953062530 :=
  win 2178 (j 0 z (j 6 z o)) (by decide +kernel)
private theorem u2222 : ¬P 243772948515 279241032772 :=
  win 1092 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u2223 : ¬P 518650855459 12953060420 :=
  win 1092 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u2224 : ¬P 243772948579 279241034884 :=
  win 1028 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u2225 : ¬P 518650855523 12953062532 :=
  win 1028 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u2226 : ¬P 243840057377 279310238786 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u2227 : ¬P 243840057441 279310240898 :=
  win 2178 (j 0 z (j 6 z o)) (by decide +kernel)
private theorem u2228 : ¬P 243840057379 279310238788 :=
  win 1092 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u2229 : ¬P 243840057443 279310240900 :=
  win 1028 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u2230 : ¬P 522945822753 8792310850 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u2231 : ¬P 523012931617 8727299138 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u2232 : ¬P 522945822817 8792312962 :=
  win 2178 (j 0 z (j 6 z o)) (by decide +kernel)
private theorem u2233 : ¬P 523012931681 8727301250 :=
  win 2178 (j 0 z (j 6 z o)) (by decide +kernel)
private theorem u2234 : ¬P 522945822755 8792310852 :=
  win 1092 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u2235 : ¬P 523012931619 8727299140 :=
  win 1092 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u2236 : ¬P 522945822819 8792312964 :=
  win 1028 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u2237 : ¬P 523012931683 8727301252 :=
  win 1028 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u2238 : ¬P 523014014051 8726317188 :=
  win 65536 (j 15 (j 27 (j 21 (j 2 (j 7 (j 11 (j 33 (r u2218) (r u2219)) z) (j 11 z (j 33 (r u2220) (r u2221)))) (j 7 (j 11 (j 33 (r u2222) (r u2223)) z) (j 11 z (j 33 (r u2224) (r u2225))))) z) (j 33 (j 21 z (j 2 (j 7 (j 11 (r u2226) z) (j 11 z (r u2227))) (j 7 (j 11 (r u2228) z) (j 11 z (r u2229))))) (j 2 (j 7 (j 11 (j 21 (r u2230) (r u2231)) z) (j 11 z (j 21 (r u2232) (r u2233)))) (j 7 (j 11 (j 21 (r u2234) (r u2235)) z) (j 11 z (j 21 (r u2236) (r u2237))))))) o) (by decide +kernel)
private theorem u2239 : ¬P 527240790049 4631561282 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u2240 : ¬P 527240790113 4631563394 :=
  win 2178 (j 0 z (j 6 z o)) (by decide +kernel)
private theorem u2241 : ¬P 527240790051 4631561284 :=
  win 1092 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u2242 : ¬P 527240790115 4631563396 :=
  win 1028 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u2243 : ¬P 531535757345 470811714 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u2244 : ¬P 531602866209 405800002 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u2245 : ¬P 531535757409 470813826 :=
  win 2178 (j 0 z (j 6 z o)) (by decide +kernel)
private theorem u2246 : ¬P 531602866273 405802114 :=
  win 2178 (j 0 z (j 6 z o)) (by decide +kernel)
private theorem u2247 : ¬P 531535757347 470811716 :=
  win 1092 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u2248 : ¬P 531602866211 405800004 :=
  win 1092 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u2249 : ¬P 531535757411 470813828 :=
  win 1028 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u2250 : ¬P 531602866275 405802116 :=
  win 1028 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u2251 : ¬P 531603948643 404818052 :=
  win 65536 (j 15 (j 27 (j 21 (j 2 (j 7 (j 11 (j 28 (r u2219) (r u2239)) z) (j 11 z (j 28 (r u2221) (r u2240)))) (j 7 (j 11 (j 28 (r u2223) (r u2241)) z) (j 11 z (j 28 (r u2225) (r u2242))))) z) (j 2 (j 7 (j 11 (j 21 (j 28 (r u2230) (r u2243)) (j 28 (r u2231) (r u2244))) z) (j 11 z (j 21 (j 28 (r u2232) (r u2245)) (j 28 (r u2233) (r u2246))))) (j 7 (j 11 (j 21 (j 28 (r u2234) (r u2247)) (j 28 (r u2235) (r u2248))) z) (j 11 z (j 21 (j 28 (r u2236) (r u2249)) (j 28 (r u2237) (r u2250))))))) o) (by decide +kernel)
private theorem u2252 : ¬P 379030896673 148211041346 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u2253 : ¬P 241591943201 281355027522 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u2254 : ¬P 516469850145 15067055170 :=
  win 4294967296 (j 37 z o) (by decide +kernel)
private theorem u2255 : ¬P 379031945249 148212089922 :=
  win 66624 (j 5 z (j 15 z o)) (by decide +kernel)
private theorem u2256 : ¬P 241592991777 281356076098 :=
  win 66624 (j 5 z (j 15 z o)) (by decide +kernel)
private theorem u2257 : ¬P 516470898721 15068103746 :=
  win 66624 (j 5 z (j 15 z o)) (by decide +kernel)
private theorem u2258 : ¬P 379030896675 148211041348 :=
  win 2181038080 (j 30 z (j 36 z o)) (by decide +kernel)
private theorem u2259 : ¬P 241591943203 281355027524 :=
  win 2181038080 (j 36 z (j 30 z o)) (by decide +kernel)
private theorem u2260 : ¬P 516469850147 15067055172 :=
  win 4294967296 (j 37 z o) (by decide +kernel)
private theorem u2261 : ¬P 379031945251 148212089924 :=
  win 66628 (j 1 z (j 5 z (j 15 z o))) (by decide +kernel)
private theorem u2262 : ¬P 241592991779 281356076100 :=
  win 66628 (j 1 z (j 5 z (j 15 z o))) (by decide +kernel)
private theorem u2263 : ¬P 516470898723 15068103748 :=
  win 66628 (j 1 z (j 5 z (j 15 z o))) (by decide +kernel)
private theorem u2264 : ¬P 379030897697 148211042370 :=
  win 1114176 (j 5 z (j 15 z o)) (by decide +kernel)
private theorem u2265 : ¬P 241591944225 281355028546 :=
  win 1114176 (j 5 z (j 15 z o)) (by decide +kernel)
private theorem u2266 : ¬P 516469851169 15067056194 :=
  win 1114176 (j 5 z (j 15 z o)) (by decide +kernel)
private theorem u2267 : ¬P 379030897761 148211042434 :=
  win 2181038080 (j 30 z (j 36 z o)) (by decide +kernel)
private theorem u2268 : ¬P 241591944289 281355028610 :=
  win 2181038080 (j 36 z (j 30 z o)) (by decide +kernel)
private theorem u2269 : ¬P 516469851233 15067056258 :=
  win 4294967296 (j 37 z o) (by decide +kernel)
private theorem u2270 : ¬P 379030897699 148211042372 :=
  win 1114180 (j 5 z (j 1 z (j 15 z o))) (by decide +kernel)
private theorem u2271 : ¬P 241591944227 281355028548 :=
  win 1114180 (j 5 z (j 1 z (j 15 z o))) (by decide +kernel)
private theorem u2272 : ¬P 516469851171 15067056196 :=
  win 1114180 (j 5 z (j 1 z (j 15 z o))) (by decide +kernel)
private theorem u2273 : ¬P 379030897763 148211042436 :=
  win 2181038080 (j 30 z (j 36 z o)) (by decide +kernel)
private theorem u2274 : ¬P 241591944291 281355028612 :=
  win 2181038080 (j 36 z (j 30 z o)) (by decide +kernel)
private theorem u2275 : ¬P 516469851235 15067056260 :=
  win 4294967296 (j 37 z o) (by decide +kernel)
private theorem u2276 : ¬P 379031946273 148212090946 :=
  win 65536 (j 15 z o) (by decide +kernel)
private theorem u2277 : ¬P 241592992801 281356077122 :=
  win 65536 (j 15 z o) (by decide +kernel)
private theorem u2278 : ¬P 516470899745 15068104770 :=
  win 4294967296 (j 37 z o) (by decide +kernel)
private theorem u2279 : ¬P 379032011809 148212156482 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u2280 : ¬P 241593058337 281356142658 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u2281 : ¬P 516470965281 15068170306 :=
  win 4294967296 (j 37 z o) (by decide +kernel)
private theorem u2282 : ¬P 379031946337 148212091010 :=
  win 65536 (j 15 z o) (by decide +kernel)
private theorem u2283 : ¬P 241592992865 281356077186 :=
  win 65536 (j 15 z o) (by decide +kernel)
private theorem u2284 : ¬P 516470899809 15068104834 :=
  win 4294967296 (j 37 z o) (by decide +kernel)
private theorem u2285 : ¬P 379032011873 148212156546 :=
  win 2230402 (j 10 z (j 0 z (j 6 z (j 16 z (j 20 z o))))) (by decide +kernel)
private theorem u2286 : ¬P 241593058401 281356142722 :=
  win 2230402 (j 10 z (j 0 z (j 6 z (j 16 z (j 20 z o))))) (by decide +kernel)
private theorem u2287 : ¬P 516470965345 15068170370 :=
  win 4294967296 (j 37 z o) (by decide +kernel)
private theorem u2288 : ¬P 379031946275 148212090948 :=
  win 65536 (j 15 z o) (by decide +kernel)
private theorem u2289 : ¬P 241592992803 281356077124 :=
  win 65536 (j 15 z o) (by decide +kernel)
private theorem u2290 : ¬P 516470899747 15068104772 :=
  win 4294967296 (j 37 z o) (by decide +kernel)
private theorem u2291 : ¬P 379032011811 148212156484 :=
  win 68 (j 5 z (j 1 z o)) (by decide +kernel)
private theorem u2292 : ¬P 241593058339 281356142660 :=
  win 68 (j 5 z (j 1 z o)) (by decide +kernel)
private theorem u2293 : ¬P 516470965283 15068170308 :=
  win 4294967296 (j 37 z o) (by decide +kernel)
private theorem u2294 : ¬P 379031946339 148212091012 :=
  win 65536 (j 15 z o) (by decide +kernel)
private theorem u2295 : ¬P 241592992867 281356077188 :=
  win 65536 (j 15 z o) (by decide +kernel)
private theorem u2296 : ¬P 516470899811 15068104836 :=
  win 4294967296 (j 37 z o) (by decide +kernel)
private theorem u2297 : ¬P 379032011875 148212156548 :=
  win 2147483648 (j 30 z (j 36 z o)) (by decide +kernel)
private theorem u2298 : ¬P 241593058403 281356142724 :=
  win 2147483648 (j 36 z (j 30 z o)) (by decide +kernel)
private theorem u2299 : ¬P 516470965347 15068170372 :=
  win 4294967296 (j 37 z o) (by decide +kernel)
private theorem u2300 : ¬P 379064451105 148244595778 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u2301 : ¬P 379065499681 148245644354 :=
  win 67175488 (j 25 z (j 5 z (j 15 z o))) (by decide +kernel)
private theorem u2302 : ¬P 379064451107 148244595780 :=
  win 68 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u2303 : ¬P 379065499683 148245644356 :=
  win 67175492 (j 25 z (j 1 z (j 5 z (j 15 z o)))) (by decide +kernel)
private theorem u2304 : ¬P 379064452129 148244596802 :=
  win 2048 (j 10 z o) (by decide +kernel)
private theorem u2305 : ¬P 379064452193 148244596866 :=
  win 2178 (j 10 z (j 0 z (j 6 z o))) (by decide +kernel)
private theorem u2306 : ¬P 379064452131 148244596804 :=
  win 2048 (j 10 z o) (by decide +kernel)
private theorem u2307 : ¬P 379064452195 148244596868 :=
  win 2147483648 (j 30 z (j 36 z o)) (by decide +kernel)
private theorem u2308 : ¬P 379065500705 148245645378 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u2309 : ¬P 379065566241 148245710914 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u2310 : ¬P 379065500769 148245645442 :=
  win 67174400 (j 15 z (j 25 z o)) (by decide +kernel)
private theorem u2311 : ¬P 379065566305 148245710978 :=
  win 2230402 (j 10 z (j 20 z (j 0 z (j 6 z (j 16 z o))))) (by decide +kernel)
private theorem u2312 : ¬P 379065500707 148245645380 :=
  win 67174400 (j 15 z (j 25 z o)) (by decide +kernel)
private theorem u2313 : ¬P 379065566243 148245710916 :=
  win 68 (j 5 z (j 1 z o)) (by decide +kernel)
private theorem u2314 : ¬P 379065500771 148245645444 :=
  win 67174400 (j 15 z (j 25 z o)) (by decide +kernel)
private theorem u2315 : ¬P 379065566307 148245710980 :=
  win 2147483648 (j 30 z (j 36 z o)) (by decide +kernel)
private theorem u2316 : ¬P 523014079587 8726382724 :=
  win 134217728 (j 26 (j 11 (j 7 (j 17 (j 2 (j 21 (j 32 (j 33 z (r u2252)) (j 33 (r u2253) (r u2254))) (j 32 (j 33 z (r u2255)) (j 33 (r u2256) (r u2257)))) (j 21 (j 32 (j 33 z (r u2258)) (j 33 (r u2259) (r u2260))) (j 32 (j 33 z (r u2261)) (j 33 (r u2262) (r u2263))))) z) z) (j 21 (j 17 (j 2 (j 7 (j 32 (j 33 z (r u2264)) (j 33 (r u2265) (r u2266))) (j 32 (j 33 z (r u2267)) (j 33 (r u2268) (r u2269)))) (j 7 (j 32 (j 33 z (r u2270)) (j 33 (r u2271) (r u2272))) (j 32 (j 33 z (r u2273)) (j 33 (r u2274) (r u2275))))) z) (j 2 (j 7 (j 17 (j 32 (j 33 z (r u2276)) (j 33 (r u2277) (r u2278))) (j 32 (j 33 z (r u2279)) (j 33 (r u2280) (r u2281)))) (j 17 (j 32 (j 33 z (r u2282)) (j 33 (r u2283) (r u2284))) (j 32 (j 33 z (r u2285)) (j 33 (r u2286) (r u2287))))) (j 7 (j 17 (j 32 (j 33 z (r u2288)) (j 33 (r u2289) (r u2290))) (j 32 (j 33 z (r u2291)) (j 33 (r u2292) (r u2293)))) (j 17 (j 32 (j 33 z (r u2294)) (j 33 (r u2295) (r u2296))) (j 32 (j 33 z (r u2297)) (j 33 (r u2298) (r u2299)))))))) (j 32 (j 33 z (j 11 (j 7 (j 17 (j 2 (j 21 (r u2300) (r u2301)) (j 21 (r u2302) (r u2303))) z) z) (j 21 (j 17 (j 2 (j 7 (r u2304) (r u2305)) (j 7 (r u2306) (r u2307))) z) (j 2 (j 7 (j 17 (r u2308) (r u2309)) (j 17 (r u2310) (r u2311))) (j 7 (j 17 (r u2312) (r u2313)) (j 17 (r u2314) (r u2315))))))) o)) (by decide +kernel)
private theorem u2317 : ¬P 525059784737 6745556034 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u2318 : ¬P 525060833313 6746604610 :=
  win 66624 (j 5 z (j 15 z o)) (by decide +kernel)
private theorem u2319 : ¬P 525059784739 6745556036 :=
  win 4563402752 (j 37 z (j 33 z o)) (by decide +kernel)
private theorem u2320 : ¬P 525060833315 6746604612 :=
  win 66628 (j 1 z (j 5 z (j 15 z o))) (by decide +kernel)
private theorem u2321 : ¬P 525059785761 6745557058 :=
  win 1114176 (j 5 z (j 15 z o)) (by decide +kernel)
private theorem u2322 : ¬P 525059785825 6745557122 :=
  win 4563402752 (j 37 z (j 33 z o)) (by decide +kernel)
private theorem u2323 : ¬P 525059785763 6745557060 :=
  win 1114180 (j 5 z (j 1 z (j 15 z o))) (by decide +kernel)
private theorem u2324 : ¬P 525059785827 6745557124 :=
  win 4563402752 (j 37 z (j 33 z o)) (by decide +kernel)
private theorem u2325 : ¬P 525060834337 6746605634 :=
  win 65536 (j 15 z o) (by decide +kernel)
private theorem u2326 : ¬P 525060899873 6746671170 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u2327 : ¬P 525060834401 6746605698 :=
  win 65536 (j 15 z o) (by decide +kernel)
private theorem u2328 : ¬P 525060899937 6746671234 :=
  win 4563402752 (j 37 z (j 33 z o)) (by decide +kernel)
private theorem u2329 : ¬P 525060834339 6746605636 :=
  win 65536 (j 15 z o) (by decide +kernel)
private theorem u2330 : ¬P 525060899875 6746671172 :=
  win 4563402752 (j 37 z (j 33 z o)) (by decide +kernel)
private theorem u2331 : ¬P 525060834403 6746605700 :=
  win 65536 (j 15 z o) (by decide +kernel)
private theorem u2332 : ¬P 525060899939 6746671236 :=
  win 4563402752 (j 37 z (j 33 z o)) (by decide +kernel)
private theorem u2333 : ¬P 531604014179 404883588 :=
  win 134217728 (j 32 (j 28 (j 11 (j 7 (j 17 (j 2 (j 21 (j 26 (r u2252) (r u2300)) (j 26 (r u2255) (r u2301))) (j 21 (j 26 (r u2258) (r u2302)) (j 26 (r u2261) (r u2303)))) z) z) (j 21 (j 17 (j 2 (j 7 (j 26 (r u2264) (r u2304)) (j 26 (r u2267) (r u2305))) (j 7 (j 26 (r u2270) (r u2306)) (j 26 (r u2273) (r u2307)))) z) (j 2 (j 7 (j 17 (j 26 (r u2276) (r u2308)) (j 26 (r u2279) (r u2309))) (j 17 (j 26 (r u2282) (r u2310)) (j 26 (r u2285) (r u2311)))) (j 7 (j 17 (j 26 (r u2288) (r u2312)) (j 26 (r u2291) (r u2313))) (j 17 (j 26 (r u2294) (r u2314)) (j 26 (r u2297) (r u2315))))))) z) (j 26 (j 11 (j 7 (j 17 (j 2 (j 21 (j 28 (r u2254) (r u2317)) (j 28 (r u2257) (r u2318))) (j 21 (j 28 (r u2260) (r u2319)) (j 28 (r u2263) (r u2320)))) z) z) (j 21 (j 17 (j 2 (j 7 (j 28 (r u2266) (r u2321)) (j 28 (r u2269) (r u2322))) (j 7 (j 28 (r u2272) (r u2323)) (j 28 (r u2275) (r u2324)))) z) (j 2 (j 7 (j 17 (j 28 (r u2278) (r u2325)) (j 28 (r u2281) (r u2326))) (j 17 (j 28 (r u2284) (r u2327)) (j 28 (r u2287) (r u2328)))) (j 7 (j 17 (j 28 (r u2290) (r u2329)) (j 28 (r u2293) (r u2330))) (j 17 (j 28 (r u2296) (r u2331)) (j 28 (r u2299) (r u2332))))))) o)) (by decide +kernel)
private theorem u2334 : ¬P 523016111137 8728414274 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u2335 : ¬P 523016176673 8728479810 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u2336 : ¬P 523016111201 8728414338 :=
  win 2178 (j 10 z (j 0 z (j 6 z o))) (by decide +kernel)
private theorem u2337 : ¬P 379031945248 148212089921 :=
  win 2097152 (j 20 z o) (by decide +kernel)
private theorem u2338 : ¬P 241592991776 281356076097 :=
  win 2097152 (j 20 z o) (by decide +kernel)
private theorem u2339 : ¬P 516470898720 15068103745 :=
  win 4294967296 (j 37 z o) (by decide +kernel)
private theorem u2340 : ¬P 379031946272 148212090945 :=
  win 65601 (j 15 z (j 5 z o)) (by decide +kernel)
private theorem u2341 : ¬P 241592992800 281356077121 :=
  win 65601 (j 15 z (j 5 z o)) (by decide +kernel)
private theorem u2342 : ¬P 516470899744 15068104769 :=
  win 65601 (j 15 z (j 5 z o)) (by decide +kernel)
private theorem u2343 : ¬P 379032011808 148212156481 :=
  win 2230272 (j 10 z (j 16 z (j 20 z o))) (by decide +kernel)
private theorem u2344 : ¬P 241593058336 281356142657 :=
  win 2230272 (j 10 z (j 16 z (j 20 z o))) (by decide +kernel)
private theorem u2345 : ¬P 516470965280 15068170305 :=
  win 4294967296 (j 37 z o) (by decide +kernel)
private theorem u2346 : ¬P 379065499680 148245644353 :=
  win 2097152 (j 20 z o) (by decide +kernel)
private theorem u2347 : ¬P 379067596832 148247741505 :=
  win 71368704 (j 25 z (j 15 z (j 21 z o))) (by decide +kernel)
private theorem u2348 : ¬P 379067596833 148247741506 :=
  win 71369792 (j 25 z (j 5 z (j 15 z (j 21 z o)))) (by decide +kernel)
private theorem u2349 : ¬P 379065500704 148245645377 :=
  win 65601 (j 15 z (j 5 z o)) (by decide +kernel)
private theorem u2350 : ¬P 379067597856 148247742529 :=
  win 71368769 (j 15 z (j 25 z (j 5 z (j 21 z o)))) (by decide +kernel)
private theorem u2351 : ¬P 379065566240 148245710913 :=
  win 2230272 (j 10 z (j 20 z (j 16 z o))) (by decide +kernel)
private theorem u2352 : ¬P 379067663392 148247808065 :=
  win 2147483648 (j 30 z (j 36 z o)) (by decide +kernel)
private theorem u2353 : ¬P 379067597857 148247742530 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u2354 : ¬P 379067663393 148247808066 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u2355 : ¬P 379067597921 148247742594 :=
  win 71368704 (j 15 z (j 25 z (j 21 z o))) (by decide +kernel)
private theorem u2356 : ¬P 379067663457 148247808130 :=
  win 2147483648 (j 30 z (j 36 z o)) (by decide +kernel)
private theorem u2357 : ¬P 523016176737 8728479874 :=
  win 134217728 (j 26 (j 22 (j 11 (j 7 (j 17 (j 1 (j 32 (j 33 z (r u2337)) (j 33 (r u2338) (r u2339))) (j 32 (j 33 z (r u2255)) (j 33 (r u2256) (r u2257)))) z) z) (j 1 (j 7 (j 17 (j 32 (j 33 z (r u2340)) (j 33 (r u2341) (r u2342))) (j 32 (j 33 z (r u2343)) (j 33 (r u2344) (r u2345)))) z) (j 7 (j 17 (j 32 (j 33 z (r u2276)) (j 33 (r u2277) (r u2278))) (j 32 (j 33 z (r u2279)) (j 33 (r u2280) (r u2281)))) (j 17 (j 32 (j 33 z (r u2282)) (j 33 (r u2283) (r u2284))) (j 32 (j 33 z (r u2285)) (j 33 (r u2286) (r u2287))))))) z) (j 32 (j 33 z (j 11 (j 7 (j 17 (j 1 (j 22 (r u2346) (r u2347)) (j 22 (r u2301) (r u2348))) z) z) (j 1 (j 7 (j 17 (j 22 (r u2349) (r u2350)) (j 22 (r u2351) (r u2352))) z) (j 7 (j 17 (j 22 (r u2308) (r u2353)) (j 22 (r u2309) (r u2354))) (j 17 (j 22 (r u2310) (r u2355)) (j 22 (r u2311) (r u2356))))))) o)) (by decide +kernel)
private theorem u2358 : ¬P 523016111139 8728414276 :=
  win 68 (j 5 z (j 1 z o)) (by decide +kernel)
private theorem u2359 : ¬P 523016176675 8728479812 :=
  win 68 (j 5 z (j 1 z o)) (by decide +kernel)
private theorem u2360 : ¬P 243772949537 279241066562 :=
  win 34818 (j 0 z (j 10 z o)) (by decide +kernel)
private theorem u2361 : ¬P 243772949601 279241066626 :=
  win 34946 (j 0 z (j 6 z (j 10 z o))) (by decide +kernel)
private theorem u2362 : ¬P 243772949539 279241066564 :=
  win 68 (j 5 z (j 1 z o)) (by decide +kernel)
private theorem u2363 : ¬P 35433480225 70900515906 :=
  win 2181039168 (j 5 z (j 30 z o)) (by decide +kernel)
private theorem u2364 : ¬P 35433480227 70900515908 :=
  win 2181039172 (j 1 z (j 5 z (j 30 z o))) (by decide +kernel)
private theorem u2365 : ¬P 37580963873 73115108418 :=
  win 73081553984 (j 5 z (j 31 z (j 35 z o))) (by decide +kernel)
private theorem u2366 : ¬P 35467034657 70935118914 :=
  win 68787635264 (j 5 z (j 25 z (j 35 z o))) (by decide +kernel)
private theorem u2367 : ¬P 37614518305 73082602562 :=
  win 73082602560 (j 5 z (j 25 z (j 31 z (j 35 z o)))) (by decide +kernel)
private theorem u2368 : ¬P 37580963875 73115108420 :=
  win 73081553988 (j 1 z (j 5 z (j 31 z (j 35 z o)))) (by decide +kernel)
private theorem u2369 : ¬P 35467034659 70935118916 :=
  win 68787635268 (j 1 z (j 5 z (j 25 z (j 35 z o)))) (by decide +kernel)
private theorem u2370 : ¬P 37614518307 73082602564 :=
  win 73082602564 (j 1 z (j 5 z (j 25 z (j 31 z (j 35 z o))))) (by decide +kernel)
private theorem u2371 : ¬P 35433481249 70900549698 :=
  win 2181072898 (j 0 z (j 10 z (j 30 z o))) (by decide +kernel)
private theorem u2372 : ¬P 35433480289 70900518018 :=
  win 2181040258 (j 0 z (j 6 z (j 30 z o))) (by decide +kernel)
private theorem u2373 : ¬P 35433481313 70900549762 :=
  win 2181073026 (j 0 z (j 6 z (j 10 z (j 30 z o)))) (by decide +kernel)
private theorem u2374 : ¬P 35433481251 70900549700 :=
  win 2181038080 (j 30 z o) (by decide +kernel)
private theorem u2375 : ¬P 35433480291 70900518020 :=
  win 2181038080 (j 30 z o) (by decide +kernel)
private theorem u2376 : ¬P 35433481315 70900549764 :=
  win 2181038080 (j 30 z o) (by decide +kernel)
private theorem u2377 : ¬P 37580964897 73115142210 :=
  win 73081587714 (j 0 z (j 10 z (j 31 z (j 35 z o)))) (by decide +kernel)
private theorem u2378 : ¬P 35467035681 70935152706 :=
  win 68787668994 (j 0 z (j 10 z (j 25 z (j 35 z o)))) (by decide +kernel)
private theorem u2379 : ¬P 37614519329 73082636354 :=
  win 73082636290 (j 0 z (j 10 z (j 25 z (j 31 z (j 35 z o))))) (by decide +kernel)
private theorem u2380 : ¬P 37580963937 73115110530 :=
  win 73081555074 (j 0 z (j 6 z (j 31 z (j 35 z o)))) (by decide +kernel)
private theorem u2381 : ¬P 35467034721 70935121026 :=
  win 68787636354 (j 0 z (j 6 z (j 25 z (j 35 z o)))) (by decide +kernel)
private theorem u2382 : ¬P 37614518369 73082604674 :=
  win 73082603650 (j 0 z (j 6 z (j 25 z (j 31 z (j 35 z o))))) (by decide +kernel)
private theorem u2383 : ¬P 37580964961 73115142274 :=
  win 73081587842 (j 0 z (j 6 z (j 10 z (j 31 z (j 35 z o))))) (by decide +kernel)
private theorem u2384 : ¬P 35467035745 70935152770 :=
  win 68787669122 (j 0 z (j 6 z (j 10 z (j 25 z (j 35 z o))))) (by decide +kernel)
private theorem u2385 : ¬P 37614519393 73082636418 :=
  win 73082636418 (j 0 z (j 6 z (j 10 z (j 25 z (j 31 z (j 35 z o)))))) (by decide +kernel)
private theorem u2386 : ¬P 37580964899 73115142212 :=
  win 73081552896 (j 31 z (j 35 z o)) (by decide +kernel)
private theorem u2387 : ¬P 35467035683 70935152708 :=
  win 68787634176 (j 25 z (j 35 z o)) (by decide +kernel)
private theorem u2388 : ¬P 37614519331 73082636356 :=
  win 73082601472 (j 25 z (j 31 z (j 35 z o))) (by decide +kernel)
private theorem u2389 : ¬P 37580963939 73115110532 :=
  win 73081552896 (j 31 z (j 35 z o)) (by decide +kernel)
private theorem u2390 : ¬P 35467034723 70935121028 :=
  win 68787634176 (j 25 z (j 35 z o)) (by decide +kernel)
private theorem u2391 : ¬P 37614518371 73082604676 :=
  win 73082601472 (j 25 z (j 31 z (j 35 z o))) (by decide +kernel)
private theorem u2392 : ¬P 37580964963 73115142276 :=
  win 73081552896 (j 31 z (j 35 z o)) (by decide +kernel)
private theorem u2393 : ¬P 35467035747 70935152772 :=
  win 68787634176 (j 25 z (j 35 z o)) (by decide +kernel)
private theorem u2394 : ¬P 37614519395 73082636420 :=
  win 73082601472 (j 25 z (j 31 z (j 35 z o))) (by decide +kernel)
private theorem u2395 : ¬P 243772949603 279241066628 :=
  win 274877906944 (j 37 (j 11 (j 7 (j 15 (j 26 (j 20 (j 32 (j 2 (r u2363) (r u2364)) z) z) (j 2 (j 20 (j 32 z (r u2365)) (j 32 (r u2366) (r u2367))) (j 20 (j 32 z (r u2368)) (j 32 (r u2369) (r u2370))))) z) z) (j 26 (j 20 (j 32 (j 2 (j 7 (j 15 z (r u2371)) (j 15 (r u2372) (r u2373))) (j 7 (j 15 z (r u2374)) (j 15 (r u2375) (r u2376)))) z) z) (j 2 (j 7 (j 15 z (j 20 (j 32 z (r u2377)) (j 32 (r u2378) (r u2379)))) (j 15 (j 20 (j 32 z (r u2380)) (j 32 (r u2381) (r u2382))) (j 20 (j 32 z (r u2383)) (j 32 (r u2384) (r u2385))))) (j 7 (j 15 z (j 20 (j 32 z (r u2386)) (j 32 (r u2387) (r u2388)))) (j 15 (j 20 (j 32 z (r u2389)) (j 32 (r u2390) (r u2391))) (j 20 (j 32 z (r u2392)) (j 32 (r u2393) (r u2394)))))))) o) (by decide +kernel)
private theorem u2396 : ¬P 518650856481 12953094210 :=
  win 34818 (j 0 z (j 10 z o)) (by decide +kernel)
private theorem u2397 : ¬P 522945823777 8792344642 :=
  win 34818 (j 0 z (j 10 z o)) (by decide +kernel)
private theorem u2398 : ¬P 518650856545 12953094274 :=
  win 34946 (j 0 z (j 6 z (j 10 z o))) (by decide +kernel)
private theorem u2399 : ¬P 522945823841 8792344706 :=
  win 34946 (j 0 z (j 6 z (j 10 z o))) (by decide +kernel)
private theorem u2400 : ¬P 518650856483 12953094212 :=
  win 68 (j 5 z (j 1 z o)) (by decide +kernel)
private theorem u2401 : ¬P 522945823779 8792344644 :=
  win 68 (j 5 z (j 1 z o)) (by decide +kernel)
private theorem u2402 : ¬P 103079215137 140660180034 :=
  win 139586438208 (j 5 z (j 36 z o)) (by decide +kernel)
private theorem u2403 : ¬P 103079215139 140660180036 :=
  win 139586438212 (j 1 z (j 5 z (j 36 z o))) (by decide +kernel)
private theorem u2404 : ¬P 240518168609 282394100802 :=
  win 280246617152 (j 5 z (j 35 z (j 37 z o))) (by decide +kernel)
private theorem u2405 : ¬P 105226698785 142874772546 :=
  win 5435819072 (j 5 z (j 31 z (j 35 z o))) (by decide +kernel)
private theorem u2406 : ¬P 242665652257 280313726018 :=
  win 280313726016 (j 5 z (j 31 z (j 35 z (j 37 z o)))) (by decide +kernel)
private theorem u2407 : ¬P 240518168611 282394100804 :=
  win 280246617156 (j 1 z (j 5 z (j 35 z (j 37 z o)))) (by decide +kernel)
private theorem u2408 : ¬P 105226698787 142874772548 :=
  win 5435819076 (j 1 z (j 5 z (j 31 z (j 35 z o)))) (by decide +kernel)
private theorem u2409 : ¬P 242665652259 280313726020 :=
  win 280313726020 (j 1 z (j 5 z (j 31 z (j 35 z (j 37 z o))))) (by decide +kernel)
private theorem u2410 : ¬P 103079216161 140660213826 :=
  win 139586471938 (j 0 z (j 10 z (j 36 z o))) (by decide +kernel)
private theorem u2411 : ¬P 103079215201 140660182146 :=
  win 139586439298 (j 0 z (j 6 z (j 36 z o))) (by decide +kernel)
private theorem u2412 : ¬P 103079216225 140660213890 :=
  win 139586472066 (j 0 z (j 6 z (j 10 z (j 36 z o)))) (by decide +kernel)
private theorem u2413 : ¬P 103079216163 140660213828 :=
  win 139586437120 (j 36 z o) (by decide +kernel)
private theorem u2414 : ¬P 103079215203 140660182148 :=
  win 139586437120 (j 36 z o) (by decide +kernel)
private theorem u2415 : ¬P 103079216227 140660213892 :=
  win 139586437120 (j 36 z o) (by decide +kernel)
private theorem u2416 : ¬P 240518169633 282394134594 :=
  win 280246650882 (j 0 z (j 10 z (j 35 z (j 37 z o)))) (by decide +kernel)
private theorem u2417 : ¬P 105226699809 142874806338 :=
  win 5435852802 (j 0 z (j 10 z (j 31 z (j 35 z o)))) (by decide +kernel)
private theorem u2418 : ¬P 242665653281 280313759810 :=
  win 280313759746 (j 0 z (j 10 z (j 31 z (j 35 z (j 37 z o))))) (by decide +kernel)
private theorem u2419 : ¬P 240518168673 282394102914 :=
  win 280246618242 (j 0 z (j 6 z (j 35 z (j 37 z o)))) (by decide +kernel)
private theorem u2420 : ¬P 105226698849 142874774658 :=
  win 5435820162 (j 0 z (j 6 z (j 31 z (j 35 z o)))) (by decide +kernel)
private theorem u2421 : ¬P 242665652321 280313728130 :=
  win 280313727106 (j 0 z (j 6 z (j 31 z (j 35 z (j 37 z o))))) (by decide +kernel)
private theorem u2422 : ¬P 240518169697 282394134658 :=
  win 280246651010 (j 0 z (j 6 z (j 10 z (j 35 z (j 37 z o))))) (by decide +kernel)
private theorem u2423 : ¬P 105226699873 142874806402 :=
  win 5435852930 (j 0 z (j 6 z (j 10 z (j 31 z (j 35 z o))))) (by decide +kernel)
private theorem u2424 : ¬P 242665653345 280313759874 :=
  win 280313759874 (j 0 z (j 6 z (j 10 z (j 31 z (j 35 z (j 37 z o)))))) (by decide +kernel)
private theorem u2425 : ¬P 240518169635 282394134596 :=
  win 280246616064 (j 35 z (j 37 z o)) (by decide +kernel)
private theorem u2426 : ¬P 105226699811 142874806340 :=
  win 5435817984 (j 31 z (j 35 z o)) (by decide +kernel)
private theorem u2427 : ¬P 242665653283 280313759812 :=
  win 280313724928 (j 31 z (j 35 z (j 37 z o))) (by decide +kernel)
private theorem u2428 : ¬P 240518168675 282394102916 :=
  win 280246616064 (j 35 z (j 37 z o)) (by decide +kernel)
private theorem u2429 : ¬P 105226698851 142874774660 :=
  win 5435817984 (j 31 z (j 35 z o)) (by decide +kernel)
private theorem u2430 : ¬P 242665652323 280313728132 :=
  win 280313724928 (j 31 z (j 35 z (j 37 z o))) (by decide +kernel)
private theorem u2431 : ¬P 240518169699 282394134660 :=
  win 280246616064 (j 35 z (j 37 z o)) (by decide +kernel)
private theorem u2432 : ¬P 105226699875 142874806404 :=
  win 5435817984 (j 31 z (j 35 z o)) (by decide +kernel)
private theorem u2433 : ¬P 242665653347 280313759876 :=
  win 280313724928 (j 31 z (j 35 z (j 37 z o))) (by decide +kernel)
private theorem u2434 : ¬P 104152956961 139619992642 :=
  win 139619992640 (j 5 z (j 30 z (j 36 z o))) (by decide +kernel)
private theorem u2435 : ¬P 106300440609 141834585154 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u2436 : ¬P 104152956963 139619992644 :=
  win 139619992644 (j 1 z (j 5 z (j 30 z (j 36 z o)))) (by decide +kernel)
private theorem u2437 : ¬P 106300440611 141834585156 :=
  win 1092 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u2438 : ¬P 104152957985 139620026434 :=
  win 139620026370 (j 0 z (j 10 z (j 30 z (j 36 z o)))) (by decide +kernel)
private theorem u2439 : ¬P 106300441633 141834618946 :=
  win 34818 (j 0 z (j 10 z o)) (by decide +kernel)
private theorem u2440 : ¬P 104152957025 139619994754 :=
  win 139619993730 (j 0 z (j 6 z (j 30 z (j 36 z o)))) (by decide +kernel)
private theorem u2441 : ¬P 106300440673 141834587266 :=
  win 2178 (j 0 z (j 6 z o)) (by decide +kernel)
private theorem u2442 : ¬P 104152958049 139620026498 :=
  win 139620026498 (j 0 z (j 6 z (j 10 z (j 30 z (j 36 z o))))) (by decide +kernel)
private theorem u2443 : ¬P 106300441697 141834619010 :=
  win 34946 (j 0 z (j 6 z (j 10 z o))) (by decide +kernel)
private theorem u2444 : ¬P 104152957987 139620026436 :=
  win 139619991552 (j 30 z (j 36 z o)) (by decide +kernel)
private theorem u2445 : ¬P 106300441635 141834618948 :=
  win 137472507904 (j 30 z (j 36 z o)) (by decide +kernel)
private theorem u2446 : ¬P 104152957027 139619994756 :=
  win 139619991552 (j 30 z (j 36 z o)) (by decide +kernel)
private theorem u2447 : ¬P 106300440675 141834587268 :=
  win 137472507904 (j 30 z (j 36 z o)) (by decide +kernel)
private theorem u2448 : ¬P 104152958051 139620026500 :=
  win 139619991552 (j 30 z (j 36 z o)) (by decide +kernel)
private theorem u2449 : ¬P 106300441699 141834619012 :=
  win 137472507904 (j 30 z (j 36 z o)) (by decide +kernel)
private theorem u2450 : ¬P 518650856547 12953094276 :=
  win 8590983168 (j 25 (j 11 (j 7 (j 15 (j 32 (j 26 (j 38 (j 2 (r u2402) (r u2403)) z) z) (j 2 (j 26 (j 38 z (r u2404)) (j 38 (r u2405) (r u2406))) (j 26 (j 38 z (r u2407)) (j 38 (r u2408) (r u2409))))) z) z) (j 32 (j 26 (j 38 (j 2 (j 7 (j 15 z (r u2410)) (j 15 (r u2411) (r u2412))) (j 7 (j 15 z (r u2413)) (j 15 (r u2414) (r u2415)))) z) z) (j 2 (j 7 (j 15 z (j 26 (j 38 z (r u2416)) (j 38 (r u2417) (r u2418)))) (j 15 (j 26 (j 38 z (r u2419)) (j 38 (r u2420) (r u2421))) (j 26 (j 38 z (r u2422)) (j 38 (r u2423) (r u2424))))) (j 7 (j 15 z (j 26 (j 38 z (r u2425)) (j 38 (r u2426) (r u2427)))) (j 15 (j 26 (j 38 z (r u2428)) (j 38 (r u2429) (r u2430))) (j 26 (j 38 z (r u2431)) (j 38 (r u2432) (r u2433)))))))) (j 38 (j 11 (j 7 (j 15 (j 2 (j 26 (j 32 (r u2434) z) (j 32 z (r u2435))) (j 26 (j 32 (r u2436) z) (j 32 z (r u2437)))) z) z) (j 2 (j 7 (j 15 z (j 26 (j 32 (r u2438) z) (j 32 z (r u2439)))) (j 15 (j 26 (j 32 (r u2440) z) (j 32 z (r u2441))) (j 26 (j 32 (r u2442) z) (j 32 z (r u2443))))) (j 7 (j 15 z (j 26 (j 32 (r u2444) z) (j 32 z (r u2445)))) (j 15 (j 26 (j 32 (r u2446) z) (j 32 z (r u2447))) (j 26 (j 32 (r u2448) z) (j 32 z (r u2449))))))) o)) (by decide +kernel)
private theorem u2451 : ¬P 522945823843 8792344708 :=
  win 8725200896 (j 32 (j 26 (j 38 (j 11 (j 7 (j 15 (j 2 (j 25 (r u2402) (r u2434)) (j 25 (r u2403) (r u2436))) z) z) (j 2 (j 7 (j 15 z (j 25 (r u2410) (r u2438))) (j 15 (j 25 (r u2411) (r u2440)) (j 25 (r u2412) (r u2442)))) (j 7 (j 15 z (j 25 (r u2413) (r u2444))) (j 15 (j 25 (r u2414) (r u2446)) (j 25 (r u2415) (r u2448)))))) z) z) (j 25 (j 11 (j 7 (j 15 (j 2 (j 26 (j 38 z (r u2404)) (j 38 (r u2405) (r u2406))) (j 26 (j 38 z (r u2407)) (j 38 (r u2408) (r u2409)))) z) z) (j 2 (j 7 (j 15 z (j 26 (j 38 z (r u2416)) (j 38 (r u2417) (r u2418)))) (j 15 (j 26 (j 38 z (r u2419)) (j 38 (r u2420) (r u2421))) (j 26 (j 38 z (r u2422)) (j 38 (r u2423) (r u2424))))) (j 7 (j 15 z (j 26 (j 38 z (r u2425)) (j 38 (r u2426) (r u2427)))) (j 15 (j 26 (j 38 z (r u2428)) (j 38 (r u2429) (r u2430))) (j 26 (j 38 z (r u2431)) (j 38 (r u2432) (r u2433))))))) (j 38 (j 26 z (j 11 (j 7 (j 15 (j 2 (r u2435) (r u2437)) z) z) (j 2 (j 7 (j 15 z (r u2439)) (j 15 (r u2441) (r u2443))) (j 7 (j 15 z (r u2445)) (j 15 (r u2447) (r u2449)))))) o))) (by decide +kernel)
private theorem u2452 : ¬P 523016111203 8728414340 :=
  win 4259840 (j 15 (j 27 (j 21 (j 2 (j 7 (j 11 (j 33 (r u2218) (r u2219)) z) (j 11 z (j 33 (r u2220) (r u2221)))) (j 7 (j 11 (j 33 (r u2222) (r u2223)) z) (j 11 z (j 33 (r u2224) (r u2225))))) z) (j 33 (j 21 z (j 2 (j 7 (j 11 (r u2226) z) (j 11 z (r u2227))) (j 7 (j 11 (r u2228) z) (j 11 z (r u2229))))) (j 2 (j 7 (j 11 (j 21 (r u2230) (r u2231)) z) (j 11 z (j 21 (r u2232) (r u2233)))) (j 7 (j 11 (j 21 (r u2234) (r u2235)) z) (j 11 z (j 21 (r u2236) (r u2237))))))) (j 21 (j 11 z (j 33 (j 27 (j 2 (j 7 (r u2360) (r u2361)) (j 7 (r u2362) (r u2395))) z) (j 2 (j 7 (j 27 (r u2396) (r u2397)) (j 27 (r u2398) (r u2399))) (j 7 (j 27 (r u2400) (r u2401)) (j 27 (r u2450) (r u2451)))))) o)) (by decide +kernel)
private theorem u2453 : ¬P 243772981281 279241098306 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u2454 : ¬P 243772981283 279241098308 :=
  win 68 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u2455 : ¬P 518650888225 12953125954 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u2456 : ¬P 522945855521 8792376386 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u2457 : ¬P 518650888227 12953125956 :=
  win 68 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u2458 : ¬P 522945855523 8792376388 :=
  win 68 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u2459 : ¬P 243772982305 279241099330 :=
  win 2048 (j 10 z o) (by decide +kernel)
private theorem u2460 : ¬P 243772982369 279241099394 :=
  win 2178 (j 10 z (j 0 z (j 6 z o))) (by decide +kernel)
private theorem u2461 : ¬P 243772982307 279241099332 :=
  win 2048 (j 10 z o) (by decide +kernel)
private theorem u2462 : ¬P 241591910433 281353913410 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u2463 : ¬P 241591910497 281353915522 :=
  win 2178 (j 0 z (j 6 z o)) (by decide +kernel)
private theorem u2464 : ¬P 241591910435 281353913412 :=
  win 1092 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u2465 : ¬P 241591910499 281353915524 :=
  win 2181038080 (j 36 z (j 30 z o)) (by decide +kernel)
private theorem u2466 : ¬P 104186511393 139654595650 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u2467 : ¬P 104186511457 139654597762 :=
  win 2178 (j 0 z (j 6 z o)) (by decide +kernel)
private theorem u2468 : ¬P 104186511395 139654595652 :=
  win 1092 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u2469 : ¬P 104186511459 139654597764 :=
  win 139586437120 (j 30 z (j 36 z o)) (by decide +kernel)
private theorem u2470 : ¬P 243739394081 279273538626 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u2471 : ¬P 106333995041 141802079298 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u2472 : ¬P 243739394145 279273540738 :=
  win 2178 (j 0 z (j 6 z o)) (by decide +kernel)
private theorem u2473 : ¬P 106333995105 141802081410 :=
  win 2178 (j 0 z (j 6 z o)) (by decide +kernel)
private theorem u2474 : ¬P 243739394083 279273538628 :=
  win 1092 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u2475 : ¬P 106333995043 141802079300 :=
  win 1092 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u2476 : ¬P 243739394147 279273540740 :=
  win 1028 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u2477 : ¬P 106333995107 141802081412 :=
  win 1028 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u2478 : ¬P 243772982371 279241099396 :=
  win 65536 (j 15 (j 26 (j 20 (j 2 (j 7 (j 11 (j 32 (j 38 (r u2434) z) (j 38 z (r u2462))) z) (j 11 z (j 32 (j 38 (r u2440) z) (j 38 z (r u2463))))) (j 7 (j 11 (j 32 (j 38 (r u2436) z) (j 38 z (r u2464))) z) (j 11 z (j 32 (j 38 (r u2446) z) (j 38 z (r u2465)))))) z) (j 32 (j 20 z (j 38 (j 2 (j 7 (j 11 (r u2466) z) (j 11 z (r u2467))) (j 7 (j 11 (r u2468) z) (j 11 z (r u2469)))) z)) (j 2 (j 7 (j 11 (j 20 (j 38 (r u2435) (r u2470)) (j 38 (r u2471) (r u2218))) z) (j 11 z (j 20 (j 38 (r u2441) (r u2472)) (j 38 (r u2473) (r u2220))))) (j 7 (j 11 (j 20 (j 38 (r u2437) (r u2474)) (j 38 (r u2475) (r u2222))) z) (j 11 z (j 20 (j 38 (r u2447) (r u2476)) (j 38 (r u2477) (r u2224)))))))) o) (by decide +kernel)
private theorem u2479 : ¬P 518650889249 12953126978 :=
  win 2048 (j 10 z o) (by decide +kernel)
private theorem u2480 : ¬P 522945856545 8792377410 :=
  win 2048 (j 10 z o) (by decide +kernel)
private theorem u2481 : ¬P 518650889313 12953127042 :=
  win 2178 (j 10 z (j 0 z (j 6 z o))) (by decide +kernel)
private theorem u2482 : ¬P 522945856609 8792377474 :=
  win 2178 (j 10 z (j 0 z (j 6 z o))) (by decide +kernel)
private theorem u2483 : ¬P 518650889251 12953126980 :=
  win 2048 (j 10 z o) (by decide +kernel)
private theorem u2484 : ¬P 522945856547 8792377412 :=
  win 2048 (j 10 z o) (by decide +kernel)
private theorem u2485 : ¬P 379030863905 148209927234 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u2486 : ¬P 516469817377 15065941058 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u2487 : ¬P 379030863969 148209929346 :=
  win 2178 (j 0 z (j 6 z o)) (by decide +kernel)
private theorem u2488 : ¬P 516469817441 15065943170 :=
  win 2178 (j 0 z (j 6 z o)) (by decide +kernel)
private theorem u2489 : ¬P 379030863907 148209927236 :=
  win 1092 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u2490 : ¬P 516469817379 15065941060 :=
  win 1092 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u2491 : ¬P 379030863971 148209929348 :=
  win 2181038080 (j 30 z (j 36 z o)) (by decide +kernel)
private theorem u2492 : ¬P 516469817443 15065943172 :=
  win 4294967296 (j 37 z o) (by decide +kernel)
private theorem u2493 : ¬P 379064418337 148244530242 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u2494 : ¬P 379064418401 148244532354 :=
  win 2178 (j 0 z (j 6 z o)) (by decide +kernel)
private theorem u2495 : ¬P 379064418339 148244530244 :=
  win 1092 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u2496 : ¬P 379064418403 148244532356 :=
  win 1028 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u2497 : ¬P 518617301025 12985566274 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u2498 : ¬P 518617301089 12985568386 :=
  win 2178 (j 0 z (j 6 z o)) (by decide +kernel)
private theorem u2499 : ¬P 518617301027 12985566276 :=
  win 1092 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u2500 : ¬P 518617301091 12985568388 :=
  win 1028 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u2501 : ¬P 518650889315 12953127044 :=
  win 65536 (j 15 (j 26 (j 20 (j 2 (j 7 (j 11 (j 32 (j 33 z (r u2485)) (j 33 (r u2462) (r u2486))) z) (j 11 z (j 32 (j 33 z (r u2487)) (j 33 (r u2463) (r u2488))))) (j 7 (j 11 (j 32 (j 33 z (r u2489)) (j 33 (r u2464) (r u2490))) z) (j 11 z (j 32 (j 33 z (r u2491)) (j 33 (r u2465) (r u2492)))))) z) (j 32 (j 20 z (j 33 z (j 2 (j 7 (j 11 (r u2493) z) (j 11 z (r u2494))) (j 7 (j 11 (r u2495) z) (j 11 z (r u2496)))))) (j 2 (j 7 (j 11 (j 20 (j 33 (r u2470) (r u2497)) (j 33 (r u2218) (r u2219))) z) (j 11 z (j 20 (j 33 (r u2472) (r u2498)) (j 33 (r u2220) (r u2221))))) (j 7 (j 11 (j 20 (j 33 (r u2474) (r u2499)) (j 33 (r u2222) (r u2223))) z) (j 11 z (j 20 (j 33 (r u2476) (r u2500)) (j 33 (r u2224) (r u2225)))))))) o) (by decide +kernel)
private theorem u2502 : ¬P 520764784673 10905191490 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u2503 : ¬P 520764784737 10905193602 :=
  win 2178 (j 0 z (j 6 z o)) (by decide +kernel)
private theorem u2504 : ¬P 520764784675 10905191492 :=
  win 1092 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u2505 : ¬P 520764784739 10905193604 :=
  win 1028 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u2506 : ¬P 522912268321 8824816706 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u2507 : ¬P 522912268385 8824818818 :=
  win 2178 (j 0 z (j 6 z o)) (by decide +kernel)
private theorem u2508 : ¬P 522912268323 8824816708 :=
  win 1092 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u2509 : ¬P 522912268387 8824818820 :=
  win 1028 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u2510 : ¬P 522945856611 8792377476 :=
  win 65536 (j 15 (j 26 (j 20 (j 33 (j 27 (j 2 (j 7 (j 11 (r u2462) z) (j 11 z (r u2463))) (j 7 (j 11 (r u2464) z) (j 11 z (r u2465)))) z) (j 2 (j 7 (j 11 (j 27 (r u2486) (r u2502)) z) (j 11 z (j 27 (r u2488) (r u2503)))) (j 7 (j 11 (j 27 (r u2490) (r u2504)) z) (j 11 z (j 27 (r u2492) (r u2505)))))) z) (j 33 (j 27 (j 2 (j 7 (j 11 (j 20 (r u2470) (r u2218)) z) (j 11 z (j 20 (r u2472) (r u2220)))) (j 7 (j 11 (j 20 (r u2474) (r u2222)) z) (j 11 z (j 20 (r u2476) (r u2224))))) z) (j 2 (j 7 (j 11 (j 20 (j 27 (r u2497) (r u2506)) (j 27 (r u2219) (r u2230))) z) (j 11 z (j 20 (j 27 (r u2498) (r u2507)) (j 27 (r u2221) (r u2232))))) (j 7 (j 11 (j 20 (j 27 (r u2499) (r u2508)) (j 27 (r u2223) (r u2234))) z) (j 11 z (j 20 (j 27 (r u2500) (r u2509)) (j 27 (r u2225) (r u2236)))))))) o) (by decide +kernel)
private theorem u2511 : ¬P 523016176739 8728479876 :=
  win 4194304 (j 21 (j 17 (j 11 (j 7 (j 33 (j 27 (j 2 (r u2453) (r u2454)) z) (j 2 (j 27 (r u2455) (r u2456)) (j 27 (r u2457) (r u2458)))) z) (j 33 (j 27 (j 2 (j 7 (r u2459) (r u2460)) (j 7 (r u2461) (r u2478))) z) (j 2 (j 7 (j 27 (r u2479) (r u2480)) (j 27 (r u2481) (r u2482))) (j 7 (j 27 (r u2483) (r u2484)) (j 27 (r u2501) (r u2510)))))) z) o) (by decide +kernel)
private theorem u2512 : ¬P 531740263457 272697410 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u2513 : ¬P 531740328993 272762946 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u2514 : ¬P 531740263521 272697474 :=
  win 2178 (j 10 z (j 0 z (j 6 z o))) (by decide +kernel)
private theorem u2515 : ¬P 379031912480 148212057153 :=
  win 2147483648 (j 30 z (j 36 z o)) (by decide +kernel)
private theorem u2516 : ¬P 241592959008 281356043329 :=
  win 2147483648 (j 36 z (j 30 z o)) (by decide +kernel)
private theorem u2517 : ¬P 516470865952 15068070977 :=
  win 4294967296 (j 37 z o) (by decide +kernel)
private theorem u2518 : ¬P 379064418336 148244530241 :=
  win 2147483648 (j 30 z (j 36 z o)) (by decide +kernel)
private theorem u2519 : ¬P 379030863904 148209927233 :=
  win 2181038080 (j 30 z (j 36 z o)) (by decide +kernel)
private theorem u2520 : ¬P 379065466912 148245611585 :=
  win 2129920 (j 20 (j 31 z (j 37 z (j 0 z (j 6 z (j 10 z (j 33 z (j 26 (r u2519) z))))))) o) (by decide +kernel)
private theorem u2521 : ¬P 523013980192 8726283329 :=
  win 134217728 (j 26 (j 0 z (j 6 z (j 10 z (j 15 z (j 21 z (j 32 (j 33 z (r u2515)) (j 33 (r u2516) (r u2517)))))))) (j 32 (j 0 z (j 6 z (j 10 z (j 33 z (j 15 (j 21 (r u2518) z) (j 21 z (r u2520))))))) o)) (by decide +kernel)
private theorem u2522 : ¬P 35433480224 70900515905 :=
  win 2181038080 (j 30 z o) (by decide +kernel)
private theorem u2523 : ¬P 37580963872 73115108417 :=
  win 73081552896 (j 31 z (j 35 z o)) (by decide +kernel)
private theorem u2524 : ¬P 35467034656 70935118913 :=
  win 68787634176 (j 25 z (j 35 z o)) (by decide +kernel)
private theorem u2525 : ¬P 37614518304 73082602561 :=
  win 73082601472 (j 25 z (j 31 z (j 35 z o))) (by decide +kernel)
private theorem u2526 : ¬P 243772948512 279241032769 :=
  win 274877906944 (j 37 (j 0 z (j 6 z (j 10 z (j 26 (j 20 (j 32 (r u2522) z) z) (j 20 (j 32 z (r u2523)) (j 32 (r u2524) (r u2525))))))) o) (by decide +kernel)
private theorem u2527 : ¬P 104152956960 139619992641 :=
  win 139619991552 (j 30 z (j 36 z o)) (by decide +kernel)
private theorem u2528 : ¬P 241591910432 281353913409 :=
  win 2181038080 (j 36 z (j 30 z o)) (by decide +kernel)
private theorem u2529 : ¬P 243840057376 279310238785 :=
  win 136314880 (j 26 (j 0 z (j 6 z (j 10 z (j 20 (j 32 (j 38 (r u2527) z) (j 38 z (r u2528))) z)))) o) (by decide +kernel)
private theorem u2530 : ¬P 106300440608 141834585153 :=
  win 137472507904 (j 30 z (j 36 z o)) (by decide +kernel)
private theorem u2531 : ¬P 243773997088 279242114113 :=
  win 274880036864 (j 20 (j 0 z (j 6 z (j 10 z (j 26 (j 32 (j 37 (r u2522) (r u2527)) z) (j 32 z (j 37 (r u2523) (r u2530))))))) (j 37 (j 26 z (j 0 z (j 6 z (j 10 z (j 32 (r u2524) (r u2525)))))) o)) (by decide +kernel)
private theorem u2532 : ¬P 243841105952 279309222977 :=
  win 275014254592 (j 26 (j 0 z (j 6 z (j 10 z (j 20 (j 32 (j 37 (r u2522) (r u2527)) z) z)))) (j 20 (j 0 z (j 6 z (j 10 z (j 32 z (j 37 (r u2523) (r u2530)))))) (j 37 (j 0 z (j 6 z (j 10 z (j 32 (r u2524) (r u2525))))) o))) (by decide +kernel)
private theorem u2533 : ¬P 531603914784 404784193 :=
  win 268435456 (j 33 (j 0 z (j 6 z (j 10 z (j 21 (j 15 (j 27 (r u2526) z) z) (j 15 (j 27 z (r u2529)) (j 27 (r u2531) (r u2532))))))) o) (by decide +kernel)
private theorem u2534 : ¬P 206158430240 315680097345 :=
  win 279172874240 (j 37 z o) (by decide +kernel)
private theorem u2535 : ¬P 481036337184 49392124993 :=
  win 45097156608 (j 36 z (j 38 z o)) (by decide +kernel)
private theorem u2536 : ¬P 485331304480 45231375425 :=
  win 45231374336 (j 32 z (j 36 z (j 38 z o))) (by decide +kernel)
private theorem u2537 : ¬P 522912268320 8824816705 :=
  win 33554432 (j 30 (j 0 z (j 6 z (j 10 z (j 26 (j 33 (j 27 (r u2534) z) (j 27 (r u2535) (r u2536))) z)))) o) (by decide +kernel)
private theorem u2538 : ¬P 103079215136 140660180033 :=
  win 139586437120 (j 36 z o) (by decide +kernel)
private theorem u2539 : ¬P 240518168608 282394100801 :=
  win 280246616064 (j 35 z (j 37 z o)) (by decide +kernel)
private theorem u2540 : ¬P 105226698784 142874772545 :=
  win 5435817984 (j 31 z (j 35 z o)) (by decide +kernel)
private theorem u2541 : ¬P 522979377184 8759804993 :=
  win 8726249472 (j 32 (j 0 z (j 6 z (j 10 z (j 26 (j 38 (j 25 (r u2538) (r u2527)) z) z)))) (j 26 (j 0 z (j 6 z (j 10 z (j 38 z (j 25 (r u2539) (r u2528)))))) (j 38 (j 0 z (j 6 z (j 10 z (j 25 (r u2540) (r u2530))))) o))) (by decide +kernel)
private theorem u2542 : ¬P 377957122080 149250114625 :=
  win 2147483648 (j 36 z o) (by decide +kernel)
private theorem u2543 : ¬P 531502202912 503317569 :=
  win 134217728 (j 32 (j 0 z (j 6 z (j 10 z (j 26 (j 28 (j 25 (r u2542) (r u2519)) z) z)))) o) (by decide +kernel)
private theorem u2544 : ¬P 242665652256 280313726017 :=
  win 280313724928 (j 31 z (j 35 z (j 37 z o))) (by decide +kernel)
private theorem u2545 : ¬P 515396075552 16106128449 :=
  win 4294967296 (j 37 z o) (by decide +kernel)
private theorem u2546 : ¬P 517543559200 14025753665 :=
  win 5435817984 (j 37 z (j 31 z (j 35 z o))) (by decide +kernel)
private theorem u2547 : ¬P 531636420640 373294145 :=
  win 306184192 (j 30 (j 0 z (j 6 z (j 10 z (j 26 (j 33 (j 27 (r u2534) z) (j 27 (r u2535) (r u2536))) z)))) (j 33 (j 0 z (j 6 z (j 10 z (j 27 (j 26 (r u2539) (r u2544)) z)))) (j 27 (j 0 z (j 6 z (j 10 z (j 26 (r u2545) (r u2546))))) o))) (by decide +kernel)
private theorem u2548 : ¬P 519691042848 11945378881 :=
  win 10871635968 (j 36 z (j 32 z (j 38 z o))) (by decide +kernel)
private theorem u2549 : ¬P 531569311776 438305857 :=
  win 304087040 (j 30 (j 0 z (j 6 z (j 10 z (j 26 (j 33 (j 27 (r u2534) z) (j 27 (r u2535) (r u2536))) z)))) (j 33 (j 0 z (j 6 z (j 10 z (j 27 (j 26 (r u2539) (r u2544)) z)))) (j 26 (j 0 z (j 6 z (j 10 z (j 27 (r u2545) (r u2548))))) o))) (by decide +kernel)
private theorem u2550 : ¬P 531703529504 308282433 :=
  win 308281344 (j 30 (j 0 z (j 6 z (j 10 z (j 26 (j 33 (j 27 (r u2534) z) (j 27 (r u2535) (r u2536))) z)))) (j 33 (j 0 z (j 6 z (j 10 z (j 27 (j 26 (r u2539) (r u2544)) z)))) (j 26 (j 0 z (j 6 z (j 10 z (j 27 (r u2545) (r u2548))))) (j 27 (j 0 z (j 6 z (j 10 z (r u2546)))) o)))) (by decide +kernel)
private theorem u2551 : ¬P 531738132512 274760769 :=
  win 32768 (j 20 (j 0 z (j 6 z (j 10 z (j 28 (j 22 (j 21 (r u2537) (r u2541)) z) (j 21 (j 22 (r u2543) (r u2547)) (j 22 (r u2549) (r u2550))))))) o) (by decide +kernel)
private theorem u2552 : ¬P 531740329057 272763010 :=
  win 133250 (j 10 z (j 0 z (j 6 z (j 16 (j 28 (j 22 (r u2521) z) (j 22 (r u2533) (r u2551))) o)))) (by decide +kernel)
private theorem u2553 : ¬P 531740263459 272697412 :=
  win 68 (j 5 z (j 1 z o)) (by decide +kernel)
private theorem u2554 : ¬P 531740328995 272762948 :=
  win 68 (j 5 z (j 1 z o)) (by decide +kernel)
private theorem u2555 : ¬P 531669975073 340788290 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u2556 : ¬P 531737083937 275776578 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u2557 : ¬P 531669975137 340790402 :=
  win 2178 (j 0 z (j 6 z o)) (by decide +kernel)
private theorem u2558 : ¬P 531737084001 275778690 :=
  win 2178 (j 0 z (j 6 z o)) (by decide +kernel)
private theorem u2559 : ¬P 531669975075 340788292 :=
  win 1092 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u2560 : ¬P 531737083939 275776580 :=
  win 1092 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u2561 : ¬P 531669975139 340790404 :=
  win 1028 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u2562 : ¬P 531737084003 275778692 :=
  win 1028 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u2563 : ¬P 531535758369 470845506 :=
  win 34818 (j 0 z (j 10 z o)) (by decide +kernel)
private theorem u2564 : ¬P 531669976097 340822082 :=
  win 34818 (j 0 z (j 10 z o)) (by decide +kernel)
private theorem u2565 : ¬P 531535758433 470845570 :=
  win 34946 (j 0 z (j 6 z (j 10 z o))) (by decide +kernel)
private theorem u2566 : ¬P 531669976161 340822146 :=
  win 34946 (j 0 z (j 6 z (j 10 z o))) (by decide +kernel)
private theorem u2567 : ¬P 531535758371 470845508 :=
  win 68 (j 5 z (j 1 z o)) (by decide +kernel)
private theorem u2568 : ¬P 531669976099 340822084 :=
  win 68 (j 5 z (j 1 z o)) (by decide +kernel)
private theorem u2569 : ¬P 379030864929 148209961026 :=
  win 34818 (j 0 z (j 10 z o)) (by decide +kernel)
private theorem u2570 : ¬P 379064419361 148244564034 :=
  win 34818 (j 0 z (j 10 z o)) (by decide +kernel)
private theorem u2571 : ¬P 379030864993 148209961090 :=
  win 34946 (j 0 z (j 6 z (j 10 z o))) (by decide +kernel)
private theorem u2572 : ¬P 379064419425 148244564098 :=
  win 34946 (j 0 z (j 6 z (j 10 z o))) (by decide +kernel)
private theorem u2573 : ¬P 379030864931 148209961028 :=
  win 2181038080 (j 30 z (j 36 z o)) (by decide +kernel)
private theorem u2574 : ¬P 379064419363 148244564036 :=
  win 68 (j 5 z (j 1 z o)) (by decide +kernel)
private theorem u2575 : ¬P 379030864995 148209961092 :=
  win 2181038080 (j 30 z (j 36 z o)) (by decide +kernel)
private theorem u2576 : ¬P 379064419427 148244564100 :=
  win 2147483648 (j 30 z (j 36 z o)) (by decide +kernel)
private theorem u2577 : ¬P 531535758435 470845572 :=
  win 134217728 (j 32 (j 28 (j 11 (j 7 (j 15 (j 2 (j 20 (j 26 (r u2485) z) (j 26 z (r u2493))) (j 20 (j 26 (r u2489) z) (j 26 z (r u2495)))) z) z) (j 2 (j 7 (j 15 z (j 20 (j 26 (r u2569) z) (j 26 z (r u2570)))) (j 15 (j 20 (j 26 (r u2487) z) (j 26 z (r u2494))) (j 20 (j 26 (r u2571) z) (j 26 z (r u2572))))) (j 7 (j 15 z (j 20 (j 26 (r u2573) z) (j 26 z (r u2574)))) (j 15 (j 20 (j 26 (r u2491) z) (j 26 z (r u2496))) (j 20 (j 26 (r u2575) z) (j 26 z (r u2576))))))) z) o) (by decide +kernel)
private theorem u2578 : ¬P 446676598817 82678121538 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u2579 : ¬P 455266533409 74356622402 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u2580 : ¬P 446676598819 82678121540 :=
  win 1092 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u2581 : ¬P 455266533411 74356622404 :=
  win 1092 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u2582 : ¬P 446676599841 82678155330 :=
  win 34818 (j 0 z (j 10 z o)) (by decide +kernel)
private theorem u2583 : ¬P 455266534433 74356656194 :=
  win 34818 (j 0 z (j 10 z o)) (by decide +kernel)
private theorem u2584 : ¬P 446676598881 82678123650 :=
  win 2178 (j 0 z (j 6 z o)) (by decide +kernel)
private theorem u2585 : ¬P 455266533473 74356624514 :=
  win 2178 (j 0 z (j 6 z o)) (by decide +kernel)
private theorem u2586 : ¬P 446676599905 82678155394 :=
  win 34946 (j 0 z (j 6 z (j 10 z o))) (by decide +kernel)
private theorem u2587 : ¬P 455266534497 74356656258 :=
  win 34946 (j 0 z (j 6 z (j 10 z o))) (by decide +kernel)
private theorem u2588 : ¬P 446676599843 82678155332 :=
  win 8589934592 (j 38 z o) (by decide +kernel)
private theorem u2589 : ¬P 455266534435 74356656196 :=
  win 4563402752 (j 33 z (j 37 z o)) (by decide +kernel)
private theorem u2590 : ¬P 446676598883 82678123652 :=
  win 8589934592 (j 38 z o) (by decide +kernel)
private theorem u2591 : ¬P 455266533475 74356624516 :=
  win 4563402752 (j 33 z (j 37 z o)) (by decide +kernel)
private theorem u2592 : ¬P 446676599907 82678155396 :=
  win 8589934592 (j 38 z o) (by decide +kernel)
private theorem u2593 : ¬P 455266534499 74356656260 :=
  win 4563402752 (j 33 z (j 37 z o)) (by decide +kernel)
private theorem u2594 : ¬P 515396075553 16106128450 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u2595 : ¬P 523986010145 7784629314 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u2596 : ¬P 519691042849 11945378882 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u2597 : ¬P 528280977441 3623879746 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u2598 : ¬P 515396075555 16106128452 :=
  win 1092 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u2599 : ¬P 523986010147 7784629316 :=
  win 1092 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u2600 : ¬P 519691042851 11945378884 :=
  win 1092 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u2601 : ¬P 528280977443 3623879748 :=
  win 1092 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u2602 : ¬P 515396076577 16106162242 :=
  win 34818 (j 0 z (j 10 z o)) (by decide +kernel)
private theorem u2603 : ¬P 523986011169 7784663106 :=
  win 34818 (j 0 z (j 10 z o)) (by decide +kernel)
private theorem u2604 : ¬P 519691043873 11945412674 :=
  win 34818 (j 0 z (j 10 z o)) (by decide +kernel)
private theorem u2605 : ¬P 528280978465 3623913538 :=
  win 34818 (j 0 z (j 10 z o)) (by decide +kernel)
private theorem u2606 : ¬P 515396075617 16106130562 :=
  win 2178 (j 0 z (j 6 z o)) (by decide +kernel)
private theorem u2607 : ¬P 523986010209 7784631426 :=
  win 2178 (j 0 z (j 6 z o)) (by decide +kernel)
private theorem u2608 : ¬P 519691042913 11945380994 :=
  win 2178 (j 0 z (j 6 z o)) (by decide +kernel)
private theorem u2609 : ¬P 528280977505 3623881858 :=
  win 2178 (j 0 z (j 6 z o)) (by decide +kernel)
private theorem u2610 : ¬P 515396076641 16106162306 :=
  win 34946 (j 0 z (j 6 z (j 10 z o))) (by decide +kernel)
private theorem u2611 : ¬P 523986011233 7784663170 :=
  win 34946 (j 0 z (j 6 z (j 10 z o))) (by decide +kernel)
private theorem u2612 : ¬P 519691043937 11945412738 :=
  win 34946 (j 0 z (j 6 z (j 10 z o))) (by decide +kernel)
private theorem u2613 : ¬P 528280978529 3623913602 :=
  win 34946 (j 0 z (j 6 z (j 10 z o))) (by decide +kernel)
private theorem u2614 : ¬P 515396076579 16106162244 :=
  win 4294967296 (j 37 z o) (by decide +kernel)
private theorem u2615 : ¬P 523986011171 7784663108 :=
  win 2147483648 (j 36 z o) (by decide +kernel)
private theorem u2616 : ¬P 519691043875 11945412676 :=
  win 68 (j 5 z (j 1 z o)) (by decide +kernel)
private theorem u2617 : ¬P 528280978467 3623913540 :=
  win 68 (j 5 z (j 1 z o)) (by decide +kernel)
private theorem u2618 : ¬P 515396075619 16106130564 :=
  win 4294967296 (j 37 z o) (by decide +kernel)
private theorem u2619 : ¬P 523986010211 7784631428 :=
  win 2147483648 (j 36 z o) (by decide +kernel)
private theorem u2620 : ¬P 519691042915 11945380996 :=
  win 1028 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u2621 : ¬P 528280977507 3623881860 :=
  win 1028 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u2622 : ¬P 515396076643 16106162308 :=
  win 4294967296 (j 37 z o) (by decide +kernel)
private theorem u2623 : ¬P 523986011235 7784663172 :=
  win 2147483648 (j 36 z o) (by decide +kernel)
private theorem u2624 : ¬P 519691043939 11945412740 :=
  win 10871635968 (j 36 z (j 32 z (j 38 z o))) (by decide +kernel)
private theorem u2625 : ¬P 412316860449 81604379714 :=
  win 73014445120 (j 5 z (j 37 z o)) (by decide +kernel)
private theorem u2626 : ¬P 420906795041 73282880578 :=
  win 73282880576 (j 5 z (j 33 z (j 37 z o))) (by decide +kernel)
private theorem u2627 : ¬P 416611827745 79591113794 :=
  win 10871637056 (j 5 z (j 32 z (j 38 z o))) (by decide +kernel)
private theorem u2628 : ¬P 425201762337 71269614658 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u2629 : ¬P 412316860451 81604379716 :=
  win 73014445124 (j 1 z (j 5 z (j 37 z o))) (by decide +kernel)
private theorem u2630 : ¬P 420906795043 73282880580 :=
  win 73282880580 (j 1 z (j 5 z (j 33 z (j 37 z o)))) (by decide +kernel)
private theorem u2631 : ¬P 416611827747 79591113796 :=
  win 10871637060 (j 1 z (j 5 z (j 32 z (j 38 z o)))) (by decide +kernel)
private theorem u2632 : ¬P 425201762339 71269614660 :=
  win 1092 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u2633 : ¬P 412316861473 81604413506 :=
  win 73014478850 (j 0 z (j 10 z (j 37 z o))) (by decide +kernel)
private theorem u2634 : ¬P 420906796065 73282914370 :=
  win 73282914306 (j 0 z (j 10 z (j 33 z (j 37 z o)))) (by decide +kernel)
private theorem u2635 : ¬P 416611828769 79591147586 :=
  win 10871670786 (j 0 z (j 10 z (j 32 z (j 38 z o)))) (by decide +kernel)
private theorem u2636 : ¬P 425201763361 71269648450 :=
  win 34818 (j 0 z (j 10 z o)) (by decide +kernel)
private theorem u2637 : ¬P 412316860513 81604381826 :=
  win 73014446210 (j 0 z (j 6 z (j 37 z o))) (by decide +kernel)
private theorem u2638 : ¬P 420906795105 73282882690 :=
  win 73282881666 (j 0 z (j 6 z (j 33 z (j 37 z o)))) (by decide +kernel)
private theorem u2639 : ¬P 416611827809 79591115906 :=
  win 10871638146 (j 0 z (j 6 z (j 32 z (j 38 z o)))) (by decide +kernel)
private theorem u2640 : ¬P 425201762401 71269616770 :=
  win 2178 (j 0 z (j 6 z o)) (by decide +kernel)
private theorem u2641 : ¬P 412316861537 81604413570 :=
  win 73014478978 (j 0 z (j 6 z (j 10 z (j 37 z o)))) (by decide +kernel)
private theorem u2642 : ¬P 420906796129 73282914434 :=
  win 73282914434 (j 0 z (j 6 z (j 10 z (j 33 z (j 37 z o))))) (by decide +kernel)
private theorem u2643 : ¬P 416611828833 79591147650 :=
  win 10871670914 (j 0 z (j 6 z (j 10 z (j 32 z (j 38 z o))))) (by decide +kernel)
private theorem u2644 : ¬P 425201763425 71269648514 :=
  win 34946 (j 0 z (j 6 z (j 10 z o))) (by decide +kernel)
private theorem u2645 : ¬P 412316861475 81604413508 :=
  win 73014444032 (j 37 z o) (by decide +kernel)
private theorem u2646 : ¬P 420906796067 73282914372 :=
  win 73282879488 (j 33 z (j 37 z o)) (by decide +kernel)
private theorem u2647 : ¬P 416611828771 79591147588 :=
  win 10871635968 (j 32 z (j 38 z o)) (by decide +kernel)
private theorem u2648 : ¬P 425201763363 71269648452 :=
  win 68987912192 (j 33 z (j 37 z o)) (by decide +kernel)
private theorem u2649 : ¬P 412316860515 81604381828 :=
  win 73014444032 (j 37 z o) (by decide +kernel)
private theorem u2650 : ¬P 420906795107 73282882692 :=
  win 73282879488 (j 33 z (j 37 z o)) (by decide +kernel)
private theorem u2651 : ¬P 416611827811 79591115908 :=
  win 10871635968 (j 32 z (j 38 z o)) (by decide +kernel)
private theorem u2652 : ¬P 425201762403 71269616772 :=
  win 68987912192 (j 33 z (j 37 z o)) (by decide +kernel)
private theorem u2653 : ¬P 412316861539 81604413572 :=
  win 73014444032 (j 37 z o) (by decide +kernel)
private theorem u2654 : ¬P 420906796131 73282914436 :=
  win 73282879488 (j 33 z (j 37 z o)) (by decide +kernel)
private theorem u2655 : ¬P 416611828835 79591147652 :=
  win 10871635968 (j 32 z (j 38 z o)) (by decide +kernel)
private theorem u2656 : ¬P 425201763427 71269648516 :=
  win 68987912192 (j 33 z (j 37 z o)) (by decide +kernel)
private theorem u2657 : ¬P 528280978531 3623913604 :=
  win 1073741824 (j 35 (j 11 (j 7 (j 15 (j 2 (j 27 (j 31 (j 28 (r u2625) (r u2626)) z) (j 31 z (j 28 (r u2627) (r u2628)))) (j 27 (j 31 (j 28 (r u2629) (r u2630)) z) (j 31 z (j 28 (r u2631) (r u2632))))) z) z) (j 2 (j 7 (j 15 z (j 27 (j 31 (j 28 (r u2633) (r u2634)) z) (j 31 z (j 28 (r u2635) (r u2636))))) (j 15 (j 27 (j 31 (j 28 (r u2637) (r u2638)) z) (j 31 z (j 28 (r u2639) (r u2640)))) (j 27 (j 31 (j 28 (r u2641) (r u2642)) z) (j 31 z (j 28 (r u2643) (r u2644)))))) (j 7 (j 15 z (j 27 (j 31 (j 28 (r u2645) (r u2646)) z) (j 31 z (j 28 (r u2647) (r u2648))))) (j 15 (j 27 (j 31 (j 28 (r u2649) (r u2650)) z) (j 31 z (j 28 (r u2651) (r u2652)))) (j 27 (j 31 (j 28 (r u2653) (r u2654)) z) (j 31 z (j 28 (r u2655) (r u2656)))))))) o) (by decide +kernel)
private theorem u2658 : ¬P 525059751969 6744441922 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u2659 : ¬P 525059751971 6744441924 :=
  win 1092 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u2660 : ¬P 516469818401 15065974850 :=
  win 34818 (j 0 z (j 10 z o)) (by decide +kernel)
private theorem u2661 : ¬P 525059752993 6744475714 :=
  win 34818 (j 0 z (j 10 z o)) (by decide +kernel)
private theorem u2662 : ¬P 525059752033 6744444034 :=
  win 2178 (j 0 z (j 6 z o)) (by decide +kernel)
private theorem u2663 : ¬P 516469818465 15065974914 :=
  win 34946 (j 0 z (j 6 z (j 10 z o))) (by decide +kernel)
private theorem u2664 : ¬P 525059753057 6744475778 :=
  win 34946 (j 0 z (j 6 z (j 10 z o))) (by decide +kernel)
private theorem u2665 : ¬P 516469818403 15065974852 :=
  win 4294967296 (j 37 z o) (by decide +kernel)
private theorem u2666 : ¬P 525059752995 6744475716 :=
  win 4563402752 (j 37 z (j 33 z o)) (by decide +kernel)
private theorem u2667 : ¬P 525059752035 6744444036 :=
  win 4563402752 (j 37 z (j 33 z o)) (by decide +kernel)
private theorem u2668 : ¬P 516469818467 15065974916 :=
  win 4294967296 (j 37 z o) (by decide +kernel)
private theorem u2669 : ¬P 525059753059 6744475780 :=
  win 4563402752 (j 37 z (j 33 z o)) (by decide +kernel)
private theorem u2670 : ¬P 531669976163 340822148 :=
  win 72351744 (j 31 (j 25 (j 27 (j 11 (j 7 (j 15 (j 2 (j 28 (r u2578) (r u2579)) (j 28 (r u2580) (r u2581))) z) z) (j 2 (j 7 (j 15 z (j 28 (r u2582) (r u2583))) (j 15 (j 28 (r u2584) (r u2585)) (j 28 (r u2586) (r u2587)))) (j 7 (j 15 z (j 28 (r u2588) (r u2589))) (j 15 (j 28 (r u2590) (r u2591)) (j 28 (r u2592) (r u2593)))))) z) z) (j 25 (j 11 (j 7 (j 15 (j 2 (j 27 (j 28 (r u2594) (r u2595)) (j 28 (r u2596) (r u2597))) (j 27 (j 28 (r u2598) (r u2599)) (j 28 (r u2600) (r u2601)))) z) z) (j 2 (j 7 (j 15 z (j 27 (j 28 (r u2602) (r u2603)) (j 28 (r u2604) (r u2605)))) (j 15 (j 27 (j 28 (r u2606) (r u2607)) (j 28 (r u2608) (r u2609))) (j 27 (j 28 (r u2610) (r u2611)) (j 28 (r u2612) (r u2613))))) (j 7 (j 15 z (j 27 (j 28 (r u2614) (r u2615)) (j 28 (r u2616) (r u2617)))) (j 15 (j 27 (j 28 (r u2618) (r u2619)) (j 28 (r u2620) (r u2621))) (j 27 (j 28 (r u2622) (r u2623)) (j 28 (r u2624) (r u2657))))))) (j 27 (j 11 (j 7 (j 15 (j 2 (j 28 (r u2486) (r u2658)) (j 28 (r u2490) (r u2659))) z) z) (j 2 (j 7 (j 15 z (j 28 (r u2660) (r u2661))) (j 15 (j 28 (r u2488) (r u2662)) (j 28 (r u2663) (r u2664)))) (j 7 (j 15 z (j 28 (r u2665) (r u2666))) (j 15 (j 28 (r u2492) (r u2667)) (j 28 (r u2668) (r u2669)))))) o))) (by decide +kernel)
private theorem u2671 : ¬P 531740263523 272697476 :=
  win 65536 (j 15 (j 28 (j 22 (j 2 (j 7 (j 11 (j 21 (r u2230) (r u2231)) z) (j 11 z (j 21 (r u2232) (r u2233)))) (j 7 (j 11 (j 21 (r u2234) (r u2235)) z) (j 11 z (j 21 (r u2236) (r u2237))))) z) (j 2 (j 7 (j 11 (j 21 (j 22 (r u2243) (r u2555)) (j 22 (r u2244) (r u2556))) z) (j 11 z (j 21 (j 22 (r u2245) (r u2557)) (j 22 (r u2246) (r u2558))))) (j 7 (j 11 (j 21 (j 22 (r u2247) (r u2559)) (j 22 (r u2248) (r u2560))) z) (j 11 z (j 21 (j 22 (r u2249) (r u2561)) (j 22 (r u2250) (r u2562))))))) (j 21 (j 11 z (j 28 (j 22 (j 2 (j 7 (r u2397) (r u2399)) (j 7 (r u2401) (r u2451))) z) (j 2 (j 7 (j 22 (r u2563) (r u2564)) (j 22 (r u2565) (r u2566))) (j 7 (j 22 (r u2567) (r u2568)) (j 22 (r u2577) (r u2670)))))) o)) (by decide +kernel)
private theorem u2672 : P 531740329059 272763012 :=
  lose (j 11 (j 7 (j 17 (j 22 (j 2 (j 28 (r u2192) (r u2193)) (j 28 (r u2194) (r u2195))) (j 28 (j 2 (r u2196) (r u2197)) (j 2 (r u2198) (r u2199)))) z) z) (j 22 (j 2 (j 7 (j 17 (j 28 (r u2200) (r u2201)) (j 28 (r u2202) (r u2203))) (j 17 (j 28 (r u2204) (r u2205)) (j 28 (r u2208) (r u2213)))) (j 7 (j 17 (j 28 (r u2214) (r u2215)) (j 28 (r u2216) (r u2217))) (j 17 (j 28 (r u2238) (r u2251)) (j 28 (r u2316) (r u2333))))) (j 28 (j 2 (j 7 (j 17 (r u2334) (r u2335)) (j 17 (r u2336) (r u2357))) (j 7 (j 17 (r u2358) (r u2359)) (j 17 (r u2452) (r u2511)))) (j 2 (j 7 (j 17 (r u2512) (r u2513)) (j 17 (r u2514) (r u2552))) (j 7 (j 17 (r u2553) (r u2554)) (j 17 (r u2671) o)))))) (by decide +kernel)
private theorem u2673 : ¬P 243774029856 279242146881 :=
  win 2097152 (j 20 z o) (by decide +kernel)
private theorem u2674 : ¬P 518651936800 12954174529 :=
  win 2097152 (j 20 z o) (by decide +kernel)
private theorem u2675 : ¬P 35434528800 70902645825 :=
  win 68719476736 (j 35 z o) (by decide +kernel)
private theorem u2676 : ¬P 35434561568 70902678593 :=
  win 2183135232 (j 20 z (j 30 z o)) (by decide +kernel)
private theorem u2677 : ¬P 35468083232 70936200257 :=
  win 2149613568 (j 30 z (j 20 z o)) (by decide +kernel)
private theorem u2678 : ¬P 37615566880 73083683905 :=
  win 73081552896 (j 25 z (j 31 z (j 35 z o))) (by decide +kernel)
private theorem u2679 : ¬P 35468116000 70936233025 :=
  win 2147483648 (j 30 z o) (by decide +kernel)
private theorem u2680 : ¬P 37615599648 73083716673 :=
  win 2097152 (j 20 z o) (by decide +kernel)
private theorem u2681 : ¬P 35470213152 70938330177 :=
  win 2147483648 (j 30 z o) (by decide +kernel)
private theorem u2682 : ¬P 37617696800 73085813825 :=
  win 73085812736 (j 25 z (j 15 z (j 21 z (j 31 z (j 35 z o))))) (by decide +kernel)
private theorem u2683 : ¬P 243776127008 279244244033 :=
  win 274877906944 (j 37 (j 10 z (j 0 z (j 6 z (j 26 (j 22 (j 32 (j 16 (r u2675) (r u2676)) z) z) (j 16 (j 22 (j 32 (r u2677) (r u2678)) z) (j 22 (j 32 (r u2679) (r u2680)) (j 32 (r u2681) (r u2682)))))))) o) (by decide +kernel)
private theorem u2684 : ¬P 518650855456 12953060417 :=
  win 8590983168 (j 25 (j 0 z (j 6 z (j 10 z (j 32 (j 26 (j 38 (r u2538) z) z) (j 26 (j 38 z (r u2539)) (j 38 (r u2540) (r u2544))))))) (j 38 (j 0 z (j 6 z (j 10 z (j 26 (j 32 (r u2527) z) (j 32 z (r u2530)))))) o)) (by decide +kernel)
private theorem u2685 : ¬P 518654033952 12956271681 :=
  win 4259840 (j 15 (j 26 z (j 0 z (j 6 z (j 10 z (j 21 (j 32 (j 33 z (r u2518)) (j 33 (r u2526) (r u2684))) z))))) (j 21 z o)) (by decide +kernel)
private theorem u2686 : ¬P 243774029857 279242146882 :=
  win 2097152 (j 20 z o) (by decide +kernel)
private theorem u2687 : ¬P 518651936801 12954174530 :=
  win 2097152 (j 20 z o) (by decide +kernel)
private theorem u2688 : ¬P 243776127009 279244244034 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u2689 : ¬P 518654033953 12956271682 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u2690 : ¬P 243774030880 279242147905 :=
  win 65601 (j 15 z (j 5 z o)) (by decide +kernel)
private theorem u2691 : ¬P 518651937824 12954175553 :=
  win 65601 (j 15 z (j 5 z o)) (by decide +kernel)
private theorem u2692 : ¬P 243776128032 279244245057 :=
  win 2048 (j 10 z o) (by decide +kernel)
private theorem u2693 : ¬P 518654034976 12956272705 :=
  win 2048 (j 10 z o) (by decide +kernel)
private theorem u2694 : ¬P 243774096416 279242213441 :=
  win 2230272 (j 10 z (j 20 z (j 16 z o))) (by decide +kernel)
private theorem u2695 : ¬P 518652003360 12954241089 :=
  win 2230272 (j 10 z (j 20 z (j 16 z o))) (by decide +kernel)
private theorem u2696 : ¬P 104154005536 139622122561 :=
  win 139586437120 (j 30 z (j 36 z o)) (by decide +kernel)
private theorem u2697 : ¬P 104187559968 139655676993 :=
  win 2129920 (j 20 (j 31 z (j 0 z (j 6 z (j 10 z (j 26 (j 37 (r u2522) (r u2527)) z))))) o) (by decide +kernel)
private theorem u2698 : ¬P 106335043616 141803160641 :=
  win 2129920 (j 20 (j 0 z (j 6 z (j 10 z (j 26 (j 32 (j 37 (r u2522) (r u2527)) z) (j 32 z (j 37 (r u2523) (r u2530))))))) o) (by decide +kernel)
private theorem u2699 : ¬P 243776193568 279244310593 :=
  win 133120 (j 10 z (j 16 (j 0 z (j 6 z (j 22 (j 26 (j 32 (j 38 (r u2696) z) (j 38 z (r u2516))) (j 32 (j 38 (r u2697) z) (j 38 (r u2698) (r u2531)))) z))) o)) (by decide +kernel)
private theorem u2700 : ¬P 518654100512 12956338241 :=
  win 65 (j 5 (j 26 (j 22 (j 11 (j 17 (j 32 (j 33 z (r u1818)) (j 33 (r u1819) (r u1820))) z) (j 17 z (j 32 (j 33 z (r u1821)) (j 33 (r u1822) (r u1823))))) z) (j 32 (j 33 z (j 11 (j 17 (j 22 (r u1824) (r u1825)) z) (j 17 z (j 22 (r u1826) (r u1827))))) (j 11 (j 17 (j 22 (j 33 (r u1834) (r u1835)) (j 33 (r u1846) (r u1856))) z) (j 17 z (j 22 (j 33 (r u1857) (r u1858)) (j 33 (r u1859) (r u1860))))))) o) (by decide +kernel)
private theorem u2701 : ¬P 243774030881 279242147906 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u2702 : ¬P 518651937825 12954175554 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u2703 : ¬P 243776128033 279244245058 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u2704 : ¬P 518654034977 12956272706 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u2705 : ¬P 243774096417 279242213442 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u2706 : ¬P 518652003361 12954241090 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u2707 : ¬P 243776193569 279244310594 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u2708 : ¬P 518654100513 12956338242 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u2709 : ¬P 243774030945 279242147970 :=
  win 2178 (j 10 z (j 0 z (j 6 z o))) (by decide +kernel)
private theorem u2710 : ¬P 518651937889 12954175618 :=
  win 2178 (j 10 z (j 0 z (j 6 z o))) (by decide +kernel)
private theorem u2711 : ¬P 243776128097 279244245122 :=
  win 2178 (j 10 z (j 0 z (j 6 z o))) (by decide +kernel)
private theorem u2712 : ¬P 518654035041 12956272770 :=
  win 2178 (j 10 z (j 0 z (j 6 z o))) (by decide +kernel)
private theorem u2713 : ¬P 243774096481 279242213506 :=
  win 2230402 (j 10 z (j 20 z (j 0 z (j 6 z (j 16 z o))))) (by decide +kernel)
private theorem u2714 : ¬P 518652003425 12954241154 :=
  win 2230402 (j 10 z (j 20 z (j 0 z (j 6 z (j 16 z o))))) (by decide +kernel)
private theorem u2715 : ¬P 243776193633 279244310658 :=
  win 133250 (j 10 z (j 0 z (j 6 z (j 16 (j 22 (j 26 (j 32 (j 38 (r u2696) z) (j 38 z (r u2516))) (j 32 (j 38 (r u2697) z) (j 38 (r u2698) (r u2531)))) z) o)))) (by decide +kernel)
private theorem u2716 : P 518654100577 12956338306 :=
  lose (j 11 (j 7 (j 17 (j 26 (j 22 (j 1 (j 32 (j 33 z (r u2337)) (j 33 (r u2338) (r u2339))) (j 32 (j 33 z (r u2255)) (j 33 (r u2256) (r u2257)))) z) (j 32 (j 33 z (j 1 (j 22 (r u2346) (r u2347)) (j 22 (r u2301) (r u2348)))) (j 1 (j 22 (j 33 (r u2673) (r u2674)) (j 33 (r u2683) (r u2685))) (j 22 (j 33 (r u2686) (r u2687)) (j 33 (r u2688) (r u2689)))))) z) z) (j 26 (j 22 (j 1 (j 7 (j 17 (j 32 (j 33 z (r u2340)) (j 33 (r u2341) (r u2342))) (j 32 (j 33 z (r u2343)) (j 33 (r u2344) (r u2345)))) z) (j 7 (j 17 (j 32 (j 33 z (r u2276)) (j 33 (r u2277) (r u2278))) (j 32 (j 33 z (r u2279)) (j 33 (r u2280) (r u2281)))) (j 17 (j 32 (j 33 z (r u2282)) (j 33 (r u2283) (r u2284))) (j 32 (j 33 z (r u2285)) (j 33 (r u2286) (r u2287)))))) z) (j 1 (j 7 (j 32 (j 33 z (j 17 (j 22 (r u2349) (r u2350)) (j 22 (r u2351) (r u2352)))) (j 17 (j 22 (j 33 (r u2690) (r u2691)) (j 33 (r u2692) (r u2693))) (j 22 (j 33 (r u2694) (r u2695)) (j 33 (r u2699) (r u2700))))) z) (j 32 (j 33 z (j 7 (j 17 (j 22 (r u2308) (r u2353)) (j 22 (r u2309) (r u2354))) (j 17 (j 22 (r u2310) (r u2355)) (j 22 (r u2311) (r u2356))))) (j 7 (j 17 (j 22 (j 33 (r u2701) (r u2702)) (j 33 (r u2703) (r u2704))) (j 22 (j 33 (r u2705) (r u2706)) (j 33 (r u2707) (r u2708)))) (j 17 (j 22 (j 33 (r u2709) (r u2710)) (j 33 (r u2711) (r u2712))) (j 22 (j 33 (r u2713) (r u2714)) (j 33 (r u2715) o)))))))) (by decide +kernel)
private theorem u2717 : ¬P 535566349271073 8935747683392 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u2718 : ¬P 544362442293281 414532568128 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u2719 : ¬P 535568496754721 8937895167040 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u2720 : ¬P 544502028730401 279241098304 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u2721 : ¬P 535566350319649 8935748731968 :=
  win 67175488 (j 25 z (j 5 z (j 15 z o))) (by decide +kernel)
private theorem u2722 : ¬P 544362443341857 414533616704 :=
  win 67175488 (j 25 z (j 5 z (j 15 z o))) (by decide +kernel)
private theorem u2723 : ¬P 535566417428513 8935815840832 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u2724 : ¬P 544362510450721 414600725568 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u2725 : ¬P 535568497803297 8937896215616 :=
  win 2097152 (j 20 z o) (by decide +kernel)
private theorem u2726 : ¬P 535568564912161 8937963324480 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u2727 : ¬P 544502029778977 279242146880 :=
  win 2097152 (j 20 z o) (by decide +kernel)
private theorem u2728 : ¬P 544502096887841 279309255744 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u2729 : ¬P 535566349272097 8935747684416 :=
  win 2048 (j 10 z o) (by decide +kernel)
private theorem u2730 : ¬P 544362442294305 414532569152 :=
  win 2048 (j 10 z o) (by decide +kernel)
private theorem u2731 : ¬P 249623532797985 285942884598848 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u2732 : ¬P 249623532798049 285942884600960 :=
  win 1024 (j 5 z o) (by decide +kernel)
private theorem u2733 : ¬P 531098509508641 13264000910400 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u2734 : ¬P 535496556019745 9003393352768 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u2735 : ¬P 531098509508705 13264000912512 :=
  win 1024 (j 5 z o) (by decide +kernel)
private theorem u2736 : ¬P 535496556019809 9003393354880 :=
  win 1024 (j 5 z o) (by decide +kernel)
private theorem u2737 : ¬P 249624572985377 285943923737664 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u2738 : ¬P 531099549696033 13265040049216 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u2739 : ¬P 249624606539809 285943958340672 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u2740 : ¬P 531099583250465 13265074652224 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u2741 : ¬P 249624572985441 285943923739776 :=
  win 1024 (j 5 z o) (by decide +kernel)
private theorem u2742 : ¬P 531099549696097 13265040051328 :=
  win 1024 (j 5 z o) (by decide +kernel)
private theorem u2743 : ¬P 249624606539873 285943958342784 :=
  win 2147483648 (j 30 z o) (by decide +kernel)
private theorem u2744 : ¬P 531099583250529 13265074654336 :=
  win 2147483648 (j 30 z o) (by decide +kernel)
private theorem u2745 : ¬P 249693292462113 286012643214400 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u2746 : ¬P 249693326016545 286012677817408 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u2747 : ¬P 249693292462177 286012643216512 :=
  win 1024 (j 5 z o) (by decide +kernel)
private theorem u2748 : ¬P 249693326016609 286012677819520 :=
  win 1024 (j 5 z o) (by decide +kernel)
private theorem u2749 : ¬P 535566315683873 8935713014848 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u2750 : ¬P 535566349238305 8935747617856 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u2751 : ¬P 535566315683937 8935713016960 :=
  win 1024 (j 5 z o) (by decide +kernel)
private theorem u2752 : ¬P 535566349238369 8935747619968 :=
  win 1024 (j 5 z o) (by decide +kernel)
private theorem u2753 : ¬P 535566349272161 8935747684480 :=
  win 65536 (j 15 (j 31 (j 20 z (j 26 z (j 43 (j 37 (j 7 (j 11 (r u2731) z) (j 11 z (r u2732))) z) (j 7 (j 11 (j 37 (r u2733) (r u2734)) z) (j 11 z (j 37 (r u2735) (r u2736))))))) (j 37 (j 7 (j 11 (j 20 (j 26 (j 43 (r u2737) (r u2738)) z) (j 26 z (j 43 (r u2739) (r u2740)))) z) (j 11 z (j 20 (j 26 (j 43 (r u2741) (r u2742)) z) (j 26 z (j 43 (r u2743) (r u2744)))))) (j 43 (j 7 (j 11 (j 20 (j 26 (r u2745) z) (j 26 z (r u2746))) z) (j 11 z (j 20 (j 26 (r u2747) z) (j 26 z (r u2748))))) (j 7 (j 11 (j 20 (j 26 (r u2749) z) (j 26 z (r u2750))) z) (j 11 z (j 20 (j 26 (r u2751) z) (j 26 z (r u2752)))))))) o) (by decide +kernel)
private theorem u2754 : ¬P 539894602530849 4742785795136 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u2755 : ¬P 544292649041953 482178237504 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u2756 : ¬P 539894602530913 4742785797248 :=
  win 1024 (j 5 z o) (by decide +kernel)
private theorem u2757 : ¬P 544292649042017 482178239616 :=
  win 1024 (j 5 z o) (by decide +kernel)
private theorem u2758 : ¬P 539895642718241 4743824933952 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u2759 : ¬P 539895676272673 4743859536960 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u2760 : ¬P 539895642718305 4743824936064 :=
  win 1024 (j 5 z o) (by decide +kernel)
private theorem u2761 : ¬P 539895676272737 4743859539072 :=
  win 2147483648 (j 30 z o) (by decide +kernel)
private theorem u2762 : ¬P 544362408706081 414497899584 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u2763 : ¬P 544362442260513 414532502592 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u2764 : ¬P 544362408706145 414497901696 :=
  win 1024 (j 5 z o) (by decide +kernel)
private theorem u2765 : ¬P 544362442260577 414532504704 :=
  win 1024 (j 5 z o) (by decide +kernel)
private theorem u2766 : ¬P 544362442294369 414532569216 :=
  win 65536 (j 15 (j 31 (j 20 z (j 26 z (j 7 (j 11 (j 37 (j 38 (r u2733) (r u2754)) (j 38 (r u2734) (r u2755))) z) (j 11 z (j 37 (j 38 (r u2735) (r u2756)) (j 38 (r u2736) (r u2757))))))) (j 37 (j 7 (j 11 (j 20 (j 26 (j 38 (r u2738) (r u2758)) z) (j 26 z (j 38 (r u2740) (r u2759)))) z) (j 11 z (j 20 (j 26 (j 38 (r u2742) (r u2760)) z) (j 26 z (j 38 (r u2744) (r u2761)))))) (j 7 (j 11 (j 20 (j 26 (j 38 (r u2749) (r u2762)) z) (j 26 z (j 38 (r u2750) (r u2763)))) z) (j 11 z (j 20 (j 26 (j 38 (r u2751) (r u2764)) z) (j 26 z (j 38 (r u2752) (r u2765)))))))) o) (by decide +kernel)
private theorem u2767 : ¬P 535568496755745 8937895168064 :=
  win 2048 (j 10 z o) (by decide +kernel)
private theorem u2768 : ¬P 249626720469025 285946138330176 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u2769 : ¬P 531101697179681 13267254641728 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u2770 : ¬P 249626754023457 285946105824320 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u2771 : ¬P 531101730734113 13267222135872 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u2772 : ¬P 249626720469089 285946138332288 :=
  win 33554432 (j 30 z o) (by decide +kernel)
private theorem u2773 : ¬P 531101697179745 13267254643840 :=
  win 33554432 (j 30 z o) (by decide +kernel)
private theorem u2774 : ¬P 249626754023521 285946105826432 :=
  win 1024 (j 5 z o) (by decide +kernel)
private theorem u2775 : ¬P 531101730734177 13267222137984 :=
  win 1024 (j 5 z o) (by decide +kernel)
private theorem u2776 : ¬P 249695439945761 286014857806912 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u2777 : ¬P 249695473500193 286014825301056 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u2778 : ¬P 249695439945825 286014857809024 :=
  win 1024 (j 5 z o) (by decide +kernel)
private theorem u2779 : ¬P 249695473500257 286014825303168 :=
  win 1024 (j 5 z o) (by decide +kernel)
private theorem u2780 : ¬P 535568463167521 8937927607360 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u2781 : ¬P 535568496721953 8937895101504 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u2782 : ¬P 535568463167585 8937927609472 :=
  win 1024 (j 5 z o) (by decide +kernel)
private theorem u2783 : ¬P 535568496722017 8937895103616 :=
  win 1024 (j 5 z o) (by decide +kernel)
private theorem u2784 : ¬P 535568496755809 8937895168128 :=
  win 65536 (j 15 (j 26 (j 20 (j 32 (j 37 (j 7 (j 11 (j 43 (r u2737) (r u2738)) z) (j 11 z (j 43 (r u2741) (r u2742)))) (j 43 (j 7 (j 11 (r u2745) z) (j 11 z (r u2747))) (j 7 (j 11 (r u2749) z) (j 11 z (r u2751))))) z) z) (j 37 (j 7 (j 11 (j 20 (j 32 z (j 43 (r u2768) (r u2769))) (j 32 (j 43 (r u2739) (r u2740)) (j 43 (r u2770) (r u2771)))) z) (j 11 z (j 20 (j 32 z (j 43 (r u2772) (r u2773))) (j 32 (j 43 (r u2743) (r u2744)) (j 43 (r u2774) (r u2775)))))) (j 43 (j 7 (j 11 (j 20 (j 32 z (r u2776)) (j 32 (r u2746) (r u2777))) z) (j 11 z (j 20 (j 32 z (r u2778)) (j 32 (r u2748) (r u2779))))) (j 7 (j 11 (j 20 (j 32 z (r u2780)) (j 32 (r u2750) (r u2781))) z) (j 11 z (j 20 (j 32 z (r u2782)) (j 32 (r u2752) (r u2783)))))))) o) (by decide +kernel)
private theorem u2785 : ¬P 544502028731425 279241099328 :=
  win 2048 (j 10 z o) (by decide +kernel)
private theorem u2786 : ¬P 544499847659553 281353913408 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u2787 : ¬P 544499847659617 281353915520 :=
  win 1024 (j 5 z o) (by decide +kernel)
private theorem u2788 : ¬P 544501995143201 279273538624 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u2789 : ¬P 544502028697633 279241032768 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u2790 : ¬P 544501995143265 279273540736 :=
  win 1024 (j 5 z o) (by decide +kernel)
private theorem u2791 : ¬P 544502028697697 279241034880 :=
  win 1024 (j 5 z o) (by decide +kernel)
private theorem u2792 : ¬P 544502028731489 279241099392 :=
  win 65536 (j 15 (j 26 (j 20 (j 38 (j 32 (j 7 (j 11 (r u2749) z) (j 11 z (r u2751))) z) (j 7 (j 11 (j 32 (r u2762) (r u2786)) z) (j 11 z (j 32 (r u2764) (r u2787))))) z) (j 32 (j 20 z (j 7 (j 11 (j 38 (r u2750) (r u2763)) z) (j 11 z (j 38 (r u2752) (r u2765))))) (j 38 (j 7 (j 11 (j 20 (r u2780) (r u2781)) z) (j 11 z (j 20 (r u2782) (r u2783)))) (j 7 (j 11 (j 20 (r u2788) (r u2789)) z) (j 11 z (j 20 (r u2790) (r u2791))))))) o) (by decide +kernel)
private theorem u2793 : ¬P 535566350320673 8935748732992 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u2794 : ¬P 544362443342881 414533617728 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u2795 : ¬P 535566417429537 8935815841856 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u2796 : ¬P 544362510451745 414600726592 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u2797 : ¬P 535566350386209 8935748798528 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u2798 : ¬P 544362443408417 414533683264 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u2799 : ¬P 535566417495073 8935815907392 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u2800 : ¬P 544362510517281 414600792128 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u2801 : ¬P 535566350320737 8935748733056 :=
  win 67174400 (j 15 z (j 25 z o)) (by decide +kernel)
private theorem u2802 : ¬P 544362443342945 414533617792 :=
  win 67174400 (j 15 z (j 25 z o)) (by decide +kernel)
private theorem u2803 : ¬P 249624673648673 285944027546688 :=
  win 2283799616 (j 30 z (j 5 z (j 26 z o))) (by decide +kernel)
private theorem u2804 : ¬P 531099650359329 13265143858240 :=
  win 2283799616 (j 30 z (j 5 z (j 26 z o))) (by decide +kernel)
private theorem u2805 : ¬P 249624673648737 285944027548800 :=
  win 2283798528 (j 30 z (j 26 z o)) (by decide +kernel)
private theorem u2806 : ¬P 531099650359393 13265143860352 :=
  win 2283798528 (j 30 z (j 26 z o)) (by decide +kernel)
private theorem u2807 : ¬P 249693393125409 286012747023424 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u2808 : ¬P 249693393125473 286012747025536 :=
  win 1048576 (j 25 z o) (by decide +kernel)
private theorem u2809 : ¬P 535566416347169 8935816823872 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u2810 : ¬P 535566416347233 8935816825984 :=
  win 1048576 (j 25 z o) (by decide +kernel)
private theorem u2811 : ¬P 535566417429601 8935815841920 :=
  win 65536 (j 15 (j 31 (j 21 (j 27 (j 43 (j 37 (j 7 (j 11 (r u2731) z) (j 11 z (r u2732))) z) (j 7 (j 11 (j 37 (r u2733) (r u2734)) z) (j 11 z (j 37 (r u2735) (r u2736))))) z) z) (j 37 (j 7 (j 11 (j 21 (j 27 (j 43 (r u2739) (r u2740)) z) (j 27 z (j 43 (r u2803) (r u2804)))) z) (j 11 z (j 21 (j 27 (j 43 (r u2743) (r u2744)) z) (j 27 z (j 43 (r u2805) (r u2806)))))) (j 43 (j 7 (j 11 (j 21 (j 27 (r u2746) z) (j 27 z (r u2807))) z) (j 11 z (j 21 (j 27 (r u2748) z) (j 27 z (r u2808))))) (j 7 (j 11 (j 21 (j 27 (r u2750) z) (j 27 z (r u2809))) z) (j 11 z (j 21 (j 27 (r u2752) z) (j 27 z (r u2810)))))))) o) (by decide +kernel)
private theorem u2812 : ¬P 539895743381537 4743928742976 :=
  win 2283799616 (j 30 z (j 5 z (j 26 z o))) (by decide +kernel)
private theorem u2813 : ¬P 539895743381601 4743928745088 :=
  win 2283798528 (j 30 z (j 26 z o)) (by decide +kernel)
private theorem u2814 : ¬P 544362509369377 414601708608 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u2815 : ¬P 544362509369441 414601710720 :=
  win 1048576 (j 25 z o) (by decide +kernel)
private theorem u2816 : ¬P 544362510451809 414600726656 :=
  win 65536 (j 15 (j 31 (j 21 (j 27 (j 7 (j 11 (j 37 (j 38 (r u2733) (r u2754)) (j 38 (r u2734) (r u2755))) z) (j 11 z (j 37 (j 38 (r u2735) (r u2756)) (j 38 (r u2736) (r u2757))))) z) z) (j 37 (j 7 (j 11 (j 21 (j 27 (j 38 (r u2740) (r u2759)) z) (j 27 z (j 38 (r u2804) (r u2812)))) z) (j 11 z (j 21 (j 27 (j 38 (r u2744) (r u2761)) z) (j 27 z (j 38 (r u2806) (r u2813)))))) (j 7 (j 11 (j 21 (j 27 (j 38 (r u2750) (r u2763)) z) (j 27 z (j 38 (r u2809) (r u2814)))) z) (j 11 z (j 21 (j 27 (j 38 (r u2752) (r u2765)) z) (j 27 z (j 38 (r u2810) (r u2815)))))))) o) (by decide +kernel)
private theorem u2817 : ¬P 249623499276321 285942817555520 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u2818 : ¬P 531098475986977 13263933867072 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u2819 : ¬P 249692218753057 286013684515904 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u2820 : ¬P 535496522498081 9003326309440 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u2821 : ¬P 535565241974817 8936754316352 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u2822 : ¬P 249623499277345 285942817556544 :=
  win 1114176 (j 5 z (j 15 z o)) (by decide +kernel)
private theorem u2823 : ¬P 531098475988001 13263933868096 :=
  win 1114176 (j 5 z (j 15 z o)) (by decide +kernel)
private theorem u2824 : ¬P 249623499342881 285942819719232 :=
  win 2230272 (j 10 z (j 16 z o)) (by decide +kernel)
private theorem u2825 : ¬P 531098476053537 13263936030784 :=
  win 2230272 (j 10 z (j 16 z o)) (by decide +kernel)
private theorem u2826 : ¬P 106652627894305 142970871350336 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u2827 : ¬P 247390116249633 288106406216768 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u2828 : ¬P 106652627894369 142970871352448 :=
  win 142970871349248 (j 40 z (j 46 z o)) (by decide +kernel)
private theorem u2829 : ¬P 247390116249697 288106406218880 :=
  win 1024 (j 5 z o) (by decide +kernel)
private theorem u2830 : ¬P 106686987632673 143006304830528 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u2831 : ¬P 106686987632737 143006304832640 :=
  win 1024 (j 5 z o) (by decide +kernel)
private theorem u2832 : ¬P 108851651149857 145238614082624 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u2833 : ¬P 249589139505185 285976102437952 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u2834 : ¬P 108886010888225 145205328086080 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u2835 : ¬P 249623499243553 285942816441408 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u2836 : ¬P 108851651149921 145238614084736 :=
  win 1024 (j 5 z o) (by decide +kernel)
private theorem u2837 : ¬P 249589139505249 285976102440064 :=
  win 1024 (j 5 z o) (by decide +kernel)
private theorem u2838 : ¬P 108886010888289 145205328088192 :=
  win 1024 (j 5 z o) (by decide +kernel)
private theorem u2839 : ¬P 249623499243617 285942816443520 :=
  win 1024 (j 5 z o) (by decide +kernel)
private theorem u2840 : ¬P 249623499277409 285942817556608 :=
  win 1114112 (j 15 (j 36 (j 30 (j 7 (j 11 (j 42 (j 48 (r u2826) z) (j 48 z (r u2827))) z) (j 11 z (j 42 (j 48 (r u2828) z) (j 48 z (r u2829))))) z) (j 42 (j 30 z (j 48 (j 7 (j 11 (r u2830) z) (j 11 z (r u2831))) z)) (j 7 (j 11 (j 30 (j 48 (r u2832) (r u2833)) (j 48 (r u2834) (r u2835))) z) (j 11 z (j 30 (j 48 (r u2836) (r u2837)) (j 48 (r u2838) (r u2839))))))) o) (by decide +kernel)
private theorem u2841 : ¬P 388127604604961 151766964372544 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u2842 : ¬P 528865092960289 15427522528320 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u2843 : ¬P 388127604605025 151766964374656 :=
  win 1024 (j 5 z o) (by decide +kernel)
private theorem u2844 : ¬P 528865092960353 15427522530432 :=
  win 4398046511104 (j 47 z o) (by decide +kernel)
private theorem u2845 : ¬P 388161964343329 151802397852736 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u2846 : ¬P 388161964343393 151802397854848 :=
  win 1024 (j 5 z o) (by decide +kernel)
private theorem u2847 : ¬P 531064116215841 13297218749504 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u2848 : ¬P 531098475954209 13263932752960 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u2849 : ¬P 531064116215905 13297218751616 :=
  win 1024 (j 5 z o) (by decide +kernel)
private theorem u2850 : ¬P 531098475954273 13263932755072 :=
  win 1024 (j 5 z o) (by decide +kernel)
private theorem u2851 : ¬P 531098475988065 13263933868160 :=
  win 1114112 (j 15 (j 36 (j 30 (j 7 (j 11 (j 42 (j 43 z (r u2841)) (j 43 (r u2827) (r u2842))) z) (j 11 z (j 42 (j 43 z (r u2843)) (j 43 (r u2829) (r u2844))))) z) (j 42 (j 30 z (j 43 z (j 7 (j 11 (r u2845) z) (j 11 z (r u2846))))) (j 7 (j 11 (j 30 (j 43 (r u2833) (r u2847)) (j 43 (r u2835) (r u2848))) z) (j 11 z (j 30 (j 43 (r u2837) (r u2849)) (j 43 (r u2839) (r u2850))))))) o) (by decide +kernel)
private theorem u2852 : ¬P 249623499342945 285942819719296 :=
  win 1048576 (j 15 z o) (by decide +kernel)
private theorem u2853 : ¬P 531098476053601 13263936030848 :=
  win 1048576 (j 15 z o) (by decide +kernel)
private theorem u2854 : ¬P 249692218754081 286013684516928 :=
  win 1114176 (j 5 z (j 15 z o)) (by decide +kernel)
private theorem u2855 : ¬P 249692218819617 286013686679616 :=
  win 2230272 (j 10 z (j 16 z o)) (by decide +kernel)
private theorem u2856 : ¬P 106652627895329 142970871384128 :=
  win 142970871349248 (j 40 z (j 46 z o)) (by decide +kernel)
private theorem u2857 : ¬P 247390116250657 288106406250560 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u2858 : ¬P 106652627895393 142970871384192 :=
  win 142970871349248 (j 40 z (j 46 z o)) (by decide +kernel)
private theorem u2859 : ¬P 247390116250721 288106406250624 :=
  win 2233382993920 (j 46 z (j 40 z o)) (by decide +kernel)
private theorem u2860 : ¬P 249692218754145 286013684516992 :=
  win 139587551232 (j 36 (j 30 (j 11 (j 7 (j 15 (j 42 (j 48 (r u2826) z) (j 48 z (r u2827))) z) z) (j 7 (j 15 z (j 42 (j 48 (r u2856) z) (j 48 z (r u2857)))) (j 15 (j 42 (j 48 (r u2828) z) (j 48 z (r u2829))) (j 42 (j 48 (r u2858) z) (j 48 z (r u2859)))))) z) (j 15 (j 42 (j 30 z (j 48 (j 7 (j 11 (r u2830) z) (j 11 z (r u2831))) z)) (j 7 (j 11 (j 30 (j 48 (r u2832) (r u2833)) (j 48 (r u2834) (r u2835))) z) (j 11 z (j 30 (j 48 (r u2836) (r u2837)) (j 48 (r u2838) (r u2839)))))) o)) (by decide +kernel)
private theorem u2861 : ¬P 249692218819681 286013686679680 :=
  win 1048576 (j 15 z o) (by decide +kernel)
private theorem u2862 : ¬P 535496522499105 9003326310464 :=
  win 1114176 (j 5 z (j 15 z o)) (by decide +kernel)
private theorem u2863 : ¬P 535565241975841 8936754317376 :=
  win 1114176 (j 5 z (j 15 z o)) (by decide +kernel)
private theorem u2864 : ¬P 535496522564641 9003328473152 :=
  win 2230272 (j 10 z (j 16 z o)) (by decide +kernel)
private theorem u2865 : ¬P 535565242041377 8936756480064 :=
  win 2230272 (j 10 z (j 16 z o)) (by decide +kernel)
private theorem u2866 : ¬P 533263139471393 11166914970688 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u2867 : ¬P 533263139471457 11166914972800 :=
  win 1024 (j 5 z o) (by decide +kernel)
private theorem u2868 : ¬P 535462162726945 9036611191872 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u2869 : ¬P 535496522465313 9003325195328 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u2870 : ¬P 535462162727009 9036611193984 :=
  win 1024 (j 5 z o) (by decide +kernel)
private theorem u2871 : ¬P 535496522465377 9003325197440 :=
  win 1024 (j 5 z o) (by decide +kernel)
private theorem u2872 : ¬P 535496522499169 9003326310528 :=
  win 1114112 (j 15 (j 36 (j 30 (j 43 (j 37 (j 7 (j 11 (r u2827) z) (j 11 z (r u2829))) z) (j 7 (j 11 (j 37 (r u2842) (r u2866)) z) (j 11 z (j 37 (r u2844) (r u2867))))) z) (j 43 (j 37 (j 7 (j 11 (j 30 (r u2833) (r u2835)) z) (j 11 z (j 30 (r u2837) (r u2839)))) z) (j 7 (j 11 (j 30 (j 37 (r u2847) (r u2868)) (j 37 (r u2848) (r u2869))) z) (j 11 z (j 30 (j 37 (r u2849) (r u2870)) (j 37 (r u2850) (r u2871))))))) o) (by decide +kernel)
private theorem u2873 : ¬P 249657858981921 286046969398336 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u2874 : ¬P 249692218720289 286013683401792 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u2875 : ¬P 249657858981985 286046969400448 :=
  win 1024 (j 5 z o) (by decide +kernel)
private theorem u2876 : ¬P 249692218720353 286013683403904 :=
  win 1024 (j 5 z o) (by decide +kernel)
private theorem u2877 : ¬P 535530882203681 8970039198784 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u2878 : ¬P 535565241942049 8936753202240 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u2879 : ¬P 535530882203745 8970039200896 :=
  win 1024 (j 5 z o) (by decide +kernel)
private theorem u2880 : ¬P 535565241942113 8936753204352 :=
  win 1024 (j 5 z o) (by decide +kernel)
private theorem u2881 : ¬P 535565241975905 8936754317440 :=
  win 1114112 (j 15 (j 37 (j 31 (j 7 (j 11 (j 30 (j 43 (r u2833) (r u2847)) (j 43 (r u2835) (r u2848))) z) (j 11 z (j 30 (j 43 (r u2837) (r u2849)) (j 43 (r u2839) (r u2850))))) z) (j 43 (j 31 z (j 7 (j 11 (j 30 (r u2873) (r u2874)) z) (j 11 z (j 30 (r u2875) (r u2876))))) (j 7 (j 11 (j 30 (j 31 (r u2868) (r u2877)) (j 31 (r u2869) (r u2878))) z) (j 11 z (j 30 (j 31 (r u2870) (r u2879)) (j 31 (r u2871) (r u2880))))))) o) (by decide +kernel)
private theorem u2882 : ¬P 535496522564705 9003328473216 :=
  win 1048576 (j 15 z o) (by decide +kernel)
private theorem u2883 : ¬P 535565242041441 8936756480128 :=
  win 1048576 (j 15 z o) (by decide +kernel)
private theorem u2884 : ¬P 535566350386273 8935748798592 :=
  win 67108864 (j 25 (j 11 (j 7 (j 17 (j 21 (j 37 (j 31 (j 43 (r u2817) (r u2818)) z) (j 43 (j 31 z (r u2819)) (j 31 (r u2820) (r u2821)))) z) z) z) (j 37 (j 31 (j 7 (j 17 (j 21 (j 43 (r u2822) (r u2823)) z) (j 21 z (j 43 (r u2824) (r u2825)))) (j 17 (j 21 (j 43 (r u2840) (r u2851)) z) (j 21 z (j 43 (r u2852) (r u2853))))) z) (j 43 (j 31 z (j 7 (j 17 (j 21 (r u2854) z) (j 21 z (r u2855))) (j 17 (j 21 (r u2860) z) (j 21 z (r u2861))))) (j 7 (j 17 (j 21 (j 31 (r u2862) (r u2863)) z) (j 21 z (j 31 (r u2864) (r u2865)))) (j 17 (j 21 (j 31 (r u2872) (r u2881)) z) (j 21 z (j 31 (r u2882) (r u2883)))))))) o) (by decide +kernel)
private theorem u2885 : ¬P 539894569009185 4742718751808 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u2886 : ¬P 544292615520289 482111194176 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u2887 : ¬P 544361334997025 415539201088 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u2888 : ¬P 539894569010209 4742718752832 :=
  win 1114176 (j 5 z (j 15 z o)) (by decide +kernel)
private theorem u2889 : ¬P 539894569075745 4742720915520 :=
  win 2230272 (j 10 z (j 16 z o)) (by decide +kernel)
private theorem u2890 : ¬P 537661185982497 6906307413056 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u2891 : ¬P 537661185982561 6906307415168 :=
  win 1024 (j 5 z o) (by decide +kernel)
private theorem u2892 : ¬P 539860209238049 4776003634240 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u2893 : ¬P 539894568976417 4742717637696 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u2894 : ¬P 539860209238113 4776003636352 :=
  win 1024 (j 5 z o) (by decide +kernel)
private theorem u2895 : ¬P 539894568976481 4742717639808 :=
  win 1024 (j 5 z o) (by decide +kernel)
private theorem u2896 : ¬P 539894569010273 4742718752896 :=
  win 1114112 (j 15 (j 42 (j 38 (j 7 (j 11 (j 30 (j 36 (r u2841) z) (j 36 z (r u2845))) z) (j 11 z (j 30 (j 36 (r u2843) z) (j 36 z (r u2846))))) z) (j 36 (j 30 (j 7 (j 11 (j 38 (r u2842) (r u2890)) z) (j 11 z (j 38 (r u2844) (r u2891)))) z) (j 7 (j 11 (j 30 (j 38 (r u2847) (r u2892)) (j 38 (r u2848) (r u2893))) z) (j 11 z (j 30 (j 38 (r u2849) (r u2894)) (j 38 (r u2850) (r u2895))))))) o) (by decide +kernel)
private theorem u2897 : ¬P 539894569075809 4742720915584 :=
  win 1048576 (j 15 z o) (by decide +kernel)
private theorem u2898 : ¬P 544292615521313 482111195200 :=
  win 1114176 (j 5 z (j 15 z o)) (by decide +kernel)
private theorem u2899 : ¬P 544361334998049 415539202112 :=
  win 1114176 (j 5 z (j 15 z o)) (by decide +kernel)
private theorem u2900 : ¬P 544292615586849 482113357888 :=
  win 2230272 (j 10 z (j 16 z o)) (by decide +kernel)
private theorem u2901 : ¬P 544361335063585 415541364800 :=
  win 2230272 (j 10 z (j 16 z o)) (by decide +kernel)
private theorem u2902 : ¬P 542059232493601 2645699855424 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u2903 : ¬P 542059232493665 2645699857536 :=
  win 1024 (j 5 z o) (by decide +kernel)
private theorem u2904 : ¬P 544258255749153 515396076608 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u2905 : ¬P 544292615487521 482110080064 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u2906 : ¬P 544258255749217 515396078720 :=
  win 1024 (j 5 z o) (by decide +kernel)
private theorem u2907 : ¬P 544292615487585 482110082176 :=
  win 1024 (j 5 z o) (by decide +kernel)
private theorem u2908 : ¬P 544292615521377 482111195264 :=
  win 1114112 (j 15 (j 36 (j 30 (j 7 (j 11 (j 37 (j 38 (r u2842) (r u2890)) (j 38 (r u2866) (r u2902))) z) (j 11 z (j 37 (j 38 (r u2844) (r u2891)) (j 38 (r u2867) (r u2903))))) z) (j 7 (j 11 (j 30 (j 37 (j 38 (r u2847) (r u2892)) (j 38 (r u2868) (r u2904))) (j 37 (j 38 (r u2848) (r u2893)) (j 38 (r u2869) (r u2905)))) z) (j 11 z (j 30 (j 37 (j 38 (r u2849) (r u2894)) (j 38 (r u2870) (r u2906))) (j 37 (j 38 (r u2850) (r u2895)) (j 38 (r u2871) (r u2907))))))) o) (by decide +kernel)
private theorem u2909 : ¬P 544326975225889 448824083520 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u2910 : ¬P 544361334964257 415538086976 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u2911 : ¬P 544326975225953 448824085632 :=
  win 1024 (j 5 z o) (by decide +kernel)
private theorem u2912 : ¬P 544361334964321 415538089088 :=
  win 1024 (j 5 z o) (by decide +kernel)
private theorem u2913 : ¬P 544361334998113 415539202176 :=
  win 1114112 (j 15 (j 37 (j 31 (j 7 (j 11 (j 30 (j 38 (r u2847) (r u2892)) (j 38 (r u2848) (r u2893))) z) (j 11 z (j 30 (j 38 (r u2849) (r u2894)) (j 38 (r u2850) (r u2895))))) z) (j 7 (j 11 (j 30 (j 31 (j 38 (r u2868) (r u2904)) (j 38 (r u2877) (r u2909))) (j 31 (j 38 (r u2869) (r u2905)) (j 38 (r u2878) (r u2910)))) z) (j 11 z (j 30 (j 31 (j 38 (r u2870) (r u2906)) (j 38 (r u2879) (r u2911))) (j 31 (j 38 (r u2871) (r u2907)) (j 38 (r u2880) (r u2912))))))) o) (by decide +kernel)
private theorem u2914 : ¬P 544292615586913 482113357952 :=
  win 1048576 (j 15 z o) (by decide +kernel)
private theorem u2915 : ¬P 544361335063649 415541364864 :=
  win 1048576 (j 15 z o) (by decide +kernel)
private theorem u2916 : ¬P 544362443408481 414533683328 :=
  win 67108864 (j 25 (j 11 (j 7 (j 17 (j 21 (j 37 (j 31 (j 38 (r u2818) (r u2885)) z) (j 31 (j 38 (r u2820) (r u2886)) (j 38 (r u2821) (r u2887)))) z) z) z) (j 37 (j 31 (j 7 (j 17 (j 21 (j 38 (r u2823) (r u2888)) z) (j 21 z (j 38 (r u2825) (r u2889)))) (j 17 (j 21 (j 38 (r u2851) (r u2896)) z) (j 21 z (j 38 (r u2853) (r u2897))))) z) (j 7 (j 17 (j 21 (j 31 (j 38 (r u2862) (r u2898)) (j 38 (r u2863) (r u2899))) z) (j 21 z (j 31 (j 38 (r u2864) (r u2900)) (j 38 (r u2865) (r u2901))))) (j 17 (j 21 (j 31 (j 38 (r u2872) (r u2908)) (j 38 (r u2881) (r u2913))) z) (j 21 z (j 31 (j 38 (r u2882) (r u2914)) (j 38 (r u2883) (r u2915)))))))) o) (by decide +kernel)
private theorem u2917 : ¬P 388127638192161 151768106337344 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u2918 : ¬P 247390149836833 288107548181568 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u2919 : ¬P 528865126547489 15428664493120 :=
  win 4398046511104 (j 47 z o) (by decide +kernel)
private theorem u2920 : ¬P 388128711933985 151769180079168 :=
  win 2147483648 (j 30 z o) (by decide +kernel)
private theorem u2921 : ¬P 247391223578657 288108621923392 :=
  win 2147483648 (j 30 z o) (by decide +kernel)
private theorem u2922 : ¬P 528866200289313 15429738234944 :=
  win 4398046511104 (j 47 z o) (by decide +kernel)
private theorem u2923 : ¬P 388127639240737 151768107385920 :=
  win 1140917312 (j 5 z (j 15 z (j 25 z o))) (by decide +kernel)
private theorem u2924 : ¬P 247390150885409 288107549230144 :=
  win 1140917312 (j 5 z (j 15 z (j 25 z o))) (by decide +kernel)
private theorem u2925 : ¬P 528865127596065 15428665541696 :=
  win 1140917312 (j 5 z (j 15 z (j 25 z o))) (by decide +kernel)
private theorem u2926 : ¬P 388128712982561 151769181127744 :=
  win 67175488 (j 25 z (j 5 z (j 15 z o))) (by decide +kernel)
private theorem u2927 : ¬P 247391224627233 288108622971968 :=
  win 67175488 (j 25 z (j 5 z (j 15 z o))) (by decide +kernel)
private theorem u2928 : ¬P 528866201337889 15429739283520 :=
  win 67175488 (j 25 z (j 5 z (j 15 z o))) (by decide +kernel)
private theorem u2929 : ¬P 388128780091425 151769248236608 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u2930 : ¬P 247391291736097 288108690080832 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u2931 : ¬P 528866268446753 15429806392384 :=
  win 4398046511104 (j 47 z o) (by decide +kernel)
private theorem u2932 : ¬P 388127638193185 151768106338368 :=
  win 2048 (j 10 z o) (by decide +kernel)
private theorem u2933 : ¬P 247390149837857 288107548182592 :=
  win 2048 (j 10 z o) (by decide +kernel)
private theorem u2934 : ¬P 528865126548513 15428664494144 :=
  win 4398046511104 (j 47 z o) (by decide +kernel)
private theorem u2935 : ¬P 388128711935009 151769180080192 :=
  win 68223040 (j 5 z (j 15 z (j 25 z o))) (by decide +kernel)
private theorem u2936 : ¬P 247391223579681 288108621924416 :=
  win 68223040 (j 5 z (j 15 z (j 25 z o))) (by decide +kernel)
private theorem u2937 : ¬P 528866200290337 15429738235968 :=
  win 68223040 (j 5 z (j 15 z (j 25 z o))) (by decide +kernel)
private theorem u2938 : ¬P 388127638193249 151768106338432 :=
  win 2233382993920 (j 40 z (j 46 z o)) (by decide +kernel)
private theorem u2939 : ¬P 247390149837921 288107548182656 :=
  win 2233382993920 (j 46 z (j 40 z o)) (by decide +kernel)
private theorem u2940 : ¬P 528865126548577 15428664494208 :=
  win 4398046511104 (j 47 z o) (by decide +kernel)
private theorem u2941 : ¬P 388128711935073 151769180080256 :=
  win 2147483648 (j 30 z o) (by decide +kernel)
private theorem u2942 : ¬P 247391223579745 288108621924480 :=
  win 2147483648 (j 30 z o) (by decide +kernel)
private theorem u2943 : ¬P 528866200290401 15429738236032 :=
  win 4398046511104 (j 47 z o) (by decide +kernel)
private theorem u2944 : ¬P 388127639241761 151768107386944 :=
  win 1140916224 (j 15 z (j 25 z o)) (by decide +kernel)
private theorem u2945 : ¬P 247390150886433 288107549231168 :=
  win 1140916224 (j 15 z (j 25 z o)) (by decide +kernel)
private theorem u2946 : ¬P 528865127597089 15428665542720 :=
  win 1140916224 (j 15 z (j 25 z o)) (by decide +kernel)
private theorem u2947 : ¬P 388127639307297 151768107452480 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u2948 : ¬P 247390150951969 288107549296704 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u2949 : ¬P 528865127662625 15428665608256 :=
  win 4398046511104 (j 47 z o) (by decide +kernel)
private theorem u2950 : ¬P 388127639241825 151768107387008 :=
  win 1140916224 (j 15 z (j 25 z o)) (by decide +kernel)
private theorem u2951 : ¬P 247390150886497 288107549231232 :=
  win 1140916224 (j 15 z (j 25 z o)) (by decide +kernel)
private theorem u2952 : ¬P 528865127597153 15428665542784 :=
  win 1140916224 (j 15 z (j 25 z o)) (by decide +kernel)
private theorem u2953 : ¬P 388127639307361 151768107452544 :=
  win 2233382993920 (j 40 z (j 46 z o)) (by decide +kernel)
private theorem u2954 : ¬P 247390150952033 288107549296768 :=
  win 2233382993920 (j 46 z (j 40 z o)) (by decide +kernel)
private theorem u2955 : ¬P 528865127662689 15428665608320 :=
  win 4398046511104 (j 47 z o) (by decide +kernel)
private theorem u2956 : ¬P 388128712983585 151769181128768 :=
  win 67108864 (j 25 z o) (by decide +kernel)
private theorem u2957 : ¬P 247391224628257 288108622972992 :=
  win 67108864 (j 25 z o) (by decide +kernel)
private theorem u2958 : ¬P 528866201338913 15429739284544 :=
  win 4398046511104 (j 47 z o) (by decide +kernel)
private theorem u2959 : ¬P 388128780092449 151769248237632 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u2960 : ¬P 247391291737121 288108690081856 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u2961 : ¬P 528866268447777 15429806393408 :=
  win 4398046511104 (j 47 z o) (by decide +kernel)
private theorem u2962 : ¬P 388128713049121 151769181194304 :=
  win 67108864 (j 25 z o) (by decide +kernel)
private theorem u2963 : ¬P 247391224693793 288108623038528 :=
  win 67108864 (j 25 z o) (by decide +kernel)
private theorem u2964 : ¬P 528866201404449 15429739350080 :=
  win 4398046511104 (j 47 z o) (by decide +kernel)
private theorem u2965 : ¬P 388128780157985 151769248303168 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u2966 : ¬P 247391291802657 288108690147392 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u2967 : ¬P 528866268513313 15429806458944 :=
  win 4398046511104 (j 47 z o) (by decide +kernel)
private theorem u2968 : ¬P 388128712983649 151769181128832 :=
  win 67108864 (j 25 z o) (by decide +kernel)
private theorem u2969 : ¬P 247391224628321 288108622973056 :=
  win 67108864 (j 25 z o) (by decide +kernel)
private theorem u2970 : ¬P 528866201338977 15429739284608 :=
  win 4398046511104 (j 47 z o) (by decide +kernel)
private theorem u2971 : ¬P 388128780092513 151769248237696 :=
  win 2283798528 (j 20 z (j 26 z (j 30 z o))) (by decide +kernel)
private theorem u2972 : ¬P 247391291737185 288108690081920 :=
  win 2283798528 (j 20 z (j 26 z (j 30 z o))) (by decide +kernel)
private theorem u2973 : ¬P 528866268447841 15429806393472 :=
  win 4398046511104 (j 47 z o) (by decide +kernel)
private theorem u2974 : ¬P 388128713049185 151769181194368 :=
  win 67108864 (j 25 z o) (by decide +kernel)
private theorem u2975 : ¬P 247391224693857 288108623038592 :=
  win 67108864 (j 25 z o) (by decide +kernel)
private theorem u2976 : ¬P 528866201404513 15429739350144 :=
  win 4398046511104 (j 47 z o) (by decide +kernel)
private theorem u2977 : ¬P 388128780158049 151769248303232 :=
  win 2199023255552 (j 40 z (j 46 z o)) (by decide +kernel)
private theorem u2978 : ¬P 247391291802721 288108690147456 :=
  win 2199023255552 (j 46 z (j 40 z o)) (by decide +kernel)
private theorem u2979 : ¬P 528866268513377 15429806459008 :=
  win 4398046511104 (j 47 z o) (by decide +kernel)
private theorem u2980 : ¬P 388161997930529 151802466075712 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u2981 : ¬P 388163071672353 151803539817536 :=
  win 2147483648 (j 30 z o) (by decide +kernel)
private theorem u2982 : ¬P 388161998979105 151802467124288 :=
  win 67175488 (j 5 z (j 15 z (j 25 z o))) (by decide +kernel)
private theorem u2983 : ¬P 388163072720929 151803540866112 :=
  win 67175488 (j 25 z (j 5 z (j 15 z o))) (by decide +kernel)
private theorem u2984 : ¬P 388163139829793 151803607974976 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u2985 : ¬P 388161997931553 151802466076736 :=
  win 2048 (j 10 z o) (by decide +kernel)
private theorem u2986 : ¬P 388163071673377 151803539818560 :=
  win 68787699776 (j 5 z (j 35 z (j 15 z (j 25 z o)))) (by decide +kernel)
private theorem u2987 : ¬P 388161997931617 151802466076800 :=
  win 2199023255552 (j 40 z (j 46 z o)) (by decide +kernel)
private theorem u2988 : ¬P 388163071673441 151803539818624 :=
  win 2147483648 (j 30 z o) (by decide +kernel)
private theorem u2989 : ¬P 388161998980129 151802467125312 :=
  win 2097152 (j 20 z o) (by decide +kernel)
private theorem u2990 : ¬P 388161999045665 151802467190848 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u2991 : ¬P 388161998980193 151802467125376 :=
  win 2097152 (j 20 z o) (by decide +kernel)
private theorem u2992 : ¬P 388161999045729 151802467190912 :=
  win 2199023255552 (j 40 z (j 46 z o)) (by decide +kernel)
private theorem u2993 : ¬P 388163072721953 151803540867136 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u2994 : ¬P 388163139830817 151803607976000 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u2995 : ¬P 388163072787489 151803540932672 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u2996 : ¬P 388163139896353 151803608041536 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u2997 : ¬P 388163072722017 151803540867200 :=
  win 68786585600 (j 25 z (j 35 z o)) (by decide +kernel)
private theorem u2998 : ¬P 388163139830881 151803607976064 :=
  win 2283798528 (j 20 z (j 30 z (j 26 z o))) (by decide +kernel)
private theorem u2999 : ¬P 388163072787553 151803540932736 :=
  win 68786585600 (j 25 z (j 35 z o)) (by decide +kernel)
private theorem u3000 : ¬P 388163139896417 151803608041600 :=
  win 2199023255552 (j 40 z (j 46 z o)) (by decide +kernel)
private theorem u3001 : ¬P 535566417495137 8935815907456 :=
  win 137438953472 (j 36 (j 11 (j 7 (j 17 (j 21 (j 27 (j 31 (j 42 (j 43 z (r u2917)) (j 43 (r u2918) (r u2919))) (j 42 (j 43 z (r u2920)) (j 43 (r u2921) (r u2922)))) z) (j 31 (j 27 (j 42 (j 43 z (r u2923)) (j 43 (r u2924) (r u2925))) z) (j 27 (j 42 (j 43 z (r u2926)) (j 43 (r u2927) (r u2928))) (j 42 (j 43 z (r u2929)) (j 43 (r u2930) (r u2931)))))) z) z) (j 21 (j 17 (j 27 (j 7 (j 31 (j 42 (j 43 z (r u2932)) (j 43 (r u2933) (r u2934))) (j 42 (j 43 z (r u2935)) (j 43 (r u2936) (r u2937)))) (j 31 (j 42 (j 43 z (r u2938)) (j 43 (r u2939) (r u2940))) (j 42 (j 43 z (r u2941)) (j 43 (r u2942) (r u2943))))) z) z) (j 31 (j 27 (j 7 (j 17 (j 42 (j 43 z (r u2944)) (j 43 (r u2945) (r u2946))) (j 42 (j 43 z (r u2947)) (j 43 (r u2948) (r u2949)))) (j 17 (j 42 (j 43 z (r u2950)) (j 43 (r u2951) (r u2952))) (j 42 (j 43 z (r u2953)) (j 43 (r u2954) (r u2955))))) z) (j 7 (j 17 (j 27 (j 42 (j 43 z (r u2956)) (j 43 (r u2957) (r u2958))) (j 42 (j 43 z (r u2959)) (j 43 (r u2960) (r u2961)))) (j 27 (j 42 (j 43 z (r u2962)) (j 43 (r u2963) (r u2964))) (j 42 (j 43 z (r u2965)) (j 43 (r u2966) (r u2967))))) (j 17 (j 27 (j 42 (j 43 z (r u2968)) (j 43 (r u2969) (r u2970))) (j 42 (j 43 z (r u2971)) (j 43 (r u2972) (r u2973)))) (j 27 (j 42 (j 43 z (r u2974)) (j 43 (r u2975) (r u2976))) (j 42 (j 43 z (r u2977)) (j 43 (r u2978) (r u2979))))))))) (j 42 (j 43 z (j 11 (j 7 (j 17 (j 21 (j 27 (j 31 (r u2980) (r u2981)) z) (j 31 (j 27 (r u2982) z) (j 27 (r u2983) (r u2984)))) z) z) (j 21 (j 17 (j 27 (j 7 (j 31 (r u2985) (r u2986)) (j 31 (r u2987) (r u2988))) z) z) (j 31 (j 27 (j 7 (j 17 (r u2989) (r u2990)) (j 17 (r u2991) (r u2992))) z) (j 7 (j 17 (j 27 (r u2993) (r u2994)) (j 27 (r u2995) (r u2996))) (j 17 (j 27 (r u2997) (r u2998)) (j 27 (r u2999) (r u3000)))))))) o)) (by decide +kernel)
private theorem u3002 : ¬P 537661219569697 6907449377856 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u3003 : ¬P 537662293311521 6908523119680 :=
  win 2147483648 (j 30 z o) (by decide +kernel)
private theorem u3004 : ¬P 537661220618273 6907450426432 :=
  win 1140917312 (j 5 z (j 15 z (j 25 z o))) (by decide +kernel)
private theorem u3005 : ¬P 537662294360097 6908524168256 :=
  win 67175488 (j 25 z (j 5 z (j 15 z o))) (by decide +kernel)
private theorem u3006 : ¬P 537662361468961 6908591277120 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u3007 : ¬P 537661219570721 6907449378880 :=
  win 2048 (j 10 z o) (by decide +kernel)
private theorem u3008 : ¬P 537662293312545 6908523120704 :=
  win 68223040 (j 5 z (j 15 z (j 25 z o))) (by decide +kernel)
private theorem u3009 : ¬P 537661219570785 6907449378944 :=
  win 4672924418048 (j 47 z (j 43 z o)) (by decide +kernel)
private theorem u3010 : ¬P 537662293312609 6908523120768 :=
  win 2147483648 (j 30 z o) (by decide +kernel)
private theorem u3011 : ¬P 537661220619297 6907450427456 :=
  win 1140916224 (j 15 z (j 25 z o)) (by decide +kernel)
private theorem u3012 : ¬P 537661220684833 6907450492992 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u3013 : ¬P 537661220619361 6907450427520 :=
  win 1140916224 (j 15 z (j 25 z o)) (by decide +kernel)
private theorem u3014 : ¬P 537661220684897 6907450493056 :=
  win 4672924418048 (j 47 z (j 43 z o)) (by decide +kernel)
private theorem u3015 : ¬P 537662294361121 6908524169280 :=
  win 67108864 (j 25 z o) (by decide +kernel)
private theorem u3016 : ¬P 537662361469985 6908591278144 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u3017 : ¬P 537662294426657 6908524234816 :=
  win 67108864 (j 25 z o) (by decide +kernel)
private theorem u3018 : ¬P 537662361535521 6908591343680 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u3019 : ¬P 537662294361185 6908524169344 :=
  win 67108864 (j 25 z o) (by decide +kernel)
private theorem u3020 : ¬P 537662361470049 6908591278208 :=
  win 4672924418048 (j 47 z (j 43 z o)) (by decide +kernel)
private theorem u3021 : ¬P 537662294426721 6908524234880 :=
  win 67108864 (j 25 z o) (by decide +kernel)
private theorem u3022 : ¬P 537662361535585 6908591343744 :=
  win 4672924418048 (j 47 z (j 43 z o)) (by decide +kernel)
private theorem u3023 : ¬P 544362510517345 414600792192 :=
  win 137438953472 (j 42 (j 38 (j 11 (j 7 (j 17 (j 21 (j 27 (j 31 (j 36 (r u2917) (r u2980)) (j 36 (r u2920) (r u2981))) z) (j 31 (j 27 (j 36 (r u2923) (r u2982)) z) (j 27 (j 36 (r u2926) (r u2983)) (j 36 (r u2929) (r u2984))))) z) z) (j 21 (j 17 (j 27 (j 7 (j 31 (j 36 (r u2932) (r u2985)) (j 36 (r u2935) (r u2986))) (j 31 (j 36 (r u2938) (r u2987)) (j 36 (r u2941) (r u2988)))) z) z) (j 31 (j 27 (j 7 (j 17 (j 36 (r u2944) (r u2989)) (j 36 (r u2947) (r u2990))) (j 17 (j 36 (r u2950) (r u2991)) (j 36 (r u2953) (r u2992)))) z) (j 7 (j 17 (j 27 (j 36 (r u2956) (r u2993)) (j 36 (r u2959) (r u2994))) (j 27 (j 36 (r u2962) (r u2995)) (j 36 (r u2965) (r u2996)))) (j 17 (j 27 (j 36 (r u2968) (r u2997)) (j 36 (r u2971) (r u2998))) (j 27 (j 36 (r u2974) (r u2999)) (j 36 (r u2977) (r u3000)))))))) z) (j 36 (j 11 (j 7 (j 17 (j 21 (j 27 (j 31 (j 38 (r u2919) (r u3002)) (j 38 (r u2922) (r u3003))) z) (j 31 (j 27 (j 38 (r u2925) (r u3004)) z) (j 27 (j 38 (r u2928) (r u3005)) (j 38 (r u2931) (r u3006))))) z) z) (j 21 (j 17 (j 27 (j 7 (j 31 (j 38 (r u2934) (r u3007)) (j 38 (r u2937) (r u3008))) (j 31 (j 38 (r u2940) (r u3009)) (j 38 (r u2943) (r u3010)))) z) z) (j 31 (j 27 (j 7 (j 17 (j 38 (r u2946) (r u3011)) (j 38 (r u2949) (r u3012))) (j 17 (j 38 (r u2952) (r u3013)) (j 38 (r u2955) (r u3014)))) z) (j 7 (j 17 (j 27 (j 38 (r u2958) (r u3015)) (j 38 (r u2961) (r u3016))) (j 27 (j 38 (r u2964) (r u3017)) (j 38 (r u2967) (r u3018)))) (j 17 (j 27 (j 38 (r u2970) (r u3019)) (j 38 (r u2973) (r u3020))) (j 27 (j 38 (r u2976) (r u3021)) (j 38 (r u2979) (r u3022)))))))) o)) (by decide +kernel)
private theorem u3024 : ¬P 535568497804321 8937896216640 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u3025 : ¬P 535568564913185 8937963325504 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u3026 : ¬P 535568497869857 8937896282176 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u3027 : ¬P 535568564978721 8937963391040 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u3028 : ¬P 535568497804385 8937896216704 :=
  win 65536 (j 15 (j 26 z (j 21 (j 37 (j 7 (j 11 (j 32 (j 43 (r u2739) (r u2740)) (j 43 (r u2770) (r u2771))) z) (j 11 z (j 32 (j 43 (r u2743) (r u2744)) (j 43 (r u2774) (r u2775))))) (j 43 (j 7 (j 11 (j 32 (r u2746) (r u2777)) z) (j 11 z (j 32 (r u2748) (r u2779)))) (j 7 (j 11 (j 32 (r u2750) (r u2781)) z) (j 11 z (j 32 (r u2752) (r u2783)))))) z)) o) (by decide +kernel)
private theorem u3029 : ¬P 249626821132321 285946175030336 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u3030 : ¬P 531101797842977 13267291341888 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u3031 : ¬P 249626821132385 285946175032448 :=
  win 1024 (j 5 z o) (by decide +kernel)
private theorem u3032 : ¬P 531101797843041 13267291344000 :=
  win 1024 (j 5 z o) (by decide +kernel)
private theorem u3033 : ¬P 249695540609057 286014894507072 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u3034 : ¬P 249695540609121 286014894509184 :=
  win 1024 (j 5 z o) (by decide +kernel)
private theorem u3035 : ¬P 535568563830817 8937964307520 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u3036 : ¬P 535568563830881 8937964309632 :=
  win 1024 (j 5 z o) (by decide +kernel)
private theorem u3037 : ¬P 535568564913249 8937963325568 :=
  win 65536 (j 15 (j 37 (j 7 (j 11 (j 21 (j 27 (j 32 (j 43 (r u2739) (r u2740)) (j 43 (r u2770) (r u2771))) z) (j 27 z (j 32 (j 43 (r u2803) (r u2804)) (j 43 (r u3029) (r u3030))))) z) (j 11 z (j 21 (j 27 (j 32 (j 43 (r u2743) (r u2744)) (j 43 (r u2774) (r u2775))) z) (j 27 z (j 32 (j 43 (r u2805) (r u2806)) (j 43 (r u3031) (r u3032))))))) (j 43 (j 7 (j 11 (j 21 (j 27 (j 32 (r u2746) (r u2777)) z) (j 27 z (j 32 (r u2807) (r u3033)))) z) (j 11 z (j 21 (j 27 (j 32 (r u2748) (r u2779)) z) (j 27 z (j 32 (r u2808) (r u3034)))))) (j 7 (j 11 (j 21 (j 27 (j 32 (r u2750) (r u2781)) z) (j 27 z (j 32 (r u2809) (r u3035)))) z) (j 11 z (j 21 (j 27 (j 32 (r u2752) (r u2783)) z) (j 27 z (j 32 (r u2810) (r u3036)))))))) o) (by decide +kernel)
private theorem u3038 : ¬P 249623500324897 285942852158528 :=
  win 35651584 (j 20 z o) (by decide +kernel)
private theorem u3039 : ¬P 531098477035553 13263968470080 :=
  win 35651584 (j 20 z o) (by decide +kernel)
private theorem u3040 : ¬P 535496523546657 9003360912448 :=
  win 35651584 (j 20 z o) (by decide +kernel)
private theorem u3041 : ¬P 249623500325921 285942852159552 :=
  win 35653632 (j 10 z (j 20 z o)) (by decide +kernel)
private theorem u3042 : ¬P 249623500391457 285942852225088 :=
  win 35784704 (j 10 z (j 16 z (j 20 z o))) (by decide +kernel)
private theorem u3043 : ¬P 249623500325985 285942852159616 :=
  win 65536 (j 15 z o) (by decide +kernel)
private theorem u3044 : ¬P 36283883749409 72602128286784 :=
  win 2233382993920 (j 40 z o) (by decide +kernel)
private theorem u3045 : ¬P 36283884797985 72602162889792 :=
  win 2233418645504 (j 20 z (j 40 z o)) (by decide +kernel)
private theorem u3046 : ¬P 38482907004961 74869871019072 :=
  win 74835510165504 (j 41 z (j 45 z o)) (by decide +kernel)
private theorem u3047 : ¬P 36318243487777 72637561766976 :=
  win 70438537396224 (j 35 z (j 45 z o)) (by decide +kernel)
private theorem u3048 : ¬P 38517266743329 74836585022528 :=
  win 74836583907328 (j 35 z (j 41 z (j 45 z o))) (by decide +kernel)
private theorem u3049 : ¬P 38482908053537 74869905622080 :=
  win 74835545817088 (j 20 z (j 41 z (j 45 z o))) (by decide +kernel)
private theorem u3050 : ¬P 36318244536353 72637596369984 :=
  win 70438573047808 (j 20 z (j 35 z (j 45 z o))) (by decide +kernel)
private theorem u3051 : ¬P 38517267791905 74836619625536 :=
  win 74836619558912 (j 20 z (j 35 z (j 41 z (j 45 z o)))) (by decide +kernel)
private theorem u3052 : ¬P 35184372088865 71468255806528 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u3053 : ¬P 36283883750433 72602128287808 :=
  win 2233384108032 (j 40 z (j 15 (j 6 z (j 46 z (j 11 (r u3052) z))) o)) (by decide +kernel)
private theorem u3054 : ¬P 36283883750497 72602128287872 :=
  win 2233382993920 (j 40 z o) (by decide +kernel)
private theorem u3055 : ¬P 38482907005985 74869871020096 :=
  win 74835511279680 (j 5 z (j 15 z (j 41 z (j 45 z o)))) (by decide +kernel)
private theorem u3056 : ¬P 36318243488801 72637561768000 :=
  win 70438538510400 (j 5 z (j 15 z (j 35 z (j 45 z o)))) (by decide +kernel)
private theorem u3057 : ¬P 38517266744353 74836585023552 :=
  win 74836585021504 (j 5 z (j 15 z (j 35 z (j 41 z (j 45 z o))))) (by decide +kernel)
private theorem u3058 : ¬P 38482907006049 74869871020160 :=
  win 74835510165504 (j 41 z (j 45 z o)) (by decide +kernel)
private theorem u3059 : ¬P 36318243488865 72637561768064 :=
  win 70438537396224 (j 35 z (j 45 z o)) (by decide +kernel)
private theorem u3060 : ¬P 1099511627809 37417755083840 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u3061 : ¬P 1099511627873 37417755085952 :=
  win 1024 (j 5 z o) (by decide +kernel)
private theorem u3062 : ¬P 38517266744417 74836585023616 :=
  win 74836585021440 (j 35 z (j 41 z (j 45 z (j 15 (j 7 (j 11 (r u3060) z) (j 11 z (r u3061))) o)))) (by decide +kernel)
private theorem u3063 : ¬P 36283884799009 72602162890816 :=
  win 2233418647552 (j 10 z (j 20 z (j 40 z o))) (by decide +kernel)
private theorem u3064 : ¬P 36283883815969 72602130450496 :=
  win 2233385224192 (j 10 z (j 16 z (j 40 z o))) (by decide +kernel)
private theorem u3065 : ¬P 36283884864545 72602162956352 :=
  win 2233418778624 (j 10 z (j 16 z (j 20 z (j 40 z o)))) (by decide +kernel)
private theorem u3066 : ¬P 36283884799073 72602162890880 :=
  win 2233382993920 (j 40 z o) (by decide +kernel)
private theorem u3067 : ¬P 36283883816033 72602130450560 :=
  win 2233382993920 (j 40 z o) (by decide +kernel)
private theorem u3068 : ¬P 36283884864609 72602162956416 :=
  win 2233382993920 (j 40 z o) (by decide +kernel)
private theorem u3069 : ¬P 38482908054561 74869905623104 :=
  win 74835545819136 (j 10 z (j 20 z (j 41 z (j 45 z o)))) (by decide +kernel)
private theorem u3070 : ¬P 36318244537377 72637596371008 :=
  win 70438573049856 (j 10 z (j 20 z (j 35 z (j 45 z o)))) (by decide +kernel)
private theorem u3071 : ¬P 38517267792929 74836619626560 :=
  win 74836619560960 (j 10 z (j 20 z (j 35 z (j 41 z (j 45 z o))))) (by decide +kernel)
private theorem u3072 : ¬P 38482907071521 74869873182784 :=
  win 74835512395776 (j 10 z (j 16 z (j 41 z (j 45 z o)))) (by decide +kernel)
private theorem u3073 : ¬P 36318243554337 72637563930688 :=
  win 70438539626496 (j 10 z (j 16 z (j 35 z (j 45 z o)))) (by decide +kernel)
private theorem u3074 : ¬P 38517266809889 74836587186240 :=
  win 74836586137600 (j 10 z (j 16 z (j 35 z (j 41 z (j 45 z o))))) (by decide +kernel)
private theorem u3075 : ¬P 38482908120097 74869905688640 :=
  win 74835545950208 (j 10 z (j 16 z (j 20 z (j 41 z (j 45 z o))))) (by decide +kernel)
private theorem u3076 : ¬P 36318244602913 72637596436544 :=
  win 70438573180928 (j 10 z (j 16 z (j 20 z (j 35 z (j 45 z o))))) (by decide +kernel)
private theorem u3077 : ¬P 38517267858465 74836619692096 :=
  win 74836619692032 (j 10 z (j 16 z (j 20 z (j 35 z (j 41 z (j 45 z o)))))) (by decide +kernel)
private theorem u3078 : ¬P 38482908054625 74869905623168 :=
  win 74835510165504 (j 41 z (j 45 z o)) (by decide +kernel)
private theorem u3079 : ¬P 36318244537441 72637596371072 :=
  win 70438537396224 (j 35 z (j 45 z o)) (by decide +kernel)
private theorem u3080 : ¬P 38517267792993 74836619626624 :=
  win 74836583907328 (j 35 z (j 41 z (j 45 z o))) (by decide +kernel)
private theorem u3081 : ¬P 38482907071585 74869873182848 :=
  win 74835510165504 (j 41 z (j 45 z o)) (by decide +kernel)
private theorem u3082 : ¬P 36318243554401 72637563930752 :=
  win 70438537396224 (j 35 z (j 45 z o)) (by decide +kernel)
private theorem u3083 : ¬P 38517266809953 74836587186304 :=
  win 74836583907328 (j 35 z (j 41 z (j 45 z o))) (by decide +kernel)
private theorem u3084 : ¬P 38482908120161 74869905688704 :=
  win 74835510165504 (j 41 z (j 45 z o)) (by decide +kernel)
private theorem u3085 : ¬P 36318244602977 72637596436608 :=
  win 70438537396224 (j 35 z (j 45 z o)) (by decide +kernel)
private theorem u3086 : ¬P 38517267858529 74836619692160 :=
  win 74836583907328 (j 35 z (j 41 z (j 45 z o))) (by decide +kernel)
private theorem u3087 : ¬P 249623500391521 285942852225152 :=
  win 281474976710656 (j 47 (j 11 (j 7 (j 17 (j 36 (j 30 (j 42 (j 21 (j 25 (r u3044) z) (j 25 z (r u3045))) z) z) (j 21 (j 25 (j 30 (j 42 z (r u3046)) (j 42 (r u3047) (r u3048))) z) (j 25 z (j 30 (j 42 z (r u3049)) (j 42 (r u3050) (r u3051)))))) z) z) (j 21 (j 17 (j 25 (j 36 (j 30 (j 42 (j 7 (r u3053) (r u3054)) z) z) (j 7 (j 30 (j 42 z (r u3055)) (j 42 (r u3056) (r u3057))) (j 30 (j 42 z (r u3058)) (j 42 (r u3059) (r u3062))))) z) z) (j 36 (j 30 (j 42 (j 7 (j 17 (j 25 z (r u3063)) (j 25 (r u3064) (r u3065))) (j 17 (j 25 z (r u3066)) (j 25 (r u3067) (r u3068)))) z) z) (j 7 (j 17 (j 25 z (j 30 (j 42 z (r u3069)) (j 42 (r u3070) (r u3071)))) (j 25 (j 30 (j 42 z (r u3072)) (j 42 (r u3073) (r u3074))) (j 30 (j 42 z (r u3075)) (j 42 (r u3076) (r u3077))))) (j 17 (j 25 z (j 30 (j 42 z (r u3078)) (j 42 (r u3079) (r u3080)))) (j 25 (j 30 (j 42 z (r u3081)) (j 42 (r u3082) (r u3083))) (j 30 (j 42 z (r u3084)) (j 42 (r u3085) (r u3086))))))))) o) (by decide +kernel)
private theorem u3088 : ¬P 531098477036577 13263968471104 :=
  win 35653632 (j 10 z (j 20 z o)) (by decide +kernel)
private theorem u3089 : ¬P 535496523547681 9003360913472 :=
  win 35653632 (j 10 z (j 20 z o)) (by decide +kernel)
private theorem u3090 : ¬P 531098477102113 13263968536640 :=
  win 35784704 (j 10 z (j 16 z (j 20 z o))) (by decide +kernel)
private theorem u3091 : ¬P 535496523613217 9003360979008 :=
  win 35784704 (j 10 z (j 16 z (j 20 z o))) (by decide +kernel)
private theorem u3092 : ¬P 531098477036641 13263968471168 :=
  win 65536 (j 15 z o) (by decide +kernel)
private theorem u3093 : ¬P 535496523547745 9003360913536 :=
  win 65536 (j 15 z o) (by decide +kernel)
private theorem u3094 : ¬P 105553116299297 144036024353856 :=
  win 142936511610880 (j 46 z o) (by decide +kernel)
private theorem u3095 : ¬P 105553117347873 144036058956864 :=
  win 142936547262464 (j 20 z (j 46 z o)) (by decide +kernel)
private theorem u3096 : ¬P 246290604654625 289171559220288 :=
  win 286972534849536 (j 45 z (j 47 z o)) (by decide +kernel)
private theorem u3097 : ¬P 107752139554849 146303767086144 :=
  win 5566277615616 (j 41 z (j 45 z o)) (by decide +kernel)
private theorem u3098 : ¬P 248489627910177 287041255441472 :=
  win 287041254326272 (j 41 z (j 45 z (j 47 z o))) (by decide +kernel)
private theorem u3099 : ¬P 246290605703201 289171593823296 :=
  win 286972570501120 (j 20 z (j 45 z (j 47 z o))) (by decide +kernel)
private theorem u3100 : ¬P 107752140603425 146303801689152 :=
  win 5566313267200 (j 20 z (j 41 z (j 45 z o))) (by decide +kernel)
private theorem u3101 : ¬P 248489628958753 287041290044480 :=
  win 287041289977856 (j 20 z (j 41 z (j 45 z (j 47 z o)))) (by decide +kernel)
private theorem u3102 : ¬P 105553116300321 144036024354880 :=
  win 142936512724992 (j 46 z (j 15 (j 6 z (j 40 z (j 11 (r u3052) z))) o)) (by decide +kernel)
private theorem u3103 : ¬P 105553116300385 144036024354944 :=
  win 142936511610880 (j 46 z o) (by decide +kernel)
private theorem u3104 : ¬P 246290604655649 289171559221312 :=
  win 286972535963712 (j 5 z (j 15 z (j 45 z (j 47 z o)))) (by decide +kernel)
private theorem u3105 : ¬P 107752139555873 146303767087168 :=
  win 5566278729792 (j 5 z (j 15 z (j 41 z (j 45 z o)))) (by decide +kernel)
private theorem u3106 : ¬P 248489627911201 287041255442496 :=
  win 287041255440448 (j 5 z (j 15 z (j 41 z (j 45 z (j 47 z o))))) (by decide +kernel)
private theorem u3107 : ¬P 246290604655713 289171559221376 :=
  win 286972534849536 (j 45 z (j 47 z o)) (by decide +kernel)
private theorem u3108 : ¬P 107752139555937 146303767087232 :=
  win 5566277615616 (j 41 z (j 45 z o)) (by decide +kernel)
private theorem u3109 : ¬P 70368744177697 178120883700800 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u3110 : ¬P 70368744177761 178120883702912 :=
  win 1024 (j 5 z o) (by decide +kernel)
private theorem u3111 : ¬P 248489627911265 287041255442560 :=
  win 287041255440384 (j 41 z (j 45 z (j 47 z (j 15 (j 7 (j 11 (r u3109) z) (j 11 z (r u3110))) o)))) (by decide +kernel)
private theorem u3112 : ¬P 105553117348897 144036058957888 :=
  win 142936547264512 (j 10 z (j 20 z (j 46 z o))) (by decide +kernel)
private theorem u3113 : ¬P 105553116365857 144036026517568 :=
  win 142936513841152 (j 10 z (j 16 z (j 46 z o))) (by decide +kernel)
private theorem u3114 : ¬P 105553117414433 144036059023424 :=
  win 142936547395584 (j 10 z (j 16 z (j 20 z (j 46 z o)))) (by decide +kernel)
private theorem u3115 : ¬P 105553117348961 144036058957952 :=
  win 142936511610880 (j 46 z o) (by decide +kernel)
private theorem u3116 : ¬P 105553116365921 144036026517632 :=
  win 142936511610880 (j 46 z o) (by decide +kernel)
private theorem u3117 : ¬P 105553117414497 144036059023488 :=
  win 142936511610880 (j 46 z o) (by decide +kernel)
private theorem u3118 : ¬P 246290605704225 289171593824320 :=
  win 286972570503168 (j 10 z (j 20 z (j 45 z (j 47 z o)))) (by decide +kernel)
private theorem u3119 : ¬P 107752140604449 146303801690176 :=
  win 5566313269248 (j 10 z (j 20 z (j 41 z (j 45 z o)))) (by decide +kernel)
private theorem u3120 : ¬P 248489628959777 287041290045504 :=
  win 287041289979904 (j 10 z (j 20 z (j 41 z (j 45 z (j 47 z o))))) (by decide +kernel)
private theorem u3121 : ¬P 246290604721185 289171561384000 :=
  win 286972537079808 (j 10 z (j 16 z (j 45 z (j 47 z o)))) (by decide +kernel)
private theorem u3122 : ¬P 107752139621409 146303769249856 :=
  win 5566279845888 (j 10 z (j 16 z (j 41 z (j 45 z o)))) (by decide +kernel)
private theorem u3123 : ¬P 248489627976737 287041257605184 :=
  win 287041256556544 (j 10 z (j 16 z (j 41 z (j 45 z (j 47 z o))))) (by decide +kernel)
private theorem u3124 : ¬P 246290605769761 289171593889856 :=
  win 286972570634240 (j 10 z (j 16 z (j 20 z (j 45 z (j 47 z o))))) (by decide +kernel)
private theorem u3125 : ¬P 107752140669985 146303801755712 :=
  win 5566313400320 (j 10 z (j 16 z (j 20 z (j 41 z (j 45 z o))))) (by decide +kernel)
private theorem u3126 : ¬P 248489629025313 287041290111040 :=
  win 287041290110976 (j 10 z (j 16 z (j 20 z (j 41 z (j 45 z (j 47 z o)))))) (by decide +kernel)
private theorem u3127 : ¬P 246290605704289 289171593824384 :=
  win 286972534849536 (j 45 z (j 47 z o)) (by decide +kernel)
private theorem u3128 : ¬P 107752140604513 146303801690240 :=
  win 5566277615616 (j 41 z (j 45 z o)) (by decide +kernel)
private theorem u3129 : ¬P 248489628959841 287041290045568 :=
  win 287041254326272 (j 41 z (j 45 z (j 47 z o))) (by decide +kernel)
private theorem u3130 : ¬P 246290604721249 289171561384064 :=
  win 286972534849536 (j 45 z (j 47 z o)) (by decide +kernel)
private theorem u3131 : ¬P 107752139621473 146303769249920 :=
  win 5566277615616 (j 41 z (j 45 z o)) (by decide +kernel)
private theorem u3132 : ¬P 248489627976801 287041257605248 :=
  win 287041254326272 (j 41 z (j 45 z (j 47 z o))) (by decide +kernel)
private theorem u3133 : ¬P 246290605769825 289171593889920 :=
  win 286972534849536 (j 45 z (j 47 z o)) (by decide +kernel)
private theorem u3134 : ¬P 107752140670049 146303801755776 :=
  win 5566277615616 (j 41 z (j 45 z o)) (by decide +kernel)
private theorem u3135 : ¬P 248489629025377 287041290111104 :=
  win 287041254326272 (j 41 z (j 45 z (j 47 z o))) (by decide +kernel)
private theorem u3136 : ¬P 106652627927073 142970872464448 :=
  win 142970871349248 (j 40 z (j 46 z o)) (by decide +kernel)
private theorem u3137 : ¬P 108851651182625 145238615196736 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u3138 : ¬P 106652628975649 142970907067456 :=
  win 142970907000832 (j 20 z (j 40 z (j 46 z o))) (by decide +kernel)
private theorem u3139 : ¬P 108851652231201 145238649799744 :=
  win 35651584 (j 20 z o) (by decide +kernel)
private theorem u3140 : ¬P 106652627928097 142970872465472 :=
  win 142970872463424 (j 5 z (j 15 z (j 40 z (j 46 z o)))) (by decide +kernel)
private theorem u3141 : ¬P 108851651183649 145238615197760 :=
  win 1114176 (j 5 z (j 15 z o)) (by decide +kernel)
private theorem u3142 : ¬P 106652627928161 142970872465536 :=
  win 142970871349248 (j 40 z (j 46 z o)) (by decide +kernel)
private theorem u3143 : ¬P 108851651183713 145238615197824 :=
  win 140771848093696 (j 40 z (j 46 z o)) (by decide +kernel)
private theorem u3144 : ¬P 106652628976673 142970907068480 :=
  win 142970907002880 (j 10 z (j 20 z (j 40 z (j 46 z o)))) (by decide +kernel)
private theorem u3145 : ¬P 108851652232225 145238649800768 :=
  win 35653632 (j 10 z (j 20 z o)) (by decide +kernel)
private theorem u3146 : ¬P 106652627993633 142970874628160 :=
  win 142970873579520 (j 10 z (j 16 z (j 40 z (j 46 z o)))) (by decide +kernel)
private theorem u3147 : ¬P 108851651249185 145238617360448 :=
  win 2230272 (j 10 z (j 16 z o)) (by decide +kernel)
private theorem u3148 : ¬P 106652629042209 142970907134016 :=
  win 142970907133952 (j 10 z (j 16 z (j 20 z (j 40 z (j 46 z o))))) (by decide +kernel)
private theorem u3149 : ¬P 108851652297761 145238649866304 :=
  win 35784704 (j 10 z (j 16 z (j 20 z o))) (by decide +kernel)
private theorem u3150 : ¬P 106652628976737 142970907068544 :=
  win 142970871349248 (j 40 z (j 46 z o)) (by decide +kernel)
private theorem u3151 : ¬P 108851652232289 145238649800832 :=
  win 65536 (j 15 z o) (by decide +kernel)
private theorem u3152 : ¬P 106652627993697 142970874628224 :=
  win 142970871349248 (j 40 z (j 46 z o)) (by decide +kernel)
private theorem u3153 : ¬P 108851651249249 145238617360512 :=
  win 1048576 (j 15 z o) (by decide +kernel)
private theorem u3154 : ¬P 106652629042273 142970907134080 :=
  win 142970871349248 (j 40 z (j 46 z o)) (by decide +kernel)
private theorem u3155 : ¬P 108851652297825 145238649866368 :=
  win 140771848093696 (j 40 z (j 46 z o)) (by decide +kernel)
private theorem u3156 : ¬P 531098477102177 13263968536704 :=
  win 8797166764032 (j 35 (j 11 (j 7 (j 17 (j 42 (j 36 (j 48 (j 21 (j 25 (r u3094) z) (j 25 z (r u3095))) z) z) (j 21 (j 25 (j 36 (j 48 z (r u3096)) (j 48 (r u3097) (r u3098))) z) (j 25 z (j 36 (j 48 z (r u3099)) (j 48 (r u3100) (r u3101)))))) z) z) (j 21 (j 17 (j 25 (j 42 (j 36 (j 48 (j 7 (r u3102) (r u3103)) z) z) (j 7 (j 36 (j 48 z (r u3104)) (j 48 (r u3105) (r u3106))) (j 36 (j 48 z (r u3107)) (j 48 (r u3108) (r u3111))))) z) z) (j 42 (j 36 (j 48 (j 7 (j 17 (j 25 z (r u3112)) (j 25 (r u3113) (r u3114))) (j 17 (j 25 z (r u3115)) (j 25 (r u3116) (r u3117)))) z) z) (j 7 (j 17 (j 25 z (j 36 (j 48 z (r u3118)) (j 48 (r u3119) (r u3120)))) (j 25 (j 36 (j 48 z (r u3121)) (j 48 (r u3122) (r u3123))) (j 36 (j 48 z (r u3124)) (j 48 (r u3125) (r u3126))))) (j 17 (j 25 z (j 36 (j 48 z (r u3127)) (j 48 (r u3128) (r u3129)))) (j 25 (j 36 (j 48 z (r u3130)) (j 48 (r u3131) (r u3132))) (j 36 (j 48 z (r u3133)) (j 48 (r u3134) (r u3135))))))))) (j 48 (j 11 (j 7 (j 17 (j 21 (j 25 (j 36 (j 42 (r u3136) z) (j 42 z (r u3137))) z) (j 25 z (j 36 (j 42 (r u3138) z) (j 42 z (r u3139))))) z) z) (j 21 (j 17 (j 25 (j 7 (j 36 (j 42 (r u3140) z) (j 42 z (r u3141))) (j 36 (j 42 (r u3142) z) (j 42 z (r u3143)))) z) z) (j 7 (j 17 (j 25 z (j 36 (j 42 (r u3144) z) (j 42 z (r u3145)))) (j 25 (j 36 (j 42 (r u3146) z) (j 42 z (r u3147))) (j 36 (j 42 (r u3148) z) (j 42 z (r u3149))))) (j 17 (j 25 z (j 36 (j 42 (r u3150) z) (j 42 z (r u3151)))) (j 25 (j 36 (j 42 (r u3152) z) (j 42 z (r u3153))) (j 36 (j 42 (r u3154) z) (j 42 z (r u3155)))))))) o)) (by decide +kernel)
private theorem u3157 : ¬P 388127604637729 151766965486656 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u3158 : ¬P 388161964376097 151802398966848 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u3159 : ¬P 388127605686305 151767000089664 :=
  win 35651584 (j 20 z o) (by decide +kernel)
private theorem u3160 : ¬P 388161965424673 151802433569856 :=
  win 35651584 (j 20 z o) (by decide +kernel)
private theorem u3161 : ¬P 388127604638753 151766965487680 :=
  win 1114176 (j 5 z (j 15 z o)) (by decide +kernel)
private theorem u3162 : ¬P 388161964377121 151802398967872 :=
  win 1114176 (j 5 z (j 15 z o)) (by decide +kernel)
private theorem u3163 : ¬P 388127604638817 151766965487744 :=
  win 2233382993920 (j 40 z (j 46 z o)) (by decide +kernel)
private theorem u3164 : ¬P 316693708537889 221071630402624 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u3165 : ¬P 316693708537953 221071630404736 :=
  win 1024 (j 5 z o) (by decide +kernel)
private theorem u3166 : ¬P 388161964377185 151802398967936 :=
  win 1114112 (j 15 (j 47 z (j 43 z (j 41 (j 30 z (j 36 z (j 7 (j 11 (r u3164) z) (j 11 z (r u3165))))) (j 7 (j 11 (j 30 (j 36 (r u2841) z) (j 36 z (r u2845))) z) (j 11 z (j 30 (j 36 (r u2843) z) (j 36 z (r u2846)))))))) o) (by decide +kernel)
private theorem u3167 : ¬P 388127605687329 151767000090688 :=
  win 35653632 (j 10 z (j 20 z o)) (by decide +kernel)
private theorem u3168 : ¬P 388161965425697 151802433570880 :=
  win 35653632 (j 10 z (j 20 z o)) (by decide +kernel)
private theorem u3169 : ¬P 388127604704289 151766967650368 :=
  win 2230272 (j 10 z (j 16 z o)) (by decide +kernel)
private theorem u3170 : ¬P 388161964442657 151802401130560 :=
  win 2230272 (j 10 z (j 16 z o)) (by decide +kernel)
private theorem u3171 : ¬P 388127605752865 151767000156224 :=
  win 35784704 (j 10 z (j 16 z (j 20 z o))) (by decide +kernel)
private theorem u3172 : ¬P 388161965491233 151802433636416 :=
  win 35784704 (j 10 z (j 16 z (j 20 z o))) (by decide +kernel)
private theorem u3173 : ¬P 388127605687393 151767000090752 :=
  win 65536 (j 15 z o) (by decide +kernel)
private theorem u3174 : ¬P 388161965425761 151802433570944 :=
  win 65536 (j 15 z o) (by decide +kernel)
private theorem u3175 : ¬P 388127604704353 151766967650432 :=
  win 1048576 (j 15 z o) (by decide +kernel)
private theorem u3176 : ¬P 388161964442721 151802401130624 :=
  win 1048576 (j 15 z o) (by decide +kernel)
private theorem u3177 : ¬P 388127605752929 151767000156288 :=
  win 2233382993920 (j 40 z (j 46 z o)) (by decide +kernel)
private theorem u3178 : ¬P 388161965491297 151802433636480 :=
  win 2199023255552 (j 40 z (j 46 z o)) (by decide +kernel)
private theorem u3179 : ¬P 535496523613281 9003360979072 :=
  win 137438953472 (j 42 (j 43 z (j 11 (j 7 (j 17 (j 21 (j 25 (j 30 (j 36 (r u3157) z) (j 36 z (r u3158))) z) (j 25 z (j 30 (j 36 (r u3159) z) (j 36 z (r u3160))))) z) z) (j 21 (j 17 (j 25 (j 7 (j 30 (j 36 (r u3161) z) (j 36 z (r u3162))) (j 30 (j 36 (r u3163) z) (j 36 z (r u3166)))) z) z) (j 7 (j 17 (j 25 z (j 30 (j 36 (r u3167) z) (j 36 z (r u3168)))) (j 25 (j 30 (j 36 (r u3169) z) (j 36 z (r u3170))) (j 30 (j 36 (r u3171) z) (j 36 z (r u3172))))) (j 17 (j 25 z (j 30 (j 36 (r u3173) z) (j 36 z (r u3174)))) (j 25 (j 30 (j 36 (r u3175) z) (j 36 z (r u3176))) (j 30 (j 36 (r u3177) z) (j 36 z (r u3178))))))))) o) (by decide +kernel)
private theorem u3180 : ¬P 535568497869921 8937896282240 :=
  win 4362076160 (j 25 (j 11 (j 7 (j 17 (j 21 (j 37 (j 31 (j 43 (r u2817) (r u2818)) z) (j 43 (j 31 z (r u2819)) (j 31 (r u2820) (r u2821)))) z) z) z) (j 37 (j 31 (j 7 (j 17 (j 21 (j 43 (r u2822) (r u2823)) z) (j 21 z (j 43 (r u2824) (r u2825)))) (j 17 (j 21 (j 43 (r u2840) (r u2851)) z) (j 21 z (j 43 (r u2852) (r u2853))))) z) (j 43 (j 31 z (j 7 (j 17 (j 21 (r u2854) z) (j 21 z (r u2855))) (j 17 (j 21 (r u2860) z) (j 21 z (r u2861))))) (j 7 (j 17 (j 21 (j 31 (r u2862) (r u2863)) z) (j 21 z (j 31 (r u2864) (r u2865)))) (j 17 (j 21 (j 31 (r u2872) (r u2881)) z) (j 21 z (j 31 (r u2882) (r u2883)))))))) (j 31 (j 21 z (j 11 (j 7 (j 17 (j 43 (j 37 (r u3038) z) (j 37 (r u3039) (r u3040))) z) z) (j 43 (j 37 (j 7 (j 17 (r u3041) (r u3042)) (j 17 (r u3043) (r u3087))) z) (j 7 (j 17 (j 37 (r u3088) (r u3089)) (j 37 (r u3090) (r u3091))) (j 17 (j 37 (r u3092) (r u3093)) (j 37 (r u3156) (r u3179))))))) o)) (by decide +kernel)
private theorem u3181 : ¬P 249623532830753 285942884664384 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u3182 : ¬P 249623533879329 285942885712960 :=
  win 67175488 (j 5 z (j 15 z (j 25 z o))) (by decide +kernel)
private theorem u3183 : ¬P 531098509541409 13264000975936 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u3184 : ¬P 535496556052513 9003393418304 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u3185 : ¬P 531098510589985 13264002024512 :=
  win 67175488 (j 5 z (j 15 z (j 25 z o))) (by decide +kernel)
private theorem u3186 : ¬P 535496557101089 9003394466880 :=
  win 67175488 (j 5 z (j 15 z (j 25 z o))) (by decide +kernel)
private theorem u3187 : ¬P 249623532831777 285942884665408 :=
  win 2048 (j 10 z o) (by decide +kernel)
private theorem u3188 : ¬P 106652661448737 142972013249600 :=
  win 142970871350336 (j 5 z (j 40 z (j 46 z o))) (by decide +kernel)
private theorem u3189 : ¬P 247390149804065 288107548116032 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u3190 : ¬P 106652661448801 142972013251712 :=
  win 142970871349248 (j 40 z (j 46 z o)) (by decide +kernel)
private theorem u3191 : ¬P 247390149804129 288107548118144 :=
  win 1024 (j 5 z o) (by decide +kernel)
private theorem u3192 : ¬P 106687021187105 143006372987968 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u3193 : ¬P 106687021187169 143006372990080 :=
  win 1024 (j 5 z o) (by decide +kernel)
private theorem u3194 : ¬P 108886044442657 145205396243520 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u3195 : ¬P 108886044442721 145205396245632 :=
  win 1024 (j 5 z o) (by decide +kernel)
private theorem u3196 : ¬P 249623532831841 285942884665472 :=
  win 65536 (j 15 (j 30 z (j 20 z (j 26 z (j 36 (j 7 (j 11 (j 42 (j 48 (r u3188) z) (j 48 z (r u3189))) z) (j 11 z (j 42 (j 48 (r u3190) z) (j 48 z (r u3191))))) (j 42 (j 48 (j 7 (j 11 (r u3192) z) (j 11 z (r u3193))) z) (j 7 (j 11 (j 48 (r u3194) (r u2731)) z) (j 11 z (j 48 (r u3195) (r u2732))))))))) o) (by decide +kernel)
private theorem u3197 : ¬P 531098509542433 13264000976960 :=
  win 2048 (j 10 z o) (by decide +kernel)
private theorem u3198 : ¬P 535496556053537 9003393419328 :=
  win 2048 (j 10 z o) (by decide +kernel)
private theorem u3199 : ¬P 388127638159393 151768106271808 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u3200 : ¬P 528865126514721 15428664427584 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u3201 : ¬P 388127638159457 151768106273920 :=
  win 1024 (j 5 z o) (by decide +kernel)
private theorem u3202 : ¬P 528865126514785 15428664429696 :=
  win 4398046511104 (j 47 z o) (by decide +kernel)
private theorem u3203 : ¬P 388161997897761 151802466010176 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u3204 : ¬P 388161997897825 151802466012288 :=
  win 1024 (j 5 z o) (by decide +kernel)
private theorem u3205 : ¬P 531098509542497 13264000977024 :=
  win 65536 (j 15 (j 30 z (j 20 z (j 26 z (j 36 (j 7 (j 11 (j 42 (j 43 z (r u3199)) (j 43 (r u3189) (r u3200))) z) (j 11 z (j 42 (j 43 z (r u3201)) (j 43 (r u3191) (r u3202))))) (j 42 (j 43 z (j 7 (j 11 (r u3203) z) (j 11 z (r u3204)))) (j 7 (j 11 (j 43 (r u2731) (r u2733)) z) (j 11 z (j 43 (r u2732) (r u2735))))))))) o) (by decide +kernel)
private theorem u3206 : ¬P 533263173025825 11168056869952 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u3207 : ¬P 533263173025889 11168056872064 :=
  win 1024 (j 5 z o) (by decide +kernel)
private theorem u3208 : ¬P 535496556053601 9003393419392 :=
  win 65536 (j 15 (j 30 z (j 20 z (j 26 z (j 36 (j 43 (j 37 (j 7 (j 11 (r u3189) z) (j 11 z (r u3191))) z) (j 7 (j 11 (j 37 (r u3200) (r u3206)) z) (j 11 z (j 37 (r u3202) (r u3207))))) (j 43 (j 37 (j 7 (j 11 (r u2731) z) (j 11 z (r u2732))) z) (j 7 (j 11 (j 37 (r u2733) (r u2734)) z) (j 11 z (j 37 (r u2735) (r u2736))))))))) o) (by decide +kernel)
private theorem u3209 : ¬P 249623533880353 285942885713984 :=
  win 2097152 (j 20 z o) (by decide +kernel)
private theorem u3210 : ¬P 249623533945889 285942885779520 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u3211 : ¬P 249623533880417 285942885714048 :=
  win 2097152 (j 20 z o) (by decide +kernel)
private theorem u3212 : ¬P 247390116282401 288106407330880 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u3213 : ¬P 106686987665441 143006305944640 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u3214 : ¬P 249589139537953 285976103552064 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u3215 : ¬P 108886010920993 145205329200192 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u3216 : ¬P 247390116283425 288106407331904 :=
  win 1114176 (j 5 z (j 15 z o)) (by decide +kernel)
private theorem u3217 : ¬P 247390116348961 288106409494592 :=
  win 2230272 (j 10 z (j 16 z o)) (by decide +kernel)
private theorem u3218 : ¬P 247390116283489 288106407331968 :=
  win 2233382993920 (j 46 z (j 40 z o)) (by decide +kernel)
private theorem u3219 : ¬P 247390116349025 288106409494656 :=
  win 1048576 (j 15 z o) (by decide +kernel)
private theorem u3220 : ¬P 106686987666465 143006305945664 :=
  win 1114176 (j 5 z (j 15 z o)) (by decide +kernel)
private theorem u3221 : ¬P 106686987732001 143006308108352 :=
  win 2230272 (j 10 z (j 16 z o)) (by decide +kernel)
private theorem u3222 : ¬P 106686987666529 143006305945728 :=
  win 142936511610880 (j 40 z (j 46 z o)) (by decide +kernel)
private theorem u3223 : ¬P 106686987732065 143006308108416 :=
  win 1048576 (j 15 z o) (by decide +kernel)
private theorem u3224 : ¬P 249589139538977 285976103553088 :=
  win 1114176 (j 5 z (j 15 z o)) (by decide +kernel)
private theorem u3225 : ¬P 108886010922017 145205329201216 :=
  win 1114176 (j 5 z (j 15 z o)) (by decide +kernel)
private theorem u3226 : ¬P 249589139604513 285976105715776 :=
  win 2230272 (j 10 z (j 16 z o)) (by decide +kernel)
private theorem u3227 : ¬P 108886010987553 145205331363904 :=
  win 2230272 (j 10 z (j 16 z o)) (by decide +kernel)
private theorem u3228 : ¬P 105553116266529 144036023239744 :=
  win 142936511610880 (j 46 z o) (by decide +kernel)
private theorem u3229 : ¬P 105553116266593 144036023241856 :=
  win 142936511610880 (j 46 z o) (by decide +kernel)
private theorem u3230 : ¬P 246290604621857 289171558106176 :=
  win 286972534850624 (j 5 z (j 45 z (j 47 z o))) (by decide +kernel)
private theorem u3231 : ¬P 107752139522081 146303765972032 :=
  win 5566277616704 (j 5 z (j 41 z (j 45 z o))) (by decide +kernel)
private theorem u3232 : ¬P 248489627877409 287041254327360 :=
  win 287041254327360 (j 5 z (j 41 z (j 45 z (j 47 z o)))) (by decide +kernel)
private theorem u3233 : ¬P 246290604621921 289171558108288 :=
  win 286972534849536 (j 45 z (j 47 z o)) (by decide +kernel)
private theorem u3234 : ¬P 107752139522145 146303765974144 :=
  win 5566277615616 (j 41 z (j 45 z o)) (by decide +kernel)
private theorem u3235 : ¬P 248489627877473 287041254329472 :=
  win 287041254326272 (j 41 z (j 45 z (j 47 z o))) (by decide +kernel)
private theorem u3236 : ¬P 249589139539041 285976103553152 :=
  win 1114112 (j 15 (j 42 (j 36 (j 48 (j 7 (j 11 (j 35 (r u3228) (r u2826)) z) (j 11 z (j 35 (r u3229) (r u2828)))) z) z) (j 7 (j 11 (j 35 (j 36 (j 48 z (r u3230)) (j 48 (r u3231) (r u3232))) (j 36 (j 48 z (r u2827)) (j 48 (r u2832) (r u2833)))) z) (j 11 z (j 35 (j 36 (j 48 z (r u3233)) (j 48 (r u3234) (r u3235))) (j 36 (j 48 z (r u2829)) (j 48 (r u2836) (r u2837))))))) o) (by decide +kernel)
private theorem u3237 : ¬P 36283883716641 72602127172672 :=
  win 2233382993920 (j 40 z o) (by decide +kernel)
private theorem u3238 : ¬P 36283883716705 72602127174784 :=
  win 2233382993920 (j 40 z o) (by decide +kernel)
private theorem u3239 : ¬P 38482906972193 74869869904960 :=
  win 74835510166592 (j 5 z (j 41 z (j 45 z o))) (by decide +kernel)
private theorem u3240 : ¬P 36318243455009 72637560652864 :=
  win 70438537397312 (j 5 z (j 35 z (j 45 z o))) (by decide +kernel)
private theorem u3241 : ¬P 38517266710561 74836583908416 :=
  win 74836583908416 (j 5 z (j 35 z (j 41 z (j 45 z o)))) (by decide +kernel)
private theorem u3242 : ¬P 38482906972257 74869869907072 :=
  win 74835510165504 (j 41 z (j 45 z o)) (by decide +kernel)
private theorem u3243 : ¬P 36318243455073 72637560654976 :=
  win 70438537396224 (j 35 z (j 45 z o)) (by decide +kernel)
private theorem u3244 : ¬P 38517266710625 74836583910528 :=
  win 74836583907328 (j 35 z (j 41 z (j 45 z o))) (by decide +kernel)
private theorem u3245 : ¬P 108886010922081 145205329201280 :=
  win 1114112 (j 15 (j 36 (j 30 (j 42 (j 7 (j 11 (j 47 (r u3237) (r u2826)) z) (j 11 z (j 47 (r u3238) (r u2828)))) z) z) (j 7 (j 11 (j 30 (j 42 z (j 47 (r u3239) (r u2832))) (j 42 (j 47 (r u3240) (r u2830)) (j 47 (r u3241) (r u2834)))) z) (j 11 z (j 30 (j 42 z (j 47 (r u3242) (r u2836))) (j 42 (j 47 (r u3243) (r u2831)) (j 47 (r u3244) (r u2838))))))) o) (by decide +kernel)
private theorem u3246 : ¬P 249589139604577 285976105715840 :=
  win 1048576 (j 15 z o) (by decide +kernel)
private theorem u3247 : ¬P 108886010987617 145205331363968 :=
  win 1048576 (j 15 z o) (by decide +kernel)
private theorem u3248 : ¬P 249623533945953 285942885779584 :=
  win 67108864 (j 25 (j 11 (j 7 (j 17 (j 21 (j 36 (j 30 (j 42 (j 48 (r u3136) z) (j 48 z (r u3212))) z) (j 42 (j 30 z (j 48 (r u3213) z)) (j 30 (j 48 (r u3137) (r u3214)) (j 48 (r u3215) (r u2817))))) z) z) z) (j 36 (j 30 (j 7 (j 17 (j 21 (j 42 (j 48 (r u3140) z) (j 48 z (r u3216))) z) (j 21 z (j 42 (j 48 (r u3146) z) (j 48 z (r u3217))))) (j 17 (j 21 (j 42 (j 48 (r u3142) z) (j 48 z (r u3218))) z) (j 21 z (j 42 (j 48 (r u3152) z) (j 48 z (r u3219)))))) z) (j 42 (j 30 z (j 48 (j 7 (j 17 (j 21 (r u3220) z) (j 21 z (r u3221))) (j 17 (j 21 (r u3222) z) (j 21 z (r u3223)))) z)) (j 7 (j 17 (j 21 (j 30 (j 48 (r u3141) (r u3224)) (j 48 (r u3225) (r u2822))) z) (j 21 z (j 30 (j 48 (r u3147) (r u3226)) (j 48 (r u3227) (r u2824))))) (j 17 (j 21 (j 30 (j 48 (r u3143) (r u3236)) (j 48 (r u3245) (r u2840))) z) (j 21 z (j 30 (j 48 (r u3153) (r u3246)) (j 48 (r u3247) (r u2852))))))))) o) (by decide +kernel)
private theorem u3249 : ¬P 531098510591009 13264002025536 :=
  win 2097152 (j 20 z o) (by decide +kernel)
private theorem u3250 : ¬P 535496557102113 9003394467904 :=
  win 2097152 (j 20 z o) (by decide +kernel)
private theorem u3251 : ¬P 531098510656545 13264002091072 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u3252 : ¬P 535496557167649 9003394533440 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u3253 : ¬P 531098510591073 13264002025600 :=
  win 2097152 (j 20 z o) (by decide +kernel)
private theorem u3254 : ¬P 535496557102177 9003394467968 :=
  win 2097152 (j 20 z o) (by decide +kernel)
private theorem u3255 : ¬P 531098510656609 13264002091136 :=
  win 8797233872896 (j 25 (j 11 (j 7 (j 17 (j 21 (j 42 (j 36 (j 48 (j 35 (r u3094) (r u3136)) z) z) (j 35 (j 36 (j 48 z (r u3096)) (j 48 (r u3097) (r u3098))) (j 36 (j 48 z (r u3212)) (j 48 (r u3137) (r u3214))))) z) z) z) (j 42 (j 36 (j 48 (j 7 (j 17 (j 21 (j 35 (r u3102) (r u3140)) z) (j 21 z (j 35 (r u3113) (r u3146)))) (j 17 (j 21 (j 35 (r u3103) (r u3142)) z) (j 21 z (j 35 (r u3116) (r u3152))))) z) z) (j 7 (j 17 (j 21 (j 35 (j 36 (j 48 z (r u3104)) (j 48 (r u3105) (r u3106))) (j 36 (j 48 z (r u3216)) (j 48 (r u3141) (r u3224)))) z) (j 21 z (j 35 (j 36 (j 48 z (r u3121)) (j 48 (r u3122) (r u3123))) (j 36 (j 48 z (r u3217)) (j 48 (r u3147) (r u3226)))))) (j 17 (j 21 (j 35 (j 36 (j 48 z (r u3107)) (j 48 (r u3108) (r u3111))) (j 36 (j 48 z (r u3218)) (j 48 (r u3143) (r u3236)))) z) (j 21 z (j 35 (j 36 (j 48 z (r u3130)) (j 48 (r u3131) (r u3132))) (j 36 (j 48 z (r u3219)) (j 48 (r u3153) (r u3246))))))))) (j 35 (j 21 z (j 11 (j 7 (j 17 (j 42 (j 36 (j 48 (r u3095) z) z) (j 36 (j 48 z (r u3099)) (j 48 (r u3100) (r u3101)))) z) z) (j 42 (j 36 (j 48 (j 7 (j 17 (r u3112) (r u3114)) (j 17 (r u3115) (r u3117))) z) z) (j 7 (j 17 (j 36 (j 48 z (r u3118)) (j 48 (r u3119) (r u3120))) (j 36 (j 48 z (r u3124)) (j 48 (r u3125) (r u3126)))) (j 17 (j 36 (j 48 z (r u3127)) (j 48 (r u3128) (r u3129))) (j 36 (j 48 z (r u3133)) (j 48 (r u3134) (r u3135)))))))) (j 48 (j 21 z (j 11 (j 7 (j 17 (j 36 (j 42 (r u3138) z) (j 42 z (r u3139))) z) z) (j 7 (j 17 (j 36 (j 42 (r u3144) z) (j 42 z (r u3145))) (j 36 (j 42 (r u3148) z) (j 42 z (r u3149)))) (j 17 (j 36 (j 42 (r u3150) z) (j 42 z (r u3151))) (j 36 (j 42 (r u3154) z) (j 42 z (r u3155))))))) o))) (by decide +kernel)
private theorem u3256 : ¬P 535496557167713 9003394533504 :=
  win 8934672826368 (j 42 (j 36 (j 48 (j 11 (j 7 (j 17 (j 21 (j 25 (j 35 (r u3094) (r u3136)) z) (j 25 z (j 35 (r u3095) (r u3138)))) z) z) (j 21 (j 17 (j 25 (j 7 (j 35 (r u3102) (r u3140)) (j 35 (r u3103) (r u3142))) z) z) (j 7 (j 17 (j 25 z (j 35 (r u3112) (r u3144))) (j 25 (j 35 (r u3113) (r u3146)) (j 35 (r u3114) (r u3148)))) (j 17 (j 25 z (j 35 (r u3115) (r u3150))) (j 25 (j 35 (r u3116) (r u3152)) (j 35 (r u3117) (r u3154))))))) z) z) (j 25 (j 11 (j 7 (j 17 (j 21 (j 35 (j 36 (j 48 z (r u3096)) (j 48 (r u3097) (r u3098))) (j 36 (j 48 z (r u3212)) (j 48 (r u3137) (r u3214)))) z) z) z) (j 7 (j 17 (j 21 (j 35 (j 36 (j 48 z (r u3104)) (j 48 (r u3105) (r u3106))) (j 36 (j 48 z (r u3216)) (j 48 (r u3141) (r u3224)))) z) (j 21 z (j 35 (j 36 (j 48 z (r u3121)) (j 48 (r u3122) (r u3123))) (j 36 (j 48 z (r u3217)) (j 48 (r u3147) (r u3226)))))) (j 17 (j 21 (j 35 (j 36 (j 48 z (r u3107)) (j 48 (r u3108) (r u3111))) (j 36 (j 48 z (r u3218)) (j 48 (r u3143) (r u3236)))) z) (j 21 z (j 35 (j 36 (j 48 z (r u3130)) (j 48 (r u3131) (r u3132))) (j 36 (j 48 z (r u3219)) (j 48 (r u3153) (r u3246)))))))) (j 35 (j 21 z (j 11 (j 7 (j 17 (j 36 (j 48 z (r u3099)) (j 48 (r u3100) (r u3101))) z) z) (j 7 (j 17 (j 36 (j 48 z (r u3118)) (j 48 (r u3119) (r u3120))) (j 36 (j 48 z (r u3124)) (j 48 (r u3125) (r u3126)))) (j 17 (j 36 (j 48 z (r u3127)) (j 48 (r u3128) (r u3129))) (j 36 (j 48 z (r u3133)) (j 48 (r u3134) (r u3135))))))) (j 48 (j 21 z (j 36 z (j 11 (j 7 (j 17 (r u3139) z) z) (j 7 (j 17 (r u3145) (r u3149)) (j 17 (r u3151) (r u3155)))))) o)))) (by decide +kernel)
private theorem u3257 : ¬P 535568564978785 8937963391104 :=
  win 4294967296 (j 31 (j 27 (j 11 (j 7 (j 17 (j 43 (j 37 (j 21 (r u3181) (r u3182)) z) (j 21 (j 37 (r u3183) (r u3184)) (j 37 (r u3185) (r u3186)))) z) z) (j 21 (j 17 (j 43 (j 37 (j 7 (r u3187) (r u3196)) z) (j 7 (j 37 (r u3197) (r u3198)) (j 37 (r u3205) (r u3208)))) z) (j 43 (j 37 (j 7 (j 17 (r u3209) (r u3210)) (j 17 (r u3211) (r u3248))) z) (j 7 (j 17 (j 37 (r u3249) (r u3250)) (j 37 (r u3251) (r u3252))) (j 17 (j 37 (r u3253) (r u3254)) (j 37 (r u3255) (r u3256))))))) z) o) (by decide +kernel)
private theorem u3258 : ¬P 544502029780001 279242147904 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u3259 : ¬P 544502096888865 279309256768 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u3260 : ¬P 544502029845537 279242213440 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u3261 : ¬P 544502096954401 279309322304 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u3262 : ¬P 544502029780065 279242147968 :=
  win 65536 (j 15 (j 26 z (j 21 (j 32 (j 7 (j 11 (j 38 (r u2750) (r u2763)) z) (j 11 z (j 38 (r u2752) (r u2765)))) (j 38 (j 7 (j 11 (r u2781) z) (j 11 z (r u2783))) (j 7 (j 11 (r u2789) z) (j 11 z (r u2791))))) z)) o) (by decide +kernel)
private theorem u3263 : ¬P 544502095806497 279310238784 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u3264 : ¬P 544502095806561 279310240896 :=
  win 1024 (j 5 z o) (by decide +kernel)
private theorem u3265 : ¬P 544502096888929 279309256832 :=
  win 65536 (j 15 (j 32 (j 7 (j 11 (j 21 (j 27 (j 38 (r u2750) (r u2763)) z) (j 27 z (j 38 (r u2809) (r u2814)))) z) (j 11 z (j 21 (j 27 (j 38 (r u2752) (r u2765)) z) (j 27 z (j 38 (r u2810) (r u2815)))))) (j 38 (j 7 (j 11 (j 21 (j 27 (r u2781) z) (j 27 z (r u3035))) z) (j 11 z (j 21 (j 27 (r u2783) z) (j 27 z (r u3036))))) (j 7 (j 11 (j 21 (j 27 (r u2789) z) (j 27 z (r u3263))) z) (j 11 z (j 21 (j 27 (r u2791) z) (j 27 z (r u3264))))))) o) (by decide +kernel)
private theorem u3266 : ¬P 544430054473761 348967208000 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u3267 : ¬P 544498773950497 282395214912 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u3268 : ¬P 544430054474785 348967209024 :=
  win 1114176 (j 5 z (j 15 z o)) (by decide +kernel)
private theorem u3269 : ¬P 544498773951521 282395215936 :=
  win 1114176 (j 5 z (j 15 z o)) (by decide +kernel)
private theorem u3270 : ¬P 544430054540321 348969371712 :=
  win 2230272 (j 10 z (j 16 z o)) (by decide +kernel)
private theorem u3271 : ¬P 544498774017057 282397378624 :=
  win 2230272 (j 10 z (j 16 z o)) (by decide +kernel)
private theorem u3272 : ¬P 544395694702625 382252090432 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u3273 : ¬P 544430054440993 348966093888 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u3274 : ¬P 544395694702689 382252092544 :=
  win 1024 (j 5 z o) (by decide +kernel)
private theorem u3275 : ¬P 544430054441057 348966096000 :=
  win 1024 (j 5 z o) (by decide +kernel)
private theorem u3276 : ¬P 544430054474849 348967209088 :=
  win 1114112 (j 15 (j 36 (j 30 (j 32 (j 7 (j 11 (j 38 (r u2866) (r u2902)) z) (j 11 z (j 38 (r u2867) (r u2903)))) z) z) (j 38 (j 32 (j 7 (j 11 (j 30 (r u2868) (r u2869)) z) (j 11 z (j 30 (r u2870) (r u2871)))) z) (j 7 (j 11 (j 30 (j 32 (r u2904) (r u3272)) (j 32 (r u2905) (r u3273))) z) (j 11 z (j 30 (j 32 (r u2906) (r u3274)) (j 32 (r u2907) (r u3275))))))) o) (by decide +kernel)
private theorem u3277 : ¬P 544464414179361 315680097344 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u3278 : ¬P 544498773917729 282394100800 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u3279 : ¬P 544464414179425 315680099456 :=
  win 1024 (j 5 z o) (by decide +kernel)
private theorem u3280 : ¬P 544498773917793 282394102912 :=
  win 1024 (j 5 z o) (by decide +kernel)
private theorem u3281 : ¬P 544498773951585 282395216000 :=
  win 1114112 (j 15 (j 38 (j 32 (j 7 (j 11 (j 30 (j 31 (r u2868) (r u2877)) (j 31 (r u2869) (r u2878))) z) (j 11 z (j 30 (j 31 (r u2870) (r u2879)) (j 31 (r u2871) (r u2880))))) z) (j 7 (j 11 (j 30 (j 31 (j 32 (r u2904) (r u3272)) (j 32 (r u2909) (r u3277))) (j 31 (j 32 (r u2905) (r u3273)) (j 32 (r u2910) (r u3278)))) z) (j 11 z (j 30 (j 31 (j 32 (r u2906) (r u3274)) (j 32 (r u2911) (r u3279))) (j 31 (j 32 (r u2907) (r u3275)) (j 32 (r u2912) (r u3280))))))) o) (by decide +kernel)
private theorem u3282 : ¬P 544430054540385 348969371776 :=
  win 1048576 (j 15 z o) (by decide +kernel)
private theorem u3283 : ¬P 544498774017121 282397378688 :=
  win 1048576 (j 15 z o) (by decide +kernel)
private theorem u3284 : ¬P 544292616568865 482145797184 :=
  win 35651584 (j 20 z o) (by decide +kernel)
private theorem u3285 : ¬P 544430055522337 349001811008 :=
  win 35651584 (j 20 z o) (by decide +kernel)
private theorem u3286 : ¬P 544292616569889 482145798208 :=
  win 35653632 (j 10 z (j 20 z o)) (by decide +kernel)
private theorem u3287 : ¬P 544430055523361 349001812032 :=
  win 35653632 (j 10 z (j 20 z o)) (by decide +kernel)
private theorem u3288 : ¬P 544292616635425 482145863744 :=
  win 35784704 (j 10 z (j 16 z (j 20 z o))) (by decide +kernel)
private theorem u3289 : ¬P 544430055588897 349001877568 :=
  win 35784704 (j 10 z (j 16 z (j 20 z o))) (by decide +kernel)
private theorem u3290 : ¬P 544292616569953 482145798272 :=
  win 65536 (j 15 z o) (by decide +kernel)
private theorem u3291 : ¬P 544430055523425 349001812096 :=
  win 65536 (j 15 z o) (by decide +kernel)
private theorem u3292 : ¬P 544292616635489 482145863808 :=
  win 137438953472 (j 42 (j 38 (j 11 (j 7 (j 17 (j 21 (j 25 (j 30 (j 36 (r u3157) z) (j 36 z (r u3158))) z) (j 25 z (j 30 (j 36 (r u3159) z) (j 36 z (r u3160))))) z) z) (j 21 (j 17 (j 25 (j 7 (j 30 (j 36 (r u3161) z) (j 36 z (r u3162))) (j 30 (j 36 (r u3163) z) (j 36 z (r u3166)))) z) z) (j 7 (j 17 (j 25 z (j 30 (j 36 (r u3167) z) (j 36 z (r u3168)))) (j 25 (j 30 (j 36 (r u3169) z) (j 36 z (r u3170))) (j 30 (j 36 (r u3171) z) (j 36 z (r u3172))))) (j 17 (j 25 z (j 30 (j 36 (r u3173) z) (j 36 z (r u3174)))) (j 25 (j 30 (j 36 (r u3175) z) (j 36 z (r u3176))) (j 30 (j 36 (r u3177) z) (j 36 z (r u3178)))))))) z) o) (by decide +kernel)
private theorem u3293 : ¬P 457396837187617 84662396453952 :=
  win 8796093022208 (j 48 z o) (by decide +kernel)
private theorem u3294 : ¬P 466192930209825 76141181338688 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u3295 : ¬P 457396838236193 84662431056960 :=
  win 35651584 (j 20 z o) (by decide +kernel)
private theorem u3296 : ¬P 466192931258401 76141215941696 :=
  win 35651584 (j 20 z o) (by decide +kernel)
private theorem u3297 : ¬P 457396837188641 84662396454976 :=
  win 1114176 (j 5 z (j 15 z o)) (by decide +kernel)
private theorem u3298 : ¬P 466192930210849 76141181339712 :=
  win 1114176 (j 5 z (j 15 z o)) (by decide +kernel)
private theorem u3299 : ¬P 457396837188705 84662396455040 :=
  win 8796093022208 (j 48 z o) (by decide +kernel)
private theorem u3300 : ¬P 466192930210913 76141181339776 :=
  win 4672924418048 (j 43 z (j 47 z o)) (by decide +kernel)
private theorem u3301 : ¬P 457396838237217 84662431057984 :=
  win 35653632 (j 10 z (j 20 z o)) (by decide +kernel)
private theorem u3302 : ¬P 466192931259425 76141215942720 :=
  win 35653632 (j 10 z (j 20 z o)) (by decide +kernel)
private theorem u3303 : ¬P 457396837254177 84662398617664 :=
  win 2230272 (j 10 z (j 16 z o)) (by decide +kernel)
private theorem u3304 : ¬P 466192930276385 76141183502400 :=
  win 2230272 (j 10 z (j 16 z o)) (by decide +kernel)
private theorem u3305 : ¬P 457396838302753 84662431123520 :=
  win 35784704 (j 10 z (j 16 z (j 20 z o))) (by decide +kernel)
private theorem u3306 : ¬P 466192931324961 76141216008256 :=
  win 35784704 (j 10 z (j 16 z (j 20 z o))) (by decide +kernel)
private theorem u3307 : ¬P 457396838237281 84662431058048 :=
  win 8796093022208 (j 48 z o) (by decide +kernel)
private theorem u3308 : ¬P 466192931259489 76141215942784 :=
  win 65536 (j 15 z o) (by decide +kernel)
private theorem u3309 : ¬P 457396837254241 84662398617728 :=
  win 8796093022208 (j 48 z o) (by decide +kernel)
private theorem u3310 : ¬P 466192930276449 76141183502464 :=
  win 1048576 (j 15 z o) (by decide +kernel)
private theorem u3311 : ¬P 457396838302817 84662431123584 :=
  win 8796093022208 (j 48 z o) (by decide +kernel)
private theorem u3312 : ¬P 466192931325025 76141216008320 :=
  win 4672924418048 (j 43 z (j 47 z o)) (by decide +kernel)
private theorem u3313 : ¬P 527765581365281 16492675531840 :=
  win 4398046511104 (j 47 z o) (by decide +kernel)
private theorem u3314 : ¬P 536561674387489 7971460416576 :=
  win 2199023255552 (j 46 z o) (by decide +kernel)
private theorem u3315 : ¬P 532163627876385 12232067974208 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u3316 : ¬P 540959720898593 3710852858944 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u3317 : ¬P 527765582413857 16492710134848 :=
  win 35651584 (j 20 z o) (by decide +kernel)
private theorem u3318 : ¬P 536561675436065 7971495019584 :=
  win 35651584 (j 20 z o) (by decide +kernel)
private theorem u3319 : ¬P 532163628924961 12232102577216 :=
  win 35651584 (j 20 z o) (by decide +kernel)
private theorem u3320 : ¬P 540959721947169 3710887461952 :=
  win 35651584 (j 20 z o) (by decide +kernel)
private theorem u3321 : ¬P 527765581366305 16492675532864 :=
  win 1114176 (j 5 z (j 15 z o)) (by decide +kernel)
private theorem u3322 : ¬P 536561674388513 7971460417600 :=
  win 1114176 (j 5 z (j 15 z o)) (by decide +kernel)
private theorem u3323 : ¬P 532163627877409 12232067975232 :=
  win 1114176 (j 5 z (j 15 z o)) (by decide +kernel)
private theorem u3324 : ¬P 540959720899617 3710852859968 :=
  win 1114176 (j 5 z (j 15 z o)) (by decide +kernel)
private theorem u3325 : ¬P 527765581366369 16492675532928 :=
  win 4398046511104 (j 47 z o) (by decide +kernel)
private theorem u3326 : ¬P 536561674388577 7971460417664 :=
  win 2199023255552 (j 46 z o) (by decide +kernel)
private theorem u3327 : ¬P 175921860444193 357341279028288 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u3328 : ¬P 175921860444257 357341279030400 :=
  win 1024 (j 5 z o) (by decide +kernel)
private theorem u3329 : ¬P 532163627877473 12232067975296 :=
  win 11132556345344 (j 46 z (j 42 z (j 48 z (j 15 (j 40 z (j 7 (j 11 (r u3327) z) (j 11 z (r u3328)))) o)))) (by decide +kernel)
private theorem u3330 : ¬P 457396837154849 84662395339840 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u3331 : ¬P 466192930177057 76141180224576 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u3332 : ¬P 457396837154913 84662395341952 :=
  win 8796093022208 (j 48 z o) (by decide +kernel)
private theorem u3333 : ¬P 466192930177121 76141180226688 :=
  win 1024 (j 5 z o) (by decide +kernel)
private theorem u3334 : ¬P 492581209243681 50577534878784 :=
  win 46179488367680 (j 5 z (j 46 z (j 48 z o))) (by decide +kernel)
private theorem u3335 : ¬P 527765581332513 16492674417728 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u3336 : ¬P 501377302265889 42056319763520 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u3337 : ¬P 536561674354721 7971459302464 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u3338 : ¬P 496979255754785 46316927321152 :=
  win 46316927321152 (j 5 z (j 42 z (j 46 z (j 48 z o)))) (by decide +kernel)
private theorem u3339 : ¬P 532163627843617 12232066860096 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u3340 : ¬P 505775348776993 37795712205888 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u3341 : ¬P 540959720865825 3710851744832 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u3342 : ¬P 492581209243745 50577534880896 :=
  win 46179488366592 (j 46 z (j 48 z o)) (by decide +kernel)
private theorem u3343 : ¬P 527765581332577 16492674419840 :=
  win 4398046511104 (j 47 z o) (by decide +kernel)
private theorem u3344 : ¬P 501377302265953 42056319765632 :=
  win 1024 (j 5 z o) (by decide +kernel)
private theorem u3345 : ¬P 536561674354785 7971459304576 :=
  win 2199023255552 (j 46 z o) (by decide +kernel)
private theorem u3346 : ¬P 496979255754849 46316927323264 :=
  win 46316927320064 (j 42 z (j 46 z (j 48 z o))) (by decide +kernel)
private theorem u3347 : ¬P 532163627843681 12232066862208 :=
  win 1024 (j 5 z o) (by decide +kernel)
private theorem u3348 : ¬P 505775348777057 37795712208000 :=
  win 1024 (j 5 z o) (by decide +kernel)
private theorem u3349 : ¬P 540959720865889 3710851746944 :=
  win 1024 (j 5 z o) (by decide +kernel)
private theorem u3350 : ¬P 540959720899681 3710852860032 :=
  win 1114112 (j 15 (j 41 (j 40 z (j 37 (j 7 (j 11 (j 38 (r u3330) (r u3331)) z) (j 11 z (j 38 (r u3332) (r u3333)))) z)) (j 7 (j 11 (j 37 (j 38 (j 40 (r u3334) (r u3335)) (j 40 (r u3336) (r u3337))) (j 38 (j 40 (r u3338) (r u3339)) (j 40 (r u3340) (r u3341)))) z) (j 11 z (j 37 (j 38 (j 40 (r u3342) (r u3343)) (j 40 (r u3344) (r u3345))) (j 38 (j 40 (r u3346) (r u3347)) (j 40 (r u3348) (r u3349))))))) o) (by decide +kernel)
private theorem u3351 : ¬P 527765582414881 16492710135872 :=
  win 35653632 (j 10 z (j 20 z o)) (by decide +kernel)
private theorem u3352 : ¬P 536561675437089 7971495020608 :=
  win 35653632 (j 10 z (j 20 z o)) (by decide +kernel)
private theorem u3353 : ¬P 532163628925985 12232102578240 :=
  win 35653632 (j 10 z (j 20 z o)) (by decide +kernel)
private theorem u3354 : ¬P 540959721948193 3710887462976 :=
  win 35653632 (j 10 z (j 20 z o)) (by decide +kernel)
private theorem u3355 : ¬P 527765581431841 16492677695552 :=
  win 2230272 (j 10 z (j 16 z o)) (by decide +kernel)
private theorem u3356 : ¬P 536561674454049 7971462580288 :=
  win 2230272 (j 10 z (j 16 z o)) (by decide +kernel)
private theorem u3357 : ¬P 532163627942945 12232070137920 :=
  win 2230272 (j 10 z (j 16 z o)) (by decide +kernel)
private theorem u3358 : ¬P 540959720965153 3710855022656 :=
  win 2230272 (j 10 z (j 16 z o)) (by decide +kernel)
private theorem u3359 : ¬P 527765582480417 16492710201408 :=
  win 35784704 (j 10 z (j 16 z (j 20 z o))) (by decide +kernel)
private theorem u3360 : ¬P 536561675502625 7971495086144 :=
  win 35784704 (j 10 z (j 16 z (j 20 z o))) (by decide +kernel)
private theorem u3361 : ¬P 532163628991521 12232102643776 :=
  win 35784704 (j 10 z (j 16 z (j 20 z o))) (by decide +kernel)
private theorem u3362 : ¬P 540959722013729 3710887528512 :=
  win 35784704 (j 10 z (j 16 z (j 20 z o))) (by decide +kernel)
private theorem u3363 : ¬P 527765582414945 16492710135936 :=
  win 4398046511104 (j 47 z o) (by decide +kernel)
private theorem u3364 : ¬P 536561675437153 7971495020672 :=
  win 2199023255552 (j 46 z o) (by decide +kernel)
private theorem u3365 : ¬P 532163628926049 12232102578304 :=
  win 65536 (j 15 z o) (by decide +kernel)
private theorem u3366 : ¬P 540959721948257 3710887463040 :=
  win 65536 (j 15 z o) (by decide +kernel)
private theorem u3367 : ¬P 527765581431905 16492677695616 :=
  win 4398046511104 (j 47 z o) (by decide +kernel)
private theorem u3368 : ¬P 536561674454113 7971462580352 :=
  win 2199023255552 (j 46 z o) (by decide +kernel)
private theorem u3369 : ¬P 532163627943009 12232070137984 :=
  win 1048576 (j 15 z o) (by decide +kernel)
private theorem u3370 : ¬P 540959720965217 3710855022720 :=
  win 1048576 (j 15 z o) (by decide +kernel)
private theorem u3371 : ¬P 527765582480481 16492710201472 :=
  win 4398046511104 (j 47 z o) (by decide +kernel)
private theorem u3372 : ¬P 536561675502689 7971495086208 :=
  win 2199023255552 (j 46 z o) (by decide +kernel)
private theorem u3373 : ¬P 532163628991585 12232102643840 :=
  win 11132555231232 (j 46 z (j 42 z (j 48 z o))) (by decide +kernel)
private theorem u3374 : ¬P 422212465098785 83562884826176 :=
  win 74766790688768 (j 47 z o) (by decide +kernel)
private theorem u3375 : ¬P 431008558120993 75041669710912 :=
  win 75041668595712 (j 43 z (j 47 z o)) (by decide +kernel)
private theorem u3376 : ¬P 426610511609889 81501300524096 :=
  win 11132555231232 (j 42 z (j 48 z o)) (by decide +kernel)
private theorem u3377 : ¬P 435406604632097 72980085408832 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u3378 : ¬P 422212466147361 83562919429184 :=
  win 74766826340352 (j 20 z (j 47 z o)) (by decide +kernel)
private theorem u3379 : ¬P 431008559169569 75041704313920 :=
  win 75041704247296 (j 20 z (j 43 z (j 47 z o))) (by decide +kernel)
private theorem u3380 : ¬P 426610512658465 81501335127104 :=
  win 11132590882816 (j 20 z (j 42 z (j 48 z o))) (by decide +kernel)
private theorem u3381 : ¬P 435406605680673 72980120011840 :=
  win 35651584 (j 20 z o) (by decide +kernel)
private theorem u3382 : ¬P 281474976710689 149533581378624 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem u3383 : ¬P 422212465099809 83562884827200 :=
  win 74766791802880 (j 47 z (j 15 (j 6 z (j 43 z (j 11 (r u3382) z))) o)) (by decide +kernel)
private theorem u3384 : ¬P 431008558122017 75041669711936 :=
  win 75041669709888 (j 5 z (j 15 z (j 43 z (j 47 z o)))) (by decide +kernel)
private theorem u3385 : ¬P 426610511610913 81501300525120 :=
  win 11132556345408 (j 5 z (j 15 z (j 42 z (j 48 z o)))) (by decide +kernel)
private theorem u3386 : ¬P 435406604633121 72980085409856 :=
  win 1114176 (j 5 z (j 15 z o)) (by decide +kernel)
private theorem u3387 : ¬P 422212465099873 83562884827264 :=
  win 74766790688768 (j 47 z o) (by decide +kernel)
private theorem u3388 : ¬P 431008558122081 75041669712000 :=
  win 75041668595712 (j 43 z (j 47 z o)) (by decide +kernel)
private theorem u3389 : ¬P 426610511610977 81501300525184 :=
  win 11132555231232 (j 42 z (j 48 z o)) (by decide +kernel)
private theorem u3390 : ¬P 435406604633185 72980085409920 :=
  win 70643622084608 (j 43 z (j 47 z o)) (by decide +kernel)
private theorem u3391 : ¬P 422212466148385 83562919430208 :=
  win 74766826342400 (j 10 z (j 20 z (j 47 z o))) (by decide +kernel)
private theorem u3392 : ¬P 431008559170593 75041704314944 :=
  win 75041704249344 (j 10 z (j 20 z (j 43 z (j 47 z o)))) (by decide +kernel)
private theorem u3393 : ¬P 426610512659489 81501335128128 :=
  win 11132590884864 (j 10 z (j 20 z (j 42 z (j 48 z o)))) (by decide +kernel)
private theorem u3394 : ¬P 435406605681697 72980120012864 :=
  win 35653632 (j 10 z (j 20 z o)) (by decide +kernel)
private theorem u3395 : ¬P 422212465165345 83562886989888 :=
  win 74766792919040 (j 10 z (j 16 z (j 47 z o))) (by decide +kernel)
private theorem u3396 : ¬P 431008558187553 75041671874624 :=
  win 75041670825984 (j 10 z (j 16 z (j 43 z (j 47 z o)))) (by decide +kernel)
private theorem u3397 : ¬P 426610511676449 81501302687808 :=
  win 11132557461504 (j 10 z (j 16 z (j 42 z (j 48 z o)))) (by decide +kernel)
private theorem u3398 : ¬P 435406604698657 72980087572544 :=
  win 2230272 (j 10 z (j 16 z o)) (by decide +kernel)
private theorem u3399 : ¬P 422212466213921 83562919495744 :=
  win 74766826473472 (j 10 z (j 16 z (j 20 z (j 47 z o)))) (by decide +kernel)
private theorem u3400 : ¬P 431008559236129 75041704380480 :=
  win 75041704380416 (j 10 z (j 16 z (j 20 z (j 43 z (j 47 z o))))) (by decide +kernel)
private theorem u3401 : ¬P 426610512725025 81501335193664 :=
  win 11132591015936 (j 10 z (j 16 z (j 20 z (j 42 z (j 48 z o))))) (by decide +kernel)
private theorem u3402 : ¬P 435406605747233 72980120078400 :=
  win 35784704 (j 10 z (j 16 z (j 20 z o))) (by decide +kernel)
private theorem u3403 : ¬P 422212466148449 83562919430272 :=
  win 74766790688768 (j 47 z o) (by decide +kernel)
private theorem u3404 : ¬P 431008559170657 75041704315008 :=
  win 75041668595712 (j 43 z (j 47 z o)) (by decide +kernel)
private theorem u3405 : ¬P 426610512659553 81501335128192 :=
  win 11132555231232 (j 42 z (j 48 z o)) (by decide +kernel)
private theorem u3406 : ¬P 435406605681761 72980120012928 :=
  win 65536 (j 15 z o) (by decide +kernel)
private theorem u3407 : ¬P 422212465165409 83562886989952 :=
  win 74766790688768 (j 47 z o) (by decide +kernel)
private theorem u3408 : ¬P 431008558187617 75041671874688 :=
  win 75041668595712 (j 43 z (j 47 z o)) (by decide +kernel)
private theorem u3409 : ¬P 426610511676513 81501302687872 :=
  win 11132555231232 (j 42 z (j 48 z o)) (by decide +kernel)
private theorem u3410 : ¬P 435406604698721 72980087572608 :=
  win 1048576 (j 15 z o) (by decide +kernel)
private theorem u3411 : ¬P 422212466213985 83562919495808 :=
  win 74766790688768 (j 47 z o) (by decide +kernel)
private theorem u3412 : ¬P 431008559236193 75041704380544 :=
  win 75041668595712 (j 43 z (j 47 z o)) (by decide +kernel)
private theorem u3413 : ¬P 426610512725089 81501335193728 :=
  win 11132555231232 (j 42 z (j 48 z o)) (by decide +kernel)
private theorem u3414 : ¬P 435406605747297 72980120078464 :=
  win 70643622084608 (j 43 z (j 47 z o)) (by decide +kernel)
private theorem u3415 : ¬P 540959722013793 3710887528576 :=
  win 1099511627776 (j 45 (j 11 (j 7 (j 17 (j 21 (j 25 (j 37 (j 41 (j 38 (r u3374) (r u3375)) z) (j 41 z (j 38 (r u3376) (r u3377)))) z) (j 25 z (j 37 (j 41 (j 38 (r u3378) (r u3379)) z) (j 41 z (j 38 (r u3380) (r u3381)))))) z) z) (j 21 (j 17 (j 25 (j 7 (j 37 (j 41 (j 38 (r u3383) (r u3384)) z) (j 41 z (j 38 (r u3385) (r u3386)))) (j 37 (j 41 (j 38 (r u3387) (r u3388)) z) (j 41 z (j 38 (r u3389) (r u3390))))) z) z) (j 7 (j 17 (j 25 z (j 37 (j 41 (j 38 (r u3391) (r u3392)) z) (j 41 z (j 38 (r u3393) (r u3394))))) (j 25 (j 37 (j 41 (j 38 (r u3395) (r u3396)) z) (j 41 z (j 38 (r u3397) (r u3398)))) (j 37 (j 41 (j 38 (r u3399) (r u3400)) z) (j 41 z (j 38 (r u3401) (r u3402)))))) (j 17 (j 25 z (j 37 (j 41 (j 38 (r u3403) (r u3404)) z) (j 41 z (j 38 (r u3405) (r u3406))))) (j 25 (j 37 (j 41 (j 38 (r u3407) (r u3408)) z) (j 41 z (j 38 (r u3409) (r u3410)))) (j 37 (j 41 (j 38 (r u3411) (r u3412)) z) (j 41 z (j 38 (r u3413) (r u3414))))))))) o) (by decide +kernel)
private theorem u3416 : ¬P 528865092993057 15427523642432 :=
  win 4398046511104 (j 47 z o) (by decide +kernel)
private theorem u3417 : ¬P 537661186015265 6906308527168 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem u3418 : ¬P 528865094041633 15427558245440 :=
  win 35651584 (j 20 z o) (by decide +kernel)
private theorem u3419 : ¬P 537661187063841 6906343130176 :=
  win 35651584 (j 20 z o) (by decide +kernel)
private theorem u3420 : ¬P 528865092994081 15427523643456 :=
  win 1114176 (j 5 z (j 15 z o)) (by decide +kernel)
private theorem u3421 : ¬P 537661186016289 6906308528192 :=
  win 1114176 (j 5 z (j 15 z o)) (by decide +kernel)
private theorem u3422 : ¬P 528865092994145 15427523643520 :=
  win 4398046511104 (j 47 z o) (by decide +kernel)
private theorem u3423 : ¬P 537661186016353 6906308528256 :=
  win 4672924418048 (j 47 z (j 43 z o)) (by decide +kernel)
private theorem u3424 : ¬P 528865094042657 15427558246464 :=
  win 35653632 (j 10 z (j 20 z o)) (by decide +kernel)
private theorem u3425 : ¬P 537661187064865 6906343131200 :=
  win 35653632 (j 10 z (j 20 z o)) (by decide +kernel)
private theorem u3426 : ¬P 528865093059617 15427525806144 :=
  win 2230272 (j 10 z (j 16 z o)) (by decide +kernel)
private theorem u3427 : ¬P 537661186081825 6906310690880 :=
  win 2230272 (j 10 z (j 16 z o)) (by decide +kernel)
private theorem u3428 : ¬P 528865094108193 15427558312000 :=
  win 35784704 (j 10 z (j 16 z (j 20 z o))) (by decide +kernel)
private theorem u3429 : ¬P 537661187130401 6906343196736 :=
  win 35784704 (j 10 z (j 16 z (j 20 z o))) (by decide +kernel)
private theorem u3430 : ¬P 528865094042721 15427558246528 :=
  win 4398046511104 (j 47 z o) (by decide +kernel)
private theorem u3431 : ¬P 537661187064929 6906343131264 :=
  win 65536 (j 15 z o) (by decide +kernel)
private theorem u3432 : ¬P 528865093059681 15427525806208 :=
  win 4398046511104 (j 47 z o) (by decide +kernel)
private theorem u3433 : ¬P 537661186081889 6906310690944 :=
  win 1048576 (j 15 z o) (by decide +kernel)
private theorem u3434 : ¬P 528865094108257 15427558312064 :=
  win 4398046511104 (j 47 z o) (by decide +kernel)
private theorem u3435 : ¬P 537661187130465 6906343196800 :=
  win 4672924418048 (j 47 z (j 43 z o)) (by decide +kernel)
private theorem u3436 : ¬P 544430055588961 349001877632 :=
  win 74088185856 (j 41 (j 35 (j 37 (j 11 (j 7 (j 17 (j 21 (j 25 (j 38 (r u3293) (r u3294)) z) (j 25 z (j 38 (r u3295) (r u3296)))) z) z) (j 21 (j 17 (j 25 (j 7 (j 38 (r u3297) (r u3298)) (j 38 (r u3299) (r u3300))) z) z) (j 7 (j 17 (j 25 z (j 38 (r u3301) (r u3302))) (j 25 (j 38 (r u3303) (r u3304)) (j 38 (r u3305) (r u3306)))) (j 17 (j 25 z (j 38 (r u3307) (r u3308))) (j 25 (j 38 (r u3309) (r u3310)) (j 38 (r u3311) (r u3312))))))) z) z) (j 35 (j 11 (j 7 (j 17 (j 21 (j 25 (j 37 (j 38 (r u3313) (r u3314)) (j 38 (r u3315) (r u3316))) z) (j 25 z (j 37 (j 38 (r u3317) (r u3318)) (j 38 (r u3319) (r u3320))))) z) z) (j 21 (j 17 (j 25 (j 7 (j 37 (j 38 (r u3321) (r u3322)) (j 38 (r u3323) (r u3324))) (j 37 (j 38 (r u3325) (r u3326)) (j 38 (r u3329) (r u3350)))) z) z) (j 7 (j 17 (j 25 z (j 37 (j 38 (r u3351) (r u3352)) (j 38 (r u3353) (r u3354)))) (j 25 (j 37 (j 38 (r u3355) (r u3356)) (j 38 (r u3357) (r u3358))) (j 37 (j 38 (r u3359) (r u3360)) (j 38 (r u3361) (r u3362))))) (j 17 (j 25 z (j 37 (j 38 (r u3363) (r u3364)) (j 38 (r u3365) (r u3366)))) (j 25 (j 37 (j 38 (r u3367) (r u3368)) (j 38 (r u3369) (r u3370))) (j 37 (j 38 (r u3371) (r u3372)) (j 38 (r u3373) (r u3415)))))))) (j 37 (j 11 (j 7 (j 17 (j 21 (j 25 (j 38 (r u3416) (r u3417)) z) (j 25 z (j 38 (r u3418) (r u3419)))) z) z) (j 21 (j 17 (j 25 (j 7 (j 38 (r u3420) (r u3421)) (j 38 (r u3422) (r u3423))) z) z) (j 7 (j 17 (j 25 z (j 38 (r u3424) (r u3425))) (j 25 (j 38 (r u3426) (r u3427)) (j 38 (r u3428) (r u3429)))) (j 17 (j 25 z (j 38 (r u3430) (r u3431))) (j 25 (j 38 (r u3432) (r u3433)) (j 38 (r u3434) (r u3435))))))) o))) (by decide +kernel)
private theorem u3437 : ¬P 544502029845601 279242213504 :=
  win 67108864 (j 25 (j 11 (j 7 (j 17 (j 21 (j 38 (j 32 (j 31 (r u2820) (r u2821)) z) (j 31 (j 32 (r u2886) (r u3266)) (j 32 (r u2887) (r u3267)))) z) z) z) (j 38 (j 32 (j 7 (j 17 (j 21 (j 31 (r u2862) (r u2863)) z) (j 21 z (j 31 (r u2864) (r u2865)))) (j 17 (j 21 (j 31 (r u2872) (r u2881)) z) (j 21 z (j 31 (r u2882) (r u2883))))) z) (j 7 (j 17 (j 21 (j 31 (j 32 (r u2898) (r u3268)) (j 32 (r u2899) (r u3269))) z) (j 21 z (j 31 (j 32 (r u2900) (r u3270)) (j 32 (r u2901) (r u3271))))) (j 17 (j 21 (j 31 (j 32 (r u2908) (r u3276)) (j 32 (r u2913) (r u3281))) z) (j 21 z (j 31 (j 32 (r u2914) (r u3282)) (j 32 (r u2915) (r u3283)))))))) (j 31 (j 21 z (j 11 (j 7 (j 17 (j 38 (j 32 (r u3040) z) (j 32 (r u3284) (r u3285))) z) z) (j 38 (j 32 (j 7 (j 17 (r u3089) (r u3091)) (j 17 (r u3093) (r u3179))) z) (j 7 (j 17 (j 32 (r u3286) (r u3287)) (j 32 (r u3288) (r u3289))) (j 17 (j 32 (r u3290) (r u3291)) (j 32 (r u3292) (r u3436))))))) o)) (by decide +kernel)
private theorem u3438 : P 544502096954465 279309322368 :=
  lose (j 11 (j 7 (j 17 (j 21 (j 27 (j 32 (j 38 (r u2717) (r u2718)) (j 38 (r u2719) (r u2720))) z) (j 32 (j 27 (j 38 (r u2721) (r u2722)) (j 38 (r u2723) (r u2724))) (j 38 (j 27 (r u2725) (r u2726)) (j 27 (r u2727) (r u2728))))) z) z) (j 21 (j 17 (j 27 (j 32 (j 7 (j 38 (r u2729) (r u2730)) (j 38 (r u2753) (r u2766))) (j 38 (j 7 (r u2767) (r u2784)) (j 7 (r u2785) (r u2792)))) z) z) (j 32 (j 7 (j 17 (j 27 (j 38 (r u2793) (r u2794)) (j 38 (r u2795) (r u2796))) (j 27 (j 38 (r u2797) (r u2798)) (j 38 (r u2799) (r u2800)))) (j 17 (j 27 (j 38 (r u2801) (r u2802)) (j 38 (r u2811) (r u2816))) (j 27 (j 38 (r u2884) (r u2916)) (j 38 (r u3001) (r u3023))))) (j 38 (j 7 (j 17 (j 27 (r u3024) (r u3025)) (j 27 (r u3026) (r u3027))) (j 17 (j 27 (r u3028) (r u3037)) (j 27 (r u3180) (r u3257)))) (j 7 (j 17 (j 27 (r u3258) (r u3259)) (j 27 (r u3260) (r u3261))) (j 17 (j 27 (r u3262) (r u3265)) (j 27 (r u3437) o))))))) (by decide +kernel)
private theorem u3439 : ¬P 12 2 :=
  win 2 (j 2 z o) (by decide +kernel)
private theorem u3440 : ¬P 8 5 :=
  win 1 o (by decide +kernel)
private theorem u3441 : ¬P 264 132 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem u3442 : ¬P 268 130 :=
  win 130 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u3443 : ¬P 460 34 :=
  win 32 (j 6 (j 1 (r u3441) (r u3442)) o) (by decide +kernel)
private theorem u3444 : ¬P 424 69 :=
  win 4 (j 3 z (j 7 z o)) (by decide +kernel)
private theorem u3445 : ¬P 392 68 :=
  win 68 (j 3 z (j 7 z o)) (by decide +kernel)
private theorem u3446 : ¬P 398 65 :=
  win 1 (j 1 (j 6 (r u3441) (r u3445)) o) (by decide +kernel)
private theorem u3447 : ¬P 269 162 :=
  win 128 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u3448 : ¬P 14592 1224 :=
  win 136 (j 12 z (j 8 z o)) (by decide +kernel)
private theorem u3449 : ¬P 13568 2216 :=
  win 136 (j 8 z (j 12 z o)) (by decide +kernel)
private theorem u3450 : ¬P 13576 2212 :=
  win 128 (j 8 z (j 12 z o)) (by decide +kernel)
private theorem u3451 : ¬P 15820 34 :=
  win 2 (j 2 (j 5 (j 6 z (r u3448)) (j 6 (r u3449) (r u11))) (j 6 (j 5 z (r u3450)) o)) (by decide +kernel)
private theorem u3452 : ¬P 8448 4232 :=
  win 4096 (j 13 z o) (by decide +kernel)
private theorem u3453 : ¬P 8456 4228 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem u3454 : ¬P 8584 4164 :=
  win 4164 (j 3 z (j 7 z (j 13 z o))) (by decide +kernel)
private theorem u3455 : ¬P 14728 1092 :=
  win 1024 (j 11 (j 2 (j 6 (r u3452) z) (j 6 (r u3453) (r u3454))) o) (by decide +kernel)
private theorem u3456 : ¬P 15784 69 :=
  win 1 (j 5 (j 6 z (j 2 (r u3448) (r u3455))) o) (by decide +kernel)
private theorem u3457 : ¬P 264 8324 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem u3458 : ¬P 268 8322 :=
  win 8322 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u3459 : ¬P 12556 2178 :=
  win 2048 (j 12 (j 7 z (j 1 (r u3457) (r u3458))) o) (by decide +kernel)
private theorem u3460 : ¬P 12684 2114 :=
  win 2048 (j 12 (j 6 (j 1 (r u3457) (r u3458)) z) o) (by decide +kernel)
private theorem u3461 : ¬P 12544 2184 :=
  win 2184 (j 8 z (j 12 z o)) (by decide +kernel)
private theorem u3462 : ¬P 14732 1090 :=
  win 2 (j 2 (j 6 (j 10 (r u3461) z) (j 10 z (r u3448))) o) (by decide +kernel)
private theorem u3463 : ¬P 270 8385 :=
  win 8320 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u3464 : ¬P 12686 2113 :=
  win 2048 (j 12 (j 0 (j 6 (r u3458) z) (j 6 z (r u3463))) o) (by decide +kernel)
private theorem u3465 : P 14734 1089 :=
  lose (j 6 (j 0 (j 10 (r u3459) z) z) (j 0 (j 10 (r u3460) (r u3462)) (j 10 (r u3464) o))) (by decide +kernel)
private theorem u3466 : ¬P 269 8354 :=
  win 8320 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u3467 : ¬P 8461 4258 :=
  win 128 (j 8 z (j 2 z o)) (by decide +kernel)
private theorem u3468 : ¬P 271 8416 :=
  win 64 (j 1 z o) (by decide +kernel)
private theorem u3469 : ¬P 12751 2080 :=
  win 2048 (j 6 (j 5 z (j 12 (r u3466) (r u3467))) (j 12 (j 5 (r u3463) (r u3468)) o)) (by decide +kernel)
private theorem u3470 : ¬P 8590 4161 :=
  win 1 (j 1 (j 12 (j 6 (r u3457) z) (j 6 (r u3453) (r u3454))) o) (by decide +kernel)
private theorem u3471 : ¬P 8623 5184 :=
  win 1024 (j 5 (j 6 z (j 12 (r u3463) (r u3470))) o) (by decide +kernel)
private theorem u3472 : ¬P 402653192 79692036 :=
  win 71303168 (j 27 z o) (by decide +kernel)
private theorem u3473 : ¬P 411041800 71565572 :=
  win 71565312 (j 23 z (j 27 z o)) (by decide +kernel)
private theorem u3474 : ¬P 469762056 48234756 :=
  win 44040192 (j 26 z (j 28 z o)) (by decide +kernel)
private theorem u3475 : ¬P 406847496 77725956 :=
  win 10616832 (j 22 z (j 28 z o)) (by decide +kernel)
private theorem u3476 : ¬P 473956360 44171524 :=
  win 44171264 (j 22 z (j 26 z (j 28 z o))) (by decide +kernel)
private theorem u3477 : ¬P 415236104 69599492 :=
  win 67371008 (j 23 z (j 27 z o)) (by decide +kernel)
private theorem u3478 : ¬P 518258696 1253636 :=
  win 1122304 (j 21 (j 2 z (j 8 z (j 17 (j 25 (j 18 (r u3472) (r u3473)) z) z))) (j 18 (j 2 z (j 8 z (j 17 (j 25 z (r u3474)) (j 25 (r u3475) (r u3476))))) (j 25 (j 2 z (j 8 z (j 17 z (r u3477)))) o))) (by decide +kernel)
private theorem u3479 : ¬P 444596232 72614148 :=
  win 4456448 (j 23 z (j 27 z o)) (by decide +kernel)
private theorem u3480 : ¬P 444858376 72491268 :=
  win 4194304 (j 23 z (j 27 z o)) (by decide +kernel)
private theorem u3481 : ¬P 519307272 237828 :=
  win 65536 (j 21 (j 2 z (j 8 z (j 15 (j 13 (j 17 (r u3479) z) (j 17 z (r u3480))) z))) o) (by decide +kernel)
private theorem u3482 : ¬P 369098760 145752324 :=
  win 2097152 (j 26 z o) (by decide +kernel)
private theorem u3483 : ¬P 370147336 144736516 :=
  win 2129920 (j 20 z (j 26 z o)) (by decide +kernel)
private theorem u3484 : ¬P 503316488 15728900 :=
  win 4194304 (j 27 z o) (by decide +kernel)
private theorem u3485 : ¬P 511705096 7602436 :=
  win 2097152 (j 26 z o) (by decide +kernel)
private theorem u3486 : ¬P 504365064 14713092 :=
  win 4194304 (j 27 z o) (by decide +kernel)
private theorem u3487 : ¬P 512753672 6586628 :=
  win 4456448 (j 27 z (j 23 z o)) (by decide +kernel)
private theorem u3488 : ¬P 505413640 13697284 :=
  win 5308416 (j 27 z (j 21 z (j 25 z o))) (by decide +kernel)
private theorem u3489 : ¬P 100663304 137363716 :=
  win 136314880 (j 26 z o) (by decide +kernel)
private theorem u3490 : ¬P 102760456 139526404 :=
  win 5308416 (j 21 z (j 25 z o)) (by decide +kernel)
private theorem u3491 : ¬P 101711880 136347908 :=
  win 136347648 (j 20 z (j 26 z o)) (by decide +kernel)
private theorem u3492 : ¬P 103809032 138510596 :=
  win 134250496 (j 20 z (j 26 z o)) (by decide +kernel)
private theorem u3493 : ¬P 506462216 12681476 :=
  win 8388608 (j 28 (j 2 z (j 8 z (j 15 (j 16 (j 22 (r u3489) z) (j 22 z (r u3490))) (j 16 (j 22 (r u3491) z) (j 22 z (r u3492)))))) o) (by decide +kernel)
private theorem u3494 : ¬P 519372808 174340 :=
  win 141312 (j 22 (j 2 z (j 8 z (j 16 (j 18 (j 15 (r u3482) (r u3483)) z) z))) (j 16 (j 2 z (j 8 z (j 15 (j 18 (r u3484) (r u3485)) (j 18 (r u3486) (r u3487))))) (j 18 (j 2 z (j 8 z (j 15 (r u3488) (r u3493)))) o))) (by decide +kernel)
private theorem u3495 : ¬P 519516424 34948 :=
  win 128 (j 8 z (j 12 (j 2 z (j 15 (j 11 (r u3478) z) (j 11 (r u3481) (r u3494)))) o)) (by decide +kernel)
private theorem u3496 : ¬P 436207624 80740612 :=
  win 8388608 (j 28 z o) (by decide +kernel)
private theorem u3497 : ¬P 507510792 11665668 :=
  win 10616832 (j 26 z (j 22 z (j 28 z o))) (by decide +kernel)
private theorem u3498 : ¬P 508559368 10649860 :=
  win 10649600 (j 26 z (j 20 z (j 22 z (j 28 z o)))) (by decide +kernel)
private theorem u3499 : ¬P 517210120 2269444 :=
  win 8192 (j 18 (j 2 z (j 8 z (j 21 (j 15 (j 17 (r u3496) z) z) (j 15 (j 17 (r u3484) (r u3497)) (j 17 (r u3486) (r u3498)))))) o) (by decide +kernel)
private theorem u3500 : ¬P 478158856 40112388 :=
  win 4194304 (j 27 z (j 23 z o)) (by decide +kernel)
private theorem u3501 : ¬P 276824072 138674436 :=
  win 4456448 (j 23 z o) (by decide +kernel)
private theorem u3502 : ¬P 281018376 136708356 :=
  win 136445952 (j 22 z (j 28 z o)) (by decide +kernel)
private theorem u3503 : ¬P 277086216 138551556 :=
  win 134356992 (j 18 z (j 28 z o)) (by decide +kernel)
private theorem u3504 : ¬P 281280520 136454404 :=
  win 136454144 (j 18 z (j 22 z (j 28 z o))) (by decide +kernel)
private theorem u3505 : ¬P 482607112 35791108 :=
  win 33554432 (j 26 (j 2 z (j 8 z (j 17 (j 13 (j 21 (r u3501) z) z) (j 13 (j 21 z (r u3502)) (j 21 (r u3503) (r u3504)))))) o) (by decide +kernel)
private theorem u3506 : ¬P 482615304 35787012 :=
  win 33558528 (j 13 (j 2 z (j 8 z (j 17 (j 21 (j 26 (r u3501) (r u3473)) z) (j 21 z (j 26 (r u3502) (r u3477)))))) (j 26 (j 17 z (j 2 z (j 8 z (j 21 (r u3503) (r u3504))))) o)) (by decide +kernel)
private theorem u3507 : ¬P 517218312 2265348 :=
  win 32768 (j 20 (j 8 z (j 21 z (j 2 z (j 17 (j 12 z (r u3500)) (j 12 (r u3505) (r u3506)))))) o) (by decide +kernel)
private theorem u3508 : ¬P 513802248 5570820 :=
  win 5570560 (j 27 z (j 21 z (j 23 z (j 25 z o)))) (by decide +kernel)
private theorem u3509 : ¬P 519340040 206084 :=
  win 140288 (j 22 (j 2 z (j 8 z (j 16 (j 18 (j 15 (r u3482) (r u3483)) z) z))) (j 15 (j 2 z (j 8 z (j 16 (j 18 (r u3484) (r u3485)) (j 18 (r u3488) (r u3508))))) (j 18 (j 2 z (j 8 z (j 16 (r u3486) (r u3493)))) o))) (by decide +kernel)
private theorem u3510 : ¬P 519549192 3204 :=
  win 2176 (j 8 z (j 16 (j 2 z (j 10 (j 12 (r u3499) (r u3507)) z)) (j 12 (j 2 z (j 10 (r u3481) (r u3509))) o))) (by decide +kernel)
private theorem u3511 : ¬P 478158848 40112384 :=
  win 4194304 (j 27 z (j 23 z o)) (by decide +kernel)
private theorem u3512 : ¬P 444604416 72618240 :=
  win 4194304 (j 23 z (j 27 z o)) (by decide +kernel)
private theorem u3513 : ¬P 511713280 7606528 :=
  win 2097152 (j 26 z o) (by decide +kernel)
private theorem u3514 : ¬P 444858368 72491008 :=
  win 4194304 (j 23 z (j 27 z o)) (by decide +kernel)
private theorem u3515 : ¬P 444866560 72487168 :=
  win 4352 (j 13 (j 22 z (j 26 z (j 20 z (j 17 (r u258) z)))) o) (by decide +kernel)
private theorem u3516 : ¬P 518397952 1118464 :=
  win 65536 (j 17 (j 8 z (j 12 z (j 20 (j 21 z (r u3511)) (j 21 (r u3512) (r u3513))))) (j 21 (j 20 z (j 8 (j 12 (r u3514) z) (j 12 z (r u3515)))) o)) (by decide +kernel)
private theorem u3517 : ¬P 482607104 35790848 :=
  win 8192 (j 18 (j 21 (j 17 (j 25 (r u267) z) z) (j 17 (j 25 z (r u244)) (j 25 (r u269) (r u245)))) o) (by decide +kernel)
private theorem u3518 : ¬P 478150656 40108032 :=
  win 4456448 (j 27 z (j 23 z o)) (by decide +kernel)
private theorem u3519 : ¬P 482738176 35729408 :=
  win 69632 (j 17 (j 13 (j 21 (j 25 (r u268) z) (j 25 z (r u3518))) z) o) (by decide +kernel)
private theorem u3520 : ¬P 276824064 138674176 :=
  win 134217728 (j 28 z o) (by decide +kernel)
private theorem u3521 : ¬P 281018368 136708096 :=
  win 262144 (j 23 z o) (by decide +kernel)
private theorem u3522 : ¬P 277086208 138551296 :=
  win 4194304 (j 23 z o) (by decide +kernel)
private theorem u3523 : ¬P 281280512 136454144 :=
  win 136454144 (j 18 z (j 22 z (j 28 z o))) (by decide +kernel)
private theorem u3524 : ¬P 482615296 35787008 :=
  win 33558784 (j 13 (j 17 (j 21 (j 26 (r u3520) (r u268)) z) (j 21 z (j 26 (r u3521) (r u270)))) (j 26 (j 17 z (j 21 (r u3522) (r u3523))) o)) (by decide +kernel)
private theorem u3525 : ¬P 482746368 35721472 :=
  win 33624320 (j 17 (j 13 (j 21 (j 26 (r u3520) (r u268)) z) z) (j 13 (j 21 z (j 26 (r u3521) (r u270))) (j 26 (j 21 (r u3522) (r u3523)) o))) (by decide +kernel)
private theorem u3526 : ¬P 519446528 102656 :=
  win 32768 (j 20 (j 12 (j 8 (j 16 (r u3517) z) z) (j 8 (j 16 z (r u3519)) (j 16 (r u3524) (r u3525)))) o) (by decide +kernel)
private theorem u3527 : ¬P 517996544 1507328 :=
  win 262144 (j 23 (j 17 (j 20 (j 16 (r u243) z) (j 16 (r u249) (r u251))) z) o) (by decide +kernel)
private theorem u3528 : ¬P 518127616 1380352 :=
  win 1118208 (j 21 (j 17 (j 25 (j 18 (r u267) (r u268)) z) z) (j 17 (j 25 z (j 18 (r u244) (r u3518))) (j 25 (j 18 (r u269) (r u270)) o))) (by decide +kernel)
private theorem u3529 : ¬P 519512064 39168 :=
  win 256 (j 13 (j 15 (j 11 (j 12 (r u3527) (r u3528)) z) (j 11 (j 12 (r u256) (r u263)) (j 12 (r u294) (r u296)))) o) (by decide +kernel)
private theorem u3530 : ¬P 482476032 35983360 :=
  win 69632 (j 17 (j 18 (j 21 (j 25 (r u267) z) (j 25 z (r u244))) (j 21 (j 25 (r u268) z) (j 25 z (r u3518)))) o) (by decide +kernel)
private theorem u3531 : ¬P 518402048 1116544 :=
  win 256 (j 13 (j 16 z (j 7 (j 11 (j 20 (r u3530) (r u3528)) z) z)) o) (by decide +kernel)
private theorem u3532 : ¬P 519516160 35200 :=
  win 256 (j 13 (j 7 (j 15 (j 11 (r u3528) z) (j 11 (r u263) (r u296))) z) o) (by decide +kernel)
private theorem u3533 : ¬P 519516552 34884 :=
  win 68 (j 7 (j 3 (j 15 (j 11 (r u3516) z) (j 11 (r u3526) (r u3529))) z) (j 3 (j 11 z (j 15 (r u3531) (r u3532))) o)) (by decide +kernel)
private theorem u3534 : ¬P 516161536 3284992 :=
  win 1056768 (j 18 (j 21 (j 17 (j 25 (r u267) z) z) (j 17 (j 25 z (r u244)) (j 25 (r u269) (r u245)))) (j 25 (j 17 (j 21 (r u268) z) (j 21 z (r u270))) o)) (by decide +kernel)
private theorem u3535 : ¬P 518258688 1253376 :=
  win 1122304 (j 21 (j 17 (j 25 (j 18 (r u267) (r u268)) z) z) (j 18 (j 17 (j 25 z (r u244)) (j 25 (r u269) (r u245))) (j 25 (j 17 z (r u270)) o))) (by decide +kernel)
private theorem u3536 : ¬P 513802240 5570560 :=
  win 5570560 (j 27 z (j 21 z (j 23 z (j 25 z o)))) (by decide +kernel)
private theorem u3537 : ¬P 518389760 1126400 :=
  win 4096 (j 17 (j 13 (j 20 (j 16 (r u3518) z) (j 16 (r u260) (r u3536))) z) o) (by decide +kernel)
private theorem u3538 : ¬P 518398208 1118344 :=
  win 136 (j 8 (j 16 (j 12 (j 20 (r u3517) (r u3534)) z) (j 20 (j 12 z (r u3519)) (j 12 (r u3535) (r u3537)))) o) (by decide +kernel)
private theorem u3539 : ¬P 519446784 102536 :=
  win 32904 (j 20 (j 12 (j 8 (j 16 (r u3517) z) z) (j 8 (j 16 z (r u3519)) (j 16 (r u3524) (r u3525)))) (j 8 (j 16 (j 12 (r u3534) z) (j 12 (r u3535) (r u3537))) o)) (by decide +kernel)
private theorem u3540 : ¬P 518402304 1116296 :=
  win 2184 (j 12 (j 8 (j 20 (j 16 (r u3517) z) (j 16 (r u3534) (r u3535))) z) (j 8 (j 16 z (j 20 (r u3519) (r u3537))) o)) (by decide +kernel)
private theorem u3541 : ¬P 519551368 1092 :=
  win 1092 (j 7 (j 3 (j 15 (j 11 (r u3516) z) (j 11 (r u3526) (r u3529))) z) (j 11 (j 3 z (j 15 (r u3538) (r u3539))) (j 15 (j 3 (r u3531) (r u3540)) (j 3 (r u3532) o)))) (by decide +kernel)
private theorem u3542 : ¬P 519551374 1089 :=
  win 1 (j 1 (j 6 (j 10 (r u3495) (r u3510)) (j 10 (r u3533) (r u3541))) o) (by decide +kernel)
private theorem u3543 : ¬P 436207625 80740646 :=
  win 8388608 (j 28 z o) (by decide +kernel)
private theorem u3544 : ¬P 503316489 15728934 :=
  win 4194304 (j 27 z o) (by decide +kernel)
private theorem u3545 : ¬P 507510793 11665702 :=
  win 10616832 (j 26 z (j 22 z (j 28 z o))) (by decide +kernel)
private theorem u3546 : ¬P 504365065 14713126 :=
  win 4194304 (j 27 z o) (by decide +kernel)
private theorem u3547 : ¬P 508559369 10649894 :=
  win 10649600 (j 26 z (j 20 z (j 22 z (j 28 z o)))) (by decide +kernel)
private theorem u3548 : ¬P 517210121 2269478 :=
  win 8192 (j 18 (j 1 z (j 2 z (j 5 z (j 8 z (j 21 (j 15 (j 17 (r u3543) z) z) (j 15 (j 17 (r u3544) (r u3545)) (j 17 (r u3546) (r u3547)))))))) o) (by decide +kernel)
private theorem u3549 : ¬P 478158857 40112422 :=
  win 4194304 (j 27 z (j 23 z o)) (by decide +kernel)
private theorem u3550 : ¬P 276824073 138674470 :=
  win 4456448 (j 23 z o) (by decide +kernel)
private theorem u3551 : ¬P 281018377 136708390 :=
  win 136445952 (j 22 z (j 28 z o)) (by decide +kernel)
private theorem u3552 : ¬P 277086217 138551590 :=
  win 134356992 (j 18 z (j 28 z o)) (by decide +kernel)
private theorem u3553 : ¬P 281280521 136454438 :=
  win 136454144 (j 18 z (j 22 z (j 28 z o))) (by decide +kernel)
private theorem u3554 : ¬P 482607113 35791142 :=
  win 33554432 (j 26 (j 1 z (j 2 z (j 5 z (j 8 z (j 17 (j 13 (j 21 (r u3550) z) z) (j 13 (j 21 z (r u3551)) (j 21 (r u3552) (r u3553)))))))) o) (by decide +kernel)
private theorem u3555 : ¬P 411041801 71565606 :=
  win 71565312 (j 23 z (j 27 z o)) (by decide +kernel)
private theorem u3556 : ¬P 415236105 69599526 :=
  win 67371008 (j 23 z (j 27 z o)) (by decide +kernel)
private theorem u3557 : ¬P 482615305 35787046 :=
  win 33558528 (j 13 (j 1 z (j 2 z (j 5 z (j 8 z (j 17 (j 21 (j 26 (r u3550) (r u3555)) z) (j 21 z (j 26 (r u3551) (r u3556)))))))) (j 26 (j 17 z (j 1 z (j 2 z (j 5 z (j 8 z (j 21 (r u3552) (r u3553))))))) o)) (by decide +kernel)
private theorem u3558 : ¬P 517218313 2265382 :=
  win 32768 (j 20 (j 8 z (j 21 z (j 1 z (j 2 z (j 5 z (j 17 (j 12 z (r u3549)) (j 12 (r u3554) (r u3557)))))))) o) (by decide +kernel)
private theorem u3559 : ¬P 444596233 72614182 :=
  win 4456448 (j 23 z (j 27 z o)) (by decide +kernel)
private theorem u3560 : ¬P 444858377 72491302 :=
  win 4194304 (j 23 z (j 27 z o)) (by decide +kernel)
private theorem u3561 : ¬P 519307273 237862 :=
  win 65536 (j 21 (j 1 z (j 2 z (j 5 z (j 8 z (j 15 (j 13 (j 17 (r u3559) z) (j 17 z (r u3560))) z))))) o) (by decide +kernel)
private theorem u3562 : ¬P 369098761 145752358 :=
  win 2097152 (j 26 z o) (by decide +kernel)
private theorem u3563 : ¬P 370147337 144736550 :=
  win 2129920 (j 20 z (j 26 z o)) (by decide +kernel)
private theorem u3564 : ¬P 511705097 7602470 :=
  win 2097152 (j 26 z o) (by decide +kernel)
private theorem u3565 : ¬P 505413641 13697318 :=
  win 5308416 (j 27 z (j 21 z (j 25 z o))) (by decide +kernel)
private theorem u3566 : ¬P 513802249 5570854 :=
  win 5570560 (j 27 z (j 21 z (j 23 z (j 25 z o)))) (by decide +kernel)
private theorem u3567 : ¬P 100663305 137363750 :=
  win 136314880 (j 26 z o) (by decide +kernel)
private theorem u3568 : ¬P 102760457 139526438 :=
  win 5308416 (j 21 z (j 25 z o)) (by decide +kernel)
private theorem u3569 : ¬P 101711881 136347942 :=
  win 136347648 (j 20 z (j 26 z o)) (by decide +kernel)
private theorem u3570 : ¬P 103809033 138510630 :=
  win 134250496 (j 20 z (j 26 z o)) (by decide +kernel)
private theorem u3571 : ¬P 506462217 12681510 :=
  win 8388608 (j 28 (j 1 z (j 2 z (j 5 z (j 8 z (j 15 (j 16 (j 22 (r u3567) z) (j 22 z (r u3568))) (j 16 (j 22 (r u3569) z) (j 22 z (r u3570)))))))) o) (by decide +kernel)
private theorem u3572 : ¬P 519340041 206118 :=
  win 140288 (j 22 (j 1 z (j 2 z (j 5 z (j 8 z (j 16 (j 18 (j 15 (r u3562) (r u3563)) z) z))))) (j 15 (j 1 z (j 2 z (j 5 z (j 8 z (j 16 (j 18 (r u3544) (r u3564)) (j 18 (r u3565) (r u3566))))))) (j 18 (j 1 z (j 2 z (j 5 z (j 8 z (j 16 (r u3546) (r u3571)))))) o))) (by decide +kernel)
private theorem u3573 : ¬P 482746377 35721510 :=
  win 33624064 (j 17 (j 1 z (j 2 z (j 5 z (j 8 z (j 13 (j 21 (j 26 (r u3550) (r u3555)) z) z))))) (j 13 (j 1 z (j 2 z (j 5 z (j 8 z (j 21 z (j 26 (r u3551) (r u3556))))))) (j 26 (j 1 z (j 2 z (j 5 z (j 8 z (j 21 (r u3552) (r u3553)))))) o))) (by decide +kernel)
private theorem u3574 : ¬P 519446537 102694 :=
  win 32768 (j 20 (j 8 z (j 1 z (j 2 z (j 5 z (j 12 (j 16 (r u3554) z) (j 16 (r u3557) (r u3573))))))) o) (by decide +kernel)
private theorem u3575 : ¬P 519550221 2210 :=
  win 2176 (j 8 z (j 2 z (j 16 (j 1 z (j 5 z (j 10 (j 12 (r u3548) (r u3558)) z))) (j 12 (j 1 z (j 5 z (j 10 (r u3561) (r u3572)))) (j 10 (j 1 z (j 5 z (r u3574))) o))))) (by decide +kernel)
private theorem u3576 : ¬P 6442450952 9865003268 :=
  win 8724152320 (j 32 z o) (by decide +kernel)
private theorem u3577 : ¬P 7516192776 8824815876 :=
  win 8757706752 (j 30 z (j 32 z o)) (by decide +kernel)
private theorem u3578 : ¬P 7583301640 8759804164 :=
  win 8759803904 (j 26 z (j 30 z (j 32 z o))) (by decide +kernel)
private theorem u3579 : ¬P 16575889416 48234756 :=
  win 8388608 (j 28 (j 2 z (j 8 z (j 22 (j 25 (j 21 (r u3576) z) (j 21 (r u3577) (r u3578))) z))) o) (by decide +kernel)
private theorem u3580 : ¬P 12884901896 2550137092 :=
  win 2281701376 (j 32 z o) (by decide +kernel)
private theorem u3581 : ¬P 13153337352 2290090244 :=
  win 2290089984 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u3582 : ¬P 15032385544 1543504132 :=
  win 1409286144 (j 31 z (j 33 z o)) (by decide +kernel)
private theorem u3583 : ¬P 15300821000 1283457284 :=
  win 142606336 (j 32 z (j 28 z o)) (by decide +kernel)
private theorem u3584 : ¬P 13019119624 2487222532 :=
  win 339738624 (j 27 z (j 33 z o)) (by decide +kernel)
private theorem u3585 : ¬P 13287555080 2227175684 :=
  win 2155872256 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u3586 : ¬P 16580083720 44171524 :=
  win 35782656 (j 26 (j 2 z (j 8 z (j 22 (j 30 (j 23 (r u3580) (r u3581)) z) z))) (j 22 (j 2 z (j 8 z (j 30 z (j 23 (r u3582) (r u3583))))) (j 30 (j 2 z (j 8 z (j 23 (r u3584) (r u3585)))) o))) (by decide +kernel)
private theorem u3587 : ¬P 11811160072 4664066308 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem u3588 : ¬P 11844714504 4631560452 :=
  win 68157440 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u3589 : ¬P 16609443848 15728900 :=
  win 4194304 (j 27 (j 2 z (j 8 z (j 21 (j 23 (j 20 (r u3587) (r u3588)) z) z))) o) (by decide +kernel)
private theorem u3590 : ¬P 15166603272 1413480708 :=
  win 1413480448 (j 27 z (j 31 z (j 33 z o))) (by decide +kernel)
private theorem u3591 : ¬P 16106127368 503316740 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem u3592 : ¬P 16173236232 438305028 :=
  win 169869312 (j 32 z (j 26 z (j 30 z o))) (by decide +kernel)
private theorem u3593 : ¬P 16613638152 11665668 :=
  win 9568256 (j 25 (j 2 z (j 8 z (j 21 (j 28 (j 22 (r u3576) z) (j 22 (r u3582) (r u3590))) z))) (j 28 (j 2 z (j 8 z (j 22 (j 21 (r u3577) (r u3578)) z))) (j 22 (j 2 z (j 8 z (j 21 (r u3591) (r u3592)))) o))) (by decide +kernel)
private theorem u3594 : ¬P 16240345096 373293316 :=
  win 339738624 (j 31 z (j 27 z (j 33 z o))) (by decide +kernel)
private theorem u3595 : ¬P 16611541000 13697284 :=
  win 9502720 (j 25 (j 2 z (j 8 z (j 21 (j 28 (j 22 (r u3576) z) (j 22 (r u3582) (r u3590))) z))) (j 28 (j 2 z (j 8 z (j 22 (j 21 (r u3577) (r u3578)) z))) (j 21 (j 2 z (j 8 z (j 22 (r u3591) (r u3594)))) o))) (by decide +kernel)
private theorem u3596 : ¬P 16615735304 9634052 :=
  win 9633792 (j 25 (j 2 z (j 8 z (j 21 (j 28 (j 22 (r u3576) z) (j 22 (r u3582) (r u3590))) z))) (j 28 (j 2 z (j 8 z (j 22 (j 21 (r u3577) (r u3578)) z))) (j 21 (j 2 z (j 8 z (j 22 (r u3591) (r u3594)))) (j 22 (j 2 z (j 8 z (r u3592))) o)))) (by decide +kernel)
private theorem u3597 : ¬P 16624386056 1253636 :=
  win 8192 (j 18 (j 2 z (j 8 z (j 20 (j 16 (j 17 (r u3579) (r u3586)) z) (j 16 (j 17 (r u3589) (r u3593)) (j 17 (r u3595) (r u3596)))))) o) (by decide +kernel)
private theorem u3598 : ¬P 13958643720 2583691524 :=
  win 268435456 (j 33 z o) (by decide +kernel)
private theorem u3599 : ¬P 16139681800 470810884 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem u3600 : ¬P 16273899528 340787460 :=
  win 340787200 (j 31 z (j 25 z (j 27 z (j 33 z o)))) (by decide +kernel)
private theorem u3601 : ¬P 16550723592 72614148 :=
  win 262144 (j 23 (j 2 z (j 8 z (j 26 (j 20 (j 22 (r u3598) z) z) (j 20 (j 22 (r u3591) (r u3594)) (j 22 (r u3599) (r u3600)))))) o) (by decide +kernel)
private theorem u3602 : ¬P 15301083144 1283596548 :=
  win 134217728 (j 32 z (j 28 z o)) (by decide +kernel)
private theorem u3603 : ¬P 8858370056 4437573892 :=
  win 142606336 (j 28 z o) (by decide +kernel)
private theorem u3604 : ¬P 8992587784 4374659332 :=
  win 4366270464 (j 27 z (j 33 z o)) (by decide +kernel)
private theorem u3605 : ¬P 8866758664 4433641732 :=
  win 4299423744 (j 23 z (j 33 z o)) (by decide +kernel)
private theorem u3606 : ¬P 9000976392 4366532868 :=
  win 4366532608 (j 23 z (j 27 z (j 33 z o))) (by decide +kernel)
private theorem u3607 : ¬P 15443427336 1145307396 :=
  win 1073741824 (j 31 (j 2 z (j 8 z (j 22 (j 18 (j 26 (r u3603) z) z) (j 18 (j 26 z (r u3604)) (j 26 (r u3605) (r u3606)))))) o) (by decide +kernel)
private theorem u3608 : ¬P 15443689480 1145184516 :=
  win 1073881088 (j 18 (j 2 z (j 8 z (j 22 (j 26 (j 31 (r u3603) (r u3581)) z) (j 26 z (j 31 (r u3604) (r u3585)))))) (j 31 (j 22 z (j 2 z (j 8 z (j 26 (r u3605) (r u3606))))) o)) (by decide +kernel)
private theorem u3609 : ¬P 16550985736 72491268 :=
  win 1048576 (j 25 (j 26 z (j 2 z (j 8 z (j 22 (j 13 z (j 17 z (r u3602))) (j 13 (j 17 (r u3607) z) (j 17 z (r u3608))))))) o) (by decide +kernel)
private theorem u3610 : ¬P 16625434632 237828 :=
  win 65536 (j 21 (j 2 z (j 8 z (j 15 (j 13 (j 17 (r u3601) z) (j 17 z (r u3609))) z))) o) (by decide +kernel)
private theorem u3611 : ¬P 16584278024 40108292 :=
  win 35913728 (j 26 (j 2 z (j 8 z (j 22 (j 30 (j 23 (r u3580) (r u3581)) z) z))) (j 23 (j 2 z (j 8 z (j 22 (j 30 z (r u3582)) (j 30 (r u3584) (r u3590))))) (j 30 (j 2 z (j 8 z (j 22 z (r u3585)))) o))) (by decide +kernel)
private theorem u3612 : ¬P 16374562824 243269892 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem u3613 : ¬P 16441671688 178258180 :=
  win 178257920 (j 32 z (j 26 z (j 28 z (j 30 z o)))) (by decide +kernel)
private theorem u3614 : ¬P 16588472328 36045060 :=
  win 131072 (j 22 (j 2 z (j 8 z (j 18 (j 25 (j 21 (r u3583) z) (j 21 (r u3612) (r u3613))) z))) o) (by decide +kernel)
private theorem u3615 : ¬P 14227079176 2323644676 :=
  win 142606336 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u3616 : ¬P 14235467784 2319712516 :=
  win 134217728 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u3617 : ¬P 16617832456 7602436 :=
  win 2097152 (j 26 (j 2 z (j 8 z (j 20 (j 18 (j 22 (r u3615) z) (j 22 z (r u3616))) z))) o) (by decide +kernel)
private theorem u3618 : ¬P 16408117256 210764036 :=
  win 142606336 (j 32 z (j 28 z o)) (by decide +kernel)
private theorem u3619 : ¬P 16622026760 3539204 :=
  win 2228224 (j 26 (j 2 z (j 8 z (j 20 (j 18 (j 22 (r u3615) z) (j 22 z (r u3616))) z))) (j 22 (j 2 z (j 8 z (j 18 (j 20 (r u3612) (r u3618)) z))) o)) (by decide +kernel)
private theorem u3620 : ¬P 16625500168 174340 :=
  win 43008 (j 20 (j 2 z (j 8 z (j 16 (j 17 (j 18 (r u3579) (r u3611)) (j 18 (r u3586) (r u3614))) z))) (j 16 (j 2 z (j 8 z (j 17 (j 18 (r u3589) (r u3617)) (j 18 (r u3593) (r u3619))))) (j 18 (j 2 z (j 8 z (j 17 (r u3595) (r u3596)))) o))) (by decide +kernel)
private theorem u3621 : ¬P 16625643784 34948 :=
  win 128 (j 8 z (j 12 (j 2 z (j 15 (j 11 (r u3597) z) (j 11 (r u3610) (r u3620)))) o)) (by decide +kernel)
private theorem u3622 : ¬P 16550723584 72613888 :=
  win 262144 (j 23 (j 26 (j 20 (j 22 (r u680) z) z) (j 20 (j 22 (r u682) (r u688)) (j 22 (r u684) (r u818)))) o) (by decide +kernel)
private theorem u3623 : ¬P 15301083136 1283596288 :=
  win 134217728 (j 32 z (j 28 z o)) (by decide +kernel)
private theorem u3624 : ¬P 12884901888 2550136832 :=
  win 2281701376 (j 32 z o) (by decide +kernel)
private theorem u3625 : ¬P 13019119616 2487222272 :=
  win 2147483648 (j 32 z o) (by decide +kernel)
private theorem u3626 : ¬P 15443427328 1145307136 :=
  win 262144 (j 23 (j 26 (j 22 (j 30 (r u3624) z) z) (j 22 (j 30 z (r u675)) (j 30 (r u3625) (r u676)))) o) (by decide +kernel)
private theorem u3627 : ¬P 8858370048 4437573632 :=
  win 4294967296 (j 33 z o) (by decide +kernel)
private theorem u3628 : ¬P 13153337344 2290089984 :=
  win 2290089984 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u3629 : ¬P 8992587776 4374659072 :=
  win 8388608 (j 28 z o) (by decide +kernel)
private theorem u3630 : ¬P 13287555072 2227175424 :=
  win 2155872256 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u3631 : ¬P 8866758656 4433641472 :=
  win 134217728 (j 28 z o) (by decide +kernel)
private theorem u3632 : ¬P 9000976384 4366532608 :=
  win 4366532608 (j 23 z (j 27 z (j 33 z o))) (by decide +kernel)
private theorem u3633 : ¬P 15443689472 1145184256 :=
  win 1073881088 (j 18 (j 22 (j 26 (j 31 (r u3627) (r u3628)) z) (j 26 z (j 31 (r u3629) (r u3630)))) (j 31 (j 22 z (j 26 (r u3631) (r u3632))) o)) (by decide +kernel)
private theorem u3634 : ¬P 16550985728 72491008 :=
  win 1048576 (j 25 (j 26 z (j 22 (j 13 z (j 17 z (r u3623))) (j 13 (j 17 (r u3626) z) (j 17 z (r u3633))))) o) (by decide +kernel)
private theorem u3635 : ¬P 14235467776 2319712256 :=
  win 134217728 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u3636 : ¬P 16617832448 7602176 :=
  win 2097152 (j 26 (j 20 (j 18 (j 22 (r u681) z) (j 22 z (r u3635))) z) o) (by decide +kernel)
private theorem u3637 : ¬P 16441671680 178257920 :=
  win 178257920 (j 32 z (j 26 z (j 28 z (j 30 z o)))) (by decide +kernel)
private theorem u3638 : ¬P 16206790656 405798912 :=
  win 268435456 (j 33 (j 20 (j 21 (j 27 (r u655) z) (j 27 z (r u657))) (j 21 (j 27 (r u660) z) (j 27 z (r u665)))) o) (by decide +kernel)
private theorem u3639 : ¬P 16618881024 6586368 :=
  win 4489216 (j 27 (j 21 (j 23 (j 20 (r u678) (r u652)) z) z) (j 20 (j 21 (j 23 (r u682) (r u683)) (j 23 (r u689) (r u3637))) (j 23 (j 21 (r u684) (r u3638)) o))) (by decide +kernel)
private theorem u3640 : ¬P 16622026752 3538944 :=
  win 2228224 (j 26 (j 20 (j 18 (j 22 (r u681) z) (j 22 z (r u3635))) z) (j 22 (j 18 (j 20 (r u683) (r u685)) z) o)) (by decide +kernel)
private theorem u3641 : ¬P 16623075328 2523136 :=
  win 262144 (j 23 (j 17 (j 21 (j 15 (r u818) z) (j 15 (r u677) (r u817))) z) o) (by decide +kernel)
private theorem u3642 : ¬P 16625573888 102656 :=
  win 69888 (j 21 (j 15 (j 13 (j 17 (r u3622) z) (j 17 z (r u3634))) z) (j 17 (j 13 (j 15 (r u3636) (r u3639)) z) (j 13 (j 15 (r u3640) (r u3641)) o))) (by decide +kernel)
private theorem u3643 : ¬P 15300820992 1283457024 :=
  win 142606336 (j 32 z (j 28 z o)) (by decide +kernel)
private theorem u3644 : ¬P 15447621632 1143341056 :=
  win 2228224 (j 22 (j 18 (j 26 (j 30 (r u3628) z) (j 30 z (r u3643))) z) o) (by decide +kernel)
private theorem u3645 : ¬P 15447883776 1143087104 :=
  win 1075978240 (j 22 (j 18 (j 26 (j 31 (r u3627) (r u3628)) z) z) (j 18 (j 26 z (j 31 (r u3629) (r u3630))) (j 31 (j 26 (r u3631) (r u3632)) o))) (by decide +kernel)
private theorem u3646 : ¬P 16622288896 3284992 :=
  win 1048576 (j 25 (j 17 (j 13 (j 21 (r u3626) z) z) (j 13 (j 21 z (r u3644)) (j 21 (r u3633) (r u3645)))) o) (by decide +kernel)
private theorem u3647 : ¬P 16625606656 70912 :=
  win 70912 (j 21 (j 15 (j 13 (j 17 (r u3622) z) (j 17 z (r u3634))) z) (j 17 (j 13 (j 15 (r u3636) (r u3639)) z) (j 13 (j 15 (r u3640) (r u3641)) (j 15 (r u3646) o)))) (by decide +kernel)
private theorem u3648 : ¬P 14227341312 2323783680 :=
  win 134217728 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u3649 : ¬P 16374824960 243408896 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem u3650 : ¬P 14235729920 2319589376 :=
  win 139264 (j 18 (j 27 z (j 31 z (j 25 z (j 22 (r u681) z)))) o) (by decide +kernel)
private theorem u3651 : ¬P 16588734464 35790848 :=
  win 2097152 (j 22 (j 13 z (j 17 z (j 25 (j 26 z (r u3623)) (j 26 (r u3648) (r u3649))))) (j 26 (j 25 z (j 13 (j 17 (r u3635) z) (j 17 z (r u3650)))) o)) (by decide +kernel)
private theorem u3652 : ¬P 16517169152 105119744 :=
  win 33816576 (j 23 (j 26 (j 22 (j 30 (r u3624) z) z) (j 22 (j 30 z (r u675)) (j 30 (r u3625) (r u676)))) (j 30 (j 22 (j 26 (r u3628) z) (j 26 z (r u3630))) o)) (by decide +kernel)
private theorem u3653 : ¬P 16584278016 40108032 :=
  win 35913728 (j 26 (j 22 (j 30 (j 23 (r u3624) (r u3628)) z) z) (j 23 (j 22 (j 30 z (r u675)) (j 30 (r u3625) (r u676))) (j 30 (j 22 z (r u3630)) o))) (by decide +kernel)
private theorem u3654 : ¬P 16588472320 36044800 :=
  win 131072 (j 22 (j 18 (j 25 (j 21 (r u3643) z) (j 21 (r u683) (r u3637))) z) o) (by decide +kernel)
private theorem u3655 : ¬P 16588742656 35787008 :=
  win 4352 (j 13 (j 21 (j 17 (j 25 (r u3626) (r u3652)) z) (j 25 (j 17 z (r u3644)) (j 17 (r u3653) (r u3654)))) o) (by decide +kernel)
private theorem u3656 : ¬P 16622297088 3281152 :=
  win 1052928 (j 25 (j 17 (j 13 (j 21 (r u3626) z) z) (j 13 (j 21 z (r u3644)) (j 21 (r u3633) (r u3645)))) (j 13 (j 21 (j 17 (r u3652) z) (j 17 (r u3653) (r u3654))) o)) (by decide +kernel)
private theorem u3657 : ¬P 15439233024 1151467520 :=
  win 2228224 (j 22 (j 23 (j 26 (j 30 (r u3624) z) (j 30 z (r u675))) (j 26 (j 30 (r u3628) z) (j 30 z (r u3643)))) o) (by decide +kernel)
private theorem u3658 : ¬P 16580083712 44171264 :=
  win 35782656 (j 26 (j 22 (j 30 (j 23 (r u3624) (r u3628)) z) z) (j 22 (j 30 z (j 23 (r u675) (r u3643))) (j 30 (j 23 (r u3625) (r u3630)) o))) (by decide +kernel)
private theorem u3659 : ¬P 16588865536 35729408 :=
  win 8192 (j 18 (j 21 z (j 12 (j 16 (j 25 (r u3657) (r u3658)) z) z)) o) (by decide +kernel)
private theorem u3660 : ¬P 16588873728 35721472 :=
  win 69888 (j 17 (j 13 (j 25 (j 21 (r u3626) z) (j 21 (r u3652) (r u3653))) z) (j 13 (j 21 z (j 25 (r u3644) (r u3654))) o)) (by decide +kernel)
private theorem u3661 : ¬P 16625639424 39168 :=
  win 34816 (j 16 (j 8 (j 12 (j 20 (r u3651) (r u3646)) z) (j 12 z (j 20 (r u3655) (r u3656)))) (j 20 (j 12 z (j 8 (r u3659) (r u3660))) o)) (by decide +kernel)
private theorem u3662 : ¬P 16625172480 491520 :=
  win 262144 (j 23 (j 17 (j 15 (j 16 (r u677) (r u672)) (j 16 (r u817) (r u819))) z) o) (by decide +kernel)
private theorem u3663 : ¬P 276955136 8728678400 :=
  win 8724152320 (j 28 z o) (by decide +kernel)
private theorem u3664 : ¬P 13161857024 2286227456 :=
  win 2147483648 (j 32 (j 18 z (j 22 z (j 12 z (j 16 z (j 27 z (r u3663)))))) o) (by decide +kernel)
private theorem u3665 : ¬P 13296074752 2219118592 :=
  win 2147483648 (j 32 (j 18 z (j 22 z (j 12 z (j 16 z (j 26 (r u3663) z))))) o) (by decide +kernel)
private theorem u3666 : ¬P 16588603392 35983360 :=
  win 35651584 (j 22 z (j 26 (j 18 z (j 12 z (j 16 z (j 30 (r u3664) z)))) (j 30 (j 18 z (j 12 z (j 16 z (r u3665)))) o))) (by decide +kernel)
private theorem u3667 : ¬P 16625303552 364544 :=
  win 32768 (j 20 (j 18 (j 12 (j 16 (r u3658) z) z) (j 12 (j 16 (r u3654) z) (j 16 z (r u3666)))) o) (by decide +kernel)
private theorem u3668 : ¬P 34668544 1143113728 :=
  win 1140850688 (j 25 z o) (by decide +kernel)
private theorem u3669 : ¬P 3255894016 4364339200 :=
  win 4294967296 (j 31 (j 15 z (j 21 z (j 11 z (j 17 z (j 26 z (r u3668)))))) o) (by decide +kernel)
private theorem u3670 : ¬P 3323002880 4431448064 :=
  win 4294967296 (j 31 (j 15 z (j 21 z (j 11 z (j 17 z (j 27 (r u3668) z))))) o) (by decide +kernel)
private theorem u3671 : ¬P 16344219648 272795648 :=
  win 272629760 (j 21 z (j 27 (j 15 z (j 11 z (j 17 z (j 33 (r u3669) z)))) (j 33 (j 15 z (j 11 z (j 17 z (r u3670)))) o))) (by decide +kernel)
private theorem u3672 : ¬P 16625238016 428032 :=
  win 262144 (j 23 (j 15 (j 11 (j 17 (r u672) z) z) (j 11 (j 17 (r u819) z) (j 17 z (r u3671)))) o) (by decide +kernel)
private theorem u3673 : ¬P 16619929600 5570560 :=
  win 4521984 (j 27 (j 21 (j 23 (j 20 (r u678) (r u652)) z) z) (j 21 (j 20 (j 23 (r u682) (r u683)) (j 23 (r u684) (r u685))) (j 23 (j 20 (r u689) (r u3638)) o))) (by decide +kernel)
private theorem u3674 : ¬P 16612589568 12681216 :=
  win 4259840 (j 27 (j 23 (j 15 (j 21 (r u652) z) (j 21 z (r u651))) z) (j 21 (j 15 (j 23 (r u684) (r u685)) z) o)) (by decide +kernel)
private theorem u3675 : ¬P 16575889408 48234496 :=
  win 8388608 (j 28 (j 22 (j 25 (j 21 (r u674) z) (j 21 (r u656) (r u658))) z) o) (by decide +kernel)
private theorem u3676 : ¬P 16620978176 4554752 :=
  win 32768 (j 20 (j 16 (j 22 (j 18 (r u3637) z) (j 18 (r u3675) (r u3653))) z) o) (by decide +kernel)
private theorem u3677 : ¬P 16625369088 301056 :=
  win 4096 (j 17 (j 11 (j 15 (j 18 (r u687) (r u3673)) (j 18 (r u3674) (r u3676))) z) o) (by decide +kernel)
private theorem u3678 : ¬P 16476274688 144736256 :=
  win 32768 (j 20 (j 27 (j 21 (j 23 (r u678) z) z) (j 21 (j 23 (r u682) (r u683)) (j 23 (r u689) (r u3637)))) o) (by decide +kernel)
private theorem u3679 : ¬P 16476307456 144770048 :=
  win 8388608 (j 28 (j 27 z (j 21 (j 10 z (j 16 z (r u649))) (j 10 (j 16 (r u659) z) (j 16 z (r u668))))) o) (by decide +kernel)
private theorem u3680 : ¬P 16625205248 459776 :=
  win 131072 (j 22 (j 18 (j 10 (j 16 (r u3678) z) (j 16 z (r u3679))) z) o) (by decide +kernel)
private theorem u3681 : ¬P 16610492416 14712832 :=
  win 4194304 (j 27 (j 23 (j 15 (j 21 (r u652) z) (j 21 z (r u651))) z) o) (by decide +kernel)
private theorem u3682 : ¬P 16625336320 332800 :=
  win 267264 (j 23 (j 17 (j 15 (j 16 (r u677) (r u672)) (j 16 (r u817) (r u819))) z) (j 15 (j 16 (j 17 (r u679) (r u686)) (j 17 (r u687) (r u690))) (j 17 (j 16 (r u3681) (r u3674)) o))) (by decide +kernel)
private theorem u3683 : ¬P 16508780544 113246208 :=
  win 33554432 (j 30 (j 22 (j 26 (j 23 (r u3624) (r u3628)) z) (j 26 z (j 23 (r u3625) (r u3630)))) o) (by decide +kernel)
private theorem u3684 : ¬P 16614686720 10649600 :=
  win 2260992 (j 26 (j 20 (j 22 (j 23 (r u680) (r u681)) z) z) (j 20 (j 22 (j 23 (r u682) (r u683)) (j 23 (r u688) (r u3683))) (j 22 (j 23 (r u684) (r u685)) o))) (by decide +kernel)
private theorem u3685 : ¬P 16625270784 396288 :=
  win 2048 (j 16 (j 10 (j 17 (j 18 (r u3681) (r u3639)) (j 18 (r u3684) (r u3641))) z) o) (by decide +kernel)
private theorem u3686 : ¬P 16625401856 269312 :=
  win 2048 (j 16 (j 10 (j 12 (j 18 (r u3684) (r u3641)) z) z) o) (by decide +kernel)
private theorem u3687 : ¬P 16625672192 7424 :=
  win 256 (j 13 (j 10 (j 11 (j 12 (r u3662) (r u3667)) (j 12 (r u3672) (r u3677))) (j 11 (j 12 (r u3680) (r u3682)) (j 12 (r u3685) (r u3686)))) o) (by decide +kernel)
private theorem u3688 : ¬P 16624254976 1380352 :=
  win 4096 (j 17 (j 20 (j 16 (j 18 (r u3675) (r u3653)) z) (j 16 (j 18 (r u679) (r u3636)) (j 18 (r u687) (r u3673)))) o) (by decide +kernel)
private theorem u3689 : ¬P 16625643520 35200 :=
  win 256 (j 13 (j 7 (j 15 (j 11 (r u3688) z) (j 11 (r u3667) (r u3677))) z) o) (by decide +kernel)
private theorem u3690 : ¬P 16625676288 3456 :=
  win 256 (j 13 (j 7 (j 10 (j 11 (r u3667) (r u3677)) (j 11 (r u3682) (r u3686))) z) o) (by decide +kernel)
private theorem u3691 : ¬P 16625676552 3204 :=
  win 4 (j 3 (j 11 (j 7 (j 10 (r u3642) (r u3647)) z) (j 7 (j 10 (r u3661) (r u3687)) (j 10 (r u3689) (r u3690)))) o) (by decide +kernel)
private theorem u3692 : ¬P 16625643788 34946 :=
  win 130 (j 8 z (j 2 z (j 12 (j 15 (j 11 (r u3597) z) (j 11 (r u3610) (r u3620))) o))) (by decide +kernel)
private theorem u3693 : ¬P 16476274696 144736516 :=
  win 32768 (j 20 (j 2 z (j 8 z (j 27 (j 21 (j 23 (r u3587) z) z) (j 21 (j 23 (r u3591) (r u3612)) (j 23 (r u3592) (r u3613)))))) o) (by decide +kernel)
private theorem u3694 : ¬P 7549779976 8792376580 :=
  win 67108864 (j 31 z (j 25 z o)) (by decide +kernel)
private theorem u3695 : ¬P 1107296264 2215641348 :=
  win 68157440 (j 25 z o) (by decide +kernel)
private theorem u3696 : ¬P 1174405128 2284847364 :=
  win 2283798528 (j 26 z (j 30 z o)) (by decide +kernel)
private theorem u3697 : ¬P 1108344840 2216722692 :=
  win 2149613568 (j 20 z (j 30 z o)) (by decide +kernel)
private theorem u3698 : ¬P 1175453704 2283831556 :=
  win 2283831296 (j 20 z (j 26 z (j 30 z o))) (by decide +kernel)
private theorem u3699 : ¬P 7617904648 8726282500 :=
  win 8589934592 (j 32 (j 2 z (j 8 z (j 21 (j 15 (j 27 (r u3695) z) z) (j 15 (j 27 z (r u3696)) (j 27 (r u3697) (r u3698)))))) o) (by decide +kernel)
private theorem u3700 : ¬P 3254779912 4363124996 :=
  win 4363124736 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u3701 : ¬P 3321888776 4432331012 :=
  win 4296015872 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u3702 : ¬P 7617937416 8726316292 :=
  win 8590001152 (j 15 (j 2 z (j 8 z (j 21 (j 27 (j 32 (r u3695) (r u3700)) z) (j 27 z (j 32 (r u3696) (r u3701)))))) (j 32 (j 21 z (j 2 z (j 8 z (j 27 (r u3697) (r u3698))))) o)) (by decide +kernel)
private theorem u3703 : ¬P 16476307464 144770308 :=
  win 8388608 (j 28 (j 27 z (j 2 z (j 8 z (j 21 (j 10 z (j 16 z (r u3694))) (j 10 (j 16 (r u3699) z) (j 16 z (r u3702))))))) o) (by decide +kernel)
private theorem u3704 : ¬P 11845763080 4632641796 :=
  win 67108864 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u3705 : ¬P 16610492424 14713092 :=
  win 4194304 (j 27 (j 2 z (j 8 z (j 23 (j 15 (j 21 (r u3588) z) (j 21 z (r u3704))) z))) o) (by decide +kernel)
private theorem u3706 : ¬P 16612589576 12681476 :=
  win 4259840 (j 27 (j 2 z (j 8 z (j 23 (j 15 (j 21 (r u3588) z) (j 21 z (r u3704))) z))) (j 21 (j 2 z (j 8 z (j 15 (j 23 (r u3599) (r u3618)) z))) o)) (by decide +kernel)
private theorem u3707 : ¬P 7549747208 8792310020 :=
  win 68157440 (j 31 z (j 25 z o)) (by decide +kernel)
private theorem u3708 : ¬P 7620001800 8728445188 :=
  win 4259840 (j 21 (j 2 z (j 8 z (j 15 (j 27 (j 33 (r u3700) z) (j 33 z (r u3707))) z))) o) (by decide +kernel)
private theorem u3709 : ¬P 7620034568 8728413444 :=
  win 8594195456 (j 21 (j 2 z (j 8 z (j 15 (j 27 (j 32 (r u3695) (r u3700)) z) z))) (j 15 (j 2 z (j 8 z (j 27 z (j 32 (r u3696) (r u3701))))) (j 32 (j 2 z (j 8 z (j 27 (r u3697) (r u3698)))) o))) (by decide +kernel)
private theorem u3710 : ¬P 16612622344 12649732 :=
  win 8388608 (j 28 (j 2 z (j 8 z (j 16 (j 10 (j 22 (r u3699) z) z) (j 10 (j 22 z (r u3708)) (j 22 (r u3702) (r u3709)))))) o) (by decide +kernel)
private theorem u3711 : ¬P 16625467400 206084 :=
  win 139264 (j 22 (j 2 z (j 8 z (j 18 (j 10 (j 16 (r u3693) z) (j 16 z (r u3703))) z))) (j 18 (j 2 z (j 8 z (j 16 (j 10 (r u3705) z) (j 10 (r u3706) (r u3710))))) o)) (by decide +kernel)
private theorem u3712 : ¬P 3221225480 4395630852 :=
  win 4362076160 (j 31 z o) (by decide +kernel)
private theorem u3713 : ¬P 3288334344 4464836868 :=
  win 169869312 (j 26 z (j 30 z o)) (by decide +kernel)
private theorem u3714 : ¬P 16206790664 405799172 :=
  win 268435456 (j 33 (j 2 z (j 8 z (j 20 (j 21 (j 27 (r u3712) z) (j 27 z (r u3713))) (j 21 (j 27 (r u3700) z) (j 27 z (r u3701)))))) o) (by decide +kernel)
private theorem u3715 : ¬P 16618881032 6586628 :=
  win 4489216 (j 27 (j 2 z (j 8 z (j 21 (j 23 (j 20 (r u3587) (r u3588)) z) z))) (j 20 (j 2 z (j 8 z (j 21 (j 23 (r u3591) (r u3612)) (j 23 (r u3592) (r u3613))))) (j 23 (j 2 z (j 8 z (j 21 (r u3599) (r u3714)))) o))) (by decide +kernel)
private theorem u3716 : ¬P 16625532936 142596 :=
  win 141312 (j 22 (j 2 z (j 8 z (j 18 (j 10 (j 16 (r u3693) z) (j 16 z (r u3703))) z))) (j 16 (j 2 z (j 8 z (j 10 (j 18 (r u3705) (r u3715)) z))) (j 18 (j 2 z (j 8 z (j 10 (r u3706) (r u3710)))) o))) (by decide +kernel)
private theorem u3717 : ¬P 16625676556 3202 :=
  win 130 (j 8 z (j 2 z (j 12 (j 10 (j 11 (r u3610) (r u3620)) (j 11 (r u3711) (r u3716))) o))) (by decide +kernel)
private theorem u3718 : ¬P 16588742912 35786888 :=
  win 4096 (j 13 z o) (by decide +kernel)
private theorem u3719 : ¬P 16622297344 3281032 :=
  win 4096 (j 13 z o) (by decide +kernel)
private theorem u3720 : ¬P 15300829184 1283723520 :=
  win 142606336 (j 32 z (j 28 z o)) (by decide +kernel)
private theorem u3721 : ¬P 16374571008 243536128 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem u3722 : ¬P 16441679872 178524416 :=
  win 178257920 (j 32 z (j 26 z (j 28 z (j 30 z o)))) (by decide +kernel)
private theorem u3723 : ¬P 16588747008 35784840 :=
  win 133256 (j 18 z (j 8 z (j 12 z (j 22 (j 25 (j 21 (r u3720) z) (j 21 (r u3721) (r u3722))) o)))) (by decide +kernel)
private theorem u3724 : ¬P 8858378240 4437840128 :=
  win 142606336 (j 28 z o) (by decide +kernel)
private theorem u3725 : ¬P 8866766848 4433645824 :=
  win 134217728 (j 28 z o) (by decide +kernel)
private theorem u3726 : ¬P 9000984576 4366536960 :=
  win 4366270464 (j 23 z (j 27 z (j 33 z o))) (by decide +kernel)
private theorem u3727 : ¬P 15443435520 1145311488 :=
  win 1073741824 (j 31 (j 18 z (j 8 z (j 12 z (j 22 (j 26 (r u3724) z) (j 26 (r u3725) (r u3726)))))) o) (by decide +kernel)
private theorem u3728 : ¬P 16622301440 3278984 :=
  win 1181832 (j 18 z (j 8 z (j 12 z (j 22 (j 25 (j 21 (r u3720) z) (j 21 (r u3721) (r u3722))) (j 25 (j 21 (r u3727) z) o))))) (by decide +kernel)
private theorem u3729 : ¬P 16588742920 35786884 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem u3730 : ¬P 16622297352 3281028 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem u3731 : ¬P 15300829192 1283723524 :=
  win 142606336 (j 32 z (j 28 z o)) (by decide +kernel)
private theorem u3732 : ¬P 16374571016 243536132 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem u3733 : ¬P 16441679880 178524420 :=
  win 178257920 (j 32 z (j 26 z (j 28 z (j 30 z o)))) (by decide +kernel)
private theorem u3734 : ¬P 16588747016 35784836 :=
  win 133248 (j 8 z (j 18 z (j 12 z (j 22 (j 2 z (j 25 (j 21 (r u3731) z) (j 21 (r u3732) (r u3733)))) o)))) (by decide +kernel)
private theorem u3735 : ¬P 8858378248 4437840132 :=
  win 142606336 (j 28 z o) (by decide +kernel)
private theorem u3736 : ¬P 8866766856 4433645828 :=
  win 134217728 (j 28 z o) (by decide +kernel)
private theorem u3737 : ¬P 9000984584 4366536964 :=
  win 4366270464 (j 23 z (j 27 z (j 33 z o))) (by decide +kernel)
private theorem u3738 : ¬P 15443435528 1145311492 :=
  win 1073741824 (j 31 (j 8 z (j 18 z (j 2 z (j 12 z (j 22 (j 26 (r u3735) z) (j 26 (r u3736) (r u3737))))))) o) (by decide +kernel)
private theorem u3739 : ¬P 16622301448 3278980 :=
  win 1181824 (j 8 z (j 18 z (j 12 z (j 22 (j 2 z (j 25 (j 21 (r u3731) z) (j 21 (r u3732) (r u3733)))) (j 25 (j 2 z (j 21 (r u3738) z)) o))))) (by decide +kernel)
private theorem u3740 : ¬P 16588743048 35786820 :=
  win 4164 (j 13 z (j 3 z (j 7 z o))) (by decide +kernel)
private theorem u3741 : ¬P 16622297480 3280964 :=
  win 4164 (j 13 z (j 3 z (j 7 z o))) (by decide +kernel)
private theorem u3742 : ¬P 15300829440 1283723400 :=
  win 266240 (j 13 z o) (by decide +kernel)
private theorem u3743 : ¬P 14227087616 2323910792 :=
  win 266240 (j 13 z o) (by decide +kernel)
private theorem u3744 : ¬P 16374571264 243536008 :=
  win 266240 (j 13 z o) (by decide +kernel)
private theorem u3745 : ¬P 15301091584 1283592328 :=
  win 131208 (j 8 z (j 18 z o)) (by decide +kernel)
private theorem u3746 : ¬P 14227349760 2323779720 :=
  win 131208 (j 8 z (j 18 z o)) (by decide +kernel)
private theorem u3747 : ¬P 16374833408 243404936 :=
  win 131208 (j 8 z (j 18 z o)) (by decide +kernel)
private theorem u3748 : ¬P 15301095680 1283590280 :=
  win 133256 (j 8 z (j 12 z (j 18 z o))) (by decide +kernel)
private theorem u3749 : ¬P 14227353856 2323777672 :=
  win 133256 (j 8 z (j 12 z (j 18 z o))) (by decide +kernel)
private theorem u3750 : ¬P 16374837504 243402888 :=
  win 133256 (j 8 z (j 12 z (j 18 z o))) (by decide +kernel)
private theorem u3751 : ¬P 15300829448 1283723396 :=
  win 266244 (j 3 z (j 13 z o)) (by decide +kernel)
private theorem u3752 : ¬P 14227087624 2323910788 :=
  win 266244 (j 3 z (j 13 z o)) (by decide +kernel)
private theorem u3753 : ¬P 16374571272 243536004 :=
  win 266244 (j 3 z (j 13 z o)) (by decide +kernel)
private theorem u3754 : ¬P 15300829576 1283723332 :=
  win 266308 (j 3 z (j 7 z (j 13 z o))) (by decide +kernel)
private theorem u3755 : ¬P 14227087752 2323910724 :=
  win 266308 (j 3 z (j 7 z (j 13 z o))) (by decide +kernel)
private theorem u3756 : ¬P 16374571400 243535940 :=
  win 266308 (j 3 z (j 7 z (j 13 z o))) (by decide +kernel)
private theorem u3757 : ¬P 15301091592 1283592324 :=
  win 4096 (j 13 z o) (by decide +kernel)
private theorem u3758 : ¬P 14227349768 2323779716 :=
  win 4096 (j 13 z o) (by decide +kernel)
private theorem u3759 : ¬P 16374833416 243404932 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem u3760 : ¬P 15301095688 1283590276 :=
  win 133248 (j 8 z (j 12 z (j 18 z o))) (by decide +kernel)
private theorem u3761 : ¬P 14227353864 2323777668 :=
  win 133248 (j 8 z (j 12 z (j 18 z o))) (by decide +kernel)
private theorem u3762 : ¬P 16374837512 243402884 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem u3763 : ¬P 15301091720 1283592260 :=
  win 4164 (j 13 z (j 3 z (j 7 z o))) (by decide +kernel)
private theorem u3764 : ¬P 14227349896 2323779652 :=
  win 4164 (j 13 z (j 3 z (j 7 z o))) (by decide +kernel)
private theorem u3765 : ¬P 16374833544 243404868 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem u3766 : ¬P 15301095816 1283590212 :=
  win 134217728 (j 32 z (j 28 z o)) (by decide +kernel)
private theorem u3767 : ¬P 14227353992 2323777604 :=
  win 134217728 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u3768 : ¬P 16374837640 243402820 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem u3769 : ¬P 14235476224 2319716488 :=
  win 136 (j 8 z o) (by decide +kernel)
private theorem u3770 : ¬P 14235738368 2319585416 :=
  win 131208 (j 18 z (j 8 z o)) (by decide +kernel)
private theorem u3771 : ¬P 14235742464 2319583368 :=
  win 133256 (j 18 z (j 8 z (j 12 z o))) (by decide +kernel)
private theorem u3772 : ¬P 14235476232 2319716484 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem u3773 : ¬P 14235476360 2319716420 :=
  win 4164 (j 3 z (j 7 z (j 13 z o))) (by decide +kernel)
private theorem u3774 : ¬P 14235738376 2319585412 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem u3775 : ¬P 14235742472 2319583364 :=
  win 133248 (j 8 z (j 18 z (j 12 z o))) (by decide +kernel)
private theorem u3776 : ¬P 14235738504 2319585348 :=
  win 4164 (j 13 z (j 3 z (j 7 z o))) (by decide +kernel)
private theorem u3777 : ¬P 14235742600 2319583300 :=
  win 134217728 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u3778 : ¬P 16588747144 35784772 :=
  win 2097152 (j 22 (j 2 (j 6 (j 17 (j 11 (j 25 (j 26 z (r u3742)) (j 26 (r u3743) (r u3744))) z) (j 11 (j 25 (j 26 z (r u3745)) (j 26 (r u3746) (r u3747))) (j 25 (j 26 z (r u3748)) (j 26 (r u3749) (r u3750))))) z) (j 17 (j 11 (j 6 (j 25 (j 26 z (r u3751)) (j 26 (r u3752) (r u3753))) (j 25 (j 26 z (r u3754)) (j 26 (r u3755) (r u3756)))) z) (j 6 (j 11 (j 25 (j 26 z (r u3757)) (j 26 (r u3758) (r u3759))) (j 25 (j 26 z (r u3760)) (j 26 (r u3761) (r u3762)))) (j 11 (j 25 (j 26 z (r u3763)) (j 26 (r u3764) (r u3765))) (j 25 (j 26 z (r u3766)) (j 26 (r u3767) (r u3768))))))) (j 26 (j 25 z (j 2 (j 6 (j 17 (j 11 (r u3769) z) (j 11 (r u3770) (r u3771))) z) (j 17 (j 11 (j 6 (r u3772) (r u3773)) z) (j 6 (j 11 (r u3774) (r u3775)) (j 11 (r u3776) (r u3777)))))) o)) (by decide +kernel)
private theorem u3779 : ¬P 15443435776 1145311368 :=
  win 136 (j 8 z o) (by decide +kernel)
private theorem u3780 : ¬P 15443435784 1145311364 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem u3781 : ¬P 15443435912 1145311300 :=
  win 4164 (j 3 z (j 7 z (j 13 z o))) (by decide +kernel)
private theorem u3782 : ¬P 15443697920 1145180296 :=
  win 131208 (j 18 z (j 8 z o)) (by decide +kernel)
private theorem u3783 : ¬P 15447892224 1143083144 :=
  win 4096 (j 13 z o) (by decide +kernel)
private theorem u3784 : ¬P 15443702016 1145178248 :=
  win 133256 (j 18 z (j 8 z (j 12 z o))) (by decide +kernel)
private theorem u3785 : ¬P 13153345536 2290356480 :=
  win 2290089984 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u3786 : ¬P 15447896320 1143081096 :=
  win 2230408 (j 18 z (j 8 z (j 12 z (j 22 (j 26 (j 30 (r u3785) z) (j 30 z (r u3720))) o)))) (by decide +kernel)
private theorem u3787 : ¬P 15443697928 1145180292 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem u3788 : ¬P 15447892232 1143083140 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem u3789 : ¬P 15443702024 1145178244 :=
  win 133248 (j 8 z (j 18 z (j 12 z o))) (by decide +kernel)
private theorem u3790 : ¬P 13153345544 2290356484 :=
  win 2290089984 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u3791 : ¬P 15447896328 1143081092 :=
  win 2230400 (j 8 z (j 18 z (j 12 z (j 22 (j 2 z (j 26 (j 30 (r u3790) z) (j 30 z (r u3731)))) o)))) (by decide +kernel)
private theorem u3792 : ¬P 15443698056 1145180228 :=
  win 4164 (j 13 z (j 3 z (j 7 z o))) (by decide +kernel)
private theorem u3793 : ¬P 15447892360 1143083076 :=
  win 4164 (j 13 z (j 3 z (j 7 z o))) (by decide +kernel)
private theorem u3794 : ¬P 8858378496 4437840008 :=
  win 142872576 (j 13 z (j 28 z o)) (by decide +kernel)
private theorem u3795 : ¬P 8866767104 4433645704 :=
  win 136 (j 8 z o) (by decide +kernel)
private theorem u3796 : ¬P 9000984832 4366536840 :=
  win 136 (j 8 z o) (by decide +kernel)
private theorem u3797 : ¬P 8858640640 4437708936 :=
  win 142737544 (j 8 z (j 18 z (j 28 z o))) (by decide +kernel)
private theorem u3798 : ¬P 8858644736 4437706888 :=
  win 142739592 (j 8 z (j 12 z (j 18 z (j 28 z o)))) (by decide +kernel)
private theorem u3799 : ¬P 8867029248 4433514632 :=
  win 131208 (j 18 z (j 8 z o)) (by decide +kernel)
private theorem u3800 : ¬P 9001246976 4366405768 :=
  win 131208 (j 18 z (j 8 z o)) (by decide +kernel)
private theorem u3801 : ¬P 8867033344 4433512584 :=
  win 133256 (j 18 z (j 8 z (j 12 z o))) (by decide +kernel)
private theorem u3802 : ¬P 9001251072 4366403720 :=
  win 133256 (j 18 z (j 8 z (j 12 z o))) (by decide +kernel)
private theorem u3803 : ¬P 8858378504 4437840004 :=
  win 142872580 (j 3 z (j 13 z (j 28 z o))) (by decide +kernel)
private theorem u3804 : ¬P 8858378632 4437839940 :=
  win 142872644 (j 3 z (j 7 z (j 13 z (j 28 z o)))) (by decide +kernel)
private theorem u3805 : ¬P 8866767112 4433645700 :=
  win 4299427844 (j 3 z (j 13 z (j 23 z (j 33 z o)))) (by decide +kernel)
private theorem u3806 : ¬P 9000984840 4366536836 :=
  win 4366536708 (j 3 z (j 13 z (j 23 z (j 27 z (j 33 z o))))) (by decide +kernel)
private theorem u3807 : ¬P 8866767240 4433645636 :=
  win 4299427908 (j 3 z (j 7 z (j 13 z (j 23 z (j 33 z o))))) (by decide +kernel)
private theorem u3808 : ¬P 9000984968 4366536772 :=
  win 4366536772 (j 3 z (j 7 z (j 13 z (j 23 z (j 27 z (j 33 z o)))))) (by decide +kernel)
private theorem u3809 : ¬P 8858640648 4437708932 :=
  win 142737536 (j 8 z (j 18 z (j 28 z o))) (by decide +kernel)
private theorem u3810 : ¬P 8858644744 4437706884 :=
  win 142739584 (j 8 z (j 12 z (j 18 z (j 28 z o)))) (by decide +kernel)
private theorem u3811 : ¬P 8858640776 4437708868 :=
  win 4294967296 (j 33 z o) (by decide +kernel)
private theorem u3812 : ¬P 8858644872 4437706820 :=
  win 4294967296 (j 33 z o) (by decide +kernel)
private theorem u3813 : ¬P 8867029256 4433514628 :=
  win 134217728 (j 28 z o) (by decide +kernel)
private theorem u3814 : ¬P 9001246984 4366405764 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem u3815 : ¬P 8867033352 4433512580 :=
  win 134217728 (j 28 z o) (by decide +kernel)
private theorem u3816 : ¬P 9001251080 4366403716 :=
  win 4366270464 (j 23 z (j 27 z (j 33 z o))) (by decide +kernel)
private theorem u3817 : ¬P 8867029384 4433514564 :=
  win 134217728 (j 28 z o) (by decide +kernel)
private theorem u3818 : ¬P 9001247112 4366405700 :=
  win 4366270464 (j 23 z (j 27 z (j 33 z o))) (by decide +kernel)
private theorem u3819 : ¬P 8867033480 4433512516 :=
  win 134217728 (j 28 z o) (by decide +kernel)
private theorem u3820 : ¬P 9001251208 4366403652 :=
  win 4366270464 (j 23 z (j 27 z (j 33 z o))) (by decide +kernel)
private theorem u3821 : ¬P 15443702152 1145178180 :=
  win 1073741824 (j 31 (j 2 (j 6 (j 17 (j 11 (j 22 (j 26 (r u3794) z) (j 26 (r u3795) (r u3796))) z) (j 22 (j 26 (j 11 (r u3797) (r u3798)) z) (j 11 (j 26 (r u3799) (r u3800)) (j 26 (r u3801) (r u3802))))) z) (j 17 (j 11 (j 22 (j 26 (j 6 (r u3803) (r u3804)) z) (j 6 (j 26 (r u3805) (r u3806)) (j 26 (r u3807) (r u3808)))) z) (j 22 (j 26 (j 6 (j 11 (r u3809) (r u3810)) (j 11 (r u3811) (r u3812))) z) (j 6 (j 11 (j 26 (r u3813) (r u3814)) (j 26 (r u3815) (r u3816))) (j 11 (j 26 (r u3817) (r u3818)) (j 26 (r u3819) (r u3820))))))) o) (by decide +kernel)
private theorem u3822 : ¬P 13153345792 2290356360 :=
  win 2290356224 (j 13 z (j 28 z (j 32 z o))) (by decide +kernel)
private theorem u3823 : ¬P 13153607936 2290225288 :=
  win 2290221192 (j 8 z (j 18 z (j 28 z (j 32 z o)))) (by decide +kernel)
private theorem u3824 : ¬P 13153612032 2290223240 :=
  win 2290223240 (j 8 z (j 12 z (j 18 z (j 28 z (j 32 z o))))) (by decide +kernel)
private theorem u3825 : ¬P 13153345800 2290356356 :=
  win 2290356228 (j 3 z (j 13 z (j 28 z (j 32 z o)))) (by decide +kernel)
private theorem u3826 : ¬P 13153345928 2290356292 :=
  win 2290356292 (j 3 z (j 7 z (j 13 z (j 28 z (j 32 z o))))) (by decide +kernel)
private theorem u3827 : ¬P 13153607944 2290225284 :=
  win 2290221184 (j 8 z (j 18 z (j 28 z (j 32 z o)))) (by decide +kernel)
private theorem u3828 : ¬P 13153612040 2290223236 :=
  win 2290223232 (j 8 z (j 12 z (j 18 z (j 28 z (j 32 z o))))) (by decide +kernel)
private theorem u3829 : ¬P 13153608072 2290225220 :=
  win 2281701376 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u3830 : ¬P 13153612168 2290223172 :=
  win 2281701376 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u3831 : ¬P 15447896456 1143081028 :=
  win 2097152 (j 22 (j 2 (j 6 (j 17 (j 11 (j 26 (j 30 (r u3822) z) (j 30 z (r u3742))) z) (j 11 (j 26 (j 30 (r u3823) z) (j 30 z (r u3745))) (j 26 (j 30 (r u3824) z) (j 30 z (r u3748))))) z) (j 17 (j 11 (j 6 (j 26 (j 30 (r u3825) z) (j 30 z (r u3751))) (j 26 (j 30 (r u3826) z) (j 30 z (r u3754)))) z) (j 6 (j 11 (j 26 (j 30 (r u3827) z) (j 30 z (r u3757))) (j 26 (j 30 (r u3828) z) (j 30 z (r u3760)))) (j 11 (j 26 (j 30 (r u3829) z) (j 30 z (r u3763))) (j 26 (j 30 (r u3830) z) (j 30 z (r u3766))))))) o) (by decide +kernel)
private theorem u3832 : ¬P 16622301576 3278916 :=
  win 1048576 (j 25 (j 17 (j 11 (j 21 (j 2 (j 6 (r u3779) z) (j 6 (r u3780) (r u3781))) z) z) (j 2 (j 6 (j 11 (j 21 (r u3782) (r u3783)) (j 21 (r u3784) (r u3786))) z) (j 6 (j 11 (j 21 (r u3787) (r u3788)) (j 21 (r u3789) (r u3791))) (j 11 (j 21 (r u3792) (r u3793)) (j 21 (r u3821) (r u3831)))))) o) (by decide +kernel)
private theorem u3833 : ¬P 8858370304 4437581960 :=
  win 142606336 (j 28 z o) (by decide +kernel)
private theorem u3834 : ¬P 8992588032 4374667400 :=
  win 4366270464 (j 27 z (j 33 z o)) (by decide +kernel)
private theorem u3835 : ¬P 8866758912 4433649800 :=
  win 4299423744 (j 23 z (j 33 z o)) (by decide +kernel)
private theorem u3836 : ¬P 9000976640 4366540936 :=
  win 4366532608 (j 23 z (j 27 z (j 33 z o))) (by decide +kernel)
private theorem u3837 : ¬P 15443427584 1145315464 :=
  win 1073741824 (j 31 (j 3 z (j 7 z (j 13 z (j 22 (j 18 (j 26 (r u3833) z) z) (j 18 (j 26 z (r u3834)) (j 26 (r u3835) (r u3836))))))) o) (by decide +kernel)
private theorem u3838 : ¬P 12884902144 2550145160 :=
  win 2281701376 (j 32 z o) (by decide +kernel)
private theorem u3839 : ¬P 15032385792 1543512200 :=
  win 1409286144 (j 31 z (j 33 z o)) (by decide +kernel)
private theorem u3840 : ¬P 13019119872 2487230600 :=
  win 339738624 (j 27 z (j 33 z o)) (by decide +kernel)
private theorem u3841 : ¬P 15166603520 1413488776 :=
  win 1413480448 (j 27 z (j 31 z (j 33 z o))) (by decide +kernel)
private theorem u3842 : ¬P 13153337600 2290098312 :=
  win 2290089984 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u3843 : ¬P 13287555328 2227183752 :=
  win 2155872256 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u3844 : ¬P 16517169408 105128072 :=
  win 33816576 (j 23 (j 3 z (j 7 z (j 13 z (j 26 (j 22 (j 30 (r u3838) z) z) (j 22 (j 30 z (r u3839)) (j 30 (r u3840) (r u3841))))))) (j 30 (j 3 z (j 7 z (j 13 z (j 22 (j 26 (r u3842) z) (j 26 z (r u3843)))))) o)) (by decide +kernel)
private theorem u3845 : ¬P 16584278272 40116360 :=
  win 35913728 (j 26 (j 3 z (j 7 z (j 13 z (j 22 (j 30 (j 23 (r u3838) (r u3842)) z) z)))) (j 23 (j 3 z (j 7 z (j 13 z (j 22 (j 30 z (r u3839)) (j 30 (r u3840) (r u3841)))))) (j 30 (j 3 z (j 7 z (j 13 z (j 22 z (r u3843))))) o))) (by decide +kernel)
private theorem u3846 : ¬P 16588873984 35721352 :=
  win 69632 (j 13 z (j 17 (j 3 z (j 7 z (j 25 (j 21 (r u3837) z) (j 21 (r u3844) (r u3845))))) o)) (by decide +kernel)
private theorem u3847 : ¬P 15301091328 1283592448 :=
  win 4352 (j 13 z o) (by decide +kernel)
private theorem u3848 : ¬P 14227349504 2323779840 :=
  win 4352 (j 13 z o) (by decide +kernel)
private theorem u3849 : ¬P 16374833152 243405056 :=
  win 4352 (j 13 z o) (by decide +kernel)
private theorem u3850 : ¬P 15301095424 1283590528 :=
  win 133248 (j 12 z (j 18 z o)) (by decide +kernel)
private theorem u3851 : ¬P 14227353600 2323777920 :=
  win 133248 (j 12 z (j 18 z o)) (by decide +kernel)
private theorem u3852 : ¬P 16374837248 243403136 :=
  win 133248 (j 12 z (j 18 z o)) (by decide +kernel)
private theorem u3853 : ¬P 14235738112 2319585536 :=
  win 4198656 (j 23 z (j 13 z o)) (by decide +kernel)
private theorem u3854 : ¬P 14235869184 2319520000 :=
  win 4264192 (j 23 z (j 13 z (j 17 z o))) (by decide +kernel)
private theorem u3855 : ¬P 14235742208 2319583616 :=
  win 133248 (j 18 z (j 12 z o)) (by decide +kernel)
private theorem u3856 : ¬P 14235873280 2319518080 :=
  win 65792 (j 13 z (j 17 z o)) (by decide +kernel)
private theorem u3857 : ¬P 14235869440 2319519880 :=
  win 4263936 (j 13 z (j 23 z (j 17 z o))) (by decide +kernel)
private theorem u3858 : ¬P 14235873536 2319517832 :=
  win 134217728 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u3859 : ¬P 16588878080 35719304 :=
  win 2097152 (j 22 (j 16 (j 7 (j 3 (j 11 (j 25 (j 26 z (r u3847)) (j 26 (r u3848) (r u3849))) z) z) (j 3 (j 11 z (j 25 (j 26 z (r u3850)) (j 26 (r u3851) (r u3852)))) (j 11 (j 25 (j 26 z (r u3745)) (j 26 (r u3746) (r u3747))) (j 25 (j 26 z (r u3748)) (j 26 (r u3749) (r u3750)))))) z) (j 26 (j 25 z (j 7 (j 3 (j 11 (j 16 (r u3853) (r u3854)) z) z) (j 3 (j 11 z (j 16 (r u3855) (r u3856))) (j 11 (j 16 (r u3770) (r u3857)) (j 16 (r u3771) (r u3858)))))) o)) (by decide +kernel)
private theorem u3860 : ¬P 16588873992 35721348 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem u3861 : ¬P 15443697664 1145180416 :=
  win 131072 (j 18 z o) (by decide +kernel)
private theorem u3862 : ¬P 16517439488 104993024 :=
  win 131072 (j 18 z o) (by decide +kernel)
private theorem u3863 : ¬P 8858632192 4437712896 :=
  win 4294967296 (j 33 z o) (by decide +kernel)
private theorem u3864 : ¬P 8858640384 4437709056 :=
  win 4352 (j 13 z o) (by decide +kernel)
private theorem u3865 : ¬P 8867020800 4433518592 :=
  win 134356992 (j 28 z (j 18 z o)) (by decide +kernel)
private theorem u3866 : ¬P 9001238528 4366409728 :=
  win 4366270464 (j 23 z (j 27 z (j 33 z o))) (by decide +kernel)
private theorem u3867 : ¬P 8867151872 4433457152 :=
  win 4263936 (j 23 z (j 17 z o)) (by decide +kernel)
private theorem u3868 : ¬P 9001369600 4366348288 :=
  win 4366340096 (j 23 z (j 17 z (j 27 z (j 33 z o)))) (by decide +kernel)
private theorem u3869 : ¬P 8867028992 4433514752 :=
  win 4198656 (j 23 z (j 13 z o)) (by decide +kernel)
private theorem u3870 : ¬P 9001246720 4366405888 :=
  win 4366274816 (j 23 z (j 13 z (j 27 z (j 33 z o)))) (by decide +kernel)
private theorem u3871 : ¬P 8867160064 4433449216 :=
  win 4264192 (j 23 z (j 13 z (j 17 z o))) (by decide +kernel)
private theorem u3872 : ¬P 9001377792 4366340352 :=
  win 4366340352 (j 23 z (j 13 z (j 17 z (j 27 z (j 33 z o))))) (by decide +kernel)
private theorem u3873 : ¬P 15443828736 1145114880 :=
  win 1073741824 (j 31 (j 22 (j 16 (j 26 (j 8 (j 12 (r u3863) z) (j 12 z (r u3864))) z) z) (j 12 (j 8 (j 16 (j 26 (r u3865) (r u3866)) z) z) (j 8 (j 16 z (j 26 (r u3867) (r u3868))) (j 16 (j 26 (r u3869) (r u3870)) (j 26 (r u3871) (r u3872)))))) o) (by decide +kernel)
private theorem u3874 : ¬P 16517570560 104927488 :=
  win 69888 (j 13 (j 22 z (j 17 (j 26 (j 25 z (r u3635)) (j 25 (r u3626) (r u3652))) z)) (j 17 z o)) (by decide +kernel)
private theorem u3875 : ¬P 15443701760 1145178496 :=
  win 133248 (j 18 z (j 12 z o)) (by decide +kernel)
private theorem u3876 : ¬P 16517443584 104991104 :=
  win 133248 (j 18 z (j 12 z o)) (by decide +kernel)
private theorem u3877 : ¬P 15443832832 1145112960 :=
  win 65792 (j 13 z (j 17 z o)) (by decide +kernel)
private theorem u3878 : ¬P 16517574656 104925568 :=
  win 65792 (j 13 z (j 17 z o)) (by decide +kernel)
private theorem u3879 : ¬P 15447891968 1143083264 :=
  win 2228224 (j 18 z (j 22 (j 8 z (j 12 z (j 26 (j 30 (r u3785) z) (j 30 z (r u3720))))) o)) (by decide +kernel)
private theorem u3880 : ¬P 13153599488 2290229248 :=
  win 2281701376 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u3881 : ¬P 13153607680 2290225408 :=
  win 4352 (j 13 z o) (by decide +kernel)
private theorem u3882 : ¬P 15448023040 1143017728 :=
  win 2097152 (j 22 (j 16 (j 8 (j 12 (j 26 (j 30 (r u3880) z) (j 30 z (r u3623))) z) (j 12 z (j 26 (j 30 (r u3881) z) (j 30 z (r u3847))))) z) o) (by decide +kernel)
private theorem u3883 : ¬P 15447896064 1143081344 :=
  win 256 (j 13 z o) (by decide +kernel)
private theorem u3884 : ¬P 15448027136 1143015808 :=
  win 65792 (j 17 z (j 13 z o)) (by decide +kernel)
private theorem u3885 : ¬P 16588746752 35785088 :=
  win 256 (j 13 z o) (by decide +kernel)
private theorem u3886 : ¬P 16588877824 35719552 :=
  win 65792 (j 17 z (j 13 z o)) (by decide +kernel)
private theorem u3887 : ¬P 16588878088 35719300 :=
  win 4 (j 3 (j 21 (j 7 (j 11 (j 16 (j 25 (r u3861) (r u3862)) (j 25 (r u3873) (r u3874))) z) (j 11 z (j 16 (j 25 (r u3875) (r u3876)) (j 25 (r u3877) (r u3878))))) (j 25 (j 7 (j 11 (j 16 (r u3879) (r u3882)) z) (j 11 z (j 16 (r u3883) (r u3884)))) (j 7 (j 11 (j 16 (r u3655) (r u3660)) z) (j 11 z (j 16 (r u3885) (r u3886)))))) o) (by decide +kernel)
private theorem u3888 : ¬P 16588874120 35721284 :=
  win 69700 (j 13 z (j 3 z (j 7 z (j 17 (j 25 (j 21 (r u3837) z) (j 21 (r u3844) (r u3845))) o)))) (by decide +kernel)
private theorem u3889 : ¬P 16517177600 105123976 :=
  win 136 (j 8 z o) (by decide +kernel)
private theorem u3890 : ¬P 16584286464 40112264 :=
  win 136 (j 8 z o) (by decide +kernel)
private theorem u3891 : ¬P 16517177608 105123972 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem u3892 : ¬P 16584286472 40112260 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem u3893 : ¬P 16517177736 105123908 :=
  win 4164 (j 3 z (j 7 z (j 13 z o))) (by decide +kernel)
private theorem u3894 : ¬P 16584286600 40112196 :=
  win 4164 (j 3 z (j 7 z (j 13 z o))) (by decide +kernel)
private theorem u3895 : ¬P 16588878216 35719236 :=
  win 65536 (j 17 (j 11 (j 2 (j 6 (j 25 (j 21 (r u3779) z) (j 21 (r u3889) (r u3890))) z) (j 25 (j 21 (j 6 (r u3780) (r u3781)) z) (j 6 (j 21 (r u3891) (r u3892)) (j 21 (r u3893) (r u3894))))) z) o) (by decide +kernel)
private theorem u3896 : ¬P 16625643912 34884 :=
  win 32768 (j 16 (j 2 (j 6 (j 11 (j 20 (r u3718) (r u3719)) (j 20 (r u3723) (r u3728))) z) (j 6 (j 11 (j 20 (r u3729) (r u3730)) (j 20 (r u3734) (r u3739))) (j 11 (j 20 (r u3740) (r u3741)) (j 20 (r u3778) (r u3832))))) (j 20 (j 2 (j 6 (j 11 (r u3846) (r u3859)) z) (j 6 (j 11 (r u3860) (r u3887)) (j 11 (r u3888) (r u3895)))) o)) (by decide +kernel)
private theorem u3897 : ¬P 16624386048 1253376 :=
  win 8192 (j 18 (j 20 (j 16 (j 17 (r u3675) (r u3658)) z) (j 16 (j 17 (r u679) (r u686)) (j 17 (r u687) (r u690)))) o) (by decide +kernel)
private theorem u3898 : ¬P 16624517120 1126400 :=
  win 8192 (j 18 (j 12 (j 20 (j 16 (r u3658) z) (j 16 (r u686) (r u690))) z) o) (by decide +kernel)
private theorem u3899 : ¬P 16624525568 1118344 :=
  win 136 (j 8 (j 16 (j 12 (j 20 (r u3651) (r u3646)) z) (j 20 (j 12 z (r u3659)) (j 12 (r u3897) (r u3898)))) o) (by decide +kernel)
private theorem u3900 : ¬P 16625574144 102536 :=
  win 32904 (j 20 (j 12 (j 8 (j 16 (r u3651) z) z) (j 8 (j 16 z (r u3659)) (j 16 (r u3655) (r u3660)))) (j 8 (j 16 (j 12 (r u3646) z) (j 12 (r u3897) (r u3898))) o)) (by decide +kernel)
private theorem u3901 : ¬P 16624529664 1116296 :=
  win 2184 (j 12 (j 8 (j 20 (j 16 (r u3651) z) (j 16 (r u3646) (r u3897))) z) (j 8 (j 16 z (j 20 (r u3659) (r u3898))) o)) (by decide +kernel)
private theorem u3902 : ¬P 16625643776 34952 :=
  win 34952 (j 12 (j 8 (j 20 (j 16 (r u3651) z) (j 16 (r u3646) (r u3897))) z) (j 16 (j 8 z (j 20 (r u3655) (r u3656))) (j 20 (j 8 (r u3659) (r u3660)) (j 8 (r u3898) o)))) (by decide +kernel)
private theorem u3903 : ¬P 16625643916 34882 :=
  win 2 (j 2 (j 6 (j 11 (j 15 (r u3899) (r u3900)) (j 15 (r u3901) (r u3902))) z) o) (by decide +kernel)
private theorem u3904 : ¬P 16625679820 34 :=
  win 32 (j 6 (j 1 (j 10 (r u3621) (r u3691)) (j 10 (r u3692) (r u3717))) (j 10 (j 1 (r u3896) (r u3903)) o)) (by decide +kernel)
private theorem u3905 : ¬P 16625271808 395296 :=
  win 133152 (j 22 (j 18 (j 10 (j 16 (r u3678) z) (j 16 z (r u3679))) z) (j 16 (j 10 (j 18 (r u3681) (r u3639)) z) (j 10 (j 18 (r u3674) (r u3676)) o))) (by decide +kernel)
private theorem u3906 : ¬P 16612623360 12650528 :=
  win 8390688 (j 28 (j 16 (j 10 (j 22 (r u659) z) z) (j 10 (j 22 z (r u662)) (j 22 (r u668) (r u669)))) (j 10 (j 22 (j 16 (r u805) z) (j 16 (r u817) (r u819))) o)) (by decide +kernel)
private theorem u3907 : ¬P 16625402880 268320 :=
  win 266240 (j 17 (j 5 (j 11 (j 23 (r u654) (r u670)) z) (j 11 z (j 23 (r u820) (r u3906)))) (j 23 (j 11 z (j 5 (r u673) (r u821))) o)) (by decide +kernel)
private theorem u3908 : ¬P 16625673216 6432 :=
  win 256 (j 13 (j 11 (j 5 (j 12 (r u3680) (r u3682)) z) (j 5 (j 12 (r u3685) (r u3686)) (j 12 (r u3905) (r u3907)))) o) (by decide +kernel)
private theorem u3909 : ¬P 16625467392 205824 :=
  win 139264 (j 22 (j 18 (j 10 (j 16 (r u3678) z) (j 16 z (r u3679))) z) (j 18 (j 16 (j 10 (r u3681) z) (j 10 (r u3674) (r u670))) o)) (by decide +kernel)
private theorem u3910 : ¬P 16625598464 78848 :=
  win 70656 (j 21 (j 15 (j 13 (j 17 (r u3622) z) (j 17 z (r u3634))) z) (j 17 (j 13 (j 15 (r u3636) (r u3639)) z) (j 15 (j 13 (r u3640) (r u3646)) o))) (by decide +kernel)
private theorem u3911 : ¬P 16625675264 4448 :=
  win 64 (j 11 (j 5 (j 12 (j 8 (r u3909) z) (j 8 (r u3910) (r u3647))) z) o) (by decide +kernel)
private theorem u3912 : ¬P 16625271840 395329 :=
  win 262209 (j 23 (j 11 (j 5 (j 17 (r u654) z) z) (j 5 (j 17 z (r u673)) (j 17 (r u820) (r u821)))) (j 5 (j 17 (j 11 (r u670) z) (j 11 (r u691) (r u692))) o)) (by decide +kernel)
private theorem u3913 : ¬P 16616849408 8554496 :=
  win 2048 (j 16 (j 23 (j 17 (j 15 (r u677) (r u817)) z) (j 15 (j 17 (r u679) (r u686)) (j 17 (r u3681) (r u3684)))) o) (by decide +kernel)
private theorem u3914 : ¬P 16625404928 266336 :=
  win 32 (j 10 (j 6 (j 18 (j 12 (r u3913) z) (j 12 (r u3672) (r u3677))) z) o) (by decide +kernel)
private theorem u3915 : ¬P 16625404960 266305 :=
  win 266305 (j 11 (j 5 (j 23 (j 17 (r u654) z) (j 17 (r u670) (r u691))) z) (j 17 (j 5 z (j 23 (r u820) (r u3906))) (j 23 (j 5 (r u673) (r u821)) (j 5 (r u692) o)))) (by decide +kernel)
private theorem u3916 : ¬P 16625675296 4417 :=
  win 256 (j 13 (j 6 (j 0 (j 12 (r u3905) (r u3907)) z) (j 12 (j 0 z (r u3912)) (j 0 (r u3914) (r u3915)))) o) (by decide +kernel)
private theorem u3917 : ¬P 16625532928 142336 :=
  win 141312 (j 22 (j 18 (j 10 (j 16 (r u3678) z) (j 16 z (r u3679))) z) (j 16 (j 10 (j 18 (r u3681) (r u3639)) z) (j 18 (j 10 (r u3674) (r u670)) o))) (by decide +kernel)
private theorem u3918 : ¬P 16625533952 141344 :=
  win 141344 (j 22 (j 18 (j 10 (j 16 (r u3678) z) (j 16 z (r u3679))) z) (j 16 (j 10 (j 18 (r u3681) (r u3639)) z) (j 10 (j 18 (r u3674) (r u3676)) (j 18 (r u670) o)))) (by decide +kernel)
private theorem u3919 : ¬P 16625677312 2464 :=
  win 128 (j 12 (j 8 (j 11 (j 5 (r u3909) z) (j 5 (r u3917) (r u3918))) z) o) (by decide +kernel)
private theorem u3920 : ¬P 16625679360 480 :=
  win 128 (j 12 (j 6 (j 8 (j 5 (r u3917) (r u3918)) z) z) o) (by decide +kernel)
private theorem u3921 : ¬P 16625679392 449 :=
  win 256 (j 13 (j 7 (j 6 (j 0 (r u3907) z) (j 0 (r u3914) (r u3915))) z) o) (by decide +kernel)
private theorem u3922 : ¬P 16625679784 69 :=
  win 4 (j 7 (j 3 (j 6 (j 0 (r u3908) z) (j 0 (r u3911) (r u3916))) z) (j 3 (j 6 (j 0 (r u3919) z) (j 0 (r u3920) (r u3921))) o)) (by decide +kernel)
private theorem u3923 : ¬P 11844749312 4631630912 :=
  win 67108864 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u3924 : ¬P 7549782016 8792380480 :=
  win 67108864 (j 31 z (j 25 z o)) (by decide +kernel)
private theorem u3925 : ¬P 16139716608 470881344 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem u3926 : ¬P 11845797888 4632679488 :=
  win 2097152 (j 20 z o) (by decide +kernel)
private theorem u3927 : ¬P 16344188928 272700480 :=
  win 4194304 (j 21 (j 10 z (j 16 z (j 6 z (j 12 z (j 27 (j 28 z (r u3923)) (j 28 (r u3924) (r u3925))))))) (j 27 (j 10 z (j 16 z (j 6 z (j 12 z (j 28 z (r u3926)))))) o)) (by decide +kernel)
private theorem u3928 : ¬P 1107331072 2215711808 :=
  win 2147483648 (j 30 z o) (by decide +kernel)
private theorem u3929 : ¬P 1108379648 2216760384 :=
  win 67108864 (j 25 z o) (by decide +kernel)
private theorem u3930 : ¬P 1175488512 2283869248 :=
  win 2281701376 (j 26 (j 10 z (j 16 z (j 6 z (j 12 z (j 21 z (j 30 (r u239) z)))))) (j 30 z o)) (by decide +kernel)
private theorem u3931 : ¬P 7617939456 8726320192 :=
  win 8589934592 (j 32 (j 10 z (j 16 z (j 6 z (j 12 z (j 21 (j 27 (r u3928) z) (j 27 (r u3929) (r u3930))))))) o) (by decide +kernel)
private theorem u3932 : ¬P 1074825216 2183205952 :=
  win 2097152 (j 20 z o) (by decide +kernel)
private theorem u3933 : ¬P 3180544 104928320 :=
  win 33554432 (j 20 z o) (by decide +kernel)
private theorem u3934 : ¬P 1110476800 2218857536 :=
  win 2147483648 (j 30 (j 16 z (j 10 z (j 6 z (j 12 z (j 22 (j 26 (r u239) z) (j 26 z (r u3933))))))) o) (by decide +kernel)
private theorem u3935 : ¬P 7620036608 8728417344 :=
  win 8724152320 (j 26 (j 10 z (j 16 z (j 6 z (j 12 z (j 22 (j 32 (r u3932) z) z))))) (j 32 (j 16 z (j 10 z (j 6 z (j 12 z (j 22 (r u3929) (r u3934)))))) o)) (by decide +kernel)
private theorem u3936 : ¬P 16612624384 12653632 :=
  win 8388608 (j 28 (j 16 z (j 10 z (j 6 z (j 12 z (j 22 (r u3931) (r u3935)))))) o) (by decide +kernel)
private theorem u3937 : ¬P 16344254464 272766016 :=
  win 131072 (j 16 z o) (by decide +kernel)
private theorem u3938 : ¬P 16625403904 267328 :=
  win 262144 (j 17 (j 10 z (j 6 z (j 12 z (j 23 (r u3927) (r u3936))))) (j 23 (j 10 (j 6 (j 12 (r u3671) z) z) (j 6 (j 12 (r u673) z) (j 12 z (r u3937)))) o)) (by decide +kernel)
private theorem u3939 : ¬P 16625674240 5440 :=
  win 256 (j 13 (j 10 (j 6 (j 12 (r u3672) (r u3677)) z) (j 12 (j 6 (r u3685) z) (j 6 (r u3686) (r u3938)))) o) (by decide +kernel)
private theorem u3940 : ¬P 16625500160 174080 :=
  win 43008 (j 20 (j 16 (j 17 (j 18 (r u3675) (r u3653)) (j 18 (r u3658) (r u3654))) z) (j 16 (j 17 (j 18 (r u679) (r u3636)) (j 18 (r u686) (r u3640))) (j 18 (j 17 (r u687) (r u690)) o))) (by decide +kernel)
private theorem u3941 : ¬P 16625678336 1472 :=
  win 128 (j 12 (j 6 (j 8 (j 10 (r u3940) (r u3917)) z) z) o) (by decide +kernel)
private theorem u3942 : ¬P 16625678728 1092 :=
  win 4 (j 7 (j 3 (j 10 (j 6 (r u3661) z) (j 6 (r u3687) (r u3939))) z) (j 3 (j 10 (j 6 (r u3689) z) (j 6 (r u3690) (r u3941))) o)) (by decide +kernel)
private theorem u3943 : ¬P 16625678734 1089 :=
  win 1 (j 1 (j 6 (j 10 (r u3621) (r u3691)) (j 10 (r u3896) (r u3942))) o) (by decide +kernel)
private theorem u3944 : ¬P 11811160073 4664066342 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem u3945 : ¬P 16106127369 503316774 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem u3946 : ¬P 16374562825 243269926 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem u3947 : ¬P 16173236233 438305062 :=
  win 169869312 (j 32 z (j 26 z (j 30 z o))) (by decide +kernel)
private theorem u3948 : ¬P 16441671689 178258214 :=
  win 178257920 (j 32 z (j 26 z (j 28 z (j 30 z o)))) (by decide +kernel)
private theorem u3949 : ¬P 16476274697 144736550 :=
  win 32768 (j 20 (j 1 z (j 2 z (j 5 z (j 8 z (j 27 (j 21 (j 23 (r u3944) z) z) (j 21 (j 23 (r u3945) (r u3946)) (j 23 (r u3947) (r u3948)))))))) o) (by decide +kernel)
private theorem u3950 : ¬P 7549779977 8792376614 :=
  win 67108864 (j 31 z (j 25 z o)) (by decide +kernel)
private theorem u3951 : ¬P 1107296265 2215641382 :=
  win 68157440 (j 25 z o) (by decide +kernel)
private theorem u3952 : ¬P 1174405129 2284847398 :=
  win 2283798528 (j 26 z (j 30 z o)) (by decide +kernel)
private theorem u3953 : ¬P 1108344841 2216722726 :=
  win 2149613568 (j 20 z (j 30 z o)) (by decide +kernel)
private theorem u3954 : ¬P 1175453705 2283831590 :=
  win 2283831296 (j 20 z (j 26 z (j 30 z o))) (by decide +kernel)
private theorem u3955 : ¬P 7617904649 8726282534 :=
  win 8589934592 (j 32 (j 1 z (j 2 z (j 5 z (j 8 z (j 21 (j 15 (j 27 (r u3951) z) z) (j 15 (j 27 z (r u3952)) (j 27 (r u3953) (r u3954)))))))) o) (by decide +kernel)
private theorem u3956 : ¬P 3254779913 4363125030 :=
  win 4363124736 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u3957 : ¬P 3321888777 4432331046 :=
  win 4296015872 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u3958 : ¬P 7617937417 8726316326 :=
  win 8590001152 (j 15 (j 1 z (j 2 z (j 5 z (j 8 z (j 21 (j 27 (j 32 (r u3951) (r u3956)) z) (j 27 z (j 32 (r u3952) (r u3957)))))))) (j 32 (j 21 z (j 1 z (j 2 z (j 5 z (j 8 z (j 27 (r u3953) (r u3954))))))) o)) (by decide +kernel)
private theorem u3959 : ¬P 16476307465 144770342 :=
  win 8388608 (j 28 (j 27 z (j 1 z (j 2 z (j 5 z (j 8 z (j 21 (j 10 z (j 16 z (r u3950))) (j 10 (j 16 (r u3955) z) (j 16 z (r u3958))))))))) o) (by decide +kernel)
private theorem u3960 : ¬P 11844714505 4631560486 :=
  win 68157440 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u3961 : ¬P 11845763081 4632641830 :=
  win 67108864 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u3962 : ¬P 16610492425 14713126 :=
  win 4194304 (j 27 (j 1 z (j 2 z (j 5 z (j 8 z (j 23 (j 15 (j 21 (r u3960) z) (j 21 z (r u3961))) z))))) o) (by decide +kernel)
private theorem u3963 : ¬P 16139681801 470810918 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem u3964 : ¬P 16408117257 210764070 :=
  win 142606336 (j 32 z (j 28 z o)) (by decide +kernel)
private theorem u3965 : ¬P 16612589577 12681510 :=
  win 4259840 (j 27 (j 1 z (j 2 z (j 5 z (j 8 z (j 23 (j 15 (j 21 (r u3960) z) (j 21 z (r u3961))) z))))) (j 21 (j 1 z (j 2 z (j 5 z (j 8 z (j 15 (j 23 (r u3963) (r u3964)) z))))) o)) (by decide +kernel)
private theorem u3966 : ¬P 7549747209 8792310054 :=
  win 68157440 (j 31 z (j 25 z o)) (by decide +kernel)
private theorem u3967 : ¬P 7620001801 8728445222 :=
  win 4259840 (j 21 (j 1 z (j 2 z (j 5 z (j 8 z (j 15 (j 27 (j 33 (r u3956) z) (j 33 z (r u3966))) z))))) o) (by decide +kernel)
private theorem u3968 : ¬P 7620034569 8728413478 :=
  win 8594195456 (j 21 (j 1 z (j 2 z (j 5 z (j 8 z (j 15 (j 27 (j 32 (r u3951) (r u3956)) z) z))))) (j 15 (j 1 z (j 2 z (j 5 z (j 8 z (j 27 z (j 32 (r u3952) (r u3957))))))) (j 32 (j 1 z (j 2 z (j 5 z (j 8 z (j 27 (r u3953) (r u3954)))))) o))) (by decide +kernel)
private theorem u3969 : ¬P 16612622345 12649766 :=
  win 8388608 (j 28 (j 1 z (j 2 z (j 5 z (j 8 z (j 16 (j 10 (j 22 (r u3955) z) z) (j 10 (j 22 z (r u3967)) (j 22 (r u3958) (r u3968)))))))) o) (by decide +kernel)
private theorem u3970 : ¬P 16625467401 206118 :=
  win 139264 (j 22 (j 1 z (j 2 z (j 5 z (j 8 z (j 18 (j 10 (j 16 (r u3949) z) (j 16 z (r u3959))) z))))) (j 18 (j 1 z (j 2 z (j 5 z (j 8 z (j 16 (j 10 (r u3962) z) (j 10 (r u3965) (r u3969))))))) o)) (by decide +kernel)
private theorem u3971 : ¬P 3221225481 4395630886 :=
  win 4362076160 (j 31 z o) (by decide +kernel)
private theorem u3972 : ¬P 3288334345 4464836902 :=
  win 169869312 (j 26 z (j 30 z o)) (by decide +kernel)
private theorem u3973 : ¬P 16206790665 405799206 :=
  win 268435456 (j 33 (j 1 z (j 2 z (j 5 z (j 8 z (j 20 (j 21 (j 27 (r u3971) z) (j 27 z (r u3972))) (j 21 (j 27 (r u3956) z) (j 27 z (r u3957)))))))) o) (by decide +kernel)
private theorem u3974 : ¬P 16618881033 6586662 :=
  win 4489216 (j 27 (j 1 z (j 2 z (j 5 z (j 8 z (j 21 (j 23 (j 20 (r u3944) (r u3960)) z) z))))) (j 20 (j 1 z (j 2 z (j 5 z (j 8 z (j 21 (j 23 (r u3945) (r u3946)) (j 23 (r u3947) (r u3948))))))) (j 23 (j 1 z (j 2 z (j 5 z (j 8 z (j 21 (r u3963) (r u3973)))))) o))) (by decide +kernel)
private theorem u3975 : ¬P 6442450953 9865003302 :=
  win 8724152320 (j 32 z o) (by decide +kernel)
private theorem u3976 : ¬P 7516192777 8824815910 :=
  win 8757706752 (j 30 z (j 32 z o)) (by decide +kernel)
private theorem u3977 : ¬P 7583301641 8759804198 :=
  win 8759803904 (j 26 z (j 30 z (j 32 z o))) (by decide +kernel)
private theorem u3978 : ¬P 16575889417 48234790 :=
  win 8388608 (j 28 (j 1 z (j 2 z (j 5 z (j 8 z (j 22 (j 25 (j 21 (r u3975) z) (j 21 (r u3976) (r u3977))) z))))) o) (by decide +kernel)
private theorem u3979 : ¬P 12884901897 2550137126 :=
  win 2281701376 (j 32 z o) (by decide +kernel)
private theorem u3980 : ¬P 13153337353 2290090278 :=
  win 2290089984 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u3981 : ¬P 15032385545 1543504166 :=
  win 1409286144 (j 31 z (j 33 z o)) (by decide +kernel)
private theorem u3982 : ¬P 13019119625 2487222566 :=
  win 339738624 (j 27 z (j 33 z o)) (by decide +kernel)
private theorem u3983 : ¬P 15166603273 1413480742 :=
  win 1413480448 (j 27 z (j 31 z (j 33 z o))) (by decide +kernel)
private theorem u3984 : ¬P 13287555081 2227175718 :=
  win 2155872256 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u3985 : ¬P 16584278025 40108326 :=
  win 35913728 (j 26 (j 1 z (j 2 z (j 5 z (j 8 z (j 22 (j 30 (j 23 (r u3979) (r u3980)) z) z))))) (j 23 (j 1 z (j 2 z (j 5 z (j 8 z (j 22 (j 30 z (r u3981)) (j 30 (r u3982) (r u3983))))))) (j 30 (j 1 z (j 2 z (j 5 z (j 8 z (j 22 z (r u3984)))))) o))) (by decide +kernel)
private theorem u3986 : ¬P 16620978185 4555046 :=
  win 32768 (j 20 (j 1 z (j 2 z (j 5 z (j 8 z (j 16 (j 22 (j 18 (r u3948) z) (j 18 (r u3978) (r u3985))) z))))) o) (by decide +kernel)
private theorem u3987 : ¬P 16625533961 141606 :=
  win 141312 (j 22 (j 1 z (j 2 z (j 5 z (j 8 z (j 18 (j 10 (j 16 (r u3949) z) (j 16 z (r u3959))) z))))) (j 16 (j 1 z (j 2 z (j 5 z (j 8 z (j 10 (j 18 (r u3962) (r u3974)) z))))) (j 10 (j 1 z (j 2 z (j 5 z (j 8 z (j 18 (r u3965) (r u3986)))))) (j 18 (j 1 z (j 2 z (j 5 z (j 8 z (r u3969))))) o)))) (by decide +kernel)
private theorem u3988 : ¬P 16625677581 2210 :=
  win 128 (j 8 z (j 2 z (j 12 (j 5 z (j 1 z (j 11 (r u3970) (r u3987)))) o))) (by decide +kernel)
private theorem u3989 : ¬P 16588734734 35791041 :=
  win 128 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u3990 : ¬P 16588734733 35791010 :=
  win 128 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u3991 : ¬P 16588734735 35791072 :=
  win 64 (j 1 z o) (by decide +kernel)
private theorem u3992 : ¬P 16622289166 3285185 :=
  win 128 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u3993 : ¬P 16624386318 1253569 :=
  win 128 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u3994 : ¬P 16622289165 3285154 :=
  win 128 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u3995 : ¬P 16624386317 1253538 :=
  win 128 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u3996 : ¬P 16622289167 3285216 :=
  win 64 (j 1 z o) (by decide +kernel)
private theorem u3997 : ¬P 16624386319 1253600 :=
  win 64 (j 1 z o) (by decide +kernel)
private theorem u3998 : ¬P 16588742925 35786914 :=
  win 128 (j 8 z (j 2 z o)) (by decide +kernel)
private theorem u3999 : ¬P 16622297357 3281058 :=
  win 128 (j 8 z (j 2 z o)) (by decide +kernel)
private theorem u4000 : ¬P 16588873997 35721378 :=
  win 128 (j 8 z (j 2 z o)) (by decide +kernel)
private theorem u4001 : ¬P 16624525581 1118370 :=
  win 128 (j 8 z (j 2 z o)) (by decide +kernel)
private theorem u4002 : ¬P 15443427592 1145315460 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem u4003 : ¬P 16517169416 105128068 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem u4004 : ¬P 16584278280 40116356 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem u4005 : ¬P 15443689736 1145184388 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem u4006 : ¬P 16517431560 104996996 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem u4007 : ¬P 15447884040 1143087236 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem u4008 : ¬P 16588734728 35790980 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem u4009 : ¬P 16517439752 104992900 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem u4010 : ¬P 16517439880 104992836 :=
  win 4164 (j 13 z (j 3 z (j 7 z o))) (by decide +kernel)
private theorem u4011 : ¬P 16588743054 35786817 :=
  win 1 (j 1 (j 12 (j 6 (j 17 (j 25 (j 21 (r u4002) z) (j 21 (r u4003) (r u4004))) (j 21 (j 25 (r u4005) (r u4006)) (j 25 (r u4007) (r u4008)))) z) (j 17 (j 25 (j 21 (j 6 (r u3780) (r u3781)) z) (j 6 (j 21 (r u3891) (r u3892)) (j 21 (r u3893) (r u3894)))) (j 21 (j 6 (j 25 (r u3787) (r u4009)) (j 25 (r u3792) (r u4010))) (j 25 (j 6 (r u3788) (r u3793)) (j 6 (r u3729) (r u3740)))))) o) (by decide +kernel)
private theorem u4012 : ¬P 16550723848 72622212 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem u4013 : ¬P 16617832712 7610500 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem u4014 : ¬P 16550985992 72491140 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem u4015 : ¬P 16622289160 3285124 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem u4016 : ¬P 16550732040 72618116 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem u4017 : ¬P 16617840904 7606404 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem u4018 : ¬P 16550732168 72618052 :=
  win 4164 (j 3 z (j 7 z (j 13 z o))) (by decide +kernel)
private theorem u4019 : ¬P 16617841032 7606340 :=
  win 4164 (j 3 z (j 7 z (j 13 z o))) (by decide +kernel)
private theorem u4020 : ¬P 16550994184 72487044 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem u4021 : ¬P 16550994312 72486980 :=
  win 4164 (j 13 z (j 3 z (j 7 z o))) (by decide +kernel)
private theorem u4022 : ¬P 16622297486 3280961 :=
  win 1 (j 1 (j 12 (j 6 (j 17 (j 20 (j 21 (r u4003) (r u4004)) (j 21 (r u4012) (r u4013))) (j 21 (j 20 (r u4006) (r u4014)) (j 20 (r u4008) (r u4015)))) z) (j 17 (j 6 (j 20 (j 21 (r u3891) (r u3892)) (j 21 (r u4016) (r u4017))) (j 20 (j 21 (r u3893) (r u3894)) (j 21 (r u4018) (r u4019)))) (j 21 (j 6 (j 20 (r u4009) (r u4020)) (j 20 (r u4010) (r u4021))) (j 6 (j 20 (r u3729) (r u3730)) (j 20 (r u3740) (r u3741)))))) o) (by decide +kernel)
private theorem u4023 : ¬P 15301083405 1283596450 :=
  win 134217728 (j 32 z (j 28 z o)) (by decide +kernel)
private theorem u4024 : ¬P 14227341581 2323783842 :=
  win 134217728 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u4025 : ¬P 16374825229 243409058 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem u4026 : ¬P 15300829453 1283723426 :=
  win 142606336 (j 32 z (j 28 z o)) (by decide +kernel)
private theorem u4027 : ¬P 14227087629 2323910818 :=
  win 142606336 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u4028 : ¬P 16374571277 243536034 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem u4029 : ¬P 15301091597 1283592354 :=
  win 4096 (j 13 z o) (by decide +kernel)
private theorem u4030 : ¬P 14227349773 2323779746 :=
  win 4096 (j 13 z o) (by decide +kernel)
private theorem u4031 : ¬P 16374833421 243404962 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem u4032 : ¬P 15301083406 1283596481 :=
  win 134217728 (j 32 z (j 28 z o)) (by decide +kernel)
private theorem u4033 : ¬P 14227341582 2323783873 :=
  win 134217728 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u4034 : ¬P 16374825230 243409089 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem u4035 : ¬P 15301083407 1283596512 :=
  win 64 (j 1 z o) (by decide +kernel)
private theorem u4036 : ¬P 14227341583 2323783904 :=
  win 64 (j 1 z o) (by decide +kernel)
private theorem u4037 : ¬P 16374825231 243409120 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem u4038 : ¬P 15300829582 1283723329 :=
  win 142606336 (j 32 z (j 28 z o)) (by decide +kernel)
private theorem u4039 : ¬P 14227087758 2323910721 :=
  win 142606336 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u4040 : ¬P 16374571406 243535937 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem u4041 : ¬P 15301091726 1283592257 :=
  win 134217728 (j 32 z (j 28 z o)) (by decide +kernel)
private theorem u4042 : ¬P 14227349902 2323779649 :=
  win 134217728 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u4043 : ¬P 16374833550 243404865 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem u4044 : ¬P 15300829583 1283723360 :=
  win 142606336 (j 32 z (j 28 z o)) (by decide +kernel)
private theorem u4045 : ¬P 14227087759 2323910752 :=
  win 142606336 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u4046 : ¬P 16374571407 243535968 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem u4047 : ¬P 15301091727 1283592288 :=
  win 134217728 (j 32 z (j 28 z o)) (by decide +kernel)
private theorem u4048 : ¬P 14227349903 2323779680 :=
  win 134217728 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u4049 : ¬P 16374833551 243404896 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem u4050 : ¬P 14235468045 2319720610 :=
  win 8320 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u4051 : ¬P 14235730189 2319589538 :=
  win 4194304 (j 23 z o) (by decide +kernel)
private theorem u4052 : ¬P 14235476237 2319716514 :=
  win 134217728 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u4053 : ¬P 14235738381 2319585442 :=
  win 4198400 (j 13 z (j 23 z o)) (by decide +kernel)
private theorem u4054 : ¬P 14235468046 2319720641 :=
  win 8320 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u4055 : ¬P 14235730190 2319589569 :=
  win 4194304 (j 23 z o) (by decide +kernel)
private theorem u4056 : ¬P 14235468047 2319720672 :=
  win 64 (j 1 z o) (by decide +kernel)
private theorem u4057 : ¬P 14235730191 2319589600 :=
  win 4194304 (j 23 z o) (by decide +kernel)
private theorem u4058 : ¬P 14235476366 2319716417 :=
  win 134217728 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u4059 : ¬P 14235738510 2319585345 :=
  win 134217728 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u4060 : ¬P 14235476367 2319716448 :=
  win 134217728 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u4061 : ¬P 14235738511 2319585376 :=
  win 134217728 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u4062 : ¬P 16588743055 35786848 :=
  win 2097152 (j 22 (j 6 (j 5 z (j 12 (j 17 z (j 25 (j 26 z (r u4023)) (j 26 (r u4024) (r u4025)))) (j 17 (j 25 (j 26 z (r u4026)) (j 26 (r u4027) (r u4028))) (j 25 (j 26 z (r u4029)) (j 26 (r u4030) (r u4031)))))) (j 12 (j 17 z (j 5 (j 25 (j 26 z (r u4032)) (j 26 (r u4033) (r u4034))) (j 25 (j 26 z (r u4035)) (j 26 (r u4036) (r u4037))))) (j 5 (j 17 (j 25 (j 26 z (r u4038)) (j 26 (r u4039) (r u4040))) (j 25 (j 26 z (r u4041)) (j 26 (r u4042) (r u4043)))) (j 17 (j 25 (j 26 z (r u4044)) (j 26 (r u4045) (r u4046))) (j 25 (j 26 z (r u4047)) (j 26 (r u4048) (r u4049))))))) (j 26 (j 25 z (j 6 (j 5 z (j 12 (j 17 (r u4050) (r u4051)) (j 17 (r u4052) (r u4053)))) (j 12 (j 5 (j 17 (r u4054) (r u4055)) (j 17 (r u4056) (r u4057))) (j 5 (j 17 (r u4058) (r u4059)) (j 17 (r u4060) (r u4061)))))) o)) (by decide +kernel)
private theorem u4063 : ¬P 16408379661 210903202 :=
  win 68157440 (j 31 z (j 25 z o)) (by decide +kernel)
private theorem u4064 : ¬P 16408125709 211030178 :=
  win 142606336 (j 32 z (j 28 z o)) (by decide +kernel)
private theorem u4065 : ¬P 16408387853 210899106 :=
  win 4096 (j 13 z o) (by decide +kernel)
private theorem u4066 : ¬P 16408379662 210903233 :=
  win 68157440 (j 31 z (j 25 z o)) (by decide +kernel)
private theorem u4067 : ¬P 16408379663 210903264 :=
  win 64 (j 1 z o) (by decide +kernel)
private theorem u4068 : ¬P 16408125838 211030081 :=
  win 142606336 (j 32 z (j 28 z o)) (by decide +kernel)
private theorem u4069 : ¬P 16408387982 210899009 :=
  win 68157440 (j 31 z (j 25 z o)) (by decide +kernel)
private theorem u4070 : ¬P 16408125839 211030112 :=
  win 142606336 (j 32 z (j 28 z o)) (by decide +kernel)
private theorem u4071 : ¬P 16408387983 210899040 :=
  win 68157440 (j 31 z (j 25 z o)) (by decide +kernel)
private theorem u4072 : ¬P 16622297487 3280992 :=
  win 2097152 (j 26 (j 20 (j 6 (j 5 z (j 12 (j 17 (j 22 z (r u4050)) (j 22 (r u4024) (r u4051))) (j 17 (j 22 (r u4027) (r u4052)) (j 22 (r u4030) (r u4053))))) (j 12 (j 5 (j 17 (j 22 z (r u4054)) (j 22 (r u4033) (r u4055))) (j 17 (j 22 z (r u4056)) (j 22 (r u4036) (r u4057)))) (j 5 (j 17 (j 22 (r u4039) (r u4058)) (j 22 (r u4042) (r u4059))) (j 17 (j 22 (r u4045) (r u4060)) (j 22 (r u4048) (r u4061)))))) z) (j 22 (j 6 (j 5 z (j 12 (j 17 z (j 20 (r u4025) (r u4063))) (j 17 (j 20 (r u4028) (r u4064)) (j 20 (r u4031) (r u4065))))) (j 12 (j 17 z (j 5 (j 20 (r u4034) (r u4066)) (j 20 (r u4037) (r u4067)))) (j 5 (j 17 (j 20 (r u4040) (r u4068)) (j 20 (r u4043) (r u4069))) (j 17 (j 20 (r u4046) (r u4070)) (j 20 (r u4049) (r u4071)))))) o)) (by decide +kernel)
private theorem u4073 : ¬P 15443829000 1145114756 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem u4074 : ¬P 16517570824 104927364 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem u4075 : ¬P 8858632448 4437713032 :=
  win 4294967296 (j 33 z o) (by decide +kernel)
private theorem u4076 : ¬P 8858632456 4437713028 :=
  win 4294967296 (j 33 z o) (by decide +kernel)
private theorem u4077 : ¬P 8867021056 4433518728 :=
  win 134217728 (j 28 z o) (by decide +kernel)
private theorem u4078 : ¬P 9001238784 4366409864 :=
  win 4366270464 (j 23 z (j 27 z (j 33 z o))) (by decide +kernel)
private theorem u4079 : ¬P 8867021064 4433518724 :=
  win 134357120 (j 28 z (j 8 z (j 18 z o))) (by decide +kernel)
private theorem u4080 : ¬P 9001238792 4366409860 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem u4081 : ¬P 8867160320 4433449096 :=
  win 134217728 (j 28 z o) (by decide +kernel)
private theorem u4082 : ¬P 9001378048 4366340232 :=
  win 4366340096 (j 13 z (j 23 z (j 17 z (j 27 z (j 33 z o))))) (by decide +kernel)
private theorem u4083 : ¬P 8867160328 4433449092 :=
  win 134217728 (j 28 z o) (by decide +kernel)
private theorem u4084 : ¬P 9001378056 4366340228 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem u4085 : ¬P 8867160456 4433449028 :=
  win 134217728 (j 28 z o) (by decide +kernel)
private theorem u4086 : ¬P 9001378184 4366340164 :=
  win 4366340164 (j 13 z (j 23 z (j 3 z (j 7 z (j 17 z (j 27 z (j 33 z o))))))) (by decide +kernel)
private theorem u4087 : ¬P 15443829128 1145114692 :=
  win 1073741824 (j 31 (j 12 (j 6 (j 16 (j 22 (j 26 (j 2 (r u4075) (r u4076)) z) (j 2 (j 26 (r u4077) (r u4078)) (j 26 (r u4079) (r u4080)))) z) z) (j 22 (j 16 (j 26 (j 2 (j 6 (r u3797) z) (j 6 (r u3809) (r u3811))) z) z) (j 2 (j 6 (j 16 (j 26 (r u3799) (r u3800)) (j 26 (r u4081) (r u4082))) z) (j 6 (j 16 (j 26 (r u3813) (r u3814)) (j 26 (r u4083) (r u4084))) (j 16 (j 26 (r u3817) (r u3818)) (j 26 (r u4085) (r u4086))))))) o) (by decide +kernel)
private theorem u4088 : ¬P 16517570952 104927300 :=
  win 68 (j 3 (j 12 z (j 7 (j 22 (j 16 (j 25 (j 26 z (r u3847)) (j 26 (r u3848) (r u3849))) z) (j 26 (j 25 z (j 16 (r u3853) (r u3854))) (j 16 (j 25 (r u3861) (r u3862)) (j 25 (r u3873) (r u3874))))) z)) (j 7 z o)) (by decide +kernel)
private theorem u4089 : ¬P 15448023304 1143017604 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem u4090 : ¬P 13153599744 2290229384 :=
  win 2281701376 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u4091 : ¬P 15301083392 1283596424 :=
  win 134217728 (j 32 z (j 28 z o)) (by decide +kernel)
private theorem u4092 : ¬P 13153599752 2290229380 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem u4093 : ¬P 15301083400 1283596420 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem u4094 : ¬P 15448023432 1143017540 :=
  win 2097152 (j 22 (j 16 (j 2 (j 6 (j 12 (j 26 (j 30 (r u4090) z) (j 30 z (r u4091))) (j 26 (j 30 (r u3823) z) (j 30 z (r u3745)))) z) (j 12 (j 6 (j 26 (j 30 (r u4092) z) (j 30 z (r u4093))) z) (j 6 (j 26 (j 30 (r u3827) z) (j 30 z (r u3757))) (j 26 (j 30 (r u3829) z) (j 30 z (r u3763)))))) z) o) (by decide +kernel)
private theorem u4095 : ¬P 16588874126 35721281 :=
  win 1 (j 1 (j 12 (j 6 (j 16 (j 21 (j 25 (r u4005) (r u4006)) (j 25 (r u4007) (r u4008))) z) z) (j 21 (j 6 (j 16 (j 25 (r u3787) (r u4009)) (j 25 (r u4073) (r u4074))) (j 16 (j 25 (r u3792) (r u4010)) (j 25 (r u4087) (r u4088)))) (j 25 (j 6 (j 16 (r u3788) (r u4089)) (j 16 (r u3793) (r u4094))) (j 6 (j 16 (r u3729) (r u3860)) (j 16 (r u3740) (r u3888)))))) o) (by decide +kernel)
private theorem u4096 : ¬P 14235869453 2319519906 :=
  win 4263936 (j 13 z (j 23 z (j 17 z o))) (by decide +kernel)
private theorem u4097 : ¬P 14235869582 2319519809 :=
  win 134217728 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u4098 : ¬P 14235869583 2319519840 :=
  win 134217728 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u4099 : ¬P 16588874127 35721312 :=
  win 2097152 (j 22 (j 16 (j 6 (j 5 z (j 12 (j 25 (j 26 z (r u4023)) (j 26 (r u4024) (r u4025))) (j 25 (j 26 z (r u4029)) (j 26 (r u4030) (r u4031))))) (j 12 (j 5 (j 25 (j 26 z (r u4032)) (j 26 (r u4033) (r u4034))) (j 25 (j 26 z (r u4035)) (j 26 (r u4036) (r u4037)))) (j 5 (j 25 (j 26 z (r u4041)) (j 26 (r u4042) (r u4043))) (j 25 (j 26 z (r u4047)) (j 26 (r u4048) (r u4049)))))) z) (j 26 (j 25 z (j 12 (j 16 (j 5 (j 6 z (r u4055)) (j 6 (r u4051) (r u4057))) z) (j 6 (j 5 z (j 16 (r u4053) (r u4096))) (j 5 (j 16 (r u4059) (r u4097)) (j 16 (r u4061) (r u4098)))))) o)) (by decide +kernel)
private theorem u4100 : ¬P 16625643983 34848 :=
  win 34816 (j 12 (j 20 (j 16 (j 5 (j 6 z (r u3989)) (j 6 (r u3990) (r u3991))) z) (j 5 (j 6 z (j 16 (r u3992) (r u3993))) (j 6 (j 16 (r u3994) (r u3995)) (j 16 (r u3996) (r u3997))))) (j 6 (j 5 z (j 16 (j 20 (r u3998) (r u3999)) (j 20 (r u4000) (r u4001)))) (j 16 (j 5 (j 20 (r u4011) (r u4022)) (j 20 (r u4062) (r u4072))) (j 20 (j 5 (r u4095) (r u4099)) o)))) (by decide +kernel)
private theorem u4101 : ¬P 16550723853 72622242 :=
  win 8320 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u4102 : ¬P 16550985997 72491170 :=
  win 128 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u4103 : ¬P 16550732045 72618146 :=
  win 128 (j 8 z (j 2 z o)) (by decide +kernel)
private theorem u4104 : ¬P 16550994189 72487074 :=
  win 128 (j 8 z (j 2 z o)) (by decide +kernel)
private theorem u4105 : ¬P 16550723854 72622273 :=
  win 8320 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u4106 : ¬P 16550985998 72491201 :=
  win 128 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u4107 : ¬P 16550723855 72622304 :=
  win 64 (j 1 z o) (by decide +kernel)
private theorem u4108 : ¬P 16550985999 72491232 :=
  win 64 (j 1 z o) (by decide +kernel)
private theorem u4109 : ¬P 14227079432 2323652740 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem u4110 : ¬P 14235468040 2319720580 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem u4111 : ¬P 14227079560 2323656772 :=
  win 4164 (j 3 z (j 7 z o)) (by decide +kernel)
private theorem u4112 : ¬P 16374563080 243277956 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem u4113 : ¬P 16408117512 210772100 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem u4114 : ¬P 16508780808 113254532 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem u4115 : ¬P 16542335240 80748676 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem u4116 : ¬P 16374563208 243281988 :=
  win 4164 (j 3 z (j 7 z o)) (by decide +kernel)
private theorem u4117 : ¬P 16508780936 113258564 :=
  win 4164 (j 3 z (j 7 z o)) (by decide +kernel)
private theorem u4118 : ¬P 16408117640 210776132 :=
  win 4164 (j 3 z (j 7 z o)) (by decide +kernel)
private theorem u4119 : ¬P 16542335368 80752708 :=
  win 4164 (j 3 z (j 7 z o)) (by decide +kernel)
private theorem u4120 : ¬P 16408125704 211030148 :=
  win 266244 (j 3 z (j 13 z o)) (by decide +kernel)
private theorem u4121 : ¬P 16408125832 211030084 :=
  win 266308 (j 3 z (j 7 z (j 13 z o))) (by decide +kernel)
private theorem u4122 : ¬P 16550732174 72618049 :=
  win 1 (j 1 (j 26 (j 20 (j 12 (j 6 (j 18 (j 22 (r u4109) z) (j 22 z (r u4110))) z) (j 18 (j 6 z (j 22 (r u4111) z)) (j 6 (j 22 (r u3752) (r u3772)) (j 22 (r u3755) (r u3773))))) z) (j 12 (j 6 (j 22 (j 18 (j 20 (r u4112) (r u4113)) z) (j 18 (j 20 (r u4114) (r u4115)) (j 20 (r u4003) (r u4012)))) z) (j 18 (j 6 z (j 20 (j 22 (r u4116) (r u4117)) (j 22 (r u4118) (r u4119)))) (j 22 (j 6 (j 20 (r u3753) (r u4120)) (j 20 (r u3756) (r u4121))) (j 6 (j 20 (r u3891) (r u4016)) (j 20 (r u3893) (r u4018))))))) o) (by decide +kernel)
private theorem u4123 : ¬P 14227079436 2323652738 :=
  win 8322 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u4124 : ¬P 14227079564 2323656770 :=
  win 142606336 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u4125 : ¬P 16374563084 243277954 :=
  win 8322 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u4126 : ¬P 16508780812 113254530 :=
  win 8322 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u4127 : ¬P 16408117516 210772098 :=
  win 8322 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u4128 : ¬P 16542335244 80748674 :=
  win 8322 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u4129 : ¬P 16374563212 243281986 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem u4130 : ¬P 16508780940 113258562 :=
  win 8194 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u4131 : ¬P 16408117644 210776130 :=
  win 142606336 (j 32 z (j 28 z o)) (by decide +kernel)
private theorem u4132 : ¬P 16542335372 80752706 :=
  win 8194 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u4133 : ¬P 16550994318 72486977 :=
  win 131073 (j 18 (j 26 (j 20 (j 22 (j 1 (j 6 (j 12 (r u4109) z) (j 12 z (r u4111))) (j 6 (j 12 (r u4123) z) (j 12 z (r u4124)))) z) z) (j 1 (j 6 (j 12 (j 20 (j 22 (r u4112) (r u4114)) (j 22 (r u4113) (r u4115))) z) (j 12 z (j 20 (j 22 (r u4116) (r u4117)) (j 22 (r u4118) (r u4119))))) (j 6 (j 12 (j 20 (j 22 (r u4125) (r u4126)) (j 22 (r u4127) (r u4128))) z) (j 12 z (j 20 (j 22 (r u4129) (r u4130)) (j 22 (r u4131) (r u4132))))))) (j 1 (j 26 (j 20 (j 12 (j 22 z (j 6 (r u4110) z)) (j 6 (j 22 (r u3752) (r u3772)) (j 22 (r u3755) (r u3773)))) z) (j 12 (j 22 z (j 6 (j 20 (r u4003) (r u4012)) z)) (j 22 (j 6 (j 20 (r u3753) (r u4120)) (j 20 (r u3756) (r u4121))) (j 6 (j 20 (r u3891) (r u4016)) (j 20 (r u3893) (r u4018)))))) o)) (by decide +kernel)
private theorem u4134 : ¬P 13958643724 2583691650 :=
  win 130 (j 2 z o) (by decide +kernel)
private theorem u4135 : ¬P 14227079180 2323644802 :=
  win 130 (j 2 z o) (by decide +kernel)
private theorem u4136 : ¬P 13958643980 2583699586 :=
  win 8322 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u4137 : ¬P 13958643852 2583695682 :=
  win 4416 (j 3 z (j 7 z o)) (by decide +kernel)
private theorem u4138 : ¬P 14227079308 2323648834 :=
  win 4416 (j 3 z (j 7 z o)) (by decide +kernel)
private theorem u4139 : ¬P 13958644108 2583703618 :=
  win 268435456 (j 33 z o) (by decide +kernel)
private theorem u4140 : ¬P 16106127372 503316866 :=
  win 130 (j 2 z o) (by decide +kernel)
private theorem u4141 : ¬P 16374562828 243270018 :=
  win 130 (j 2 z o) (by decide +kernel)
private theorem u4142 : ¬P 16240345100 373293442 :=
  win 130 (j 2 z o) (by decide +kernel)
private theorem u4143 : ¬P 16508780556 113246594 :=
  win 130 (j 2 z o) (by decide +kernel)
private theorem u4144 : ¬P 16139681804 470811010 :=
  win 130 (j 2 z o) (by decide +kernel)
private theorem u4145 : ¬P 16408117260 210764162 :=
  win 130 (j 2 z o) (by decide +kernel)
private theorem u4146 : ¬P 16273899532 340787586 :=
  win 130 (j 2 z o) (by decide +kernel)
private theorem u4147 : ¬P 16542334988 80740738 :=
  win 130 (j 2 z o) (by decide +kernel)
private theorem u4148 : ¬P 16106127628 503324802 :=
  win 8322 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u4149 : ¬P 16240345356 373301378 :=
  win 8322 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u4150 : ¬P 16139682060 470818946 :=
  win 8322 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u4151 : ¬P 16273899788 340795522 :=
  win 8322 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u4152 : ¬P 16106127500 503320898 :=
  win 4416 (j 3 z (j 7 z o)) (by decide +kernel)
private theorem u4153 : ¬P 16374562956 243274050 :=
  win 4416 (j 3 z (j 7 z o)) (by decide +kernel)
private theorem u4154 : ¬P 16240345228 373297474 :=
  win 4416 (j 3 z (j 7 z o)) (by decide +kernel)
private theorem u4155 : ¬P 16508780684 113250626 :=
  win 4416 (j 3 z (j 7 z o)) (by decide +kernel)
private theorem u4156 : ¬P 16139681932 470815042 :=
  win 4416 (j 3 z (j 7 z o)) (by decide +kernel)
private theorem u4157 : ¬P 16408117388 210768194 :=
  win 4416 (j 3 z (j 7 z o)) (by decide +kernel)
private theorem u4158 : ¬P 16273899660 340791618 :=
  win 4416 (j 3 z (j 7 z o)) (by decide +kernel)
private theorem u4159 : ¬P 16542335116 80744770 :=
  win 4416 (j 3 z (j 7 z o)) (by decide +kernel)
private theorem u4160 : ¬P 16106127756 503328834 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem u4161 : ¬P 16240345484 373305410 :=
  win 8194 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u4162 : ¬P 16139682188 470822978 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem u4163 : ¬P 16273899916 340799554 :=
  win 8194 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u4164 : ¬P 13958643726 2583691713 :=
  win 321 (j 1 z (j 3 z o)) (by decide +kernel)
private theorem u4165 : ¬P 14227079182 2323644865 :=
  win 321 (j 1 z (j 3 z o)) (by decide +kernel)
private theorem u4166 : ¬P 13958643854 2583695681 :=
  win 4417 (j 1 z (j 3 z (j 7 z o))) (by decide +kernel)
private theorem u4167 : ¬P 14227079310 2323648833 :=
  win 4417 (j 1 z (j 3 z (j 7 z o))) (by decide +kernel)
private theorem u4168 : ¬P 16106127374 503316929 :=
  win 321 (j 1 z (j 3 z o)) (by decide +kernel)
private theorem u4169 : ¬P 16374562830 243270081 :=
  win 321 (j 1 z (j 3 z o)) (by decide +kernel)
private theorem u4170 : ¬P 16240345102 373293505 :=
  win 321 (j 1 z (j 3 z o)) (by decide +kernel)
private theorem u4171 : ¬P 16508780558 113246657 :=
  win 321 (j 1 z (j 3 z o)) (by decide +kernel)
private theorem u4172 : ¬P 16139681806 470811073 :=
  win 321 (j 1 z (j 3 z o)) (by decide +kernel)
private theorem u4173 : ¬P 16408117262 210764225 :=
  win 321 (j 1 z (j 3 z o)) (by decide +kernel)
private theorem u4174 : ¬P 16273899534 340787649 :=
  win 321 (j 1 z (j 3 z o)) (by decide +kernel)
private theorem u4175 : ¬P 16542334990 80740801 :=
  win 321 (j 1 z (j 3 z o)) (by decide +kernel)
private theorem u4176 : ¬P 16106127502 503320897 :=
  win 4417 (j 1 z (j 3 z (j 7 z o))) (by decide +kernel)
private theorem u4177 : ¬P 16374562958 243274049 :=
  win 4417 (j 1 z (j 3 z (j 7 z o))) (by decide +kernel)
private theorem u4178 : ¬P 16240345230 373297473 :=
  win 4417 (j 1 z (j 3 z (j 7 z o))) (by decide +kernel)
private theorem u4179 : ¬P 16508780686 113250625 :=
  win 4417 (j 1 z (j 3 z (j 7 z o))) (by decide +kernel)
private theorem u4180 : ¬P 16139681934 470815041 :=
  win 4417 (j 1 z (j 3 z (j 7 z o))) (by decide +kernel)
private theorem u4181 : ¬P 16408117390 210768193 :=
  win 4417 (j 1 z (j 3 z (j 7 z o))) (by decide +kernel)
private theorem u4182 : ¬P 16273899662 340791617 :=
  win 4417 (j 1 z (j 3 z (j 7 z o))) (by decide +kernel)
private theorem u4183 : ¬P 16542335118 80744769 :=
  win 4417 (j 1 z (j 3 z (j 7 z o))) (by decide +kernel)
private theorem u4184 : ¬P 13958643982 2583699649 :=
  win 268435456 (j 33 z o) (by decide +kernel)
private theorem u4185 : ¬P 13958644110 2583703617 :=
  win 268435456 (j 33 z o) (by decide +kernel)
private theorem u4186 : ¬P 16106127630 503324865 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem u4187 : ¬P 16240345358 373301441 :=
  win 8320 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u4188 : ¬P 16139682062 470819009 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem u4189 : ¬P 16273899790 340795585 :=
  win 8320 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u4190 : ¬P 16106127758 503328833 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem u4191 : ¬P 16240345486 373305409 :=
  win 339738624 (j 31 z (j 27 z (j 33 z o))) (by decide +kernel)
private theorem u4192 : ¬P 16139682190 470822977 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem u4193 : ¬P 16273899918 340799553 :=
  win 340787200 (j 31 z (j 25 z (j 27 z (j 33 z o)))) (by decide +kernel)
private theorem u4194 : ¬P 16550732175 72618080 :=
  win 262176 (j 0 (j 26 (j 20 (j 22 (j 6 (j 12 (j 13 (j 23 (r u4134) (r u4135)) (j 23 (r u4136) (r u4123))) z) (j 12 z (j 13 (j 23 (r u4137) (r u4138)) (j 23 (r u4139) (r u4124))))) z) z) (j 6 (j 12 (j 13 (j 20 (j 22 (j 23 (r u4140) (r u4141)) (j 23 (r u4142) (r u4143))) (j 22 (j 23 (r u4144) (r u4145)) (j 23 (r u4146) (r u4147)))) (j 20 (j 22 (j 23 (r u4148) (r u4125)) (j 23 (r u4149) (r u4126))) (j 22 (j 23 (r u4150) (r u4127)) (j 23 (r u4151) (r u4128))))) z) (j 12 z (j 13 (j 20 (j 22 (j 23 (r u4152) (r u4153)) (j 23 (r u4154) (r u4155))) (j 22 (j 23 (r u4156) (r u4157)) (j 23 (r u4158) (r u4159)))) (j 20 (j 22 (j 23 (r u4160) (r u4129)) (j 23 (r u4161) (r u4130))) (j 22 (j 23 (r u4162) (r u4131)) (j 23 (r u4163) (r u4132)))))))) (j 13 (j 6 z (j 26 (j 20 (j 22 (j 12 (j 23 (r u4164) (r u4165)) (j 23 (r u4166) (r u4167))) z) z) (j 12 (j 20 (j 22 (j 23 (r u4168) (r u4169)) (j 23 (r u4170) (r u4171))) (j 22 (j 23 (r u4172) (r u4173)) (j 23 (r u4174) (r u4175)))) (j 20 (j 22 (j 23 (r u4176) (r u4177)) (j 23 (r u4178) (r u4179))) (j 22 (j 23 (r u4180) (r u4181)) (j 23 (r u4182) (r u4183))))))) (j 23 (j 6 z (j 26 (j 20 (j 22 (j 12 (r u4184) (r u4185)) z) z) (j 12 (j 20 (j 22 (r u4186) (r u4187)) (j 22 (r u4188) (r u4189))) (j 20 (j 22 (r u4190) (r u4191)) (j 22 (r u4192) (r u4193)))))) o))) (by decide +kernel)
private theorem u4195 : ¬P 15443427597 1145315490 :=
  win 8320 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u4196 : ¬P 15443689741 1145184418 :=
  win 128 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u4197 : ¬P 15443435789 1145311394 :=
  win 128 (j 8 z (j 2 z o)) (by decide +kernel)
private theorem u4198 : ¬P 15443697933 1145180322 :=
  win 128 (j 8 z (j 2 z o)) (by decide +kernel)
private theorem u4199 : ¬P 15443427598 1145315521 :=
  win 8320 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u4200 : ¬P 15443689742 1145184449 :=
  win 128 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u4201 : ¬P 15443427599 1145315552 :=
  win 64 (j 1 z o) (by decide +kernel)
private theorem u4202 : ¬P 15443689743 1145184480 :=
  win 64 (j 1 z o) (by decide +kernel)
private theorem u4203 : ¬P 8858370316 4437581954 :=
  win 142614658 (j 2 z (j 8 z (j 28 z o))) (by decide +kernel)
private theorem u4204 : ¬P 8992588044 4374667394 :=
  win 4366278786 (j 2 z (j 8 z (j 27 z (j 33 z o)))) (by decide +kernel)
private theorem u4205 : ¬P 8858378508 4437840002 :=
  win 142606336 (j 28 z o) (by decide +kernel)
private theorem u4206 : ¬P 8866758924 4433649794 :=
  win 4299432066 (j 2 z (j 8 z (j 23 z (j 33 z o)))) (by decide +kernel)
private theorem u4207 : ¬P 9000976652 4366540930 :=
  win 4366540930 (j 2 z (j 8 z (j 23 z (j 27 z (j 33 z o))))) (by decide +kernel)
private theorem u4208 : ¬P 8866767116 4433645698 :=
  win 134217728 (j 28 z o) (by decide +kernel)
private theorem u4209 : ¬P 9000984844 4366536834 :=
  win 130 (j 8 z (j 2 z o)) (by decide +kernel)
private theorem u4210 : ¬P 8858370318 4437582017 :=
  win 142606336 (j 28 z o) (by decide +kernel)
private theorem u4211 : ¬P 8992588046 4374667457 :=
  win 4366270464 (j 27 z (j 33 z o)) (by decide +kernel)
private theorem u4212 : ¬P 8866758926 4433649857 :=
  win 4299423744 (j 23 z (j 33 z o)) (by decide +kernel)
private theorem u4213 : ¬P 9000976654 4366540993 :=
  win 4366532608 (j 23 z (j 27 z (j 33 z o))) (by decide +kernel)
private theorem u4214 : ¬P 8858370444 4437585986 :=
  win 142606336 (j 28 z o) (by decide +kernel)
private theorem u4215 : ¬P 8992588172 4374671426 :=
  win 4366270464 (j 27 z (j 33 z o)) (by decide +kernel)
private theorem u4216 : ¬P 8858370446 4437585985 :=
  win 142606336 (j 28 z o) (by decide +kernel)
private theorem u4217 : ¬P 8992588174 4374671425 :=
  win 4366270464 (j 27 z (j 33 z o)) (by decide +kernel)
private theorem u4218 : ¬P 8858378636 4437839938 :=
  win 142606336 (j 28 z o) (by decide +kernel)
private theorem u4219 : ¬P 8858378638 4437839937 :=
  win 142606336 (j 28 z o) (by decide +kernel)
private theorem u4220 : ¬P 8866767244 4433645634 :=
  win 134217728 (j 28 z o) (by decide +kernel)
private theorem u4221 : ¬P 9000984972 4366536770 :=
  win 4366270464 (j 23 z (j 27 z (j 33 z o))) (by decide +kernel)
private theorem u4222 : ¬P 8866767246 4433645633 :=
  win 134217728 (j 28 z o) (by decide +kernel)
private theorem u4223 : ¬P 9000984974 4366536769 :=
  win 4366270464 (j 23 z (j 27 z (j 33 z o))) (by decide +kernel)
private theorem u4224 : ¬P 15443435918 1145311297 :=
  win 1073741824 (j 31 (j 6 (j 0 (j 18 (j 12 (j 22 (j 26 (r u4203) z) (j 26 z (r u4204))) z) (j 22 (j 12 z (j 26 (r u4205) z)) (j 12 (j 26 (r u4206) (r u4207)) (j 26 (r u4208) (r u4209))))) z) (j 12 (j 0 z (j 22 (j 18 (j 26 (r u4210) z) z) (j 18 (j 26 z (r u4211)) (j 26 (r u4212) (r u4213))))) (j 18 (j 0 (j 22 (j 26 (r u4214) z) (j 26 z (r u4215))) (j 22 (j 26 (r u4216) z) (j 26 z (r u4217)))) (j 22 (j 26 (j 0 (r u4218) (r u4219)) z) (j 0 (j 26 (r u4220) (r u4221)) (j 26 (r u4222) (r u4223))))))) o) (by decide +kernel)
private theorem u4225 : ¬P 8858370312 4437581956 :=
  win 142614656 (j 8 z (j 28 z o)) (by decide +kernel)
private theorem u4226 : ¬P 13153337608 2290098308 :=
  win 2290098304 (j 8 z (j 28 z (j 32 z o))) (by decide +kernel)
private theorem u4227 : ¬P 8992588040 4374667396 :=
  win 4366278784 (j 8 z (j 27 z (j 33 z o))) (by decide +kernel)
private theorem u4228 : ¬P 13287555336 2227183748 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem u4229 : ¬P 8858370440 4437585988 :=
  win 142610500 (j 3 z (j 7 z (j 28 z o))) (by decide +kernel)
private theorem u4230 : ¬P 13153337736 2290102340 :=
  win 2290094148 (j 3 z (j 7 z (j 28 z (j 32 z o)))) (by decide +kernel)
private theorem u4231 : ¬P 8992588168 4374671428 :=
  win 4366274628 (j 3 z (j 7 z (j 27 z (j 33 z o)))) (by decide +kernel)
private theorem u4232 : ¬P 13287555464 2227187780 :=
  win 4164 (j 3 z (j 7 z o)) (by decide +kernel)
private theorem u4233 : ¬P 13153337612 2290098306 :=
  win 2290098306 (j 2 z (j 8 z (j 28 z (j 32 z o)))) (by decide +kernel)
private theorem u4234 : ¬P 13287555340 2227183746 :=
  win 8322 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u4235 : ¬P 13153337740 2290102338 :=
  win 2290089984 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u4236 : ¬P 13287555468 2227187778 :=
  win 2155872256 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u4237 : ¬P 8866758920 4433649796 :=
  win 4299432064 (j 8 z (j 23 z (j 33 z o))) (by decide +kernel)
private theorem u4238 : ¬P 13161726216 2286166148 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem u4239 : ¬P 9000976648 4366540932 :=
  win 4366540928 (j 8 z (j 23 z (j 27 z (j 33 z o)))) (by decide +kernel)
private theorem u4240 : ¬P 13295943944 2219057284 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem u4241 : ¬P 13161734408 2286162052 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem u4242 : ¬P 13295952136 2219053188 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem u4243 : ¬P 13161734536 2286161988 :=
  win 2281701376 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u4244 : ¬P 13295952264 2219053124 :=
  win 4164 (j 3 z (j 7 z (j 13 z o))) (by decide +kernel)
private theorem u4245 : ¬P 15443698062 1145180225 :=
  win 1073872897 (j 18 (j 1 (j 6 (j 12 (j 22 (j 26 (j 31 (r u4225) (r u4226)) z) (j 26 z (j 31 (r u4227) (r u4228)))) z) (j 12 z (j 22 (j 26 (j 31 (r u4229) (r u4230)) z) (j 26 z (j 31 (r u4231) (r u4232)))))) (j 6 (j 12 (j 22 (j 26 (j 31 (r u4203) (r u4233)) z) (j 26 z (j 31 (r u4204) (r u4234)))) z) (j 12 z (j 22 (j 26 (j 31 (r u4214) (r u4235)) z) (j 26 z (j 31 (r u4215) (r u4236))))))) (j 1 (j 12 (j 22 z (j 6 (j 26 (j 31 (r u4237) (r u4238)) (j 31 (r u4239) (r u4240))) z)) (j 22 (j 26 (j 6 (j 31 (r u3803) (r u3825)) (j 31 (r u3804) (r u3826))) z) (j 6 (j 26 (j 31 (r u3805) (r u4241)) (j 31 (r u3806) (r u4242))) (j 26 (j 31 (r u3807) (r u4243)) (j 31 (r u3808) (r u4244)))))) (j 31 (j 12 (j 22 z (j 6 (j 26 (r u4206) (r u4207)) z)) (j 22 (j 26 (j 6 (r u4205) (r u4218)) z) (j 6 (j 26 (r u4208) (r u4209)) (j 26 (r u4220) (r u4221))))) o))) (by decide +kernel)
private theorem u4246 : ¬P 8858370317 4437581986 :=
  win 142606336 (j 28 z o) (by decide +kernel)
private theorem u4247 : ¬P 8992588045 4374667426 :=
  win 4366270464 (j 27 z (j 33 z o)) (by decide +kernel)
private theorem u4248 : ¬P 8858378509 4437840034 :=
  win 142606336 (j 28 z o) (by decide +kernel)
private theorem u4249 : ¬P 8866758925 4433649826 :=
  win 4299423744 (j 23 z (j 33 z o)) (by decide +kernel)
private theorem u4250 : ¬P 9000976653 4366540962 :=
  win 4366532608 (j 23 z (j 27 z (j 33 z o))) (by decide +kernel)
private theorem u4251 : ¬P 8866767117 4433645730 :=
  win 134217728 (j 28 z o) (by decide +kernel)
private theorem u4252 : ¬P 9000984845 4366536866 :=
  win 4366270464 (j 23 z (j 27 z (j 33 z o))) (by decide +kernel)
private theorem u4253 : ¬P 8858370319 4437582048 :=
  win 142606336 (j 28 z o) (by decide +kernel)
private theorem u4254 : ¬P 8992588047 4374667488 :=
  win 4366270464 (j 27 z (j 33 z o)) (by decide +kernel)
private theorem u4255 : ¬P 8866758927 4433649888 :=
  win 4299423744 (j 23 z (j 33 z o)) (by decide +kernel)
private theorem u4256 : ¬P 9000976655 4366541024 :=
  win 4366532608 (j 23 z (j 27 z (j 33 z o))) (by decide +kernel)
private theorem u4257 : ¬P 8858370447 4437586016 :=
  win 142606336 (j 28 z o) (by decide +kernel)
private theorem u4258 : ¬P 8992588175 4374671456 :=
  win 4366270464 (j 27 z (j 33 z o)) (by decide +kernel)
private theorem u4259 : ¬P 8858378639 4437839968 :=
  win 142606336 (j 28 z o) (by decide +kernel)
private theorem u4260 : ¬P 8866767247 4433645664 :=
  win 134217728 (j 28 z o) (by decide +kernel)
private theorem u4261 : ¬P 9000984975 4366536800 :=
  win 4366270464 (j 23 z (j 27 z (j 33 z o))) (by decide +kernel)
private theorem u4262 : ¬P 15443435919 1145311328 :=
  win 1073741824 (j 31 (j 6 (j 5 z (j 18 (j 12 (j 22 (j 26 (r u4246) z) (j 26 z (r u4247))) z) (j 22 (j 12 z (j 26 (r u4248) z)) (j 12 (j 26 (r u4249) (r u4250)) (j 26 (r u4251) (r u4252)))))) (j 12 (j 22 (j 18 (j 26 (j 5 (r u4210) (r u4253)) z) z) (j 5 (j 18 (j 26 z (r u4211)) (j 26 (r u4212) (r u4213))) (j 18 (j 26 z (r u4254)) (j 26 (r u4255) (r u4256))))) (j 18 (j 5 (j 22 (j 26 (r u4216) z) (j 26 z (r u4217))) (j 22 (j 26 (r u4257) z) (j 26 z (r u4258)))) (j 22 (j 26 (j 5 (r u4219) (r u4259)) z) (j 5 (j 26 (r u4222) (r u4223)) (j 26 (r u4260) (r u4261))))))) o) (by decide +kernel)
private theorem u4263 : ¬P 13153337613 2290098338 :=
  win 2290089984 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u4264 : ¬P 13287555341 2227183778 :=
  win 2155872256 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u4265 : ¬P 13153337614 2290098369 :=
  win 2290089984 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u4266 : ¬P 13287555342 2227183809 :=
  win 2155872256 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u4267 : ¬P 13153337742 2290102337 :=
  win 2290089984 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u4268 : ¬P 13287555470 2227187777 :=
  win 2155872256 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u4269 : ¬P 13153337615 2290098400 :=
  win 2290089984 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u4270 : ¬P 13287555343 2227183840 :=
  win 64 (j 1 z o) (by decide +kernel)
private theorem u4271 : ¬P 13153337743 2290102368 :=
  win 2290089984 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u4272 : ¬P 13287555471 2227187808 :=
  win 2155872256 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u4273 : ¬P 15443698063 1145180256 :=
  win 1073872896 (j 18 (j 6 (j 5 z (j 12 (j 22 (j 26 (j 31 (r u4246) (r u4263)) z) (j 26 z (j 31 (r u4247) (r u4264)))) z)) (j 5 (j 12 (j 22 (j 26 (j 31 (r u4210) (r u4265)) z) (j 26 z (j 31 (r u4211) (r u4266)))) (j 22 (j 26 (j 31 (r u4216) (r u4267)) z) (j 26 z (j 31 (r u4217) (r u4268))))) (j 12 (j 22 (j 26 (j 31 (r u4253) (r u4269)) z) (j 26 z (j 31 (r u4254) (r u4270)))) (j 22 (j 26 (j 31 (r u4257) (r u4271)) z) (j 26 z (j 31 (r u4258) (r u4272))))))) (j 31 (j 6 (j 5 z (j 22 (j 12 z (j 26 (r u4248) z)) (j 12 (j 26 (r u4249) (r u4250)) (j 26 (r u4251) (r u4252))))) (j 12 (j 22 z (j 5 (j 26 (r u4212) (r u4213)) (j 26 (r u4255) (r u4256)))) (j 22 (j 26 (j 5 (r u4219) (r u4259)) z) (j 5 (j 26 (r u4222) (r u4223)) (j 26 (r u4260) (r u4261)))))) o)) (by decide +kernel)
private theorem u4274 : ¬P 16550994319 72487008 :=
  win 1048576 (j 25 (j 26 z (j 6 (j 5 z (j 22 (j 12 (j 17 z (r u4023)) (j 17 (r u4026) (r u4029))) (j 12 (j 17 (r u4195) (r u4196)) (j 17 (r u4197) (r u4198))))) (j 12 (j 22 (j 17 z (j 5 (r u4032) (r u4035))) (j 5 (j 17 (r u4199) (r u4200)) (j 17 (r u4201) (r u4202)))) (j 22 (j 5 (j 17 (r u4038) (r u4041)) (j 17 (r u4044) (r u4047))) (j 5 (j 17 (r u4224) (r u4245)) (j 17 (r u4262) (r u4273))))))) o) (by decide +kernel)
private theorem u4275 : ¬P 16617832717 7610530 :=
  win 8320 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u4276 : ¬P 16618881293 6594722 :=
  win 8320 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u4277 : ¬P 16617840909 7606434 :=
  win 128 (j 8 z (j 2 z o)) (by decide +kernel)
private theorem u4278 : ¬P 16618889485 6590626 :=
  win 128 (j 8 z (j 2 z o)) (by decide +kernel)
private theorem u4279 : ¬P 16617832718 7610561 :=
  win 8320 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u4280 : ¬P 16618881294 6594753 :=
  win 8320 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u4281 : ¬P 16617832719 7610592 :=
  win 64 (j 1 z o) (by decide +kernel)
private theorem u4282 : ¬P 16618881295 6594784 :=
  win 64 (j 1 z o) (by decide +kernel)
private theorem u4283 : ¬P 14235468044 2319720578 :=
  win 8322 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u4284 : ¬P 14227087628 2323910786 :=
  win 142606336 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u4285 : ¬P 14235476236 2319716482 :=
  win 130 (j 8 z (j 2 z o)) (by decide +kernel)
private theorem u4286 : ¬P 14227079438 2323652801 :=
  win 142606336 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u4287 : ¬P 14227079566 2323656769 :=
  win 142606336 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u4288 : ¬P 14227087756 2323910722 :=
  win 142606336 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u4289 : ¬P 14235476364 2319716418 :=
  win 134217728 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u4290 : ¬P 16617841038 7606337 :=
  win 2097152 (j 26 (j 20 (j 6 (j 0 (j 18 (j 12 (j 22 (r u4123) z) z) (j 12 (j 22 z (r u4283)) (j 22 (r u4284) (r u4285)))) z) (j 12 (j 0 z (j 18 (j 22 (r u4286) z) (j 22 z (r u4054)))) (j 18 (j 22 (j 0 (r u4124) (r u4287)) z) (j 0 (j 22 (r u4288) (r u4289)) (j 22 (r u4039) (r u4058)))))) z) o) (by decide +kernel)
private theorem u4291 : ¬P 16475226376 145760388 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem u4292 : ¬P 16476274952 144744580 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem u4293 : ¬P 16609444104 15736964 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem u4294 : ¬P 16610492680 14721156 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem u4295 : ¬P 16618881288 6594692 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem u4296 : ¬P 16475226504 145764420 :=
  win 4164 (j 3 z (j 7 z o)) (by decide +kernel)
private theorem u4297 : ¬P 16609444232 15740996 :=
  win 4164 (j 3 z (j 7 z o)) (by decide +kernel)
private theorem u4298 : ¬P 16476275080 144748612 :=
  win 4164 (j 3 z (j 7 z o)) (by decide +kernel)
private theorem u4299 : ¬P 16610492808 14725188 :=
  win 4164 (j 3 z (j 7 z o)) (by decide +kernel)
private theorem u4300 : ¬P 16475234568 146018436 :=
  win 266244 (j 3 z (j 13 z o)) (by decide +kernel)
private theorem u4301 : ¬P 16476283144 145002628 :=
  win 266244 (j 3 z (j 13 z o)) (by decide +kernel)
private theorem u4302 : ¬P 16475234696 146018372 :=
  win 266308 (j 3 z (j 7 z (j 13 z o))) (by decide +kernel)
private theorem u4303 : ¬P 16476283272 145002564 :=
  win 266308 (j 3 z (j 7 z (j 13 z o))) (by decide +kernel)
private theorem u4304 : ¬P 16618889480 6590596 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem u4305 : ¬P 16618889608 6590532 :=
  win 4164 (j 3 z (j 7 z (j 13 z o))) (by decide +kernel)
private theorem u4306 : ¬P 16618889614 6590529 :=
  win 1 (j 1 (j 12 (j 6 (j 21 (j 15 (j 22 (j 18 (r u4113) z) (j 18 (r u4115) (r u4012))) z) (j 22 (j 18 (j 15 (r u4291) (r u4292)) z) (j 15 (j 18 (r u4293) (r u4013)) (j 18 (r u4294) (r u4295))))) z) (j 18 (j 6 z (j 21 (j 15 (j 22 (r u4118) (r u4119)) z) (j 15 (j 22 (r u4296) (r u4297)) (j 22 (r u4298) (r u4299))))) (j 21 (j 15 (j 22 (j 6 (r u4120) (r u4121)) (j 6 (r u4016) (r u4018))) z) (j 22 (j 6 (j 15 (r u4300) (r u4301)) (j 15 (r u4302) (r u4303))) (j 6 (j 15 (r u4017) (r u4304)) (j 15 (r u4019) (r u4305))))))) o) (by decide +kernel)
private theorem u4307 : ¬P 14227079437 2323652770 :=
  win 142606336 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u4308 : ¬P 14227079439 2323652832 :=
  win 64 (j 1 z o) (by decide +kernel)
private theorem u4309 : ¬P 14227079567 2323656800 :=
  win 142606336 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u4310 : ¬P 16617841039 7606368 :=
  win 2097152 (j 26 (j 20 (j 6 (j 5 z (j 18 (j 12 (j 22 (r u4307) z) z) (j 12 (j 22 z (r u4050)) (j 22 (r u4027) (r u4052))))) (j 12 (j 5 (j 18 (j 22 (r u4286) z) (j 22 z (r u4054))) (j 18 (j 22 (r u4308) z) (j 22 z (r u4056)))) (j 18 (j 22 (j 5 (r u4287) (r u4309)) z) (j 5 (j 22 (r u4039) (r u4058)) (j 22 (r u4045) (r u4060)))))) z) o) (by decide +kernel)
private theorem u4311 : ¬P 11811160076 4664066434 :=
  win 130 (j 2 z o) (by decide +kernel)
private theorem u4312 : ¬P 11844714508 4631560578 :=
  win 130 (j 2 z o) (by decide +kernel)
private theorem u4313 : ¬P 11811160332 4664074370 :=
  win 8322 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u4314 : ¬P 11844714764 4631568514 :=
  win 8322 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u4315 : ¬P 11811160204 4664070466 :=
  win 4416 (j 3 z (j 7 z o)) (by decide +kernel)
private theorem u4316 : ¬P 11844714636 4631564610 :=
  win 4416 (j 3 z (j 7 z o)) (by decide +kernel)
private theorem u4317 : ¬P 11811160460 4664078402 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem u4318 : ¬P 11844714892 4631572546 :=
  win 68157440 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u4319 : ¬P 11811160078 4664066497 :=
  win 321 (j 1 z (j 3 z o)) (by decide +kernel)
private theorem u4320 : ¬P 11844714510 4631560641 :=
  win 321 (j 1 z (j 3 z o)) (by decide +kernel)
private theorem u4321 : ¬P 11811160334 4664074433 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem u4322 : ¬P 11844714766 4631568577 :=
  win 68157440 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u4323 : ¬P 11811160206 4664070465 :=
  win 4417 (j 1 z (j 3 z (j 7 z o))) (by decide +kernel)
private theorem u4324 : ¬P 11844714638 4631564609 :=
  win 4417 (j 1 z (j 3 z (j 7 z o))) (by decide +kernel)
private theorem u4325 : ¬P 11811160462 4664078401 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem u4326 : ¬P 11844714894 4631572545 :=
  win 68157440 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u4327 : ¬P 16173236236 438305154 :=
  win 130 (j 2 z o) (by decide +kernel)
private theorem u4328 : ¬P 16441671692 178258306 :=
  win 130 (j 2 z o) (by decide +kernel)
private theorem u4329 : ¬P 16206790668 405799298 :=
  win 130 (j 2 z o) (by decide +kernel)
private theorem u4330 : ¬P 16475226124 145752450 :=
  win 130 (j 2 z o) (by decide +kernel)
private theorem u4331 : ¬P 16173236492 438313090 :=
  win 8322 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u4332 : ¬P 16441671948 178266242 :=
  win 8322 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u4333 : ¬P 16206790924 405807234 :=
  win 8322 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u4334 : ¬P 16475226380 145760386 :=
  win 8322 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u4335 : ¬P 16173236364 438309186 :=
  win 4416 (j 3 z (j 7 z o)) (by decide +kernel)
private theorem u4336 : ¬P 16441671820 178262338 :=
  win 4416 (j 3 z (j 7 z o)) (by decide +kernel)
private theorem u4337 : ¬P 16206790796 405803330 :=
  win 4416 (j 3 z (j 7 z o)) (by decide +kernel)
private theorem u4338 : ¬P 16475226252 145756482 :=
  win 4416 (j 3 z (j 7 z o)) (by decide +kernel)
private theorem u4339 : ¬P 16173236620 438317122 :=
  win 8194 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u4340 : ¬P 16441672076 178270274 :=
  win 8194 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u4341 : ¬P 16206791052 405811266 :=
  win 8194 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u4342 : ¬P 16475226508 145764418 :=
  win 8194 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u4343 : ¬P 16173236238 438305217 :=
  win 321 (j 1 z (j 3 z o)) (by decide +kernel)
private theorem u4344 : ¬P 16441671694 178258369 :=
  win 321 (j 1 z (j 3 z o)) (by decide +kernel)
private theorem u4345 : ¬P 16206790670 405799361 :=
  win 321 (j 1 z (j 3 z o)) (by decide +kernel)
private theorem u4346 : ¬P 16475226126 145752513 :=
  win 321 (j 1 z (j 3 z o)) (by decide +kernel)
private theorem u4347 : ¬P 16173236366 438309185 :=
  win 4417 (j 1 z (j 3 z (j 7 z o))) (by decide +kernel)
private theorem u4348 : ¬P 16441671822 178262337 :=
  win 4417 (j 1 z (j 3 z (j 7 z o))) (by decide +kernel)
private theorem u4349 : ¬P 16206790798 405803329 :=
  win 4417 (j 1 z (j 3 z (j 7 z o))) (by decide +kernel)
private theorem u4350 : ¬P 16475226254 145756481 :=
  win 4417 (j 1 z (j 3 z (j 7 z o))) (by decide +kernel)
private theorem u4351 : ¬P 16374563086 243278017 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem u4352 : ¬P 16173236494 438313153 :=
  win 8320 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u4353 : ¬P 16441671950 178266305 :=
  win 8320 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u4354 : ¬P 16374563214 243281985 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem u4355 : ¬P 16173236622 438317121 :=
  win 169869312 (j 32 z (j 26 z (j 30 z o))) (by decide +kernel)
private theorem u4356 : ¬P 16441672078 178270273 :=
  win 178257920 (j 32 z (j 26 z (j 28 z (j 30 z o)))) (by decide +kernel)
private theorem u4357 : ¬P 16206790926 405807297 :=
  win 8320 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u4358 : ¬P 3221225484 4395630978 :=
  win 4362076290 (j 2 z (j 31 z o)) (by decide +kernel)
private theorem u4359 : ¬P 3288334348 4464836994 :=
  win 169869442 (j 2 z (j 26 z (j 30 z o))) (by decide +kernel)
private theorem u4360 : ¬P 3254779916 4363125122 :=
  win 4363124866 (j 2 z (j 25 z (j 31 z o))) (by decide +kernel)
private theorem u4361 : ¬P 3321888780 4432331138 :=
  win 130 (j 2 z o) (by decide +kernel)
private theorem u4362 : ¬P 3221225740 4395638914 :=
  win 4362084482 (j 2 z (j 8 z (j 31 z o))) (by decide +kernel)
private theorem u4363 : ¬P 3288334604 4464844930 :=
  win 169877634 (j 2 z (j 8 z (j 26 z (j 30 z o)))) (by decide +kernel)
private theorem u4364 : ¬P 3254780172 4363133058 :=
  win 4363133058 (j 2 z (j 8 z (j 25 z (j 31 z o)))) (by decide +kernel)
private theorem u4365 : ¬P 3321889036 4432339074 :=
  win 8322 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u4366 : ¬P 3221225612 4395635010 :=
  win 4362080576 (j 3 z (j 7 z (j 31 z o))) (by decide +kernel)
private theorem u4367 : ¬P 3288334476 4464841026 :=
  win 169873728 (j 3 z (j 7 z (j 26 z (j 30 z o)))) (by decide +kernel)
private theorem u4368 : ¬P 3254780044 4363129154 :=
  win 4363129152 (j 3 z (j 7 z (j 25 z (j 31 z o)))) (by decide +kernel)
private theorem u4369 : ¬P 3321888908 4432335170 :=
  win 4416 (j 3 z (j 7 z o)) (by decide +kernel)
private theorem u4370 : ¬P 3221225868 4395642946 :=
  win 4362076160 (j 31 z o) (by decide +kernel)
private theorem u4371 : ¬P 3288334732 4464848962 :=
  win 169869312 (j 26 z (j 30 z o)) (by decide +kernel)
private theorem u4372 : ¬P 3254780300 4363137090 :=
  win 4363124736 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u4373 : ¬P 3321889164 4432343106 :=
  win 4296015872 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u4374 : ¬P 3221225486 4395631041 :=
  win 4362076481 (j 1 z (j 3 z (j 31 z o))) (by decide +kernel)
private theorem u4375 : ¬P 3288334350 4464837057 :=
  win 169869633 (j 1 z (j 3 z (j 26 z (j 30 z o)))) (by decide +kernel)
private theorem u4376 : ¬P 3254779918 4363125185 :=
  win 4363125057 (j 1 z (j 3 z (j 25 z (j 31 z o)))) (by decide +kernel)
private theorem u4377 : ¬P 3321888782 4432331201 :=
  win 321 (j 1 z (j 3 z o)) (by decide +kernel)
private theorem u4378 : ¬P 3221225742 4395638977 :=
  win 4362076160 (j 31 z o) (by decide +kernel)
private theorem u4379 : ¬P 3288334606 4464844993 :=
  win 169869312 (j 26 z (j 30 z o)) (by decide +kernel)
private theorem u4380 : ¬P 3254780174 4363133121 :=
  win 4363124736 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u4381 : ¬P 3321889038 4432339137 :=
  win 4296015872 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u4382 : ¬P 3221225614 4395635009 :=
  win 4362080577 (j 1 z (j 3 z (j 7 z (j 31 z o)))) (by decide +kernel)
private theorem u4383 : ¬P 3288334478 4464841025 :=
  win 169873729 (j 1 z (j 3 z (j 7 z (j 26 z (j 30 z o))))) (by decide +kernel)
private theorem u4384 : ¬P 3254780046 4363129153 :=
  win 4363129153 (j 1 z (j 3 z (j 7 z (j 25 z (j 31 z o))))) (by decide +kernel)
private theorem u4385 : ¬P 3321888910 4432335169 :=
  win 4417 (j 1 z (j 3 z (j 7 z o))) (by decide +kernel)
private theorem u4386 : ¬P 3221225870 4395642945 :=
  win 4362076160 (j 31 z o) (by decide +kernel)
private theorem u4387 : ¬P 3288334734 4464848961 :=
  win 169869312 (j 26 z (j 30 z o)) (by decide +kernel)
private theorem u4388 : ¬P 3254780302 4363137089 :=
  win 4363124736 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u4389 : ¬P 3321889166 4432343105 :=
  win 4296015872 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u4390 : ¬P 16206791054 405811265 :=
  win 268435456 (j 33 (j 6 (j 0 (j 12 (j 13 (j 20 (j 21 (j 27 (r u4358) z) (j 27 z (r u4359))) (j 21 (j 27 (r u4360) z) (j 27 z (r u4361)))) (j 20 (j 21 (j 27 (r u4362) z) (j 27 z (r u4363))) (j 21 (j 27 (r u4364) z) (j 27 z (r u4365))))) z) z) (j 0 (j 12 z (j 13 (j 20 (j 21 (j 27 (r u4366) z) (j 27 z (r u4367))) (j 21 (j 27 (r u4368) z) (j 27 z (r u4369)))) (j 20 (j 21 (j 27 (r u4370) z) (j 27 z (r u4371))) (j 21 (j 27 (r u4372) z) (j 27 z (r u4373)))))) (j 12 (j 13 (j 20 (j 21 (j 27 (r u4374) z) (j 27 z (r u4375))) (j 21 (j 27 (r u4376) z) (j 27 z (r u4377)))) (j 20 (j 21 (j 27 (r u4378) z) (j 27 z (r u4379))) (j 21 (j 27 (r u4380) z) (j 27 z (r u4381))))) (j 13 (j 20 (j 21 (j 27 (r u4382) z) (j 27 z (r u4383))) (j 21 (j 27 (r u4384) z) (j 27 z (r u4385)))) (j 20 (j 21 (j 27 (r u4386) z) (j 27 z (r u4387))) (j 21 (j 27 (r u4388) z) (j 27 z (r u4389)))))))) o) (by decide +kernel)
private theorem u4391 : ¬P 16618889615 6590560 :=
  win 4489248 (j 27 (j 21 (j 23 (j 6 (j 0 (j 12 (j 13 (j 20 (r u4311) (r u4312)) (j 20 (r u4313) (r u4314))) z) z) (j 0 (j 12 z (j 13 (j 20 (r u4315) (r u4316)) (j 20 (r u4317) (r u4318)))) (j 12 (j 13 (j 20 (r u4319) (r u4320)) (j 20 (r u4321) (r u4322))) (j 13 (j 20 (r u4323) (r u4324)) (j 20 (r u4325) (r u4326)))))) z) z) (j 0 (j 6 (j 12 (j 13 (j 20 (j 21 (j 23 (r u4140) (r u4141)) (j 23 (r u4327) (r u4328))) (j 21 (j 23 (r u4144) (r u4145)) (j 23 (r u4329) (r u4330)))) (j 20 (j 21 (j 23 (r u4148) (r u4125)) (j 23 (r u4331) (r u4332))) (j 21 (j 23 (r u4150) (r u4127)) (j 23 (r u4333) (r u4334))))) z) (j 12 z (j 13 (j 20 (j 21 (j 23 (r u4152) (r u4153)) (j 23 (r u4335) (r u4336))) (j 21 (j 23 (r u4156) (r u4157)) (j 23 (r u4337) (r u4338)))) (j 20 (j 21 (j 23 (r u4160) (r u4129)) (j 23 (r u4339) (r u4340))) (j 21 (j 23 (r u4162) (r u4131)) (j 23 (r u4341) (r u4342))))))) (j 13 (j 6 z (j 12 (j 20 (j 21 (j 23 (r u4168) (r u4169)) (j 23 (r u4343) (r u4344))) (j 21 (j 23 (r u4172) (r u4173)) (j 23 (r u4345) (r u4346)))) (j 20 (j 21 (j 23 (r u4176) (r u4177)) (j 23 (r u4347) (r u4348))) (j 21 (j 23 (r u4180) (r u4181)) (j 23 (r u4349) (r u4350)))))) (j 20 (j 6 z (j 12 (j 21 (j 23 (r u4186) (r u4351)) (j 23 (r u4352) (r u4353))) (j 21 (j 23 (r u4190) (r u4354)) (j 23 (r u4355) (r u4356))))) (j 23 (j 6 z (j 12 (j 21 (r u4188) (r u4357)) (j 21 (r u4192) (r u4390)))) o))))) (by decide +kernel)
private theorem u4392 : ¬P 16623337742 2269377 :=
  win 128 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u4393 : ¬P 16623337736 2269316 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem u4394 : ¬P 16623345928 2265220 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem u4395 : ¬P 16623346056 2265156 :=
  win 4164 (j 13 z (j 3 z (j 7 z o))) (by decide +kernel)
private theorem u4396 : ¬P 16623346062 2265153 :=
  win 1 (j 1 (j 21 (j 15 (j 12 (j 6 (j 17 (r u4012) (r u4014)) z) (j 6 (j 17 (r u4016) (r u4020)) (j 17 (r u4018) (r u4021)))) z) (j 12 (j 6 (j 17 (j 15 (r u4013) (r u4295)) (j 15 (r u4015) (r u4393))) z) (j 17 (j 6 (j 15 (r u4017) (r u4304)) (j 15 (r u4019) (r u4305))) (j 6 (j 15 (r u3730) (r u4394)) (j 15 (r u3741) (r u4395)))))) o) (by decide +kernel)
private theorem u4397 : ¬P 16625607087 70720 :=
  win 66560 (j 21 (j 15 (j 6 (j 5 z (j 12 (j 17 (r u4101) (r u4102)) (j 17 (r u4103) (r u4104)))) (j 12 (j 5 (j 17 (r u4105) (r u4106)) (j 17 (r u4107) (r u4108))) (j 5 (j 17 (r u4122) (r u4133)) (j 17 (r u4194) (r u4274))))) z) (j 17 (j 6 (j 5 z (j 12 (j 15 (r u4275) (r u4276)) (j 15 (r u4277) (r u4278)))) (j 12 (j 5 (j 15 (r u4279) (r u4280)) (j 15 (r u4281) (r u4282))) (j 5 (j 15 (r u4290) (r u4306)) (j 15 (r u4310) (r u4391))))) (j 5 (j 6 z (j 12 (j 15 (r u3992) (r u4392)) (j 15 (r u4022) (r u4396)))) (j 15 (j 6 (j 12 (r u3994) (r u3999)) (j 12 (r u3996) (r u4072))) o)))) (by decide +kernel)

theorem base3 : P 15552 294 := u8
theorem base7 : P 15712 139 := u20
theorem base8 : P 507104 263 := u59
theorem base10 : P 15457 386 := u66
theorem base12 : P 507233 138 := u84
theorem base13 : P 507105 262 := u89
theorem base14 : P 507107 260 := u92
theorem base17 : P 16231456 4417 := u135
theorem base19 : P 494625 12352 := u145
theorem base20 : P 16227425 8320 := u169
theorem base22 : P 494625 12354 := u170
theorem base23 : P 16227425 8322 := u199
theorem base24 : P 16227431 8328 := u238
theorem base26 : P 519277632 266274 := u298
theorem base27 : P 519277600 266305 := u320
theorem base29 : P 519277665 266368 := u384
theorem base31 : P 15828067 395396 := u403
theorem base33 : P 519277667 266372 := u525
theorem base34 : P 519277807 266496 := u577
theorem base38 : P 506498145 12652674 := u601
theorem base39 : P 16616885345 8523906 := u889
theorem base41 : P 506496099 12650628 := u891
theorem base42 : P 16621012067 4524164 := u1077
theorem base43 : P 506496111 12650880 := u1105
theorem base44 : P 16621012079 4524416 := u1357
theorem base45 : P 16621022703 4526080 := u1610
theorem base46 : P 16207940640 404885505 := u1655
theorem base47 : P 531740331040 272764929 := u1982
theorem base49 : P 531740329057 272763008 := u2191
theorem base51 : P 531740329059 272763012 := u2672
theorem base53 : P 518654100577 12956338306 := u2716
theorem base56 : P 544502096954465 279309322368 := u3438
theorem board1_1_1 : ¬P 12 2 := u3439
theorem board1_2_1 : ¬P 8 5 := u3440
theorem board2_1_1 : ¬P 460 34 := u3443
theorem board2_2_1 : ¬P 424 69 := u3444
theorem board2_1_2 : ¬P 398 65 := u3446
theorem board2_2_2 : ¬P 269 162 := u3447
theorem board3_1_1 : ¬P 15820 34 := u3451
theorem board3_2_1 : ¬P 15784 69 := u3456
theorem board3_1_2 : P 14734 1089 := u3465
theorem board3_1_3 : ¬P 12751 2080 := u3469
theorem board3_2_3 : ¬P 8623 5184 := u3471
theorem board6_1_2 : ¬P 519551374 1089 := u3542
theorem board6_2_2 : ¬P 519550221 2210 := u3575
theorem board7_1_1 : ¬P 16625679820 34 := u3904
theorem board7_2_1 : ¬P 16625679784 69 := u3922
theorem board7_1_2 : ¬P 16625678734 1089 := u3943
theorem board7_2_2 : ¬P 16625677581 2210 := u3988
theorem board7_1_3 : ¬P 16625643983 34848 := u4100
theorem board7_2_3 : ¬P 16625607087 70720 := u4397

end LinkStones.Four

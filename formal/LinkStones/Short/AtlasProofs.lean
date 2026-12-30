import LinkStones.Short.Results

namespace LinkStones.Four
open Short
local notation "o" => Cert.skip
local notation "z" => Cert.isolated
local notation "r" => Cert.cite
local notation "j" => Cert.split
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

/- The same four certificate constructors as in Short.Upper. -/
namespace Atlas
private theorem u0 : ¬P 13581 2210 :=
  win 128 (j 8 z (j 2 z (j 12 z o))) (by decide +kernel)
private theorem u1 : ¬P 466952 39172 :=
  win 4096 (j 17 z (j 13 z o)) (by decide +kernel)
private theorem u2 : ¬P 434184 70916 :=
  win 4096 (j 13 z (j 17 z o)) (by decide +kernel)
private theorem u3 : ¬P 499720 7428 :=
  win 2048 (j 16 z o) (by decide +kernel)
private theorem u4 : ¬P 434432 70792 :=
  win 4096 (j 13 z (j 17 z o)) (by decide +kernel)
private theorem u5 : ¬P 434440 70788 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem u6 : ¬P 506248 1092 :=
  win 64 (j 7 (j 2 z (j 10 (j 11 z (r u1)) (j 11 (r u2) (r u3)))) (j 11 (j 10 z (j 2 (r u4) (r u5))) o)) (by decide +kernel)
private theorem u7 : ¬P 393216 77824 :=
  win 69632 (j 17 z o) (by decide +kernel)
private theorem u8 : ¬P 458752 47104 :=
  win 4096 (j 17 z o) (by decide +kernel)
private theorem u9 : ¬P 397312 75904 :=
  win 65536 (j 17 z o) (by decide +kernel)
private theorem u10 : ¬P 462848 43136 :=
  win 43136 (j 12 z (j 16 z (j 18 z o))) (by decide +kernel)
private theorem u11 : ¬P 471296 34952 :=
  win 8 (j 8 (j 11 (j 7 (j 15 (r u7) z) z) (j 7 (j 15 z (r u8)) (j 15 (r u9) (r u10)))) o) (by decide +kernel)
private theorem u12 : ¬P 270344 135428 :=
  win 131072 (j 18 z o) (by decide +kernel)
private theorem u13 : ¬P 270592 135304 :=
  win 4096 (j 13 z o) (by decide +kernel)
private theorem u14 : ¬P 274688 133256 :=
  win 133256 (j 8 z (j 12 z (j 18 z o))) (by decide +kernel)
private theorem u15 : ¬P 270600 135300 :=
  win 4096 (j 13 z o) (by decide +kernel)
private theorem u16 : ¬P 274696 133252 :=
  win 133248 (j 8 z (j 12 z (j 18 z o))) (by decide +kernel)
private theorem u17 : ¬P 471304 34948 :=
  win 32768 (j 16 (j 7 (j 2 z (j 11 (r u12) z)) (j 2 (j 11 (r u13) (r u14)) (j 11 (r u15) (r u16)))) o) (by decide +kernel)
private theorem u18 : ¬P 270336 135424 :=
  win 131072 (j 18 z o) (by decide +kernel)
private theorem u19 : ¬P 401408 69888 :=
  win 69888 (j 13 z (j 17 z o)) (by decide +kernel)
private theorem u20 : ¬P 274432 133504 :=
  win 256 (j 13 z o) (by decide +kernel)
private theorem u21 : ¬P 405504 67968 :=
  win 65792 (j 13 z (j 17 z o)) (by decide +kernel)
private theorem u22 : ¬P 471432 34884 :=
  win 32836 (j 7 (j 3 (j 11 (j 16 (r u18) (r u19)) z) z) (j 3 (j 11 z (j 16 (r u20) (r u21))) (j 16 (j 11 (r u13) (r u14)) o))) (by decide +kernel)
private theorem u23 : ¬P 507272 100 :=
  win 32 (j 10 (j 2 (j 6 (r u11) z) (j 6 (r u17) (r u22))) o) (by decide +kernel)
private theorem u24 : ¬P 504064 3208 :=
  win 1032 (j 8 (j 11 (j 7 (j 15 (r u7) z) z) (j 7 (j 15 z (r u8)) (j 15 (r u9) (r u10)))) (j 15 (j 7 (j 11 (r u19) z) (j 11 z (r u21))) o)) (by decide +kernel)
private theorem u25 : ¬P 506112 1224 :=
  win 1096 (j 11 (j 7 (j 15 (j 8 (r u7) (r u19)) z) z) (j 8 (j 7 (j 15 z (r u8)) (j 15 (r u9) (r u10))) (j 15 (j 7 z (r u21)) o))) (by decide +kernel)
private theorem u26 : ¬P 506252 1090 :=
  win 2 (j 2 (j 10 (j 6 (r u11) z) (j 6 (r u24) (r u25))) o) (by decide +kernel)
private theorem u27 : P 507340 34 :=
  lose (j 1 (j 5 (r u6) (r u23)) (j 5 (r u26) o)) (by decide +kernel)
private theorem u28 : ¬P 425984 78848 :=
  win 8192 (j 18 z o) (by decide +kernel)
private theorem u29 : ¬P 491520 15360 :=
  win 4096 (j 17 z o) (by decide +kernel)
private theorem u30 : ¬P 495616 11392 :=
  win 10368 (j 16 z (j 12 z (j 18 z o))) (by decide +kernel)
private theorem u31 : ¬P 492544 14368 :=
  win 4096 (j 17 z o) (by decide +kernel)
private theorem u32 : ¬P 496640 10400 :=
  win 10400 (j 16 z (j 10 z (j 12 z (j 18 z o)))) (by decide +kernel)
private theorem u33 : ¬P 505088 2216 :=
  win 8 (j 8 (j 11 (j 5 (j 7 (r u28) z) z) (j 5 (j 7 (r u29) (r u30)) (j 7 (r u31) (r u32)))) o) (by decide +kernel)
private theorem u34 : ¬P 505096 2212 :=
  win 32 (j 10 (j 11 z (j 7 (j 2 z (r u1)) (j 2 (r u11) (r u17)))) o) (by decide +kernel)
private theorem u35 : ¬P 434176 70912 :=
  win 4352 (j 13 z (j 17 z o)) (by decide +kernel)
private theorem u36 : ¬P 507136 232 :=
  win 64 (j 11 (j 5 (j 3 (j 7 (r u35) z) (j 7 z (r u4))) z) o) (by decide +kernel)
private theorem u37 : ¬P 360448 142336 :=
  win 2048 (j 16 z o) (by decide +kernel)
private theorem u38 : ¬P 361472 141344 :=
  win 2080 (j 10 z (j 16 z o)) (by decide +kernel)
private theorem u39 : ¬P 499712 7424 :=
  win 2048 (j 16 z o) (by decide +kernel)
private theorem u40 : ¬P 493568 13376 :=
  win 5184 (j 17 z (j 11 z (j 15 z o))) (by decide +kernel)
private theorem u41 : ¬P 501760 5440 :=
  win 5440 (j 17 z (j 11 z (j 13 z (j 15 z o)))) (by decide +kernel)
private theorem u42 : ¬P 98304 134144 :=
  win 133120 (j 16 z o) (by decide +kernel)
private theorem u43 : ¬P 100352 136256 :=
  win 131072 (j 16 z o) (by decide +kernel)
private theorem u44 : ¬P 99328 133152 :=
  win 133152 (j 10 z (j 16 z o)) (by decide +kernel)
private theorem u45 : ¬P 101376 135264 :=
  win 131104 (j 10 z (j 16 z o)) (by decide +kernel)
private theorem u46 : ¬P 494592 12384 :=
  win 8192 (j 18 (j 5 (j 6 (j 12 (r u42) z) (j 12 z (r u43))) (j 6 (j 12 (r u44) z) (j 12 z (r u45)))) o) (by decide +kernel)
private theorem u47 : ¬P 507168 201 :=
  win 137 (j 12 (j 6 (j 8 (j 5 (r u37) (r u38)) z) z) (j 5 (j 6 (j 8 (r u29) (r u39)) (j 8 (r u40) (r u41))) (j 8 (j 6 (r u31) (r u46)) o))) (by decide +kernel)
private theorem u48 : P 507304 69 :=
  lose (j 6 (j 0 (j 2 (r u33) (r u34)) z) (j 2 (j 0 (r u36) (r u47)) (j 0 (r u23) o))) (by decide +kernel)
private theorem u49 : ¬P 270604 135298 :=
  win 4096 (j 13 z o) (by decide +kernel)
private theorem u50 : ¬P 274700 133250 :=
  win 133250 (j 8 z (j 2 z (j 12 z (j 18 z o)))) (by decide +kernel)
private theorem u51 : ¬P 471308 34946 :=
  win 32768 (j 16 (j 7 (j 1 (j 11 (r u12) z) z) (j 1 (j 11 (r u15) (r u16)) (j 11 (r u49) (r u50)))) o) (by decide +kernel)
private theorem u52 : ¬P 504076 3202 :=
  win 2 (j 2 (j 7 z (j 11 (j 10 z (r u4)) (j 10 (r u11) (r u24)))) o) (by decide +kernel)
private theorem u53 : ¬P 401416 69892 :=
  win 69632 (j 13 z (j 17 z o)) (by decide +kernel)
private theorem u54 : ¬P 471436 34882 :=
  win 64 (j 7 (j 1 (j 11 (j 15 (r u53) z) (j 15 z (r u1))) z) o) (by decide +kernel)
private theorem u55 : ¬P 262408 139396 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem u56 : ¬P 262412 139394 :=
  win 130 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u57 : ¬P 401672 69764 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem u58 : ¬P 270728 135236 :=
  win 4164 (j 13 z (j 3 z (j 7 z o))) (by decide +kernel)
private theorem u59 : ¬P 401800 69700 :=
  win 69700 (j 13 z (j 3 z (j 7 z (j 17 z o)))) (by decide +kernel)
private theorem u60 : ¬P 264 8324 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem u61 : ¬P 392 12356 :=
  win 8192 (j 8 z o) (by decide +kernel)
private theorem u62 : ¬P 268 8322 :=
  win 8322 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u63 : ¬P 396 12354 :=
  win 8194 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u64 : ¬P 270732 135234 :=
  win 131072 (j 18 (j 1 (j 6 (j 12 (r u60) z) (j 12 z (r u61))) (j 6 (j 12 (r u62) z) (j 12 z (r u63)))) o) (by decide +kernel)
private theorem u65 : ¬P 471438 34881 :=
  win 34817 (j 12 (j 6 (j 16 (j 1 (r u55) (r u56)) z) z) (j 1 (j 6 (j 16 (r u15) (r u57)) (j 16 (r u58) (r u59))) (j 16 (j 6 (r u49) (r u64)) o))) (by decide +kernel)
private theorem u66 : P 506254 1089 :=
  lose (j 6 (j 0 (j 10 (r u51) (r u52)) z) (j 10 (j 0 (r u54) (r u65)) (j 0 (r u26) o))) (by decide +kernel)
private theorem u67 : ¬P 434185 70950 :=
  win 4096 (j 13 z (j 17 z o)) (by decide +kernel)
private theorem u68 : ¬P 500745 6438 :=
  win 4096 (j 17 z (j 13 z o)) (by decide +kernel)
private theorem u69 : ¬P 434445 70818 :=
  win 4096 (j 13 z (j 17 z o)) (by decide +kernel)
private theorem u70 : P 505101 2210 :=
  lose (j 1 z (j 5 z (j 7 (j 11 (r u67) (r u68)) (j 11 (r u69) o)))) (by decide +kernel)
private theorem u71 : ¬P 14942464 1253512 :=
  win 131072 (j 22 z (j 18 z o)) (by decide +kernel)
private theorem u72 : ¬P 13893888 2269320 :=
  win 131072 (j 18 z (j 22 z o)) (by decide +kernel)
private theorem u73 : ¬P 15991040 237704 :=
  win 65536 (j 21 z o) (by decide +kernel)
private theorem u74 : ¬P 13901824 2265344 :=
  win 131072 (j 18 z (j 22 z o)) (by decide +kernel)
private theorem u75 : ¬P 13893632 2269184 :=
  win 139264 (j 18 z (j 22 z o)) (by decide +kernel)
private theorem u76 : ¬P 13902080 2265224 :=
  win 136 (j 8 (j 17 z (j 21 z (j 15 z (j 12 (r u75) z)))) o) (by decide +kernel)
private theorem u77 : ¬P 16199936 34952 :=
  win 2048 (j 12 (j 3 z (j 7 z (j 15 (j 16 z (r u71)) (j 16 (r u72) (r u73))))) (j 16 (j 15 z (j 3 (j 7 (r u74) z) (j 7 z (r u76)))) o)) (by decide +kernel)
private theorem u78 : ¬P 12582912 2490368 :=
  win 2228224 (j 22 z o) (by decide +kernel)
private theorem u79 : ¬P 14680064 1507328 :=
  win 131072 (j 22 z o) (by decide +kernel)
private theorem u80 : ¬P 12713984 2428928 :=
  win 2097152 (j 22 z o) (by decide +kernel)
private theorem u81 : ¬P 14811136 1380352 :=
  win 1380352 (j 17 z (j 21 z (j 23 z o))) (by decide +kernel)
private theorem u82 : ¬P 15081472 1118464 :=
  win 256 (j 13 (j 16 (j 12 (j 20 (r u78) z) z) (j 12 (j 20 z (r u79)) (j 20 (r u80) (r u81)))) o) (by decide +kernel)
private theorem u83 : ¬P 12845056 2236416 :=
  win 2236416 (j 18 z (j 22 z o)) (by decide +kernel)
private theorem u84 : ¬P 14942208 1253376 :=
  win 139264 (j 22 z (j 18 z o)) (by decide +kernel)
private theorem u85 : ¬P 15085568 1116544 :=
  win 2176 (j 12 (j 8 (j 16 (j 20 (r u83) z) (j 20 z (r u84))) z) o) (by decide +kernel)
private theorem u86 : ¬P 8650752 4333568 :=
  win 4194304 (j 23 z o) (by decide +kernel)
private theorem u87 : ¬P 8781824 4272128 :=
  win 8192 (j 18 z o) (by decide +kernel)
private theorem u88 : ¬P 12976128 2174976 :=
  win 2105344 (j 18 z (j 22 z o)) (by decide +kernel)
private theorem u89 : ¬P 8658944 4329728 :=
  win 131072 (j 18 z o) (by decide +kernel)
private theorem u90 : ¬P 8790016 4264192 :=
  win 4264192 (j 13 z (j 17 z (j 23 z o))) (by decide +kernel)
private theorem u91 : ¬P 15081728 1118344 :=
  win 1048712 (j 8 (j 12 (j 16 (j 21 (r u86) (r u83)) z) (j 16 z (j 21 (r u87) (r u88)))) (j 21 (j 12 z (j 16 (r u89) (r u90))) o)) (by decide +kernel)
private theorem u92 : ¬P 15085824 1116296 :=
  win 1050760 (j 12 (j 8 (j 16 (j 21 (r u86) (r u83)) z) z) (j 8 (j 16 z (j 21 (r u87) (r u88))) (j 21 (j 16 (r u89) (r u90)) o))) (by decide +kernel)
private theorem u93 : ¬P 16232704 3208 :=
  win 1024 (j 15 (j 7 (j 3 (j 11 (r u82) z) z) (j 3 (j 11 z (r u85)) (j 11 (r u91) (r u92)))) o) (by decide +kernel)
private theorem u94 : ¬P 6291456 9633792 :=
  win 8519680 (j 22 z o) (by decide +kernel)
private theorem u95 : ¬P 7340032 8617984 :=
  win 65536 (j 21 z o) (by decide +kernel)
private theorem u96 : ¬P 7405568 8554496 :=
  win 8554496 (j 16 z (j 20 z (j 22 z o))) (by decide +kernel)
private theorem u97 : ¬P 16187392 47104 :=
  win 8192 (j 18 (j 12 (j 15 (j 11 (r u94) z) (j 11 (r u95) (r u96))) z) o) (by decide +kernel)
private theorem u98 : ¬P 16191488 43136 :=
  win 34944 (j 16 (j 12 (j 20 (j 13 (r u78) (r u83)) z) z) (j 12 (j 20 z (j 13 (r u79) (r u84))) (j 20 (j 13 (r u80) (r u88)) o))) (by decide +kernel)
private theorem u99 : ¬P 11534336 4554752 :=
  win 65536 (j 21 z o) (by decide +kernel)
private theorem u100 : ¬P 11567104 4523008 :=
  win 66560 (j 15 z (j 21 z o)) (by decide +kernel)
private theorem u101 : ¬P 16220160 15360 :=
  win 4096 (j 17 (j 11 (j 13 (j 10 (r u99) (r u100)) z) z) o) (by decide +kernel)
private theorem u102 : ¬P 13631488 2523136 :=
  win 262144 (j 23 z o) (by decide +kernel)
private theorem u103 : ¬P 15728640 491520 :=
  win 131072 (j 22 z o) (by decide +kernel)
private theorem u104 : ¬P 15990784 237568 :=
  win 65536 (j 21 z o) (by decide +kernel)
private theorem u105 : ¬P 15761408 459776 :=
  win 131072 (j 22 z o) (by decide +kernel)
private theorem u106 : ¬P 16023552 205824 :=
  win 139264 (j 22 z (j 18 z o)) (by decide +kernel)
private theorem u107 : ¬P 16224256 11392 :=
  win 2176 (j 16 (j 10 (j 12 (j 13 (r u102) (r u75)) z) z) (j 12 (j 10 (j 13 (r u103) (r u104)) (j 13 (r u105) (r u106))) o)) (by decide +kernel)
private theorem u108 : ¬P 16222208 13376 :=
  win 4160 (j 17 (j 11 (j 13 (j 10 (r u99) (r u100)) z) z) (j 11 (j 10 (j 13 (r u103) (r u104)) (j 13 (r u105) (r u106))) o)) (by decide +kernel)
private theorem u109 : ¬P 15859712 364544 :=
  win 331776 (j 21 z (j 17 z (j 23 z o))) (by decide +kernel)
private theorem u110 : ¬P 15794176 428032 :=
  win 165888 (j 22 z (j 16 z (j 20 z o))) (by decide +kernel)
private theorem u111 : ¬P 16226304 9408 :=
  win 9408 (j 15 (j 11 (j 18 (j 12 (r u94) z) (j 12 (r u79) (r u81))) z) (j 18 (j 12 (j 11 (r u95) (r u96)) z) (j 11 (j 12 (r u103) (r u109)) (j 12 (r u110) o)))) (by decide +kernel)
private theorem u112 : ¬P 16234752 1224 :=
  win 8 (j 8 (j 10 (j 6 (j 7 (r u97) (r u98)) z) (j 6 (j 7 (r u101) (r u107)) (j 7 (r u108) (r u111)))) o) (by decide +kernel)
private theorem u113 : ¬P 14942216 1253636 :=
  win 139264 (j 22 z (j 18 z o)) (by decide +kernel)
private theorem u114 : ¬P 15990792 237828 :=
  win 65536 (j 21 z o) (by decide +kernel)
private theorem u115 : ¬P 16056328 174340 :=
  win 174080 (j 22 z (j 16 z (j 18 z (j 20 z o)))) (by decide +kernel)
private theorem u116 : ¬P 16199944 34948 :=
  win 128 (j 8 z (j 12 (j 2 z (j 15 (j 11 (r u113) z) (j 11 (r u114) (r u115)))) o)) (by decide +kernel)
private theorem u117 : ¬P 8650760 4333828 :=
  win 139264 (j 18 z o) (by decide +kernel)
private theorem u118 : ¬P 8658952 4329732 :=
  win 131072 (j 18 z o) (by decide +kernel)
private theorem u119 : ¬P 8790024 4264196 :=
  win 4263936 (j 13 z (j 17 z (j 23 z o))) (by decide +kernel)
private theorem u120 : ¬P 15081480 1118468 :=
  win 1048576 (j 21 (j 8 z (j 2 z (j 12 (j 16 (r u117) z) (j 16 (r u118) (r u119))))) o) (by decide +kernel)
private theorem u121 : ¬P 16232712 3204 :=
  win 1152 (j 8 z (j 12 (j 2 z (j 15 (j 11 (r u113) z) (j 11 (r u114) (r u115)))) (j 15 (j 2 z (j 11 (r u120) z)) o))) (by decide +kernel)
private theorem u122 : ¬P 16130048 102656 :=
  win 33024 (j 13 (j 16 (j 12 (j 20 (r u78) z) z) (j 12 (j 20 z (r u79)) (j 20 (r u80) (r u81)))) (j 20 (j 12 (j 16 (r u83) z) (j 16 z (r u88))) o)) (by decide +kernel)
private theorem u123 : ¬P 16195584 39168 :=
  win 35072 (j 16 (j 12 (j 20 (j 13 (r u78) (r u83)) z) z) (j 13 (j 12 (j 20 z (r u79)) (j 20 (r u80) (r u81))) (j 20 (j 12 z (r u88)) o))) (by decide +kernel)
private theorem u124 : ¬P 16056320 174080 :=
  win 174080 (j 22 z (j 16 z (j 18 z (j 20 z o)))) (by decide +kernel)
private theorem u125 : ¬P 16199680 35200 :=
  win 128 (j 12 (j 8 (j 15 (j 11 (r u84) z) (j 11 (r u104) (r u124))) z) o) (by decide +kernel)
private theorem u126 : ¬P 16200072 34884 :=
  win 68 (j 7 (j 3 (j 15 (j 11 (r u82) z) (j 11 (r u122) (r u123))) z) (j 3 (j 11 z (j 15 (r u85) (r u125))) o)) (by decide +kernel)
private theorem u127 : ¬P 16235980 34 :=
  win 34 (j 2 (j 10 (j 6 (r u77) z) (j 6 (r u93) (r u112))) (j 6 (j 10 (r u116) (r u121)) (j 10 (r u126) o))) (by decide +kernel)
private theorem u128 : ¬P 15892480 332800 :=
  win 332800 (j 21 z (j 15 z (j 17 z (j 23 z o)))) (by decide +kernel)
private theorem u129 : ¬P 16162816 70912 :=
  win 256 (j 13 (j 16 (j 10 (j 12 (r u102) z) z) (j 10 (j 12 (r u103) (r u109)) (j 12 (r u105) (r u128)))) o) (by decide +kernel)
private theorem u130 : ¬P 16163072 70792 :=
  win 1024 (j 15 (j 16 z (j 12 (j 3 z (j 7 z (r u71))) (j 3 (j 7 (r u82) z) (j 7 z (r u91))))) o) (by decide +kernel)
private theorem u131 : ¬P 16228352 7424 :=
  win 2048 (j 16 (j 10 (j 8 (j 12 (r u75) z) (j 12 z (r u74))) z) o) (by decide +kernel)
private theorem u132 : ¬P 3145728 4292608 :=
  win 4259840 (j 21 z o) (by decide +kernel)
private theorem u133 : ¬P 3211264 4360192 :=
  win 4194304 (j 21 z o) (by decide +kernel)
private theorem u134 : ¬P 3178496 4260864 :=
  win 4260864 (j 15 z (j 21 z o)) (by decide +kernel)
private theorem u135 : ¬P 3244032 4328448 :=
  win 4195328 (j 15 z (j 21 z o)) (by decide +kernel)
private theorem u136 : ¬P 15826944 396288 :=
  win 262144 (j 23 (j 10 (j 11 (j 17 (r u132) z) (j 17 z (r u133))) (j 11 (j 17 (r u134) z) (j 17 z (r u135)))) o) (by decide +kernel)
private theorem u137 : ¬P 16229376 6432 :=
  win 4384 (j 17 (j 11 (j 13 (j 10 (r u99) (r u100)) z) z) (j 10 (j 11 (j 13 (r u103) (r u104)) (j 13 (r u110) (r u124))) (j 13 (j 11 (r u105) (r u136)) o))) (by decide +kernel)
private theorem u138 : ¬P 16232448 3456 :=
  win 2176 (j 16 (j 10 (j 8 (j 12 (r u75) z) (j 12 z (r u74))) z) (j 12 (j 8 (j 10 (r u104) (r u106)) z) o)) (by decide +kernel)
private theorem u139 : ¬P 15958016 269312 :=
  win 1024 (j 15 (j 11 (j 18 (j 12 (r u94) z) (j 12 (r u79) (r u81))) z) o) (by decide +kernel)
private theorem u140 : ¬P 15959040 268320 :=
  win 266272 (j 17 (j 11 (j 23 (j 10 (r u132) (r u134)) z) z) (j 10 (j 11 (j 23 z (r u95)) (j 23 (r u133) (r u96))) (j 23 (j 11 z (r u135)) o))) (by decide +kernel)
private theorem u141 : ¬P 16233472 2464 :=
  win 256 (j 13 (j 7 (j 11 (j 5 (r u128) z) (j 5 (r u139) (r u140))) z) o) (by decide +kernel)
private theorem u142 : ¬P 16235944 69 :=
  win 69 (j 11 (j 5 (j 3 (j 7 (r u129) z) (j 7 z (r u130))) z) (j 7 (j 3 (j 5 (r u131) (r u137)) z) (j 3 (j 5 (r u138) (r u141)) (j 5 (r u93) o)))) (by decide +kernel)
private theorem u143 : ¬P 16199948 34946 :=
  win 130 (j 8 z (j 2 z (j 12 (j 15 (j 11 (r u113) z) (j 11 (r u114) (r u115))) o))) (by decide +kernel)
private theorem u144 : ¬P 16232716 3202 :=
  win 1154 (j 8 z (j 2 z (j 12 (j 15 (j 11 (r u113) z) (j 11 (r u114) (r u115))) (j 15 (j 11 (r u120) z) o)))) (by decide +kernel)
private theorem u145 : ¬P 14942472 1253508 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem u146 : ¬P 13893896 2269316 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem u147 : ¬P 15991048 237700 :=
  win 65536 (j 21 z o) (by decide +kernel)
private theorem u148 : ¬P 14942476 1253506 :=
  win 130 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u149 : ¬P 13893900 2269314 :=
  win 130 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u150 : ¬P 15991052 237698 :=
  win 65536 (j 21 z o) (by decide +kernel)
private theorem u151 : ¬P 13902088 2265220 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem u152 : ¬P 13902216 2265156 :=
  win 4164 (j 13 z (j 3 z (j 7 z o))) (by decide +kernel)
private theorem u153 : ¬P 13902092 2265218 :=
  win 130 (j 8 z (j 2 z o)) (by decide +kernel)
private theorem u154 : ¬P 13902220 2265154 :=
  win 131072 (j 18 z (j 22 z o)) (by decide +kernel)
private theorem u155 : ¬P 16200076 34882 :=
  win 2048 (j 12 (j 6 (j 1 (j 15 (j 16 z (r u145)) (j 16 (r u146) (r u147))) (j 15 (j 16 z (r u148)) (j 16 (r u149) (r u150)))) z) (j 16 (j 15 z (j 1 (j 6 (r u151) (r u152)) (j 6 (r u153) (r u154)))) o)) (by decide +kernel)
private theorem u156 : ¬P 12845324 2236546 :=
  win 2236546 (j 2 z (j 8 z (j 18 z (j 22 z o)))) (by decide +kernel)
private theorem u157 : ¬P 12845326 2236609 :=
  win 2228224 (j 18 z (j 22 z o)) (by decide +kernel)
private theorem u158 : ¬P 14942478 1253569 :=
  win 131072 (j 22 z (j 18 z o)) (by decide +kernel)
private theorem u159 : ¬P 12853516 2232450 :=
  win 2228224 (j 18 z (j 22 z o)) (by decide +kernel)
private theorem u160 : ¬P 12853644 2232386 :=
  win 2228224 (j 18 z (j 22 z o)) (by decide +kernel)
private theorem u161 : ¬P 12853646 2232385 :=
  win 2228224 (j 18 z (j 22 z o)) (by decide +kernel)
private theorem u162 : ¬P 12984588 2166914 :=
  win 130 (j 8 z (j 2 z o)) (by decide +kernel)
private theorem u163 : ¬P 262408 8528004 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem u164 : ¬P 262412 8528002 :=
  win 130 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u165 : ¬P 270600 8523908 :=
  win 8519808 (j 8 z (j 18 z o)) (by decide +kernel)
private theorem u166 : ¬P 270728 8523844 :=
  win 4164 (j 13 z (j 3 z (j 7 z o))) (by decide +kernel)
private theorem u167 : ¬P 270604 8523906 :=
  win 8519680 (j 18 (j 7 z (j 12 (j 1 (r u60) (r u62)) z)) o) (by decide +kernel)
private theorem u168 : ¬P 270732 8523842 :=
  win 8519680 (j 18 (j 1 (j 6 (j 12 (r u60) z) (j 12 z (r u61))) (j 6 (j 12 (r u62) z) (j 12 z (r u63)))) o) (by decide +kernel)
private theorem u169 : ¬P 12984716 2166850 :=
  win 2097152 (j 22 (j 16 (j 12 (j 6 (j 1 (r u163) (r u164)) z) (j 1 (j 6 (r u165) (r u166)) (j 6 (r u167) (r u168)))) z) o) (by decide +kernel)
private theorem u170 : ¬P 262414 8528065 :=
  win 128 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u171 : ¬P 8456 266372 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem u172 : ¬P 8584 266308 :=
  win 266308 (j 3 z (j 7 z (j 13 z o))) (by decide +kernel)
private theorem u173 : ¬P 270734 8523841 :=
  win 8519681 (j 1 (j 12 (j 6 (j 18 (r u60) z) z) (j 6 (j 18 z (r u171)) (j 18 (r u61) (r u172)))) (j 18 (j 6 (j 12 (r u62) z) (j 12 z (r u63))) o)) (by decide +kernel)
private theorem u174 : ¬P 12984718 2166849 :=
  win 2097152 (j 22 (j 16 (j 6 (j 0 (j 12 (r u164) (r u167)) z) (j 12 (j 0 z (r u170)) (j 0 (r u168) (r u173)))) z) o) (by decide +kernel)
private theorem u175 : ¬P 16200078 34881 :=
  win 34816 (j 12 (j 0 (j 6 (j 16 (j 20 (r u156) z) (j 20 z (r u148))) z) (j 6 z (j 16 (j 20 (r u157) z) (j 20 z (r u158))))) (j 16 (j 20 (j 6 (j 0 (r u159) z) (j 0 (r u160) (r u161))) z) (j 20 (j 6 (j 0 (r u162) z) (j 0 (r u169) (r u174))) o))) (by decide +kernel)
private theorem u176 : ¬P 16234892 1090 :=
  win 2 (j 2 (j 10 (j 6 (r u77) z) (j 6 (r u93) (r u112))) o) (by decide +kernel)
private theorem u177 : P 16234894 1089 :=
  lose (j 6 (j 0 (j 10 (r u143) (r u144)) z) (j 10 (j 0 (r u155) (r u175)) (j 0 (r u176) o))) (by decide +kernel)
private theorem u178 : ¬P 16023561 206118 :=
  win 139264 (j 22 z (j 18 z o)) (by decide +kernel)
private theorem u179 : ¬P 7372809 8586534 :=
  win 66560 (j 21 z (j 15 z o)) (by decide +kernel)
private theorem u180 : ¬P 1081353 2164006 :=
  win 66560 (j 15 z o) (by decide +kernel)
private theorem u181 : ¬P 1082377 2165030 :=
  win 65536 (j 15 z o) (by decide +kernel)
private theorem u182 : ¬P 1147913 2230566 :=
  win 2230272 (j 10 z (j 16 z (j 20 z o))) (by decide +kernel)
private theorem u183 : ¬P 7439369 8522022 :=
  win 8388608 (j 22 (j 5 z (j 1 z (j 2 z (j 8 z (j 11 (j 17 (r u180) z) (j 17 (r u181) (r u182))))))) o) (by decide +kernel)
private theorem u184 : ¬P 16090121 141606 :=
  win 8192 (j 18 (j 5 z (j 17 z (j 1 z (j 2 z (j 8 z (j 11 (r u179) (r u183))))))) o) (by decide +kernel)
private theorem u185 : ¬P 16233741 2210 :=
  win 128 (j 8 z (j 2 z (j 12 (j 5 z (j 1 z (j 11 (r u178) (r u184)))) o))) (by decide +kernel)
private theorem u186 : ¬P 15081740 1118338 :=
  win 130 (j 8 z (j 2 z o)) (by decide +kernel)
private theorem u187 : ¬P 12845312 2236552 :=
  win 2228224 (j 18 z (j 22 z o)) (by decide +kernel)
private theorem u188 : ¬P 12853504 2232456 :=
  win 2228360 (j 18 z (j 8 z (j 22 z o))) (by decide +kernel)
private theorem u189 : ¬P 12984576 2166920 :=
  win 136 (j 8 (j 12 (j 16 (j 21 (r u86) (r u83)) z) (j 16 z (j 21 (r u87) (r u88)))) o) (by decide +kernel)
private theorem u190 : ¬P 15081868 1118274 :=
  win 2 (j 2 (j 6 (j 12 (j 16 (j 20 (r u187) z) (j 20 z (r u71))) (j 16 (j 20 (r u188) z) (j 20 (r u189) (r u91)))) z) o) (by decide +kernel)
private theorem u191 : ¬P 16200143 34848 :=
  win 34848 (j 12 (j 0 (j 6 (j 16 (j 20 (r u156) z) (j 20 z (r u148))) z) (j 6 z (j 16 (j 20 (r u157) z) (j 20 z (r u158))))) (j 6 (j 0 (j 16 (j 20 (r u159) z) (j 20 (r u162) (r u186))) z) (j 16 (j 20 (j 0 (r u160) (r u161)) z) (j 0 (j 20 (r u169) (r u190)) (j 20 (r u174) o))))) (by decide +kernel)
private theorem u192 : ¬P 13893901 2269346 :=
  win 131072 (j 18 z (j 22 z o)) (by decide +kernel)
private theorem u193 : ¬P 13902093 2265250 :=
  win 131072 (j 18 z (j 22 z o)) (by decide +kernel)
private theorem u194 : ¬P 15991053 237730 :=
  win 65536 (j 21 z o) (by decide +kernel)
private theorem u195 : ¬P 16023821 205986 :=
  win 66560 (j 21 z (j 15 z o)) (by decide +kernel)
private theorem u196 : ¬P 16130317 102562 :=
  win 128 (j 8 z (j 2 z o)) (by decide +kernel)
private theorem u197 : ¬P 16163085 70818 :=
  win 128 (j 8 z (j 2 z o)) (by decide +kernel)
private theorem u198 : ¬P 13893903 2269408 :=
  win 64 (j 1 z o) (by decide +kernel)
private theorem u199 : ¬P 15991055 237792 :=
  win 65536 (j 21 z o) (by decide +kernel)
private theorem u200 : ¬P 13893935 2270400 :=
  win 1088 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u201 : ¬P 16023855 206016 :=
  win 131072 (j 22 z (j 18 z o)) (by decide +kernel)
private theorem u202 : ¬P 13902223 2265184 :=
  win 131072 (j 18 z (j 22 z o)) (by decide +kernel)
private theorem u203 : ¬P 13902255 2266176 :=
  win 131072 (j 18 z (j 22 z o)) (by decide +kernel)
private theorem u204 : ¬P 16130447 102496 :=
  win 32800 (j 0 (j 12 (j 6 (j 16 (j 20 (r u156) z) (j 20 z (r u148))) z) (j 16 (j 20 (j 6 (r u159) (r u160)) z) (j 6 (j 20 (r u162) (r u186)) (j 20 (r u169) (r u190))))) (j 20 (j 6 z (j 12 (j 16 (r u157) z) (j 16 (r u161) (r u174)))) o)) (by decide +kernel)
private theorem u205 : P 16163247 70720 :=
  lose (j 6 (j 16 (j 10 (j 12 (r u192) (r u193)) z) (j 12 (j 10 (r u194) (r u195)) (j 10 (r u196) (r u197)))) (j 12 (j 10 (j 16 (r u198) (r u199)) (j 16 (r u200) (r u201))) (j 16 (j 10 (r u202) (r u203)) (j 10 (r u204) o)))) (by decide +kernel)
private theorem u206 : ¬P 436207616 80740352 :=
  win 8388608 (j 28 z o) (by decide +kernel)
private theorem u207 : ¬P 503316480 15728640 :=
  win 4194304 (j 27 z o) (by decide +kernel)
private theorem u208 : ¬P 507510784 11665408 :=
  win 10616832 (j 26 z (j 22 z (j 28 z o))) (by decide +kernel)
private theorem u209 : ¬P 504365056 14712832 :=
  win 4194304 (j 27 z o) (by decide +kernel)
private theorem u210 : ¬P 508559360 10649600 :=
  win 10649600 (j 26 z (j 20 z (j 22 z (j 28 z o)))) (by decide +kernel)
private theorem u211 : ¬P 517210112 2269184 :=
  win 8192 (j 18 (j 21 (j 15 (j 17 (r u206) z) z) (j 15 (j 17 (r u207) (r u208)) (j 17 (r u209) (r u210)))) o) (by decide +kernel)
private theorem u212 : ¬P 478158848 40112384 :=
  win 4194304 (j 27 z (j 23 z o)) (by decide +kernel)
private theorem u213 : ¬P 402653184 79691776 :=
  win 71303168 (j 27 z o) (by decide +kernel)
private theorem u214 : ¬P 469762048 48234496 :=
  win 4194304 (j 27 z o) (by decide +kernel)
private theorem u215 : ¬P 406847488 77725696 :=
  win 67108864 (j 27 z o) (by decide +kernel)
private theorem u216 : ¬P 473956352 44171264 :=
  win 44171264 (j 22 z (j 26 z (j 28 z o))) (by decide +kernel)
private theorem u217 : ¬P 482607104 35790848 :=
  win 8192 (j 18 (j 21 (j 17 (j 25 (r u213) z) z) (j 17 (j 25 z (r u214)) (j 25 (r u215) (r u216)))) o) (by decide +kernel)
private theorem u218 : ¬P 276824064 138674176 :=
  win 134217728 (j 28 z o) (by decide +kernel)
private theorem u219 : ¬P 411041792 71565312 :=
  win 71565312 (j 23 z (j 27 z o)) (by decide +kernel)
private theorem u220 : ¬P 281018368 136708096 :=
  win 262144 (j 23 z o) (by decide +kernel)
private theorem u221 : ¬P 415236096 69599232 :=
  win 67371008 (j 23 z (j 27 z o)) (by decide +kernel)
private theorem u222 : ¬P 277086208 138551296 :=
  win 4194304 (j 23 z o) (by decide +kernel)
private theorem u223 : ¬P 281280512 136454144 :=
  win 136454144 (j 18 z (j 22 z (j 28 z o))) (by decide +kernel)
private theorem u224 : ¬P 482615296 35787008 :=
  win 33558784 (j 13 (j 17 (j 21 (j 26 (r u218) (r u219)) z) (j 21 z (j 26 (r u220) (r u221)))) (j 26 (j 17 z (j 21 (r u222) (r u223))) o)) (by decide +kernel)
private theorem u225 : ¬P 517218304 2265344 :=
  win 32768 (j 20 (j 21 z (j 17 (j 8 z (j 12 z (r u212))) (j 8 (j 12 (r u217) z) (j 12 z (r u224))))) o) (by decide +kernel)
private theorem u226 : ¬P 444596224 72613888 :=
  win 4456448 (j 23 z (j 27 z o)) (by decide +kernel)
private theorem u227 : ¬P 444858368 72491008 :=
  win 4194304 (j 23 z (j 27 z o)) (by decide +kernel)
private theorem u228 : ¬P 519307264 237568 :=
  win 65536 (j 21 (j 15 (j 13 (j 17 (r u226) z) (j 17 z (r u227))) z) o) (by decide +kernel)
private theorem u229 : ¬P 369098752 145752064 :=
  win 2097152 (j 26 z o) (by decide +kernel)
private theorem u230 : ¬P 370147328 144736256 :=
  win 2129920 (j 20 z (j 26 z o)) (by decide +kernel)
private theorem u231 : ¬P 511705088 7602176 :=
  win 2097152 (j 26 z o) (by decide +kernel)
private theorem u232 : ¬P 505413632 13697024 :=
  win 5308416 (j 27 z (j 21 z (j 25 z o))) (by decide +kernel)
private theorem u233 : ¬P 513802240 5570560 :=
  win 5570560 (j 27 z (j 21 z (j 23 z (j 25 z o)))) (by decide +kernel)
private theorem u234 : ¬P 100663296 137363456 :=
  win 136314880 (j 26 z o) (by decide +kernel)
private theorem u235 : ¬P 102760448 139526144 :=
  win 134217728 (j 26 z o) (by decide +kernel)
private theorem u236 : ¬P 101711872 136347648 :=
  win 136347648 (j 20 z (j 26 z o)) (by decide +kernel)
private theorem u237 : ¬P 103809024 138510336 :=
  win 134250496 (j 20 z (j 26 z o)) (by decide +kernel)
private theorem u238 : ¬P 506462208 12681216 :=
  win 8388608 (j 28 (j 15 (j 16 (j 22 (r u234) z) (j 22 z (r u235))) (j 16 (j 22 (r u236) z) (j 22 z (r u237)))) o) (by decide +kernel)
private theorem u239 : ¬P 519340032 205824 :=
  win 140288 (j 22 (j 16 (j 18 (j 15 (r u229) (r u230)) z) z) (j 15 (j 16 (j 18 (r u207) (r u231)) (j 18 (r u232) (r u233))) (j 18 (j 16 (r u209) (r u238)) o))) (by decide +kernel)
private theorem u240 : ¬P 512753664 6586368 :=
  win 4456448 (j 27 z (j 23 z o)) (by decide +kernel)
private theorem u241 : ¬P 519438336 110592 :=
  win 69632 (j 21 (j 15 (j 13 (j 17 (r u226) z) (j 17 z (r u227))) z) (j 17 (j 13 (j 15 (r u231) (r u240)) z) o)) (by decide +kernel)
private theorem u242 : ¬P 201326592 308281344 :=
  win 272629760 (j 27 z o) (by decide +kernel)
private theorem u243 : ¬P 510656512 8617984 :=
  win 32768 (j 20 (j 16 (j 23 (j 17 (r u242) z) (j 17 (r u214) (r u216))) z) o) (by decide +kernel)
private theorem u244 : ¬P 234881024 275775488 :=
  win 2097152 (j 26 z o) (by decide +kernel)
private theorem u245 : ¬P 236978176 273743872 :=
  win 273743872 (j 21 z (j 25 z (j 27 z o))) (by decide +kernel)
private theorem u246 : ¬P 510689280 8586240 :=
  win 8520704 (j 22 (j 16 (j 28 (j 15 (r u234) (r u236)) z) z) (j 15 (j 16 (j 28 z (r u244)) (j 28 (r u235) (r u245))) (j 28 (j 16 z (r u237)) o))) (by decide +kernel)
private theorem u247 : ¬P 519471104 78848 :=
  win 8192 (j 18 (j 12 (j 16 (j 10 (r u210) z) (j 10 (r u243) (r u246))) z) o) (by decide +kernel)
private theorem u248 : ¬P 519549184 3208 :=
  win 2184 (j 16 (j 10 (j 8 (j 12 (r u211) z) (j 12 z (r u225))) z) (j 12 (j 8 (j 10 (r u228) (r u239)) z) (j 8 (j 10 (r u241) (r u247)) o))) (by decide +kernel)
private theorem u249 : ¬P 444604416 72618240 :=
  win 4194304 (j 23 z (j 27 z o)) (by decide +kernel)
private theorem u250 : ¬P 511713280 7606528 :=
  win 2097152 (j 26 z o) (by decide +kernel)
private theorem u251 : ¬P 444866560 72487168 :=
  win 4352 (j 13 (j 22 z (j 26 z (j 20 z (j 17 (r u226) z)))) o) (by decide +kernel)
private theorem u252 : ¬P 518397952 1118464 :=
  win 65536 (j 17 (j 8 z (j 12 z (j 20 (j 21 z (r u212)) (j 21 (r u249) (r u250))))) (j 21 (j 20 z (j 8 (j 12 (r u227) z) (j 12 z (r u251)))) o)) (by decide +kernel)
private theorem u253 : ¬P 478150656 40108032 :=
  win 4456448 (j 27 z (j 23 z o)) (by decide +kernel)
private theorem u254 : ¬P 482738176 35729408 :=
  win 69632 (j 17 (j 13 (j 21 (j 25 (r u219) z) (j 25 z (r u253))) z) o) (by decide +kernel)
private theorem u255 : ¬P 482746368 35721472 :=
  win 33624320 (j 17 (j 13 (j 21 (j 26 (r u218) (r u219)) z) z) (j 13 (j 21 z (j 26 (r u220) (r u221))) (j 26 (j 21 (r u222) (r u223)) o))) (by decide +kernel)
private theorem u256 : ¬P 519446528 102656 :=
  win 32768 (j 20 (j 12 (j 8 (j 16 (r u217) z) z) (j 8 (j 16 z (r u254)) (j 16 (r u224) (r u255)))) o) (by decide +kernel)
private theorem u257 : ¬P 516161536 3284992 :=
  win 1056768 (j 18 (j 21 (j 17 (j 25 (r u213) z) z) (j 17 (j 25 z (r u214)) (j 25 (r u215) (r u216)))) (j 25 (j 17 (j 21 (r u219) z) (j 21 z (r u221))) o)) (by decide +kernel)
private theorem u258 : ¬P 518258688 1253376 :=
  win 1122304 (j 21 (j 17 (j 25 (j 18 (r u213) (r u219)) z) z) (j 18 (j 17 (j 25 z (r u214)) (j 25 (r u215) (r u216))) (j 25 (j 17 z (r u221)) o))) (by decide +kernel)
private theorem u259 : ¬P 518389760 1126400 :=
  win 4096 (j 17 (j 13 (j 20 (j 16 (r u253) z) (j 16 (r u231) (r u233))) z) o) (by decide +kernel)
private theorem u260 : ¬P 518398208 1118344 :=
  win 136 (j 8 (j 16 (j 12 (j 20 (r u217) (r u257)) z) (j 20 (j 12 z (r u254)) (j 12 (r u258) (r u259)))) o) (by decide +kernel)
private theorem u261 : ¬P 519446784 102536 :=
  win 32904 (j 20 (j 12 (j 8 (j 16 (r u217) z) z) (j 8 (j 16 z (r u254)) (j 16 (r u224) (r u255)))) (j 8 (j 16 (j 12 (r u257) z) (j 12 (r u258) (r u259))) o)) (by decide +kernel)
private theorem u262 : ¬P 482476032 35983360 :=
  win 69632 (j 17 (j 18 (j 21 (j 25 (r u213) z) (j 25 z (r u214))) (j 21 (j 25 (r u219) z) (j 25 z (r u253)))) o) (by decide +kernel)
private theorem u263 : ¬P 518127616 1380352 :=
  win 1118208 (j 21 (j 17 (j 25 (j 18 (r u213) (r u219)) z) z) (j 17 (j 25 z (j 18 (r u214) (r u253))) (j 25 (j 18 (r u215) (r u221)) o))) (by decide +kernel)
private theorem u264 : ¬P 518402048 1116544 :=
  win 256 (j 13 (j 16 z (j 7 (j 11 (j 20 (r u262) (r u263)) z) z)) o) (by decide +kernel)
private theorem u265 : ¬P 518402304 1116296 :=
  win 2184 (j 12 (j 8 (j 20 (j 16 (r u217) z) (j 16 (r u257) (r u258))) z) (j 8 (j 16 z (j 20 (r u254) (r u259))) o)) (by decide +kernel)
private theorem u266 : ¬P 519551232 1224 :=
  win 1088 (j 11 (j 3 (j 7 (j 15 (r u252) (r u256)) z) (j 7 z (j 15 (r u260) (r u261)))) (j 15 (j 7 z (j 3 (r u264) (r u265))) o)) (by decide +kernel)
private theorem u267 : ¬P 519550208 2216 :=
  win 2216 (j 16 (j 10 (j 8 (j 12 (r u211) z) (j 12 z (r u225))) z) (j 12 (j 8 (j 10 (r u228) (r u239)) z) (j 8 (j 10 (r u241) (r u247)) (j 10 (r u256) o)))) (by decide +kernel)
private theorem u268 : ¬P 235929600 274759680 :=
  win 2129920 (j 26 z (j 20 z o)) (by decide +kernel)
private theorem u269 : ¬P 510722048 8554496 :=
  win 8521728 (j 22 (j 16 (j 28 (j 15 (r u234) (r u236)) z) z) (j 16 (j 28 z (j 15 (r u244) (r u268))) (j 28 (j 15 (r u235) (r u237)) o))) (by decide +kernel)
private theorem u270 : ¬P 510754816 8522752 :=
  win 2048 (j 16 (j 10 (j 23 (j 17 (r u268) z) (j 17 (r u209) (r u210))) z) o) (by decide +kernel)
private theorem u271 : ¬P 519536640 15360 :=
  win 8192 (j 18 (j 12 (j 10 (j 11 (r u243) (r u269)) (j 11 (r u246) (r u270))) z) o) (by decide +kernel)
private theorem u272 : ¬P 8654848 272771200 :=
  win 272629760 (j 23 z o) (by decide +kernel)
private theorem u273 : ¬P 411308032 71444608 :=
  win 67108864 (j 27 (j 13 z (j 17 z (j 7 z (j 11 z (j 22 z (r u272)))))) o) (by decide +kernel)
private theorem u274 : ¬P 415502336 69347456 :=
  win 67108864 (j 27 (j 13 z (j 17 z (j 7 z (j 11 z (j 21 (r u272) z))))) o) (by decide +kernel)
private theorem u275 : ¬P 518393856 1124480 :=
  win 1114112 (j 17 z (j 21 (j 13 z (j 7 z (j 11 z (j 25 (r u273) z)))) (j 25 (j 13 z (j 7 z (j 11 z (r u274)))) o))) (by decide +kernel)
private theorem u276 : ¬P 519540736 11392 :=
  win 1024 (j 15 (j 13 (j 7 (j 11 (r u263) z) z) (j 7 (j 11 (r u259) z) (j 11 z (r u275)))) o) (by decide +kernel)
private theorem u277 : ¬P 1083392 35722304 :=
  win 35651584 (j 20 z o) (by decide +kernel)
private theorem u278 : ¬P 101746688 136385600 :=
  win 134217728 (j 26 (j 10 z (j 16 z (j 6 z (j 12 z (j 21 z (r u277)))))) o) (by decide +kernel)
private theorem u279 : ¬P 103843840 138482752 :=
  win 134217728 (j 26 (j 10 z (j 16 z (j 6 z (j 12 z (j 22 (r u277) z))))) o) (by decide +kernel)
private theorem u280 : ¬P 510756864 8524864 :=
  win 8519680 (j 16 z (j 22 (j 10 z (j 6 z (j 12 z (j 28 (r u278) z)))) (j 28 (j 10 z (j 6 z (j 12 z (r u279)))) o))) (by decide +kernel)
private theorem u281 : ¬P 519538688 13376 :=
  win 8192 (j 18 (j 10 (j 6 (j 12 (r u269) z) z) (j 6 (j 12 (r u270) z) (j 12 z (r u280)))) o) (by decide +kernel)
private theorem u282 : ¬P 519110656 428032 :=
  win 133120 (j 22 (j 16 (j 18 (j 15 (r u229) (r u230)) z) z) (j 16 (j 15 (j 18 (r u207) (r u231)) (j 18 (r u209) (r u240))) o)) (by decide +kernel)
private theorem u283 : ¬P 519372800 174080 :=
  win 141312 (j 22 (j 16 (j 18 (j 15 (r u229) (r u230)) z) z) (j 16 (j 15 (j 18 (r u207) (r u231)) (j 18 (r u209) (r u240))) (j 18 (j 15 (r u232) (r u238)) o))) (by decide +kernel)
private theorem u284 : ¬P 370180096 144770048 :=
  win 2097152 (j 20 z (j 26 z o)) (by decide +kernel)
private theorem u285 : ¬P 519143424 396288 :=
  win 133120 (j 22 (j 18 (j 10 (j 16 (r u230) z) (j 16 z (r u284))) z) (j 16 (j 10 (j 18 (r u209) (r u240)) z) o)) (by decide +kernel)
private theorem u286 : ¬P 517996544 1507328 :=
  win 262144 (j 23 (j 17 (j 20 (j 16 (r u242) z) (j 16 (r u244) (r u245))) z) o) (by decide +kernel)
private theorem u287 : ¬P 519405568 142336 :=
  win 1024 (j 15 (j 11 (j 17 (j 13 (r u233) z) (j 13 (r u286) (r u258))) z) o) (by decide +kernel)
private theorem u288 : ¬P 519542784 9408 :=
  win 128 (j 12 (j 6 (j 10 (j 13 (r u282) (r u283)) (j 13 (r u285) (r u287))) z) o) (by decide +kernel)
private theorem u289 : ¬P 514883584 4523008 :=
  win 1024 (j 15 (j 22 (j 16 (j 18 (r u229) z) z) (j 16 (j 18 (r u207) (r u231)) (j 18 (r u232) (r u233)))) o) (by decide +kernel)
private theorem u290 : ¬P 235930624 274761760 :=
  win 2097152 (j 26 z (j 20 z o)) (by decide +kernel)
private theorem u291 : ¬P 238059520 272696320 :=
  win 1024 (j 15 (j 22 (j 16 (j 28 (r u234) z) z) (j 16 (j 28 z (r u244)) (j 28 (r u235) (r u245)))) o) (by decide +kernel)
private theorem u292 : ¬P 34603008 69238784 :=
  win 67108864 (j 25 z o) (by decide +kernel)
private theorem u293 : ¬P 36700160 71401472 :=
  win 32768 (j 20 z o) (by decide +kernel)
private theorem u294 : ¬P 34635776 69272576 :=
  win 2097152 (j 20 z o) (by decide +kernel)
private theorem u295 : ¬P 36732928 71369728 :=
  win 71369728 (j 15 z (j 21 z (j 25 z o))) (by decide +kernel)
private theorem u296 : ¬P 238060544 272697376 :=
  win 268437536 (j 10 (j 16 (j 22 (j 27 (r u292) (r u236)) z) (j 22 z (j 27 (r u293) (r u237)))) (j 27 (j 16 z (j 22 (r u294) (r u295))) o)) (by decide +kernel)
private theorem u297 : ¬P 514884608 4524064 :=
  win 262144 (j 23 (j 22 z (j 16 (j 5 z (j 11 z (r u290))) (j 5 (j 11 (r u291) z) (j 11 z (r u296))))) o) (by decide +kernel)
private theorem u298 : ¬P 519537664 14368 :=
  win 4096 (j 17 (j 13 (j 5 (j 11 (r u289) z) (j 11 z (r u297))) z) o) (by decide +kernel)
private theorem u299 : ¬P 519045120 491520 :=
  win 131072 (j 22 (j 16 (j 18 (j 15 (r u229) (r u230)) z) z) o) (by decide +kernel)
private theorem u300 : ¬P 519176192 364544 :=
  win 69632 (j 21 (j 15 (j 17 (j 18 (r u206) (r u226)) z) z) (j 17 (j 15 (j 18 (r u207) (r u231)) (j 18 (r u209) (r u240))) o)) (by decide +kernel)
private theorem u301 : ¬P 519241728 301056 :=
  win 301056 (j 20 (j 16 (j 23 (j 17 (r u242) z) (j 17 (r u214) (r u216))) z) (j 23 (j 17 (j 16 (r u244) (r u245)) z) (j 16 (j 17 (r u207) (r u208)) (j 17 (r u232) o)))) (by decide +kernel)
private theorem u302 : ¬P 519077888 459776 :=
  win 131072 (j 22 (j 18 (j 10 (j 16 (r u230) z) (j 16 z (r u284))) z) o) (by decide +kernel)
private theorem u303 : ¬P 519541760 10400 :=
  win 8352 (j 18 (j 12 (j 10 (j 11 (r u243) (r u269)) (j 11 (r u246) (r u270))) z) (j 10 (j 11 (j 12 (r u299) (r u300)) (j 12 (r u282) (r u301))) (j 12 (j 11 (r u302) (r u285)) o))) (by decide +kernel)
private theorem u304 : ¬P 515899392 3538944 :=
  win 1048576 (j 25 (j 17 (j 21 (j 18 (r u213) (r u219)) z) (j 21 z (j 18 (r u215) (r u221)))) o) (by decide +kernel)
private theorem u305 : ¬P 519208960 332800 :=
  win 70656 (j 21 (j 15 (j 17 (j 18 (r u206) (r u226)) z) z) (j 15 (j 17 (j 18 (r u207) (r u231)) (j 18 (r u208) (r u304))) (j 17 (j 18 (r u209) (r u240)) o))) (by decide +kernel)
private theorem u306 : ¬P 519539712 12384 :=
  win 64 (j 11 (j 5 (j 12 (j 13 (r u302) (r u239)) (j 13 (r u305) (r u247))) z) o) (by decide +kernel)
private theorem u307 : ¬P 519543808 8416 :=
  win 64 (j 11 (j 5 (j 7 (j 13 (r u305) (r u247)) z) z) o) (by decide +kernel)
private theorem u308 : ¬P 519552256 232 :=
  win 8 (j 8 (j 5 (j 6 (j 7 (r u271) (r u276)) (j 7 (r u281) (r u288))) (j 6 (j 7 (r u298) (r u303)) (j 7 (r u306) (r u307)))) o) (by decide +kernel)
private theorem u309 : ¬P 436207624 80740612 :=
  win 8388608 (j 28 z o) (by decide +kernel)
private theorem u310 : ¬P 503316488 15728900 :=
  win 4194304 (j 27 z o) (by decide +kernel)
private theorem u311 : ¬P 507510792 11665668 :=
  win 10616832 (j 26 z (j 22 z (j 28 z o))) (by decide +kernel)
private theorem u312 : ¬P 504365064 14713092 :=
  win 4194304 (j 27 z o) (by decide +kernel)
private theorem u313 : ¬P 508559368 10649860 :=
  win 10649600 (j 26 z (j 20 z (j 22 z (j 28 z o)))) (by decide +kernel)
private theorem u314 : ¬P 517210120 2269444 :=
  win 8192 (j 18 (j 2 z (j 8 z (j 21 (j 15 (j 17 (r u309) z) z) (j 15 (j 17 (r u310) (r u311)) (j 17 (r u312) (r u313)))))) o) (by decide +kernel)
private theorem u315 : ¬P 478158856 40112388 :=
  win 4194304 (j 27 z (j 23 z o)) (by decide +kernel)
private theorem u316 : ¬P 276824072 138674436 :=
  win 4456448 (j 23 z o) (by decide +kernel)
private theorem u317 : ¬P 281018376 136708356 :=
  win 136445952 (j 22 z (j 28 z o)) (by decide +kernel)
private theorem u318 : ¬P 277086216 138551556 :=
  win 134356992 (j 18 z (j 28 z o)) (by decide +kernel)
private theorem u319 : ¬P 281280520 136454404 :=
  win 136454144 (j 18 z (j 22 z (j 28 z o))) (by decide +kernel)
private theorem u320 : ¬P 482607112 35791108 :=
  win 33554432 (j 26 (j 2 z (j 8 z (j 17 (j 13 (j 21 (r u316) z) z) (j 13 (j 21 z (r u317)) (j 21 (r u318) (r u319)))))) o) (by decide +kernel)
private theorem u321 : ¬P 411041800 71565572 :=
  win 71565312 (j 23 z (j 27 z o)) (by decide +kernel)
private theorem u322 : ¬P 415236104 69599492 :=
  win 67371008 (j 23 z (j 27 z o)) (by decide +kernel)
private theorem u323 : ¬P 482615304 35787012 :=
  win 33558528 (j 13 (j 2 z (j 8 z (j 17 (j 21 (j 26 (r u316) (r u321)) z) (j 21 z (j 26 (r u317) (r u322)))))) (j 26 (j 17 z (j 2 z (j 8 z (j 21 (r u318) (r u319))))) o)) (by decide +kernel)
private theorem u324 : ¬P 517218312 2265348 :=
  win 32768 (j 20 (j 8 z (j 21 z (j 2 z (j 17 (j 12 z (r u315)) (j 12 (r u320) (r u323)))))) o) (by decide +kernel)
private theorem u325 : ¬P 444596232 72614148 :=
  win 4456448 (j 23 z (j 27 z o)) (by decide +kernel)
private theorem u326 : ¬P 444858376 72491268 :=
  win 4194304 (j 23 z (j 27 z o)) (by decide +kernel)
private theorem u327 : ¬P 519307272 237828 :=
  win 65536 (j 21 (j 2 z (j 8 z (j 15 (j 13 (j 17 (r u325) z) (j 17 z (r u326))) z))) o) (by decide +kernel)
private theorem u328 : ¬P 369098760 145752324 :=
  win 2097152 (j 26 z o) (by decide +kernel)
private theorem u329 : ¬P 370147336 144736516 :=
  win 2129920 (j 20 z (j 26 z o)) (by decide +kernel)
private theorem u330 : ¬P 511705096 7602436 :=
  win 2097152 (j 26 z o) (by decide +kernel)
private theorem u331 : ¬P 505413640 13697284 :=
  win 5308416 (j 27 z (j 21 z (j 25 z o))) (by decide +kernel)
private theorem u332 : ¬P 513802248 5570820 :=
  win 5570560 (j 27 z (j 21 z (j 23 z (j 25 z o)))) (by decide +kernel)
private theorem u333 : ¬P 100663304 137363716 :=
  win 136314880 (j 26 z o) (by decide +kernel)
private theorem u334 : ¬P 102760456 139526404 :=
  win 5308416 (j 21 z (j 25 z o)) (by decide +kernel)
private theorem u335 : ¬P 101711880 136347908 :=
  win 136347648 (j 20 z (j 26 z o)) (by decide +kernel)
private theorem u336 : ¬P 103809032 138510596 :=
  win 134250496 (j 20 z (j 26 z o)) (by decide +kernel)
private theorem u337 : ¬P 506462216 12681476 :=
  win 8388608 (j 28 (j 2 z (j 8 z (j 15 (j 16 (j 22 (r u333) z) (j 22 z (r u334))) (j 16 (j 22 (r u335) z) (j 22 z (r u336)))))) o) (by decide +kernel)
private theorem u338 : ¬P 519340040 206084 :=
  win 140288 (j 22 (j 2 z (j 8 z (j 16 (j 18 (j 15 (r u328) (r u329)) z) z))) (j 15 (j 2 z (j 8 z (j 16 (j 18 (r u310) (r u330)) (j 18 (r u331) (r u332))))) (j 18 (j 2 z (j 8 z (j 16 (r u312) (r u337)))) o))) (by decide +kernel)
private theorem u339 : ¬P 519549192 3204 :=
  win 2176 (j 8 z (j 16 (j 2 z (j 10 (j 12 (r u314) (r u324)) z)) (j 12 (j 2 z (j 10 (r u327) (r u338))) o))) (by decide +kernel)
private theorem u340 : ¬P 482746376 35721476 :=
  win 33624064 (j 17 (j 2 z (j 8 z (j 13 (j 21 (j 26 (r u316) (r u321)) z) z))) (j 13 (j 2 z (j 8 z (j 21 z (j 26 (r u317) (r u322))))) (j 26 (j 2 z (j 8 z (j 21 (r u318) (r u319)))) o))) (by decide +kernel)
private theorem u341 : ¬P 519446536 102660 :=
  win 32768 (j 20 (j 8 z (j 2 z (j 12 (j 16 (r u320) z) (j 16 (r u323) (r u340))))) o) (by decide +kernel)
private theorem u342 : ¬P 519550216 2212 :=
  win 2208 (j 8 z (j 16 (j 2 z (j 10 (j 12 (r u314) (r u324)) z)) (j 12 (j 2 z (j 10 (r u327) (r u338))) (j 10 (j 2 z (r u341)) o)))) (by decide +kernel)
private theorem u343 : ¬P 519552460 34 :=
  win 2 (j 2 (j 5 (j 6 (r u248) (r u266)) (j 6 (r u267) (r u308))) (j 6 (j 5 (r u339) (r u342)) o)) (by decide +kernel)
private theorem u344 : ¬P 519512064 39168 :=
  win 256 (j 13 (j 15 (j 11 (j 12 (r u286) (r u263)) z) (j 11 (j 12 (r u299) (r u300)) (j 12 (r u282) (r u301)))) o) (by decide +kernel)
private theorem u345 : ¬P 519516160 35200 :=
  win 256 (j 13 (j 7 (j 15 (j 11 (r u263) z) (j 11 (r u300) (r u301))) z) o) (by decide +kernel)
private theorem u346 : ¬P 519551368 1092 :=
  win 1092 (j 7 (j 3 (j 15 (j 11 (r u252) z) (j 11 (r u256) (r u344))) z) (j 11 (j 3 z (j 15 (r u260) (r u261))) (j 15 (j 3 (r u264) (r u265)) (j 3 (r u345) o)))) (by decide +kernel)
private theorem u347 : ¬P 519552424 69 :=
  win 1 (j 5 (j 2 (j 6 (r u248) (r u266)) (j 6 (r u339) (r u346))) o) (by decide +kernel)
private theorem u348 : ¬P 482607368 35790980 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem u349 : ¬P 516161800 3285124 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem u350 : ¬P 518258952 1253508 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem u351 : ¬P 482615560 35786884 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem u352 : ¬P 516169992 3281028 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem u353 : ¬P 482615688 35786820 :=
  win 4164 (j 13 z (j 3 z (j 7 z o))) (by decide +kernel)
private theorem u354 : ¬P 516170120 3280964 :=
  win 4164 (j 13 z (j 3 z (j 7 z o))) (by decide +kernel)
private theorem u355 : ¬P 482746632 35721348 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem u356 : ¬P 411042048 71573640 :=
  win 71565312 (j 23 z (j 27 z o)) (by decide +kernel)
private theorem u357 : ¬P 478150912 40116360 :=
  win 4456448 (j 27 z (j 23 z o)) (by decide +kernel)
private theorem u358 : ¬P 482746760 35721284 :=
  win 69700 (j 13 z (j 3 z (j 7 z (j 17 (j 21 (j 25 (r u356) z) (j 25 z (r u357))) o)))) (by decide +kernel)
private theorem u359 : ¬P 518398216 1118340 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem u360 : ¬P 511705344 7610504 :=
  win 2097152 (j 26 z o) (by decide +kernel)
private theorem u361 : ¬P 513802496 5578888 :=
  win 5570560 (j 27 z (j 21 z (j 23 z (j 25 z o)))) (by decide +kernel)
private theorem u362 : ¬P 518398344 1118276 :=
  win 4164 (j 13 z (j 3 z (j 7 z (j 17 (j 20 (j 16 (r u357) z) (j 16 (r u360) (r u361))) o)))) (by decide +kernel)
private theorem u363 : ¬P 518398350 1118273 :=
  win 1 (j 1 (j 12 (j 6 (j 20 (j 16 (r u348) z) (j 16 (r u349) (r u350))) z) (j 16 (j 6 (j 20 (r u351) (r u352)) (j 20 (r u353) (r u354))) (j 20 (j 6 (r u355) (r u358)) (j 6 (r u359) (r u362))))) o) (by decide +kernel)
private theorem u364 : ¬P 517210376 2269316 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem u365 : ¬P 519307528 237700 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem u366 : ¬P 517218568 2265220 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem u367 : ¬P 517218696 2265156 :=
  win 4164 (j 13 z (j 3 z (j 7 z o))) (by decide +kernel)
private theorem u368 : ¬P 519446792 102532 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem u369 : ¬P 276824320 138682504 :=
  win 4456448 (j 23 z o) (by decide +kernel)
private theorem u370 : ¬P 277086464 138551432 :=
  win 4194304 (j 23 z o) (by decide +kernel)
private theorem u371 : ¬P 281280768 136454280 :=
  win 136445952 (j 18 z (j 22 z (j 28 z o))) (by decide +kernel)
private theorem u372 : ¬P 482607360 35790984 :=
  win 33554432 (j 26 (j 13 z (j 3 z (j 7 z (j 17 (j 21 (r u369) z) (j 21 (r u370) (r u371)))))) o) (by decide +kernel)
private theorem u373 : ¬P 519446920 102468 :=
  win 36932 (j 13 z (j 3 z (j 7 z (j 17 (j 20 (j 16 (r u357) z) (j 16 (r u360) (r u361))) (j 20 (j 16 (r u372) z) o))))) (by decide +kernel)
private theorem u374 : ¬P 519446926 102465 :=
  win 1 (j 1 (j 12 (j 6 (j 15 (j 16 (r u349) (r u350)) (j 16 (r u364) (r u365))) z) (j 16 (j 6 (j 15 (r u352) (r u366)) (j 15 (r u354) (r u367))) (j 6 (j 15 (r u359) (r u368)) (j 15 (r u362) (r u373))))) o) (by decide +kernel)
private theorem u375 : ¬P 478150925 40116386 :=
  win 4456448 (j 27 z (j 23 z o)) (by decide +kernel)
private theorem u376 : ¬P 444596493 72622242 :=
  win 4456448 (j 23 z (j 27 z o)) (by decide +kernel)
private theorem u377 : ¬P 511705357 7610530 :=
  win 2097152 (j 26 z o) (by decide +kernel)
private theorem u378 : ¬P 478159117 40112290 :=
  win 4194304 (j 27 z (j 23 z o)) (by decide +kernel)
private theorem u379 : ¬P 444604685 72618146 :=
  win 4194304 (j 23 z (j 27 z o)) (by decide +kernel)
private theorem u380 : ¬P 511713549 7606434 :=
  win 2097152 (j 26 z o) (by decide +kernel)
private theorem u381 : ¬P 478150926 40116417 :=
  win 4456448 (j 27 z (j 23 z o)) (by decide +kernel)
private theorem u382 : ¬P 444596494 72622273 :=
  win 4456448 (j 23 z (j 27 z o)) (by decide +kernel)
private theorem u383 : ¬P 511705358 7610561 :=
  win 2097152 (j 26 z o) (by decide +kernel)
private theorem u384 : ¬P 478150927 40116448 :=
  win 64 (j 1 z o) (by decide +kernel)
private theorem u385 : ¬P 444596495 72622304 :=
  win 64 (j 1 z o) (by decide +kernel)
private theorem u386 : ¬P 511705359 7610592 :=
  win 2097152 (j 26 z o) (by decide +kernel)
private theorem u387 : ¬P 478159246 40112193 :=
  win 4194304 (j 27 z (j 23 z o)) (by decide +kernel)
private theorem u388 : ¬P 444604814 72618049 :=
  win 4194304 (j 23 z (j 27 z o)) (by decide +kernel)
private theorem u389 : ¬P 511713678 7606337 :=
  win 2097152 (j 26 z o) (by decide +kernel)
private theorem u390 : ¬P 478159247 40112224 :=
  win 4194304 (j 27 z (j 23 z o)) (by decide +kernel)
private theorem u391 : ¬P 444604815 72618080 :=
  win 4194304 (j 23 z (j 27 z o)) (by decide +kernel)
private theorem u392 : ¬P 511713679 7606368 :=
  win 2097152 (j 26 z o) (by decide +kernel)
private theorem u393 : ¬P 444858637 72491170 :=
  win 4194304 (j 23 z (j 27 z o)) (by decide +kernel)
private theorem u394 : ¬P 444866829 72487074 :=
  win 4194304 (j 23 z (j 27 z o)) (by decide +kernel)
private theorem u395 : ¬P 444858638 72491201 :=
  win 4194304 (j 23 z (j 27 z o)) (by decide +kernel)
private theorem u396 : ¬P 444858639 72491232 :=
  win 64 (j 1 z o) (by decide +kernel)
private theorem u397 : ¬P 444866958 72486977 :=
  win 4194304 (j 23 z (j 27 z o)) (by decide +kernel)
private theorem u398 : ¬P 444866959 72487008 :=
  win 4194304 (j 23 z (j 27 z o)) (by decide +kernel)
private theorem u399 : ¬P 518398351 1118304 :=
  win 65536 (j 17 (j 6 (j 5 z (j 12 (j 20 (j 21 z (r u375)) (j 21 (r u376) (r u377))) (j 20 (j 21 z (r u378)) (j 21 (r u379) (r u380))))) (j 12 (j 5 (j 20 (j 21 z (r u381)) (j 21 (r u382) (r u383))) (j 20 (j 21 z (r u384)) (j 21 (r u385) (r u386)))) (j 5 (j 20 (j 21 z (r u387)) (j 21 (r u388) (r u389))) (j 20 (j 21 z (r u390)) (j 21 (r u391) (r u392)))))) (j 21 (j 20 z (j 6 (j 5 z (j 12 (r u393) (r u394))) (j 12 (j 5 (r u395) (r u396)) (j 5 (r u397) (r u398))))) o)) (by decide +kernel)
private theorem u400 : ¬P 512753933 6594722 :=
  win 4456448 (j 27 z (j 23 z o)) (by decide +kernel)
private theorem u401 : ¬P 512762125 6590626 :=
  win 2129920 (j 26 z (j 20 z o)) (by decide +kernel)
private theorem u402 : ¬P 512753934 6594753 :=
  win 4456448 (j 27 z (j 23 z o)) (by decide +kernel)
private theorem u403 : ¬P 512753935 6594784 :=
  win 64 (j 1 z o) (by decide +kernel)
private theorem u404 : ¬P 512762254 6590529 :=
  win 2129920 (j 26 z (j 20 z o)) (by decide +kernel)
private theorem u405 : ¬P 512762255 6590560 :=
  win 2129920 (j 26 z (j 20 z o)) (by decide +kernel)
private theorem u406 : ¬P 519446927 102496 :=
  win 65536 (j 21 (j 15 (j 6 (j 5 z (j 12 (j 17 (r u376) (r u393)) (j 17 (r u379) (r u394)))) (j 12 (j 5 (j 17 (r u382) (r u395)) (j 17 (r u385) (r u396))) (j 5 (j 17 (r u388) (r u397)) (j 17 (r u391) (r u398))))) z) (j 17 (j 6 (j 5 z (j 12 (j 15 (r u377) (r u400)) (j 15 (r u380) (r u401)))) (j 12 (j 5 (j 15 (r u383) (r u402)) (j 15 (r u386) (r u403))) (j 5 (j 15 (r u389) (r u404)) (j 15 (r u392) (r u405))))) o)) (by decide +kernel)
private theorem u407 : ¬P 482607372 35790978 :=
  win 130 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u408 : ¬P 482607374 35791041 :=
  win 128 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u409 : ¬P 516161804 3285122 :=
  win 130 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u410 : ¬P 518258956 1253506 :=
  win 130 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u411 : ¬P 516161806 3285185 :=
  win 128 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u412 : ¬P 518258958 1253569 :=
  win 128 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u413 : ¬P 518402446 1116225 :=
  win 2048 (j 12 (j 20 (j 16 (j 0 (j 6 (r u407) z) (j 6 z (r u408))) z) (j 0 (j 6 (j 16 (r u409) (r u410)) z) (j 6 z (j 16 (r u411) (r u412))))) o) (by decide +kernel)
private theorem u414 : ¬P 402653192 79692036 :=
  win 71303168 (j 27 z o) (by decide +kernel)
private theorem u415 : ¬P 469762056 48234756 :=
  win 44040192 (j 26 z (j 28 z o)) (by decide +kernel)
private theorem u416 : ¬P 406847496 77725956 :=
  win 10616832 (j 22 z (j 28 z o)) (by decide +kernel)
private theorem u417 : ¬P 473956360 44171524 :=
  win 44171264 (j 22 z (j 26 z (j 28 z o))) (by decide +kernel)
private theorem u418 : ¬P 516161544 3285252 :=
  win 1056768 (j 18 (j 2 z (j 8 z (j 21 (j 17 (j 25 (r u414) z) z) (j 17 (j 25 z (r u415)) (j 25 (r u416) (r u417)))))) (j 25 (j 2 z (j 8 z (j 17 (j 21 (r u321) z) (j 21 z (r u322))))) o)) (by decide +kernel)
private theorem u419 : ¬P 518258696 1253636 :=
  win 1122304 (j 21 (j 2 z (j 8 z (j 17 (j 25 (j 18 (r u414) (r u321)) z) z))) (j 18 (j 2 z (j 8 z (j 17 (j 25 z (r u415)) (j 25 (r u416) (r u417))))) (j 25 (j 2 z (j 8 z (j 17 z (r u322)))) o))) (by decide +kernel)
private theorem u420 : ¬P 518402312 1116292 :=
  win 2176 (j 8 z (j 12 (j 2 z (j 20 (j 16 (r u320) z) (j 16 (r u418) (r u419)))) o)) (by decide +kernel)
private theorem u421 : ¬P 478159104 40112264 :=
  win 136 (j 8 z o) (by decide +kernel)
private theorem u422 : ¬P 444604672 72618120 :=
  win 136 (j 8 z o) (by decide +kernel)
private theorem u423 : ¬P 511713536 7606408 :=
  win 136 (j 8 z o) (by decide +kernel)
private theorem u424 : ¬P 478159112 40112260 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem u425 : ¬P 444604680 72618116 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem u426 : ¬P 511713544 7606404 :=
  win 2097152 (j 26 z o) (by decide +kernel)
private theorem u427 : ¬P 478159240 40112196 :=
  win 4164 (j 3 z (j 7 z (j 13 z o))) (by decide +kernel)
private theorem u428 : ¬P 444604808 72618052 :=
  win 4164 (j 3 z (j 7 z (j 13 z o))) (by decide +kernel)
private theorem u429 : ¬P 511713672 7606340 :=
  win 2097152 (j 26 z o) (by decide +kernel)
private theorem u430 : ¬P 444866816 72487048 :=
  win 131208 (j 18 z (j 8 z o)) (by decide +kernel)
private theorem u431 : ¬P 444870912 72485000 :=
  win 133256 (j 18 z (j 8 z (j 12 z o))) (by decide +kernel)
private theorem u432 : ¬P 444866824 72487044 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem u433 : ¬P 444870920 72484996 :=
  win 133248 (j 8 z (j 18 z (j 12 z o))) (by decide +kernel)
private theorem u434 : ¬P 444866952 72486980 :=
  win 4164 (j 13 z (j 3 z (j 7 z o))) (by decide +kernel)
private theorem u435 : ¬P 444871048 72484932 :=
  win 4194304 (j 23 z (j 27 z o)) (by decide +kernel)
private theorem u436 : ¬P 518402440 1116228 :=
  win 65536 (j 17 (j 11 (j 2 (j 6 (j 20 (j 21 z (r u421)) (j 21 (r u422) (r u423))) z) (j 6 (j 20 (j 21 z (r u424)) (j 21 (r u425) (r u426))) (j 20 (j 21 z (r u427)) (j 21 (r u428) (r u429))))) z) (j 21 (j 20 z (j 2 (j 6 (j 11 (r u430) (r u431)) z) (j 6 (j 11 (r u432) (r u433)) (j 11 (r u434) (r u435))))) o)) (by decide +kernel)
private theorem u437 : ¬P 512753672 6586628 :=
  win 4456448 (j 27 z (j 23 z o)) (by decide +kernel)
private theorem u438 : ¬P 519372808 174340 :=
  win 141312 (j 22 (j 2 z (j 8 z (j 16 (j 18 (j 15 (r u328) (r u329)) z) z))) (j 16 (j 2 z (j 8 z (j 15 (j 18 (r u310) (r u330)) (j 18 (r u312) (r u437))))) (j 18 (j 2 z (j 8 z (j 15 (r u331) (r u337)))) o))) (by decide +kernel)
private theorem u439 : ¬P 519516424 34948 :=
  win 128 (j 8 z (j 12 (j 2 z (j 15 (j 11 (r u419) z) (j 11 (r u327) (r u438)))) o)) (by decide +kernel)
private theorem u440 : ¬P 519516552 34884 :=
  win 68 (j 7 (j 3 (j 15 (j 11 (r u252) z) (j 11 (r u256) (r u344))) z) (j 3 (j 11 z (j 15 (r u264) (r u345))) o)) (by decide +kernel)
private theorem u441 : ¬P 519516558 34881 :=
  win 1 (j 1 (j 11 (j 6 (j 15 (r u359) (r u368)) (j 15 (r u362) (r u373))) (j 15 (j 6 (r u420) (r u436)) (j 6 (r u439) (r u440)))) o) (by decide +kernel)
private theorem u442 : ¬P 478159311 40114208 :=
  win 4194304 (j 27 z (j 23 z o)) (by decide +kernel)
private theorem u443 : ¬P 444604879 72620064 :=
  win 4194304 (j 23 z (j 27 z o)) (by decide +kernel)
private theorem u444 : ¬P 511713743 7608352 :=
  win 2097152 (j 26 z o) (by decide +kernel)
private theorem u445 : ¬P 444871054 72484929 :=
  win 4194304 (j 23 z (j 27 z o)) (by decide +kernel)
private theorem u446 : ¬P 444871119 72484896 :=
  win 4194304 (j 23 z (j 27 z o)) (by decide +kernel)
private theorem u447 : ¬P 518402511 1116192 :=
  win 65536 (j 17 (j 5 (j 11 (j 20 (j 21 z (r u387)) (j 21 (r u388) (r u389))) z) (j 11 (j 20 (j 21 z (r u390)) (j 21 (r u391) (r u392))) (j 20 (j 21 z (r u442)) (j 21 (r u443) (r u444))))) (j 21 (j 20 z (j 5 (j 11 (r u397) (r u445)) (j 11 (r u398) (r u446)))) o)) (by decide +kernel)
private theorem u448 : P 519516623 34848 :=
  lose (j 11 (j 5 (j 15 (r u363) (r u374)) (j 15 (r u399) (r u406))) (j 5 (j 15 (r u413) (r u441)) (j 15 (r u447) o))) (by decide +kernel)
private theorem u449 : ¬P 517210381 2269346 :=
  win 128 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u450 : ¬P 517218573 2265250 :=
  win 128 (j 8 z (j 2 z o)) (by decide +kernel)
private theorem u451 : ¬P 519307533 237730 :=
  win 128 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u452 : ¬P 519340301 205986 :=
  win 128 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u453 : ¬P 519446797 102562 :=
  win 128 (j 8 z (j 2 z o)) (by decide +kernel)
private theorem u454 : ¬P 519479565 70818 :=
  win 128 (j 8 z (j 2 z o)) (by decide +kernel)
private theorem u455 : ¬P 517210383 2269408 :=
  win 64 (j 1 z o) (by decide +kernel)
private theorem u456 : ¬P 519307535 237792 :=
  win 64 (j 1 z o) (by decide +kernel)
private theorem u457 : ¬P 517210415 2270400 :=
  win 1088 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u458 : ¬P 519340335 206016 :=
  win 128 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u459 : ¬P 482607373 35791010 :=
  win 128 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u460 : ¬P 482615565 35786914 :=
  win 128 (j 8 z (j 2 z o)) (by decide +kernel)
private theorem u461 : ¬P 482607375 35791072 :=
  win 64 (j 1 z o) (by decide +kernel)
private theorem u462 : ¬P 276824332 138682498 :=
  win 4464770 (j 2 z (j 8 z (j 23 z o))) (by decide +kernel)
private theorem u463 : ¬P 276832524 138678402 :=
  win 134217728 (j 28 z o) (by decide +kernel)
private theorem u464 : ¬P 277086476 138551426 :=
  win 134357122 (j 2 z (j 8 z (j 18 z (j 28 z o)))) (by decide +kernel)
private theorem u465 : ¬P 281280780 136454274 :=
  win 136454274 (j 2 z (j 8 z (j 18 z (j 22 z (j 28 z o))))) (by decide +kernel)
private theorem u466 : ¬P 277094668 138547330 :=
  win 4194304 (j 23 z o) (by decide +kernel)
private theorem u467 : ¬P 281288972 136450178 :=
  win 130 (j 8 z (j 2 z o)) (by decide +kernel)
private theorem u468 : ¬P 276824334 138682561 :=
  win 4456448 (j 23 z o) (by decide +kernel)
private theorem u469 : ¬P 277086478 138551489 :=
  win 4194304 (j 23 z o) (by decide +kernel)
private theorem u470 : ¬P 281280782 136454337 :=
  win 136445952 (j 18 z (j 22 z (j 28 z o))) (by decide +kernel)
private theorem u471 : ¬P 276832652 138678338 :=
  win 134217728 (j 28 z o) (by decide +kernel)
private theorem u472 : ¬P 276832654 138678337 :=
  win 134217728 (j 28 z o) (by decide +kernel)
private theorem u473 : ¬P 277094796 138547266 :=
  win 4194304 (j 23 z o) (by decide +kernel)
private theorem u474 : ¬P 281289100 136450114 :=
  win 136445952 (j 18 z (j 22 z (j 28 z o))) (by decide +kernel)
private theorem u475 : ¬P 277094798 138547265 :=
  win 4194304 (j 23 z o) (by decide +kernel)
private theorem u476 : ¬P 281289102 136450113 :=
  win 136445952 (j 18 z (j 22 z (j 28 z o))) (by decide +kernel)
private theorem u477 : ¬P 482615694 35786817 :=
  win 33554432 (j 26 (j 6 (j 0 (j 17 (j 21 (j 12 (r u462) (r u463)) z) (j 12 (j 21 (r u464) (r u465)) (j 21 (r u466) (r u467)))) z) (j 12 (j 0 z (j 17 (j 21 (r u468) z) (j 21 (r u469) (r u470)))) (j 17 (j 21 (j 0 (r u471) (r u472)) z) (j 0 (j 21 (r u473) (r u474)) (j 21 (r u475) (r u476)))))) o) (by decide +kernel)
private theorem u478 : ¬P 276824333 138682530 :=
  win 4456448 (j 23 z o) (by decide +kernel)
private theorem u479 : ¬P 276832525 138678434 :=
  win 134217728 (j 28 z o) (by decide +kernel)
private theorem u480 : ¬P 277086477 138551458 :=
  win 4194304 (j 23 z o) (by decide +kernel)
private theorem u481 : ¬P 281280781 136454306 :=
  win 136445952 (j 18 z (j 22 z (j 28 z o))) (by decide +kernel)
private theorem u482 : ¬P 277094669 138547362 :=
  win 4194304 (j 23 z o) (by decide +kernel)
private theorem u483 : ¬P 281288973 136450210 :=
  win 136445952 (j 18 z (j 22 z (j 28 z o))) (by decide +kernel)
private theorem u484 : ¬P 276824335 138682592 :=
  win 4456448 (j 23 z o) (by decide +kernel)
private theorem u485 : ¬P 277086479 138551520 :=
  win 4194304 (j 23 z o) (by decide +kernel)
private theorem u486 : ¬P 281280783 136454368 :=
  win 64 (j 1 z o) (by decide +kernel)
private theorem u487 : ¬P 276832655 138678368 :=
  win 134217728 (j 28 z o) (by decide +kernel)
private theorem u488 : ¬P 277094799 138547296 :=
  win 4194304 (j 23 z o) (by decide +kernel)
private theorem u489 : ¬P 281289103 136450144 :=
  win 136445952 (j 18 z (j 22 z (j 28 z o))) (by decide +kernel)
private theorem u490 : ¬P 482615695 35786848 :=
  win 33554432 (j 26 (j 6 (j 5 z (j 17 (j 21 (j 12 (r u478) (r u479)) z) (j 12 (j 21 (r u480) (r u481)) (j 21 (r u482) (r u483))))) (j 12 (j 17 (j 21 (j 5 (r u468) (r u484)) z) (j 5 (j 21 (r u469) (r u470)) (j 21 (r u485) (r u486)))) (j 17 (j 21 (j 5 (r u472) (r u487)) z) (j 5 (j 21 (r u475) (r u476)) (j 21 (r u488) (r u489)))))) o) (by decide +kernel)
private theorem u491 : ¬P 517218703 2265184 :=
  win 32768 (j 20 (j 21 z (j 6 (j 5 z (j 17 (j 12 (r u375) (r u378)) (j 12 (r u459) (r u460)))) (j 12 (j 17 (j 5 (r u381) (r u384)) (j 5 (r u408) (r u461))) (j 17 (j 5 (r u387) (r u390)) (j 5 (r u477) (r u490)))))) o) (by decide +kernel)
private theorem u492 : ¬P 478150959 40117440 :=
  win 4456448 (j 27 z (j 23 z o)) (by decide +kernel)
private theorem u493 : ¬P 482607407 35792064 :=
  win 1088 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u494 : ¬P 478159279 40113216 :=
  win 4194304 (j 27 z (j 23 z o)) (by decide +kernel)
private theorem u495 : ¬P 276824367 138683584 :=
  win 4456448 (j 23 z o) (by decide +kernel)
private theorem u496 : ¬P 277086511 138552512 :=
  win 4194304 (j 23 z o) (by decide +kernel)
private theorem u497 : ¬P 281280815 136455360 :=
  win 1088 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u498 : ¬P 276832687 138679360 :=
  win 134217728 (j 28 z o) (by decide +kernel)
private theorem u499 : ¬P 277094831 138548288 :=
  win 4194304 (j 23 z o) (by decide +kernel)
private theorem u500 : ¬P 281289135 136451136 :=
  win 136445952 (j 18 z (j 22 z (j 28 z o))) (by decide +kernel)
private theorem u501 : ¬P 482615727 35787840 :=
  win 33554432 (j 26 (j 6 (j 10 (j 17 (j 21 (j 12 (r u478) (r u479)) z) (j 12 (j 21 (r u480) (r u481)) (j 21 (r u482) (r u483)))) z) (j 12 (j 17 (j 21 (j 10 (r u484) (r u495)) z) (j 10 (j 21 (r u485) (r u486)) (j 21 (r u496) (r u497)))) (j 17 (j 21 (j 10 (r u487) (r u498)) z) (j 10 (j 21 (r u488) (r u489)) (j 21 (r u499) (r u500)))))) o) (by decide +kernel)
private theorem u502 : ¬P 517218735 2266176 :=
  win 32768 (j 20 (j 21 z (j 6 (j 10 (j 17 (j 12 (r u375) (r u378)) (j 12 (r u459) (r u460))) z) (j 12 (j 17 (j 10 (r u384) (r u492)) (j 10 (r u461) (r u493))) (j 17 (j 10 (r u390) (r u494)) (j 10 (r u490) (r u501)))))) o) (by decide +kernel)
private theorem u503 : P 519479727 70720 :=
  lose (j 6 (j 16 (j 10 (j 12 (r u449) (r u450)) z) (j 12 (j 10 (r u451) (r u452)) (j 10 (r u453) (r u454)))) (j 12 (j 10 (j 16 (r u455) (r u456)) (j 16 (r u457) (r u458))) (j 16 (j 10 (r u491) (r u502)) (j 10 (r u406) o)))) (by decide +kernel)
private theorem u504 : ¬P 15300829582 1283723329 :=
  win 142606336 (j 32 z (j 28 z o)) (by decide +kernel)
private theorem u505 : ¬P 14227087758 2323910721 :=
  win 142606336 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u506 : ¬P 16374571406 243535937 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem u507 : ¬P 15301091726 1283592257 :=
  win 134217728 (j 32 z (j 28 z o)) (by decide +kernel)
private theorem u508 : ¬P 14227349902 2323779649 :=
  win 134217728 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u509 : ¬P 16374833550 243404865 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem u510 : ¬P 15301095822 1283590209 :=
  win 134217728 (j 32 z (j 28 z o)) (by decide +kernel)
private theorem u511 : ¬P 14227353998 2323777601 :=
  win 134217728 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u512 : ¬P 16374837646 243402817 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem u513 : ¬P 15300829583 1283723360 :=
  win 142606336 (j 32 z (j 28 z o)) (by decide +kernel)
private theorem u514 : ¬P 14227087759 2323910752 :=
  win 142606336 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u515 : ¬P 16374571407 243535968 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem u516 : ¬P 15301091727 1283592288 :=
  win 134217728 (j 32 z (j 28 z o)) (by decide +kernel)
private theorem u517 : ¬P 14227349903 2323779680 :=
  win 134217728 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u518 : ¬P 16374833551 243404896 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem u519 : ¬P 15300829647 1283725344 :=
  win 142606336 (j 32 z (j 28 z o)) (by decide +kernel)
private theorem u520 : ¬P 14227087823 2323912736 :=
  win 142606336 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u521 : ¬P 16374571471 243537952 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem u522 : ¬P 15301095887 1283590176 :=
  win 134217728 (j 32 z (j 28 z o)) (by decide +kernel)
private theorem u523 : ¬P 14227354063 2323777568 :=
  win 134217728 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u524 : ¬P 16374837711 243402784 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem u525 : ¬P 14235476366 2319716417 :=
  win 134217728 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u526 : ¬P 14235738510 2319585345 :=
  win 134217728 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u527 : ¬P 14235742606 2319583297 :=
  win 134217728 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u528 : ¬P 14235476367 2319716448 :=
  win 134217728 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u529 : ¬P 14235738511 2319585376 :=
  win 134217728 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u530 : ¬P 14235476431 2319718432 :=
  win 134217728 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u531 : ¬P 14235742671 2319583264 :=
  win 134217728 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u532 : ¬P 16588747215 35784736 :=
  win 2097152 (j 22 (j 5 (j 17 (j 11 (j 25 (j 26 z (r u504)) (j 26 (r u505) (r u506))) z) (j 11 (j 25 (j 26 z (r u507)) (j 26 (r u508) (r u509))) (j 25 (j 26 z (r u510)) (j 26 (r u511) (r u512))))) (j 11 (j 17 (j 25 (j 26 z (r u513)) (j 26 (r u514) (r u515))) (j 25 (j 26 z (r u516)) (j 26 (r u517) (r u518)))) (j 17 (j 25 (j 26 z (r u519)) (j 26 (r u520) (r u521))) (j 25 (j 26 z (r u522)) (j 26 (r u523) (r u524)))))) (j 26 (j 25 z (j 5 (j 17 (j 11 (r u525) z) (j 11 (r u526) (r u527))) (j 11 (j 17 (r u528) (r u529)) (j 17 (r u530) (r u531))))) o)) (by decide +kernel)
private theorem u533 : ¬P 16408125838 211030081 :=
  win 142606336 (j 32 z (j 28 z o)) (by decide +kernel)
private theorem u534 : ¬P 16408387982 210899009 :=
  win 68157440 (j 31 z (j 25 z o)) (by decide +kernel)
private theorem u535 : ¬P 16408392078 210896961 :=
  win 68157440 (j 31 z (j 25 z o)) (by decide +kernel)
private theorem u536 : ¬P 16408125839 211030112 :=
  win 142606336 (j 32 z (j 28 z o)) (by decide +kernel)
private theorem u537 : ¬P 16408387983 210899040 :=
  win 68157440 (j 31 z (j 25 z o)) (by decide +kernel)
private theorem u538 : ¬P 16408125903 211032096 :=
  win 142606336 (j 32 z (j 28 z o)) (by decide +kernel)
private theorem u539 : ¬P 16408392143 210896928 :=
  win 68157440 (j 31 z (j 25 z o)) (by decide +kernel)
private theorem u540 : ¬P 16622301647 3278880 :=
  win 2097152 (j 26 (j 20 (j 5 (j 17 (j 11 (j 22 (r u505) (r u525)) z) (j 11 (j 22 (r u508) (r u526)) (j 22 (r u511) (r u527)))) (j 11 (j 17 (j 22 (r u514) (r u528)) (j 22 (r u517) (r u529))) (j 17 (j 22 (r u520) (r u530)) (j 22 (r u523) (r u531))))) z) (j 22 (j 5 (j 17 (j 11 (j 20 (r u506) (r u533)) z) (j 11 (j 20 (r u509) (r u534)) (j 20 (r u512) (r u535)))) (j 11 (j 17 (j 20 (r u515) (r u536)) (j 20 (r u518) (r u537))) (j 17 (j 20 (r u521) (r u538)) (j 20 (r u524) (r u539))))) o)) (by decide +kernel)
private theorem u541 : ¬P 15443427597 1145315490 :=
  win 8320 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u542 : ¬P 15443435789 1145311394 :=
  win 128 (j 8 z (j 2 z o)) (by decide +kernel)
private theorem u543 : ¬P 16517169421 105128098 :=
  win 8320 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u544 : ¬P 16584278285 40116386 :=
  win 8320 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u545 : ¬P 16517177613 105124002 :=
  win 128 (j 8 z (j 2 z o)) (by decide +kernel)
private theorem u546 : ¬P 16584286477 40112290 :=
  win 128 (j 8 z (j 2 z o)) (by decide +kernel)
private theorem u547 : ¬P 15443689741 1145184418 :=
  win 128 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u548 : ¬P 16517431565 104997026 :=
  win 128 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u549 : ¬P 15443697933 1145180322 :=
  win 128 (j 8 z (j 2 z o)) (by decide +kernel)
private theorem u550 : ¬P 16517439757 104992930 :=
  win 128 (j 8 z (j 2 z o)) (by decide +kernel)
private theorem u551 : ¬P 15447884045 1143087266 :=
  win 128 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u552 : ¬P 15447892237 1143083170 :=
  win 128 (j 8 z (j 2 z o)) (by decide +kernel)
private theorem u553 : ¬P 16588734733 35791010 :=
  win 128 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u554 : ¬P 16588742925 35786914 :=
  win 128 (j 8 z (j 2 z o)) (by decide +kernel)
private theorem u555 : ¬P 15443427599 1145315552 :=
  win 64 (j 1 z o) (by decide +kernel)
private theorem u556 : ¬P 15443427631 1145316544 :=
  win 8320 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u557 : ¬P 16517169423 105128160 :=
  win 64 (j 1 z o) (by decide +kernel)
private theorem u558 : ¬P 16584278287 40116448 :=
  win 64 (j 1 z o) (by decide +kernel)
private theorem u559 : ¬P 16517169455 105129152 :=
  win 8320 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u560 : ¬P 16584278319 40117440 :=
  win 8320 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u561 : ¬P 15443689743 1145184480 :=
  win 64 (j 1 z o) (by decide +kernel)
private theorem u562 : ¬P 16517431567 104997088 :=
  win 64 (j 1 z o) (by decide +kernel)
private theorem u563 : ¬P 15443689775 1145185472 :=
  win 1088 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u564 : ¬P 16517431599 104998080 :=
  win 1088 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u565 : ¬P 15447884047 1143087328 :=
  win 64 (j 1 z o) (by decide +kernel)
private theorem u566 : ¬P 15447884079 1143088320 :=
  win 1088 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u567 : ¬P 16588734735 35791072 :=
  win 64 (j 1 z o) (by decide +kernel)
private theorem u568 : ¬P 16588734767 35792064 :=
  win 1088 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u569 : ¬P 16588747247 35785728 :=
  win 2048 (j 6 (j 10 (j 17 (j 25 (j 21 (j 12 (r u541) (r u542)) z) (j 12 (j 21 (r u543) (r u544)) (j 21 (r u545) (r u546)))) (j 21 (j 12 (j 25 (r u547) (r u548)) (j 25 (r u549) (r u550))) (j 25 (j 12 (r u551) (r u552)) (j 12 (r u553) (r u554))))) z) (j 12 (j 17 (j 25 (j 21 (j 10 (r u555) (r u556)) z) (j 10 (j 21 (r u557) (r u558)) (j 21 (r u559) (r u560)))) (j 21 (j 10 (j 25 (r u561) (r u562)) (j 25 (r u563) (r u564))) (j 25 (j 10 (r u565) (r u566)) (j 10 (r u567) (r u568))))) o)) (by decide +kernel)
private theorem u570 : ¬P 14227087791 2323911744 :=
  win 142606336 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u571 : ¬P 14235476399 2319717440 :=
  win 134217728 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u572 : ¬P 14227349935 2323780672 :=
  win 134217728 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u573 : ¬P 14235738543 2319586368 :=
  win 134217728 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u574 : ¬P 14227087855 2323913728 :=
  win 142606336 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u575 : ¬P 14235476463 2319719424 :=
  win 134217728 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u576 : ¬P 14227354095 2323778560 :=
  win 134217728 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u577 : ¬P 14235742703 2319584256 :=
  win 134217728 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u578 : ¬P 16374571439 243536960 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem u579 : ¬P 16408125871 211031104 :=
  win 142606336 (j 32 z (j 28 z o)) (by decide +kernel)
private theorem u580 : ¬P 16374833583 243405888 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem u581 : ¬P 16408388015 210900032 :=
  win 68157440 (j 31 z (j 25 z o)) (by decide +kernel)
private theorem u582 : ¬P 16374571503 243538944 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem u583 : ¬P 16408125935 211033088 :=
  win 142606336 (j 32 z (j 28 z o)) (by decide +kernel)
private theorem u584 : ¬P 16374837743 243403776 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem u585 : ¬P 16408392175 210897920 :=
  win 68157440 (j 31 z (j 25 z o)) (by decide +kernel)
private theorem u586 : ¬P 16622301679 3279872 :=
  win 2097152 (j 26 (j 20 (j 11 (j 10 (j 17 (j 22 (r u514) (r u528)) (j 22 (r u517) (r u529))) (j 17 (j 22 (r u570) (r u571)) (j 22 (r u572) (r u573)))) (j 17 (j 10 (j 22 (r u520) (r u530)) (j 22 (r u574) (r u575))) (j 10 (j 22 (r u523) (r u531)) (j 22 (r u576) (r u577))))) z) (j 22 (j 11 (j 10 (j 17 (j 20 (r u515) (r u536)) (j 20 (r u518) (r u537))) (j 17 (j 20 (r u578) (r u579)) (j 20 (r u580) (r u581)))) (j 17 (j 10 (j 20 (r u521) (r u538)) (j 20 (r u582) (r u583))) (j 10 (j 20 (r u524) (r u539)) (j 20 (r u584) (r u585))))) o)) (by decide +kernel)
private theorem u587 : ¬P 14235869582 2319519809 :=
  win 134217728 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u588 : ¬P 14235873678 2319517761 :=
  win 134217728 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u589 : ¬P 14235869583 2319519840 :=
  win 134217728 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u590 : ¬P 14235873743 2319517728 :=
  win 134217728 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u591 : ¬P 16588878287 35719200 :=
  win 2097152 (j 22 (j 16 (j 5 (j 11 (j 25 (j 26 z (r u507)) (j 26 (r u508) (r u509))) (j 25 (j 26 z (r u510)) (j 26 (r u511) (r u512)))) (j 11 (j 25 (j 26 z (r u516)) (j 26 (r u517) (r u518))) (j 25 (j 26 z (r u522)) (j 26 (r u523) (r u524))))) z) (j 26 (j 25 z (j 5 (j 11 (j 16 (r u526) (r u587)) (j 16 (r u527) (r u588))) (j 11 (j 16 (r u529) (r u589)) (j 16 (r u531) (r u590))))) o)) (by decide +kernel)
private theorem u592 : ¬P 16588734734 35791041 :=
  win 128 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u593 : ¬P 16622289166 3285185 :=
  win 128 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u594 : ¬P 16624386318 1253569 :=
  win 128 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u595 : ¬P 16622289165 3285154 :=
  win 128 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u596 : ¬P 16624386317 1253538 :=
  win 128 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u597 : ¬P 16622289167 3285216 :=
  win 64 (j 1 z o) (by decide +kernel)
private theorem u598 : ¬P 16624386319 1253600 :=
  win 64 (j 1 z o) (by decide +kernel)
private theorem u599 : ¬P 16622297357 3281058 :=
  win 128 (j 8 z (j 2 z o)) (by decide +kernel)
private theorem u600 : ¬P 16588873997 35721378 :=
  win 128 (j 8 z (j 2 z o)) (by decide +kernel)
private theorem u601 : ¬P 16624525581 1118370 :=
  win 128 (j 8 z (j 2 z o)) (by decide +kernel)
private theorem u602 : ¬P 16624529871 1116192 :=
  win 2048 (j 12 (j 20 (j 16 (j 5 (j 6 z (r u592)) (j 6 (r u553) (r u567))) z) (j 5 (j 6 z (j 16 (r u593) (r u594))) (j 6 (j 16 (r u595) (r u596)) (j 16 (r u597) (r u598))))) (j 6 (j 5 z (j 16 (j 20 (r u554) (r u599)) (j 20 (r u600) (r u601)))) o)) (by decide +kernel)
private theorem u603 : ¬P 15301095919 1283591168 :=
  win 134217728 (j 32 z (j 28 z o)) (by decide +kernel)
private theorem u604 : ¬P 15301097967 1283654656 :=
  win 134217728 (j 32 z (j 28 z o)) (by decide +kernel)
private theorem u605 : ¬P 14227356143 2323842048 :=
  win 134217728 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u606 : ¬P 16374839791 243467264 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem u607 : ¬P 14235875823 2319516672 :=
  win 134217728 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u608 : ¬P 16588880367 35718144 :=
  win 2097152 (j 22 (j 10 (j 16 (j 25 (j 26 z (r u522)) (j 26 (r u523) (r u524))) z) (j 16 (j 25 (j 26 z (r u603)) (j 26 (r u576) (r u584))) (j 25 (j 26 z (r u604)) (j 26 (r u605) (r u606))))) (j 26 (j 25 z (j 10 (j 16 (r u531) (r u590)) (j 16 (r u577) (r u607)))) o)) (by decide +kernel)
private theorem u609 : P 16624531951 1115136 :=
  lose (j 16 (j 10 (j 20 (r u532) (r u540)) (j 20 (r u569) (r u586))) (j 10 (j 20 (r u591) (r u602)) (j 20 (r u608) o))) (by decide +kernel)
private theorem u610 : ¬P 13958643725 2583691682 :=
  win 268435456 (j 33 z o) (by decide +kernel)
private theorem u611 : ¬P 14227079181 2323644834 :=
  win 256 (j 3 z o) (by decide +kernel)
private theorem u612 : ¬P 16106127373 503316898 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem u613 : ¬P 16374562829 243270050 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem u614 : ¬P 16240345101 373293474 :=
  win 256 (j 3 z o) (by decide +kernel)
private theorem u615 : ¬P 16508780557 113246626 :=
  win 256 (j 3 z o) (by decide +kernel)
private theorem u616 : ¬P 16139681805 470811042 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem u617 : ¬P 16408117261 210764194 :=
  win 256 (j 3 z o) (by decide +kernel)
private theorem u618 : ¬P 16273899533 340787618 :=
  win 256 (j 3 z o) (by decide +kernel)
private theorem u619 : ¬P 16542334989 80740770 :=
  win 256 (j 3 z o) (by decide +kernel)
private theorem u620 : ¬P 13958643727 2583691744 :=
  win 268435456 (j 33 z o) (by decide +kernel)
private theorem u621 : ¬P 14227079183 2323644896 :=
  win 128 (j 2 z o) (by decide +kernel)
private theorem u622 : ¬P 13958643855 2583695712 :=
  win 268435456 (j 33 z o) (by decide +kernel)
private theorem u623 : ¬P 14227079311 2323648864 :=
  win 142606336 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u624 : ¬P 13958643759 2583692736 :=
  win 268435456 (j 33 z o) (by decide +kernel)
private theorem u625 : ¬P 14227079215 2323645888 :=
  win 128 (j 2 z o) (by decide +kernel)
private theorem u626 : ¬P 13958643887 2583696704 :=
  win 268435456 (j 33 z o) (by decide +kernel)
private theorem u627 : ¬P 14227079343 2323649856 :=
  win 142606336 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u628 : ¬P 16106127375 503316960 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem u629 : ¬P 16374562831 243270112 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem u630 : ¬P 16240345103 373293536 :=
  win 128 (j 2 z o) (by decide +kernel)
private theorem u631 : ¬P 16508780559 113246688 :=
  win 128 (j 2 z o) (by decide +kernel)
private theorem u632 : ¬P 16139681807 470811104 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem u633 : ¬P 16408117263 210764256 :=
  win 128 (j 2 z o) (by decide +kernel)
private theorem u634 : ¬P 16273899535 340787680 :=
  win 128 (j 2 z o) (by decide +kernel)
private theorem u635 : ¬P 16542334991 80740832 :=
  win 128 (j 2 z o) (by decide +kernel)
private theorem u636 : ¬P 16106127503 503320928 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem u637 : ¬P 16374562959 243274080 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem u638 : ¬P 16240345231 373297504 :=
  win 339738624 (j 31 z (j 27 z (j 33 z o))) (by decide +kernel)
private theorem u639 : ¬P 16508780687 113250656 :=
  win 4416 (j 1 z (j 3 z (j 7 z o))) (by decide +kernel)
private theorem u640 : ¬P 16139681935 470815072 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem u641 : ¬P 16408117391 210768224 :=
  win 142606336 (j 32 z (j 28 z o)) (by decide +kernel)
private theorem u642 : ¬P 16273899663 340791648 :=
  win 4416 (j 1 z (j 3 z (j 7 z o))) (by decide +kernel)
private theorem u643 : ¬P 16542335119 80744800 :=
  win 4416 (j 1 z (j 3 z (j 7 z o))) (by decide +kernel)
private theorem u644 : ¬P 16106127407 503317952 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem u645 : ¬P 16374562863 243271104 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem u646 : ¬P 16240345135 373294528 :=
  win 128 (j 2 z o) (by decide +kernel)
private theorem u647 : ¬P 16508780591 113247680 :=
  win 128 (j 2 z o) (by decide +kernel)
private theorem u648 : ¬P 16139681839 470812096 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem u649 : ¬P 16408117295 210765248 :=
  win 128 (j 2 z o) (by decide +kernel)
private theorem u650 : ¬P 16273899567 340788672 :=
  win 128 (j 2 z o) (by decide +kernel)
private theorem u651 : ¬P 16542335023 80741824 :=
  win 128 (j 2 z o) (by decide +kernel)
private theorem u652 : ¬P 16106127535 503321920 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem u653 : ¬P 16374562991 243275072 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem u654 : ¬P 16240345263 373298496 :=
  win 339738624 (j 31 z (j 27 z (j 33 z o))) (by decide +kernel)
private theorem u655 : ¬P 16508780719 113251648 :=
  win 5440 (j 1 z (j 3 z (j 5 z (j 7 z o)))) (by decide +kernel)
private theorem u656 : ¬P 16139681967 470816064 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem u657 : ¬P 16408117423 210769216 :=
  win 142606336 (j 32 z (j 28 z o)) (by decide +kernel)
private theorem u658 : ¬P 16273899695 340792640 :=
  win 340787200 (j 31 z (j 25 z (j 27 z (j 33 z o)))) (by decide +kernel)
private theorem u659 : ¬P 16542335151 80745792 :=
  win 5440 (j 1 z (j 3 z (j 5 z (j 7 z o)))) (by decide +kernel)
private theorem u660 : ¬P 13958643981 2583699618 :=
  win 268435456 (j 33 z o) (by decide +kernel)
private theorem u661 : ¬P 16106127629 503324834 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem u662 : ¬P 16240345357 373301410 :=
  win 8320 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u663 : ¬P 16139682061 470818978 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem u664 : ¬P 16273899789 340795554 :=
  win 8320 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u665 : ¬P 13958643983 2583699680 :=
  win 268435456 (j 33 z o) (by decide +kernel)
private theorem u666 : ¬P 13958644111 2583703648 :=
  win 268435456 (j 33 z o) (by decide +kernel)
private theorem u667 : ¬P 13958644015 2583700672 :=
  win 268435456 (j 33 z o) (by decide +kernel)
private theorem u668 : ¬P 13958644143 2583704640 :=
  win 268435456 (j 33 z o) (by decide +kernel)
private theorem u669 : ¬P 16106127631 503324896 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem u670 : ¬P 16240345359 373301472 :=
  win 64 (j 1 z o) (by decide +kernel)
private theorem u671 : ¬P 16139682063 470819040 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem u672 : ¬P 16273899791 340795616 :=
  win 64 (j 1 z o) (by decide +kernel)
private theorem u673 : ¬P 16106127759 503328864 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem u674 : ¬P 16240345487 373305440 :=
  win 339738624 (j 31 z (j 27 z (j 33 z o))) (by decide +kernel)
private theorem u675 : ¬P 16139682191 470823008 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem u676 : ¬P 16273899919 340799584 :=
  win 340787200 (j 31 z (j 25 z (j 27 z (j 33 z o)))) (by decide +kernel)
private theorem u677 : ¬P 16106127663 503325888 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem u678 : ¬P 16240345391 373302464 :=
  win 8320 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u679 : ¬P 16139682095 470820032 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem u680 : ¬P 16273899823 340796608 :=
  win 8320 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u681 : ¬P 16106127791 503329856 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem u682 : ¬P 16240345519 373306432 :=
  win 339738624 (j 31 z (j 27 z (j 33 z o))) (by decide +kernel)
private theorem u683 : ¬P 16139682223 470824000 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem u684 : ¬P 16273899951 340800576 :=
  win 340787200 (j 31 z (j 25 z (j 27 z (j 33 z o)))) (by decide +kernel)
private theorem u685 : ¬P 16550732207 72619072 :=
  win 262144 (j 13 (j 6 (j 10 (j 12 (j 26 (j 20 (j 22 (j 23 (r u610) (r u611)) z) z) (j 20 (j 22 (j 23 (r u612) (r u613)) (j 23 (r u614) (r u615))) (j 22 (j 23 (r u616) (r u617)) (j 23 (r u618) (r u619))))) z) z) (j 26 (j 20 (j 22 (j 10 (j 12 (j 23 (r u620) (r u621)) (j 23 (r u622) (r u623))) (j 12 (j 23 (r u624) (r u625)) (j 23 (r u626) (r u627)))) z) z) (j 10 (j 12 (j 20 (j 22 (j 23 (r u628) (r u629)) (j 23 (r u630) (r u631))) (j 22 (j 23 (r u632) (r u633)) (j 23 (r u634) (r u635)))) (j 20 (j 22 (j 23 (r u636) (r u637)) (j 23 (r u638) (r u639))) (j 22 (j 23 (r u640) (r u641)) (j 23 (r u642) (r u643))))) (j 12 (j 20 (j 22 (j 23 (r u644) (r u645)) (j 23 (r u646) (r u647))) (j 22 (j 23 (r u648) (r u649)) (j 23 (r u650) (r u651)))) (j 20 (j 22 (j 23 (r u652) (r u653)) (j 23 (r u654) (r u655))) (j 22 (j 23 (r u656) (r u657)) (j 23 (r u658) (r u659)))))))) (j 23 (j 6 (j 10 (j 12 (j 26 (j 20 (j 22 (r u660) z) z) (j 20 (j 22 (r u661) (r u662)) (j 22 (r u663) (r u664)))) z) z) (j 26 (j 20 (j 22 (j 10 (j 12 (r u665) (r u666)) (j 12 (r u667) (r u668))) z) z) (j 10 (j 12 (j 20 (j 22 (r u669) (r u670)) (j 22 (r u671) (r u672))) (j 20 (j 22 (r u673) (r u674)) (j 22 (r u675) (r u676)))) (j 12 (j 20 (j 22 (r u677) (r u678)) (j 22 (r u679) (r u680))) (j 20 (j 22 (r u681) (r u682)) (j 22 (r u683) (r u684))))))) o)) (by decide +kernel)
private theorem u686 : ¬P 15301083405 1283596450 :=
  win 134217728 (j 32 z (j 28 z o)) (by decide +kernel)
private theorem u687 : ¬P 15300829453 1283723426 :=
  win 142606336 (j 32 z (j 28 z o)) (by decide +kernel)
private theorem u688 : ¬P 15301091597 1283592354 :=
  win 4096 (j 13 z o) (by decide +kernel)
private theorem u689 : ¬P 15301083407 1283596512 :=
  win 64 (j 1 z o) (by decide +kernel)
private theorem u690 : ¬P 15301083439 1283597504 :=
  win 1088 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u691 : ¬P 15300829615 1283724352 :=
  win 142606336 (j 32 z (j 28 z o)) (by decide +kernel)
private theorem u692 : ¬P 15301091759 1283593280 :=
  win 134217728 (j 32 z (j 28 z o)) (by decide +kernel)
private theorem u693 : ¬P 8858370317 4437581986 :=
  win 142606336 (j 28 z o) (by decide +kernel)
private theorem u694 : ¬P 8992588045 4374667426 :=
  win 4366270464 (j 27 z (j 33 z o)) (by decide +kernel)
private theorem u695 : ¬P 8858378509 4437840034 :=
  win 142606336 (j 28 z o) (by decide +kernel)
private theorem u696 : ¬P 8866758925 4433649826 :=
  win 4299423744 (j 23 z (j 33 z o)) (by decide +kernel)
private theorem u697 : ¬P 9000976653 4366540962 :=
  win 4366532608 (j 23 z (j 27 z (j 33 z o))) (by decide +kernel)
private theorem u698 : ¬P 8866767117 4433645730 :=
  win 134217728 (j 28 z o) (by decide +kernel)
private theorem u699 : ¬P 9000984845 4366536866 :=
  win 4366270464 (j 23 z (j 27 z (j 33 z o))) (by decide +kernel)
private theorem u700 : ¬P 8858370318 4437582017 :=
  win 142606336 (j 28 z o) (by decide +kernel)
private theorem u701 : ¬P 8858370319 4437582048 :=
  win 142606336 (j 28 z o) (by decide +kernel)
private theorem u702 : ¬P 8992588046 4374667457 :=
  win 4366270464 (j 27 z (j 33 z o)) (by decide +kernel)
private theorem u703 : ¬P 8866758926 4433649857 :=
  win 4299423744 (j 23 z (j 33 z o)) (by decide +kernel)
private theorem u704 : ¬P 9000976654 4366540993 :=
  win 4366532608 (j 23 z (j 27 z (j 33 z o))) (by decide +kernel)
private theorem u705 : ¬P 8992588047 4374667488 :=
  win 4366270464 (j 27 z (j 33 z o)) (by decide +kernel)
private theorem u706 : ¬P 8866758927 4433649888 :=
  win 4299423744 (j 23 z (j 33 z o)) (by decide +kernel)
private theorem u707 : ¬P 9000976655 4366541024 :=
  win 4366532608 (j 23 z (j 27 z (j 33 z o))) (by decide +kernel)
private theorem u708 : ¬P 8858370446 4437585985 :=
  win 142606336 (j 28 z o) (by decide +kernel)
private theorem u709 : ¬P 8992588174 4374671425 :=
  win 4366270464 (j 27 z (j 33 z o)) (by decide +kernel)
private theorem u710 : ¬P 8858370447 4437586016 :=
  win 142606336 (j 28 z o) (by decide +kernel)
private theorem u711 : ¬P 8992588175 4374671456 :=
  win 4366270464 (j 27 z (j 33 z o)) (by decide +kernel)
private theorem u712 : ¬P 8858378638 4437839937 :=
  win 142606336 (j 28 z o) (by decide +kernel)
private theorem u713 : ¬P 8858378639 4437839968 :=
  win 142606336 (j 28 z o) (by decide +kernel)
private theorem u714 : ¬P 8866767246 4433645633 :=
  win 134217728 (j 28 z o) (by decide +kernel)
private theorem u715 : ¬P 9000984974 4366536769 :=
  win 4366270464 (j 23 z (j 27 z (j 33 z o))) (by decide +kernel)
private theorem u716 : ¬P 8866767247 4433645664 :=
  win 134217728 (j 28 z o) (by decide +kernel)
private theorem u717 : ¬P 9000984975 4366536800 :=
  win 4366270464 (j 23 z (j 27 z (j 33 z o))) (by decide +kernel)
private theorem u718 : ¬P 15443435919 1145311328 :=
  win 1073741824 (j 31 (j 6 (j 5 z (j 18 (j 12 (j 22 (j 26 (r u693) z) (j 26 z (r u694))) z) (j 22 (j 12 z (j 26 (r u695) z)) (j 12 (j 26 (r u696) (r u697)) (j 26 (r u698) (r u699)))))) (j 12 (j 22 (j 18 (j 26 (j 5 (r u700) (r u701)) z) z) (j 5 (j 18 (j 26 z (r u702)) (j 26 (r u703) (r u704))) (j 18 (j 26 z (r u705)) (j 26 (r u706) (r u707))))) (j 18 (j 5 (j 22 (j 26 (r u708) z) (j 26 z (r u709))) (j 22 (j 26 (r u710) z) (j 26 z (r u711)))) (j 22 (j 26 (j 5 (r u712) (r u713)) z) (j 5 (j 26 (r u714) (r u715)) (j 26 (r u716) (r u717))))))) o) (by decide +kernel)
private theorem u719 : ¬P 13153337613 2290098338 :=
  win 2290089984 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u720 : ¬P 13287555341 2227183778 :=
  win 2155872256 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u721 : ¬P 13153337614 2290098369 :=
  win 2290089984 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u722 : ¬P 13287555342 2227183809 :=
  win 2155872256 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u723 : ¬P 13153337742 2290102337 :=
  win 2290089984 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u724 : ¬P 13287555470 2227187777 :=
  win 2155872256 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u725 : ¬P 13153337615 2290098400 :=
  win 2290089984 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u726 : ¬P 13287555343 2227183840 :=
  win 64 (j 1 z o) (by decide +kernel)
private theorem u727 : ¬P 13153337743 2290102368 :=
  win 2290089984 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u728 : ¬P 13287555471 2227187808 :=
  win 2155872256 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u729 : ¬P 15443698063 1145180256 :=
  win 1073872896 (j 18 (j 6 (j 5 z (j 12 (j 22 (j 26 (j 31 (r u693) (r u719)) z) (j 26 z (j 31 (r u694) (r u720)))) z)) (j 5 (j 12 (j 22 (j 26 (j 31 (r u700) (r u721)) z) (j 26 z (j 31 (r u702) (r u722)))) (j 22 (j 26 (j 31 (r u708) (r u723)) z) (j 26 z (j 31 (r u709) (r u724))))) (j 12 (j 22 (j 26 (j 31 (r u701) (r u725)) z) (j 26 z (j 31 (r u705) (r u726)))) (j 22 (j 26 (j 31 (r u710) (r u727)) z) (j 26 z (j 31 (r u711) (r u728))))))) (j 31 (j 6 (j 5 z (j 22 (j 12 z (j 26 (r u695) z)) (j 12 (j 26 (r u696) (r u697)) (j 26 (r u698) (r u699))))) (j 12 (j 22 z (j 5 (j 26 (r u703) (r u704)) (j 26 (r u706) (r u707)))) (j 22 (j 26 (j 5 (r u712) (r u713)) z) (j 5 (j 26 (r u714) (r u715)) (j 26 (r u716) (r u717)))))) o)) (by decide +kernel)
private theorem u730 : ¬P 8858370351 4437583040 :=
  win 142606336 (j 28 z o) (by decide +kernel)
private theorem u731 : ¬P 8992588079 4374668480 :=
  win 4366270464 (j 27 z (j 33 z o)) (by decide +kernel)
private theorem u732 : ¬P 8866758959 4433650880 :=
  win 4299423744 (j 23 z (j 33 z o)) (by decide +kernel)
private theorem u733 : ¬P 9000976687 4366542016 :=
  win 4366532608 (j 23 z (j 27 z (j 33 z o))) (by decide +kernel)
private theorem u734 : ¬P 8858370479 4437587008 :=
  win 142606336 (j 28 z o) (by decide +kernel)
private theorem u735 : ¬P 8992588207 4374672448 :=
  win 4366270464 (j 27 z (j 33 z o)) (by decide +kernel)
private theorem u736 : ¬P 8858378671 4437840960 :=
  win 142606336 (j 28 z o) (by decide +kernel)
private theorem u737 : ¬P 8866767279 4433646656 :=
  win 134217728 (j 28 z o) (by decide +kernel)
private theorem u738 : ¬P 9000985007 4366537792 :=
  win 4366270464 (j 23 z (j 27 z (j 33 z o))) (by decide +kernel)
private theorem u739 : ¬P 15443435951 1145312320 :=
  win 1073741824 (j 31 (j 6 (j 10 (j 18 (j 12 (j 22 (j 26 (r u693) z) (j 26 z (r u694))) z) (j 22 (j 12 z (j 26 (r u695) z)) (j 12 (j 26 (r u696) (r u697)) (j 26 (r u698) (r u699))))) z) (j 12 (j 22 (j 18 (j 26 (j 10 (r u701) (r u730)) z) z) (j 10 (j 18 (j 26 z (r u705)) (j 26 (r u706) (r u707))) (j 18 (j 26 z (r u731)) (j 26 (r u732) (r u733))))) (j 18 (j 10 (j 22 (j 26 (r u710) z) (j 26 z (r u711))) (j 22 (j 26 (r u734) z) (j 26 z (r u735)))) (j 22 (j 26 (j 10 (r u713) (r u736)) z) (j 10 (j 26 (r u716) (r u717)) (j 26 (r u737) (r u738))))))) o) (by decide +kernel)
private theorem u740 : ¬P 13153337647 2290099392 :=
  win 2290089984 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u741 : ¬P 13287555375 2227184832 :=
  win 2155872256 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u742 : ¬P 13153337775 2290103360 :=
  win 2290089984 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u743 : ¬P 13287555503 2227188800 :=
  win 2155872256 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u744 : ¬P 15443698095 1145181248 :=
  win 1073872896 (j 18 (j 6 (j 10 (j 12 (j 22 (j 26 (j 31 (r u693) (r u719)) z) (j 26 z (j 31 (r u694) (r u720)))) z) z) (j 10 (j 12 (j 22 (j 26 (j 31 (r u701) (r u725)) z) (j 26 z (j 31 (r u705) (r u726)))) (j 22 (j 26 (j 31 (r u710) (r u727)) z) (j 26 z (j 31 (r u711) (r u728))))) (j 12 (j 22 (j 26 (j 31 (r u730) (r u740)) z) (j 26 z (j 31 (r u731) (r u741)))) (j 22 (j 26 (j 31 (r u734) (r u742)) z) (j 26 z (j 31 (r u735) (r u743))))))) (j 31 (j 6 (j 10 (j 22 (j 12 z (j 26 (r u695) z)) (j 12 (j 26 (r u696) (r u697)) (j 26 (r u698) (r u699)))) z) (j 12 (j 22 z (j 10 (j 26 (r u706) (r u707)) (j 26 (r u732) (r u733)))) (j 22 (j 26 (j 10 (r u713) (r u736)) z) (j 10 (j 26 (r u716) (r u717)) (j 26 (r u737) (r u738)))))) o)) (by decide +kernel)
private theorem u745 : ¬P 16550994351 72488000 :=
  win 1048576 (j 25 (j 26 z (j 6 (j 10 (j 22 (j 12 (j 17 z (r u686)) (j 17 (r u687) (r u688))) (j 12 (j 17 (r u541) (r u547)) (j 17 (r u542) (r u549)))) z) (j 12 (j 22 (j 17 z (j 10 (r u689) (r u690))) (j 10 (j 17 (r u555) (r u561)) (j 17 (r u556) (r u563)))) (j 22 (j 10 (j 17 (r u513) (r u516)) (j 17 (r u691) (r u692))) (j 10 (j 17 (r u718) (r u729)) (j 17 (r u739) (r u744))))))) o) (by decide +kernel)
private theorem u746 : ¬P 14227079437 2323652770 :=
  win 142606336 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u747 : ¬P 14235468045 2319720610 :=
  win 8320 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u748 : ¬P 14227087629 2323910818 :=
  win 142606336 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u749 : ¬P 14235476237 2319716514 :=
  win 134217728 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u750 : ¬P 14227079439 2323652832 :=
  win 64 (j 1 z o) (by decide +kernel)
private theorem u751 : ¬P 14235468047 2319720672 :=
  win 64 (j 1 z o) (by decide +kernel)
private theorem u752 : ¬P 14227079471 2323653824 :=
  win 142606336 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u753 : ¬P 14235468079 2319721664 :=
  win 8320 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u754 : ¬P 14227079567 2323656800 :=
  win 142606336 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u755 : ¬P 14227079599 2323657792 :=
  win 142606336 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u756 : ¬P 16617841071 7607360 :=
  win 2097152 (j 26 (j 20 (j 6 (j 10 (j 18 (j 12 (j 22 (r u746) z) z) (j 12 (j 22 z (r u747)) (j 22 (r u748) (r u749)))) z) (j 12 (j 10 (j 18 (j 22 (r u750) z) (j 22 z (r u751))) (j 18 (j 22 (r u752) z) (j 22 z (r u753)))) (j 18 (j 22 (j 10 (r u754) (r u755)) z) (j 10 (j 22 (r u514) (r u528)) (j 22 (r u570) (r u571)))))) z) o) (by decide +kernel)
private theorem u757 : ¬P 11811160077 4664066466 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem u758 : ¬P 11844714509 4631560610 :=
  win 256 (j 3 z o) (by decide +kernel)
private theorem u759 : ¬P 11811160333 4664074402 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem u760 : ¬P 11844714765 4631568546 :=
  win 68157440 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u761 : ¬P 11811160079 4664066528 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem u762 : ¬P 11844714511 4631560672 :=
  win 128 (j 2 z o) (by decide +kernel)
private theorem u763 : ¬P 11811160335 4664074464 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem u764 : ¬P 11844714767 4631568608 :=
  win 64 (j 1 z o) (by decide +kernel)
private theorem u765 : ¬P 11811160207 4664070496 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem u766 : ¬P 11844714639 4631564640 :=
  win 68157440 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u767 : ¬P 11811160463 4664078432 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem u768 : ¬P 11844714895 4631572576 :=
  win 68157440 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u769 : ¬P 11811160111 4664067520 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem u770 : ¬P 11844714543 4631561664 :=
  win 128 (j 2 z o) (by decide +kernel)
private theorem u771 : ¬P 11811160367 4664075456 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem u772 : ¬P 11844714799 4631569600 :=
  win 68157440 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u773 : ¬P 11811160239 4664071488 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem u774 : ¬P 11844714671 4631565632 :=
  win 68157440 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u775 : ¬P 11811160495 4664079424 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem u776 : ¬P 11844714927 4631573568 :=
  win 68157440 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u777 : ¬P 16173236237 438305186 :=
  win 256 (j 3 z o) (by decide +kernel)
private theorem u778 : ¬P 16441671693 178258338 :=
  win 256 (j 3 z o) (by decide +kernel)
private theorem u779 : ¬P 16206790669 405799330 :=
  win 256 (j 3 z o) (by decide +kernel)
private theorem u780 : ¬P 16475226125 145752482 :=
  win 256 (j 3 z o) (by decide +kernel)
private theorem u781 : ¬P 16173236239 438305248 :=
  win 128 (j 2 z o) (by decide +kernel)
private theorem u782 : ¬P 16441671695 178258400 :=
  win 128 (j 2 z o) (by decide +kernel)
private theorem u783 : ¬P 16206790671 405799392 :=
  win 128 (j 2 z o) (by decide +kernel)
private theorem u784 : ¬P 16475226127 145752544 :=
  win 128 (j 2 z o) (by decide +kernel)
private theorem u785 : ¬P 16173236367 438309216 :=
  win 169869312 (j 32 z (j 26 z (j 30 z o))) (by decide +kernel)
private theorem u786 : ¬P 16441671823 178262368 :=
  win 4416 (j 1 z (j 3 z (j 7 z o))) (by decide +kernel)
private theorem u787 : ¬P 16206790799 405803360 :=
  win 4416 (j 1 z (j 3 z (j 7 z o))) (by decide +kernel)
private theorem u788 : ¬P 16475226255 145756512 :=
  win 4416 (j 1 z (j 3 z (j 7 z o))) (by decide +kernel)
private theorem u789 : ¬P 16173236271 438306240 :=
  win 128 (j 2 z o) (by decide +kernel)
private theorem u790 : ¬P 16441671727 178259392 :=
  win 128 (j 2 z o) (by decide +kernel)
private theorem u791 : ¬P 16206790703 405800384 :=
  win 128 (j 2 z o) (by decide +kernel)
private theorem u792 : ¬P 16475226159 145753536 :=
  win 128 (j 2 z o) (by decide +kernel)
private theorem u793 : ¬P 16173236399 438310208 :=
  win 169869312 (j 32 z (j 26 z (j 30 z o))) (by decide +kernel)
private theorem u794 : ¬P 16441671855 178263360 :=
  win 178257920 (j 32 z (j 26 z (j 28 z (j 30 z o)))) (by decide +kernel)
private theorem u795 : ¬P 16206790831 405804352 :=
  win 5440 (j 1 z (j 3 z (j 5 z (j 7 z o)))) (by decide +kernel)
private theorem u796 : ¬P 16475226287 145757504 :=
  win 5440 (j 1 z (j 3 z (j 5 z (j 7 z o)))) (by decide +kernel)
private theorem u797 : ¬P 16374563085 243277986 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem u798 : ¬P 16173236493 438313122 :=
  win 8320 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u799 : ¬P 16441671949 178266274 :=
  win 8320 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u800 : ¬P 16374563087 243278048 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem u801 : ¬P 16173236495 438313184 :=
  win 64 (j 1 z o) (by decide +kernel)
private theorem u802 : ¬P 16441671951 178266336 :=
  win 64 (j 1 z o) (by decide +kernel)
private theorem u803 : ¬P 16374563215 243282016 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem u804 : ¬P 16173236623 438317152 :=
  win 169869312 (j 32 z (j 26 z (j 30 z o))) (by decide +kernel)
private theorem u805 : ¬P 16441672079 178270304 :=
  win 178257920 (j 32 z (j 26 z (j 28 z (j 30 z o)))) (by decide +kernel)
private theorem u806 : ¬P 16374563119 243279040 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem u807 : ¬P 16173236527 438314176 :=
  win 8320 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u808 : ¬P 16441671983 178267328 :=
  win 8320 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u809 : ¬P 16374563247 243283008 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem u810 : ¬P 16173236655 438318144 :=
  win 169869312 (j 32 z (j 26 z (j 30 z o))) (by decide +kernel)
private theorem u811 : ¬P 16441672111 178271296 :=
  win 178257920 (j 32 z (j 26 z (j 28 z (j 30 z o)))) (by decide +kernel)
private theorem u812 : ¬P 16206790925 405807266 :=
  win 8320 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u813 : ¬P 16206790927 405807328 :=
  win 64 (j 1 z o) (by decide +kernel)
private theorem u814 : ¬P 3221225485 4395631010 :=
  win 4362076160 (j 31 z o) (by decide +kernel)
private theorem u815 : ¬P 3288334349 4464837026 :=
  win 169869312 (j 26 z (j 30 z o)) (by decide +kernel)
private theorem u816 : ¬P 3254779917 4363125154 :=
  win 4363124736 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u817 : ¬P 3321888781 4432331170 :=
  win 256 (j 3 z o) (by decide +kernel)
private theorem u818 : ¬P 3221225741 4395638946 :=
  win 4362076160 (j 31 z o) (by decide +kernel)
private theorem u819 : ¬P 3288334605 4464844962 :=
  win 169869312 (j 26 z (j 30 z o)) (by decide +kernel)
private theorem u820 : ¬P 3254780173 4363133090 :=
  win 4363124736 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u821 : ¬P 3321889037 4432339106 :=
  win 4296015872 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u822 : ¬P 3221225486 4395631041 :=
  win 4362076481 (j 1 z (j 3 z (j 31 z o))) (by decide +kernel)
private theorem u823 : ¬P 3288334350 4464837057 :=
  win 169869633 (j 1 z (j 3 z (j 26 z (j 30 z o)))) (by decide +kernel)
private theorem u824 : ¬P 3254779918 4363125185 :=
  win 4363125057 (j 1 z (j 3 z (j 25 z (j 31 z o)))) (by decide +kernel)
private theorem u825 : ¬P 3321888782 4432331201 :=
  win 321 (j 1 z (j 3 z o)) (by decide +kernel)
private theorem u826 : ¬P 3221225742 4395638977 :=
  win 4362076160 (j 31 z o) (by decide +kernel)
private theorem u827 : ¬P 3288334606 4464844993 :=
  win 169869312 (j 26 z (j 30 z o)) (by decide +kernel)
private theorem u828 : ¬P 3254780174 4363133121 :=
  win 4363124736 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u829 : ¬P 3321889038 4432339137 :=
  win 4296015872 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u830 : ¬P 3221225614 4395635009 :=
  win 4362080577 (j 1 z (j 3 z (j 7 z (j 31 z o)))) (by decide +kernel)
private theorem u831 : ¬P 3288334478 4464841025 :=
  win 169873729 (j 1 z (j 3 z (j 7 z (j 26 z (j 30 z o))))) (by decide +kernel)
private theorem u832 : ¬P 3254780046 4363129153 :=
  win 4363129153 (j 1 z (j 3 z (j 7 z (j 25 z (j 31 z o))))) (by decide +kernel)
private theorem u833 : ¬P 3321888910 4432335169 :=
  win 4417 (j 1 z (j 3 z (j 7 z o))) (by decide +kernel)
private theorem u834 : ¬P 3221225870 4395642945 :=
  win 4362076160 (j 31 z o) (by decide +kernel)
private theorem u835 : ¬P 3288334734 4464848961 :=
  win 169869312 (j 26 z (j 30 z o)) (by decide +kernel)
private theorem u836 : ¬P 3254780302 4363137089 :=
  win 4363124736 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u837 : ¬P 3321889166 4432343105 :=
  win 4296015872 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u838 : ¬P 3221225487 4395631072 :=
  win 4362076160 (j 31 z o) (by decide +kernel)
private theorem u839 : ¬P 3288334351 4464837088 :=
  win 169869312 (j 26 z (j 30 z o)) (by decide +kernel)
private theorem u840 : ¬P 3254779919 4363125216 :=
  win 4363124736 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u841 : ¬P 3321888783 4432331232 :=
  win 128 (j 2 z o) (by decide +kernel)
private theorem u842 : ¬P 3221225743 4395639008 :=
  win 4362076160 (j 31 z o) (by decide +kernel)
private theorem u843 : ¬P 3288334607 4464845024 :=
  win 169869312 (j 26 z (j 30 z o)) (by decide +kernel)
private theorem u844 : ¬P 3254780175 4363133152 :=
  win 4363124736 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u845 : ¬P 3321889039 4432339168 :=
  win 64 (j 1 z o) (by decide +kernel)
private theorem u846 : ¬P 3221225615 4395635040 :=
  win 4362076160 (j 31 z o) (by decide +kernel)
private theorem u847 : ¬P 3288334479 4464841056 :=
  win 169869312 (j 26 z (j 30 z o)) (by decide +kernel)
private theorem u848 : ¬P 3254780047 4363129184 :=
  win 4363124736 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u849 : ¬P 3321888911 4432335200 :=
  win 4296015872 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u850 : ¬P 3221225871 4395642976 :=
  win 4362076160 (j 31 z o) (by decide +kernel)
private theorem u851 : ¬P 3288334735 4464848992 :=
  win 169869312 (j 26 z (j 30 z o)) (by decide +kernel)
private theorem u852 : ¬P 3254780303 4363137120 :=
  win 4363124736 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u853 : ¬P 3321889167 4432343136 :=
  win 4296015872 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u854 : ¬P 16206791055 405811296 :=
  win 268435456 (j 33 (j 6 (j 5 z (j 12 (j 13 (j 20 (j 21 (j 27 (r u814) z) (j 27 z (r u815))) (j 21 (j 27 (r u816) z) (j 27 z (r u817)))) (j 20 (j 21 (j 27 (r u818) z) (j 27 z (r u819))) (j 21 (j 27 (r u820) z) (j 27 z (r u821))))) z)) (j 5 (j 12 (j 13 (j 20 (j 21 (j 27 (r u822) z) (j 27 z (r u823))) (j 21 (j 27 (r u824) z) (j 27 z (r u825)))) (j 20 (j 21 (j 27 (r u826) z) (j 27 z (r u827))) (j 21 (j 27 (r u828) z) (j 27 z (r u829))))) (j 13 (j 20 (j 21 (j 27 (r u830) z) (j 27 z (r u831))) (j 21 (j 27 (r u832) z) (j 27 z (r u833)))) (j 20 (j 21 (j 27 (r u834) z) (j 27 z (r u835))) (j 21 (j 27 (r u836) z) (j 27 z (r u837)))))) (j 12 (j 13 (j 20 (j 21 (j 27 (r u838) z) (j 27 z (r u839))) (j 21 (j 27 (r u840) z) (j 27 z (r u841)))) (j 20 (j 21 (j 27 (r u842) z) (j 27 z (r u843))) (j 21 (j 27 (r u844) z) (j 27 z (r u845))))) (j 13 (j 20 (j 21 (j 27 (r u846) z) (j 27 z (r u847))) (j 21 (j 27 (r u848) z) (j 27 z (r u849)))) (j 20 (j 21 (j 27 (r u850) z) (j 27 z (r u851))) (j 21 (j 27 (r u852) z) (j 27 z (r u853)))))))) o) (by decide +kernel)
private theorem u855 : ¬P 16206790959 405808320 :=
  win 8320 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u856 : ¬P 3221225519 4395632064 :=
  win 4362076160 (j 31 z o) (by decide +kernel)
private theorem u857 : ¬P 3288334383 4464838080 :=
  win 169869312 (j 26 z (j 30 z o)) (by decide +kernel)
private theorem u858 : ¬P 3254779951 4363126208 :=
  win 4363124736 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u859 : ¬P 3321888815 4432332224 :=
  win 128 (j 2 z o) (by decide +kernel)
private theorem u860 : ¬P 3221225775 4395640000 :=
  win 4362076160 (j 31 z o) (by decide +kernel)
private theorem u861 : ¬P 3288334639 4464846016 :=
  win 169869312 (j 26 z (j 30 z o)) (by decide +kernel)
private theorem u862 : ¬P 3254780207 4363134144 :=
  win 4363124736 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u863 : ¬P 3321889071 4432340160 :=
  win 4296015872 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u864 : ¬P 3221225647 4395636032 :=
  win 4362076160 (j 31 z o) (by decide +kernel)
private theorem u865 : ¬P 3288334511 4464842048 :=
  win 169869312 (j 26 z (j 30 z o)) (by decide +kernel)
private theorem u866 : ¬P 3254780079 4363130176 :=
  win 4363124736 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u867 : ¬P 3321888943 4432336192 :=
  win 4296015872 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u868 : ¬P 3221225903 4395643968 :=
  win 4362076160 (j 31 z o) (by decide +kernel)
private theorem u869 : ¬P 3288334767 4464849984 :=
  win 169869312 (j 26 z (j 30 z o)) (by decide +kernel)
private theorem u870 : ¬P 3254780335 4363138112 :=
  win 4363124736 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u871 : ¬P 3321889199 4432344128 :=
  win 4296015872 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u872 : ¬P 16206791087 405812288 :=
  win 268435456 (j 33 (j 6 (j 10 (j 12 (j 13 (j 20 (j 21 (j 27 (r u814) z) (j 27 z (r u815))) (j 21 (j 27 (r u816) z) (j 27 z (r u817)))) (j 20 (j 21 (j 27 (r u818) z) (j 27 z (r u819))) (j 21 (j 27 (r u820) z) (j 27 z (r u821))))) z) z) (j 10 (j 12 (j 13 (j 20 (j 21 (j 27 (r u838) z) (j 27 z (r u839))) (j 21 (j 27 (r u840) z) (j 27 z (r u841)))) (j 20 (j 21 (j 27 (r u842) z) (j 27 z (r u843))) (j 21 (j 27 (r u844) z) (j 27 z (r u845))))) (j 13 (j 20 (j 21 (j 27 (r u846) z) (j 27 z (r u847))) (j 21 (j 27 (r u848) z) (j 27 z (r u849)))) (j 20 (j 21 (j 27 (r u850) z) (j 27 z (r u851))) (j 21 (j 27 (r u852) z) (j 27 z (r u853)))))) (j 12 (j 13 (j 20 (j 21 (j 27 (r u856) z) (j 27 z (r u857))) (j 21 (j 27 (r u858) z) (j 27 z (r u859)))) (j 20 (j 21 (j 27 (r u860) z) (j 27 z (r u861))) (j 21 (j 27 (r u862) z) (j 27 z (r u863))))) (j 13 (j 20 (j 21 (j 27 (r u864) z) (j 27 z (r u865))) (j 21 (j 27 (r u866) z) (j 27 z (r u867)))) (j 20 (j 21 (j 27 (r u868) z) (j 27 z (r u869))) (j 21 (j 27 (r u870) z) (j 27 z (r u871)))))))) o) (by decide +kernel)
private theorem u873 : ¬P 16618889647 6591552 :=
  win 4489216 (j 27 (j 21 (j 23 (j 6 (j 10 (j 12 (j 13 (j 20 (r u757) (r u758)) (j 20 (r u759) (r u760))) z) z) (j 10 (j 12 (j 13 (j 20 (r u761) (r u762)) (j 20 (r u763) (r u764))) (j 13 (j 20 (r u765) (r u766)) (j 20 (r u767) (r u768)))) (j 12 (j 13 (j 20 (r u769) (r u770)) (j 20 (r u771) (r u772))) (j 13 (j 20 (r u773) (r u774)) (j 20 (r u775) (r u776)))))) z) z) (j 13 (j 6 (j 10 (j 12 (j 20 (j 21 (j 23 (r u612) (r u613)) (j 23 (r u777) (r u778))) (j 21 (j 23 (r u616) (r u617)) (j 23 (r u779) (r u780)))) z) z) (j 10 (j 12 (j 20 (j 21 (j 23 (r u628) (r u629)) (j 23 (r u781) (r u782))) (j 21 (j 23 (r u632) (r u633)) (j 23 (r u783) (r u784)))) (j 20 (j 21 (j 23 (r u636) (r u637)) (j 23 (r u785) (r u786))) (j 21 (j 23 (r u640) (r u641)) (j 23 (r u787) (r u788))))) (j 12 (j 20 (j 21 (j 23 (r u644) (r u645)) (j 23 (r u789) (r u790))) (j 21 (j 23 (r u648) (r u649)) (j 23 (r u791) (r u792)))) (j 20 (j 21 (j 23 (r u652) (r u653)) (j 23 (r u793) (r u794))) (j 21 (j 23 (r u656) (r u657)) (j 23 (r u795) (r u796))))))) (j 20 (j 6 (j 10 (j 12 (j 21 (j 23 (r u661) (r u797)) (j 23 (r u798) (r u799))) z) z) (j 10 (j 12 (j 21 (j 23 (r u669) (r u800)) (j 23 (r u801) (r u802))) (j 21 (j 23 (r u673) (r u803)) (j 23 (r u804) (r u805)))) (j 12 (j 21 (j 23 (r u677) (r u806)) (j 23 (r u807) (r u808))) (j 21 (j 23 (r u681) (r u809)) (j 23 (r u810) (r u811)))))) (j 23 (j 6 (j 10 (j 12 (j 21 (r u663) (r u812)) z) z) (j 10 (j 12 (j 21 (r u671) (r u813)) (j 21 (r u675) (r u854))) (j 12 (j 21 (r u679) (r u855)) (j 21 (r u683) (r u872))))) o)))) (by decide +kernel)
private theorem u874 : ¬P 14227341581 2323783842 :=
  win 134217728 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u875 : ¬P 14235730189 2319589538 :=
  win 4194304 (j 23 z o) (by decide +kernel)
private theorem u876 : ¬P 14227349773 2323779746 :=
  win 4096 (j 13 z o) (by decide +kernel)
private theorem u877 : ¬P 14235738381 2319585442 :=
  win 4198400 (j 13 z (j 23 z o)) (by decide +kernel)
private theorem u878 : ¬P 14227341583 2323783904 :=
  win 64 (j 1 z o) (by decide +kernel)
private theorem u879 : ¬P 14235730191 2319589600 :=
  win 4194304 (j 23 z o) (by decide +kernel)
private theorem u880 : ¬P 14227341615 2323784896 :=
  win 1088 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u881 : ¬P 14235730223 2319590592 :=
  win 4194304 (j 23 z o) (by decide +kernel)
private theorem u882 : ¬P 16374825229 243409058 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem u883 : ¬P 16408379661 210903202 :=
  win 68157440 (j 31 z (j 25 z o)) (by decide +kernel)
private theorem u884 : ¬P 16374571277 243536034 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem u885 : ¬P 16408125709 211030178 :=
  win 142606336 (j 32 z (j 28 z o)) (by decide +kernel)
private theorem u886 : ¬P 16374833421 243404962 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem u887 : ¬P 16408387853 210899106 :=
  win 4096 (j 13 z o) (by decide +kernel)
private theorem u888 : ¬P 16374825231 243409120 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem u889 : ¬P 16408379663 210903264 :=
  win 64 (j 1 z o) (by decide +kernel)
private theorem u890 : ¬P 16374825263 243410112 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem u891 : ¬P 16408379695 210904256 :=
  win 68157440 (j 31 z (j 25 z o)) (by decide +kernel)
private theorem u892 : ¬P 16622297519 3281984 :=
  win 2097152 (j 26 (j 20 (j 6 (j 10 (j 12 (j 17 (j 22 z (r u747)) (j 22 (r u874) (r u875))) (j 17 (j 22 (r u748) (r u749)) (j 22 (r u876) (r u877)))) z) (j 12 (j 10 (j 17 (j 22 z (r u751)) (j 22 (r u878) (r u879))) (j 17 (j 22 z (r u753)) (j 22 (r u880) (r u881)))) (j 10 (j 17 (j 22 (r u514) (r u528)) (j 22 (r u517) (r u529))) (j 17 (j 22 (r u570) (r u571)) (j 22 (r u572) (r u573)))))) z) (j 22 (j 6 (j 10 (j 12 (j 17 z (j 20 (r u882) (r u883))) (j 17 (j 20 (r u884) (r u885)) (j 20 (r u886) (r u887)))) z) (j 12 (j 17 z (j 10 (j 20 (r u888) (r u889)) (j 20 (r u890) (r u891)))) (j 10 (j 17 (j 20 (r u515) (r u536)) (j 20 (r u518) (r u537))) (j 17 (j 20 (r u578) (r u579)) (j 20 (r u580) (r u581)))))) o)) (by decide +kernel)
private theorem u893 : ¬P 16550723854 72622273 :=
  win 8320 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u894 : ¬P 16550985998 72491201 :=
  win 128 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u895 : ¬P 14227079432 2323652740 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem u896 : ¬P 14235468040 2319720580 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem u897 : ¬P 14227079560 2323656772 :=
  win 4164 (j 3 z (j 7 z o)) (by decide +kernel)
private theorem u898 : ¬P 14227087624 2323910788 :=
  win 266244 (j 3 z (j 13 z o)) (by decide +kernel)
private theorem u899 : ¬P 14235476232 2319716484 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem u900 : ¬P 14227087752 2323910724 :=
  win 266308 (j 3 z (j 7 z (j 13 z o))) (by decide +kernel)
private theorem u901 : ¬P 14235476360 2319716420 :=
  win 4164 (j 3 z (j 7 z (j 13 z o))) (by decide +kernel)
private theorem u902 : ¬P 16374563080 243277956 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem u903 : ¬P 16408117512 210772100 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem u904 : ¬P 16508780808 113254532 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem u905 : ¬P 16542335240 80748676 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem u906 : ¬P 16517169416 105128068 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem u907 : ¬P 16550723848 72622212 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem u908 : ¬P 16374563208 243281988 :=
  win 4164 (j 3 z (j 7 z o)) (by decide +kernel)
private theorem u909 : ¬P 16508780936 113258564 :=
  win 4164 (j 3 z (j 7 z o)) (by decide +kernel)
private theorem u910 : ¬P 16408117640 210776132 :=
  win 4164 (j 3 z (j 7 z o)) (by decide +kernel)
private theorem u911 : ¬P 16542335368 80752708 :=
  win 4164 (j 3 z (j 7 z o)) (by decide +kernel)
private theorem u912 : ¬P 16374571272 243536004 :=
  win 266244 (j 3 z (j 13 z o)) (by decide +kernel)
private theorem u913 : ¬P 16408125704 211030148 :=
  win 266244 (j 3 z (j 13 z o)) (by decide +kernel)
private theorem u914 : ¬P 16374571400 243535940 :=
  win 266308 (j 3 z (j 7 z (j 13 z o))) (by decide +kernel)
private theorem u915 : ¬P 16408125832 211030084 :=
  win 266308 (j 3 z (j 7 z (j 13 z o))) (by decide +kernel)
private theorem u916 : ¬P 16517177608 105123972 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem u917 : ¬P 16550732040 72618116 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem u918 : ¬P 16517177736 105123908 :=
  win 4164 (j 3 z (j 7 z (j 13 z o))) (by decide +kernel)
private theorem u919 : ¬P 16550732168 72618052 :=
  win 4164 (j 3 z (j 7 z (j 13 z o))) (by decide +kernel)
private theorem u920 : ¬P 16550732174 72618049 :=
  win 1 (j 1 (j 26 (j 20 (j 12 (j 6 (j 18 (j 22 (r u895) z) (j 22 z (r u896))) z) (j 18 (j 6 z (j 22 (r u897) z)) (j 6 (j 22 (r u898) (r u899)) (j 22 (r u900) (r u901))))) z) (j 12 (j 6 (j 22 (j 18 (j 20 (r u902) (r u903)) z) (j 18 (j 20 (r u904) (r u905)) (j 20 (r u906) (r u907)))) z) (j 18 (j 6 z (j 20 (j 22 (r u908) (r u909)) (j 22 (r u910) (r u911)))) (j 22 (j 6 (j 20 (r u912) (r u913)) (j 20 (r u914) (r u915))) (j 6 (j 20 (r u916) (r u917)) (j 20 (r u918) (r u919))))))) o) (by decide +kernel)
private theorem u921 : ¬P 14227079436 2323652738 :=
  win 8322 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u922 : ¬P 14227079564 2323656770 :=
  win 142606336 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u923 : ¬P 16374563084 243277954 :=
  win 8322 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u924 : ¬P 16508780812 113254530 :=
  win 8322 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u925 : ¬P 16408117516 210772098 :=
  win 8322 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u926 : ¬P 16542335244 80748674 :=
  win 8322 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u927 : ¬P 16374563212 243281986 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem u928 : ¬P 16508780940 113258562 :=
  win 8194 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u929 : ¬P 16408117644 210776130 :=
  win 142606336 (j 32 z (j 28 z o)) (by decide +kernel)
private theorem u930 : ¬P 16542335372 80752706 :=
  win 8194 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u931 : ¬P 16550994318 72486977 :=
  win 131073 (j 18 (j 26 (j 20 (j 22 (j 1 (j 6 (j 12 (r u895) z) (j 12 z (r u897))) (j 6 (j 12 (r u921) z) (j 12 z (r u922)))) z) z) (j 1 (j 6 (j 12 (j 20 (j 22 (r u902) (r u904)) (j 22 (r u903) (r u905))) z) (j 12 z (j 20 (j 22 (r u908) (r u909)) (j 22 (r u910) (r u911))))) (j 6 (j 12 (j 20 (j 22 (r u923) (r u924)) (j 22 (r u925) (r u926))) z) (j 12 z (j 20 (j 22 (r u927) (r u928)) (j 22 (r u929) (r u930))))))) (j 1 (j 26 (j 20 (j 12 (j 22 z (j 6 (r u896) z)) (j 6 (j 22 (r u898) (r u899)) (j 22 (r u900) (r u901)))) z) (j 12 (j 22 z (j 6 (j 20 (r u906) (r u907)) z)) (j 22 (j 6 (j 20 (r u912) (r u913)) (j 20 (r u914) (r u915))) (j 6 (j 20 (r u916) (r u917)) (j 20 (r u918) (r u919)))))) o)) (by decide +kernel)
private theorem u932 : ¬P 16617832718 7610561 :=
  win 8320 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u933 : ¬P 16618881294 6594753 :=
  win 8320 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u934 : ¬P 16623337742 2269377 :=
  win 128 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u935 : ¬P 14235468044 2319720578 :=
  win 8322 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u936 : ¬P 14227087628 2323910786 :=
  win 142606336 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u937 : ¬P 14235476236 2319716482 :=
  win 130 (j 8 z (j 2 z o)) (by decide +kernel)
private theorem u938 : ¬P 14227079438 2323652801 :=
  win 142606336 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u939 : ¬P 14235468046 2319720641 :=
  win 8320 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u940 : ¬P 14227079566 2323656769 :=
  win 142606336 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u941 : ¬P 14227087756 2323910722 :=
  win 142606336 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u942 : ¬P 14235476364 2319716418 :=
  win 134217728 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u943 : ¬P 16617841038 7606337 :=
  win 2097152 (j 26 (j 20 (j 6 (j 0 (j 18 (j 12 (j 22 (r u921) z) z) (j 12 (j 22 z (r u935)) (j 22 (r u936) (r u937)))) z) (j 12 (j 0 z (j 18 (j 22 (r u938) z) (j 22 z (r u939)))) (j 18 (j 22 (j 0 (r u922) (r u940)) z) (j 0 (j 22 (r u941) (r u942)) (j 22 (r u505) (r u525)))))) z) o) (by decide +kernel)
private theorem u944 : ¬P 16475226376 145760388 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem u945 : ¬P 16476274952 144744580 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem u946 : ¬P 16609444104 15736964 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem u947 : ¬P 16617832712 7610500 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem u948 : ¬P 16610492680 14721156 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem u949 : ¬P 16618881288 6594692 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem u950 : ¬P 16475226504 145764420 :=
  win 4164 (j 3 z (j 7 z o)) (by decide +kernel)
private theorem u951 : ¬P 16609444232 15740996 :=
  win 4164 (j 3 z (j 7 z o)) (by decide +kernel)
private theorem u952 : ¬P 16476275080 144748612 :=
  win 4164 (j 3 z (j 7 z o)) (by decide +kernel)
private theorem u953 : ¬P 16610492808 14725188 :=
  win 4164 (j 3 z (j 7 z o)) (by decide +kernel)
private theorem u954 : ¬P 16475234568 146018436 :=
  win 266244 (j 3 z (j 13 z o)) (by decide +kernel)
private theorem u955 : ¬P 16476283144 145002628 :=
  win 266244 (j 3 z (j 13 z o)) (by decide +kernel)
private theorem u956 : ¬P 16475234696 146018372 :=
  win 266308 (j 3 z (j 7 z (j 13 z o))) (by decide +kernel)
private theorem u957 : ¬P 16476283272 145002564 :=
  win 266308 (j 3 z (j 7 z (j 13 z o))) (by decide +kernel)
private theorem u958 : ¬P 16617840904 7606404 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem u959 : ¬P 16618889480 6590596 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem u960 : ¬P 16617841032 7606340 :=
  win 4164 (j 3 z (j 7 z (j 13 z o))) (by decide +kernel)
private theorem u961 : ¬P 16618889608 6590532 :=
  win 4164 (j 3 z (j 7 z (j 13 z o))) (by decide +kernel)
private theorem u962 : ¬P 16618889614 6590529 :=
  win 1 (j 1 (j 12 (j 6 (j 21 (j 15 (j 22 (j 18 (r u903) z) (j 18 (r u905) (r u907))) z) (j 22 (j 18 (j 15 (r u944) (r u945)) z) (j 15 (j 18 (r u946) (r u947)) (j 18 (r u948) (r u949))))) z) (j 18 (j 6 z (j 21 (j 15 (j 22 (r u910) (r u911)) z) (j 15 (j 22 (r u950) (r u951)) (j 22 (r u952) (r u953))))) (j 21 (j 15 (j 22 (j 6 (r u913) (r u915)) (j 6 (r u917) (r u919))) z) (j 22 (j 6 (j 15 (r u954) (r u955)) (j 15 (r u956) (r u957))) (j 6 (j 15 (r u958) (r u959)) (j 15 (r u960) (r u961))))))) o) (by decide +kernel)
private theorem u963 : ¬P 16584278280 40116356 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem u964 : ¬P 16517431560 104996996 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem u965 : ¬P 16550985992 72491140 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem u966 : ¬P 16588734728 35790980 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem u967 : ¬P 16622289160 3285124 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem u968 : ¬P 16584286472 40112260 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem u969 : ¬P 16584286600 40112196 :=
  win 4164 (j 3 z (j 7 z (j 13 z o))) (by decide +kernel)
private theorem u970 : ¬P 16517439752 104992900 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem u971 : ¬P 16550994184 72487044 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem u972 : ¬P 16517439880 104992836 :=
  win 4164 (j 13 z (j 3 z (j 7 z o))) (by decide +kernel)
private theorem u973 : ¬P 16550994312 72486980 :=
  win 4164 (j 13 z (j 3 z (j 7 z o))) (by decide +kernel)
private theorem u974 : ¬P 16588742920 35786884 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem u975 : ¬P 16622297352 3281028 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem u976 : ¬P 16588743048 35786820 :=
  win 4164 (j 13 z (j 3 z (j 7 z o))) (by decide +kernel)
private theorem u977 : ¬P 16622297480 3280964 :=
  win 4164 (j 13 z (j 3 z (j 7 z o))) (by decide +kernel)
private theorem u978 : ¬P 16622297486 3280961 :=
  win 1 (j 1 (j 12 (j 6 (j 17 (j 20 (j 21 (r u906) (r u963)) (j 21 (r u907) (r u947))) (j 21 (j 20 (r u964) (r u965)) (j 20 (r u966) (r u967)))) z) (j 17 (j 6 (j 20 (j 21 (r u916) (r u968)) (j 21 (r u917) (r u958))) (j 20 (j 21 (r u918) (r u969)) (j 21 (r u919) (r u960)))) (j 21 (j 6 (j 20 (r u970) (r u971)) (j 20 (r u972) (r u973))) (j 6 (j 20 (r u974) (r u975)) (j 20 (r u976) (r u977)))))) o) (by decide +kernel)
private theorem u979 : ¬P 16623337736 2269316 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem u980 : ¬P 16623345928 2265220 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem u981 : ¬P 16623346056 2265156 :=
  win 4164 (j 13 z (j 3 z (j 7 z o))) (by decide +kernel)
private theorem u982 : ¬P 16623346062 2265153 :=
  win 1 (j 1 (j 21 (j 15 (j 12 (j 6 (j 17 (r u907) (r u965)) z) (j 6 (j 17 (r u917) (r u971)) (j 17 (r u919) (r u973)))) z) (j 12 (j 6 (j 17 (j 15 (r u947) (r u949)) (j 15 (r u967) (r u979))) z) (j 17 (j 6 (j 15 (r u958) (r u959)) (j 15 (r u960) (r u961))) (j 6 (j 15 (r u975) (r u980)) (j 15 (r u977) (r u981)))))) o) (by decide +kernel)
private theorem u983 : ¬P 16623346095 2266176 :=
  win 1024 (j 5 (j 6 z (j 21 (j 15 (j 12 (j 17 (r u893) (r u894)) (j 17 (r u920) (r u931))) z) (j 12 (j 17 (j 15 (r u932) (r u933)) (j 15 (r u593) (r u934))) (j 17 (j 15 (r u943) (r u962)) (j 15 (r u978) (r u982)))))) o) (by decide +kernel)
private theorem u984 : ¬P 16508780813 113254562 :=
  win 8320 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u985 : ¬P 16408117517 210772130 :=
  win 142606336 (j 32 z (j 28 z o)) (by decide +kernel)
private theorem u986 : ¬P 16542335245 80748706 :=
  win 8320 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u987 : ¬P 16550723853 72622242 :=
  win 8320 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u988 : ¬P 16550732045 72618146 :=
  win 128 (j 8 z (j 2 z o)) (by decide +kernel)
private theorem u989 : ¬P 16550732271 72621056 :=
  win 2048 (j 6 (j 10 (j 26 (j 20 (j 18 (j 12 (j 22 (r u746) z) z) (j 12 (j 22 z (r u747)) (j 22 (r u748) (r u749)))) z) (j 18 (j 12 (j 20 (j 22 (r u797) (r u984)) (j 22 (r u985) (r u986))) z) (j 22 (j 12 z (j 20 (r u884) (r u885))) (j 12 (j 20 (r u543) (r u987)) (j 20 (r u545) (r u988)))))) z) o) (by decide +kernel)
private theorem u990 : ¬P 14227079503 2323654816 :=
  win 142606336 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u991 : ¬P 14235468111 2319722656 :=
  win 10400 (j 2 z (j 0 z (j 6 z (j 8 z o)))) (by decide +kernel)
private theorem u992 : ¬P 14227079535 2323655808 :=
  win 142606336 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u993 : ¬P 14235468143 2319723648 :=
  win 134217728 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u994 : ¬P 14227079631 2323658784 :=
  win 142606336 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u995 : ¬P 14227079663 2323659776 :=
  win 142606336 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u996 : ¬P 16617841135 7609344 :=
  win 2097152 (j 26 (j 20 (j 12 (j 10 (j 11 (j 18 (j 22 (r u750) z) (j 22 z (r u751))) (j 18 (j 22 (r u990) z) (j 22 z (r u991)))) (j 11 (j 18 (j 22 (r u752) z) (j 22 z (r u753))) (j 18 (j 22 (r u992) z) (j 22 z (r u993))))) (j 18 (j 22 (j 10 (j 11 (r u754) (r u994)) (j 11 (r u755) (r u995))) z) (j 10 (j 11 (j 22 (r u514) (r u528)) (j 22 (r u520) (r u530))) (j 11 (j 22 (r u570) (r u571)) (j 22 (r u574) (r u575)))))) z) o) (by decide +kernel)
private theorem u997 : ¬P 13958643723 2583691620 :=
  win 268435456 (j 33 z o) (by decide +kernel)
private theorem u998 : ¬P 14227079179 2323644772 :=
  win 64 (j 1 z o) (by decide +kernel)
private theorem u999 : ¬P 13958643755 2583692612 :=
  win 268435456 (j 33 z o) (by decide +kernel)
private theorem u1000 : ¬P 14227079211 2323645764 :=
  win 142606336 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u1001 : ¬P 16106127371 503316836 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem u1002 : ¬P 16374562827 243269988 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem u1003 : ¬P 16240345099 373293412 :=
  win 64 (j 1 z o) (by decide +kernel)
private theorem u1004 : ¬P 16508780555 113246564 :=
  win 64 (j 1 z o) (by decide +kernel)
private theorem u1005 : ¬P 16139681803 470810980 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem u1006 : ¬P 16408117259 210764132 :=
  win 64 (j 1 z o) (by decide +kernel)
private theorem u1007 : ¬P 16273899531 340787556 :=
  win 64 (j 1 z o) (by decide +kernel)
private theorem u1008 : ¬P 16542334987 80740708 :=
  win 64 (j 1 z o) (by decide +kernel)
private theorem u1009 : ¬P 16106127403 503317828 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem u1010 : ¬P 16374562859 243270980 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem u1011 : ¬P 16240345131 373294404 :=
  win 1088 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u1012 : ¬P 16508780587 113247556 :=
  win 1088 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u1013 : ¬P 16139681835 470811972 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem u1014 : ¬P 16408117291 210765124 :=
  win 142606336 (j 32 z (j 28 z o)) (by decide +kernel)
private theorem u1015 : ¬P 16273899563 340788548 :=
  win 1088 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u1016 : ¬P 16542335019 80741700 :=
  win 1088 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u1017 : ¬P 13958643791 2583693728 :=
  win 268435456 (j 33 z o) (by decide +kernel)
private theorem u1018 : ¬P 14227079247 2323646880 :=
  win 142606336 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u1019 : ¬P 13958644047 2583701664 :=
  win 268435456 (j 33 z o) (by decide +kernel)
private theorem u1020 : ¬P 16508780815 113254624 :=
  win 64 (j 1 z o) (by decide +kernel)
private theorem u1021 : ¬P 16408117519 210772192 :=
  win 64 (j 1 z o) (by decide +kernel)
private theorem u1022 : ¬P 16542335247 80748768 :=
  win 64 (j 1 z o) (by decide +kernel)
private theorem u1023 : ¬P 16106127439 503318944 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem u1024 : ¬P 16374562895 243272096 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem u1025 : ¬P 16240345167 373295520 :=
  win 339738624 (j 31 z (j 27 z (j 33 z o))) (by decide +kernel)
private theorem u1026 : ¬P 16508780623 113248672 :=
  win 2208 (j 2 z (j 0 z (j 6 z o))) (by decide +kernel)
private theorem u1027 : ¬P 16139681871 470813088 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem u1028 : ¬P 16408117327 210766240 :=
  win 142606336 (j 32 z (j 28 z o)) (by decide +kernel)
private theorem u1029 : ¬P 16273899599 340789664 :=
  win 2208 (j 2 z (j 0 z (j 6 z o))) (by decide +kernel)
private theorem u1030 : ¬P 16542335055 80742816 :=
  win 2208 (j 2 z (j 0 z (j 6 z o))) (by decide +kernel)
private theorem u1031 : ¬P 16106127695 503326880 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem u1032 : ¬P 16374563151 243280032 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem u1033 : ¬P 16240345423 373303456 :=
  win 339738624 (j 31 z (j 27 z (j 33 z o))) (by decide +kernel)
private theorem u1034 : ¬P 16508780879 113256608 :=
  win 10400 (j 2 z (j 0 z (j 6 z (j 8 z o)))) (by decide +kernel)
private theorem u1035 : ¬P 16139682127 470821024 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem u1036 : ¬P 16408117583 210774176 :=
  win 142606336 (j 32 z (j 28 z o)) (by decide +kernel)
private theorem u1037 : ¬P 16273899855 340797600 :=
  win 340787200 (j 31 z (j 25 z (j 27 z (j 33 z o)))) (by decide +kernel)
private theorem u1038 : ¬P 16542335311 80750752 :=
  win 10400 (j 2 z (j 0 z (j 6 z (j 8 z o)))) (by decide +kernel)
private theorem u1039 : ¬P 13958643823 2583694720 :=
  win 268435456 (j 33 z o) (by decide +kernel)
private theorem u1040 : ¬P 14227079279 2323647872 :=
  win 142606336 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u1041 : ¬P 16106127471 503319936 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem u1042 : ¬P 16374562927 243273088 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem u1043 : ¬P 16240345199 373296512 :=
  win 339738624 (j 31 z (j 27 z (j 33 z o))) (by decide +kernel)
private theorem u1044 : ¬P 12884901899 2550137188 :=
  win 2281701376 (j 32 z o) (by decide +kernel)
private theorem u1045 : ¬P 13153337355 2290090340 :=
  win 2290089984 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u1046 : ¬P 13019119627 2487222628 :=
  win 339738624 (j 27 z (j 33 z o)) (by decide +kernel)
private theorem u1047 : ¬P 13287555083 2227175780 :=
  win 64 (j 1 z o) (by decide +kernel)
private theorem u1048 : ¬P 12884901931 2550138180 :=
  win 2281701376 (j 32 z o) (by decide +kernel)
private theorem u1049 : ¬P 13153337387 2290091332 :=
  win 2290089984 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u1050 : ¬P 13019119659 2487223620 :=
  win 339738624 (j 27 z (j 33 z o)) (by decide +kernel)
private theorem u1051 : ¬P 13287555115 2227176772 :=
  win 2155872256 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u1052 : ¬P 12884901895 2550137064 :=
  win 2281701544 (j 0 z (j 2 z (j 32 z o))) (by decide +kernel)
private theorem u1053 : ¬P 13153337351 2290090216 :=
  win 2290090152 (j 0 z (j 2 z (j 28 z (j 32 z o)))) (by decide +kernel)
private theorem u1054 : ¬P 13019119623 2487222504 :=
  win 339738792 (j 0 z (j 2 z (j 27 z (j 33 z o)))) (by decide +kernel)
private theorem u1055 : ¬P 13287555079 2227175656 :=
  win 168 (j 0 z (j 2 z o)) (by decide +kernel)
private theorem u1056 : ¬P 12884901959 2550139048 :=
  win 2281703592 (j 0 z (j 2 z (j 6 z (j 32 z o)))) (by decide +kernel)
private theorem u1057 : ¬P 13153337415 2290092200 :=
  win 2290092200 (j 0 z (j 2 z (j 6 z (j 28 z (j 32 z o))))) (by decide +kernel)
private theorem u1058 : ¬P 13019119687 2487224488 :=
  win 339740840 (j 0 z (j 2 z (j 6 z (j 27 z (j 33 z o))))) (by decide +kernel)
private theorem u1059 : ¬P 13287555143 2227177640 :=
  win 2216 (j 0 z (j 2 z (j 6 z o))) (by decide +kernel)
private theorem u1060 : ¬P 12884901927 2550138056 :=
  win 2281701376 (j 32 z o) (by decide +kernel)
private theorem u1061 : ¬P 13153337383 2290091208 :=
  win 2290089984 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u1062 : ¬P 13019119655 2487223496 :=
  win 339738624 (j 27 z (j 33 z o)) (by decide +kernel)
private theorem u1063 : ¬P 13287555111 2227176648 :=
  win 2155872256 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u1064 : ¬P 12884901991 2550140040 :=
  win 2281701376 (j 32 z o) (by decide +kernel)
private theorem u1065 : ¬P 13153337447 2290093192 :=
  win 2290089984 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u1066 : ¬P 13019119719 2487225480 :=
  win 339738624 (j 27 z (j 33 z o)) (by decide +kernel)
private theorem u1067 : ¬P 13287555175 2227178632 :=
  win 2155872256 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u1068 : ¬P 12884901903 2550137312 :=
  win 2281701376 (j 32 z o) (by decide +kernel)
private theorem u1069 : ¬P 13153337359 2290090464 :=
  win 2290089984 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u1070 : ¬P 13019119631 2487222752 :=
  win 339738624 (j 27 z (j 33 z o)) (by decide +kernel)
private theorem u1071 : ¬P 13287555087 2227175904 :=
  win 128 (j 2 z o) (by decide +kernel)
private theorem u1072 : ¬P 12884901967 2550139296 :=
  win 2281701376 (j 32 z o) (by decide +kernel)
private theorem u1073 : ¬P 13153337423 2290092448 :=
  win 2290089984 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u1074 : ¬P 13019119695 2487224736 :=
  win 339738624 (j 27 z (j 33 z o)) (by decide +kernel)
private theorem u1075 : ¬P 13287555151 2227177888 :=
  win 2155872256 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u1076 : ¬P 12884901935 2550138304 :=
  win 2281701376 (j 32 z o) (by decide +kernel)
private theorem u1077 : ¬P 13153337391 2290091456 :=
  win 2290089984 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u1078 : ¬P 13019119663 2487223744 :=
  win 339738624 (j 27 z (j 33 z o)) (by decide +kernel)
private theorem u1079 : ¬P 13287555119 2227176896 :=
  win 128 (j 2 z o) (by decide +kernel)
private theorem u1080 : ¬P 12884901999 2550140288 :=
  win 2281701376 (j 32 z o) (by decide +kernel)
private theorem u1081 : ¬P 13153337455 2290093440 :=
  win 2290089984 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u1082 : ¬P 13019119727 2487225728 :=
  win 339738624 (j 27 z (j 33 z o)) (by decide +kernel)
private theorem u1083 : ¬P 13287555183 2227178880 :=
  win 2155872256 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u1084 : ¬P 16508780655 113249664 :=
  win 33554432 (j 30 (j 7 (j 8 z (j 11 (j 10 (j 22 (j 26 (j 23 (r u1044) (r u1045)) z) (j 26 z (j 23 (r u1046) (r u1047)))) (j 22 (j 26 (j 23 (r u1048) (r u1049)) z) (j 26 z (j 23 (r u1050) (r u1051))))) z)) (j 8 (j 10 (j 11 (j 22 (j 26 (j 23 (r u1052) (r u1053)) z) (j 26 z (j 23 (r u1054) (r u1055)))) (j 22 (j 26 (j 23 (r u1056) (r u1057)) z) (j 26 z (j 23 (r u1058) (r u1059))))) (j 11 (j 22 (j 26 (j 23 (r u1060) (r u1061)) z) (j 26 z (j 23 (r u1062) (r u1063)))) (j 22 (j 26 (j 23 (r u1064) (r u1065)) z) (j 26 z (j 23 (r u1066) (r u1067)))))) (j 10 (j 11 (j 22 (j 26 (j 23 (r u1068) (r u1069)) z) (j 26 z (j 23 (r u1070) (r u1071)))) (j 22 (j 26 (j 23 (r u1072) (r u1073)) z) (j 26 z (j 23 (r u1074) (r u1075))))) (j 11 (j 22 (j 26 (j 23 (r u1076) (r u1077)) z) (j 26 z (j 23 (r u1078) (r u1079)))) (j 22 (j 26 (j 23 (r u1080) (r u1081)) z) (j 26 z (j 23 (r u1082) (r u1083)))))))) o) (by decide +kernel)
private theorem u1085 : ¬P 16139681903 470814080 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem u1086 : ¬P 16408117359 210767232 :=
  win 142606336 (j 32 z (j 28 z o)) (by decide +kernel)
private theorem u1087 : ¬P 16273899631 340790656 :=
  win 340787200 (j 31 z (j 25 z (j 27 z (j 33 z o)))) (by decide +kernel)
private theorem u1088 : ¬P 13958643715 2583691364 :=
  win 68 (j 1 z o) (by decide +kernel)
private theorem u1089 : ¬P 14227079171 2323644516 :=
  win 68 (j 1 z o) (by decide +kernel)
private theorem u1090 : ¬P 13958643747 2583692356 :=
  win 1092 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u1091 : ¬P 14227079203 2323645508 :=
  win 1092 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u1092 : ¬P 13958643779 2583693476 :=
  win 2208 (j 0 z (j 6 z o)) (by decide +kernel)
private theorem u1093 : ¬P 14227079235 2323646628 :=
  win 2208 (j 0 z (j 6 z o)) (by decide +kernel)
private theorem u1094 : ¬P 13958643811 2583694468 :=
  win 268435456 (j 33 z o) (by decide +kernel)
private theorem u1095 : ¬P 14227079267 2323647620 :=
  win 142606336 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u1096 : ¬P 16106127363 503316580 :=
  win 68 (j 1 z o) (by decide +kernel)
private theorem u1097 : ¬P 16374562819 243269732 :=
  win 68 (j 1 z o) (by decide +kernel)
private theorem u1098 : ¬P 16240345091 373293156 :=
  win 68 (j 1 z o) (by decide +kernel)
private theorem u1099 : ¬P 16508780547 113246308 :=
  win 68 (j 1 z o) (by decide +kernel)
private theorem u1100 : ¬P 16139681795 470810724 :=
  win 68 (j 1 z o) (by decide +kernel)
private theorem u1101 : ¬P 16408117251 210763876 :=
  win 68 (j 1 z o) (by decide +kernel)
private theorem u1102 : ¬P 16273899523 340787300 :=
  win 68 (j 1 z o) (by decide +kernel)
private theorem u1103 : ¬P 16542334979 80740452 :=
  win 68 (j 1 z o) (by decide +kernel)
private theorem u1104 : ¬P 16106127395 503317572 :=
  win 1092 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u1105 : ¬P 16374562851 243270724 :=
  win 1092 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u1106 : ¬P 16240345123 373294148 :=
  win 1092 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u1107 : ¬P 16508780579 113247300 :=
  win 1092 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u1108 : ¬P 16139681827 470811716 :=
  win 1092 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u1109 : ¬P 16408117283 210764868 :=
  win 1092 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u1110 : ¬P 16273899555 340788292 :=
  win 1092 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u1111 : ¬P 16542335011 80741444 :=
  win 1092 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u1112 : ¬P 16106127427 503318692 :=
  win 2208 (j 0 z (j 6 z o)) (by decide +kernel)
private theorem u1113 : ¬P 16374562883 243271844 :=
  win 2208 (j 0 z (j 6 z o)) (by decide +kernel)
private theorem u1114 : ¬P 16240345155 373295268 :=
  win 2208 (j 0 z (j 6 z o)) (by decide +kernel)
private theorem u1115 : ¬P 16508780611 113248420 :=
  win 2208 (j 0 z (j 6 z o)) (by decide +kernel)
private theorem u1116 : ¬P 16139681859 470812836 :=
  win 2208 (j 0 z (j 6 z o)) (by decide +kernel)
private theorem u1117 : ¬P 16408117315 210765988 :=
  win 2208 (j 0 z (j 6 z o)) (by decide +kernel)
private theorem u1118 : ¬P 16273899587 340789412 :=
  win 2208 (j 0 z (j 6 z o)) (by decide +kernel)
private theorem u1119 : ¬P 16542335043 80742564 :=
  win 2208 (j 0 z (j 6 z o)) (by decide +kernel)
private theorem u1120 : ¬P 16106127459 503319684 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem u1121 : ¬P 16374562915 243272836 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem u1122 : ¬P 16240345187 373296260 :=
  win 1028 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u1123 : ¬P 16508780643 113249412 :=
  win 1028 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u1124 : ¬P 16139681891 470813828 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem u1125 : ¬P 16408117347 210766980 :=
  win 142606336 (j 32 z (j 28 z o)) (by decide +kernel)
private theorem u1126 : ¬P 16273899619 340790404 :=
  win 1028 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u1127 : ¬P 16542335075 80743556 :=
  win 1028 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u1128 : ¬P 16542335087 80743808 :=
  win 256 (j 3 (j 26 (j 20 (j 22 (j 7 (j 11 (j 10 (j 23 (r u1088) (r u1089)) (j 23 (r u1090) (r u1091))) z) (j 11 z (j 10 (j 23 (r u1092) (r u1093)) (j 23 (r u1094) (r u1095))))) z) z) (j 7 (j 11 (j 10 (j 20 (j 22 (j 23 (r u1096) (r u1097)) (j 23 (r u1098) (r u1099))) (j 22 (j 23 (r u1100) (r u1101)) (j 23 (r u1102) (r u1103)))) (j 20 (j 22 (j 23 (r u1104) (r u1105)) (j 23 (r u1106) (r u1107))) (j 22 (j 23 (r u1108) (r u1109)) (j 23 (r u1110) (r u1111))))) z) (j 11 z (j 10 (j 20 (j 22 (j 23 (r u1112) (r u1113)) (j 23 (r u1114) (r u1115))) (j 22 (j 23 (r u1116) (r u1117)) (j 23 (r u1118) (r u1119)))) (j 20 (j 22 (j 23 (r u1120) (r u1121)) (j 23 (r u1122) (r u1123))) (j 22 (j 23 (r u1124) (r u1125)) (j 23 (r u1126) (r u1127)))))))) o) (by decide +kernel)
private theorem u1129 : ¬P 13958644079 2583702656 :=
  win 268435456 (j 33 z o) (by decide +kernel)
private theorem u1130 : ¬P 16106127727 503327872 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem u1131 : ¬P 16240345455 373304448 :=
  win 339738624 (j 31 z (j 27 z (j 33 z o))) (by decide +kernel)
private theorem u1132 : ¬P 16139682159 470822016 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem u1133 : ¬P 16273899887 340798592 :=
  win 340787200 (j 31 z (j 25 z (j 27 z (j 33 z o)))) (by decide +kernel)
private theorem u1134 : ¬P 16550733295 72652800 :=
  win 299008 (j 7 (j 11 (j 13 (j 26 (j 20 (j 22 (j 10 (j 23 (r u997) (r u998)) (j 23 (r u999) (r u1000))) z) z) (j 10 (j 20 (j 22 (j 23 (r u1001) (r u1002)) (j 23 (r u1003) (r u1004))) (j 22 (j 23 (r u1005) (r u1006)) (j 23 (r u1007) (r u1008)))) (j 20 (j 22 (j 23 (r u1009) (r u1010)) (j 23 (r u1011) (r u1012))) (j 22 (j 23 (r u1013) (r u1014)) (j 23 (r u1015) (r u1016)))))) z) z) (j 10 (j 26 (j 20 (j 22 (j 11 (j 13 (j 23 (r u620) (r u621)) (j 23 (r u665) (r u750))) (j 13 (j 23 (r u1017) (r u1018)) (j 23 (r u1019) (r u990)))) z) z) (j 11 (j 13 (j 20 (j 22 (j 23 (r u628) (r u629)) (j 23 (r u630) (r u631))) (j 22 (j 23 (r u632) (r u633)) (j 23 (r u634) (r u635)))) (j 20 (j 22 (j 23 (r u669) (r u800)) (j 23 (r u670) (r u1020))) (j 22 (j 23 (r u671) (r u1021)) (j 23 (r u672) (r u1022))))) (j 13 (j 20 (j 22 (j 23 (r u1023) (r u1024)) (j 23 (r u1025) (r u1026))) (j 22 (j 23 (r u1027) (r u1028)) (j 23 (r u1029) (r u1030)))) (j 20 (j 22 (j 23 (r u1031) (r u1032)) (j 23 (r u1033) (r u1034))) (j 22 (j 23 (r u1035) (r u1036)) (j 23 (r u1037) (r u1038))))))) (j 13 (j 26 (j 20 (j 22 (j 11 (j 23 (r u624) (r u625)) (j 23 (r u1039) (r u1040))) z) z) (j 11 (j 20 (j 22 (j 23 (r u644) (r u645)) (j 23 (r u646) (r u647))) (j 22 (j 23 (r u648) (r u649)) (j 23 (r u650) (r u651)))) (j 20 (j 22 (j 23 (r u1041) (r u1042)) (j 23 (r u1043) (r u1084))) (j 22 (j 23 (r u1085) (r u1086)) (j 23 (r u1087) (r u1128)))))) (j 23 (j 26 (j 20 (j 22 (j 11 (r u667) (r u1129)) z) z) (j 11 (j 20 (j 22 (r u677) (r u678)) (j 22 (r u679) (r u680))) (j 20 (j 22 (r u1130) (r u1131)) (j 22 (r u1132) (r u1133))))) o)))) (by decide +kernel)
private theorem u1135 : ¬P 11811160075 4664066404 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem u1136 : ¬P 11844714507 4631560548 :=
  win 64 (j 1 z o) (by decide +kernel)
private theorem u1137 : ¬P 11811160107 4664067396 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem u1138 : ¬P 11844714539 4631561540 :=
  win 68157440 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u1139 : ¬P 16173236235 438305124 :=
  win 64 (j 1 z o) (by decide +kernel)
private theorem u1140 : ¬P 16441671691 178258276 :=
  win 64 (j 1 z o) (by decide +kernel)
private theorem u1141 : ¬P 16206790667 405799268 :=
  win 64 (j 1 z o) (by decide +kernel)
private theorem u1142 : ¬P 16475226123 145752420 :=
  win 64 (j 1 z o) (by decide +kernel)
private theorem u1143 : ¬P 16173236267 438306116 :=
  win 1088 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u1144 : ¬P 16441671723 178259268 :=
  win 1088 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u1145 : ¬P 16206790699 405800260 :=
  win 1088 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u1146 : ¬P 16475226155 145753412 :=
  win 1088 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u1147 : ¬P 11811160143 4664068512 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem u1148 : ¬P 11844714575 4631562656 :=
  win 68157440 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u1149 : ¬P 11811160399 4664076448 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem u1150 : ¬P 11844714831 4631570592 :=
  win 68157440 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u1151 : ¬P 11811160175 4664069504 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem u1152 : ¬P 11844714607 4631563648 :=
  win 68157440 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u1153 : ¬P 11811160431 4664077440 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem u1154 : ¬P 11844714863 4631571584 :=
  win 68157440 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u1155 : ¬P 16475226383 145760480 :=
  win 64 (j 1 z o) (by decide +kernel)
private theorem u1156 : ¬P 16173236303 438307232 :=
  win 169869312 (j 32 z (j 26 z (j 30 z o))) (by decide +kernel)
private theorem u1157 : ¬P 16441671759 178260384 :=
  win 2208 (j 2 z (j 0 z (j 6 z o))) (by decide +kernel)
private theorem u1158 : ¬P 16206790735 405801376 :=
  win 2208 (j 2 z (j 0 z (j 6 z o))) (by decide +kernel)
private theorem u1159 : ¬P 16475226191 145754528 :=
  win 2208 (j 2 z (j 0 z (j 6 z o))) (by decide +kernel)
private theorem u1160 : ¬P 16173236559 438315168 :=
  win 169869312 (j 32 z (j 26 z (j 30 z o))) (by decide +kernel)
private theorem u1161 : ¬P 16441672015 178268320 :=
  win 178257920 (j 32 z (j 26 z (j 28 z (j 30 z o)))) (by decide +kernel)
private theorem u1162 : ¬P 16206790991 405809312 :=
  win 10400 (j 2 z (j 0 z (j 6 z (j 8 z o)))) (by decide +kernel)
private theorem u1163 : ¬P 16475226447 145762464 :=
  win 10400 (j 2 z (j 0 z (j 6 z (j 8 z o)))) (by decide +kernel)
private theorem u1164 : ¬P 16173236335 438308224 :=
  win 169869312 (j 32 z (j 26 z (j 30 z o))) (by decide +kernel)
private theorem u1165 : ¬P 16441671791 178261376 :=
  win 178257920 (j 32 z (j 26 z (j 28 z (j 30 z o)))) (by decide +kernel)
private theorem u1166 : ¬P 3221225483 4395630948 :=
  win 4362076160 (j 31 z o) (by decide +kernel)
private theorem u1167 : ¬P 3288334347 4464836964 :=
  win 169869312 (j 26 z (j 30 z o)) (by decide +kernel)
private theorem u1168 : ¬P 3254779915 4363125092 :=
  win 4363124736 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u1169 : ¬P 3321888779 4432331108 :=
  win 64 (j 1 z o) (by decide +kernel)
private theorem u1170 : ¬P 3221225515 4395631940 :=
  win 4362076160 (j 31 z o) (by decide +kernel)
private theorem u1171 : ¬P 3288334379 4464837956 :=
  win 169869312 (j 26 z (j 30 z o)) (by decide +kernel)
private theorem u1172 : ¬P 3254779947 4363126084 :=
  win 4363124736 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u1173 : ¬P 3321888811 4432332100 :=
  win 4296015872 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u1174 : ¬P 3221225479 4395630824 :=
  win 4362076328 (j 0 z (j 2 z (j 31 z o))) (by decide +kernel)
private theorem u1175 : ¬P 3288334343 4464836840 :=
  win 169869480 (j 0 z (j 2 z (j 26 z (j 30 z o)))) (by decide +kernel)
private theorem u1176 : ¬P 3254779911 4363124968 :=
  win 4363124904 (j 0 z (j 2 z (j 25 z (j 31 z o)))) (by decide +kernel)
private theorem u1177 : ¬P 3321888775 4432330984 :=
  win 168 (j 0 z (j 2 z o)) (by decide +kernel)
private theorem u1178 : ¬P 3221225543 4395632808 :=
  win 4362078376 (j 0 z (j 2 z (j 6 z (j 31 z o)))) (by decide +kernel)
private theorem u1179 : ¬P 3288334407 4464838824 :=
  win 169871528 (j 0 z (j 2 z (j 6 z (j 26 z (j 30 z o))))) (by decide +kernel)
private theorem u1180 : ¬P 3254779975 4363126952 :=
  win 4363126952 (j 0 z (j 2 z (j 6 z (j 25 z (j 31 z o))))) (by decide +kernel)
private theorem u1181 : ¬P 3321888839 4432332968 :=
  win 2216 (j 0 z (j 2 z (j 6 z o))) (by decide +kernel)
private theorem u1182 : ¬P 3221225511 4395631816 :=
  win 4362076160 (j 31 z o) (by decide +kernel)
private theorem u1183 : ¬P 3288334375 4464837832 :=
  win 169869312 (j 26 z (j 30 z o)) (by decide +kernel)
private theorem u1184 : ¬P 3254779943 4363125960 :=
  win 4363124736 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u1185 : ¬P 3321888807 4432331976 :=
  win 4296015872 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u1186 : ¬P 3221225575 4395633800 :=
  win 4362076160 (j 31 z o) (by decide +kernel)
private theorem u1187 : ¬P 3288334439 4464839816 :=
  win 169869312 (j 26 z (j 30 z o)) (by decide +kernel)
private theorem u1188 : ¬P 3254780007 4363127944 :=
  win 4363124736 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u1189 : ¬P 3321888871 4432333960 :=
  win 4296015872 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u1190 : ¬P 3221225551 4395633056 :=
  win 4362076160 (j 31 z o) (by decide +kernel)
private theorem u1191 : ¬P 3288334415 4464839072 :=
  win 169869312 (j 26 z (j 30 z o)) (by decide +kernel)
private theorem u1192 : ¬P 3254779983 4363127200 :=
  win 4363124736 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u1193 : ¬P 3321888847 4432333216 :=
  win 4296015872 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u1194 : ¬P 3221225583 4395634048 :=
  win 4362076160 (j 31 z o) (by decide +kernel)
private theorem u1195 : ¬P 3288334447 4464840064 :=
  win 169869312 (j 26 z (j 30 z o)) (by decide +kernel)
private theorem u1196 : ¬P 3254780015 4363128192 :=
  win 4363124736 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u1197 : ¬P 3321888879 4432334208 :=
  win 4296015872 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u1198 : ¬P 16206790767 405802368 :=
  win 268435456 (j 33 (j 7 (j 8 z (j 11 (j 10 (j 20 (j 21 (j 27 (r u1166) z) (j 27 z (r u1167))) (j 21 (j 27 (r u1168) z) (j 27 z (r u1169)))) (j 20 (j 21 (j 27 (r u1170) z) (j 27 z (r u1171))) (j 21 (j 27 (r u1172) z) (j 27 z (r u1173))))) z)) (j 8 (j 10 (j 11 (j 20 (j 21 (j 27 (r u1174) z) (j 27 z (r u1175))) (j 21 (j 27 (r u1176) z) (j 27 z (r u1177)))) (j 20 (j 21 (j 27 (r u1178) z) (j 27 z (r u1179))) (j 21 (j 27 (r u1180) z) (j 27 z (r u1181))))) (j 11 (j 20 (j 21 (j 27 (r u1182) z) (j 27 z (r u1183))) (j 21 (j 27 (r u1184) z) (j 27 z (r u1185)))) (j 20 (j 21 (j 27 (r u1186) z) (j 27 z (r u1187))) (j 21 (j 27 (r u1188) z) (j 27 z (r u1189)))))) (j 10 (j 11 (j 20 (j 21 (j 27 (r u838) z) (j 27 z (r u839))) (j 21 (j 27 (r u840) z) (j 27 z (r u841)))) (j 20 (j 21 (j 27 (r u1190) z) (j 27 z (r u1191))) (j 21 (j 27 (r u1192) z) (j 27 z (r u1193))))) (j 11 (j 20 (j 21 (j 27 (r u856) z) (j 27 z (r u857))) (j 21 (j 27 (r u858) z) (j 27 z (r u859)))) (j 20 (j 21 (j 27 (r u1194) z) (j 27 z (r u1195))) (j 21 (j 27 (r u1196) z) (j 27 z (r u1197)))))))) o) (by decide +kernel)
private theorem u1199 : ¬P 11811160067 4664066148 :=
  win 68 (j 1 z o) (by decide +kernel)
private theorem u1200 : ¬P 11844714499 4631560292 :=
  win 68 (j 1 z o) (by decide +kernel)
private theorem u1201 : ¬P 11811160099 4664067140 :=
  win 1092 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u1202 : ¬P 11844714531 4631561284 :=
  win 1092 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u1203 : ¬P 11811160131 4664068260 :=
  win 2208 (j 0 z (j 6 z o)) (by decide +kernel)
private theorem u1204 : ¬P 11844714563 4631562404 :=
  win 2208 (j 0 z (j 6 z o)) (by decide +kernel)
private theorem u1205 : ¬P 11811160163 4664069252 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem u1206 : ¬P 11844714595 4631563396 :=
  win 68157440 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u1207 : ¬P 16173236227 438304868 :=
  win 68 (j 1 z o) (by decide +kernel)
private theorem u1208 : ¬P 16441671683 178258020 :=
  win 68 (j 1 z o) (by decide +kernel)
private theorem u1209 : ¬P 16206790659 405799012 :=
  win 68 (j 1 z o) (by decide +kernel)
private theorem u1210 : ¬P 16475226115 145752164 :=
  win 68 (j 1 z o) (by decide +kernel)
private theorem u1211 : ¬P 16173236259 438305860 :=
  win 1092 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u1212 : ¬P 16441671715 178259012 :=
  win 1092 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u1213 : ¬P 16206790691 405800004 :=
  win 1092 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u1214 : ¬P 16475226147 145753156 :=
  win 1092 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u1215 : ¬P 16173236291 438306980 :=
  win 2208 (j 0 z (j 6 z o)) (by decide +kernel)
private theorem u1216 : ¬P 16441671747 178260132 :=
  win 2208 (j 0 z (j 6 z o)) (by decide +kernel)
private theorem u1217 : ¬P 16206790723 405801124 :=
  win 2208 (j 0 z (j 6 z o)) (by decide +kernel)
private theorem u1218 : ¬P 16475226179 145754276 :=
  win 2208 (j 0 z (j 6 z o)) (by decide +kernel)
private theorem u1219 : ¬P 16173236323 438307972 :=
  win 1028 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u1220 : ¬P 16441671779 178261124 :=
  win 1028 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u1221 : ¬P 16206790755 405802116 :=
  win 1028 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u1222 : ¬P 16475226211 145755268 :=
  win 1028 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u1223 : ¬P 16475226223 145755520 :=
  win 256 (j 3 (j 27 (j 21 (j 23 (j 7 (j 11 (j 10 (j 20 (r u1199) (r u1200)) (j 20 (r u1201) (r u1202))) z) (j 11 z (j 10 (j 20 (r u1203) (r u1204)) (j 20 (r u1205) (r u1206))))) z) z) (j 7 (j 11 (j 10 (j 20 (j 21 (j 23 (r u1096) (r u1097)) (j 23 (r u1207) (r u1208))) (j 21 (j 23 (r u1100) (r u1101)) (j 23 (r u1209) (r u1210)))) (j 20 (j 21 (j 23 (r u1104) (r u1105)) (j 23 (r u1211) (r u1212))) (j 21 (j 23 (r u1108) (r u1109)) (j 23 (r u1213) (r u1214))))) z) (j 11 z (j 10 (j 20 (j 21 (j 23 (r u1112) (r u1113)) (j 23 (r u1215) (r u1216))) (j 21 (j 23 (r u1116) (r u1117)) (j 23 (r u1217) (r u1218)))) (j 20 (j 21 (j 23 (r u1120) (r u1121)) (j 23 (r u1219) (r u1220))) (j 21 (j 23 (r u1124) (r u1125)) (j 23 (r u1221) (r u1222)))))))) o) (by decide +kernel)
private theorem u1224 : ¬P 16374563183 243281024 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem u1225 : ¬P 16173236591 438316160 :=
  win 169869312 (j 32 z (j 26 z (j 30 z o))) (by decide +kernel)
private theorem u1226 : ¬P 16441672047 178269312 :=
  win 178257920 (j 32 z (j 26 z (j 28 z (j 30 z o)))) (by decide +kernel)
private theorem u1227 : ¬P 3221225807 4395640992 :=
  win 4362076160 (j 31 z o) (by decide +kernel)
private theorem u1228 : ¬P 3288334671 4464847008 :=
  win 169869312 (j 26 z (j 30 z o)) (by decide +kernel)
private theorem u1229 : ¬P 3254780239 4363135136 :=
  win 4363124736 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u1230 : ¬P 3321889103 4432341152 :=
  win 4296015872 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u1231 : ¬P 3221225839 4395641984 :=
  win 4362076160 (j 31 z o) (by decide +kernel)
private theorem u1232 : ¬P 3288334703 4464848000 :=
  win 169869312 (j 26 z (j 30 z o)) (by decide +kernel)
private theorem u1233 : ¬P 3254780271 4363136128 :=
  win 4363124736 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u1234 : ¬P 3321889135 4432342144 :=
  win 4296015872 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem u1235 : ¬P 16206791023 405810304 :=
  win 268435456 (j 33 (j 7 (j 11 (j 13 (j 10 (j 20 (j 21 (j 27 (r u1166) z) (j 27 z (r u1167))) (j 21 (j 27 (r u1168) z) (j 27 z (r u1169)))) (j 20 (j 21 (j 27 (r u1170) z) (j 27 z (r u1171))) (j 21 (j 27 (r u1172) z) (j 27 z (r u1173))))) z) z) (j 10 (j 11 (j 13 (j 20 (j 21 (j 27 (r u838) z) (j 27 z (r u839))) (j 21 (j 27 (r u840) z) (j 27 z (r u841)))) (j 20 (j 21 (j 27 (r u842) z) (j 27 z (r u843))) (j 21 (j 27 (r u844) z) (j 27 z (r u845))))) (j 13 (j 20 (j 21 (j 27 (r u1190) z) (j 27 z (r u1191))) (j 21 (j 27 (r u1192) z) (j 27 z (r u1193)))) (j 20 (j 21 (j 27 (r u1227) z) (j 27 z (r u1228))) (j 21 (j 27 (r u1229) z) (j 27 z (r u1230)))))) (j 11 (j 13 (j 20 (j 21 (j 27 (r u856) z) (j 27 z (r u857))) (j 21 (j 27 (r u858) z) (j 27 z (r u859)))) (j 20 (j 21 (j 27 (r u860) z) (j 27 z (r u861))) (j 21 (j 27 (r u862) z) (j 27 z (r u863))))) (j 13 (j 20 (j 21 (j 27 (r u1194) z) (j 27 z (r u1195))) (j 21 (j 27 (r u1196) z) (j 27 z (r u1197)))) (j 20 (j 21 (j 27 (r u1231) z) (j 27 z (r u1232))) (j 21 (j 27 (r u1233) z) (j 27 z (r u1234)))))))) o) (by decide +kernel)
private theorem u1236 : ¬P 16618890735 6592512 :=
  win 4493312 (j 7 (j 11 (j 13 (j 27 (j 21 (j 23 (j 10 (j 20 (r u1135) (r u1136)) (j 20 (r u1137) (r u1138))) z) z) (j 10 (j 20 (j 21 (j 23 (r u1001) (r u1002)) (j 23 (r u1139) (r u1140))) (j 21 (j 23 (r u1005) (r u1006)) (j 23 (r u1141) (r u1142)))) (j 20 (j 21 (j 23 (r u1009) (r u1010)) (j 23 (r u1143) (r u1144))) (j 21 (j 23 (r u1013) (r u1014)) (j 23 (r u1145) (r u1146)))))) z) z) (j 27 (j 21 (j 23 (j 10 (j 11 (j 13 (j 20 (r u761) (r u762)) (j 20 (r u763) (r u764))) (j 13 (j 20 (r u1147) (r u1148)) (j 20 (r u1149) (r u1150)))) (j 11 (j 13 (j 20 (r u769) (r u770)) (j 20 (r u771) (r u772))) (j 13 (j 20 (r u1151) (r u1152)) (j 20 (r u1153) (r u1154))))) z) z) (j 10 (j 11 (j 13 (j 20 (j 21 (j 23 (r u628) (r u629)) (j 23 (r u781) (r u782))) (j 21 (j 23 (r u632) (r u633)) (j 23 (r u783) (r u784)))) (j 20 (j 21 (j 23 (r u669) (r u800)) (j 23 (r u801) (r u802))) (j 21 (j 23 (r u671) (r u1021)) (j 23 (r u813) (r u1155))))) (j 13 (j 20 (j 21 (j 23 (r u1023) (r u1024)) (j 23 (r u1156) (r u1157))) (j 21 (j 23 (r u1027) (r u1028)) (j 23 (r u1158) (r u1159)))) (j 20 (j 21 (j 23 (r u1031) (r u1032)) (j 23 (r u1160) (r u1161))) (j 21 (j 23 (r u1035) (r u1036)) (j 23 (r u1162) (r u1163)))))) (j 13 (j 11 (j 20 (j 21 (j 23 (r u644) (r u645)) (j 23 (r u789) (r u790))) (j 21 (j 23 (r u648) (r u649)) (j 23 (r u791) (r u792)))) (j 20 (j 21 (j 23 (r u1041) (r u1042)) (j 23 (r u1164) (r u1165))) (j 21 (j 23 (r u1085) (r u1086)) (j 23 (r u1198) (r u1223))))) (j 20 (j 11 (j 21 (j 23 (r u677) (r u806)) (j 23 (r u807) (r u808))) (j 21 (j 23 (r u1130) (r u1224)) (j 23 (r u1225) (r u1226)))) (j 23 (j 11 (j 21 (r u679) (r u855)) (j 21 (r u1132) (r u1235))) o)))))) (by decide +kernel)
private theorem u1237 : ¬P 16550985997 72491170 :=
  win 128 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u1238 : ¬P 16550994189 72487074 :=
  win 128 (j 8 z (j 2 z o)) (by decide +kernel)
private theorem u1239 : ¬P 16550723855 72622304 :=
  win 64 (j 1 z o) (by decide +kernel)
private theorem u1240 : ¬P 16550985999 72491232 :=
  win 64 (j 1 z o) (by decide +kernel)
private theorem u1241 : ¬P 16550723887 72623296 :=
  win 8320 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u1242 : ¬P 16550986031 72492224 :=
  win 1088 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem u1243 : ¬P 16550998511 72485888 :=
  win 2048 (j 6 (j 10 (j 26 (j 20 (j 12 (j 17 (j 22 z (r u747)) (j 22 (r u874) (r u875))) (j 17 (j 22 (r u748) (r u749)) (j 22 (r u876) (r u877)))) z) (j 22 (j 12 (j 17 z (j 20 (r u882) (r u883))) (j 17 (j 20 (r u884) (r u885)) (j 20 (r u886) (r u887)))) (j 12 (j 17 (j 20 (r u543) (r u987)) (j 20 (r u548) (r u1237))) (j 17 (j 20 (r u545) (r u988)) (j 20 (r u550) (r u1238)))))) z) (j 12 (j 26 (j 20 (j 10 (j 17 (j 22 z (r u751)) (j 22 (r u878) (r u879))) (j 17 (j 22 z (r u753)) (j 22 (r u880) (r u881)))) z) (j 22 (j 17 z (j 10 (j 20 (r u888) (r u889)) (j 20 (r u890) (r u891)))) (j 10 (j 17 (j 20 (r u557) (r u1239)) (j 20 (r u562) (r u1240))) (j 17 (j 20 (r u559) (r u1241)) (j 20 (r u564) (r u1242)))))) o)) (by decide +kernel)
private theorem u1244 : ¬P 15300829679 1283726336 :=
  win 142606336 (j 32 z (j 28 z o)) (by decide +kernel)
private theorem u1245 : ¬P 15300830703 1283758080 :=
  win 142606336 (j 32 z (j 28 z o)) (by decide +kernel)
private theorem u1246 : ¬P 15300821261 1283465378 :=
  win 142606336 (j 32 z (j 28 z o)) (by decide +kernel)
private theorem u1247 : ¬P 15435038989 1153441954 :=
  win 8320 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u1248 : ¬P 13153345805 2290356386 :=
  win 2290089984 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u1249 : ¬P 13161726221 2286166178 :=
  win 2281701376 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u1250 : ¬P 13161734413 2286162082 :=
  win 2281701376 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem u1251 : ¬P 13295943949 2219057314 :=
  win 8320 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem u1252 : ¬P 13295952141 2219053218 :=
  win 128 (j 8 z (j 2 z o)) (by decide +kernel)
private theorem u1253 : ¬P 15443436015 1145314304 :=
  win 2048 (j 6 (j 10 (j 18 (j 12 (j 26 (j 22 (j 30 (r u719) z) z) (j 22 (j 30 z (r u1246)) (j 30 (r u720) (r u1247)))) z) (j 22 (j 12 z (j 26 (j 30 (r u1248) z) (j 30 z (r u687)))) (j 26 (j 30 (j 12 (r u1249) (r u1250)) z) (j 12 (j 30 (r u1251) (r u541)) (j 30 (r u1252) (r u542)))))) z) o) (by decide +kernel)
private theorem u1254 : ¬P 8858370415 4437585024 :=
  win 142606336 (j 28 z o) (by decide +kernel)
private theorem u1255 : ¬P 8858371439 4437616768 :=
  win 142606336 (j 28 z o) (by decide +kernel)
private theorem u1256 : ¬P 8992588143 4374670464 :=
  win 4366270464 (j 27 z (j 33 z o)) (by decide +kernel)
private theorem u1257 : ¬P 8866759023 4433652864 :=
  win 4299423744 (j 23 z (j 33 z o)) (by decide +kernel)
private theorem u1258 : ¬P 9000976751 4366544000 :=
  win 4366532608 (j 23 z (j 27 z (j 33 z o))) (by decide +kernel)
private theorem u1259 : ¬P 8992589167 4374702208 :=
  win 4366270464 (j 27 z (j 33 z o)) (by decide +kernel)
private theorem u1260 : ¬P 8866760047 4433684608 :=
  win 4299423744 (j 23 z (j 33 z o)) (by decide +kernel)
private theorem u1261 : ¬P 9000977775 4366575744 :=
  win 4366532608 (j 23 z (j 27 z (j 33 z o))) (by decide +kernel)
private theorem u1262 : ¬P 8858370543 4437588992 :=
  win 142606336 (j 28 z o) (by decide +kernel)
private theorem u1263 : ¬P 8992588271 4374674432 :=
  win 4366270464 (j 27 z (j 33 z o)) (by decide +kernel)
private theorem u1264 : ¬P 8858371567 4437620736 :=
  win 142606336 (j 28 z o) (by decide +kernel)
private theorem u1265 : ¬P 8992589295 4374706176 :=
  win 4366270464 (j 27 z (j 33 z o)) (by decide +kernel)
private theorem u1266 : ¬P 8858378735 4437842944 :=
  win 142606336 (j 28 z o) (by decide +kernel)
private theorem u1267 : ¬P 8858379759 4437874688 :=
  win 142606336 (j 28 z o) (by decide +kernel)
private theorem u1268 : ¬P 8866767343 4433648640 :=
  win 134217728 (j 28 z o) (by decide +kernel)
private theorem u1269 : ¬P 9000985071 4366539776 :=
  win 4366270464 (j 23 z (j 27 z (j 33 z o))) (by decide +kernel)
private theorem u1270 : ¬P 8866768367 4433680384 :=
  win 134217728 (j 28 z o) (by decide +kernel)
private theorem u1271 : ¬P 9000986095 4366571520 :=
  win 4366270464 (j 23 z (j 27 z (j 33 z o))) (by decide +kernel)
private theorem u1272 : ¬P 15443437039 1145346048 :=
  win 1073741824 (j 31 (j 11 (j 15 (j 12 (j 22 (j 18 (j 26 (r u730) z) z) (j 18 (j 26 z (r u731)) (j 26 (r u732) (r u733)))) (j 18 (j 22 (j 26 (r u734) z) (j 26 z (r u735))) (j 22 (j 26 (r u736) z) (j 26 (r u737) (r u738))))) z) (j 12 (j 22 (j 18 (j 26 (j 15 (r u1254) (r u1255)) z) z) (j 15 (j 18 (j 26 z (r u1256)) (j 26 (r u1257) (r u1258))) (j 18 (j 26 z (r u1259)) (j 26 (r u1260) (r u1261))))) (j 18 (j 15 (j 22 (j 26 (r u1262) z) (j 26 z (r u1263))) (j 22 (j 26 (r u1264) z) (j 26 z (r u1265)))) (j 22 (j 26 (j 15 (r u1266) (r u1267)) z) (j 15 (j 26 (r u1268) (r u1269)) (j 26 (r u1270) (r u1271))))))) o) (by decide +kernel)
private theorem u1273 : ¬P 15301096943 1283622912 :=
  win 134217728 (j 32 z (j 28 z o)) (by decide +kernel)
private theorem u1274 : ¬P 8858640783 4437708896 :=
  win 4294967296 (j 33 z o) (by decide +kernel)
private theorem u1275 : ¬P 8858640815 4437709888 :=
  win 4294967296 (j 33 z o) (by decide +kernel)
private theorem u1276 : ¬P 8867029391 4433514592 :=
  win 134217728 (j 28 z o) (by decide +kernel)
private theorem u1277 : ¬P 9001247119 4366405728 :=
  win 4366270464 (j 23 z (j 27 z (j 33 z o))) (by decide +kernel)
private theorem u1278 : ¬P 8867029423 4433515584 :=
  win 134217728 (j 28 z o) (by decide +kernel)
private theorem u1279 : ¬P 9001247151 4366406720 :=
  win 4366270464 (j 23 z (j 27 z (j 33 z o))) (by decide +kernel)
private theorem u1280 : ¬P 8858378703 4437841952 :=
  win 142606336 (j 28 z o) (by decide +kernel)
private theorem u1281 : ¬P 8866767311 4433647648 :=
  win 134217728 (j 28 z o) (by decide +kernel)
private theorem u1282 : ¬P 9000985039 4366538784 :=
  win 4366270464 (j 23 z (j 27 z (j 33 z o))) (by decide +kernel)
private theorem u1283 : ¬P 8858644943 4437706784 :=
  win 4294967296 (j 33 z o) (by decide +kernel)
private theorem u1284 : ¬P 8858644975 4437707776 :=
  win 4294967296 (j 33 z o) (by decide +kernel)
private theorem u1285 : ¬P 8867033551 4433512480 :=
  win 134217728 (j 28 z o) (by decide +kernel)
private theorem u1286 : ¬P 9001251279 4366403616 :=
  win 4366270464 (j 23 z (j 27 z (j 33 z o))) (by decide +kernel)
private theorem u1287 : ¬P 8867033583 4433513472 :=
  win 134217728 (j 28 z o) (by decide +kernel)
private theorem u1288 : ¬P 9001251311 4366404608 :=
  win 4366270464 (j 23 z (j 27 z (j 33 z o))) (by decide +kernel)
private theorem u1289 : ¬P 15443702255 1145179136 :=
  win 1073741824 (j 31 (j 11 (j 22 (j 26 (j 10 (j 17 (r u713) (r u1274)) (j 17 (r u736) (r u1275))) z) (j 10 (j 17 (j 26 (r u716) (r u717)) (j 26 (r u1276) (r u1277))) (j 17 (j 26 (r u737) (r u738)) (j 26 (r u1278) (r u1279))))) (j 17 (j 22 (j 26 (j 10 (r u1280) (r u1266)) z) (j 10 (j 26 (r u1281) (r u1282)) (j 26 (r u1268) (r u1269)))) (j 22 (j 26 (j 10 (r u1283) (r u1284)) z) (j 10 (j 26 (r u1285) (r u1286)) (j 26 (r u1287) (r u1288)))))) o) (by decide +kernel)
private theorem u1290 : ¬P 8858645999 4437739520 :=
  win 4294967296 (j 33 z o) (by decide +kernel)
private theorem u1291 : ¬P 8867034607 4433545216 :=
  win 134217728 (j 28 z o) (by decide +kernel)
private theorem u1292 : ¬P 9001252335 4366436352 :=
  win 4366270464 (j 23 z (j 27 z (j 33 z o))) (by decide +kernel)
private theorem u1293 : ¬P 15443703279 1145210880 :=
  win 1073741824 (j 31 (j 11 (j 15 (j 22 (j 26 (j 17 (r u736) (r u1275)) z) (j 17 (j 26 (r u737) (r u738)) (j 26 (r u1278) (r u1279)))) z) (j 17 (j 22 (j 26 (j 15 (r u1266) (r u1267)) z) (j 15 (j 26 (r u1268) (r u1269)) (j 26 (r u1270) (r u1271)))) (j 22 (j 26 (j 15 (r u1284) (r u1290)) z) (j 15 (j 26 (r u1287) (r u1288)) (j 26 (r u1291) (r u1292)))))) o) (by decide +kernel)
private theorem u1294 : ¬P 16550999535 72517632 :=
  win 1048576 (j 25 (j 26 z (j 11 (j 15 (j 22 (j 17 (r u691) (r u692)) (j 17 (r u739) (r u744))) z) (j 17 (j 22 (j 15 (r u1244) (r u1245)) (j 15 (r u1253) (r u1272))) (j 22 (j 15 (r u603) (r u1273)) (j 15 (r u1289) (r u1293)))))) o) (by decide +kernel)
private theorem u1295 : P 16623351279 2263040 :=
  lose (j 11 (j 21 (j 15 (j 17 (r u685) (r u745)) z) (j 17 (j 15 (r u756) (r u873)) (j 15 (r u892) (r u983)))) (j 17 (j 15 (j 21 (r u989) (r u996)) (j 21 (r u1134) (r u1236))) (j 21 (j 15 (r u1243) (r u1294)) (j 15 (r u586) o)))) (by decide +kernel)

theorem board3_2_2 : ¬P 13581 2210 := u0
theorem board4_1_1 : P 507340 34 := u27
theorem board4_2_1 : P 507304 69 := u48
theorem board4_1_2 : P 506254 1089 := u66
theorem board4_2_2 : P 505101 2210 := u70
theorem board5_1_1 : ¬P 16235980 34 := u127
theorem board5_2_1 : ¬P 16235944 69 := u142
theorem board5_1_2 : P 16234894 1089 := u177
theorem board5_2_2 : ¬P 16233741 2210 := u185
theorem board5_1_3 : ¬P 16200143 34848 := u191
theorem board5_2_3 : P 16163247 70720 := u205
theorem board6_1_1 : ¬P 519552460 34 := u343
theorem board6_2_1 : ¬P 519552424 69 := u347
theorem board6_1_3 : P 519516623 34848 := u448
theorem board6_2_3 : P 519479727 70720 := u503
theorem board7_1_4 : P 16624531951 1115136 := u609
theorem board7_2_4 : P 16623351279 2263040 := u1295

end Atlas
end LinkStones.Four

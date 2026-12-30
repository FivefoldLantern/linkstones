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
private theorem v0 : ¬P 6144 9408 :=
  win 1088 (j 11 z o) (by decide +kernel)
private theorem v1 : ¬P 7168 8416 :=
  win 64 (j 11 z o) (by decide +kernel)
private theorem v2 : ¬P 7232 8354 :=
  win 8354 (j 6 z (j 12 z (j 10 z o))) (by decide +kernel)
private theorem v3 : ¬P 14336 1472 :=
  win 128 (j 12 z o) (by decide +kernel)
private theorem v4 : ¬P 14464 1348 :=
  win 1348 (j 7 z (j 13 z (j 11 z o))) (by decide +kernel)
private theorem v5 : ¬P 15360 480 :=
  win 64 (j 11 z o) (by decide +kernel)
private theorem v6 : ¬P 15424 418 :=
  win 162 (j 12 z (j 6 z (j 10 z o))) (by decide +kernel)
private theorem v7 : ¬P 15488 356 :=
  win 324 (j 11 z (j 7 z (j 13 z o))) (by decide +kernel)
private theorem v8 : P 15552 294 :=
  lose (j 8 (j 2 (j 5 (j 1 (r v0) z) (j 1 (r v1) (r v2))) z) (j 5 (j 1 (j 2 (r v3) (r v4)) z) (j 2 (j 1 (r v5) (r v6)) (j 1 (r v7) o)))) (by decide +kernel)
private theorem v9 : ¬P 13312 2464 :=
  win 128 (j 12 z o) (by decide +kernel)
private theorem v10 : ¬P 13568 2216 :=
  win 136 (j 8 z (j 12 z o)) (by decide +kernel)
private theorem v11 : ¬P 15392 449 :=
  win 128 (j 12 z o) (by decide +kernel)
private theorem v12 : ¬P 15520 325 :=
  win 325 (j 11 z (j 7 z (j 5 z (j 13 z o)))) (by decide +kernel)
private theorem v13 : ¬P 15616 232 :=
  win 64 (j 11 z o) (by decide +kernel)
private theorem v14 : ¬P 15648 201 :=
  win 65 (j 11 z (j 5 z o)) (by decide +kernel)
private theorem v15 : ¬P 12288 2432 :=
  win 2176 (j 12 z o) (by decide +kernel)
private theorem v16 : ¬P 12416 2372 :=
  win 2048 (j 12 z o) (by decide +kernel)
private theorem v17 : ¬P 12544 2184 :=
  win 2184 (j 8 z (j 12 z o)) (by decide +kernel)
private theorem v18 : ¬P 12672 2124 :=
  win 2056 (j 8 z (j 12 z o)) (by decide +kernel)
private theorem v19 : ¬P 15744 108 :=
  win 32 (j 10 (j 3 (j 2 (j 6 (r v15) z) (j 6 z (r v16))) (j 2 (j 6 (r v17) z) (j 6 z (r v18)))) o) (by decide +kernel)
private theorem v20 : P 15776 77 :=
  lose (j 6 (j 2 (j 0 (j 3 (r v9) (r v10)) z) z) (j 3 (j 2 (j 0 (r v5) (r v11)) (j 0 (r v7) (r v12))) (j 2 (j 0 (r v13) (r v14)) (j 0 (r v19) o)))) (by decide +kernel)
private theorem v21 : ¬P 196608 301056 :=
  win 34816 (j 16 z o) (by decide +kernel)
private theorem v22 : ¬P 229376 269312 :=
  win 2048 (j 16 z o) (by decide +kernel)
private theorem v23 : ¬P 231424 267328 :=
  win 267328 (j 11 z (j 17 z (j 15 z o))) (by decide +kernel)
private theorem v24 : ¬P 505856 1472 :=
  win 256 (j 13 (j 7 (j 10 (j 6 (r v21) z) (j 6 (r v22) (r v23))) z) o) (by decide +kernel)
private theorem v25 : ¬P 393216 77824 :=
  win 69632 (j 17 z o) (by decide +kernel)
private theorem v26 : ¬P 401408 69888 :=
  win 69888 (j 13 z (j 17 z o)) (by decide +kernel)
private theorem v27 : ¬P 458752 47104 :=
  win 4096 (j 17 z o) (by decide +kernel)
private theorem v28 : ¬P 466944 39168 :=
  win 4352 (j 17 z (j 13 z o)) (by decide +kernel)
private theorem v29 : ¬P 397312 75904 :=
  win 65536 (j 17 z o) (by decide +kernel)
private theorem v30 : ¬P 405504 67968 :=
  win 65792 (j 13 z (j 17 z o)) (by decide +kernel)
private theorem v31 : ¬P 505984 1348 :=
  win 1092 (j 11 (j 7 (j 15 (j 8 (r v25) (r v26)) z) z) (j 7 (j 15 z (j 8 (r v27) (r v28))) (j 15 (j 8 (r v29) (r v30)) o))) (by decide +kernel)
private theorem v32 : ¬P 462848 43136 :=
  win 43136 (j 12 z (j 18 z (j 16 z o))) (by decide +kernel)
private theorem v33 : ¬P 506112 1224 :=
  win 1096 (j 11 (j 7 (j 15 (j 8 (r v25) (r v26)) z) z) (j 8 (j 7 (j 15 z (r v27)) (j 15 (r v29) (r v32))) (j 15 (j 7 z (r v30)) o))) (by decide +kernel)
private theorem v34 : ¬P 499712 7424 :=
  win 2048 (j 16 z o) (by decide +kernel)
private theorem v35 : ¬P 501760 5440 :=
  win 5440 (j 17 z (j 13 z (j 11 z (j 15 z o)))) (by decide +kernel)
private theorem v36 : ¬P 506240 1100 :=
  win 4 (j 7 (j 3 (j 10 (j 6 (r v28) z) (j 6 (r v34) (r v35))) z) o) (by decide +kernel)
private theorem v37 : ¬P 425984 78848 :=
  win 4096 (j 17 z o) (by decide +kernel)
private theorem v38 : ¬P 434176 70912 :=
  win 4352 (j 13 z (j 17 z o)) (by decide +kernel)
private theorem v39 : ¬P 506880 480 :=
  win 64 (j 11 (j 7 (j 5 (j 8 (r v37) (r v38)) z) z) o) (by decide +kernel)
private theorem v40 : ¬P 360448 142336 :=
  win 1024 (j 15 z o) (by decide +kernel)
private theorem v41 : ¬P 361472 141344 :=
  win 2080 (j 10 z (j 16 z o)) (by decide +kernel)
private theorem v42 : ¬P 491520 15360 :=
  win 2048 (j 16 z o) (by decide +kernel)
private theorem v43 : ¬P 492544 14368 :=
  win 4096 (j 17 z o) (by decide +kernel)
private theorem v44 : ¬P 500736 6432 :=
  win 2080 (j 16 z (j 10 z o)) (by decide +kernel)
private theorem v45 : ¬P 506944 418 :=
  win 130 (j 12 (j 8 (j 6 (j 5 (r v40) (r v41)) z) z) (j 6 (j 8 (j 5 (r v42) (r v43)) (j 5 (r v34) (r v44))) o)) (by decide +kernel)
private theorem v46 : ¬P 507008 356 :=
  win 68 (j 11 (j 7 (j 5 (j 8 (r v37) (r v38)) z) z) (j 7 (j 8 (j 5 (r v42) (r v43)) (j 5 (r v34) (r v44))) o)) (by decide +kernel)
private theorem v47 : ¬P 493568 13376 :=
  win 5184 (j 17 z (j 11 z (j 15 z o))) (by decide +kernel)
private theorem v48 : ¬P 495616 11392 :=
  win 10368 (j 16 z (j 12 z (j 18 z o))) (by decide +kernel)
private theorem v49 : ¬P 507072 294 :=
  win 294 (j 13 (j 7 (j 10 (j 6 (r v21) z) (j 6 (r v22) (r v23))) z) (j 10 (j 6 (j 7 (r v27) (r v32)) z) (j 7 (j 6 (r v42) (r v47)) (j 6 (r v48) o)))) (by decide +kernel)
private theorem v50 : ¬P 434432 70792 :=
  win 4096 (j 13 z (j 17 z o)) (by decide +kernel)
private theorem v51 : ¬P 507136 232 :=
  win 64 (j 11 (j 5 (j 3 (j 7 (r v38) z) (j 7 z (r v50))) z) o) (by decide +kernel)
private theorem v52 : ¬P 98304 134144 :=
  win 133120 (j 16 z o) (by decide +kernel)
private theorem v53 : ¬P 99328 133152 :=
  win 133152 (j 10 z (j 16 z o)) (by decide +kernel)
private theorem v54 : ¬P 100352 136256 :=
  win 131072 (j 16 z o) (by decide +kernel)
private theorem v55 : ¬P 101376 135264 :=
  win 131104 (j 10 z (j 16 z o)) (by decide +kernel)
private theorem v56 : ¬P 494592 12384 :=
  win 8192 (j 18 (j 6 (j 12 (j 5 (r v52) (r v53)) z) (j 12 z (j 5 (r v54) (r v55)))) o) (by decide +kernel)
private theorem v57 : ¬P 507200 170 :=
  win 138 (j 12 (j 8 (j 6 (j 5 (r v40) (r v41)) z) z) (j 8 (j 6 (j 5 (r v42) (r v43)) (j 5 (r v47) (r v56))) (j 6 (j 5 (r v34) (r v44)) o))) (by decide +kernel)
private theorem v58 : ¬P 507264 108 :=
  win 68 (j 11 (j 5 (j 3 (j 7 (r v38) z) (j 7 z (r v50))) z) (j 7 (j 3 (j 5 (r v34) (r v44)) z) o)) (by decide +kernel)
private theorem v59 : P 507328 46 :=
  lose (j 5 (j 1 (j 3 (j 2 (r v24) (r v31)) (j 2 (r v33) (r v36))) z) (j 3 (j 2 (j 1 (r v39) (r v45)) (j 1 (r v46) (r v49))) (j 2 (j 1 (r v51) (r v57)) (j 1 (r v58) o)))) (by decide +kernel)
private theorem v60 : ¬P 14592 1224 :=
  win 136 (j 12 z (j 8 z o)) (by decide +kernel)
private theorem v61 : ¬P 13576 2212 :=
  win 128 (j 8 z (j 12 z o)) (by decide +kernel)
private theorem v62 : ¬P 8448 4232 :=
  win 4096 (j 13 z o) (by decide +kernel)
private theorem v63 : ¬P 8456 4228 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v64 : ¬P 8584 4164 :=
  win 4164 (j 3 z (j 7 z (j 13 z o))) (by decide +kernel)
private theorem v65 : ¬P 14728 1092 :=
  win 1024 (j 11 (j 2 (j 6 (r v62) z) (j 6 (r v63) (r v64))) o) (by decide +kernel)
private theorem v66 : P 15752 100 :=
  lose (j 2 (j 6 (j 5 z (r v10)) (j 5 (r v60) (r v13))) (j 6 (j 5 z (r v61)) (j 5 (r v65) o))) (by decide +kernel)
private theorem v67 : ¬P 496640 10400 :=
  win 10400 (j 16 z (j 12 z (j 10 z (j 18 z o)))) (by decide +kernel)
private theorem v68 : ¬P 505088 2216 :=
  win 8 (j 8 (j 11 (j 7 (j 5 (r v37) z) z) (j 7 (j 5 (r v42) (r v43)) (j 5 (r v48) (r v67)))) o) (by decide +kernel)
private theorem v69 : ¬P 466952 39172 :=
  win 4096 (j 17 z (j 13 z o)) (by decide +kernel)
private theorem v70 : ¬P 471296 34952 :=
  win 8 (j 8 (j 11 (j 7 (j 15 (r v25) z) z) (j 7 (j 15 z (r v27)) (j 15 (r v29) (r v32)))) o) (by decide +kernel)
private theorem v71 : ¬P 270344 135428 :=
  win 131072 (j 18 z o) (by decide +kernel)
private theorem v72 : ¬P 270592 135304 :=
  win 4096 (j 13 z o) (by decide +kernel)
private theorem v73 : ¬P 274688 133256 :=
  win 133256 (j 8 z (j 12 z (j 18 z o))) (by decide +kernel)
private theorem v74 : ¬P 270600 135300 :=
  win 4096 (j 13 z o) (by decide +kernel)
private theorem v75 : ¬P 274696 133252 :=
  win 133248 (j 8 z (j 12 z (j 18 z o))) (by decide +kernel)
private theorem v76 : ¬P 471304 34948 :=
  win 32768 (j 16 (j 7 (j 2 z (j 11 (r v71) z)) (j 2 (j 11 (r v72) (r v73)) (j 11 (r v74) (r v75)))) o) (by decide +kernel)
private theorem v77 : ¬P 505096 2212 :=
  win 32 (j 10 (j 11 z (j 7 (j 2 z (r v69)) (j 2 (r v70) (r v76)))) o) (by decide +kernel)
private theorem v78 : ¬P 503808 3456 :=
  win 1024 (j 15 (j 8 (j 7 (j 11 (r v25) z) (j 11 z (r v29))) (j 7 (j 11 (r v26) z) (j 11 z (r v30)))) o) (by decide +kernel)
private theorem v79 : ¬P 507168 201 :=
  win 73 (j 11 (j 7 (j 5 (j 8 (r v37) (r v38)) z) z) (j 8 (j 7 (j 5 (r v42) (r v43)) (j 5 (r v48) (r v67))) (j 5 (j 7 (r v34) (r v78)) o))) (by decide +kernel)
private theorem v80 : ¬P 270336 135424 :=
  win 131072 (j 18 z o) (by decide +kernel)
private theorem v81 : ¬P 274432 133504 :=
  win 256 (j 13 z o) (by decide +kernel)
private theorem v82 : ¬P 471432 34884 :=
  win 32836 (j 7 (j 3 (j 11 (j 16 (r v80) (r v26)) z) z) (j 3 (j 11 z (j 16 (r v81) (r v30))) (j 16 (j 11 (r v72) (r v73)) o))) (by decide +kernel)
private theorem v83 : ¬P 507272 100 :=
  win 32 (j 10 (j 2 (j 6 (r v70) z) (j 6 (r v76) (r v82))) o) (by decide +kernel)
private theorem v84 : P 507304 69 :=
  lose (j 6 (j 0 (j 2 (r v68) (r v77)) z) (j 2 (j 0 (r v51) (r v79)) (j 0 (r v83) o))) (by decide +kernel)
private theorem v85 : ¬P 434184 70916 :=
  win 4096 (j 13 z (j 17 z o)) (by decide +kernel)
private theorem v86 : ¬P 499720 7428 :=
  win 2048 (j 16 z o) (by decide +kernel)
private theorem v87 : ¬P 434440 70788 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v88 : ¬P 506248 1092 :=
  win 64 (j 7 (j 2 z (j 11 (j 10 z (r v85)) (j 10 (r v69) (r v86)))) (j 11 (j 10 z (j 2 (r v50) (r v87))) o)) (by decide +kernel)
private theorem v89 : P 507336 38 :=
  lose (j 2 (j 5 (j 1 (r v33) z) (j 1 (r v51) (r v57))) (j 5 (j 1 (r v88) z) (j 1 (r v83) o))) (by decide +kernel)
private theorem v90 : ¬P 504064 3208 :=
  win 1032 (j 8 (j 11 (j 7 (j 15 (r v25) z) z) (j 7 (j 15 z (r v27)) (j 15 (r v29) (r v32)))) (j 15 (j 7 (j 11 (r v26) z) (j 11 z (r v30))) o)) (by decide +kernel)
private theorem v91 : ¬P 506252 1090 :=
  win 2 (j 2 (j 10 (j 6 (r v70) z) (j 6 (r v90) (r v33))) o) (by decide +kernel)
private theorem v92 : P 507340 34 :=
  lose (j 1 (j 5 (r v88) (r v83)) (j 5 (r v91) o)) (by decide +kernel)
private theorem v93 : ¬P 13631488 2523136 :=
  win 131072 (j 22 z o) (by decide +kernel)
private theorem v94 : ¬P 15728640 491520 :=
  win 65536 (j 21 z o) (by decide +kernel)
private theorem v95 : ¬P 15761408 459776 :=
  win 131072 (j 22 z o) (by decide +kernel)
private theorem v96 : ¬P 15859712 364544 :=
  win 331776 (j 21 z (j 17 z (j 23 z o))) (by decide +kernel)
private theorem v97 : ¬P 15892480 332800 :=
  win 332800 (j 21 z (j 17 z (j 15 z (j 23 z o)))) (by decide +kernel)
private theorem v98 : ¬P 16162816 70912 :=
  win 256 (j 13 (j 16 (j 12 (j 10 (r v93) z) z) (j 12 (j 10 (r v94) (r v95)) (j 10 (r v96) (r v97)))) o) (by decide +kernel)
private theorem v99 : ¬P 14942464 1253512 :=
  win 131072 (j 22 z (j 18 z o)) (by decide +kernel)
private theorem v100 : ¬P 12582912 2490368 :=
  win 2228224 (j 22 z o) (by decide +kernel)
private theorem v101 : ¬P 14680064 1507328 :=
  win 131072 (j 22 z o) (by decide +kernel)
private theorem v102 : ¬P 12713984 2428928 :=
  win 2097152 (j 22 z o) (by decide +kernel)
private theorem v103 : ¬P 14811136 1380352 :=
  win 1380352 (j 17 z (j 23 z (j 21 z o))) (by decide +kernel)
private theorem v104 : ¬P 15081472 1118464 :=
  win 256 (j 13 (j 16 (j 12 (j 20 (r v100) z) z) (j 12 (j 20 z (r v101)) (j 20 (r v102) (r v103)))) o) (by decide +kernel)
private theorem v105 : ¬P 8650752 4333568 :=
  win 4194304 (j 23 z o) (by decide +kernel)
private theorem v106 : ¬P 12845056 2236416 :=
  win 2236416 (j 18 z (j 22 z o)) (by decide +kernel)
private theorem v107 : ¬P 8781824 4272128 :=
  win 8192 (j 18 z o) (by decide +kernel)
private theorem v108 : ¬P 12976128 2174976 :=
  win 2105344 (j 18 z (j 22 z o)) (by decide +kernel)
private theorem v109 : ¬P 8658944 4329728 :=
  win 131072 (j 18 z o) (by decide +kernel)
private theorem v110 : ¬P 8790016 4264192 :=
  win 4264192 (j 13 z (j 17 z (j 23 z o))) (by decide +kernel)
private theorem v111 : ¬P 15081728 1118344 :=
  win 1048712 (j 8 (j 12 (j 16 (j 21 (r v105) (r v106)) z) (j 16 z (j 21 (r v107) (r v108)))) (j 21 (j 12 z (j 16 (r v109) (r v110))) o)) (by decide +kernel)
private theorem v112 : ¬P 16163072 70792 :=
  win 1024 (j 15 (j 16 z (j 12 (j 3 z (j 7 z (r v99))) (j 3 (j 7 (r v104) z) (j 7 z (r v111))))) o) (by decide +kernel)
private theorem v113 : ¬P 13893632 2269184 :=
  win 139264 (j 18 z (j 22 z o)) (by decide +kernel)
private theorem v114 : ¬P 13901824 2265344 :=
  win 131072 (j 18 z (j 22 z o)) (by decide +kernel)
private theorem v115 : ¬P 16228352 7424 :=
  win 2048 (j 16 (j 10 (j 8 (j 12 (r v113) z) (j 12 z (r v114))) z) o) (by decide +kernel)
private theorem v116 : ¬P 15990784 237568 :=
  win 65536 (j 21 z o) (by decide +kernel)
private theorem v117 : ¬P 16121856 110592 :=
  win 32768 (j 20 (j 13 (j 12 (j 16 (r v100) z) (j 16 z (r v102))) (j 12 (j 16 (r v106) z) (j 16 z (r v108)))) o) (by decide +kernel)
private theorem v118 : ¬P 16229376 6432 :=
  win 2336 (j 16 (j 12 (j 10 (j 13 (r v93) (r v113)) z) z) (j 13 (j 12 (j 10 (r v94) (r v95)) (j 10 (r v96) (r v97))) (j 10 (j 12 (r v116) (r v117)) o))) (by decide +kernel)
private theorem v119 : ¬P 16023552 205824 :=
  win 66560 (j 21 z (j 15 z o)) (by decide +kernel)
private theorem v120 : ¬P 16232448 3456 :=
  win 2176 (j 16 (j 10 (j 8 (j 12 (r v113) z) (j 12 z (r v114))) z) (j 12 (j 8 (j 10 (r v116) (r v119)) z) o)) (by decide +kernel)
private theorem v121 : ¬P 6291456 9633792 :=
  win 1114112 (j 21 z o) (by decide +kernel)
private theorem v122 : ¬P 15958016 269312 :=
  win 1024 (j 15 (j 11 (j 18 (j 12 (r v121) z) (j 12 (r v101) (r v103))) z) o) (by decide +kernel)
private theorem v123 : ¬P 3145728 4292608 :=
  win 4259840 (j 21 z o) (by decide +kernel)
private theorem v124 : ¬P 3178496 4260864 :=
  win 4260864 (j 15 z (j 21 z o)) (by decide +kernel)
private theorem v125 : ¬P 7340032 8617984 :=
  win 65536 (j 21 z o) (by decide +kernel)
private theorem v126 : ¬P 3211264 4360192 :=
  win 4194304 (j 21 z o) (by decide +kernel)
private theorem v127 : ¬P 7405568 8554496 :=
  win 8554496 (j 16 z (j 22 z (j 20 z o))) (by decide +kernel)
private theorem v128 : ¬P 3244032 4328448 :=
  win 4195328 (j 15 z (j 21 z o)) (by decide +kernel)
private theorem v129 : ¬P 15959040 268320 :=
  win 266272 (j 17 (j 11 (j 23 (j 10 (r v123) (r v124)) z) z) (j 10 (j 11 (j 23 z (r v125)) (j 23 (r v126) (r v127))) (j 23 (j 11 z (r v128)) o))) (by decide +kernel)
private theorem v130 : ¬P 16233472 2464 :=
  win 256 (j 13 (j 7 (j 11 (j 5 (r v97) z) (j 5 (r v122) (r v129))) z) o) (by decide +kernel)
private theorem v131 : ¬P 14942208 1253376 :=
  win 139264 (j 22 z (j 18 z o)) (by decide +kernel)
private theorem v132 : ¬P 15085568 1116544 :=
  win 2176 (j 12 (j 8 (j 16 (j 20 (r v106) z) (j 20 z (r v131))) z) o) (by decide +kernel)
private theorem v133 : ¬P 15085824 1116296 :=
  win 1050760 (j 12 (j 8 (j 16 (j 21 (r v105) (r v106)) z) z) (j 8 (j 16 z (j 21 (r v107) (r v108))) (j 21 (j 16 (r v109) (r v110)) o))) (by decide +kernel)
private theorem v134 : ¬P 16232704 3208 :=
  win 1024 (j 15 (j 7 (j 3 (j 11 (r v104) z) z) (j 3 (j 11 z (r v132)) (j 11 (r v111) (r v133)))) o) (by decide +kernel)
private theorem v135 : P 16233728 2216 :=
  lose (j 11 (j 5 (j 3 (j 7 (r v98) z) (j 7 z (r v112))) z) (j 7 (j 3 (j 5 (r v115) (r v118)) z) (j 3 (j 5 (r v120) (r v130)) (j 5 (r v134) o)))) (by decide +kernel)
private theorem v136 : ¬P 434184 70912 :=
  win 4096 (j 13 z (j 17 z o)) (by decide +kernel)
private theorem v137 : ¬P 466952 39168 :=
  win 4096 (j 17 z (j 13 z o)) (by decide +kernel)
private theorem v138 : ¬P 499720 7424 :=
  win 2048 (j 16 z o) (by decide +kernel)
private theorem v139 : ¬P 434440 70784 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v140 : ¬P 270344 135424 :=
  win 131072 (j 18 z o) (by decide +kernel)
private theorem v141 : ¬P 264 8320 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v142 : ¬P 270600 135296 :=
  win 131072 (j 18 (j 7 z (j 12 (r v141) z)) o) (by decide +kernel)
private theorem v143 : ¬P 274696 133248 :=
  win 133120 (j 12 (j 7 z (j 18 (r v141) z)) (j 18 z o)) (by decide +kernel)
private theorem v144 : ¬P 471304 34944 :=
  win 32768 (j 16 (j 7 (j 11 (r v140) z) (j 11 (r v142) (r v143))) o) (by decide +kernel)
private theorem v145 : P 504072 3200 :=
  lose (j 7 (j 11 (j 10 z (r v136)) (j 10 (r v137) (r v138))) (j 11 (j 10 z (r v139)) (j 10 (r v144) o))) (by decide +kernel)
private theorem v146 : ¬P 14942216 1253632 :=
  win 139264 (j 22 z (j 18 z o)) (by decide +kernel)
private theorem v147 : ¬P 15990792 237824 :=
  win 65536 (j 21 z o) (by decide +kernel)
private theorem v148 : ¬P 16056328 174336 :=
  win 174080 (j 22 z (j 18 z (j 16 z (j 20 z o)))) (by decide +kernel)
private theorem v149 : ¬P 16199944 34944 :=
  win 128 (j 8 z (j 12 (j 15 (j 11 (r v146) z) (j 11 (r v147) (r v148))) o)) (by decide +kernel)
private theorem v150 : ¬P 8650760 4333824 :=
  win 4194304 (j 23 z o) (by decide +kernel)
private theorem v151 : ¬P 8658952 4329728 :=
  win 131072 (j 18 z o) (by decide +kernel)
private theorem v152 : ¬P 8790024 4264192 :=
  win 4263936 (j 13 z (j 17 z (j 23 z o))) (by decide +kernel)
private theorem v153 : ¬P 15081480 1118464 :=
  win 1048576 (j 21 (j 8 z (j 12 (j 16 (r v150) z) (j 16 (r v151) (r v152)))) o) (by decide +kernel)
private theorem v154 : ¬P 15081736 1118336 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v155 : ¬P 12845064 2236672 :=
  win 2236416 (j 18 z (j 22 z o)) (by decide +kernel)
private theorem v156 : ¬P 15085832 1116288 :=
  win 2176 (j 8 z (j 12 (j 16 (j 20 (r v155) z) (j 20 z (r v146))) o)) (by decide +kernel)
private theorem v157 : ¬P 16232712 3200 :=
  win 1024 (j 15 (j 7 (j 11 (r v153) z) (j 11 (r v154) (r v156))) o) (by decide +kernel)
private theorem v158 : ¬P 12845320 2236544 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v159 : ¬P 14942472 1253504 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v160 : ¬P 12853512 2232448 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v161 : ¬P 12853640 2232384 :=
  win 2228224 (j 18 z (j 22 z o)) (by decide +kernel)
private theorem v162 : ¬P 12984584 2166912 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v163 : ¬P 262408 8528000 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v164 : ¬P 270600 8523904 :=
  win 8519680 (j 18 (j 7 z (j 12 (r v141) z)) o) (by decide +kernel)
private theorem v165 : ¬P 392 12352 :=
  win 8192 (j 8 z o) (by decide +kernel)
private theorem v166 : ¬P 270728 8523840 :=
  win 8519680 (j 18 (j 6 (j 12 (r v141) z) (j 12 z (r v165))) o) (by decide +kernel)
private theorem v167 : ¬P 12984712 2166848 :=
  win 2097152 (j 22 (j 16 (j 12 (j 6 (r v163) z) (j 6 (r v164) (r v166))) z) o) (by decide +kernel)
private theorem v168 : ¬P 16200072 34880 :=
  win 34816 (j 12 (j 6 (j 16 (j 20 (r v158) z) (j 20 z (r v159))) z) (j 16 (j 20 (j 6 (r v160) (r v161)) z) (j 20 (j 6 (r v162) (r v167)) o))) (by decide +kernel)
private theorem v169 : P 16234888 1088 :=
  lose (j 6 (j 10 (r v149) (r v157)) (j 10 (r v168) o)) (by decide +kernel)
private theorem v170 : P 504072 3204 :=
  lose (j 7 (j 2 z (j 11 (j 10 z (r v85)) (j 10 (r v69) (r v86)))) (j 11 (j 10 z (j 2 (r v50) (r v87))) (j 2 (j 10 (r v70) (r v90)) (j 10 (r v76) o)))) (by decide +kernel)
private theorem v171 : ¬P 13893888 2269320 :=
  win 131072 (j 18 z (j 22 z o)) (by decide +kernel)
private theorem v172 : ¬P 15991040 237704 :=
  win 65536 (j 21 z o) (by decide +kernel)
private theorem v173 : ¬P 13902080 2265224 :=
  win 136 (j 8 (j 17 z (j 21 z (j 15 z (j 12 (r v113) z)))) o) (by decide +kernel)
private theorem v174 : ¬P 16199936 34952 :=
  win 2048 (j 12 (j 3 z (j 7 z (j 16 (j 15 z (r v171)) (j 15 (r v99) (r v172))))) (j 16 (j 15 z (j 3 (j 7 (r v114) z) (j 7 z (r v173)))) o)) (by decide +kernel)
private theorem v175 : ¬P 16187392 47104 :=
  win 8192 (j 18 (j 12 (j 15 (j 11 (r v121) z) (j 11 (r v125) (r v127))) z) o) (by decide +kernel)
private theorem v176 : ¬P 16191488 43136 :=
  win 34944 (j 16 (j 12 (j 20 (j 13 (r v100) (r v106)) z) z) (j 12 (j 20 z (j 13 (r v101) (r v131))) (j 20 (j 13 (r v102) (r v108)) o))) (by decide +kernel)
private theorem v177 : ¬P 16220160 15360 :=
  win 2048 (j 16 (j 12 (j 10 (j 13 (r v93) (r v113)) z) z) o) (by decide +kernel)
private theorem v178 : ¬P 11534336 4554752 :=
  win 32768 (j 20 z o) (by decide +kernel)
private theorem v179 : ¬P 11567104 4523008 :=
  win 66560 (j 15 z (j 21 z o)) (by decide +kernel)
private theorem v180 : ¬P 16222208 13376 :=
  win 4160 (j 17 (j 13 (j 11 (j 10 (r v178) (r v179)) z) z) (j 11 (j 13 (j 10 (r v94) (r v95)) (j 10 (r v116) (r v119))) o)) (by decide +kernel)
private theorem v181 : ¬P 16224256 11392 :=
  win 2176 (j 16 (j 12 (j 10 (j 13 (r v93) (r v113)) z) z) (j 12 (j 13 (j 10 (r v94) (r v95)) (j 10 (r v116) (r v119))) o)) (by decide +kernel)
private theorem v182 : ¬P 15794176 428032 :=
  win 165888 (j 22 z (j 16 z (j 20 z o))) (by decide +kernel)
private theorem v183 : ¬P 16226304 9408 :=
  win 9408 (j 18 (j 12 (j 15 (j 11 (r v121) z) (j 11 (r v125) (r v127))) z) (j 15 (j 11 (j 12 (r v101) (r v103)) z) (j 12 (j 11 (r v94) (r v182)) (j 11 (r v96) o)))) (by decide +kernel)
private theorem v184 : ¬P 16234752 1224 :=
  win 8 (j 8 (j 10 (j 6 (j 7 (r v175) (r v176)) z) (j 7 (j 6 (r v177) (r v180)) (j 6 (r v181) (r v183)))) o) (by decide +kernel)
private theorem v185 : ¬P 14942216 1253636 :=
  win 139264 (j 22 z (j 18 z o)) (by decide +kernel)
private theorem v186 : ¬P 15990792 237828 :=
  win 65536 (j 21 z o) (by decide +kernel)
private theorem v187 : ¬P 16056328 174340 :=
  win 174080 (j 22 z (j 18 z (j 16 z (j 20 z o)))) (by decide +kernel)
private theorem v188 : ¬P 16199944 34948 :=
  win 128 (j 8 z (j 12 (j 2 z (j 15 (j 11 (r v185) z) (j 11 (r v186) (r v187)))) o)) (by decide +kernel)
private theorem v189 : ¬P 8650760 4333828 :=
  win 139264 (j 18 z o) (by decide +kernel)
private theorem v190 : ¬P 8658952 4329732 :=
  win 131072 (j 18 z o) (by decide +kernel)
private theorem v191 : ¬P 8790024 4264196 :=
  win 4263936 (j 13 z (j 17 z (j 23 z o))) (by decide +kernel)
private theorem v192 : ¬P 15081480 1118468 :=
  win 1048576 (j 21 (j 8 z (j 2 z (j 12 (j 16 (r v189) z) (j 16 (r v190) (r v191))))) o) (by decide +kernel)
private theorem v193 : ¬P 16232712 3204 :=
  win 1152 (j 8 z (j 12 (j 2 z (j 15 (j 11 (r v185) z) (j 11 (r v186) (r v187)))) (j 15 (j 2 z (j 11 (r v192) z)) o))) (by decide +kernel)
private theorem v194 : ¬P 16130048 102656 :=
  win 33024 (j 13 (j 16 (j 12 (j 20 (r v100) z) z) (j 12 (j 20 z (r v101)) (j 20 (r v102) (r v103)))) (j 20 (j 12 (j 16 (r v106) z) (j 16 z (r v108))) o)) (by decide +kernel)
private theorem v195 : ¬P 16195584 39168 :=
  win 35072 (j 16 (j 12 (j 20 (j 13 (r v100) (r v106)) z) z) (j 13 (j 12 (j 20 z (r v101)) (j 20 (r v102) (r v103))) (j 20 (j 12 z (r v108)) o))) (by decide +kernel)
private theorem v196 : ¬P 16056320 174080 :=
  win 174080 (j 22 z (j 18 z (j 16 z (j 20 z o)))) (by decide +kernel)
private theorem v197 : ¬P 16199680 35200 :=
  win 128 (j 12 (j 8 (j 15 (j 11 (r v131) z) (j 11 (r v116) (r v196))) z) o) (by decide +kernel)
private theorem v198 : ¬P 16200072 34884 :=
  win 68 (j 7 (j 3 (j 15 (j 11 (r v104) z) (j 11 (r v194) (r v195))) z) (j 3 (j 11 z (j 15 (r v132) (r v197))) o)) (by decide +kernel)
private theorem v199 : P 16234888 1092 :=
  lose (j 2 (j 10 (j 6 (r v174) z) (j 6 (r v134) (r v184))) (j 6 (j 10 (r v188) (r v193)) (j 10 (r v198) o))) (by decide +kernel)
private theorem v200 : ¬P 16199948 34946 :=
  win 130 (j 8 z (j 2 z (j 12 (j 15 (j 11 (r v185) z) (j 11 (r v186) (r v187))) o))) (by decide +kernel)
private theorem v201 : ¬P 16232716 3202 :=
  win 1154 (j 8 z (j 2 z (j 12 (j 15 (j 11 (r v185) z) (j 11 (r v186) (r v187))) (j 15 (j 11 (r v192) z) o)))) (by decide +kernel)
private theorem v202 : ¬P 13893896 2269316 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v203 : ¬P 14942472 1253508 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v204 : ¬P 15991048 237700 :=
  win 65536 (j 21 z o) (by decide +kernel)
private theorem v205 : ¬P 13893900 2269314 :=
  win 130 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v206 : ¬P 14942476 1253506 :=
  win 130 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v207 : ¬P 15991052 237698 :=
  win 65536 (j 21 z o) (by decide +kernel)
private theorem v208 : ¬P 13902088 2265220 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v209 : ¬P 13902216 2265156 :=
  win 4164 (j 13 z (j 3 z (j 7 z o))) (by decide +kernel)
private theorem v210 : ¬P 13902092 2265218 :=
  win 130 (j 8 z (j 2 z o)) (by decide +kernel)
private theorem v211 : ¬P 13902220 2265154 :=
  win 131072 (j 18 z (j 22 z o)) (by decide +kernel)
private theorem v212 : ¬P 16200076 34882 :=
  win 2048 (j 12 (j 6 (j 1 (j 16 (j 15 z (r v202)) (j 15 (r v203) (r v204))) (j 16 (j 15 z (r v205)) (j 15 (r v206) (r v207)))) z) (j 16 (j 15 z (j 1 (j 6 (r v208) (r v209)) (j 6 (r v210) (r v211)))) o)) (by decide +kernel)
private theorem v213 : ¬P 12845324 2236546 :=
  win 2236546 (j 2 z (j 8 z (j 18 z (j 22 z o)))) (by decide +kernel)
private theorem v214 : ¬P 12845326 2236609 :=
  win 2228224 (j 18 z (j 22 z o)) (by decide +kernel)
private theorem v215 : ¬P 14942478 1253569 :=
  win 131072 (j 22 z (j 18 z o)) (by decide +kernel)
private theorem v216 : ¬P 12853516 2232450 :=
  win 2228224 (j 18 z (j 22 z o)) (by decide +kernel)
private theorem v217 : ¬P 12853644 2232386 :=
  win 2228224 (j 18 z (j 22 z o)) (by decide +kernel)
private theorem v218 : ¬P 12853646 2232385 :=
  win 2228224 (j 18 z (j 22 z o)) (by decide +kernel)
private theorem v219 : ¬P 12984588 2166914 :=
  win 130 (j 8 z (j 2 z o)) (by decide +kernel)
private theorem v220 : ¬P 262408 8528004 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v221 : ¬P 262412 8528002 :=
  win 130 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v222 : ¬P 270600 8523908 :=
  win 8519808 (j 8 z (j 18 z o)) (by decide +kernel)
private theorem v223 : ¬P 270728 8523844 :=
  win 4164 (j 13 z (j 3 z (j 7 z o))) (by decide +kernel)
private theorem v224 : ¬P 264 8324 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v225 : ¬P 268 8322 :=
  win 8322 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v226 : ¬P 270604 8523906 :=
  win 8519680 (j 18 (j 7 z (j 12 (j 1 (r v224) (r v225)) z)) o) (by decide +kernel)
private theorem v227 : ¬P 392 12356 :=
  win 8192 (j 8 z o) (by decide +kernel)
private theorem v228 : ¬P 396 12354 :=
  win 8194 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v229 : ¬P 270732 8523842 :=
  win 8519680 (j 18 (j 1 (j 6 (j 12 (r v224) z) (j 12 z (r v227))) (j 6 (j 12 (r v225) z) (j 12 z (r v228)))) o) (by decide +kernel)
private theorem v230 : ¬P 12984716 2166850 :=
  win 2097152 (j 22 (j 16 (j 12 (j 6 (j 1 (r v220) (r v221)) z) (j 1 (j 6 (r v222) (r v223)) (j 6 (r v226) (r v229)))) z) o) (by decide +kernel)
private theorem v231 : ¬P 262414 8528065 :=
  win 128 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v232 : ¬P 8456 266372 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v233 : ¬P 8584 266308 :=
  win 266308 (j 3 z (j 7 z (j 13 z o))) (by decide +kernel)
private theorem v234 : ¬P 270734 8523841 :=
  win 8519681 (j 1 (j 12 (j 6 (j 18 (r v224) z) z) (j 6 (j 18 z (r v232)) (j 18 (r v227) (r v233)))) (j 18 (j 6 (j 12 (r v225) z) (j 12 z (r v228))) o)) (by decide +kernel)
private theorem v235 : ¬P 12984718 2166849 :=
  win 2097152 (j 22 (j 16 (j 6 (j 0 (j 12 (r v221) (r v226)) z) (j 12 (j 0 z (r v231)) (j 0 (r v229) (r v234)))) z) o) (by decide +kernel)
private theorem v236 : ¬P 16200078 34881 :=
  win 34816 (j 12 (j 0 (j 6 (j 16 (j 20 (r v213) z) (j 20 z (r v206))) z) (j 6 z (j 16 (j 20 (r v214) z) (j 20 z (r v215))))) (j 16 (j 20 (j 6 (j 0 (r v216) z) (j 0 (r v217) (r v218))) z) (j 20 (j 6 (j 0 (r v219) z) (j 0 (r v230) (r v235))) o))) (by decide +kernel)
private theorem v237 : ¬P 16234892 1090 :=
  win 2 (j 2 (j 10 (j 6 (r v174) z) (j 6 (r v134) (r v184))) o) (by decide +kernel)
private theorem v238 : P 16234894 1089 :=
  lose (j 6 (j 0 (j 10 (r v200) (r v201)) z) (j 10 (j 0 (r v212) (r v236)) (j 0 (r v237) o))) (by decide +kernel)
private theorem v239 : ¬P 8654848 272771200 :=
  win 272629760 (j 23 z o) (by decide +kernel)
private theorem v240 : ¬P 411308032 71444608 :=
  win 67108864 (j 27 (j 13 z (j 17 z (j 7 z (j 11 z (j 22 z (r v239)))))) o) (by decide +kernel)
private theorem v241 : ¬P 415502336 69347456 :=
  win 67108864 (j 27 (j 13 z (j 17 z (j 7 z (j 11 z (j 21 (r v239) z))))) o) (by decide +kernel)
private theorem v242 : ¬P 518393856 1124480 :=
  win 1114112 (j 17 z (j 21 (j 13 z (j 7 z (j 11 z (j 25 (r v240) z)))) (j 25 (j 13 z (j 7 z (j 11 z (r v241)))) o))) (by decide +kernel)
private theorem v243 : ¬P 201326592 308281344 :=
  win 35651584 (j 26 z o) (by decide +kernel)
private theorem v244 : ¬P 234881024 275775488 :=
  win 2097152 (j 26 z o) (by decide +kernel)
private theorem v245 : ¬P 236978176 273743872 :=
  win 273743872 (j 21 z (j 27 z (j 25 z o))) (by decide +kernel)
private theorem v246 : ¬P 517996544 1507328 :=
  win 262144 (j 23 (j 17 (j 20 (j 16 (r v243) z) (j 16 (r v244) (r v245))) z) o) (by decide +kernel)
private theorem v247 : ¬P 402653184 79691776 :=
  win 71303168 (j 27 z o) (by decide +kernel)
private theorem v248 : ¬P 411041792 71565312 :=
  win 71565312 (j 23 z (j 27 z o)) (by decide +kernel)
private theorem v249 : ¬P 469762048 48234496 :=
  win 4194304 (j 27 z o) (by decide +kernel)
private theorem v250 : ¬P 406847488 77725696 :=
  win 67108864 (j 27 z o) (by decide +kernel)
private theorem v251 : ¬P 473956352 44171264 :=
  win 44171264 (j 22 z (j 28 z (j 26 z o))) (by decide +kernel)
private theorem v252 : ¬P 415236096 69599232 :=
  win 67371008 (j 23 z (j 27 z o)) (by decide +kernel)
private theorem v253 : ¬P 518258688 1253376 :=
  win 1122304 (j 21 (j 17 (j 25 (j 18 (r v247) (r v248)) z) z) (j 18 (j 17 (j 25 z (r v249)) (j 25 (r v250) (r v251))) (j 25 (j 17 z (r v252)) o))) (by decide +kernel)
private theorem v254 : ¬P 436207616 80740352 :=
  win 4194304 (j 27 z o) (by decide +kernel)
private theorem v255 : ¬P 444596224 72613888 :=
  win 4456448 (j 23 z (j 27 z o)) (by decide +kernel)
private theorem v256 : ¬P 519045120 491520 :=
  win 65536 (j 21 (j 17 (j 15 (j 18 (r v254) (r v255)) z) z) o) (by decide +kernel)
private theorem v257 : ¬P 369098752 145752064 :=
  win 1048576 (j 25 z o) (by decide +kernel)
private theorem v258 : ¬P 370147328 144736256 :=
  win 2129920 (j 20 z (j 26 z o)) (by decide +kernel)
private theorem v259 : ¬P 503316480 15728640 :=
  win 2097152 (j 26 z o) (by decide +kernel)
private theorem v260 : ¬P 504365056 14712832 :=
  win 4194304 (j 27 z o) (by decide +kernel)
private theorem v261 : ¬P 511705088 7602176 :=
  win 2097152 (j 26 z o) (by decide +kernel)
private theorem v262 : ¬P 512753664 6586368 :=
  win 2129920 (j 26 z (j 20 z o)) (by decide +kernel)
private theorem v263 : ¬P 519110656 428032 :=
  win 133120 (j 22 (j 18 (j 16 (j 15 (r v257) (r v258)) z) z) (j 16 (j 18 (j 15 (r v259) (r v260)) (j 15 (r v261) (r v262))) o)) (by decide +kernel)
private theorem v264 : ¬P 444858368 72491008 :=
  win 4194304 (j 23 z (j 27 z o)) (by decide +kernel)
private theorem v265 : ¬P 519307264 237568 :=
  win 65536 (j 21 (j 15 (j 13 (j 17 (r v255) z) (j 17 z (r v264))) z) o) (by decide +kernel)
private theorem v266 : ¬P 505413632 13697024 :=
  win 5308416 (j 27 z (j 21 z (j 25 z o))) (by decide +kernel)
private theorem v267 : ¬P 100663296 137363456 :=
  win 136314880 (j 26 z o) (by decide +kernel)
private theorem v268 : ¬P 101711872 136347648 :=
  win 136347648 (j 20 z (j 26 z o)) (by decide +kernel)
private theorem v269 : ¬P 102760448 139526144 :=
  win 134217728 (j 26 z o) (by decide +kernel)
private theorem v270 : ¬P 103809024 138510336 :=
  win 134250496 (j 20 z (j 26 z o)) (by decide +kernel)
private theorem v271 : ¬P 506462208 12681216 :=
  win 8388608 (j 28 (j 16 (j 22 (j 15 (r v267) (r v268)) z) (j 22 z (j 15 (r v269) (r v270)))) o) (by decide +kernel)
private theorem v272 : ¬P 519372800 174080 :=
  win 141312 (j 22 (j 18 (j 16 (j 15 (r v257) (r v258)) z) z) (j 18 (j 16 (j 15 (r v259) (r v260)) (j 15 (r v266) (r v271))) (j 16 (j 15 (r v261) (r v262)) o))) (by decide +kernel)
private theorem v273 : ¬P 519507968 43136 :=
  win 128 (j 12 (j 15 (j 11 (j 13 (r v246) (r v253)) z) (j 13 (j 11 (r v256) (r v263)) (j 11 (r v265) (r v272)))) o) (by decide +kernel)
private theorem v274 : ¬P 444604544 72618244 :=
  win 4194304 (j 23 z (j 27 z o)) (by decide +kernel)
private theorem v275 : ¬P 478158976 40112388 :=
  win 4194304 (j 27 z (j 23 z o)) (by decide +kernel)
private theorem v276 : ¬P 511713408 7606532 :=
  win 2097152 (j 26 z o) (by decide +kernel)
private theorem v277 : ¬P 444866688 72487172 :=
  win 131072 (j 18 z o) (by decide +kernel)
private theorem v278 : ¬P 518398080 1118468 :=
  win 65536 (j 17 (j 8 z (j 12 z (j 2 z (j 21 (j 20 z (r v274)) (j 20 (r v275) (r v276)))))) (j 21 (j 8 z (j 12 z (j 2 z (j 20 z (r v277))))) o)) (by decide +kernel)
private theorem v279 : ¬P 276832384 138678532 :=
  win 134217728 (j 28 z o) (by decide +kernel)
private theorem v280 : ¬P 277094528 138547460 :=
  win 4194304 (j 23 z o) (by decide +kernel)
private theorem v281 : ¬P 270464 8524036 :=
  win 8519680 (j 18 z o) (by decide +kernel)
private theorem v282 : ¬P 281288832 136450308 :=
  win 136314880 (j 22 (j 8 z (j 12 z (j 2 z (j 17 z (j 28 (r v281) z))))) (j 28 z o)) (by decide +kernel)
private theorem v283 : ¬P 482615424 35787012 :=
  win 33554432 (j 26 (j 8 z (j 12 z (j 2 z (j 17 (j 21 (r v279) z) (j 21 (r v280) (r v282)))))) o) (by decide +kernel)
private theorem v284 : ¬P 268705920 142741764 :=
  win 131072 (j 18 z o) (by decide +kernel)
private theorem v285 : ¬P 401536 12652804 :=
  win 8388608 (j 18 z o) (by decide +kernel)
private theorem v286 : ¬P 277225600 138481924 :=
  win 134217728 (j 28 (j 12 z (j 8 z (j 2 z (j 16 (j 22 (r v281) z) (j 22 z (r v285)))))) o) (by decide +kernel)
private theorem v287 : ¬P 482746496 35721476 :=
  win 35651584 (j 22 (j 8 z (j 12 z (j 2 z (j 16 (j 26 (r v284) z) z)))) (j 26 (j 12 z (j 8 z (j 2 z (j 16 (r v280) (r v286))))) o)) (by decide +kernel)
private theorem v288 : ¬P 519446656 102660 :=
  win 32768 (j 20 (j 12 z (j 8 z (j 2 z (j 16 (r v283) (r v287))))) o) (by decide +kernel)
private theorem v289 : ¬P 478150656 40108032 :=
  win 4456448 (j 27 z (j 23 z o)) (by decide +kernel)
private theorem v290 : ¬P 482476032 35983360 :=
  win 69632 (j 17 (j 18 (j 21 (j 25 (r v247) z) (j 25 z (r v249))) (j 21 (j 25 (r v248) z) (j 25 z (r v289)))) o) (by decide +kernel)
private theorem v291 : ¬P 518127616 1380352 :=
  win 1118208 (j 21 (j 17 (j 25 (j 18 (r v247) (r v248)) z) z) (j 17 (j 25 z (j 18 (r v249) (r v289))) (j 25 (j 18 (r v250) (r v252)) o))) (by decide +kernel)
private theorem v292 : ¬P 518402048 1116544 :=
  win 256 (j 13 (j 16 z (j 7 (j 11 (j 20 (r v290) (r v291)) z) z)) o) (by decide +kernel)
private theorem v293 : ¬P 518402176 1116420 :=
  win 2048 (j 12 z o) (by decide +kernel)
private theorem v294 : ¬P 519176192 364544 :=
  win 69632 (j 21 (j 17 (j 15 (j 18 (r v254) (r v255)) z) z) (j 17 (j 18 (j 15 (r v259) (r v260)) (j 15 (r v261) (r v262))) o)) (by decide +kernel)
private theorem v295 : ¬P 507510784 11665408 :=
  win 10616832 (j 26 z (j 22 z (j 28 z o))) (by decide +kernel)
private theorem v296 : ¬P 519241728 301056 :=
  win 301056 (j 23 (j 17 (j 20 (j 16 (r v243) z) (j 16 (r v244) (r v245))) z) (j 20 (j 16 (j 17 (r v249) (r v251)) z) (j 17 (j 16 (r v259) (r v266)) (j 16 (r v295) o)))) (by decide +kernel)
private theorem v297 : ¬P 519516160 35200 :=
  win 256 (j 13 (j 7 (j 15 (j 11 (r v291) z) (j 11 (r v294) (r v296))) z) o) (by decide +kernel)
private theorem v298 : P 519516288 35076 :=
  lose (j 8 (j 11 z (j 2 (j 15 (r v242) (r v273)) z)) (j 11 (j 2 z (j 15 (r v278) (r v288))) (j 15 (j 2 (r v292) (r v293)) (j 2 (r v297) o)))) (by decide +kernel)
private theorem v299 : ¬P 444604416 72618240 :=
  win 4194304 (j 23 z (j 27 z o)) (by decide +kernel)
private theorem v300 : ¬P 478158848 40112384 :=
  win 4194304 (j 27 z (j 23 z o)) (by decide +kernel)
private theorem v301 : ¬P 511713280 7606528 :=
  win 2097152 (j 26 z o) (by decide +kernel)
private theorem v302 : ¬P 444866560 72487168 :=
  win 4352 (j 13 (j 22 z (j 26 z (j 20 z (j 17 (r v255) z)))) o) (by decide +kernel)
private theorem v303 : ¬P 518397952 1118464 :=
  win 65536 (j 17 (j 8 z (j 12 z (j 21 (j 20 z (r v299)) (j 20 (r v300) (r v301))))) (j 21 (j 20 z (j 8 (j 12 (r v264) z) (j 12 z (r v302)))) o)) (by decide +kernel)
private theorem v304 : ¬P 482607104 35790848 :=
  win 8192 (j 18 (j 21 (j 17 (j 25 (r v247) z) z) (j 17 (j 25 z (r v249)) (j 25 (r v250) (r v251)))) o) (by decide +kernel)
private theorem v305 : ¬P 482738176 35729408 :=
  win 69632 (j 17 (j 13 (j 21 (j 25 (r v248) z) (j 25 z (r v289))) z) o) (by decide +kernel)
private theorem v306 : ¬P 276824064 138674176 :=
  win 134217728 (j 28 z o) (by decide +kernel)
private theorem v307 : ¬P 281018368 136708096 :=
  win 262144 (j 23 z o) (by decide +kernel)
private theorem v308 : ¬P 277086208 138551296 :=
  win 4194304 (j 23 z o) (by decide +kernel)
private theorem v309 : ¬P 281280512 136454144 :=
  win 136454144 (j 18 z (j 22 z (j 28 z o))) (by decide +kernel)
private theorem v310 : ¬P 482615296 35787008 :=
  win 33558784 (j 13 (j 17 (j 21 (j 26 (r v306) (r v248)) z) (j 21 z (j 26 (r v307) (r v252)))) (j 26 (j 17 z (j 21 (r v308) (r v309))) o)) (by decide +kernel)
private theorem v311 : ¬P 482746368 35721472 :=
  win 33624320 (j 17 (j 13 (j 21 (j 26 (r v306) (r v248)) z) z) (j 13 (j 21 z (j 26 (r v307) (r v252))) (j 26 (j 21 (r v308) (r v309)) o))) (by decide +kernel)
private theorem v312 : ¬P 519446528 102656 :=
  win 32768 (j 20 (j 12 (j 8 (j 16 (r v304) z) z) (j 8 (j 16 z (r v305)) (j 16 (r v310) (r v311)))) o) (by decide +kernel)
private theorem v313 : ¬P 519512064 39168 :=
  win 256 (j 13 (j 15 (j 11 (j 12 (r v246) (r v291)) z) (j 12 (j 11 (r v256) (r v263)) (j 11 (r v294) (r v296)))) o) (by decide +kernel)
private theorem v314 : ¬P 516161536 3284992 :=
  win 1056768 (j 18 (j 21 (j 17 (j 25 (r v247) z) z) (j 17 (j 25 z (r v249)) (j 25 (r v250) (r v251)))) (j 25 (j 17 (j 21 (r v248) z) (j 21 z (r v252))) o)) (by decide +kernel)
private theorem v315 : ¬P 513802240 5570560 :=
  win 5570560 (j 27 z (j 23 z (j 21 z (j 25 z o)))) (by decide +kernel)
private theorem v316 : ¬P 518389760 1126400 :=
  win 4096 (j 17 (j 13 (j 20 (j 16 (r v289) z) (j 16 (r v261) (r v315))) z) o) (by decide +kernel)
private theorem v317 : ¬P 518398208 1118344 :=
  win 136 (j 8 (j 16 (j 12 (j 20 (r v304) (r v314)) z) (j 20 (j 12 z (r v305)) (j 12 (r v253) (r v316)))) o) (by decide +kernel)
private theorem v318 : ¬P 519446784 102536 :=
  win 32904 (j 20 (j 12 (j 8 (j 16 (r v304) z) z) (j 8 (j 16 z (r v305)) (j 16 (r v310) (r v311)))) (j 8 (j 16 (j 12 (r v314) z) (j 12 (r v253) (r v316))) o)) (by decide +kernel)
private theorem v319 : ¬P 518402304 1116296 :=
  win 2184 (j 12 (j 8 (j 20 (j 16 (r v304) z) (j 16 (r v314) (r v253))) z) (j 8 (j 16 z (j 20 (r v305) (r v316))) o)) (by decide +kernel)
private theorem v320 : P 519516416 34952 :=
  lose (j 7 (j 3 (j 15 (j 11 (r v303) z) (j 11 (r v312) (r v313))) z) (j 11 (j 3 z (j 15 (r v317) (r v318))) (j 15 (j 3 (r v292) (r v319)) (j 3 (r v297) o)))) (by decide +kernel)
private theorem v321 : ¬P 518398216 1118336 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v322 : ¬P 519446792 102528 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v323 : ¬P 444596488 72622208 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v324 : ¬P 478150920 40116352 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v325 : ¬P 511705352 7610496 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v326 : ¬P 444604680 72618112 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v327 : ¬P 478159112 40112256 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v328 : ¬P 511713544 7606400 :=
  win 2097152 (j 26 z o) (by decide +kernel)
private theorem v329 : ¬P 444604808 72618048 :=
  win 4194304 (j 23 z (j 27 z o)) (by decide +kernel)
private theorem v330 : ¬P 478159240 40112192 :=
  win 4194304 (j 27 z (j 23 z o)) (by decide +kernel)
private theorem v331 : ¬P 511713672 7606336 :=
  win 2097152 (j 26 z o) (by decide +kernel)
private theorem v332 : ¬P 444858632 72491136 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v333 : ¬P 444866824 72487040 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v334 : ¬P 444866952 72486976 :=
  win 4194304 (j 23 z (j 27 z o)) (by decide +kernel)
private theorem v335 : ¬P 518398344 1118272 :=
  win 65536 (j 17 (j 12 (j 6 (j 21 (j 20 z (r v323)) (j 20 (r v324) (r v325))) z) (j 6 (j 21 (j 20 z (r v326)) (j 20 (r v327) (r v328))) (j 21 (j 20 z (r v329)) (j 20 (r v330) (r v331))))) (j 21 (j 20 z (j 12 (j 6 (r v332) z) (j 6 (r v333) (r v334)))) o)) (by decide +kernel)
private theorem v336 : ¬P 482607368 35790976 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v337 : ¬P 482615560 35786880 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v338 : ¬P 482746632 35721344 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v339 : ¬P 276824328 138682496 :=
  win 4456448 (j 23 z o) (by decide +kernel)
private theorem v340 : ¬P 277086472 138551424 :=
  win 134357120 (j 8 z (j 18 z (j 28 z o))) (by decide +kernel)
private theorem v341 : ¬P 281280776 136454272 :=
  win 136454272 (j 8 z (j 18 z (j 22 z (j 28 z o)))) (by decide +kernel)
private theorem v342 : ¬P 276832520 138678400 :=
  win 134217728 (j 28 z o) (by decide +kernel)
private theorem v343 : ¬P 276832648 138678336 :=
  win 134217728 (j 28 z o) (by decide +kernel)
private theorem v344 : ¬P 277094664 138547328 :=
  win 4194304 (j 23 z o) (by decide +kernel)
private theorem v345 : ¬P 281288968 136450176 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v346 : ¬P 277094792 138547264 :=
  win 4194304 (j 23 z o) (by decide +kernel)
private theorem v347 : ¬P 281289096 136450112 :=
  win 136445952 (j 18 z (j 22 z (j 28 z o))) (by decide +kernel)
private theorem v348 : ¬P 482615688 35786816 :=
  win 33554432 (j 26 (j 12 (j 6 (j 17 (j 21 (r v339) z) (j 21 (r v340) (r v341))) z) (j 17 (j 21 (j 6 (r v342) (r v343)) z) (j 6 (j 21 (r v344) (r v345)) (j 21 (r v346) (r v347))))) o) (by decide +kernel)
private theorem v349 : ¬P 411042056 71573632 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v350 : ¬P 411050248 71569536 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v351 : ¬P 411050376 71569472 :=
  win 71303168 (j 23 z (j 27 z o)) (by decide +kernel)
private theorem v352 : ¬P 482746760 35721280 :=
  win 65536 (j 17 (j 12 (j 6 (j 21 (j 25 (r v349) z) (j 25 z (r v324))) z) (j 6 (j 21 (j 25 (r v350) z) (j 25 z (r v327))) (j 21 (j 25 (r v351) z) (j 25 z (r v330))))) o) (by decide +kernel)
private theorem v353 : ¬P 519446920 102464 :=
  win 32768 (j 20 (j 12 (j 6 (j 16 (r v336) z) z) (j 6 (j 16 (r v337) (r v338)) (j 16 (r v348) (r v352)))) o) (by decide +kernel)
private theorem v354 : ¬P 402653192 79692032 :=
  win 71303168 (j 27 z o) (by decide +kernel)
private theorem v355 : ¬P 469762056 48234752 :=
  win 44040192 (j 28 z (j 26 z o)) (by decide +kernel)
private theorem v356 : ¬P 406847496 77725952 :=
  win 10616832 (j 22 z (j 28 z o)) (by decide +kernel)
private theorem v357 : ¬P 473956360 44171520 :=
  win 44171264 (j 22 z (j 28 z (j 26 z o))) (by decide +kernel)
private theorem v358 : ¬P 482607112 35791104 :=
  win 8192 (j 18 (j 8 z (j 21 (j 17 (j 25 (r v354) z) z) (j 17 (j 25 z (r v355)) (j 25 (r v356) (r v357))))) o) (by decide +kernel)
private theorem v359 : ¬P 411041800 71565568 :=
  win 71565312 (j 23 z (j 27 z o)) (by decide +kernel)
private theorem v360 : ¬P 415236104 69599488 :=
  win 67371008 (j 23 z (j 27 z o)) (by decide +kernel)
private theorem v361 : ¬P 516161544 3285248 :=
  win 1056768 (j 18 (j 8 z (j 21 (j 17 (j 25 (r v354) z) z) (j 17 (j 25 z (r v355)) (j 25 (r v356) (r v357))))) (j 25 (j 8 z (j 17 (j 21 (r v359) z) (j 21 z (r v360)))) o)) (by decide +kernel)
private theorem v362 : ¬P 518258696 1253632 :=
  win 1122304 (j 21 (j 8 z (j 17 (j 25 (j 18 (r v354) (r v359)) z) z)) (j 18 (j 8 z (j 17 (j 25 z (r v355)) (j 25 (r v356) (r v357)))) (j 25 (j 8 z (j 17 z (r v360))) o))) (by decide +kernel)
private theorem v363 : ¬P 518402312 1116288 :=
  win 2176 (j 8 z (j 12 (j 20 (j 16 (r v358) z) (j 16 (r v361) (r v362))) o)) (by decide +kernel)
private theorem v364 : ¬P 516161800 3285120 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v365 : ¬P 518258952 1253504 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v366 : ¬P 518402440 1116224 :=
  win 2048 (j 12 (j 6 (j 20 (j 16 (r v336) z) (j 16 (r v364) (r v365))) z) o) (by decide +kernel)
private theorem v367 : ¬P 444596232 72614144 :=
  win 4456448 (j 23 z (j 27 z o)) (by decide +kernel)
private theorem v368 : ¬P 444858376 72491264 :=
  win 4194304 (j 23 z (j 27 z o)) (by decide +kernel)
private theorem v369 : ¬P 519307272 237824 :=
  win 65536 (j 21 (j 8 z (j 15 (j 13 (j 17 (r v367) z) (j 17 z (r v368))) z)) o) (by decide +kernel)
private theorem v370 : ¬P 369098760 145752320 :=
  win 1048576 (j 25 z o) (by decide +kernel)
private theorem v371 : ¬P 370147336 144736512 :=
  win 2129920 (j 20 z (j 26 z o)) (by decide +kernel)
private theorem v372 : ¬P 503316488 15728896 :=
  win 2097152 (j 26 z o) (by decide +kernel)
private theorem v373 : ¬P 504365064 14713088 :=
  win 4194304 (j 27 z o) (by decide +kernel)
private theorem v374 : ¬P 505413640 13697280 :=
  win 5308416 (j 27 z (j 21 z (j 25 z o))) (by decide +kernel)
private theorem v375 : ¬P 100663304 137363712 :=
  win 136314880 (j 26 z o) (by decide +kernel)
private theorem v376 : ¬P 101711880 136347904 :=
  win 136347648 (j 20 z (j 26 z o)) (by decide +kernel)
private theorem v377 : ¬P 102760456 139526400 :=
  win 5308416 (j 21 z (j 25 z o)) (by decide +kernel)
private theorem v378 : ¬P 103809032 138510592 :=
  win 134250496 (j 20 z (j 26 z o)) (by decide +kernel)
private theorem v379 : ¬P 506462216 12681472 :=
  win 8388608 (j 28 (j 8 z (j 16 (j 22 (j 15 (r v375) (r v376)) z) (j 22 z (j 15 (r v377) (r v378))))) o) (by decide +kernel)
private theorem v380 : ¬P 511705096 7602432 :=
  win 2097152 (j 26 z o) (by decide +kernel)
private theorem v381 : ¬P 512753672 6586624 :=
  win 2129920 (j 26 z (j 20 z o)) (by decide +kernel)
private theorem v382 : ¬P 519372808 174336 :=
  win 141312 (j 22 (j 8 z (j 18 (j 16 (j 15 (r v370) (r v371)) z) z)) (j 18 (j 8 z (j 16 (j 15 (r v372) (r v373)) (j 15 (r v374) (r v379)))) (j 16 (j 8 z (j 15 (r v380) (r v381))) o))) (by decide +kernel)
private theorem v383 : ¬P 519516424 34944 :=
  win 128 (j 8 z (j 12 (j 15 (j 11 (r v362) z) (j 11 (r v369) (r v382))) o)) (by decide +kernel)
private theorem v384 : P 519516552 34880 :=
  lose (j 11 (j 6 (j 15 (r v321) (r v322)) (j 15 (r v335) (r v353))) (j 15 (j 6 (r v363) (r v366)) (j 6 (r v383) o))) (by decide +kernel)
private theorem v385 : ¬P 15081736 1118340 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v386 : ¬P 16130312 102532 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v387 : ¬P 8651008 4333704 :=
  win 4194304 (j 23 z o) (by decide +kernel)
private theorem v388 : ¬P 8651016 4333700 :=
  win 139392 (j 8 z (j 18 z o)) (by decide +kernel)
private theorem v389 : ¬P 8659200 4329608 :=
  win 131208 (j 18 z (j 8 z o)) (by decide +kernel)
private theorem v390 : ¬P 8790272 4264072 :=
  win 4263936 (j 13 z (j 17 z (j 23 z o))) (by decide +kernel)
private theorem v391 : ¬P 8659208 4329604 :=
  win 131072 (j 18 z o) (by decide +kernel)
private theorem v392 : ¬P 8790280 4264068 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v393 : ¬P 8659336 4329540 :=
  win 131072 (j 18 z o) (by decide +kernel)
private theorem v394 : ¬P 8790408 4264004 :=
  win 4264004 (j 13 z (j 3 z (j 7 z (j 17 z (j 23 z o))))) (by decide +kernel)
private theorem v395 : ¬P 15081864 1118276 :=
  win 1048576 (j 21 (j 12 (j 6 (j 16 (j 2 (r v387) (r v388)) z) z) (j 2 (j 6 (j 16 (r v389) (r v390)) z) (j 6 (j 16 (r v391) (r v392)) (j 16 (r v393) (r v394))))) o) (by decide +kernel)
private theorem v396 : ¬P 16130440 102468 :=
  win 68 (j 3 (j 12 z (j 7 (j 16 (j 15 z (r v114)) (j 15 (r v104) (r v194))) z)) (j 7 z o)) (by decide +kernel)
private theorem v397 : ¬P 15081740 1118338 :=
  win 130 (j 8 z (j 2 z o)) (by decide +kernel)
private theorem v398 : ¬P 16130316 102530 :=
  win 130 (j 8 z (j 2 z o)) (by decide +kernel)
private theorem v399 : ¬P 12845312 2236552 :=
  win 2228224 (j 18 z (j 22 z o)) (by decide +kernel)
private theorem v400 : ¬P 12853504 2232456 :=
  win 2228360 (j 18 z (j 8 z (j 22 z o))) (by decide +kernel)
private theorem v401 : ¬P 12984576 2166920 :=
  win 136 (j 8 (j 12 (j 16 (j 21 (r v105) (r v106)) z) (j 16 z (j 21 (r v107) (r v108)))) o) (by decide +kernel)
private theorem v402 : ¬P 15081868 1118274 :=
  win 2 (j 2 (j 6 (j 12 (j 16 (j 20 (r v399) z) (j 20 z (r v99))) (j 16 (j 20 (r v400) z) (j 20 (r v401) (r v111)))) z) o) (by decide +kernel)
private theorem v403 : P 16130444 102466 :=
  lose (j 12 (j 6 (j 1 (j 16 (j 15 z (r v202)) (j 15 (r v203) (r v204))) (j 16 (j 15 z (r v205)) (j 15 (r v206) (r v207)))) z) (j 16 (j 15 z (j 1 (j 6 (r v208) (r v209)) (j 6 (r v210) (r v211)))) (j 1 (j 6 (j 15 (r v385) (r v386)) (j 15 (r v395) (r v396))) (j 6 (j 15 (r v397) (r v398)) (j 15 (r v402) o))))) (by decide +kernel)
private theorem v404 : ¬P 518398216 1118340 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v405 : ¬P 519446792 102532 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v406 : ¬P 478150912 40116360 :=
  win 4456448 (j 27 z (j 23 z o)) (by decide +kernel)
private theorem v407 : ¬P 511705344 7610504 :=
  win 2097152 (j 26 z o) (by decide +kernel)
private theorem v408 : ¬P 513802496 5578888 :=
  win 5570560 (j 27 z (j 23 z (j 21 z (j 25 z o)))) (by decide +kernel)
private theorem v409 : ¬P 518398344 1118276 :=
  win 4164 (j 13 z (j 3 z (j 7 z (j 17 (j 20 (j 16 (r v406) z) (j 16 (r v407) (r v408))) o)))) (by decide +kernel)
private theorem v410 : ¬P 276824320 138682504 :=
  win 4456448 (j 23 z o) (by decide +kernel)
private theorem v411 : ¬P 277086464 138551432 :=
  win 4194304 (j 23 z o) (by decide +kernel)
private theorem v412 : ¬P 281280768 136454280 :=
  win 136445952 (j 18 z (j 22 z (j 28 z o))) (by decide +kernel)
private theorem v413 : ¬P 482607360 35790984 :=
  win 33554432 (j 26 (j 13 z (j 3 z (j 7 z (j 17 (j 21 (r v410) z) (j 21 (r v411) (r v412)))))) o) (by decide +kernel)
private theorem v414 : ¬P 519446920 102468 :=
  win 36932 (j 13 z (j 3 z (j 7 z (j 17 (j 20 (j 16 (r v406) z) (j 16 (r v407) (r v408))) (j 20 (j 16 (r v413) z) o))))) (by decide +kernel)
private theorem v415 : ¬P 518398220 1118338 :=
  win 130 (j 8 z (j 2 z o)) (by decide +kernel)
private theorem v416 : ¬P 519446796 102530 :=
  win 130 (j 8 z (j 2 z o)) (by decide +kernel)
private theorem v417 : ¬P 444596488 72622212 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v418 : ¬P 478150920 40116356 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v419 : ¬P 511705352 7610500 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v420 : ¬P 444596492 72622210 :=
  win 8322 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v421 : ¬P 478150924 40116354 :=
  win 8322 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v422 : ¬P 511705356 7610498 :=
  win 8322 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v423 : ¬P 444604680 72618116 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v424 : ¬P 478159112 40112260 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v425 : ¬P 511713544 7606404 :=
  win 2097152 (j 26 z o) (by decide +kernel)
private theorem v426 : ¬P 444604808 72618052 :=
  win 4164 (j 3 z (j 7 z (j 13 z o))) (by decide +kernel)
private theorem v427 : ¬P 478159240 40112196 :=
  win 4164 (j 3 z (j 7 z (j 13 z o))) (by decide +kernel)
private theorem v428 : ¬P 511713672 7606340 :=
  win 2097152 (j 26 z o) (by decide +kernel)
private theorem v429 : ¬P 444604684 72618114 :=
  win 130 (j 8 z (j 2 z o)) (by decide +kernel)
private theorem v430 : ¬P 478159116 40112258 :=
  win 130 (j 8 z (j 2 z o)) (by decide +kernel)
private theorem v431 : ¬P 511713548 7606402 :=
  win 2097152 (j 26 z o) (by decide +kernel)
private theorem v432 : ¬P 444604812 72618050 :=
  win 4194304 (j 23 z (j 27 z o)) (by decide +kernel)
private theorem v433 : ¬P 478159244 40112194 :=
  win 4194304 (j 27 z (j 23 z o)) (by decide +kernel)
private theorem v434 : ¬P 511713676 7606338 :=
  win 2097152 (j 26 z o) (by decide +kernel)
private theorem v435 : ¬P 444858632 72491140 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v436 : ¬P 444858636 72491138 :=
  win 130 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v437 : ¬P 444866824 72487044 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v438 : ¬P 444866952 72486980 :=
  win 4164 (j 13 z (j 3 z (j 7 z o))) (by decide +kernel)
private theorem v439 : ¬P 444866828 72487042 :=
  win 130 (j 8 z (j 2 z o)) (by decide +kernel)
private theorem v440 : ¬P 444866956 72486978 :=
  win 4194304 (j 23 z (j 27 z o)) (by decide +kernel)
private theorem v441 : ¬P 518398348 1118274 :=
  win 65536 (j 17 (j 12 (j 6 (j 1 (j 21 (j 20 z (r v417)) (j 20 (r v418) (r v419))) (j 21 (j 20 z (r v420)) (j 20 (r v421) (r v422)))) z) (j 1 (j 6 (j 21 (j 20 z (r v423)) (j 20 (r v424) (r v425))) (j 21 (j 20 z (r v426)) (j 20 (r v427) (r v428)))) (j 6 (j 21 (j 20 z (r v429)) (j 20 (r v430) (r v431))) (j 21 (j 20 z (r v432)) (j 20 (r v433) (r v434)))))) (j 21 (j 20 z (j 12 (j 6 (j 1 (r v435) (r v436)) z) (j 1 (j 6 (r v437) (r v438)) (j 6 (r v439) (r v440))))) o)) (by decide +kernel)
private theorem v442 : ¬P 482607368 35790980 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v443 : ¬P 482607372 35790978 :=
  win 130 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v444 : ¬P 482615560 35786884 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v445 : ¬P 482746632 35721348 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v446 : ¬P 482615688 35786820 :=
  win 4164 (j 13 z (j 3 z (j 7 z o))) (by decide +kernel)
private theorem v447 : ¬P 411042048 71573640 :=
  win 71565312 (j 23 z (j 27 z o)) (by decide +kernel)
private theorem v448 : ¬P 482746760 35721284 :=
  win 69700 (j 13 z (j 3 z (j 7 z (j 17 (j 21 (j 25 (r v447) z) (j 25 z (r v406))) o)))) (by decide +kernel)
private theorem v449 : ¬P 482615564 35786882 :=
  win 130 (j 8 z (j 2 z o)) (by decide +kernel)
private theorem v450 : ¬P 482746636 35721346 :=
  win 130 (j 8 z (j 2 z o)) (by decide +kernel)
private theorem v451 : ¬P 276824328 138682500 :=
  win 4464768 (j 8 z (j 23 z o)) (by decide +kernel)
private theorem v452 : ¬P 276824332 138682498 :=
  win 4464770 (j 2 z (j 8 z (j 23 z o))) (by decide +kernel)
private theorem v453 : ¬P 277086472 138551428 :=
  win 134357120 (j 8 z (j 18 z (j 28 z o))) (by decide +kernel)
private theorem v454 : ¬P 281280776 136454276 :=
  win 136454272 (j 8 z (j 18 z (j 22 z (j 28 z o)))) (by decide +kernel)
private theorem v455 : ¬P 277086476 138551426 :=
  win 134357122 (j 2 z (j 8 z (j 18 z (j 28 z o)))) (by decide +kernel)
private theorem v456 : ¬P 281280780 136454274 :=
  win 136454274 (j 2 z (j 8 z (j 18 z (j 22 z (j 28 z o))))) (by decide +kernel)
private theorem v457 : ¬P 276832520 138678404 :=
  win 4460548 (j 3 z (j 13 z (j 23 z o))) (by decide +kernel)
private theorem v458 : ¬P 276832648 138678340 :=
  win 4460612 (j 3 z (j 7 z (j 13 z (j 23 z o)))) (by decide +kernel)
private theorem v459 : ¬P 276832524 138678402 :=
  win 134217728 (j 28 z o) (by decide +kernel)
private theorem v460 : ¬P 276832652 138678338 :=
  win 134217728 (j 28 z o) (by decide +kernel)
private theorem v461 : ¬P 277094664 138547332 :=
  win 4194304 (j 23 z o) (by decide +kernel)
private theorem v462 : ¬P 281288968 136450180 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v463 : ¬P 277094792 138547268 :=
  win 4194304 (j 23 z o) (by decide +kernel)
private theorem v464 : ¬P 281289096 136450116 :=
  win 136445952 (j 18 z (j 22 z (j 28 z o))) (by decide +kernel)
private theorem v465 : ¬P 277094668 138547330 :=
  win 4194304 (j 23 z o) (by decide +kernel)
private theorem v466 : ¬P 281288972 136450178 :=
  win 130 (j 8 z (j 2 z o)) (by decide +kernel)
private theorem v467 : ¬P 277094796 138547266 :=
  win 4194304 (j 23 z o) (by decide +kernel)
private theorem v468 : ¬P 281289100 136450114 :=
  win 136445952 (j 18 z (j 22 z (j 28 z o))) (by decide +kernel)
private theorem v469 : ¬P 482615692 35786818 :=
  win 33554432 (j 26 (j 12 (j 6 (j 17 (j 21 (j 1 (r v451) (r v452)) z) (j 1 (j 21 (r v453) (r v454)) (j 21 (r v455) (r v456)))) z) (j 17 (j 21 (j 1 (j 6 (r v457) (r v458)) (j 6 (r v459) (r v460))) z) (j 1 (j 6 (j 21 (r v461) (r v462)) (j 21 (r v463) (r v464))) (j 6 (j 21 (r v465) (r v466)) (j 21 (r v467) (r v468)))))) o) (by decide +kernel)
private theorem v470 : ¬P 411042056 71573636 :=
  win 71573632 (j 8 z (j 23 z (j 27 z o))) (by decide +kernel)
private theorem v471 : ¬P 411042060 71573634 :=
  win 71573634 (j 2 z (j 8 z (j 23 z (j 27 z o)))) (by decide +kernel)
private theorem v472 : ¬P 411050248 71569540 :=
  win 71569412 (j 3 z (j 13 z (j 23 z (j 27 z o)))) (by decide +kernel)
private theorem v473 : ¬P 411050376 71569476 :=
  win 71569476 (j 3 z (j 7 z (j 13 z (j 23 z (j 27 z o))))) (by decide +kernel)
private theorem v474 : ¬P 411050252 71569538 :=
  win 71303168 (j 23 z (j 27 z o)) (by decide +kernel)
private theorem v475 : ¬P 411050380 71569474 :=
  win 71303168 (j 23 z (j 27 z o)) (by decide +kernel)
private theorem v476 : ¬P 482746764 35721282 :=
  win 65536 (j 17 (j 12 (j 6 (j 1 (j 21 (j 25 (r v470) z) (j 25 z (r v418))) (j 21 (j 25 (r v471) z) (j 25 z (r v421)))) z) (j 1 (j 6 (j 21 (j 25 (r v472) z) (j 25 z (r v424))) (j 21 (j 25 (r v473) z) (j 25 z (r v427)))) (j 6 (j 21 (j 25 (r v474) z) (j 25 z (r v430))) (j 21 (j 25 (r v475) z) (j 25 z (r v433)))))) o) (by decide +kernel)
private theorem v477 : ¬P 519446924 102466 :=
  win 32768 (j 20 (j 12 (j 6 (j 16 (j 1 (r v442) (r v443)) z) z) (j 1 (j 6 (j 16 (r v444) (r v445)) (j 16 (r v446) (r v448))) (j 6 (j 16 (r v449) (r v450)) (j 16 (r v469) (r v476))))) o) (by decide +kernel)
private theorem v478 : ¬P 276824072 138674436 :=
  win 4456448 (j 23 z o) (by decide +kernel)
private theorem v479 : ¬P 281018376 136708356 :=
  win 136445952 (j 22 z (j 28 z o)) (by decide +kernel)
private theorem v480 : ¬P 277086216 138551556 :=
  win 134356992 (j 18 z (j 28 z o)) (by decide +kernel)
private theorem v481 : ¬P 281280520 136454404 :=
  win 136454144 (j 18 z (j 22 z (j 28 z o))) (by decide +kernel)
private theorem v482 : ¬P 482607112 35791108 :=
  win 33554432 (j 26 (j 2 z (j 8 z (j 17 (j 13 (j 21 (r v478) z) z) (j 13 (j 21 z (r v479)) (j 21 (r v480) (r v481)))))) o) (by decide +kernel)
private theorem v483 : ¬P 402653192 79692036 :=
  win 71303168 (j 27 z o) (by decide +kernel)
private theorem v484 : ¬P 469762056 48234756 :=
  win 44040192 (j 28 z (j 26 z o)) (by decide +kernel)
private theorem v485 : ¬P 406847496 77725956 :=
  win 10616832 (j 22 z (j 28 z o)) (by decide +kernel)
private theorem v486 : ¬P 473956360 44171524 :=
  win 44171264 (j 22 z (j 28 z (j 26 z o))) (by decide +kernel)
private theorem v487 : ¬P 411041800 71565572 :=
  win 71565312 (j 23 z (j 27 z o)) (by decide +kernel)
private theorem v488 : ¬P 415236104 69599492 :=
  win 67371008 (j 23 z (j 27 z o)) (by decide +kernel)
private theorem v489 : ¬P 516161544 3285252 :=
  win 1056768 (j 18 (j 2 z (j 8 z (j 21 (j 17 (j 25 (r v483) z) z) (j 17 (j 25 z (r v484)) (j 25 (r v485) (r v486)))))) (j 25 (j 2 z (j 8 z (j 17 (j 21 (r v487) z) (j 21 z (r v488))))) o)) (by decide +kernel)
private theorem v490 : ¬P 518258696 1253636 :=
  win 1122304 (j 21 (j 2 z (j 8 z (j 17 (j 25 (j 18 (r v483) (r v487)) z) z))) (j 18 (j 2 z (j 8 z (j 17 (j 25 z (r v484)) (j 25 (r v485) (r v486))))) (j 25 (j 2 z (j 8 z (j 17 z (r v488)))) o))) (by decide +kernel)
private theorem v491 : ¬P 518402312 1116292 :=
  win 2176 (j 8 z (j 12 (j 2 z (j 20 (j 16 (r v482) z) (j 16 (r v489) (r v490)))) o)) (by decide +kernel)
private theorem v492 : ¬P 444604672 72618120 :=
  win 136 (j 8 z o) (by decide +kernel)
private theorem v493 : ¬P 478159104 40112264 :=
  win 136 (j 8 z o) (by decide +kernel)
private theorem v494 : ¬P 511713536 7606408 :=
  win 136 (j 8 z o) (by decide +kernel)
private theorem v495 : ¬P 444866816 72487048 :=
  win 131208 (j 18 z (j 8 z o)) (by decide +kernel)
private theorem v496 : ¬P 444870912 72485000 :=
  win 133256 (j 18 z (j 8 z (j 12 z o))) (by decide +kernel)
private theorem v497 : ¬P 444870920 72484996 :=
  win 133248 (j 8 z (j 18 z (j 12 z o))) (by decide +kernel)
private theorem v498 : ¬P 444871048 72484932 :=
  win 4194304 (j 23 z (j 27 z o)) (by decide +kernel)
private theorem v499 : ¬P 518402440 1116228 :=
  win 65536 (j 17 (j 11 (j 2 (j 6 (j 21 (j 20 z (r v492)) (j 20 (r v493) (r v494))) z) (j 6 (j 21 (j 20 z (r v423)) (j 20 (r v424) (r v425))) (j 21 (j 20 z (r v426)) (j 20 (r v427) (r v428))))) z) (j 21 (j 20 z (j 2 (j 6 (j 11 (r v495) (r v496)) z) (j 6 (j 11 (r v437) (r v497)) (j 11 (r v438) (r v498))))) o)) (by decide +kernel)
private theorem v500 : ¬P 518402316 1116290 :=
  win 2178 (j 8 z (j 2 z (j 12 (j 20 (j 16 (r v482) z) (j 16 (r v489) (r v490))) o))) (by decide +kernel)
private theorem v501 : ¬P 516161800 3285124 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v502 : ¬P 518258952 1253508 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v503 : ¬P 516161804 3285122 :=
  win 130 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v504 : ¬P 518258956 1253506 :=
  win 130 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v505 : ¬P 518402444 1116226 :=
  win 2048 (j 12 (j 6 (j 20 (j 16 (j 1 (r v442) (r v443)) z) (j 1 (j 16 (r v501) (r v502)) (j 16 (r v503) (r v504)))) z) o) (by decide +kernel)
private theorem v506 : ¬P 444596232 72614148 :=
  win 4456448 (j 23 z (j 27 z o)) (by decide +kernel)
private theorem v507 : ¬P 444858376 72491268 :=
  win 4194304 (j 23 z (j 27 z o)) (by decide +kernel)
private theorem v508 : ¬P 519307272 237828 :=
  win 65536 (j 21 (j 2 z (j 8 z (j 15 (j 13 (j 17 (r v506) z) (j 17 z (r v507))) z))) o) (by decide +kernel)
private theorem v509 : ¬P 369098760 145752324 :=
  win 1048576 (j 25 z o) (by decide +kernel)
private theorem v510 : ¬P 370147336 144736516 :=
  win 2129920 (j 20 z (j 26 z o)) (by decide +kernel)
private theorem v511 : ¬P 503316488 15728900 :=
  win 2097152 (j 26 z o) (by decide +kernel)
private theorem v512 : ¬P 504365064 14713092 :=
  win 4194304 (j 27 z o) (by decide +kernel)
private theorem v513 : ¬P 505413640 13697284 :=
  win 5308416 (j 27 z (j 21 z (j 25 z o))) (by decide +kernel)
private theorem v514 : ¬P 100663304 137363716 :=
  win 136314880 (j 26 z o) (by decide +kernel)
private theorem v515 : ¬P 101711880 136347908 :=
  win 136347648 (j 20 z (j 26 z o)) (by decide +kernel)
private theorem v516 : ¬P 102760456 139526404 :=
  win 5308416 (j 21 z (j 25 z o)) (by decide +kernel)
private theorem v517 : ¬P 103809032 138510596 :=
  win 134250496 (j 20 z (j 26 z o)) (by decide +kernel)
private theorem v518 : ¬P 506462216 12681476 :=
  win 8388608 (j 28 (j 2 z (j 8 z (j 16 (j 22 (j 15 (r v514) (r v515)) z) (j 22 z (j 15 (r v516) (r v517)))))) o) (by decide +kernel)
private theorem v519 : ¬P 511705096 7602436 :=
  win 2097152 (j 26 z o) (by decide +kernel)
private theorem v520 : ¬P 512753672 6586628 :=
  win 2129920 (j 26 z (j 20 z o)) (by decide +kernel)
private theorem v521 : ¬P 519372808 174340 :=
  win 141312 (j 22 (j 2 z (j 8 z (j 18 (j 16 (j 15 (r v509) (r v510)) z) z))) (j 18 (j 2 z (j 8 z (j 16 (j 15 (r v511) (r v512)) (j 15 (r v513) (r v518))))) (j 16 (j 2 z (j 8 z (j 15 (r v519) (r v520)))) o))) (by decide +kernel)
private theorem v522 : ¬P 519516424 34948 :=
  win 128 (j 8 z (j 12 (j 2 z (j 15 (j 11 (r v490) z) (j 11 (r v508) (r v521)))) o)) (by decide +kernel)
private theorem v523 : ¬P 519516552 34884 :=
  win 68 (j 7 (j 3 (j 15 (j 11 (r v303) z) (j 11 (r v312) (r v313))) z) (j 3 (j 11 z (j 15 (r v292) (r v297))) o)) (by decide +kernel)
private theorem v524 : ¬P 519516428 34946 :=
  win 130 (j 8 z (j 2 z (j 12 (j 15 (j 11 (r v490) z) (j 11 (r v508) (r v521))) o))) (by decide +kernel)
private theorem v525 : P 519516556 34882 :=
  lose (j 11 (j 1 (j 6 (j 15 (r v404) (r v405)) (j 15 (r v409) (r v414))) (j 6 (j 15 (r v415) (r v416)) (j 15 (r v441) (r v477)))) (j 15 (j 1 (j 6 (r v491) (r v499)) (j 6 (r v500) (r v505))) (j 1 (j 6 (r v522) (r v523)) (j 6 (r v524) o)))) (by decide +kernel)
private theorem v526 : ¬P 516169992 3281028 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v527 : ¬P 516170120 3280964 :=
  win 4164 (j 13 z (j 3 z (j 7 z o))) (by decide +kernel)
private theorem v528 : ¬P 518398350 1118273 :=
  win 1 (j 1 (j 12 (j 6 (j 20 (j 16 (r v442) z) (j 16 (r v501) (r v502))) z) (j 16 (j 6 (j 20 (r v444) (r v526)) (j 20 (r v446) (r v527))) (j 20 (j 6 (r v445) (r v448)) (j 6 (r v404) (r v409))))) o) (by decide +kernel)
private theorem v529 : ¬P 517210376 2269316 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v530 : ¬P 519307528 237700 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v531 : ¬P 517218568 2265220 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v532 : ¬P 517218696 2265156 :=
  win 4164 (j 13 z (j 3 z (j 7 z o))) (by decide +kernel)
private theorem v533 : ¬P 519446926 102465 :=
  win 1 (j 1 (j 12 (j 6 (j 16 (j 15 (r v501) (r v529)) (j 15 (r v502) (r v530))) z) (j 16 (j 6 (j 15 (r v526) (r v531)) (j 15 (r v527) (r v532))) (j 6 (j 15 (r v404) (r v405)) (j 15 (r v409) (r v414))))) o) (by decide +kernel)
private theorem v534 : ¬P 444596493 72622242 :=
  win 4456448 (j 23 z (j 27 z o)) (by decide +kernel)
private theorem v535 : ¬P 478150925 40116386 :=
  win 4456448 (j 27 z (j 23 z o)) (by decide +kernel)
private theorem v536 : ¬P 511705357 7610530 :=
  win 2097152 (j 26 z o) (by decide +kernel)
private theorem v537 : ¬P 444604685 72618146 :=
  win 4194304 (j 23 z (j 27 z o)) (by decide +kernel)
private theorem v538 : ¬P 478159117 40112290 :=
  win 4194304 (j 27 z (j 23 z o)) (by decide +kernel)
private theorem v539 : ¬P 511713549 7606434 :=
  win 2097152 (j 26 z o) (by decide +kernel)
private theorem v540 : ¬P 444596494 72622273 :=
  win 4456448 (j 23 z (j 27 z o)) (by decide +kernel)
private theorem v541 : ¬P 478150926 40116417 :=
  win 4456448 (j 27 z (j 23 z o)) (by decide +kernel)
private theorem v542 : ¬P 511705358 7610561 :=
  win 2097152 (j 26 z o) (by decide +kernel)
private theorem v543 : ¬P 444596495 72622304 :=
  win 64 (j 1 z o) (by decide +kernel)
private theorem v544 : ¬P 478150927 40116448 :=
  win 64 (j 1 z o) (by decide +kernel)
private theorem v545 : ¬P 511705359 7610592 :=
  win 2097152 (j 26 z o) (by decide +kernel)
private theorem v546 : ¬P 444604814 72618049 :=
  win 4194304 (j 23 z (j 27 z o)) (by decide +kernel)
private theorem v547 : ¬P 478159246 40112193 :=
  win 4194304 (j 27 z (j 23 z o)) (by decide +kernel)
private theorem v548 : ¬P 511713678 7606337 :=
  win 2097152 (j 26 z o) (by decide +kernel)
private theorem v549 : ¬P 444604815 72618080 :=
  win 4194304 (j 23 z (j 27 z o)) (by decide +kernel)
private theorem v550 : ¬P 478159247 40112224 :=
  win 4194304 (j 27 z (j 23 z o)) (by decide +kernel)
private theorem v551 : ¬P 511713679 7606368 :=
  win 2097152 (j 26 z o) (by decide +kernel)
private theorem v552 : ¬P 444858637 72491170 :=
  win 4194304 (j 23 z (j 27 z o)) (by decide +kernel)
private theorem v553 : ¬P 444866829 72487074 :=
  win 4194304 (j 23 z (j 27 z o)) (by decide +kernel)
private theorem v554 : ¬P 444858638 72491201 :=
  win 4194304 (j 23 z (j 27 z o)) (by decide +kernel)
private theorem v555 : ¬P 444858639 72491232 :=
  win 64 (j 1 z o) (by decide +kernel)
private theorem v556 : ¬P 444866958 72486977 :=
  win 4194304 (j 23 z (j 27 z o)) (by decide +kernel)
private theorem v557 : ¬P 444866959 72487008 :=
  win 4194304 (j 23 z (j 27 z o)) (by decide +kernel)
private theorem v558 : ¬P 518398351 1118304 :=
  win 65536 (j 17 (j 6 (j 5 z (j 12 (j 21 (j 20 z (r v534)) (j 20 (r v535) (r v536))) (j 21 (j 20 z (r v537)) (j 20 (r v538) (r v539))))) (j 12 (j 5 (j 21 (j 20 z (r v540)) (j 20 (r v541) (r v542))) (j 21 (j 20 z (r v543)) (j 20 (r v544) (r v545)))) (j 5 (j 21 (j 20 z (r v546)) (j 20 (r v547) (r v548))) (j 21 (j 20 z (r v549)) (j 20 (r v550) (r v551)))))) (j 21 (j 20 z (j 6 (j 5 z (j 12 (r v552) (r v553))) (j 12 (j 5 (r v554) (r v555)) (j 5 (r v556) (r v557))))) o)) (by decide +kernel)
private theorem v559 : ¬P 512753933 6594722 :=
  win 2129920 (j 26 z (j 20 z o)) (by decide +kernel)
private theorem v560 : ¬P 512762125 6590626 :=
  win 2129920 (j 26 z (j 20 z o)) (by decide +kernel)
private theorem v561 : ¬P 512753934 6594753 :=
  win 2129920 (j 26 z (j 20 z o)) (by decide +kernel)
private theorem v562 : ¬P 512753935 6594784 :=
  win 64 (j 1 z o) (by decide +kernel)
private theorem v563 : ¬P 512762254 6590529 :=
  win 2129920 (j 26 z (j 20 z o)) (by decide +kernel)
private theorem v564 : ¬P 512762255 6590560 :=
  win 2129920 (j 26 z (j 20 z o)) (by decide +kernel)
private theorem v565 : ¬P 519446927 102496 :=
  win 65536 (j 21 (j 15 (j 6 (j 5 z (j 12 (j 17 (r v534) (r v552)) (j 17 (r v537) (r v553)))) (j 12 (j 5 (j 17 (r v540) (r v554)) (j 17 (r v543) (r v555))) (j 5 (j 17 (r v546) (r v556)) (j 17 (r v549) (r v557))))) z) (j 17 (j 6 (j 5 z (j 12 (j 15 (r v536) (r v559)) (j 15 (r v539) (r v560)))) (j 12 (j 5 (j 15 (r v542) (r v561)) (j 15 (r v545) (r v562))) (j 5 (j 15 (r v548) (r v563)) (j 15 (r v551) (r v564))))) o)) (by decide +kernel)
private theorem v566 : ¬P 482607374 35791041 :=
  win 128 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v567 : ¬P 516161806 3285185 :=
  win 128 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v568 : ¬P 518258958 1253569 :=
  win 128 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v569 : ¬P 518402446 1116225 :=
  win 2048 (j 12 (j 20 (j 16 (j 0 (j 6 (r v443) z) (j 6 z (r v566))) z) (j 0 (j 6 (j 16 (r v503) (r v504)) z) (j 6 z (j 16 (r v567) (r v568))))) o) (by decide +kernel)
private theorem v570 : ¬P 519516558 34881 :=
  win 1 (j 1 (j 11 (j 6 (j 15 (r v404) (r v405)) (j 15 (r v409) (r v414))) (j 15 (j 6 (r v491) (r v499)) (j 6 (r v522) (r v523)))) o) (by decide +kernel)
private theorem v571 : ¬P 444604879 72620064 :=
  win 4194304 (j 23 z (j 27 z o)) (by decide +kernel)
private theorem v572 : ¬P 478159311 40114208 :=
  win 4194304 (j 27 z (j 23 z o)) (by decide +kernel)
private theorem v573 : ¬P 511713743 7608352 :=
  win 2097152 (j 26 z o) (by decide +kernel)
private theorem v574 : ¬P 444871054 72484929 :=
  win 4194304 (j 23 z (j 27 z o)) (by decide +kernel)
private theorem v575 : ¬P 444871119 72484896 :=
  win 4194304 (j 23 z (j 27 z o)) (by decide +kernel)
private theorem v576 : ¬P 518402511 1116192 :=
  win 65536 (j 17 (j 5 (j 11 (j 21 (j 20 z (r v546)) (j 20 (r v547) (r v548))) z) (j 11 (j 21 (j 20 z (r v549)) (j 20 (r v550) (r v551))) (j 21 (j 20 z (r v571)) (j 20 (r v572) (r v573))))) (j 21 (j 20 z (j 5 (j 11 (r v556) (r v574)) (j 11 (r v557) (r v575)))) o)) (by decide +kernel)
private theorem v577 : P 519516623 34848 :=
  lose (j 11 (j 5 (j 15 (r v528) (r v533)) (j 15 (r v558) (r v565))) (j 5 (j 15 (r v569) (r v570)) (j 15 (r v576) o))) (by decide +kernel)
private theorem v578 : ¬P 482615552 35786888 :=
  win 4096 (j 13 z o) (by decide +kernel)
private theorem v579 : ¬P 516169984 3281032 :=
  win 4096 (j 13 z o) (by decide +kernel)
private theorem v580 : ¬P 276832256 138678528 :=
  win 134217728 (j 28 z o) (by decide +kernel)
private theorem v581 : ¬P 276832512 138678408 :=
  win 136 (j 8 z o) (by decide +kernel)
private theorem v582 : ¬P 277094400 138547456 :=
  win 4198656 (j 23 z (j 13 z o)) (by decide +kernel)
private theorem v583 : ¬P 281288704 136450304 :=
  win 136445952 (j 18 z (j 22 z (j 28 z o))) (by decide +kernel)
private theorem v584 : ¬P 277098496 138545536 :=
  win 133248 (j 18 z (j 12 z o)) (by decide +kernel)
private theorem v585 : ¬P 281292800 136448384 :=
  win 136448128 (j 18 z (j 12 z (j 22 z (j 28 z o)))) (by decide +kernel)
private theorem v586 : ¬P 277094656 138547336 :=
  win 131208 (j 18 z (j 8 z o)) (by decide +kernel)
private theorem v587 : ¬P 281288960 136450184 :=
  win 136446088 (j 18 z (j 8 z (j 22 z (j 28 z o)))) (by decide +kernel)
private theorem v588 : ¬P 277098752 138545288 :=
  win 133256 (j 18 z (j 8 z (j 12 z o))) (by decide +kernel)
private theorem v589 : ¬P 281293056 136448136 :=
  win 136448136 (j 18 z (j 8 z (j 12 z (j 22 z (j 28 z o))))) (by decide +kernel)
private theorem v590 : ¬P 482619648 35784840 :=
  win 33554432 (j 26 (j 17 (j 11 (j 21 (j 3 (j 7 (r v580) z) (j 7 z (r v581))) z) z) (j 7 (j 3 (j 11 (j 21 (r v582) (r v583)) z) z) (j 3 (j 11 z (j 21 (r v584) (r v585))) (j 11 (j 21 (r v586) (r v587)) (j 21 (r v588) (r v589)))))) o) (by decide +kernel)
private theorem v591 : ¬P 516174080 3278984 :=
  win 2184 (j 8 (j 17 z (j 12 (j 21 (j 20 z (r v264)) (j 20 (r v304) (r v314))) z)) (j 12 z o)) (by decide +kernel)
private theorem v592 : ¬P 411049984 71569664 :=
  win 71303168 (j 23 z (j 27 z o)) (by decide +kernel)
private theorem v593 : ¬P 411312128 71438592 :=
  win 71307520 (j 23 z (j 13 z (j 27 z o))) (by decide +kernel)
private theorem v594 : ¬P 411316224 71436672 :=
  win 133248 (j 18 z (j 12 z o)) (by decide +kernel)
private theorem v595 : ¬P 415506432 69341440 :=
  win 4352 (j 13 (j 17 (j 21 (j 26 (r v306) (r v248)) z) (j 21 z (j 26 (r v307) (r v252)))) o) (by decide +kernel)
private theorem v596 : ¬P 415510528 69339520 :=
  win 256 (j 13 z o) (by decide +kernel)
private theorem v597 : ¬P 482619392 35785088 :=
  win 256 (j 13 z o) (by decide +kernel)
private theorem v598 : ¬P 482619656 35784836 :=
  win 4 (j 3 (j 17 (j 7 (j 11 (j 21 (j 25 (r v592) z) (j 25 z (r v300))) z) z) (j 21 (j 25 (j 7 (j 11 (r v593) z) (j 11 z (r v594))) z) (j 7 (j 11 (j 25 (r v595) (r v310)) z) (j 11 z (j 25 (r v596) (r v597)))))) o) (by decide +kernel)
private theorem v599 : ¬P 516174088 3278980 :=
  win 2176 (j 8 z (j 12 (j 17 z (j 2 z (j 21 (j 20 z (r v507)) (j 20 (r v482) (r v489))))) o)) (by decide +kernel)
private theorem v600 : ¬P 482619784 35784772 :=
  win 68 (j 7 (j 3 (j 11 (j 17 (j 21 (j 25 (r v592) z) (j 25 z (r v300))) (j 21 (j 25 (r v593) z) (j 25 (r v595) (r v310)))) z) z) (j 3 (j 17 z (j 11 z (j 21 (j 25 (r v594) z) (j 25 (r v596) (r v597))))) o)) (by decide +kernel)
private theorem v601 : P 516174216 3278916 :=
  lose (j 17 (j 11 (j 2 (j 6 (j 21 (j 20 z (r v492)) (j 20 (r v493) (r v494))) z) (j 6 (j 21 (j 20 z (r v423)) (j 20 (r v424) (r v425))) (j 21 (j 20 z (r v426)) (j 20 (r v427) (r v428))))) z) (j 2 (j 6 (j 21 (j 20 z (j 11 (r v495) (r v496))) (j 11 (j 20 (r v578) (r v579)) (j 20 (r v590) (r v591)))) z) (j 21 (j 20 z (j 6 (j 11 (r v437) (r v497)) (j 11 (r v438) (r v498)))) (j 6 (j 11 (j 20 (r v444) (r v526)) (j 20 (r v598) (r v599))) (j 11 (j 20 (r v446) (r v527)) (j 20 (r v600) o)))))) (by decide +kernel)
private theorem v602 : ¬P 16588742912 35786888 :=
  win 4096 (j 13 z o) (by decide +kernel)
private theorem v603 : ¬P 16622297344 3281032 :=
  win 4096 (j 13 z o) (by decide +kernel)
private theorem v604 : ¬P 15300829184 1283723520 :=
  win 142606336 (j 32 z (j 28 z o)) (by decide +kernel)
private theorem v605 : ¬P 16374571008 243536128 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem v606 : ¬P 16441679872 178524416 :=
  win 178257920 (j 32 z (j 28 z (j 26 z (j 30 z o)))) (by decide +kernel)
private theorem v607 : ¬P 16588747008 35784840 :=
  win 133256 (j 18 z (j 8 z (j 12 z (j 22 (j 25 (j 21 (r v604) z) (j 21 (r v605) (r v606))) o)))) (by decide +kernel)
private theorem v608 : ¬P 8858378240 4437840128 :=
  win 142606336 (j 28 z o) (by decide +kernel)
private theorem v609 : ¬P 8866766848 4433645824 :=
  win 134217728 (j 28 z o) (by decide +kernel)
private theorem v610 : ¬P 9000984576 4366536960 :=
  win 4366270464 (j 23 z (j 27 z (j 33 z o))) (by decide +kernel)
private theorem v611 : ¬P 15443435520 1145311488 :=
  win 1073741824 (j 31 (j 18 z (j 8 z (j 12 z (j 22 (j 26 (r v608) z) (j 26 (r v609) (r v610)))))) o) (by decide +kernel)
private theorem v612 : ¬P 16622301440 3278984 :=
  win 1181832 (j 18 z (j 8 z (j 12 z (j 22 (j 25 (j 21 (r v604) z) (j 21 (r v605) (r v606))) (j 25 (j 21 (r v611) z) o))))) (by decide +kernel)
private theorem v613 : ¬P 8858370304 4437581960 :=
  win 142606336 (j 28 z o) (by decide +kernel)
private theorem v614 : ¬P 8992588032 4374667400 :=
  win 4366270464 (j 27 z (j 33 z o)) (by decide +kernel)
private theorem v615 : ¬P 8866758912 4433649800 :=
  win 4299423744 (j 23 z (j 33 z o)) (by decide +kernel)
private theorem v616 : ¬P 9000976640 4366540936 :=
  win 4366532608 (j 23 z (j 27 z (j 33 z o))) (by decide +kernel)
private theorem v617 : ¬P 15443427584 1145315464 :=
  win 1073741824 (j 31 (j 3 z (j 7 z (j 13 z (j 22 (j 18 (j 26 (r v613) z) z) (j 18 (j 26 z (r v614)) (j 26 (r v615) (r v616))))))) o) (by decide +kernel)
private theorem v618 : ¬P 12884902144 2550145160 :=
  win 2281701376 (j 32 z o) (by decide +kernel)
private theorem v619 : ¬P 15032385792 1543512200 :=
  win 1409286144 (j 33 z (j 31 z o)) (by decide +kernel)
private theorem v620 : ¬P 13019119872 2487230600 :=
  win 339738624 (j 27 z (j 33 z o)) (by decide +kernel)
private theorem v621 : ¬P 15166603520 1413488776 :=
  win 1413480448 (j 27 z (j 33 z (j 31 z o))) (by decide +kernel)
private theorem v622 : ¬P 13153337600 2290098312 :=
  win 2290089984 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem v623 : ¬P 13287555328 2227183752 :=
  win 2155872256 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem v624 : ¬P 16517169408 105128072 :=
  win 33816576 (j 23 (j 3 z (j 7 z (j 13 z (j 26 (j 22 (j 30 (r v618) z) z) (j 22 (j 30 z (r v619)) (j 30 (r v620) (r v621))))))) (j 30 (j 3 z (j 7 z (j 13 z (j 22 (j 26 (r v622) z) (j 26 z (r v623)))))) o)) (by decide +kernel)
private theorem v625 : ¬P 16584278272 40116360 :=
  win 35913728 (j 26 (j 3 z (j 7 z (j 13 z (j 22 (j 30 (j 23 (r v618) (r v622)) z) z)))) (j 23 (j 3 z (j 7 z (j 13 z (j 22 (j 30 z (r v619)) (j 30 (r v620) (r v621)))))) (j 30 (j 3 z (j 7 z (j 13 z (j 22 z (r v623))))) o))) (by decide +kernel)
private theorem v626 : ¬P 16588873984 35721352 :=
  win 69632 (j 13 z (j 17 (j 3 z (j 7 z (j 25 (j 21 (r v617) z) (j 21 (r v624) (r v625))))) o)) (by decide +kernel)
private theorem v627 : ¬P 14227349504 2323779840 :=
  win 4352 (j 13 z o) (by decide +kernel)
private theorem v628 : ¬P 15301091328 1283592448 :=
  win 4352 (j 13 z o) (by decide +kernel)
private theorem v629 : ¬P 16374833152 243405056 :=
  win 4352 (j 13 z o) (by decide +kernel)
private theorem v630 : ¬P 14227353600 2323777920 :=
  win 133248 (j 12 z (j 18 z o)) (by decide +kernel)
private theorem v631 : ¬P 15301095424 1283590528 :=
  win 133248 (j 12 z (j 18 z o)) (by decide +kernel)
private theorem v632 : ¬P 16374837248 243403136 :=
  win 133248 (j 12 z (j 18 z o)) (by decide +kernel)
private theorem v633 : ¬P 14227349760 2323779720 :=
  win 131208 (j 8 z (j 18 z o)) (by decide +kernel)
private theorem v634 : ¬P 15301091584 1283592328 :=
  win 131208 (j 8 z (j 18 z o)) (by decide +kernel)
private theorem v635 : ¬P 16374833408 243404936 :=
  win 131208 (j 8 z (j 18 z o)) (by decide +kernel)
private theorem v636 : ¬P 14227353856 2323777672 :=
  win 133256 (j 8 z (j 12 z (j 18 z o))) (by decide +kernel)
private theorem v637 : ¬P 15301095680 1283590280 :=
  win 133256 (j 8 z (j 12 z (j 18 z o))) (by decide +kernel)
private theorem v638 : ¬P 16374837504 243402888 :=
  win 133256 (j 8 z (j 12 z (j 18 z o))) (by decide +kernel)
private theorem v639 : ¬P 14235738112 2319585536 :=
  win 4198656 (j 23 z (j 13 z o)) (by decide +kernel)
private theorem v640 : ¬P 14235869184 2319520000 :=
  win 4264192 (j 23 z (j 13 z (j 17 z o))) (by decide +kernel)
private theorem v641 : ¬P 14235742208 2319583616 :=
  win 133248 (j 18 z (j 12 z o)) (by decide +kernel)
private theorem v642 : ¬P 14235873280 2319518080 :=
  win 65792 (j 13 z (j 17 z o)) (by decide +kernel)
private theorem v643 : ¬P 14235738368 2319585416 :=
  win 131208 (j 18 z (j 8 z o)) (by decide +kernel)
private theorem v644 : ¬P 14235869440 2319519880 :=
  win 4263936 (j 13 z (j 23 z (j 17 z o))) (by decide +kernel)
private theorem v645 : ¬P 14235742464 2319583368 :=
  win 133256 (j 18 z (j 8 z (j 12 z o))) (by decide +kernel)
private theorem v646 : ¬P 14235873536 2319517832 :=
  win 134217728 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem v647 : ¬P 16588878080 35719304 :=
  win 2097152 (j 22 (j 16 (j 7 (j 3 (j 11 (j 26 (j 25 z (r v627)) (j 25 (r v628) (r v629))) z) z) (j 3 (j 11 z (j 26 (j 25 z (r v630)) (j 25 (r v631) (r v632)))) (j 11 (j 26 (j 25 z (r v633)) (j 25 (r v634) (r v635))) (j 26 (j 25 z (r v636)) (j 25 (r v637) (r v638)))))) z) (j 26 (j 25 z (j 7 (j 3 (j 11 (j 16 (r v639) (r v640)) z) z) (j 3 (j 11 z (j 16 (r v641) (r v642))) (j 11 (j 16 (r v643) (r v644)) (j 16 (r v645) (r v646)))))) o)) (by decide +kernel)
private theorem v648 : ¬P 14227341312 2323783680 :=
  win 134217728 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem v649 : ¬P 15301083136 1283596288 :=
  win 134217728 (j 32 z (j 28 z o)) (by decide +kernel)
private theorem v650 : ¬P 16374824960 243408896 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem v651 : ¬P 14235467776 2319712256 :=
  win 134217728 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem v652 : ¬P 14227079168 2323644416 :=
  win 142606336 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem v653 : ¬P 14235729920 2319589376 :=
  win 139264 (j 18 (j 27 z (j 31 z (j 25 z (j 22 (r v652) z)))) o) (by decide +kernel)
private theorem v654 : ¬P 16588734464 35790848 :=
  win 2097152 (j 22 (j 13 z (j 17 z (j 26 (j 25 z (r v648)) (j 25 (r v649) (r v650))))) (j 26 (j 25 z (j 13 (j 17 (r v651) z) (j 17 z (r v653)))) o)) (by decide +kernel)
private theorem v655 : ¬P 12884901888 2550136832 :=
  win 2281701376 (j 32 z o) (by decide +kernel)
private theorem v656 : ¬P 15032385536 1543503872 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem v657 : ¬P 13019119616 2487222272 :=
  win 2147483648 (j 32 z o) (by decide +kernel)
private theorem v658 : ¬P 15166603264 1413480448 :=
  win 1413480448 (j 27 z (j 33 z (j 31 z o))) (by decide +kernel)
private theorem v659 : ¬P 15443427328 1145307136 :=
  win 262144 (j 23 (j 26 (j 22 (j 30 (r v655) z) z) (j 22 (j 30 z (r v656)) (j 30 (r v657) (r v658)))) o) (by decide +kernel)
private theorem v660 : ¬P 13153337344 2290089984 :=
  win 2290089984 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem v661 : ¬P 15300820992 1283457024 :=
  win 142606336 (j 32 z (j 28 z o)) (by decide +kernel)
private theorem v662 : ¬P 15447621632 1143341056 :=
  win 2228224 (j 22 (j 18 (j 26 (j 30 (r v660) z) (j 30 z (r v661))) z) o) (by decide +kernel)
private theorem v663 : ¬P 8858370048 4437573632 :=
  win 4294967296 (j 33 z o) (by decide +kernel)
private theorem v664 : ¬P 8992587776 4374659072 :=
  win 8388608 (j 28 z o) (by decide +kernel)
private theorem v665 : ¬P 13287555072 2227175424 :=
  win 2155872256 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem v666 : ¬P 8866758656 4433641472 :=
  win 134217728 (j 28 z o) (by decide +kernel)
private theorem v667 : ¬P 9000976384 4366532608 :=
  win 4366532608 (j 23 z (j 27 z (j 33 z o))) (by decide +kernel)
private theorem v668 : ¬P 15443689472 1145184256 :=
  win 1073881088 (j 18 (j 22 (j 26 (j 31 (r v663) (r v660)) z) (j 26 z (j 31 (r v664) (r v665)))) (j 31 (j 22 z (j 26 (r v666) (r v667))) o)) (by decide +kernel)
private theorem v669 : ¬P 15447883776 1143087104 :=
  win 1075978240 (j 22 (j 18 (j 26 (j 31 (r v663) (r v660)) z) z) (j 18 (j 26 z (j 31 (r v664) (r v665))) (j 31 (j 26 (r v666) (r v667)) o))) (by decide +kernel)
private theorem v670 : ¬P 16622288896 3284992 :=
  win 1048576 (j 25 (j 17 (j 13 (j 21 (r v659) z) z) (j 13 (j 21 z (r v662)) (j 21 (r v668) (r v669)))) o) (by decide +kernel)
private theorem v671 : ¬P 15439233024 1151467520 :=
  win 2228224 (j 22 (j 23 (j 26 (j 30 (r v655) z) (j 30 z (r v656))) (j 26 (j 30 (r v660) z) (j 30 z (r v661)))) o) (by decide +kernel)
private theorem v672 : ¬P 16580083712 44171264 :=
  win 35782656 (j 26 (j 22 (j 30 (j 23 (r v655) (r v660)) z) z) (j 22 (j 30 z (j 23 (r v656) (r v661))) (j 30 (j 23 (r v657) (r v665)) o))) (by decide +kernel)
private theorem v673 : ¬P 16588865536 35729408 :=
  win 8192 (j 18 (j 21 z (j 12 (j 16 (j 25 (r v671) (r v672)) z) z)) o) (by decide +kernel)
private theorem v674 : ¬P 6442450944 9865003008 :=
  win 1140850688 (j 31 z o) (by decide +kernel)
private theorem v675 : ¬P 7516192768 8824815616 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem v676 : ¬P 7583301632 8759803904 :=
  win 8759803904 (j 26 z (j 32 z (j 30 z o))) (by decide +kernel)
private theorem v677 : ¬P 16575889408 48234496 :=
  win 8388608 (j 28 (j 22 (j 25 (j 21 (r v674) z) (j 21 (r v675) (r v676))) z) o) (by decide +kernel)
private theorem v678 : ¬P 13958643712 2583691264 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem v679 : ¬P 16609443840 15728640 :=
  win 2097152 (j 26 (j 22 (j 20 (j 23 (r v678) (r v652)) z) z) o) (by decide +kernel)
private theorem v680 : ¬P 11811160064 4664066048 :=
  win 33554432 (j 30 z o) (by decide +kernel)
private theorem v681 : ¬P 11844714496 4631560192 :=
  win 68157440 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem v682 : ¬P 16106127360 503316480 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem v683 : ¬P 16139681792 470810624 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem v684 : ¬P 16374562816 243269632 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem v685 : ¬P 16408117248 210763776 :=
  win 68157440 (j 31 z (j 25 z o)) (by decide +kernel)
private theorem v686 : ¬P 16611540992 13697024 :=
  win 4259840 (j 27 (j 23 (j 21 (j 20 (r v680) (r v681)) z) z) (j 21 (j 23 (j 20 (r v682) (r v683)) (j 20 (r v684) (r v685))) o)) (by decide +kernel)
private theorem v687 : ¬P 16613638144 11665408 :=
  win 2228224 (j 26 (j 22 (j 20 (j 23 (r v678) (r v652)) z) z) (j 22 (j 23 (j 20 (r v682) (r v683)) (j 20 (r v684) (r v685))) o)) (by decide +kernel)
private theorem v688 : ¬P 16173236224 438304768 :=
  win 169869312 (j 32 z (j 26 z (j 30 z o))) (by decide +kernel)
private theorem v689 : ¬P 16240345088 373293056 :=
  win 339738624 (j 31 z (j 27 z (j 33 z o))) (by decide +kernel)
private theorem v690 : ¬P 16615735296 9633792 :=
  win 9633792 (j 28 (j 22 (j 25 (j 21 (r v674) z) (j 21 (r v675) (r v676))) z) (j 25 (j 21 (j 22 (r v656) (r v658)) z) (j 22 (j 21 (r v682) (r v688)) (j 21 (r v689) o)))) (by decide +kernel)
private theorem v691 : ¬P 16624386048 1253376 :=
  win 8192 (j 18 (j 20 (j 16 (j 17 (r v677) (r v672)) z) (j 17 (j 16 (r v679) (r v686)) (j 16 (r v687) (r v690)))) o) (by decide +kernel)
private theorem v692 : ¬P 16624517120 1126400 :=
  win 8192 (j 18 (j 12 (j 20 (j 16 (r v672) z) (j 16 (r v687) (r v690))) z) o) (by decide +kernel)
private theorem v693 : ¬P 16624525568 1118344 :=
  win 136 (j 8 (j 16 (j 12 (j 20 (r v654) (r v670)) z) (j 20 (j 12 z (r v673)) (j 12 (r v691) (r v692)))) o) (by decide +kernel)
private theorem v694 : ¬P 16624529664 1116296 :=
  win 2184 (j 12 (j 8 (j 20 (j 16 (r v654) z) (j 16 (r v670) (r v691))) z) (j 8 (j 16 z (j 20 (r v673) (r v692))) o)) (by decide +kernel)
private theorem v695 : ¬P 16588742920 35786884 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v696 : ¬P 16622297352 3281028 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v697 : ¬P 15300829192 1283723524 :=
  win 142606336 (j 32 z (j 28 z o)) (by decide +kernel)
private theorem v698 : ¬P 16374571016 243536132 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem v699 : ¬P 16441679880 178524420 :=
  win 178257920 (j 32 z (j 28 z (j 26 z (j 30 z o)))) (by decide +kernel)
private theorem v700 : ¬P 16588747016 35784836 :=
  win 133248 (j 8 z (j 18 z (j 12 z (j 22 (j 2 z (j 25 (j 21 (r v697) z) (j 21 (r v698) (r v699)))) o)))) (by decide +kernel)
private theorem v701 : ¬P 8858378248 4437840132 :=
  win 142606336 (j 28 z o) (by decide +kernel)
private theorem v702 : ¬P 8866766856 4433645828 :=
  win 134217728 (j 28 z o) (by decide +kernel)
private theorem v703 : ¬P 9000984584 4366536964 :=
  win 4366270464 (j 23 z (j 27 z (j 33 z o))) (by decide +kernel)
private theorem v704 : ¬P 15443435528 1145311492 :=
  win 1073741824 (j 31 (j 8 z (j 18 z (j 2 z (j 12 z (j 22 (j 26 (r v701) z) (j 26 (r v702) (r v703))))))) o) (by decide +kernel)
private theorem v705 : ¬P 16622301448 3278980 :=
  win 1181824 (j 8 z (j 18 z (j 12 z (j 22 (j 2 z (j 25 (j 21 (r v697) z) (j 21 (r v698) (r v699)))) (j 25 (j 2 z (j 21 (r v704) z)) o))))) (by decide +kernel)
private theorem v706 : ¬P 16588743048 35786820 :=
  win 4164 (j 13 z (j 3 z (j 7 z o))) (by decide +kernel)
private theorem v707 : ¬P 16622297480 3280964 :=
  win 4164 (j 13 z (j 3 z (j 7 z o))) (by decide +kernel)
private theorem v708 : ¬P 14227087616 2323910792 :=
  win 266240 (j 13 z o) (by decide +kernel)
private theorem v709 : ¬P 15300829440 1283723400 :=
  win 266240 (j 13 z o) (by decide +kernel)
private theorem v710 : ¬P 16374571264 243536008 :=
  win 266240 (j 13 z o) (by decide +kernel)
private theorem v711 : ¬P 14227087624 2323910788 :=
  win 266244 (j 3 z (j 13 z o)) (by decide +kernel)
private theorem v712 : ¬P 15300829448 1283723396 :=
  win 266244 (j 3 z (j 13 z o)) (by decide +kernel)
private theorem v713 : ¬P 16374571272 243536004 :=
  win 266244 (j 3 z (j 13 z o)) (by decide +kernel)
private theorem v714 : ¬P 14227087752 2323910724 :=
  win 266308 (j 3 z (j 7 z (j 13 z o))) (by decide +kernel)
private theorem v715 : ¬P 15300829576 1283723332 :=
  win 266308 (j 3 z (j 7 z (j 13 z o))) (by decide +kernel)
private theorem v716 : ¬P 16374571400 243535940 :=
  win 266308 (j 3 z (j 7 z (j 13 z o))) (by decide +kernel)
private theorem v717 : ¬P 14227349768 2323779716 :=
  win 4096 (j 13 z o) (by decide +kernel)
private theorem v718 : ¬P 15301091592 1283592324 :=
  win 4096 (j 13 z o) (by decide +kernel)
private theorem v719 : ¬P 16374833416 243404932 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem v720 : ¬P 14227353864 2323777668 :=
  win 133248 (j 8 z (j 12 z (j 18 z o))) (by decide +kernel)
private theorem v721 : ¬P 15301095688 1283590276 :=
  win 133248 (j 8 z (j 12 z (j 18 z o))) (by decide +kernel)
private theorem v722 : ¬P 16374837512 243402884 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem v723 : ¬P 14227349896 2323779652 :=
  win 4164 (j 13 z (j 3 z (j 7 z o))) (by decide +kernel)
private theorem v724 : ¬P 15301091720 1283592260 :=
  win 4164 (j 13 z (j 3 z (j 7 z o))) (by decide +kernel)
private theorem v725 : ¬P 16374833544 243404868 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem v726 : ¬P 14227353992 2323777604 :=
  win 134217728 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem v727 : ¬P 15301095816 1283590212 :=
  win 134217728 (j 32 z (j 28 z o)) (by decide +kernel)
private theorem v728 : ¬P 16374837640 243402820 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem v729 : ¬P 14235476224 2319716488 :=
  win 136 (j 8 z o) (by decide +kernel)
private theorem v730 : ¬P 14235476232 2319716484 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v731 : ¬P 14235476360 2319716420 :=
  win 4164 (j 3 z (j 7 z (j 13 z o))) (by decide +kernel)
private theorem v732 : ¬P 14235738376 2319585412 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v733 : ¬P 14235742472 2319583364 :=
  win 133248 (j 8 z (j 18 z (j 12 z o))) (by decide +kernel)
private theorem v734 : ¬P 14235738504 2319585348 :=
  win 4164 (j 13 z (j 3 z (j 7 z o))) (by decide +kernel)
private theorem v735 : ¬P 14235742600 2319583300 :=
  win 134217728 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem v736 : ¬P 16588747144 35784772 :=
  win 2097152 (j 22 (j 2 (j 6 (j 17 (j 11 (j 26 (j 25 z (r v708)) (j 25 (r v709) (r v710))) z) (j 11 (j 26 (j 25 z (r v633)) (j 25 (r v634) (r v635))) (j 26 (j 25 z (r v636)) (j 25 (r v637) (r v638))))) z) (j 17 (j 11 (j 6 (j 26 (j 25 z (r v711)) (j 25 (r v712) (r v713))) (j 26 (j 25 z (r v714)) (j 25 (r v715) (r v716)))) z) (j 6 (j 11 (j 26 (j 25 z (r v717)) (j 25 (r v718) (r v719))) (j 26 (j 25 z (r v720)) (j 25 (r v721) (r v722)))) (j 11 (j 26 (j 25 z (r v723)) (j 25 (r v724) (r v725))) (j 26 (j 25 z (r v726)) (j 25 (r v727) (r v728))))))) (j 26 (j 25 z (j 2 (j 6 (j 17 (j 11 (r v729) z) (j 11 (r v643) (r v645))) z) (j 17 (j 11 (j 6 (r v730) (r v731)) z) (j 6 (j 11 (r v732) (r v733)) (j 11 (r v734) (r v735)))))) o)) (by decide +kernel)
private theorem v737 : ¬P 15443435776 1145311368 :=
  win 136 (j 8 z o) (by decide +kernel)
private theorem v738 : ¬P 15443435784 1145311364 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v739 : ¬P 15443435912 1145311300 :=
  win 4164 (j 3 z (j 7 z (j 13 z o))) (by decide +kernel)
private theorem v740 : ¬P 15443697920 1145180296 :=
  win 131208 (j 18 z (j 8 z o)) (by decide +kernel)
private theorem v741 : ¬P 15447892224 1143083144 :=
  win 4096 (j 13 z o) (by decide +kernel)
private theorem v742 : ¬P 15443702016 1145178248 :=
  win 133256 (j 18 z (j 8 z (j 12 z o))) (by decide +kernel)
private theorem v743 : ¬P 13153345536 2290356480 :=
  win 2290089984 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem v744 : ¬P 15447896320 1143081096 :=
  win 2230408 (j 18 z (j 8 z (j 12 z (j 22 (j 26 (j 30 (r v743) z) (j 30 z (r v604))) o)))) (by decide +kernel)
private theorem v745 : ¬P 15443697928 1145180292 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v746 : ¬P 15447892232 1143083140 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v747 : ¬P 15443702024 1145178244 :=
  win 133248 (j 8 z (j 18 z (j 12 z o))) (by decide +kernel)
private theorem v748 : ¬P 13153345544 2290356484 :=
  win 2290089984 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem v749 : ¬P 15447896328 1143081092 :=
  win 2230400 (j 8 z (j 18 z (j 12 z (j 22 (j 2 z (j 26 (j 30 (r v748) z) (j 30 z (r v697)))) o)))) (by decide +kernel)
private theorem v750 : ¬P 15443698056 1145180228 :=
  win 4164 (j 13 z (j 3 z (j 7 z o))) (by decide +kernel)
private theorem v751 : ¬P 15447892360 1143083076 :=
  win 4164 (j 13 z (j 3 z (j 7 z o))) (by decide +kernel)
private theorem v752 : ¬P 8858378496 4437840008 :=
  win 142872576 (j 13 z (j 28 z o)) (by decide +kernel)
private theorem v753 : ¬P 8866767104 4433645704 :=
  win 136 (j 8 z o) (by decide +kernel)
private theorem v754 : ¬P 9000984832 4366536840 :=
  win 136 (j 8 z o) (by decide +kernel)
private theorem v755 : ¬P 8858640640 4437708936 :=
  win 142737544 (j 8 z (j 18 z (j 28 z o))) (by decide +kernel)
private theorem v756 : ¬P 8858644736 4437706888 :=
  win 142739592 (j 8 z (j 12 z (j 18 z (j 28 z o)))) (by decide +kernel)
private theorem v757 : ¬P 8867029248 4433514632 :=
  win 131208 (j 18 z (j 8 z o)) (by decide +kernel)
private theorem v758 : ¬P 9001246976 4366405768 :=
  win 131208 (j 18 z (j 8 z o)) (by decide +kernel)
private theorem v759 : ¬P 8867033344 4433512584 :=
  win 133256 (j 18 z (j 8 z (j 12 z o))) (by decide +kernel)
private theorem v760 : ¬P 9001251072 4366403720 :=
  win 133256 (j 18 z (j 8 z (j 12 z o))) (by decide +kernel)
private theorem v761 : ¬P 8858378504 4437840004 :=
  win 142872580 (j 3 z (j 13 z (j 28 z o))) (by decide +kernel)
private theorem v762 : ¬P 8858378632 4437839940 :=
  win 142872644 (j 3 z (j 7 z (j 13 z (j 28 z o)))) (by decide +kernel)
private theorem v763 : ¬P 8866767112 4433645700 :=
  win 4299427844 (j 3 z (j 13 z (j 23 z (j 33 z o)))) (by decide +kernel)
private theorem v764 : ¬P 9000984840 4366536836 :=
  win 4366536708 (j 3 z (j 13 z (j 23 z (j 27 z (j 33 z o))))) (by decide +kernel)
private theorem v765 : ¬P 8866767240 4433645636 :=
  win 4299427908 (j 3 z (j 7 z (j 13 z (j 23 z (j 33 z o))))) (by decide +kernel)
private theorem v766 : ¬P 9000984968 4366536772 :=
  win 4366536772 (j 3 z (j 7 z (j 13 z (j 23 z (j 27 z (j 33 z o)))))) (by decide +kernel)
private theorem v767 : ¬P 8858640648 4437708932 :=
  win 142737536 (j 8 z (j 18 z (j 28 z o))) (by decide +kernel)
private theorem v768 : ¬P 8858644744 4437706884 :=
  win 142739584 (j 8 z (j 12 z (j 18 z (j 28 z o)))) (by decide +kernel)
private theorem v769 : ¬P 8858640776 4437708868 :=
  win 4294967296 (j 33 z o) (by decide +kernel)
private theorem v770 : ¬P 8858644872 4437706820 :=
  win 4294967296 (j 33 z o) (by decide +kernel)
private theorem v771 : ¬P 8867029256 4433514628 :=
  win 134217728 (j 28 z o) (by decide +kernel)
private theorem v772 : ¬P 9001246984 4366405764 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v773 : ¬P 8867033352 4433512580 :=
  win 134217728 (j 28 z o) (by decide +kernel)
private theorem v774 : ¬P 9001251080 4366403716 :=
  win 4366270464 (j 23 z (j 27 z (j 33 z o))) (by decide +kernel)
private theorem v775 : ¬P 8867029384 4433514564 :=
  win 134217728 (j 28 z o) (by decide +kernel)
private theorem v776 : ¬P 9001247112 4366405700 :=
  win 4366270464 (j 23 z (j 27 z (j 33 z o))) (by decide +kernel)
private theorem v777 : ¬P 8867033480 4433512516 :=
  win 134217728 (j 28 z o) (by decide +kernel)
private theorem v778 : ¬P 9001251208 4366403652 :=
  win 4366270464 (j 23 z (j 27 z (j 33 z o))) (by decide +kernel)
private theorem v779 : ¬P 15443702152 1145178180 :=
  win 1073741824 (j 31 (j 2 (j 6 (j 17 (j 11 (j 22 (j 26 (r v752) z) (j 26 (r v753) (r v754))) z) (j 22 (j 26 (j 11 (r v755) (r v756)) z) (j 11 (j 26 (r v757) (r v758)) (j 26 (r v759) (r v760))))) z) (j 17 (j 11 (j 22 (j 26 (j 6 (r v761) (r v762)) z) (j 6 (j 26 (r v763) (r v764)) (j 26 (r v765) (r v766)))) z) (j 22 (j 26 (j 6 (j 11 (r v767) (r v768)) (j 11 (r v769) (r v770))) z) (j 6 (j 11 (j 26 (r v771) (r v772)) (j 26 (r v773) (r v774))) (j 11 (j 26 (r v775) (r v776)) (j 26 (r v777) (r v778))))))) o) (by decide +kernel)
private theorem v780 : ¬P 13153345792 2290356360 :=
  win 2290356224 (j 13 z (j 28 z (j 32 z o))) (by decide +kernel)
private theorem v781 : ¬P 13153607936 2290225288 :=
  win 2290221192 (j 8 z (j 18 z (j 28 z (j 32 z o)))) (by decide +kernel)
private theorem v782 : ¬P 13153612032 2290223240 :=
  win 2290223240 (j 8 z (j 12 z (j 18 z (j 28 z (j 32 z o))))) (by decide +kernel)
private theorem v783 : ¬P 13153345800 2290356356 :=
  win 2290356228 (j 3 z (j 13 z (j 28 z (j 32 z o)))) (by decide +kernel)
private theorem v784 : ¬P 13153345928 2290356292 :=
  win 2290356292 (j 3 z (j 7 z (j 13 z (j 28 z (j 32 z o))))) (by decide +kernel)
private theorem v785 : ¬P 13153607944 2290225284 :=
  win 2290221184 (j 8 z (j 18 z (j 28 z (j 32 z o)))) (by decide +kernel)
private theorem v786 : ¬P 13153612040 2290223236 :=
  win 2290223232 (j 8 z (j 12 z (j 18 z (j 28 z (j 32 z o))))) (by decide +kernel)
private theorem v787 : ¬P 13153608072 2290225220 :=
  win 2281701376 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem v788 : ¬P 13153612168 2290223172 :=
  win 2281701376 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem v789 : ¬P 15447896456 1143081028 :=
  win 2097152 (j 22 (j 2 (j 6 (j 17 (j 11 (j 26 (j 30 (r v780) z) (j 30 z (r v709))) z) (j 11 (j 26 (j 30 (r v781) z) (j 30 z (r v634))) (j 26 (j 30 (r v782) z) (j 30 z (r v637))))) z) (j 17 (j 11 (j 6 (j 26 (j 30 (r v783) z) (j 30 z (r v712))) (j 26 (j 30 (r v784) z) (j 30 z (r v715)))) z) (j 6 (j 11 (j 26 (j 30 (r v785) z) (j 30 z (r v718))) (j 26 (j 30 (r v786) z) (j 30 z (r v721)))) (j 11 (j 26 (j 30 (r v787) z) (j 30 z (r v724))) (j 26 (j 30 (r v788) z) (j 30 z (r v727))))))) o) (by decide +kernel)
private theorem v790 : ¬P 16622301576 3278916 :=
  win 1048576 (j 25 (j 17 (j 11 (j 21 (j 2 (j 6 (r v737) z) (j 6 (r v738) (r v739))) z) z) (j 2 (j 6 (j 11 (j 21 (r v740) (r v741)) (j 21 (r v742) (r v744))) z) (j 6 (j 11 (j 21 (r v745) (r v746)) (j 21 (r v747) (r v749))) (j 11 (j 21 (r v750) (r v751)) (j 21 (r v779) (r v789)))))) o) (by decide +kernel)
private theorem v791 : ¬P 16588873992 35721348 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v792 : ¬P 15443697664 1145180416 :=
  win 131072 (j 18 z o) (by decide +kernel)
private theorem v793 : ¬P 16517439488 104993024 :=
  win 131072 (j 18 z o) (by decide +kernel)
private theorem v794 : ¬P 8858632192 4437712896 :=
  win 4294967296 (j 33 z o) (by decide +kernel)
private theorem v795 : ¬P 8858640384 4437709056 :=
  win 4352 (j 13 z o) (by decide +kernel)
private theorem v796 : ¬P 8867020800 4433518592 :=
  win 134356992 (j 28 z (j 18 z o)) (by decide +kernel)
private theorem v797 : ¬P 9001238528 4366409728 :=
  win 4366270464 (j 23 z (j 27 z (j 33 z o))) (by decide +kernel)
private theorem v798 : ¬P 8867151872 4433457152 :=
  win 4263936 (j 23 z (j 17 z o)) (by decide +kernel)
private theorem v799 : ¬P 9001369600 4366348288 :=
  win 4366340096 (j 23 z (j 17 z (j 27 z (j 33 z o)))) (by decide +kernel)
private theorem v800 : ¬P 8867028992 4433514752 :=
  win 4198656 (j 23 z (j 13 z o)) (by decide +kernel)
private theorem v801 : ¬P 9001246720 4366405888 :=
  win 4366274816 (j 23 z (j 13 z (j 27 z (j 33 z o)))) (by decide +kernel)
private theorem v802 : ¬P 8867160064 4433449216 :=
  win 4264192 (j 23 z (j 13 z (j 17 z o))) (by decide +kernel)
private theorem v803 : ¬P 9001377792 4366340352 :=
  win 4366340352 (j 23 z (j 13 z (j 17 z (j 27 z (j 33 z o))))) (by decide +kernel)
private theorem v804 : ¬P 15443828736 1145114880 :=
  win 1073741824 (j 31 (j 22 (j 16 (j 26 (j 8 (j 12 (r v794) z) (j 12 z (r v795))) z) z) (j 12 (j 8 (j 16 (j 26 (r v796) (r v797)) z) z) (j 8 (j 16 z (j 26 (r v798) (r v799))) (j 16 (j 26 (r v800) (r v801)) (j 26 (r v802) (r v803)))))) o) (by decide +kernel)
private theorem v805 : ¬P 16517169152 105119744 :=
  win 33816576 (j 23 (j 26 (j 22 (j 30 (r v655) z) z) (j 22 (j 30 z (r v656)) (j 30 (r v657) (r v658)))) (j 30 (j 22 (j 26 (r v660) z) (j 26 z (r v665))) o)) (by decide +kernel)
private theorem v806 : ¬P 16517570560 104927488 :=
  win 69888 (j 13 (j 22 z (j 17 (j 26 (j 25 z (r v651)) (j 25 (r v659) (r v805))) z)) (j 17 z o)) (by decide +kernel)
private theorem v807 : ¬P 15443701760 1145178496 :=
  win 133248 (j 18 z (j 12 z o)) (by decide +kernel)
private theorem v808 : ¬P 16517443584 104991104 :=
  win 133248 (j 18 z (j 12 z o)) (by decide +kernel)
private theorem v809 : ¬P 15443832832 1145112960 :=
  win 65792 (j 13 z (j 17 z o)) (by decide +kernel)
private theorem v810 : ¬P 16517574656 104925568 :=
  win 65792 (j 13 z (j 17 z o)) (by decide +kernel)
private theorem v811 : ¬P 15447891968 1143083264 :=
  win 2228224 (j 18 z (j 22 (j 8 z (j 12 z (j 26 (j 30 (r v743) z) (j 30 z (r v604))))) o)) (by decide +kernel)
private theorem v812 : ¬P 13153599488 2290229248 :=
  win 2281701376 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem v813 : ¬P 13153607680 2290225408 :=
  win 4352 (j 13 z o) (by decide +kernel)
private theorem v814 : ¬P 15448023040 1143017728 :=
  win 2097152 (j 22 (j 16 (j 8 (j 12 (j 26 (j 30 (r v812) z) (j 30 z (r v649))) z) (j 12 z (j 26 (j 30 (r v813) z) (j 30 z (r v628))))) z) o) (by decide +kernel)
private theorem v815 : ¬P 15447896064 1143081344 :=
  win 256 (j 13 z o) (by decide +kernel)
private theorem v816 : ¬P 15448027136 1143015808 :=
  win 65792 (j 17 z (j 13 z o)) (by decide +kernel)
private theorem v817 : ¬P 16584278016 40108032 :=
  win 35913728 (j 26 (j 22 (j 30 (j 23 (r v655) (r v660)) z) z) (j 23 (j 22 (j 30 z (r v656)) (j 30 (r v657) (r v658))) (j 30 (j 22 z (r v665)) o))) (by decide +kernel)
private theorem v818 : ¬P 16441671680 178257920 :=
  win 178257920 (j 32 z (j 28 z (j 26 z (j 30 z o)))) (by decide +kernel)
private theorem v819 : ¬P 16588472320 36044800 :=
  win 131072 (j 22 (j 18 (j 25 (j 21 (r v661) z) (j 21 (r v684) (r v818))) z) o) (by decide +kernel)
private theorem v820 : ¬P 16588742656 35787008 :=
  win 4352 (j 13 (j 21 (j 17 (j 25 (r v659) (r v805)) z) (j 25 (j 17 z (r v662)) (j 17 (r v817) (r v819)))) o) (by decide +kernel)
private theorem v821 : ¬P 16588873728 35721472 :=
  win 69888 (j 17 (j 13 (j 25 (j 21 (r v659) z) (j 21 (r v805) (r v817))) z) (j 13 (j 21 z (j 25 (r v662) (r v819))) o)) (by decide +kernel)
private theorem v822 : ¬P 16588746752 35785088 :=
  win 256 (j 13 z o) (by decide +kernel)
private theorem v823 : ¬P 16588877824 35719552 :=
  win 65792 (j 17 z (j 13 z o)) (by decide +kernel)
private theorem v824 : ¬P 16588878088 35719300 :=
  win 4 (j 3 (j 21 (j 7 (j 11 (j 16 (j 25 (r v792) (r v793)) (j 25 (r v804) (r v806))) z) (j 11 z (j 16 (j 25 (r v807) (r v808)) (j 25 (r v809) (r v810))))) (j 25 (j 7 (j 11 (j 16 (r v811) (r v814)) z) (j 11 z (j 16 (r v815) (r v816)))) (j 7 (j 11 (j 16 (r v820) (r v821)) z) (j 11 z (j 16 (r v822) (r v823)))))) o) (by decide +kernel)
private theorem v825 : ¬P 16588874120 35721284 :=
  win 69700 (j 13 z (j 3 z (j 7 z (j 17 (j 25 (j 21 (r v617) z) (j 21 (r v624) (r v625))) o)))) (by decide +kernel)
private theorem v826 : ¬P 16517177600 105123976 :=
  win 136 (j 8 z o) (by decide +kernel)
private theorem v827 : ¬P 16584286464 40112264 :=
  win 136 (j 8 z o) (by decide +kernel)
private theorem v828 : ¬P 16517177608 105123972 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v829 : ¬P 16584286472 40112260 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v830 : ¬P 16517177736 105123908 :=
  win 4164 (j 3 z (j 7 z (j 13 z o))) (by decide +kernel)
private theorem v831 : ¬P 16584286600 40112196 :=
  win 4164 (j 3 z (j 7 z (j 13 z o))) (by decide +kernel)
private theorem v832 : ¬P 16588878216 35719236 :=
  win 65536 (j 17 (j 11 (j 2 (j 6 (j 25 (j 21 (r v737) z) (j 21 (r v826) (r v827))) z) (j 25 (j 21 (j 6 (r v738) (r v739)) z) (j 6 (j 21 (r v828) (r v829)) (j 21 (r v830) (r v831))))) z) o) (by decide +kernel)
private theorem v833 : ¬P 16624525576 1118340 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v834 : ¬P 14227341320 2323783940 :=
  win 134217728 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem v835 : ¬P 15301083144 1283596548 :=
  win 134217728 (j 32 z (j 28 z o)) (by decide +kernel)
private theorem v836 : ¬P 16374824968 243409156 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem v837 : ¬P 14235467784 2319712516 :=
  win 134217728 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem v838 : ¬P 14227079176 2323644676 :=
  win 142606336 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem v839 : ¬P 14235729928 2319589636 :=
  win 139264 (j 18 (j 27 z (j 31 z (j 2 z (j 8 z (j 25 z (j 22 (r v838) z)))))) o) (by decide +kernel)
private theorem v840 : ¬P 16588734472 35791108 :=
  win 2097152 (j 22 (j 2 z (j 8 z (j 13 z (j 17 z (j 26 (j 25 z (r v834)) (j 25 (r v835) (r v836))))))) (j 26 (j 2 z (j 8 z (j 25 z (j 13 (j 17 (r v837) z) (j 17 z (r v839)))))) o)) (by decide +kernel)
private theorem v841 : ¬P 8858370056 4437573892 :=
  win 142606336 (j 28 z o) (by decide +kernel)
private theorem v842 : ¬P 8992587784 4374659332 :=
  win 4366270464 (j 27 z (j 33 z o)) (by decide +kernel)
private theorem v843 : ¬P 8866758664 4433641732 :=
  win 4299423744 (j 23 z (j 33 z o)) (by decide +kernel)
private theorem v844 : ¬P 9000976392 4366532868 :=
  win 4366532608 (j 23 z (j 27 z (j 33 z o))) (by decide +kernel)
private theorem v845 : ¬P 15443427336 1145307396 :=
  win 1073741824 (j 31 (j 2 z (j 8 z (j 22 (j 18 (j 26 (r v841) z) z) (j 18 (j 26 z (r v842)) (j 26 (r v843) (r v844)))))) o) (by decide +kernel)
private theorem v846 : ¬P 13153337352 2290090244 :=
  win 2290089984 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem v847 : ¬P 15300821000 1283457284 :=
  win 142606336 (j 32 z (j 28 z o)) (by decide +kernel)
private theorem v848 : ¬P 15447621640 1143341316 :=
  win 2228224 (j 22 (j 2 z (j 8 z (j 18 (j 26 (j 30 (r v846) z) (j 30 z (r v847))) z))) o) (by decide +kernel)
private theorem v849 : ¬P 13287555080 2227175684 :=
  win 2155872256 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem v850 : ¬P 15443689480 1145184516 :=
  win 1073881088 (j 18 (j 2 z (j 8 z (j 22 (j 26 (j 31 (r v841) (r v846)) z) (j 26 z (j 31 (r v842) (r v849)))))) (j 31 (j 22 z (j 2 z (j 8 z (j 26 (r v843) (r v844))))) o)) (by decide +kernel)
private theorem v851 : ¬P 15447883784 1143087364 :=
  win 1075978240 (j 22 (j 2 z (j 8 z (j 18 (j 26 (j 31 (r v841) (r v846)) z) z))) (j 18 (j 2 z (j 8 z (j 26 z (j 31 (r v842) (r v849))))) (j 31 (j 2 z (j 8 z (j 26 (r v843) (r v844)))) o))) (by decide +kernel)
private theorem v852 : ¬P 16622288904 3285252 :=
  win 1048576 (j 25 (j 2 z (j 8 z (j 17 (j 13 (j 21 (r v845) z) z) (j 13 (j 21 z (r v848)) (j 21 (r v850) (r v851)))))) o) (by decide +kernel)
private theorem v853 : ¬P 6442450952 9865003268 :=
  win 1140850688 (j 31 z o) (by decide +kernel)
private theorem v854 : ¬P 7516192776 8824815876 :=
  win 8757706752 (j 32 z (j 30 z o)) (by decide +kernel)
private theorem v855 : ¬P 7583301640 8759804164 :=
  win 8759803904 (j 26 z (j 32 z (j 30 z o))) (by decide +kernel)
private theorem v856 : ¬P 16575889416 48234756 :=
  win 8388608 (j 28 (j 2 z (j 8 z (j 22 (j 25 (j 21 (r v853) z) (j 21 (r v854) (r v855))) z))) o) (by decide +kernel)
private theorem v857 : ¬P 12884901896 2550137092 :=
  win 2281701376 (j 32 z o) (by decide +kernel)
private theorem v858 : ¬P 15032385544 1543504132 :=
  win 1409286144 (j 33 z (j 31 z o)) (by decide +kernel)
private theorem v859 : ¬P 13019119624 2487222532 :=
  win 339738624 (j 27 z (j 33 z o)) (by decide +kernel)
private theorem v860 : ¬P 16580083720 44171524 :=
  win 35782656 (j 26 (j 2 z (j 8 z (j 22 (j 30 (j 23 (r v857) (r v846)) z) z))) (j 22 (j 2 z (j 8 z (j 30 z (j 23 (r v858) (r v847))))) (j 30 (j 2 z (j 8 z (j 23 (r v859) (r v849)))) o))) (by decide +kernel)
private theorem v861 : ¬P 13958643720 2583691524 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem v862 : ¬P 16609443848 15728900 :=
  win 2097152 (j 26 (j 2 z (j 8 z (j 22 (j 20 (j 23 (r v861) (r v838)) z) z))) o) (by decide +kernel)
private theorem v863 : ¬P 15166603272 1413480708 :=
  win 1413480448 (j 27 z (j 33 z (j 31 z o))) (by decide +kernel)
private theorem v864 : ¬P 16106127368 503316740 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem v865 : ¬P 16240345096 373293316 :=
  win 339738624 (j 31 z (j 27 z (j 33 z o))) (by decide +kernel)
private theorem v866 : ¬P 16611541000 13697284 :=
  win 9502720 (j 28 (j 2 z (j 8 z (j 22 (j 25 (j 21 (r v853) z) (j 21 (r v854) (r v855))) z))) (j 25 (j 2 z (j 8 z (j 21 (j 22 (r v858) (r v863)) z))) (j 21 (j 2 z (j 8 z (j 22 (r v864) (r v865)))) o))) (by decide +kernel)
private theorem v867 : ¬P 16173236232 438305028 :=
  win 169869312 (j 32 z (j 26 z (j 30 z o))) (by decide +kernel)
private theorem v868 : ¬P 16613638152 11665668 :=
  win 9568256 (j 28 (j 2 z (j 8 z (j 22 (j 25 (j 21 (r v853) z) (j 21 (r v854) (r v855))) z))) (j 25 (j 2 z (j 8 z (j 21 (j 22 (r v858) (r v863)) z))) (j 22 (j 2 z (j 8 z (j 21 (r v864) (r v867)))) o))) (by decide +kernel)
private theorem v869 : ¬P 16615735304 9634052 :=
  win 9633792 (j 28 (j 2 z (j 8 z (j 22 (j 25 (j 21 (r v853) z) (j 21 (r v854) (r v855))) z))) (j 25 (j 2 z (j 8 z (j 21 (j 22 (r v858) (r v863)) z))) (j 22 (j 2 z (j 8 z (j 21 (r v864) (r v867)))) (j 21 (j 2 z (j 8 z (r v865))) o)))) (by decide +kernel)
private theorem v870 : ¬P 16624386056 1253636 :=
  win 8192 (j 18 (j 2 z (j 8 z (j 20 (j 16 (j 17 (r v856) (r v860)) z) (j 17 (j 16 (r v862) (r v866)) (j 16 (r v868) (r v869)))))) o) (by decide +kernel)
private theorem v871 : ¬P 16624529672 1116292 :=
  win 2176 (j 8 z (j 12 (j 2 z (j 20 (j 16 (r v840) z) (j 16 (r v852) (r v870)))) o)) (by decide +kernel)
private theorem v872 : ¬P 14227079424 2323652744 :=
  win 142606336 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem v873 : ¬P 14235468032 2319720584 :=
  win 134217728 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem v874 : ¬P 16617832704 7610504 :=
  win 2097152 (j 26 (j 3 z (j 7 z (j 13 z (j 20 (j 18 (j 22 (r v872) z) (j 22 z (r v873))) z)))) o) (by decide +kernel)
private theorem v875 : ¬P 11811160320 4664074376 :=
  win 33554432 (j 30 z o) (by decide +kernel)
private theorem v876 : ¬P 11844714752 4631568520 :=
  win 68157440 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem v877 : ¬P 16106127616 503324808 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem v878 : ¬P 16139682048 470818952 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem v879 : ¬P 16173236480 438313096 :=
  win 169869312 (j 32 z (j 26 z (j 30 z o))) (by decide +kernel)
private theorem v880 : ¬P 3221225728 4395638920 :=
  win 4362076160 (j 31 z o) (by decide +kernel)
private theorem v881 : ¬P 3254780160 4363133064 :=
  win 4363124736 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem v882 : ¬P 3288334592 4464844936 :=
  win 169869312 (j 26 z (j 30 z o)) (by decide +kernel)
private theorem v883 : ¬P 3321889024 4432339080 :=
  win 4296015872 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem v884 : ¬P 16206790912 405807240 :=
  win 268435456 (j 33 (j 3 z (j 7 z (j 13 z (j 21 (j 27 (j 20 (r v880) (r v881)) z) (j 27 z (j 20 (r v882) (r v883))))))) o) (by decide +kernel)
private theorem v885 : ¬P 16374563072 243277960 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem v886 : ¬P 16408117504 210772104 :=
  win 68157440 (j 31 z (j 25 z o)) (by decide +kernel)
private theorem v887 : ¬P 16619929856 5578888 :=
  win 4521984 (j 27 (j 3 z (j 7 z (j 13 z (j 23 (j 21 (j 20 (r v875) (r v876)) z) z)))) (j 23 (j 3 z (j 7 z (j 13 z (j 21 (j 20 (r v877) (r v878)) (j 20 (r v879) (r v884)))))) (j 21 (j 3 z (j 7 z (j 13 z (j 20 (r v885) (r v886))))) o))) (by decide +kernel)
private theorem v888 : ¬P 16624525704 1118276 :=
  win 4164 (j 13 z (j 3 z (j 7 z (j 17 (j 20 (j 16 (r v625) z) (j 16 (r v874) (r v887))) o)))) (by decide +kernel)
private theorem v889 : P 16624529800 1116228 :=
  lose (j 2 (j 6 (j 16 (j 11 (j 20 (r v602) (r v603)) (j 20 (r v607) (r v612))) (j 20 (j 11 (r v626) (r v647)) (j 11 (r v693) (r v694)))) z) (j 16 (j 6 (j 11 (j 20 (r v695) (r v696)) (j 20 (r v700) (r v705))) (j 11 (j 20 (r v706) (r v707)) (j 20 (r v736) (r v790)))) (j 20 (j 6 (j 11 (r v791) (r v824)) (j 11 (r v825) (r v832))) (j 6 (j 11 (r v833) (r v871)) (j 11 (r v888) o))))) (by decide +kernel)
private theorem v890 : ¬P 516169996 3281026 :=
  win 130 (j 8 z (j 2 z o)) (by decide +kernel)
private theorem v891 : P 516170124 3280962 :=
  lose (j 12 (j 6 (j 17 (j 1 (j 21 (j 20 z (r v417)) (j 20 (r v418) (r v419))) (j 21 (j 20 z (r v420)) (j 20 (r v421) (r v422)))) (j 21 (j 20 z (j 1 (r v435) (r v436))) (j 1 (j 20 (r v442) (r v501)) (j 20 (r v443) (r v503))))) z) (j 17 (j 1 (j 6 (j 21 (j 20 z (r v423)) (j 20 (r v424) (r v425))) (j 21 (j 20 z (r v426)) (j 20 (r v427) (r v428)))) (j 6 (j 21 (j 20 z (r v429)) (j 20 (r v430) (r v431))) (j 21 (j 20 z (r v432)) (j 20 (r v433) (r v434))))) (j 21 (j 20 z (j 1 (j 6 (r v437) (r v438)) (j 6 (r v439) (r v440)))) (j 1 (j 6 (j 20 (r v444) (r v526)) (j 20 (r v446) (r v527))) (j 6 (j 20 (r v449) (r v890)) (j 20 (r v469) o)))))) (by decide +kernel)
private theorem v892 : ¬P 16550723848 72622212 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v893 : ¬P 16550985992 72491140 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v894 : ¬P 16550723852 72622210 :=
  win 8322 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v895 : ¬P 16550985996 72491138 :=
  win 130 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v896 : ¬P 16550732040 72618116 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v897 : ¬P 16550994184 72487044 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v898 : ¬P 16550732168 72618052 :=
  win 4164 (j 3 z (j 7 z (j 13 z o))) (by decide +kernel)
private theorem v899 : ¬P 16550994312 72486980 :=
  win 4164 (j 13 z (j 3 z (j 7 z o))) (by decide +kernel)
private theorem v900 : ¬P 16550732044 72618114 :=
  win 130 (j 8 z (j 2 z o)) (by decide +kernel)
private theorem v901 : ¬P 16550994188 72487042 :=
  win 130 (j 8 z (j 2 z o)) (by decide +kernel)
private theorem v902 : ¬P 15300821256 1283465348 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v903 : ¬P 15300821260 1283465346 :=
  win 8322 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v904 : ¬P 15435038984 1153441924 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v905 : ¬P 15443427592 1145315460 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v906 : ¬P 15435038988 1153441922 :=
  win 8322 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v907 : ¬P 15443427596 1145315458 :=
  win 8322 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v908 : ¬P 15300821384 1283469380 :=
  win 4164 (j 3 z (j 7 z o)) (by decide +kernel)
private theorem v909 : ¬P 15435039112 1153445956 :=
  win 4164 (j 3 z (j 7 z o)) (by decide +kernel)
private theorem v910 : ¬P 15300821388 1283469378 :=
  win 142606336 (j 32 z (j 28 z o)) (by decide +kernel)
private theorem v911 : ¬P 15435039116 1153445954 :=
  win 8194 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v912 : ¬P 15300829452 1283723394 :=
  win 142606336 (j 32 z (j 28 z o)) (by decide +kernel)
private theorem v913 : ¬P 15300829580 1283723330 :=
  win 142606336 (j 32 z (j 28 z o)) (by decide +kernel)
private theorem v914 : ¬P 15443435788 1145311362 :=
  win 130 (j 8 z (j 2 z o)) (by decide +kernel)
private theorem v915 : ¬P 8858370312 4437581956 :=
  win 142614656 (j 8 z (j 28 z o)) (by decide +kernel)
private theorem v916 : ¬P 8858370316 4437581954 :=
  win 142614658 (j 2 z (j 8 z (j 28 z o))) (by decide +kernel)
private theorem v917 : ¬P 8992588040 4374667396 :=
  win 4366278784 (j 8 z (j 27 z (j 33 z o))) (by decide +kernel)
private theorem v918 : ¬P 8866758920 4433649796 :=
  win 4299432064 (j 8 z (j 23 z (j 33 z o))) (by decide +kernel)
private theorem v919 : ¬P 9000976648 4366540932 :=
  win 4366540928 (j 8 z (j 23 z (j 27 z (j 33 z o)))) (by decide +kernel)
private theorem v920 : ¬P 8992588044 4374667394 :=
  win 4366278786 (j 2 z (j 8 z (j 27 z (j 33 z o)))) (by decide +kernel)
private theorem v921 : ¬P 8866758924 4433649794 :=
  win 4299432066 (j 2 z (j 8 z (j 23 z (j 33 z o)))) (by decide +kernel)
private theorem v922 : ¬P 9000976652 4366540930 :=
  win 4366540930 (j 2 z (j 8 z (j 23 z (j 27 z (j 33 z o))))) (by decide +kernel)
private theorem v923 : ¬P 8858370440 4437585988 :=
  win 142610500 (j 3 z (j 7 z (j 28 z o))) (by decide +kernel)
private theorem v924 : ¬P 8992588168 4374671428 :=
  win 4366274628 (j 3 z (j 7 z (j 27 z (j 33 z o)))) (by decide +kernel)
private theorem v925 : ¬P 8858370444 4437585986 :=
  win 142606336 (j 28 z o) (by decide +kernel)
private theorem v926 : ¬P 8992588172 4374671426 :=
  win 4366270464 (j 27 z (j 33 z o)) (by decide +kernel)
private theorem v927 : ¬P 8858378508 4437840002 :=
  win 142606336 (j 28 z o) (by decide +kernel)
private theorem v928 : ¬P 8858378636 4437839938 :=
  win 142606336 (j 28 z o) (by decide +kernel)
private theorem v929 : ¬P 8866767116 4433645698 :=
  win 134217728 (j 28 z o) (by decide +kernel)
private theorem v930 : ¬P 9000984844 4366536834 :=
  win 130 (j 8 z (j 2 z o)) (by decide +kernel)
private theorem v931 : ¬P 8866767244 4433645634 :=
  win 134217728 (j 28 z o) (by decide +kernel)
private theorem v932 : ¬P 9000984972 4366536770 :=
  win 4366270464 (j 23 z (j 27 z (j 33 z o))) (by decide +kernel)
private theorem v933 : ¬P 15443435916 1145311298 :=
  win 1073741824 (j 31 (j 12 (j 6 (j 22 (j 18 (j 26 (j 1 (r v915) (r v916)) z) z) (j 1 (j 18 (j 26 z (r v917)) (j 26 (r v918) (r v919))) (j 18 (j 26 z (r v920)) (j 26 (r v921) (r v922))))) z) (j 18 (j 6 z (j 1 (j 22 (j 26 (r v923) z) (j 26 z (r v924))) (j 22 (j 26 (r v925) z) (j 26 z (r v926))))) (j 22 (j 26 (j 1 (j 6 (r v761) (r v762)) (j 6 (r v927) (r v928))) z) (j 1 (j 6 (j 26 (r v763) (r v764)) (j 26 (r v765) (r v766))) (j 6 (j 26 (r v929) (r v930)) (j 26 (r v931) (r v932))))))) o) (by decide +kernel)
private theorem v934 : ¬P 16550732172 72618050 :=
  win 1048576 (j 25 (j 26 z (j 12 (j 6 (j 22 (j 18 (j 1 (r v902) (r v903)) z) (j 1 (j 18 (r v904) (r v905)) (j 18 (r v906) (r v907)))) z) (j 18 (j 6 z (j 1 (j 22 (r v908) (r v909)) (j 22 (r v910) (r v911)))) (j 22 (j 1 (j 6 (r v712) (r v715)) (j 6 (r v912) (r v913))) (j 1 (j 6 (r v738) (r v739)) (j 6 (r v914) (r v933))))))) o) (by decide +kernel)
private theorem v935 : ¬P 14227079432 2323652740 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v936 : ¬P 14227079560 2323656772 :=
  win 4164 (j 3 z (j 7 z o)) (by decide +kernel)
private theorem v937 : ¬P 14227079436 2323652738 :=
  win 8322 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v938 : ¬P 14227079564 2323656770 :=
  win 142606336 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem v939 : ¬P 16374563080 243277956 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v940 : ¬P 16408117512 210772100 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v941 : ¬P 16508780808 113254532 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v942 : ¬P 16542335240 80748676 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v943 : ¬P 16374563208 243281988 :=
  win 4164 (j 3 z (j 7 z o)) (by decide +kernel)
private theorem v944 : ¬P 16408117640 210776132 :=
  win 4164 (j 3 z (j 7 z o)) (by decide +kernel)
private theorem v945 : ¬P 16508780936 113258564 :=
  win 4164 (j 3 z (j 7 z o)) (by decide +kernel)
private theorem v946 : ¬P 16542335368 80752708 :=
  win 4164 (j 3 z (j 7 z o)) (by decide +kernel)
private theorem v947 : ¬P 16374563084 243277954 :=
  win 8322 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v948 : ¬P 16408117516 210772098 :=
  win 8322 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v949 : ¬P 16508780812 113254530 :=
  win 8322 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v950 : ¬P 16542335244 80748674 :=
  win 8322 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v951 : ¬P 16374563212 243281986 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem v952 : ¬P 16408117644 210776130 :=
  win 68157440 (j 31 z (j 25 z o)) (by decide +kernel)
private theorem v953 : ¬P 16508780940 113258562 :=
  win 8194 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v954 : ¬P 16542335372 80752706 :=
  win 8194 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v955 : ¬P 16550994316 72486978 :=
  win 131072 (j 18 (j 26 (j 22 (j 20 (j 1 (j 6 (j 12 (r v935) z) (j 12 z (r v936))) (j 6 (j 12 (r v937) z) (j 12 z (r v938)))) z) z) (j 1 (j 6 (j 12 (j 22 (j 20 (r v939) (r v940)) (j 20 (r v941) (r v942))) z) (j 12 z (j 22 (j 20 (r v943) (r v944)) (j 20 (r v945) (r v946))))) (j 6 (j 12 (j 22 (j 20 (r v947) (r v948)) (j 20 (r v949) (r v950))) z) (j 12 z (j 22 (j 20 (r v951) (r v952)) (j 20 (r v953) (r v954))))))) o) (by decide +kernel)
private theorem v956 : ¬P 16617832712 7610500 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v957 : ¬P 16618881288 6594692 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v958 : ¬P 16617832716 7610498 :=
  win 8322 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v959 : ¬P 16618881292 6594690 :=
  win 8322 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v960 : ¬P 16622289160 3285124 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v961 : ¬P 16623337736 2269316 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v962 : ¬P 16622289164 3285122 :=
  win 130 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v963 : ¬P 16623337740 2269314 :=
  win 130 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v964 : ¬P 16617840904 7606404 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v965 : ¬P 16618889480 6590596 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v966 : ¬P 16617841032 7606340 :=
  win 4164 (j 3 z (j 7 z (j 13 z o))) (by decide +kernel)
private theorem v967 : ¬P 16618889608 6590532 :=
  win 4164 (j 3 z (j 7 z (j 13 z o))) (by decide +kernel)
private theorem v968 : ¬P 16617840908 7606402 :=
  win 130 (j 8 z (j 2 z o)) (by decide +kernel)
private theorem v969 : ¬P 16618889484 6590594 :=
  win 130 (j 8 z (j 2 z o)) (by decide +kernel)
private theorem v970 : ¬P 14235468040 2319720580 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v971 : ¬P 14235468044 2319720578 :=
  win 8322 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v972 : ¬P 14227087628 2323910786 :=
  win 142606336 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem v973 : ¬P 14235476236 2319716482 :=
  win 130 (j 8 z (j 2 z o)) (by decide +kernel)
private theorem v974 : ¬P 14227087756 2323910722 :=
  win 142606336 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem v975 : ¬P 14235476364 2319716418 :=
  win 134217728 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem v976 : ¬P 16617841036 7606338 :=
  win 2097152 (j 26 (j 20 (j 12 (j 6 (j 1 (j 18 (j 22 (r v935) z) (j 22 z (r v970))) (j 18 (j 22 (r v937) z) (j 22 z (r v971)))) z) (j 18 (j 6 z (j 22 (j 1 (r v936) (r v938)) z)) (j 1 (j 6 (j 22 (r v711) (r v730)) (j 22 (r v714) (r v731))) (j 6 (j 22 (r v972) (r v973)) (j 22 (r v974) (r v975)))))) z) o) (by decide +kernel)
private theorem v977 : ¬P 11811160328 4664074372 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v978 : ¬P 11844714760 4631568516 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v979 : ¬P 11811160332 4664074370 :=
  win 8322 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v980 : ¬P 11844714764 4631568514 :=
  win 8322 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v981 : ¬P 11811168520 4664332420 :=
  win 266244 (j 3 z (j 13 z o)) (by decide +kernel)
private theorem v982 : ¬P 11844722952 4631826564 :=
  win 266244 (j 3 z (j 13 z o)) (by decide +kernel)
private theorem v983 : ¬P 11811160456 4664078404 :=
  win 4164 (j 3 z (j 7 z o)) (by decide +kernel)
private theorem v984 : ¬P 11844714888 4631572548 :=
  win 4164 (j 3 z (j 7 z o)) (by decide +kernel)
private theorem v985 : ¬P 11811168648 4664332356 :=
  win 266308 (j 3 z (j 7 z (j 13 z o))) (by decide +kernel)
private theorem v986 : ¬P 11844723080 4631826500 :=
  win 266308 (j 3 z (j 7 z (j 13 z o))) (by decide +kernel)
private theorem v987 : ¬P 11811168524 4664332418 :=
  win 33554432 (j 30 z o) (by decide +kernel)
private theorem v988 : ¬P 11844722956 4631826562 :=
  win 68157440 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem v989 : ¬P 11811160460 4664078402 :=
  win 33554432 (j 30 z o) (by decide +kernel)
private theorem v990 : ¬P 11844714892 4631572546 :=
  win 68157440 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem v991 : ¬P 11811168652 4664332354 :=
  win 33554432 (j 30 z o) (by decide +kernel)
private theorem v992 : ¬P 11844723084 4631826498 :=
  win 68157440 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem v993 : ¬P 16106127624 503324804 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v994 : ¬P 16139682056 470818948 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v995 : ¬P 16173236488 438313092 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v996 : ¬P 16206790920 405807236 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v997 : ¬P 16106127628 503324802 :=
  win 8322 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v998 : ¬P 16139682060 470818946 :=
  win 8322 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v999 : ¬P 16173236492 438313090 :=
  win 8322 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v1000 : ¬P 16206790924 405807234 :=
  win 8322 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v1001 : ¬P 16106135816 503582852 :=
  win 266244 (j 3 z (j 13 z o)) (by decide +kernel)
private theorem v1002 : ¬P 16139690248 471076996 :=
  win 266244 (j 3 z (j 13 z o)) (by decide +kernel)
private theorem v1003 : ¬P 16173244680 438571140 :=
  win 266244 (j 3 z (j 13 z o)) (by decide +kernel)
private theorem v1004 : ¬P 16206799112 406065284 :=
  win 266244 (j 3 z (j 13 z o)) (by decide +kernel)
private theorem v1005 : ¬P 16106127752 503328836 :=
  win 4164 (j 3 z (j 7 z o)) (by decide +kernel)
private theorem v1006 : ¬P 16139682184 470822980 :=
  win 4164 (j 3 z (j 7 z o)) (by decide +kernel)
private theorem v1007 : ¬P 16173236616 438317124 :=
  win 4164 (j 3 z (j 7 z o)) (by decide +kernel)
private theorem v1008 : ¬P 16206791048 405811268 :=
  win 4164 (j 3 z (j 7 z o)) (by decide +kernel)
private theorem v1009 : ¬P 16106135944 503582788 :=
  win 266308 (j 3 z (j 7 z (j 13 z o))) (by decide +kernel)
private theorem v1010 : ¬P 16139690376 471076932 :=
  win 266308 (j 3 z (j 7 z (j 13 z o))) (by decide +kernel)
private theorem v1011 : ¬P 16173244808 438571076 :=
  win 266308 (j 3 z (j 7 z (j 13 z o))) (by decide +kernel)
private theorem v1012 : ¬P 16206799240 406065220 :=
  win 266308 (j 3 z (j 7 z (j 13 z o))) (by decide +kernel)
private theorem v1013 : ¬P 16106135820 503582850 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem v1014 : ¬P 16139690252 471076994 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem v1015 : ¬P 16173244684 438571138 :=
  win 130 (j 8 z (j 2 z o)) (by decide +kernel)
private theorem v1016 : ¬P 16206799116 406065282 :=
  win 130 (j 8 z (j 2 z o)) (by decide +kernel)
private theorem v1017 : ¬P 16106127756 503328834 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem v1018 : ¬P 16139682188 470822978 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem v1019 : ¬P 16173236620 438317122 :=
  win 8194 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v1020 : ¬P 16206791052 405811266 :=
  win 8194 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v1021 : ¬P 16106135948 503582786 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem v1022 : ¬P 16139690380 471076930 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem v1023 : ¬P 16173244812 438571074 :=
  win 169869312 (j 32 z (j 26 z (j 30 z o))) (by decide +kernel)
private theorem v1024 : ¬P 3221225736 4395638916 :=
  win 4362084480 (j 8 z (j 31 z o)) (by decide +kernel)
private theorem v1025 : ¬P 3254780168 4363133060 :=
  win 4363133056 (j 8 z (j 25 z (j 31 z o))) (by decide +kernel)
private theorem v1026 : ¬P 3288334600 4464844932 :=
  win 169877632 (j 8 z (j 26 z (j 30 z o))) (by decide +kernel)
private theorem v1027 : ¬P 3321889032 4432339076 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v1028 : ¬P 3221225740 4395638914 :=
  win 4362084482 (j 2 z (j 8 z (j 31 z o))) (by decide +kernel)
private theorem v1029 : ¬P 3254780172 4363133058 :=
  win 4363133058 (j 2 z (j 8 z (j 25 z (j 31 z o)))) (by decide +kernel)
private theorem v1030 : ¬P 3288334604 4464844930 :=
  win 169877634 (j 2 z (j 8 z (j 26 z (j 30 z o)))) (by decide +kernel)
private theorem v1031 : ¬P 3321889036 4432339074 :=
  win 8322 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v1032 : ¬P 3221233928 4395896964 :=
  win 4362342404 (j 3 z (j 13 z (j 31 z o))) (by decide +kernel)
private theorem v1033 : ¬P 3254788360 4363391108 :=
  win 4363390980 (j 3 z (j 13 z (j 25 z (j 31 z o)))) (by decide +kernel)
private theorem v1034 : ¬P 3288342792 4465102980 :=
  win 170135556 (j 3 z (j 13 z (j 26 z (j 30 z o)))) (by decide +kernel)
private theorem v1035 : ¬P 3321897224 4432597124 :=
  win 266244 (j 3 z (j 13 z o)) (by decide +kernel)
private theorem v1036 : ¬P 3221225864 4395642948 :=
  win 4362080324 (j 3 z (j 7 z (j 31 z o))) (by decide +kernel)
private theorem v1037 : ¬P 3254780296 4363137092 :=
  win 4363128900 (j 3 z (j 7 z (j 25 z (j 31 z o)))) (by decide +kernel)
private theorem v1038 : ¬P 3288334728 4464848964 :=
  win 169873476 (j 3 z (j 7 z (j 26 z (j 30 z o)))) (by decide +kernel)
private theorem v1039 : ¬P 3321889160 4432343108 :=
  win 4164 (j 3 z (j 7 z o)) (by decide +kernel)
private theorem v1040 : ¬P 3221234056 4395896900 :=
  win 4362342468 (j 3 z (j 7 z (j 13 z (j 31 z o)))) (by decide +kernel)
private theorem v1041 : ¬P 3254788488 4363391044 :=
  win 4363391044 (j 3 z (j 7 z (j 13 z (j 25 z (j 31 z o))))) (by decide +kernel)
private theorem v1042 : ¬P 3288342920 4465102916 :=
  win 170135620 (j 3 z (j 7 z (j 13 z (j 26 z (j 30 z o))))) (by decide +kernel)
private theorem v1043 : ¬P 3321897352 4432597060 :=
  win 266308 (j 3 z (j 7 z (j 13 z o))) (by decide +kernel)
private theorem v1044 : ¬P 3221233932 4395896962 :=
  win 4362076160 (j 31 z o) (by decide +kernel)
private theorem v1045 : ¬P 3254788364 4363391106 :=
  win 4363124736 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem v1046 : ¬P 3288342796 4465102978 :=
  win 169869312 (j 26 z (j 30 z o)) (by decide +kernel)
private theorem v1047 : ¬P 3321897228 4432597122 :=
  win 4296015872 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem v1048 : ¬P 3221225868 4395642946 :=
  win 4362076160 (j 31 z o) (by decide +kernel)
private theorem v1049 : ¬P 3254780300 4363137090 :=
  win 4363124736 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem v1050 : ¬P 3288334732 4464848962 :=
  win 169869312 (j 26 z (j 30 z o)) (by decide +kernel)
private theorem v1051 : ¬P 3321889164 4432343106 :=
  win 4296015872 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem v1052 : ¬P 3221234060 4395896898 :=
  win 4362076160 (j 31 z o) (by decide +kernel)
private theorem v1053 : ¬P 3254788492 4363391042 :=
  win 4363124736 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem v1054 : ¬P 3288342924 4465102914 :=
  win 169869312 (j 26 z (j 30 z o)) (by decide +kernel)
private theorem v1055 : ¬P 3321897356 4432597058 :=
  win 4296015872 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem v1056 : ¬P 16206799244 406065218 :=
  win 268435456 (j 33 (j 12 (j 6 (j 18 (j 1 (j 21 (j 27 (j 20 (r v1024) (r v1025)) z) (j 27 z (j 20 (r v1026) (r v1027)))) (j 21 (j 27 (j 20 (r v1028) (r v1029)) z) (j 27 z (j 20 (r v1030) (r v1031))))) z) z) (j 1 (j 6 (j 18 z (j 21 (j 27 (j 20 (r v1032) (r v1033)) z) (j 27 z (j 20 (r v1034) (r v1035))))) (j 18 (j 21 (j 27 (j 20 (r v1036) (r v1037)) z) (j 27 z (j 20 (r v1038) (r v1039)))) (j 21 (j 27 (j 20 (r v1040) (r v1041)) z) (j 27 z (j 20 (r v1042) (r v1043)))))) (j 6 (j 18 z (j 21 (j 27 (j 20 (r v1044) (r v1045)) z) (j 27 z (j 20 (r v1046) (r v1047))))) (j 18 (j 21 (j 27 (j 20 (r v1048) (r v1049)) z) (j 27 z (j 20 (r v1050) (r v1051)))) (j 21 (j 27 (j 20 (r v1052) (r v1053)) z) (j 27 z (j 20 (r v1054) (r v1055)))))))) o) (by decide +kernel)
private theorem v1057 : ¬P 16441671944 178266244 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v1058 : ¬P 16441671948 178266242 :=
  win 8322 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v1059 : ¬P 16441680136 178524292 :=
  win 266244 (j 3 z (j 13 z o)) (by decide +kernel)
private theorem v1060 : ¬P 16441672072 178270276 :=
  win 4164 (j 3 z (j 7 z o)) (by decide +kernel)
private theorem v1061 : ¬P 16441680264 178524228 :=
  win 266308 (j 3 z (j 7 z (j 13 z o))) (by decide +kernel)
private theorem v1062 : ¬P 16374571276 243536002 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem v1063 : ¬P 16441680140 178524290 :=
  win 130 (j 8 z (j 2 z o)) (by decide +kernel)
private theorem v1064 : ¬P 16441672076 178270274 :=
  win 8194 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v1065 : ¬P 16374571404 243535938 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem v1066 : ¬P 16441680268 178524226 :=
  win 178257920 (j 32 z (j 28 z (j 26 z (j 30 z o)))) (by decide +kernel)
private theorem v1067 : ¬P 16618889612 6590530 :=
  win 4227072 (j 27 (j 23 (j 21 (j 12 (j 6 (j 18 (j 1 (j 20 (r v977) (r v978)) (j 20 (r v979) (r v980))) z) z) (j 1 (j 6 (j 18 z (j 20 (r v981) (r v982))) (j 18 (j 20 (r v983) (r v984)) (j 20 (r v985) (r v986)))) (j 6 (j 18 z (j 20 (r v987) (r v988))) (j 18 (j 20 (r v989) (r v990)) (j 20 (r v991) (r v992)))))) z) z) (j 23 (j 12 (j 6 (j 18 (j 1 (j 21 (j 20 (r v993) (r v994)) (j 20 (r v995) (r v996))) (j 21 (j 20 (r v997) (r v998)) (j 20 (r v999) (r v1000)))) z) z) (j 1 (j 6 (j 18 z (j 21 (j 20 (r v1001) (r v1002)) (j 20 (r v1003) (r v1004)))) (j 18 (j 21 (j 20 (r v1005) (r v1006)) (j 20 (r v1007) (r v1008))) (j 21 (j 20 (r v1009) (r v1010)) (j 20 (r v1011) (r v1012))))) (j 6 (j 18 z (j 21 (j 20 (r v1013) (r v1014)) (j 20 (r v1015) (r v1016)))) (j 18 (j 21 (j 20 (r v1017) (r v1018)) (j 20 (r v1019) (r v1020))) (j 21 (j 20 (r v1021) (r v1022)) (j 20 (r v1023) (r v1056))))))) (j 20 (j 12 (j 6 (j 18 (j 1 (j 21 (r v939) (r v1057)) (j 21 (r v947) (r v1058))) z) z) (j 1 (j 6 (j 18 z (j 21 (r v713) (r v1059))) (j 18 (j 21 (r v943) (r v1060)) (j 21 (r v716) (r v1061)))) (j 6 (j 18 z (j 21 (r v1062) (r v1063))) (j 18 (j 21 (r v951) (r v1064)) (j 21 (r v1065) (r v1066)))))) o))) (by decide +kernel)
private theorem v1068 : ¬P 16623345928 2265220 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v1069 : ¬P 16623346056 2265156 :=
  win 4164 (j 13 z (j 3 z (j 7 z o))) (by decide +kernel)
private theorem v1070 : ¬P 16622297356 3281026 :=
  win 130 (j 8 z (j 2 z o)) (by decide +kernel)
private theorem v1071 : ¬P 16623345932 2265218 :=
  win 130 (j 8 z (j 2 z o)) (by decide +kernel)
private theorem v1072 : ¬P 16408125704 211030148 :=
  win 266244 (j 3 z (j 13 z o)) (by decide +kernel)
private theorem v1073 : ¬P 16408125832 211030084 :=
  win 266308 (j 3 z (j 7 z (j 13 z o))) (by decide +kernel)
private theorem v1074 : ¬P 16408125708 211030146 :=
  win 68157440 (j 31 z (j 25 z o)) (by decide +kernel)
private theorem v1075 : ¬P 16408125836 211030082 :=
  win 68157440 (j 31 z (j 25 z o)) (by decide +kernel)
private theorem v1076 : ¬P 16622297484 3280962 :=
  win 2228224 (j 26 (j 20 (j 12 (j 6 (j 1 (j 18 (j 22 (r v935) z) (j 22 z (r v970))) (j 18 (j 22 (r v937) z) (j 22 z (r v971)))) z) (j 18 (j 6 z (j 22 (j 1 (r v936) (r v938)) z)) (j 1 (j 6 (j 22 (r v711) (r v730)) (j 22 (r v714) (r v731))) (j 6 (j 22 (r v972) (r v973)) (j 22 (r v974) (r v975)))))) z) (j 18 (j 1 (j 6 (j 12 (j 22 (j 20 (r v939) (r v940)) (j 20 (r v941) (r v942))) z) (j 12 z (j 22 (j 20 (r v943) (r v944)) (j 20 (r v945) (r v946))))) (j 6 (j 12 (j 22 (j 20 (r v947) (r v948)) (j 20 (r v949) (r v950))) z) (j 12 z (j 22 (j 20 (r v951) (r v952)) (j 20 (r v953) (r v954)))))) (j 22 (j 12 z (j 1 (j 6 (j 20 (r v713) (r v1072)) (j 20 (r v716) (r v1073))) (j 6 (j 20 (r v1062) (r v1074)) (j 20 (r v1065) (r v1075))))) o))) (by decide +kernel)
private theorem v1077 : P 16623346060 2265154 :=
  lose (j 21 (j 15 (j 12 (j 6 (j 1 (j 17 (r v892) (r v893)) (j 17 (r v894) (r v895))) z) (j 1 (j 6 (j 17 (r v896) (r v897)) (j 17 (r v898) (r v899))) (j 6 (j 17 (r v900) (r v901)) (j 17 (r v934) (r v955))))) z) (j 12 (j 6 (j 17 (j 1 (j 15 (r v956) (r v957)) (j 15 (r v958) (r v959))) (j 1 (j 15 (r v960) (r v961)) (j 15 (r v962) (r v963)))) z) (j 17 (j 1 (j 6 (j 15 (r v964) (r v965)) (j 15 (r v966) (r v967))) (j 6 (j 15 (r v968) (r v969)) (j 15 (r v976) (r v1067)))) (j 1 (j 6 (j 15 (r v696) (r v1068)) (j 15 (r v707) (r v1069))) (j 6 (j 15 (r v1070) (r v1071)) (j 15 (r v1076) o)))))) (by decide +kernel)
private theorem v1078 : ¬P 482607373 35791010 :=
  win 128 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v1079 : ¬P 516161805 3285154 :=
  win 128 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v1080 : ¬P 482615565 35786914 :=
  win 128 (j 8 z (j 2 z o)) (by decide +kernel)
private theorem v1081 : ¬P 516169997 3281058 :=
  win 128 (j 8 z (j 2 z o)) (by decide +kernel)
private theorem v1082 : ¬P 482607375 35791072 :=
  win 64 (j 1 z o) (by decide +kernel)
private theorem v1083 : ¬P 516161807 3285216 :=
  win 64 (j 1 z o) (by decide +kernel)
private theorem v1084 : ¬P 276824334 138682561 :=
  win 4456448 (j 23 z o) (by decide +kernel)
private theorem v1085 : ¬P 277086478 138551489 :=
  win 4194304 (j 23 z o) (by decide +kernel)
private theorem v1086 : ¬P 281280782 136454337 :=
  win 136445952 (j 18 z (j 22 z (j 28 z o))) (by decide +kernel)
private theorem v1087 : ¬P 276832654 138678337 :=
  win 134217728 (j 28 z o) (by decide +kernel)
private theorem v1088 : ¬P 277094798 138547265 :=
  win 4194304 (j 23 z o) (by decide +kernel)
private theorem v1089 : ¬P 281289102 136450113 :=
  win 136445952 (j 18 z (j 22 z (j 28 z o))) (by decide +kernel)
private theorem v1090 : ¬P 482615694 35786817 :=
  win 33554432 (j 26 (j 6 (j 0 (j 17 (j 21 (j 12 (r v452) (r v459)) z) (j 12 (j 21 (r v455) (r v456)) (j 21 (r v465) (r v466)))) z) (j 12 (j 0 z (j 17 (j 21 (r v1084) z) (j 21 (r v1085) (r v1086)))) (j 17 (j 21 (j 0 (r v460) (r v1087)) z) (j 0 (j 21 (r v467) (r v468)) (j 21 (r v1088) (r v1089)))))) o) (by decide +kernel)
private theorem v1091 : ¬P 516170126 3280961 :=
  win 1 (j 1 (j 12 (j 6 (j 17 (j 21 (j 20 z (r v417)) (j 20 (r v418) (r v419))) (j 21 (j 20 z (r v435)) (j 20 (r v442) (r v501)))) z) (j 17 (j 6 (j 21 (j 20 z (r v423)) (j 20 (r v424) (r v425))) (j 21 (j 20 z (r v426)) (j 20 (r v427) (r v428)))) (j 21 (j 20 z (j 6 (r v437) (r v438))) (j 6 (j 20 (r v444) (r v526)) (j 20 (r v446) (r v527)))))) o) (by decide +kernel)
private theorem v1092 : ¬P 276824333 138682530 :=
  win 4456448 (j 23 z o) (by decide +kernel)
private theorem v1093 : ¬P 276832525 138678434 :=
  win 134217728 (j 28 z o) (by decide +kernel)
private theorem v1094 : ¬P 277086477 138551458 :=
  win 4194304 (j 23 z o) (by decide +kernel)
private theorem v1095 : ¬P 281280781 136454306 :=
  win 136445952 (j 18 z (j 22 z (j 28 z o))) (by decide +kernel)
private theorem v1096 : ¬P 277094669 138547362 :=
  win 4194304 (j 23 z o) (by decide +kernel)
private theorem v1097 : ¬P 281288973 136450210 :=
  win 136445952 (j 18 z (j 22 z (j 28 z o))) (by decide +kernel)
private theorem v1098 : ¬P 276824335 138682592 :=
  win 4456448 (j 23 z o) (by decide +kernel)
private theorem v1099 : ¬P 277086479 138551520 :=
  win 4194304 (j 23 z o) (by decide +kernel)
private theorem v1100 : ¬P 281280783 136454368 :=
  win 64 (j 1 z o) (by decide +kernel)
private theorem v1101 : ¬P 276832655 138678368 :=
  win 134217728 (j 28 z o) (by decide +kernel)
private theorem v1102 : ¬P 277094799 138547296 :=
  win 4194304 (j 23 z o) (by decide +kernel)
private theorem v1103 : ¬P 281289103 136450144 :=
  win 136445952 (j 18 z (j 22 z (j 28 z o))) (by decide +kernel)
private theorem v1104 : ¬P 482615695 35786848 :=
  win 33554432 (j 26 (j 6 (j 5 z (j 17 (j 21 (j 12 (r v1092) (r v1093)) z) (j 12 (j 21 (r v1094) (r v1095)) (j 21 (r v1096) (r v1097))))) (j 12 (j 17 (j 21 (j 5 (r v1084) (r v1098)) z) (j 5 (j 21 (r v1085) (r v1086)) (j 21 (r v1099) (r v1100)))) (j 17 (j 21 (j 5 (r v1087) (r v1101)) z) (j 5 (j 21 (r v1088) (r v1089)) (j 21 (r v1102) (r v1103)))))) o) (by decide +kernel)
private theorem v1105 : P 516170127 3280992 :=
  lose (j 6 (j 5 z (j 17 (j 12 (j 21 (j 20 z (r v534)) (j 20 (r v535) (r v536))) (j 21 (j 20 z (r v537)) (j 20 (r v538) (r v539)))) (j 21 (j 20 z (j 12 (r v552) (r v553))) (j 12 (j 20 (r v1078) (r v1079)) (j 20 (r v1080) (r v1081)))))) (j 12 (j 17 (j 5 (j 21 (j 20 z (r v540)) (j 20 (r v541) (r v542))) (j 21 (j 20 z (r v543)) (j 20 (r v544) (r v545)))) (j 21 (j 20 z (j 5 (r v554) (r v555))) (j 5 (j 20 (r v566) (r v567)) (j 20 (r v1082) (r v1083))))) (j 17 (j 5 (j 21 (j 20 z (r v546)) (j 20 (r v547) (r v548))) (j 21 (j 20 z (r v549)) (j 20 (r v550) (r v551)))) (j 21 (j 20 z (j 5 (r v556) (r v557))) (j 5 (j 20 (r v1090) (r v1091)) (j 20 (r v1104) o)))))) (by decide +kernel)
private theorem v1106 : ¬P 16550723853 72622242 :=
  win 8320 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v1107 : ¬P 16550985997 72491170 :=
  win 128 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v1108 : ¬P 16550732045 72618146 :=
  win 128 (j 8 z (j 2 z o)) (by decide +kernel)
private theorem v1109 : ¬P 16550994189 72487074 :=
  win 128 (j 8 z (j 2 z o)) (by decide +kernel)
private theorem v1110 : ¬P 16550723854 72622273 :=
  win 8320 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v1111 : ¬P 16550985998 72491201 :=
  win 128 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v1112 : ¬P 16550723855 72622304 :=
  win 64 (j 1 z o) (by decide +kernel)
private theorem v1113 : ¬P 16550985999 72491232 :=
  win 64 (j 1 z o) (by decide +kernel)
private theorem v1114 : ¬P 16517169416 105128068 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v1115 : ¬P 16550732174 72618049 :=
  win 1 (j 1 (j 26 (j 20 (j 12 (j 6 (j 18 (j 22 (r v935) z) (j 22 z (r v970))) z) (j 18 (j 6 z (j 22 (r v936) z)) (j 6 (j 22 (r v711) (r v730)) (j 22 (r v714) (r v731))))) z) (j 12 (j 6 (j 22 (j 18 (j 20 (r v939) (r v940)) z) (j 18 (j 20 (r v941) (r v942)) (j 20 (r v1114) (r v892)))) z) (j 18 (j 6 z (j 22 (j 20 (r v943) (r v944)) (j 20 (r v945) (r v946)))) (j 22 (j 6 (j 20 (r v713) (r v1072)) (j 20 (r v716) (r v1073))) (j 6 (j 20 (r v828) (r v896)) (j 20 (r v830) (r v898))))))) o) (by decide +kernel)
private theorem v1116 : ¬P 16550994318 72486977 :=
  win 131073 (j 18 (j 26 (j 22 (j 20 (j 1 (j 6 (j 12 (r v935) z) (j 12 z (r v936))) (j 6 (j 12 (r v937) z) (j 12 z (r v938)))) z) z) (j 1 (j 6 (j 12 (j 22 (j 20 (r v939) (r v940)) (j 20 (r v941) (r v942))) z) (j 12 z (j 22 (j 20 (r v943) (r v944)) (j 20 (r v945) (r v946))))) (j 6 (j 12 (j 22 (j 20 (r v947) (r v948)) (j 20 (r v949) (r v950))) z) (j 12 z (j 22 (j 20 (r v951) (r v952)) (j 20 (r v953) (r v954))))))) (j 1 (j 26 (j 20 (j 12 (j 22 z (j 6 (r v970) z)) (j 6 (j 22 (r v711) (r v730)) (j 22 (r v714) (r v731)))) z) (j 12 (j 22 z (j 6 (j 20 (r v1114) (r v892)) z)) (j 22 (j 6 (j 20 (r v713) (r v1072)) (j 20 (r v716) (r v1073))) (j 6 (j 20 (r v828) (r v896)) (j 20 (r v830) (r v898)))))) o)) (by decide +kernel)
private theorem v1117 : ¬P 13958643724 2583691650 :=
  win 130 (j 2 z o) (by decide +kernel)
private theorem v1118 : ¬P 14227079180 2323644802 :=
  win 130 (j 2 z o) (by decide +kernel)
private theorem v1119 : ¬P 13958643980 2583699586 :=
  win 8322 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v1120 : ¬P 13958643852 2583695682 :=
  win 4416 (j 3 z (j 7 z o)) (by decide +kernel)
private theorem v1121 : ¬P 14227079308 2323648834 :=
  win 4416 (j 3 z (j 7 z o)) (by decide +kernel)
private theorem v1122 : ¬P 13958644108 2583703618 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem v1123 : ¬P 16106127372 503316866 :=
  win 130 (j 2 z o) (by decide +kernel)
private theorem v1124 : ¬P 16139681804 470811010 :=
  win 130 (j 2 z o) (by decide +kernel)
private theorem v1125 : ¬P 16240345100 373293442 :=
  win 130 (j 2 z o) (by decide +kernel)
private theorem v1126 : ¬P 16273899532 340787586 :=
  win 130 (j 2 z o) (by decide +kernel)
private theorem v1127 : ¬P 16374562828 243270018 :=
  win 130 (j 2 z o) (by decide +kernel)
private theorem v1128 : ¬P 16408117260 210764162 :=
  win 130 (j 2 z o) (by decide +kernel)
private theorem v1129 : ¬P 16508780556 113246594 :=
  win 130 (j 2 z o) (by decide +kernel)
private theorem v1130 : ¬P 16542334988 80740738 :=
  win 130 (j 2 z o) (by decide +kernel)
private theorem v1131 : ¬P 16240345356 373301378 :=
  win 8322 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v1132 : ¬P 16273899788 340795522 :=
  win 8322 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v1133 : ¬P 16106127500 503320898 :=
  win 4416 (j 3 z (j 7 z o)) (by decide +kernel)
private theorem v1134 : ¬P 16139681932 470815042 :=
  win 4416 (j 3 z (j 7 z o)) (by decide +kernel)
private theorem v1135 : ¬P 16240345228 373297474 :=
  win 4416 (j 3 z (j 7 z o)) (by decide +kernel)
private theorem v1136 : ¬P 16273899660 340791618 :=
  win 4416 (j 3 z (j 7 z o)) (by decide +kernel)
private theorem v1137 : ¬P 16374562956 243274050 :=
  win 4416 (j 3 z (j 7 z o)) (by decide +kernel)
private theorem v1138 : ¬P 16408117388 210768194 :=
  win 4416 (j 3 z (j 7 z o)) (by decide +kernel)
private theorem v1139 : ¬P 16508780684 113250626 :=
  win 4416 (j 3 z (j 7 z o)) (by decide +kernel)
private theorem v1140 : ¬P 16542335116 80744770 :=
  win 4416 (j 3 z (j 7 z o)) (by decide +kernel)
private theorem v1141 : ¬P 16240345484 373305410 :=
  win 8194 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v1142 : ¬P 16273899916 340799554 :=
  win 8194 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v1143 : ¬P 13958643726 2583691713 :=
  win 321 (j 3 z (j 1 z o)) (by decide +kernel)
private theorem v1144 : ¬P 14227079182 2323644865 :=
  win 321 (j 3 z (j 1 z o)) (by decide +kernel)
private theorem v1145 : ¬P 13958643854 2583695681 :=
  win 4417 (j 3 z (j 1 z (j 7 z o))) (by decide +kernel)
private theorem v1146 : ¬P 14227079310 2323648833 :=
  win 4417 (j 3 z (j 1 z (j 7 z o))) (by decide +kernel)
private theorem v1147 : ¬P 16106127374 503316929 :=
  win 321 (j 3 z (j 1 z o)) (by decide +kernel)
private theorem v1148 : ¬P 16139681806 470811073 :=
  win 321 (j 3 z (j 1 z o)) (by decide +kernel)
private theorem v1149 : ¬P 16240345102 373293505 :=
  win 321 (j 3 z (j 1 z o)) (by decide +kernel)
private theorem v1150 : ¬P 16273899534 340787649 :=
  win 321 (j 3 z (j 1 z o)) (by decide +kernel)
private theorem v1151 : ¬P 16374562830 243270081 :=
  win 321 (j 3 z (j 1 z o)) (by decide +kernel)
private theorem v1152 : ¬P 16408117262 210764225 :=
  win 321 (j 3 z (j 1 z o)) (by decide +kernel)
private theorem v1153 : ¬P 16508780558 113246657 :=
  win 321 (j 3 z (j 1 z o)) (by decide +kernel)
private theorem v1154 : ¬P 16542334990 80740801 :=
  win 321 (j 3 z (j 1 z o)) (by decide +kernel)
private theorem v1155 : ¬P 16106127502 503320897 :=
  win 4417 (j 3 z (j 1 z (j 7 z o))) (by decide +kernel)
private theorem v1156 : ¬P 16139681934 470815041 :=
  win 4417 (j 3 z (j 1 z (j 7 z o))) (by decide +kernel)
private theorem v1157 : ¬P 16240345230 373297473 :=
  win 4417 (j 3 z (j 1 z (j 7 z o))) (by decide +kernel)
private theorem v1158 : ¬P 16273899662 340791617 :=
  win 4417 (j 3 z (j 1 z (j 7 z o))) (by decide +kernel)
private theorem v1159 : ¬P 16374562958 243274049 :=
  win 4417 (j 3 z (j 1 z (j 7 z o))) (by decide +kernel)
private theorem v1160 : ¬P 16408117390 210768193 :=
  win 4417 (j 3 z (j 1 z (j 7 z o))) (by decide +kernel)
private theorem v1161 : ¬P 16508780686 113250625 :=
  win 4417 (j 3 z (j 1 z (j 7 z o))) (by decide +kernel)
private theorem v1162 : ¬P 16542335118 80744769 :=
  win 4417 (j 3 z (j 1 z (j 7 z o))) (by decide +kernel)
private theorem v1163 : ¬P 13958643982 2583699649 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem v1164 : ¬P 13958644110 2583703617 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem v1165 : ¬P 16106127630 503324865 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem v1166 : ¬P 16139682062 470819009 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem v1167 : ¬P 16240345358 373301441 :=
  win 8320 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v1168 : ¬P 16273899790 340795585 :=
  win 8320 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v1169 : ¬P 16106127758 503328833 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem v1170 : ¬P 16139682190 470822977 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem v1171 : ¬P 16240345486 373305409 :=
  win 339738624 (j 31 z (j 27 z (j 33 z o))) (by decide +kernel)
private theorem v1172 : ¬P 16273899918 340799553 :=
  win 340787200 (j 31 z (j 27 z (j 25 z (j 33 z o)))) (by decide +kernel)
private theorem v1173 : ¬P 16550732175 72618080 :=
  win 262176 (j 0 (j 26 (j 22 (j 20 (j 6 (j 12 (j 13 (j 23 (r v1117) (r v1118)) (j 23 (r v1119) (r v937))) z) (j 12 z (j 13 (j 23 (r v1120) (r v1121)) (j 23 (r v1122) (r v938))))) z) z) (j 6 (j 12 (j 13 (j 23 (j 22 (j 20 (r v1123) (r v1124)) (j 20 (r v1125) (r v1126))) (j 22 (j 20 (r v1127) (r v1128)) (j 20 (r v1129) (r v1130)))) (j 23 (j 22 (j 20 (r v997) (r v998)) (j 20 (r v1131) (r v1132))) (j 22 (j 20 (r v947) (r v948)) (j 20 (r v949) (r v950))))) z) (j 12 z (j 13 (j 23 (j 22 (j 20 (r v1133) (r v1134)) (j 20 (r v1135) (r v1136))) (j 22 (j 20 (r v1137) (r v1138)) (j 20 (r v1139) (r v1140)))) (j 23 (j 22 (j 20 (r v1017) (r v1018)) (j 20 (r v1141) (r v1142))) (j 22 (j 20 (r v951) (r v952)) (j 20 (r v953) (r v954)))))))) (j 13 (j 6 z (j 26 (j 22 (j 20 (j 12 (j 23 (r v1143) (r v1144)) (j 23 (r v1145) (r v1146))) z) z) (j 12 (j 23 (j 22 (j 20 (r v1147) (r v1148)) (j 20 (r v1149) (r v1150))) (j 22 (j 20 (r v1151) (r v1152)) (j 20 (r v1153) (r v1154)))) (j 23 (j 22 (j 20 (r v1155) (r v1156)) (j 20 (r v1157) (r v1158))) (j 22 (j 20 (r v1159) (r v1160)) (j 20 (r v1161) (r v1162))))))) (j 23 (j 6 z (j 26 (j 22 (j 20 (j 12 (r v1163) (r v1164)) z) z) (j 12 (j 22 (j 20 (r v1165) (r v1166)) (j 20 (r v1167) (r v1168))) (j 22 (j 20 (r v1169) (r v1170)) (j 20 (r v1171) (r v1172)))))) o))) (by decide +kernel)
private theorem v1174 : ¬P 15301083405 1283596450 :=
  win 134217728 (j 32 z (j 28 z o)) (by decide +kernel)
private theorem v1175 : ¬P 15300829453 1283723426 :=
  win 142606336 (j 32 z (j 28 z o)) (by decide +kernel)
private theorem v1176 : ¬P 15301091597 1283592354 :=
  win 4096 (j 13 z o) (by decide +kernel)
private theorem v1177 : ¬P 15443427597 1145315490 :=
  win 8320 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v1178 : ¬P 15443689741 1145184418 :=
  win 128 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v1179 : ¬P 15443435789 1145311394 :=
  win 128 (j 8 z (j 2 z o)) (by decide +kernel)
private theorem v1180 : ¬P 15443697933 1145180322 :=
  win 128 (j 8 z (j 2 z o)) (by decide +kernel)
private theorem v1181 : ¬P 15301083406 1283596481 :=
  win 134217728 (j 32 z (j 28 z o)) (by decide +kernel)
private theorem v1182 : ¬P 15301083407 1283596512 :=
  win 64 (j 1 z o) (by decide +kernel)
private theorem v1183 : ¬P 15443427598 1145315521 :=
  win 8320 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v1184 : ¬P 15443689742 1145184449 :=
  win 128 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v1185 : ¬P 15443427599 1145315552 :=
  win 64 (j 1 z o) (by decide +kernel)
private theorem v1186 : ¬P 15443689743 1145184480 :=
  win 64 (j 1 z o) (by decide +kernel)
private theorem v1187 : ¬P 15300829582 1283723329 :=
  win 142606336 (j 32 z (j 28 z o)) (by decide +kernel)
private theorem v1188 : ¬P 15301091726 1283592257 :=
  win 134217728 (j 32 z (j 28 z o)) (by decide +kernel)
private theorem v1189 : ¬P 15300829583 1283723360 :=
  win 142606336 (j 32 z (j 28 z o)) (by decide +kernel)
private theorem v1190 : ¬P 15301091727 1283592288 :=
  win 134217728 (j 32 z (j 28 z o)) (by decide +kernel)
private theorem v1191 : ¬P 8858370318 4437582017 :=
  win 142606336 (j 28 z o) (by decide +kernel)
private theorem v1192 : ¬P 8992588046 4374667457 :=
  win 4366270464 (j 27 z (j 33 z o)) (by decide +kernel)
private theorem v1193 : ¬P 8866758926 4433649857 :=
  win 4299423744 (j 23 z (j 33 z o)) (by decide +kernel)
private theorem v1194 : ¬P 9000976654 4366540993 :=
  win 4366532608 (j 23 z (j 27 z (j 33 z o))) (by decide +kernel)
private theorem v1195 : ¬P 8858370446 4437585985 :=
  win 142606336 (j 28 z o) (by decide +kernel)
private theorem v1196 : ¬P 8992588174 4374671425 :=
  win 4366270464 (j 27 z (j 33 z o)) (by decide +kernel)
private theorem v1197 : ¬P 8858378638 4437839937 :=
  win 142606336 (j 28 z o) (by decide +kernel)
private theorem v1198 : ¬P 8866767246 4433645633 :=
  win 134217728 (j 28 z o) (by decide +kernel)
private theorem v1199 : ¬P 9000984974 4366536769 :=
  win 4366270464 (j 23 z (j 27 z (j 33 z o))) (by decide +kernel)
private theorem v1200 : ¬P 15443435918 1145311297 :=
  win 1073741824 (j 31 (j 6 (j 0 (j 18 (j 12 (j 22 (j 26 (r v916) z) (j 26 z (r v920))) z) (j 22 (j 12 z (j 26 (r v927) z)) (j 12 (j 26 (r v921) (r v922)) (j 26 (r v929) (r v930))))) z) (j 12 (j 0 z (j 22 (j 18 (j 26 (r v1191) z) z) (j 18 (j 26 z (r v1192)) (j 26 (r v1193) (r v1194))))) (j 18 (j 0 (j 22 (j 26 (r v925) z) (j 26 z (r v926))) (j 22 (j 26 (r v1195) z) (j 26 z (r v1196)))) (j 22 (j 26 (j 0 (r v928) (r v1197)) z) (j 0 (j 26 (r v931) (r v932)) (j 26 (r v1198) (r v1199))))))) o) (by decide +kernel)
private theorem v1201 : ¬P 13153337608 2290098308 :=
  win 2290098304 (j 8 z (j 28 z (j 32 z o))) (by decide +kernel)
private theorem v1202 : ¬P 13287555336 2227183748 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v1203 : ¬P 13153337736 2290102340 :=
  win 2290094148 (j 3 z (j 7 z (j 28 z (j 32 z o)))) (by decide +kernel)
private theorem v1204 : ¬P 13287555464 2227187780 :=
  win 4164 (j 3 z (j 7 z o)) (by decide +kernel)
private theorem v1205 : ¬P 13153337612 2290098306 :=
  win 2290098306 (j 2 z (j 8 z (j 28 z (j 32 z o)))) (by decide +kernel)
private theorem v1206 : ¬P 13287555340 2227183746 :=
  win 8322 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v1207 : ¬P 13153337740 2290102338 :=
  win 2290089984 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem v1208 : ¬P 13287555468 2227187778 :=
  win 2155872256 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem v1209 : ¬P 13161726216 2286166148 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v1210 : ¬P 13295943944 2219057284 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v1211 : ¬P 13161734408 2286162052 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v1212 : ¬P 13295952136 2219053188 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v1213 : ¬P 13161734536 2286161988 :=
  win 2281701376 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem v1214 : ¬P 13295952264 2219053124 :=
  win 4164 (j 3 z (j 7 z (j 13 z o))) (by decide +kernel)
private theorem v1215 : ¬P 15443698062 1145180225 :=
  win 1073872897 (j 18 (j 1 (j 6 (j 12 (j 22 (j 26 (j 31 (r v915) (r v1201)) z) (j 26 z (j 31 (r v917) (r v1202)))) z) (j 12 z (j 22 (j 26 (j 31 (r v923) (r v1203)) z) (j 26 z (j 31 (r v924) (r v1204)))))) (j 6 (j 12 (j 22 (j 26 (j 31 (r v916) (r v1205)) z) (j 26 z (j 31 (r v920) (r v1206)))) z) (j 12 z (j 22 (j 26 (j 31 (r v925) (r v1207)) z) (j 26 z (j 31 (r v926) (r v1208))))))) (j 1 (j 12 (j 22 z (j 6 (j 26 (j 31 (r v918) (r v1209)) (j 31 (r v919) (r v1210))) z)) (j 22 (j 26 (j 6 (j 31 (r v761) (r v783)) (j 31 (r v762) (r v784))) z) (j 6 (j 26 (j 31 (r v763) (r v1211)) (j 31 (r v764) (r v1212))) (j 26 (j 31 (r v765) (r v1213)) (j 31 (r v766) (r v1214)))))) (j 31 (j 12 (j 22 z (j 6 (j 26 (r v921) (r v922)) z)) (j 22 (j 26 (j 6 (r v927) (r v928)) z) (j 6 (j 26 (r v929) (r v930)) (j 26 (r v931) (r v932))))) o))) (by decide +kernel)
private theorem v1216 : ¬P 8858370317 4437581986 :=
  win 142606336 (j 28 z o) (by decide +kernel)
private theorem v1217 : ¬P 8992588045 4374667426 :=
  win 4366270464 (j 27 z (j 33 z o)) (by decide +kernel)
private theorem v1218 : ¬P 8858378509 4437840034 :=
  win 142606336 (j 28 z o) (by decide +kernel)
private theorem v1219 : ¬P 8866758925 4433649826 :=
  win 4299423744 (j 23 z (j 33 z o)) (by decide +kernel)
private theorem v1220 : ¬P 9000976653 4366540962 :=
  win 4366532608 (j 23 z (j 27 z (j 33 z o))) (by decide +kernel)
private theorem v1221 : ¬P 8866767117 4433645730 :=
  win 134217728 (j 28 z o) (by decide +kernel)
private theorem v1222 : ¬P 9000984845 4366536866 :=
  win 4366270464 (j 23 z (j 27 z (j 33 z o))) (by decide +kernel)
private theorem v1223 : ¬P 8858370319 4437582048 :=
  win 142606336 (j 28 z o) (by decide +kernel)
private theorem v1224 : ¬P 8992588047 4374667488 :=
  win 4366270464 (j 27 z (j 33 z o)) (by decide +kernel)
private theorem v1225 : ¬P 8866758927 4433649888 :=
  win 4299423744 (j 23 z (j 33 z o)) (by decide +kernel)
private theorem v1226 : ¬P 9000976655 4366541024 :=
  win 4366532608 (j 23 z (j 27 z (j 33 z o))) (by decide +kernel)
private theorem v1227 : ¬P 8858370447 4437586016 :=
  win 142606336 (j 28 z o) (by decide +kernel)
private theorem v1228 : ¬P 8992588175 4374671456 :=
  win 4366270464 (j 27 z (j 33 z o)) (by decide +kernel)
private theorem v1229 : ¬P 8858378639 4437839968 :=
  win 142606336 (j 28 z o) (by decide +kernel)
private theorem v1230 : ¬P 8866767247 4433645664 :=
  win 134217728 (j 28 z o) (by decide +kernel)
private theorem v1231 : ¬P 9000984975 4366536800 :=
  win 4366270464 (j 23 z (j 27 z (j 33 z o))) (by decide +kernel)
private theorem v1232 : ¬P 15443435919 1145311328 :=
  win 1073741824 (j 31 (j 6 (j 5 z (j 18 (j 12 (j 22 (j 26 (r v1216) z) (j 26 z (r v1217))) z) (j 22 (j 12 z (j 26 (r v1218) z)) (j 12 (j 26 (r v1219) (r v1220)) (j 26 (r v1221) (r v1222)))))) (j 12 (j 22 (j 18 (j 26 (j 5 (r v1191) (r v1223)) z) z) (j 5 (j 18 (j 26 z (r v1192)) (j 26 (r v1193) (r v1194))) (j 18 (j 26 z (r v1224)) (j 26 (r v1225) (r v1226))))) (j 18 (j 5 (j 22 (j 26 (r v1195) z) (j 26 z (r v1196))) (j 22 (j 26 (r v1227) z) (j 26 z (r v1228)))) (j 22 (j 26 (j 5 (r v1197) (r v1229)) z) (j 5 (j 26 (r v1198) (r v1199)) (j 26 (r v1230) (r v1231))))))) o) (by decide +kernel)
private theorem v1233 : ¬P 13153337613 2290098338 :=
  win 2290089984 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem v1234 : ¬P 13287555341 2227183778 :=
  win 2155872256 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem v1235 : ¬P 13153337614 2290098369 :=
  win 2290089984 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem v1236 : ¬P 13287555342 2227183809 :=
  win 2155872256 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem v1237 : ¬P 13153337742 2290102337 :=
  win 2290089984 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem v1238 : ¬P 13287555470 2227187777 :=
  win 2155872256 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem v1239 : ¬P 13153337615 2290098400 :=
  win 2290089984 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem v1240 : ¬P 13287555343 2227183840 :=
  win 64 (j 1 z o) (by decide +kernel)
private theorem v1241 : ¬P 13153337743 2290102368 :=
  win 2290089984 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem v1242 : ¬P 13287555471 2227187808 :=
  win 2155872256 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem v1243 : ¬P 15443698063 1145180256 :=
  win 1073872896 (j 18 (j 6 (j 5 z (j 12 (j 22 (j 26 (j 31 (r v1216) (r v1233)) z) (j 26 z (j 31 (r v1217) (r v1234)))) z)) (j 5 (j 12 (j 22 (j 26 (j 31 (r v1191) (r v1235)) z) (j 26 z (j 31 (r v1192) (r v1236)))) (j 22 (j 26 (j 31 (r v1195) (r v1237)) z) (j 26 z (j 31 (r v1196) (r v1238))))) (j 12 (j 22 (j 26 (j 31 (r v1223) (r v1239)) z) (j 26 z (j 31 (r v1224) (r v1240)))) (j 22 (j 26 (j 31 (r v1227) (r v1241)) z) (j 26 z (j 31 (r v1228) (r v1242))))))) (j 31 (j 6 (j 5 z (j 22 (j 12 z (j 26 (r v1218) z)) (j 12 (j 26 (r v1219) (r v1220)) (j 26 (r v1221) (r v1222))))) (j 12 (j 22 z (j 5 (j 26 (r v1193) (r v1194)) (j 26 (r v1225) (r v1226)))) (j 22 (j 26 (j 5 (r v1197) (r v1229)) z) (j 5 (j 26 (r v1198) (r v1199)) (j 26 (r v1230) (r v1231)))))) o)) (by decide +kernel)
private theorem v1244 : ¬P 16550994319 72487008 :=
  win 1048576 (j 25 (j 26 z (j 6 (j 5 z (j 22 (j 12 (j 17 z (r v1174)) (j 17 (r v1175) (r v1176))) (j 12 (j 17 (r v1177) (r v1178)) (j 17 (r v1179) (r v1180))))) (j 12 (j 22 (j 17 z (j 5 (r v1181) (r v1182))) (j 5 (j 17 (r v1183) (r v1184)) (j 17 (r v1185) (r v1186)))) (j 22 (j 5 (j 17 (r v1187) (r v1188)) (j 17 (r v1189) (r v1190))) (j 5 (j 17 (r v1200) (r v1215)) (j 17 (r v1232) (r v1243))))))) o) (by decide +kernel)
private theorem v1245 : ¬P 16617832717 7610530 :=
  win 8320 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v1246 : ¬P 16618881293 6594722 :=
  win 8320 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v1247 : ¬P 16617840909 7606434 :=
  win 128 (j 8 z (j 2 z o)) (by decide +kernel)
private theorem v1248 : ¬P 16618889485 6590626 :=
  win 128 (j 8 z (j 2 z o)) (by decide +kernel)
private theorem v1249 : ¬P 16622289165 3285154 :=
  win 128 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v1250 : ¬P 16623337741 2269346 :=
  win 128 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v1251 : ¬P 16622297357 3281058 :=
  win 128 (j 8 z (j 2 z o)) (by decide +kernel)
private theorem v1252 : ¬P 16623345933 2265250 :=
  win 128 (j 8 z (j 2 z o)) (by decide +kernel)
private theorem v1253 : ¬P 16617832718 7610561 :=
  win 8320 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v1254 : ¬P 16618881294 6594753 :=
  win 8320 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v1255 : ¬P 16617832719 7610592 :=
  win 64 (j 1 z o) (by decide +kernel)
private theorem v1256 : ¬P 16618881295 6594784 :=
  win 64 (j 1 z o) (by decide +kernel)
private theorem v1257 : ¬P 16622289166 3285185 :=
  win 128 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v1258 : ¬P 16623337742 2269377 :=
  win 128 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v1259 : ¬P 16622289167 3285216 :=
  win 64 (j 1 z o) (by decide +kernel)
private theorem v1260 : ¬P 16623337743 2269408 :=
  win 64 (j 1 z o) (by decide +kernel)
private theorem v1261 : ¬P 14227079438 2323652801 :=
  win 142606336 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem v1262 : ¬P 14235468046 2319720641 :=
  win 8320 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v1263 : ¬P 14227079566 2323656769 :=
  win 142606336 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem v1264 : ¬P 14227087758 2323910721 :=
  win 142606336 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem v1265 : ¬P 14235476366 2319716417 :=
  win 134217728 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem v1266 : ¬P 16617841038 7606337 :=
  win 2097152 (j 26 (j 20 (j 6 (j 0 (j 18 (j 12 (j 22 (r v937) z) z) (j 12 (j 22 z (r v971)) (j 22 (r v972) (r v973)))) z) (j 12 (j 0 z (j 18 (j 22 (r v1261) z) (j 22 z (r v1262)))) (j 18 (j 22 (j 0 (r v938) (r v1263)) z) (j 0 (j 22 (r v974) (r v975)) (j 22 (r v1264) (r v1265)))))) z) o) (by decide +kernel)
private theorem v1267 : ¬P 16475226376 145760388 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v1268 : ¬P 16476274952 144744580 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v1269 : ¬P 16609444104 15736964 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v1270 : ¬P 16610492680 14721156 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v1271 : ¬P 16475226504 145764420 :=
  win 4164 (j 3 z (j 7 z o)) (by decide +kernel)
private theorem v1272 : ¬P 16609444232 15740996 :=
  win 4164 (j 3 z (j 7 z o)) (by decide +kernel)
private theorem v1273 : ¬P 16476275080 144748612 :=
  win 4164 (j 3 z (j 7 z o)) (by decide +kernel)
private theorem v1274 : ¬P 16610492808 14725188 :=
  win 4164 (j 3 z (j 7 z o)) (by decide +kernel)
private theorem v1275 : ¬P 16475234568 146018436 :=
  win 266244 (j 3 z (j 13 z o)) (by decide +kernel)
private theorem v1276 : ¬P 16476283144 145002628 :=
  win 266244 (j 3 z (j 13 z o)) (by decide +kernel)
private theorem v1277 : ¬P 16475234696 146018372 :=
  win 266308 (j 3 z (j 7 z (j 13 z o))) (by decide +kernel)
private theorem v1278 : ¬P 16476283272 145002564 :=
  win 266308 (j 3 z (j 7 z (j 13 z o))) (by decide +kernel)
private theorem v1279 : ¬P 16618889614 6590529 :=
  win 1 (j 1 (j 12 (j 6 (j 22 (j 18 (j 21 (j 15 (r v940) z) (j 15 (r v1267) (r v1268))) z) (j 21 (j 15 (j 18 (r v942) (r v892)) z) (j 18 (j 15 (r v1269) (r v1270)) (j 15 (r v956) (r v957))))) z) (j 18 (j 6 z (j 21 (j 15 (j 22 (r v944) (r v946)) z) (j 15 (j 22 (r v1271) (r v1272)) (j 22 (r v1273) (r v1274))))) (j 22 (j 21 (j 15 (j 6 (r v1072) (r v1073)) z) (j 6 (j 15 (r v1275) (r v1276)) (j 15 (r v1277) (r v1278)))) (j 21 (j 15 (j 6 (r v896) (r v898)) z) (j 6 (j 15 (r v964) (r v965)) (j 15 (r v966) (r v967))))))) o) (by decide +kernel)
private theorem v1280 : ¬P 14227079437 2323652770 :=
  win 142606336 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem v1281 : ¬P 14235468045 2319720610 :=
  win 8320 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v1282 : ¬P 14227087629 2323910818 :=
  win 142606336 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem v1283 : ¬P 14235476237 2319716514 :=
  win 134217728 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem v1284 : ¬P 14227079439 2323652832 :=
  win 64 (j 1 z o) (by decide +kernel)
private theorem v1285 : ¬P 14235468047 2319720672 :=
  win 64 (j 1 z o) (by decide +kernel)
private theorem v1286 : ¬P 14227079567 2323656800 :=
  win 142606336 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem v1287 : ¬P 14227087759 2323910752 :=
  win 142606336 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem v1288 : ¬P 14235476367 2319716448 :=
  win 134217728 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem v1289 : ¬P 16617841039 7606368 :=
  win 2097152 (j 26 (j 20 (j 6 (j 5 z (j 18 (j 12 (j 22 (r v1280) z) z) (j 12 (j 22 z (r v1281)) (j 22 (r v1282) (r v1283))))) (j 12 (j 5 (j 18 (j 22 (r v1261) z) (j 22 z (r v1262))) (j 18 (j 22 (r v1284) z) (j 22 z (r v1285)))) (j 18 (j 22 (j 5 (r v1263) (r v1286)) z) (j 5 (j 22 (r v1264) (r v1265)) (j 22 (r v1287) (r v1288)))))) z) o) (by decide +kernel)
private theorem v1290 : ¬P 16374563086 243278017 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem v1291 : ¬P 16508780814 113254593 :=
  win 8320 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v1292 : ¬P 16374563214 243281985 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem v1293 : ¬P 12884901900 2550137218 :=
  win 2281701506 (j 2 z (j 32 z o)) (by decide +kernel)
private theorem v1294 : ¬P 13019119628 2487222658 :=
  win 339738754 (j 2 z (j 27 z (j 33 z o))) (by decide +kernel)
private theorem v1295 : ¬P 13153337356 2290090370 :=
  win 2290090114 (j 2 z (j 28 z (j 32 z o))) (by decide +kernel)
private theorem v1296 : ¬P 13287555084 2227175810 :=
  win 130 (j 2 z o) (by decide +kernel)
private theorem v1297 : ¬P 12884902156 2550145154 :=
  win 2281709698 (j 2 z (j 8 z (j 32 z o))) (by decide +kernel)
private theorem v1298 : ¬P 13019119884 2487230594 :=
  win 339746946 (j 2 z (j 8 z (j 27 z (j 33 z o)))) (by decide +kernel)
private theorem v1299 : ¬P 12884902028 2550141250 :=
  win 2281705792 (j 3 z (j 7 z (j 32 z o))) (by decide +kernel)
private theorem v1300 : ¬P 13019119756 2487226690 :=
  win 339743040 (j 3 z (j 7 z (j 27 z (j 33 z o)))) (by decide +kernel)
private theorem v1301 : ¬P 13153337484 2290094402 :=
  win 2290094400 (j 3 z (j 7 z (j 28 z (j 32 z o)))) (by decide +kernel)
private theorem v1302 : ¬P 13287555212 2227179842 :=
  win 4416 (j 3 z (j 7 z o)) (by decide +kernel)
private theorem v1303 : ¬P 12884902284 2550149186 :=
  win 2281701376 (j 32 z o) (by decide +kernel)
private theorem v1304 : ¬P 13019120012 2487234626 :=
  win 339738624 (j 27 z (j 33 z o)) (by decide +kernel)
private theorem v1305 : ¬P 12884901902 2550137281 :=
  win 2281701697 (j 3 z (j 1 z (j 32 z o))) (by decide +kernel)
private theorem v1306 : ¬P 13019119630 2487222721 :=
  win 339738945 (j 3 z (j 1 z (j 27 z (j 33 z o)))) (by decide +kernel)
private theorem v1307 : ¬P 13153337358 2290090433 :=
  win 2290090305 (j 3 z (j 1 z (j 28 z (j 32 z o)))) (by decide +kernel)
private theorem v1308 : ¬P 13287555086 2227175873 :=
  win 321 (j 3 z (j 1 z o)) (by decide +kernel)
private theorem v1309 : ¬P 12884902030 2550141249 :=
  win 2281705793 (j 3 z (j 1 z (j 7 z (j 32 z o)))) (by decide +kernel)
private theorem v1310 : ¬P 13019119758 2487226689 :=
  win 339743041 (j 3 z (j 1 z (j 7 z (j 27 z (j 33 z o))))) (by decide +kernel)
private theorem v1311 : ¬P 13153337486 2290094401 :=
  win 2290094401 (j 3 z (j 1 z (j 7 z (j 28 z (j 32 z o))))) (by decide +kernel)
private theorem v1312 : ¬P 13287555214 2227179841 :=
  win 4417 (j 3 z (j 1 z (j 7 z o))) (by decide +kernel)
private theorem v1313 : ¬P 12884902158 2550145217 :=
  win 2281701376 (j 32 z o) (by decide +kernel)
private theorem v1314 : ¬P 13019119886 2487230657 :=
  win 339738624 (j 27 z (j 33 z o)) (by decide +kernel)
private theorem v1315 : ¬P 12884902286 2550149185 :=
  win 2281701376 (j 32 z o) (by decide +kernel)
private theorem v1316 : ¬P 13019120014 2487234625 :=
  win 339738624 (j 27 z (j 33 z o)) (by decide +kernel)
private theorem v1317 : ¬P 16508780942 113258561 :=
  win 33554432 (j 30 (j 6 (j 0 (j 12 (j 13 (j 23 (j 22 (j 26 (r v1293) z) (j 26 z (r v1294))) (j 22 (j 26 (r v1295) z) (j 26 z (r v1296)))) (j 23 (j 22 (j 26 (r v1297) z) (j 26 z (r v1298))) (j 22 (j 26 (r v1205) z) (j 26 z (r v1206))))) z) z) (j 0 (j 12 z (j 13 (j 23 (j 22 (j 26 (r v1299) z) (j 26 z (r v1300))) (j 22 (j 26 (r v1301) z) (j 26 z (r v1302)))) (j 23 (j 22 (j 26 (r v1303) z) (j 26 z (r v1304))) (j 22 (j 26 (r v1207) z) (j 26 z (r v1208)))))) (j 13 (j 12 (j 23 (j 22 (j 26 (r v1305) z) (j 26 z (r v1306))) (j 22 (j 26 (r v1307) z) (j 26 z (r v1308)))) (j 23 (j 22 (j 26 (r v1309) z) (j 26 z (r v1310))) (j 22 (j 26 (r v1311) z) (j 26 z (r v1312))))) (j 12 (j 23 (j 22 (j 26 (r v1313) z) (j 26 z (r v1314))) (j 22 (j 26 (r v1235) z) (j 26 z (r v1236)))) (j 23 (j 22 (j 26 (r v1315) z) (j 26 z (r v1316))) (j 22 (j 26 (r v1237) z) (j 26 z (r v1238)))))))) o) (by decide +kernel)
private theorem v1318 : ¬P 16618889615 6590560 :=
  win 2392096 (j 26 (j 22 (j 20 (j 6 (j 0 (j 12 (j 13 (j 23 (r v1117) (r v1118)) (j 23 (r v1119) (r v937))) z) z) (j 0 (j 12 z (j 13 (j 23 (r v1120) (r v1121)) (j 23 (r v1122) (r v938)))) (j 13 (j 12 (j 23 (r v1143) (r v1144)) (j 23 (r v1145) (r v1146))) (j 12 (j 23 (r v1163) (r v1261)) (j 23 (r v1164) (r v1263)))))) z) z) (j 0 (j 6 (j 12 (j 13 (j 23 (j 22 (j 20 (r v1123) (r v1124)) (j 20 (r v1125) (r v1126))) (j 22 (j 20 (r v1127) (r v1128)) (j 20 (r v1129) (r v1130)))) (j 23 (j 22 (j 20 (r v997) (r v998)) (j 20 (r v1131) (r v1132))) (j 22 (j 20 (r v947) (r v948)) (j 20 (r v949) (r v950))))) z) (j 12 z (j 13 (j 23 (j 22 (j 20 (r v1133) (r v1134)) (j 20 (r v1135) (r v1136))) (j 22 (j 20 (r v1137) (r v1138)) (j 20 (r v1139) (r v1140)))) (j 23 (j 22 (j 20 (r v1017) (r v1018)) (j 20 (r v1141) (r v1142))) (j 22 (j 20 (r v951) (r v952)) (j 20 (r v953) (r v954))))))) (j 13 (j 6 z (j 12 (j 23 (j 22 (j 20 (r v1147) (r v1148)) (j 20 (r v1149) (r v1150))) (j 22 (j 20 (r v1151) (r v1152)) (j 20 (r v1153) (r v1154)))) (j 23 (j 22 (j 20 (r v1155) (r v1156)) (j 20 (r v1157) (r v1158))) (j 22 (j 20 (r v1159) (r v1160)) (j 20 (r v1161) (r v1162)))))) (j 23 (j 6 z (j 12 (j 22 (j 20 (r v1165) (r v1166)) (j 20 (r v1167) (r v1168))) (j 22 (j 20 (r v1169) (r v1170)) (j 20 (r v1171) (r v1172))))) (j 20 (j 6 z (j 12 (j 22 (r v1290) (r v1291)) (j 22 (r v1292) (r v1317)))) o))))) (by decide +kernel)
private theorem v1319 : ¬P 16584278280 40116356 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v1320 : ¬P 16517431560 104996996 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v1321 : ¬P 16588734728 35790980 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v1322 : ¬P 16517439752 104992900 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v1323 : ¬P 16517439880 104992836 :=
  win 4164 (j 13 z (j 3 z (j 7 z o))) (by decide +kernel)
private theorem v1324 : ¬P 16622297486 3280961 :=
  win 1 (j 1 (j 12 (j 6 (j 17 (j 21 (j 20 (r v1114) (r v892)) (j 20 (r v1319) (r v956))) (j 21 (j 20 (r v1320) (r v893)) (j 20 (r v1321) (r v960)))) z) (j 17 (j 6 (j 21 (j 20 (r v828) (r v896)) (j 20 (r v829) (r v964))) (j 21 (j 20 (r v830) (r v898)) (j 20 (r v831) (r v966)))) (j 21 (j 6 (j 20 (r v1322) (r v897)) (j 20 (r v1323) (r v899))) (j 6 (j 20 (r v695) (r v696)) (j 20 (r v706) (r v707)))))) o) (by decide +kernel)
private theorem v1325 : ¬P 16623346062 2265153 :=
  win 1 (j 1 (j 21 (j 15 (j 12 (j 6 (j 17 (r v892) (r v893)) z) (j 6 (j 17 (r v896) (r v897)) (j 17 (r v898) (r v899)))) z) (j 12 (j 6 (j 17 (j 15 (r v956) (r v957)) (j 15 (r v960) (r v961))) z) (j 17 (j 6 (j 15 (r v964) (r v965)) (j 15 (r v966) (r v967))) (j 6 (j 15 (r v696) (r v1068)) (j 15 (r v707) (r v1069)))))) o) (by decide +kernel)
private theorem v1326 : ¬P 14227341581 2323783842 :=
  win 134217728 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem v1327 : ¬P 14235730189 2319589538 :=
  win 4194304 (j 23 z o) (by decide +kernel)
private theorem v1328 : ¬P 14227349773 2323779746 :=
  win 4096 (j 13 z o) (by decide +kernel)
private theorem v1329 : ¬P 14235738381 2319585442 :=
  win 4198400 (j 13 z (j 23 z o)) (by decide +kernel)
private theorem v1330 : ¬P 14227341582 2323783873 :=
  win 134217728 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem v1331 : ¬P 14235730190 2319589569 :=
  win 4194304 (j 23 z o) (by decide +kernel)
private theorem v1332 : ¬P 14227341583 2323783904 :=
  win 64 (j 1 z o) (by decide +kernel)
private theorem v1333 : ¬P 14235730191 2319589600 :=
  win 4194304 (j 23 z o) (by decide +kernel)
private theorem v1334 : ¬P 14227349902 2323779649 :=
  win 134217728 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem v1335 : ¬P 14235738510 2319585345 :=
  win 134217728 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem v1336 : ¬P 14227349903 2323779680 :=
  win 134217728 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem v1337 : ¬P 14235738511 2319585376 :=
  win 134217728 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem v1338 : ¬P 16374825229 243409058 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem v1339 : ¬P 16408379661 210903202 :=
  win 68157440 (j 31 z (j 25 z o)) (by decide +kernel)
private theorem v1340 : ¬P 16374571277 243536034 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem v1341 : ¬P 16408125709 211030178 :=
  win 68157440 (j 31 z (j 25 z o)) (by decide +kernel)
private theorem v1342 : ¬P 16374833421 243404962 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem v1343 : ¬P 16408387853 210899106 :=
  win 4096 (j 13 z o) (by decide +kernel)
private theorem v1344 : ¬P 16374825230 243409089 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem v1345 : ¬P 16408379662 210903233 :=
  win 68157440 (j 31 z (j 25 z o)) (by decide +kernel)
private theorem v1346 : ¬P 16374825231 243409120 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem v1347 : ¬P 16408379663 210903264 :=
  win 64 (j 1 z o) (by decide +kernel)
private theorem v1348 : ¬P 16374571406 243535937 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem v1349 : ¬P 16408125838 211030081 :=
  win 68157440 (j 31 z (j 25 z o)) (by decide +kernel)
private theorem v1350 : ¬P 16374833550 243404865 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem v1351 : ¬P 16408387982 210899009 :=
  win 68157440 (j 31 z (j 25 z o)) (by decide +kernel)
private theorem v1352 : ¬P 16374571407 243535968 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem v1353 : ¬P 16408125839 211030112 :=
  win 68157440 (j 31 z (j 25 z o)) (by decide +kernel)
private theorem v1354 : ¬P 16374833551 243404896 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem v1355 : ¬P 16408387983 210899040 :=
  win 68157440 (j 31 z (j 25 z o)) (by decide +kernel)
private theorem v1356 : ¬P 16622297487 3280992 :=
  win 2097152 (j 26 (j 20 (j 6 (j 5 z (j 12 (j 17 (j 22 z (r v1281)) (j 22 (r v1326) (r v1327))) (j 17 (j 22 (r v1282) (r v1283)) (j 22 (r v1328) (r v1329))))) (j 12 (j 5 (j 17 (j 22 z (r v1262)) (j 22 (r v1330) (r v1331))) (j 17 (j 22 z (r v1285)) (j 22 (r v1332) (r v1333)))) (j 5 (j 17 (j 22 (r v1264) (r v1265)) (j 22 (r v1334) (r v1335))) (j 17 (j 22 (r v1287) (r v1288)) (j 22 (r v1336) (r v1337)))))) z) (j 22 (j 6 (j 5 z (j 12 (j 17 z (j 20 (r v1338) (r v1339))) (j 17 (j 20 (r v1340) (r v1341)) (j 20 (r v1342) (r v1343))))) (j 12 (j 17 z (j 5 (j 20 (r v1344) (r v1345)) (j 20 (r v1346) (r v1347)))) (j 5 (j 17 (j 20 (r v1348) (r v1349)) (j 20 (r v1350) (r v1351))) (j 17 (j 20 (r v1352) (r v1353)) (j 20 (r v1354) (r v1355)))))) o)) (by decide +kernel)
private theorem v1357 : P 16623346063 2265184 :=
  lose (j 21 (j 15 (j 6 (j 5 z (j 12 (j 17 (r v1106) (r v1107)) (j 17 (r v1108) (r v1109)))) (j 12 (j 5 (j 17 (r v1110) (r v1111)) (j 17 (r v1112) (r v1113))) (j 5 (j 17 (r v1115) (r v1116)) (j 17 (r v1173) (r v1244))))) z) (j 6 (j 5 z (j 17 (j 12 (j 15 (r v1245) (r v1246)) (j 15 (r v1247) (r v1248))) (j 12 (j 15 (r v1249) (r v1250)) (j 15 (r v1251) (r v1252))))) (j 12 (j 17 (j 5 (j 15 (r v1253) (r v1254)) (j 15 (r v1255) (r v1256))) (j 5 (j 15 (r v1257) (r v1258)) (j 15 (r v1259) (r v1260)))) (j 17 (j 5 (j 15 (r v1266) (r v1279)) (j 15 (r v1289) (r v1318))) (j 5 (j 15 (r v1324) (r v1325)) (j 15 (r v1356) o)))))) (by decide +kernel)
private theorem v1358 : ¬P 13958643725 2583691682 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem v1359 : ¬P 14227079181 2323644834 :=
  win 128 (j 2 z o) (by decide +kernel)
private theorem v1360 : ¬P 16106127373 503316898 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem v1361 : ¬P 16139681805 470811042 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem v1362 : ¬P 16240345101 373293474 :=
  win 128 (j 2 z o) (by decide +kernel)
private theorem v1363 : ¬P 16273899533 340787618 :=
  win 128 (j 2 z o) (by decide +kernel)
private theorem v1364 : ¬P 16374562829 243270050 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem v1365 : ¬P 16408117261 210764194 :=
  win 128 (j 2 z o) (by decide +kernel)
private theorem v1366 : ¬P 16508780557 113246626 :=
  win 128 (j 2 z o) (by decide +kernel)
private theorem v1367 : ¬P 16542334989 80740770 :=
  win 128 (j 2 z o) (by decide +kernel)
private theorem v1368 : ¬P 13958643727 2583691744 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem v1369 : ¬P 14227079183 2323644896 :=
  win 64 (j 1 z o) (by decide +kernel)
private theorem v1370 : ¬P 13958643759 2583692736 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem v1371 : ¬P 14227079215 2323645888 :=
  win 128 (j 2 z o) (by decide +kernel)
private theorem v1372 : ¬P 13958643855 2583695712 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem v1373 : ¬P 14227079311 2323648864 :=
  win 142606336 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem v1374 : ¬P 13958643887 2583696704 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem v1375 : ¬P 14227079343 2323649856 :=
  win 142606336 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem v1376 : ¬P 16106127375 503316960 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem v1377 : ¬P 16139681807 470811104 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem v1378 : ¬P 16240345103 373293536 :=
  win 64 (j 1 z o) (by decide +kernel)
private theorem v1379 : ¬P 16273899535 340787680 :=
  win 64 (j 1 z o) (by decide +kernel)
private theorem v1380 : ¬P 16374562831 243270112 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem v1381 : ¬P 16408117263 210764256 :=
  win 64 (j 1 z o) (by decide +kernel)
private theorem v1382 : ¬P 16508780559 113246688 :=
  win 64 (j 1 z o) (by decide +kernel)
private theorem v1383 : ¬P 16542334991 80740832 :=
  win 64 (j 1 z o) (by decide +kernel)
private theorem v1384 : ¬P 16106127407 503317952 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem v1385 : ¬P 16139681839 470812096 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem v1386 : ¬P 16240345135 373294528 :=
  win 128 (j 2 z o) (by decide +kernel)
private theorem v1387 : ¬P 16273899567 340788672 :=
  win 128 (j 2 z o) (by decide +kernel)
private theorem v1388 : ¬P 16374562863 243271104 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem v1389 : ¬P 16408117295 210765248 :=
  win 128 (j 2 z o) (by decide +kernel)
private theorem v1390 : ¬P 16508780591 113247680 :=
  win 128 (j 2 z o) (by decide +kernel)
private theorem v1391 : ¬P 16542335023 80741824 :=
  win 128 (j 2 z o) (by decide +kernel)
private theorem v1392 : ¬P 16106127503 503320928 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem v1393 : ¬P 16139681935 470815072 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem v1394 : ¬P 16240345231 373297504 :=
  win 339738624 (j 31 z (j 27 z (j 33 z o))) (by decide +kernel)
private theorem v1395 : ¬P 16273899663 340791648 :=
  win 4416 (j 1 z (j 3 z (j 7 z o))) (by decide +kernel)
private theorem v1396 : ¬P 16374562959 243274080 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem v1397 : ¬P 16408117391 210768224 :=
  win 68157440 (j 31 z (j 25 z o)) (by decide +kernel)
private theorem v1398 : ¬P 16508780687 113250656 :=
  win 4416 (j 1 z (j 3 z (j 7 z o))) (by decide +kernel)
private theorem v1399 : ¬P 16542335119 80744800 :=
  win 4416 (j 1 z (j 3 z (j 7 z o))) (by decide +kernel)
private theorem v1400 : ¬P 16106127535 503321920 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem v1401 : ¬P 16139681967 470816064 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem v1402 : ¬P 16240345263 373298496 :=
  win 339738624 (j 31 z (j 27 z (j 33 z o))) (by decide +kernel)
private theorem v1403 : ¬P 16273899695 340792640 :=
  win 340787200 (j 31 z (j 27 z (j 25 z (j 33 z o)))) (by decide +kernel)
private theorem v1404 : ¬P 16374562991 243275072 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem v1405 : ¬P 16408117423 210769216 :=
  win 68157440 (j 31 z (j 25 z o)) (by decide +kernel)
private theorem v1406 : ¬P 16508780719 113251648 :=
  win 5440 (j 1 z (j 3 z (j 7 z (j 5 z o)))) (by decide +kernel)
private theorem v1407 : ¬P 16542335151 80745792 :=
  win 5440 (j 1 z (j 3 z (j 7 z (j 5 z o)))) (by decide +kernel)
private theorem v1408 : ¬P 13958643981 2583699618 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem v1409 : ¬P 16106127629 503324834 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem v1410 : ¬P 16139682061 470818978 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem v1411 : ¬P 16240345357 373301410 :=
  win 8320 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v1412 : ¬P 16273899789 340795554 :=
  win 8320 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v1413 : ¬P 13958643983 2583699680 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem v1414 : ¬P 13958644015 2583700672 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem v1415 : ¬P 13958644111 2583703648 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem v1416 : ¬P 13958644143 2583704640 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem v1417 : ¬P 16106127631 503324896 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem v1418 : ¬P 16139682063 470819040 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem v1419 : ¬P 16240345359 373301472 :=
  win 64 (j 1 z o) (by decide +kernel)
private theorem v1420 : ¬P 16273899791 340795616 :=
  win 64 (j 1 z o) (by decide +kernel)
private theorem v1421 : ¬P 16106127663 503325888 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem v1422 : ¬P 16139682095 470820032 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem v1423 : ¬P 16240345391 373302464 :=
  win 1088 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem v1424 : ¬P 16273899823 340796608 :=
  win 1088 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem v1425 : ¬P 16106127759 503328864 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem v1426 : ¬P 16139682191 470823008 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem v1427 : ¬P 16240345487 373305440 :=
  win 339738624 (j 31 z (j 27 z (j 33 z o))) (by decide +kernel)
private theorem v1428 : ¬P 16273899919 340799584 :=
  win 340787200 (j 31 z (j 27 z (j 25 z (j 33 z o)))) (by decide +kernel)
private theorem v1429 : ¬P 16106127791 503329856 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem v1430 : ¬P 16139682223 470824000 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem v1431 : ¬P 16240345519 373306432 :=
  win 339738624 (j 31 z (j 27 z (j 33 z o))) (by decide +kernel)
private theorem v1432 : ¬P 16273899951 340800576 :=
  win 340787200 (j 31 z (j 27 z (j 25 z (j 33 z o)))) (by decide +kernel)
private theorem v1433 : ¬P 16550732207 72619072 :=
  win 262144 (j 13 (j 6 (j 12 (j 10 (j 26 (j 22 (j 20 (j 23 (r v1358) (r v1359)) z) z) (j 23 (j 22 (j 20 (r v1360) (r v1361)) (j 20 (r v1362) (r v1363))) (j 22 (j 20 (r v1364) (r v1365)) (j 20 (r v1366) (r v1367))))) z) z) (j 26 (j 22 (j 20 (j 12 (j 10 (j 23 (r v1368) (r v1369)) (j 23 (r v1370) (r v1371))) (j 10 (j 23 (r v1372) (r v1373)) (j 23 (r v1374) (r v1375)))) z) z) (j 12 (j 10 (j 23 (j 22 (j 20 (r v1376) (r v1377)) (j 20 (r v1378) (r v1379))) (j 22 (j 20 (r v1380) (r v1381)) (j 20 (r v1382) (r v1383)))) (j 23 (j 22 (j 20 (r v1384) (r v1385)) (j 20 (r v1386) (r v1387))) (j 22 (j 20 (r v1388) (r v1389)) (j 20 (r v1390) (r v1391))))) (j 10 (j 23 (j 22 (j 20 (r v1392) (r v1393)) (j 20 (r v1394) (r v1395))) (j 22 (j 20 (r v1396) (r v1397)) (j 20 (r v1398) (r v1399)))) (j 23 (j 22 (j 20 (r v1400) (r v1401)) (j 20 (r v1402) (r v1403))) (j 22 (j 20 (r v1404) (r v1405)) (j 20 (r v1406) (r v1407)))))))) (j 23 (j 6 (j 12 (j 10 (j 26 (j 22 (j 20 (r v1408) z) z) (j 22 (j 20 (r v1409) (r v1410)) (j 20 (r v1411) (r v1412)))) z) z) (j 26 (j 22 (j 20 (j 12 (j 10 (r v1413) (r v1414)) (j 10 (r v1415) (r v1416))) z) z) (j 12 (j 10 (j 22 (j 20 (r v1417) (r v1418)) (j 20 (r v1419) (r v1420))) (j 22 (j 20 (r v1421) (r v1422)) (j 20 (r v1423) (r v1424)))) (j 10 (j 22 (j 20 (r v1425) (r v1426)) (j 20 (r v1427) (r v1428))) (j 22 (j 20 (r v1429) (r v1430)) (j 20 (r v1431) (r v1432))))))) o)) (by decide +kernel)
private theorem v1434 : ¬P 15301083439 1283597504 :=
  win 1088 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem v1435 : ¬P 15443427631 1145316544 :=
  win 1088 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem v1436 : ¬P 15443689775 1145185472 :=
  win 1088 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem v1437 : ¬P 15300829615 1283724352 :=
  win 142606336 (j 32 z (j 28 z o)) (by decide +kernel)
private theorem v1438 : ¬P 15301091759 1283593280 :=
  win 134217728 (j 32 z (j 28 z o)) (by decide +kernel)
private theorem v1439 : ¬P 8858370351 4437583040 :=
  win 142606336 (j 28 z o) (by decide +kernel)
private theorem v1440 : ¬P 8992588079 4374668480 :=
  win 4366270464 (j 27 z (j 33 z o)) (by decide +kernel)
private theorem v1441 : ¬P 8866758959 4433650880 :=
  win 4299423744 (j 23 z (j 33 z o)) (by decide +kernel)
private theorem v1442 : ¬P 9000976687 4366542016 :=
  win 4366532608 (j 23 z (j 27 z (j 33 z o))) (by decide +kernel)
private theorem v1443 : ¬P 8858370479 4437587008 :=
  win 142606336 (j 28 z o) (by decide +kernel)
private theorem v1444 : ¬P 8992588207 4374672448 :=
  win 4366270464 (j 27 z (j 33 z o)) (by decide +kernel)
private theorem v1445 : ¬P 8858378671 4437840960 :=
  win 142606336 (j 28 z o) (by decide +kernel)
private theorem v1446 : ¬P 8866767279 4433646656 :=
  win 134217728 (j 28 z o) (by decide +kernel)
private theorem v1447 : ¬P 9000985007 4366537792 :=
  win 4366270464 (j 23 z (j 27 z (j 33 z o))) (by decide +kernel)
private theorem v1448 : ¬P 15443435951 1145312320 :=
  win 1073741824 (j 31 (j 6 (j 10 (j 18 (j 12 (j 22 (j 26 (r v1216) z) (j 26 z (r v1217))) z) (j 22 (j 12 z (j 26 (r v1218) z)) (j 12 (j 26 (r v1219) (r v1220)) (j 26 (r v1221) (r v1222))))) z) (j 12 (j 22 (j 18 (j 26 (j 10 (r v1223) (r v1439)) z) z) (j 10 (j 18 (j 26 z (r v1224)) (j 26 (r v1225) (r v1226))) (j 18 (j 26 z (r v1440)) (j 26 (r v1441) (r v1442))))) (j 18 (j 10 (j 22 (j 26 (r v1227) z) (j 26 z (r v1228))) (j 22 (j 26 (r v1443) z) (j 26 z (r v1444)))) (j 22 (j 26 (j 10 (r v1229) (r v1445)) z) (j 10 (j 26 (r v1230) (r v1231)) (j 26 (r v1446) (r v1447))))))) o) (by decide +kernel)
private theorem v1449 : ¬P 13153337647 2290099392 :=
  win 2290089984 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem v1450 : ¬P 13287555375 2227184832 :=
  win 2155872256 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem v1451 : ¬P 13153337775 2290103360 :=
  win 2290089984 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem v1452 : ¬P 13287555503 2227188800 :=
  win 2155872256 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem v1453 : ¬P 15443698095 1145181248 :=
  win 1073872896 (j 18 (j 6 (j 12 (j 10 (j 22 (j 26 (j 31 (r v1216) (r v1233)) z) (j 26 z (j 31 (r v1217) (r v1234)))) z) z) (j 12 (j 10 (j 22 (j 26 (j 31 (r v1223) (r v1239)) z) (j 26 z (j 31 (r v1224) (r v1240)))) (j 22 (j 26 (j 31 (r v1439) (r v1449)) z) (j 26 z (j 31 (r v1440) (r v1450))))) (j 10 (j 22 (j 26 (j 31 (r v1227) (r v1241)) z) (j 26 z (j 31 (r v1228) (r v1242)))) (j 22 (j 26 (j 31 (r v1443) (r v1451)) z) (j 26 z (j 31 (r v1444) (r v1452))))))) (j 31 (j 6 (j 10 (j 22 (j 12 z (j 26 (r v1218) z)) (j 12 (j 26 (r v1219) (r v1220)) (j 26 (r v1221) (r v1222)))) z) (j 12 (j 22 z (j 10 (j 26 (r v1225) (r v1226)) (j 26 (r v1441) (r v1442)))) (j 22 (j 26 (j 10 (r v1229) (r v1445)) z) (j 10 (j 26 (r v1230) (r v1231)) (j 26 (r v1446) (r v1447)))))) o)) (by decide +kernel)
private theorem v1454 : ¬P 16550994351 72488000 :=
  win 1048576 (j 25 (j 26 z (j 6 (j 10 (j 22 (j 12 (j 17 z (r v1174)) (j 17 (r v1175) (r v1176))) (j 12 (j 17 (r v1177) (r v1178)) (j 17 (r v1179) (r v1180)))) z) (j 12 (j 22 (j 17 z (j 10 (r v1182) (r v1434))) (j 10 (j 17 (r v1185) (r v1186)) (j 17 (r v1435) (r v1436)))) (j 22 (j 10 (j 17 (r v1189) (r v1190)) (j 17 (r v1437) (r v1438))) (j 10 (j 17 (r v1232) (r v1243)) (j 17 (r v1448) (r v1453))))))) o) (by decide +kernel)
private theorem v1455 : ¬P 14227079471 2323653824 :=
  win 142606336 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem v1456 : ¬P 14235468079 2319721664 :=
  win 1088 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem v1457 : ¬P 14227079599 2323657792 :=
  win 142606336 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem v1458 : ¬P 14227087791 2323911744 :=
  win 142606336 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem v1459 : ¬P 14235476399 2319717440 :=
  win 134217728 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem v1460 : ¬P 16617841071 7607360 :=
  win 2097152 (j 26 (j 20 (j 6 (j 10 (j 18 (j 12 (j 22 (r v1280) z) z) (j 12 (j 22 z (r v1281)) (j 22 (r v1282) (r v1283)))) z) (j 12 (j 10 (j 18 (j 22 (r v1284) z) (j 22 z (r v1285))) (j 18 (j 22 (r v1455) z) (j 22 z (r v1456)))) (j 18 (j 22 (j 10 (r v1286) (r v1457)) z) (j 10 (j 22 (r v1287) (r v1288)) (j 22 (r v1458) (r v1459)))))) z) o) (by decide +kernel)
private theorem v1461 : ¬P 16374563085 243277986 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem v1462 : ¬P 16508780813 113254562 :=
  win 8320 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v1463 : ¬P 16374563087 243278048 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem v1464 : ¬P 16508780815 113254624 :=
  win 64 (j 1 z o) (by decide +kernel)
private theorem v1465 : ¬P 16374563119 243279040 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem v1466 : ¬P 16508780847 113255616 :=
  win 1088 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem v1467 : ¬P 16374563215 243282016 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem v1468 : ¬P 12884901901 2550137250 :=
  win 2281701376 (j 32 z o) (by decide +kernel)
private theorem v1469 : ¬P 13019119629 2487222690 :=
  win 339738624 (j 27 z (j 33 z o)) (by decide +kernel)
private theorem v1470 : ¬P 13153337357 2290090402 :=
  win 2290089984 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem v1471 : ¬P 13287555085 2227175842 :=
  win 128 (j 2 z o) (by decide +kernel)
private theorem v1472 : ¬P 12884902157 2550145186 :=
  win 2281701376 (j 32 z o) (by decide +kernel)
private theorem v1473 : ¬P 13019119885 2487230626 :=
  win 339738624 (j 27 z (j 33 z o)) (by decide +kernel)
private theorem v1474 : ¬P 12884901903 2550137312 :=
  win 2281701376 (j 32 z o) (by decide +kernel)
private theorem v1475 : ¬P 13019119631 2487222752 :=
  win 339738624 (j 27 z (j 33 z o)) (by decide +kernel)
private theorem v1476 : ¬P 13153337359 2290090464 :=
  win 2290089984 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem v1477 : ¬P 13287555087 2227175904 :=
  win 64 (j 1 z o) (by decide +kernel)
private theorem v1478 : ¬P 12884902031 2550141280 :=
  win 2281701376 (j 32 z o) (by decide +kernel)
private theorem v1479 : ¬P 13019119759 2487226720 :=
  win 339738624 (j 27 z (j 33 z o)) (by decide +kernel)
private theorem v1480 : ¬P 13153337487 2290094432 :=
  win 2290089984 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem v1481 : ¬P 13287555215 2227179872 :=
  win 2155872256 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem v1482 : ¬P 12884902159 2550145248 :=
  win 2281701376 (j 32 z o) (by decide +kernel)
private theorem v1483 : ¬P 13019119887 2487230688 :=
  win 339738624 (j 27 z (j 33 z o)) (by decide +kernel)
private theorem v1484 : ¬P 12884902287 2550149216 :=
  win 2281701376 (j 32 z o) (by decide +kernel)
private theorem v1485 : ¬P 13019120015 2487234656 :=
  win 339738624 (j 27 z (j 33 z o)) (by decide +kernel)
private theorem v1486 : ¬P 16508780943 113258592 :=
  win 33554432 (j 30 (j 6 (j 5 z (j 12 (j 13 (j 23 (j 22 (j 26 (r v1468) z) (j 26 z (r v1469))) (j 22 (j 26 (r v1470) z) (j 26 z (r v1471)))) (j 23 (j 22 (j 26 (r v1472) z) (j 26 z (r v1473))) (j 22 (j 26 (r v1233) z) (j 26 z (r v1234))))) z)) (j 5 (j 13 (j 12 (j 23 (j 22 (j 26 (r v1305) z) (j 26 z (r v1306))) (j 22 (j 26 (r v1307) z) (j 26 z (r v1308)))) (j 23 (j 22 (j 26 (r v1309) z) (j 26 z (r v1310))) (j 22 (j 26 (r v1311) z) (j 26 z (r v1312))))) (j 12 (j 23 (j 22 (j 26 (r v1313) z) (j 26 z (r v1314))) (j 22 (j 26 (r v1235) z) (j 26 z (r v1236)))) (j 23 (j 22 (j 26 (r v1315) z) (j 26 z (r v1316))) (j 22 (j 26 (r v1237) z) (j 26 z (r v1238)))))) (j 13 (j 12 (j 23 (j 22 (j 26 (r v1474) z) (j 26 z (r v1475))) (j 22 (j 26 (r v1476) z) (j 26 z (r v1477)))) (j 23 (j 22 (j 26 (r v1478) z) (j 26 z (r v1479))) (j 22 (j 26 (r v1480) z) (j 26 z (r v1481))))) (j 12 (j 23 (j 22 (j 26 (r v1482) z) (j 26 z (r v1483))) (j 22 (j 26 (r v1239) z) (j 26 z (r v1240)))) (j 23 (j 22 (j 26 (r v1484) z) (j 26 z (r v1485))) (j 22 (j 26 (r v1241) z) (j 26 z (r v1242)))))))) o) (by decide +kernel)
private theorem v1487 : ¬P 16374563247 243283008 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem v1488 : ¬P 12884901935 2550138304 :=
  win 2281701376 (j 32 z o) (by decide +kernel)
private theorem v1489 : ¬P 13019119663 2487223744 :=
  win 339738624 (j 27 z (j 33 z o)) (by decide +kernel)
private theorem v1490 : ¬P 13153337391 2290091456 :=
  win 2290089984 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem v1491 : ¬P 13287555119 2227176896 :=
  win 128 (j 2 z o) (by decide +kernel)
private theorem v1492 : ¬P 12884902063 2550142272 :=
  win 2281701376 (j 32 z o) (by decide +kernel)
private theorem v1493 : ¬P 13019119791 2487227712 :=
  win 339738624 (j 27 z (j 33 z o)) (by decide +kernel)
private theorem v1494 : ¬P 13153337519 2290095424 :=
  win 2290089984 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem v1495 : ¬P 13287555247 2227180864 :=
  win 2155872256 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem v1496 : ¬P 12884902191 2550146240 :=
  win 2281701376 (j 32 z o) (by decide +kernel)
private theorem v1497 : ¬P 13019119919 2487231680 :=
  win 339738624 (j 27 z (j 33 z o)) (by decide +kernel)
private theorem v1498 : ¬P 12884902319 2550150208 :=
  win 2281701376 (j 32 z o) (by decide +kernel)
private theorem v1499 : ¬P 13019120047 2487235648 :=
  win 339738624 (j 27 z (j 33 z o)) (by decide +kernel)
private theorem v1500 : ¬P 16508780975 113259584 :=
  win 33554432 (j 30 (j 6 (j 12 (j 10 (j 13 (j 23 (j 22 (j 26 (r v1468) z) (j 26 z (r v1469))) (j 22 (j 26 (r v1470) z) (j 26 z (r v1471)))) (j 23 (j 22 (j 26 (r v1472) z) (j 26 z (r v1473))) (j 22 (j 26 (r v1233) z) (j 26 z (r v1234))))) z) z) (j 13 (j 12 (j 10 (j 23 (j 22 (j 26 (r v1474) z) (j 26 z (r v1475))) (j 22 (j 26 (r v1476) z) (j 26 z (r v1477)))) (j 23 (j 22 (j 26 (r v1488) z) (j 26 z (r v1489))) (j 22 (j 26 (r v1490) z) (j 26 z (r v1491))))) (j 10 (j 23 (j 22 (j 26 (r v1478) z) (j 26 z (r v1479))) (j 22 (j 26 (r v1480) z) (j 26 z (r v1481)))) (j 23 (j 22 (j 26 (r v1492) z) (j 26 z (r v1493))) (j 22 (j 26 (r v1494) z) (j 26 z (r v1495)))))) (j 12 (j 10 (j 23 (j 22 (j 26 (r v1482) z) (j 26 z (r v1483))) (j 22 (j 26 (r v1239) z) (j 26 z (r v1240)))) (j 23 (j 22 (j 26 (r v1496) z) (j 26 z (r v1497))) (j 22 (j 26 (r v1449) z) (j 26 z (r v1450))))) (j 10 (j 23 (j 22 (j 26 (r v1484) z) (j 26 z (r v1485))) (j 22 (j 26 (r v1241) z) (j 26 z (r v1242)))) (j 23 (j 22 (j 26 (r v1498) z) (j 26 z (r v1499))) (j 22 (j 26 (r v1451) z) (j 26 z (r v1452)))))))) o) (by decide +kernel)
private theorem v1501 : ¬P 16618889647 6591552 :=
  win 2392064 (j 26 (j 22 (j 20 (j 6 (j 12 (j 10 (j 13 (j 23 (r v1358) (r v1359)) (j 23 (r v1408) (r v1280))) z) z) (j 13 (j 12 (j 10 (j 23 (r v1368) (r v1369)) (j 23 (r v1370) (r v1371))) (j 10 (j 23 (r v1372) (r v1373)) (j 23 (r v1374) (r v1375)))) (j 12 (j 10 (j 23 (r v1413) (r v1284)) (j 23 (r v1414) (r v1455))) (j 10 (j 23 (r v1415) (r v1286)) (j 23 (r v1416) (r v1457)))))) z) z) (j 13 (j 6 (j 12 (j 10 (j 23 (j 22 (j 20 (r v1360) (r v1361)) (j 20 (r v1362) (r v1363))) (j 22 (j 20 (r v1364) (r v1365)) (j 20 (r v1366) (r v1367)))) z) z) (j 12 (j 10 (j 23 (j 22 (j 20 (r v1376) (r v1377)) (j 20 (r v1378) (r v1379))) (j 22 (j 20 (r v1380) (r v1381)) (j 20 (r v1382) (r v1383)))) (j 23 (j 22 (j 20 (r v1384) (r v1385)) (j 20 (r v1386) (r v1387))) (j 22 (j 20 (r v1388) (r v1389)) (j 20 (r v1390) (r v1391))))) (j 10 (j 23 (j 22 (j 20 (r v1392) (r v1393)) (j 20 (r v1394) (r v1395))) (j 22 (j 20 (r v1396) (r v1397)) (j 20 (r v1398) (r v1399)))) (j 23 (j 22 (j 20 (r v1400) (r v1401)) (j 20 (r v1402) (r v1403))) (j 22 (j 20 (r v1404) (r v1405)) (j 20 (r v1406) (r v1407))))))) (j 23 (j 6 (j 12 (j 10 (j 22 (j 20 (r v1409) (r v1410)) (j 20 (r v1411) (r v1412))) z) z) (j 12 (j 10 (j 22 (j 20 (r v1417) (r v1418)) (j 20 (r v1419) (r v1420))) (j 22 (j 20 (r v1421) (r v1422)) (j 20 (r v1423) (r v1424)))) (j 10 (j 22 (j 20 (r v1425) (r v1426)) (j 20 (r v1427) (r v1428))) (j 22 (j 20 (r v1429) (r v1430)) (j 20 (r v1431) (r v1432)))))) (j 20 (j 6 (j 12 (j 10 (j 22 (r v1461) (r v1462)) z) z) (j 12 (j 10 (j 22 (r v1463) (r v1464)) (j 22 (r v1465) (r v1466))) (j 10 (j 22 (r v1467) (r v1486)) (j 22 (r v1487) (r v1500))))) o)))) (by decide +kernel)
private theorem v1502 : ¬P 14227341615 2323784896 :=
  win 1088 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem v1503 : ¬P 14235730223 2319590592 :=
  win 4194304 (j 23 z o) (by decide +kernel)
private theorem v1504 : ¬P 14227349935 2323780672 :=
  win 134217728 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem v1505 : ¬P 14235738543 2319586368 :=
  win 134217728 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem v1506 : ¬P 16374825263 243410112 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem v1507 : ¬P 16408379695 210904256 :=
  win 68157440 (j 31 z (j 25 z o)) (by decide +kernel)
private theorem v1508 : ¬P 16374571439 243536960 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem v1509 : ¬P 16408125871 211031104 :=
  win 68157440 (j 31 z (j 25 z o)) (by decide +kernel)
private theorem v1510 : ¬P 16374833583 243405888 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem v1511 : ¬P 16408388015 210900032 :=
  win 68157440 (j 31 z (j 25 z o)) (by decide +kernel)
private theorem v1512 : ¬P 16622297519 3281984 :=
  win 2097152 (j 26 (j 20 (j 6 (j 10 (j 12 (j 17 (j 22 z (r v1281)) (j 22 (r v1326) (r v1327))) (j 17 (j 22 (r v1282) (r v1283)) (j 22 (r v1328) (r v1329)))) z) (j 12 (j 10 (j 17 (j 22 z (r v1285)) (j 22 (r v1332) (r v1333))) (j 17 (j 22 z (r v1456)) (j 22 (r v1502) (r v1503)))) (j 10 (j 17 (j 22 (r v1287) (r v1288)) (j 22 (r v1336) (r v1337))) (j 17 (j 22 (r v1458) (r v1459)) (j 22 (r v1504) (r v1505)))))) z) (j 22 (j 6 (j 10 (j 12 (j 17 z (j 20 (r v1338) (r v1339))) (j 17 (j 20 (r v1340) (r v1341)) (j 20 (r v1342) (r v1343)))) z) (j 12 (j 17 z (j 10 (j 20 (r v1346) (r v1347)) (j 20 (r v1506) (r v1507)))) (j 10 (j 17 (j 20 (r v1352) (r v1353)) (j 20 (r v1354) (r v1355))) (j 17 (j 20 (r v1508) (r v1509)) (j 20 (r v1510) (r v1511)))))) o)) (by decide +kernel)
private theorem v1513 : ¬P 16623346095 2266176 :=
  win 1024 (j 5 (j 6 z (j 21 (j 15 (j 12 (j 17 (r v1110) (r v1111)) (j 17 (r v1115) (r v1116))) z) (j 12 (j 17 (j 15 (r v1253) (r v1254)) (j 15 (r v1257) (r v1258))) (j 17 (j 15 (r v1266) (r v1279)) (j 15 (r v1324) (r v1325)))))) o) (by decide +kernel)
private theorem v1514 : ¬P 16408117517 210772130 :=
  win 68157440 (j 31 z (j 25 z o)) (by decide +kernel)
private theorem v1515 : ¬P 16542335245 80748706 :=
  win 8320 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v1516 : ¬P 16517169421 105128098 :=
  win 8320 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v1517 : ¬P 16517177613 105124002 :=
  win 128 (j 8 z (j 2 z o)) (by decide +kernel)
private theorem v1518 : ¬P 16550732271 72621056 :=
  win 2048 (j 6 (j 10 (j 26 (j 20 (j 18 (j 12 (j 22 (r v1280) z) z) (j 12 (j 22 z (r v1281)) (j 22 (r v1282) (r v1283)))) z) (j 18 (j 12 (j 22 (j 20 (r v1461) (r v1514)) (j 20 (r v1462) (r v1515))) z) (j 22 (j 12 z (j 20 (r v1340) (r v1341))) (j 12 (j 20 (r v1516) (r v1106)) (j 20 (r v1517) (r v1108)))))) z) o) (by decide +kernel)
private theorem v1519 : ¬P 14227079503 2323654816 :=
  win 142606336 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem v1520 : ¬P 14235468111 2319722656 :=
  win 10400 (j 2 z (j 0 z (j 8 z (j 6 z o)))) (by decide +kernel)
private theorem v1521 : ¬P 14227079535 2323655808 :=
  win 142606336 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem v1522 : ¬P 14235468143 2319723648 :=
  win 134217728 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem v1523 : ¬P 14227079631 2323658784 :=
  win 142606336 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem v1524 : ¬P 14227079663 2323659776 :=
  win 142606336 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem v1525 : ¬P 14227087823 2323912736 :=
  win 142606336 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem v1526 : ¬P 14235476431 2319718432 :=
  win 134217728 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem v1527 : ¬P 14227087855 2323913728 :=
  win 142606336 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem v1528 : ¬P 14235476463 2319719424 :=
  win 134217728 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem v1529 : ¬P 16617841135 7609344 :=
  win 2097152 (j 26 (j 20 (j 12 (j 11 (j 10 (j 18 (j 22 (r v1284) z) (j 22 z (r v1285))) (j 18 (j 22 (r v1455) z) (j 22 z (r v1456)))) (j 10 (j 18 (j 22 (r v1519) z) (j 22 z (r v1520))) (j 18 (j 22 (r v1521) z) (j 22 z (r v1522))))) (j 18 (j 22 (j 11 (j 10 (r v1286) (r v1457)) (j 10 (r v1523) (r v1524))) z) (j 11 (j 10 (j 22 (r v1287) (r v1288)) (j 22 (r v1458) (r v1459))) (j 10 (j 22 (r v1525) (r v1526)) (j 22 (r v1527) (r v1528)))))) z) o) (by decide +kernel)
private theorem v1530 : ¬P 16408117519 210772192 :=
  win 64 (j 1 z o) (by decide +kernel)
private theorem v1531 : ¬P 16542335247 80748768 :=
  win 64 (j 1 z o) (by decide +kernel)
private theorem v1532 : ¬P 16408117647 210776160 :=
  win 68157440 (j 31 z (j 25 z o)) (by decide +kernel)
private theorem v1533 : ¬P 16542335375 80752736 :=
  win 32 (j 0 (j 26 (j 22 (j 20 (j 6 (j 12 (j 13 (j 23 (r v1117) (r v1118)) (j 23 (r v1119) (r v937))) z) (j 12 z (j 13 (j 23 (r v1120) (r v1121)) (j 23 (r v1122) (r v938))))) z) z) (j 6 (j 12 (j 13 (j 23 (j 22 (j 20 (r v1123) (r v1124)) (j 20 (r v1125) (r v1126))) (j 22 (j 20 (r v1127) (r v1128)) (j 20 (r v1129) (r v1130)))) (j 23 (j 22 (j 20 (r v997) (r v998)) (j 20 (r v1131) (r v1132))) (j 22 (j 20 (r v947) (r v948)) (j 20 (r v949) (r v950))))) z) (j 12 z (j 13 (j 23 (j 22 (j 20 (r v1133) (r v1134)) (j 20 (r v1135) (r v1136))) (j 22 (j 20 (r v1137) (r v1138)) (j 20 (r v1139) (r v1140)))) (j 23 (j 22 (j 20 (r v1017) (r v1018)) (j 20 (r v1141) (r v1142))) (j 22 (j 20 (r v951) (r v952)) (j 20 (r v953) (r v954)))))))) o) (by decide +kernel)
private theorem v1534 : ¬P 16550733295 72652800 :=
  win 296960 (j 6 (j 12 (j 10 (j 26 (j 22 (j 20 (j 13 (j 23 (r v1358) (r v1359)) (j 23 (r v1408) (r v1280))) z) z) (j 13 (j 23 (j 22 (j 20 (r v1360) (r v1361)) (j 20 (r v1362) (r v1363))) (j 22 (j 20 (r v1364) (r v1365)) (j 20 (r v1366) (r v1367)))) (j 23 (j 22 (j 20 (r v1409) (r v1410)) (j 20 (r v1411) (r v1412))) (j 22 (j 20 (r v1461) (r v1514)) (j 20 (r v1462) (r v1515)))))) z) z) (j 13 (j 26 (j 22 (j 20 (j 12 (j 10 (j 23 (r v1368) (r v1369)) (j 23 (r v1370) (r v1371))) (j 10 (j 23 (r v1372) (r v1373)) (j 23 (r v1374) (r v1375)))) z) z) (j 12 (j 10 (j 23 (j 22 (j 20 (r v1376) (r v1377)) (j 20 (r v1378) (r v1379))) (j 22 (j 20 (r v1380) (r v1381)) (j 20 (r v1382) (r v1383)))) (j 23 (j 22 (j 20 (r v1384) (r v1385)) (j 20 (r v1386) (r v1387))) (j 22 (j 20 (r v1388) (r v1389)) (j 20 (r v1390) (r v1391))))) (j 10 (j 23 (j 22 (j 20 (r v1392) (r v1393)) (j 20 (r v1394) (r v1395))) (j 22 (j 20 (r v1396) (r v1397)) (j 20 (r v1398) (r v1399)))) (j 23 (j 22 (j 20 (r v1400) (r v1401)) (j 20 (r v1402) (r v1403))) (j 22 (j 20 (r v1404) (r v1405)) (j 20 (r v1406) (r v1407))))))) (j 10 (j 26 (j 22 (j 20 (j 12 (j 23 (r v1413) (r v1284)) (j 23 (r v1415) (r v1286))) z) z) (j 12 (j 23 (j 22 (j 20 (r v1417) (r v1418)) (j 20 (r v1419) (r v1420))) (j 22 (j 20 (r v1463) (r v1530)) (j 20 (r v1464) (r v1531)))) (j 23 (j 22 (j 20 (r v1425) (r v1426)) (j 20 (r v1427) (r v1428))) (j 22 (j 20 (r v1467) (r v1532)) (j 20 (r v1486) (r v1533)))))) (j 23 (j 26 (j 22 (j 20 (j 12 (r v1414) (r v1416)) z) z) (j 12 (j 22 (j 20 (r v1421) (r v1422)) (j 20 (r v1423) (r v1424))) (j 22 (j 20 (r v1429) (r v1430)) (j 20 (r v1431) (r v1432))))) o)))) (by decide +kernel)
private theorem v1535 : ¬P 16618890735 6592512 :=
  win 2394112 (j 6 (j 12 (j 10 (j 26 (j 22 (j 20 (j 13 (j 23 (r v1358) (r v1359)) (j 23 (r v1408) (r v1280))) z) z) (j 13 (j 23 (j 22 (j 20 (r v1360) (r v1361)) (j 20 (r v1362) (r v1363))) (j 22 (j 20 (r v1364) (r v1365)) (j 20 (r v1366) (r v1367)))) (j 23 (j 22 (j 20 (r v1409) (r v1410)) (j 20 (r v1411) (r v1412))) (j 22 (j 20 (r v1461) (r v1514)) (j 20 (r v1462) (r v1515)))))) z) z) (j 26 (j 22 (j 20 (j 13 (j 12 (j 10 (j 23 (r v1368) (r v1369)) (j 23 (r v1370) (r v1371))) (j 10 (j 23 (r v1372) (r v1373)) (j 23 (r v1374) (r v1375)))) (j 12 (j 10 (j 23 (r v1413) (r v1284)) (j 23 (r v1414) (r v1455))) (j 10 (j 23 (r v1415) (r v1286)) (j 23 (r v1416) (r v1457))))) z) z) (j 13 (j 12 (j 10 (j 23 (j 22 (j 20 (r v1376) (r v1377)) (j 20 (r v1378) (r v1379))) (j 22 (j 20 (r v1380) (r v1381)) (j 20 (r v1382) (r v1383)))) (j 23 (j 22 (j 20 (r v1384) (r v1385)) (j 20 (r v1386) (r v1387))) (j 22 (j 20 (r v1388) (r v1389)) (j 20 (r v1390) (r v1391))))) (j 10 (j 23 (j 22 (j 20 (r v1392) (r v1393)) (j 20 (r v1394) (r v1395))) (j 22 (j 20 (r v1396) (r v1397)) (j 20 (r v1398) (r v1399)))) (j 23 (j 22 (j 20 (r v1400) (r v1401)) (j 20 (r v1402) (r v1403))) (j 22 (j 20 (r v1404) (r v1405)) (j 20 (r v1406) (r v1407)))))) (j 10 (j 12 (j 23 (j 22 (j 20 (r v1417) (r v1418)) (j 20 (r v1419) (r v1420))) (j 22 (j 20 (r v1463) (r v1530)) (j 20 (r v1464) (r v1531)))) (j 23 (j 22 (j 20 (r v1425) (r v1426)) (j 20 (r v1427) (r v1428))) (j 22 (j 20 (r v1467) (r v1532)) (j 20 (r v1486) (r v1533))))) (j 23 (j 12 (j 22 (j 20 (r v1421) (r v1422)) (j 20 (r v1423) (r v1424))) (j 22 (j 20 (r v1429) (r v1430)) (j 20 (r v1431) (r v1432)))) (j 20 (j 12 (j 22 (r v1465) (r v1466)) (j 22 (r v1487) (r v1500))) o)))))) (by decide +kernel)
private theorem v1536 : ¬P 16517431565 104997026 :=
  win 128 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v1537 : ¬P 16517439757 104992930 :=
  win 128 (j 8 z (j 2 z o)) (by decide +kernel)
private theorem v1538 : ¬P 16517169423 105128160 :=
  win 64 (j 1 z o) (by decide +kernel)
private theorem v1539 : ¬P 16517431567 104997088 :=
  win 64 (j 1 z o) (by decide +kernel)
private theorem v1540 : ¬P 16517169455 105129152 :=
  win 1088 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem v1541 : ¬P 16550723887 72623296 :=
  win 1088 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem v1542 : ¬P 16517431599 104998080 :=
  win 1088 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem v1543 : ¬P 16550986031 72492224 :=
  win 1088 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem v1544 : ¬P 16550998511 72485888 :=
  win 2048 (j 6 (j 10 (j 26 (j 20 (j 12 (j 17 (j 22 z (r v1281)) (j 22 (r v1326) (r v1327))) (j 17 (j 22 (r v1282) (r v1283)) (j 22 (r v1328) (r v1329)))) z) (j 22 (j 12 (j 17 z (j 20 (r v1338) (r v1339))) (j 17 (j 20 (r v1340) (r v1341)) (j 20 (r v1342) (r v1343)))) (j 12 (j 17 (j 20 (r v1516) (r v1106)) (j 20 (r v1536) (r v1107))) (j 17 (j 20 (r v1517) (r v1108)) (j 20 (r v1537) (r v1109)))))) z) (j 12 (j 26 (j 20 (j 10 (j 17 (j 22 z (r v1285)) (j 22 (r v1332) (r v1333))) (j 17 (j 22 z (r v1456)) (j 22 (r v1502) (r v1503)))) z) (j 22 (j 17 z (j 10 (j 20 (r v1346) (r v1347)) (j 20 (r v1506) (r v1507)))) (j 10 (j 17 (j 20 (r v1538) (r v1112)) (j 20 (r v1539) (r v1113))) (j 17 (j 20 (r v1540) (r v1541)) (j 20 (r v1542) (r v1543)))))) o)) (by decide +kernel)
private theorem v1545 : ¬P 15300829679 1283726336 :=
  win 142606336 (j 32 z (j 28 z o)) (by decide +kernel)
private theorem v1546 : ¬P 15300830703 1283758080 :=
  win 142606336 (j 32 z (j 28 z o)) (by decide +kernel)
private theorem v1547 : ¬P 15300821261 1283465378 :=
  win 142606336 (j 32 z (j 28 z o)) (by decide +kernel)
private theorem v1548 : ¬P 15435038989 1153441954 :=
  win 8320 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v1549 : ¬P 13153345805 2290356386 :=
  win 2290089984 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem v1550 : ¬P 13161726221 2286166178 :=
  win 2281701376 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem v1551 : ¬P 13161734413 2286162082 :=
  win 2281701376 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem v1552 : ¬P 13295943949 2219057314 :=
  win 8320 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v1553 : ¬P 13295952141 2219053218 :=
  win 128 (j 8 z (j 2 z o)) (by decide +kernel)
private theorem v1554 : ¬P 15443436015 1145314304 :=
  win 2048 (j 6 (j 10 (j 18 (j 12 (j 26 (j 22 (j 30 (r v1233) z) z) (j 22 (j 30 z (r v1547)) (j 30 (r v1234) (r v1548)))) z) (j 22 (j 12 z (j 26 (j 30 (r v1549) z) (j 30 z (r v1175)))) (j 26 (j 30 (j 12 (r v1550) (r v1551)) z) (j 12 (j 30 (r v1552) (r v1177)) (j 30 (r v1553) (r v1179)))))) z) o) (by decide +kernel)
private theorem v1555 : ¬P 8858370415 4437585024 :=
  win 142606336 (j 28 z o) (by decide +kernel)
private theorem v1556 : ¬P 8858371439 4437616768 :=
  win 142606336 (j 28 z o) (by decide +kernel)
private theorem v1557 : ¬P 8992588143 4374670464 :=
  win 4366270464 (j 27 z (j 33 z o)) (by decide +kernel)
private theorem v1558 : ¬P 8992589167 4374702208 :=
  win 4366270464 (j 27 z (j 33 z o)) (by decide +kernel)
private theorem v1559 : ¬P 8866759023 4433652864 :=
  win 4299423744 (j 23 z (j 33 z o)) (by decide +kernel)
private theorem v1560 : ¬P 9000976751 4366544000 :=
  win 4366532608 (j 23 z (j 27 z (j 33 z o))) (by decide +kernel)
private theorem v1561 : ¬P 8866760047 4433684608 :=
  win 4299423744 (j 23 z (j 33 z o)) (by decide +kernel)
private theorem v1562 : ¬P 9000977775 4366575744 :=
  win 4366532608 (j 23 z (j 27 z (j 33 z o))) (by decide +kernel)
private theorem v1563 : ¬P 8858370543 4437588992 :=
  win 142606336 (j 28 z o) (by decide +kernel)
private theorem v1564 : ¬P 8992588271 4374674432 :=
  win 4366270464 (j 27 z (j 33 z o)) (by decide +kernel)
private theorem v1565 : ¬P 8858371567 4437620736 :=
  win 142606336 (j 28 z o) (by decide +kernel)
private theorem v1566 : ¬P 8992589295 4374706176 :=
  win 4366270464 (j 27 z (j 33 z o)) (by decide +kernel)
private theorem v1567 : ¬P 8858378735 4437842944 :=
  win 142606336 (j 28 z o) (by decide +kernel)
private theorem v1568 : ¬P 8858379759 4437874688 :=
  win 142606336 (j 28 z o) (by decide +kernel)
private theorem v1569 : ¬P 8866767343 4433648640 :=
  win 134217728 (j 28 z o) (by decide +kernel)
private theorem v1570 : ¬P 9000985071 4366539776 :=
  win 4366270464 (j 23 z (j 27 z (j 33 z o))) (by decide +kernel)
private theorem v1571 : ¬P 8866768367 4433680384 :=
  win 134217728 (j 28 z o) (by decide +kernel)
private theorem v1572 : ¬P 9000986095 4366571520 :=
  win 4366270464 (j 23 z (j 27 z (j 33 z o))) (by decide +kernel)
private theorem v1573 : ¬P 15443437039 1145346048 :=
  win 1073741824 (j 31 (j 12 (j 11 (j 15 (j 22 (j 18 (j 26 (r v1439) z) z) (j 18 (j 26 z (r v1440)) (j 26 (r v1441) (r v1442)))) z) (j 22 (j 18 (j 26 (j 15 (r v1555) (r v1556)) z) z) (j 18 (j 26 z (j 15 (r v1557) (r v1558))) (j 15 (j 26 (r v1559) (r v1560)) (j 26 (r v1561) (r v1562)))))) (j 11 (j 15 (j 18 (j 22 (j 26 (r v1443) z) (j 26 z (r v1444))) (j 22 (j 26 (r v1445) z) (j 26 (r v1446) (r v1447)))) z) (j 18 (j 15 (j 22 (j 26 (r v1563) z) (j 26 z (r v1564))) (j 22 (j 26 (r v1565) z) (j 26 z (r v1566)))) (j 22 (j 26 (j 15 (r v1567) (r v1568)) z) (j 15 (j 26 (r v1569) (r v1570)) (j 26 (r v1571) (r v1572))))))) o) (by decide +kernel)
private theorem v1574 : ¬P 15301095919 1283591168 :=
  win 134217728 (j 32 z (j 28 z o)) (by decide +kernel)
private theorem v1575 : ¬P 15301096943 1283622912 :=
  win 134217728 (j 32 z (j 28 z o)) (by decide +kernel)
private theorem v1576 : ¬P 8858640783 4437708896 :=
  win 4294967296 (j 33 z o) (by decide +kernel)
private theorem v1577 : ¬P 8858640815 4437709888 :=
  win 4294967296 (j 33 z o) (by decide +kernel)
private theorem v1578 : ¬P 8867029391 4433514592 :=
  win 134217728 (j 28 z o) (by decide +kernel)
private theorem v1579 : ¬P 9001247119 4366405728 :=
  win 4366270464 (j 23 z (j 27 z (j 33 z o))) (by decide +kernel)
private theorem v1580 : ¬P 8867029423 4433515584 :=
  win 134217728 (j 28 z o) (by decide +kernel)
private theorem v1581 : ¬P 9001247151 4366406720 :=
  win 4366270464 (j 23 z (j 27 z (j 33 z o))) (by decide +kernel)
private theorem v1582 : ¬P 8858378703 4437841952 :=
  win 142606336 (j 28 z o) (by decide +kernel)
private theorem v1583 : ¬P 8866767311 4433647648 :=
  win 134217728 (j 28 z o) (by decide +kernel)
private theorem v1584 : ¬P 9000985039 4366538784 :=
  win 4366270464 (j 23 z (j 27 z (j 33 z o))) (by decide +kernel)
private theorem v1585 : ¬P 8858644943 4437706784 :=
  win 4294967296 (j 33 z o) (by decide +kernel)
private theorem v1586 : ¬P 8858644975 4437707776 :=
  win 4294967296 (j 33 z o) (by decide +kernel)
private theorem v1587 : ¬P 8867033551 4433512480 :=
  win 134217728 (j 28 z o) (by decide +kernel)
private theorem v1588 : ¬P 9001251279 4366403616 :=
  win 4366270464 (j 23 z (j 27 z (j 33 z o))) (by decide +kernel)
private theorem v1589 : ¬P 8867033583 4433513472 :=
  win 134217728 (j 28 z o) (by decide +kernel)
private theorem v1590 : ¬P 9001251311 4366404608 :=
  win 4366270464 (j 23 z (j 27 z (j 33 z o))) (by decide +kernel)
private theorem v1591 : ¬P 15443702255 1145179136 :=
  win 1073741824 (j 31 (j 11 (j 22 (j 26 (j 10 (j 17 (r v1229) (r v1576)) (j 17 (r v1445) (r v1577))) z) (j 10 (j 17 (j 26 (r v1230) (r v1231)) (j 26 (r v1578) (r v1579))) (j 17 (j 26 (r v1446) (r v1447)) (j 26 (r v1580) (r v1581))))) (j 17 (j 22 (j 26 (j 10 (r v1582) (r v1567)) z) (j 10 (j 26 (r v1583) (r v1584)) (j 26 (r v1569) (r v1570)))) (j 22 (j 26 (j 10 (r v1585) (r v1586)) z) (j 10 (j 26 (r v1587) (r v1588)) (j 26 (r v1589) (r v1590)))))) o) (by decide +kernel)
private theorem v1592 : ¬P 8858645999 4437739520 :=
  win 4294967296 (j 33 z o) (by decide +kernel)
private theorem v1593 : ¬P 8867034607 4433545216 :=
  win 134217728 (j 28 z o) (by decide +kernel)
private theorem v1594 : ¬P 9001252335 4366436352 :=
  win 4366270464 (j 23 z (j 27 z (j 33 z o))) (by decide +kernel)
private theorem v1595 : ¬P 15443703279 1145210880 :=
  win 1073741824 (j 31 (j 11 (j 15 (j 22 (j 26 (j 17 (r v1445) (r v1577)) z) (j 17 (j 26 (r v1446) (r v1447)) (j 26 (r v1580) (r v1581)))) z) (j 17 (j 22 (j 26 (j 15 (r v1567) (r v1568)) z) (j 15 (j 26 (r v1569) (r v1570)) (j 26 (r v1571) (r v1572)))) (j 22 (j 26 (j 15 (r v1586) (r v1592)) z) (j 15 (j 26 (r v1589) (r v1590)) (j 26 (r v1593) (r v1594)))))) o) (by decide +kernel)
private theorem v1596 : ¬P 16550999535 72517632 :=
  win 1048576 (j 25 (j 26 z (j 11 (j 15 (j 22 (j 17 (r v1437) (r v1438)) (j 17 (r v1448) (r v1453))) z) (j 17 (j 22 (j 15 (r v1545) (r v1546)) (j 15 (r v1554) (r v1573))) (j 22 (j 15 (r v1574) (r v1575)) (j 15 (r v1591) (r v1595)))))) o) (by decide +kernel)
private theorem v1597 : ¬P 14227354063 2323777568 :=
  win 134217728 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem v1598 : ¬P 14235742671 2319583264 :=
  win 134217728 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem v1599 : ¬P 14227354095 2323778560 :=
  win 134217728 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem v1600 : ¬P 14235742703 2319584256 :=
  win 134217728 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem v1601 : ¬P 16374571471 243537952 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem v1602 : ¬P 16408125903 211032096 :=
  win 68157440 (j 31 z (j 25 z o)) (by decide +kernel)
private theorem v1603 : ¬P 16374571503 243538944 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem v1604 : ¬P 16408125935 211033088 :=
  win 68157440 (j 31 z (j 25 z o)) (by decide +kernel)
private theorem v1605 : ¬P 16374837711 243402784 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem v1606 : ¬P 16408392143 210896928 :=
  win 68157440 (j 31 z (j 25 z o)) (by decide +kernel)
private theorem v1607 : ¬P 16374837743 243403776 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem v1608 : ¬P 16408392175 210897920 :=
  win 68157440 (j 31 z (j 25 z o)) (by decide +kernel)
private theorem v1609 : ¬P 16622301679 3279872 :=
  win 2097152 (j 26 (j 20 (j 11 (j 10 (j 17 (j 22 (r v1287) (r v1288)) (j 22 (r v1336) (r v1337))) (j 17 (j 22 (r v1458) (r v1459)) (j 22 (r v1504) (r v1505)))) (j 17 (j 10 (j 22 (r v1525) (r v1526)) (j 22 (r v1527) (r v1528))) (j 10 (j 22 (r v1597) (r v1598)) (j 22 (r v1599) (r v1600))))) z) (j 22 (j 11 (j 10 (j 17 (j 20 (r v1352) (r v1353)) (j 20 (r v1354) (r v1355))) (j 17 (j 20 (r v1508) (r v1509)) (j 20 (r v1510) (r v1511)))) (j 17 (j 10 (j 20 (r v1601) (r v1602)) (j 20 (r v1603) (r v1604))) (j 10 (j 20 (r v1605) (r v1606)) (j 20 (r v1607) (r v1608))))) o)) (by decide +kernel)
private theorem v1610 : P 16623351279 2263040 :=
  lose (j 11 (j 21 (j 15 (j 17 (r v1433) (r v1454)) z) (j 17 (j 15 (r v1460) (r v1501)) (j 15 (r v1512) (r v1513)))) (j 17 (j 15 (j 21 (r v1518) (r v1529)) (j 21 (r v1534) (r v1535))) (j 21 (j 15 (r v1544) (r v1596)) (j 15 (r v1609) o)))) (by decide +kernel)
private theorem v1611 : ¬P 14227353600 2323777792 :=
  win 256 (j 13 z o) (by decide +kernel)
private theorem v1612 : ¬P 15301095424 1283590400 :=
  win 256 (j 13 z o) (by decide +kernel)
private theorem v1613 : ¬P 16374837248 243403008 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem v1614 : ¬P 14227349760 2323779592 :=
  win 4096 (j 13 z o) (by decide +kernel)
private theorem v1615 : ¬P 15301091584 1283592200 :=
  win 4096 (j 13 z o) (by decide +kernel)
private theorem v1616 : ¬P 16374833408 243404808 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem v1617 : ¬P 14227353856 2323777544 :=
  win 133128 (j 8 z (j 12 z (j 18 z o))) (by decide +kernel)
private theorem v1618 : ¬P 15301095680 1283590152 :=
  win 133128 (j 8 z (j 12 z (j 18 z o))) (by decide +kernel)
private theorem v1619 : ¬P 16374837504 243402760 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem v1620 : ¬P 14235742208 2319583488 :=
  win 256 (j 13 z o) (by decide +kernel)
private theorem v1621 : ¬P 14235873280 2319517952 :=
  win 65792 (j 13 z (j 17 z o)) (by decide +kernel)
private theorem v1622 : ¬P 14235738368 2319585288 :=
  win 4096 (j 13 z o) (by decide +kernel)
private theorem v1623 : ¬P 14235869440 2319519752 :=
  win 4263936 (j 13 z (j 23 z (j 17 z o))) (by decide +kernel)
private theorem v1624 : ¬P 14235742464 2319583240 :=
  win 133128 (j 18 z (j 8 z (j 12 z o))) (by decide +kernel)
private theorem v1625 : ¬P 14235873536 2319517704 :=
  win 134217728 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem v1626 : ¬P 15443701760 1145178368 :=
  win 256 (j 13 z o) (by decide +kernel)
private theorem v1627 : ¬P 16517443584 104990976 :=
  win 256 (j 13 z o) (by decide +kernel)
private theorem v1628 : ¬P 15443832832 1145112832 :=
  win 65792 (j 13 z (j 17 z o)) (by decide +kernel)
private theorem v1629 : ¬P 16517574656 104925440 :=
  win 65792 (j 13 z (j 17 z o)) (by decide +kernel)
private theorem v1630 : ¬P 15443697920 1145180168 :=
  win 4096 (j 13 z o) (by decide +kernel)
private theorem v1631 : ¬P 16517439744 104992776 :=
  win 4096 (j 13 z o) (by decide +kernel)
private theorem v1632 : ¬P 13161988096 2286034944 :=
  win 2281840640 (j 28 z (j 18 z (j 32 z o))) (by decide +kernel)
private theorem v1633 : ¬P 13162119168 2285973504 :=
  win 4263936 (j 23 z (j 17 z o)) (by decide +kernel)
private theorem v1634 : ¬P 13296205824 2218926080 :=
  win 139264 (j 18 (j 22 (j 26 (j 31 (r v663) (r v660)) z) (j 26 z (j 31 (r v664) (r v665)))) o) (by decide +kernel)
private theorem v1635 : ¬P 13296336896 2218864640 :=
  win 8192 (j 18 z o) (by decide +kernel)
private theorem v1636 : ¬P 15443820544 1145122816 :=
  win 8192 (j 18 z o) (by decide +kernel)
private theorem v1637 : ¬P 15443828992 1145114632 :=
  win 8 (j 8 (j 22 (j 12 (j 16 (j 26 (j 30 (r v812) z) (j 30 z (r v649))) z) z) (j 26 (j 30 (j 12 (j 16 (r v1632) z) (j 16 z (r v1633))) z) (j 12 (j 16 (j 30 (r v1634) (r v668)) z) (j 16 z (j 30 (r v1635) (r v1636)))))) o) (by decide +kernel)
private theorem v1638 : ¬P 14235468032 2319720456 :=
  win 134217728 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem v1639 : ¬P 8858370304 4437581832 :=
  win 142606336 (j 28 z o) (by decide +kernel)
private theorem v1640 : ¬P 8992588032 4374667272 :=
  win 4366270464 (j 27 z (j 33 z o)) (by decide +kernel)
private theorem v1641 : ¬P 8866758912 4433649672 :=
  win 4299423744 (j 23 z (j 33 z o)) (by decide +kernel)
private theorem v1642 : ¬P 9000976640 4366540808 :=
  win 4366532608 (j 23 z (j 27 z (j 33 z o))) (by decide +kernel)
private theorem v1643 : ¬P 15443427584 1145315336 :=
  win 1073741824 (j 31 (j 3 z (j 13 z (j 22 (j 18 (j 26 (r v1639) z) z) (j 18 (j 26 z (r v1640)) (j 26 (r v1641) (r v1642)))))) o) (by decide +kernel)
private theorem v1644 : ¬P 12884902144 2550145032 :=
  win 2281701376 (j 32 z o) (by decide +kernel)
private theorem v1645 : ¬P 15032385792 1543512072 :=
  win 1409286144 (j 33 z (j 31 z o)) (by decide +kernel)
private theorem v1646 : ¬P 13019119872 2487230472 :=
  win 339738624 (j 27 z (j 33 z o)) (by decide +kernel)
private theorem v1647 : ¬P 15166603520 1413488648 :=
  win 1413480448 (j 27 z (j 33 z (j 31 z o))) (by decide +kernel)
private theorem v1648 : ¬P 13153337600 2290098184 :=
  win 2290089984 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem v1649 : ¬P 13287555328 2227183624 :=
  win 2155872256 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem v1650 : ¬P 16517169408 105127944 :=
  win 33816576 (j 23 (j 3 z (j 13 z (j 26 (j 22 (j 30 (r v1644) z) z) (j 22 (j 30 z (r v1645)) (j 30 (r v1646) (r v1647)))))) (j 30 (j 3 z (j 13 z (j 22 (j 26 (r v1648) z) (j 26 z (r v1649))))) o)) (by decide +kernel)
private theorem v1651 : ¬P 16517570816 104927240 :=
  win 69632 (j 13 z (j 17 (j 22 z (j 3 z (j 26 (j 25 z (r v1638)) (j 25 (r v1643) (r v1650))))) o)) (by decide +kernel)
private theorem v1652 : ¬P 15443702016 1145178120 :=
  win 133128 (j 18 z (j 8 z (j 12 z o))) (by decide +kernel)
private theorem v1653 : ¬P 16517443840 104990728 :=
  win 133128 (j 18 z (j 8 z (j 12 z o))) (by decide +kernel)
private theorem v1654 : ¬P 15443833088 1145112584 :=
  win 2056 (j 12 (j 8 (j 16 (j 22 (j 26 (j 30 (r v812) z) (j 30 z (r v649))) (j 26 (j 30 (r v1632) z) (j 30 (r v1634) (r v668)))) z) z) (j 8 (j 22 z (j 16 z (j 26 (j 30 (r v1633) z) (j 30 (r v1635) (r v1636))))) o)) (by decide +kernel)
private theorem v1655 : P 16517574912 104925192 :=
  lose (j 22 (j 16 (j 3 (j 11 (j 26 (j 25 z (r v627)) (j 25 (r v628) (r v629))) (j 26 (j 25 z (r v1611)) (j 25 (r v1612) (r v1613)))) (j 11 (j 26 (j 25 z (r v1614)) (j 25 (r v1615) (r v1616))) (j 26 (j 25 z (r v1617)) (j 25 (r v1618) (r v1619))))) z) (j 26 (j 25 z (j 3 (j 11 (j 16 (r v639) (r v640)) (j 16 (r v1620) (r v1621))) (j 11 (j 16 (r v1622) (r v1623)) (j 16 (r v1624) (r v1625))))) (j 3 (j 11 (j 16 (j 25 (r v792) (r v793)) (j 25 (r v804) (r v806))) (j 16 (j 25 (r v1626) (r v1627)) (j 25 (r v1628) (r v1629)))) (j 11 (j 16 (j 25 (r v1630) (r v1631)) (j 25 (r v1637) (r v1651))) (j 16 (j 25 (r v1652) (r v1653)) (j 25 (r v1654) o)))))) (by decide +kernel)
private theorem v1656 : ¬P 530839773184 1145180416 :=
  win 131072 (j 18 z o) (by decide +kernel)
private theorem v1657 : ¬P 531913515008 104993024 :=
  win 131072 (j 18 z o) (by decide +kernel)
private theorem v1658 : ¬P 489626533888 41079152640 :=
  win 4563402752 (j 37 z (j 33 z o)) (by decide +kernel)
private theorem v1659 : ¬P 523986272256 7793156096 :=
  win 2147483648 (j 36 z o) (by decide +kernel)
private theorem v1660 : ¬P 526133755904 5712781312 :=
  win 5704253440 (j 37 z (j 33 z (j 31 z (j 35 z o)))) (by decide +kernel)
private theorem v1661 : ¬P 530839904256 1145114880 :=
  win 4264192 (j 23 z (j 13 z (j 17 z (j 27 (j 30 (j 26 (r v1658) z) (j 26 (r v1659) (r v1660))) o)))) (by decide +kernel)
private theorem v1662 : ¬P 283468103680 142010884096 :=
  win 4563402752 (j 33 z o) (by decide +kernel)
private theorem v1663 : ¬P 283736539136 141876666368 :=
  win 4294967296 (j 33 z o) (by decide +kernel)
private theorem v1664 : ¬P 288031506432 139729182720 :=
  win 139720654848 (j 28 z (j 32 z (j 38 z o))) (by decide +kernel)
private theorem v1665 : ¬P 494189936640 36649967616 :=
  win 34359738368 (j 36 (j 23 z (j 13 z (j 17 z (j 27 (j 31 (r v1662) z) (j 31 (r v1663) (r v1664)))))) o) (by decide +kernel)
private theorem v1666 : ¬P 531913646080 104927488 :=
  win 37818624 (j 23 z (j 13 z (j 17 z (j 27 (j 30 (j 26 (r v1658) z) (j 26 (r v1659) (r v1660))) (j 30 (j 26 (r v1665) z) o))))) (by decide +kernel)
private theorem v1667 : ¬P 530839777280 1145178368 :=
  win 256 (j 13 z o) (by decide +kernel)
private theorem v1668 : ¬P 531913519104 104990976 :=
  win 256 (j 13 z o) (by decide +kernel)
private theorem v1669 : ¬P 530839908352 1145112832 :=
  win 65792 (j 13 z (j 17 z o)) (by decide +kernel)
private theorem v1670 : ¬P 531913650176 104925440 :=
  win 65792 (j 13 z (j 17 z o)) (by decide +kernel)
private theorem v1671 : ¬P 530839773440 1145180168 :=
  win 4096 (j 13 z o) (by decide +kernel)
private theorem v1672 : ¬P 531913515264 104992776 :=
  win 4096 (j 13 z o) (by decide +kernel)
private theorem v1673 : ¬P 489626534144 41079152648 :=
  win 4563402752 (j 37 z (j 33 z o)) (by decide +kernel)
private theorem v1674 : ¬P 523986272512 7793156104 :=
  win 2147483648 (j 36 z o) (by decide +kernel)
private theorem v1675 : ¬P 526133756160 5712781320 :=
  win 5704253440 (j 37 z (j 33 z (j 31 z (j 35 z o)))) (by decide +kernel)
private theorem v1676 : ¬P 530839904512 1145114632 :=
  win 4263936 (j 13 z (j 23 z (j 17 z (j 27 (j 3 z (j 30 (j 26 (r v1673) z) (j 26 (r v1674) (r v1675)))) o)))) (by decide +kernel)
private theorem v1677 : ¬P 283468103936 142010884104 :=
  win 4563402752 (j 33 z o) (by decide +kernel)
private theorem v1678 : ¬P 283736539392 141876666376 :=
  win 4294967296 (j 33 z o) (by decide +kernel)
private theorem v1679 : ¬P 288031506688 139729182728 :=
  win 139720654848 (j 28 z (j 32 z (j 38 z o))) (by decide +kernel)
private theorem v1680 : ¬P 494189936896 36649967624 :=
  win 34359738368 (j 36 (j 13 z (j 23 z (j 3 z (j 17 z (j 27 (j 31 (r v1677) z) (j 31 (r v1678) (r v1679))))))) o) (by decide +kernel)
private theorem v1681 : ¬P 531913646336 104927240 :=
  win 37818368 (j 13 z (j 23 z (j 17 z (j 27 (j 3 z (j 30 (j 26 (r v1673) z) (j 26 (r v1674) (r v1675)))) (j 30 (j 3 z (j 26 (r v1680) z)) o))))) (by decide +kernel)
private theorem v1682 : ¬P 530839777536 1145178120 :=
  win 133128 (j 18 z (j 8 z (j 12 z o))) (by decide +kernel)
private theorem v1683 : ¬P 531913519360 104990728 :=
  win 133128 (j 18 z (j 8 z (j 12 z o))) (by decide +kernel)
private theorem v1684 : ¬P 455266803712 74365145344 :=
  win 8519680 (j 18 z o) (by decide +kernel)
private theorem v1685 : ¬P 489626542080 41079148800 :=
  win 8519680 (j 18 z o) (by decide +kernel)
private theorem v1686 : ¬P 523986280448 7793152256 :=
  win 8519680 (j 18 z o) (by decide +kernel)
private theorem v1687 : ¬P 455266807808 74365143296 :=
  win 8521728 (j 12 z (j 18 z o)) (by decide +kernel)
private theorem v1688 : ¬P 489626546176 41079146752 :=
  win 8521728 (j 12 z (j 18 z o)) (by decide +kernel)
private theorem v1689 : ¬P 523986284544 7793150208 :=
  win 8521728 (j 12 z (j 18 z o)) (by decide +kernel)
private theorem v1690 : ¬P 455266803968 74365145096 :=
  win 8519688 (j 8 z (j 18 z o)) (by decide +kernel)
private theorem v1691 : ¬P 489626542336 41079148552 :=
  win 8519688 (j 8 z (j 18 z o)) (by decide +kernel)
private theorem v1692 : ¬P 523986280704 7793152008 :=
  win 8519688 (j 8 z (j 18 z o)) (by decide +kernel)
private theorem v1693 : ¬P 455266808064 74365143048 :=
  win 8521736 (j 8 z (j 12 z (j 18 z o))) (by decide +kernel)
private theorem v1694 : ¬P 489626546432 41079146504 :=
  win 8521736 (j 8 z (j 12 z (j 18 z o))) (by decide +kernel)
private theorem v1695 : ¬P 523986284800 7793149960 :=
  win 8521736 (j 8 z (j 12 z (j 18 z o))) (by decide +kernel)
private theorem v1696 : ¬P 455275192320 74360951040 :=
  win 4198656 (j 13 z (j 23 z o)) (by decide +kernel)
private theorem v1697 : ¬P 489634930688 41074954496 :=
  win 4198656 (j 13 z (j 23 z o)) (by decide +kernel)
private theorem v1698 : ¬P 523994669056 7788957952 :=
  win 4198656 (j 13 z (j 23 z o)) (by decide +kernel)
private theorem v1699 : ¬P 455275323392 74360885504 :=
  win 4264192 (j 13 z (j 17 z (j 23 z o))) (by decide +kernel)
private theorem v1700 : ¬P 489635061760 41074888960 :=
  win 4264192 (j 13 z (j 17 z (j 23 z o))) (by decide +kernel)
private theorem v1701 : ¬P 523994800128 7788892416 :=
  win 4264192 (j 13 z (j 17 z (j 23 z o))) (by decide +kernel)
private theorem v1702 : ¬P 455275196416 74360948992 :=
  win 256 (j 13 z o) (by decide +kernel)
private theorem v1703 : ¬P 489634934784 41074952448 :=
  win 256 (j 13 z o) (by decide +kernel)
private theorem v1704 : ¬P 523994673152 7788955904 :=
  win 2147483648 (j 36 z o) (by decide +kernel)
private theorem v1705 : ¬P 455275327488 74360883456 :=
  win 65792 (j 13 z (j 17 z o)) (by decide +kernel)
private theorem v1706 : ¬P 489635065856 41074886912 :=
  win 65792 (j 13 z (j 17 z o)) (by decide +kernel)
private theorem v1707 : ¬P 523994804224 7788890368 :=
  win 2147483648 (j 36 z o) (by decide +kernel)
private theorem v1708 : ¬P 455275192576 74360950792 :=
  win 131072 (j 18 z o) (by decide +kernel)
private theorem v1709 : ¬P 489634930944 41074954248 :=
  win 131072 (j 18 z o) (by decide +kernel)
private theorem v1710 : ¬P 523994669312 7788957704 :=
  win 2147483648 (j 36 z o) (by decide +kernel)
private theorem v1711 : ¬P 455275323648 74360885256 :=
  win 4263936 (j 13 z (j 17 z (j 23 z o))) (by decide +kernel)
private theorem v1712 : ¬P 489635062016 41074888712 :=
  win 4263936 (j 13 z (j 17 z (j 23 z o))) (by decide +kernel)
private theorem v1713 : ¬P 523994800384 7788892168 :=
  win 2147483648 (j 36 z o) (by decide +kernel)
private theorem v1714 : ¬P 455275196672 74360948744 :=
  win 133128 (j 18 z (j 8 z (j 12 z o))) (by decide +kernel)
private theorem v1715 : ¬P 489634935040 41074952200 :=
  win 133128 (j 18 z (j 8 z (j 12 z o))) (by decide +kernel)
private theorem v1716 : ¬P 523994673408 7788955656 :=
  win 2147483648 (j 36 z o) (by decide +kernel)
private theorem v1717 : ¬P 455275327744 74360883208 :=
  win 4294967296 (j 33 z (j 37 z o)) (by decide +kernel)
private theorem v1718 : ¬P 489635066112 41074886664 :=
  win 4294967296 (j 37 z (j 33 z o)) (by decide +kernel)
private theorem v1719 : ¬P 523994804480 7788890120 :=
  win 2147483648 (j 36 z o) (by decide +kernel)
private theorem v1720 : ¬P 455535239168 74230927616 :=
  win 4352 (j 13 z o) (by decide +kernel)
private theorem v1721 : ¬P 455535243264 74230925568 :=
  win 256 (j 13 z o) (by decide +kernel)
private theorem v1722 : ¬P 455535239424 74230927368 :=
  win 4096 (j 13 z o) (by decide +kernel)
private theorem v1723 : ¬P 455535243520 74230925320 :=
  win 133128 (j 8 z (j 12 z (j 18 z o))) (by decide +kernel)
private theorem v1724 : ¬P 455543627776 74226733312 :=
  win 4198656 (j 23 z (j 13 z o)) (by decide +kernel)
private theorem v1725 : ¬P 455543758848 74226667776 :=
  win 4264192 (j 23 z (j 13 z (j 17 z o))) (by decide +kernel)
private theorem v1726 : ¬P 455543631872 74226731264 :=
  win 256 (j 13 z o) (by decide +kernel)
private theorem v1727 : ¬P 455543762944 74226665728 :=
  win 65792 (j 13 z (j 17 z o)) (by decide +kernel)
private theorem v1728 : ¬P 455543628032 74226733064 :=
  win 4096 (j 13 z o) (by decide +kernel)
private theorem v1729 : ¬P 455543759104 74226667528 :=
  win 4263936 (j 13 z (j 23 z (j 17 z o))) (by decide +kernel)
private theorem v1730 : ¬P 455543632128 74226731016 :=
  win 133128 (j 18 z (j 8 z (j 12 z o))) (by decide +kernel)
private theorem v1731 : ¬P 455543763200 74226665480 :=
  win 4294967296 (j 33 z (j 37 z o)) (by decide +kernel)
private theorem v1732 : ¬P 530839908608 1145112584 :=
  win 67108864 (j 27 (j 22 (j 16 (j 3 (j 11 (j 31 (j 30 z (r v1684)) (j 30 (r v1685) (r v1686))) (j 31 (j 30 z (r v1687)) (j 30 (r v1688) (r v1689)))) (j 11 (j 31 (j 30 z (r v1690)) (j 30 (r v1691) (r v1692))) (j 31 (j 30 z (r v1693)) (j 30 (r v1694) (r v1695))))) z) (j 3 (j 11 (j 16 (j 31 (j 30 z (r v1696)) (j 30 (r v1697) (r v1698))) (j 31 (j 30 z (r v1699)) (j 30 (r v1700) (r v1701)))) (j 16 (j 31 (j 30 z (r v1702)) (j 30 (r v1703) (r v1704))) (j 31 (j 30 z (r v1705)) (j 30 (r v1706) (r v1707))))) (j 11 (j 16 (j 31 (j 30 z (r v1708)) (j 30 (r v1709) (r v1710))) (j 31 (j 30 z (r v1711)) (j 30 (r v1712) (r v1713)))) (j 16 (j 31 (j 30 z (r v1714)) (j 30 (r v1715) (r v1716))) (j 31 (j 30 z (r v1717)) (j 30 (r v1718) (r v1719))))))) (j 31 (j 30 z (j 22 (j 16 (j 3 (j 11 (r v1720) (r v1721)) (j 11 (r v1722) (r v1723))) z) (j 3 (j 11 (j 16 (r v1724) (r v1725)) (j 16 (r v1726) (r v1727))) (j 11 (j 16 (r v1728) (r v1729)) (j 16 (r v1730) (r v1731)))))) o)) (by decide +kernel)
private theorem v1733 : ¬P 494189944832 36649963776 :=
  win 4352 (j 13 z o) (by decide +kernel)
private theorem v1734 : ¬P 494189948928 36649961728 :=
  win 256 (j 13 z o) (by decide +kernel)
private theorem v1735 : ¬P 494189945088 36649963528 :=
  win 4096 (j 13 z o) (by decide +kernel)
private theorem v1736 : ¬P 494189949184 36649961480 :=
  win 133128 (j 8 z (j 12 z (j 18 z o))) (by decide +kernel)
private theorem v1737 : ¬P 494198333440 36645769472 :=
  win 4198656 (j 23 z (j 13 z o)) (by decide +kernel)
private theorem v1738 : ¬P 494332551168 36578660608 :=
  win 131072 (j 18 z o) (by decide +kernel)
private theorem v1739 : ¬P 494198464512 36645703936 :=
  win 4264192 (j 23 z (j 13 z (j 17 z o))) (by decide +kernel)
private theorem v1740 : ¬P 420907057152 73291407360 :=
  win 73282879488 (j 33 z (j 37 z o)) (by decide +kernel)
private theorem v1741 : ¬P 494332682240 36578595072 :=
  win 71373056 (j 23 z (j 13 z (j 17 z (j 27 (j 31 (j 35 (r v1740) z) (j 35 z (r v1658))) o)))) (by decide +kernel)
private theorem v1742 : ¬P 494198337536 36645767424 :=
  win 256 (j 13 z o) (by decide +kernel)
private theorem v1743 : ¬P 494332555264 36578658560 :=
  win 256 (j 13 z o) (by decide +kernel)
private theorem v1744 : ¬P 494198468608 36645701888 :=
  win 65792 (j 13 z (j 17 z o)) (by decide +kernel)
private theorem v1745 : ¬P 494332686336 36578593024 :=
  win 65792 (j 13 z (j 17 z o)) (by decide +kernel)
private theorem v1746 : ¬P 494198333696 36645769224 :=
  win 4096 (j 13 z o) (by decide +kernel)
private theorem v1747 : ¬P 494332551424 36578660360 :=
  win 4096 (j 13 z o) (by decide +kernel)
private theorem v1748 : ¬P 494198464768 36645703688 :=
  win 4263936 (j 13 z (j 23 z (j 17 z o))) (by decide +kernel)
private theorem v1749 : ¬P 420907057408 73291407368 :=
  win 73282879488 (j 33 z (j 37 z o)) (by decide +kernel)
private theorem v1750 : ¬P 494332682496 36578594824 :=
  win 71372800 (j 13 z (j 23 z (j 17 z (j 27 (j 3 z (j 31 (j 35 (r v1749) z) (j 35 z (r v1673)))) o)))) (by decide +kernel)
private theorem v1751 : ¬P 494198337792 36645767176 :=
  win 133128 (j 18 z (j 8 z (j 12 z o))) (by decide +kernel)
private theorem v1752 : ¬P 494332555520 36578658312 :=
  win 133128 (j 18 z (j 8 z (j 12 z o))) (by decide +kernel)
private theorem v1753 : ¬P 283468111872 142010880256 :=
  win 4571922432 (j 18 z (j 33 z o)) (by decide +kernel)
private theorem v1754 : ¬P 283468115968 142010878208 :=
  win 4571924480 (j 12 z (j 18 z (j 33 z o))) (by decide +kernel)
private theorem v1755 : ¬P 283468112128 142010880008 :=
  win 4571922440 (j 8 z (j 18 z (j 33 z o))) (by decide +kernel)
private theorem v1756 : ¬P 283468116224 142010877960 :=
  win 4571924488 (j 8 z (j 12 z (j 18 z (j 33 z o)))) (by decide +kernel)
private theorem v1757 : ¬P 283736547328 141876662528 :=
  win 4352 (j 13 z o) (by decide +kernel)
private theorem v1758 : ¬P 288031514624 139729178880 :=
  win 4352 (j 13 z o) (by decide +kernel)
private theorem v1759 : ¬P 283736551424 141876660480 :=
  win 137581692928 (j 12 z (j 18 z (j 28 z (j 38 z o)))) (by decide +kernel)
private theorem v1760 : ¬P 288031518720 139729176832 :=
  win 139729176576 (j 12 z (j 18 z (j 28 z (j 32 z (j 38 z o))))) (by decide +kernel)
private theorem v1761 : ¬P 283736547584 141876662280 :=
  win 137581690888 (j 8 z (j 18 z (j 28 z (j 38 z o)))) (by decide +kernel)
private theorem v1762 : ¬P 288031514880 139729178632 :=
  win 139729174536 (j 8 z (j 18 z (j 28 z (j 32 z (j 38 z o))))) (by decide +kernel)
private theorem v1763 : ¬P 283736551680 141876660232 :=
  win 137581692936 (j 8 z (j 12 z (j 18 z (j 28 z (j 38 z o))))) (by decide +kernel)
private theorem v1764 : ¬P 288031518976 139729176584 :=
  win 139729176584 (j 8 z (j 12 z (j 18 z (j 28 z (j 32 z (j 38 z o)))))) (by decide +kernel)
private theorem v1765 : ¬P 283476500480 142006685952 :=
  win 4567601408 (j 13 z (j 23 z (j 33 z o))) (by decide +kernel)
private theorem v1766 : ¬P 283476631552 142006620416 :=
  win 4567666944 (j 13 z (j 17 z (j 23 z (j 33 z o)))) (by decide +kernel)
private theorem v1767 : ¬P 283476504576 142006683904 :=
  win 4567597312 (j 13 z (j 23 z (j 33 z o))) (by decide +kernel)
private theorem v1768 : ¬P 283476635648 142006618368 :=
  win 4567662848 (j 13 z (j 17 z (j 23 z (j 33 z o)))) (by decide +kernel)
private theorem v1769 : ¬P 283476500736 142006685704 :=
  win 4567601152 (j 13 z (j 23 z (j 33 z o))) (by decide +kernel)
private theorem v1770 : ¬P 283476631808 142006620168 :=
  win 4567666688 (j 13 z (j 17 z (j 23 z (j 33 z o)))) (by decide +kernel)
private theorem v1771 : ¬P 283476504832 142006683656 :=
  win 137438953472 (j 38 z o) (by decide +kernel)
private theorem v1772 : ¬P 283476635904 142006618120 :=
  win 137438953472 (j 38 z o) (by decide +kernel)
private theorem v1773 : ¬P 283744935936 141872468224 :=
  win 4198656 (j 23 z (j 13 z o)) (by decide +kernel)
private theorem v1774 : ¬P 288039903232 139724984576 :=
  win 4198656 (j 23 z (j 13 z o)) (by decide +kernel)
private theorem v1775 : ¬P 283745067008 141872402688 :=
  win 4264192 (j 23 z (j 13 z (j 17 z o))) (by decide +kernel)
private theorem v1776 : ¬P 288040034304 139724919040 :=
  win 4264192 (j 23 z (j 13 z (j 17 z o))) (by decide +kernel)
private theorem v1777 : ¬P 283744940032 141872466176 :=
  win 4294967296 (j 33 z o) (by decide +kernel)
private theorem v1778 : ¬P 288039907328 139724982528 :=
  win 256 (j 13 z o) (by decide +kernel)
private theorem v1779 : ¬P 283745071104 141872400640 :=
  win 4294967296 (j 33 z o) (by decide +kernel)
private theorem v1780 : ¬P 288040038400 139724916992 :=
  win 65792 (j 13 z (j 17 z o)) (by decide +kernel)
private theorem v1781 : ¬P 283744936192 141872467976 :=
  win 4294967296 (j 33 z o) (by decide +kernel)
private theorem v1782 : ¬P 288039903488 139724984328 :=
  win 4096 (j 13 z o) (by decide +kernel)
private theorem v1783 : ¬P 283745067264 141872402440 :=
  win 4294967296 (j 33 z o) (by decide +kernel)
private theorem v1784 : ¬P 288040034560 139724918792 :=
  win 139720654848 (j 28 z (j 32 z (j 38 z o))) (by decide +kernel)
private theorem v1785 : ¬P 283744940288 141872465928 :=
  win 4294967296 (j 33 z o) (by decide +kernel)
private theorem v1786 : ¬P 288039907584 139724982280 :=
  win 139720654848 (j 28 z (j 32 z (j 38 z o))) (by decide +kernel)
private theorem v1787 : ¬P 283745071360 141872400392 :=
  win 4294967296 (j 33 z o) (by decide +kernel)
private theorem v1788 : ¬P 288040038656 139724916744 :=
  win 139720654848 (j 28 z (j 32 z (j 38 z o))) (by decide +kernel)
private theorem v1789 : ¬P 494198468864 36645701640 :=
  win 34359738368 (j 36 (j 22 (j 16 (j 27 (j 31 (j 3 (j 11 (r v1753) (r v1754)) (j 11 (r v1755) (r v1756))) z) (j 3 (j 11 (j 31 (r v1757) (r v1758)) (j 31 (r v1759) (r v1760))) (j 11 (j 31 (r v1761) (r v1762)) (j 31 (r v1763) (r v1764))))) z) (j 27 (j 31 (j 3 (j 11 (j 16 (r v1765) (r v1766)) (j 16 (r v1767) (r v1768))) (j 11 (j 16 (r v1769) (r v1770)) (j 16 (r v1771) (r v1772)))) z) (j 3 (j 11 (j 16 (j 31 (r v1773) (r v1774)) (j 31 (r v1775) (r v1776))) (j 16 (j 31 (r v1777) (r v1778)) (j 31 (r v1779) (r v1780)))) (j 11 (j 16 (j 31 (r v1781) (r v1782)) (j 31 (r v1783) (r v1784))) (j 16 (j 31 (r v1785) (r v1786)) (j 31 (r v1787) (r v1788))))))) o) (by decide +kernel)
private theorem v1790 : ¬P 420907065344 73291403520 :=
  win 73291399168 (j 18 z (j 33 z (j 37 z o))) (by decide +kernel)
private theorem v1791 : ¬P 420907069440 73291401472 :=
  win 73291401216 (j 12 z (j 18 z (j 33 z (j 37 z o)))) (by decide +kernel)
private theorem v1792 : ¬P 420907065600 73291403272 :=
  win 73291399176 (j 8 z (j 18 z (j 33 z (j 37 z o)))) (by decide +kernel)
private theorem v1793 : ¬P 420907069696 73291401224 :=
  win 73291401224 (j 8 z (j 12 z (j 18 z (j 33 z (j 37 z o))))) (by decide +kernel)
private theorem v1794 : ¬P 420915453952 73287209216 :=
  win 73287078144 (j 13 z (j 23 z (j 33 z (j 37 z o)))) (by decide +kernel)
private theorem v1795 : ¬P 420915585024 73287143680 :=
  win 73287143680 (j 13 z (j 17 z (j 23 z (j 33 z (j 37 z o))))) (by decide +kernel)
private theorem v1796 : ¬P 420915458048 73287207168 :=
  win 73287074048 (j 13 z (j 23 z (j 33 z (j 37 z o)))) (by decide +kernel)
private theorem v1797 : ¬P 420915589120 73287141632 :=
  win 73287139584 (j 13 z (j 17 z (j 23 z (j 33 z (j 37 z o))))) (by decide +kernel)
private theorem v1798 : ¬P 420915454208 73287208968 :=
  win 73287077888 (j 13 z (j 23 z (j 33 z (j 37 z o)))) (by decide +kernel)
private theorem v1799 : ¬P 420915585280 73287143432 :=
  win 73287143424 (j 13 z (j 17 z (j 23 z (j 33 z (j 37 z o))))) (by decide +kernel)
private theorem v1800 : ¬P 420915458304 73287206920 :=
  win 73014444032 (j 33 z (j 37 z o)) (by decide +kernel)
private theorem v1801 : ¬P 420915589376 73287141384 :=
  win 73014444032 (j 33 z (j 37 z o)) (by decide +kernel)
private theorem v1802 : ¬P 494332686592 36578592776 :=
  win 67108864 (j 27 (j 22 (j 16 (j 3 (j 11 (j 31 (j 35 (r v1790) z) (j 35 z (r v1685))) (j 31 (j 35 (r v1791) z) (j 35 z (r v1688)))) (j 11 (j 31 (j 35 (r v1792) z) (j 35 z (r v1691))) (j 31 (j 35 (r v1793) z) (j 35 z (r v1694))))) z) (j 3 (j 11 (j 16 (j 31 (j 35 (r v1794) z) (j 35 z (r v1697))) (j 31 (j 35 (r v1795) z) (j 35 z (r v1700)))) (j 16 (j 31 (j 35 (r v1796) z) (j 35 z (r v1703))) (j 31 (j 35 (r v1797) z) (j 35 z (r v1706))))) (j 11 (j 16 (j 31 (j 35 (r v1798) z) (j 35 z (r v1709))) (j 31 (j 35 (r v1799) z) (j 35 z (r v1712)))) (j 16 (j 31 (j 35 (r v1800) z) (j 35 z (r v1715))) (j 31 (j 35 (r v1801) z) (j 35 z (r v1718))))))) o) (by decide +kernel)
private theorem v1803 : ¬P 531913650432 104925192 :=
  win 33554432 (j 30 (j 22 (j 16 (j 26 (j 3 (j 11 (r v1733) (r v1734)) (j 11 (r v1735) (r v1736))) z) z) (j 3 (j 11 (j 16 (j 26 (r v1737) (r v1738)) (j 26 (r v1739) (r v1741))) (j 16 (j 26 (r v1742) (r v1743)) (j 26 (r v1744) (r v1745)))) (j 11 (j 16 (j 26 (r v1746) (r v1747)) (j 26 (r v1748) (r v1750))) (j 16 (j 26 (r v1751) (r v1752)) (j 26 (r v1789) (r v1802)))))) o) (by decide +kernel)
private theorem v1804 : ¬P 283467849728 142002622720 :=
  win 4563402752 (j 33 z o) (by decide +kernel)
private theorem v1805 : ¬P 287762817024 139989356800 :=
  win 139720654848 (j 32 z (j 38 z o)) (by decide +kernel)
private theorem v1806 : ¬P 283736285184 141876793600 :=
  win 137581559808 (j 28 z (j 38 z o)) (by decide +kernel)
private theorem v1807 : ¬P 288031252480 139729309952 :=
  win 139729043456 (j 28 z (j 32 z (j 38 z o))) (by decide +kernel)
private theorem v1808 : ¬P 494189682688 36650094848 :=
  win 34359738368 (j 36 (j 8 z (j 12 z (j 18 z (j 27 (j 23 (j 31 (r v1804) z) z) (j 23 (j 31 z (r v1805)) (j 31 (r v1806) (r v1807))))))) o) (by decide +kernel)
private theorem v1809 : ¬P 412316868608 81604645120 :=
  win 73014444032 (j 37 z o) (by decide +kernel)
private theorem v1810 : ¬P 481036345344 49392390400 :=
  win 45097156608 (j 38 z (j 36 z o)) (by decide +kernel)
private theorem v1811 : ¬P 416611835904 79591379200 :=
  win 10871635968 (j 32 z (j 38 z o)) (by decide +kernel)
private theorem v1812 : ¬P 485331312640 45231640832 :=
  win 45231374336 (j 32 z (j 38 z (j 36 z o))) (by decide +kernel)
private theorem v1813 : ¬P 420906803200 73283145984 :=
  win 73282879488 (j 33 z (j 37 z o)) (by decide +kernel)
private theorem v1814 : ¬P 425201770496 71269880064 :=
  win 68987912192 (j 33 z (j 37 z o)) (by decide +kernel)
private theorem v1815 : ¬P 528549421056 3364098304 :=
  win 1082130432 (j 28 (j 8 z (j 12 z (j 18 z (j 31 (j 27 (j 35 (r v1809) z) z) (j 27 (j 35 z (r v1810)) (j 35 (r v1811) (r v1812))))))) (j 35 (j 8 z (j 12 z (j 18 z (j 27 (j 31 (r v1813) z) (j 31 z (r v1814)))))) o)) (by decide +kernel)
private theorem v1816 : ¬P 530696904704 1283723520 :=
  win 1149239296 (j 31 (j 8 z (j 12 z (j 18 z (j 27 (j 35 (j 28 (r v1809) (r v1813)) z) z)))) (j 28 (j 8 z (j 12 z (j 18 z (j 27 (j 35 z (r v1810)) (j 35 (r v1811) (r v1812)))))) (j 35 (j 8 z (j 12 z (j 18 z (j 27 z (r v1814))))) o))) (by decide +kernel)
private theorem v1817 : ¬P 530843967488 1143083264 :=
  win 2228224 (j 18 z (j 22 (j 8 z (j 12 z (j 30 (j 26 (r v1808) z) (j 26 (r v1815) (r v1816))))) o)) (by decide +kernel)
private theorem v1818 : ¬P 455275184128 74360954880 :=
  win 139264 (j 18 z o) (by decide +kernel)
private theorem v1819 : ¬P 489634922496 41074958336 :=
  win 139264 (j 18 z o) (by decide +kernel)
private theorem v1820 : ¬P 523994660864 7788961792 :=
  win 139264 (j 18 z o) (by decide +kernel)
private theorem v1821 : ¬P 455275315200 74360893440 :=
  win 4263936 (j 17 z (j 23 z o)) (by decide +kernel)
private theorem v1822 : ¬P 489635053568 41074896896 :=
  win 4263936 (j 17 z (j 23 z o)) (by decide +kernel)
private theorem v1823 : ¬P 523994791936 7788900352 :=
  win 4263936 (j 17 z (j 23 z o)) (by decide +kernel)
private theorem v1824 : ¬P 455543619584 74226737152 :=
  win 134356992 (j 28 z (j 18 z o)) (by decide +kernel)
private theorem v1825 : ¬P 455547813888 74224640000 :=
  win 136454144 (j 28 z (j 18 z (j 22 z o))) (by decide +kernel)
private theorem v1826 : ¬P 455543750656 74226675712 :=
  win 4263936 (j 23 z (j 17 z o)) (by decide +kernel)
private theorem v1827 : ¬P 455547944960 74224578560 :=
  win 2105344 (j 18 z (j 22 z o)) (by decide +kernel)
private theorem v1828 : ¬P 455547822080 74224636160 :=
  win 136445952 (j 18 z (j 28 z (j 22 z o))) (by decide +kernel)
private theorem v1829 : ¬P 455547953152 74224570624 :=
  win 4294967296 (j 33 z (j 37 z o)) (by decide +kernel)
private theorem v1830 : ¬P 530844098560 1143017728 :=
  win 67108864 (j 27 (j 21 (j 12 (j 8 (j 16 (j 31 (j 30 z (r v1818)) (j 30 (r v1819) (r v1820))) z) z) (j 8 (j 16 z (j 31 (j 30 z (r v1821)) (j 30 (r v1822) (r v1823)))) (j 16 (j 31 (j 30 z (r v1696)) (j 30 (r v1697) (r v1698))) (j 31 (j 30 z (r v1699)) (j 30 (r v1700) (r v1701)))))) z) (j 31 (j 30 z (j 12 (j 8 (j 16 (j 21 (r v1824) (r v1825)) z) z) (j 8 (j 16 z (j 21 (r v1826) (r v1827))) (j 16 (j 21 (r v1724) (r v1828)) (j 21 (r v1725) (r v1829)))))) o)) (by decide +kernel)
private theorem v1831 : ¬P 530843971584 1143081216 :=
  win 256 (j 13 z o) (by decide +kernel)
private theorem v1832 : ¬P 530844102656 1143015680 :=
  win 65792 (j 17 z (j 13 z o)) (by decide +kernel)
private theorem v1833 : ¬P 530843967744 1143083016 :=
  win 4096 (j 13 z o) (by decide +kernel)
private theorem v1834 : ¬P 494198325248 36645773312 :=
  win 4194304 (j 23 z o) (by decide +kernel)
private theorem v1835 : ¬P 528558063616 3359776768 :=
  win 4194304 (j 23 z o) (by decide +kernel)
private theorem v1836 : ¬P 283476230144 142006812672 :=
  win 137438953472 (j 38 z o) (by decide +kernel)
private theorem v1837 : ¬P 283476492288 142006689792 :=
  win 139264 (j 18 z o) (by decide +kernel)
private theorem v1838 : ¬P 283744665600 141872594944 :=
  win 4299423744 (j 33 z (j 23 z o)) (by decide +kernel)
private theorem v1839 : ¬P 288039632896 139725111296 :=
  win 139720654848 (j 28 z (j 32 z (j 38 z o))) (by decide +kernel)
private theorem v1840 : ¬P 283748859904 141870628864 :=
  win 136445952 (j 28 z (j 22 z o)) (by decide +kernel)
private theorem v1841 : ¬P 288043827200 139723145216 :=
  win 139722883072 (j 28 z (j 22 z (j 32 z (j 38 z o)))) (by decide +kernel)
private theorem v1842 : ¬P 283744927744 141872472064 :=
  win 134356992 (j 28 z (j 18 z o)) (by decide +kernel)
private theorem v1843 : ¬P 288039895040 139724988416 :=
  win 139720794112 (j 28 z (j 18 z (j 32 z (j 38 z o)))) (by decide +kernel)
private theorem v1844 : ¬P 283749122048 141870374912 :=
  win 136454144 (j 28 z (j 18 z (j 22 z o))) (by decide +kernel)
private theorem v1845 : ¬P 288044089344 139722891264 :=
  win 139722891264 (j 28 z (j 18 z (j 22 z (j 32 z (j 38 z o))))) (by decide +kernel)
private theorem v1846 : ¬P 494202519552 36643676160 :=
  win 34359738368 (j 36 (j 27 (j 21 (j 31 (j 13 (j 17 (r v1836) z) (j 17 z (r v1837))) z) z) (j 17 (j 13 (j 21 (j 31 (r v1838) (r v1839)) z) z) (j 13 (j 21 z (j 31 (r v1840) (r v1841))) (j 21 (j 31 (r v1842) (r v1843)) (j 31 (r v1844) (r v1845)))))) o) (by decide +kernel)
private theorem v1847 : ¬P 455534968832 74230792192 :=
  win 4294967296 (j 33 z (j 37 z o)) (by decide +kernel)
private theorem v1848 : ¬P 412316860416 81604378624 :=
  win 73014444032 (j 37 z o) (by decide +kernel)
private theorem v1849 : ¬P 481036337152 49392123904 :=
  win 4294967296 (j 37 z o) (by decide +kernel)
private theorem v1850 : ¬P 416611827712 79591112704 :=
  win 68719476736 (j 37 z o) (by decide +kernel)
private theorem v1851 : ¬P 485331304448 45231374336 :=
  win 45231374336 (j 32 z (j 38 z (j 36 z o))) (by decide +kernel)
private theorem v1852 : ¬P 494189674496 36649828352 :=
  win 8388608 (j 28 (j 31 (j 27 (j 35 (r v1848) z) z) (j 27 (j 35 z (r v1849)) (j 35 (r v1850) (r v1851)))) o) (by decide +kernel)
private theorem v1853 : ¬P 420906795008 73282879488 :=
  win 73282879488 (j 33 z (j 37 z o)) (by decide +kernel)
private theorem v1854 : ¬P 425201762304 71269613568 :=
  win 68987912192 (j 33 z (j 37 z o)) (by decide +kernel)
private theorem v1855 : ¬P 528549412864 3363831808 :=
  win 1082130432 (j 28 (j 31 (j 27 (j 35 (r v1848) z) z) (j 27 (j 35 z (r v1849)) (j 35 (r v1850) (r v1851)))) (j 35 (j 27 (j 31 (r v1853) z) (j 31 z (r v1854))) o)) (by decide +kernel)
private theorem v1856 : ¬P 528562257920 3357679616 :=
  win 2236416 (j 18 (j 27 z (j 22 (j 31 (j 30 z (r v1847)) (j 30 (r v1852) (r v1855))) z)) (j 22 z o)) (by decide +kernel)
private theorem v1857 : ¬P 494198456320 36645711872 :=
  win 4263936 (j 23 z (j 17 z o)) (by decide +kernel)
private theorem v1858 : ¬P 528558194688 3359715328 :=
  win 4263936 (j 23 z (j 17 z o)) (by decide +kernel)
private theorem v1859 : ¬P 494202650624 36643614720 :=
  win 2105344 (j 18 z (j 22 z o)) (by decide +kernel)
private theorem v1860 : ¬P 528562388992 3357618176 :=
  win 2105344 (j 18 z (j 22 z o)) (by decide +kernel)
private theorem v1861 : ¬P 494332542976 36578664448 :=
  win 71303168 (j 23 z (j 27 (j 13 z (j 17 z (j 31 (j 35 (r v1740) z) (j 35 z (r v1658))))) o)) (by decide +kernel)
private theorem v1862 : ¬P 420915183616 73287335936 :=
  win 73014444032 (j 33 z (j 37 z o)) (by decide +kernel)
private theorem v1863 : ¬P 489634660352 41075081216 :=
  win 4294967296 (j 37 z (j 33 z o)) (by decide +kernel)
private theorem v1864 : ¬P 420915445760 73287213056 :=
  win 139264 (j 18 z o) (by decide +kernel)
private theorem v1865 : ¬P 494336737280 36576567296 :=
  win 67108864 (j 27 (j 21 (j 13 (j 17 (j 31 (j 35 (r v1862) z) (j 35 z (r v1863))) z) (j 17 z (j 31 (j 35 (r v1864) z) (j 35 z (r v1819))))) z) o) (by decide +kernel)
private theorem v1866 : ¬P 494332674048 36578603008 :=
  win 8192 (j 18 z o) (by decide +kernel)
private theorem v1867 : ¬P 494336868352 36576505856 :=
  win 2105344 (j 22 z (j 18 z o)) (by decide +kernel)
private theorem v1868 : ¬P 489626271744 41070624768 :=
  win 4563402752 (j 37 z (j 33 z o)) (by decide +kernel)
private theorem v1869 : ¬P 494323892224 36586913792 :=
  win 71303168 (j 27 (j 23 (j 31 (j 35 (r v1853) z) (j 35 z (r v1868))) z) o) (by decide +kernel)
private theorem v1870 : ¬P 530696896512 1283457024 :=
  win 1149239296 (j 31 (j 27 (j 35 (j 28 (r v1848) (r v1853)) z) z) (j 28 (j 27 (j 35 z (r v1849)) (j 35 (r v1850) (r v1851))) (j 35 (j 27 z (r v1854)) o))) (by decide +kernel)
private theorem v1871 : ¬P 523986010112 7784628224 :=
  win 2147483648 (j 36 z o) (by decide +kernel)
private theorem v1872 : ¬P 526133493760 5704253440 :=
  win 5704253440 (j 37 z (j 33 z (j 31 z (j 35 z o)))) (by decide +kernel)
private theorem v1873 : ¬P 530831114240 1153433600 :=
  win 4194304 (j 27 (j 23 (j 30 (j 26 (r v1868) z) (j 26 (r v1871) (r v1872))) z) o) (by decide +kernel)
private theorem v1874 : ¬P 530839764992 1145184256 :=
  win 139264 (j 18 (j 26 (j 22 (j 30 (r v1852) (r v1855)) z) (j 30 (j 22 z (r v1869)) (j 22 (r v1870) (r v1873)))) o) (by decide +kernel)
private theorem v1875 : ¬P 530843959296 1143087104 :=
  win 2236416 (j 22 (j 18 (j 30 (j 26 (r v1852) z) (j 26 (r v1855) (r v1870))) z) (j 18 (j 26 z (j 30 (r v1869) (r v1873))) o)) (by decide +kernel)
private theorem v1876 : ¬P 530839896064 1145122816 :=
  win 8192 (j 18 z o) (by decide +kernel)
private theorem v1877 : ¬P 530844090368 1143025664 :=
  win 2105344 (j 22 z (j 18 z o)) (by decide +kernel)
private theorem v1878 : ¬P 530844098816 1143017480 :=
  win 8 (j 8 (j 26 (j 12 (j 16 (j 21 (j 30 (r v1834) (r v1835)) (j 30 (r v1846) (r v1856))) z) (j 16 z (j 21 (j 30 (r v1857) (r v1858)) (j 30 (r v1859) (r v1860))))) (j 30 (j 12 (j 16 (j 21 (r v1861) (r v1865)) z) (j 16 z (j 21 (r v1866) (r v1867)))) (j 12 (j 16 (j 21 (r v1874) (r v1875)) z) (j 16 z (j 21 (r v1876) (r v1877)))))) o) (by decide +kernel)
private theorem v1879 : ¬P 530843971840 1143080968 :=
  win 2230280 (j 18 z (j 8 z (j 12 z (j 22 (j 30 (j 26 (r v1808) z) (j 26 (r v1815) (r v1816))) o)))) (by decide +kernel)
private theorem v1880 : ¬P 528549683200 3363967232 :=
  win 4352 (j 13 z o) (by decide +kernel)
private theorem v1881 : ¬P 530697166848 1283592448 :=
  win 4352 (j 13 z o) (by decide +kernel)
private theorem v1882 : ¬P 528549687296 3363965184 :=
  win 256 (j 13 z o) (by decide +kernel)
private theorem v1883 : ¬P 530697170944 1283590400 :=
  win 256 (j 13 z o) (by decide +kernel)
private theorem v1884 : ¬P 528549683456 3363966984 :=
  win 4096 (j 13 z o) (by decide +kernel)
private theorem v1885 : ¬P 530697167104 1283592200 :=
  win 4096 (j 13 z o) (by decide +kernel)
private theorem v1886 : ¬P 528549687552 3363964936 :=
  win 133128 (j 8 z (j 12 z (j 18 z o))) (by decide +kernel)
private theorem v1887 : ¬P 530697171200 1283590152 :=
  win 133128 (j 8 z (j 12 z (j 18 z o))) (by decide +kernel)
private theorem v1888 : ¬P 530844102912 1143015432 :=
  win 2097152 (j 22 (j 16 (j 30 (j 26 (j 3 (j 11 (r v1733) (r v1734)) (j 11 (r v1735) (r v1736))) z) (j 3 (j 11 (j 26 (r v1880) (r v1881)) (j 26 (r v1882) (r v1883))) (j 11 (j 26 (r v1884) (r v1885)) (j 26 (r v1886) (r v1887))))) z) o) (by decide +kernel)
private theorem v1889 : ¬P 455274921984 74361077760 :=
  win 4294967296 (j 33 z (j 37 z o)) (by decide +kernel)
private theorem v1890 : ¬P 523994398720 7789084672 :=
  win 2147483648 (j 36 z o) (by decide +kernel)
private theorem v1891 : ¬P 455266533376 74356621312 :=
  win 4563402752 (j 33 z (j 37 z o)) (by decide +kernel)
private theorem v1892 : ¬P 455543357440 74226860032 :=
  win 4456448 (j 23 (j 32 z (j 36 z (j 30 z (j 27 (r v1891) z)))) o) (by decide +kernel)
private theorem v1893 : ¬P 530839502848 1145307136 :=
  win 67108864 (j 27 (j 18 z (j 22 z (j 31 (j 30 z (r v1889)) (j 30 (r v1863) (r v1890))))) (j 31 (j 30 z (j 18 (j 22 (r v1847) z) (j 22 z (r v1892)))) o)) (by decide +kernel)
private theorem v1894 : ¬P 283467841536 142002356224 :=
  win 137438953472 (j 38 z o) (by decide +kernel)
private theorem v1895 : ¬P 287762808832 139989090304 :=
  win 268435456 (j 33 z o) (by decide +kernel)
private theorem v1896 : ¬P 283736276992 141876527104 :=
  win 4294967296 (j 33 z o) (by decide +kernel)
private theorem v1897 : ¬P 288031244288 139729043456 :=
  win 139729043456 (j 28 z (j 32 z (j 38 z o))) (by decide +kernel)
private theorem v1898 : ¬P 494198063104 36645896192 :=
  win 34364194816 (j 23 (j 27 (j 31 (j 36 (r v1894) (r v1853)) z) (j 31 z (j 36 (r v1895) (r v1854)))) (j 36 (j 27 z (j 31 (r v1896) (r v1897))) o)) (by decide +kernel)
private theorem v1899 : ¬P 494332280832 36578787328 :=
  win 34431303680 (j 27 (j 23 (j 31 (j 36 (r v1894) (r v1853)) z) z) (j 23 (j 31 z (j 36 (r v1895) (r v1854))) (j 36 (j 31 (r v1896) (r v1897)) o))) (by decide +kernel)
private theorem v1900 : ¬P 531913244672 105119744 :=
  win 33554432 (j 30 (j 22 (j 18 (j 26 (r v1852) z) z) (j 18 (j 26 z (r v1869)) (j 26 (r v1898) (r v1899)))) o) (by decide +kernel)
private theorem v1901 : ¬P 494055456768 36846960640 :=
  win 71303168 (j 27 (j 28 (j 31 (j 35 (r v1848) z) (j 35 z (r v1849))) (j 31 (j 35 (r v1853) z) (j 35 z (r v1868)))) o) (by decide +kernel)
private theorem v1902 : ¬P 530562678784 1413480448 :=
  win 1145044992 (j 31 (j 27 (j 35 (j 28 (r v1848) (r v1853)) z) z) (j 27 (j 35 z (j 28 (r v1849) (r v1868))) (j 35 (j 28 (r v1850) (r v1854)) o))) (by decide +kernel)
private theorem v1903 : ¬P 530843697152 1143341056 :=
  win 262144 (j 23 (j 26 z (j 17 (j 21 (j 30 (r v1901) (r v1902)) z) z)) o) (by decide +kernel)
private theorem v1904 : ¬P 206158430208 315680096256 :=
  win 36507222016 (j 36 z o) (by decide +kernel)
private theorem v1905 : ¬P 240518168576 282394099712 :=
  win 2147483648 (j 36 z o) (by decide +kernel)
private theorem v1906 : ¬P 242665652224 280313724928 :=
  win 280313724928 (j 31 z (j 37 z (j 35 z o))) (by decide +kernel)
private theorem v1907 : ¬P 530428461056 1543503872 :=
  win 268435456 (j 33 (j 27 (j 30 (j 26 (r v1904) z) (j 26 (r v1905) (r v1906))) z) o) (by decide +kernel)
private theorem v1908 : ¬P 446676598784 82678120448 :=
  win 4294967296 (j 37 z o) (by decide +kernel)
private theorem v1909 : ¬P 531502202880 503316480 :=
  win 67108864 (j 31 (j 27 (j 25 (j 28 (r v1908) (r v1891)) z) z) o) (by decide +kernel)
private theorem v1910 : ¬P 377957122048 149250113536 :=
  win 1073741824 (j 35 z o) (by decide +kernel)
private theorem v1911 : ¬P 379030863872 148209926144 :=
  win 2181038080 (j 30 z (j 36 z o)) (by decide +kernel)
private theorem v1912 : ¬P 515396075520 16106127360 :=
  win 2147483648 (j 36 z o) (by decide +kernel)
private theorem v1913 : ¬P 516469817344 15065939968 :=
  win 4294967296 (j 37 z o) (by decide +kernel)
private theorem v1914 : ¬P 525059751936 6744440832 :=
  win 2181038080 (j 36 z (j 30 z o)) (by decide +kernel)
private theorem v1915 : ¬P 531569311744 438304768 :=
  win 136314880 (j 32 (j 28 (j 26 (j 25 (r v1910) (r v1911)) z) z) (j 26 (j 28 (j 25 (r v1912) (r v1913)) (j 25 (r v1871) (r v1914))) o)) (by decide +kernel)
private theorem v1916 : ¬P 531636420608 373293056 :=
  win 71303168 (j 31 (j 27 (j 25 (j 28 (r v1908) (r v1891)) z) z) (j 27 (j 28 (j 25 (r v1912) (r v1913)) (j 25 (r v1871) (r v1914))) o)) (by decide +kernel)
private theorem v1917 : ¬P 517543559168 14025752576 :=
  win 5435817984 (j 37 z (j 31 z (j 35 z o))) (by decide +kernel)
private theorem v1918 : ¬P 519691042816 11945377792 :=
  win 10871635968 (j 36 z (j 32 z (j 38 z o))) (by decide +kernel)
private theorem v1919 : ¬P 531703529472 308281344 :=
  win 308281344 (j 33 (j 27 (j 30 (j 26 (r v1904) z) (j 26 (r v1905) (r v1906))) z) (j 30 (j 26 (j 27 (r v1849) (r v1851)) z) (j 27 (j 26 (r v1912) (r v1917)) (j 26 (r v1918) o)))) (by decide +kernel)
private theorem v1920 : ¬P 531980353536 40108032 :=
  win 262144 (j 23 (j 25 (j 21 (j 22 (r v1907) (r v1902)) z) (j 22 (j 21 (r v1909) (r v1915)) (j 21 (r v1916) (r v1919)))) o) (by decide +kernel)
private theorem v1921 : ¬P 531984547840 36044800 :=
  win 262144 (j 23 (j 17 (j 25 (j 21 (r v1902) z) (j 21 (r v1916) (r v1919))) z) o) (by decide +kernel)
private theorem v1922 : ¬P 531984818176 35787008 :=
  win 4352 (j 13 (j 21 (j 17 (j 25 (r v1893) (r v1900)) z) (j 25 (j 17 z (r v1903)) (j 17 (r v1920) (r v1921)))) o) (by decide +kernel)
private theorem v1923 : ¬P 531984949248 35721472 :=
  win 69888 (j 17 (j 13 (j 25 (j 21 (r v1893) z) (j 21 (r v1900) (r v1920))) z) (j 13 (j 21 z (j 25 (r v1903) (r v1921))) o)) (by decide +kernel)
private theorem v1924 : ¬P 531984822272 35784960 :=
  win 256 (j 13 z o) (by decide +kernel)
private theorem v1925 : ¬P 531984953344 35719424 :=
  win 65792 (j 17 z (j 13 z o)) (by decide +kernel)
private theorem v1926 : ¬P 531984818432 35786760 :=
  win 4096 (j 13 z o) (by decide +kernel)
private theorem v1927 : ¬P 455274922240 74361085960 :=
  win 4294967296 (j 33 z (j 37 z o)) (by decide +kernel)
private theorem v1928 : ¬P 489634660608 41075089416 :=
  win 4294967296 (j 37 z (j 33 z o)) (by decide +kernel)
private theorem v1929 : ¬P 523994398976 7789092872 :=
  win 2147483648 (j 36 z o) (by decide +kernel)
private theorem v1930 : ¬P 455534969088 74230800392 :=
  win 4294967296 (j 33 z (j 37 z o)) (by decide +kernel)
private theorem v1931 : ¬P 455266533632 74356629512 :=
  win 4563402752 (j 33 z (j 37 z o)) (by decide +kernel)
private theorem v1932 : ¬P 455543357696 74226868232 :=
  win 4456448 (j 23 (j 32 z (j 36 z (j 3 z (j 13 z (j 30 z (j 27 (r v1931) z)))))) o) (by decide +kernel)
private theorem v1933 : ¬P 530839503104 1145315336 :=
  win 67108864 (j 27 (j 3 z (j 13 z (j 18 z (j 22 z (j 31 (j 30 z (r v1927)) (j 30 (r v1928) (r v1929))))))) (j 31 (j 3 z (j 13 z (j 30 z (j 18 (j 22 (r v1930) z) (j 22 z (r v1932)))))) o)) (by decide +kernel)
private theorem v1934 : ¬P 283467841792 142002364424 :=
  win 4563402752 (j 33 z o) (by decide +kernel)
private theorem v1935 : ¬P 287762809088 139989098504 :=
  win 139720654848 (j 32 z (j 38 z o)) (by decide +kernel)
private theorem v1936 : ¬P 283736277248 141876535304 :=
  win 137581559808 (j 28 z (j 38 z o)) (by decide +kernel)
private theorem v1937 : ¬P 288031244544 139729051656 :=
  win 139729043456 (j 28 z (j 32 z (j 38 z o))) (by decide +kernel)
private theorem v1938 : ¬P 494189674752 36649836552 :=
  win 34359738368 (j 36 (j 3 z (j 13 z (j 27 (j 23 (j 31 (r v1934) z) z) (j 23 (j 31 z (r v1935)) (j 31 (r v1936) (r v1937)))))) o) (by decide +kernel)
private theorem v1939 : ¬P 420906795264 73282887688 :=
  win 73282879488 (j 33 z (j 37 z o)) (by decide +kernel)
private theorem v1940 : ¬P 489626272000 41070632968 :=
  win 4563402752 (j 37 z (j 33 z o)) (by decide +kernel)
private theorem v1941 : ¬P 494323892480 36586921992 :=
  win 71303168 (j 27 (j 3 z (j 13 z (j 23 (j 31 (j 35 (r v1939) z) (j 35 z (r v1940))) z))) o) (by decide +kernel)
private theorem v1942 : ¬P 425201762560 71269621768 :=
  win 68987912192 (j 33 z (j 37 z o)) (by decide +kernel)
private theorem v1943 : ¬P 494198063360 36645904392 :=
  win 34364194816 (j 23 (j 3 z (j 13 z (j 27 (j 31 (j 36 (r v1934) (r v1939)) z) (j 31 z (j 36 (r v1935) (r v1942)))))) (j 36 (j 27 z (j 3 z (j 13 z (j 31 (r v1936) (r v1937))))) o)) (by decide +kernel)
private theorem v1944 : ¬P 494332281088 36578795528 :=
  win 34431303680 (j 27 (j 3 z (j 13 z (j 23 (j 31 (j 36 (r v1934) (r v1939)) z) z))) (j 23 (j 3 z (j 13 z (j 31 z (j 36 (r v1935) (r v1942))))) (j 36 (j 3 z (j 13 z (j 31 (r v1936) (r v1937)))) o))) (by decide +kernel)
private theorem v1945 : ¬P 531913244928 105127944 :=
  win 33554432 (j 30 (j 3 z (j 13 z (j 22 (j 18 (j 26 (r v1938) z) z) (j 18 (j 26 z (r v1941)) (j 26 (r v1943) (r v1944)))))) o) (by decide +kernel)
private theorem v1946 : ¬P 206158430464 315680104456 :=
  win 36507222016 (j 36 z o) (by decide +kernel)
private theorem v1947 : ¬P 240518168832 282394107912 :=
  win 280246616064 (j 37 z (j 35 z o)) (by decide +kernel)
private theorem v1948 : ¬P 242665652480 280313733128 :=
  win 280313724928 (j 31 z (j 37 z (j 35 z o))) (by decide +kernel)
private theorem v1949 : ¬P 530428461312 1543512072 :=
  win 268435456 (j 33 (j 3 z (j 13 z (j 27 (j 30 (j 26 (r v1946) z) (j 26 (r v1947) (r v1948))) z))) o) (by decide +kernel)
private theorem v1950 : ¬P 412316860672 81604386824 :=
  win 73014444032 (j 37 z o) (by decide +kernel)
private theorem v1951 : ¬P 481036337408 49392132104 :=
  win 45097156608 (j 38 z (j 36 z o)) (by decide +kernel)
private theorem v1952 : ¬P 416611827968 79591120904 :=
  win 10871635968 (j 32 z (j 38 z o)) (by decide +kernel)
private theorem v1953 : ¬P 530562679040 1413488648 :=
  win 1145044992 (j 31 (j 3 z (j 13 z (j 27 (j 35 (j 28 (r v1950) (r v1939)) z) z))) (j 27 (j 3 z (j 13 z (j 35 z (j 28 (r v1951) (r v1940))))) (j 35 (j 3 z (j 13 z (j 28 (r v1952) (r v1942)))) o))) (by decide +kernel)
private theorem v1954 : ¬P 446676599040 82678128648 :=
  win 4294967296 (j 37 z o) (by decide +kernel)
private theorem v1955 : ¬P 531502203136 503324680 :=
  win 67108864 (j 31 (j 3 z (j 13 z (j 27 (j 25 (j 28 (r v1954) (r v1931)) z) z))) o) (by decide +kernel)
private theorem v1956 : ¬P 485331304704 45231382536 :=
  win 45231374336 (j 32 z (j 38 z (j 36 z o))) (by decide +kernel)
private theorem v1957 : ¬P 515396075776 16106135560 :=
  win 2147483648 (j 36 z o) (by decide +kernel)
private theorem v1958 : ¬P 519691043072 11945385992 :=
  win 10871635968 (j 36 z (j 32 z (j 38 z o))) (by decide +kernel)
private theorem v1959 : ¬P 531569312000 438312968 :=
  win 304087040 (j 33 (j 3 z (j 13 z (j 27 (j 30 (j 26 (r v1946) z) (j 26 (r v1947) (r v1948))) z))) (j 30 (j 3 z (j 13 z (j 26 (j 27 (r v1951) (r v1956)) z))) (j 26 (j 3 z (j 13 z (j 27 (r v1957) (r v1958)))) o))) (by decide +kernel)
private theorem v1960 : ¬P 517543559424 14025760776 :=
  win 5435817984 (j 37 z (j 31 z (j 35 z o))) (by decide +kernel)
private theorem v1961 : ¬P 531636420864 373301256 :=
  win 306184192 (j 33 (j 3 z (j 13 z (j 27 (j 30 (j 26 (r v1946) z) (j 26 (r v1947) (r v1948))) z))) (j 30 (j 3 z (j 13 z (j 26 (j 27 (r v1951) (r v1956)) z))) (j 27 (j 3 z (j 13 z (j 26 (r v1957) (r v1960)))) o))) (by decide +kernel)
private theorem v1962 : ¬P 531703529728 308289544 :=
  win 308281344 (j 33 (j 3 z (j 13 z (j 27 (j 30 (j 26 (r v1946) z) (j 26 (r v1947) (r v1948))) z))) (j 30 (j 3 z (j 13 z (j 26 (j 27 (r v1951) (r v1956)) z))) (j 27 (j 3 z (j 13 z (j 26 (r v1957) (r v1960)))) (j 26 (j 3 z (j 13 z (r v1958))) o)))) (by decide +kernel)
private theorem v1963 : ¬P 531980353792 40116232 :=
  win 262144 (j 23 (j 3 z (j 13 z (j 25 (j 21 (j 22 (r v1949) (r v1953)) z) (j 22 (j 21 (r v1955) (r v1959)) (j 21 (r v1961) (r v1962)))))) o) (by decide +kernel)
private theorem v1964 : ¬P 531984949504 35721224 :=
  win 69632 (j 13 z (j 17 (j 3 z (j 25 (j 21 (r v1933) z) (j 21 (r v1945) (r v1963)))) o)) (by decide +kernel)
private theorem v1965 : ¬P 455266541568 74356887808 :=
  win 4563402752 (j 33 z (j 37 z o)) (by decide +kernel)
private theorem v1966 : ¬P 455534977024 74231058688 :=
  win 4294967296 (j 33 z (j 37 z o)) (by decide +kernel)
private theorem v1967 : ¬P 531770646528 243536128 :=
  win 67108864 (j 31 (j 8 z (j 12 z (j 18 z (j 25 (j 23 (j 27 (r v1965) z) (j 27 z (r v1966))) z)))) o) (by decide +kernel)
private theorem v1968 : ¬P 377957130240 149250380032 :=
  win 1073741824 (j 35 z o) (by decide +kernel)
private theorem v1969 : ¬P 379030872064 148210192640 :=
  win 2181038080 (j 30 z (j 36 z o)) (by decide +kernel)
private theorem v1970 : ¬P 515396083712 16106393856 :=
  win 2147483648 (j 36 z o) (by decide +kernel)
private theorem v1971 : ¬P 516469825536 15066206464 :=
  win 4294967296 (j 37 z o) (by decide +kernel)
private theorem v1972 : ¬P 517543567360 14026019072 :=
  win 5435817984 (j 37 z (j 31 z (j 35 z o))) (by decide +kernel)
private theorem v1973 : ¬P 103079223296 140660445440 :=
  win 139586437120 (j 36 z o) (by decide +kernel)
private theorem v1974 : ¬P 104152965120 139620258048 :=
  win 139619991552 (j 30 z (j 36 z o)) (by decide +kernel)
private theorem v1975 : ¬P 105226706944 142875037952 :=
  win 5435817984 (j 31 z (j 35 z o)) (by decide +kernel)
private theorem v1976 : ¬P 106300448768 141834850560 :=
  win 137472507904 (j 30 z (j 36 z o)) (by decide +kernel)
private theorem v1977 : ¬P 518617309184 12985831680 :=
  win 8589934592 (j 38 (j 8 z (j 12 z (j 18 z (j 26 (j 32 (j 25 (r v1973) (r v1974)) z) (j 32 z (j 25 (r v1975) (r v1976))))))) o) (by decide +kernel)
private theorem v1978 : ¬P 523986018304 7784894720 :=
  win 2147483648 (j 36 z o) (by decide +kernel)
private theorem v1979 : ¬P 525059760128 6744707328 :=
  win 2181038080 (j 36 z (j 30 z o)) (by decide +kernel)
private theorem v1980 : ¬P 531837755392 178524416 :=
  win 144703488 (j 32 (j 8 z (j 12 z (j 18 z (j 28 (j 26 (j 25 (r v1968) (r v1969)) z) z)))) (j 28 (j 8 z (j 12 z (j 18 z (j 26 (j 25 (r v1970) (r v1971)) (j 25 (r v1972) (r v1977)))))) (j 26 (j 8 z (j 12 z (j 18 z (j 25 (r v1978) (r v1979))))) o))) (by decide +kernel)
private theorem v1981 : ¬P 531984822528 35784712 :=
  win 133128 (j 18 z (j 8 z (j 12 z (j 22 (j 25 (j 21 (r v1816) z) (j 21 (r v1967) (r v1980))) o)))) (by decide +kernel)
private theorem v1982 : P 531984953600 35719176 :=
  lose (j 21 (j 3 (j 11 (j 16 (j 25 (r v1656) (r v1657)) (j 25 (r v1661) (r v1666))) (j 16 (j 25 (r v1667) (r v1668)) (j 25 (r v1669) (r v1670)))) (j 11 (j 16 (j 25 (r v1671) (r v1672)) (j 25 (r v1676) (r v1681))) (j 16 (j 25 (r v1682) (r v1683)) (j 25 (r v1732) (r v1803))))) (j 25 (j 3 (j 11 (j 16 (r v1817) (r v1830)) (j 16 (r v1831) (r v1832))) (j 11 (j 16 (r v1833) (r v1878)) (j 16 (r v1879) (r v1888)))) (j 3 (j 11 (j 16 (r v1922) (r v1923)) (j 16 (r v1924) (r v1925))) (j 11 (j 16 (r v1926) (r v1964)) (j 16 (r v1981) o))))) (by decide +kernel)
private theorem v1983 : ¬P 530839765256 1145184384 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v1984 : ¬P 531913507080 104996992 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v1985 : ¬P 530843959560 1143087232 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v1986 : ¬P 531984810248 35790976 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v1987 : ¬P 530839773448 1145180288 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v1988 : ¬P 531913515272 104992896 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v1989 : ¬P 530839904520 1145114752 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v1990 : ¬P 531913646344 104927360 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v1991 : ¬P 494189674760 36649836672 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v1992 : ¬P 528549413128 3363840128 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v1993 : ¬P 494189674888 36649840704 :=
  win 8192 (j 8 z o) (by decide +kernel)
private theorem v1994 : ¬P 528549413256 3363844160 :=
  win 8192 (j 8 z o) (by decide +kernel)
private theorem v1995 : ¬P 494323892488 36586922112 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v1996 : ¬P 494323892616 36586926144 :=
  win 8192 (j 8 z o) (by decide +kernel)
private theorem v1997 : ¬P 530696896776 1283465344 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v1998 : ¬P 530831114504 1153441920 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v1999 : ¬P 530696896904 1283469376 :=
  win 8192 (j 8 z o) (by decide +kernel)
private theorem v2000 : ¬P 530831114632 1153445952 :=
  win 8192 (j 8 z o) (by decide +kernel)
private theorem v2001 : ¬P 530839773576 1145180224 :=
  win 131072 (j 18 (j 26 (j 22 (j 6 (j 12 (j 30 (r v1991) (r v1992)) z) (j 12 z (j 30 (r v1993) (r v1994)))) z) (j 30 (j 22 z (j 6 (j 12 (r v1995) z) (j 12 z (r v1996)))) (j 6 (j 12 (j 22 (r v1997) (r v1998)) z) (j 12 z (j 22 (r v1999) (r v2000)))))) o) (by decide +kernel)
private theorem v2002 : ¬P 529623154952 2323652736 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v2003 : ¬P 529623155080 2323656768 :=
  win 8192 (j 8 z o) (by decide +kernel)
private theorem v2004 : ¬P 531770638600 243277952 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v2005 : ¬P 531904856328 113254528 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v2006 : ¬P 531770638728 243281984 :=
  win 8192 (j 8 z o) (by decide +kernel)
private theorem v2007 : ¬P 531904856456 113258560 :=
  win 8192 (j 8 z o) (by decide +kernel)
private theorem v2008 : ¬P 531913515400 104992832 :=
  win 131072 (j 18 (j 26 (j 22 (j 6 (j 12 (j 25 (r v1992) (r v2002)) z) (j 12 z (j 25 (r v1994) (r v2003)))) z) (j 6 (j 12 (j 22 (j 25 (r v1997) (r v2004)) (j 25 (r v1998) (r v2005))) z) (j 12 z (j 22 (j 25 (r v1999) (r v2006)) (j 25 (r v2000) (r v2007)))))) o) (by decide +kernel)
private theorem v2009 : ¬P 455266795784 74365149312 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v2010 : ¬P 489626534152 41079152768 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v2011 : ¬P 523986272520 7793156224 :=
  win 2147483648 (j 36 z o) (by decide +kernel)
private theorem v2012 : ¬P 455275184392 74360955008 :=
  win 139392 (j 8 z (j 18 z o)) (by decide +kernel)
private theorem v2013 : ¬P 489634922760 41074958464 :=
  win 139392 (j 8 z (j 18 z o)) (by decide +kernel)
private theorem v2014 : ¬P 523994661128 7788961920 :=
  win 139392 (j 8 z (j 18 z o)) (by decide +kernel)
private theorem v2015 : ¬P 455266803976 74365145216 :=
  win 8519808 (j 8 z (j 18 z o)) (by decide +kernel)
private theorem v2016 : ¬P 489626542344 41079148672 :=
  win 8519808 (j 8 z (j 18 z o)) (by decide +kernel)
private theorem v2017 : ¬P 523986280712 7793152128 :=
  win 8519808 (j 8 z (j 18 z o)) (by decide +kernel)
private theorem v2018 : ¬P 455266804104 74365145152 :=
  win 4563402752 (j 33 z (j 37 z o)) (by decide +kernel)
private theorem v2019 : ¬P 489626542472 41079148608 :=
  win 4563402752 (j 37 z (j 33 z o)) (by decide +kernel)
private theorem v2020 : ¬P 523986280840 7793152064 :=
  win 2147483648 (j 36 z o) (by decide +kernel)
private theorem v2021 : ¬P 455275192584 74360950912 :=
  win 131072 (j 18 z o) (by decide +kernel)
private theorem v2022 : ¬P 489634930952 41074954368 :=
  win 131072 (j 18 z o) (by decide +kernel)
private theorem v2023 : ¬P 523994669320 7788957824 :=
  win 2147483648 (j 36 z o) (by decide +kernel)
private theorem v2024 : ¬P 455275323656 74360885376 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v2025 : ¬P 489635062024 41074888832 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v2026 : ¬P 523994800392 7788892288 :=
  win 2147483648 (j 36 z o) (by decide +kernel)
private theorem v2027 : ¬P 455275192712 74360950848 :=
  win 131072 (j 18 z o) (by decide +kernel)
private theorem v2028 : ¬P 489634931080 41074954304 :=
  win 131072 (j 18 z o) (by decide +kernel)
private theorem v2029 : ¬P 523994669448 7788957760 :=
  win 2147483648 (j 36 z o) (by decide +kernel)
private theorem v2030 : ¬P 455275323784 74360885312 :=
  win 4294967296 (j 33 z (j 37 z o)) (by decide +kernel)
private theorem v2031 : ¬P 489635062152 41074888768 :=
  win 4294967296 (j 37 z (j 33 z o)) (by decide +kernel)
private theorem v2032 : ¬P 523994800520 7788892224 :=
  win 2147483648 (j 36 z o) (by decide +kernel)
private theorem v2033 : ¬P 455535231240 74230931584 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v2034 : ¬P 455543619848 74226737280 :=
  win 134357120 (j 28 z (j 8 z (j 18 z o))) (by decide +kernel)
private theorem v2035 : ¬P 455535239432 74230927488 :=
  win 4096 (j 13 z o) (by decide +kernel)
private theorem v2036 : ¬P 455535239560 74230927424 :=
  win 4294967296 (j 33 z (j 37 z o)) (by decide +kernel)
private theorem v2037 : ¬P 455543628040 74226733184 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v2038 : ¬P 455543759112 74226667648 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v2039 : ¬P 455543628168 74226733120 :=
  win 134348800 (j 18 z (j 28 z o)) (by decide +kernel)
private theorem v2040 : ¬P 455543759240 74226667584 :=
  win 4294967296 (j 33 z (j 37 z o)) (by decide +kernel)
private theorem v2041 : ¬P 530839904648 1145114688 :=
  win 67108864 (j 27 (j 12 (j 6 (j 16 (j 22 (j 31 (j 30 z (r v2009)) (j 30 (r v2010) (r v2011))) (j 31 (j 30 z (r v2012)) (j 30 (r v2013) (r v2014)))) z) z) (j 22 (j 16 (j 6 (j 31 (j 30 z (r v2015)) (j 30 (r v2016) (r v2017))) (j 31 (j 30 z (r v2018)) (j 30 (r v2019) (r v2020)))) z) (j 6 (j 16 (j 31 (j 30 z (r v2021)) (j 30 (r v2022) (r v2023))) (j 31 (j 30 z (r v2024)) (j 30 (r v2025) (r v2026)))) (j 16 (j 31 (j 30 z (r v2027)) (j 30 (r v2028) (r v2029))) (j 31 (j 30 z (r v2030)) (j 30 (r v2031) (r v2032))))))) (j 31 (j 30 z (j 12 (j 6 (j 16 (j 22 (r v2033) (r v2034)) z) z) (j 22 (j 16 (j 6 (r v2035) (r v2036)) z) (j 6 (j 16 (r v2037) (r v2038)) (j 16 (r v2039) (r v2040)))))) o)) (by decide +kernel)
private theorem v2042 : ¬P 525060014344 6752968832 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v2043 : ¬P 525068402952 6748774528 :=
  win 139392 (j 8 z (j 18 z o)) (by decide +kernel)
private theorem v2044 : ¬P 525060022536 6752964736 :=
  win 8519808 (j 8 z (j 18 z o)) (by decide +kernel)
private theorem v2045 : ¬P 525060022664 6752964672 :=
  win 2181038080 (j 36 z (j 30 z o)) (by decide +kernel)
private theorem v2046 : ¬P 525068411144 6748770432 :=
  win 131072 (j 18 z o) (by decide +kernel)
private theorem v2047 : ¬P 525068542216 6748704896 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v2048 : ¬P 525068411272 6748770368 :=
  win 131072 (j 18 z o) (by decide +kernel)
private theorem v2049 : ¬P 525068542344 6748704832 :=
  win 2181038080 (j 36 z (j 30 z o)) (by decide +kernel)
private theorem v2050 : ¬P 531913646472 104927296 :=
  win 67108864 (j 31 (j 25 (j 12 (j 6 (j 16 (j 22 (j 27 (r v2009) (r v2033)) (j 27 (r v2012) (r v2034))) z) z) (j 22 (j 16 (j 6 (j 27 (r v2015) (r v2035)) (j 27 (r v2018) (r v2036))) z) (j 6 (j 16 (j 27 (r v2021) (r v2037)) (j 27 (r v2024) (r v2038))) (j 16 (j 27 (r v2027) (r v2039)) (j 27 (r v2030) (r v2040)))))) z) (j 27 (j 12 (j 6 (j 16 (j 22 (j 25 (r v2011) (r v2042)) (j 25 (r v2014) (r v2043))) z) z) (j 22 (j 16 (j 6 (j 25 (r v2017) (r v2044)) (j 25 (r v2020) (r v2045))) z) (j 6 (j 16 (j 25 (r v2023) (r v2046)) (j 25 (r v2026) (r v2047))) (j 16 (j 25 (r v2029) (r v2048)) (j 25 (r v2032) (r v2049)))))) o)) (by decide +kernel)
private theorem v2051 : ¬P 530843967752 1143083136 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v2052 : ¬P 530844098824 1143017600 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v2053 : ¬P 494189682952 36650094720 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v2054 : ¬P 283467841800 142002364544 :=
  win 4563402752 (j 33 z o) (by decide +kernel)
private theorem v2055 : ¬P 287762809096 139989098624 :=
  win 139720663168 (j 8 z (j 32 z (j 38 z o))) (by decide +kernel)
private theorem v2056 : ¬P 283736277256 141876535424 :=
  win 137581568128 (j 8 z (j 28 z (j 38 z o))) (by decide +kernel)
private theorem v2057 : ¬P 288031244552 139729051776 :=
  win 139729051776 (j 8 z (j 28 z (j 32 z (j 38 z o)))) (by decide +kernel)
private theorem v2058 : ¬P 283467849992 142002622592 :=
  win 4563402752 (j 33 z o) (by decide +kernel)
private theorem v2059 : ¬P 283467841928 142002368576 :=
  win 4563402752 (j 33 z o) (by decide +kernel)
private theorem v2060 : ¬P 283467850120 142002622528 :=
  win 4563402752 (j 33 z o) (by decide +kernel)
private theorem v2061 : ¬P 287762817288 139989356672 :=
  win 139720654848 (j 32 z (j 38 z o)) (by decide +kernel)
private theorem v2062 : ¬P 283736285448 141876793472 :=
  win 137581559808 (j 28 z (j 38 z o)) (by decide +kernel)
private theorem v2063 : ¬P 288031252744 139729309824 :=
  win 139729043456 (j 28 z (j 32 z (j 38 z o))) (by decide +kernel)
private theorem v2064 : ¬P 287762809224 139989102656 :=
  win 139720654848 (j 32 z (j 38 z o)) (by decide +kernel)
private theorem v2065 : ¬P 283736277384 141876539456 :=
  win 137581559808 (j 28 z (j 38 z o)) (by decide +kernel)
private theorem v2066 : ¬P 288031244680 139729055808 :=
  win 139729043456 (j 28 z (j 32 z (j 38 z o))) (by decide +kernel)
private theorem v2067 : ¬P 287762817416 139989356608 :=
  win 139720654848 (j 32 z (j 38 z o)) (by decide +kernel)
private theorem v2068 : ¬P 283736285576 141876793408 :=
  win 137581559808 (j 28 z (j 38 z o)) (by decide +kernel)
private theorem v2069 : ¬P 288031252872 139729309760 :=
  win 139729043456 (j 28 z (j 32 z (j 38 z o))) (by decide +kernel)
private theorem v2070 : ¬P 494189683080 36650094656 :=
  win 34359738368 (j 36 (j 12 (j 6 (j 18 (j 27 (j 23 (j 31 (r v2054) z) z) (j 23 (j 31 z (r v2055)) (j 31 (r v2056) (r v2057)))) z) z) (j 27 (j 23 (j 31 (j 6 (j 18 z (r v2058)) (j 18 (r v2059) (r v2060))) z) z) (j 6 (j 18 z (j 23 (j 31 z (r v2061)) (j 31 (r v2062) (r v2063)))) (j 18 (j 23 (j 31 z (r v2064)) (j 31 (r v2065) (r v2066))) (j 23 (j 31 z (r v2067)) (j 31 (r v2068) (r v2069))))))) o) (by decide +kernel)
private theorem v2071 : ¬P 528549421320 3364098176 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v2072 : ¬P 530696904968 1283723392 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v2073 : ¬P 412316860680 81604386944 :=
  win 73014444032 (j 37 z o) (by decide +kernel)
private theorem v2074 : ¬P 481036337416 49392132224 :=
  win 45097164928 (j 8 z (j 38 z (j 36 z o))) (by decide +kernel)
private theorem v2075 : ¬P 416611827976 79591121024 :=
  win 10871644288 (j 8 z (j 32 z (j 38 z o))) (by decide +kernel)
private theorem v2076 : ¬P 485331304712 45231382656 :=
  win 45231382656 (j 8 z (j 32 z (j 38 z (j 36 z o)))) (by decide +kernel)
private theorem v2077 : ¬P 412316868872 81604644992 :=
  win 73014444032 (j 37 z o) (by decide +kernel)
private theorem v2078 : ¬P 412316860808 81604390976 :=
  win 73014444032 (j 37 z o) (by decide +kernel)
private theorem v2079 : ¬P 412316869000 81604644928 :=
  win 73014444032 (j 37 z o) (by decide +kernel)
private theorem v2080 : ¬P 481036345608 49392390272 :=
  win 45097156608 (j 38 z (j 36 z o)) (by decide +kernel)
private theorem v2081 : ¬P 416611836168 79591379072 :=
  win 10871635968 (j 32 z (j 38 z o)) (by decide +kernel)
private theorem v2082 : ¬P 485331312904 45231640704 :=
  win 45231374336 (j 32 z (j 38 z (j 36 z o))) (by decide +kernel)
private theorem v2083 : ¬P 481036337544 49392136256 :=
  win 45097156608 (j 38 z (j 36 z o)) (by decide +kernel)
private theorem v2084 : ¬P 416611828104 79591125056 :=
  win 10871635968 (j 32 z (j 38 z o)) (by decide +kernel)
private theorem v2085 : ¬P 485331304840 45231386688 :=
  win 45231374336 (j 32 z (j 38 z (j 36 z o))) (by decide +kernel)
private theorem v2086 : ¬P 481036345736 49392390208 :=
  win 45097156608 (j 38 z (j 36 z o)) (by decide +kernel)
private theorem v2087 : ¬P 416611836296 79591379008 :=
  win 10871635968 (j 32 z (j 38 z o)) (by decide +kernel)
private theorem v2088 : ¬P 485331313032 45231640640 :=
  win 45231374336 (j 32 z (j 38 z (j 36 z o))) (by decide +kernel)
private theorem v2089 : ¬P 420906795272 73282887808 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v2090 : ¬P 425201762568 71269621888 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v2091 : ¬P 420906803464 73283145856 :=
  win 73282879488 (j 33 z (j 37 z o)) (by decide +kernel)
private theorem v2092 : ¬P 425201770760 71269879936 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v2093 : ¬P 420906795400 73282891840 :=
  win 73282879488 (j 33 z (j 37 z o)) (by decide +kernel)
private theorem v2094 : ¬P 425201762696 71269625920 :=
  win 8192 (j 8 z o) (by decide +kernel)
private theorem v2095 : ¬P 420906803592 73283145792 :=
  win 73282879488 (j 33 z (j 37 z o)) (by decide +kernel)
private theorem v2096 : ¬P 425201770888 71269879872 :=
  win 68987912192 (j 33 z (j 37 z o)) (by decide +kernel)
private theorem v2097 : ¬P 528549421448 3364098112 :=
  win 1082130432 (j 28 (j 12 (j 6 (j 18 (j 31 (j 27 (j 35 (r v2073) z) z) (j 27 (j 35 z (r v2074)) (j 35 (r v2075) (r v2076)))) z) z) (j 31 (j 27 (j 35 (j 6 (j 18 z (r v2077)) (j 18 (r v2078) (r v2079))) z) z) (j 6 (j 18 z (j 27 (j 35 z (r v2080)) (j 35 (r v2081) (r v2082)))) (j 18 (j 27 (j 35 z (r v2083)) (j 35 (r v2084) (r v2085))) (j 27 (j 35 z (r v2086)) (j 35 (r v2087) (r v2088))))))) (j 35 (j 12 (j 6 (j 18 (j 27 (j 31 (r v2089) z) (j 31 z (r v2090))) z) z) (j 6 (j 18 z (j 27 (j 31 (r v2091) z) (j 31 z (r v2092)))) (j 18 (j 27 (j 31 (r v2093) z) (j 31 z (r v2094))) (j 27 (j 31 (r v2095) z) (j 31 z (r v2096)))))) o)) (by decide +kernel)
private theorem v2098 : ¬P 455266533640 74356629632 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v2099 : ¬P 455534969096 74230800512 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v2100 : ¬P 455266541832 74356887680 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v2101 : ¬P 455534977288 74231058560 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v2102 : ¬P 455266533768 74356633664 :=
  win 8192 (j 8 z o) (by decide +kernel)
private theorem v2103 : ¬P 455534969224 74230804544 :=
  win 8192 (j 8 z o) (by decide +kernel)
private theorem v2104 : ¬P 455266541960 74356887616 :=
  win 4563402752 (j 33 z (j 37 z o)) (by decide +kernel)
private theorem v2105 : ¬P 455534977416 74231058496 :=
  win 4294967296 (j 33 z (j 37 z o)) (by decide +kernel)
private theorem v2106 : ¬P 530696905096 1283723328 :=
  win 67108864 (j 31 (j 30 z (j 12 (j 6 (j 18 (j 23 (j 27 (r v2098) z) (j 27 z (r v2099))) z) z) (j 6 (j 18 z (j 23 (j 27 (r v2100) z) (j 27 z (r v2101)))) (j 18 (j 23 (j 27 (r v2102) z) (j 27 z (r v2103))) (j 23 (j 27 (r v2104) z) (j 27 z (r v2105))))))) o) (by decide +kernel)
private theorem v2107 : ¬P 530843967880 1143083072 :=
  win 2228224 (j 18 (j 26 (j 22 (j 6 (j 12 (j 30 (r v1991) (r v1992)) z) (j 12 z (j 30 (r v1993) (r v1994)))) z) (j 30 (j 22 z (j 6 (j 12 (r v1995) z) (j 12 z (r v1996)))) (j 6 (j 12 (j 22 (r v1997) (r v1998)) z) (j 12 z (j 22 (r v1999) (r v2000)))))) (j 22 (j 12 z (j 30 (j 26 (j 6 (r v2053) (r v2070)) z) (j 6 (j 26 (r v2071) (r v2072)) (j 26 (r v2097) (r v2106))))) o)) (by decide +kernel)
private theorem v2108 : ¬P 494189936904 36649967744 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v2109 : ¬P 528549675272 3363971200 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v2110 : ¬P 530697158920 1283596416 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v2111 : ¬P 494189945096 36649963648 :=
  win 4096 (j 13 z o) (by decide +kernel)
private theorem v2112 : ¬P 489626272008 41070633088 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v2113 : ¬P 489626272136 41070637120 :=
  win 8192 (j 8 z o) (by decide +kernel)
private theorem v2114 : ¬P 421175230728 73157058688 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v2115 : ¬P 421175230856 73157062720 :=
  win 8192 (j 8 z o) (by decide +kernel)
private theorem v2116 : ¬P 493921239304 36909883520 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v2117 : ¬P 425470198024 71009575040 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v2118 : ¬P 493921239432 36909887552 :=
  win 8192 (j 8 z o) (by decide +kernel)
private theorem v2119 : ¬P 425470198152 71009579072 :=
  win 8192 (j 8 z o) (by decide +kernel)
private theorem v2120 : ¬P 494189945224 36649963584 :=
  win 131072 (j 18 (j 27 (j 23 (j 6 (j 12 (j 31 (j 35 (r v2089) z) (j 35 z (r v2112))) z) (j 12 z (j 31 (j 35 (r v2093) z) (j 35 z (r v2113))))) z) (j 31 (j 23 z (j 35 (j 6 (j 12 (r v2114) z) (j 12 z (r v2115))) z)) (j 6 (j 12 (j 23 (j 35 (r v2090) (r v2116)) (j 35 (r v2117) (r v1991))) z) (j 12 z (j 23 (j 35 (r v2094) (r v2118)) (j 35 (r v2119) (r v1993))))))) o) (by decide +kernel)
private theorem v2121 : ¬P 528549683464 3363967104 :=
  win 4096 (j 13 z o) (by decide +kernel)
private theorem v2122 : ¬P 530697167112 1283592320 :=
  win 4096 (j 13 z o) (by decide +kernel)
private theorem v2123 : ¬P 523986010376 7784636544 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v2124 : ¬P 523986010504 7784640576 :=
  win 2147483648 (j 36 z o) (by decide +kernel)
private theorem v2125 : ¬P 528280977672 3623886976 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v2126 : ¬P 528280977800 3623891008 :=
  win 8192 (j 8 z o) (by decide +kernel)
private theorem v2127 : ¬P 528549683592 3363967040 :=
  win 131072 (j 18 (j 27 (j 23 (j 6 (j 12 (j 31 (j 30 z (r v2098)) (j 30 (r v2112) (r v2123))) z) (j 12 z (j 31 (j 30 z (r v2102)) (j 30 (r v2113) (r v2124))))) z) (j 31 (j 23 z (j 30 z (j 6 (j 12 (r v2099) z) (j 12 z (r v2103))))) (j 6 (j 12 (j 23 (j 30 (r v2116) (r v2125)) (j 30 (r v1991) (r v1992))) z) (j 12 z (j 23 (j 30 (r v2118) (r v2126)) (j 30 (r v1993) (r v1994))))))) o) (by decide +kernel)
private theorem v2128 : ¬P 526133494024 5704261760 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v2129 : ¬P 526133494152 5704265792 :=
  win 8192 (j 8 z o) (by decide +kernel)
private theorem v2130 : ¬P 530428461320 1543512192 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v2131 : ¬P 530428461448 1543516224 :=
  win 8192 (j 8 z o) (by decide +kernel)
private theorem v2132 : ¬P 530697167240 1283592256 :=
  win 131072 (j 18 (j 27 (j 23 (j 30 (j 26 (j 6 (j 12 (r v2112) z) (j 12 z (r v2113))) z) (j 6 (j 12 (j 26 (r v2123) (r v2128)) z) (j 12 z (j 26 (r v2124) (r v2129))))) z) (j 30 (j 26 (j 6 (j 12 (j 23 (r v2116) (r v1991)) z) (j 12 z (j 23 (r v2118) (r v1993)))) z) (j 6 (j 12 (j 23 (j 26 (r v2125) (r v2130)) (j 26 (r v1992) (r v1997))) z) (j 12 z (j 23 (j 26 (r v2126) (r v2131)) (j 26 (r v1994) (r v1999))))))) o) (by decide +kernel)
private theorem v2133 : ¬P 530844098952 1143017536 :=
  win 2097152 (j 22 (j 16 (j 12 (j 6 (j 30 (j 26 (r v2108) z) (j 26 (r v2109) (r v2110))) z) (j 30 (j 26 (j 6 (r v2111) (r v2120)) z) (j 6 (j 26 (r v2121) (r v2122)) (j 26 (r v2127) (r v2132))))) z) o) (by decide +kernel)
private theorem v2134 : ¬P 531984818440 35786880 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v2135 : ¬P 531984949512 35721344 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v2136 : ¬P 531837747464 178266240 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v2137 : ¬P 531971965192 48242816 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v2138 : ¬P 531837747592 178270272 :=
  win 8192 (j 8 z o) (by decide +kernel)
private theorem v2139 : ¬P 531971965320 48246848 :=
  win 8192 (j 8 z o) (by decide +kernel)
private theorem v2140 : ¬P 531770646792 243536000 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v2141 : ¬P 531837755656 178524288 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v2142 : ¬P 531770646920 243535936 :=
  win 67108864 (j 31 (j 25 (j 12 (j 6 (j 18 (j 23 (j 27 (r v2098) z) (j 27 z (r v2099))) z) z) (j 6 (j 18 z (j 23 (j 27 (r v2100) z) (j 27 z (r v2101)))) (j 18 (j 23 (j 27 (r v2102) z) (j 27 z (r v2103))) (j 23 (j 27 (r v2104) z) (j 27 z (r v2105)))))) z) o) (by decide +kernel)
private theorem v2143 : ¬P 377957122312 149250121856 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v2144 : ¬P 379030864136 148209934464 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v2145 : ¬P 377957130504 149250379904 :=
  win 1073741824 (j 35 z o) (by decide +kernel)
private theorem v2146 : ¬P 379030872328 148210192512 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v2147 : ¬P 377957122440 149250125888 :=
  win 1073741824 (j 35 z o) (by decide +kernel)
private theorem v2148 : ¬P 379030864264 148209938496 :=
  win 8192 (j 8 z o) (by decide +kernel)
private theorem v2149 : ¬P 377957130632 149250379840 :=
  win 1073741824 (j 35 z o) (by decide +kernel)
private theorem v2150 : ¬P 379030872456 148210192448 :=
  win 2181038080 (j 30 z (j 36 z o)) (by decide +kernel)
private theorem v2151 : ¬P 515396075784 16106135680 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v2152 : ¬P 516469817608 15065948288 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v2153 : ¬P 517543559432 14025760896 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v2154 : ¬P 518617301256 12985573504 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v2155 : ¬P 515396083976 16106393728 :=
  win 2147483648 (j 36 z o) (by decide +kernel)
private theorem v2156 : ¬P 516469825800 15066206336 :=
  win 4294967296 (j 37 z o) (by decide +kernel)
private theorem v2157 : ¬P 517543567624 14026018944 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v2158 : ¬P 518617309448 12985831552 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v2159 : ¬P 515396075912 16106139712 :=
  win 2147483648 (j 36 z o) (by decide +kernel)
private theorem v2160 : ¬P 516469817736 15065952320 :=
  win 4294967296 (j 37 z o) (by decide +kernel)
private theorem v2161 : ¬P 517543559560 14025764928 :=
  win 8192 (j 8 z o) (by decide +kernel)
private theorem v2162 : ¬P 518617301384 12985577536 :=
  win 8192 (j 8 z o) (by decide +kernel)
private theorem v2163 : ¬P 515396084104 16106393664 :=
  win 2147483648 (j 36 z o) (by decide +kernel)
private theorem v2164 : ¬P 516469825928 15066206272 :=
  win 4294967296 (j 37 z o) (by decide +kernel)
private theorem v2165 : ¬P 517543567752 14026018880 :=
  win 5435817984 (j 37 z (j 31 z (j 35 z o))) (by decide +kernel)
private theorem v2166 : ¬P 103079215368 140660187264 :=
  win 139586437120 (j 36 z o) (by decide +kernel)
private theorem v2167 : ¬P 104152957192 139619999872 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v2168 : ¬P 105226699016 142874779776 :=
  win 5435826304 (j 8 z (j 31 z (j 35 z o))) (by decide +kernel)
private theorem v2169 : ¬P 106300440840 141834592384 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v2170 : ¬P 103079223560 140660445312 :=
  win 139586437120 (j 36 z o) (by decide +kernel)
private theorem v2171 : ¬P 104152965384 139620257920 :=
  win 139619991552 (j 30 z (j 36 z o)) (by decide +kernel)
private theorem v2172 : ¬P 105226707208 142875037824 :=
  win 5435817984 (j 31 z (j 35 z o)) (by decide +kernel)
private theorem v2173 : ¬P 106300449032 141834850432 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v2174 : ¬P 103079215496 140660191296 :=
  win 139586437120 (j 36 z o) (by decide +kernel)
private theorem v2175 : ¬P 104152957320 139620003904 :=
  win 139619991552 (j 30 z (j 36 z o)) (by decide +kernel)
private theorem v2176 : ¬P 105226699144 142874783808 :=
  win 5435817984 (j 31 z (j 35 z o)) (by decide +kernel)
private theorem v2177 : ¬P 106300440968 141834596416 :=
  win 8192 (j 8 z o) (by decide +kernel)
private theorem v2178 : ¬P 103079223688 140660445248 :=
  win 139586437120 (j 36 z o) (by decide +kernel)
private theorem v2179 : ¬P 104152965512 139620257856 :=
  win 139619991552 (j 30 z (j 36 z o)) (by decide +kernel)
private theorem v2180 : ¬P 105226707336 142875037760 :=
  win 5435817984 (j 31 z (j 35 z o)) (by decide +kernel)
private theorem v2181 : ¬P 106300449160 141834850368 :=
  win 137472507904 (j 30 z (j 36 z o)) (by decide +kernel)
private theorem v2182 : ¬P 518617309576 12985831488 :=
  win 8589934592 (j 38 (j 12 (j 6 (j 18 (j 26 (j 32 (j 25 (r v2166) (r v2167)) z) (j 32 z (j 25 (r v2168) (r v2169)))) z) z) (j 6 (j 18 z (j 26 (j 32 (j 25 (r v2170) (r v2171)) z) (j 32 z (j 25 (r v2172) (r v2173))))) (j 18 (j 26 (j 32 (j 25 (r v2174) (r v2175)) z) (j 32 z (j 25 (r v2176) (r v2177)))) (j 26 (j 32 (j 25 (r v2178) (r v2179)) z) (j 32 z (j 25 (r v2180) (r v2181))))))) o) (by decide +kernel)
private theorem v2183 : ¬P 525059752200 6744449152 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v2184 : ¬P 523986018568 7784894592 :=
  win 2147483648 (j 36 z o) (by decide +kernel)
private theorem v2185 : ¬P 525059760392 6744707200 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v2186 : ¬P 525059752328 6744453184 :=
  win 8192 (j 8 z o) (by decide +kernel)
private theorem v2187 : ¬P 523986018696 7784894528 :=
  win 2147483648 (j 36 z o) (by decide +kernel)
private theorem v2188 : ¬P 525059760520 6744707136 :=
  win 2181038080 (j 36 z (j 30 z o)) (by decide +kernel)
private theorem v2189 : ¬P 531837755784 178524224 :=
  win 144703488 (j 32 (j 28 (j 26 (j 12 (j 6 (j 18 (j 25 (r v2143) (r v2144)) z) z) (j 6 (j 18 z (j 25 (r v2145) (r v2146))) (j 18 (j 25 (r v2147) (r v2148)) (j 25 (r v2149) (r v2150))))) z) z) (j 28 (j 12 (j 6 (j 18 (j 26 (j 25 (r v2151) (r v2152)) (j 25 (r v2153) (r v2154))) z) z) (j 6 (j 18 z (j 26 (j 25 (r v2155) (r v2156)) (j 25 (r v2157) (r v2158)))) (j 18 (j 26 (j 25 (r v2159) (r v2160)) (j 25 (r v2161) (r v2162))) (j 26 (j 25 (r v2163) (r v2164)) (j 25 (r v2165) (r v2182)))))) (j 26 (j 12 (j 6 (j 18 (j 25 (r v2123) (r v2183)) z) z) (j 6 (j 18 z (j 25 (r v2184) (r v2185))) (j 18 (j 25 (r v2124) (r v2186)) (j 25 (r v2187) (r v2188))))) o))) (by decide +kernel)
private theorem v2190 : ¬P 531984818568 35786816 :=
  win 131072 (j 18 (j 25 (j 21 (j 6 (j 12 (j 22 (r v1997) (r v1998)) z) (j 12 z (j 22 (r v1999) (r v2000)))) z) (j 6 (j 12 (j 22 (j 21 (r v2004) (r v2136)) (j 21 (r v2005) (r v2137))) z) (j 12 z (j 22 (j 21 (r v2006) (r v2138)) (j 21 (r v2007) (r v2139)))))) (j 22 (j 12 z (j 25 (j 21 (j 6 (r v2072) (r v2106)) z) (j 6 (j 21 (r v2140) (r v2141)) (j 21 (r v2142) (r v2189))))) o)) (by decide +kernel)
private theorem v2191 : P 531984949640 35721280 :=
  lose (j 12 (j 6 (j 16 (j 21 (j 25 (r v1983) (r v1984)) (j 25 (r v1985) (r v1986))) z) z) (j 21 (j 6 (j 16 (j 25 (r v1987) (r v1988)) (j 25 (r v1989) (r v1990))) (j 16 (j 25 (r v2001) (r v2008)) (j 25 (r v2041) (r v2050)))) (j 25 (j 6 (j 16 (r v2051) (r v2052)) (j 16 (r v2107) (r v2133))) (j 6 (j 16 (r v2134) (r v2135)) (j 16 (r v2190) o))))) (by decide +kernel)
private theorem v2192 : ¬P 530839765256 1145184388 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v2193 : ¬P 531913507080 104996996 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v2194 : ¬P 530839765260 1145184386 :=
  win 130 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v2195 : ¬P 531913507084 104996994 :=
  win 130 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v2196 : ¬P 530843959560 1143087236 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v2197 : ¬P 530843959564 1143087234 :=
  win 130 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v2198 : ¬P 531984810248 35790980 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v2199 : ¬P 531984810252 35790978 :=
  win 130 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v2200 : ¬P 530839773448 1145180292 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v2201 : ¬P 531913515272 104992900 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v2202 : ¬P 530839904520 1145114756 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v2203 : ¬P 531913646344 104927364 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v2204 : ¬P 530839773576 1145180228 :=
  win 4164 (j 13 z (j 3 z (j 7 z o))) (by decide +kernel)
private theorem v2205 : ¬P 531913515400 104992836 :=
  win 4164 (j 13 z (j 3 z (j 7 z o))) (by decide +kernel)
private theorem v2206 : ¬P 528558071808 3359772928 :=
  win 4198656 (j 23 z (j 13 z o)) (by decide +kernel)
private theorem v2207 : ¬P 528558202880 3359707392 :=
  win 4264192 (j 23 z (j 13 z (j 17 z o))) (by decide +kernel)
private theorem v2208 : ¬P 530839904648 1145114692 :=
  win 68 (j 3 (j 12 z (j 7 (j 22 (j 16 (j 30 (j 26 (r v1733) z) (j 26 (r v1880) (r v1881))) z) (j 26 (j 16 (j 30 (r v1737) (r v2206)) (j 30 (r v1739) (r v2207))) (j 30 (j 16 (r v1738) (r v1741)) (j 16 (r v1656) (r v1661))))) z)) (j 7 z o)) (by decide +kernel)
private theorem v2209 : ¬P 529623425024 2323779840 :=
  win 4352 (j 13 z o) (by decide +kernel)
private theorem v2210 : ¬P 531770908672 243405056 :=
  win 4352 (j 13 z o) (by decide +kernel)
private theorem v2211 : ¬P 529631813632 2319585536 :=
  win 4198656 (j 23 z (j 13 z o)) (by decide +kernel)
private theorem v2212 : ¬P 529631944704 2319520000 :=
  win 4264192 (j 23 z (j 13 z (j 17 z o))) (by decide +kernel)
private theorem v2213 : ¬P 531913646472 104927300 :=
  win 68 (j 3 (j 12 z (j 7 (j 22 (j 16 (j 26 (j 25 (r v1880) (r v2209)) (j 25 (r v1881) (r v2210))) z) (j 26 (j 16 (j 25 (r v2206) (r v2211)) (j 25 (r v2207) (r v2212))) (j 16 (j 25 (r v1656) (r v1657)) (j 25 (r v1661) (r v1666))))) z)) (j 7 z o)) (by decide +kernel)
private theorem v2214 : ¬P 530839773452 1145180290 :=
  win 130 (j 8 z (j 2 z o)) (by decide +kernel)
private theorem v2215 : ¬P 531913515276 104992898 :=
  win 130 (j 8 z (j 2 z o)) (by decide +kernel)
private theorem v2216 : ¬P 530839904524 1145114754 :=
  win 130 (j 8 z (j 2 z o)) (by decide +kernel)
private theorem v2217 : ¬P 531913646348 104927362 :=
  win 130 (j 8 z (j 2 z o)) (by decide +kernel)
private theorem v2218 : ¬P 494189674760 36649836676 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v2219 : ¬P 528549413128 3363840132 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v2220 : ¬P 494189674888 36649840708 :=
  win 4164 (j 3 z (j 7 z o)) (by decide +kernel)
private theorem v2221 : ¬P 528549413256 3363844164 :=
  win 4164 (j 3 z (j 7 z o)) (by decide +kernel)
private theorem v2222 : ¬P 494189674764 36649836674 :=
  win 8322 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v2223 : ¬P 528549413132 3363840130 :=
  win 8322 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v2224 : ¬P 494189674892 36649840706 :=
  win 8194 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v2225 : ¬P 528549413260 3363844162 :=
  win 8194 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v2226 : ¬P 494323892488 36586922116 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v2227 : ¬P 494323892616 36586926148 :=
  win 4164 (j 3 z (j 7 z o)) (by decide +kernel)
private theorem v2228 : ¬P 494323892492 36586922114 :=
  win 8322 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v2229 : ¬P 494323892620 36586926146 :=
  win 8194 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v2230 : ¬P 530696896776 1283465348 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v2231 : ¬P 530831114504 1153441924 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v2232 : ¬P 530696896904 1283469380 :=
  win 4164 (j 3 z (j 7 z o)) (by decide +kernel)
private theorem v2233 : ¬P 530831114632 1153445956 :=
  win 4164 (j 3 z (j 7 z o)) (by decide +kernel)
private theorem v2234 : ¬P 530696896780 1283465346 :=
  win 8322 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v2235 : ¬P 530831114508 1153441922 :=
  win 8322 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v2236 : ¬P 530696896908 1283469378 :=
  win 8194 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v2237 : ¬P 530831114636 1153445954 :=
  win 8194 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v2238 : ¬P 530839773580 1145180226 :=
  win 131072 (j 18 (j 26 (j 22 (j 1 (j 6 (j 12 (j 30 (r v2218) (r v2219)) z) (j 12 z (j 30 (r v2220) (r v2221)))) (j 6 (j 12 (j 30 (r v2222) (r v2223)) z) (j 12 z (j 30 (r v2224) (r v2225))))) z) (j 30 (j 22 z (j 1 (j 6 (j 12 (r v2226) z) (j 12 z (r v2227))) (j 6 (j 12 (r v2228) z) (j 12 z (r v2229))))) (j 1 (j 6 (j 12 (j 22 (r v2230) (r v2231)) z) (j 12 z (j 22 (r v2232) (r v2233)))) (j 6 (j 12 (j 22 (r v2234) (r v2235)) z) (j 12 z (j 22 (r v2236) (r v2237))))))) o) (by decide +kernel)
private theorem v2239 : ¬P 529623154952 2323652740 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v2240 : ¬P 529623155080 2323656772 :=
  win 4164 (j 3 z (j 7 z o)) (by decide +kernel)
private theorem v2241 : ¬P 529623154956 2323652738 :=
  win 8322 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v2242 : ¬P 529623155084 2323656770 :=
  win 8194 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v2243 : ¬P 531770638600 243277956 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v2244 : ¬P 531904856328 113254532 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v2245 : ¬P 531770638728 243281988 :=
  win 4164 (j 3 z (j 7 z o)) (by decide +kernel)
private theorem v2246 : ¬P 531904856456 113258564 :=
  win 4164 (j 3 z (j 7 z o)) (by decide +kernel)
private theorem v2247 : ¬P 531770638604 243277954 :=
  win 8322 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v2248 : ¬P 531904856332 113254530 :=
  win 8322 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v2249 : ¬P 531770638732 243281986 :=
  win 8194 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v2250 : ¬P 531904856460 113258562 :=
  win 8194 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v2251 : ¬P 531913515404 104992834 :=
  win 131072 (j 18 (j 26 (j 22 (j 1 (j 6 (j 12 (j 25 (r v2219) (r v2239)) z) (j 12 z (j 25 (r v2221) (r v2240)))) (j 6 (j 12 (j 25 (r v2223) (r v2241)) z) (j 12 z (j 25 (r v2225) (r v2242))))) z) (j 1 (j 6 (j 12 (j 22 (j 25 (r v2230) (r v2243)) (j 25 (r v2231) (r v2244))) z) (j 12 z (j 22 (j 25 (r v2232) (r v2245)) (j 25 (r v2233) (r v2246))))) (j 6 (j 12 (j 22 (j 25 (r v2234) (r v2247)) (j 25 (r v2235) (r v2248))) z) (j 12 z (j 22 (j 25 (r v2236) (r v2249)) (j 25 (r v2237) (r v2250))))))) o) (by decide +kernel)
private theorem v2252 : ¬P 455266795784 74365149316 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v2253 : ¬P 489626534152 41079152772 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v2254 : ¬P 523986272520 7793156228 :=
  win 2147483648 (j 36 z o) (by decide +kernel)
private theorem v2255 : ¬P 455275184392 74360955012 :=
  win 139392 (j 8 z (j 18 z o)) (by decide +kernel)
private theorem v2256 : ¬P 489634922760 41074958468 :=
  win 139392 (j 8 z (j 18 z o)) (by decide +kernel)
private theorem v2257 : ¬P 523994661128 7788961924 :=
  win 139392 (j 8 z (j 18 z o)) (by decide +kernel)
private theorem v2258 : ¬P 455266795788 74365149314 :=
  win 4563402752 (j 33 z (j 37 z o)) (by decide +kernel)
private theorem v2259 : ¬P 489626534156 41079152770 :=
  win 4563402752 (j 37 z (j 33 z o)) (by decide +kernel)
private theorem v2260 : ¬P 523986272524 7793156226 :=
  win 2147483648 (j 36 z o) (by decide +kernel)
private theorem v2261 : ¬P 455275184396 74360955010 :=
  win 139394 (j 2 z (j 8 z (j 18 z o))) (by decide +kernel)
private theorem v2262 : ¬P 489634922764 41074958466 :=
  win 139394 (j 2 z (j 8 z (j 18 z o))) (by decide +kernel)
private theorem v2263 : ¬P 523994661132 7788961922 :=
  win 139394 (j 2 z (j 8 z (j 18 z o))) (by decide +kernel)
private theorem v2264 : ¬P 455266803976 74365145220 :=
  win 8519808 (j 8 z (j 18 z o)) (by decide +kernel)
private theorem v2265 : ¬P 489626542344 41079148676 :=
  win 8519808 (j 8 z (j 18 z o)) (by decide +kernel)
private theorem v2266 : ¬P 523986280712 7793152132 :=
  win 8519808 (j 8 z (j 18 z o)) (by decide +kernel)
private theorem v2267 : ¬P 455266804104 74365145156 :=
  win 4563402752 (j 33 z (j 37 z o)) (by decide +kernel)
private theorem v2268 : ¬P 489626542472 41079148612 :=
  win 4563402752 (j 37 z (j 33 z o)) (by decide +kernel)
private theorem v2269 : ¬P 523986280840 7793152068 :=
  win 2147483648 (j 36 z o) (by decide +kernel)
private theorem v2270 : ¬P 455266803980 74365145218 :=
  win 8519810 (j 8 z (j 2 z (j 18 z o))) (by decide +kernel)
private theorem v2271 : ¬P 489626542348 41079148674 :=
  win 8519810 (j 8 z (j 2 z (j 18 z o))) (by decide +kernel)
private theorem v2272 : ¬P 523986280716 7793152130 :=
  win 8519810 (j 8 z (j 2 z (j 18 z o))) (by decide +kernel)
private theorem v2273 : ¬P 455266804108 74365145154 :=
  win 4563402752 (j 33 z (j 37 z o)) (by decide +kernel)
private theorem v2274 : ¬P 489626542476 41079148610 :=
  win 4563402752 (j 37 z (j 33 z o)) (by decide +kernel)
private theorem v2275 : ¬P 523986280844 7793152066 :=
  win 2147483648 (j 36 z o) (by decide +kernel)
private theorem v2276 : ¬P 455275192584 74360950916 :=
  win 131072 (j 18 z o) (by decide +kernel)
private theorem v2277 : ¬P 489634930952 41074954372 :=
  win 131072 (j 18 z o) (by decide +kernel)
private theorem v2278 : ¬P 523994669320 7788957828 :=
  win 2147483648 (j 36 z o) (by decide +kernel)
private theorem v2279 : ¬P 455275323656 74360885380 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v2280 : ¬P 489635062024 41074888836 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v2281 : ¬P 523994800392 7788892292 :=
  win 2147483648 (j 36 z o) (by decide +kernel)
private theorem v2282 : ¬P 455275192712 74360950852 :=
  win 131072 (j 18 z o) (by decide +kernel)
private theorem v2283 : ¬P 489634931080 41074954308 :=
  win 131072 (j 18 z o) (by decide +kernel)
private theorem v2284 : ¬P 523994669448 7788957764 :=
  win 2147483648 (j 36 z o) (by decide +kernel)
private theorem v2285 : ¬P 455275323784 74360885316 :=
  win 4264004 (j 13 z (j 3 z (j 7 z (j 17 z (j 23 z o))))) (by decide +kernel)
private theorem v2286 : ¬P 489635062152 41074888772 :=
  win 4264004 (j 13 z (j 3 z (j 7 z (j 17 z (j 23 z o))))) (by decide +kernel)
private theorem v2287 : ¬P 523994800520 7788892228 :=
  win 2147483648 (j 36 z o) (by decide +kernel)
private theorem v2288 : ¬P 455275192588 74360950914 :=
  win 131072 (j 18 z o) (by decide +kernel)
private theorem v2289 : ¬P 489634930956 41074954370 :=
  win 131072 (j 18 z o) (by decide +kernel)
private theorem v2290 : ¬P 523994669324 7788957826 :=
  win 2147483648 (j 36 z o) (by decide +kernel)
private theorem v2291 : ¬P 455275323660 74360885378 :=
  win 130 (j 8 z (j 2 z o)) (by decide +kernel)
private theorem v2292 : ¬P 489635062028 41074888834 :=
  win 130 (j 8 z (j 2 z o)) (by decide +kernel)
private theorem v2293 : ¬P 523994800396 7788892290 :=
  win 2147483648 (j 36 z o) (by decide +kernel)
private theorem v2294 : ¬P 455275192716 74360950850 :=
  win 131072 (j 18 z o) (by decide +kernel)
private theorem v2295 : ¬P 489634931084 41074954306 :=
  win 131072 (j 18 z o) (by decide +kernel)
private theorem v2296 : ¬P 523994669452 7788957762 :=
  win 2147483648 (j 36 z o) (by decide +kernel)
private theorem v2297 : ¬P 455275323788 74360885314 :=
  win 4294967296 (j 33 z (j 37 z o)) (by decide +kernel)
private theorem v2298 : ¬P 489635062156 41074888770 :=
  win 4294967296 (j 37 z (j 33 z o)) (by decide +kernel)
private theorem v2299 : ¬P 523994800524 7788892226 :=
  win 2147483648 (j 36 z o) (by decide +kernel)
private theorem v2300 : ¬P 455535231240 74230931588 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v2301 : ¬P 455543619848 74226737284 :=
  win 134357120 (j 28 z (j 8 z (j 18 z o))) (by decide +kernel)
private theorem v2302 : ¬P 455535231244 74230931586 :=
  win 130 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v2303 : ¬P 455543619852 74226737282 :=
  win 134357122 (j 28 z (j 2 z (j 8 z (j 18 z o)))) (by decide +kernel)
private theorem v2304 : ¬P 455535239432 74230927492 :=
  win 4096 (j 13 z o) (by decide +kernel)
private theorem v2305 : ¬P 455535239560 74230927428 :=
  win 4164 (j 13 z (j 3 z (j 7 z o))) (by decide +kernel)
private theorem v2306 : ¬P 455535239436 74230927490 :=
  win 4096 (j 13 z o) (by decide +kernel)
private theorem v2307 : ¬P 455535239564 74230927426 :=
  win 4294967296 (j 33 z (j 37 z o)) (by decide +kernel)
private theorem v2308 : ¬P 455543628040 74226733188 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v2309 : ¬P 455543759112 74226667652 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v2310 : ¬P 455543628168 74226733124 :=
  win 134348800 (j 18 z (j 28 z o)) (by decide +kernel)
private theorem v2311 : ¬P 455543759240 74226667588 :=
  win 4264004 (j 13 z (j 23 z (j 3 z (j 7 z (j 17 z o))))) (by decide +kernel)
private theorem v2312 : ¬P 455543628044 74226733186 :=
  win 134348800 (j 18 z (j 28 z o)) (by decide +kernel)
private theorem v2313 : ¬P 455543759116 74226667650 :=
  win 130 (j 8 z (j 2 z o)) (by decide +kernel)
private theorem v2314 : ¬P 455543628172 74226733122 :=
  win 134348800 (j 18 z (j 28 z o)) (by decide +kernel)
private theorem v2315 : ¬P 455543759244 74226667586 :=
  win 4294967296 (j 33 z (j 37 z o)) (by decide +kernel)
private theorem v2316 : ¬P 530839904652 1145114690 :=
  win 67108864 (j 27 (j 12 (j 6 (j 16 (j 1 (j 22 (j 31 (j 30 z (r v2252)) (j 30 (r v2253) (r v2254))) (j 31 (j 30 z (r v2255)) (j 30 (r v2256) (r v2257)))) (j 22 (j 31 (j 30 z (r v2258)) (j 30 (r v2259) (r v2260))) (j 31 (j 30 z (r v2261)) (j 30 (r v2262) (r v2263))))) z) z) (j 22 (j 16 (j 1 (j 6 (j 31 (j 30 z (r v2264)) (j 30 (r v2265) (r v2266))) (j 31 (j 30 z (r v2267)) (j 30 (r v2268) (r v2269)))) (j 6 (j 31 (j 30 z (r v2270)) (j 30 (r v2271) (r v2272))) (j 31 (j 30 z (r v2273)) (j 30 (r v2274) (r v2275))))) z) (j 1 (j 6 (j 16 (j 31 (j 30 z (r v2276)) (j 30 (r v2277) (r v2278))) (j 31 (j 30 z (r v2279)) (j 30 (r v2280) (r v2281)))) (j 16 (j 31 (j 30 z (r v2282)) (j 30 (r v2283) (r v2284))) (j 31 (j 30 z (r v2285)) (j 30 (r v2286) (r v2287))))) (j 6 (j 16 (j 31 (j 30 z (r v2288)) (j 30 (r v2289) (r v2290))) (j 31 (j 30 z (r v2291)) (j 30 (r v2292) (r v2293)))) (j 16 (j 31 (j 30 z (r v2294)) (j 30 (r v2295) (r v2296))) (j 31 (j 30 z (r v2297)) (j 30 (r v2298) (r v2299)))))))) (j 31 (j 30 z (j 12 (j 6 (j 16 (j 1 (j 22 (r v2300) (r v2301)) (j 22 (r v2302) (r v2303))) z) z) (j 22 (j 16 (j 1 (j 6 (r v2304) (r v2305)) (j 6 (r v2306) (r v2307))) z) (j 1 (j 6 (j 16 (r v2308) (r v2309)) (j 16 (r v2310) (r v2311))) (j 6 (j 16 (r v2312) (r v2313)) (j 16 (r v2314) (r v2315))))))) o)) (by decide +kernel)
private theorem v2317 : ¬P 525060014344 6752968836 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v2318 : ¬P 525068402952 6748774532 :=
  win 139392 (j 8 z (j 18 z o)) (by decide +kernel)
private theorem v2319 : ¬P 525060014348 6752968834 :=
  win 2181038080 (j 36 z (j 30 z o)) (by decide +kernel)
private theorem v2320 : ¬P 525068402956 6748774530 :=
  win 139394 (j 2 z (j 8 z (j 18 z o))) (by decide +kernel)
private theorem v2321 : ¬P 525060022536 6752964740 :=
  win 8519808 (j 8 z (j 18 z o)) (by decide +kernel)
private theorem v2322 : ¬P 525060022664 6752964676 :=
  win 2181038080 (j 36 z (j 30 z o)) (by decide +kernel)
private theorem v2323 : ¬P 525060022540 6752964738 :=
  win 8519810 (j 8 z (j 2 z (j 18 z o))) (by decide +kernel)
private theorem v2324 : ¬P 525060022668 6752964674 :=
  win 2181038080 (j 36 z (j 30 z o)) (by decide +kernel)
private theorem v2325 : ¬P 525068411144 6748770436 :=
  win 131072 (j 18 z o) (by decide +kernel)
private theorem v2326 : ¬P 525068542216 6748704900 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v2327 : ¬P 525068411272 6748770372 :=
  win 131072 (j 18 z o) (by decide +kernel)
private theorem v2328 : ¬P 525068542344 6748704836 :=
  win 2181038080 (j 36 z (j 30 z o)) (by decide +kernel)
private theorem v2329 : ¬P 525068411148 6748770434 :=
  win 131072 (j 18 z o) (by decide +kernel)
private theorem v2330 : ¬P 525068542220 6748704898 :=
  win 2181038080 (j 36 z (j 30 z o)) (by decide +kernel)
private theorem v2331 : ¬P 525068411276 6748770370 :=
  win 131072 (j 18 z o) (by decide +kernel)
private theorem v2332 : ¬P 525068542348 6748704834 :=
  win 2181038080 (j 36 z (j 30 z o)) (by decide +kernel)
private theorem v2333 : ¬P 531913646476 104927298 :=
  win 67108864 (j 31 (j 25 (j 12 (j 6 (j 16 (j 1 (j 22 (j 27 (r v2252) (r v2300)) (j 27 (r v2255) (r v2301))) (j 22 (j 27 (r v2258) (r v2302)) (j 27 (r v2261) (r v2303)))) z) z) (j 22 (j 16 (j 1 (j 6 (j 27 (r v2264) (r v2304)) (j 27 (r v2267) (r v2305))) (j 6 (j 27 (r v2270) (r v2306)) (j 27 (r v2273) (r v2307)))) z) (j 1 (j 6 (j 16 (j 27 (r v2276) (r v2308)) (j 27 (r v2279) (r v2309))) (j 16 (j 27 (r v2282) (r v2310)) (j 27 (r v2285) (r v2311)))) (j 6 (j 16 (j 27 (r v2288) (r v2312)) (j 27 (r v2291) (r v2313))) (j 16 (j 27 (r v2294) (r v2314)) (j 27 (r v2297) (r v2315))))))) z) (j 27 (j 12 (j 6 (j 16 (j 1 (j 22 (j 25 (r v2254) (r v2317)) (j 25 (r v2257) (r v2318))) (j 22 (j 25 (r v2260) (r v2319)) (j 25 (r v2263) (r v2320)))) z) z) (j 22 (j 16 (j 1 (j 6 (j 25 (r v2266) (r v2321)) (j 25 (r v2269) (r v2322))) (j 6 (j 25 (r v2272) (r v2323)) (j 25 (r v2275) (r v2324)))) z) (j 1 (j 6 (j 16 (j 25 (r v2278) (r v2325)) (j 25 (r v2281) (r v2326))) (j 16 (j 25 (r v2284) (r v2327)) (j 25 (r v2287) (r v2328)))) (j 6 (j 16 (j 25 (r v2290) (r v2329)) (j 25 (r v2293) (r v2330))) (j 16 (j 25 (r v2296) (r v2331)) (j 25 (r v2299) (r v2332))))))) o)) (by decide +kernel)
private theorem v2334 : ¬P 530843967752 1143083140 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v2335 : ¬P 530844098824 1143017604 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v2336 : ¬P 530843967880 1143083076 :=
  win 4164 (j 13 z (j 3 z (j 7 z o))) (by decide +kernel)
private theorem v2337 : ¬P 455275184384 74360955016 :=
  win 4194304 (j 23 z o) (by decide +kernel)
private theorem v2338 : ¬P 489634922752 41074958472 :=
  win 4194304 (j 23 z o) (by decide +kernel)
private theorem v2339 : ¬P 523994661120 7788961928 :=
  win 2147483648 (j 36 z o) (by decide +kernel)
private theorem v2340 : ¬P 455275192576 74360950920 :=
  win 131208 (j 18 z (j 8 z o)) (by decide +kernel)
private theorem v2341 : ¬P 489634930944 41074954376 :=
  win 131208 (j 18 z (j 8 z o)) (by decide +kernel)
private theorem v2342 : ¬P 523994669312 7788957832 :=
  win 131208 (j 18 z (j 8 z o)) (by decide +kernel)
private theorem v2343 : ¬P 455275323648 74360885384 :=
  win 4263936 (j 13 z (j 17 z (j 23 z o))) (by decide +kernel)
private theorem v2344 : ¬P 489635062016 41074888840 :=
  win 4263936 (j 13 z (j 17 z (j 23 z o))) (by decide +kernel)
private theorem v2345 : ¬P 523994800384 7788892296 :=
  win 2147483648 (j 36 z o) (by decide +kernel)
private theorem v2346 : ¬P 455543619840 74226737288 :=
  win 4194304 (j 23 z o) (by decide +kernel)
private theorem v2347 : ¬P 455547814144 74224640136 :=
  win 136445952 (j 28 z (j 18 z (j 22 z o))) (by decide +kernel)
private theorem v2348 : ¬P 455547814152 74224640132 :=
  win 136454272 (j 28 z (j 8 z (j 18 z (j 22 z o)))) (by decide +kernel)
private theorem v2349 : ¬P 455543628032 74226733192 :=
  win 131208 (j 18 z (j 8 z o)) (by decide +kernel)
private theorem v2350 : ¬P 455547822336 74224636040 :=
  win 136446088 (j 18 z (j 28 z (j 8 z (j 22 z o)))) (by decide +kernel)
private theorem v2351 : ¬P 455543759104 74226667656 :=
  win 4263936 (j 13 z (j 23 z (j 17 z o))) (by decide +kernel)
private theorem v2352 : ¬P 455547953408 74224570504 :=
  win 4294967296 (j 33 z (j 37 z o)) (by decide +kernel)
private theorem v2353 : ¬P 455547822344 74224636036 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v2354 : ¬P 455547953416 74224570500 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v2355 : ¬P 455547822472 74224635972 :=
  win 136445952 (j 18 z (j 28 z (j 22 z o))) (by decide +kernel)
private theorem v2356 : ¬P 455547953544 74224570436 :=
  win 4294967296 (j 33 z (j 37 z o)) (by decide +kernel)
private theorem v2357 : ¬P 530844098952 1143017540 :=
  win 67108864 (j 27 (j 21 (j 12 (j 6 (j 16 (j 2 (j 31 (j 30 z (r v2337)) (j 30 (r v2338) (r v2339))) (j 31 (j 30 z (r v2255)) (j 30 (r v2256) (r v2257)))) z) z) (j 2 (j 6 (j 16 (j 31 (j 30 z (r v2340)) (j 30 (r v2341) (r v2342))) (j 31 (j 30 z (r v2343)) (j 30 (r v2344) (r v2345)))) z) (j 6 (j 16 (j 31 (j 30 z (r v2276)) (j 30 (r v2277) (r v2278))) (j 31 (j 30 z (r v2279)) (j 30 (r v2280) (r v2281)))) (j 16 (j 31 (j 30 z (r v2282)) (j 30 (r v2283) (r v2284))) (j 31 (j 30 z (r v2285)) (j 30 (r v2286) (r v2287))))))) z) (j 31 (j 30 z (j 12 (j 6 (j 16 (j 2 (j 21 (r v2346) (r v2347)) (j 21 (r v2301) (r v2348))) z) z) (j 2 (j 6 (j 16 (j 21 (r v2349) (r v2350)) (j 21 (r v2351) (r v2352))) z) (j 6 (j 16 (j 21 (r v2308) (r v2353)) (j 21 (r v2309) (r v2354))) (j 16 (j 21 (r v2310) (r v2355)) (j 21 (r v2311) (r v2356))))))) o)) (by decide +kernel)
private theorem v2358 : ¬P 530843967756 1143083138 :=
  win 130 (j 8 z (j 2 z o)) (by decide +kernel)
private theorem v2359 : ¬P 530844098828 1143017602 :=
  win 130 (j 8 z (j 2 z o)) (by decide +kernel)
private theorem v2360 : ¬P 494189682952 36650094724 :=
  win 266244 (j 3 z (j 13 z o)) (by decide +kernel)
private theorem v2361 : ¬P 494189683080 36650094660 :=
  win 266308 (j 3 z (j 7 z (j 13 z o))) (by decide +kernel)
private theorem v2362 : ¬P 494189682956 36650094722 :=
  win 130 (j 8 z (j 2 z o)) (by decide +kernel)
private theorem v2363 : ¬P 283467841800 142002364548 :=
  win 4563411072 (j 8 z (j 33 z o)) (by decide +kernel)
private theorem v2364 : ¬P 283467841804 142002364546 :=
  win 4563411074 (j 2 z (j 8 z (j 33 z o))) (by decide +kernel)
private theorem v2365 : ¬P 287762809096 139989098628 :=
  win 139720663168 (j 8 z (j 32 z (j 38 z o))) (by decide +kernel)
private theorem v2366 : ¬P 283736277256 141876535428 :=
  win 137581568128 (j 8 z (j 28 z (j 38 z o))) (by decide +kernel)
private theorem v2367 : ¬P 288031244552 139729051780 :=
  win 139729051776 (j 8 z (j 28 z (j 32 z (j 38 z o)))) (by decide +kernel)
private theorem v2368 : ¬P 287762809100 139989098626 :=
  win 139720663170 (j 2 z (j 8 z (j 32 z (j 38 z o)))) (by decide +kernel)
private theorem v2369 : ¬P 283736277260 141876535426 :=
  win 137581568130 (j 2 z (j 8 z (j 28 z (j 38 z o)))) (by decide +kernel)
private theorem v2370 : ¬P 288031244556 139729051778 :=
  win 139729051778 (j 2 z (j 8 z (j 28 z (j 32 z (j 38 z o))))) (by decide +kernel)
private theorem v2371 : ¬P 283467849992 142002622596 :=
  win 4563668996 (j 3 z (j 13 z (j 33 z o))) (by decide +kernel)
private theorem v2372 : ¬P 283467841928 142002368580 :=
  win 4563406916 (j 3 z (j 7 z (j 33 z o))) (by decide +kernel)
private theorem v2373 : ¬P 283467850120 142002622532 :=
  win 4563669060 (j 3 z (j 7 z (j 13 z (j 33 z o)))) (by decide +kernel)
private theorem v2374 : ¬P 283467849996 142002622594 :=
  win 4563402752 (j 33 z o) (by decide +kernel)
private theorem v2375 : ¬P 283467841932 142002368578 :=
  win 4563402752 (j 33 z o) (by decide +kernel)
private theorem v2376 : ¬P 283467850124 142002622530 :=
  win 4563402752 (j 33 z o) (by decide +kernel)
private theorem v2377 : ¬P 287762817288 139989356676 :=
  win 139720921092 (j 3 z (j 13 z (j 32 z (j 38 z o)))) (by decide +kernel)
private theorem v2378 : ¬P 283736285448 141876793476 :=
  win 137581826052 (j 3 z (j 13 z (j 28 z (j 38 z o)))) (by decide +kernel)
private theorem v2379 : ¬P 288031252744 139729309828 :=
  win 139729309700 (j 3 z (j 13 z (j 28 z (j 32 z (j 38 z o))))) (by decide +kernel)
private theorem v2380 : ¬P 287762809224 139989102660 :=
  win 139720659012 (j 3 z (j 7 z (j 32 z (j 38 z o)))) (by decide +kernel)
private theorem v2381 : ¬P 283736277384 141876539460 :=
  win 137581563972 (j 3 z (j 7 z (j 28 z (j 38 z o)))) (by decide +kernel)
private theorem v2382 : ¬P 288031244680 139729055812 :=
  win 139729047620 (j 3 z (j 7 z (j 28 z (j 32 z (j 38 z o))))) (by decide +kernel)
private theorem v2383 : ¬P 287762817416 139989356612 :=
  win 139720921156 (j 3 z (j 7 z (j 13 z (j 32 z (j 38 z o))))) (by decide +kernel)
private theorem v2384 : ¬P 283736285576 141876793412 :=
  win 137581826116 (j 3 z (j 7 z (j 13 z (j 28 z (j 38 z o))))) (by decide +kernel)
private theorem v2385 : ¬P 288031252872 139729309764 :=
  win 139729309764 (j 3 z (j 7 z (j 13 z (j 28 z (j 32 z (j 38 z o)))))) (by decide +kernel)
private theorem v2386 : ¬P 287762817292 139989356674 :=
  win 139720654848 (j 32 z (j 38 z o)) (by decide +kernel)
private theorem v2387 : ¬P 283736285452 141876793474 :=
  win 137581559808 (j 28 z (j 38 z o)) (by decide +kernel)
private theorem v2388 : ¬P 288031252748 139729309826 :=
  win 139729043456 (j 28 z (j 32 z (j 38 z o))) (by decide +kernel)
private theorem v2389 : ¬P 287762809228 139989102658 :=
  win 139720654848 (j 32 z (j 38 z o)) (by decide +kernel)
private theorem v2390 : ¬P 283736277388 141876539458 :=
  win 137581559808 (j 28 z (j 38 z o)) (by decide +kernel)
private theorem v2391 : ¬P 288031244684 139729055810 :=
  win 139729043456 (j 28 z (j 32 z (j 38 z o))) (by decide +kernel)
private theorem v2392 : ¬P 287762817420 139989356610 :=
  win 139720654848 (j 32 z (j 38 z o)) (by decide +kernel)
private theorem v2393 : ¬P 283736285580 141876793410 :=
  win 137581559808 (j 28 z (j 38 z o)) (by decide +kernel)
private theorem v2394 : ¬P 288031252876 139729309762 :=
  win 139729043456 (j 28 z (j 32 z (j 38 z o))) (by decide +kernel)
private theorem v2395 : ¬P 494189683084 36650094658 :=
  win 34359738368 (j 36 (j 12 (j 6 (j 18 (j 27 (j 23 (j 31 (j 1 (r v2363) (r v2364)) z) z) (j 1 (j 23 (j 31 z (r v2365)) (j 31 (r v2366) (r v2367))) (j 23 (j 31 z (r v2368)) (j 31 (r v2369) (r v2370))))) z) z) (j 27 (j 23 (j 31 (j 1 (j 6 (j 18 z (r v2371)) (j 18 (r v2372) (r v2373))) (j 6 (j 18 z (r v2374)) (j 18 (r v2375) (r v2376)))) z) z) (j 1 (j 6 (j 18 z (j 23 (j 31 z (r v2377)) (j 31 (r v2378) (r v2379)))) (j 18 (j 23 (j 31 z (r v2380)) (j 31 (r v2381) (r v2382))) (j 23 (j 31 z (r v2383)) (j 31 (r v2384) (r v2385))))) (j 6 (j 18 z (j 23 (j 31 z (r v2386)) (j 31 (r v2387) (r v2388)))) (j 18 (j 23 (j 31 z (r v2389)) (j 31 (r v2390) (r v2391))) (j 23 (j 31 z (r v2392)) (j 31 (r v2393) (r v2394)))))))) o) (by decide +kernel)
private theorem v2396 : ¬P 528549421320 3364098180 :=
  win 266244 (j 3 z (j 13 z o)) (by decide +kernel)
private theorem v2397 : ¬P 530696904968 1283723396 :=
  win 266244 (j 3 z (j 13 z o)) (by decide +kernel)
private theorem v2398 : ¬P 528549421448 3364098116 :=
  win 266308 (j 3 z (j 7 z (j 13 z o))) (by decide +kernel)
private theorem v2399 : ¬P 530696905096 1283723332 :=
  win 266308 (j 3 z (j 7 z (j 13 z o))) (by decide +kernel)
private theorem v2400 : ¬P 528549421324 3364098178 :=
  win 130 (j 8 z (j 2 z o)) (by decide +kernel)
private theorem v2401 : ¬P 530696904972 1283723394 :=
  win 130 (j 8 z (j 2 z o)) (by decide +kernel)
private theorem v2402 : ¬P 412316860680 81604386948 :=
  win 73014452352 (j 8 z (j 37 z o)) (by decide +kernel)
private theorem v2403 : ¬P 412316860684 81604386946 :=
  win 73014452354 (j 2 z (j 8 z (j 37 z o))) (by decide +kernel)
private theorem v2404 : ¬P 481036337416 49392132228 :=
  win 45097164928 (j 8 z (j 38 z (j 36 z o))) (by decide +kernel)
private theorem v2405 : ¬P 416611827976 79591121028 :=
  win 10871644288 (j 8 z (j 32 z (j 38 z o))) (by decide +kernel)
private theorem v2406 : ¬P 485331304712 45231382660 :=
  win 45231382656 (j 8 z (j 32 z (j 38 z (j 36 z o)))) (by decide +kernel)
private theorem v2407 : ¬P 481036337420 49392132226 :=
  win 45097164930 (j 2 z (j 8 z (j 38 z (j 36 z o)))) (by decide +kernel)
private theorem v2408 : ¬P 416611827980 79591121026 :=
  win 10871644290 (j 2 z (j 8 z (j 32 z (j 38 z o)))) (by decide +kernel)
private theorem v2409 : ¬P 485331304716 45231382658 :=
  win 45231382658 (j 2 z (j 8 z (j 32 z (j 38 z (j 36 z o))))) (by decide +kernel)
private theorem v2410 : ¬P 412316868872 81604644996 :=
  win 73014710276 (j 3 z (j 13 z (j 37 z o))) (by decide +kernel)
private theorem v2411 : ¬P 412316860808 81604390980 :=
  win 73014448196 (j 3 z (j 7 z (j 37 z o))) (by decide +kernel)
private theorem v2412 : ¬P 412316869000 81604644932 :=
  win 73014710340 (j 3 z (j 7 z (j 13 z (j 37 z o)))) (by decide +kernel)
private theorem v2413 : ¬P 412316868876 81604644994 :=
  win 73014444032 (j 37 z o) (by decide +kernel)
private theorem v2414 : ¬P 412316860812 81604390978 :=
  win 73014444032 (j 37 z o) (by decide +kernel)
private theorem v2415 : ¬P 412316869004 81604644930 :=
  win 73014444032 (j 37 z o) (by decide +kernel)
private theorem v2416 : ¬P 481036345608 49392390276 :=
  win 45097422852 (j 3 z (j 13 z (j 38 z (j 36 z o)))) (by decide +kernel)
private theorem v2417 : ¬P 416611836168 79591379076 :=
  win 10871902212 (j 3 z (j 13 z (j 32 z (j 38 z o)))) (by decide +kernel)
private theorem v2418 : ¬P 485331312904 45231640708 :=
  win 45231640580 (j 3 z (j 13 z (j 32 z (j 38 z (j 36 z o))))) (by decide +kernel)
private theorem v2419 : ¬P 481036337544 49392136260 :=
  win 45097160772 (j 3 z (j 7 z (j 38 z (j 36 z o)))) (by decide +kernel)
private theorem v2420 : ¬P 416611828104 79591125060 :=
  win 10871640132 (j 3 z (j 7 z (j 32 z (j 38 z o)))) (by decide +kernel)
private theorem v2421 : ¬P 485331304840 45231386692 :=
  win 45231378500 (j 3 z (j 7 z (j 32 z (j 38 z (j 36 z o))))) (by decide +kernel)
private theorem v2422 : ¬P 481036345736 49392390212 :=
  win 45097422916 (j 3 z (j 7 z (j 13 z (j 38 z (j 36 z o))))) (by decide +kernel)
private theorem v2423 : ¬P 416611836296 79591379012 :=
  win 10871902276 (j 3 z (j 7 z (j 13 z (j 32 z (j 38 z o))))) (by decide +kernel)
private theorem v2424 : ¬P 485331313032 45231640644 :=
  win 45231640644 (j 3 z (j 7 z (j 13 z (j 32 z (j 38 z (j 36 z o)))))) (by decide +kernel)
private theorem v2425 : ¬P 481036345612 49392390274 :=
  win 45097156608 (j 38 z (j 36 z o)) (by decide +kernel)
private theorem v2426 : ¬P 416611836172 79591379074 :=
  win 10871635968 (j 32 z (j 38 z o)) (by decide +kernel)
private theorem v2427 : ¬P 485331312908 45231640706 :=
  win 45231374336 (j 32 z (j 38 z (j 36 z o))) (by decide +kernel)
private theorem v2428 : ¬P 481036337548 49392136258 :=
  win 45097156608 (j 38 z (j 36 z o)) (by decide +kernel)
private theorem v2429 : ¬P 416611828108 79591125058 :=
  win 10871635968 (j 32 z (j 38 z o)) (by decide +kernel)
private theorem v2430 : ¬P 485331304844 45231386690 :=
  win 45231374336 (j 32 z (j 38 z (j 36 z o))) (by decide +kernel)
private theorem v2431 : ¬P 481036345740 49392390210 :=
  win 45097156608 (j 38 z (j 36 z o)) (by decide +kernel)
private theorem v2432 : ¬P 416611836300 79591379010 :=
  win 10871635968 (j 32 z (j 38 z o)) (by decide +kernel)
private theorem v2433 : ¬P 485331313036 45231640642 :=
  win 45231374336 (j 32 z (j 38 z (j 36 z o))) (by decide +kernel)
private theorem v2434 : ¬P 420906795272 73282887812 :=
  win 73282887808 (j 8 z (j 33 z (j 37 z o))) (by decide +kernel)
private theorem v2435 : ¬P 425201762568 71269621892 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v2436 : ¬P 420906795276 73282887810 :=
  win 73282887810 (j 2 z (j 8 z (j 33 z (j 37 z o)))) (by decide +kernel)
private theorem v2437 : ¬P 425201762572 71269621890 :=
  win 8322 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v2438 : ¬P 420906803464 73283145860 :=
  win 73283145732 (j 3 z (j 13 z (j 33 z (j 37 z o)))) (by decide +kernel)
private theorem v2439 : ¬P 425201770760 71269879940 :=
  win 266244 (j 3 z (j 13 z o)) (by decide +kernel)
private theorem v2440 : ¬P 420906795400 73282891844 :=
  win 73282883652 (j 3 z (j 7 z (j 33 z (j 37 z o)))) (by decide +kernel)
private theorem v2441 : ¬P 425201762696 71269625924 :=
  win 4164 (j 3 z (j 7 z o)) (by decide +kernel)
private theorem v2442 : ¬P 420906803592 73283145796 :=
  win 73283145796 (j 3 z (j 7 z (j 13 z (j 33 z (j 37 z o))))) (by decide +kernel)
private theorem v2443 : ¬P 425201770888 71269879876 :=
  win 266308 (j 3 z (j 7 z (j 13 z o))) (by decide +kernel)
private theorem v2444 : ¬P 420906803468 73283145858 :=
  win 73282879488 (j 33 z (j 37 z o)) (by decide +kernel)
private theorem v2445 : ¬P 425201770764 71269879938 :=
  win 68987912192 (j 33 z (j 37 z o)) (by decide +kernel)
private theorem v2446 : ¬P 420906795404 73282891842 :=
  win 73282879488 (j 33 z (j 37 z o)) (by decide +kernel)
private theorem v2447 : ¬P 425201762700 71269625922 :=
  win 68987912192 (j 33 z (j 37 z o)) (by decide +kernel)
private theorem v2448 : ¬P 420906803596 73283145794 :=
  win 73282879488 (j 33 z (j 37 z o)) (by decide +kernel)
private theorem v2449 : ¬P 425201770892 71269879874 :=
  win 68987912192 (j 33 z (j 37 z o)) (by decide +kernel)
private theorem v2450 : ¬P 528549421452 3364098114 :=
  win 1082130432 (j 28 (j 12 (j 6 (j 18 (j 31 (j 27 (j 35 (j 1 (r v2402) (r v2403)) z) z) (j 1 (j 27 (j 35 z (r v2404)) (j 35 (r v2405) (r v2406))) (j 27 (j 35 z (r v2407)) (j 35 (r v2408) (r v2409))))) z) z) (j 31 (j 27 (j 35 (j 1 (j 6 (j 18 z (r v2410)) (j 18 (r v2411) (r v2412))) (j 6 (j 18 z (r v2413)) (j 18 (r v2414) (r v2415)))) z) z) (j 1 (j 6 (j 18 z (j 27 (j 35 z (r v2416)) (j 35 (r v2417) (r v2418)))) (j 18 (j 27 (j 35 z (r v2419)) (j 35 (r v2420) (r v2421))) (j 27 (j 35 z (r v2422)) (j 35 (r v2423) (r v2424))))) (j 6 (j 18 z (j 27 (j 35 z (r v2425)) (j 35 (r v2426) (r v2427)))) (j 18 (j 27 (j 35 z (r v2428)) (j 35 (r v2429) (r v2430))) (j 27 (j 35 z (r v2431)) (j 35 (r v2432) (r v2433)))))))) (j 35 (j 12 (j 6 (j 18 (j 1 (j 27 (j 31 (r v2434) z) (j 31 z (r v2435))) (j 27 (j 31 (r v2436) z) (j 31 z (r v2437)))) z) z) (j 1 (j 6 (j 18 z (j 27 (j 31 (r v2438) z) (j 31 z (r v2439)))) (j 18 (j 27 (j 31 (r v2440) z) (j 31 z (r v2441))) (j 27 (j 31 (r v2442) z) (j 31 z (r v2443))))) (j 6 (j 18 z (j 27 (j 31 (r v2444) z) (j 31 z (r v2445)))) (j 18 (j 27 (j 31 (r v2446) z) (j 31 z (r v2447))) (j 27 (j 31 (r v2448) z) (j 31 z (r v2449))))))) o)) (by decide +kernel)
private theorem v2451 : ¬P 530696905100 1283723330 :=
  win 1149239296 (j 31 (j 27 (j 35 (j 12 (j 6 (j 18 (j 1 (j 28 (r v2402) (r v2434)) (j 28 (r v2403) (r v2436))) z) z) (j 1 (j 6 (j 18 z (j 28 (r v2410) (r v2438))) (j 18 (j 28 (r v2411) (r v2440)) (j 28 (r v2412) (r v2442)))) (j 6 (j 18 z (j 28 (r v2413) (r v2444))) (j 18 (j 28 (r v2414) (r v2446)) (j 28 (r v2415) (r v2448)))))) z) z) (j 28 (j 12 (j 6 (j 18 (j 1 (j 27 (j 35 z (r v2404)) (j 35 (r v2405) (r v2406))) (j 27 (j 35 z (r v2407)) (j 35 (r v2408) (r v2409)))) z) z) (j 1 (j 6 (j 18 z (j 27 (j 35 z (r v2416)) (j 35 (r v2417) (r v2418)))) (j 18 (j 27 (j 35 z (r v2419)) (j 35 (r v2420) (r v2421))) (j 27 (j 35 z (r v2422)) (j 35 (r v2423) (r v2424))))) (j 6 (j 18 z (j 27 (j 35 z (r v2425)) (j 35 (r v2426) (r v2427)))) (j 18 (j 27 (j 35 z (r v2428)) (j 35 (r v2429) (r v2430))) (j 27 (j 35 z (r v2431)) (j 35 (r v2432) (r v2433))))))) (j 35 (j 27 z (j 12 (j 6 (j 18 (j 1 (r v2435) (r v2437)) z) z) (j 1 (j 6 (j 18 z (r v2439)) (j 18 (r v2441) (r v2443))) (j 6 (j 18 z (r v2445)) (j 18 (r v2447) (r v2449)))))) o))) (by decide +kernel)
private theorem v2452 : ¬P 530843967884 1143083074 :=
  win 2228224 (j 18 (j 26 (j 22 (j 1 (j 6 (j 12 (j 30 (r v2218) (r v2219)) z) (j 12 z (j 30 (r v2220) (r v2221)))) (j 6 (j 12 (j 30 (r v2222) (r v2223)) z) (j 12 z (j 30 (r v2224) (r v2225))))) z) (j 30 (j 22 z (j 1 (j 6 (j 12 (r v2226) z) (j 12 z (r v2227))) (j 6 (j 12 (r v2228) z) (j 12 z (r v2229))))) (j 1 (j 6 (j 12 (j 22 (r v2230) (r v2231)) z) (j 12 z (j 22 (r v2232) (r v2233)))) (j 6 (j 12 (j 22 (r v2234) (r v2235)) z) (j 12 z (j 22 (r v2236) (r v2237))))))) (j 22 (j 12 z (j 30 (j 26 (j 1 (j 6 (r v2360) (r v2361)) (j 6 (r v2362) (r v2395))) z) (j 1 (j 6 (j 26 (r v2396) (r v2397)) (j 26 (r v2398) (r v2399))) (j 6 (j 26 (r v2400) (r v2401)) (j 26 (r v2450) (r v2451)))))) o)) (by decide +kernel)
private theorem v2453 : ¬P 494189936904 36649967748 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v2454 : ¬P 494189936908 36649967746 :=
  win 130 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v2455 : ¬P 528549675272 3363971204 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v2456 : ¬P 530697158920 1283596420 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v2457 : ¬P 528549675276 3363971202 :=
  win 130 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v2458 : ¬P 530697158924 1283596418 :=
  win 130 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v2459 : ¬P 494189945096 36649963652 :=
  win 4096 (j 13 z o) (by decide +kernel)
private theorem v2460 : ¬P 494189945224 36649963588 :=
  win 4164 (j 13 z (j 3 z (j 7 z o))) (by decide +kernel)
private theorem v2461 : ¬P 494189945100 36649963650 :=
  win 4096 (j 13 z o) (by decide +kernel)
private theorem v2462 : ¬P 489626272008 41070633092 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v2463 : ¬P 489626272136 41070637124 :=
  win 4164 (j 3 z (j 7 z o)) (by decide +kernel)
private theorem v2464 : ¬P 489626272012 41070633090 :=
  win 8322 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v2465 : ¬P 489626272140 41070637122 :=
  win 4563402752 (j 37 z (j 33 z o)) (by decide +kernel)
private theorem v2466 : ¬P 421175230728 73157058692 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v2467 : ¬P 421175230856 73157062724 :=
  win 4164 (j 3 z (j 7 z o)) (by decide +kernel)
private theorem v2468 : ¬P 421175230732 73157058690 :=
  win 8322 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v2469 : ¬P 421175230860 73157062722 :=
  win 73014444032 (j 33 z (j 37 z o)) (by decide +kernel)
private theorem v2470 : ¬P 493921239304 36909883524 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v2471 : ¬P 425470198024 71009575044 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v2472 : ¬P 493921239432 36909887556 :=
  win 4164 (j 3 z (j 7 z o)) (by decide +kernel)
private theorem v2473 : ¬P 425470198152 71009579076 :=
  win 4164 (j 3 z (j 7 z o)) (by decide +kernel)
private theorem v2474 : ¬P 493921239308 36909883522 :=
  win 8322 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v2475 : ¬P 425470198028 71009575042 :=
  win 8322 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v2476 : ¬P 493921239436 36909887554 :=
  win 8194 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v2477 : ¬P 425470198156 71009579074 :=
  win 8194 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v2478 : ¬P 494189945228 36649963586 :=
  win 131072 (j 18 (j 27 (j 23 (j 1 (j 6 (j 12 (j 31 (j 35 (r v2434) z) (j 35 z (r v2462))) z) (j 12 z (j 31 (j 35 (r v2440) z) (j 35 z (r v2463))))) (j 6 (j 12 (j 31 (j 35 (r v2436) z) (j 35 z (r v2464))) z) (j 12 z (j 31 (j 35 (r v2446) z) (j 35 z (r v2465)))))) z) (j 31 (j 23 z (j 35 (j 1 (j 6 (j 12 (r v2466) z) (j 12 z (r v2467))) (j 6 (j 12 (r v2468) z) (j 12 z (r v2469)))) z)) (j 1 (j 6 (j 12 (j 23 (j 35 (r v2435) (r v2470)) (j 35 (r v2471) (r v2218))) z) (j 12 z (j 23 (j 35 (r v2441) (r v2472)) (j 35 (r v2473) (r v2220))))) (j 6 (j 12 (j 23 (j 35 (r v2437) (r v2474)) (j 35 (r v2475) (r v2222))) z) (j 12 z (j 23 (j 35 (r v2447) (r v2476)) (j 35 (r v2477) (r v2224)))))))) o) (by decide +kernel)
private theorem v2479 : ¬P 528549683464 3363967108 :=
  win 4096 (j 13 z o) (by decide +kernel)
private theorem v2480 : ¬P 530697167112 1283592324 :=
  win 4096 (j 13 z o) (by decide +kernel)
private theorem v2481 : ¬P 528549683592 3363967044 :=
  win 4164 (j 13 z (j 3 z (j 7 z o))) (by decide +kernel)
private theorem v2482 : ¬P 530697167240 1283592260 :=
  win 4164 (j 13 z (j 3 z (j 7 z o))) (by decide +kernel)
private theorem v2483 : ¬P 528549683468 3363967106 :=
  win 4096 (j 13 z o) (by decide +kernel)
private theorem v2484 : ¬P 530697167116 1283592322 :=
  win 4096 (j 13 z o) (by decide +kernel)
private theorem v2485 : ¬P 455266533640 74356629636 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v2486 : ¬P 523986010376 7784636548 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v2487 : ¬P 455266533768 74356633668 :=
  win 4164 (j 3 z (j 7 z o)) (by decide +kernel)
private theorem v2488 : ¬P 523986010504 7784640580 :=
  win 4164 (j 3 z (j 7 z o)) (by decide +kernel)
private theorem v2489 : ¬P 455266533644 74356629634 :=
  win 8322 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v2490 : ¬P 523986010380 7784636546 :=
  win 8322 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v2491 : ¬P 455266533772 74356633666 :=
  win 4563402752 (j 33 z (j 37 z o)) (by decide +kernel)
private theorem v2492 : ¬P 523986010508 7784640578 :=
  win 2147483648 (j 36 z o) (by decide +kernel)
private theorem v2493 : ¬P 455534969096 74230800516 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v2494 : ¬P 455534969224 74230804548 :=
  win 4164 (j 3 z (j 7 z o)) (by decide +kernel)
private theorem v2495 : ¬P 455534969100 74230800514 :=
  win 8322 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v2496 : ¬P 455534969228 74230804546 :=
  win 8194 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v2497 : ¬P 528280977672 3623886980 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v2498 : ¬P 528280977800 3623891012 :=
  win 4164 (j 3 z (j 7 z o)) (by decide +kernel)
private theorem v2499 : ¬P 528280977676 3623886978 :=
  win 8322 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v2500 : ¬P 528280977804 3623891010 :=
  win 8194 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v2501 : ¬P 528549683596 3363967042 :=
  win 131072 (j 18 (j 27 (j 23 (j 1 (j 6 (j 12 (j 31 (j 30 z (r v2485)) (j 30 (r v2462) (r v2486))) z) (j 12 z (j 31 (j 30 z (r v2487)) (j 30 (r v2463) (r v2488))))) (j 6 (j 12 (j 31 (j 30 z (r v2489)) (j 30 (r v2464) (r v2490))) z) (j 12 z (j 31 (j 30 z (r v2491)) (j 30 (r v2465) (r v2492)))))) z) (j 31 (j 23 z (j 30 z (j 1 (j 6 (j 12 (r v2493) z) (j 12 z (r v2494))) (j 6 (j 12 (r v2495) z) (j 12 z (r v2496)))))) (j 1 (j 6 (j 12 (j 23 (j 30 (r v2470) (r v2497)) (j 30 (r v2218) (r v2219))) z) (j 12 z (j 23 (j 30 (r v2472) (r v2498)) (j 30 (r v2220) (r v2221))))) (j 6 (j 12 (j 23 (j 30 (r v2474) (r v2499)) (j 30 (r v2222) (r v2223))) z) (j 12 z (j 23 (j 30 (r v2476) (r v2500)) (j 30 (r v2224) (r v2225)))))))) o) (by decide +kernel)
private theorem v2502 : ¬P 526133494024 5704261764 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v2503 : ¬P 526133494152 5704265796 :=
  win 4164 (j 3 z (j 7 z o)) (by decide +kernel)
private theorem v2504 : ¬P 526133494028 5704261762 :=
  win 8322 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v2505 : ¬P 526133494156 5704265794 :=
  win 8194 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v2506 : ¬P 530428461320 1543512196 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v2507 : ¬P 530428461448 1543516228 :=
  win 4164 (j 3 z (j 7 z o)) (by decide +kernel)
private theorem v2508 : ¬P 530428461324 1543512194 :=
  win 8322 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v2509 : ¬P 530428461452 1543516226 :=
  win 8194 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v2510 : ¬P 530697167244 1283592258 :=
  win 131072 (j 18 (j 27 (j 23 (j 30 (j 26 (j 1 (j 6 (j 12 (r v2462) z) (j 12 z (r v2463))) (j 6 (j 12 (r v2464) z) (j 12 z (r v2465)))) z) (j 1 (j 6 (j 12 (j 26 (r v2486) (r v2502)) z) (j 12 z (j 26 (r v2488) (r v2503)))) (j 6 (j 12 (j 26 (r v2490) (r v2504)) z) (j 12 z (j 26 (r v2492) (r v2505)))))) z) (j 30 (j 26 (j 1 (j 6 (j 12 (j 23 (r v2470) (r v2218)) z) (j 12 z (j 23 (r v2472) (r v2220)))) (j 6 (j 12 (j 23 (r v2474) (r v2222)) z) (j 12 z (j 23 (r v2476) (r v2224))))) z) (j 1 (j 6 (j 12 (j 23 (j 26 (r v2497) (r v2506)) (j 26 (r v2219) (r v2230))) z) (j 12 z (j 23 (j 26 (r v2498) (r v2507)) (j 26 (r v2221) (r v2232))))) (j 6 (j 12 (j 23 (j 26 (r v2499) (r v2508)) (j 26 (r v2223) (r v2234))) z) (j 12 z (j 23 (j 26 (r v2500) (r v2509)) (j 26 (r v2225) (r v2236)))))))) o) (by decide +kernel)
private theorem v2511 : ¬P 530844098956 1143017538 :=
  win 2097152 (j 22 (j 16 (j 12 (j 6 (j 30 (j 26 (j 1 (r v2453) (r v2454)) z) (j 1 (j 26 (r v2455) (r v2456)) (j 26 (r v2457) (r v2458)))) z) (j 30 (j 26 (j 1 (j 6 (r v2459) (r v2460)) (j 6 (r v2461) (r v2478))) z) (j 1 (j 6 (j 26 (r v2479) (r v2480)) (j 26 (r v2481) (r v2482))) (j 6 (j 26 (r v2483) (r v2484)) (j 26 (r v2501) (r v2510)))))) z) o) (by decide +kernel)
private theorem v2512 : ¬P 531984818440 35786884 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v2513 : ¬P 531984949512 35721348 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v2514 : ¬P 531984818568 35786820 :=
  win 4164 (j 13 z (j 3 z (j 7 z o))) (by decide +kernel)
private theorem v2515 : ¬P 455274922240 74361086088 :=
  win 4294967296 (j 33 z (j 37 z o)) (by decide +kernel)
private theorem v2516 : ¬P 489634660608 41075089544 :=
  win 4294967296 (j 37 z (j 33 z o)) (by decide +kernel)
private theorem v2517 : ¬P 523994398976 7789093000 :=
  win 2147483648 (j 36 z o) (by decide +kernel)
private theorem v2518 : ¬P 455534969088 74230800520 :=
  win 4294967296 (j 33 z (j 37 z o)) (by decide +kernel)
private theorem v2519 : ¬P 455266533632 74356629640 :=
  win 4563402752 (j 33 z (j 37 z o)) (by decide +kernel)
private theorem v2520 : ¬P 455543357696 74226868360 :=
  win 4456448 (j 23 (j 32 z (j 36 z (j 3 z (j 7 z (j 13 z (j 30 z (j 27 (r v2519) z))))))) o) (by decide +kernel)
private theorem v2521 : ¬P 530839503104 1145315464 :=
  win 67108864 (j 27 (j 3 z (j 7 z (j 13 z (j 18 z (j 22 z (j 31 (j 30 z (r v2515)) (j 30 (r v2516) (r v2517)))))))) (j 31 (j 3 z (j 7 z (j 13 z (j 30 z (j 18 (j 22 (r v2518) z) (j 22 z (r v2520))))))) o)) (by decide +kernel)
private theorem v2522 : ¬P 283467841792 142002364552 :=
  win 4563402752 (j 33 z o) (by decide +kernel)
private theorem v2523 : ¬P 287762809088 139989098632 :=
  win 139720654848 (j 32 z (j 38 z o)) (by decide +kernel)
private theorem v2524 : ¬P 283736277248 141876535432 :=
  win 137581559808 (j 28 z (j 38 z o)) (by decide +kernel)
private theorem v2525 : ¬P 288031244544 139729051784 :=
  win 139729043456 (j 28 z (j 32 z (j 38 z o))) (by decide +kernel)
private theorem v2526 : ¬P 494189674752 36649836680 :=
  win 34359738368 (j 36 (j 3 z (j 7 z (j 13 z (j 27 (j 23 (j 31 (r v2522) z) z) (j 23 (j 31 z (r v2523)) (j 31 (r v2524) (r v2525))))))) o) (by decide +kernel)
private theorem v2527 : ¬P 420906795264 73282887816 :=
  win 73282879488 (j 33 z (j 37 z o)) (by decide +kernel)
private theorem v2528 : ¬P 489626272000 41070633096 :=
  win 4563402752 (j 37 z (j 33 z o)) (by decide +kernel)
private theorem v2529 : ¬P 494323892480 36586922120 :=
  win 71303168 (j 27 (j 3 z (j 7 z (j 13 z (j 23 (j 31 (j 35 (r v2527) z) (j 35 z (r v2528))) z)))) o) (by decide +kernel)
private theorem v2530 : ¬P 425201762560 71269621896 :=
  win 68987912192 (j 33 z (j 37 z o)) (by decide +kernel)
private theorem v2531 : ¬P 494198063360 36645904520 :=
  win 34364194816 (j 23 (j 3 z (j 7 z (j 13 z (j 27 (j 31 (j 36 (r v2522) (r v2527)) z) (j 31 z (j 36 (r v2523) (r v2530))))))) (j 36 (j 27 z (j 3 z (j 7 z (j 13 z (j 31 (r v2524) (r v2525)))))) o)) (by decide +kernel)
private theorem v2532 : ¬P 494332281088 36578795656 :=
  win 34431303680 (j 27 (j 3 z (j 7 z (j 13 z (j 23 (j 31 (j 36 (r v2522) (r v2527)) z) z)))) (j 23 (j 3 z (j 7 z (j 13 z (j 31 z (j 36 (r v2523) (r v2530)))))) (j 36 (j 3 z (j 7 z (j 13 z (j 31 (r v2524) (r v2525))))) o))) (by decide +kernel)
private theorem v2533 : ¬P 531913244928 105128072 :=
  win 33554432 (j 30 (j 3 z (j 7 z (j 13 z (j 22 (j 18 (j 26 (r v2526) z) z) (j 18 (j 26 z (r v2529)) (j 26 (r v2531) (r v2532))))))) o) (by decide +kernel)
private theorem v2534 : ¬P 206158430464 315680104584 :=
  win 36507222016 (j 36 z o) (by decide +kernel)
private theorem v2535 : ¬P 240518168832 282394108040 :=
  win 280246616064 (j 37 z (j 35 z o)) (by decide +kernel)
private theorem v2536 : ¬P 242665652480 280313733256 :=
  win 280313724928 (j 31 z (j 37 z (j 35 z o))) (by decide +kernel)
private theorem v2537 : ¬P 530428461312 1543512200 :=
  win 268435456 (j 33 (j 3 z (j 7 z (j 13 z (j 27 (j 30 (j 26 (r v2534) z) (j 26 (r v2535) (r v2536))) z)))) o) (by decide +kernel)
private theorem v2538 : ¬P 412316860672 81604386952 :=
  win 73014444032 (j 37 z o) (by decide +kernel)
private theorem v2539 : ¬P 481036337408 49392132232 :=
  win 45097156608 (j 38 z (j 36 z o)) (by decide +kernel)
private theorem v2540 : ¬P 416611827968 79591121032 :=
  win 10871635968 (j 32 z (j 38 z o)) (by decide +kernel)
private theorem v2541 : ¬P 530562679040 1413488776 :=
  win 1145044992 (j 31 (j 3 z (j 7 z (j 13 z (j 27 (j 35 (j 28 (r v2538) (r v2527)) z) z)))) (j 27 (j 3 z (j 7 z (j 13 z (j 35 z (j 28 (r v2539) (r v2528)))))) (j 35 (j 3 z (j 7 z (j 13 z (j 28 (r v2540) (r v2530))))) o))) (by decide +kernel)
private theorem v2542 : ¬P 446676599040 82678128776 :=
  win 4294967296 (j 37 z o) (by decide +kernel)
private theorem v2543 : ¬P 531502203136 503324808 :=
  win 67108864 (j 31 (j 3 z (j 7 z (j 13 z (j 27 (j 25 (j 28 (r v2542) (r v2519)) z) z)))) o) (by decide +kernel)
private theorem v2544 : ¬P 485331304704 45231382664 :=
  win 45231374336 (j 32 z (j 38 z (j 36 z o))) (by decide +kernel)
private theorem v2545 : ¬P 515396075776 16106135688 :=
  win 2147483648 (j 36 z o) (by decide +kernel)
private theorem v2546 : ¬P 519691043072 11945386120 :=
  win 10871635968 (j 36 z (j 32 z (j 38 z o))) (by decide +kernel)
private theorem v2547 : ¬P 531569312000 438313096 :=
  win 304087040 (j 33 (j 3 z (j 7 z (j 13 z (j 27 (j 30 (j 26 (r v2534) z) (j 26 (r v2535) (r v2536))) z)))) (j 30 (j 3 z (j 7 z (j 13 z (j 26 (j 27 (r v2539) (r v2544)) z)))) (j 26 (j 3 z (j 7 z (j 13 z (j 27 (r v2545) (r v2546))))) o))) (by decide +kernel)
private theorem v2548 : ¬P 517543559424 14025760904 :=
  win 5435817984 (j 37 z (j 31 z (j 35 z o))) (by decide +kernel)
private theorem v2549 : ¬P 531636420864 373301384 :=
  win 306184192 (j 33 (j 3 z (j 7 z (j 13 z (j 27 (j 30 (j 26 (r v2534) z) (j 26 (r v2535) (r v2536))) z)))) (j 30 (j 3 z (j 7 z (j 13 z (j 26 (j 27 (r v2539) (r v2544)) z)))) (j 27 (j 3 z (j 7 z (j 13 z (j 26 (r v2545) (r v2548))))) o))) (by decide +kernel)
private theorem v2550 : ¬P 531703529728 308289672 :=
  win 308281344 (j 33 (j 3 z (j 7 z (j 13 z (j 27 (j 30 (j 26 (r v2534) z) (j 26 (r v2535) (r v2536))) z)))) (j 30 (j 3 z (j 7 z (j 13 z (j 26 (j 27 (r v2539) (r v2544)) z)))) (j 27 (j 3 z (j 7 z (j 13 z (j 26 (r v2545) (r v2548))))) (j 26 (j 3 z (j 7 z (j 13 z (r v2546)))) o)))) (by decide +kernel)
private theorem v2551 : ¬P 531980353792 40116360 :=
  win 262144 (j 23 (j 3 z (j 7 z (j 13 z (j 25 (j 21 (j 22 (r v2537) (r v2541)) z) (j 22 (j 21 (r v2543) (r v2547)) (j 21 (r v2549) (r v2550))))))) o) (by decide +kernel)
private theorem v2552 : ¬P 531984949640 35721284 :=
  win 69700 (j 13 z (j 3 z (j 7 z (j 17 (j 25 (j 21 (r v2521) z) (j 21 (r v2533) (r v2551))) o)))) (by decide +kernel)
private theorem v2553 : ¬P 531984818444 35786882 :=
  win 130 (j 8 z (j 2 z o)) (by decide +kernel)
private theorem v2554 : ¬P 531984949516 35721346 :=
  win 130 (j 8 z (j 2 z o)) (by decide +kernel)
private theorem v2555 : ¬P 531837747464 178266244 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v2556 : ¬P 531971965192 48242820 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v2557 : ¬P 531837747592 178270276 :=
  win 4164 (j 3 z (j 7 z o)) (by decide +kernel)
private theorem v2558 : ¬P 531971965320 48246852 :=
  win 4164 (j 3 z (j 7 z o)) (by decide +kernel)
private theorem v2559 : ¬P 531837747468 178266242 :=
  win 8322 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v2560 : ¬P 531971965196 48242818 :=
  win 8322 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v2561 : ¬P 531837747596 178270274 :=
  win 8194 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v2562 : ¬P 531971965324 48246850 :=
  win 8194 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v2563 : ¬P 531770646792 243536004 :=
  win 266244 (j 3 z (j 13 z o)) (by decide +kernel)
private theorem v2564 : ¬P 531837755656 178524292 :=
  win 266244 (j 3 z (j 13 z o)) (by decide +kernel)
private theorem v2565 : ¬P 531770646920 243535940 :=
  win 266308 (j 3 z (j 7 z (j 13 z o))) (by decide +kernel)
private theorem v2566 : ¬P 531837755784 178524228 :=
  win 266308 (j 3 z (j 7 z (j 13 z o))) (by decide +kernel)
private theorem v2567 : ¬P 531770646796 243536002 :=
  win 130 (j 8 z (j 2 z o)) (by decide +kernel)
private theorem v2568 : ¬P 531837755660 178524290 :=
  win 130 (j 8 z (j 2 z o)) (by decide +kernel)
private theorem v2569 : ¬P 455266541832 74356887684 :=
  win 266244 (j 3 z (j 13 z o)) (by decide +kernel)
private theorem v2570 : ¬P 455534977288 74231058564 :=
  win 266244 (j 3 z (j 13 z o)) (by decide +kernel)
private theorem v2571 : ¬P 455266541960 74356887620 :=
  win 266308 (j 3 z (j 7 z (j 13 z o))) (by decide +kernel)
private theorem v2572 : ¬P 455534977416 74231058500 :=
  win 266308 (j 3 z (j 7 z (j 13 z o))) (by decide +kernel)
private theorem v2573 : ¬P 455266541836 74356887682 :=
  win 4563402752 (j 33 z (j 37 z o)) (by decide +kernel)
private theorem v2574 : ¬P 455534977292 74231058562 :=
  win 130 (j 8 z (j 2 z o)) (by decide +kernel)
private theorem v2575 : ¬P 455266541964 74356887618 :=
  win 4563402752 (j 33 z (j 37 z o)) (by decide +kernel)
private theorem v2576 : ¬P 455534977420 74231058498 :=
  win 4294967296 (j 33 z (j 37 z o)) (by decide +kernel)
private theorem v2577 : ¬P 531770646924 243535938 :=
  win 67108864 (j 31 (j 25 (j 12 (j 6 (j 18 (j 1 (j 23 (j 27 (r v2485) z) (j 27 z (r v2493))) (j 23 (j 27 (r v2489) z) (j 27 z (r v2495)))) z) z) (j 1 (j 6 (j 18 z (j 23 (j 27 (r v2569) z) (j 27 z (r v2570)))) (j 18 (j 23 (j 27 (r v2487) z) (j 27 z (r v2494))) (j 23 (j 27 (r v2571) z) (j 27 z (r v2572))))) (j 6 (j 18 z (j 23 (j 27 (r v2573) z) (j 27 z (r v2574)))) (j 18 (j 23 (j 27 (r v2491) z) (j 27 z (r v2496))) (j 23 (j 27 (r v2575) z) (j 27 z (r v2576))))))) z) o) (by decide +kernel)
private theorem v2578 : ¬P 377957122312 149250121860 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v2579 : ¬P 379030864136 148209934468 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v2580 : ¬P 377957122316 149250121858 :=
  win 8322 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v2581 : ¬P 379030864140 148209934466 :=
  win 8322 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v2582 : ¬P 377957130504 149250379908 :=
  win 266244 (j 3 z (j 13 z o)) (by decide +kernel)
private theorem v2583 : ¬P 379030872328 148210192516 :=
  win 266244 (j 3 z (j 13 z o)) (by decide +kernel)
private theorem v2584 : ¬P 377957122440 149250125892 :=
  win 4164 (j 3 z (j 7 z o)) (by decide +kernel)
private theorem v2585 : ¬P 379030864264 148209938500 :=
  win 4164 (j 3 z (j 7 z o)) (by decide +kernel)
private theorem v2586 : ¬P 377957130632 149250379844 :=
  win 266308 (j 3 z (j 7 z (j 13 z o))) (by decide +kernel)
private theorem v2587 : ¬P 379030872456 148210192452 :=
  win 266308 (j 3 z (j 7 z (j 13 z o))) (by decide +kernel)
private theorem v2588 : ¬P 377957130508 149250379906 :=
  win 1073741824 (j 35 z o) (by decide +kernel)
private theorem v2589 : ¬P 379030872332 148210192514 :=
  win 2181038080 (j 30 z (j 36 z o)) (by decide +kernel)
private theorem v2590 : ¬P 377957122444 149250125890 :=
  win 1073741824 (j 35 z o) (by decide +kernel)
private theorem v2591 : ¬P 379030864268 148209938498 :=
  win 2181038080 (j 30 z (j 36 z o)) (by decide +kernel)
private theorem v2592 : ¬P 377957130636 149250379842 :=
  win 1073741824 (j 35 z o) (by decide +kernel)
private theorem v2593 : ¬P 379030872460 148210192450 :=
  win 2181038080 (j 30 z (j 36 z o)) (by decide +kernel)
private theorem v2594 : ¬P 515396075784 16106135684 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v2595 : ¬P 516469817608 15065948292 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v2596 : ¬P 517543559432 14025760900 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v2597 : ¬P 518617301256 12985573508 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v2598 : ¬P 515396075788 16106135682 :=
  win 8322 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v2599 : ¬P 516469817612 15065948290 :=
  win 8322 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v2600 : ¬P 517543559436 14025760898 :=
  win 8322 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v2601 : ¬P 518617301260 12985573506 :=
  win 8322 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v2602 : ¬P 515396083976 16106393732 :=
  win 266244 (j 3 z (j 13 z o)) (by decide +kernel)
private theorem v2603 : ¬P 516469825800 15066206340 :=
  win 266244 (j 3 z (j 13 z o)) (by decide +kernel)
private theorem v2604 : ¬P 517543567624 14026018948 :=
  win 266244 (j 3 z (j 13 z o)) (by decide +kernel)
private theorem v2605 : ¬P 518617309448 12985831556 :=
  win 266244 (j 3 z (j 13 z o)) (by decide +kernel)
private theorem v2606 : ¬P 515396075912 16106139716 :=
  win 4164 (j 3 z (j 7 z o)) (by decide +kernel)
private theorem v2607 : ¬P 516469817736 15065952324 :=
  win 4164 (j 3 z (j 7 z o)) (by decide +kernel)
private theorem v2608 : ¬P 517543559560 14025764932 :=
  win 4164 (j 3 z (j 7 z o)) (by decide +kernel)
private theorem v2609 : ¬P 518617301384 12985577540 :=
  win 4164 (j 3 z (j 7 z o)) (by decide +kernel)
private theorem v2610 : ¬P 515396084104 16106393668 :=
  win 266308 (j 3 z (j 7 z (j 13 z o))) (by decide +kernel)
private theorem v2611 : ¬P 516469825928 15066206276 :=
  win 266308 (j 3 z (j 7 z (j 13 z o))) (by decide +kernel)
private theorem v2612 : ¬P 517543567752 14026018884 :=
  win 266308 (j 3 z (j 7 z (j 13 z o))) (by decide +kernel)
private theorem v2613 : ¬P 518617309576 12985831492 :=
  win 266308 (j 3 z (j 7 z (j 13 z o))) (by decide +kernel)
private theorem v2614 : ¬P 515396083980 16106393730 :=
  win 2147483648 (j 36 z o) (by decide +kernel)
private theorem v2615 : ¬P 516469825804 15066206338 :=
  win 4294967296 (j 37 z o) (by decide +kernel)
private theorem v2616 : ¬P 517543567628 14026018946 :=
  win 130 (j 8 z (j 2 z o)) (by decide +kernel)
private theorem v2617 : ¬P 518617309452 12985831554 :=
  win 130 (j 8 z (j 2 z o)) (by decide +kernel)
private theorem v2618 : ¬P 515396075916 16106139714 :=
  win 2147483648 (j 36 z o) (by decide +kernel)
private theorem v2619 : ¬P 516469817740 15065952322 :=
  win 4294967296 (j 37 z o) (by decide +kernel)
private theorem v2620 : ¬P 517543559564 14025764930 :=
  win 8194 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v2621 : ¬P 518617301388 12985577538 :=
  win 8194 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v2622 : ¬P 515396084108 16106393666 :=
  win 2147483648 (j 36 z o) (by decide +kernel)
private theorem v2623 : ¬P 516469825932 15066206274 :=
  win 4294967296 (j 37 z o) (by decide +kernel)
private theorem v2624 : ¬P 517543567756 14026018882 :=
  win 5435817984 (j 37 z (j 31 z (j 35 z o))) (by decide +kernel)
private theorem v2625 : ¬P 103079215368 140660187268 :=
  win 139586445440 (j 8 z (j 36 z o)) (by decide +kernel)
private theorem v2626 : ¬P 104152957192 139619999876 :=
  win 139619999872 (j 8 z (j 30 z (j 36 z o))) (by decide +kernel)
private theorem v2627 : ¬P 105226699016 142874779780 :=
  win 5435826304 (j 8 z (j 31 z (j 35 z o))) (by decide +kernel)
private theorem v2628 : ¬P 106300440840 141834592388 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v2629 : ¬P 103079215372 140660187266 :=
  win 139586445442 (j 2 z (j 8 z (j 36 z o))) (by decide +kernel)
private theorem v2630 : ¬P 104152957196 139619999874 :=
  win 139619999874 (j 2 z (j 8 z (j 30 z (j 36 z o)))) (by decide +kernel)
private theorem v2631 : ¬P 105226699020 142874779778 :=
  win 5435826306 (j 2 z (j 8 z (j 31 z (j 35 z o)))) (by decide +kernel)
private theorem v2632 : ¬P 106300440844 141834592386 :=
  win 8322 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v2633 : ¬P 103079223560 140660445316 :=
  win 139586703364 (j 3 z (j 13 z (j 36 z o))) (by decide +kernel)
private theorem v2634 : ¬P 104152965384 139620257924 :=
  win 139620257796 (j 3 z (j 13 z (j 30 z (j 36 z o)))) (by decide +kernel)
private theorem v2635 : ¬P 105226707208 142875037828 :=
  win 5436084228 (j 3 z (j 13 z (j 31 z (j 35 z o)))) (by decide +kernel)
private theorem v2636 : ¬P 106300449032 141834850436 :=
  win 266244 (j 3 z (j 13 z o)) (by decide +kernel)
private theorem v2637 : ¬P 103079215496 140660191300 :=
  win 139586441284 (j 3 z (j 7 z (j 36 z o))) (by decide +kernel)
private theorem v2638 : ¬P 104152957320 139620003908 :=
  win 139619995716 (j 3 z (j 7 z (j 30 z (j 36 z o)))) (by decide +kernel)
private theorem v2639 : ¬P 105226699144 142874783812 :=
  win 5435822148 (j 3 z (j 7 z (j 31 z (j 35 z o)))) (by decide +kernel)
private theorem v2640 : ¬P 106300440968 141834596420 :=
  win 4164 (j 3 z (j 7 z o)) (by decide +kernel)
private theorem v2641 : ¬P 103079223688 140660445252 :=
  win 139586703428 (j 3 z (j 7 z (j 13 z (j 36 z o)))) (by decide +kernel)
private theorem v2642 : ¬P 104152965512 139620257860 :=
  win 139620257860 (j 3 z (j 7 z (j 13 z (j 30 z (j 36 z o))))) (by decide +kernel)
private theorem v2643 : ¬P 105226707336 142875037764 :=
  win 5436084292 (j 3 z (j 7 z (j 13 z (j 31 z (j 35 z o))))) (by decide +kernel)
private theorem v2644 : ¬P 106300449160 141834850372 :=
  win 266308 (j 3 z (j 7 z (j 13 z o))) (by decide +kernel)
private theorem v2645 : ¬P 103079223564 140660445314 :=
  win 139586437120 (j 36 z o) (by decide +kernel)
private theorem v2646 : ¬P 104152965388 139620257922 :=
  win 139619991552 (j 30 z (j 36 z o)) (by decide +kernel)
private theorem v2647 : ¬P 105226707212 142875037826 :=
  win 5435817984 (j 31 z (j 35 z o)) (by decide +kernel)
private theorem v2648 : ¬P 106300449036 141834850434 :=
  win 137472507904 (j 30 z (j 36 z o)) (by decide +kernel)
private theorem v2649 : ¬P 103079215500 140660191298 :=
  win 139586437120 (j 36 z o) (by decide +kernel)
private theorem v2650 : ¬P 104152957324 139620003906 :=
  win 139619991552 (j 30 z (j 36 z o)) (by decide +kernel)
private theorem v2651 : ¬P 105226699148 142874783810 :=
  win 5435817984 (j 31 z (j 35 z o)) (by decide +kernel)
private theorem v2652 : ¬P 106300440972 141834596418 :=
  win 137472507904 (j 30 z (j 36 z o)) (by decide +kernel)
private theorem v2653 : ¬P 103079223692 140660445250 :=
  win 139586437120 (j 36 z o) (by decide +kernel)
private theorem v2654 : ¬P 104152965516 139620257858 :=
  win 139619991552 (j 30 z (j 36 z o)) (by decide +kernel)
private theorem v2655 : ¬P 105226707340 142875037762 :=
  win 5435817984 (j 31 z (j 35 z o)) (by decide +kernel)
private theorem v2656 : ¬P 106300449164 141834850370 :=
  win 137472507904 (j 30 z (j 36 z o)) (by decide +kernel)
private theorem v2657 : ¬P 518617309580 12985831490 :=
  win 8589934592 (j 38 (j 12 (j 6 (j 18 (j 1 (j 26 (j 32 (j 25 (r v2625) (r v2626)) z) (j 32 z (j 25 (r v2627) (r v2628)))) (j 26 (j 32 (j 25 (r v2629) (r v2630)) z) (j 32 z (j 25 (r v2631) (r v2632))))) z) z) (j 1 (j 6 (j 18 z (j 26 (j 32 (j 25 (r v2633) (r v2634)) z) (j 32 z (j 25 (r v2635) (r v2636))))) (j 18 (j 26 (j 32 (j 25 (r v2637) (r v2638)) z) (j 32 z (j 25 (r v2639) (r v2640)))) (j 26 (j 32 (j 25 (r v2641) (r v2642)) z) (j 32 z (j 25 (r v2643) (r v2644)))))) (j 6 (j 18 z (j 26 (j 32 (j 25 (r v2645) (r v2646)) z) (j 32 z (j 25 (r v2647) (r v2648))))) (j 18 (j 26 (j 32 (j 25 (r v2649) (r v2650)) z) (j 32 z (j 25 (r v2651) (r v2652)))) (j 26 (j 32 (j 25 (r v2653) (r v2654)) z) (j 32 z (j 25 (r v2655) (r v2656)))))))) o) (by decide +kernel)
private theorem v2658 : ¬P 525059752200 6744449156 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v2659 : ¬P 525059752204 6744449154 :=
  win 8322 (j 2 z (j 8 z o)) (by decide +kernel)
private theorem v2660 : ¬P 523986018568 7784894596 :=
  win 266244 (j 3 z (j 13 z o)) (by decide +kernel)
private theorem v2661 : ¬P 525059760392 6744707204 :=
  win 266244 (j 3 z (j 13 z o)) (by decide +kernel)
private theorem v2662 : ¬P 525059752328 6744453188 :=
  win 4164 (j 3 z (j 7 z o)) (by decide +kernel)
private theorem v2663 : ¬P 523986018696 7784894532 :=
  win 266308 (j 3 z (j 7 z (j 13 z o))) (by decide +kernel)
private theorem v2664 : ¬P 525059760520 6744707140 :=
  win 266308 (j 3 z (j 7 z (j 13 z o))) (by decide +kernel)
private theorem v2665 : ¬P 523986018572 7784894594 :=
  win 2147483648 (j 36 z o) (by decide +kernel)
private theorem v2666 : ¬P 525059760396 6744707202 :=
  win 2181038080 (j 36 z (j 30 z o)) (by decide +kernel)
private theorem v2667 : ¬P 525059752332 6744453186 :=
  win 2181038080 (j 36 z (j 30 z o)) (by decide +kernel)
private theorem v2668 : ¬P 523986018700 7784894530 :=
  win 2147483648 (j 36 z o) (by decide +kernel)
private theorem v2669 : ¬P 525059760524 6744707138 :=
  win 2181038080 (j 36 z (j 30 z o)) (by decide +kernel)
private theorem v2670 : ¬P 531837755788 178524226 :=
  win 144703488 (j 32 (j 28 (j 26 (j 12 (j 6 (j 18 (j 1 (j 25 (r v2578) (r v2579)) (j 25 (r v2580) (r v2581))) z) z) (j 1 (j 6 (j 18 z (j 25 (r v2582) (r v2583))) (j 18 (j 25 (r v2584) (r v2585)) (j 25 (r v2586) (r v2587)))) (j 6 (j 18 z (j 25 (r v2588) (r v2589))) (j 18 (j 25 (r v2590) (r v2591)) (j 25 (r v2592) (r v2593)))))) z) z) (j 28 (j 12 (j 6 (j 18 (j 1 (j 26 (j 25 (r v2594) (r v2595)) (j 25 (r v2596) (r v2597))) (j 26 (j 25 (r v2598) (r v2599)) (j 25 (r v2600) (r v2601)))) z) z) (j 1 (j 6 (j 18 z (j 26 (j 25 (r v2602) (r v2603)) (j 25 (r v2604) (r v2605)))) (j 18 (j 26 (j 25 (r v2606) (r v2607)) (j 25 (r v2608) (r v2609))) (j 26 (j 25 (r v2610) (r v2611)) (j 25 (r v2612) (r v2613))))) (j 6 (j 18 z (j 26 (j 25 (r v2614) (r v2615)) (j 25 (r v2616) (r v2617)))) (j 18 (j 26 (j 25 (r v2618) (r v2619)) (j 25 (r v2620) (r v2621))) (j 26 (j 25 (r v2622) (r v2623)) (j 25 (r v2624) (r v2657))))))) (j 26 (j 12 (j 6 (j 18 (j 1 (j 25 (r v2486) (r v2658)) (j 25 (r v2490) (r v2659))) z) z) (j 1 (j 6 (j 18 z (j 25 (r v2660) (r v2661))) (j 18 (j 25 (r v2488) (r v2662)) (j 25 (r v2663) (r v2664)))) (j 6 (j 18 z (j 25 (r v2665) (r v2666))) (j 18 (j 25 (r v2492) (r v2667)) (j 25 (r v2668) (r v2669)))))) o))) (by decide +kernel)
private theorem v2671 : ¬P 531984818572 35786818 :=
  win 131072 (j 18 (j 25 (j 21 (j 1 (j 6 (j 12 (j 22 (r v2230) (r v2231)) z) (j 12 z (j 22 (r v2232) (r v2233)))) (j 6 (j 12 (j 22 (r v2234) (r v2235)) z) (j 12 z (j 22 (r v2236) (r v2237))))) z) (j 1 (j 6 (j 12 (j 22 (j 21 (r v2243) (r v2555)) (j 21 (r v2244) (r v2556))) z) (j 12 z (j 22 (j 21 (r v2245) (r v2557)) (j 21 (r v2246) (r v2558))))) (j 6 (j 12 (j 22 (j 21 (r v2247) (r v2559)) (j 21 (r v2248) (r v2560))) z) (j 12 z (j 22 (j 21 (r v2249) (r v2561)) (j 21 (r v2250) (r v2562))))))) (j 22 (j 12 z (j 25 (j 21 (j 1 (j 6 (r v2397) (r v2399)) (j 6 (r v2401) (r v2451))) z) (j 1 (j 6 (j 21 (r v2563) (r v2564)) (j 21 (r v2565) (r v2566))) (j 6 (j 21 (r v2567) (r v2568)) (j 21 (r v2577) (r v2670)))))) o)) (by decide +kernel)
private theorem v2672 : P 531984949644 35721282 :=
  lose (j 12 (j 6 (j 16 (j 21 (j 1 (j 25 (r v2192) (r v2193)) (j 25 (r v2194) (r v2195))) (j 25 (j 1 (r v2196) (r v2197)) (j 1 (r v2198) (r v2199)))) z) z) (j 21 (j 1 (j 6 (j 16 (j 25 (r v2200) (r v2201)) (j 25 (r v2202) (r v2203))) (j 16 (j 25 (r v2204) (r v2205)) (j 25 (r v2208) (r v2213)))) (j 6 (j 16 (j 25 (r v2214) (r v2215)) (j 25 (r v2216) (r v2217))) (j 16 (j 25 (r v2238) (r v2251)) (j 25 (r v2316) (r v2333))))) (j 25 (j 1 (j 6 (j 16 (r v2334) (r v2335)) (j 16 (r v2336) (r v2357))) (j 6 (j 16 (r v2358) (r v2359)) (j 16 (r v2452) (r v2511)))) (j 1 (j 6 (j 16 (r v2512) (r v2513)) (j 16 (r v2514) (r v2552))) (j 6 (j 16 (r v2553) (r v2554)) (j 16 (r v2671) o)))))) (by decide +kernel)
private theorem v2673 : ¬P 494198325504 36645773448 :=
  win 4194304 (j 23 z o) (by decide +kernel)
private theorem v2674 : ¬P 528558063872 3359776904 :=
  win 4194304 (j 23 z o) (by decide +kernel)
private theorem v2675 : ¬P 283476230400 142006821000 :=
  win 137438953472 (j 38 z o) (by decide +kernel)
private theorem v2676 : ¬P 283476492544 142006689928 :=
  win 4567597056 (j 23 z (j 33 z o)) (by decide +kernel)
private theorem v2677 : ¬P 283744665856 141872603272 :=
  win 4299423744 (j 33 z (j 23 z o)) (by decide +kernel)
private theorem v2678 : ¬P 288039633152 139725119624 :=
  win 139720654848 (j 28 z (j 32 z (j 38 z o))) (by decide +kernel)
private theorem v2679 : ¬P 283744928000 141872472200 :=
  win 4294967296 (j 33 z o) (by decide +kernel)
private theorem v2680 : ¬P 288039895296 139724988552 :=
  win 4194304 (j 23 z o) (by decide +kernel)
private theorem v2681 : ¬P 283749122304 141870375048 :=
  win 4294967296 (j 33 z o) (by decide +kernel)
private theorem v2682 : ¬P 288044089600 139722891400 :=
  win 139722883072 (j 28 z (j 18 z (j 22 z (j 32 z (j 38 z o))))) (by decide +kernel)
private theorem v2683 : ¬P 494202519808 36643676296 :=
  win 34359738368 (j 36 (j 13 z (j 3 z (j 7 z (j 27 (j 21 (j 31 (j 17 (r v2675) (r v2676)) z) z) (j 17 (j 21 (j 31 (r v2677) (r v2678)) z) (j 21 (j 31 (r v2679) (r v2680)) (j 31 (r v2681) (r v2682)))))))) o) (by decide +kernel)
private theorem v2684 : ¬P 528549413120 3363840136 :=
  win 1082130432 (j 28 (j 3 z (j 7 z (j 13 z (j 31 (j 27 (j 35 (r v2538) z) z) (j 27 (j 35 z (r v2539)) (j 35 (r v2540) (r v2544))))))) (j 35 (j 3 z (j 7 z (j 13 z (j 27 (j 31 (r v2527) z) (j 31 z (r v2530)))))) o)) (by decide +kernel)
private theorem v2685 : ¬P 528562258176 3357679752 :=
  win 2228224 (j 18 (j 27 z (j 3 z (j 7 z (j 13 z (j 22 (j 31 (j 30 z (r v2518)) (j 30 (r v2526) (r v2684))) z))))) (j 22 z o)) (by decide +kernel)
private theorem v2686 : ¬P 494198325512 36645773444 :=
  win 4194304 (j 23 z o) (by decide +kernel)
private theorem v2687 : ¬P 528558063880 3359776900 :=
  win 4194304 (j 23 z o) (by decide +kernel)
private theorem v2688 : ¬P 494202519816 36643676292 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v2689 : ¬P 528562258184 3357679748 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v2690 : ¬P 494198333696 36645769352 :=
  win 131208 (j 18 z (j 8 z o)) (by decide +kernel)
private theorem v2691 : ¬P 528558072064 3359772808 :=
  win 131208 (j 18 z (j 8 z o)) (by decide +kernel)
private theorem v2692 : ¬P 494202528000 36643672200 :=
  win 4096 (j 13 z o) (by decide +kernel)
private theorem v2693 : ¬P 528562266368 3357675656 :=
  win 4096 (j 13 z o) (by decide +kernel)
private theorem v2694 : ¬P 494198464768 36645703816 :=
  win 4263936 (j 13 z (j 23 z (j 17 z o))) (by decide +kernel)
private theorem v2695 : ¬P 528558203136 3359707272 :=
  win 4263936 (j 13 z (j 23 z (j 17 z o))) (by decide +kernel)
private theorem v2696 : ¬P 420915183872 73287344264 :=
  win 73014444032 (j 33 z (j 37 z o)) (by decide +kernel)
private theorem v2697 : ¬P 421183619328 73153126536 :=
  win 4456448 (j 23 (j 32 z (j 3 z (j 7 z (j 13 z (j 27 (j 36 (r v2522) (r v2527)) z))))) o) (by decide +kernel)
private theorem v2698 : ¬P 425478586624 71005642888 :=
  win 4456448 (j 23 (j 3 z (j 7 z (j 13 z (j 27 (j 31 (j 36 (r v2522) (r v2527)) z) (j 31 z (j 36 (r v2523) (r v2530))))))) o) (by decide +kernel)
private theorem v2699 : ¬P 494202659072 36643606664 :=
  win 69632 (j 13 z (j 17 (j 3 z (j 7 z (j 21 (j 27 (j 31 (j 35 (r v2696) z) (j 35 z (r v2516))) (j 31 (j 35 (r v2697) z) (j 35 (r v2698) (r v2531)))) z))) o)) (by decide +kernel)
private theorem v2700 : ¬P 528562397440 3357610120 :=
  win 136 (j 8 (j 27 (j 21 (j 12 (j 16 (j 31 (j 30 z (r v1818)) (j 30 (r v1819) (r v1820))) z) (j 16 z (j 31 (j 30 z (r v1821)) (j 30 (r v1822) (r v1823))))) z) (j 31 (j 30 z (j 12 (j 16 (j 21 (r v1824) (r v1825)) z) (j 16 z (j 21 (r v1826) (r v1827))))) (j 12 (j 16 (j 21 (j 30 (r v1834) (r v1835)) (j 30 (r v1846) (r v1856))) z) (j 16 z (j 21 (j 30 (r v1857) (r v1858)) (j 30 (r v1859) (r v1860))))))) o) (by decide +kernel)
private theorem v2701 : ¬P 494198333704 36645769348 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v2702 : ¬P 528558072072 3359772804 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v2703 : ¬P 494202528008 36643672196 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v2704 : ¬P 528562266376 3357675652 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v2705 : ¬P 494198464776 36645703812 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v2706 : ¬P 528558203144 3359707268 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v2707 : ¬P 494202659080 36643606660 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v2708 : ¬P 528562397448 3357610116 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v2709 : ¬P 494198333832 36645769284 :=
  win 4164 (j 13 z (j 3 z (j 7 z o))) (by decide +kernel)
private theorem v2710 : ¬P 528558072200 3359772740 :=
  win 4164 (j 13 z (j 3 z (j 7 z o))) (by decide +kernel)
private theorem v2711 : ¬P 494202528136 36643672132 :=
  win 4164 (j 13 z (j 3 z (j 7 z o))) (by decide +kernel)
private theorem v2712 : ¬P 528562266504 3357675588 :=
  win 4164 (j 13 z (j 3 z (j 7 z o))) (by decide +kernel)
private theorem v2713 : ¬P 494198464904 36645703748 :=
  win 4264004 (j 13 z (j 23 z (j 3 z (j 7 z (j 17 z o))))) (by decide +kernel)
private theorem v2714 : ¬P 528558203272 3359707204 :=
  win 4264004 (j 13 z (j 23 z (j 3 z (j 7 z (j 17 z o))))) (by decide +kernel)
private theorem v2715 : ¬P 494202659208 36643606596 :=
  win 69700 (j 13 z (j 3 z (j 7 z (j 17 (j 21 (j 27 (j 31 (j 35 (r v2696) z) (j 35 z (r v2516))) (j 31 (j 35 (r v2697) z) (j 35 (r v2698) (r v2531)))) z) o)))) (by decide +kernel)
private theorem v2716 : P 528562397576 3357610052 :=
  lose (j 12 (j 6 (j 16 (j 27 (j 21 (j 2 (j 31 (j 30 z (r v2337)) (j 30 (r v2338) (r v2339))) (j 31 (j 30 z (r v2255)) (j 30 (r v2256) (r v2257)))) z) (j 31 (j 30 z (j 2 (j 21 (r v2346) (r v2347)) (j 21 (r v2301) (r v2348)))) (j 2 (j 21 (j 30 (r v2673) (r v2674)) (j 30 (r v2683) (r v2685))) (j 21 (j 30 (r v2686) (r v2687)) (j 30 (r v2688) (r v2689)))))) z) z) (j 27 (j 21 (j 2 (j 6 (j 16 (j 31 (j 30 z (r v2340)) (j 30 (r v2341) (r v2342))) (j 31 (j 30 z (r v2343)) (j 30 (r v2344) (r v2345)))) z) (j 6 (j 16 (j 31 (j 30 z (r v2276)) (j 30 (r v2277) (r v2278))) (j 31 (j 30 z (r v2279)) (j 30 (r v2280) (r v2281)))) (j 16 (j 31 (j 30 z (r v2282)) (j 30 (r v2283) (r v2284))) (j 31 (j 30 z (r v2285)) (j 30 (r v2286) (r v2287)))))) z) (j 2 (j 6 (j 31 (j 30 z (j 16 (j 21 (r v2349) (r v2350)) (j 21 (r v2351) (r v2352)))) (j 16 (j 21 (j 30 (r v2690) (r v2691)) (j 30 (r v2692) (r v2693))) (j 21 (j 30 (r v2694) (r v2695)) (j 30 (r v2699) (r v2700))))) z) (j 31 (j 30 z (j 6 (j 16 (j 21 (r v2308) (r v2353)) (j 21 (r v2309) (r v2354))) (j 16 (j 21 (r v2310) (r v2355)) (j 21 (r v2311) (r v2356))))) (j 6 (j 16 (j 21 (j 30 (r v2701) (r v2702)) (j 30 (r v2703) (r v2704))) (j 21 (j 30 (r v2705) (r v2706)) (j 30 (r v2707) (r v2708)))) (j 16 (j 21 (j 30 (r v2709) (r v2710)) (j 30 (r v2711) (r v2712))) (j 21 (j 30 (r v2713) (r v2714)) (j 30 (r v2715) o)))))))) (by decide +kernel)
private theorem v2717 : ¬P 543579919614216 1172668817536 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v2718 : ¬P 544679431241992 107516928128 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v2719 : ¬P 543584214581512 1170521333888 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v2720 : ¬P 544752445686024 36649967744 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v2721 : ¬P 543579928002824 1172664623232 :=
  win 134357120 (j 28 z (j 8 z (j 18 z o))) (by decide +kernel)
private theorem v2722 : ¬P 544679439630600 107512733824 :=
  win 134357120 (j 28 z (j 8 z (j 18 z o))) (by decide +kernel)
private theorem v2723 : ¬P 543580062220552 1172597514368 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v2724 : ¬P 544679573848328 107445624960 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v2725 : ¬P 543584222970120 1170517139584 :=
  win 4194304 (j 23 z o) (by decide +kernel)
private theorem v2726 : ¬P 543584357187848 1170450030720 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v2727 : ¬P 544752454074632 36645773440 :=
  win 4194304 (j 23 z o) (by decide +kernel)
private theorem v2728 : ¬P 544752588292360 36578664576 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v2729 : ¬P 543579919622408 1172668813440 :=
  win 4096 (j 13 z o) (by decide +kernel)
private theorem v2730 : ¬P 544679431250184 107516924032 :=
  win 4096 (j 13 z o) (by decide +kernel)
private theorem v2731 : ¬P 506050495119624 37529566847104 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v2732 : ¬P 506050495119752 37529566851136 :=
  win 8192 (j 8 z o) (by decide +kernel)
private theorem v2733 : ¬P 541234867208456 3444706386048 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v2734 : ¬P 543433890464008 1314402607232 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v2735 : ¬P 541234867208584 3444706390080 :=
  win 8192 (j 8 z o) (by decide +kernel)
private theorem v2736 : ¬P 543433890464136 1314402611264 :=
  win 8192 (j 8 z o) (by decide +kernel)
private theorem v2737 : ¬P 506058816618760 37525397708928 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v2738 : ¬P 541243188707592 3440537247872 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v2739 : ¬P 506059085054216 37525271879808 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v2740 : ¬P 541243457143048 3440411418752 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v2741 : ¬P 506058816618888 37525397712960 :=
  win 8192 (j 8 z o) (by decide +kernel)
private theorem v2742 : ¬P 541243188707720 3440537251904 :=
  win 8192 (j 8 z o) (by decide +kernel)
private theorem v2743 : ¬P 506059085054344 37525271883840 :=
  win 4294967296 (j 33 z o) (by decide +kernel)
private theorem v2744 : ¬P 541243457143176 3440411422784 :=
  win 4294967296 (j 33 z o) (by decide +kernel)
private theorem v2745 : ¬P 506196255572232 37456678232192 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v2746 : ¬P 506196524007688 37456552403072 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v2747 : ¬P 506196255572360 37456678236224 :=
  win 8192 (j 8 z o) (by decide +kernel)
private theorem v2748 : ¬P 506196524007816 37456552407104 :=
  win 8192 (j 8 z o) (by decide +kernel)
private theorem v2749 : ¬P 543579650916616 1172794515584 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v2750 : ¬P 543579919352072 1172668686464 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v2751 : ¬P 543579650916744 1172794519616 :=
  win 8192 (j 8 z o) (by decide +kernel)
private theorem v2752 : ¬P 543579919352200 1172668690496 :=
  win 8192 (j 8 z o) (by decide +kernel)
private theorem v2753 : ¬P 543579919622536 1172668813376 :=
  win 131072 (j 18 (j 32 (j 23 z (j 27 z (j 40 (j 36 (j 6 (j 12 (r v2731) z) (j 12 z (r v2732))) z) (j 6 (j 12 (j 36 (r v2733) (r v2734)) z) (j 12 z (j 36 (r v2735) (r v2736))))))) (j 36 (j 6 (j 12 (j 23 (j 27 (j 40 (r v2737) (r v2738)) z) (j 27 z (j 40 (r v2739) (r v2740)))) z) (j 12 z (j 23 (j 27 (j 40 (r v2741) (r v2742)) z) (j 27 z (j 40 (r v2743) (r v2744)))))) (j 40 (j 6 (j 12 (j 23 (j 27 (r v2745) z) (j 27 z (r v2746))) z) (j 12 z (j 23 (j 27 (r v2747) z) (j 27 z (r v2748))))) (j 6 (j 12 (j 23 (j 27 (r v2749) z) (j 27 z (r v2750))) z) (j 12 z (j 23 (j 27 (r v2751) z) (j 27 z (r v2752)))))))) o) (by decide +kernel)
private theorem v2754 : ¬P 542334378836232 2379554496640 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v2755 : ¬P 544533402091784 249250717824 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v2756 : ¬P 542334378836360 2379554500672 :=
  win 8192 (j 8 z o) (by decide +kernel)
private theorem v2757 : ¬P 544533402091912 249250721856 :=
  win 8192 (j 8 z o) (by decide +kernel)
private theorem v2758 : ¬P 542342700335368 2375385358464 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v2759 : ¬P 542342968770824 2375259529344 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v2760 : ¬P 542342700335496 2375385362496 :=
  win 8192 (j 8 z o) (by decide +kernel)
private theorem v2761 : ¬P 542342968770952 2375259533376 :=
  win 4294967296 (j 33 z o) (by decide +kernel)
private theorem v2762 : ¬P 544679162544392 107642626176 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v2763 : ¬P 544679430979848 107516797056 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v2764 : ¬P 544679162544520 107642630208 :=
  win 8192 (j 8 z o) (by decide +kernel)
private theorem v2765 : ¬P 544679430979976 107516801088 :=
  win 8192 (j 8 z o) (by decide +kernel)
private theorem v2766 : ¬P 544679431250312 107516923968 :=
  win 131072 (j 18 (j 32 (j 23 z (j 27 z (j 6 (j 12 (j 36 (j 35 (r v2733) (r v2754)) (j 35 (r v2734) (r v2755))) z) (j 12 z (j 36 (j 35 (r v2735) (r v2756)) (j 35 (r v2736) (r v2757))))))) (j 36 (j 6 (j 12 (j 23 (j 27 (j 35 (r v2738) (r v2758)) z) (j 27 z (j 35 (r v2740) (r v2759)))) z) (j 12 z (j 23 (j 27 (j 35 (r v2742) (r v2760)) z) (j 27 z (j 35 (r v2744) (r v2761)))))) (j 6 (j 12 (j 23 (j 27 (j 35 (r v2749) (r v2762)) z) (j 27 z (j 35 (r v2750) (r v2763)))) z) (j 12 z (j 23 (j 27 (j 35 (r v2751) (r v2764)) z) (j 27 z (j 35 (r v2752) (r v2765)))))))) o) (by decide +kernel)
private theorem v2767 : ¬P 543584214589704 1170521329792 :=
  win 4096 (j 13 z o) (by decide +kernel)
private theorem v2768 : ¬P 506063111586056 37523384443008 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v2769 : ¬P 541247483674888 3438523981952 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v2770 : ¬P 506063380021512 37523124396160 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v2771 : ¬P 541247752110344 3438263935104 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v2772 : ¬P 506063111586184 37523384447040 :=
  win 268435456 (j 33 z o) (by decide +kernel)
private theorem v2773 : ¬P 541247483675016 3438523985984 :=
  win 268435456 (j 33 z o) (by decide +kernel)
private theorem v2774 : ¬P 506063380021640 37523124400192 :=
  win 8192 (j 8 z o) (by decide +kernel)
private theorem v2775 : ¬P 541247752110472 3438263939136 :=
  win 8192 (j 8 z o) (by decide +kernel)
private theorem v2776 : ¬P 506200550539528 37454664966272 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v2777 : ¬P 506200818974984 37454404919424 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v2778 : ¬P 506200550539656 37454664970304 :=
  win 8192 (j 8 z o) (by decide +kernel)
private theorem v2779 : ¬P 506200818975112 37454404923456 :=
  win 8192 (j 8 z o) (by decide +kernel)
private theorem v2780 : ¬P 543583945883912 1170781249664 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v2781 : ¬P 543584214319368 1170521202816 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v2782 : ¬P 543583945884040 1170781253696 :=
  win 8192 (j 8 z o) (by decide +kernel)
private theorem v2783 : ¬P 543584214319496 1170521206848 :=
  win 8192 (j 8 z o) (by decide +kernel)
private theorem v2784 : ¬P 543584214589832 1170521329728 :=
  win 131072 (j 18 (j 27 (j 23 (j 31 (j 36 (j 6 (j 12 (j 40 (r v2737) (r v2738)) z) (j 12 z (j 40 (r v2741) (r v2742)))) (j 40 (j 6 (j 12 (r v2745) z) (j 12 z (r v2747))) (j 6 (j 12 (r v2749) z) (j 12 z (r v2751))))) z) z) (j 36 (j 6 (j 12 (j 23 (j 31 z (j 40 (r v2768) (r v2769))) (j 31 (j 40 (r v2739) (r v2740)) (j 40 (r v2770) (r v2771)))) z) (j 12 z (j 23 (j 31 z (j 40 (r v2772) (r v2773))) (j 31 (j 40 (r v2743) (r v2744)) (j 40 (r v2774) (r v2775)))))) (j 40 (j 6 (j 12 (j 23 (j 31 z (r v2776)) (j 31 (r v2746) (r v2777))) z) (j 12 z (j 23 (j 31 z (r v2778)) (j 31 (r v2748) (r v2779))))) (j 6 (j 12 (j 23 (j 31 z (r v2780)) (j 31 (r v2750) (r v2781))) z) (j 12 z (j 23 (j 31 z (r v2782)) (j 31 (r v2752) (r v2783)))))))) o) (by decide +kernel)
private theorem v2785 : ¬P 544752445694216 36649963648 :=
  win 4096 (j 13 z o) (by decide +kernel)
private theorem v2786 : ¬P 544747882021128 41070633088 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v2787 : ¬P 544747882021256 41070637120 :=
  win 8192 (j 8 z o) (by decide +kernel)
private theorem v2788 : ¬P 544752176988424 36909883520 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v2789 : ¬P 544752445423880 36649836672 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v2790 : ¬P 544752176988552 36909887552 :=
  win 8192 (j 8 z o) (by decide +kernel)
private theorem v2791 : ¬P 544752445424008 36649840704 :=
  win 8192 (j 8 z o) (by decide +kernel)
private theorem v2792 : ¬P 544752445694344 36649963584 :=
  win 131072 (j 18 (j 27 (j 23 (j 35 (j 31 (j 6 (j 12 (r v2749) z) (j 12 z (r v2751))) z) (j 6 (j 12 (j 31 (r v2762) (r v2786)) z) (j 12 z (j 31 (r v2764) (r v2787))))) z) (j 31 (j 23 z (j 6 (j 12 (j 35 (r v2750) (r v2763)) z) (j 12 z (j 35 (r v2752) (r v2765))))) (j 35 (j 6 (j 12 (j 23 (r v2780) (r v2781)) z) (j 12 z (j 23 (r v2782) (r v2783)))) (j 6 (j 12 (j 23 (r v2788) (r v2789)) z) (j 12 z (j 23 (r v2790) (r v2791))))))) o) (by decide +kernel)
private theorem v2793 : ¬P 543579928011016 1172664619136 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v2794 : ¬P 544679439638792 107512729728 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v2795 : ¬P 543580062228744 1172597510272 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v2796 : ¬P 544679573856520 107445620864 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v2797 : ¬P 543579928142088 1172664553600 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v2798 : ¬P 544679439769864 107512664192 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v2799 : ¬P 543580062359816 1172597444736 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v2800 : ¬P 544679573987592 107445555328 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v2801 : ¬P 543579928011144 1172664619072 :=
  win 134348800 (j 18 z (j 28 z o)) (by decide +kernel)
private theorem v2802 : ¬P 544679439638920 107512729664 :=
  win 134348800 (j 18 z (j 28 z o)) (by decide +kernel)
private theorem v2803 : ¬P 506059219271944 37525208965248 :=
  win 4366278784 (j 33 z (j 8 z (j 27 z o))) (by decide +kernel)
private theorem v2804 : ¬P 541243591360776 3440348504192 :=
  win 4366278784 (j 33 z (j 8 z (j 27 z o))) (by decide +kernel)
private theorem v2805 : ¬P 506059219272072 37525208969280 :=
  win 4366270464 (j 33 z (j 27 z o)) (by decide +kernel)
private theorem v2806 : ¬P 541243591360904 3440348508224 :=
  win 4366270464 (j 33 z (j 27 z o)) (by decide +kernel)
private theorem v2807 : ¬P 506196658225416 37456489488512 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v2808 : ¬P 506196658225544 37456489492544 :=
  win 8388608 (j 28 z o) (by decide +kernel)
private theorem v2809 : ¬P 543580053569800 1172605771904 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v2810 : ¬P 543580053569928 1172605775936 :=
  win 8388608 (j 28 z o) (by decide +kernel)
private theorem v2811 : ¬P 543580062228872 1172597510208 :=
  win 131072 (j 18 (j 32 (j 22 (j 26 (j 40 (j 36 (j 6 (j 12 (r v2731) z) (j 12 z (r v2732))) z) (j 6 (j 12 (j 36 (r v2733) (r v2734)) z) (j 12 z (j 36 (r v2735) (r v2736))))) z) z) (j 36 (j 6 (j 12 (j 22 (j 26 (j 40 (r v2739) (r v2740)) z) (j 26 z (j 40 (r v2803) (r v2804)))) z) (j 12 z (j 22 (j 26 (j 40 (r v2743) (r v2744)) z) (j 26 z (j 40 (r v2805) (r v2806)))))) (j 40 (j 6 (j 12 (j 22 (j 26 (r v2746) z) (j 26 z (r v2807))) z) (j 12 z (j 22 (j 26 (r v2748) z) (j 26 z (r v2808))))) (j 6 (j 12 (j 22 (j 26 (r v2750) z) (j 26 z (r v2809))) z) (j 12 z (j 22 (j 26 (r v2752) z) (j 26 z (r v2810)))))))) o) (by decide +kernel)
private theorem v2812 : ¬P 542343102988552 2375196614784 :=
  win 4366278784 (j 33 z (j 8 z (j 27 z o))) (by decide +kernel)
private theorem v2813 : ¬P 542343102988680 2375196618816 :=
  win 4366270464 (j 33 z (j 27 z o)) (by decide +kernel)
private theorem v2814 : ¬P 544679565197576 107453882496 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v2815 : ¬P 544679565197704 107453886528 :=
  win 8388608 (j 28 z o) (by decide +kernel)
private theorem v2816 : ¬P 544679573856648 107445620800 :=
  win 131072 (j 18 (j 32 (j 22 (j 26 (j 6 (j 12 (j 36 (j 35 (r v2733) (r v2754)) (j 35 (r v2734) (r v2755))) z) (j 12 z (j 36 (j 35 (r v2735) (r v2756)) (j 35 (r v2736) (r v2757))))) z) z) (j 36 (j 6 (j 12 (j 22 (j 26 (j 35 (r v2740) (r v2759)) z) (j 26 z (j 35 (r v2804) (r v2812)))) z) (j 12 z (j 22 (j 26 (j 35 (r v2744) (r v2761)) z) (j 26 z (j 35 (r v2806) (r v2813)))))) (j 6 (j 12 (j 22 (j 26 (j 35 (r v2750) (r v2763)) z) (j 26 z (j 35 (r v2809) (r v2814)))) z) (j 12 z (j 22 (j 26 (j 35 (r v2752) (r v2765)) z) (j 26 z (j 35 (r v2810) (r v2815)))))))) o) (by decide +kernel)
private theorem v2817 : ¬P 506050226946312 37529432760448 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v2818 : ¬P 541234599035144 3444572299392 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v2819 : ¬P 506187665899784 37465008251008 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v2820 : ¬P 543433622290696 1314268520576 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v2821 : ¬P 543571061244168 1181124534400 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v2822 : ¬P 506050226954504 37529432756352 :=
  win 8519808 (j 8 z (j 18 z o)) (by decide +kernel)
private theorem v2823 : ¬P 541234599043336 3444572295296 :=
  win 8519808 (j 8 z (j 18 z o)) (by decide +kernel)
private theorem v2824 : ¬P 506050227085576 37529436885120 :=
  win 4263936 (j 13 z (j 17 z o)) (by decide +kernel)
private theorem v2825 : ¬P 541234599174408 3444576424064 :=
  win 4263936 (j 13 z (j 17 z o)) (by decide +kernel)
private theorem v2826 : ¬P 431008558088456 75041668604032 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v2827 : ¬P 501377302266120 42056319770752 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v2828 : ¬P 431008558088584 75041668608064 :=
  win 75041668595712 (j 43 z (j 47 z o)) (by decide +kernel)
private theorem v2829 : ¬P 501377302266248 42056319774784 :=
  win 8192 (j 8 z o) (by decide +kernel)
private theorem v2830 : ¬P 431283435995400 74912819585152 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v2831 : ¬P 431283435995528 74912819589184 :=
  win 8192 (j 8 z o) (by decide +kernel)
private theorem v2832 : ¬P 435406604599560 72980084301952 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v2833 : ¬P 505775348777224 37795712213120 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v2834 : ¬P 435681482506504 72713796329600 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v2835 : ¬P 506050226684168 37529424240768 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v2836 : ¬P 435406604599688 72980084305984 :=
  win 8192 (j 8 z o) (by decide +kernel)
private theorem v2837 : ¬P 505775348777352 37795712217152 :=
  win 8192 (j 8 z o) (by decide +kernel)
private theorem v2838 : ¬P 435681482506632 72713796333632 :=
  win 8192 (j 8 z o) (by decide +kernel)
private theorem v2839 : ¬P 506050226684296 37529424244800 :=
  win 8192 (j 8 z o) (by decide +kernel)
private theorem v2840 : ¬P 506050226954632 37529432756288 :=
  win 8519680 (j 18 (j 37 (j 33 (j 6 (j 12 (j 41 (j 45 (r v2826) z) (j 45 z (r v2827))) z) (j 12 z (j 41 (j 45 (r v2828) z) (j 45 z (r v2829))))) z) (j 41 (j 33 z (j 45 (j 6 (j 12 (r v2830) z) (j 12 z (r v2831))) z)) (j 6 (j 12 (j 33 (j 45 (r v2832) (r v2833)) (j 45 (r v2834) (r v2835))) z) (j 12 z (j 33 (j 45 (r v2836) (r v2837)) (j 45 (r v2838) (r v2839))))))) o) (by decide +kernel)
private theorem v2841 : ¬P 466192930177288 76141180231808 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v2842 : ¬P 536561674354952 7971459309696 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v2843 : ¬P 466192930177416 76141180235840 :=
  win 8192 (j 8 z o) (by decide +kernel)
private theorem v2844 : ¬P 536561674355080 7971459313728 :=
  win 2199023255552 (j 46 z o) (by decide +kernel)
private theorem v2845 : ¬P 466467808084232 76012331212928 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v2846 : ¬P 466467808084360 76012331216960 :=
  win 8192 (j 8 z o) (by decide +kernel)
private theorem v2847 : ¬P 540959720866056 3710851752064 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v2848 : ¬P 541234598773000 3444563779712 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v2849 : ¬P 540959720866184 3710851756096 :=
  win 8192 (j 8 z o) (by decide +kernel)
private theorem v2850 : ¬P 541234598773128 3444563783744 :=
  win 8192 (j 8 z o) (by decide +kernel)
private theorem v2851 : ¬P 541234599043464 3444572295232 :=
  win 8519680 (j 18 (j 37 (j 33 (j 6 (j 12 (j 41 (j 40 z (r v2841)) (j 40 (r v2827) (r v2842))) z) (j 12 z (j 41 (j 40 z (r v2843)) (j 40 (r v2829) (r v2844))))) z) (j 41 (j 33 z (j 40 z (j 6 (j 12 (r v2845) z) (j 12 z (r v2846))))) (j 6 (j 12 (j 33 (j 40 (r v2833) (r v2847)) (j 40 (r v2835) (r v2848))) z) (j 12 z (j 33 (j 40 (r v2837) (r v2849)) (j 40 (r v2839) (r v2850))))))) o) (by decide +kernel)
private theorem v2852 : ¬P 506050227085704 37529436885056 :=
  win 8388608 (j 18 z o) (by decide +kernel)
private theorem v2853 : ¬P 541234599174536 3444576424000 :=
  win 8388608 (j 18 z o) (by decide +kernel)
private theorem v2854 : ¬P 506187665907976 37465008246912 :=
  win 8519808 (j 8 z (j 18 z o)) (by decide +kernel)
private theorem v2855 : ¬P 506187666039048 37465012375680 :=
  win 4263936 (j 13 z (j 17 z o)) (by decide +kernel)
private theorem v2856 : ¬P 431008558096648 75041668862080 :=
  win 75041668595712 (j 43 z (j 47 z o)) (by decide +kernel)
private theorem v2857 : ¬P 501377302274312 42056320028800 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v2858 : ¬P 431008558096776 75041668862016 :=
  win 75041668595712 (j 43 z (j 47 z o)) (by decide +kernel)
private theorem v2859 : ¬P 501377302274440 42056320028736 :=
  win 4672924418048 (j 47 z (j 43 z o)) (by decide +kernel)
private theorem v2860 : ¬P 506187665908104 37465008246848 :=
  win 73022963712 (j 37 (j 33 (j 12 (j 6 (j 18 (j 41 (j 45 (r v2826) z) (j 45 z (r v2827))) z) z) (j 6 (j 18 z (j 41 (j 45 (r v2856) z) (j 45 z (r v2857)))) (j 18 (j 41 (j 45 (r v2828) z) (j 45 z (r v2829))) (j 41 (j 45 (r v2858) z) (j 45 z (r v2859)))))) z) (j 18 (j 41 (j 33 z (j 45 (j 6 (j 12 (r v2830) z) (j 12 z (r v2831))) z)) (j 6 (j 12 (j 33 (j 45 (r v2832) (r v2833)) (j 45 (r v2834) (r v2835))) z) (j 12 z (j 33 (j 45 (r v2836) (r v2837)) (j 45 (r v2838) (r v2839)))))) o)) (by decide +kernel)
private theorem v2861 : ¬P 506187666039176 37465012375616 :=
  win 8388608 (j 18 z o) (by decide +kernel)
private theorem v2862 : ¬P 543433622298888 1314268516480 :=
  win 8519808 (j 8 z (j 18 z o)) (by decide +kernel)
private theorem v2863 : ¬P 543571061252360 1181124530304 :=
  win 8519808 (j 8 z (j 18 z o)) (by decide +kernel)
private theorem v2864 : ¬P 543433622429960 1314272645248 :=
  win 4263936 (j 13 z (j 17 z o)) (by decide +kernel)
private theorem v2865 : ¬P 543571061383432 1181128659072 :=
  win 4263936 (j 13 z (j 17 z o)) (by decide +kernel)
private theorem v2866 : ¬P 538760697610504 5841155530880 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v2867 : ¬P 538760697610632 5841155534912 :=
  win 8192 (j 8 z o) (by decide +kernel)
private theorem v2868 : ¬P 543158744121608 1580547973248 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v2869 : ¬P 543433622028552 1314260000896 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v2870 : ¬P 543158744121736 1580547977280 :=
  win 8192 (j 8 z o) (by decide +kernel)
private theorem v2871 : ¬P 543433622028680 1314260004928 :=
  win 8192 (j 8 z o) (by decide +kernel)
private theorem v2872 : ¬P 543433622299016 1314268516416 :=
  win 8519680 (j 18 (j 37 (j 33 (j 40 (j 36 (j 6 (j 12 (r v2827) z) (j 12 z (r v2829))) z) (j 6 (j 12 (j 36 (r v2842) (r v2866)) z) (j 12 z (j 36 (r v2844) (r v2867))))) z) (j 40 (j 36 (j 6 (j 12 (j 33 (r v2833) (r v2835)) z) (j 12 z (j 33 (r v2837) (r v2839)))) z) (j 6 (j 12 (j 33 (j 36 (r v2847) (r v2868)) (j 36 (r v2848) (r v2869))) z) (j 12 z (j 33 (j 36 (r v2849) (r v2870)) (j 36 (r v2850) (r v2871))))))) o) (by decide +kernel)
private theorem v2873 : ¬P 505912787730696 37731287703680 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v2874 : ¬P 506187665637640 37464999731328 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v2875 : ¬P 505912787730824 37731287707712 :=
  win 8192 (j 8 z o) (by decide +kernel)
private theorem v2876 : ¬P 506187665637768 37464999735360 :=
  win 8192 (j 8 z o) (by decide +kernel)
private theorem v2877 : ¬P 543296183075080 1447403987072 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v2878 : ¬P 543571060982024 1181116014720 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v2879 : ¬P 543296183075208 1447403991104 :=
  win 8192 (j 8 z o) (by decide +kernel)
private theorem v2880 : ¬P 543571060982152 1181116018752 :=
  win 8192 (j 8 z o) (by decide +kernel)
private theorem v2881 : ¬P 543571061252488 1181124530240 :=
  win 8519680 (j 18 (j 36 (j 32 (j 6 (j 12 (j 33 (j 40 (r v2833) (r v2847)) (j 40 (r v2835) (r v2848))) z) (j 12 z (j 33 (j 40 (r v2837) (r v2849)) (j 40 (r v2839) (r v2850))))) z) (j 40 (j 32 z (j 6 (j 12 (j 33 (r v2873) (r v2874)) z) (j 12 z (j 33 (r v2875) (r v2876))))) (j 6 (j 12 (j 33 (j 32 (r v2868) (r v2877)) (j 32 (r v2869) (r v2878))) z) (j 12 z (j 33 (j 32 (r v2870) (r v2879)) (j 32 (r v2871) (r v2880))))))) o) (by decide +kernel)
private theorem v2882 : ¬P 543433622430088 1314272645184 :=
  win 8388608 (j 18 z o) (by decide +kernel)
private theorem v2883 : ¬P 543571061383560 1181128659008 :=
  win 8388608 (j 18 z o) (by decide +kernel)
private theorem v2884 : ¬P 543579928142216 1172664553536 :=
  win 134217728 (j 28 (j 12 (j 6 (j 16 (j 22 (j 36 (j 32 (j 40 (r v2817) (r v2818)) z) (j 40 (j 32 z (r v2819)) (j 32 (r v2820) (r v2821)))) z) z) z) (j 36 (j 32 (j 6 (j 16 (j 22 (j 40 (r v2822) (r v2823)) z) (j 22 z (j 40 (r v2824) (r v2825)))) (j 16 (j 22 (j 40 (r v2840) (r v2851)) z) (j 22 z (j 40 (r v2852) (r v2853))))) z) (j 40 (j 32 z (j 6 (j 16 (j 22 (r v2854) z) (j 22 z (r v2855))) (j 16 (j 22 (r v2860) z) (j 22 z (r v2861))))) (j 6 (j 16 (j 22 (j 32 (r v2862) (r v2863)) z) (j 22 z (j 32 (r v2864) (r v2865)))) (j 16 (j 22 (j 32 (r v2872) (r v2881)) z) (j 22 z (j 32 (r v2882) (r v2883)))))))) o) (by decide +kernel)
private theorem v2885 : ¬P 542334110662920 2379420409984 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v2886 : ¬P 544533133918472 249116631168 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v2887 : ¬P 544670572871944 115972644992 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v2888 : ¬P 542334110671112 2379420405888 :=
  win 8519808 (j 8 z (j 18 z o)) (by decide +kernel)
private theorem v2889 : ¬P 542334110802184 2379424534656 :=
  win 4263936 (j 13 z (j 17 z o)) (by decide +kernel)
private theorem v2890 : ¬P 537661185982728 6906307420288 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v2891 : ¬P 537661185982856 6906307424320 :=
  win 8192 (j 8 z o) (by decide +kernel)
private theorem v2892 : ¬P 542059232493832 2645699862656 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v2893 : ¬P 542334110400776 2379411890304 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v2894 : ¬P 542059232493960 2645699866688 :=
  win 8192 (j 8 z o) (by decide +kernel)
private theorem v2895 : ¬P 542334110400904 2379411894336 :=
  win 8192 (j 8 z o) (by decide +kernel)
private theorem v2896 : ¬P 542334110671240 2379420405824 :=
  win 8519680 (j 18 (j 41 (j 35 (j 6 (j 12 (j 33 (j 37 (r v2841) z) (j 37 z (r v2845))) z) (j 12 z (j 33 (j 37 (r v2843) z) (j 37 z (r v2846))))) z) (j 37 (j 33 (j 6 (j 12 (j 35 (r v2842) (r v2890)) z) (j 12 z (j 35 (r v2844) (r v2891)))) z) (j 6 (j 12 (j 33 (j 35 (r v2847) (r v2892)) (j 35 (r v2848) (r v2893))) z) (j 12 z (j 33 (j 35 (r v2849) (r v2894)) (j 35 (r v2850) (r v2895))))))) o) (by decide +kernel)
private theorem v2897 : ¬P 542334110802312 2379424534592 :=
  win 8388608 (j 18 z o) (by decide +kernel)
private theorem v2898 : ¬P 544533133926664 249116627072 :=
  win 8519808 (j 8 z (j 18 z o)) (by decide +kernel)
private theorem v2899 : ¬P 544670572880136 115972640896 :=
  win 8519808 (j 8 z (j 18 z o)) (by decide +kernel)
private theorem v2900 : ¬P 544533134057736 249120755840 :=
  win 4263936 (j 13 z (j 17 z o)) (by decide +kernel)
private theorem v2901 : ¬P 544670573011208 115976769664 :=
  win 4263936 (j 13 z (j 17 z o)) (by decide +kernel)
private theorem v2902 : ¬P 539860209238280 4776003641472 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v2903 : ¬P 539860209238408 4776003645504 :=
  win 8192 (j 8 z o) (by decide +kernel)
private theorem v2904 : ¬P 544258255749384 515396083840 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v2905 : ¬P 544533133656328 249108111488 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v2906 : ¬P 544258255749512 515396087872 :=
  win 8192 (j 8 z o) (by decide +kernel)
private theorem v2907 : ¬P 544533133656456 249108115520 :=
  win 8192 (j 8 z o) (by decide +kernel)
private theorem v2908 : ¬P 544533133926792 249116627008 :=
  win 8519680 (j 18 (j 37 (j 33 (j 6 (j 12 (j 36 (j 35 (r v2842) (r v2890)) (j 35 (r v2866) (r v2902))) z) (j 12 z (j 36 (j 35 (r v2844) (r v2891)) (j 35 (r v2867) (r v2903))))) z) (j 6 (j 12 (j 33 (j 36 (j 35 (r v2847) (r v2892)) (j 35 (r v2868) (r v2904))) (j 36 (j 35 (r v2848) (r v2893)) (j 35 (r v2869) (r v2905)))) z) (j 12 z (j 33 (j 36 (j 35 (r v2849) (r v2894)) (j 35 (r v2870) (r v2906))) (j 36 (j 35 (r v2850) (r v2895)) (j 35 (r v2871) (r v2907))))))) o) (by decide +kernel)
private theorem v2909 : ¬P 544395694702856 382252097664 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v2910 : ¬P 544670572609800 115964125312 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v2911 : ¬P 544395694702984 382252101696 :=
  win 8192 (j 8 z o) (by decide +kernel)
private theorem v2912 : ¬P 544670572609928 115964129344 :=
  win 8192 (j 8 z o) (by decide +kernel)
private theorem v2913 : ¬P 544670572880264 115972640832 :=
  win 8519680 (j 18 (j 36 (j 32 (j 6 (j 12 (j 33 (j 35 (r v2847) (r v2892)) (j 35 (r v2848) (r v2893))) z) (j 12 z (j 33 (j 35 (r v2849) (r v2894)) (j 35 (r v2850) (r v2895))))) z) (j 6 (j 12 (j 33 (j 32 (j 35 (r v2868) (r v2904)) (j 35 (r v2877) (r v2909))) (j 32 (j 35 (r v2869) (r v2905)) (j 35 (r v2878) (r v2910)))) z) (j 12 z (j 33 (j 32 (j 35 (r v2870) (r v2906)) (j 35 (r v2879) (r v2911))) (j 32 (j 35 (r v2871) (r v2907)) (j 35 (r v2880) (r v2912))))))) o) (by decide +kernel)
private theorem v2914 : ¬P 544533134057864 249120755776 :=
  win 8388608 (j 18 z o) (by decide +kernel)
private theorem v2915 : ¬P 544670573011336 115976769600 :=
  win 8388608 (j 18 z o) (by decide +kernel)
private theorem v2916 : ¬P 544679439769992 107512664128 :=
  win 134217728 (j 28 (j 12 (j 6 (j 16 (j 22 (j 36 (j 32 (j 35 (r v2818) (r v2885)) z) (j 32 (j 35 (r v2820) (r v2886)) (j 35 (r v2821) (r v2887)))) z) z) z) (j 36 (j 32 (j 6 (j 16 (j 22 (j 35 (r v2823) (r v2888)) z) (j 22 z (j 35 (r v2825) (r v2889)))) (j 16 (j 22 (j 35 (r v2851) (r v2896)) z) (j 22 z (j 35 (r v2853) (r v2897))))) z) (j 6 (j 16 (j 22 (j 32 (j 35 (r v2862) (r v2898)) (j 35 (r v2863) (r v2899))) z) (j 22 z (j 32 (j 35 (r v2864) (r v2900)) (j 35 (r v2865) (r v2901))))) (j 16 (j 22 (j 32 (j 35 (r v2872) (r v2908)) (j 35 (r v2881) (r v2913))) z) (j 22 z (j 32 (j 35 (r v2882) (r v2914)) (j 35 (r v2883) (r v2915)))))))) o) (by decide +kernel)
private theorem v2917 : ¬P 466193198874888 76149912903808 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v2918 : ¬P 501377570963720 42065052442752 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v2919 : ¬P 536561943052552 7980191981696 :=
  win 2199023255552 (j 46 z o) (by decide +kernel)
private theorem v2920 : ¬P 466201788809480 76145617936512 :=
  win 4294967296 (j 33 z o) (by decide +kernel)
private theorem v2921 : ¬P 501386160898312 42060757475456 :=
  win 4294967296 (j 33 z o) (by decide +kernel)
private theorem v2922 : ¬P 536570532987144 7975897014400 :=
  win 2199023255552 (j 46 z o) (by decide +kernel)
private theorem v2923 : ¬P 466193207263496 76149908709504 :=
  win 8724291712 (j 8 z (j 18 z (j 28 z o))) (by decide +kernel)
private theorem v2924 : ¬P 501377579352328 42065048248448 :=
  win 8724291712 (j 8 z (j 18 z (j 28 z o))) (by decide +kernel)
private theorem v2925 : ¬P 536561951441160 7980187787392 :=
  win 8724291712 (j 8 z (j 18 z (j 28 z o))) (by decide +kernel)
private theorem v2926 : ¬P 466201797198088 76145613742208 :=
  win 134357120 (j 28 z (j 8 z (j 18 z o))) (by decide +kernel)
private theorem v2927 : ¬P 501386169286920 42060753281152 :=
  win 134357120 (j 28 z (j 8 z (j 18 z o))) (by decide +kernel)
private theorem v2928 : ¬P 536570541375752 7975892820096 :=
  win 134357120 (j 28 z (j 8 z (j 18 z o))) (by decide +kernel)
private theorem v2929 : ¬P 466201931415816 76145546633344 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v2930 : ¬P 501386303504648 42060686172288 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v2931 : ¬P 536570675593480 7975825711232 :=
  win 2199023255552 (j 46 z o) (by decide +kernel)
private theorem v2932 : ¬P 466193198883080 76149912899712 :=
  win 4096 (j 13 z o) (by decide +kernel)
private theorem v2933 : ¬P 501377570971912 42065052438656 :=
  win 4096 (j 13 z o) (by decide +kernel)
private theorem v2934 : ¬P 536561943060744 7980191977600 :=
  win 2199023255552 (j 46 z o) (by decide +kernel)
private theorem v2935 : ¬P 466201788817672 76145617932416 :=
  win 142737536 (j 8 z (j 18 z (j 28 z o))) (by decide +kernel)
private theorem v2936 : ¬P 501386160906504 42060757471360 :=
  win 142737536 (j 8 z (j 18 z (j 28 z o))) (by decide +kernel)
private theorem v2937 : ¬P 536570532995336 7975897010304 :=
  win 142737536 (j 8 z (j 18 z (j 28 z o))) (by decide +kernel)
private theorem v2938 : ¬P 466193198883208 76149912899648 :=
  win 4672924418048 (j 43 z (j 47 z o)) (by decide +kernel)
private theorem v2939 : ¬P 501377570972040 42065052438592 :=
  win 4672924418048 (j 47 z (j 43 z o)) (by decide +kernel)
private theorem v2940 : ¬P 536561943060872 7980191977536 :=
  win 2199023255552 (j 46 z o) (by decide +kernel)
private theorem v2941 : ¬P 466201788817800 76145617932352 :=
  win 4294967296 (j 33 z o) (by decide +kernel)
private theorem v2942 : ¬P 501386160906632 42060757471296 :=
  win 4294967296 (j 33 z o) (by decide +kernel)
private theorem v2943 : ¬P 536570532995464 7975897010240 :=
  win 2199023255552 (j 46 z o) (by decide +kernel)
private theorem v2944 : ¬P 466193207271688 76149908705408 :=
  win 8724283392 (j 18 z (j 28 z o)) (by decide +kernel)
private theorem v2945 : ¬P 501377579360520 42065048244352 :=
  win 8724283392 (j 18 z (j 28 z o)) (by decide +kernel)
private theorem v2946 : ¬P 536561951449352 7980187783296 :=
  win 8724283392 (j 18 z (j 28 z o)) (by decide +kernel)
private theorem v2947 : ¬P 466193207402760 76149908639872 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v2948 : ¬P 501377579491592 42065048178816 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v2949 : ¬P 536561951580424 7980187717760 :=
  win 2199023255552 (j 46 z o) (by decide +kernel)
private theorem v2950 : ¬P 466193207271816 76149908705344 :=
  win 8724283392 (j 18 z (j 28 z o)) (by decide +kernel)
private theorem v2951 : ¬P 501377579360648 42065048244288 :=
  win 8724283392 (j 18 z (j 28 z o)) (by decide +kernel)
private theorem v2952 : ¬P 536561951449480 7980187783232 :=
  win 8724283392 (j 18 z (j 28 z o)) (by decide +kernel)
private theorem v2953 : ¬P 466193207402888 76149908639808 :=
  win 4672924418048 (j 43 z (j 47 z o)) (by decide +kernel)
private theorem v2954 : ¬P 501377579491720 42065048178752 :=
  win 4672924418048 (j 47 z (j 43 z o)) (by decide +kernel)
private theorem v2955 : ¬P 536561951580552 7980187717696 :=
  win 2199023255552 (j 46 z o) (by decide +kernel)
private theorem v2956 : ¬P 466201797206280 76145613738112 :=
  win 134217728 (j 28 z o) (by decide +kernel)
private theorem v2957 : ¬P 501386169295112 42060753277056 :=
  win 134217728 (j 28 z o) (by decide +kernel)
private theorem v2958 : ¬P 536570541383944 7975892816000 :=
  win 2199023255552 (j 46 z o) (by decide +kernel)
private theorem v2959 : ¬P 466201931424008 76145546629248 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v2960 : ¬P 501386303512840 42060686168192 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v2961 : ¬P 536570675601672 7975825707136 :=
  win 2199023255552 (j 46 z o) (by decide +kernel)
private theorem v2962 : ¬P 466201797337352 76145613672576 :=
  win 134217728 (j 28 z o) (by decide +kernel)
private theorem v2963 : ¬P 501386169426184 42060753211520 :=
  win 134217728 (j 28 z o) (by decide +kernel)
private theorem v2964 : ¬P 536570541515016 7975892750464 :=
  win 2199023255552 (j 46 z o) (by decide +kernel)
private theorem v2965 : ¬P 466201931555080 76145546563712 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v2966 : ¬P 501386303643912 42060686102656 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v2967 : ¬P 536570675732744 7975825641600 :=
  win 2199023255552 (j 46 z o) (by decide +kernel)
private theorem v2968 : ¬P 466201797206408 76145613738048 :=
  win 134217728 (j 28 z o) (by decide +kernel)
private theorem v2969 : ¬P 501386169295240 42060753276992 :=
  win 134217728 (j 28 z o) (by decide +kernel)
private theorem v2970 : ¬P 536570541384072 7975892815936 :=
  win 2199023255552 (j 46 z o) (by decide +kernel)
private theorem v2971 : ¬P 466201931424136 76145546629184 :=
  win 4366270464 (j 23 z (j 27 z (j 33 z o))) (by decide +kernel)
private theorem v2972 : ¬P 501386303512968 42060686168128 :=
  win 4366270464 (j 23 z (j 27 z (j 33 z o))) (by decide +kernel)
private theorem v2973 : ¬P 536570675601800 7975825707072 :=
  win 2199023255552 (j 46 z o) (by decide +kernel)
private theorem v2974 : ¬P 466201797337480 76145613672512 :=
  win 134217728 (j 28 z o) (by decide +kernel)
private theorem v2975 : ¬P 501386169426312 42060753211456 :=
  win 134217728 (j 28 z o) (by decide +kernel)
private theorem v2976 : ¬P 536570541515144 7975892750400 :=
  win 2199023255552 (j 46 z o) (by decide +kernel)
private theorem v2977 : ¬P 466201931555208 76145546563648 :=
  win 4398046511104 (j 43 z (j 47 z o)) (by decide +kernel)
private theorem v2978 : ¬P 501386303644040 42060686102592 :=
  win 4398046511104 (j 47 z (j 43 z o)) (by decide +kernel)
private theorem v2979 : ¬P 536570675732872 7975825641536 :=
  win 2199023255552 (j 46 z o) (by decide +kernel)
private theorem v2980 : ¬P 466468076781832 76012473950336 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v2981 : ¬P 466476666716424 76008178983040 :=
  win 4294967296 (j 33 z o) (by decide +kernel)
private theorem v2982 : ¬P 466468085170440 76012469756032 :=
  win 134357120 (j 8 z (j 18 z (j 28 z o))) (by decide +kernel)
private theorem v2983 : ¬P 466476675105032 76008174788736 :=
  win 134357120 (j 28 z (j 8 z (j 18 z o))) (by decide +kernel)
private theorem v2984 : ¬P 466476809322760 76008107679872 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v2985 : ¬P 466468076790024 76012473946240 :=
  win 4096 (j 13 z o) (by decide +kernel)
private theorem v2986 : ¬P 466476666724616 76008178978944 :=
  win 137581691008 (j 8 z (j 38 z (j 18 z (j 28 z o)))) (by decide +kernel)
private theorem v2987 : ¬P 466468076790152 76012473946176 :=
  win 4398046511104 (j 43 z (j 47 z o)) (by decide +kernel)
private theorem v2988 : ¬P 466476666724744 76008178978880 :=
  win 4294967296 (j 33 z o) (by decide +kernel)
private theorem v2989 : ¬P 466468085178632 76012469751936 :=
  win 4194304 (j 23 z o) (by decide +kernel)
private theorem v2990 : ¬P 466468085309704 76012469686400 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v2991 : ¬P 466468085178760 76012469751872 :=
  win 4194304 (j 23 z o) (by decide +kernel)
private theorem v2992 : ¬P 466468085309832 76012469686336 :=
  win 4398046511104 (j 43 z (j 47 z o)) (by decide +kernel)
private theorem v2993 : ¬P 466476675113224 76008174784640 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v2994 : ¬P 466476809330952 76008107675776 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v2995 : ¬P 466476675244296 76008174719104 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v2996 : ¬P 466476809462024 76008107610240 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v2997 : ¬P 466476675113352 76008174784576 :=
  win 137573171200 (j 28 z (j 38 z o)) (by decide +kernel)
private theorem v2998 : ¬P 466476809331080 76008107675712 :=
  win 4366270464 (j 23 z (j 33 z (j 27 z o))) (by decide +kernel)
private theorem v2999 : ¬P 466476675244424 76008174719040 :=
  win 137573171200 (j 28 z (j 38 z o)) (by decide +kernel)
private theorem v3000 : ¬P 466476809462152 76008107610176 :=
  win 4398046511104 (j 43 z (j 47 z o)) (by decide +kernel)
private theorem v3001 : ¬P 543580062359944 1172597444672 :=
  win 68719476736 (j 37 (j 12 (j 6 (j 16 (j 22 (j 26 (j 32 (j 41 (j 40 z (r v2917)) (j 40 (r v2918) (r v2919))) (j 41 (j 40 z (r v2920)) (j 40 (r v2921) (r v2922)))) z) (j 32 (j 26 (j 41 (j 40 z (r v2923)) (j 40 (r v2924) (r v2925))) z) (j 26 (j 41 (j 40 z (r v2926)) (j 40 (r v2927) (r v2928))) (j 41 (j 40 z (r v2929)) (j 40 (r v2930) (r v2931)))))) z) z) (j 22 (j 16 (j 26 (j 6 (j 32 (j 41 (j 40 z (r v2932)) (j 40 (r v2933) (r v2934))) (j 41 (j 40 z (r v2935)) (j 40 (r v2936) (r v2937)))) (j 32 (j 41 (j 40 z (r v2938)) (j 40 (r v2939) (r v2940))) (j 41 (j 40 z (r v2941)) (j 40 (r v2942) (r v2943))))) z) z) (j 32 (j 26 (j 6 (j 16 (j 41 (j 40 z (r v2944)) (j 40 (r v2945) (r v2946))) (j 41 (j 40 z (r v2947)) (j 40 (r v2948) (r v2949)))) (j 16 (j 41 (j 40 z (r v2950)) (j 40 (r v2951) (r v2952))) (j 41 (j 40 z (r v2953)) (j 40 (r v2954) (r v2955))))) z) (j 6 (j 16 (j 26 (j 41 (j 40 z (r v2956)) (j 40 (r v2957) (r v2958))) (j 41 (j 40 z (r v2959)) (j 40 (r v2960) (r v2961)))) (j 26 (j 41 (j 40 z (r v2962)) (j 40 (r v2963) (r v2964))) (j 41 (j 40 z (r v2965)) (j 40 (r v2966) (r v2967))))) (j 16 (j 26 (j 41 (j 40 z (r v2968)) (j 40 (r v2969) (r v2970))) (j 41 (j 40 z (r v2971)) (j 40 (r v2972) (r v2973)))) (j 26 (j 41 (j 40 z (r v2974)) (j 40 (r v2975) (r v2976))) (j 41 (j 40 z (r v2977)) (j 40 (r v2978) (r v2979))))))))) (j 41 (j 40 z (j 12 (j 6 (j 16 (j 22 (j 26 (j 32 (r v2980) (r v2981)) z) (j 32 (j 26 (r v2982) z) (j 26 (r v2983) (r v2984)))) z) z) (j 22 (j 16 (j 26 (j 6 (j 32 (r v2985) (r v2986)) (j 32 (r v2987) (r v2988))) z) z) (j 32 (j 26 (j 6 (j 16 (r v2989) (r v2990)) (j 16 (r v2991) (r v2992))) z) (j 6 (j 16 (j 26 (r v2993) (r v2994)) (j 26 (r v2995) (r v2996))) (j 16 (j 26 (r v2997) (r v2998)) (j 26 (r v2999) (r v3000)))))))) o)) (by decide +kernel)
private theorem v3002 : ¬P 537661454680328 6915040092288 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v3003 : ¬P 537670044614920 6910745124992 :=
  win 4294967296 (j 33 z o) (by decide +kernel)
private theorem v3004 : ¬P 537661463068936 6915035897984 :=
  win 8724291712 (j 8 z (j 18 z (j 28 z o))) (by decide +kernel)
private theorem v3005 : ¬P 537670053003528 6910740930688 :=
  win 134357120 (j 28 z (j 8 z (j 18 z o))) (by decide +kernel)
private theorem v3006 : ¬P 537670187221256 6910673821824 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v3007 : ¬P 537661454688520 6915040088192 :=
  win 4096 (j 13 z o) (by decide +kernel)
private theorem v3008 : ¬P 537670044623112 6910745120896 :=
  win 142737536 (j 8 z (j 18 z (j 28 z o))) (by decide +kernel)
private theorem v3009 : ¬P 537661454688648 6915040088128 :=
  win 2233382993920 (j 46 z (j 40 z o)) (by decide +kernel)
private theorem v3010 : ¬P 537670044623240 6910745120832 :=
  win 4294967296 (j 33 z o) (by decide +kernel)
private theorem v3011 : ¬P 537661463077128 6915035893888 :=
  win 8724283392 (j 18 z (j 28 z o)) (by decide +kernel)
private theorem v3012 : ¬P 537661463208200 6915035828352 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v3013 : ¬P 537661463077256 6915035893824 :=
  win 8724283392 (j 18 z (j 28 z o)) (by decide +kernel)
private theorem v3014 : ¬P 537661463208328 6915035828288 :=
  win 2233382993920 (j 46 z (j 40 z o)) (by decide +kernel)
private theorem v3015 : ¬P 537670053011720 6910740926592 :=
  win 134217728 (j 28 z o) (by decide +kernel)
private theorem v3016 : ¬P 537670187229448 6910673817728 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v3017 : ¬P 537670053142792 6910740861056 :=
  win 134217728 (j 28 z o) (by decide +kernel)
private theorem v3018 : ¬P 537670187360520 6910673752192 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v3019 : ¬P 537670053011848 6910740926528 :=
  win 134217728 (j 28 z o) (by decide +kernel)
private theorem v3020 : ¬P 537670187229576 6910673817664 :=
  win 2233382993920 (j 46 z (j 40 z o)) (by decide +kernel)
private theorem v3021 : ¬P 537670053142920 6910740860992 :=
  win 134217728 (j 28 z o) (by decide +kernel)
private theorem v3022 : ¬P 537670187360648 6910673752128 :=
  win 2233382993920 (j 46 z (j 40 z o)) (by decide +kernel)
private theorem v3023 : ¬P 544679573987720 107445555264 :=
  win 68719476736 (j 41 (j 35 (j 12 (j 6 (j 16 (j 22 (j 26 (j 32 (j 37 (r v2917) (r v2980)) (j 37 (r v2920) (r v2981))) z) (j 32 (j 26 (j 37 (r v2923) (r v2982)) z) (j 26 (j 37 (r v2926) (r v2983)) (j 37 (r v2929) (r v2984))))) z) z) (j 22 (j 16 (j 26 (j 6 (j 32 (j 37 (r v2932) (r v2985)) (j 37 (r v2935) (r v2986))) (j 32 (j 37 (r v2938) (r v2987)) (j 37 (r v2941) (r v2988)))) z) z) (j 32 (j 26 (j 6 (j 16 (j 37 (r v2944) (r v2989)) (j 37 (r v2947) (r v2990))) (j 16 (j 37 (r v2950) (r v2991)) (j 37 (r v2953) (r v2992)))) z) (j 6 (j 16 (j 26 (j 37 (r v2956) (r v2993)) (j 37 (r v2959) (r v2994))) (j 26 (j 37 (r v2962) (r v2995)) (j 37 (r v2965) (r v2996)))) (j 16 (j 26 (j 37 (r v2968) (r v2997)) (j 37 (r v2971) (r v2998))) (j 26 (j 37 (r v2974) (r v2999)) (j 37 (r v2977) (r v3000)))))))) z) (j 37 (j 12 (j 6 (j 16 (j 22 (j 26 (j 32 (j 35 (r v2919) (r v3002)) (j 35 (r v2922) (r v3003))) z) (j 32 (j 26 (j 35 (r v2925) (r v3004)) z) (j 26 (j 35 (r v2928) (r v3005)) (j 35 (r v2931) (r v3006))))) z) z) (j 22 (j 16 (j 26 (j 6 (j 32 (j 35 (r v2934) (r v3007)) (j 35 (r v2937) (r v3008))) (j 32 (j 35 (r v2940) (r v3009)) (j 35 (r v2943) (r v3010)))) z) z) (j 32 (j 26 (j 6 (j 16 (j 35 (r v2946) (r v3011)) (j 35 (r v2949) (r v3012))) (j 16 (j 35 (r v2952) (r v3013)) (j 35 (r v2955) (r v3014)))) z) (j 6 (j 16 (j 26 (j 35 (r v2958) (r v3015)) (j 35 (r v2961) (r v3016))) (j 26 (j 35 (r v2964) (r v3017)) (j 35 (r v2967) (r v3018)))) (j 16 (j 26 (j 35 (r v2970) (r v3019)) (j 35 (r v2973) (r v3020))) (j 26 (j 35 (r v2976) (r v3021)) (j 35 (r v2979) (r v3022)))))))) o)) (by decide +kernel)
private theorem v3024 : ¬P 543584222978312 1170517135488 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v3025 : ¬P 543584357196040 1170450026624 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v3026 : ¬P 543584223109384 1170517069952 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v3027 : ¬P 543584357327112 1170449961088 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v3028 : ¬P 543584222978440 1170517135424 :=
  win 131072 (j 18 (j 27 z (j 22 (j 36 (j 6 (j 12 (j 31 (j 40 (r v2739) (r v2740)) (j 40 (r v2770) (r v2771))) z) (j 12 z (j 31 (j 40 (r v2743) (r v2744)) (j 40 (r v2774) (r v2775))))) (j 40 (j 6 (j 12 (j 31 (r v2746) (r v2777)) z) (j 12 z (j 31 (r v2748) (r v2779)))) (j 6 (j 12 (j 31 (r v2750) (r v2781)) z) (j 12 z (j 31 (r v2752) (r v2783)))))) z)) o) (by decide +kernel)
private theorem v3029 : ¬P 506063514239240 37523061481600 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v3030 : ¬P 541247886328072 3438201020544 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v3031 : ¬P 506063514239368 37523061485632 :=
  win 8192 (j 8 z o) (by decide +kernel)
private theorem v3032 : ¬P 541247886328200 3438201024576 :=
  win 8192 (j 8 z o) (by decide +kernel)
private theorem v3033 : ¬P 506200953192712 37454342004864 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v3034 : ¬P 506200953192840 37454342008896 :=
  win 8192 (j 8 z o) (by decide +kernel)
private theorem v3035 : ¬P 543584348537096 1170458288256 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v3036 : ¬P 543584348537224 1170458292288 :=
  win 8192 (j 8 z o) (by decide +kernel)
private theorem v3037 : ¬P 543584357196168 1170450026560 :=
  win 131072 (j 18 (j 36 (j 6 (j 12 (j 22 (j 26 (j 31 (j 40 (r v2739) (r v2740)) (j 40 (r v2770) (r v2771))) z) (j 26 z (j 31 (j 40 (r v2803) (r v2804)) (j 40 (r v3029) (r v3030))))) z) (j 12 z (j 22 (j 26 (j 31 (j 40 (r v2743) (r v2744)) (j 40 (r v2774) (r v2775))) z) (j 26 z (j 31 (j 40 (r v2805) (r v2806)) (j 40 (r v3031) (r v3032))))))) (j 40 (j 6 (j 12 (j 22 (j 26 (j 31 (r v2746) (r v2777)) z) (j 26 z (j 31 (r v2807) (r v3033)))) z) (j 12 z (j 22 (j 26 (j 31 (r v2748) (r v2779)) z) (j 26 z (j 31 (r v2808) (r v3034)))))) (j 6 (j 12 (j 22 (j 26 (j 31 (r v2750) (r v2781)) z) (j 26 z (j 31 (r v2809) (r v3035)))) z) (j 12 z (j 22 (j 26 (j 31 (r v2752) (r v2783)) z) (j 26 z (j 31 (r v2810) (r v3036)))))))) o) (by decide +kernel)
private theorem v3038 : ¬P 506050235334920 37529697001600 :=
  win 272629760 (j 23 z o) (by decide +kernel)
private theorem v3039 : ¬P 541234607423752 3444836540544 :=
  win 272629760 (j 23 z o) (by decide +kernel)
private theorem v3040 : ¬P 543433630679304 1314532761728 :=
  win 272629760 (j 23 z o) (by decide +kernel)
private theorem v3041 : ¬P 506050235343112 37529696997504 :=
  win 272633856 (j 13 z (j 23 z o)) (by decide +kernel)
private theorem v3042 : ¬P 506050235474184 37529696931968 :=
  win 272699392 (j 13 z (j 17 z (j 23 z o))) (by decide +kernel)
private theorem v3043 : ¬P 506050235343240 37529696997440 :=
  win 131072 (j 18 z o) (by decide +kernel)
private theorem v3044 : ¬P 290271069995272 145410421301376 :=
  win 4672924418048 (j 43 z o) (by decide +kernel)
private theorem v3045 : ¬P 290271078383880 145410685542528 :=
  win 4673197047808 (j 23 z (j 43 z o)) (by decide +kernel)
private theorem v3046 : ¬P 294669116506376 143348836999296 :=
  win 143073950564352 (j 42 z (j 48 z o)) (by decide +kernel)
private theorem v3047 : ¬P 290545947902216 145281572282496 :=
  win 140883517243392 (j 38 z (j 48 z o)) (by decide +kernel)
private theorem v3048 : ¬P 294943994413320 143082549026944 :=
  win 143082540498944 (j 38 z (j 42 z (j 48 z o))) (by decide +kernel)
private theorem v3049 : ¬P 294669124894984 143349101240448 :=
  win 143074223194112 (j 23 z (j 42 z (j 48 z o))) (by decide +kernel)
private theorem v3050 : ¬P 290545956290824 145281836523648 :=
  win 140883789873152 (j 23 z (j 38 z (j 48 z o))) (by decide +kernel)
private theorem v3051 : ¬P 294944002801928 143082813268096 :=
  win 143082813128704 (j 23 z (j 38 z (j 42 z (j 48 z o)))) (by decide +kernel)
private theorem v3052 : ¬P 281474976710920 149533581385856 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v3053 : ¬P 290271070003464 145410421297280 :=
  win 4672932937728 (j 43 z (j 18 (j 7 z (j 47 z (j 12 (r v3052) z))) o)) (by decide +kernel)
private theorem v3054 : ¬P 290271070003592 145410421297216 :=
  win 4672924418048 (j 43 z o) (by decide +kernel)
private theorem v3055 : ¬P 294669116514568 143348836995200 :=
  win 143073959084160 (j 8 z (j 18 z (j 42 z (j 48 z o)))) (by decide +kernel)
private theorem v3056 : ¬P 290545947910408 145281572278400 :=
  win 140883525763200 (j 8 z (j 18 z (j 38 z (j 48 z o)))) (by decide +kernel)
private theorem v3057 : ¬P 294943994421512 143082549022848 :=
  win 143082549018752 (j 8 z (j 18 z (j 38 z (j 42 z (j 48 z o))))) (by decide +kernel)
private theorem v3058 : ¬P 294669116514696 143348836995136 :=
  win 143073950564352 (j 42 z (j 48 z o)) (by decide +kernel)
private theorem v3059 : ¬P 290545947910536 145281572278336 :=
  win 140883517243392 (j 38 z (j 48 z o)) (by decide +kernel)
private theorem v3060 : ¬P 8796093022472 286147901137024 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v3061 : ¬P 8796093022600 286147901141056 :=
  win 8192 (j 8 z o) (by decide +kernel)
private theorem v3062 : ¬P 294943994421640 143082549022784 :=
  win 143082549018624 (j 38 z (j 42 z (j 48 z (j 18 (j 6 (j 12 (r v3060) z) (j 12 z (r v3061))) o)))) (by decide +kernel)
private theorem v3063 : ¬P 290271078392072 145410685538432 :=
  win 4673197051904 (j 13 z (j 23 z (j 43 z o))) (by decide +kernel)
private theorem v3064 : ¬P 290271070134536 145410425426048 :=
  win 4672928681984 (j 13 z (j 17 z (j 43 z o))) (by decide +kernel)
private theorem v3065 : ¬P 290271078523144 145410685472896 :=
  win 4673197117440 (j 13 z (j 17 z (j 23 z (j 43 z o)))) (by decide +kernel)
private theorem v3066 : ¬P 290271078392200 145410685538368 :=
  win 4672924418048 (j 43 z o) (by decide +kernel)
private theorem v3067 : ¬P 290271070134664 145410425425984 :=
  win 4672924418048 (j 43 z o) (by decide +kernel)
private theorem v3068 : ¬P 290271078523272 145410685472832 :=
  win 4672924418048 (j 43 z o) (by decide +kernel)
private theorem v3069 : ¬P 294669124903176 143349101236352 :=
  win 143074223198208 (j 13 z (j 23 z (j 42 z (j 48 z o)))) (by decide +kernel)
private theorem v3070 : ¬P 290545956299016 145281836519552 :=
  win 140883789877248 (j 13 z (j 23 z (j 38 z (j 48 z o)))) (by decide +kernel)
private theorem v3071 : ¬P 294944002810120 143082813264000 :=
  win 143082813132800 (j 13 z (j 23 z (j 38 z (j 42 z (j 48 z o))))) (by decide +kernel)
private theorem v3072 : ¬P 294669116645640 143348841123968 :=
  win 143073954828288 (j 13 z (j 17 z (j 42 z (j 48 z o)))) (by decide +kernel)
private theorem v3073 : ¬P 290545948041480 145281576407168 :=
  win 140883521507328 (j 13 z (j 17 z (j 38 z (j 48 z o)))) (by decide +kernel)
private theorem v3074 : ¬P 294943994552584 143082553151616 :=
  win 143082544762880 (j 13 z (j 17 z (j 38 z (j 42 z (j 48 z o))))) (by decide +kernel)
private theorem v3075 : ¬P 294669125034248 143349101170816 :=
  win 143074223263744 (j 13 z (j 17 z (j 23 z (j 42 z (j 48 z o))))) (by decide +kernel)
private theorem v3076 : ¬P 290545956430088 145281836454016 :=
  win 140883789942784 (j 13 z (j 17 z (j 23 z (j 38 z (j 48 z o))))) (by decide +kernel)
private theorem v3077 : ¬P 294944002941192 143082813198464 :=
  win 143082813198336 (j 13 z (j 17 z (j 23 z (j 38 z (j 42 z (j 48 z o)))))) (by decide +kernel)
private theorem v3078 : ¬P 294669124903304 143349101236288 :=
  win 143073950564352 (j 42 z (j 48 z o)) (by decide +kernel)
private theorem v3079 : ¬P 290545956299144 145281836519488 :=
  win 140883517243392 (j 38 z (j 48 z o)) (by decide +kernel)
private theorem v3080 : ¬P 294944002810248 143082813263936 :=
  win 143082540498944 (j 38 z (j 42 z (j 48 z o))) (by decide +kernel)
private theorem v3081 : ¬P 294669116645768 143348841123904 :=
  win 143073950564352 (j 42 z (j 48 z o)) (by decide +kernel)
private theorem v3082 : ¬P 290545948041608 145281576407104 :=
  win 140883517243392 (j 38 z (j 48 z o)) (by decide +kernel)
private theorem v3083 : ¬P 294943994552712 143082553151552 :=
  win 143082540498944 (j 38 z (j 42 z (j 48 z o))) (by decide +kernel)
private theorem v3084 : ¬P 294669125034376 143349101170752 :=
  win 143073950564352 (j 42 z (j 48 z o)) (by decide +kernel)
private theorem v3085 : ¬P 290545956430216 145281836453952 :=
  win 140883517243392 (j 38 z (j 48 z o)) (by decide +kernel)
private theorem v3086 : ¬P 294944002941320 143082813198400 :=
  win 143082540498944 (j 38 z (j 42 z (j 48 z o))) (by decide +kernel)
private theorem v3087 : ¬P 506050235474312 37529696931904 :=
  win 35184372088832 (j 46 (j 12 (j 6 (j 16 (j 37 (j 33 (j 41 (j 22 (j 28 (r v3044) z) (j 28 z (r v3045))) z) z) (j 22 (j 28 (j 33 (j 41 z (r v3046)) (j 41 (r v3047) (r v3048))) z) (j 28 z (j 33 (j 41 z (r v3049)) (j 41 (r v3050) (r v3051)))))) z) z) (j 22 (j 16 (j 28 (j 37 (j 33 (j 41 (j 6 (r v3053) (r v3054)) z) z) (j 6 (j 33 (j 41 z (r v3055)) (j 41 (r v3056) (r v3057))) (j 33 (j 41 z (r v3058)) (j 41 (r v3059) (r v3062))))) z) z) (j 37 (j 33 (j 41 (j 6 (j 16 (j 28 z (r v3063)) (j 28 (r v3064) (r v3065))) (j 16 (j 28 z (r v3066)) (j 28 (r v3067) (r v3068)))) z) z) (j 6 (j 16 (j 28 z (j 33 (j 41 z (r v3069)) (j 41 (r v3070) (r v3071)))) (j 28 (j 33 (j 41 z (r v3072)) (j 41 (r v3073) (r v3074))) (j 33 (j 41 z (r v3075)) (j 41 (r v3076) (r v3077))))) (j 16 (j 28 z (j 33 (j 41 z (r v3078)) (j 41 (r v3079) (r v3080)))) (j 28 (j 33 (j 41 z (r v3081)) (j 41 (r v3082) (r v3083))) (j 33 (j 41 z (r v3084)) (j 41 (r v3085) (r v3086))))))))) o) (by decide +kernel)
private theorem v3088 : ¬P 541234607431944 3444836536448 :=
  win 272633856 (j 13 z (j 23 z o)) (by decide +kernel)
private theorem v3089 : ¬P 543433630687496 1314532757632 :=
  win 272633856 (j 13 z (j 23 z o)) (by decide +kernel)
private theorem v3090 : ¬P 541234607563016 3444836470912 :=
  win 272699392 (j 13 z (j 17 z (j 23 z o))) (by decide +kernel)
private theorem v3091 : ¬P 543433630818568 1314532692096 :=
  win 272699392 (j 13 z (j 17 z (j 23 z o))) (by decide +kernel)
private theorem v3092 : ¬P 541234607432072 3444836536384 :=
  win 131072 (j 18 z o) (by decide +kernel)
private theorem v3093 : ¬P 543433630687624 1314532757568 :=
  win 131072 (j 18 z o) (by decide +kernel)
private theorem v3094 : ¬P 422212465328392 83562892238976 :=
  win 74766790688768 (j 47 z o) (by decide +kernel)
private theorem v3095 : ¬P 422212473717000 83563156480128 :=
  win 74767063318528 (j 23 z (j 47 z o)) (by decide +kernel)
private theorem v3096 : ¬P 492581209506056 50577543405696 :=
  win 46179488366592 (j 48 z (j 46 z o)) (by decide +kernel)
private theorem v3097 : ¬P 426610511839496 81501307936896 :=
  win 11132555231232 (j 42 z (j 48 z o)) (by decide +kernel)
private theorem v3098 : ¬P 496979256017160 46316935848064 :=
  win 46316927320064 (j 42 z (j 48 z (j 46 z o))) (by decide +kernel)
private theorem v3099 : ¬P 492581217894664 50577807646848 :=
  win 46179760996352 (j 23 z (j 48 z (j 46 z o))) (by decide +kernel)
private theorem v3100 : ¬P 426610520228104 81501572178048 :=
  win 11132827860992 (j 23 z (j 42 z (j 48 z o))) (by decide +kernel)
private theorem v3101 : ¬P 496979264405768 46317200089216 :=
  win 46317199949824 (j 23 z (j 42 z (j 48 z (j 46 z o)))) (by decide +kernel)
private theorem v3102 : ¬P 422212465336584 83562892234880 :=
  win 74766799208448 (j 47 z (j 18 (j 7 z (j 43 z (j 12 (r v3052) z))) o)) (by decide +kernel)
private theorem v3103 : ¬P 422212465336712 83562892234816 :=
  win 74766790688768 (j 47 z o) (by decide +kernel)
private theorem v3104 : ¬P 492581209514248 50577543401600 :=
  win 46179496886400 (j 8 z (j 18 z (j 48 z (j 46 z o)))) (by decide +kernel)
private theorem v3105 : ¬P 426610511847688 81501307932800 :=
  win 11132563751040 (j 8 z (j 18 z (j 42 z (j 48 z o)))) (by decide +kernel)
private theorem v3106 : ¬P 496979256025352 46316935843968 :=
  win 46316935839872 (j 8 z (j 18 z (j 42 z (j 48 z (j 46 z o))))) (by decide +kernel)
private theorem v3107 : ¬P 492581209514376 50577543401536 :=
  win 46179488366592 (j 48 z (j 46 z o)) (by decide +kernel)
private theorem v3108 : ¬P 426610511847816 81501307932736 :=
  win 11132555231232 (j 42 z (j 48 z o)) (by decide +kernel)
private theorem v3109 : ¬P 140737488355592 356241767407744 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v3110 : ¬P 140737488355720 356241767411776 :=
  win 8192 (j 8 z o) (by decide +kernel)
private theorem v3111 : ¬P 496979256025480 46316935843904 :=
  win 46316935839744 (j 42 z (j 48 z (j 46 z (j 18 (j 6 (j 12 (r v3109) z) (j 12 z (r v3110))) o)))) (by decide +kernel)
private theorem v3112 : ¬P 422212473725192 83563156476032 :=
  win 74767063322624 (j 13 z (j 23 z (j 47 z o))) (by decide +kernel)
private theorem v3113 : ¬P 422212465467656 83562896363648 :=
  win 74766794952704 (j 13 z (j 17 z (j 47 z o))) (by decide +kernel)
private theorem v3114 : ¬P 422212473856264 83563156410496 :=
  win 74767063388160 (j 13 z (j 17 z (j 23 z (j 47 z o)))) (by decide +kernel)
private theorem v3115 : ¬P 422212473725320 83563156475968 :=
  win 74766790688768 (j 47 z o) (by decide +kernel)
private theorem v3116 : ¬P 422212465467784 83562896363584 :=
  win 74766790688768 (j 47 z o) (by decide +kernel)
private theorem v3117 : ¬P 422212473856392 83563156410432 :=
  win 74766790688768 (j 47 z o) (by decide +kernel)
private theorem v3118 : ¬P 492581217902856 50577807642752 :=
  win 46179761000448 (j 13 z (j 23 z (j 48 z (j 46 z o)))) (by decide +kernel)
private theorem v3119 : ¬P 426610520236296 81501572173952 :=
  win 11132827865088 (j 13 z (j 23 z (j 42 z (j 48 z o)))) (by decide +kernel)
private theorem v3120 : ¬P 496979264413960 46317200085120 :=
  win 46317199953920 (j 13 z (j 23 z (j 42 z (j 48 z (j 46 z o))))) (by decide +kernel)
private theorem v3121 : ¬P 492581209645320 50577547530368 :=
  win 46179492630528 (j 13 z (j 17 z (j 48 z (j 46 z o)))) (by decide +kernel)
private theorem v3122 : ¬P 426610511978760 81501312061568 :=
  win 11132559495168 (j 13 z (j 17 z (j 42 z (j 48 z o)))) (by decide +kernel)
private theorem v3123 : ¬P 496979256156424 46316939972736 :=
  win 46316931584000 (j 13 z (j 17 z (j 42 z (j 48 z (j 46 z o))))) (by decide +kernel)
private theorem v3124 : ¬P 492581218033928 50577807577216 :=
  win 46179761065984 (j 13 z (j 17 z (j 23 z (j 48 z (j 46 z o))))) (by decide +kernel)
private theorem v3125 : ¬P 426610520367368 81501572108416 :=
  win 11132827930624 (j 13 z (j 17 z (j 23 z (j 42 z (j 48 z o))))) (by decide +kernel)
private theorem v3126 : ¬P 496979264545032 46317200019584 :=
  win 46317200019456 (j 13 z (j 17 z (j 23 z (j 42 z (j 48 z (j 46 z o)))))) (by decide +kernel)
private theorem v3127 : ¬P 492581217902984 50577807642688 :=
  win 46179488366592 (j 48 z (j 46 z o)) (by decide +kernel)
private theorem v3128 : ¬P 426610520236424 81501572173888 :=
  win 11132555231232 (j 42 z (j 48 z o)) (by decide +kernel)
private theorem v3129 : ¬P 496979264414088 46317200085056 :=
  win 46316927320064 (j 42 z (j 48 z (j 46 z o))) (by decide +kernel)
private theorem v3130 : ¬P 492581209645448 50577547530304 :=
  win 46179488366592 (j 48 z (j 46 z o)) (by decide +kernel)
private theorem v3131 : ¬P 426610511978888 81501312061504 :=
  win 11132555231232 (j 42 z (j 48 z o)) (by decide +kernel)
private theorem v3132 : ¬P 496979256156552 46316939972672 :=
  win 46316927320064 (j 42 z (j 48 z (j 46 z o))) (by decide +kernel)
private theorem v3133 : ¬P 492581218034056 50577807577152 :=
  win 46179488366592 (j 48 z (j 46 z o)) (by decide +kernel)
private theorem v3134 : ¬P 426610520367496 81501572108352 :=
  win 11132555231232 (j 42 z (j 48 z o)) (by decide +kernel)
private theorem v3135 : ¬P 496979264545160 46317200019520 :=
  win 46316927320064 (j 42 z (j 48 z (j 46 z o))) (by decide +kernel)
private theorem v3136 : ¬P 431008558350600 75041677123712 :=
  win 75041668595712 (j 43 z (j 47 z o)) (by decide +kernel)
private theorem v3137 : ¬P 435406604861704 72980092821632 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v3138 : ¬P 431008566739208 75041941364864 :=
  win 75041941225472 (j 23 z (j 43 z (j 47 z o))) (by decide +kernel)
private theorem v3139 : ¬P 435406613250312 72980357062784 :=
  win 272629760 (j 23 z o) (by decide +kernel)
private theorem v3140 : ¬P 431008558358792 75041677119616 :=
  win 75041677115520 (j 8 z (j 18 z (j 43 z (j 47 z o)))) (by decide +kernel)
private theorem v3141 : ¬P 435406604869896 72980092817536 :=
  win 8519808 (j 8 z (j 18 z o)) (by decide +kernel)
private theorem v3142 : ¬P 431008558358920 75041677119552 :=
  win 75041668595712 (j 43 z (j 47 z o)) (by decide +kernel)
private theorem v3143 : ¬P 435406604870024 72980092817472 :=
  win 70643622084608 (j 43 z (j 47 z o)) (by decide +kernel)
private theorem v3144 : ¬P 431008566747400 75041941360768 :=
  win 75041941229568 (j 13 z (j 23 z (j 43 z (j 47 z o)))) (by decide +kernel)
private theorem v3145 : ¬P 435406613258504 72980357058688 :=
  win 272633856 (j 13 z (j 23 z o)) (by decide +kernel)
private theorem v3146 : ¬P 431008558489864 75041681248384 :=
  win 75041672859648 (j 13 z (j 17 z (j 43 z (j 47 z o)))) (by decide +kernel)
private theorem v3147 : ¬P 435406605000968 72980096946304 :=
  win 4263936 (j 13 z (j 17 z o)) (by decide +kernel)
private theorem v3148 : ¬P 431008566878472 75041941295232 :=
  win 75041941295104 (j 13 z (j 17 z (j 23 z (j 43 z (j 47 z o))))) (by decide +kernel)
private theorem v3149 : ¬P 435406613389576 72980356993152 :=
  win 272699392 (j 13 z (j 17 z (j 23 z o))) (by decide +kernel)
private theorem v3150 : ¬P 431008566747528 75041941360704 :=
  win 75041668595712 (j 43 z (j 47 z o)) (by decide +kernel)
private theorem v3151 : ¬P 435406613258632 72980357058624 :=
  win 131072 (j 18 z o) (by decide +kernel)
private theorem v3152 : ¬P 431008558489992 75041681248320 :=
  win 75041668595712 (j 43 z (j 47 z o)) (by decide +kernel)
private theorem v3153 : ¬P 435406605001096 72980096946240 :=
  win 8388608 (j 18 z o) (by decide +kernel)
private theorem v3154 : ¬P 431008566878600 75041941295168 :=
  win 75041668595712 (j 43 z (j 47 z o)) (by decide +kernel)
private theorem v3155 : ¬P 435406613389704 72980356993088 :=
  win 70643622084608 (j 43 z (j 47 z o)) (by decide +kernel)
private theorem v3156 : ¬P 541234607563144 3444836470848 :=
  win 1108101562368 (j 38 (j 12 (j 6 (j 16 (j 41 (j 37 (j 45 (j 22 (j 28 (r v3094) z) (j 28 z (r v3095))) z) z) (j 22 (j 28 (j 37 (j 45 z (r v3096)) (j 45 (r v3097) (r v3098))) z) (j 28 z (j 37 (j 45 z (r v3099)) (j 45 (r v3100) (r v3101)))))) z) z) (j 22 (j 16 (j 28 (j 41 (j 37 (j 45 (j 6 (r v3102) (r v3103)) z) z) (j 6 (j 37 (j 45 z (r v3104)) (j 45 (r v3105) (r v3106))) (j 37 (j 45 z (r v3107)) (j 45 (r v3108) (r v3111))))) z) z) (j 41 (j 37 (j 45 (j 6 (j 16 (j 28 z (r v3112)) (j 28 (r v3113) (r v3114))) (j 16 (j 28 z (r v3115)) (j 28 (r v3116) (r v3117)))) z) z) (j 6 (j 16 (j 28 z (j 37 (j 45 z (r v3118)) (j 45 (r v3119) (r v3120)))) (j 28 (j 37 (j 45 z (r v3121)) (j 45 (r v3122) (r v3123))) (j 37 (j 45 z (r v3124)) (j 45 (r v3125) (r v3126))))) (j 16 (j 28 z (j 37 (j 45 z (r v3127)) (j 45 (r v3128) (r v3129)))) (j 28 (j 37 (j 45 z (r v3130)) (j 45 (r v3131) (r v3132))) (j 37 (j 45 z (r v3133)) (j 45 (r v3134) (r v3135))))))))) (j 45 (j 12 (j 6 (j 16 (j 22 (j 28 (j 37 (j 41 (r v3136) z) (j 41 z (r v3137))) z) (j 28 z (j 37 (j 41 (r v3138) z) (j 41 z (r v3139))))) z) z) (j 22 (j 16 (j 28 (j 6 (j 37 (j 41 (r v3140) z) (j 41 z (r v3141))) (j 37 (j 41 (r v3142) z) (j 41 z (r v3143)))) z) z) (j 6 (j 16 (j 28 z (j 37 (j 41 (r v3144) z) (j 41 z (r v3145)))) (j 28 (j 37 (j 41 (r v3146) z) (j 41 z (r v3147))) (j 37 (j 41 (r v3148) z) (j 41 z (r v3149))))) (j 16 (j 28 z (j 37 (j 41 (r v3150) z) (j 41 z (r v3151)))) (j 28 (j 37 (j 41 (r v3152) z) (j 41 z (r v3153))) (j 37 (j 41 (r v3154) z) (j 41 z (r v3155)))))))) o)) (by decide +kernel)
private theorem v3157 : ¬P 466192930439432 76141188751488 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v3158 : ¬P 466467808346376 76012339732608 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v3159 : ¬P 466192938828040 76141452992640 :=
  win 272629760 (j 23 z o) (by decide +kernel)
private theorem v3160 : ¬P 466467816734984 76012603973760 :=
  win 272629760 (j 23 z o) (by decide +kernel)
private theorem v3161 : ¬P 466192930447624 76141188747392 :=
  win 8519808 (j 8 z (j 18 z o)) (by decide +kernel)
private theorem v3162 : ¬P 466467808354568 76012339728512 :=
  win 8519808 (j 8 z (j 18 z o)) (by decide +kernel)
private theorem v3163 : ¬P 466192930447752 76141188747328 :=
  win 4672924418048 (j 43 z (j 47 z o)) (by decide +kernel)
private theorem v3164 : ¬P 316934226706696 221147866079360 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v3165 : ¬P 316934226706824 221147866083392 :=
  win 8192 (j 8 z o) (by decide +kernel)
private theorem v3166 : ¬P 466467808354696 76012339728448 :=
  win 8519680 (j 18 (j 46 z (j 40 z (j 42 (j 33 z (j 37 z (j 6 (j 12 (r v3164) z) (j 12 z (r v3165))))) (j 6 (j 12 (j 33 (j 37 (r v2841) z) (j 37 z (r v2845))) z) (j 12 z (j 33 (j 37 (r v2843) z) (j 37 z (r v2846)))))))) o) (by decide +kernel)
private theorem v3167 : ¬P 466192938836232 76141452988544 :=
  win 272633856 (j 13 z (j 23 z o)) (by decide +kernel)
private theorem v3168 : ¬P 466467816743176 76012603969664 :=
  win 272633856 (j 13 z (j 23 z o)) (by decide +kernel)
private theorem v3169 : ¬P 466192930578696 76141192876160 :=
  win 4263936 (j 13 z (j 17 z o)) (by decide +kernel)
private theorem v3170 : ¬P 466467808485640 76012343857280 :=
  win 4263936 (j 13 z (j 17 z o)) (by decide +kernel)
private theorem v3171 : ¬P 466192938967304 76141452923008 :=
  win 272699392 (j 13 z (j 17 z (j 23 z o))) (by decide +kernel)
private theorem v3172 : ¬P 466467816874248 76012603904128 :=
  win 272699392 (j 13 z (j 17 z (j 23 z o))) (by decide +kernel)
private theorem v3173 : ¬P 466192938836360 76141452988480 :=
  win 131072 (j 18 z o) (by decide +kernel)
private theorem v3174 : ¬P 466467816743304 76012603969600 :=
  win 131072 (j 18 z o) (by decide +kernel)
private theorem v3175 : ¬P 466192930578824 76141192876096 :=
  win 8388608 (j 18 z o) (by decide +kernel)
private theorem v3176 : ¬P 466467808485768 76012343857216 :=
  win 8388608 (j 18 z o) (by decide +kernel)
private theorem v3177 : ¬P 466192938967432 76141452922944 :=
  win 4672924418048 (j 43 z (j 47 z o)) (by decide +kernel)
private theorem v3178 : ¬P 466467816874376 76012603904064 :=
  win 4398046511104 (j 43 z (j 47 z o)) (by decide +kernel)
private theorem v3179 : ¬P 543433630818696 1314532692032 :=
  win 68719476736 (j 41 (j 40 z (j 12 (j 6 (j 16 (j 22 (j 28 (j 33 (j 37 (r v3157) z) (j 37 z (r v3158))) z) (j 28 z (j 33 (j 37 (r v3159) z) (j 37 z (r v3160))))) z) z) (j 22 (j 16 (j 28 (j 6 (j 33 (j 37 (r v3161) z) (j 37 z (r v3162))) (j 33 (j 37 (r v3163) z) (j 37 z (r v3166)))) z) z) (j 6 (j 16 (j 28 z (j 33 (j 37 (r v3167) z) (j 37 z (r v3168)))) (j 28 (j 33 (j 37 (r v3169) z) (j 37 z (r v3170))) (j 33 (j 37 (r v3171) z) (j 37 z (r v3172))))) (j 16 (j 28 z (j 33 (j 37 (r v3173) z) (j 37 z (r v3174)))) (j 28 (j 33 (j 37 (r v3175) z) (j 37 z (r v3176))) (j 33 (j 37 (r v3177) z) (j 37 z (r v3178))))))))) o) (by decide +kernel)
private theorem v3180 : ¬P 543584223109512 1170517069888 :=
  win 2281701376 (j 28 (j 12 (j 6 (j 16 (j 22 (j 36 (j 32 (j 40 (r v2817) (r v2818)) z) (j 40 (j 32 z (r v2819)) (j 32 (r v2820) (r v2821)))) z) z) z) (j 36 (j 32 (j 6 (j 16 (j 22 (j 40 (r v2822) (r v2823)) z) (j 22 z (j 40 (r v2824) (r v2825)))) (j 16 (j 22 (j 40 (r v2840) (r v2851)) z) (j 22 z (j 40 (r v2852) (r v2853))))) z) (j 40 (j 32 z (j 6 (j 16 (j 22 (r v2854) z) (j 22 z (r v2855))) (j 16 (j 22 (r v2860) z) (j 22 z (r v2861))))) (j 6 (j 16 (j 22 (j 32 (r v2862) (r v2863)) z) (j 22 z (j 32 (r v2864) (r v2865)))) (j 16 (j 22 (j 32 (r v2872) (r v2881)) z) (j 22 z (j 32 (r v2882) (r v2883)))))))) (j 32 (j 22 z (j 12 (j 6 (j 16 (j 40 (j 36 (r v3038) z) (j 36 (r v3039) (r v3040))) z) z) (j 40 (j 36 (j 6 (j 16 (r v3041) (r v3042)) (j 16 (r v3043) (r v3087))) z) (j 6 (j 16 (j 36 (r v3088) (r v3089)) (j 36 (r v3090) (r v3091))) (j 16 (j 36 (r v3092) (r v3093)) (j 36 (r v3156) (r v3179))))))) o)) (by decide +kernel)
private theorem v3181 : ¬P 506050495381768 37529566978176 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v3182 : ¬P 506050503770376 37529562783872 :=
  win 134357120 (j 8 z (j 18 z (j 28 z o))) (by decide +kernel)
private theorem v3183 : ¬P 541234867470600 3444706517120 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v3184 : ¬P 543433890726152 1314402738304 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v3185 : ¬P 541234875859208 3444702322816 :=
  win 134357120 (j 8 z (j 18 z (j 28 z o))) (by decide +kernel)
private theorem v3186 : ¬P 543433899114760 1314398544000 :=
  win 134357120 (j 8 z (j 18 z (j 28 z o))) (by decide +kernel)
private theorem v3187 : ¬P 506050495389960 37529566974080 :=
  win 4096 (j 13 z o) (by decide +kernel)
private theorem v3188 : ¬P 431008826523912 75050401144960 :=
  win 75041668604032 (j 8 z (j 43 z (j 47 z o))) (by decide +kernel)
private theorem v3189 : ¬P 501377570701576 42065052311680 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v3190 : ¬P 431008826524040 75050401148992 :=
  win 75041668595712 (j 43 z (j 47 z o)) (by decide +kernel)
private theorem v3191 : ¬P 501377570701704 42065052315712 :=
  win 8192 (j 8 z o) (by decide +kernel)
private theorem v3192 : ¬P 431283704430856 74912962191488 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v3193 : ¬P 431283704430984 74912962195520 :=
  win 8192 (j 8 z o) (by decide +kernel)
private theorem v3194 : ¬P 435681750941960 72713938935936 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v3195 : ¬P 435681750942088 72713938939968 :=
  win 8192 (j 8 z o) (by decide +kernel)
private theorem v3196 : ¬P 506050495390088 37529566974016 :=
  win 131072 (j 18 (j 33 z (j 23 z (j 27 z (j 37 (j 6 (j 12 (j 41 (j 45 (r v3188) z) (j 45 z (r v3189))) z) (j 12 z (j 41 (j 45 (r v3190) z) (j 45 z (r v3191))))) (j 41 (j 45 (j 6 (j 12 (r v3192) z) (j 12 z (r v3193))) z) (j 6 (j 12 (j 45 (r v3194) (r v2731)) z) (j 12 z (j 45 (r v3195) (r v2732))))))))) o) (by decide +kernel)
private theorem v3197 : ¬P 541234867478792 3444706513024 :=
  win 4096 (j 13 z o) (by decide +kernel)
private theorem v3198 : ¬P 543433890734344 1314402734208 :=
  win 4096 (j 13 z o) (by decide +kernel)
private theorem v3199 : ¬P 466193198612744 76149912772736 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v3200 : ¬P 536561942790408 7980191850624 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v3201 : ¬P 466193198612872 76149912776768 :=
  win 8192 (j 8 z o) (by decide +kernel)
private theorem v3202 : ¬P 536561942790536 7980191854656 :=
  win 2199023255552 (j 46 z o) (by decide +kernel)
private theorem v3203 : ¬P 466468076519688 76012473819264 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v3204 : ¬P 466468076519816 76012473823296 :=
  win 8192 (j 8 z o) (by decide +kernel)
private theorem v3205 : ¬P 541234867478920 3444706512960 :=
  win 131072 (j 18 (j 33 z (j 23 z (j 27 z (j 37 (j 6 (j 12 (j 41 (j 40 z (r v3199)) (j 40 (r v3189) (r v3200))) z) (j 12 z (j 41 (j 40 z (r v3201)) (j 40 (r v3191) (r v3202))))) (j 41 (j 40 z (j 6 (j 12 (r v3203) z) (j 12 z (r v3204)))) (j 6 (j 12 (j 40 (r v2731) (r v2733)) z) (j 12 z (j 40 (r v2732) (r v2735))))))))) o) (by decide +kernel)
private theorem v3206 : ¬P 538760966045960 5849888071808 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v3207 : ¬P 538760966046088 5849888075840 :=
  win 8192 (j 8 z o) (by decide +kernel)
private theorem v3208 : ¬P 543433890734472 1314402734144 :=
  win 131072 (j 18 (j 33 z (j 23 z (j 27 z (j 37 (j 40 (j 36 (j 6 (j 12 (r v3189) z) (j 12 z (r v3191))) z) (j 6 (j 12 (j 36 (r v3200) (r v3206)) z) (j 12 z (j 36 (r v3202) (r v3207))))) (j 40 (j 36 (j 6 (j 12 (r v2731) z) (j 12 z (r v2732))) z) (j 6 (j 12 (j 36 (r v2733) (r v2734)) z) (j 12 z (j 36 (r v2735) (r v2736))))))))) o) (by decide +kernel)
private theorem v3209 : ¬P 506050503778568 37529562779776 :=
  win 4194304 (j 23 z o) (by decide +kernel)
private theorem v3210 : ¬P 506050503909640 37529562714240 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v3211 : ¬P 506050503778696 37529562779712 :=
  win 4194304 (j 23 z o) (by decide +kernel)
private theorem v3212 : ¬P 501377302528264 42056328290432 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v3213 : ¬P 431283436257544 74912828104832 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v3214 : ¬P 505775349039368 37795720732800 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v3215 : ¬P 435681482768648 72713804849280 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v3216 : ¬P 501377302536456 42056328286336 :=
  win 8519808 (j 8 z (j 18 z o)) (by decide +kernel)
private theorem v3217 : ¬P 501377302667528 42056332415104 :=
  win 4263936 (j 13 z (j 17 z o)) (by decide +kernel)
private theorem v3218 : ¬P 501377302536584 42056328286272 :=
  win 4672924418048 (j 47 z (j 43 z o)) (by decide +kernel)
private theorem v3219 : ¬P 501377302667656 42056332415040 :=
  win 8388608 (j 18 z o) (by decide +kernel)
private theorem v3220 : ¬P 431283436265736 74912828100736 :=
  win 8519808 (j 8 z (j 18 z o)) (by decide +kernel)
private theorem v3221 : ¬P 431283436396808 74912832229504 :=
  win 4263936 (j 13 z (j 17 z o)) (by decide +kernel)
private theorem v3222 : ¬P 431283436265864 74912828100672 :=
  win 74766790688768 (j 43 z (j 47 z o)) (by decide +kernel)
private theorem v3223 : ¬P 431283436396936 74912832229440 :=
  win 8388608 (j 18 z o) (by decide +kernel)
private theorem v3224 : ¬P 505775349047560 37795720728704 :=
  win 8519808 (j 8 z (j 18 z o)) (by decide +kernel)
private theorem v3225 : ¬P 435681482776840 72713804845184 :=
  win 8519808 (j 8 z (j 18 z o)) (by decide +kernel)
private theorem v3226 : ¬P 505775349178632 37795724857472 :=
  win 4263936 (j 13 z (j 17 z o)) (by decide +kernel)
private theorem v3227 : ¬P 435681482907912 72713808973952 :=
  win 4263936 (j 13 z (j 17 z o)) (by decide +kernel)
private theorem v3228 : ¬P 422212465066248 83562883719296 :=
  win 74766790688768 (j 47 z o) (by decide +kernel)
private theorem v3229 : ¬P 422212465066376 83562883723328 :=
  win 74766790688768 (j 47 z o) (by decide +kernel)
private theorem v3230 : ¬P 492581209243912 50577534886016 :=
  win 46179488374912 (j 8 z (j 48 z (j 46 z o))) (by decide +kernel)
private theorem v3231 : ¬P 426610511577352 81501299417216 :=
  win 11132555239552 (j 8 z (j 42 z (j 48 z o))) (by decide +kernel)
private theorem v3232 : ¬P 496979255755016 46316927328384 :=
  win 46316927328384 (j 8 z (j 42 z (j 48 z (j 46 z o)))) (by decide +kernel)
private theorem v3233 : ¬P 492581209244040 50577534890048 :=
  win 46179488366592 (j 48 z (j 46 z o)) (by decide +kernel)
private theorem v3234 : ¬P 426610511577480 81501299421248 :=
  win 11132555231232 (j 42 z (j 48 z o)) (by decide +kernel)
private theorem v3235 : ¬P 496979255755144 46316927332416 :=
  win 46316927320064 (j 42 z (j 48 z (j 46 z o))) (by decide +kernel)
private theorem v3236 : ¬P 505775349047688 37795720728640 :=
  win 8519680 (j 18 (j 41 (j 37 (j 45 (j 6 (j 12 (j 38 (r v3228) (r v2826)) z) (j 12 z (j 38 (r v3229) (r v2828)))) z) z) (j 6 (j 12 (j 38 (j 37 (j 45 z (r v3230)) (j 45 (r v3231) (r v3232))) (j 37 (j 45 z (r v2827)) (j 45 (r v2832) (r v2833)))) z) (j 12 z (j 38 (j 37 (j 45 z (r v3233)) (j 45 (r v3234) (r v3235))) (j 37 (j 45 z (r v2829)) (j 45 (r v2836) (r v2837))))))) o) (by decide +kernel)
private theorem v3237 : ¬P 290271069733128 145410412781696 :=
  win 4672924418048 (j 43 z o) (by decide +kernel)
private theorem v3238 : ¬P 290271069733256 145410412785728 :=
  win 4672924418048 (j 43 z o) (by decide +kernel)
private theorem v3239 : ¬P 294669116244232 143348828479616 :=
  win 143073950572672 (j 8 z (j 42 z (j 48 z o))) (by decide +kernel)
private theorem v3240 : ¬P 290545947640072 145281563762816 :=
  win 140883517251712 (j 8 z (j 38 z (j 48 z o))) (by decide +kernel)
private theorem v3241 : ¬P 294943994151176 143082540507264 :=
  win 143082540507264 (j 8 z (j 38 z (j 42 z (j 48 z o)))) (by decide +kernel)
private theorem v3242 : ¬P 294669116244360 143348828483648 :=
  win 143073950564352 (j 42 z (j 48 z o)) (by decide +kernel)
private theorem v3243 : ¬P 290545947640200 145281563766848 :=
  win 140883517243392 (j 38 z (j 48 z o)) (by decide +kernel)
private theorem v3244 : ¬P 294943994151304 143082540511296 :=
  win 143082540498944 (j 38 z (j 42 z (j 48 z o))) (by decide +kernel)
private theorem v3245 : ¬P 435681482776968 72713804845120 :=
  win 8519680 (j 18 (j 37 (j 33 (j 41 (j 6 (j 12 (j 46 (r v3237) (r v2826)) z) (j 12 z (j 46 (r v3238) (r v2828)))) z) z) (j 6 (j 12 (j 33 (j 41 z (j 46 (r v3239) (r v2832))) (j 41 (j 46 (r v3240) (r v2830)) (j 46 (r v3241) (r v2834)))) z) (j 12 z (j 33 (j 41 z (j 46 (r v3242) (r v2836))) (j 41 (j 46 (r v3243) (r v2831)) (j 46 (r v3244) (r v2838))))))) o) (by decide +kernel)
private theorem v3246 : ¬P 505775349178760 37795724857408 :=
  win 8388608 (j 18 z o) (by decide +kernel)
private theorem v3247 : ¬P 435681482908040 72713808973888 :=
  win 8388608 (j 18 z o) (by decide +kernel)
private theorem v3248 : ¬P 506050503909768 37529562714176 :=
  win 134217728 (j 28 (j 12 (j 6 (j 16 (j 22 (j 37 (j 33 (j 41 (j 45 (r v3136) z) (j 45 z (r v3212))) z) (j 41 (j 33 z (j 45 (r v3213) z)) (j 33 (j 45 (r v3137) (r v3214)) (j 45 (r v3215) (r v2817))))) z) z) z) (j 37 (j 33 (j 6 (j 16 (j 22 (j 41 (j 45 (r v3140) z) (j 45 z (r v3216))) z) (j 22 z (j 41 (j 45 (r v3146) z) (j 45 z (r v3217))))) (j 16 (j 22 (j 41 (j 45 (r v3142) z) (j 45 z (r v3218))) z) (j 22 z (j 41 (j 45 (r v3152) z) (j 45 z (r v3219)))))) z) (j 41 (j 33 z (j 45 (j 6 (j 16 (j 22 (r v3220) z) (j 22 z (r v3221))) (j 16 (j 22 (r v3222) z) (j 22 z (r v3223)))) z)) (j 6 (j 16 (j 22 (j 33 (j 45 (r v3141) (r v3224)) (j 45 (r v3225) (r v2822))) z) (j 22 z (j 33 (j 45 (r v3147) (r v3226)) (j 45 (r v3227) (r v2824))))) (j 16 (j 22 (j 33 (j 45 (r v3143) (r v3236)) (j 45 (r v3245) (r v2840))) z) (j 22 z (j 33 (j 45 (r v3153) (r v3246)) (j 45 (r v3247) (r v2852))))))))) o) (by decide +kernel)
private theorem v3249 : ¬P 541234875867400 3444702318720 :=
  win 4194304 (j 23 z o) (by decide +kernel)
private theorem v3250 : ¬P 543433899122952 1314398539904 :=
  win 4194304 (j 23 z o) (by decide +kernel)
private theorem v3251 : ¬P 541234875998472 3444702253184 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v3252 : ¬P 543433899254024 1314398474368 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v3253 : ¬P 541234875867528 3444702318656 :=
  win 4194304 (j 23 z o) (by decide +kernel)
private theorem v3254 : ¬P 543433899123080 1314398539840 :=
  win 4194304 (j 23 z o) (by decide +kernel)
private theorem v3255 : ¬P 541234875998600 3444702253120 :=
  win 1108235780096 (j 28 (j 12 (j 6 (j 16 (j 22 (j 41 (j 37 (j 45 (j 38 (r v3094) (r v3136)) z) z) (j 38 (j 37 (j 45 z (r v3096)) (j 45 (r v3097) (r v3098))) (j 37 (j 45 z (r v3212)) (j 45 (r v3137) (r v3214))))) z) z) z) (j 41 (j 37 (j 45 (j 6 (j 16 (j 22 (j 38 (r v3102) (r v3140)) z) (j 22 z (j 38 (r v3113) (r v3146)))) (j 16 (j 22 (j 38 (r v3103) (r v3142)) z) (j 22 z (j 38 (r v3116) (r v3152))))) z) z) (j 6 (j 16 (j 22 (j 38 (j 37 (j 45 z (r v3104)) (j 45 (r v3105) (r v3106))) (j 37 (j 45 z (r v3216)) (j 45 (r v3141) (r v3224)))) z) (j 22 z (j 38 (j 37 (j 45 z (r v3121)) (j 45 (r v3122) (r v3123))) (j 37 (j 45 z (r v3217)) (j 45 (r v3147) (r v3226)))))) (j 16 (j 22 (j 38 (j 37 (j 45 z (r v3107)) (j 45 (r v3108) (r v3111))) (j 37 (j 45 z (r v3218)) (j 45 (r v3143) (r v3236)))) z) (j 22 z (j 38 (j 37 (j 45 z (r v3130)) (j 45 (r v3131) (r v3132))) (j 37 (j 45 z (r v3219)) (j 45 (r v3153) (r v3246))))))))) (j 38 (j 22 z (j 12 (j 6 (j 16 (j 41 (j 37 (j 45 (r v3095) z) z) (j 37 (j 45 z (r v3099)) (j 45 (r v3100) (r v3101)))) z) z) (j 41 (j 37 (j 45 (j 6 (j 16 (r v3112) (r v3114)) (j 16 (r v3115) (r v3117))) z) z) (j 6 (j 16 (j 37 (j 45 z (r v3118)) (j 45 (r v3119) (r v3120))) (j 37 (j 45 z (r v3124)) (j 45 (r v3125) (r v3126)))) (j 16 (j 37 (j 45 z (r v3127)) (j 45 (r v3128) (r v3129))) (j 37 (j 45 z (r v3133)) (j 45 (r v3134) (r v3135)))))))) (j 45 (j 22 z (j 12 (j 6 (j 16 (j 37 (j 41 (r v3138) z) (j 41 z (r v3139))) z) z) (j 6 (j 16 (j 37 (j 41 (r v3144) z) (j 41 z (r v3145))) (j 37 (j 41 (r v3148) z) (j 41 z (r v3149)))) (j 16 (j 37 (j 41 (r v3150) z) (j 41 z (r v3151))) (j 37 (j 41 (r v3154) z) (j 41 z (r v3155))))))) o))) (by decide +kernel)
private theorem v3256 : ¬P 543433899254152 1314398474304 :=
  win 1176955256832 (j 41 (j 37 (j 45 (j 12 (j 6 (j 16 (j 22 (j 28 (j 38 (r v3094) (r v3136)) z) (j 28 z (j 38 (r v3095) (r v3138)))) z) z) (j 22 (j 16 (j 28 (j 6 (j 38 (r v3102) (r v3140)) (j 38 (r v3103) (r v3142))) z) z) (j 6 (j 16 (j 28 z (j 38 (r v3112) (r v3144))) (j 28 (j 38 (r v3113) (r v3146)) (j 38 (r v3114) (r v3148)))) (j 16 (j 28 z (j 38 (r v3115) (r v3150))) (j 28 (j 38 (r v3116) (r v3152)) (j 38 (r v3117) (r v3154))))))) z) z) (j 28 (j 12 (j 6 (j 16 (j 22 (j 38 (j 37 (j 45 z (r v3096)) (j 45 (r v3097) (r v3098))) (j 37 (j 45 z (r v3212)) (j 45 (r v3137) (r v3214)))) z) z) z) (j 6 (j 16 (j 22 (j 38 (j 37 (j 45 z (r v3104)) (j 45 (r v3105) (r v3106))) (j 37 (j 45 z (r v3216)) (j 45 (r v3141) (r v3224)))) z) (j 22 z (j 38 (j 37 (j 45 z (r v3121)) (j 45 (r v3122) (r v3123))) (j 37 (j 45 z (r v3217)) (j 45 (r v3147) (r v3226)))))) (j 16 (j 22 (j 38 (j 37 (j 45 z (r v3107)) (j 45 (r v3108) (r v3111))) (j 37 (j 45 z (r v3218)) (j 45 (r v3143) (r v3236)))) z) (j 22 z (j 38 (j 37 (j 45 z (r v3130)) (j 45 (r v3131) (r v3132))) (j 37 (j 45 z (r v3219)) (j 45 (r v3153) (r v3246)))))))) (j 38 (j 22 z (j 12 (j 6 (j 16 (j 37 (j 45 z (r v3099)) (j 45 (r v3100) (r v3101))) z) z) (j 6 (j 16 (j 37 (j 45 z (r v3118)) (j 45 (r v3119) (r v3120))) (j 37 (j 45 z (r v3124)) (j 45 (r v3125) (r v3126)))) (j 16 (j 37 (j 45 z (r v3127)) (j 45 (r v3128) (r v3129))) (j 37 (j 45 z (r v3133)) (j 45 (r v3134) (r v3135))))))) (j 45 (j 22 z (j 37 z (j 12 (j 6 (j 16 (r v3139) z) z) (j 6 (j 16 (r v3145) (r v3149)) (j 16 (r v3151) (r v3155)))))) o)))) (by decide +kernel)
private theorem v3257 : ¬P 543584357327240 1170449961024 :=
  win 2147483648 (j 32 (j 26 (j 12 (j 6 (j 16 (j 40 (j 36 (j 22 (r v3181) (r v3182)) z) (j 22 (j 36 (r v3183) (r v3184)) (j 36 (r v3185) (r v3186)))) z) z) (j 22 (j 16 (j 40 (j 36 (j 6 (r v3187) (r v3196)) z) (j 6 (j 36 (r v3197) (r v3198)) (j 36 (r v3205) (r v3208)))) z) (j 40 (j 36 (j 6 (j 16 (r v3209) (r v3210)) (j 16 (r v3211) (r v3248))) z) (j 6 (j 16 (j 36 (r v3249) (r v3250)) (j 36 (r v3251) (r v3252))) (j 16 (j 36 (r v3253) (r v3254)) (j 36 (r v3255) (r v3256))))))) z) o) (by decide +kernel)
private theorem v3258 : ¬P 544752454082824 36645769344 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v3259 : ¬P 544752588300552 36578660480 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v3260 : ¬P 544752454213896 36645703808 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v3261 : ¬P 544752588431624 36578594944 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v3262 : ¬P 544752454082952 36645769280 :=
  win 131072 (j 18 (j 27 z (j 22 (j 31 (j 6 (j 12 (j 35 (r v2750) (r v2763)) z) (j 12 z (j 35 (r v2752) (r v2765)))) (j 35 (j 6 (j 12 (r v2781) z) (j 12 z (r v2783))) (j 6 (j 12 (r v2789) z) (j 12 z (r v2791))))) z)) o) (by decide +kernel)
private theorem v3263 : ¬P 544752579641608 36586922112 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v3264 : ¬P 544752579641736 36586926144 :=
  win 8192 (j 8 z o) (by decide +kernel)
private theorem v3265 : ¬P 544752588300680 36578660416 :=
  win 131072 (j 18 (j 31 (j 6 (j 12 (j 22 (j 26 (j 35 (r v2750) (r v2763)) z) (j 26 z (j 35 (r v2809) (r v2814)))) z) (j 12 z (j 22 (j 26 (j 35 (r v2752) (r v2765)) z) (j 26 z (j 35 (r v2810) (r v2815)))))) (j 35 (j 6 (j 12 (j 22 (j 26 (r v2781) z) (j 26 z (r v3035))) z) (j 12 z (j 22 (j 26 (r v2783) z) (j 26 z (r v3036))))) (j 6 (j 12 (j 22 (j 26 (r v2789) z) (j 26 z (r v3263))) z) (j 12 z (j 22 (j 26 (r v2791) z) (j 26 z (r v3264))))))) o) (by decide +kernel)
private theorem v3266 : ¬P 544601853395208 182544638080 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v3267 : ¬P 544739292348680 49400651904 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v3268 : ¬P 544601853403400 182544633984 :=
  win 8519808 (j 8 z (j 18 z o)) (by decide +kernel)
private theorem v3269 : ¬P 544739292356872 49400647808 :=
  win 8519808 (j 8 z (j 18 z o)) (by decide +kernel)
private theorem v3270 : ¬P 544601853534472 182548762752 :=
  win 4263936 (j 13 z (j 17 z o)) (by decide +kernel)
private theorem v3271 : ¬P 544739292487944 49404776576 :=
  win 4263936 (j 13 z (j 17 z o)) (by decide +kernel)
private theorem v3272 : ¬P 544326975226120 448824090752 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v3273 : ¬P 544601853133064 182536118400 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v3274 : ¬P 544326975226248 448824094784 :=
  win 8192 (j 8 z o) (by decide +kernel)
private theorem v3275 : ¬P 544601853133192 182536122432 :=
  win 8192 (j 8 z o) (by decide +kernel)
private theorem v3276 : ¬P 544601853403528 182544633920 :=
  win 8519680 (j 18 (j 37 (j 33 (j 31 (j 6 (j 12 (j 35 (r v2866) (r v2902)) z) (j 12 z (j 35 (r v2867) (r v2903)))) z) z) (j 35 (j 31 (j 6 (j 12 (j 33 (r v2868) (r v2869)) z) (j 12 z (j 33 (r v2870) (r v2871)))) z) (j 6 (j 12 (j 33 (j 31 (r v2904) (r v3272)) (j 31 (r v2905) (r v3273))) z) (j 12 z (j 33 (j 31 (r v2906) (r v3274)) (j 31 (r v2907) (r v3275))))))) o) (by decide +kernel)
private theorem v3277 : ¬P 544464414179592 315680104576 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v3278 : ¬P 544739292086536 49392132224 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v3279 : ¬P 544464414179720 315680108608 :=
  win 8192 (j 8 z o) (by decide +kernel)
private theorem v3280 : ¬P 544739292086664 49392136256 :=
  win 8192 (j 8 z o) (by decide +kernel)
private theorem v3281 : ¬P 544739292357000 49400647744 :=
  win 8519680 (j 18 (j 35 (j 31 (j 6 (j 12 (j 33 (j 32 (r v2868) (r v2877)) (j 32 (r v2869) (r v2878))) z) (j 12 z (j 33 (j 32 (r v2870) (r v2879)) (j 32 (r v2871) (r v2880))))) z) (j 6 (j 12 (j 33 (j 32 (j 31 (r v2904) (r v3272)) (j 31 (r v2909) (r v3277))) (j 32 (j 31 (r v2905) (r v3273)) (j 31 (r v2910) (r v3278)))) z) (j 12 z (j 33 (j 32 (j 31 (r v2906) (r v3274)) (j 31 (r v2911) (r v3279))) (j 32 (j 31 (r v2907) (r v3275)) (j 31 (r v2912) (r v3280))))))) o) (by decide +kernel)
private theorem v3282 : ¬P 544601853534600 182548762688 :=
  win 8388608 (j 18 z o) (by decide +kernel)
private theorem v3283 : ¬P 544739292488072 49404776512 :=
  win 8388608 (j 18 z o) (by decide +kernel)
private theorem v3284 : ¬P 544533142307080 249380872320 :=
  win 272629760 (j 23 z o) (by decide +kernel)
private theorem v3285 : ¬P 544601861783816 182808879232 :=
  win 272629760 (j 23 z o) (by decide +kernel)
private theorem v3286 : ¬P 544533142315272 249380868224 :=
  win 272633856 (j 13 z (j 23 z o)) (by decide +kernel)
private theorem v3287 : ¬P 544601861792008 182808875136 :=
  win 272633856 (j 13 z (j 23 z o)) (by decide +kernel)
private theorem v3288 : ¬P 544533142446344 249380802688 :=
  win 272699392 (j 13 z (j 17 z (j 23 z o))) (by decide +kernel)
private theorem v3289 : ¬P 544601861923080 182808809600 :=
  win 272699392 (j 13 z (j 17 z (j 23 z o))) (by decide +kernel)
private theorem v3290 : ¬P 544533142315400 249380868160 :=
  win 131072 (j 18 z o) (by decide +kernel)
private theorem v3291 : ¬P 544601861792136 182808875072 :=
  win 131072 (j 18 z o) (by decide +kernel)
private theorem v3292 : ¬P 544533142446472 249380802624 :=
  win 68719476736 (j 41 (j 35 (j 12 (j 6 (j 16 (j 22 (j 28 (j 33 (j 37 (r v3157) z) (j 37 z (r v3158))) z) (j 28 z (j 33 (j 37 (r v3159) z) (j 37 z (r v3160))))) z) z) (j 22 (j 16 (j 28 (j 6 (j 33 (j 37 (r v3161) z) (j 37 z (r v3162))) (j 33 (j 37 (r v3163) z) (j 37 z (r v3166)))) z) z) (j 6 (j 16 (j 28 z (j 33 (j 37 (r v3167) z) (j 37 z (r v3168)))) (j 28 (j 33 (j 37 (r v3169) z) (j 37 z (r v3170))) (j 33 (j 37 (r v3171) z) (j 37 z (r v3172))))) (j 16 (j 28 z (j 33 (j 37 (r v3173) z) (j 37 z (r v3174)))) (j 28 (j 33 (j 37 (r v3175) z) (j 37 z (r v3176))) (j 33 (j 37 (r v3177) z) (j 37 z (r v3178)))))))) z) o) (by decide +kernel)
private theorem v3293 : ¬P 387028093239560 152832124788864 :=
  win 1099511627776 (j 45 z o) (by decide +kernel)
private theorem v3294 : ¬P 388127604867336 151766972899456 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v3295 : ¬P 387028101628168 152832389030016 :=
  win 272629760 (j 23 z o) (by decide +kernel)
private theorem v3296 : ¬P 388127613255944 151767237140608 :=
  win 272629760 (j 23 z o) (by decide +kernel)
private theorem v3297 : ¬P 387028093247752 152832124784768 :=
  win 8519808 (j 8 z (j 18 z o)) (by decide +kernel)
private theorem v3298 : ¬P 388127604875528 151766972895360 :=
  win 8519808 (j 8 z (j 18 z o)) (by decide +kernel)
private theorem v3299 : ¬P 387028093247880 152832124784704 :=
  win 1099511627776 (j 45 z o) (by decide +kernel)
private theorem v3300 : ¬P 388127604875656 151766972895296 :=
  win 2233382993920 (j 40 z (j 46 z o)) (by decide +kernel)
private theorem v3301 : ¬P 387028101636360 152832389025920 :=
  win 272633856 (j 13 z (j 23 z o)) (by decide +kernel)
private theorem v3302 : ¬P 388127613264136 151767237136512 :=
  win 272633856 (j 13 z (j 23 z o)) (by decide +kernel)
private theorem v3303 : ¬P 387028093378824 152832128913536 :=
  win 4263936 (j 13 z (j 17 z o)) (by decide +kernel)
private theorem v3304 : ¬P 388127605006600 151766977024128 :=
  win 4263936 (j 13 z (j 17 z o)) (by decide +kernel)
private theorem v3305 : ¬P 387028101767432 152832388960384 :=
  win 272699392 (j 13 z (j 17 z (j 23 z o))) (by decide +kernel)
private theorem v3306 : ¬P 388127613395208 151767237070976 :=
  win 272699392 (j 13 z (j 17 z (j 23 z o))) (by decide +kernel)
private theorem v3307 : ¬P 387028101636488 152832389025856 :=
  win 1099511627776 (j 45 z o) (by decide +kernel)
private theorem v3308 : ¬P 388127613264264 151767237136448 :=
  win 131072 (j 18 z o) (by decide +kernel)
private theorem v3309 : ¬P 387028093378952 152832128913472 :=
  win 1099511627776 (j 45 z o) (by decide +kernel)
private theorem v3310 : ¬P 388127605006728 151766977024064 :=
  win 8388608 (j 18 z o) (by decide +kernel)
private theorem v3311 : ¬P 387028101767560 152832388960320 :=
  win 1099511627776 (j 45 z o) (by decide +kernel)
private theorem v3312 : ¬P 388127613395336 151767237070912 :=
  win 2233382993920 (j 40 z (j 46 z o)) (by decide +kernel)
private theorem v3313 : ¬P 527765581594888 16492682944640 :=
  win 2199023255552 (j 46 z o) (by decide +kernel)
private theorem v3314 : ¬P 528865093222664 15427531055232 :=
  win 4398046511104 (j 47 z o) (by decide +kernel)
private theorem v3315 : ¬P 529964604850440 14362379165824 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v3316 : ¬P 531064116478216 13297227276416 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v3317 : ¬P 527765589983496 16492947185792 :=
  win 272629760 (j 23 z o) (by decide +kernel)
private theorem v3318 : ¬P 528865101611272 15427795296384 :=
  win 272629760 (j 23 z o) (by decide +kernel)
private theorem v3319 : ¬P 529964613239048 14362643406976 :=
  win 272629760 (j 23 z o) (by decide +kernel)
private theorem v3320 : ¬P 531064124866824 13297491517568 :=
  win 272629760 (j 23 z o) (by decide +kernel)
private theorem v3321 : ¬P 527765581603080 16492682940544 :=
  win 8519808 (j 8 z (j 18 z o)) (by decide +kernel)
private theorem v3322 : ¬P 528865093230856 15427531051136 :=
  win 8519808 (j 8 z (j 18 z o)) (by decide +kernel)
private theorem v3323 : ¬P 529964604858632 14362379161728 :=
  win 8519808 (j 8 z (j 18 z o)) (by decide +kernel)
private theorem v3324 : ¬P 531064116486408 13297227272320 :=
  win 8519808 (j 8 z (j 18 z o)) (by decide +kernel)
private theorem v3325 : ¬P 527765581603208 16492682940480 :=
  win 2199023255552 (j 46 z o) (by decide +kernel)
private theorem v3326 : ¬P 528865093230984 15427531051072 :=
  win 4398046511104 (j 47 z o) (by decide +kernel)
private theorem v3327 : ¬P 351843720888584 186916976730240 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v3328 : ¬P 351843720888712 186916976734272 :=
  win 8192 (j 8 z o) (by decide +kernel)
private theorem v3329 : ¬P 529964604858760 14362379161664 :=
  win 5566286135296 (j 47 z (j 41 z (j 45 z (j 18 (j 43 z (j 6 (j 12 (r v3327) z) (j 12 z (r v3328)))) o)))) (by decide +kernel)
private theorem v3330 : ¬P 387028092977416 152832116269184 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v3331 : ¬P 388127604605192 151766964379776 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v3332 : ¬P 387028092977544 152832116273216 :=
  win 1099511627776 (j 45 z o) (by decide +kernel)
private theorem v3333 : ¬P 388127604605320 151766964383808 :=
  win 8192 (j 8 z o) (by decide +kernel)
private theorem v3334 : ¬P 246290604622088 289171558113408 :=
  win 286972534857856 (j 8 z (j 47 z (j 45 z o))) (by decide +kernel)
private theorem v3335 : ¬P 527765581332744 16492674424960 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v3336 : ¬P 247390116249864 288106406224000 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v3337 : ¬P 528865092960520 15427522535552 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v3338 : ¬P 248489627877640 287041254334592 :=
  win 287041254334592 (j 8 z (j 41 z (j 47 z (j 45 z o)))) (by decide +kernel)
private theorem v3339 : ¬P 529964604588296 14362370646144 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v3340 : ¬P 249589139505416 285976102445184 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v3341 : ¬P 531064116216072 13297218756736 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v3342 : ¬P 246290604622216 289171558117440 :=
  win 286972534849536 (j 47 z (j 45 z o)) (by decide +kernel)
private theorem v3343 : ¬P 527765581332872 16492674428992 :=
  win 2199023255552 (j 46 z o) (by decide +kernel)
private theorem v3344 : ¬P 247390116249992 288106406228032 :=
  win 8192 (j 8 z o) (by decide +kernel)
private theorem v3345 : ¬P 528865092960648 15427522539584 :=
  win 4398046511104 (j 47 z o) (by decide +kernel)
private theorem v3346 : ¬P 248489627877768 287041254338624 :=
  win 287041254326272 (j 41 z (j 47 z (j 45 z o))) (by decide +kernel)
private theorem v3347 : ¬P 529964604588424 14362370650176 :=
  win 8192 (j 8 z o) (by decide +kernel)
private theorem v3348 : ¬P 249589139505544 285976102449216 :=
  win 8192 (j 8 z o) (by decide +kernel)
private theorem v3349 : ¬P 531064116216200 13297218760768 :=
  win 8192 (j 8 z o) (by decide +kernel)
private theorem v3350 : ¬P 531064116486536 13297227272256 :=
  win 8519680 (j 18 (j 42 (j 43 z (j 36 (j 6 (j 12 (j 35 (r v3330) (r v3331)) z) (j 12 z (j 35 (r v3332) (r v3333)))) z)) (j 6 (j 12 (j 36 (j 35 (j 43 (r v3334) (r v3335)) (j 43 (r v3336) (r v3337))) (j 35 (j 43 (r v3338) (r v3339)) (j 43 (r v3340) (r v3341)))) z) (j 12 z (j 36 (j 35 (j 43 (r v3342) (r v3343)) (j 43 (r v3344) (r v3345))) (j 35 (j 43 (r v3346) (r v3347)) (j 43 (r v3348) (r v3349))))))) o) (by decide +kernel)
private theorem v3351 : ¬P 527765589991688 16492947181696 :=
  win 272633856 (j 13 z (j 23 z o)) (by decide +kernel)
private theorem v3352 : ¬P 528865101619464 15427795292288 :=
  win 272633856 (j 13 z (j 23 z o)) (by decide +kernel)
private theorem v3353 : ¬P 529964613247240 14362643402880 :=
  win 272633856 (j 13 z (j 23 z o)) (by decide +kernel)
private theorem v3354 : ¬P 531064124875016 13297491513472 :=
  win 272633856 (j 13 z (j 23 z o)) (by decide +kernel)
private theorem v3355 : ¬P 527765581734152 16492687069312 :=
  win 4263936 (j 13 z (j 17 z o)) (by decide +kernel)
private theorem v3356 : ¬P 528865093361928 15427535179904 :=
  win 4263936 (j 13 z (j 17 z o)) (by decide +kernel)
private theorem v3357 : ¬P 529964604989704 14362383290496 :=
  win 4263936 (j 13 z (j 17 z o)) (by decide +kernel)
private theorem v3358 : ¬P 531064116617480 13297231401088 :=
  win 4263936 (j 13 z (j 17 z o)) (by decide +kernel)
private theorem v3359 : ¬P 527765590122760 16492947116160 :=
  win 272699392 (j 13 z (j 17 z (j 23 z o))) (by decide +kernel)
private theorem v3360 : ¬P 528865101750536 15427795226752 :=
  win 272699392 (j 13 z (j 17 z (j 23 z o))) (by decide +kernel)
private theorem v3361 : ¬P 529964613378312 14362643337344 :=
  win 272699392 (j 13 z (j 17 z (j 23 z o))) (by decide +kernel)
private theorem v3362 : ¬P 531064125006088 13297491447936 :=
  win 272699392 (j 13 z (j 17 z (j 23 z o))) (by decide +kernel)
private theorem v3363 : ¬P 527765589991816 16492947181632 :=
  win 2199023255552 (j 46 z o) (by decide +kernel)
private theorem v3364 : ¬P 528865101619592 15427795292224 :=
  win 4398046511104 (j 47 z o) (by decide +kernel)
private theorem v3365 : ¬P 529964613247368 14362643402816 :=
  win 131072 (j 18 z o) (by decide +kernel)
private theorem v3366 : ¬P 531064124875144 13297491513408 :=
  win 131072 (j 18 z o) (by decide +kernel)
private theorem v3367 : ¬P 527765581734280 16492687069248 :=
  win 2199023255552 (j 46 z o) (by decide +kernel)
private theorem v3368 : ¬P 528865093362056 15427535179840 :=
  win 4398046511104 (j 47 z o) (by decide +kernel)
private theorem v3369 : ¬P 529964604989832 14362383290432 :=
  win 8388608 (j 18 z o) (by decide +kernel)
private theorem v3370 : ¬P 531064116617608 13297231401024 :=
  win 8388608 (j 18 z o) (by decide +kernel)
private theorem v3371 : ¬P 527765590122888 16492947116096 :=
  win 2199023255552 (j 46 z o) (by decide +kernel)
private theorem v3372 : ¬P 528865101750664 15427795226688 :=
  win 4398046511104 (j 47 z o) (by decide +kernel)
private theorem v3373 : ¬P 529964613378440 14362643337280 :=
  win 5566277615616 (j 47 z (j 41 z (j 45 z o))) (by decide +kernel)
private theorem v3374 : ¬P 105553116528904 144036031766656 :=
  win 142936511610880 (j 46 z o) (by decide +kernel)
private theorem v3375 : ¬P 106652628156680 142970879877248 :=
  win 142970871349248 (j 40 z (j 46 z o)) (by decide +kernel)
private theorem v3376 : ¬P 107752139784456 146303774498944 :=
  win 5566277615616 (j 41 z (j 45 z o)) (by decide +kernel)
private theorem v3377 : ¬P 108851651412232 145238622609536 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v3378 : ¬P 105553124917512 144036296007808 :=
  win 142936784240640 (j 23 z (j 46 z o)) (by decide +kernel)
private theorem v3379 : ¬P 106652636545288 142971144118400 :=
  win 142971143979008 (j 23 z (j 40 z (j 46 z o))) (by decide +kernel)
private theorem v3380 : ¬P 107752148173064 146304038740096 :=
  win 5566550245376 (j 23 z (j 41 z (j 45 z o))) (by decide +kernel)
private theorem v3381 : ¬P 108851659800840 145238886850688 :=
  win 272629760 (j 23 z o) (by decide +kernel)
private theorem v3382 : ¬P 35184372089096 71468255813760 :=
  win 8320 (j 8 z o) (by decide +kernel)
private theorem v3383 : ¬P 105553116537096 144036031762560 :=
  win 142936520130560 (j 46 z (j 18 (j 7 z (j 40 z (j 12 (r v3382) z))) o)) (by decide +kernel)
private theorem v3384 : ¬P 106652628164872 142970879873152 :=
  win 142970879869056 (j 8 z (j 18 z (j 40 z (j 46 z o)))) (by decide +kernel)
private theorem v3385 : ¬P 107752139792648 146303774494848 :=
  win 5566286135424 (j 8 z (j 18 z (j 41 z (j 45 z o)))) (by decide +kernel)
private theorem v3386 : ¬P 108851651420424 145238622605440 :=
  win 8519808 (j 8 z (j 18 z o)) (by decide +kernel)
private theorem v3387 : ¬P 105553116537224 144036031762496 :=
  win 142936511610880 (j 46 z o) (by decide +kernel)
private theorem v3388 : ¬P 106652628165000 142970879873088 :=
  win 142970871349248 (j 40 z (j 46 z o)) (by decide +kernel)
private theorem v3389 : ¬P 107752139792776 146303774494784 :=
  win 5566277615616 (j 41 z (j 45 z o)) (by decide +kernel)
private theorem v3390 : ¬P 108851651420552 145238622605376 :=
  win 140771848093696 (j 40 z (j 46 z o)) (by decide +kernel)
private theorem v3391 : ¬P 105553124925704 144036296003712 :=
  win 142936784244736 (j 13 z (j 23 z (j 46 z o))) (by decide +kernel)
private theorem v3392 : ¬P 106652636553480 142971144114304 :=
  win 142971143983104 (j 13 z (j 23 z (j 40 z (j 46 z o)))) (by decide +kernel)
private theorem v3393 : ¬P 107752148181256 146304038736000 :=
  win 5566550249472 (j 13 z (j 23 z (j 41 z (j 45 z o)))) (by decide +kernel)
private theorem v3394 : ¬P 108851659809032 145238886846592 :=
  win 272633856 (j 13 z (j 23 z o)) (by decide +kernel)
private theorem v3395 : ¬P 105553116668168 144036035891328 :=
  win 142936515874816 (j 13 z (j 17 z (j 46 z o))) (by decide +kernel)
private theorem v3396 : ¬P 106652628295944 142970884001920 :=
  win 142970875613184 (j 13 z (j 17 z (j 40 z (j 46 z o)))) (by decide +kernel)
private theorem v3397 : ¬P 107752139923720 146303778623616 :=
  win 5566281879552 (j 13 z (j 17 z (j 41 z (j 45 z o)))) (by decide +kernel)
private theorem v3398 : ¬P 108851651551496 145238626734208 :=
  win 4263936 (j 13 z (j 17 z o)) (by decide +kernel)
private theorem v3399 : ¬P 105553125056776 144036295938176 :=
  win 142936784310272 (j 13 z (j 17 z (j 23 z (j 46 z o)))) (by decide +kernel)
private theorem v3400 : ¬P 106652636684552 142971144048768 :=
  win 142971144048640 (j 13 z (j 17 z (j 23 z (j 40 z (j 46 z o))))) (by decide +kernel)
private theorem v3401 : ¬P 107752148312328 146304038670464 :=
  win 5566550315008 (j 13 z (j 17 z (j 23 z (j 41 z (j 45 z o))))) (by decide +kernel)
private theorem v3402 : ¬P 108851659940104 145238886781056 :=
  win 272699392 (j 13 z (j 17 z (j 23 z o))) (by decide +kernel)
private theorem v3403 : ¬P 105553124925832 144036296003648 :=
  win 142936511610880 (j 46 z o) (by decide +kernel)
private theorem v3404 : ¬P 106652636553608 142971144114240 :=
  win 142970871349248 (j 40 z (j 46 z o)) (by decide +kernel)
private theorem v3405 : ¬P 107752148181384 146304038735936 :=
  win 5566277615616 (j 41 z (j 45 z o)) (by decide +kernel)
private theorem v3406 : ¬P 108851659809160 145238886846528 :=
  win 131072 (j 18 z o) (by decide +kernel)
private theorem v3407 : ¬P 105553116668296 144036035891264 :=
  win 142936511610880 (j 46 z o) (by decide +kernel)
private theorem v3408 : ¬P 106652628296072 142970884001856 :=
  win 142970871349248 (j 40 z (j 46 z o)) (by decide +kernel)
private theorem v3409 : ¬P 107752139923848 146303778623552 :=
  win 5566277615616 (j 41 z (j 45 z o)) (by decide +kernel)
private theorem v3410 : ¬P 108851651551624 145238626734144 :=
  win 8388608 (j 18 z o) (by decide +kernel)
private theorem v3411 : ¬P 105553125056904 144036295938112 :=
  win 142936511610880 (j 46 z o) (by decide +kernel)
private theorem v3412 : ¬P 106652636684680 142971144048704 :=
  win 142970871349248 (j 40 z (j 46 z o)) (by decide +kernel)
private theorem v3413 : ¬P 107752148312456 146304038670400 :=
  win 5566277615616 (j 41 z (j 45 z o)) (by decide +kernel)
private theorem v3414 : ¬P 108851659940232 145238886780992 :=
  win 140771848093696 (j 40 z (j 46 z o)) (by decide +kernel)
private theorem v3415 : ¬P 531064125006216 13297491447872 :=
  win 8796093022208 (j 48 (j 12 (j 6 (j 16 (j 22 (j 28 (j 36 (j 42 (j 35 (r v3374) (r v3375)) z) (j 42 z (j 35 (r v3376) (r v3377)))) z) (j 28 z (j 36 (j 42 (j 35 (r v3378) (r v3379)) z) (j 42 z (j 35 (r v3380) (r v3381)))))) z) z) (j 22 (j 16 (j 28 (j 6 (j 36 (j 42 (j 35 (r v3383) (r v3384)) z) (j 42 z (j 35 (r v3385) (r v3386)))) (j 36 (j 42 (j 35 (r v3387) (r v3388)) z) (j 42 z (j 35 (r v3389) (r v3390))))) z) z) (j 6 (j 16 (j 28 z (j 36 (j 42 (j 35 (r v3391) (r v3392)) z) (j 42 z (j 35 (r v3393) (r v3394))))) (j 28 (j 36 (j 42 (j 35 (r v3395) (r v3396)) z) (j 42 z (j 35 (r v3397) (r v3398)))) (j 36 (j 42 (j 35 (r v3399) (r v3400)) z) (j 42 z (j 35 (r v3401) (r v3402)))))) (j 16 (j 28 z (j 36 (j 42 (j 35 (r v3403) (r v3404)) z) (j 42 z (j 35 (r v3405) (r v3406))))) (j 28 (j 36 (j 42 (j 35 (r v3407) (r v3408)) z) (j 42 z (j 35 (r v3409) (r v3410)))) (j 36 (j 42 (j 35 (r v3411) (r v3412)) z) (j 42 z (j 35 (r v3413) (r v3414))))))))) o) (by decide +kernel)
private theorem v3416 : ¬P 536561674617096 7971467829376 :=
  win 2199023255552 (j 46 z o) (by decide +kernel)
private theorem v3417 : ¬P 537661186244872 6906315939968 :=
  win 128 (j 8 z o) (by decide +kernel)
private theorem v3418 : ¬P 536561683005704 7971732070528 :=
  win 272629760 (j 23 z o) (by decide +kernel)
private theorem v3419 : ¬P 537661194633480 6906580181120 :=
  win 272629760 (j 23 z o) (by decide +kernel)
private theorem v3420 : ¬P 536561674625288 7971467825280 :=
  win 8519808 (j 8 z (j 18 z o)) (by decide +kernel)
private theorem v3421 : ¬P 537661186253064 6906315935872 :=
  win 8519808 (j 8 z (j 18 z o)) (by decide +kernel)
private theorem v3422 : ¬P 536561674625416 7971467825216 :=
  win 2199023255552 (j 46 z o) (by decide +kernel)
private theorem v3423 : ¬P 537661186253192 6906315935808 :=
  win 2233382993920 (j 46 z (j 40 z o)) (by decide +kernel)
private theorem v3424 : ¬P 536561683013896 7971732066432 :=
  win 272633856 (j 13 z (j 23 z o)) (by decide +kernel)
private theorem v3425 : ¬P 537661194641672 6906580177024 :=
  win 272633856 (j 13 z (j 23 z o)) (by decide +kernel)
private theorem v3426 : ¬P 536561674756360 7971471954048 :=
  win 4263936 (j 13 z (j 17 z o)) (by decide +kernel)
private theorem v3427 : ¬P 537661186384136 6906320064640 :=
  win 4263936 (j 13 z (j 17 z o)) (by decide +kernel)
private theorem v3428 : ¬P 536561683144968 7971732000896 :=
  win 272699392 (j 13 z (j 17 z (j 23 z o))) (by decide +kernel)
private theorem v3429 : ¬P 537661194772744 6906580111488 :=
  win 272699392 (j 13 z (j 17 z (j 23 z o))) (by decide +kernel)
private theorem v3430 : ¬P 536561683014024 7971732066368 :=
  win 2199023255552 (j 46 z o) (by decide +kernel)
private theorem v3431 : ¬P 537661194641800 6906580176960 :=
  win 131072 (j 18 z o) (by decide +kernel)
private theorem v3432 : ¬P 536561674756488 7971471953984 :=
  win 2199023255552 (j 46 z o) (by decide +kernel)
private theorem v3433 : ¬P 537661186384264 6906320064576 :=
  win 8388608 (j 18 z o) (by decide +kernel)
private theorem v3434 : ¬P 536561683145096 7971732000832 :=
  win 2199023255552 (j 46 z o) (by decide +kernel)
private theorem v3435 : ¬P 537661194772872 6906580111424 :=
  win 2233382993920 (j 46 z (j 40 z o)) (by decide +kernel)
private theorem v3436 : ¬P 544601861923208 182808809536 :=
  win 148176371712 (j 42 (j 38 (j 36 (j 12 (j 6 (j 16 (j 22 (j 28 (j 35 (r v3293) (r v3294)) z) (j 28 z (j 35 (r v3295) (r v3296)))) z) z) (j 22 (j 16 (j 28 (j 6 (j 35 (r v3297) (r v3298)) (j 35 (r v3299) (r v3300))) z) z) (j 6 (j 16 (j 28 z (j 35 (r v3301) (r v3302))) (j 28 (j 35 (r v3303) (r v3304)) (j 35 (r v3305) (r v3306)))) (j 16 (j 28 z (j 35 (r v3307) (r v3308))) (j 28 (j 35 (r v3309) (r v3310)) (j 35 (r v3311) (r v3312))))))) z) z) (j 38 (j 12 (j 6 (j 16 (j 22 (j 28 (j 36 (j 35 (r v3313) (r v3314)) (j 35 (r v3315) (r v3316))) z) (j 28 z (j 36 (j 35 (r v3317) (r v3318)) (j 35 (r v3319) (r v3320))))) z) z) (j 22 (j 16 (j 28 (j 6 (j 36 (j 35 (r v3321) (r v3322)) (j 35 (r v3323) (r v3324))) (j 36 (j 35 (r v3325) (r v3326)) (j 35 (r v3329) (r v3350)))) z) z) (j 6 (j 16 (j 28 z (j 36 (j 35 (r v3351) (r v3352)) (j 35 (r v3353) (r v3354)))) (j 28 (j 36 (j 35 (r v3355) (r v3356)) (j 35 (r v3357) (r v3358))) (j 36 (j 35 (r v3359) (r v3360)) (j 35 (r v3361) (r v3362))))) (j 16 (j 28 z (j 36 (j 35 (r v3363) (r v3364)) (j 35 (r v3365) (r v3366)))) (j 28 (j 36 (j 35 (r v3367) (r v3368)) (j 35 (r v3369) (r v3370))) (j 36 (j 35 (r v3371) (r v3372)) (j 35 (r v3373) (r v3415)))))))) (j 36 (j 12 (j 6 (j 16 (j 22 (j 28 (j 35 (r v3416) (r v3417)) z) (j 28 z (j 35 (r v3418) (r v3419)))) z) z) (j 22 (j 16 (j 28 (j 6 (j 35 (r v3420) (r v3421)) (j 35 (r v3422) (r v3423))) z) z) (j 6 (j 16 (j 28 z (j 35 (r v3424) (r v3425))) (j 28 (j 35 (r v3426) (r v3427)) (j 35 (r v3428) (r v3429)))) (j 16 (j 28 z (j 35 (r v3430) (r v3431))) (j 28 (j 35 (r v3432) (r v3433)) (j 35 (r v3434) (r v3435))))))) o))) (by decide +kernel)
private theorem v3437 : ¬P 544752454214024 36645703744 :=
  win 134217728 (j 28 (j 12 (j 6 (j 16 (j 22 (j 35 (j 31 (j 32 (r v2820) (r v2821)) z) (j 32 (j 31 (r v2886) (r v3266)) (j 31 (r v2887) (r v3267)))) z) z) z) (j 35 (j 31 (j 6 (j 16 (j 22 (j 32 (r v2862) (r v2863)) z) (j 22 z (j 32 (r v2864) (r v2865)))) (j 16 (j 22 (j 32 (r v2872) (r v2881)) z) (j 22 z (j 32 (r v2882) (r v2883))))) z) (j 6 (j 16 (j 22 (j 32 (j 31 (r v2898) (r v3268)) (j 31 (r v2899) (r v3269))) z) (j 22 z (j 32 (j 31 (r v2900) (r v3270)) (j 31 (r v2901) (r v3271))))) (j 16 (j 22 (j 32 (j 31 (r v2908) (r v3276)) (j 31 (r v2913) (r v3281))) z) (j 22 z (j 32 (j 31 (r v2914) (r v3282)) (j 31 (r v2915) (r v3283)))))))) (j 32 (j 22 z (j 12 (j 6 (j 16 (j 35 (j 31 (r v3040) z) (j 31 (r v3284) (r v3285))) z) z) (j 35 (j 31 (j 6 (j 16 (r v3089) (r v3091)) (j 16 (r v3093) (r v3179))) z) (j 6 (j 16 (j 31 (r v3286) (r v3287)) (j 31 (r v3288) (r v3289))) (j 16 (j 31 (r v3290) (r v3291)) (j 31 (r v3292) (r v3436))))))) o)) (by decide +kernel)
private theorem v3438 : P 544752588431752 36578594880 :=
  lose (j 12 (j 6 (j 16 (j 22 (j 26 (j 31 (j 35 (r v2717) (r v2718)) (j 35 (r v2719) (r v2720))) z) (j 31 (j 26 (j 35 (r v2721) (r v2722)) (j 35 (r v2723) (r v2724))) (j 35 (j 26 (r v2725) (r v2726)) (j 26 (r v2727) (r v2728))))) z) z) (j 22 (j 16 (j 26 (j 31 (j 6 (j 35 (r v2729) (r v2730)) (j 35 (r v2753) (r v2766))) (j 35 (j 6 (r v2767) (r v2784)) (j 6 (r v2785) (r v2792)))) z) z) (j 31 (j 6 (j 16 (j 26 (j 35 (r v2793) (r v2794)) (j 35 (r v2795) (r v2796))) (j 26 (j 35 (r v2797) (r v2798)) (j 35 (r v2799) (r v2800)))) (j 16 (j 26 (j 35 (r v2801) (r v2802)) (j 35 (r v2811) (r v2816))) (j 26 (j 35 (r v2884) (r v2916)) (j 35 (r v3001) (r v3023))))) (j 35 (j 6 (j 16 (j 26 (r v3024) (r v3025)) (j 26 (r v3026) (r v3027))) (j 16 (j 26 (r v3028) (r v3037)) (j 26 (r v3180) (r v3257)))) (j 6 (j 16 (j 26 (r v3258) (r v3259)) (j 26 (r v3260) (r v3261))) (j 16 (j 26 (r v3262) (r v3265)) (j 26 (r v3437) o))))))) (by decide +kernel)
private theorem v3439 : ¬P 3 4 :=
  win 4 (j 1 z o) (by decide +kernel)
private theorem v3440 : ¬P 1 10 :=
  win 8 o (by decide +kernel)
private theorem v3441 : ¬P 33 66 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem v3442 : ¬P 35 68 :=
  win 68 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem v3443 : ¬P 227 260 :=
  win 256 (j 7 (j 2 (r v3441) (r v3442)) o) (by decide +kernel)
private theorem v3444 : ¬P 353 138 :=
  win 2 (j 0 z (j 6 z o)) (by decide +kernel)
private theorem v3445 : ¬P 97 130 :=
  win 130 (j 0 z (j 6 z o)) (by decide +kernel)
private theorem v3446 : ¬P 103 136 :=
  win 8 (j 2 (j 7 (r v3441) (r v3445)) o) (by decide +kernel)
private theorem v3447 : ¬P 43 324 :=
  win 64 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem v3448 : ¬P 7200 8385 :=
  win 65 (j 11 z (j 5 z o)) (by decide +kernel)
private theorem v3449 : ¬P 11296 4417 :=
  win 65 (j 5 z (j 11 z o)) (by decide +kernel)
private theorem v3450 : ¬P 11297 4418 :=
  win 64 (j 5 z (j 11 z o)) (by decide +kernel)
private theorem v3451 : ¬P 15587 260 :=
  win 4 (j 1 (j 8 (j 7 z (r v3448)) (j 7 (r v3449) (r v11))) (j 7 (j 8 z (r v3450)) o)) (by decide +kernel)
private theorem v3452 : ¬P 1056 2113 :=
  win 2048 (j 10 z o) (by decide +kernel)
private theorem v3453 : ¬P 1057 2114 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem v3454 : ¬P 1121 2178 :=
  win 2178 (j 0 z (j 6 z (j 10 z o))) (by decide +kernel)
private theorem v3455 : ¬P 7265 8322 :=
  win 8192 (j 12 (j 1 (j 7 (r v3452) z) (j 7 (r v3453) (r v3454))) o) (by decide +kernel)
private theorem v3456 : ¬P 15713 138 :=
  win 8 (j 8 (j 7 z (j 1 (r v3448) (r v3455))) o) (by decide +kernel)
private theorem v3457 : ¬P 43 1348 :=
  win 1088 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem v3458 : ¬P 1067 2372 :=
  win 64 (j 5 z (j 1 z o)) (by decide +kernel)
private theorem v3459 : ¬P 39 1224 :=
  win 1088 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem v3460 : ¬P 47 1472 :=
  win 128 (j 2 z o) (by decide +kernel)
private theorem v3461 : ¬P 3311 4352 :=
  win 4096 (j 7 (j 8 z (j 11 (r v3457) (r v3458))) (j 11 (j 8 (r v3459) (r v3460)) o)) (by decide +kernel)
private theorem v3462 : ¬P 33 1090 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem v3463 : ¬P 1127 2184 :=
  win 8 (j 2 (j 11 (j 7 (r v3462) z) (j 7 (r v3453) (r v3454))) o) (by decide +kernel)
private theorem v3464 : ¬P 1391 10368 :=
  win 8192 (j 8 (j 7 z (j 11 (r v3459) (r v3463))) o) (by decide +kernel)
private theorem v3465 : ¬P 100663297 137363490 :=
  win 136314880 (j 26 z o) (by decide +kernel)
private theorem v3466 : ¬P 101711873 136347682 :=
  win 136347648 (j 20 z (j 26 z o)) (by decide +kernel)
private theorem v3467 : ¬P 234881025 275775522 :=
  win 273678336 (j 27 z (j 25 z o)) (by decide +kernel)
private theorem v3468 : ¬P 102760449 139526178 :=
  win 5308416 (j 21 z (j 25 z o)) (by decide +kernel)
private theorem v3469 : ¬P 236978177 273743906 :=
  win 273743872 (j 21 z (j 27 z (j 25 z o))) (by decide +kernel)
private theorem v3470 : ¬P 103809025 138510370 :=
  win 134250496 (j 20 z (j 26 z o)) (by decide +kernel)
private theorem v3471 : ¬P 510689281 8586274 :=
  win 8520704 (j 22 (j 1 z (j 5 z (j 16 (j 28 (j 15 (r v3465) (r v3466)) z) z))) (j 15 (j 1 z (j 5 z (j 16 (j 28 z (r v3467)) (j 28 (r v3468) (r v3469))))) (j 28 (j 1 z (j 5 z (j 16 z (r v3470)))) o))) (by decide +kernel)
private theorem v3472 : ¬P 370147329 144736290 :=
  win 2129920 (j 20 z (j 26 z o)) (by decide +kernel)
private theorem v3473 : ¬P 370180097 144770082 :=
  win 2097152 (j 20 z (j 26 z o)) (by decide +kernel)
private theorem v3474 : ¬P 519077889 459810 :=
  win 131072 (j 22 (j 1 z (j 5 z (j 18 (j 10 (j 16 (r v3472) z) (j 16 z (r v3473))) z))) o) (by decide +kernel)
private theorem v3475 : ¬P 436207617 80740386 :=
  win 4194304 (j 27 z o) (by decide +kernel)
private theorem v3476 : ¬P 444596225 72613922 :=
  win 4456448 (j 23 z (j 27 z o)) (by decide +kernel)
private theorem v3477 : ¬P 503316481 15728674 :=
  win 2097152 (j 26 z o) (by decide +kernel)
private theorem v3478 : ¬P 504365057 14712866 :=
  win 4194304 (j 27 z o) (by decide +kernel)
private theorem v3479 : ¬P 511705089 7602210 :=
  win 2097152 (j 26 z o) (by decide +kernel)
private theorem v3480 : ¬P 512753665 6586402 :=
  win 2129920 (j 26 z (j 20 z o)) (by decide +kernel)
private theorem v3481 : ¬P 507510785 11665442 :=
  win 10616832 (j 26 z (j 22 z (j 28 z o))) (by decide +kernel)
private theorem v3482 : ¬P 402653185 79691810 :=
  win 71303168 (j 27 z o) (by decide +kernel)
private theorem v3483 : ¬P 406847489 77725730 :=
  win 10616832 (j 22 z (j 28 z o)) (by decide +kernel)
private theorem v3484 : ¬P 411041793 71565346 :=
  win 71565312 (j 23 z (j 27 z o)) (by decide +kernel)
private theorem v3485 : ¬P 415236097 69599266 :=
  win 67371008 (j 23 z (j 27 z o)) (by decide +kernel)
private theorem v3486 : ¬P 515899393 3538978 :=
  win 1048576 (j 25 (j 1 z (j 5 z (j 18 (j 17 (j 21 (r v3482) z) (j 21 z (r v3483))) (j 17 (j 21 (r v3484) z) (j 21 z (r v3485)))))) o) (by decide +kernel)
private theorem v3487 : ¬P 519208961 332834 :=
  win 70656 (j 21 (j 1 z (j 5 z (j 17 (j 15 (j 18 (r v3475) (r v3476)) z) z))) (j 17 (j 1 z (j 5 z (j 18 (j 15 (r v3477) (r v3478)) (j 15 (r v3479) (r v3480))))) (j 15 (j 1 z (j 5 z (j 18 (r v3481) (r v3486)))) o))) (by decide +kernel)
private theorem v3488 : ¬P 519277601 266306 :=
  win 64 (j 5 z (j 11 (j 1 z (j 18 (j 12 (r v3471) z) (j 12 (r v3474) (r v3487)))) o)) (by decide +kernel)
private theorem v3489 : ¬P 369098753 145752098 :=
  win 1048576 (j 25 z o) (by decide +kernel)
private theorem v3490 : ¬P 505413633 13697058 :=
  win 5308416 (j 27 z (j 21 z (j 25 z o))) (by decide +kernel)
private theorem v3491 : ¬P 513802241 5570594 :=
  win 5570560 (j 27 z (j 23 z (j 21 z (j 25 z o)))) (by decide +kernel)
private theorem v3492 : ¬P 514883585 4523042 :=
  win 1024 (j 15 (j 1 z (j 5 z (j 22 (j 18 (j 16 (r v3489) z) z) (j 18 (j 16 (r v3477) (r v3490)) (j 16 (r v3479) (r v3491)))))) o) (by decide +kernel)
private theorem v3493 : ¬P 235930625 274761762 :=
  win 2097152 (j 26 z (j 20 z o)) (by decide +kernel)
private theorem v3494 : ¬P 34603009 69238818 :=
  win 2129920 (j 20 z o) (by decide +kernel)
private theorem v3495 : ¬P 36700161 71401506 :=
  win 71368704 (j 21 z (j 25 z o)) (by decide +kernel)
private theorem v3496 : ¬P 34635777 69272610 :=
  win 67175424 (j 15 z (j 25 z o)) (by decide +kernel)
private theorem v3497 : ¬P 36732929 71369762 :=
  win 71369728 (j 15 z (j 21 z (j 25 z o))) (by decide +kernel)
private theorem v3498 : ¬P 238059521 272696354 :=
  win 268435456 (j 27 (j 1 z (j 5 z (j 16 (j 10 (j 22 (r v3494) z) z) (j 10 (j 22 z (r v3495)) (j 22 (r v3496) (r v3497)))))) o) (by decide +kernel)
private theorem v3499 : ¬P 238060545 272697378 :=
  win 268437504 (j 10 (j 1 z (j 5 z (j 16 (j 22 (j 27 (r v3494) (r v3466)) z) (j 22 z (j 27 (r v3495) (r v3470)))))) (j 27 (j 16 z (j 1 z (j 5 z (j 22 (r v3496) (r v3497))))) o)) (by decide +kernel)
private theorem v3500 : ¬P 514884609 4524066 :=
  win 262144 (j 23 (j 5 z (j 22 z (j 1 z (j 16 (j 11 z (r v3493)) (j 11 (r v3498) (r v3499)))))) o) (by decide +kernel)
private theorem v3501 : ¬P 508559361 10649634 :=
  win 10649600 (j 26 z (j 22 z (j 20 z (j 28 z o)))) (by decide +kernel)
private theorem v3502 : ¬P 519340033 205858 :=
  win 74752 (j 21 (j 1 z (j 5 z (j 17 (j 15 (j 18 (r v3475) (r v3476)) z) z))) (j 18 (j 1 z (j 5 z (j 17 (j 15 (r v3477) (r v3478)) (j 15 (r v3481) (r v3501))))) (j 15 (j 1 z (j 5 z (j 17 (r v3479) (r v3486)))) o))) (by decide +kernel)
private theorem v3503 : ¬P 519539745 12354 :=
  win 4160 (j 5 z (j 17 (j 1 z (j 13 (j 11 (r v3492) (r v3500)) z)) (j 11 (j 1 z (j 13 (r v3474) (r v3502))) o))) (by decide +kernel)
private theorem v3504 : ¬P 235930624 274761760 :=
  win 2097152 (j 26 z (j 20 z o)) (by decide +kernel)
private theorem v3505 : ¬P 370148352 144738336 :=
  win 2097152 (j 20 z (j 26 z o)) (by decide +kernel)
private theorem v3506 : ¬P 504366080 14714912 :=
  win 4194304 (j 27 z o) (by decide +kernel)
private theorem v3507 : ¬P 370180096 144770048 :=
  win 2097152 (j 20 z (j 26 z o)) (by decide +kernel)
private theorem v3508 : ¬P 370181120 144771104 :=
  win 2080 (j 10 (j 21 z (j 27 z (j 23 z (j 16 (r v258) z)))) o) (by decide +kernel)
private theorem v3509 : ¬P 510755840 8521760 :=
  win 131072 (j 16 (j 5 z (j 11 z (j 23 (j 22 z (r v3504)) (j 22 (r v3505) (r v3506))))) (j 22 (j 23 z (j 5 (j 11 (r v3507) z) (j 11 z (r v3508)))) o)) (by decide +kernel)
private theorem v3510 : ¬P 238059520 272696320 :=
  win 1024 (j 15 (j 22 (j 16 (j 28 (r v267) z) z) (j 16 (j 28 z (r v244)) (j 28 (r v269) (r v245)))) o) (by decide +kernel)
private theorem v3511 : ¬P 235929600 274759680 :=
  win 2129920 (j 26 z (j 20 z o)) (by decide +kernel)
private theorem v3512 : ¬P 238125056 272763904 :=
  win 133120 (j 16 (j 10 (j 22 (j 28 (r v268) z) (j 28 z (r v3511))) z) o) (by decide +kernel)
private theorem v3513 : ¬P 34603008 69238784 :=
  win 67108864 (j 25 z o) (by decide +kernel)
private theorem v3514 : ¬P 36700160 71401472 :=
  win 32768 (j 20 z o) (by decide +kernel)
private theorem v3515 : ¬P 34635776 69272576 :=
  win 2097152 (j 20 z o) (by decide +kernel)
private theorem v3516 : ¬P 36732928 71369728 :=
  win 71369728 (j 15 z (j 21 z (j 25 z o))) (by decide +kernel)
private theorem v3517 : ¬P 238060544 272697376 :=
  win 268437536 (j 10 (j 16 (j 22 (j 27 (r v3513) (r v268)) z) (j 22 z (j 27 (r v3514) (r v270)))) (j 27 (j 16 z (j 22 (r v3515) (r v3516))) o)) (by decide +kernel)
private theorem v3518 : ¬P 238126080 272762912 :=
  win 268568608 (j 16 (j 10 (j 22 (j 27 (r v3513) (r v268)) z) z) (j 10 (j 22 z (j 27 (r v3514) (r v270))) (j 27 (j 22 (r v3515) (r v3516)) o))) (by decide +kernel)
private theorem v3519 : ¬P 519144448 395296 :=
  win 262144 (j 23 (j 11 (j 5 (j 17 (r v3510) z) z) (j 5 (j 17 z (r v3512)) (j 17 (r v3517) (r v3518)))) o) (by decide +kernel)
private theorem v3520 : ¬P 510656512 8617984 :=
  win 32768 (j 20 (j 16 (j 23 (j 17 (r v243) z) (j 17 (r v249) (r v251))) z) o) (by decide +kernel)
private theorem v3521 : ¬P 510722048 8554496 :=
  win 8521728 (j 22 (j 16 (j 28 (j 15 (r v267) (r v268)) z) z) (j 16 (j 28 z (j 15 (r v244) (r v3511))) (j 28 (j 15 (r v269) (r v270)) o))) (by decide +kernel)
private theorem v3522 : ¬P 519275520 268320 :=
  win 32 (j 10 (j 18 (j 12 (j 11 (r v3520) (r v3521)) z) (j 12 (j 11 (r v256) (r v263)) (j 11 (r v294) (r v296)))) o) (by decide +kernel)
private theorem v3523 : ¬P 238092288 272795648 :=
  win 133120 (j 16 (j 15 (j 22 (j 28 (r v267) z) (j 28 z (r v244))) (j 22 (j 28 (r v268) z) (j 28 z (r v3511)))) o) (by decide +kernel)
private theorem v3524 : ¬P 510757888 8523872 :=
  win 32 (j 10 (j 17 z (j 6 (j 12 (j 23 (r v3523) (r v3521)) z) z)) o) (by decide +kernel)
private theorem v3525 : ¬P 519277568 266336 :=
  win 32 (j 10 (j 6 (j 18 (j 12 (r v3521) z) (j 12 (r v263) (r v296))) z) o) (by decide +kernel)
private theorem v3526 : ¬P 519277665 266370 :=
  win 130 (j 6 (j 0 (j 18 (j 12 (r v3509) z) (j 12 (r v3519) (r v3522))) z) (j 0 (j 12 z (j 18 (r v3524) (r v3525))) o)) (by decide +kernel)
private theorem v3527 : ¬P 506494976 12649472 :=
  win 8389632 (j 15 (j 22 (j 16 (j 28 (r v267) z) z) (j 16 (j 28 z (r v244)) (j 28 (r v269) (r v245)))) (j 28 (j 16 (j 22 (r v268) z) (j 22 z (r v270))) o)) (by decide +kernel)
private theorem v3528 : ¬P 510689280 8586240 :=
  win 8520704 (j 22 (j 16 (j 28 (j 15 (r v267) (r v268)) z) z) (j 15 (j 16 (j 28 z (r v244)) (j 28 (r v269) (r v245))) (j 28 (j 16 z (r v270)) o))) (by decide +kernel)
private theorem v3529 : ¬P 508559360 10649600 :=
  win 10649600 (j 26 z (j 22 z (j 20 z (j 28 z o)))) (by decide +kernel)
private theorem v3530 : ¬P 510754816 8522752 :=
  win 2048 (j 16 (j 10 (j 23 (j 17 (r v3511) z) (j 17 (r v260) (r v3529))) z) o) (by decide +kernel)
private theorem v3531 : ¬P 510755872 8521793 :=
  win 65 (j 5 (j 17 (j 11 (j 23 (r v3510) (r v3527)) z) (j 23 (j 11 z (r v3512)) (j 11 (r v3528) (r v3530)))) o) (by decide +kernel)
private theorem v3532 : ¬P 519144480 395329 :=
  win 262209 (j 23 (j 11 (j 5 (j 17 (r v3510) z) z) (j 5 (j 17 z (r v3512)) (j 17 (r v3517) (r v3518)))) (j 5 (j 17 (j 11 (r v3527) z) (j 11 (r v3528) (r v3530))) o)) (by decide +kernel)
private theorem v3533 : ¬P 510757920 8523841 :=
  win 4161 (j 11 (j 5 (j 23 (j 17 (r v3510) z) (j 17 (r v3527) (r v3528))) z) (j 5 (j 17 z (j 23 (r v3512) (r v3530))) o)) (by decide +kernel)
private theorem v3534 : ¬P 519543905 8322 :=
  win 8322 (j 6 (j 0 (j 18 (j 12 (r v3509) z) (j 12 (r v3519) (r v3522))) z) (j 12 (j 0 z (j 18 (r v3531) (r v3532))) (j 18 (j 0 (r v3524) (r v3533)) (j 0 (r v3525) o)))) (by decide +kernel)
private theorem v3535 : ¬P 519543911 8328 :=
  win 8 (j 2 (j 7 (j 13 (r v3488) (r v3503)) (j 13 (r v3526) (r v3534))) o) (by decide +kernel)
private theorem v3536 : ¬P 369098761 145752358 :=
  win 1048576 (j 25 z o) (by decide +kernel)
private theorem v3537 : ¬P 503316489 15728934 :=
  win 2097152 (j 26 z o) (by decide +kernel)
private theorem v3538 : ¬P 505413641 13697318 :=
  win 5308416 (j 27 z (j 21 z (j 25 z o))) (by decide +kernel)
private theorem v3539 : ¬P 511705097 7602470 :=
  win 2097152 (j 26 z o) (by decide +kernel)
private theorem v3540 : ¬P 513802249 5570854 :=
  win 5570560 (j 27 z (j 23 z (j 21 z (j 25 z o)))) (by decide +kernel)
private theorem v3541 : ¬P 514883593 4523302 :=
  win 1024 (j 15 (j 2 z (j 1 z (j 8 z (j 5 z (j 22 (j 18 (j 16 (r v3536) z) z) (j 18 (j 16 (r v3537) (r v3538)) (j 16 (r v3539) (r v3540)))))))) o) (by decide +kernel)
private theorem v3542 : ¬P 235930633 274762022 :=
  win 2097152 (j 26 z (j 20 z o)) (by decide +kernel)
private theorem v3543 : ¬P 34603017 69239078 :=
  win 2129920 (j 20 z o) (by decide +kernel)
private theorem v3544 : ¬P 36700169 71401766 :=
  win 71368704 (j 21 z (j 25 z o)) (by decide +kernel)
private theorem v3545 : ¬P 34635785 69272870 :=
  win 67175424 (j 15 z (j 25 z o)) (by decide +kernel)
private theorem v3546 : ¬P 36732937 71370022 :=
  win 71369728 (j 15 z (j 21 z (j 25 z o))) (by decide +kernel)
private theorem v3547 : ¬P 238059529 272696614 :=
  win 268435456 (j 27 (j 2 z (j 1 z (j 8 z (j 5 z (j 16 (j 10 (j 22 (r v3543) z) z) (j 10 (j 22 z (r v3544)) (j 22 (r v3545) (r v3546)))))))) o) (by decide +kernel)
private theorem v3548 : ¬P 101711881 136347942 :=
  win 136347648 (j 20 z (j 26 z o)) (by decide +kernel)
private theorem v3549 : ¬P 103809033 138510630 :=
  win 134250496 (j 20 z (j 26 z o)) (by decide +kernel)
private theorem v3550 : ¬P 238060553 272697638 :=
  win 268437504 (j 10 (j 2 z (j 1 z (j 8 z (j 5 z (j 16 (j 22 (j 27 (r v3543) (r v3548)) z) (j 22 z (j 27 (r v3544) (r v3549)))))))) (j 27 (j 16 z (j 2 z (j 1 z (j 8 z (j 5 z (j 22 (r v3545) (r v3546))))))) o)) (by decide +kernel)
private theorem v3551 : ¬P 514884617 4524326 :=
  win 262144 (j 23 (j 5 z (j 22 z (j 2 z (j 1 z (j 8 z (j 16 (j 11 z (r v3542)) (j 11 (r v3547) (r v3550)))))))) o) (by decide +kernel)
private theorem v3552 : ¬P 370147337 144736550 :=
  win 2129920 (j 20 z (j 26 z o)) (by decide +kernel)
private theorem v3553 : ¬P 370180105 144770342 :=
  win 2097152 (j 20 z (j 26 z o)) (by decide +kernel)
private theorem v3554 : ¬P 519077897 460070 :=
  win 131072 (j 22 (j 2 z (j 1 z (j 8 z (j 5 z (j 18 (j 10 (j 16 (r v3552) z) (j 16 z (r v3553))) z))))) o) (by decide +kernel)
private theorem v3555 : ¬P 436207625 80740646 :=
  win 4194304 (j 27 z o) (by decide +kernel)
private theorem v3556 : ¬P 444596233 72614182 :=
  win 4456448 (j 23 z (j 27 z o)) (by decide +kernel)
private theorem v3557 : ¬P 504365065 14713126 :=
  win 4194304 (j 27 z o) (by decide +kernel)
private theorem v3558 : ¬P 507510793 11665702 :=
  win 10616832 (j 26 z (j 22 z (j 28 z o))) (by decide +kernel)
private theorem v3559 : ¬P 508559369 10649894 :=
  win 10649600 (j 26 z (j 22 z (j 20 z (j 28 z o)))) (by decide +kernel)
private theorem v3560 : ¬P 402653193 79692070 :=
  win 71303168 (j 27 z o) (by decide +kernel)
private theorem v3561 : ¬P 406847497 77725990 :=
  win 10616832 (j 22 z (j 28 z o)) (by decide +kernel)
private theorem v3562 : ¬P 411041801 71565606 :=
  win 71565312 (j 23 z (j 27 z o)) (by decide +kernel)
private theorem v3563 : ¬P 415236105 69599526 :=
  win 67371008 (j 23 z (j 27 z o)) (by decide +kernel)
private theorem v3564 : ¬P 515899401 3539238 :=
  win 1048576 (j 25 (j 2 z (j 1 z (j 8 z (j 5 z (j 18 (j 17 (j 21 (r v3560) z) (j 21 z (r v3561))) (j 17 (j 21 (r v3562) z) (j 21 z (r v3563)))))))) o) (by decide +kernel)
private theorem v3565 : ¬P 519340041 206118 :=
  win 74752 (j 21 (j 2 z (j 1 z (j 8 z (j 5 z (j 17 (j 15 (j 18 (r v3555) (r v3556)) z) z))))) (j 18 (j 2 z (j 1 z (j 8 z (j 5 z (j 17 (j 15 (r v3537) (r v3557)) (j 15 (r v3558) (r v3559))))))) (j 15 (j 2 z (j 1 z (j 8 z (j 5 z (j 17 (r v3539) (r v3564)))))) o))) (by decide +kernel)
private theorem v3566 : ¬P 238126089 272763174 :=
  win 268568576 (j 16 (j 2 z (j 1 z (j 8 z (j 5 z (j 10 (j 22 (j 27 (r v3543) (r v3548)) z) z))))) (j 10 (j 2 z (j 1 z (j 8 z (j 5 z (j 22 z (j 27 (r v3544) (r v3549))))))) (j 27 (j 2 z (j 1 z (j 8 z (j 5 z (j 22 (r v3545) (r v3546)))))) o))) (by decide +kernel)
private theorem v3567 : ¬P 519144457 395558 :=
  win 262144 (j 23 (j 5 z (j 2 z (j 1 z (j 8 z (j 11 (j 17 (r v3547) z) (j 17 (r v3550) (r v3566))))))) o) (by decide +kernel)
private theorem v3568 : ¬P 519547947 4420 :=
  win 4160 (j 5 z (j 1 z (j 17 (j 2 z (j 8 z (j 13 (j 11 (r v3541) (r v3551)) z))) (j 11 (j 2 z (j 8 z (j 13 (r v3554) (r v3565)))) (j 13 (j 2 z (j 8 z (r v3567))) o))))) (by decide +kernel)
private theorem v3569 : ¬P 6442450945 9865003042 :=
  win 1140850688 (j 31 z o) (by decide +kernel)
private theorem v3570 : ¬P 15032385537 1543503906 :=
  win 1409286144 (j 33 z (j 31 z o)) (by decide +kernel)
private theorem v3571 : ¬P 15166603265 1413480482 :=
  win 1413480448 (j 27 z (j 33 z (j 31 z o))) (by decide +kernel)
private theorem v3572 : ¬P 16341008385 275775522 :=
  win 1048576 (j 25 (j 1 z (j 5 z (j 21 (j 28 (j 22 (r v3569) z) (j 22 (r v3570) (r v3571))) z))) o) (by decide +kernel)
private theorem v3573 : ¬P 3221225473 4395630626 :=
  win 4362076160 (j 31 z o) (by decide +kernel)
private theorem v3574 : ¬P 3254779905 4363124770 :=
  win 4363124736 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem v3575 : ¬P 7516192769 8824815650 :=
  win 8757706752 (j 32 z (j 30 z o)) (by decide +kernel)
private theorem v3576 : ¬P 7549747201 8792309794 :=
  win 68157440 (j 31 z (j 25 z o)) (by decide +kernel)
private theorem v3577 : ¬P 3288334337 4464836642 :=
  win 169869312 (j 26 z (j 30 z o)) (by decide +kernel)
private theorem v3578 : ¬P 3321888769 4432330786 :=
  win 4296015872 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem v3579 : ¬P 16343105537 273743906 :=
  win 272695296 (j 27 (j 1 z (j 5 z (j 21 (j 33 (j 20 (r v3573) (r v3574)) z) z))) (j 21 (j 1 z (j 5 z (j 33 z (j 20 (r v3575) (r v3576))))) (j 33 (j 1 z (j 5 z (j 20 (r v3577) (r v3578)))) o))) (by decide +kernel)
private theorem v3580 : ¬P 13958643713 2583691298 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem v3581 : ¬P 14227079169 2323644450 :=
  win 142606336 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem v3582 : ¬P 16609443841 15728674 :=
  win 2097152 (j 26 (j 1 z (j 5 z (j 22 (j 20 (j 23 (r v3580) (r v3581)) z) z))) o) (by decide +kernel)
private theorem v3583 : ¬P 7583301633 8759803938 :=
  win 8759803904 (j 26 z (j 32 z (j 30 z o))) (by decide +kernel)
private theorem v3584 : ¬P 16106127361 503316514 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem v3585 : ¬P 16240345089 373293090 :=
  win 339738624 (j 31 z (j 27 z (j 33 z o))) (by decide +kernel)
private theorem v3586 : ¬P 16611540993 13697058 :=
  win 9502720 (j 28 (j 1 z (j 5 z (j 22 (j 25 (j 21 (r v3569) z) (j 21 (r v3575) (r v3583))) z))) (j 25 (j 1 z (j 5 z (j 21 (j 22 (r v3570) (r v3571)) z))) (j 21 (j 1 z (j 5 z (j 22 (r v3584) (r v3585)))) o))) (by decide +kernel)
private theorem v3587 : ¬P 16173236225 438304802 :=
  win 169869312 (j 32 z (j 26 z (j 30 z o))) (by decide +kernel)
private theorem v3588 : ¬P 16613638145 11665442 :=
  win 9568256 (j 28 (j 1 z (j 5 z (j 22 (j 25 (j 21 (r v3569) z) (j 21 (r v3575) (r v3583))) z))) (j 25 (j 1 z (j 5 z (j 21 (j 22 (r v3570) (r v3571)) z))) (j 22 (j 1 z (j 5 z (j 21 (r v3584) (r v3587)))) o))) (by decide +kernel)
private theorem v3589 : ¬P 16615735297 9633826 :=
  win 9633792 (j 28 (j 1 z (j 5 z (j 22 (j 25 (j 21 (r v3569) z) (j 21 (r v3575) (r v3583))) z))) (j 25 (j 1 z (j 5 z (j 21 (j 22 (r v3570) (r v3571)) z))) (j 22 (j 1 z (j 5 z (j 21 (r v3584) (r v3587)))) (j 21 (j 1 z (j 5 z (r v3585))) o)))) (by decide +kernel)
private theorem v3590 : ¬P 16616816641 8586274 :=
  win 1024 (j 15 (j 1 z (j 5 z (j 23 (j 17 (j 16 (r v3572) (r v3579)) z) (j 17 (j 16 (r v3582) (r v3586)) (j 16 (r v3588) (r v3589)))))) o) (by decide +kernel)
private theorem v3591 : ¬P 11811160065 4664066082 :=
  win 33554432 (j 30 z o) (by decide +kernel)
private theorem v3592 : ¬P 16374562817 243269666 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem v3593 : ¬P 16441671681 178257954 :=
  win 178257920 (j 32 z (j 28 z (j 26 z (j 30 z o)))) (by decide +kernel)
private theorem v3594 : ¬P 16476274689 144736290 :=
  win 32768 (j 20 (j 1 z (j 5 z (j 27 (j 23 (j 21 (r v3591) z) z) (j 23 (j 21 (r v3584) (r v3587)) (j 21 (r v3592) (r v3593)))))) o) (by decide +kernel)
private theorem v3595 : ¬P 7549779969 8792376354 :=
  win 67108864 (j 31 z (j 25 z o)) (by decide +kernel)
private theorem v3596 : ¬P 1107296257 2215641122 :=
  win 68157440 (j 25 z o) (by decide +kernel)
private theorem v3597 : ¬P 1174405121 2284847138 :=
  win 2283798528 (j 26 z (j 30 z o)) (by decide +kernel)
private theorem v3598 : ¬P 1108344833 2216722466 :=
  win 2149613568 (j 20 z (j 30 z o)) (by decide +kernel)
private theorem v3599 : ¬P 1175453697 2283831330 :=
  win 2283831296 (j 20 z (j 26 z (j 30 z o))) (by decide +kernel)
private theorem v3600 : ¬P 7617904641 8726282274 :=
  win 8589934592 (j 32 (j 1 z (j 5 z (j 21 (j 15 (j 27 (r v3596) z) z) (j 15 (j 27 z (r v3597)) (j 27 (r v3598) (r v3599)))))) o) (by decide +kernel)
private theorem v3601 : ¬P 7617937409 8726316066 :=
  win 8590001152 (j 15 (j 1 z (j 5 z (j 21 (j 27 (j 32 (r v3596) (r v3574)) z) (j 27 z (j 32 (r v3597) (r v3578)))))) (j 32 (j 21 z (j 1 z (j 5 z (j 27 (r v3598) (r v3599))))) o)) (by decide +kernel)
private theorem v3602 : ¬P 16476307457 144770082 :=
  win 8388608 (j 28 (j 27 z (j 1 z (j 5 z (j 21 (j 10 z (j 16 z (r v3595))) (j 10 (j 16 (r v3600) z) (j 16 z (r v3601))))))) o) (by decide +kernel)
private theorem v3603 : ¬P 16625205249 459810 :=
  win 131072 (j 22 (j 1 z (j 5 z (j 18 (j 10 (j 16 (r v3594) z) (j 16 z (r v3602))) z))) o) (by decide +kernel)
private theorem v3604 : ¬P 16342056961 274759714 :=
  win 272662528 (j 27 (j 1 z (j 5 z (j 21 (j 33 (j 20 (r v3573) (r v3574)) z) z))) (j 20 (j 1 z (j 5 z (j 21 (j 33 z (r v3575)) (j 33 (r v3577) (r v3583))))) (j 33 (j 1 z (j 5 z (j 21 z (r v3578)))) o))) (by decide +kernel)
private theorem v3605 : ¬P 16139681793 470810658 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem v3606 : ¬P 16273899521 340787234 :=
  win 340787200 (j 31 z (j 27 z (j 25 z (j 33 z o)))) (by decide +kernel)
private theorem v3607 : ¬P 16344154113 272728098 :=
  win 65536 (j 21 (j 1 z (j 5 z (j 15 (j 28 (j 22 (r v3576) z) (j 22 (r v3605) (r v3606))) z))) o) (by decide +kernel)
private theorem v3608 : ¬P 11844714497 4631560226 :=
  win 68157440 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem v3609 : ¬P 11845763073 4632641570 :=
  win 67108864 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem v3610 : ¬P 16610492417 14712866 :=
  win 4194304 (j 27 (j 1 z (j 5 z (j 23 (j 15 (j 21 (r v3608) z) (j 21 z (r v3609))) z))) o) (by decide +kernel)
private theorem v3611 : ¬P 16408117249 210763810 :=
  win 68157440 (j 31 z (j 25 z o)) (by decide +kernel)
private theorem v3612 : ¬P 16612589569 12681250 :=
  win 4259840 (j 27 (j 1 z (j 5 z (j 23 (j 15 (j 21 (r v3608) z) (j 21 z (r v3609))) z))) (j 21 (j 1 z (j 5 z (j 15 (j 23 (r v3605) (r v3611)) z))) o)) (by decide +kernel)
private theorem v3613 : ¬P 16625336321 332834 :=
  win 267264 (j 23 (j 1 z (j 5 z (j 17 (j 16 (j 15 (r v3572) (r v3604)) (j 15 (r v3579) (r v3607))) z))) (j 17 (j 1 z (j 5 z (j 16 (j 15 (r v3582) (r v3610)) (j 15 (r v3586) (r v3612))))) (j 15 (j 1 z (j 5 z (j 16 (r v3588) (r v3589)))) o))) (by decide +kernel)
private theorem v3614 : ¬P 16625404961 266306 :=
  win 64 (j 5 z (j 11 (j 1 z (j 18 (j 12 (r v3590) z) (j 12 (r v3603) (r v3613)))) o)) (by decide +kernel)
private theorem v3615 : ¬P 16476274688 144736256 :=
  win 32768 (j 20 (j 27 (j 23 (j 21 (r v680) z) z) (j 23 (j 21 (r v682) (r v688)) (j 21 (r v684) (r v818)))) o) (by decide +kernel)
private theorem v3616 : ¬P 7549779968 8792376320 :=
  win 67108864 (j 31 z (j 25 z o)) (by decide +kernel)
private theorem v3617 : ¬P 3221225472 4395630592 :=
  win 4362076160 (j 31 z o) (by decide +kernel)
private theorem v3618 : ¬P 3288334336 4464836608 :=
  win 4294967296 (j 31 z o) (by decide +kernel)
private theorem v3619 : ¬P 7617904640 8726282240 :=
  win 32768 (j 20 (j 27 (j 21 (j 33 (r v3617) z) z) (j 21 (j 33 z (r v675)) (j 33 (r v3618) (r v676)))) o) (by decide +kernel)
private theorem v3620 : ¬P 1107296256 2215641088 :=
  win 2147483648 (j 30 z o) (by decide +kernel)
private theorem v3621 : ¬P 3254779904 4363124736 :=
  win 4363124736 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem v3622 : ¬P 1174405120 2284847104 :=
  win 1048576 (j 25 z o) (by decide +kernel)
private theorem v3623 : ¬P 3321888768 4432330752 :=
  win 4296015872 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem v3624 : ¬P 1108344832 2216722432 :=
  win 67108864 (j 25 z o) (by decide +kernel)
private theorem v3625 : ¬P 1175453696 2283831296 :=
  win 2283831296 (j 20 z (j 26 z (j 30 z o))) (by decide +kernel)
private theorem v3626 : ¬P 7617937408 8726316032 :=
  win 8590001152 (j 15 (j 21 (j 27 (j 32 (r v3620) (r v3621)) z) (j 27 z (j 32 (r v3622) (r v3623)))) (j 32 (j 21 z (j 27 (r v3624) (r v3625))) o)) (by decide +kernel)
private theorem v3627 : ¬P 16476307456 144770048 :=
  win 8388608 (j 28 (j 27 z (j 21 (j 10 z (j 16 z (r v3616))) (j 10 (j 16 (r v3619) z) (j 16 z (r v3626))))) o) (by decide +kernel)
private theorem v3628 : ¬P 11845763072 4632641536 :=
  win 67108864 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem v3629 : ¬P 16610492416 14712832 :=
  win 4194304 (j 27 (j 23 (j 15 (j 21 (r v681) z) (j 21 z (r v3628))) z) o) (by decide +kernel)
private theorem v3630 : ¬P 16273899520 340787200 :=
  win 340787200 (j 31 z (j 27 z (j 25 z (j 33 z o)))) (by decide +kernel)
private theorem v3631 : ¬P 16508780544 113246208 :=
  win 33554432 (j 30 (j 23 (j 22 (j 26 (r v655) z) (j 26 z (r v657))) (j 22 (j 26 (r v660) z) (j 26 z (r v665)))) o) (by decide +kernel)
private theorem v3632 : ¬P 16618881024 6586368 :=
  win 2392064 (j 26 (j 22 (j 20 (j 23 (r v678) (r v652)) z) z) (j 23 (j 22 (j 20 (r v682) (r v683)) (j 20 (r v689) (r v3630))) (j 20 (j 22 (r v684) (r v3631)) o))) (by decide +kernel)
private theorem v3633 : ¬P 16612589568 12681216 :=
  win 4259840 (j 27 (j 23 (j 15 (j 21 (r v681) z) (j 21 z (r v3628))) z) (j 21 (j 15 (j 23 (r v683) (r v685)) z) o)) (by decide +kernel)
private theorem v3634 : ¬P 16620978176 4554752 :=
  win 32768 (j 20 (j 16 (j 22 (j 18 (r v818) z) (j 18 (r v677) (r v817))) z) o) (by decide +kernel)
private theorem v3635 : ¬P 16625271808 395296 :=
  win 133152 (j 22 (j 18 (j 10 (j 16 (r v3615) z) (j 16 z (r v3627))) z) (j 16 (j 10 (j 18 (r v3629) (r v3632)) z) (j 10 (j 18 (r v3633) (r v3634)) o))) (by decide +kernel)
private theorem v3636 : ¬P 7549747200 8792309760 :=
  win 68157440 (j 31 z (j 25 z o)) (by decide +kernel)
private theorem v3637 : ¬P 7620001792 8728444928 :=
  win 4259840 (j 21 (j 15 (j 27 (j 33 (r v3621) z) (j 33 z (r v3636))) z) o) (by decide +kernel)
private theorem v3638 : ¬P 7620034560 8728413184 :=
  win 8594195456 (j 21 (j 15 (j 27 (j 32 (r v3620) (r v3621)) z) z) (j 15 (j 27 z (j 32 (r v3622) (r v3623))) (j 32 (j 27 (r v3624) (r v3625)) o))) (by decide +kernel)
private theorem v3639 : ¬P 16612622336 12649472 :=
  win 8388608 (j 28 (j 16 (j 10 (j 22 (r v3619) z) z) (j 10 (j 22 z (r v3637)) (j 22 (r v3626) (r v3638)))) o) (by decide +kernel)
private theorem v3640 : ¬P 16625533952 141344 :=
  win 141344 (j 22 (j 18 (j 10 (j 16 (r v3615) z) (j 16 z (r v3627))) z) (j 16 (j 10 (j 18 (r v3629) (r v3632)) z) (j 10 (j 18 (r v3633) (r v3634)) (j 18 (r v3639) o)))) (by decide +kernel)
private theorem v3641 : ¬P 11844747264 4631626752 :=
  win 67108864 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem v3642 : ¬P 16139714560 470877184 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem v3643 : ¬P 11845795840 4632675328 :=
  win 66560 (j 15 (j 26 z (j 32 z (j 28 z (j 21 (r v681) z)))) o) (by decide +kernel)
private theorem v3644 : ¬P 16344186880 272696320 :=
  win 4194304 (j 21 (j 10 z (j 16 z (j 28 (j 27 z (r v3616)) (j 27 (r v3641) (r v3642))))) (j 27 (j 28 z (j 10 (j 16 (r v3628) z) (j 16 z (r v3643)))) o)) (by decide +kernel)
private theorem v3645 : ¬P 16207839232 404783104 :=
  win 268468224 (j 20 (j 27 (j 21 (j 33 (r v3617) z) z) (j 21 (j 33 z (r v675)) (j 33 (r v3618) (r v676)))) (j 33 (j 21 (j 27 (r v3621) z) (j 27 z (r v3623))) o)) (by decide +kernel)
private theorem v3646 : ¬P 16342056960 274759680 :=
  win 272662528 (j 27 (j 21 (j 33 (j 20 (r v3617) (r v3621)) z) z) (j 20 (j 21 (j 33 z (r v675)) (j 33 (r v3618) (r v676))) (j 33 (j 21 z (r v3623)) o))) (by decide +kernel)
private theorem v3647 : ¬P 16344154112 272728064 :=
  win 65536 (j 21 (j 15 (j 28 (j 22 (r v3636) z) (j 22 (r v683) (r v3630))) z) o) (by decide +kernel)
private theorem v3648 : ¬P 16344187904 272697376 :=
  win 2080 (j 10 (j 22 (j 16 (j 28 (r v3619) (r v3645)) z) (j 28 (j 16 z (r v3637)) (j 16 (r v3646) (r v3647)))) o) (by decide +kernel)
private theorem v3649 : ¬P 16612623360 12650528 :=
  win 8390688 (j 28 (j 16 (j 10 (j 22 (r v3619) z) z) (j 10 (j 22 z (r v3637)) (j 22 (r v3626) (r v3638)))) (j 10 (j 22 (j 16 (r v3645) z) (j 16 (r v3646) (r v3647))) o)) (by decide +kernel)
private theorem v3650 : ¬P 7618953216 8729460736 :=
  win 4259840 (j 21 (j 20 (j 27 (j 33 (r v3617) z) (j 33 z (r v675))) (j 27 (j 33 (r v3621) z) (j 33 z (r v3636)))) o) (by decide +kernel)
private theorem v3651 : ¬P 16343105536 273743872 :=
  win 272695296 (j 27 (j 21 (j 33 (j 20 (r v3617) (r v3621)) z) z) (j 21 (j 33 z (j 20 (r v675) (r v3636))) (j 33 (j 20 (r v3618) (r v3623)) o))) (by decide +kernel)
private theorem v3652 : ¬P 16344252416 272763904 :=
  win 1024 (j 15 (j 22 z (j 11 (j 17 (j 28 (r v3650) (r v3651)) z) z)) o) (by decide +kernel)
private theorem v3653 : ¬P 16344253440 272762912 :=
  win 133152 (j 16 (j 10 (j 28 (j 22 (r v3619) z) (j 22 (r v3645) (r v3646))) z) (j 10 (j 22 z (j 28 (r v3637) (r v3647))) o)) (by decide +kernel)
private theorem v3654 : ¬P 16625402880 268320 :=
  win 266240 (j 17 (j 5 (j 11 (j 23 (r v3644) (r v3639)) z) (j 11 z (j 23 (r v3648) (r v3649)))) (j 23 (j 11 z (j 5 (r v3652) (r v3653))) o)) (by decide +kernel)
private theorem v3655 : ¬P 16625172480 491520 :=
  win 32768 (j 20 (j 16 (j 18 (j 17 (r v677) (r v672)) (j 17 (r v817) (r v819))) z) o) (by decide +kernel)
private theorem v3656 : ¬P 34668544 1143113728 :=
  win 1140850688 (j 25 z o) (by decide +kernel)
private theorem v3657 : ¬P 3255894016 4364339200 :=
  win 4294967296 (j 31 (j 15 z (j 21 z (j 11 z (j 17 z (j 26 z (r v3656)))))) o) (by decide +kernel)
private theorem v3658 : ¬P 3323002880 4431448064 :=
  win 4294967296 (j 31 (j 15 z (j 21 z (j 11 z (j 17 z (j 27 (r v3656) z))))) o) (by decide +kernel)
private theorem v3659 : ¬P 16344219648 272795648 :=
  win 272629760 (j 21 z (j 27 (j 15 z (j 11 z (j 17 z (j 33 (r v3657) z)))) (j 33 (j 15 z (j 11 z (j 17 z (r v3658)))) o))) (by decide +kernel)
private theorem v3660 : ¬P 16625238016 428032 :=
  win 262144 (j 23 (j 15 (j 11 (j 17 (r v3651) z) z) (j 11 (j 17 (r v3647) z) (j 17 z (r v3659)))) o) (by decide +kernel)
private theorem v3661 : ¬P 276955136 8728678400 :=
  win 8724152320 (j 28 z o) (by decide +kernel)
private theorem v3662 : ¬P 13161857024 2286227456 :=
  win 2147483648 (j 32 (j 18 z (j 22 z (j 12 z (j 16 z (j 27 z (r v3661)))))) o) (by decide +kernel)
private theorem v3663 : ¬P 13296074752 2219118592 :=
  win 2147483648 (j 32 (j 18 z (j 22 z (j 12 z (j 16 z (j 26 (r v3661) z))))) o) (by decide +kernel)
private theorem v3664 : ¬P 16588603392 35983360 :=
  win 35651584 (j 22 z (j 26 (j 18 z (j 12 z (j 16 z (j 30 (r v3662) z)))) (j 30 (j 18 z (j 12 z (j 16 z (r v3663)))) o))) (by decide +kernel)
private theorem v3665 : ¬P 16625303552 364544 :=
  win 32768 (j 20 (j 18 (j 12 (j 16 (r v672) z) z) (j 12 (j 16 (r v819) z) (j 16 z (r v3664)))) o) (by decide +kernel)
private theorem v3666 : ¬P 16614686720 10649600 :=
  win 2260992 (j 26 (j 22 (j 20 (j 23 (r v678) (r v652)) z) z) (j 22 (j 23 (j 20 (r v682) (r v683)) (j 20 (r v684) (r v685))) (j 20 (j 23 (r v689) (r v3631)) o))) (by decide +kernel)
private theorem v3667 : ¬P 16622026752 3538944 :=
  win 2228224 (j 26 (j 20 (j 18 (j 22 (r v652) z) (j 22 z (r v651))) z) (j 22 (j 18 (j 20 (r v684) (r v685)) z) o)) (by decide +kernel)
private theorem v3668 : ¬P 16341008384 275775488 :=
  win 1048576 (j 25 (j 21 (j 28 (j 22 (r v674) z) (j 22 (r v656) (r v658))) z) o) (by decide +kernel)
private theorem v3669 : ¬P 16623075328 2523136 :=
  win 262144 (j 23 (j 17 (j 21 (j 15 (r v3630) z) (j 15 (r v3668) (r v3646))) z) o) (by decide +kernel)
private theorem v3670 : ¬P 16625369088 301056 :=
  win 2048 (j 16 (j 12 (j 18 (j 15 (r v687) (r v3666)) (j 15 (r v3667) (r v3669))) z) o) (by decide +kernel)
private theorem v3671 : ¬P 16550723584 72613888 :=
  win 262144 (j 23 (j 26 (j 22 (j 20 (r v678) z) z) (j 22 (j 20 (r v682) (r v683)) (j 20 (r v689) (r v3630)))) o) (by decide +kernel)
private theorem v3672 : ¬P 16550985728 72491008 :=
  win 1048576 (j 25 (j 26 z (j 22 (j 13 z (j 17 z (r v649))) (j 13 (j 17 (r v659) z) (j 17 z (r v668))))) o) (by decide +kernel)
private theorem v3673 : ¬P 16625434624 237568 :=
  win 65536 (j 21 (j 15 (j 13 (j 17 (r v3671) z) (j 17 z (r v3672))) z) o) (by decide +kernel)
private theorem v3674 : ¬P 16617832448 7602176 :=
  win 2097152 (j 26 (j 20 (j 18 (j 22 (r v652) z) (j 22 z (r v651))) z) o) (by decide +kernel)
private theorem v3675 : ¬P 16625500160 174080 :=
  win 43008 (j 20 (j 16 (j 18 (j 17 (r v677) (r v672)) (j 17 (r v817) (r v819))) z) (j 18 (j 17 (j 16 (r v679) (r v686)) (j 16 (r v687) (r v690))) (j 16 (j 17 (r v3674) (r v3667)) o))) (by decide +kernel)
private theorem v3676 : ¬P 16206790656 405798912 :=
  win 268435456 (j 33 (j 21 (j 27 (j 20 (r v3617) (r v3621)) z) (j 27 z (j 20 (r v3618) (r v3623)))) o) (by decide +kernel)
private theorem v3677 : ¬P 16619929600 5570560 :=
  win 4521984 (j 27 (j 23 (j 21 (j 20 (r v680) (r v681)) z) z) (j 23 (j 21 (j 20 (r v682) (r v683)) (j 20 (r v688) (r v3676))) (j 21 (j 20 (r v684) (r v685)) o))) (by decide +kernel)
private theorem v3678 : ¬P 16625565696 110592 :=
  win 4096 (j 17 (j 13 (j 16 (j 15 (r v3674) (r v3632)) (j 15 (r v3677) (r v3634))) z) o) (by decide +kernel)
private theorem v3679 : ¬P 16625631232 47104 :=
  win 4096 (j 17 (j 13 (j 11 (j 15 (r v3677) (r v3634)) z) z) o) (by decide +kernel)
private theorem v3680 : ¬P 16625665024 14368 :=
  win 32 (j 10 (j 13 (j 12 (j 11 (r v3655) (r v3660)) (j 11 (r v3665) (r v3670))) (j 12 (j 11 (r v3673) (r v3675)) (j 11 (r v3678) (r v3679)))) o) (by decide +kernel)
private theorem v3681 : ¬P 16616849408 8554496 :=
  win 2048 (j 16 (j 23 (j 17 (j 15 (r v3668) (r v3646)) z) (j 17 (j 15 (r v679) (r v3629)) (j 15 (r v687) (r v3666)))) o) (by decide +kernel)
private theorem v3682 : ¬P 16625404928 266336 :=
  win 32 (j 10 (j 6 (j 18 (j 12 (r v3681) z) (j 12 (r v3660) (r v3670))) z) o) (by decide +kernel)
private theorem v3683 : ¬P 16625667072 12384 :=
  win 32 (j 10 (j 6 (j 13 (j 12 (r v3660) (r v3670)) (j 12 (r v3675) (r v3679))) z) o) (by decide +kernel)
private theorem v3684 : ¬P 16625667105 12354 :=
  win 2 (j 0 (j 12 (j 6 (j 13 (r v3635) (r v3640)) z) (j 6 (j 13 (r v3654) (r v3680)) (j 13 (r v3682) (r v3683)))) o) (by decide +kernel)
private theorem v3685 : ¬P 16625404963 266308 :=
  win 68 (j 5 z (j 1 z (j 11 (j 18 (j 12 (r v3590) z) (j 12 (r v3603) (r v3613))) o))) (by decide +kernel)
private theorem v3686 : ¬P 16550723585 72613922 :=
  win 262144 (j 23 (j 1 z (j 5 z (j 26 (j 22 (j 20 (r v3580) z) z) (j 22 (j 20 (r v3584) (r v3605)) (j 20 (r v3585) (r v3606)))))) o) (by decide +kernel)
private theorem v3687 : ¬P 15301083137 1283596322 :=
  win 134217728 (j 32 z (j 28 z o)) (by decide +kernel)
private theorem v3688 : ¬P 8858370049 4437573666 :=
  win 142606336 (j 28 z o) (by decide +kernel)
private theorem v3689 : ¬P 8992587777 4374659106 :=
  win 4366270464 (j 27 z (j 33 z o)) (by decide +kernel)
private theorem v3690 : ¬P 8866758657 4433641506 :=
  win 4299423744 (j 23 z (j 33 z o)) (by decide +kernel)
private theorem v3691 : ¬P 9000976385 4366532642 :=
  win 4366532608 (j 23 z (j 27 z (j 33 z o))) (by decide +kernel)
private theorem v3692 : ¬P 15443427329 1145307170 :=
  win 1073741824 (j 31 (j 1 z (j 5 z (j 22 (j 18 (j 26 (r v3688) z) z) (j 18 (j 26 z (r v3689)) (j 26 (r v3690) (r v3691)))))) o) (by decide +kernel)
private theorem v3693 : ¬P 13153337345 2290090018 :=
  win 2290089984 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem v3694 : ¬P 13287555073 2227175458 :=
  win 2155872256 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem v3695 : ¬P 15443689473 1145184290 :=
  win 1073881088 (j 18 (j 1 z (j 5 z (j 22 (j 26 (j 31 (r v3688) (r v3693)) z) (j 26 z (j 31 (r v3689) (r v3694)))))) (j 31 (j 22 z (j 1 z (j 5 z (j 26 (r v3690) (r v3691))))) o)) (by decide +kernel)
private theorem v3696 : ¬P 16550985729 72491042 :=
  win 1048576 (j 25 (j 26 z (j 1 z (j 5 z (j 22 (j 13 z (j 17 z (r v3687))) (j 13 (j 17 (r v3692) z) (j 17 z (r v3695))))))) o) (by decide +kernel)
private theorem v3697 : ¬P 14235467777 2319712290 :=
  win 134217728 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem v3698 : ¬P 16617832449 7602210 :=
  win 2097152 (j 26 (j 1 z (j 5 z (j 20 (j 18 (j 22 (r v3581) z) (j 22 z (r v3697))) z))) o) (by decide +kernel)
private theorem v3699 : ¬P 16622026753 3538978 :=
  win 2228224 (j 26 (j 1 z (j 5 z (j 20 (j 18 (j 22 (r v3581) z) (j 22 z (r v3697))) z))) (j 22 (j 1 z (j 5 z (j 18 (j 20 (r v3592) (r v3611)) z))) o)) (by decide +kernel)
private theorem v3700 : ¬P 15300820993 1283457058 :=
  win 142606336 (j 32 z (j 28 z o)) (by decide +kernel)
private theorem v3701 : ¬P 15447621633 1143341090 :=
  win 2228224 (j 22 (j 1 z (j 5 z (j 18 (j 26 (j 30 (r v3693) z) (j 30 z (r v3700))) z))) o) (by decide +kernel)
private theorem v3702 : ¬P 15447883777 1143087138 :=
  win 1075978240 (j 22 (j 1 z (j 5 z (j 18 (j 26 (j 31 (r v3688) (r v3693)) z) z))) (j 18 (j 1 z (j 5 z (j 26 z (j 31 (r v3689) (r v3694))))) (j 31 (j 1 z (j 5 z (j 26 (r v3690) (r v3691)))) o))) (by decide +kernel)
private theorem v3703 : ¬P 16622288897 3285026 :=
  win 1048576 (j 25 (j 1 z (j 5 z (j 17 (j 13 (j 21 (r v3692) z) z) (j 13 (j 21 z (r v3701)) (j 21 (r v3695) (r v3702)))))) o) (by decide +kernel)
private theorem v3704 : ¬P 16625467393 205858 :=
  win 66560 (j 21 (j 1 z (j 5 z (j 15 (j 13 (j 17 (r v3686) z) (j 17 z (r v3696))) z))) (j 15 (j 1 z (j 5 z (j 17 (j 13 (r v3698) z) (j 13 (r v3699) (r v3703))))) o)) (by decide +kernel)
private theorem v3705 : ¬P 12884901889 2550136866 :=
  win 2281701376 (j 32 z o) (by decide +kernel)
private theorem v3706 : ¬P 13019119617 2487222306 :=
  win 339738624 (j 27 z (j 33 z o)) (by decide +kernel)
private theorem v3707 : ¬P 16508780545 113246242 :=
  win 33554432 (j 30 (j 1 z (j 5 z (j 23 (j 22 (j 26 (r v3705) z) (j 26 z (r v3706))) (j 22 (j 26 (r v3693) z) (j 26 z (r v3694)))))) o) (by decide +kernel)
private theorem v3708 : ¬P 16618881025 6586402 :=
  win 2392064 (j 26 (j 1 z (j 5 z (j 22 (j 20 (j 23 (r v3580) (r v3581)) z) z))) (j 23 (j 1 z (j 5 z (j 22 (j 20 (r v3584) (r v3605)) (j 20 (r v3585) (r v3606))))) (j 20 (j 1 z (j 5 z (j 22 (r v3592) (r v3707)))) o))) (by decide +kernel)
private theorem v3709 : ¬P 16625598465 78882 :=
  win 70656 (j 21 (j 1 z (j 5 z (j 15 (j 13 (j 17 (r v3686) z) (j 17 z (r v3696))) z))) (j 17 (j 1 z (j 5 z (j 13 (j 15 (r v3698) (r v3708)) z))) (j 15 (j 1 z (j 5 z (j 13 (r v3699) (r v3703)))) o))) (by decide +kernel)
private theorem v3710 : ¬P 16625667107 12356 :=
  win 68 (j 5 z (j 1 z (j 11 (j 13 (j 12 (r v3603) (r v3613)) (j 12 (r v3704) (r v3709))) o))) (by decide +kernel)
private theorem v3711 : ¬P 16344187936 272697409 :=
  win 2048 (j 10 z o) (by decide +kernel)
private theorem v3712 : ¬P 16612623392 12650561 :=
  win 2048 (j 10 z o) (by decide +kernel)
private theorem v3713 : ¬P 7549748224 8792344608 :=
  win 68157440 (j 31 z (j 25 z o)) (by decide +kernel)
private theorem v3714 : ¬P 16139682816 470845472 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem v3715 : ¬P 16273900544 340822048 :=
  win 340787200 (j 31 z (j 27 z (j 25 z (j 33 z o)))) (by decide +kernel)
private theorem v3716 : ¬P 16344189984 272699457 :=
  win 69697 (j 15 z (j 5 z (j 11 z (j 21 (j 28 (j 22 (r v3713) z) (j 22 (r v3714) (r v3715))) o)))) (by decide +kernel)
private theorem v3717 : ¬P 1107297280 2215675936 :=
  win 68157440 (j 25 z o) (by decide +kernel)
private theorem v3718 : ¬P 1108345856 2216724512 :=
  win 67108864 (j 25 z o) (by decide +kernel)
private theorem v3719 : ¬P 1175454720 2283833376 :=
  win 2283798528 (j 20 z (j 26 z (j 30 z o))) (by decide +kernel)
private theorem v3720 : ¬P 7617905664 8726284320 :=
  win 8589934592 (j 32 (j 15 z (j 5 z (j 11 z (j 21 (j 27 (r v3717) z) (j 27 (r v3718) (r v3719)))))) o) (by decide +kernel)
private theorem v3721 : ¬P 16612625440 12652609 :=
  win 8458305 (j 15 z (j 5 z (j 11 z (j 21 (j 28 (j 22 (r v3713) z) (j 22 (r v3714) (r v3715))) (j 28 (j 22 (r v3720) z) o))))) (by decide +kernel)
private theorem v3722 : ¬P 16344187937 272697410 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem v3723 : ¬P 16612623393 12650562 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem v3724 : ¬P 7549748225 8792344610 :=
  win 68157440 (j 31 z (j 25 z o)) (by decide +kernel)
private theorem v3725 : ¬P 16139682817 470845474 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem v3726 : ¬P 16273900545 340822050 :=
  win 340787200 (j 31 z (j 27 z (j 25 z (j 33 z o)))) (by decide +kernel)
private theorem v3727 : ¬P 16344189985 272699458 :=
  win 69696 (j 5 z (j 15 z (j 11 z (j 21 (j 1 z (j 28 (j 22 (r v3724) z) (j 22 (r v3725) (r v3726)))) o)))) (by decide +kernel)
private theorem v3728 : ¬P 1107297281 2215675938 :=
  win 68157440 (j 25 z o) (by decide +kernel)
private theorem v3729 : ¬P 1108345857 2216724514 :=
  win 67108864 (j 25 z o) (by decide +kernel)
private theorem v3730 : ¬P 1175454721 2283833378 :=
  win 2283798528 (j 20 z (j 26 z (j 30 z o))) (by decide +kernel)
private theorem v3731 : ¬P 7617905665 8726284322 :=
  win 8589934592 (j 32 (j 5 z (j 15 z (j 1 z (j 11 z (j 21 (j 27 (r v3728) z) (j 27 (r v3729) (r v3730))))))) o) (by decide +kernel)
private theorem v3732 : ¬P 16612625441 12652610 :=
  win 8458304 (j 5 z (j 15 z (j 11 z (j 21 (j 1 z (j 28 (j 22 (r v3724) z) (j 22 (r v3725) (r v3726)))) (j 28 (j 1 z (j 22 (r v3731) z)) o))))) (by decide +kernel)
private theorem v3733 : ¬P 16344188001 272697474 :=
  win 2178 (j 10 z (j 0 z (j 6 z o))) (by decide +kernel)
private theorem v3734 : ¬P 16612623457 12650626 :=
  win 2178 (j 10 z (j 0 z (j 6 z o))) (by decide +kernel)
private theorem v3735 : ¬P 7549748256 8792344641 :=
  win 34816 (j 10 z o) (by decide +kernel)
private theorem v3736 : ¬P 11844715552 4631595073 :=
  win 34816 (j 10 z o) (by decide +kernel)
private theorem v3737 : ¬P 16139682848 470845505 :=
  win 34816 (j 10 z o) (by decide +kernel)
private theorem v3738 : ¬P 7549781024 8792377409 :=
  win 65601 (j 5 z (j 15 z o)) (by decide +kernel)
private theorem v3739 : ¬P 11844748320 4631627841 :=
  win 65601 (j 5 z (j 15 z o)) (by decide +kernel)
private theorem v3740 : ¬P 16139715616 470878273 :=
  win 65601 (j 5 z (j 15 z o)) (by decide +kernel)
private theorem v3741 : ¬P 7549783072 8792379457 :=
  win 69697 (j 5 z (j 11 z (j 15 z o))) (by decide +kernel)
private theorem v3742 : ¬P 11844750368 4631629889 :=
  win 69697 (j 5 z (j 11 z (j 15 z o))) (by decide +kernel)
private theorem v3743 : ¬P 16139717664 470880321 :=
  win 69697 (j 5 z (j 11 z (j 15 z o))) (by decide +kernel)
private theorem v3744 : ¬P 7549748257 8792344642 :=
  win 34818 (j 0 z (j 10 z o)) (by decide +kernel)
private theorem v3745 : ¬P 11844715553 4631595074 :=
  win 34818 (j 0 z (j 10 z o)) (by decide +kernel)
private theorem v3746 : ¬P 16139682849 470845506 :=
  win 34818 (j 0 z (j 10 z o)) (by decide +kernel)
private theorem v3747 : ¬P 7549748321 8792344706 :=
  win 34946 (j 0 z (j 6 z (j 10 z o))) (by decide +kernel)
private theorem v3748 : ¬P 11844715617 4631595138 :=
  win 34946 (j 0 z (j 6 z (j 10 z o))) (by decide +kernel)
private theorem v3749 : ¬P 16139682913 470845570 :=
  win 34946 (j 0 z (j 6 z (j 10 z o))) (by decide +kernel)
private theorem v3750 : ¬P 7549781025 8792377410 :=
  win 2048 (j 10 z o) (by decide +kernel)
private theorem v3751 : ¬P 11844748321 4631627842 :=
  win 2048 (j 10 z o) (by decide +kernel)
private theorem v3752 : ¬P 16139715617 470878274 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem v3753 : ¬P 7549783073 8792379458 :=
  win 69696 (j 5 z (j 11 z (j 15 z o))) (by decide +kernel)
private theorem v3754 : ¬P 11844750369 4631629890 :=
  win 69696 (j 5 z (j 11 z (j 15 z o))) (by decide +kernel)
private theorem v3755 : ¬P 16139717665 470880322 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem v3756 : ¬P 7549781089 8792377474 :=
  win 2178 (j 10 z (j 0 z (j 6 z o))) (by decide +kernel)
private theorem v3757 : ¬P 11844748385 4631627906 :=
  win 2178 (j 10 z (j 0 z (j 6 z o))) (by decide +kernel)
private theorem v3758 : ¬P 16139715681 470878338 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem v3759 : ¬P 7549783137 8792379522 :=
  win 67108864 (j 31 z (j 25 z o)) (by decide +kernel)
private theorem v3760 : ¬P 11844750433 4631629954 :=
  win 67108864 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem v3761 : ¬P 16139717729 470880386 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem v3762 : ¬P 11845764128 4632643649 :=
  win 65 (j 5 z o) (by decide +kernel)
private theorem v3763 : ¬P 11845796896 4632676417 :=
  win 65601 (j 15 z (j 5 z o)) (by decide +kernel)
private theorem v3764 : ¬P 11845798944 4632678465 :=
  win 69697 (j 15 z (j 5 z (j 11 z o))) (by decide +kernel)
private theorem v3765 : ¬P 11845764129 4632643650 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem v3766 : ¬P 11845764193 4632643714 :=
  win 2178 (j 0 z (j 6 z (j 10 z o))) (by decide +kernel)
private theorem v3767 : ¬P 11845796897 4632676418 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem v3768 : ¬P 11845798945 4632678466 :=
  win 69696 (j 5 z (j 15 z (j 11 z o))) (by decide +kernel)
private theorem v3769 : ¬P 11845796961 4632676482 :=
  win 2178 (j 10 z (j 0 z (j 6 z o))) (by decide +kernel)
private theorem v3770 : ¬P 11845799009 4632678530 :=
  win 67108864 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem v3771 : ¬P 16344190049 272699522 :=
  win 4194304 (j 21 (j 1 (j 7 (j 16 (j 12 (j 28 (j 27 z (r v3735)) (j 27 (r v3736) (r v3737))) z) (j 12 (j 28 (j 27 z (r v3738)) (j 27 (r v3739) (r v3740))) (j 28 (j 27 z (r v3741)) (j 27 (r v3742) (r v3743))))) z) (j 16 (j 12 (j 7 (j 28 (j 27 z (r v3744)) (j 27 (r v3745) (r v3746))) (j 28 (j 27 z (r v3747)) (j 27 (r v3748) (r v3749)))) z) (j 7 (j 12 (j 28 (j 27 z (r v3750)) (j 27 (r v3751) (r v3752))) (j 28 (j 27 z (r v3753)) (j 27 (r v3754) (r v3755)))) (j 12 (j 28 (j 27 z (r v3756)) (j 27 (r v3757) (r v3758))) (j 28 (j 27 z (r v3759)) (j 27 (r v3760) (r v3761))))))) (j 27 (j 28 z (j 1 (j 7 (j 16 (j 12 (r v3762) z) (j 12 (r v3763) (r v3764))) z) (j 16 (j 12 (j 7 (r v3765) (r v3766)) z) (j 7 (j 12 (r v3767) (r v3768)) (j 12 (r v3769) (r v3770)))))) o)) (by decide +kernel)
private theorem v3772 : ¬P 7617905696 8726284353 :=
  win 65 (j 5 z o) (by decide +kernel)
private theorem v3773 : ¬P 7617905697 8726284354 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem v3774 : ¬P 7617905761 8726284418 :=
  win 2178 (j 0 z (j 6 z (j 10 z o))) (by decide +kernel)
private theorem v3775 : ¬P 7617938464 8726317121 :=
  win 65601 (j 15 z (j 5 z o)) (by decide +kernel)
private theorem v3776 : ¬P 7620035616 8728414273 :=
  win 2048 (j 10 z o) (by decide +kernel)
private theorem v3777 : ¬P 7617940512 8726319169 :=
  win 69697 (j 15 z (j 5 z (j 11 z o))) (by decide +kernel)
private theorem v3778 : ¬P 3254780928 4363159584 :=
  win 4363124736 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem v3779 : ¬P 7620037664 8728416321 :=
  win 4264001 (j 15 z (j 5 z (j 11 z (j 21 (j 27 (j 33 (r v3778) z) (j 33 z (r v3713))) o)))) (by decide +kernel)
private theorem v3780 : ¬P 7617938465 8726317122 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem v3781 : ¬P 7620035617 8728414274 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem v3782 : ¬P 7617940513 8726319170 :=
  win 69696 (j 5 z (j 15 z (j 11 z o))) (by decide +kernel)
private theorem v3783 : ¬P 3254780929 4363159586 :=
  win 4363124736 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem v3784 : ¬P 7620037665 8728416322 :=
  win 4264000 (j 5 z (j 15 z (j 11 z (j 21 (j 1 z (j 27 (j 33 (r v3783) z) (j 33 z (r v3724)))) o)))) (by decide +kernel)
private theorem v3785 : ¬P 7617938529 8726317186 :=
  win 2178 (j 10 z (j 0 z (j 6 z o))) (by decide +kernel)
private theorem v3786 : ¬P 7620035681 8728414338 :=
  win 2178 (j 10 z (j 0 z (j 6 z o))) (by decide +kernel)
private theorem v3787 : ¬P 1107297312 2215675969 :=
  win 68192256 (j 10 z (j 25 z o)) (by decide +kernel)
private theorem v3788 : ¬P 1108345888 2216724545 :=
  win 65 (j 5 z o) (by decide +kernel)
private theorem v3789 : ¬P 1175454752 2283833409 :=
  win 65 (j 5 z o) (by decide +kernel)
private theorem v3790 : ¬P 1107330080 2215708737 :=
  win 68223041 (j 5 z (j 15 z (j 25 z o))) (by decide +kernel)
private theorem v3791 : ¬P 1107332128 2215710785 :=
  win 68227137 (j 5 z (j 11 z (j 15 z (j 25 z o)))) (by decide +kernel)
private theorem v3792 : ¬P 1108378656 2216757313 :=
  win 65601 (j 15 z (j 5 z o)) (by decide +kernel)
private theorem v3793 : ¬P 1175487520 2283866177 :=
  win 65601 (j 15 z (j 5 z o)) (by decide +kernel)
private theorem v3794 : ¬P 1108380704 2216759361 :=
  win 69697 (j 15 z (j 5 z (j 11 z o))) (by decide +kernel)
private theorem v3795 : ¬P 1175489568 2283868225 :=
  win 69697 (j 15 z (j 5 z (j 11 z o))) (by decide +kernel)
private theorem v3796 : ¬P 1107297313 2215675970 :=
  win 68192258 (j 0 z (j 10 z (j 25 z o))) (by decide +kernel)
private theorem v3797 : ¬P 1107297377 2215676034 :=
  win 68192386 (j 0 z (j 6 z (j 10 z (j 25 z o)))) (by decide +kernel)
private theorem v3798 : ¬P 1108345889 2216724546 :=
  win 2149615618 (j 0 z (j 10 z (j 20 z (j 30 z o)))) (by decide +kernel)
private theorem v3799 : ¬P 1175454753 2283833410 :=
  win 2283833346 (j 0 z (j 10 z (j 20 z (j 26 z (j 30 z o))))) (by decide +kernel)
private theorem v3800 : ¬P 1108345953 2216724610 :=
  win 2149615746 (j 0 z (j 6 z (j 10 z (j 20 z (j 30 z o))))) (by decide +kernel)
private theorem v3801 : ¬P 1175454817 2283833474 :=
  win 2283833474 (j 0 z (j 6 z (j 10 z (j 20 z (j 26 z (j 30 z o)))))) (by decide +kernel)
private theorem v3802 : ¬P 1107330081 2215708738 :=
  win 68223040 (j 5 z (j 15 z (j 25 z o))) (by decide +kernel)
private theorem v3803 : ¬P 1107332129 2215710786 :=
  win 68227136 (j 5 z (j 11 z (j 15 z (j 25 z o)))) (by decide +kernel)
private theorem v3804 : ¬P 1107330145 2215708802 :=
  win 2147483648 (j 30 z o) (by decide +kernel)
private theorem v3805 : ¬P 1107332193 2215710850 :=
  win 2147483648 (j 30 z o) (by decide +kernel)
private theorem v3806 : ¬P 1108378657 2216757314 :=
  win 67108864 (j 25 z o) (by decide +kernel)
private theorem v3807 : ¬P 1175487521 2283866178 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem v3808 : ¬P 1108380705 2216759362 :=
  win 67108864 (j 25 z o) (by decide +kernel)
private theorem v3809 : ¬P 1175489569 2283868226 :=
  win 2283798528 (j 20 z (j 26 z (j 30 z o))) (by decide +kernel)
private theorem v3810 : ¬P 1108378721 2216757378 :=
  win 67108864 (j 25 z o) (by decide +kernel)
private theorem v3811 : ¬P 1175487585 2283866242 :=
  win 2283798528 (j 20 z (j 26 z (j 30 z o))) (by decide +kernel)
private theorem v3812 : ¬P 1108380769 2216759426 :=
  win 67108864 (j 25 z o) (by decide +kernel)
private theorem v3813 : ¬P 1175489633 2283868290 :=
  win 2283798528 (j 20 z (j 26 z (j 30 z o))) (by decide +kernel)
private theorem v3814 : ¬P 7617940577 8726319234 :=
  win 8589934592 (j 32 (j 1 (j 7 (j 16 (j 12 (j 21 (j 27 (r v3787) z) (j 27 (r v3788) (r v3789))) z) (j 21 (j 27 (j 12 (r v3790) (r v3791)) z) (j 12 (j 27 (r v3792) (r v3793)) (j 27 (r v3794) (r v3795))))) z) (j 16 (j 12 (j 21 (j 27 (j 7 (r v3796) (r v3797)) z) (j 7 (j 27 (r v3798) (r v3799)) (j 27 (r v3800) (r v3801)))) z) (j 21 (j 27 (j 7 (j 12 (r v3802) (r v3803)) (j 12 (r v3804) (r v3805))) z) (j 7 (j 12 (j 27 (r v3806) (r v3807)) (j 27 (r v3808) (r v3809))) (j 12 (j 27 (r v3810) (r v3811)) (j 27 (r v3812) (r v3813))))))) o) (by decide +kernel)
private theorem v3815 : ¬P 3254780960 4363159617 :=
  win 4363159552 (j 10 z (j 25 z (j 31 z o))) (by decide +kernel)
private theorem v3816 : ¬P 3254813728 4363192385 :=
  win 4363190337 (j 5 z (j 15 z (j 25 z (j 31 z o)))) (by decide +kernel)
private theorem v3817 : ¬P 3254815776 4363194433 :=
  win 4363194433 (j 5 z (j 11 z (j 15 z (j 25 z (j 31 z o))))) (by decide +kernel)
private theorem v3818 : ¬P 3254780961 4363159618 :=
  win 4363159554 (j 0 z (j 10 z (j 25 z (j 31 z o)))) (by decide +kernel)
private theorem v3819 : ¬P 3254781025 4363159682 :=
  win 4363159682 (j 0 z (j 6 z (j 10 z (j 25 z (j 31 z o))))) (by decide +kernel)
private theorem v3820 : ¬P 3254813729 4363192386 :=
  win 4363190336 (j 5 z (j 15 z (j 25 z (j 31 z o)))) (by decide +kernel)
private theorem v3821 : ¬P 3254815777 4363194434 :=
  win 4363194432 (j 5 z (j 11 z (j 15 z (j 25 z (j 31 z o))))) (by decide +kernel)
private theorem v3822 : ¬P 3254813793 4363192450 :=
  win 4362076160 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem v3823 : ¬P 3254815841 4363194498 :=
  win 4362076160 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem v3824 : ¬P 7620037729 8728416386 :=
  win 4194304 (j 21 (j 1 (j 7 (j 16 (j 12 (j 27 (j 33 (r v3815) z) (j 33 z (r v3735))) z) (j 12 (j 27 (j 33 (r v3816) z) (j 33 z (r v3738))) (j 27 (j 33 (r v3817) z) (j 33 z (r v3741))))) z) (j 16 (j 12 (j 7 (j 27 (j 33 (r v3818) z) (j 33 z (r v3744))) (j 27 (j 33 (r v3819) z) (j 33 z (r v3747)))) z) (j 7 (j 12 (j 27 (j 33 (r v3820) z) (j 33 z (r v3750))) (j 27 (j 33 (r v3821) z) (j 33 z (r v3753)))) (j 12 (j 27 (j 33 (r v3822) z) (j 33 z (r v3756))) (j 27 (j 33 (r v3823) z) (j 33 z (r v3759))))))) o) (by decide +kernel)
private theorem v3825 : ¬P 16612625505 12652674 :=
  win 8388608 (j 28 (j 16 (j 12 (j 22 (j 1 (j 7 (r v3772) z) (j 7 (r v3773) (r v3774))) z) z) (j 1 (j 7 (j 12 (j 22 (r v3775) (r v3776)) (j 22 (r v3777) (r v3779))) z) (j 7 (j 12 (j 22 (r v3780) (r v3781)) (j 22 (r v3782) (r v3784))) (j 12 (j 22 (r v3785) (r v3786)) (j 22 (r v3814) (r v3824)))))) o) (by decide +kernel)
private theorem v3826 : ¬P 1107296288 2215642177 :=
  win 68157440 (j 25 z o) (by decide +kernel)
private theorem v3827 : ¬P 1174405152 2284848193 :=
  win 2283798528 (j 26 z (j 30 z o)) (by decide +kernel)
private theorem v3828 : ¬P 1108344864 2216723521 :=
  win 2149613568 (j 20 z (j 30 z o)) (by decide +kernel)
private theorem v3829 : ¬P 1175453728 2283832385 :=
  win 2283831296 (j 20 z (j 26 z (j 30 z o))) (by decide +kernel)
private theorem v3830 : ¬P 7617904672 8726283329 :=
  win 8589934592 (j 32 (j 0 z (j 6 z (j 10 z (j 21 (j 15 (j 27 (r v3826) z) z) (j 15 (j 27 z (r v3827)) (j 27 (r v3828) (r v3829))))))) o) (by decide +kernel)
private theorem v3831 : ¬P 3221225504 4395631681 :=
  win 4362076160 (j 31 z o) (by decide +kernel)
private theorem v3832 : ¬P 7516192800 8824816705 :=
  win 8757706752 (j 32 z (j 30 z o)) (by decide +kernel)
private theorem v3833 : ¬P 3288334368 4464837697 :=
  win 169869312 (j 26 z (j 30 z o)) (by decide +kernel)
private theorem v3834 : ¬P 7583301664 8759804993 :=
  win 8759803904 (j 26 z (j 32 z (j 30 z o))) (by decide +kernel)
private theorem v3835 : ¬P 3254779936 4363125825 :=
  win 4363124736 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem v3836 : ¬P 3321888800 4432331841 :=
  win 4296015872 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem v3837 : ¬P 16207839264 404784193 :=
  win 268468224 (j 20 (j 0 z (j 6 z (j 10 z (j 27 (j 21 (j 33 (r v3831) z) z) (j 21 (j 33 z (r v3832)) (j 33 (r v3833) (r v3834))))))) (j 33 (j 0 z (j 6 z (j 10 z (j 21 (j 27 (r v3835) z) (j 27 z (r v3836)))))) o)) (by decide +kernel)
private theorem v3838 : ¬P 16342056992 274760769 :=
  win 272662528 (j 27 (j 0 z (j 6 z (j 10 z (j 21 (j 33 (j 20 (r v3831) (r v3835)) z) z)))) (j 20 (j 0 z (j 6 z (j 10 z (j 21 (j 33 z (r v3832)) (j 33 (r v3833) (r v3834)))))) (j 33 (j 0 z (j 6 z (j 10 z (j 21 z (r v3836))))) o))) (by decide +kernel)
private theorem v3839 : ¬P 16344253472 272762945 :=
  win 133120 (j 10 z (j 16 (j 0 z (j 6 z (j 28 (j 22 (r v3830) z) (j 22 (r v3837) (r v3838))))) o)) (by decide +kernel)
private theorem v3840 : ¬P 7549780992 8792377376 :=
  win 2080 (j 10 z o) (by decide +kernel)
private theorem v3841 : ¬P 11844748288 4631627808 :=
  win 2080 (j 10 z o) (by decide +kernel)
private theorem v3842 : ¬P 16139715584 470878240 :=
  win 2080 (j 10 z o) (by decide +kernel)
private theorem v3843 : ¬P 7549783040 8792379488 :=
  win 69696 (j 11 z (j 15 z o)) (by decide +kernel)
private theorem v3844 : ¬P 11844750336 4631629920 :=
  win 69696 (j 11 z (j 15 z o)) (by decide +kernel)
private theorem v3845 : ¬P 16139717632 470880352 :=
  win 69696 (j 11 z (j 15 z o)) (by decide +kernel)
private theorem v3846 : ¬P 11845796864 4632676384 :=
  win 2099232 (j 20 z (j 10 z o)) (by decide +kernel)
private theorem v3847 : ¬P 11845862400 4632741920 :=
  win 2230304 (j 20 z (j 10 z (j 16 z o))) (by decide +kernel)
private theorem v3848 : ¬P 11845798912 4632678496 :=
  win 69696 (j 15 z (j 11 z o)) (by decide +kernel)
private theorem v3849 : ¬P 11845864448 4632744032 :=
  win 131104 (j 10 z (j 16 z o)) (by decide +kernel)
private theorem v3850 : ¬P 11845862432 4632741953 :=
  win 2230272 (j 10 z (j 20 z (j 16 z o))) (by decide +kernel)
private theorem v3851 : ¬P 11845864480 4632744001 :=
  win 67108864 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem v3852 : ¬P 16344255520 272764993 :=
  win 4194304 (j 21 (j 17 (j 6 (j 0 (j 12 (j 28 (j 27 z (r v3840)) (j 27 (r v3841) (r v3842))) z) z) (j 0 (j 12 z (j 28 (j 27 z (r v3843)) (j 27 (r v3844) (r v3845)))) (j 12 (j 28 (j 27 z (r v3738)) (j 27 (r v3739) (r v3740))) (j 28 (j 27 z (r v3741)) (j 27 (r v3742) (r v3743)))))) z) (j 27 (j 28 z (j 6 (j 0 (j 12 (j 17 (r v3846) (r v3847)) z) z) (j 0 (j 12 z (j 17 (r v3848) (r v3849))) (j 12 (j 17 (r v3763) (r v3850)) (j 17 (r v3764) (r v3851)))))) o)) (by decide +kernel)
private theorem v3853 : ¬P 16344253473 272762946 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem v3854 : ¬P 7617938432 8726317088 :=
  win 65536 (j 15 z o) (by decide +kernel)
private theorem v3855 : ¬P 16207873024 404817952 :=
  win 65536 (j 15 z o) (by decide +kernel)
private theorem v3856 : ¬P 1107329024 2215707648 :=
  win 2147483648 (j 30 z o) (by decide +kernel)
private theorem v3857 : ¬P 1107330048 2215708704 :=
  win 2080 (j 10 z o) (by decide +kernel)
private theorem v3858 : ¬P 1108377600 2216756224 :=
  win 67175424 (j 25 z (j 15 z o)) (by decide +kernel)
private theorem v3859 : ¬P 1175486464 2283865088 :=
  win 2283798528 (j 20 z (j 26 z (j 30 z o))) (by decide +kernel)
private theorem v3860 : ¬P 1108443136 2216823808 :=
  win 2230272 (j 20 z (j 16 z o)) (by decide +kernel)
private theorem v3861 : ¬P 1175552000 2283932672 :=
  win 2283931648 (j 20 z (j 16 z (j 26 z (j 30 z o)))) (by decide +kernel)
private theorem v3862 : ¬P 1108378624 2216757280 :=
  win 2099232 (j 20 z (j 10 z o)) (by decide +kernel)
private theorem v3863 : ¬P 1175487488 2283866144 :=
  win 2283800608 (j 20 z (j 10 z (j 26 z (j 30 z o)))) (by decide +kernel)
private theorem v3864 : ¬P 1108444160 2216822816 :=
  win 2230304 (j 20 z (j 10 z (j 16 z o))) (by decide +kernel)
private theorem v3865 : ¬P 1175553024 2283931680 :=
  win 2283931680 (j 20 z (j 10 z (j 16 z (j 26 z (j 30 z o))))) (by decide +kernel)
private theorem v3866 : ¬P 7618003968 8726382624 :=
  win 8589934592 (j 32 (j 21 (j 17 (j 27 (j 5 (j 11 (r v3856) z) (j 11 z (r v3857))) z) z) (j 11 (j 5 (j 17 (j 27 (r v3858) (r v3859)) z) z) (j 5 (j 17 z (j 27 (r v3860) (r v3861))) (j 17 (j 27 (r v3862) (r v3863)) (j 27 (r v3864) (r v3865)))))) o) (by decide +kernel)
private theorem v3867 : ¬P 16207938560 404883488 :=
  win 133152 (j 10 (j 21 z (j 16 (j 27 (j 28 z (r v3628)) (j 28 (r v3619) (r v3645))) z)) (j 16 z o)) (by decide +kernel)
private theorem v3868 : ¬P 7617940480 8726319200 :=
  win 69696 (j 15 z (j 11 z o)) (by decide +kernel)
private theorem v3869 : ¬P 16207875072 404820064 :=
  win 69696 (j 15 z (j 11 z o)) (by decide +kernel)
private theorem v3870 : ¬P 7618006016 8726384736 :=
  win 131104 (j 10 z (j 16 z o)) (by decide +kernel)
private theorem v3871 : ¬P 16207940608 404885600 :=
  win 131104 (j 10 z (j 16 z o)) (by decide +kernel)
private theorem v3872 : ¬P 7620035584 8728414240 :=
  win 4259840 (j 15 z (j 21 (j 5 z (j 11 z (j 27 (j 33 (r v3778) z) (j 33 z (r v3713))))) o)) (by decide +kernel)
private theorem v3873 : ¬P 3254812672 4363191296 :=
  win 4362076160 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem v3874 : ¬P 3254813696 4363192352 :=
  win 2080 (j 10 z o) (by decide +kernel)
private theorem v3875 : ¬P 7620101120 8728479776 :=
  win 4194304 (j 21 (j 17 (j 5 (j 11 (j 27 (j 33 (r v3873) z) (j 33 z (r v3616))) z) (j 11 z (j 27 (j 33 (r v3874) z) (j 33 z (r v3840))))) z) o) (by decide +kernel)
private theorem v3876 : ¬P 7620037632 8728416352 :=
  win 32 (j 10 z o) (by decide +kernel)
private theorem v3877 : ¬P 7620103168 8728481888 :=
  win 131104 (j 16 z (j 10 z o)) (by decide +kernel)
private theorem v3878 : ¬P 16344189952 272699488 :=
  win 32 (j 10 z o) (by decide +kernel)
private theorem v3879 : ¬P 16344255488 272765024 :=
  win 131104 (j 16 z (j 10 z o)) (by decide +kernel)
private theorem v3880 : ¬P 16344255521 272764994 :=
  win 2 (j 0 (j 22 (j 6 (j 12 (j 17 (j 28 (r v3854) (r v3855)) (j 28 (r v3866) (r v3867))) z) (j 12 z (j 17 (j 28 (r v3868) (r v3869)) (j 28 (r v3870) (r v3871))))) (j 28 (j 6 (j 12 (j 17 (r v3872) (r v3875)) z) (j 12 z (j 17 (r v3876) (r v3877)))) (j 6 (j 12 (j 17 (r v3648) (r v3653)) z) (j 12 z (j 17 (r v3878) (r v3879)))))) o) (by decide +kernel)
private theorem v3881 : ¬P 16344253537 272763010 :=
  win 133250 (j 10 z (j 0 z (j 6 z (j 16 (j 28 (j 22 (r v3830) z) (j 22 (r v3837) (r v3838))) o)))) (by decide +kernel)
private theorem v3882 : ¬P 16207840288 404785217 :=
  win 65 (j 5 z o) (by decide +kernel)
private theorem v3883 : ¬P 16342058016 274761793 :=
  win 65 (j 5 z o) (by decide +kernel)
private theorem v3884 : ¬P 16207840289 404785218 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem v3885 : ¬P 16342058017 274761794 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem v3886 : ¬P 16207840353 404785282 :=
  win 2178 (j 0 z (j 6 z (j 10 z o))) (by decide +kernel)
private theorem v3887 : ¬P 16342058081 274761858 :=
  win 2178 (j 0 z (j 6 z (j 10 z o))) (by decide +kernel)
private theorem v3888 : ¬P 16344255585 272765058 :=
  win 131072 (j 16 (j 12 (j 1 (j 7 (j 28 (j 22 (r v3772) z) (j 22 (r v3882) (r v3883))) z) (j 28 (j 22 (j 7 (r v3773) (r v3774)) z) (j 7 (j 22 (r v3884) (r v3885)) (j 22 (r v3886) (r v3887))))) z) o) (by decide +kernel)
private theorem v3889 : ¬P 16625405025 266370 :=
  win 262144 (j 17 (j 1 (j 7 (j 12 (j 23 (r v3711) (r v3712)) (j 23 (r v3716) (r v3721))) z) (j 7 (j 12 (j 23 (r v3722) (r v3723)) (j 23 (r v3727) (r v3732))) (j 12 (j 23 (r v3733) (r v3734)) (j 23 (r v3771) (r v3825))))) (j 23 (j 1 (j 7 (j 12 (r v3839) (r v3852)) z) (j 7 (j 12 (r v3853) (r v3880)) (j 12 (r v3881) (r v3888)))) o)) (by decide +kernel)
private theorem v3890 : ¬P 16616816640 8586240 :=
  win 1024 (j 15 (j 23 (j 17 (j 16 (r v3668) (r v3651)) z) (j 17 (j 16 (r v679) (r v686)) (j 16 (r v687) (r v690)))) o) (by decide +kernel)
private theorem v3891 : ¬P 16616882176 8522752 :=
  win 1024 (j 15 (j 11 (j 23 (j 17 (r v3651) z) (j 17 (r v686) (r v690))) z) o) (by decide +kernel)
private theorem v3892 : ¬P 16616883232 8521793 :=
  win 65 (j 5 (j 17 (j 11 (j 23 (r v3644) (r v3639)) z) (j 23 (j 11 z (r v3652)) (j 11 (r v3890) (r v3891)))) o) (by decide +kernel)
private theorem v3893 : ¬P 16625271840 395329 :=
  win 262209 (j 23 (j 11 (j 5 (j 17 (r v3644) z) z) (j 5 (j 17 z (r v3652)) (j 17 (r v3648) (r v3653)))) (j 5 (j 17 (j 11 (r v3639) z) (j 11 (r v3890) (r v3891))) o)) (by decide +kernel)
private theorem v3894 : ¬P 16616885280 8523841 :=
  win 4161 (j 11 (j 5 (j 23 (j 17 (r v3644) z) (j 17 (r v3639) (r v3890))) z) (j 5 (j 17 z (j 23 (r v3652) (r v3891))) o)) (by decide +kernel)
private theorem v3895 : ¬P 16625404960 266305 :=
  win 266305 (j 11 (j 5 (j 23 (j 17 (r v3644) z) (j 17 (r v3639) (r v3890))) z) (j 17 (j 5 z (j 23 (r v3648) (r v3649))) (j 23 (j 5 (r v3652) (r v3653)) (j 5 (r v3891) o)))) (by decide +kernel)
private theorem v3896 : ¬P 16625405027 266372 :=
  win 4 (j 1 (j 7 (j 12 (j 18 (r v3892) (r v3893)) (j 18 (r v3894) (r v3895))) z) o) (by decide +kernel)
private theorem v3897 : ¬P 16625679587 260 :=
  win 256 (j 7 (j 2 (j 13 (r v3614) (r v3684)) (j 13 (r v3685) (r v3710))) (j 13 (j 2 (r v3889) (r v3896)) o)) (by decide +kernel)
private theorem v3898 : ¬P 16625573888 102656 :=
  win 69888 (j 21 (j 15 (j 13 (j 17 (r v3671) z) (j 17 z (r v3672))) z) (j 17 (j 13 (j 15 (r v3674) (r v3632)) z) (j 13 (j 15 (r v3667) (r v3669)) o))) (by decide +kernel)
private theorem v3899 : ¬P 16622297088 3281152 :=
  win 1052928 (j 25 (j 17 (j 13 (j 21 (r v659) z) z) (j 13 (j 21 z (r v662)) (j 21 (r v668) (r v669)))) (j 13 (j 21 (j 17 (r v805) z) (j 17 (r v817) (r v819))) o)) (by decide +kernel)
private theorem v3900 : ¬P 16625639424 39168 :=
  win 34816 (j 16 (j 8 (j 12 (j 20 (r v654) (r v670)) z) (j 12 z (j 20 (r v820) (r v3899)))) (j 20 (j 12 z (j 8 (r v673) (r v821))) o)) (by decide +kernel)
private theorem v3901 : ¬P 16625673216 6432 :=
  win 32 (j 10 (j 12 (j 8 (j 11 (r v3673) (r v3675)) z) (j 8 (j 11 (r v3678) (r v3679)) (j 11 (r v3898) (r v3900)))) o) (by decide +kernel)
private theorem v3902 : ¬P 16625467392 205824 :=
  win 66560 (j 21 (j 15 (j 13 (j 17 (r v3671) z) (j 17 z (r v3672))) z) (j 15 (j 17 (j 13 (r v3674) z) (j 13 (r v3667) (r v670))) o)) (by decide +kernel)
private theorem v3903 : ¬P 16625532928 142336 :=
  win 141312 (j 22 (j 18 (j 10 (j 16 (r v3615) z) (j 16 z (r v3627))) z) (j 16 (j 10 (j 18 (r v3629) (r v3632)) z) (j 18 (j 10 (r v3633) (r v3639)) o))) (by decide +kernel)
private theorem v3904 : ¬P 16625677312 2464 :=
  win 128 (j 12 (j 8 (j 11 (j 5 (r v3902) z) (j 5 (r v3903) (r v3640))) z) o) (by decide +kernel)
private theorem v3905 : ¬P 16625574144 102536 :=
  win 32904 (j 20 (j 12 (j 8 (j 16 (r v654) z) z) (j 8 (j 16 z (r v673)) (j 16 (r v820) (r v821)))) (j 8 (j 16 (j 12 (r v670) z) (j 12 (r v691) (r v692))) o)) (by decide +kernel)
private theorem v3906 : ¬P 16624254976 1380352 :=
  win 4096 (j 17 (j 20 (j 16 (j 18 (r v677) (r v817)) z) (j 18 (j 16 (r v679) (r v686)) (j 16 (r v3674) (r v3677)))) o) (by decide +kernel)
private theorem v3907 : ¬P 16625643520 35200 :=
  win 256 (j 13 (j 7 (j 15 (j 11 (r v3906) z) (j 11 (r v3665) (r v3670))) z) o) (by decide +kernel)
private theorem v3908 : ¬P 16625643776 34952 :=
  win 34952 (j 12 (j 8 (j 20 (j 16 (r v654) z) (j 16 (r v670) (r v691))) z) (j 16 (j 8 z (j 20 (r v820) (r v3899))) (j 20 (j 8 (r v673) (r v821)) (j 8 (r v692) o)))) (by decide +kernel)
private theorem v3909 : ¬P 16625677568 2216 :=
  win 32 (j 10 (j 7 (j 3 (j 11 (r v3898) (r v3900)) z) (j 11 (j 3 z (r v3905)) (j 3 (r v3907) (r v3908)))) o) (by decide +kernel)
private theorem v3910 : ¬P 16625598464 78848 :=
  win 70656 (j 21 (j 15 (j 13 (j 17 (r v3671) z) (j 17 z (r v3672))) z) (j 17 (j 13 (j 15 (r v3674) (r v3632)) z) (j 15 (j 13 (r v3667) (r v670)) o))) (by decide +kernel)
private theorem v3911 : ¬P 16625606656 70912 :=
  win 70912 (j 21 (j 15 (j 13 (j 17 (r v3671) z) (j 17 z (r v3672))) z) (j 17 (j 13 (j 15 (r v3674) (r v3632)) z) (j 13 (j 15 (r v3667) (r v3669)) (j 15 (r v670) o)))) (by decide +kernel)
private theorem v3912 : ¬P 16625675264 4448 :=
  win 64 (j 11 (j 5 (j 12 (j 8 (r v3902) z) (j 8 (r v3910) (r v3911))) z) o) (by decide +kernel)
private theorem v3913 : ¬P 16625679360 480 :=
  win 64 (j 11 (j 7 (j 5 (j 8 (r v3910) (r v3911)) z) z) o) (by decide +kernel)
private theorem v3914 : ¬P 16625679616 232 :=
  win 32 (j 10 (j 6 (j 7 (j 3 (r v3900) z) (j 3 (r v3907) (r v3908))) z) o) (by decide +kernel)
private theorem v3915 : ¬P 16625679713 138 :=
  win 2 (j 6 (j 0 (j 7 (j 3 (r v3901) z) (j 3 (r v3904) (r v3909))) z) (j 0 (j 7 (j 3 (r v3912) z) (j 3 (r v3913) (r v3914))) o)) (by decide +kernel)
private theorem v3916 : ¬P 14227345408 2323785856 :=
  win 134217728 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem v3917 : ¬P 15301087232 1283598464 :=
  win 134217728 (j 32 z (j 28 z o)) (by decide +kernel)
private theorem v3918 : ¬P 16374829056 243411072 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem v3919 : ¬P 14235734016 2319591552 :=
  win 4194304 (j 23 z o) (by decide +kernel)
private theorem v3920 : ¬P 16588738560 35793024 :=
  win 2097152 (j 22 (j 13 z (j 17 z (j 7 z (j 11 z (j 26 (j 25 z (r v3916)) (j 25 (r v3917) (r v3918))))))) (j 26 (j 13 z (j 17 z (j 7 z (j 11 z (j 25 z (r v3919)))))) o)) (by decide +kernel)
private theorem v3921 : ¬P 8858636288 4437715072 :=
  win 4294967296 (j 33 z o) (by decide +kernel)
private theorem v3922 : ¬P 8867024896 4433520768 :=
  win 134217728 (j 28 z o) (by decide +kernel)
private theorem v3923 : ¬P 9001242624 4366411904 :=
  win 4362076160 (j 27 (j 13 z (j 17 z (j 7 z (j 11 z (j 22 z (j 33 (r v239) z)))))) (j 33 z o)) (by decide +kernel)
private theorem v3924 : ¬P 15443693568 1145186432 :=
  win 1073741824 (j 31 (j 13 z (j 17 z (j 7 z (j 11 z (j 22 (j 26 (r v3921) z) (j 26 (r v3922) (r v3923))))))) o) (by decide +kernel)
private theorem v3925 : ¬P 8598589440 4567738496 :=
  win 4194304 (j 23 z o) (by decide +kernel)
private theorem v3926 : ¬P 12849152 404891776 :=
  win 268435456 (j 23 z o) (by decide +kernel)
private theorem v3927 : ¬P 8871219200 4431423616 :=
  win 4294967296 (j 33 (j 17 z (j 13 z (j 7 z (j 11 z (j 21 (j 27 (r v239) z) (j 27 z (r v3926))))))) o) (by decide +kernel)
private theorem v3928 : ¬P 15447887872 1143089280 :=
  win 1140850688 (j 27 (j 13 z (j 17 z (j 7 z (j 11 z (j 21 (j 31 (r v3925) z) z))))) (j 31 (j 17 z (j 13 z (j 7 z (j 11 z (j 21 (r v3922) (r v3927)))))) o)) (by decide +kernel)
private theorem v3929 : ¬P 16622292992 3287168 :=
  win 1048576 (j 25 (j 17 z (j 13 z (j 7 z (j 11 z (j 21 (r v3924) (r v3928)))))) o) (by decide +kernel)
private theorem v3930 : ¬P 16588869632 35727488 :=
  win 65536 (j 17 z o) (by decide +kernel)
private theorem v3931 : ¬P 16625635328 43136 :=
  win 32768 (j 16 (j 13 z (j 7 z (j 11 z (j 20 (r v3920) (r v3929))))) (j 20 (j 13 (j 7 (j 11 (r v3664) z) z) (j 7 (j 11 (r v673) z) (j 11 z (r v3930)))) o)) (by decide +kernel)
private theorem v3932 : ¬P 16625669120 10400 :=
  win 32 (j 10 (j 13 (j 7 (j 11 (r v3665) (r v3670)) z) (j 11 (j 7 (r v3678) z) (j 7 (r v3679) (r v3931)))) o) (by decide +kernel)
private theorem v3933 : ¬P 16625336320 332800 :=
  win 267264 (j 23 (j 17 (j 16 (j 15 (r v3668) (r v3646)) (j 15 (r v3651) (r v3647))) z) (j 17 (j 16 (j 15 (r v679) (r v3629)) (j 15 (r v686) (r v3633))) (j 15 (j 16 (r v687) (r v690)) o))) (by decide +kernel)
private theorem v3934 : ¬P 16625671168 8416 :=
  win 64 (j 11 (j 7 (j 5 (j 13 (r v3933) (r v3910)) z) z) o) (by decide +kernel)
private theorem v3935 : ¬P 16625671265 8322 :=
  win 2 (j 6 (j 0 (j 13 (j 7 (r v3654) z) (j 7 (r v3680) (r v3932))) z) (j 0 (j 13 (j 7 (r v3682) z) (j 7 (r v3683) (r v3934))) o)) (by decide +kernel)
private theorem v3936 : ¬P 16625671271 8328 :=
  win 8 (j 2 (j 7 (j 13 (r v3614) (r v3684)) (j 13 (r v3889) (r v3935))) o) (by decide +kernel)
private theorem v3937 : ¬P 13958643721 2583691558 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem v3938 : ¬P 16106127369 503316774 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem v3939 : ¬P 16139681801 470810918 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem v3940 : ¬P 16240345097 373293350 :=
  win 339738624 (j 31 z (j 27 z (j 33 z o))) (by decide +kernel)
private theorem v3941 : ¬P 16273899529 340787494 :=
  win 340787200 (j 31 z (j 27 z (j 25 z (j 33 z o)))) (by decide +kernel)
private theorem v3942 : ¬P 16550723593 72614182 :=
  win 262144 (j 23 (j 2 z (j 1 z (j 8 z (j 5 z (j 26 (j 22 (j 20 (r v3937) z) z) (j 22 (j 20 (r v3938) (r v3939)) (j 20 (r v3940) (r v3941)))))))) o) (by decide +kernel)
private theorem v3943 : ¬P 15301083145 1283596582 :=
  win 134217728 (j 32 z (j 28 z o)) (by decide +kernel)
private theorem v3944 : ¬P 8858370057 4437573926 :=
  win 142606336 (j 28 z o) (by decide +kernel)
private theorem v3945 : ¬P 8992587785 4374659366 :=
  win 4366270464 (j 27 z (j 33 z o)) (by decide +kernel)
private theorem v3946 : ¬P 8866758665 4433641766 :=
  win 4299423744 (j 23 z (j 33 z o)) (by decide +kernel)
private theorem v3947 : ¬P 9000976393 4366532902 :=
  win 4366532608 (j 23 z (j 27 z (j 33 z o))) (by decide +kernel)
private theorem v3948 : ¬P 15443427337 1145307430 :=
  win 1073741824 (j 31 (j 2 z (j 1 z (j 8 z (j 5 z (j 22 (j 18 (j 26 (r v3944) z) z) (j 18 (j 26 z (r v3945)) (j 26 (r v3946) (r v3947)))))))) o) (by decide +kernel)
private theorem v3949 : ¬P 13153337353 2290090278 :=
  win 2290089984 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem v3950 : ¬P 13287555081 2227175718 :=
  win 2155872256 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem v3951 : ¬P 15443689481 1145184550 :=
  win 1073881088 (j 18 (j 2 z (j 1 z (j 8 z (j 5 z (j 22 (j 26 (j 31 (r v3944) (r v3949)) z) (j 26 z (j 31 (r v3945) (r v3950)))))))) (j 31 (j 22 z (j 2 z (j 1 z (j 8 z (j 5 z (j 26 (r v3946) (r v3947))))))) o)) (by decide +kernel)
private theorem v3952 : ¬P 16550985737 72491302 :=
  win 1048576 (j 25 (j 26 z (j 2 z (j 1 z (j 8 z (j 5 z (j 22 (j 13 z (j 17 z (r v3943))) (j 13 (j 17 (r v3948) z) (j 17 z (r v3951))))))))) o) (by decide +kernel)
private theorem v3953 : ¬P 14227079177 2323644710 :=
  win 142606336 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem v3954 : ¬P 14235467785 2319712550 :=
  win 134217728 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem v3955 : ¬P 16617832457 7602470 :=
  win 2097152 (j 26 (j 2 z (j 1 z (j 8 z (j 5 z (j 20 (j 18 (j 22 (r v3953) z) (j 22 z (r v3954))) z))))) o) (by decide +kernel)
private theorem v3956 : ¬P 16374562825 243269926 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem v3957 : ¬P 16408117257 210764070 :=
  win 68157440 (j 31 z (j 25 z o)) (by decide +kernel)
private theorem v3958 : ¬P 16622026761 3539238 :=
  win 2228224 (j 26 (j 2 z (j 1 z (j 8 z (j 5 z (j 20 (j 18 (j 22 (r v3953) z) (j 22 z (r v3954))) z))))) (j 22 (j 2 z (j 1 z (j 8 z (j 5 z (j 18 (j 20 (r v3956) (r v3957)) z))))) o)) (by decide +kernel)
private theorem v3959 : ¬P 15300821001 1283457318 :=
  win 142606336 (j 32 z (j 28 z o)) (by decide +kernel)
private theorem v3960 : ¬P 15447621641 1143341350 :=
  win 2228224 (j 22 (j 2 z (j 1 z (j 8 z (j 5 z (j 18 (j 26 (j 30 (r v3949) z) (j 30 z (r v3959))) z))))) o) (by decide +kernel)
private theorem v3961 : ¬P 15447883785 1143087398 :=
  win 1075978240 (j 22 (j 2 z (j 1 z (j 8 z (j 5 z (j 18 (j 26 (j 31 (r v3944) (r v3949)) z) z))))) (j 18 (j 2 z (j 1 z (j 8 z (j 5 z (j 26 z (j 31 (r v3945) (r v3950))))))) (j 31 (j 2 z (j 1 z (j 8 z (j 5 z (j 26 (r v3946) (r v3947)))))) o))) (by decide +kernel)
private theorem v3962 : ¬P 16622288905 3285286 :=
  win 1048576 (j 25 (j 2 z (j 1 z (j 8 z (j 5 z (j 17 (j 13 (j 21 (r v3948) z) z) (j 13 (j 21 z (r v3960)) (j 21 (r v3951) (r v3961)))))))) o) (by decide +kernel)
private theorem v3963 : ¬P 16625467401 206118 :=
  win 66560 (j 21 (j 2 z (j 1 z (j 8 z (j 5 z (j 15 (j 13 (j 17 (r v3942) z) (j 17 z (r v3952))) z))))) (j 15 (j 2 z (j 1 z (j 8 z (j 5 z (j 17 (j 13 (r v3955) z) (j 13 (r v3958) (r v3962))))))) o)) (by decide +kernel)
private theorem v3964 : ¬P 12884901897 2550137126 :=
  win 2281701376 (j 32 z o) (by decide +kernel)
private theorem v3965 : ¬P 13019119625 2487222566 :=
  win 339738624 (j 27 z (j 33 z o)) (by decide +kernel)
private theorem v3966 : ¬P 16508780553 113246502 :=
  win 33554432 (j 30 (j 2 z (j 1 z (j 8 z (j 5 z (j 23 (j 22 (j 26 (r v3964) z) (j 26 z (r v3965))) (j 22 (j 26 (r v3949) z) (j 26 z (r v3950)))))))) o) (by decide +kernel)
private theorem v3967 : ¬P 16618881033 6586662 :=
  win 2392064 (j 26 (j 2 z (j 1 z (j 8 z (j 5 z (j 22 (j 20 (j 23 (r v3937) (r v3953)) z) z))))) (j 23 (j 2 z (j 1 z (j 8 z (j 5 z (j 22 (j 20 (r v3938) (r v3939)) (j 20 (r v3940) (r v3941))))))) (j 20 (j 2 z (j 1 z (j 8 z (j 5 z (j 22 (r v3956) (r v3966)))))) o))) (by decide +kernel)
private theorem v3968 : ¬P 6442450953 9865003302 :=
  win 1140850688 (j 31 z o) (by decide +kernel)
private theorem v3969 : ¬P 15032385545 1543504166 :=
  win 1409286144 (j 33 z (j 31 z o)) (by decide +kernel)
private theorem v3970 : ¬P 15166603273 1413480742 :=
  win 1413480448 (j 27 z (j 33 z (j 31 z o))) (by decide +kernel)
private theorem v3971 : ¬P 16341008393 275775782 :=
  win 1048576 (j 25 (j 2 z (j 1 z (j 8 z (j 5 z (j 21 (j 28 (j 22 (r v3968) z) (j 22 (r v3969) (r v3970))) z))))) o) (by decide +kernel)
private theorem v3972 : ¬P 3221225481 4395630886 :=
  win 4362076160 (j 31 z o) (by decide +kernel)
private theorem v3973 : ¬P 3254779913 4363125030 :=
  win 4363124736 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem v3974 : ¬P 7516192777 8824815910 :=
  win 8757706752 (j 32 z (j 30 z o)) (by decide +kernel)
private theorem v3975 : ¬P 3288334345 4464836902 :=
  win 169869312 (j 26 z (j 30 z o)) (by decide +kernel)
private theorem v3976 : ¬P 7583301641 8759804198 :=
  win 8759803904 (j 26 z (j 32 z (j 30 z o))) (by decide +kernel)
private theorem v3977 : ¬P 3321888777 4432331046 :=
  win 4296015872 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem v3978 : ¬P 16342056969 274759974 :=
  win 272662528 (j 27 (j 2 z (j 1 z (j 8 z (j 5 z (j 21 (j 33 (j 20 (r v3972) (r v3973)) z) z))))) (j 20 (j 2 z (j 1 z (j 8 z (j 5 z (j 21 (j 33 z (r v3974)) (j 33 (r v3975) (r v3976))))))) (j 33 (j 2 z (j 1 z (j 8 z (j 5 z (j 21 z (r v3977)))))) o))) (by decide +kernel)
private theorem v3979 : ¬P 16623075337 2523430 :=
  win 262144 (j 23 (j 2 z (j 1 z (j 8 z (j 5 z (j 17 (j 21 (j 15 (r v3941) z) (j 15 (r v3971) (r v3978))) z))))) o) (by decide +kernel)
private theorem v3980 : ¬P 16625606665 70950 :=
  win 70656 (j 21 (j 2 z (j 1 z (j 8 z (j 5 z (j 15 (j 13 (j 17 (r v3942) z) (j 17 z (r v3952))) z))))) (j 17 (j 2 z (j 1 z (j 8 z (j 5 z (j 13 (j 15 (r v3955) (r v3967)) z))))) (j 13 (j 2 z (j 1 z (j 8 z (j 5 z (j 15 (r v3958) (r v3979)))))) (j 15 (j 2 z (j 1 z (j 8 z (j 5 z (r v3962))))) o)))) (by decide +kernel)
private theorem v3981 : ¬P 16625675307 4420 :=
  win 64 (j 5 z (j 1 z (j 11 (j 8 z (j 2 z (j 12 (r v3963) (r v3980)))) o))) (by decide +kernel)
private theorem v3982 : ¬P 16344186919 272696520 :=
  win 64 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem v3983 : ¬P 16344186923 272696644 :=
  win 64 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem v3984 : ¬P 16344186927 272696768 :=
  win 128 (j 2 z o) (by decide +kernel)
private theorem v3985 : ¬P 16612622375 12649672 :=
  win 64 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem v3986 : ¬P 16616816679 8586440 :=
  win 64 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem v3987 : ¬P 16612622379 12649796 :=
  win 64 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem v3988 : ¬P 16616816683 8586564 :=
  win 64 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem v3989 : ¬P 16612622383 12649920 :=
  win 128 (j 2 z o) (by decide +kernel)
private theorem v3990 : ¬P 16616816687 8586688 :=
  win 128 (j 2 z o) (by decide +kernel)
private theorem v3991 : ¬P 16344187947 272697668 :=
  win 64 (j 5 z (j 1 z o)) (by decide +kernel)
private theorem v3992 : ¬P 16612623403 12650820 :=
  win 64 (j 5 z (j 1 z o)) (by decide +kernel)
private theorem v3993 : ¬P 16344253483 272763204 :=
  win 64 (j 5 z (j 1 z o)) (by decide +kernel)
private theorem v3994 : ¬P 16616883243 8522052 :=
  win 64 (j 5 z (j 1 z o)) (by decide +kernel)
private theorem v3995 : ¬P 7617904673 8726283330 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem v3996 : ¬P 16207839265 404784194 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem v3997 : ¬P 16342056993 274760770 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem v3998 : ¬P 7617937441 8726316098 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem v3999 : ¬P 16207872033 404816962 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem v4000 : ¬P 7620034593 8728413250 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem v4001 : ¬P 16344186913 272696386 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem v4002 : ¬P 16207873057 404817986 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem v4003 : ¬P 16207873121 404818050 :=
  win 2178 (j 10 z (j 0 z (j 6 z o))) (by decide +kernel)
private theorem v4004 : ¬P 16344188007 272697480 :=
  win 8 (j 2 (j 11 (j 7 (j 16 (j 28 (j 22 (r v3995) z) (j 22 (r v3996) (r v3997))) (j 22 (j 28 (r v3998) (r v3999)) (j 28 (r v4000) (r v4001)))) z) (j 16 (j 28 (j 22 (j 7 (r v3773) (r v3774)) z) (j 7 (j 22 (r v3884) (r v3885)) (j 22 (r v3886) (r v3887)))) (j 22 (j 7 (j 28 (r v3780) (r v4002)) (j 28 (r v3785) (r v4003))) (j 28 (j 7 (r v3781) (r v3786)) (j 7 (r v3722) (r v3733)))))) o) (by decide +kernel)
private theorem v4005 : ¬P 16476274721 144737346 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem v4006 : ¬P 16610492449 14713922 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem v4007 : ¬P 16476307489 144770114 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem v4008 : ¬P 16612622369 12649538 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem v4009 : ¬P 16476275745 144738370 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem v4010 : ¬P 16610493473 14714946 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem v4011 : ¬P 16476275809 144738434 :=
  win 2178 (j 0 z (j 6 z (j 10 z o))) (by decide +kernel)
private theorem v4012 : ¬P 16610493537 14715010 :=
  win 2178 (j 0 z (j 6 z (j 10 z o))) (by decide +kernel)
private theorem v4013 : ¬P 16476308513 144771138 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem v4014 : ¬P 16476308577 144771202 :=
  win 2178 (j 10 z (j 0 z (j 6 z o))) (by decide +kernel)
private theorem v4015 : ¬P 16612623463 12650632 :=
  win 8 (j 2 (j 11 (j 7 (j 16 (j 23 (j 22 (r v3996) (r v3997)) (j 22 (r v4005) (r v4006))) (j 22 (j 23 (r v3999) (r v4007)) (j 23 (r v4001) (r v4008)))) z) (j 16 (j 7 (j 23 (j 22 (r v3884) (r v3885)) (j 22 (r v4009) (r v4010))) (j 23 (j 22 (r v3886) (r v3887)) (j 22 (r v4011) (r v4012)))) (j 22 (j 7 (j 23 (r v4002) (r v4013)) (j 23 (r v4003) (r v4014))) (j 7 (j 23 (r v3722) (r v3723)) (j 23 (r v3733) (r v3734)))))) o) (by decide +kernel)
private theorem v4016 : ¬P 7549780011 8792376644 :=
  win 67108864 (j 31 z (j 25 z o)) (by decide +kernel)
private theorem v4017 : ¬P 11844747307 4631627076 :=
  win 67108864 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem v4018 : ¬P 16139714603 470877508 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem v4019 : ¬P 7549748267 8792344900 :=
  win 68157440 (j 31 z (j 25 z o)) (by decide +kernel)
private theorem v4020 : ¬P 11844715563 4631595332 :=
  win 68157440 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem v4021 : ¬P 16139682859 470845764 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem v4022 : ¬P 7549781035 8792377668 :=
  win 2048 (j 10 z o) (by decide +kernel)
private theorem v4023 : ¬P 11844748331 4631628100 :=
  win 2048 (j 10 z o) (by decide +kernel)
private theorem v4024 : ¬P 16139715627 470878532 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem v4025 : ¬P 7549780007 8792376520 :=
  win 67108864 (j 31 z (j 25 z o)) (by decide +kernel)
private theorem v4026 : ¬P 11844747303 4631626952 :=
  win 67108864 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem v4027 : ¬P 16139714599 470877384 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem v4028 : ¬P 7549780015 8792376768 :=
  win 128 (j 2 z o) (by decide +kernel)
private theorem v4029 : ¬P 11844747311 4631627200 :=
  win 128 (j 2 z o) (by decide +kernel)
private theorem v4030 : ¬P 16139714607 470877632 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem v4031 : ¬P 7549748327 8792344712 :=
  win 68157440 (j 31 z (j 25 z o)) (by decide +kernel)
private theorem v4032 : ¬P 11844715623 4631595144 :=
  win 68157440 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem v4033 : ¬P 16139682919 470845576 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem v4034 : ¬P 7549781095 8792377480 :=
  win 67108864 (j 31 z (j 25 z o)) (by decide +kernel)
private theorem v4035 : ¬P 11844748391 4631627912 :=
  win 67108864 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem v4036 : ¬P 16139715687 470878344 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem v4037 : ¬P 7549748335 8792344960 :=
  win 68157440 (j 31 z (j 25 z o)) (by decide +kernel)
private theorem v4038 : ¬P 11844715631 4631595392 :=
  win 68157440 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem v4039 : ¬P 16139682927 470845824 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem v4040 : ¬P 7549781103 8792377728 :=
  win 67108864 (j 31 z (j 25 z o)) (by decide +kernel)
private theorem v4041 : ¬P 11844748399 4631628160 :=
  win 67108864 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem v4042 : ¬P 16139715695 470878592 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem v4043 : ¬P 11845763115 4632642884 :=
  win 1088 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem v4044 : ¬P 11845795883 4632675652 :=
  win 2097152 (j 20 z o) (by decide +kernel)
private theorem v4045 : ¬P 11845764139 4632643908 :=
  win 67108864 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem v4046 : ¬P 11845796907 4632676676 :=
  win 2099200 (j 10 z (j 20 z o)) (by decide +kernel)
private theorem v4047 : ¬P 11845763111 4632642760 :=
  win 1088 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem v4048 : ¬P 11845795879 4632675528 :=
  win 2097152 (j 20 z o) (by decide +kernel)
private theorem v4049 : ¬P 11845763119 4632643008 :=
  win 128 (j 2 z o) (by decide +kernel)
private theorem v4050 : ¬P 11845795887 4632675776 :=
  win 2097152 (j 20 z o) (by decide +kernel)
private theorem v4051 : ¬P 11845764199 4632643720 :=
  win 67108864 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem v4052 : ¬P 11845796967 4632676488 :=
  win 67108864 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem v4053 : ¬P 11845764207 4632643968 :=
  win 67108864 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem v4054 : ¬P 11845796975 4632676736 :=
  win 67108864 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem v4055 : ¬P 16344188015 272697728 :=
  win 4194304 (j 21 (j 7 (j 8 z (j 11 (j 16 z (j 28 (j 27 z (r v4016)) (j 27 (r v4017) (r v4018)))) (j 16 (j 28 (j 27 z (r v4019)) (j 27 (r v4020) (r v4021))) (j 28 (j 27 z (r v4022)) (j 27 (r v4023) (r v4024)))))) (j 11 (j 16 z (j 8 (j 28 (j 27 z (r v4025)) (j 27 (r v4026) (r v4027))) (j 28 (j 27 z (r v4028)) (j 27 (r v4029) (r v4030))))) (j 8 (j 16 (j 28 (j 27 z (r v4031)) (j 27 (r v4032) (r v4033))) (j 28 (j 27 z (r v4034)) (j 27 (r v4035) (r v4036)))) (j 16 (j 28 (j 27 z (r v4037)) (j 27 (r v4038) (r v4039))) (j 28 (j 27 z (r v4040)) (j 27 (r v4041) (r v4042))))))) (j 27 (j 28 z (j 7 (j 8 z (j 11 (j 16 (r v4043) (r v4044)) (j 16 (r v4045) (r v4046)))) (j 11 (j 8 (j 16 (r v4047) (r v4048)) (j 16 (r v4049) (r v4050))) (j 8 (j 16 (r v4051) (r v4052)) (j 16 (r v4053) (r v4054)))))) o)) (by decide +kernel)
private theorem v4056 : ¬P 16408150059 210830660 :=
  win 142606336 (j 32 z (j 28 z o)) (by decide +kernel)
private theorem v4057 : ¬P 16408118315 210798916 :=
  win 68157440 (j 31 z (j 25 z o)) (by decide +kernel)
private theorem v4058 : ¬P 16408151083 210831684 :=
  win 2048 (j 10 z o) (by decide +kernel)
private theorem v4059 : ¬P 16408150055 210830536 :=
  win 142606336 (j 32 z (j 28 z o)) (by decide +kernel)
private theorem v4060 : ¬P 16408150063 210830784 :=
  win 128 (j 2 z o) (by decide +kernel)
private theorem v4061 : ¬P 16408118375 210798728 :=
  win 68157440 (j 31 z (j 25 z o)) (by decide +kernel)
private theorem v4062 : ¬P 16408151143 210831496 :=
  win 142606336 (j 32 z (j 28 z o)) (by decide +kernel)
private theorem v4063 : ¬P 16408118383 210798976 :=
  win 68157440 (j 31 z (j 25 z o)) (by decide +kernel)
private theorem v4064 : ¬P 16408151151 210831744 :=
  win 142606336 (j 32 z (j 28 z o)) (by decide +kernel)
private theorem v4065 : ¬P 16612623471 12650880 :=
  win 4194304 (j 27 (j 23 (j 7 (j 8 z (j 11 (j 16 (j 21 z (r v4043)) (j 21 (r v4017) (r v4044))) (j 16 (j 21 (r v4020) (r v4045)) (j 21 (r v4023) (r v4046))))) (j 11 (j 8 (j 16 (j 21 z (r v4047)) (j 21 (r v4026) (r v4048))) (j 16 (j 21 z (r v4049)) (j 21 (r v4029) (r v4050)))) (j 8 (j 16 (j 21 (r v4032) (r v4051)) (j 21 (r v4035) (r v4052))) (j 16 (j 21 (r v4038) (r v4053)) (j 21 (r v4041) (r v4054)))))) z) (j 21 (j 7 (j 8 z (j 11 (j 16 z (j 23 (r v4018) (r v4056))) (j 16 (j 23 (r v4021) (r v4057)) (j 23 (r v4024) (r v4058))))) (j 11 (j 16 z (j 8 (j 23 (r v4027) (r v4059)) (j 23 (r v4030) (r v4060)))) (j 8 (j 16 (j 23 (r v4033) (r v4061)) (j 23 (r v4036) (r v4062))) (j 16 (j 23 (r v4039) (r v4063)) (j 23 (r v4042) (r v4064)))))) o)) (by decide +kernel)
private theorem v4066 : ¬P 7618004001 8726382658 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem v4067 : ¬P 16207938593 404883522 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem v4068 : ¬P 1107329056 2215707713 :=
  win 2147483648 (j 30 z o) (by decide +kernel)
private theorem v4069 : ¬P 1107329057 2215707714 :=
  win 2147483648 (j 30 z o) (by decide +kernel)
private theorem v4070 : ¬P 1108377632 2216756289 :=
  win 67108864 (j 25 z o) (by decide +kernel)
private theorem v4071 : ¬P 1175486496 2283865153 :=
  win 2283798528 (j 20 z (j 26 z (j 30 z o))) (by decide +kernel)
private theorem v4072 : ¬P 1108377633 2216756290 :=
  win 67175488 (j 25 z (j 5 z (j 15 z o))) (by decide +kernel)
private theorem v4073 : ¬P 1175486497 2283865154 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem v4074 : ¬P 1108444192 2216822849 :=
  win 67108864 (j 25 z o) (by decide +kernel)
private theorem v4075 : ¬P 1175553056 2283931713 :=
  win 2283931648 (j 10 z (j 20 z (j 16 z (j 26 z (j 30 z o))))) (by decide +kernel)
private theorem v4076 : ¬P 1108444193 2216822850 :=
  win 67108864 (j 25 z o) (by decide +kernel)
private theorem v4077 : ¬P 1175553057 2283931714 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem v4078 : ¬P 1108444257 2216822914 :=
  win 67108864 (j 25 z o) (by decide +kernel)
private theorem v4079 : ¬P 1175553121 2283931778 :=
  win 2283931778 (j 10 z (j 20 z (j 0 z (j 6 z (j 16 z (j 26 z (j 30 z o))))))) (by decide +kernel)
private theorem v4080 : ¬P 7618004065 8726382722 :=
  win 8589934592 (j 32 (j 11 (j 7 (j 17 (j 21 (j 27 (j 1 (r v4068) (r v4069)) z) (j 1 (j 27 (r v4070) (r v4071)) (j 27 (r v4072) (r v4073)))) z) z) (j 21 (j 17 (j 27 (j 1 (j 7 (r v3790) z) (j 7 (r v3802) (r v3804))) z) z) (j 1 (j 7 (j 17 (j 27 (r v3792) (r v3793)) (j 27 (r v4074) (r v4075))) z) (j 7 (j 17 (j 27 (r v3806) (r v3807)) (j 27 (r v4076) (r v4077))) (j 17 (j 27 (r v3810) (r v3811)) (j 27 (r v4078) (r v4079))))))) o) (by decide +kernel)
private theorem v4081 : ¬P 16207938657 404883586 :=
  win 130 (j 0 (j 11 z (j 6 (j 21 (j 17 (j 28 (j 27 z (r v3840)) (j 27 (r v3841) (r v3842))) z) (j 27 (j 28 z (j 17 (r v3846) (r v3847))) (j 17 (j 28 (r v3854) (r v3855)) (j 28 (r v3866) (r v3867))))) z)) (j 6 z o)) (by decide +kernel)
private theorem v4082 : ¬P 7620101153 8728479810 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem v4083 : ¬P 3254812704 4363191361 :=
  win 4362076160 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem v4084 : ¬P 7549780000 8792376385 :=
  win 67108864 (j 31 z (j 25 z o)) (by decide +kernel)
private theorem v4085 : ¬P 3254812705 4363191362 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem v4086 : ¬P 7549780001 8792376386 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem v4087 : ¬P 7620101217 8728479874 :=
  win 4194304 (j 21 (j 17 (j 1 (j 7 (j 11 (j 27 (j 33 (r v4083) z) (j 33 z (r v4084))) (j 27 (j 33 (r v3816) z) (j 33 z (r v3738)))) z) (j 11 (j 7 (j 27 (j 33 (r v4085) z) (j 33 z (r v4086))) z) (j 7 (j 27 (j 33 (r v3820) z) (j 33 z (r v3750))) (j 27 (j 33 (r v3822) z) (j 33 z (r v3756)))))) z) o) (by decide +kernel)
private theorem v4088 : ¬P 16344253543 272763016 :=
  win 8 (j 2 (j 11 (j 7 (j 17 (j 22 (j 28 (r v3998) (r v3999)) (j 28 (r v4000) (r v4001))) z) z) (j 22 (j 7 (j 17 (j 28 (r v3780) (r v4002)) (j 28 (r v4066) (r v4067))) (j 17 (j 28 (r v3785) (r v4003)) (j 28 (r v4080) (r v4081)))) (j 28 (j 7 (j 17 (r v3781) (r v4082)) (j 17 (r v3786) (r v4087))) (j 7 (j 17 (r v3722) (r v3853)) (j 17 (r v3733) (r v3881)))))) o) (by decide +kernel)
private theorem v4089 : ¬P 11845862443 4632742212 :=
  win 2230272 (j 10 z (j 20 z (j 16 z o))) (by decide +kernel)
private theorem v4090 : ¬P 11845862503 4632742024 :=
  win 67108864 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem v4091 : ¬P 11845862511 4632742272 :=
  win 67108864 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem v4092 : ¬P 16344253551 272763264 :=
  win 4194304 (j 21 (j 17 (j 7 (j 8 z (j 11 (j 28 (j 27 z (r v4016)) (j 27 (r v4017) (r v4018))) (j 28 (j 27 z (r v4022)) (j 27 (r v4023) (r v4024))))) (j 11 (j 8 (j 28 (j 27 z (r v4025)) (j 27 (r v4026) (r v4027))) (j 28 (j 27 z (r v4028)) (j 27 (r v4029) (r v4030)))) (j 8 (j 28 (j 27 z (r v4034)) (j 27 (r v4035) (r v4036))) (j 28 (j 27 z (r v4040)) (j 27 (r v4041) (r v4042)))))) z) (j 27 (j 28 z (j 11 (j 17 (j 8 (j 7 z (r v4048)) (j 7 (r v4044) (r v4050))) z) (j 7 (j 8 z (j 17 (r v4046) (r v4089))) (j 8 (j 17 (r v4052) (r v4090)) (j 17 (r v4054) (r v4091)))))) o)) (by decide +kernel)
private theorem v4093 : ¬P 16625405167 266496 :=
  win 266240 (j 11 (j 23 (j 17 (j 8 (j 7 z (r v3982)) (j 7 (r v3983) (r v3984))) z) (j 8 (j 7 z (j 17 (r v3985) (r v3986))) (j 7 (j 17 (r v3987) (r v3988)) (j 17 (r v3989) (r v3990))))) (j 7 (j 8 z (j 17 (j 23 (r v3991) (r v3992)) (j 23 (r v3993) (r v3994)))) (j 17 (j 8 (j 23 (r v4004) (r v4015)) (j 23 (r v4055) (r v4065))) (j 23 (j 8 (r v4088) (r v4092)) o)))) (by decide +kernel)
private theorem v4094 : ¬P 16476274731 144737604 :=
  win 1088 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem v4095 : ¬P 16476307499 144770372 :=
  win 64 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem v4096 : ¬P 16476275755 144738628 :=
  win 64 (j 5 z (j 1 z o)) (by decide +kernel)
private theorem v4097 : ¬P 16476308523 144771396 :=
  win 64 (j 5 z (j 1 z o)) (by decide +kernel)
private theorem v4098 : ¬P 16476274727 144737480 :=
  win 1088 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem v4099 : ¬P 16476307495 144770248 :=
  win 64 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem v4100 : ¬P 16476274735 144737728 :=
  win 128 (j 2 z o) (by decide +kernel)
private theorem v4101 : ¬P 16476307503 144770496 :=
  win 128 (j 2 z o) (by decide +kernel)
private theorem v4102 : ¬P 11844714529 4631561282 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem v4103 : ¬P 11845763105 4632642626 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem v4104 : ¬P 11844714593 4631563394 :=
  win 2178 (j 0 z (j 6 z o)) (by decide +kernel)
private theorem v4105 : ¬P 16139681825 470811714 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem v4106 : ¬P 16408117281 210764866 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem v4107 : ¬P 16206790689 405800002 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem v4108 : ¬P 16475226145 145753154 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem v4109 : ¬P 16139681889 470813826 :=
  win 2178 (j 0 z (j 6 z o)) (by decide +kernel)
private theorem v4110 : ¬P 16206790753 405802114 :=
  win 2178 (j 0 z (j 6 z o)) (by decide +kernel)
private theorem v4111 : ¬P 16408117345 210766978 :=
  win 2178 (j 0 z (j 6 z o)) (by decide +kernel)
private theorem v4112 : ¬P 16475226209 145755266 :=
  win 2178 (j 0 z (j 6 z o)) (by decide +kernel)
private theorem v4113 : ¬P 16408118305 210798658 :=
  win 34818 (j 0 z (j 10 z o)) (by decide +kernel)
private theorem v4114 : ¬P 16408118369 210798722 :=
  win 34946 (j 0 z (j 6 z (j 10 z o))) (by decide +kernel)
private theorem v4115 : ¬P 16476275815 144738440 :=
  win 8 (j 2 (j 27 (j 23 (j 11 (j 7 (j 15 (j 21 (r v4102) z) (j 21 z (r v4103))) z) (j 15 (j 7 z (j 21 (r v4104) z)) (j 7 (j 21 (r v3745) (r v3765)) (j 21 (r v3748) (r v3766))))) z) (j 11 (j 7 (j 21 (j 15 (j 23 (r v4105) (r v4106)) z) (j 15 (j 23 (r v4107) (r v4108)) (j 23 (r v3996) (r v4005)))) z) (j 15 (j 7 z (j 23 (j 21 (r v4109) (r v4110)) (j 21 (r v4111) (r v4112)))) (j 21 (j 7 (j 23 (r v3746) (r v4113)) (j 23 (r v3749) (r v4114))) (j 7 (j 23 (r v3884) (r v4009)) (j 23 (r v3886) (r v4011))))))) o) (by decide +kernel)
private theorem v4116 : ¬P 11844714531 4631561284 :=
  win 1092 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem v4117 : ¬P 11844714595 4631563396 :=
  win 68157440 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem v4118 : ¬P 16139681827 470811716 :=
  win 1092 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem v4119 : ¬P 16206790691 405800004 :=
  win 1092 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem v4120 : ¬P 16408117283 210764868 :=
  win 1092 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem v4121 : ¬P 16475226147 145753156 :=
  win 1092 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem v4122 : ¬P 16139681891 470813828 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem v4123 : ¬P 16206790755 405802116 :=
  win 1028 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem v4124 : ¬P 16408117347 210766980 :=
  win 68157440 (j 31 z (j 25 z o)) (by decide +kernel)
private theorem v4125 : ¬P 16475226211 145755268 :=
  win 1028 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem v4126 : ¬P 16476308583 144771208 :=
  win 65544 (j 15 (j 27 (j 23 (j 21 (j 2 (j 7 (j 11 (r v4102) z) (j 11 z (r v4104))) (j 7 (j 11 (r v4116) z) (j 11 z (r v4117)))) z) z) (j 2 (j 7 (j 11 (j 23 (j 21 (r v4105) (r v4107)) (j 21 (r v4106) (r v4108))) z) (j 11 z (j 23 (j 21 (r v4109) (r v4110)) (j 21 (r v4111) (r v4112))))) (j 7 (j 11 (j 23 (j 21 (r v4118) (r v4119)) (j 21 (r v4120) (r v4121))) z) (j 11 z (j 23 (j 21 (r v4122) (r v4123)) (j 21 (r v4124) (r v4125))))))) (j 2 (j 27 (j 23 (j 11 (j 21 z (j 7 (r v4103) z)) (j 7 (j 21 (r v3745) (r v3765)) (j 21 (r v3748) (r v3766)))) z) (j 11 (j 21 z (j 7 (j 23 (r v3996) (r v4005)) z)) (j 21 (j 7 (j 23 (r v3746) (r v4113)) (j 23 (r v3749) (r v4114))) (j 7 (j 23 (r v3884) (r v4009)) (j 23 (r v3886) (r v4011)))))) o)) (by decide +kernel)
private theorem v4127 : ¬P 11811160067 4664066148 :=
  win 68 (j 1 z o) (by decide +kernel)
private theorem v4128 : ¬P 11844714499 4631560292 :=
  win 68 (j 1 z o) (by decide +kernel)
private theorem v4129 : ¬P 11811160099 4664067140 :=
  win 1092 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem v4130 : ¬P 11811160131 4664068260 :=
  win 2208 (j 0 z (j 6 z o)) (by decide +kernel)
private theorem v4131 : ¬P 11844714563 4631562404 :=
  win 2208 (j 0 z (j 6 z o)) (by decide +kernel)
private theorem v4132 : ¬P 11811160163 4664069252 :=
  win 33554432 (j 30 z o) (by decide +kernel)
private theorem v4133 : ¬P 16106127363 503316580 :=
  win 68 (j 1 z o) (by decide +kernel)
private theorem v4134 : ¬P 16139681795 470810724 :=
  win 68 (j 1 z o) (by decide +kernel)
private theorem v4135 : ¬P 16173236227 438304868 :=
  win 68 (j 1 z o) (by decide +kernel)
private theorem v4136 : ¬P 16206790659 405799012 :=
  win 68 (j 1 z o) (by decide +kernel)
private theorem v4137 : ¬P 16374562819 243269732 :=
  win 68 (j 1 z o) (by decide +kernel)
private theorem v4138 : ¬P 16408117251 210763876 :=
  win 68 (j 1 z o) (by decide +kernel)
private theorem v4139 : ¬P 16441671683 178258020 :=
  win 68 (j 1 z o) (by decide +kernel)
private theorem v4140 : ¬P 16475226115 145752164 :=
  win 68 (j 1 z o) (by decide +kernel)
private theorem v4141 : ¬P 16106127395 503317572 :=
  win 1092 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem v4142 : ¬P 16173236259 438305860 :=
  win 1092 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem v4143 : ¬P 16374562851 243270724 :=
  win 1092 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem v4144 : ¬P 16441671715 178259012 :=
  win 1092 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem v4145 : ¬P 16106127427 503318692 :=
  win 2208 (j 0 z (j 6 z o)) (by decide +kernel)
private theorem v4146 : ¬P 16139681859 470812836 :=
  win 2208 (j 0 z (j 6 z o)) (by decide +kernel)
private theorem v4147 : ¬P 16173236291 438306980 :=
  win 2208 (j 0 z (j 6 z o)) (by decide +kernel)
private theorem v4148 : ¬P 16206790723 405801124 :=
  win 2208 (j 0 z (j 6 z o)) (by decide +kernel)
private theorem v4149 : ¬P 16374562883 243271844 :=
  win 2208 (j 0 z (j 6 z o)) (by decide +kernel)
private theorem v4150 : ¬P 16408117315 210765988 :=
  win 2208 (j 0 z (j 6 z o)) (by decide +kernel)
private theorem v4151 : ¬P 16441671747 178260132 :=
  win 2208 (j 0 z (j 6 z o)) (by decide +kernel)
private theorem v4152 : ¬P 16475226179 145754276 :=
  win 2208 (j 0 z (j 6 z o)) (by decide +kernel)
private theorem v4153 : ¬P 16106127459 503319684 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem v4154 : ¬P 16173236323 438307972 :=
  win 1028 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem v4155 : ¬P 16374562915 243272836 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem v4156 : ¬P 16441671779 178261124 :=
  win 1028 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem v4157 : ¬P 11811160071 4664066280 :=
  win 168 (j 2 z (j 0 z o)) (by decide +kernel)
private theorem v4158 : ¬P 11844714503 4631560424 :=
  win 168 (j 2 z (j 0 z o)) (by decide +kernel)
private theorem v4159 : ¬P 11811160135 4664068264 :=
  win 2216 (j 2 z (j 0 z (j 6 z o))) (by decide +kernel)
private theorem v4160 : ¬P 11844714567 4631562408 :=
  win 2216 (j 2 z (j 0 z (j 6 z o))) (by decide +kernel)
private theorem v4161 : ¬P 16106127367 503316712 :=
  win 168 (j 2 z (j 0 z o)) (by decide +kernel)
private theorem v4162 : ¬P 16139681799 470810856 :=
  win 168 (j 2 z (j 0 z o)) (by decide +kernel)
private theorem v4163 : ¬P 16173236231 438305000 :=
  win 168 (j 2 z (j 0 z o)) (by decide +kernel)
private theorem v4164 : ¬P 16206790663 405799144 :=
  win 168 (j 2 z (j 0 z o)) (by decide +kernel)
private theorem v4165 : ¬P 16374562823 243269864 :=
  win 168 (j 2 z (j 0 z o)) (by decide +kernel)
private theorem v4166 : ¬P 16408117255 210764008 :=
  win 168 (j 2 z (j 0 z o)) (by decide +kernel)
private theorem v4167 : ¬P 16441671687 178258152 :=
  win 168 (j 2 z (j 0 z o)) (by decide +kernel)
private theorem v4168 : ¬P 16475226119 145752296 :=
  win 168 (j 2 z (j 0 z o)) (by decide +kernel)
private theorem v4169 : ¬P 16106127431 503318696 :=
  win 2216 (j 2 z (j 0 z (j 6 z o))) (by decide +kernel)
private theorem v4170 : ¬P 16139681863 470812840 :=
  win 2216 (j 2 z (j 0 z (j 6 z o))) (by decide +kernel)
private theorem v4171 : ¬P 16173236295 438306984 :=
  win 2216 (j 2 z (j 0 z (j 6 z o))) (by decide +kernel)
private theorem v4172 : ¬P 16206790727 405801128 :=
  win 2216 (j 2 z (j 0 z (j 6 z o))) (by decide +kernel)
private theorem v4173 : ¬P 16374562887 243271848 :=
  win 2216 (j 2 z (j 0 z (j 6 z o))) (by decide +kernel)
private theorem v4174 : ¬P 16408117319 210765992 :=
  win 2216 (j 2 z (j 0 z (j 6 z o))) (by decide +kernel)
private theorem v4175 : ¬P 16441671751 178260136 :=
  win 2216 (j 2 z (j 0 z (j 6 z o))) (by decide +kernel)
private theorem v4176 : ¬P 16475226183 145754280 :=
  win 2216 (j 2 z (j 0 z (j 6 z o))) (by decide +kernel)
private theorem v4177 : ¬P 11811160103 4664067272 :=
  win 33554432 (j 30 z o) (by decide +kernel)
private theorem v4178 : ¬P 11811160167 4664069256 :=
  win 33554432 (j 30 z o) (by decide +kernel)
private theorem v4179 : ¬P 16106127399 503317704 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem v4180 : ¬P 16173236263 438305992 :=
  win 1088 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem v4181 : ¬P 16374562855 243270856 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem v4182 : ¬P 16441671719 178259144 :=
  win 1088 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem v4183 : ¬P 16106127463 503319688 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem v4184 : ¬P 16173236327 438307976 :=
  win 169869312 (j 32 z (j 26 z (j 30 z o))) (by decide +kernel)
private theorem v4185 : ¬P 16374562919 243272840 :=
  win 67108864 (j 31 z o) (by decide +kernel)
private theorem v4186 : ¬P 16441671783 178261128 :=
  win 178257920 (j 32 z (j 28 z (j 26 z (j 30 z o)))) (by decide +kernel)
private theorem v4187 : ¬P 16476275823 144738688 :=
  win 33024 (j 3 (j 27 (j 23 (j 21 (j 7 (j 11 (j 10 (j 20 (r v4127) (r v4128)) (j 20 (r v4129) (r v4116))) z) (j 11 z (j 10 (j 20 (r v4130) (r v4131)) (j 20 (r v4132) (r v4117))))) z) z) (j 7 (j 11 (j 10 (j 23 (j 21 (j 20 (r v4133) (r v4134)) (j 20 (r v4135) (r v4136))) (j 21 (j 20 (r v4137) (r v4138)) (j 20 (r v4139) (r v4140)))) (j 23 (j 21 (j 20 (r v4141) (r v4118)) (j 20 (r v4142) (r v4119))) (j 21 (j 20 (r v4143) (r v4120)) (j 20 (r v4144) (r v4121))))) z) (j 11 z (j 10 (j 23 (j 21 (j 20 (r v4145) (r v4146)) (j 20 (r v4147) (r v4148))) (j 21 (j 20 (r v4149) (r v4150)) (j 20 (r v4151) (r v4152)))) (j 23 (j 21 (j 20 (r v4153) (r v4122)) (j 20 (r v4154) (r v4123))) (j 21 (j 20 (r v4155) (r v4124)) (j 20 (r v4156) (r v4125)))))))) (j 10 (j 7 z (j 27 (j 23 (j 21 (j 11 (j 20 (r v4157) (r v4158)) (j 20 (r v4159) (r v4160))) z) z) (j 11 (j 23 (j 21 (j 20 (r v4161) (r v4162)) (j 20 (r v4163) (r v4164))) (j 21 (j 20 (r v4165) (r v4166)) (j 20 (r v4167) (r v4168)))) (j 23 (j 21 (j 20 (r v4169) (r v4170)) (j 20 (r v4171) (r v4172))) (j 21 (j 20 (r v4173) (r v4174)) (j 20 (r v4175) (r v4176))))))) (j 20 (j 7 z (j 27 (j 23 (j 21 (j 11 (r v4177) (r v4178)) z) z) (j 11 (j 23 (j 21 (r v4179) (r v4180)) (j 21 (r v4181) (r v4182))) (j 23 (j 21 (r v4183) (r v4184)) (j 21 (r v4185) (r v4186)))))) o))) (by decide +kernel)
private theorem v4188 : ¬P 7617904683 8726283588 :=
  win 1088 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem v4189 : ¬P 7617937451 8726316356 :=
  win 64 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem v4190 : ¬P 7617905707 8726284612 :=
  win 64 (j 5 z (j 1 z o)) (by decide +kernel)
private theorem v4191 : ¬P 7617938475 8726317380 :=
  win 64 (j 5 z (j 1 z o)) (by decide +kernel)
private theorem v4192 : ¬P 7617904679 8726283464 :=
  win 1088 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem v4193 : ¬P 7617937447 8726316232 :=
  win 64 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem v4194 : ¬P 7617904687 8726283712 :=
  win 128 (j 2 z o) (by decide +kernel)
private theorem v4195 : ¬P 7617937455 8726316480 :=
  win 128 (j 2 z o) (by decide +kernel)
private theorem v4196 : ¬P 1107296291 2215642180 :=
  win 68158532 (j 1 z (j 5 z (j 25 z o))) (by decide +kernel)
private theorem v4197 : ¬P 1174405155 2284848196 :=
  win 2283799620 (j 1 z (j 5 z (j 26 z (j 30 z o)))) (by decide +kernel)
private theorem v4198 : ¬P 1107297315 2215675972 :=
  win 68157440 (j 25 z o) (by decide +kernel)
private theorem v4199 : ¬P 1108344867 2216723524 :=
  win 2149614660 (j 1 z (j 5 z (j 20 z (j 30 z o)))) (by decide +kernel)
private theorem v4200 : ¬P 1175453731 2283832388 :=
  win 2283832388 (j 1 z (j 5 z (j 20 z (j 26 z (j 30 z o))))) (by decide +kernel)
private theorem v4201 : ¬P 1108345891 2216724548 :=
  win 67108864 (j 25 z o) (by decide +kernel)
private theorem v4202 : ¬P 1175454755 2283833412 :=
  win 68 (j 5 z (j 1 z o)) (by decide +kernel)
private theorem v4203 : ¬P 1107296295 2215642312 :=
  win 68157440 (j 25 z o) (by decide +kernel)
private theorem v4204 : ¬P 1174405159 2284848328 :=
  win 2283798528 (j 26 z (j 30 z o)) (by decide +kernel)
private theorem v4205 : ¬P 1108344871 2216723656 :=
  win 2149613568 (j 20 z (j 30 z o)) (by decide +kernel)
private theorem v4206 : ¬P 1175453735 2283832520 :=
  win 2283831296 (j 20 z (j 26 z (j 30 z o))) (by decide +kernel)
private theorem v4207 : ¬P 1107296355 2215644292 :=
  win 68157440 (j 25 z o) (by decide +kernel)
private theorem v4208 : ¬P 1174405219 2284850308 :=
  win 2283798528 (j 26 z (j 30 z o)) (by decide +kernel)
private theorem v4209 : ¬P 1107296359 2215644296 :=
  win 68157440 (j 25 z o) (by decide +kernel)
private theorem v4210 : ¬P 1174405223 2284850312 :=
  win 2283798528 (j 26 z (j 30 z o)) (by decide +kernel)
private theorem v4211 : ¬P 1107297379 2215676036 :=
  win 68157440 (j 25 z o) (by decide +kernel)
private theorem v4212 : ¬P 1107297383 2215676040 :=
  win 68157440 (j 25 z o) (by decide +kernel)
private theorem v4213 : ¬P 1108345955 2216724612 :=
  win 67108864 (j 25 z o) (by decide +kernel)
private theorem v4214 : ¬P 1175454819 2283833476 :=
  win 2283798528 (j 20 z (j 26 z (j 30 z o))) (by decide +kernel)
private theorem v4215 : ¬P 1108345959 2216724616 :=
  win 67108864 (j 25 z o) (by decide +kernel)
private theorem v4216 : ¬P 1175454823 2283833480 :=
  win 2283798528 (j 20 z (j 26 z (j 30 z o))) (by decide +kernel)
private theorem v4217 : ¬P 7617905767 8726284424 :=
  win 8589934592 (j 32 (j 7 (j 3 (j 15 (j 11 (j 21 (j 27 (r v4196) z) (j 27 z (r v4197))) z) (j 21 (j 11 z (j 27 (r v4198) z)) (j 11 (j 27 (r v4199) (r v4200)) (j 27 (r v4201) (r v4202))))) z) (j 11 (j 3 z (j 21 (j 15 (j 27 (r v4203) z) z) (j 15 (j 27 z (r v4204)) (j 27 (r v4205) (r v4206))))) (j 15 (j 3 (j 21 (j 27 (r v4207) z) (j 27 z (r v4208))) (j 21 (j 27 (r v4209) z) (j 27 z (r v4210)))) (j 21 (j 27 (j 3 (r v4211) (r v4212)) z) (j 3 (j 27 (r v4213) (r v4214)) (j 27 (r v4215) (r v4216))))))) o) (by decide +kernel)
private theorem v4218 : ¬P 1107296289 2215642178 :=
  win 68158528 (j 5 z (j 25 z o)) (by decide +kernel)
private theorem v4219 : ¬P 3254779937 4363125826 :=
  win 4363125824 (j 5 z (j 25 z (j 31 z o))) (by decide +kernel)
private theorem v4220 : ¬P 1174405153 2284848194 :=
  win 2283799616 (j 5 z (j 26 z (j 30 z o))) (by decide +kernel)
private theorem v4221 : ¬P 3321888801 4432331842 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem v4222 : ¬P 1107296353 2215644290 :=
  win 68159618 (j 0 z (j 6 z (j 25 z o))) (by decide +kernel)
private theorem v4223 : ¬P 3254780001 4363127938 :=
  win 4363126914 (j 0 z (j 6 z (j 25 z (j 31 z o)))) (by decide +kernel)
private theorem v4224 : ¬P 1174405217 2284850306 :=
  win 2283800706 (j 0 z (j 6 z (j 26 z (j 30 z o)))) (by decide +kernel)
private theorem v4225 : ¬P 3321888865 4432333954 :=
  win 2178 (j 0 z (j 6 z o)) (by decide +kernel)
private theorem v4226 : ¬P 3254779939 4363125828 :=
  win 4363125828 (j 1 z (j 5 z (j 25 z (j 31 z o)))) (by decide +kernel)
private theorem v4227 : ¬P 3321888803 4432331844 :=
  win 1092 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem v4228 : ¬P 3254780003 4363127940 :=
  win 4363124736 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem v4229 : ¬P 3321888867 4432333956 :=
  win 4296015872 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem v4230 : ¬P 1108344865 2216723522 :=
  win 2149614656 (j 5 z (j 20 z (j 30 z o))) (by decide +kernel)
private theorem v4231 : ¬P 3255828513 4364207170 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem v4232 : ¬P 1175453729 2283832386 :=
  win 2283832384 (j 5 z (j 20 z (j 26 z (j 30 z o)))) (by decide +kernel)
private theorem v4233 : ¬P 3322937377 4431316034 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem v4234 : ¬P 3255829537 4364208194 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem v4235 : ¬P 3322938401 4431317058 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem v4236 : ¬P 3255829601 4364208258 :=
  win 4362076160 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem v4237 : ¬P 3322938465 4431317122 :=
  win 2178 (j 0 z (j 6 z (j 10 z o))) (by decide +kernel)
private theorem v4238 : ¬P 7617938535 8726317192 :=
  win 8590000136 (j 15 (j 2 (j 7 (j 11 (j 21 (j 27 (j 32 (r v4218) (r v4219)) z) (j 27 z (j 32 (r v4220) (r v4221)))) z) (j 11 z (j 21 (j 27 (j 32 (r v4222) (r v4223)) z) (j 27 z (j 32 (r v4224) (r v4225)))))) (j 7 (j 11 (j 21 (j 27 (j 32 (r v4196) (r v4226)) z) (j 27 z (j 32 (r v4197) (r v4227)))) z) (j 11 z (j 21 (j 27 (j 32 (r v4207) (r v4228)) z) (j 27 z (j 32 (r v4208) (r v4229))))))) (j 2 (j 11 (j 21 z (j 7 (j 27 (j 32 (r v4230) (r v4231)) (j 32 (r v4232) (r v4233))) z)) (j 21 (j 27 (j 7 (j 32 (r v3796) (r v3818)) (j 32 (r v3797) (r v3819))) z) (j 7 (j 27 (j 32 (r v3798) (r v4234)) (j 32 (r v3799) (r v4235))) (j 27 (j 32 (r v3800) (r v4236)) (j 32 (r v3801) (r v4237)))))) (j 32 (j 11 (j 21 z (j 7 (j 27 (r v4199) (r v4200)) z)) (j 21 (j 27 (j 7 (r v4198) (r v4211)) z) (j 7 (j 27 (r v4201) (r v4202)) (j 27 (r v4213) (r v4214))))) o))) (by decide +kernel)
private theorem v4239 : ¬P 1107296299 2215642436 :=
  win 68157440 (j 25 z o) (by decide +kernel)
private theorem v4240 : ¬P 1174405163 2284848452 :=
  win 2283798528 (j 26 z (j 30 z o)) (by decide +kernel)
private theorem v4241 : ¬P 1107297323 2215676228 :=
  win 68157440 (j 25 z o) (by decide +kernel)
private theorem v4242 : ¬P 1108344875 2216723780 :=
  win 2149613568 (j 20 z (j 30 z o)) (by decide +kernel)
private theorem v4243 : ¬P 1175453739 2283832644 :=
  win 2283831296 (j 20 z (j 26 z (j 30 z o))) (by decide +kernel)
private theorem v4244 : ¬P 1108345899 2216724804 :=
  win 67108864 (j 25 z o) (by decide +kernel)
private theorem v4245 : ¬P 1175454763 2283833668 :=
  win 2283798528 (j 20 z (j 26 z (j 30 z o))) (by decide +kernel)
private theorem v4246 : ¬P 1107296303 2215642560 :=
  win 68157440 (j 25 z o) (by decide +kernel)
private theorem v4247 : ¬P 1174405167 2284848576 :=
  win 2283798528 (j 26 z (j 30 z o)) (by decide +kernel)
private theorem v4248 : ¬P 1108344879 2216723904 :=
  win 2149613568 (j 20 z (j 30 z o)) (by decide +kernel)
private theorem v4249 : ¬P 1175453743 2283832768 :=
  win 2283831296 (j 20 z (j 26 z (j 30 z o))) (by decide +kernel)
private theorem v4250 : ¬P 1107296367 2215644544 :=
  win 68157440 (j 25 z o) (by decide +kernel)
private theorem v4251 : ¬P 1174405231 2284850560 :=
  win 2283798528 (j 26 z (j 30 z o)) (by decide +kernel)
private theorem v4252 : ¬P 1107297391 2215676288 :=
  win 68157440 (j 25 z o) (by decide +kernel)
private theorem v4253 : ¬P 1108345967 2216724864 :=
  win 67108864 (j 25 z o) (by decide +kernel)
private theorem v4254 : ¬P 1175454831 2283833728 :=
  win 2283798528 (j 20 z (j 26 z (j 30 z o))) (by decide +kernel)
private theorem v4255 : ¬P 7617905775 8726284672 :=
  win 8589934592 (j 32 (j 7 (j 8 z (j 15 (j 11 (j 21 (j 27 (r v4239) z) (j 27 z (r v4240))) z) (j 21 (j 11 z (j 27 (r v4241) z)) (j 11 (j 27 (r v4242) (r v4243)) (j 27 (r v4244) (r v4245)))))) (j 11 (j 21 (j 15 (j 27 (j 8 (r v4203) (r v4246)) z) z) (j 8 (j 15 (j 27 z (r v4204)) (j 27 (r v4205) (r v4206))) (j 15 (j 27 z (r v4247)) (j 27 (r v4248) (r v4249))))) (j 15 (j 8 (j 21 (j 27 (r v4209) z) (j 27 z (r v4210))) (j 21 (j 27 (r v4250) z) (j 27 z (r v4251)))) (j 21 (j 27 (j 8 (r v4212) (r v4252)) z) (j 8 (j 27 (r v4215) (r v4216)) (j 27 (r v4253) (r v4254))))))) o) (by decide +kernel)
private theorem v4256 : ¬P 3254779947 4363126084 :=
  win 4363124736 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem v4257 : ¬P 3321888811 4432332100 :=
  win 4296015872 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem v4258 : ¬P 3254779943 4363125960 :=
  win 4363124736 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem v4259 : ¬P 3321888807 4432331976 :=
  win 4296015872 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem v4260 : ¬P 3254780007 4363127944 :=
  win 4363124736 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem v4261 : ¬P 3321888871 4432333960 :=
  win 4296015872 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem v4262 : ¬P 3254779951 4363126208 :=
  win 4363124736 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem v4263 : ¬P 3321888815 4432332224 :=
  win 128 (j 2 z o) (by decide +kernel)
private theorem v4264 : ¬P 3254780015 4363128192 :=
  win 4363124736 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem v4265 : ¬P 3321888879 4432334208 :=
  win 4296015872 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem v4266 : ¬P 7617938543 8726317440 :=
  win 8590000128 (j 15 (j 7 (j 8 z (j 11 (j 21 (j 27 (j 32 (r v4239) (r v4256)) z) (j 27 z (j 32 (r v4240) (r v4257)))) z)) (j 8 (j 11 (j 21 (j 27 (j 32 (r v4203) (r v4258)) z) (j 27 z (j 32 (r v4204) (r v4259)))) (j 21 (j 27 (j 32 (r v4209) (r v4260)) z) (j 27 z (j 32 (r v4210) (r v4261))))) (j 11 (j 21 (j 27 (j 32 (r v4246) (r v4262)) z) (j 27 z (j 32 (r v4247) (r v4263)))) (j 21 (j 27 (j 32 (r v4250) (r v4264)) z) (j 27 z (j 32 (r v4251) (r v4265))))))) (j 32 (j 7 (j 8 z (j 21 (j 11 z (j 27 (r v4241) z)) (j 11 (j 27 (r v4242) (r v4243)) (j 27 (r v4244) (r v4245))))) (j 11 (j 21 z (j 8 (j 27 (r v4205) (r v4206)) (j 27 (r v4248) (r v4249)))) (j 21 (j 27 (j 8 (r v4212) (r v4252)) z) (j 8 (j 27 (r v4215) (r v4216)) (j 27 (r v4253) (r v4254)))))) o)) (by decide +kernel)
private theorem v4267 : ¬P 16476308591 144771456 :=
  win 8388608 (j 28 (j 27 z (j 7 (j 8 z (j 21 (j 11 (j 16 z (r v4016)) (j 16 (r v4019) (r v4022))) (j 11 (j 16 (r v4188) (r v4189)) (j 16 (r v4190) (r v4191))))) (j 11 (j 21 (j 16 z (j 8 (r v4025) (r v4028))) (j 8 (j 16 (r v4192) (r v4193)) (j 16 (r v4194) (r v4195)))) (j 21 (j 8 (j 16 (r v4031) (r v4034)) (j 16 (r v4037) (r v4040))) (j 8 (j 16 (r v4217) (r v4238)) (j 16 (r v4255) (r v4266))))))) o) (by decide +kernel)
private theorem v4268 : ¬P 16610492459 14714180 :=
  win 1088 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem v4269 : ¬P 16618881067 6587716 :=
  win 1088 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem v4270 : ¬P 16610493483 14715204 :=
  win 64 (j 5 z (j 1 z o)) (by decide +kernel)
private theorem v4271 : ¬P 16618882091 6588740 :=
  win 64 (j 5 z (j 1 z o)) (by decide +kernel)
private theorem v4272 : ¬P 16610492455 14714056 :=
  win 1088 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem v4273 : ¬P 16618881063 6587592 :=
  win 1088 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem v4274 : ¬P 16610492463 14714304 :=
  win 128 (j 2 z o) (by decide +kernel)
private theorem v4275 : ¬P 16618881071 6587840 :=
  win 128 (j 2 z o) (by decide +kernel)
private theorem v4276 : ¬P 11845763107 4632642628 :=
  win 1092 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem v4277 : ¬P 11844715555 4631595076 :=
  win 68157440 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem v4278 : ¬P 11845764131 4632643652 :=
  win 68 (j 5 z (j 1 z o)) (by decide +kernel)
private theorem v4279 : ¬P 11844714535 4631561416 :=
  win 68157440 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem v4280 : ¬P 11844714599 4631563400 :=
  win 68157440 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem v4281 : ¬P 11844715619 4631595140 :=
  win 68157440 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem v4282 : ¬P 11845764195 4632643716 :=
  win 67108864 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem v4283 : ¬P 16610493543 14715016 :=
  win 4194304 (j 27 (j 23 (j 7 (j 3 (j 15 (j 11 (j 21 (r v4116) z) z) (j 11 (j 21 z (r v4276)) (j 21 (r v4277) (r v4278)))) z) (j 11 (j 3 z (j 15 (j 21 (r v4279) z) (j 21 z (r v4047)))) (j 15 (j 21 (j 3 (r v4117) (r v4280)) z) (j 3 (j 21 (r v4281) (r v4282)) (j 21 (r v4032) (r v4051)))))) z) o) (by decide +kernel)
private theorem v4284 : ¬P 16542335009 80741442 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem v4285 : ¬P 16550723617 72614978 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem v4286 : ¬P 16609443873 15729730 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem v4287 : ¬P 16617832481 7603266 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem v4288 : ¬P 16618881057 6587458 :=
  win 1088 (j 5 z o) (by decide +kernel)
private theorem v4289 : ¬P 16542335073 80743554 :=
  win 2178 (j 0 z (j 6 z o)) (by decide +kernel)
private theorem v4290 : ¬P 16609443937 15731842 :=
  win 2178 (j 0 z (j 6 z o)) (by decide +kernel)
private theorem v4291 : ¬P 16550723681 72617090 :=
  win 2178 (j 0 z (j 6 z o)) (by decide +kernel)
private theorem v4292 : ¬P 16617832545 7605378 :=
  win 2178 (j 0 z (j 6 z o)) (by decide +kernel)
private theorem v4293 : ¬P 16542336033 80775234 :=
  win 34818 (j 0 z (j 10 z o)) (by decide +kernel)
private theorem v4294 : ¬P 16550724641 72648770 :=
  win 34818 (j 0 z (j 10 z o)) (by decide +kernel)
private theorem v4295 : ¬P 16542336097 80775298 :=
  win 34946 (j 0 z (j 6 z (j 10 z o))) (by decide +kernel)
private theorem v4296 : ¬P 16550724705 72648834 :=
  win 34946 (j 0 z (j 6 z (j 10 z o))) (by decide +kernel)
private theorem v4297 : ¬P 16618882081 6588482 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem v4298 : ¬P 16618882145 6588546 :=
  win 2178 (j 0 z (j 6 z (j 10 z o))) (by decide +kernel)
private theorem v4299 : ¬P 16618882151 6588552 :=
  win 8 (j 2 (j 11 (j 7 (j 22 (j 18 (j 21 (j 15 (r v4106) z) (j 15 (r v4108) (r v4005))) z) (j 21 (j 15 (j 18 (r v4284) (r v4285)) z) (j 18 (j 15 (r v4286) (r v4006)) (j 15 (r v4287) (r v4288))))) z) (j 15 (j 7 z (j 22 (j 18 (j 21 (r v4111) (r v4112)) z) (j 18 (j 21 (r v4289) (r v4290)) (j 21 (r v4291) (r v4292))))) (j 22 (j 18 (j 21 (j 7 (r v4113) (r v4114)) (j 7 (r v4009) (r v4011))) z) (j 21 (j 7 (j 18 (r v4293) (r v4294)) (j 18 (r v4295) (r v4296))) (j 7 (j 18 (r v4010) (r v4297)) (j 18 (r v4012) (r v4298))))))) o) (by decide +kernel)
private theorem v4300 : ¬P 11844714539 4631561540 :=
  win 68157440 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem v4301 : ¬P 11844714543 4631561664 :=
  win 128 (j 2 z o) (by decide +kernel)
private theorem v4302 : ¬P 11844714607 4631563648 :=
  win 68157440 (j 25 z (j 31 z o)) (by decide +kernel)
private theorem v4303 : ¬P 16610493551 14715264 :=
  win 4194304 (j 27 (j 23 (j 7 (j 8 z (j 15 (j 11 (j 21 (r v4300) z) z) (j 11 (j 21 z (r v4043)) (j 21 (r v4020) (r v4045))))) (j 11 (j 8 (j 15 (j 21 (r v4279) z) (j 21 z (r v4047))) (j 15 (j 21 (r v4301) z) (j 21 z (r v4049)))) (j 15 (j 21 (j 8 (r v4280) (r v4302)) z) (j 8 (j 21 (r v4032) (r v4051)) (j 21 (r v4038) (r v4053)))))) z) o) (by decide +kernel)
private theorem v4304 : ¬P 13958643715 2583691364 :=
  win 68 (j 1 z o) (by decide +kernel)
private theorem v4305 : ¬P 14227079171 2323644516 :=
  win 68 (j 1 z o) (by decide +kernel)
private theorem v4306 : ¬P 13958643747 2583692356 :=
  win 1092 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem v4307 : ¬P 14227079203 2323645508 :=
  win 1092 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem v4308 : ¬P 13958643779 2583693476 :=
  win 2208 (j 0 z (j 6 z o)) (by decide +kernel)
private theorem v4309 : ¬P 14227079235 2323646628 :=
  win 2208 (j 0 z (j 6 z o)) (by decide +kernel)
private theorem v4310 : ¬P 13958643811 2583694468 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem v4311 : ¬P 14227079267 2323647620 :=
  win 142606336 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem v4312 : ¬P 13958643719 2583691496 :=
  win 168 (j 2 z (j 0 z o)) (by decide +kernel)
private theorem v4313 : ¬P 14227079175 2323644648 :=
  win 168 (j 2 z (j 0 z o)) (by decide +kernel)
private theorem v4314 : ¬P 13958643751 2583692488 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem v4315 : ¬P 14227079207 2323645640 :=
  win 142606336 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem v4316 : ¬P 13958643783 2583693480 :=
  win 2216 (j 2 z (j 0 z (j 6 z o))) (by decide +kernel)
private theorem v4317 : ¬P 14227079239 2323646632 :=
  win 2216 (j 2 z (j 0 z (j 6 z o))) (by decide +kernel)
private theorem v4318 : ¬P 13958643815 2583694472 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem v4319 : ¬P 14227079271 2323647624 :=
  win 142606336 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem v4320 : ¬P 16240345091 373293156 :=
  win 68 (j 1 z o) (by decide +kernel)
private theorem v4321 : ¬P 16273899523 340787300 :=
  win 68 (j 1 z o) (by decide +kernel)
private theorem v4322 : ¬P 16508780547 113246308 :=
  win 68 (j 1 z o) (by decide +kernel)
private theorem v4323 : ¬P 16542334979 80740452 :=
  win 68 (j 1 z o) (by decide +kernel)
private theorem v4324 : ¬P 16240345123 373294148 :=
  win 1092 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem v4325 : ¬P 16273899555 340788292 :=
  win 1092 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem v4326 : ¬P 16508780579 113247300 :=
  win 1092 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem v4327 : ¬P 16542335011 80741444 :=
  win 1092 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem v4328 : ¬P 16240345155 373295268 :=
  win 2208 (j 0 z (j 6 z o)) (by decide +kernel)
private theorem v4329 : ¬P 16273899587 340789412 :=
  win 2208 (j 0 z (j 6 z o)) (by decide +kernel)
private theorem v4330 : ¬P 16508780611 113248420 :=
  win 2208 (j 0 z (j 6 z o)) (by decide +kernel)
private theorem v4331 : ¬P 16542335043 80742564 :=
  win 2208 (j 0 z (j 6 z o)) (by decide +kernel)
private theorem v4332 : ¬P 16240345187 373296260 :=
  win 1028 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem v4333 : ¬P 16273899619 340790404 :=
  win 1028 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem v4334 : ¬P 16508780643 113249412 :=
  win 1028 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem v4335 : ¬P 16542335075 80743556 :=
  win 1028 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem v4336 : ¬P 16240345095 373293288 :=
  win 168 (j 2 z (j 0 z o)) (by decide +kernel)
private theorem v4337 : ¬P 16273899527 340787432 :=
  win 168 (j 2 z (j 0 z o)) (by decide +kernel)
private theorem v4338 : ¬P 16508780551 113246440 :=
  win 168 (j 2 z (j 0 z o)) (by decide +kernel)
private theorem v4339 : ¬P 16542334983 80740584 :=
  win 168 (j 2 z (j 0 z o)) (by decide +kernel)
private theorem v4340 : ¬P 16240345159 373295272 :=
  win 2216 (j 2 z (j 0 z (j 6 z o))) (by decide +kernel)
private theorem v4341 : ¬P 16273899591 340789416 :=
  win 2216 (j 2 z (j 0 z (j 6 z o))) (by decide +kernel)
private theorem v4342 : ¬P 16508780615 113248424 :=
  win 2216 (j 2 z (j 0 z (j 6 z o))) (by decide +kernel)
private theorem v4343 : ¬P 16542335047 80742568 :=
  win 2216 (j 2 z (j 0 z (j 6 z o))) (by decide +kernel)
private theorem v4344 : ¬P 16139681831 470811848 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem v4345 : ¬P 16240345127 373294280 :=
  win 1088 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem v4346 : ¬P 16273899559 340788424 :=
  win 1088 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem v4347 : ¬P 16139681895 470813832 :=
  win 134217728 (j 32 z o) (by decide +kernel)
private theorem v4348 : ¬P 16240345191 373296264 :=
  win 339738624 (j 31 z (j 27 z (j 33 z o))) (by decide +kernel)
private theorem v4349 : ¬P 16273899623 340790408 :=
  win 340787200 (j 31 z (j 27 z (j 25 z (j 33 z o)))) (by decide +kernel)
private theorem v4350 : ¬P 16508780583 113247432 :=
  win 1088 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem v4351 : ¬P 12884901891 2550136932 :=
  win 2281701444 (j 1 z (j 32 z o)) (by decide +kernel)
private theorem v4352 : ¬P 13019119619 2487222372 :=
  win 339738692 (j 1 z (j 27 z (j 33 z o))) (by decide +kernel)
private theorem v4353 : ¬P 13153337347 2290090084 :=
  win 2290090052 (j 1 z (j 28 z (j 32 z o))) (by decide +kernel)
private theorem v4354 : ¬P 13287555075 2227175524 :=
  win 68 (j 1 z o) (by decide +kernel)
private theorem v4355 : ¬P 12884901923 2550137924 :=
  win 2281702468 (j 1 z (j 5 z (j 32 z o))) (by decide +kernel)
private theorem v4356 : ¬P 13019119651 2487223364 :=
  win 339739716 (j 1 z (j 5 z (j 27 z (j 33 z o)))) (by decide +kernel)
private theorem v4357 : ¬P 13153337379 2290091076 :=
  win 2290091076 (j 1 z (j 5 z (j 28 z (j 32 z o)))) (by decide +kernel)
private theorem v4358 : ¬P 13287555107 2227176516 :=
  win 1092 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem v4359 : ¬P 12884901955 2550139044 :=
  win 2281703584 (j 0 z (j 6 z (j 32 z o))) (by decide +kernel)
private theorem v4360 : ¬P 13019119683 2487224484 :=
  win 339740832 (j 0 z (j 6 z (j 27 z (j 33 z o)))) (by decide +kernel)
private theorem v4361 : ¬P 13153337411 2290092196 :=
  win 2290092192 (j 0 z (j 6 z (j 28 z (j 32 z o)))) (by decide +kernel)
private theorem v4362 : ¬P 13287555139 2227177636 :=
  win 2208 (j 0 z (j 6 z o)) (by decide +kernel)
private theorem v4363 : ¬P 12884901987 2550140036 :=
  win 2281701376 (j 32 z o) (by decide +kernel)
private theorem v4364 : ¬P 13019119715 2487225476 :=
  win 339738624 (j 27 z (j 33 z o)) (by decide +kernel)
private theorem v4365 : ¬P 13153337443 2290093188 :=
  win 2290089984 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem v4366 : ¬P 13287555171 2227178628 :=
  win 2155872256 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem v4367 : ¬P 12884901895 2550137064 :=
  win 2281701544 (j 2 z (j 0 z (j 32 z o))) (by decide +kernel)
private theorem v4368 : ¬P 13019119623 2487222504 :=
  win 339738792 (j 2 z (j 0 z (j 27 z (j 33 z o)))) (by decide +kernel)
private theorem v4369 : ¬P 13153337351 2290090216 :=
  win 2290090152 (j 2 z (j 0 z (j 28 z (j 32 z o)))) (by decide +kernel)
private theorem v4370 : ¬P 13287555079 2227175656 :=
  win 168 (j 2 z (j 0 z o)) (by decide +kernel)
private theorem v4371 : ¬P 12884901927 2550138056 :=
  win 2281701376 (j 32 z o) (by decide +kernel)
private theorem v4372 : ¬P 13019119655 2487223496 :=
  win 339738624 (j 27 z (j 33 z o)) (by decide +kernel)
private theorem v4373 : ¬P 13153337383 2290091208 :=
  win 2290089984 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem v4374 : ¬P 13287555111 2227176648 :=
  win 2155872256 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem v4375 : ¬P 12884901959 2550139048 :=
  win 2281703592 (j 2 z (j 0 z (j 6 z (j 32 z o)))) (by decide +kernel)
private theorem v4376 : ¬P 13019119687 2487224488 :=
  win 339740840 (j 2 z (j 0 z (j 6 z (j 27 z (j 33 z o))))) (by decide +kernel)
private theorem v4377 : ¬P 13153337415 2290092200 :=
  win 2290092200 (j 2 z (j 0 z (j 6 z (j 28 z (j 32 z o))))) (by decide +kernel)
private theorem v4378 : ¬P 13287555143 2227177640 :=
  win 2216 (j 2 z (j 0 z (j 6 z o))) (by decide +kernel)
private theorem v4379 : ¬P 12884901991 2550140040 :=
  win 2281701376 (j 32 z o) (by decide +kernel)
private theorem v4380 : ¬P 13019119719 2487225480 :=
  win 339738624 (j 27 z (j 33 z o)) (by decide +kernel)
private theorem v4381 : ¬P 13153337447 2290093192 :=
  win 2290089984 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem v4382 : ¬P 13287555175 2227178632 :=
  win 2155872256 (j 28 z (j 32 z o)) (by decide +kernel)
private theorem v4383 : ¬P 16508780647 113249416 :=
  win 33554432 (j 30 (j 7 (j 3 (j 11 (j 10 (j 23 (j 22 (j 26 (r v4351) z) (j 26 z (r v4352))) (j 22 (j 26 (r v4353) z) (j 26 z (r v4354)))) (j 23 (j 22 (j 26 (r v4355) z) (j 26 z (r v4356))) (j 22 (j 26 (r v4357) z) (j 26 z (r v4358))))) z) z) (j 3 (j 11 z (j 10 (j 23 (j 22 (j 26 (r v4359) z) (j 26 z (r v4360))) (j 22 (j 26 (r v4361) z) (j 26 z (r v4362)))) (j 23 (j 22 (j 26 (r v4363) z) (j 26 z (r v4364))) (j 22 (j 26 (r v4365) z) (j 26 z (r v4366)))))) (j 11 (j 10 (j 23 (j 22 (j 26 (r v4367) z) (j 26 z (r v4368))) (j 22 (j 26 (r v4369) z) (j 26 z (r v4370)))) (j 23 (j 22 (j 26 (r v4371) z) (j 26 z (r v4372))) (j 22 (j 26 (r v4373) z) (j 26 z (r v4374))))) (j 10 (j 23 (j 22 (j 26 (r v4375) z) (j 26 z (r v4376))) (j 22 (j 26 (r v4377) z) (j 26 z (r v4378)))) (j 23 (j 22 (j 26 (r v4379) z) (j 26 z (r v4380))) (j 22 (j 26 (r v4381) z) (j 26 z (r v4382)))))))) o) (by decide +kernel)
private theorem v4384 : ¬P 16618882159 6588800 :=
  win 2392320 (j 26 (j 22 (j 20 (j 7 (j 3 (j 11 (j 10 (j 23 (r v4304) (r v4305)) (j 23 (r v4306) (r v4307))) z) z) (j 3 (j 11 z (j 10 (j 23 (r v4308) (r v4309)) (j 23 (r v4310) (r v4311)))) (j 11 (j 10 (j 23 (r v4312) (r v4313)) (j 23 (r v4314) (r v4315))) (j 10 (j 23 (r v4316) (r v4317)) (j 23 (r v4318) (r v4319)))))) z) z) (j 3 (j 7 (j 11 (j 10 (j 23 (j 22 (j 20 (r v4133) (r v4134)) (j 20 (r v4320) (r v4321))) (j 22 (j 20 (r v4137) (r v4138)) (j 20 (r v4322) (r v4323)))) (j 23 (j 22 (j 20 (r v4141) (r v4118)) (j 20 (r v4324) (r v4325))) (j 22 (j 20 (r v4143) (r v4120)) (j 20 (r v4326) (r v4327))))) z) (j 11 z (j 10 (j 23 (j 22 (j 20 (r v4145) (r v4146)) (j 20 (r v4328) (r v4329))) (j 22 (j 20 (r v4149) (r v4150)) (j 20 (r v4330) (r v4331)))) (j 23 (j 22 (j 20 (r v4153) (r v4122)) (j 20 (r v4332) (r v4333))) (j 22 (j 20 (r v4155) (r v4124)) (j 20 (r v4334) (r v4335))))))) (j 10 (j 7 z (j 11 (j 23 (j 22 (j 20 (r v4161) (r v4162)) (j 20 (r v4336) (r v4337))) (j 22 (j 20 (r v4165) (r v4166)) (j 20 (r v4338) (r v4339)))) (j 23 (j 22 (j 20 (r v4169) (r v4170)) (j 20 (r v4340) (r v4341))) (j 22 (j 20 (r v4173) (r v4174)) (j 20 (r v4342) (r v4343)))))) (j 23 (j 7 z (j 11 (j 22 (j 20 (r v4179) (r v4344)) (j 20 (r v4345) (r v4346))) (j 22 (j 20 (r v4183) (r v4347)) (j 20 (r v4348) (r v4349))))) (j 20 (j 7 z (j 11 (j 22 (r v4181) (r v4350)) (j 22 (r v4185) (r v4383)))) o))))) (by decide +kernel)
private theorem v4385 : ¬P 16621010983 4523208 :=
  win 64 (j 1 z (j 5 z o)) (by decide +kernel)
private theorem v4386 : ¬P 16621010977 4523074 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem v4387 : ¬P 16621012001 4524098 :=
  win 64 (j 5 z o) (by decide +kernel)
private theorem v4388 : ¬P 16621012065 4524162 :=
  win 2178 (j 10 z (j 0 z (j 6 z o))) (by decide +kernel)
private theorem v4389 : ¬P 16621012071 4524168 :=
  win 8 (j 2 (j 22 (j 18 (j 11 (j 7 (j 16 (r v4005) (r v4007)) z) (j 7 (j 16 (r v4009) (r v4013)) (j 16 (r v4011) (r v4014)))) z) (j 11 (j 7 (j 16 (j 18 (r v4006) (r v4288)) (j 18 (r v4008) (r v4386))) z) (j 16 (j 7 (j 18 (r v4010) (r v4297)) (j 18 (r v4012) (r v4298))) (j 7 (j 18 (r v3723) (r v4387)) (j 18 (r v3734) (r v4388)))))) o) (by decide +kernel)
private theorem v4390 : ¬P 16625534319 141440 :=
  win 139264 (j 22 (j 18 (j 7 (j 8 z (j 11 (j 16 (r v4094) (r v4095)) (j 16 (r v4096) (r v4097)))) (j 11 (j 8 (j 16 (r v4098) (r v4099)) (j 16 (r v4100) (r v4101))) (j 8 (j 16 (r v4115) (r v4126)) (j 16 (r v4187) (r v4267))))) z) (j 16 (j 7 (j 8 z (j 11 (j 18 (r v4268) (r v4269)) (j 18 (r v4270) (r v4271)))) (j 11 (j 8 (j 18 (r v4272) (r v4273)) (j 18 (r v4274) (r v4275))) (j 8 (j 18 (r v4283) (r v4299)) (j 18 (r v4303) (r v4384))))) (j 8 (j 7 z (j 11 (j 18 (r v3985) (r v4385)) (j 18 (r v4015) (r v4389)))) (j 18 (j 7 (j 11 (r v3987) (r v3992)) (j 11 (r v3989) (r v4065))) o)))) (by decide +kernel)

theorem base3f : P 15552 294 := v8
theorem base7f : P 15776 77 := v20
theorem base8f : P 507328 46 := v59
theorem base10f : P 15752 100 := v66
theorem base12f : P 507304 69 := v84
theorem base13f : P 507336 38 := v89
theorem base14f : P 507340 34 := v92
theorem base17f : P 16233728 2216 := v135
theorem base19f : P 504072 3200 := v145
theorem base20f : P 16234888 1088 := v169
theorem base22f : P 504072 3204 := v170
theorem base23f : P 16234888 1092 := v199
theorem base24f : P 16234894 1089 := v238
theorem base26f : P 519516288 35076 := v298
theorem base27f : P 519516416 34952 := v320
theorem base29f : P 519516552 34880 := v384
theorem base31f : P 16130444 102466 := v403
theorem base33f : P 519516556 34882 := v525
theorem base34f : P 519516623 34848 := v577
theorem base38f : P 516174216 3278916 := v601
theorem base39f : P 16624529800 1116228 := v889
theorem base41f : P 516170124 3280962 := v891
theorem base42f : P 16623346060 2265154 := v1077
theorem base43f : P 516170127 3280992 := v1105
theorem base44f : P 16623346063 2265184 := v1357
theorem base45f : P 16623351279 2263040 := v1610
theorem base46f : P 16517574912 104925192 := v1655
theorem base47f : P 531984953600 35719176 := v1982
theorem base49f : P 531984949640 35721280 := v2191
theorem base51f : P 531984949644 35721282 := v2672
theorem base53f : P 528562397576 3357610052 := v2716
theorem base56f : P 544752588431752 36578594880 := v3438
theorem board1_4_1 : ¬P 3 4 := v3439
theorem board1_3_1 : ¬P 1 10 := v3440
theorem board2_4_1 : ¬P 227 260 := v3443
theorem board2_3_1 : ¬P 353 138 := v3444
theorem board2_4_2 : ¬P 103 136 := v3446
theorem board2_3_2 : ¬P 43 324 := v3447
theorem board3_4_1 : ¬P 15587 260 := v3451
theorem board3_3_1 : ¬P 15713 138 := v3456
theorem board3_4_3 : ¬P 3311 4352 := v3461
theorem board3_3_3 : ¬P 1391 10368 := v3464
theorem board6_4_2 : ¬P 519543911 8328 := v3535
theorem board6_3_2 : ¬P 519547947 4420 := v3568
theorem board7_4_1 : ¬P 16625679587 260 := v3897
theorem board7_3_1 : ¬P 16625679713 138 := v3915
theorem board7_4_2 : ¬P 16625671271 8328 := v3936
theorem board7_3_2 : ¬P 16625675307 4420 := v3981
theorem board7_4_3 : ¬P 16625405167 266496 := v4093
theorem board7_3_3 : ¬P 16625534319 141440 := v4390

end LinkStones.Four

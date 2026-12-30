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

theorem c4_31 : Forces 4 ⟨835600,206344,32718636⟩ :=
  certify 139264 (b 14 (u 524288) (b 18 (u 16384) e)) (by decide +kernel)

theorem c4_32 : Forces 4 ⟨966672,79368,32587692⟩ :=
  certify 8192 (b 14 (u 524288) (b 18 (u 16384) e)) (by decide +kernel)

theorem c4_33 : Forces 4 ⟨901136,142856,32653164⟩ :=
  certify 2048 (b 16 (u 32768) e) (by decide +kernel)

theorem c4_34 : Forces 4 ⟨1032208,15880,32522220⟩ :=
  certify 2048 (b 16 (u 32768) e) (by decide +kernel)

theorem c4_35 : Forces 4 ⟨902160,141864,32652141⟩ :=
  certify 2080 (b 10 (u 32768) (b 16 (u 1024) e)) (by decide +kernel)

theorem c4_36 : Forces 4 ⟨1033232,14888,32521197⟩ :=
  certify 2080 (b 10 (u 32768) (b 16 (u 1024) e)) (by decide +kernel)

theorem c4_37 : Forces 4 ⟨836096,206096,32718264⟩ :=
  certify 139264 (b 14 (u 512) (b 18 (u 524288) e)) (by decide +kernel)

theorem c4_38 : Forces 4 ⟨901632,142608,32652792⟩ :=
  certify 2048 (b 16 (u 32768) e) (by decide +kernel)

theorem c4_39 : Forces 4 ⟨902656,141616,32651769⟩ :=
  certify 2080 (b 10 (u 32768) (b 16 (u 1024) e)) (by decide +kernel)

theorem c4_40 : Forces 4 ⟨836112,206088,32718252⟩ :=
  certify 256 (b 9 (u 16) e) (by decide +kernel)

theorem c4_41 : Forces 4 ⟨901648,142600,32652780⟩ :=
  certify 2048 (b 16 (u 32768) e) (by decide +kernel)

theorem c4_42 : Forces 4 ⟨902672,141608,32651757⟩ :=
  certify 256 (b 9 (u 16) e) (by decide +kernel)

theorem c4_43 : Forces 4 ⟨1046288,2216,32508141⟩ :=
  certify 128 (b 8 (b 3 (u 16) (b 5 (b 11 (b 12 (v c4_31) (v c4_32)) (b 12 (v c4_33) (v c4_34))) (b 11 (u 32) (b 12 (v c4_35) (v c4_36))))) (b 12 (b 3 (b 5 (b 11 (v c4_37) (v c4_38)) (b 11 (u 32) (v c4_39))) (b 5 (b 11 (v c4_40) (v c4_41)) (b 11 (u 32) (v c4_42)))) e)) (by decide +kernel)

theorem c4_44 : Forces 4 ⟨1046288,2217,32508143⟩ :=
  certify 1 e (by decide +kernel)

theorem c4_45 : Forces 4 ⟨819200,222208,32735008⟩ :=
  certify 139264 (b 18 (u 524288) e) (by decide +kernel)

theorem c4_46 : Forces 4 ⟨950272,95232,32604064⟩ :=
  certify 8192 (b 18 (u 131072) e) (by decide +kernel)

theorem c4_47 : Forces 4 ⟨958464,87296,32595880⟩ :=
  certify 20736 (b 13 (u 262144) (b 17 (u 8192) (b 19 (u 8192) e))) (by decide +kernel)

theorem c4_48 : Forces 4 ⟨975360,70928,32579000⟩ :=
  certify 16 (b 9 (b 8 (b 10 (u 32768) (b 12 (b 16 (u 1024) (v c4_45)) (b 16 (u 1024) (v c4_46)))) (b 10 (u 32768) (b 12 (u 256) (b 16 (u 1024) (v c4_47))))) e) (by decide +kernel)

theorem c4_49 : Forces 4 ⟨1040896,7440,32513528⟩ :=
  certify 2048 (b 16 (u 32768) e) (by decide +kernel)

theorem c4_50 : Forces 4 ⟨868352,174592,32685904⟩ :=
  certify 8704 (b 14 (u 524288) (b 18 (u 16384) e)) (by decide +kernel)

theorem c4_51 : Forces 4 ⟨835584,206336,32718640⟩ :=
  certify 139776 (b 14 (u 524288) (b 18 (u 16384) e)) (by decide +kernel)

theorem c4_52 : Forces 4 ⟨901120,142848,32653168⟩ :=
  certify 2048 (b 16 (u 32768) e) (by decide +kernel)

theorem c4_53 : Forces 4 ⟨868864,174352,32685528⟩ :=
  certify 8192 (b 14 (u 512) (b 18 (u 524288) e)) (by decide +kernel)

theorem c4_54 : Forces 4 ⟨1044992,3472,32509436⟩ :=
  certify 128 (b 12 (b 4 (b 8 (b 10 (b 11 (u 32768) (v c4_50)) (b 11 (v c4_51) (v c4_52))) (u 256)) (b 8 (u 16) (b 10 (b 11 (u 32768) (v c4_53)) (b 11 (v c4_37) (v c4_38))))) e) (by decide +kernel)

theorem c4_55 : Forces 4 ⟨786432,155648,29586176⟩ :=
  certify 139264 (b 18 (u 524288) e) (by decide +kernel)

theorem c4_56 : Forces 4 ⟨802816,139776,29569808⟩ :=
  certify 139776 (b 14 (u 524288) (b 18 (u 16384) e)) (by decide +kernel)

theorem c4_57 : Forces 4 ⟨999424,47616,32554960⟩ :=
  certify 34816 (b 16 (b 9 (b 12 (b 13 (u 131072) (v c4_55)) (u 4096)) (b 12 (b 13 (u 512) (v c4_56)) (u 4096))) e) (by decide +kernel)

theorem c4_58 : Forces 4 ⟨794624,151808,29580168⟩ :=
  certify 131072 (b 18 (u 8192) e) (by decide +kernel)

theorem c4_59 : Forces 4 ⟨811008,135936,29563800⟩ :=
  certify 131584 (b 14 (u 8192) (b 18 (u 8192) e)) (by decide +kernel)

theorem c4_60 : Forces 4 ⟨1007616,39680,32546776⟩ :=
  certify 34816 (b 16 (b 8 (b 9 (v c4_55) (v c4_56)) (b 9 (b 12 (u 256) (v c4_58)) (b 12 (u 256) (v c4_59)))) e) (by decide +kernel)

theorem c4_61 : Forces 4 ⟨917504,94208,31587200⟩ :=
  certify 8192 (b 18 (u 131072) e) (by decide +kernel)

theorem c4_62 : Forces 4 ⟨851968,190464,32702272⟩ :=
  certify 16384 (b 19 (u 262144) e) (by decide +kernel)

theorem c4_63 : Forces 4 ⟨983040,63488,32571328⟩ :=
  certify 8192 (b 18 (u 524288) e) (by decide +kernel)

theorem c4_64 : Forces 4 ⟨925696,86272,31579016⟩ :=
  certify 86272 (b 13 (u 262144) (b 17 (u 8192) (b 19 (u 8192) e))) (by decide +kernel)

theorem c4_65 : Forces 4 ⟨991232,55552,32563144⟩ :=
  certify 20736 (b 13 (u 262144) (b 17 (u 8192) (b 19 (u 8192) e))) (by decide +kernel)

theorem c4_66 : Forces 4 ⟨1008128,39184,32546264⟩ :=
  certify 16 (b 9 (b 8 (b 11 (b 12 (u 65536) (v c4_61)) (b 12 (b 15 (u 2048) (v c4_62)) (b 15 (u 2048) (v c4_63)))) (b 11 (b 12 (u 256) (v c4_64)) (b 12 (u 256) (b 15 (u 2048) (v c4_65))))) e) (by decide +kernel)

theorem c4_67 : Forces 4 ⟨1041920,6448,32512505⟩ :=
  certify 32 (b 10 (b 4 (b 8 (b 11 (u 32768) (b 12 (v c4_50) (v c4_57))) (b 11 (u 32768) (b 12 (u 256) (v c4_60)))) (b 8 (u 16) (b 11 (u 32768) (b 12 (v c4_53) (v c4_66))))) e) (by decide +kernel)

theorem c4_68 : Forces 4 ⟨902144,141856,32652145⟩ :=
  certify 8704 (b 14 (u 524288) (b 18 (u 16384) e)) (by decide +kernel)

theorem c4_69 : Forces 4 ⟨1046016,2480,32508413⟩ :=
  certify 128 (b 12 (b 4 (b 5 (b 8 (b 11 (v c4_51) (v c4_52)) (u 256)) (b 8 (b 11 (u 32) (v c4_68)) (u 256))) (b 5 (b 8 (u 16) (b 11 (v c4_37) (v c4_38))) (b 8 (u 16) (b 11 (u 32) (v c4_39))))) e) (by decide +kernel)

theorem c4_70 : Forces 4 ⟨1046296,2212,32508135⟩ :=
  certify 4 (b 3 (b 5 (b 7 (b 11 (v c4_48) (v c4_49)) (b 11 (u 128) (v c4_54))) (b 7 (b 11 (u 32) (v c4_67)) (b 11 (u 32) (v c4_69)))) e) (by decide +kernel)

theorem c4_71 : Forces 4 ⟨1046296,2213,32508135⟩ :=
  certify 1 e (by decide +kernel)

theorem c4_72 : Forces 4 ⟨1034256,13896,32520174⟩ :=
  certify 8192 (b 14 (u 524288) (b 18 (u 16384) e)) (by decide +kernel)

theorem c4_73 : Forces 4 ⟨1035280,12904,32519151⟩ :=
  certify 8192 (b 14 (u 524288) (b 18 (u 16384) e)) (by decide +kernel)

theorem c4_74 : Forces 4 ⟨1048336,232,32506095⟩ :=
  certify 128 (b 8 (b 3 (u 16) (b 5 (b 6 (b 12 (v c4_33) (v c4_34)) (b 12 (u 64) (v c4_72))) (b 6 (b 12 (v c4_35) (v c4_36)) (b 12 (u 64) (v c4_73))))) (b 12 (b 3 (b 5 (v c4_38) (v c4_39)) (b 5 (v c4_41) (v c4_42))) e)) (by decide +kernel)

theorem c4_75 : Forces 4 ⟨884736,158720,32669536⟩ :=
  certify 16384 (b 19 (u 262144) e) (by decide +kernel)

theorem c4_76 : Forces 4 ⟨1015808,31744,32538592⟩ :=
  certify 8192 (b 18 (u 524288) e) (by decide +kernel)

theorem c4_77 : Forces 4 ⟨1024000,23808,32530408⟩ :=
  certify 2048 (b 16 (u 32768) e) (by decide +kernel)

theorem c4_78 : Forces 4 ⟨196608,301056,16563392⟩ :=
  certify 266240 (b 17 (u 65536) e) (by decide +kernel)

theorem c4_79 : Forces 4 ⟨229376,269312,16530656⟩ :=
  certify 2048 (b 16 (u 32768) e) (by decide +kernel)

theorem c4_80 : Forces 4 ⟨231424,267328,16528610⟩ :=
  certify 267328 (b 11 (u 65536) (b 15 (u 2048) (b 17 (u 2048) e))) (by decide +kernel)

theorem c4_81 : Forces 4 ⟨1017856,29760,32536546⟩ :=
  certify 16384 (b 19 (b 6 (b 10 (b 12 (u 262144) (v c4_78)) (b 12 (u 262144) (v c4_79))) (b 10 (u 64) (b 12 (u 64) (v c4_80)))) e) (by decide +kernel)

theorem c4_82 : Forces 4 ⟨1026048,21824,32528362⟩ :=
  certify 16640 (b 13 (b 6 (b 10 (b 12 (u 262144) (v c4_78)) (b 12 (u 262144) (v c4_79))) (b 10 (u 64) (b 12 (u 64) (v c4_80)))) (b 19 (u 8192) e)) (by decide +kernel)

theorem c4_83 : Forces 4 ⟨1042944,5456,32511482⟩ :=
  certify 16 (b 9 (b 6 (b 8 (b 10 (b 12 (v c4_62) (v c4_63)) (b 12 (v c4_75) (v c4_76))) (b 10 (b 12 (u 256) (v c4_65)) (b 12 (u 256) (v c4_77)))) (b 8 (b 10 (u 64) (b 12 (u 64) (v c4_81))) (b 10 (u 64) (b 12 (u 64) (v c4_82))))) e) (by decide +kernel)

theorem c4_84 : Forces 4 ⟨1047040,1488,32507390⟩ :=
  certify 128 (b 12 (b 4 (b 6 (b 8 (b 10 (v c4_50) (v c4_52)) (u 256)) (u 64)) (b 6 (b 8 (u 16) (b 10 (v c4_53) (v c4_38))) (u 64))) e) (by decide +kernel)

theorem c4_85 : Forces 4 ⟨1040912,7432,32513516⟩ :=
  certify 2048 (b 16 (u 32768) e) (by decide +kernel)

theorem c4_86 : Forces 4 ⟨540672,270848,25572112⟩ :=
  certify 8704 (b 14 (u 524288) e) (by decide +kernel)

theorem c4_87 : Forces 4 ⟨548864,267008,25566104⟩ :=
  certify 512 (b 14 (u 8192) e) (by decide +kernel)

theorem c4_88 : Forces 4 ⟨541184,270608,25571736⟩ :=
  certify 8192 (b 14 (u 512) e) (by decide +kernel)

theorem c4_89 : Forces 4 ⟨549376,266512,25565592⟩ :=
  certify 266512 (b 9 (u 16384) (b 13 (u 512) (b 19 (u 512) e))) (by decide +kernel)

theorem c4_90 : Forces 4 ⟨942592,69904,31562136⟩ :=
  certify 65536 (b 17 (b 4 (b 8 (v c4_86) (b 12 (u 256) (v c4_87))) (b 8 (u 16) (b 12 (v c4_88) (v c4_89)))) e) (by decide +kernel)

theorem c4_91 : Forces 4 ⟨803328,139536,29569432⟩ :=
  certify 139264 (b 14 (u 512) (b 18 (u 524288) e)) (by decide +kernel)

theorem c4_92 : Forces 4 ⟨946688,67984,31559132⟩ :=
  certify 2176 (b 12 (b 4 (v c4_56) (b 8 (u 16) (v c4_91))) e) (by decide +kernel)

theorem c4_93 : Forces 4 ⟨540688,270856,25572108⟩ :=
  certify 262144 (b 19 (u 16384) e) (by decide +kernel)

theorem c4_94 : Forces 4 ⟨541200,270600,25571724⟩ :=
  certify 8192 (b 14 (u 524288) e) (by decide +kernel)

theorem c4_95 : Forces 4 ⟨549392,266504,25565580⟩ :=
  certify 266496 (b 9 (u 16) (b 13 (u 16384) (b 19 (u 8192) e))) (by decide +kernel)

theorem c4_96 : Forces 4 ⟨942608,69896,31562124⟩ :=
  certify 65536 (b 17 (b 3 (b 8 (u 16) (b 12 (v c4_88) (v c4_89))) (b 8 (v c4_93) (b 12 (v c4_94) (v c4_95)))) e) (by decide +kernel)

theorem c4_97 : Forces 4 ⟨802832,139784,29569804⟩ :=
  certify 139264 (b 14 (u 524288) (b 18 (u 16384) e)) (by decide +kernel)

theorem c4_98 : Forces 4 ⟨933904,78344,31570828⟩ :=
  certify 8192 (b 14 (u 524288) (b 18 (u 16384) e)) (by decide +kernel)

theorem c4_99 : Forces 4 ⟨942864,69768,31561932⟩ :=
  certify 128 (b 8 (b 3 (u 16) (b 12 (v c4_97) (b 16 (u 4096) (v c4_98)))) e) (by decide +kernel)

theorem c4_100 : Forces 4 ⟨803344,139528,29569420⟩ :=
  certify 256 (b 9 (u 16) e) (by decide +kernel)

theorem c4_101 : Forces 4 ⟨16896,532752,17576344⟩ :=
  certify 532480 (b 14 (u 512) e) (by decide +kernel)

theorem c4_102 : Forces 4 ⟨16912,532744,17576332⟩ :=
  certify 256 (b 9 (u 16) e) (by decide +kernel)

theorem c4_103 : Forces 4 ⟨17168,532616,17576140⟩ :=
  certify 532616 (b 4 (u 512) (b 8 (u 16) (b 14 (u 16) e))) (by decide +kernel)

theorem c4_104 : Forces 4 ⟨803600,139400,29569228⟩ :=
  certify 131072 (b 18 (b 3 (b 7 (b 13 (u 524288) (v c4_101)) (u 128)) (b 7 (b 13 (u 524288) (v c4_102)) (b 13 (u 128) (v c4_103)))) e) (by decide +kernel)

theorem c4_105 : Forces 4 ⟨946960,67720,31558860⟩ :=
  certify 2048 (b 12 (b 3 (v c4_91) (b 7 (v c4_100) (v c4_104))) e) (by decide +kernel)

theorem c4_106 : Forces 4 ⟨1045264,3208,32509164⟩ :=
  certify 1024 (b 15 (b 3 (b 7 (v c4_90) (b 11 (u 128) (v c4_92))) (b 7 (v c4_96) (b 11 (v c4_99) (v c4_105)))) e) (by decide +kernel)

theorem c4_107 : Forces 4 ⟨1042960,5448,32511470⟩ :=
  certify 1088 (b 11 (b 3 (b 8 (u 16) (b 12 (u 65536) (v c4_90))) (b 8 (b 12 (u 65536) (v c4_98)) (b 12 (u 65536) (v c4_96)))) (b 15 (u 2048) e)) (by decide +kernel)

theorem c4_108 : Forces 4 ⟨1047312,1224,32507118⟩ :=
  certify 1088 (b 11 (b 3 (v c4_90) (b 7 (v c4_96) (v c4_99))) (b 15 (b 3 (b 7 (u 2048) (v c4_92)) (b 7 (u 2048) (v c4_105))) e)) (by decide +kernel)

theorem c4_109 : Forces 4 ⟨1048368,201,32506063⟩ :=
  certify 1 (b 5 (b 3 (b 6 (b 7 (v c4_49) (v c4_54)) (b 7 (v c4_83) (v c4_84))) (b 6 (b 7 (v c4_85) (v c4_106)) (b 7 (v c4_107) (v c4_108)))) e) (by decide +kernel)

theorem c4_110 : Forces 4 ⟨868368,174600,32685900⟩ :=
  certify 8192 (b 14 (u 524288) (b 18 (u 16384) e)) (by decide +kernel)

theorem c4_111 : Forces 4 ⟨999440,47624,32554956⟩ :=
  certify 34816 (b 16 (b 3 (u 16) (b 9 (u 8) (b 12 (b 13 (u 131072) (v c4_97)) (u 4096)))) e) (by decide +kernel)

theorem c4_112 : Forces 4 ⟨868880,174344,32685516⟩ :=
  certify 256 (b 9 (u 16) e) (by decide +kernel)

theorem c4_113 : Forces 4 ⟨1012496,34952,32541900⟩ :=
  certify 128 (b 8 (b 3 (u 16) (b 11 (b 12 (u 65536) (v c4_98)) (b 12 (b 15 (u 2048) (v c4_110)) (b 15 (u 2048) (v c4_111))))) (b 12 (b 3 (b 11 (u 65536) (b 15 (u 2048) (v c4_53))) (b 11 (u 65536) (b 15 (u 2048) (v c4_112)))) e)) (by decide +kernel)

theorem c4_114 : Forces 4 ⟨1012224,35216,32542172⟩ :=
  certify 128 (b 12 (b 4 (b 8 (b 11 (u 65536) (b 15 (u 2048) (v c4_50))) (u 256)) (b 8 (u 16) (b 11 (u 65536) (b 15 (u 2048) (v c4_53))))) e) (by decide +kernel)

theorem c4_115 : Forces 4 ⟨1012504,34948,32541894⟩ :=
  certify 4 (b 3 (b 7 (b 11 (v c4_90) (b 15 (u 2048) (v c4_66))) (b 11 (u 128) (b 15 (v c4_92) (v c4_114)))) e) (by decide +kernel)

theorem c4_116 : Forces 4 ⟨811792,135304,29563084⟩ :=
  certify 131072 (b 18 (b 3 (v c4_101) (b 7 (v c4_102) (v c4_103))) e) (by decide +kernel)

theorem c4_117 : Forces 4 ⟨541456,270472,25571532⟩ :=
  certify 8328 (b 4 (u 512) (b 8 (u 16) (b 14 (u 16) e))) (by decide +kernel)

theorem c4_118 : Forces 4 ⟨815888,133256,29560012⟩ :=
  certify 2048 (b 12 (b 3 (b 7 (b 17 (v c4_88) (v c4_91)) (u 128)) (b 7 (b 17 (v c4_94) (v c4_100)) (b 17 (v c4_117) (v c4_104)))) e) (by decide +kernel)

theorem c4_119 : Forces 4 ⟨524816,278792,25584012⟩ :=
  certify 256 (b 9 (u 16) e) (by decide +kernel)

theorem c4_120 : Forces 4 ⟨524824,278788,25584006⟩ :=
  certify 260 (b 3 (u 16) (b 9 (u 8) e)) (by decide +kernel)

theorem c4_121 : Forces 4 ⟨811800,135300,29563078⟩ :=
  certify 4096 (b 13 (b 2 (v c4_119) (v c4_120)) e) (by decide +kernel)

theorem c4_122 : Forces 4 ⟨528,16648,549260⟩ :=
  certify 16640 (b 9 (u 16) e) (by decide +kernel)

theorem c4_123 : Forces 4 ⟨536,16644,549254⟩ :=
  certify 16644 (b 3 (u 16) (b 9 (u 8) e)) (by decide +kernel)

theorem c4_124 : Forces 4 ⟨541208,270596,25571718⟩ :=
  certify 262144 (b 19 (b 2 (b 8 (u 16384) (v c4_122)) (b 8 (u 4) (v c4_123))) e) (by decide +kernel)

theorem c4_125 : Forces 4 ⟨803352,139524,29569414⟩ :=
  certify 139264 (b 14 (u 524288) (b 18 (u 524288) e)) (by decide +kernel)

theorem c4_126 : Forces 4 ⟨815896,133252,29560006⟩ :=
  certify 2176 (b 8 (b 2 (b 12 (b 17 (v c4_93) (v c4_97)) (u 4096)) (u 4)) (b 12 (b 2 (b 17 (v c4_94) (v c4_100)) (b 17 (v c4_124) (v c4_125))) e)) (by decide +kernel)

theorem c4_127 : Forces 4 ⟨811928,135236,29562982⟩ :=
  certify 4160 (b 7 (b 2 (b 13 (v c4_119) (b 17 (v c4_94) (v c4_100))) (b 13 (v c4_120) (b 17 (v c4_124) (v c4_125)))) (b 13 (u 128) e)) (by decide +kernel)

theorem c4_128 : Forces 4 ⟨816024,133188,29559910⟩ :=
  certify 133188 (b 3 (b 7 (b 12 (b 18 (v c4_101) (v c4_88)) (b 18 (u 4096) (v c4_89))) (u 128)) (b 7 (b 12 (b 18 (v c4_102) (v c4_94)) (b 18 (u 4096) (v c4_95))) (b 12 (b 18 (v c4_103) (v c4_117)) (b 18 (u 4096) e)))) (by decide +kernel)

theorem c4_129 : Forces 4 ⟨1012632,34884,32541798⟩ :=
  certify 32768 (b 16 (b 2 (b 6 (b 11 (v c4_116) (v c4_118)) (u 64)) (b 6 (b 11 (v c4_121) (v c4_126)) (b 11 (v c4_127) (v c4_128)))) e) (by decide +kernel)

theorem c4_130 : Forces 4 ⟨1048472,100,32505959⟩ :=
  certify 32 (b 10 (b 2 (v c4_113) (b 6 (v c4_115) (v c4_129))) e) (by decide +kernel)

end LinkStones.Seven

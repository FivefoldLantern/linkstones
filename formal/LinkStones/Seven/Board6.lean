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

theorem c6_131 : Forces 6 ⟨553648144,277348872,26185843468⟩ :=
  certify 8912896 (b 24 (u 536870912) e) (by decide +kernel)

theorem c6_132 : Forces 6 ⟨562036752,273416712,26179691276⟩ :=
  certify 524288 (b 24 (u 8388608) e) (by decide +kernel)

theorem c6_133 : Forces 6 ⟨554172432,277103112,26185458444⟩ :=
  certify 8388608 (b 24 (u 524288) e) (by decide +kernel)

theorem c6_134 : Forces 6 ⟨562561040,272908808,26179166988⟩ :=
  certify 272908288 (b 19 (u 16777216) (b 23 (u 524288) (b 29 (u 524288) e))) (by decide +kernel)

theorem c6_135 : Forces 6 ⟨965214224,71582216,32319628044⟩ :=
  certify 67108864 (b 27 (b 3 (u 16) (b 9 (u 8) (b 14 (b 18 (v c6_131) (b 22 (u 262144) (v c6_132))) (b 18 (u 16384) (b 22 (v c6_133) (v c6_134)))))) e) (by decide +kernel)

theorem c6_136 : Forces 6 ⟨822083600,143131144,30279484172⟩ :=
  certify 143130624 (b 24 (u 536870912) (b 28 (u 16777216) e)) (by decide +kernel)

theorem c6_137 : Forces 6 ⟨822607888,142885384,30279099148⟩ :=
  certify 142606336 (b 24 (u 524288) (b 28 (u 536870912) e)) (by decide +kernel)

theorem c6_138 : Forces 6 ⟨969408528,69616136,32316551948⟩ :=
  certify 2228224 (b 22 (b 3 (u 16) (b 9 (u 8) (b 14 (v c6_136) (b 18 (u 16384) (v c6_137))))) e) (by decide +kernel)

theorem c6_139 : Forces 6 ⟨553664528,277357064,26185839372⟩ :=
  certify 268435456 (b 29 (u 16777216) e) (by decide +kernel)

theorem c6_140 : Forces 6 ⟨554188816,277094920,26185446156⟩ :=
  certify 8388608 (b 24 (u 536870912) e) (by decide +kernel)

theorem c6_141 : Forces 6 ⟨562577424,272900616,26179154700⟩ :=
  certify 272891904 (b 19 (u 16384) (b 23 (u 16777216) (b 29 (u 8388608) e))) (by decide +kernel)

theorem c6_142 : Forces 6 ⟨965230608,71574024,32319615756⟩ :=
  certify 67108864 (b 27 (b 3 (u 16) (b 9 (u 8) (b 13 (b 18 (u 16384) (b 22 (v c6_133) (v c6_134))) (b 18 (v c6_139) (b 22 (v c6_140) (v c6_141)))))) e) (by decide +kernel)

theorem c6_143 : Forces 6 ⟨822099984,143139336,30279480076⟩ :=
  certify 142606336 (b 24 (u 536870912) (b 28 (u 16777216) e)) (by decide +kernel)

theorem c6_144 : Forces 6 ⟨956317712,80224776,32328528652⟩ :=
  certify 8388608 (b 24 (u 536870912) (b 28 (u 16777216) e)) (by decide +kernel)

theorem c6_145 : Forces 6 ⟨965492752,71442952,32319419148⟩ :=
  certify 131072 (b 18 (b 3 (u 16) (b 9 (u 8) (b 13 (u 16384) (b 22 (v c6_143) (b 26 (u 4194304) (v c6_144)))))) e) (by decide +kernel)

theorem c6_146 : Forces 6 ⟨822624272,142877192,30279086860⟩ :=
  certify 262144 (b 19 (u 16384) e) (by decide +kernel)

theorem c6_147 : Forces 6 ⟨17301520,545538568,17998177036⟩ :=
  certify 545259520 (b 24 (u 524288) e) (by decide +kernel)

theorem c6_148 : Forces 6 ⟨17317904,545530376,17998164748⟩ :=
  certify 262144 (b 19 (u 16384) e) (by decide +kernel)

theorem c6_149 : Forces 6 ⟨17580048,545399304,17997968140⟩ :=
  certify 545398784 (b 14 (u 524288) (b 18 (u 16384) (b 24 (u 16384) e))) (by decide +kernel)

theorem c6_150 : Forces 6 ⟨822886416,142746120,30278890252⟩ :=
  certify 134217728 (b 28 (b 3 (u 16) (b 9 (u 8) (b 13 (b 17 (b 23 (u 536870912) (v c6_147)) (u 131072)) (b 17 (b 23 (u 536870912) (v c6_148)) (b 23 (u 131072) (v c6_149)))))) e) (by decide +kernel)

theorem c6_151 : Forces 6 ⟨969687056,69345800,32316273420⟩ :=
  certify 2097152 (b 22 (b 3 (u 16) (b 9 (u 8) (b 13 (v c6_137) (b 17 (v c6_146) (v c6_150))))) e) (by decide +kernel)

theorem c6_152 : Forces 6 ⟨553648640,277365008,26185851288⟩ :=
  certify 8912896 (b 24 (u 536870912) e) (by decide +kernel)

theorem c6_153 : Forces 6 ⟨554172928,277102864,26185458072⟩ :=
  certify 8388608 (b 24 (u 524288) e) (by decide +kernel)

theorem c6_154 : Forces 6 ⟨562561536,272908560,26179166616⟩ :=
  certify 272891904 (b 19 (u 16777216) (b 23 (u 524288) (b 29 (u 524288) e))) (by decide +kernel)

theorem c6_155 : Forces 6 ⟨553648656,277365000,26185851276⟩ :=
  certify 8912896 (b 24 (u 536870912) e) (by decide +kernel)

theorem c6_156 : Forces 6 ⟨554172944,277102856,26185458060⟩ :=
  certify 8388608 (b 24 (u 524288) e) (by decide +kernel)

theorem c6_157 : Forces 6 ⟨562561552,272908552,26179166604⟩ :=
  certify 256 (b 9 (u 16) e) (by decide +kernel)

theorem c6_158 : Forces 6 ⟨965214736,71581960,32319627660⟩ :=
  certify 67108864 (b 27 (b 3 (b 8 (u 16) (b 14 (u 16) (b 18 (v c6_152) (b 22 (v c6_153) (v c6_154))))) (b 8 (b 14 (b 18 (v c6_131) (b 22 (u 262144) (v c6_132))) (b 18 (u 16384) (b 22 (v c6_133) (v c6_134)))) (b 14 (u 256) (b 18 (v c6_155) (b 22 (v c6_156) (v c6_157)))))) e) (by decide +kernel)

theorem c6_159 : Forces 6 ⟨822084096,143147280,30279491992⟩ :=
  certify 143130624 (b 24 (u 536870912) (b 28 (u 16777216) e)) (by decide +kernel)

theorem c6_160 : Forces 6 ⟨822608384,142885136,30279098776⟩ :=
  certify 142606336 (b 24 (u 524288) (b 28 (u 536870912) e)) (by decide +kernel)

theorem c6_161 : Forces 6 ⟨822084112,143147272,30279491980⟩ :=
  certify 16640 (b 9 (u 16) e) (by decide +kernel)

theorem c6_162 : Forces 6 ⟨822608400,142885128,30279098764⟩ :=
  certify 256 (b 9 (u 16) e) (by decide +kernel)

theorem c6_163 : Forces 6 ⟨969409040,69615880,32316551564⟩ :=
  certify 2228224 (b 22 (b 3 (b 8 (u 16) (b 14 (u 16) (b 18 (v c6_159) (v c6_160)))) (b 8 (b 14 (v c6_136) (b 18 (u 16384) (v c6_137))) (b 14 (u 256) (b 18 (v c6_161) (v c6_162))))) e) (by decide +kernel)

theorem c6_164 : Forces 6 ⟨553665024,277356816,26185839000⟩ :=
  certify 272 (b 9 (u 16384) e) (by decide +kernel)

theorem c6_165 : Forces 6 ⟨554189312,277094672,26185445784⟩ :=
  certify 8388608 (b 24 (u 536870912) e) (by decide +kernel)

theorem c6_166 : Forces 6 ⟨17301504,545538048,17998176768⟩ :=
  certify 545259520 (b 24 (u 524288) e) (by decide +kernel)

theorem c6_167 : Forces 6 ⟨554172416,277102592,26185458176⟩ :=
  certify 8388608 (b 24 (u 524288) e) (by decide +kernel)

theorem c6_168 : Forces 6 ⟨562561024,272908288,26179166720⟩ :=
  certify 272908288 (b 19 (u 16777216) (b 23 (u 524288) (b 29 (u 524288) e))) (by decide +kernel)

theorem c6_169 : Forces 6 ⟨562577920,272900368,26179154328⟩ :=
  certify 272 (b 9 (b 13 (b 18 (u 16384) (b 22 (b 28 (v c6_166) (v c6_167)) (b 28 (u 4194304) (v c6_168)))) (u 8192)) e) (by decide +kernel)

theorem c6_170 : Forces 6 ⟨553665040,277356808,26185838988⟩ :=
  certify 268435456 (b 29 (u 16777216) e) (by decide +kernel)

theorem c6_171 : Forces 6 ⟨554189328,277094664,26185445772⟩ :=
  certify 8388608 (b 24 (u 536870912) e) (by decide +kernel)

theorem c6_172 : Forces 6 ⟨562577936,272900360,26179154316⟩ :=
  certify 256 (b 9 (u 16) e) (by decide +kernel)

theorem c6_173 : Forces 6 ⟨965231120,71573768,32319615372⟩ :=
  certify 67108864 (b 27 (b 3 (b 8 (u 16) (b 13 (b 18 (v c6_152) (b 22 (v c6_153) (v c6_154))) (b 18 (v c6_164) (b 22 (v c6_165) (v c6_169))))) (b 8 (b 13 (b 18 (u 16384) (b 22 (v c6_133) (v c6_134))) (b 18 (v c6_139) (b 22 (v c6_140) (v c6_141)))) (b 13 (b 18 (v c6_155) (b 22 (v c6_156) (v c6_157))) (b 18 (v c6_170) (b 22 (v c6_171) (v c6_172)))))) e) (by decide +kernel)

theorem c6_174 : Forces 6 ⟨956301824,80232720,32328540568⟩ :=
  certify 8912896 (b 24 (u 536870912) (b 28 (u 16777216) e)) (by decide +kernel)

theorem c6_175 : Forces 6 ⟨822100480,143139088,30279479704⟩ :=
  certify 272 (b 9 (u 16384) e) (by decide +kernel)

theorem c6_176 : Forces 6 ⟨956318208,80224528,32328528280⟩ :=
  certify 272 (b 9 (u 16384) e) (by decide +kernel)

theorem c6_177 : Forces 6 ⟨956301840,80232712,32328540556⟩ :=
  certify 16640 (b 9 (u 16) e) (by decide +kernel)

theorem c6_178 : Forces 6 ⟨822100496,143139080,30279479692⟩ :=
  certify 256 (b 9 (u 16) e) (by decide +kernel)

theorem c6_179 : Forces 6 ⟨956318224,80224520,32328528268⟩ :=
  certify 256 (b 9 (u 16) e) (by decide +kernel)

theorem c6_180 : Forces 6 ⟨965493264,71442696,32319418764⟩ :=
  certify 131072 (b 18 (b 3 (b 8 (u 16) (b 13 (b 22 (v c6_159) (b 26 (u 4194304) (v c6_174))) (b 22 (v c6_175) (b 26 (u 4194304) (v c6_176))))) (b 8 (b 13 (u 16384) (b 22 (v c6_143) (b 26 (u 4194304) (v c6_144)))) (b 13 (b 22 (v c6_161) (b 26 (u 4194304) (v c6_177))) (b 22 (v c6_178) (b 26 (u 4194304) (v c6_179)))))) e) (by decide +kernel)

theorem c6_181 : Forces 6 ⟨822624768,142876944,30279086488⟩ :=
  certify 8192 (b 14 (u 512) e) (by decide +kernel)

theorem c6_182 : Forces 6 ⟨17317888,545530368,17998164752⟩ :=
  certify 262144 (b 19 (u 16384) e) (by decide +kernel)

theorem c6_183 : Forces 6 ⟨17580032,545399296,17997968144⟩ :=
  certify 545399296 (b 14 (u 524288) (b 18 (u 16384) (b 24 (u 16384) e))) (by decide +kernel)

theorem c6_184 : Forces 6 ⟨17302016,545538320,17998176664⟩ :=
  certify 545259520 (b 24 (u 524288) e) (by decide +kernel)

theorem c6_185 : Forces 6 ⟨17318400,545530128,17998164376⟩ :=
  certify 262144 (b 19 (u 16777216) e) (by decide +kernel)

theorem c6_186 : Forces 6 ⟨17580544,545399056,17997967768⟩ :=
  certify 545398784 (b 14 (u 512) (b 18 (u 524288) (b 24 (u 262144) e))) (by decide +kernel)

theorem c6_187 : Forces 6 ⟨822886912,142745872,30278889880⟩ :=
  certify 134217728 (b 28 (b 4 (b 8 (b 13 (u 512) (b 17 (b 23 (u 536870912) (v c6_182)) (b 23 (u 131072) (v c6_183)))) (u 256)) (b 8 (u 16) (b 13 (b 17 (b 23 (u 536870912) (v c6_184)) (u 131072)) (b 17 (b 23 (u 536870912) (v c6_185)) (b 23 (u 131072) (v c6_186)))))) e) (by decide +kernel)

theorem c6_188 : Forces 6 ⟨822624784,142876936,30279086476⟩ :=
  certify 8192 (b 14 (b 3 (u 16) (b 8 (b 18 (b 23 (u 524288) (b 27 (v c6_131) (v c6_136))) (u 262144)) (u 256))) e) (by decide +kernel)

theorem c6_189 : Forces 6 ⟨17302032,545538312,17998176652⟩ :=
  certify 545259520 (b 24 (u 524288) e) (by decide +kernel)

theorem c6_190 : Forces 6 ⟨17318416,545530120,17998164364⟩ :=
  certify 262144 (b 19 (u 16777216) e) (by decide +kernel)

theorem c6_191 : Forces 6 ⟨17580560,545399048,17997967756⟩ :=
  certify 256 (b 9 (u 16) e) (by decide +kernel)

theorem c6_192 : Forces 6 ⟨822886928,142745864,30278889868⟩ :=
  certify 134217728 (b 28 (b 3 (b 8 (u 16) (b 13 (b 17 (b 23 (u 536870912) (v c6_184)) (u 131072)) (b 17 (b 23 (u 536870912) (v c6_185)) (b 23 (u 131072) (v c6_186))))) (b 8 (b 13 (b 17 (b 23 (u 536870912) (v c6_147)) (u 131072)) (b 17 (b 23 (u 536870912) (v c6_148)) (b 23 (u 131072) (v c6_149)))) (b 13 (b 17 (b 23 (u 536870912) (v c6_189)) (u 131072)) (b 17 (b 23 (u 536870912) (v c6_190)) (b 23 (u 131072) (v c6_191)))))) e) (by decide +kernel)

theorem c6_193 : Forces 6 ⟨969687568,69345544,32316273036⟩ :=
  certify 2097152 (b 22 (b 3 (b 8 (u 16) (b 13 (v c6_160) (b 17 (v c6_181) (v c6_187)))) (b 8 (b 13 (v c6_137) (b 17 (v c6_146) (v c6_150))) (b 13 (v c6_162) (b 17 (v c6_188) (v c6_192))))) e) (by decide +kernel)

theorem c6_194 : Forces 6 ⟨553648152,277349124,26185851782⟩ :=
  certify 8912896 (b 24 (u 536870912) e) (by decide +kernel)

theorem c6_195 : Forces 6 ⟨562036760,273416964,26179691398⟩ :=
  certify 260 (b 3 (u 16) e) (by decide +kernel)

theorem c6_196 : Forces 6 ⟨553648664,277364996,26185851270⟩ :=
  certify 8912896 (b 24 (u 536870912) e) (by decide +kernel)

theorem c6_197 : Forces 6 ⟨554172952,277102852,26185458054⟩ :=
  certify 8388608 (b 24 (u 524288) e) (by decide +kernel)

theorem c6_198 : Forces 6 ⟨562561560,272908548,26179166598⟩ :=
  certify 260 (b 3 (u 16) (b 9 (u 8) e)) (by decide +kernel)

theorem c6_199 : Forces 6 ⟨965214744,71581956,32319627654⟩ :=
  certify 67108864 (b 27 (b 2 (b 8 (b 14 (b 18 (v c6_131) (b 22 (u 262144) (v c6_132))) (b 18 (u 16384) (b 22 (v c6_133) (v c6_134)))) (b 14 (u 256) (b 18 (v c6_155) (b 22 (v c6_156) (v c6_157))))) (b 8 (u 4) (b 14 (b 18 (v c6_194) (b 22 (u 262144) (v c6_195))) (b 18 (v c6_196) (b 22 (v c6_197) (v c6_198)))))) e) (by decide +kernel)

theorem c6_200 : Forces 6 ⟨822083608,143131396,30279492486⟩ :=
  certify 260 (b 3 (u 16) e) (by decide +kernel)

theorem c6_201 : Forces 6 ⟨822084120,143147268,30279491974⟩ :=
  certify 143130624 (b 24 (u 536870912) (b 28 (u 16777216) e)) (by decide +kernel)

theorem c6_202 : Forces 6 ⟨822608408,142885124,30279098758⟩ :=
  certify 142606336 (b 24 (u 524288) (b 28 (u 536870912) e)) (by decide +kernel)

theorem c6_203 : Forces 6 ⟨969409048,69615876,32316551558⟩ :=
  certify 2228224 (b 22 (b 2 (b 8 (b 14 (v c6_136) (b 18 (u 16384) (v c6_137))) (b 14 (u 256) (b 18 (v c6_161) (v c6_162)))) (b 8 (u 4) (b 14 (v c6_200) (b 18 (v c6_201) (v c6_202))))) e) (by decide +kernel)

theorem c6_204 : Forces 6 ⟨553665048,277356804,26185838982⟩ :=
  certify 268435456 (b 29 (u 16777216) e) (by decide +kernel)

theorem c6_205 : Forces 6 ⟨554189336,277094660,26185445766⟩ :=
  certify 8388608 (b 24 (u 536870912) e) (by decide +kernel)

theorem c6_206 : Forces 6 ⟨562577944,272900356,26179154310⟩ :=
  certify 260 (b 3 (u 16) (b 9 (u 8) e)) (by decide +kernel)

theorem c6_207 : Forces 6 ⟨965231128,71573764,32319615366⟩ :=
  certify 67108864 (b 27 (b 2 (b 8 (b 13 (b 18 (u 16384) (b 22 (v c6_133) (v c6_134))) (b 18 (v c6_139) (b 22 (v c6_140) (v c6_141)))) (b 13 (b 18 (v c6_155) (b 22 (v c6_156) (v c6_157))) (b 18 (v c6_170) (b 22 (v c6_171) (v c6_172))))) (b 8 (u 4) (b 13 (b 18 (v c6_196) (b 22 (v c6_197) (v c6_198))) (b 18 (v c6_204) (b 22 (v c6_205) (v c6_206)))))) e) (by decide +kernel)

theorem c6_208 : Forces 6 ⟨956301848,80232708,32328540550⟩ :=
  certify 16644 (b 3 (u 16) (b 9 (u 8) e)) (by decide +kernel)

theorem c6_209 : Forces 6 ⟨822100504,143139076,30279479686⟩ :=
  certify 142606336 (b 24 (u 536870912) (b 28 (u 16777216) e)) (by decide +kernel)

theorem c6_210 : Forces 6 ⟨956318232,80224516,32328528262⟩ :=
  certify 260 (b 3 (u 16) (b 9 (u 8) e)) (by decide +kernel)

theorem c6_211 : Forces 6 ⟨965493272,71442692,32319418758⟩ :=
  certify 131072 (b 18 (b 2 (b 8 (b 13 (u 16384) (b 22 (v c6_143) (b 26 (u 4194304) (v c6_144)))) (b 13 (b 22 (v c6_161) (b 26 (u 4194304) (v c6_177))) (b 22 (v c6_178) (b 26 (u 4194304) (v c6_179))))) (b 8 (u 4) (b 13 (b 22 (v c6_201) (b 26 (u 4194304) (v c6_208))) (b 22 (v c6_209) (b 26 (u 4194304) (v c6_210)))))) e) (by decide +kernel)

theorem c6_212 : Forces 6 ⟨536871440,285229320,26198172044⟩ :=
  certify 16640 (b 9 (u 16) e) (by decide +kernel)

theorem c6_213 : Forces 6 ⟨805306896,159400200,30296269196⟩ :=
  certify 142606336 (b 28 (u 536870912) e) (by decide +kernel)

theorem c6_214 : Forces 6 ⟨536871448,285229316,26198172038⟩ :=
  certify 16644 (b 3 (u 16) (b 9 (u 8) e)) (by decide +kernel)

theorem c6_215 : Forces 6 ⟨805306904,159400196,30296269190⟩ :=
  certify 142606336 (b 28 (u 536870912) e) (by decide +kernel)

theorem c6_216 : Forces 6 ⟨822624792,142876932,30279086470⟩ :=
  certify 262144 (b 19 (b 2 (b 8 (u 16384) (b 13 (b 23 (v c6_212) (b 27 (u 8388608) (v c6_213))) (u 8192))) (b 8 (u 4) (b 13 (b 23 (v c6_214) (b 27 (u 8388608) (v c6_215))) (u 8192)))) e) (by decide +kernel)

theorem c6_217 : Forces 6 ⟨17302040,545538308,17998176646⟩ :=
  certify 545259520 (b 24 (u 524288) e) (by decide +kernel)

theorem c6_218 : Forces 6 ⟨17318424,545530116,17998164358⟩ :=
  certify 262144 (b 19 (u 16777216) e) (by decide +kernel)

theorem c6_219 : Forces 6 ⟨17580568,545399044,17997967750⟩ :=
  certify 260 (b 3 (u 16) (b 9 (u 8) e)) (by decide +kernel)

theorem c6_220 : Forces 6 ⟨822886936,142745860,30278889862⟩ :=
  certify 134217728 (b 28 (b 2 (b 8 (b 13 (b 17 (b 23 (u 536870912) (v c6_147)) (u 131072)) (b 17 (b 23 (u 536870912) (v c6_148)) (b 23 (u 131072) (v c6_149)))) (b 13 (b 17 (b 23 (u 536870912) (v c6_189)) (u 131072)) (b 17 (b 23 (u 536870912) (v c6_190)) (b 23 (u 131072) (v c6_191))))) (b 8 (u 4) (b 13 (b 17 (b 23 (u 536870912) (v c6_217)) (u 131072)) (b 17 (b 23 (u 536870912) (v c6_218)) (b 23 (u 131072) (v c6_219)))))) e) (by decide +kernel)

theorem c6_221 : Forces 6 ⟨969687576,69345540,32316273030⟩ :=
  certify 2097152 (b 22 (b 2 (b 8 (b 13 (v c6_137) (b 17 (v c6_146) (v c6_150))) (b 13 (v c6_162) (b 17 (v c6_188) (v c6_192)))) (b 8 (u 4) (b 13 (v c6_202) (b 17 (v c6_216) (v c6_220))))) e) (by decide +kernel)

theorem c6_222 : Forces 6 ⟨1070350872,3285252,33289384326⟩ :=
  certify 1048576 (b 25 (b 2 (b 8 (b 13 (b 17 (v c6_135) (b 21 (u 131072) (v c6_138))) (b 17 (v c6_142) (b 21 (v c6_145) (v c6_151)))) (b 13 (b 17 (v c6_158) (b 21 (u 131072) (v c6_163))) (b 17 (v c6_173) (b 21 (v c6_180) (v c6_193))))) (b 8 (u 4) (b 13 (b 17 (v c6_199) (b 21 (u 131072) (v c6_203))) (b 17 (v c6_207) (b 21 (v c6_211) (v c6_221)))))) e) (by decide +kernel)

theorem c6_223 : Forces 6 ⟨1072448024,1253636,33287289222⟩ :=
  certify 1114112 (b 21 (b 2 (b 8 (b 13 (v c6_135) (b 17 (v c6_142) (v c6_145))) (b 13 (v c6_158) (b 17 (v c6_173) (v c6_180)))) (b 8 (u 4) (b 13 (v c6_199) (b 17 (v c6_207) (v c6_211))))) (b 25 (b 2 (b 8 (b 13 (b 17 (u 2097152) (v c6_138)) (b 17 (u 2097152) (v c6_151))) (b 13 (b 17 (u 2097152) (v c6_163)) (b 17 (u 2097152) (v c6_193)))) (b 8 (u 4) (b 13 (b 17 (u 2097152) (v c6_203)) (b 17 (u 2097152) (v c6_221))))) e)) (by decide +kernel)

theorem c6_224 : Forces 6 ⟨1071399448,2269444,33288336774⟩ :=
  certify 260 (b 3 (u 16) (b 9 (u 8) e)) (by decide +kernel)

theorem c6_225 : Forces 6 ⟨1073496600,237828,33286241670⟩ :=
  certify 260 (b 3 (u 16) (b 9 (u 8) e)) (by decide +kernel)

theorem c6_226 : Forces 6 ⟨553665296,277356680,26185838796⟩ :=
  certify 268435456 (b 29 (u 16777216) e) (by decide +kernel)

theorem c6_227 : Forces 6 ⟨554189584,277094536,26185445580⟩ :=
  certify 8388608 (b 24 (u 536870912) e) (by decide +kernel)

theorem c6_228 : Forces 6 ⟨562578192,272900232,26179154124⟩ :=
  certify 272891904 (b 19 (u 16777216) (b 23 (u 16777216) (b 29 (u 8388608) e))) (by decide +kernel)

theorem c6_229 : Forces 6 ⟨965231376,71573640,32319615180⟩ :=
  certify 67108864 (b 27 (b 3 (b 7 (b 13 (b 18 (v c6_152) (b 22 (v c6_153) (v c6_154))) (b 18 (v c6_164) (b 22 (v c6_165) (v c6_169)))) (u 128)) (b 7 (b 13 (b 18 (v c6_155) (b 22 (v c6_156) (v c6_157))) (b 18 (v c6_170) (b 22 (v c6_171) (v c6_172)))) (b 13 (u 128) (b 18 (v c6_226) (b 22 (v c6_227) (v c6_228)))))) e) (by decide +kernel)

theorem c6_230 : Forces 6 ⟨822100752,143138952,30279479500⟩ :=
  certify 142606336 (b 24 (u 536870912) (b 28 (u 16777216) e)) (by decide +kernel)

theorem c6_231 : Forces 6 ⟨956318480,80224392,32328528076⟩ :=
  certify 8388608 (b 24 (u 536870912) (b 28 (u 16777216) e)) (by decide +kernel)

theorem c6_232 : Forces 6 ⟨965493520,71442568,32319418572⟩ :=
  certify 131072 (b 18 (b 3 (b 7 (b 13 (b 22 (v c6_159) (b 26 (u 4194304) (v c6_174))) (b 22 (v c6_175) (b 26 (u 4194304) (v c6_176)))) (u 128)) (b 7 (b 13 (b 22 (v c6_161) (b 26 (u 4194304) (v c6_177))) (b 22 (v c6_178) (b 26 (u 4194304) (v c6_179)))) (b 13 (u 128) (b 22 (v c6_230) (b 26 (u 4194304) (v c6_231)))))) e) (by decide +kernel)

theorem c6_233 : Forces 6 ⟨822625040,142876808,30279086284⟩ :=
  certify 142606336 (b 24 (u 536870912) (b 28 (u 536870912) e)) (by decide +kernel)

theorem c6_234 : Forces 6 ⟨16896,532752,17576344⟩ :=
  certify 532480 (b 14 (u 512) e) (by decide +kernel)

theorem c6_235 : Forces 6 ⟨16912,532744,17576332⟩ :=
  certify 256 (b 9 (u 16) e) (by decide +kernel)

theorem c6_236 : Forces 6 ⟨17168,532616,17576140⟩ :=
  certify 532616 (b 4 (u 512) (b 8 (u 16) (b 14 (u 16) e))) (by decide +kernel)

theorem c6_237 : Forces 6 ⟨17318672,545529992,17998164172⟩ :=
  certify 545259520 (b 24 (b 3 (b 7 (b 13 (u 524288) (v c6_234)) (u 128)) (b 7 (b 13 (u 524288) (v c6_235)) (b 13 (u 128) (v c6_236)))) e) (by decide +kernel)

theorem c6_238 : Forces 6 ⟨17580816,545398920,17997967564⟩ :=
  certify 545390592 (b 18 (b 3 (b 7 (b 13 (u 524288) (v c6_234)) (u 128)) (b 7 (b 13 (u 524288) (v c6_235)) (b 13 (u 128) (v c6_236)))) (b 24 (u 262144) e)) (by decide +kernel)

theorem c6_239 : Forces 6 ⟨822887184,142745736,30278889676⟩ :=
  certify 134217728 (b 28 (b 3 (b 7 (b 13 (b 17 (b 23 (u 536870912) (v c6_184)) (u 131072)) (b 17 (b 23 (u 536870912) (v c6_185)) (b 23 (u 131072) (v c6_186)))) (u 128)) (b 7 (b 13 (b 17 (b 23 (u 536870912) (v c6_189)) (u 131072)) (b 17 (b 23 (u 536870912) (v c6_190)) (b 23 (u 131072) (v c6_191)))) (b 13 (u 128) (b 17 (b 23 (u 536870912) (v c6_237)) (b 23 (u 131072) (v c6_238)))))) e) (by decide +kernel)

theorem c6_240 : Forces 6 ⟨969687824,69345416,32316272844⟩ :=
  certify 2097152 (b 22 (b 3 (b 7 (b 13 (v c6_160) (b 17 (v c6_181) (v c6_187))) (u 128)) (b 7 (b 13 (v c6_162) (b 17 (v c6_188) (v c6_192))) (b 13 (u 128) (b 17 (v c6_233) (v c6_239))))) e) (by decide +kernel)

theorem c6_241 : Forces 6 ⟨553665304,277356676,26185838790⟩ :=
  certify 268435456 (b 29 (u 16777216) e) (by decide +kernel)

theorem c6_242 : Forces 6 ⟨524816,17056008,562454924⟩ :=
  certify 256 (b 9 (u 16) e) (by decide +kernel)

theorem c6_243 : Forces 6 ⟨541200,17047816,562442636⟩ :=
  certify 8192 (b 14 (u 524288) e) (by decide +kernel)

theorem c6_244 : Forces 6 ⟨541456,17047688,562442444⟩ :=
  certify 8328 (b 4 (u 512) (b 8 (u 16) (b 14 (u 16) e))) (by decide +kernel)

theorem c6_245 : Forces 6 ⟨524824,17056004,562454918⟩ :=
  certify 260 (b 3 (u 16) (b 9 (u 8) e)) (by decide +kernel)

theorem c6_246 : Forces 6 ⟨528,16648,549260⟩ :=
  certify 16640 (b 9 (u 16) e) (by decide +kernel)

theorem c6_247 : Forces 6 ⟨536,16644,549254⟩ :=
  certify 16644 (b 3 (u 16) (b 9 (u 8) e)) (by decide +kernel)

theorem c6_248 : Forces 6 ⟨541208,17047812,562442630⟩ :=
  certify 17039360 (b 19 (b 2 (b 8 (u 16384) (v c6_246)) (b 8 (u 4) (v c6_247))) e) (by decide +kernel)

theorem c6_249 : Forces 6 ⟨784,24712,815308⟩ :=
  certify 16384 (b 9 (u 16) e) (by decide +kernel)

theorem c6_250 : Forces 6 ⟨792,24708,815302⟩ :=
  certify 16388 (b 3 (u 16) (b 9 (u 8) e)) (by decide +kernel)

theorem c6_251 : Forces 6 ⟨541464,17047684,562442438⟩ :=
  certify 17039360 (b 19 (b 2 (b 7 (v c6_246) (b 13 (u 128) (v c6_249))) (b 7 (v c6_247) (b 13 (u 128) (v c6_250)))) e) (by decide +kernel)

theorem c6_252 : Forces 6 ⟨554189592,277094532,26185445574⟩ :=
  certify 268435456 (b 29 (b 2 (b 7 (b 13 (b 18 (u 524288) (v c6_242)) (b 18 (u 16777216) (v c6_243))) (b 13 (u 128) (b 18 (u 16777216) (v c6_244)))) (b 7 (b 13 (b 18 (u 524288) (v c6_245)) (b 18 (u 16777216) (v c6_248))) (b 13 (u 128) (b 18 (u 16777216) (v c6_251))))) e) (by decide +kernel)

theorem c6_253 : Forces 6 ⟨562578200,272900228,26179154118⟩ :=
  certify 272629760 (b 23 (b 2 (b 7 (b 13 (b 18 (u 524288) (v c6_242)) (b 18 (u 16777216) (v c6_243))) (b 13 (u 128) (b 18 (u 16777216) (v c6_244)))) (b 7 (b 13 (b 18 (u 524288) (v c6_245)) (b 18 (u 16777216) (v c6_248))) (b 13 (u 128) (b 18 (u 16777216) (v c6_251))))) (b 29 (u 8388608) e)) (by decide +kernel)

theorem c6_254 : Forces 6 ⟨965231384,71573636,32319615174⟩ :=
  certify 67108864 (b 27 (b 2 (b 7 (b 13 (b 18 (v c6_155) (b 22 (v c6_156) (v c6_157))) (b 18 (v c6_170) (b 22 (v c6_171) (v c6_172)))) (b 13 (u 128) (b 18 (v c6_226) (b 22 (v c6_227) (v c6_228))))) (b 7 (b 13 (b 18 (v c6_196) (b 22 (v c6_197) (v c6_198))) (b 18 (v c6_204) (b 22 (v c6_205) (v c6_206)))) (b 13 (u 128) (b 18 (v c6_241) (b 22 (v c6_252) (v c6_253)))))) e) (by decide +kernel)

theorem c6_255 : Forces 6 ⟨822100760,143138948,30279479494⟩ :=
  certify 142606336 (b 24 (u 536870912) (b 28 (u 16777216) e)) (by decide +kernel)

theorem c6_256 : Forces 6 ⟨956318488,80224388,32328528070⟩ :=
  certify 8388608 (b 24 (u 536870912) (b 28 (u 16777216) e)) (by decide +kernel)

theorem c6_257 : Forces 6 ⟨965493528,71442564,32319418566⟩ :=
  certify 131072 (b 18 (b 2 (b 7 (b 13 (b 22 (v c6_161) (b 26 (u 4194304) (v c6_177))) (b 22 (v c6_178) (b 26 (u 4194304) (v c6_179)))) (b 13 (u 128) (b 22 (v c6_230) (b 26 (u 4194304) (v c6_231))))) (b 7 (b 13 (b 22 (v c6_201) (b 26 (u 4194304) (v c6_208))) (b 22 (v c6_209) (b 26 (u 4194304) (v c6_210)))) (b 13 (u 128) (b 22 (v c6_255) (b 26 (u 4194304) (v c6_256)))))) e) (by decide +kernel)

theorem c6_258 : Forces 6 ⟨536871696,285237384,26198438092⟩ :=
  certify 16384 (b 9 (u 16) e) (by decide +kernel)

theorem c6_259 : Forces 6 ⟨805307152,159408264,30296273100⟩ :=
  certify 142606336 (b 28 (u 536870912) e) (by decide +kernel)

theorem c6_260 : Forces 6 ⟨536871704,285237380,26198438086⟩ :=
  certify 16388 (b 3 (u 16) (b 9 (u 8) e)) (by decide +kernel)

theorem c6_261 : Forces 6 ⟨805307160,159408260,30296273094⟩ :=
  certify 142606336 (b 28 (u 536870912) e) (by decide +kernel)

theorem c6_262 : Forces 6 ⟨822625048,142876804,30279086278⟩ :=
  certify 262144 (b 19 (b 2 (b 7 (b 13 (b 23 (v c6_212) (b 27 (u 8388608) (v c6_213))) (u 8192)) (b 13 (u 128) (b 23 (v c6_258) (b 27 (u 8388608) (v c6_259))))) (b 7 (b 13 (b 23 (v c6_214) (b 27 (u 8388608) (v c6_215))) (u 8192)) (b 13 (u 128) (b 23 (v c6_260) (b 27 (u 8388608) (v c6_261)))))) e) (by decide +kernel)

theorem c6_263 : Forces 6 ⟨969687832,69345412,32316272838⟩ :=
  certify 2228224 (b 18 (b 2 (b 7 (b 13 (b 22 (v c6_161) (b 26 (u 4194304) (v c6_177))) (b 22 (v c6_178) (b 26 (u 4194304) (v c6_179)))) (b 13 (u 128) (b 22 (v c6_230) (b 26 (u 4194304) (v c6_231))))) (b 7 (b 13 (b 22 (v c6_201) (b 26 (u 4194304) (v c6_208))) (b 22 (v c6_209) (b 26 (u 4194304) (v c6_210)))) (b 13 (u 128) (b 22 (v c6_255) (b 26 (u 4194304) (v c6_256)))))) (b 22 (b 2 (b 7 (b 13 (v c6_162) (v c6_188)) (b 13 (u 128) (v c6_233))) (b 7 (b 13 (v c6_202) (v c6_216)) (b 13 (u 128) (v c6_262)))) e)) (by decide +kernel)

theorem c6_264 : Forces 6 ⟨1070351128,3285124,33289384134⟩ :=
  certify 1048576 (b 25 (b 2 (b 7 (b 13 (b 17 (v c6_158) (b 21 (u 131072) (v c6_163))) (b 17 (v c6_173) (b 21 (v c6_180) (v c6_193)))) (b 13 (u 128) (b 17 (v c6_229) (b 21 (v c6_232) (v c6_240))))) (b 7 (b 13 (b 17 (v c6_199) (b 21 (u 131072) (v c6_203))) (b 17 (v c6_207) (b 21 (v c6_211) (v c6_221)))) (b 13 (u 128) (b 17 (v c6_254) (b 21 (v c6_257) (v c6_263)))))) e) (by decide +kernel)

theorem c6_265 : Forces 6 ⟨1072448280,1253508,33287289030⟩ :=
  certify 1114112 (b 21 (b 2 (b 7 (b 13 (v c6_158) (b 17 (v c6_173) (v c6_180))) (b 13 (u 128) (b 17 (v c6_229) (v c6_232)))) (b 7 (b 13 (v c6_199) (b 17 (v c6_207) (v c6_211))) (b 13 (u 128) (b 17 (v c6_254) (v c6_257))))) (b 25 (b 2 (b 7 (b 13 (b 17 (u 2097152) (v c6_163)) (b 17 (u 2097152) (v c6_193))) (b 13 (u 128) (b 17 (u 2097152) (v c6_240)))) (b 7 (b 13 (b 17 (u 2097152) (v c6_203)) (b 17 (u 2097152) (v c6_221))) (b 13 (u 128) (b 17 (u 2097152) (v c6_263))))) e)) (by decide +kernel)

theorem c6_266 : Forces 6 ⟨855638544,211304712,33503895948⟩ :=
  certify 16640 (b 9 (u 16) e) (by decide +kernel)

theorem c6_267 : Forces 6 ⟨989856272,81281288,33369809292⟩ :=
  certify 16640 (b 9 (u 16) e) (by decide +kernel)

theorem c6_268 : Forces 6 ⟨922747408,146293000,33436852620⟩ :=
  certify 16640 (b 9 (u 16) e) (by decide +kernel)

theorem c6_269 : Forces 6 ⟨1056965136,16269576,33302765964⟩ :=
  certify 16640 (b 9 (u 16) e) (by decide +kernel)

theorem c6_270 : Forces 6 ⟨923795984,145277192,33435805068⟩ :=
  certify 16640 (b 9 (u 16) e) (by decide +kernel)

theorem c6_271 : Forces 6 ⟨1058013712,15253768,33301718412⟩ :=
  certify 16640 (b 9 (u 16) e) (by decide +kernel)

theorem c6_272 : Forces 6 ⟨855654928,211296520,33503883660⟩ :=
  certify 256 (b 9 (u 16) e) (by decide +kernel)

theorem c6_273 : Forces 6 ⟨989872656,81273096,33369797004⟩ :=
  certify 256 (b 9 (u 16) e) (by decide +kernel)

theorem c6_274 : Forces 6 ⟨922763792,146284808,33436840332⟩ :=
  certify 2097152 (b 26 (u 33554432) e) (by decide +kernel)

theorem c6_275 : Forces 6 ⟨1056981520,16261384,33302753676⟩ :=
  certify 2097152 (b 26 (u 33554432) e) (by decide +kernel)

theorem c6_276 : Forces 6 ⟨923812368,145269000,33435792780⟩ :=
  certify 256 (b 9 (u 16) e) (by decide +kernel)

theorem c6_277 : Forces 6 ⟨1058030096,15245576,33301706124⟩ :=
  certify 256 (b 9 (u 16) e) (by decide +kernel)

theorem c6_278 : Forces 6 ⟨855655184,211296392,33503883468⟩ :=
  certify 142606336 (b 24 (u 536870912) (b 28 (u 16777216) e)) (by decide +kernel)

theorem c6_279 : Forces 6 ⟨989872912,81272968,33369796812⟩ :=
  certify 8388608 (b 24 (u 536870912) (b 28 (u 16777216) e)) (by decide +kernel)

theorem c6_280 : Forces 6 ⟨922764048,146284680,33436840140⟩ :=
  certify 2097152 (b 26 (u 33554432) e) (by decide +kernel)

theorem c6_281 : Forces 6 ⟨1056981776,16261256,33302753484⟩ :=
  certify 2097152 (b 26 (u 33554432) e) (by decide +kernel)

theorem c6_282 : Forces 6 ⟨923812624,145268872,33435792588⟩ :=
  certify 2129920 (b 20 (u 33554432) (b 26 (u 1048576) e)) (by decide +kernel)

theorem c6_283 : Forces 6 ⟨1058030352,15245448,33301705932⟩ :=
  certify 2129920 (b 20 (u 33554432) (b 26 (u 1048576) e)) (by decide +kernel)

theorem c6_284 : Forces 6 ⟨855638552,211304708,33503895942⟩ :=
  certify 143130624 (b 24 (u 536870912) (b 28 (u 16777216) e)) (by decide +kernel)

theorem c6_285 : Forces 6 ⟨989856280,81281284,33369809286⟩ :=
  certify 16644 (b 3 (u 16) (b 9 (u 8) e)) (by decide +kernel)

theorem c6_286 : Forces 6 ⟨922747416,146292996,33436852614⟩ :=
  certify 2097152 (b 26 (u 33554432) e) (by decide +kernel)

theorem c6_287 : Forces 6 ⟨1056965144,16269572,33302765958⟩ :=
  certify 2097152 (b 26 (u 33554432) e) (by decide +kernel)

theorem c6_288 : Forces 6 ⟨923795992,145277188,33435805062⟩ :=
  certify 16644 (b 3 (u 16) (b 9 (u 8) e)) (by decide +kernel)

theorem c6_289 : Forces 6 ⟨1058013720,15253764,33301718406⟩ :=
  certify 16644 (b 3 (u 16) (b 9 (u 8) e)) (by decide +kernel)

theorem c6_290 : Forces 6 ⟨855654936,211296516,33503883654⟩ :=
  certify 142606336 (b 24 (u 536870912) (b 28 (u 16777216) e)) (by decide +kernel)

theorem c6_291 : Forces 6 ⟨989872664,81273092,33369796998⟩ :=
  certify 260 (b 3 (u 16) (b 9 (u 8) e)) (by decide +kernel)

theorem c6_292 : Forces 6 ⟨922763800,146284804,33436840326⟩ :=
  certify 2097152 (b 26 (u 33554432) e) (by decide +kernel)

theorem c6_293 : Forces 6 ⟨1056981528,16261380,33302753670⟩ :=
  certify 2097152 (b 26 (u 33554432) e) (by decide +kernel)

theorem c6_294 : Forces 6 ⟨923812376,145268996,33435792774⟩ :=
  certify 2129920 (b 20 (u 33554432) (b 26 (u 1048576) e)) (by decide +kernel)

theorem c6_295 : Forces 6 ⟨1058030104,15245572,33301706118⟩ :=
  certify 2129920 (b 20 (u 33554432) (b 26 (u 1048576) e)) (by decide +kernel)

theorem c6_296 : Forces 6 ⟨855655192,211296388,33503883462⟩ :=
  certify 142606336 (b 24 (u 536870912) (b 28 (u 16777216) e)) (by decide +kernel)

theorem c6_297 : Forces 6 ⟨989872920,81272964,33369796806⟩ :=
  certify 8388608 (b 24 (u 536870912) (b 28 (u 16777216) e)) (by decide +kernel)

theorem c6_298 : Forces 6 ⟨922764056,146284676,33436840134⟩ :=
  certify 2097152 (b 26 (u 33554432) e) (by decide +kernel)

theorem c6_299 : Forces 6 ⟨1056981784,16261252,33302753478⟩ :=
  certify 2097152 (b 26 (u 33554432) e) (by decide +kernel)

theorem c6_300 : Forces 6 ⟨923812632,145268868,33435792582⟩ :=
  certify 2129920 (b 20 (u 33554432) (b 26 (u 1048576) e)) (by decide +kernel)

theorem c6_301 : Forces 6 ⟨1058030360,15245444,33301705926⟩ :=
  certify 2129920 (b 20 (u 33554432) (b 26 (u 1048576) e)) (by decide +kernel)

theorem c6_302 : Forces 6 ⟨856162832,211042568,33503502732⟩ :=
  certify 256 (b 9 (u 16) e) (by decide +kernel)

theorem c6_303 : Forces 6 ⟨923271696,146030856,33436459404⟩ :=
  certify 2097152 (b 26 (u 33554432) e) (by decide +kernel)

theorem c6_304 : Forces 6 ⟨924320272,145015048,33435411852⟩ :=
  certify 256 (b 9 (u 16) e) (by decide +kernel)

theorem c6_305 : Forces 6 ⟨587202576,345506312,29477356300⟩ :=
  certify 8912896 (b 24 (u 536870912) e) (by decide +kernel)

theorem c6_306 : Forces 6 ⟨855638032,211288584,33503888140⟩ :=
  certify 143130624 (b 24 (u 536870912) (b 28 (u 16777216) e)) (by decide +kernel)

theorem c6_307 : Forces 6 ⟨856179216,211034376,33503490444⟩ :=
  certify 8192 (b 14 (b 3 (u 16) (b 8 (b 18 (b 20 (u 33554432) (b 23 (u 524288) (b 26 (u 1048576) (b 27 (v c6_305) (v c6_306))))) (u 262144)) (u 256))) e) (by decide +kernel)

theorem c6_308 : Forces 6 ⟨923288080,146022664,33436447116⟩ :=
  certify 2097152 (b 26 (u 33554432) e) (by decide +kernel)

theorem c6_309 : Forces 6 ⟨922746896,146276872,33436844812⟩ :=
  certify 2097152 (b 26 (u 33554432) e) (by decide +kernel)

theorem c6_310 : Forces 6 ⟨588251152,346587656,29476374284⟩ :=
  certify 8912896 (b 24 (u 536870912) e) (by decide +kernel)

theorem c6_311 : Forces 6 ⟨923795472,145261064,33435797260⟩ :=
  certify 8912896 (b 24 (u 536870912) (b 28 (u 16777216) e)) (by decide +kernel)

theorem c6_312 : Forces 6 ⟨924336656,145006856,33435399564⟩ :=
  certify 8192 (b 14 (b 3 (u 16) (b 8 (b 15 (b 18 (b 21 (b 23 (u 524288) (b 27 (v c6_305) (v c6_306))) (b 23 (u 524288) (b 27 (u 2097152) (v c6_309)))) (u 262144)) (b 18 (b 21 (u 32768) (b 23 (u 524288) (b 27 (v c6_310) (v c6_311)))) (u 262144))) (u 256))) e) (by decide +kernel)

theorem c6_313 : Forces 6 ⟨856179472,211034248,33503490252⟩ :=
  certify 142606336 (b 24 (u 536870912) (b 28 (u 536870912) e)) (by decide +kernel)

theorem c6_314 : Forces 6 ⟨923288336,146022536,33436446924⟩ :=
  certify 2097152 (b 26 (u 33554432) e) (by decide +kernel)

theorem c6_315 : Forces 6 ⟨924336912,145006728,33435399372⟩ :=
  certify 2129920 (b 20 (u 33554432) (b 26 (u 1048576) e)) (by decide +kernel)

theorem c6_316 : Forces 6 ⟨856162840,211042564,33503502726⟩ :=
  certify 142606336 (b 24 (u 524288) (b 28 (u 536870912) e)) (by decide +kernel)

theorem c6_317 : Forces 6 ⟨923271704,146030852,33436459398⟩ :=
  certify 2097152 (b 26 (u 33554432) e) (by decide +kernel)

theorem c6_318 : Forces 6 ⟨924320280,145015044,33435411846⟩ :=
  certify 2129920 (b 20 (u 33554432) (b 26 (u 1048576) e)) (by decide +kernel)

theorem c6_319 : Forces 6 ⟨570425872,353386760,29489684876⟩ :=
  certify 16640 (b 9 (u 16) e) (by decide +kernel)

theorem c6_320 : Forces 6 ⟨838861328,227557640,33520673164⟩ :=
  certify 142606336 (b 28 (u 536870912) e) (by decide +kernel)

theorem c6_321 : Forces 6 ⟨570425880,353386756,29489684870⟩ :=
  certify 16644 (b 3 (u 16) (b 9 (u 8) e)) (by decide +kernel)

theorem c6_322 : Forces 6 ⟨838861336,227557636,33520673158⟩ :=
  certify 142606336 (b 28 (u 536870912) e) (by decide +kernel)

theorem c6_323 : Forces 6 ⟨856179224,211034372,33503490438⟩ :=
  certify 262144 (b 19 (b 2 (b 8 (u 16384) (b 13 (b 20 (u 33554432) (b 23 (b 26 (u 1048576) (v c6_319)) (b 26 (u 1048576) (b 27 (u 8388608) (v c6_320))))) (u 8192))) (b 8 (u 4) (b 13 (b 20 (u 33554432) (b 23 (b 26 (u 1048576) (v c6_321)) (b 26 (u 1048576) (b 27 (u 8388608) (v c6_322))))) (u 8192)))) e) (by decide +kernel)

theorem c6_324 : Forces 6 ⟨923288088,146022660,33436447110⟩ :=
  certify 2097152 (b 26 (u 33554432) e) (by decide +kernel)

theorem c6_325 : Forces 6 ⟨637534736,422592776,33721803148⟩ :=
  certify 136314880 (b 26 (u 33554432) e) (by decide +kernel)

theorem c6_326 : Forces 6 ⟨905970192,162545928,33453629836⟩ :=
  certify 16640 (b 9 (u 16) e) (by decide +kernel)

theorem c6_327 : Forces 6 ⟨571474448,354468104,29492897164⟩ :=
  certify 2129920 (b 20 (u 33554432) e) (by decide +kernel)

theorem c6_328 : Forces 6 ⟨638583312,421576968,33720755596⟩ :=
  certify 16640 (b 9 (u 16) e) (by decide +kernel)

theorem c6_329 : Forces 6 ⟨907018768,161530120,33452582284⟩ :=
  certify 16640 (b 9 (u 16) e) (by decide +kernel)

theorem c6_330 : Forces 6 ⟨637534744,422592772,33721803142⟩ :=
  certify 136314880 (b 26 (u 33554432) e) (by decide +kernel)

theorem c6_331 : Forces 6 ⟨905970200,162545924,33453629830⟩ :=
  certify 16777216 (b 29 (u 268435456) e) (by decide +kernel)

theorem c6_332 : Forces 6 ⟨571474456,354468100,29492897158⟩ :=
  certify 2129920 (b 20 (u 33554432) e) (by decide +kernel)

theorem c6_333 : Forces 6 ⟨638583320,421576964,33720755590⟩ :=
  certify 136347648 (b 20 (u 33554432) (b 26 (u 1048576) e)) (by decide +kernel)

theorem c6_334 : Forces 6 ⟨907018776,161530116,33452582278⟩ :=
  certify 16777216 (b 29 (u 268435456) e) (by decide +kernel)

theorem c6_335 : Forces 6 ⟨924336664,145006852,33435399558⟩ :=
  certify 262144 (b 19 (b 2 (b 8 (u 16384) (b 13 (b 15 (b 21 (b 23 (v c6_319) (b 27 (u 8388608) (v c6_320))) (b 23 (b 27 (u 2097152) (v c6_325)) (b 27 (u 2097152) (v c6_326)))) (b 21 (u 32768) (b 23 (b 27 (v c6_327) (v c6_328)) (b 27 (u 8388608) (v c6_329))))) (u 8192))) (b 8 (u 4) (b 13 (b 15 (b 21 (b 23 (v c6_321) (b 27 (u 8388608) (v c6_322))) (b 23 (b 27 (u 2097152) (v c6_330)) (b 27 (u 2097152) (v c6_331)))) (b 21 (u 32768) (b 23 (b 27 (v c6_332) (v c6_333)) (b 27 (u 8388608) (v c6_334))))) (u 8192)))) e) (by decide +kernel)

theorem c6_336 : Forces 6 ⟨570426128,353394824,29489950924⟩ :=
  certify 16384 (b 9 (u 16) e) (by decide +kernel)

theorem c6_337 : Forces 6 ⟨838861584,227565704,33520677068⟩ :=
  certify 142606336 (b 28 (u 536870912) e) (by decide +kernel)

theorem c6_338 : Forces 6 ⟨570426136,353394820,29489950918⟩ :=
  certify 16388 (b 3 (u 16) (b 9 (u 8) e)) (by decide +kernel)

theorem c6_339 : Forces 6 ⟨838861592,227565700,33520677062⟩ :=
  certify 142606336 (b 28 (u 536870912) e) (by decide +kernel)

theorem c6_340 : Forces 6 ⟨856179480,211034244,33503490246⟩ :=
  certify 262144 (b 19 (b 2 (b 7 (b 13 (b 20 (u 33554432) (b 23 (b 26 (u 1048576) (v c6_319)) (b 26 (u 1048576) (b 27 (u 8388608) (v c6_320))))) (u 8192)) (b 13 (u 128) (b 20 (u 33554432) (b 23 (b 26 (u 1048576) (v c6_336)) (b 26 (u 1048576) (b 27 (u 8388608) (v c6_337))))))) (b 7 (b 13 (b 20 (u 33554432) (b 23 (b 26 (u 1048576) (v c6_321)) (b 26 (u 1048576) (b 27 (u 8388608) (v c6_322))))) (u 8192)) (b 13 (u 128) (b 20 (u 33554432) (b 23 (b 26 (u 1048576) (v c6_338)) (b 26 (u 1048576) (b 27 (u 8388608) (v c6_339)))))))) e) (by decide +kernel)

theorem c6_341 : Forces 6 ⟨923288344,146022532,33436446918⟩ :=
  certify 2097152 (b 26 (u 33554432) e) (by decide +kernel)

theorem c6_342 : Forces 6 ⟨637534992,422600840,33722069196⟩ :=
  certify 136314880 (b 26 (u 33554432) e) (by decide +kernel)

theorem c6_343 : Forces 6 ⟨905970448,162553992,33453633740⟩ :=
  certify 16777216 (b 29 (u 268435456) e) (by decide +kernel)

theorem c6_344 : Forces 6 ⟨571474704,354476168,29493163212⟩ :=
  certify 2129920 (b 20 (u 33554432) e) (by decide +kernel)

theorem c6_345 : Forces 6 ⟨638583568,421585032,33721021644⟩ :=
  certify 16384 (b 9 (u 16) e) (by decide +kernel)

theorem c6_346 : Forces 6 ⟨907019024,161538184,33452586188⟩ :=
  certify 16777216 (b 29 (u 268435456) e) (by decide +kernel)

theorem c6_347 : Forces 6 ⟨637535000,422600836,33722069190⟩ :=
  certify 136314880 (b 26 (u 33554432) e) (by decide +kernel)

theorem c6_348 : Forces 6 ⟨905970456,162553988,33453633734⟩ :=
  certify 16777216 (b 29 (u 268435456) e) (by decide +kernel)

theorem c6_349 : Forces 6 ⟨571474712,354476164,29493163206⟩ :=
  certify 2129920 (b 20 (u 33554432) e) (by decide +kernel)

theorem c6_350 : Forces 6 ⟨638583576,421585028,33721021638⟩ :=
  certify 136347648 (b 20 (u 33554432) (b 26 (u 1048576) e)) (by decide +kernel)

theorem c6_351 : Forces 6 ⟨907019032,161538180,33452586182⟩ :=
  certify 16777216 (b 29 (u 268435456) e) (by decide +kernel)

theorem c6_352 : Forces 6 ⟨924336920,145006724,33435399366⟩ :=
  certify 262144 (b 19 (b 2 (b 7 (b 13 (b 15 (b 21 (b 23 (v c6_319) (b 27 (u 8388608) (v c6_320))) (b 23 (b 27 (u 2097152) (v c6_325)) (b 27 (u 2097152) (v c6_326)))) (b 21 (u 32768) (b 23 (b 27 (v c6_327) (v c6_328)) (b 27 (u 8388608) (v c6_329))))) (u 8192)) (b 13 (u 128) (b 15 (b 21 (b 23 (v c6_336) (b 27 (u 8388608) (v c6_337))) (b 23 (b 27 (u 2097152) (v c6_342)) (b 27 (u 2097152) (v c6_343)))) (b 21 (u 32768) (b 23 (b 27 (v c6_344) (v c6_345)) (b 27 (u 8388608) (v c6_346))))))) (b 7 (b 13 (b 15 (b 21 (b 23 (v c6_321) (b 27 (u 8388608) (v c6_322))) (b 23 (b 27 (u 2097152) (v c6_330)) (b 27 (u 2097152) (v c6_331)))) (b 21 (u 32768) (b 23 (b 27 (v c6_332) (v c6_333)) (b 27 (u 8388608) (v c6_334))))) (u 8192)) (b 13 (u 128) (b 15 (b 21 (b 23 (v c6_338) (b 27 (u 8388608) (v c6_339))) (b 23 (b 27 (u 2097152) (v c6_347)) (b 27 (u 2097152) (v c6_348)))) (b 21 (u 32768) (b 23 (b 27 (v c6_349) (v c6_350)) (b 27 (u 8388608) (v c6_351)))))))) e) (by decide +kernel)

theorem c6_353 : Forces 6 ⟨1071399704,2269316,33288336582⟩ :=
  certify 131072 (b 18 (b 2 (b 7 (b 13 (b 15 (b 21 (b 22 (v c6_266) (v c6_267)) (b 22 (v c6_268) (v c6_269))) (b 21 (u 32768) (b 22 (v c6_270) (v c6_271)))) (b 15 (b 21 (b 22 (v c6_272) (v c6_273)) (b 22 (v c6_274) (v c6_275))) (b 21 (u 32768) (b 22 (v c6_276) (v c6_277))))) (b 13 (u 128) (b 15 (b 21 (b 22 (v c6_278) (v c6_279)) (b 22 (v c6_280) (v c6_281))) (b 21 (u 32768) (b 22 (v c6_282) (v c6_283)))))) (b 7 (b 13 (b 15 (b 21 (b 22 (v c6_284) (v c6_285)) (b 22 (v c6_286) (v c6_287))) (b 21 (u 32768) (b 22 (v c6_288) (v c6_289)))) (b 15 (b 21 (b 22 (v c6_290) (v c6_291)) (b 22 (v c6_292) (v c6_293))) (b 21 (u 32768) (b 22 (v c6_294) (v c6_295))))) (b 13 (u 128) (b 15 (b 21 (b 22 (v c6_296) (v c6_297)) (b 22 (v c6_298) (v c6_299))) (b 21 (u 32768) (b 22 (v c6_300) (v c6_301))))))) (b 22 (b 2 (b 7 (b 13 (b 15 (b 21 (v c6_302) (v c6_303)) (b 21 (u 32768) (v c6_304))) (b 15 (b 21 (v c6_307) (v c6_308)) (b 21 (u 32768) (v c6_312)))) (b 13 (u 128) (b 15 (b 21 (v c6_313) (v c6_314)) (b 21 (u 32768) (v c6_315))))) (b 7 (b 13 (b 15 (b 21 (v c6_316) (v c6_317)) (b 21 (u 32768) (v c6_318))) (b 15 (b 21 (v c6_323) (v c6_324)) (b 21 (u 32768) (v c6_335)))) (b 13 (u 128) (b 15 (b 21 (v c6_340) (v c6_341)) (b 21 (u 32768) (v c6_352)))))) e)) (by decide +kernel)

theorem c6_354 : Forces 6 ⟨1059062288,14237960,33300670860⟩ :=
  certify 16640 (b 9 (u 16) e) (by decide +kernel)

theorem c6_355 : Forces 6 ⟨1060110864,13222152,33299623308⟩ :=
  certify 16640 (b 9 (u 16) e) (by decide +kernel)

theorem c6_356 : Forces 6 ⟨1059078672,14229768,33300658572⟩ :=
  certify 256 (b 9 (u 16) e) (by decide +kernel)

theorem c6_357 : Forces 6 ⟨1060127248,13213960,33299611020⟩ :=
  certify 256 (b 9 (u 16) e) (by decide +kernel)

theorem c6_358 : Forces 6 ⟨1059078928,14229640,33300658380⟩ :=
  certify 8388608 (b 24 (u 536870912) (b 28 (u 16777216) e)) (by decide +kernel)

theorem c6_359 : Forces 6 ⟨1060127504,13213832,33299610828⟩ :=
  certify 8388608 (b 24 (u 536870912) (b 28 (u 16777216) e)) (by decide +kernel)

theorem c6_360 : Forces 6 ⟨1059062296,14237956,33300670854⟩ :=
  certify 16644 (b 3 (u 16) (b 9 (u 8) e)) (by decide +kernel)

theorem c6_361 : Forces 6 ⟨369098768,682623496,33989968652⟩ :=
  certify 2097152 (b 26 (u 33554432) e) (by decide +kernel)

theorem c6_362 : Forces 6 ⟨503316496,552600072,33855881996⟩ :=
  certify 4194304 (b 27 (u 268435456) e) (by decide +kernel)

theorem c6_363 : Forces 6 ⟨505413648,550568456,33853786892⟩ :=
  certify 5308416 (b 21 (u 67108864) (b 25 (u 2097152) (b 27 (u 2097152) e))) (by decide +kernel)

theorem c6_364 : Forces 6 ⟨370147344,681607688,33988921100⟩ :=
  certify 2129920 (b 20 (u 33554432) (b 26 (u 1048576) e)) (by decide +kernel)

theorem c6_365 : Forces 6 ⟨100663312,137363976,7926301452⟩ :=
  certify 136314880 (b 26 (u 33554432) e) (by decide +kernel)

theorem c6_366 : Forces 6 ⟨101711888,136348168,7925253900⟩ :=
  certify 136347648 (b 20 (u 33554432) (b 26 (u 1048576) e)) (by decide +kernel)

theorem c6_367 : Forces 6 ⟨504365072,551584264,33854834444⟩ :=
  certify 545259520 (b 28 (b 3 (u 16) (b 9 (u 8) (b 15 (b 21 (u 134217728) (v c6_365)) (b 21 (u 32768) (v c6_366))))) e) (by decide +kernel)

theorem c6_368 : Forces 6 ⟨102760464,139526664,7932726028⟩ :=
  certify 134217728 (b 26 (u 2097152) e) (by decide +kernel)

theorem c6_369 : Forces 6 ⟨103809040,138510856,7931678476⟩ :=
  certify 134250496 (b 20 (u 2097152) (b 26 (u 1048576) e)) (by decide +kernel)

theorem c6_370 : Forces 6 ⟨506462224,549552648,33852739340⟩ :=
  certify 545259520 (b 28 (b 3 (u 16) (b 9 (u 8) (b 15 (b 16 (v c6_365) (b 22 (u 65536) (v c6_368))) (b 16 (v c6_366) (b 22 (u 65536) (v c6_369)))))) e) (by decide +kernel)

theorem c6_371 : Forces 6 ⟨369099280,682639624,33990500748⟩ :=
  certify 16640 (b 9 (u 16) e) (by decide +kernel)

theorem c6_372 : Forces 6 ⟨503317008,552616200,33856414092⟩ :=
  certify 16640 (b 9 (u 16) e) (by decide +kernel)

theorem c6_373 : Forces 6 ⟨505414160,550584584,33854318988⟩ :=
  certify 16640 (b 9 (u 16) e) (by decide +kernel)

theorem c6_374 : Forces 6 ⟨370147856,681623816,33989453196⟩ :=
  certify 16640 (b 9 (u 16) e) (by decide +kernel)

theorem c6_375 : Forces 6 ⟨100663808,137380112,7926833560⟩ :=
  certify 136314880 (b 26 (u 33554432) e) (by decide +kernel)

theorem c6_376 : Forces 6 ⟨101712384,136364304,7925786008⟩ :=
  certify 136347648 (b 20 (u 33554432) (b 26 (u 1048576) e)) (by decide +kernel)

theorem c6_377 : Forces 6 ⟨100663824,137380104,7926833548⟩ :=
  certify 136314880 (b 26 (u 33554432) e) (by decide +kernel)

theorem c6_378 : Forces 6 ⟨101712400,136364296,7925785996⟩ :=
  certify 16640 (b 9 (u 16) e) (by decide +kernel)

theorem c6_379 : Forces 6 ⟨504365584,551600392,33855366540⟩ :=
  certify 545259520 (b 28 (b 3 (b 8 (u 16) (b 14 (u 16) (b 15 (b 21 (u 134217728) (v c6_375)) (b 21 (u 32768) (v c6_376))))) (b 8 (b 14 (b 15 (b 21 (u 134217728) (v c6_365)) (b 21 (u 32768) (v c6_366))) (u 16384)) (b 14 (u 256) (b 15 (b 21 (u 134217728) (v c6_377)) (b 21 (u 32768) (v c6_378)))))) e) (by decide +kernel)

theorem c6_380 : Forces 6 ⟨102760960,139542800,7933258136⟩ :=
  certify 134217728 (b 26 (u 2097152) e) (by decide +kernel)

theorem c6_381 : Forces 6 ⟨103809536,138526992,7932210584⟩ :=
  certify 134250496 (b 20 (u 2097152) (b 26 (u 1048576) e)) (by decide +kernel)

theorem c6_382 : Forces 6 ⟨102760976,139542792,7933258124⟩ :=
  certify 16640 (b 9 (u 16) e) (by decide +kernel)

theorem c6_383 : Forces 6 ⟨103809552,138526984,7932210572⟩ :=
  certify 16640 (b 9 (u 16) e) (by decide +kernel)

theorem c6_384 : Forces 6 ⟨506462736,549568776,33853271436⟩ :=
  certify 545259520 (b 28 (b 3 (b 8 (u 16) (b 14 (u 16) (b 15 (b 16 (v c6_375) (b 22 (u 65536) (v c6_380))) (b 16 (v c6_376) (b 22 (u 65536) (v c6_381)))))) (b 8 (b 14 (b 15 (b 16 (v c6_365) (b 22 (u 65536) (v c6_368))) (b 16 (v c6_366) (b 22 (u 65536) (v c6_369)))) (u 16384)) (b 14 (u 256) (b 15 (b 16 (v c6_377) (b 22 (u 65536) (v c6_382))) (b 16 (v c6_378) (b 22 (u 65536) (v c6_383))))))) e) (by decide +kernel)

theorem c6_385 : Forces 6 ⟨369098776,682623748,33989976966⟩ :=
  certify 260 (b 3 (u 16) e) (by decide +kernel)

theorem c6_386 : Forces 6 ⟨503316504,552600324,33855890310⟩ :=
  certify 260 (b 3 (u 16) e) (by decide +kernel)

theorem c6_387 : Forces 6 ⟨505413656,550568708,33853795206⟩ :=
  certify 260 (b 3 (u 16) e) (by decide +kernel)

theorem c6_388 : Forces 6 ⟨370147352,681607940,33988929414⟩ :=
  certify 260 (b 3 (u 16) e) (by decide +kernel)

theorem c6_389 : Forces 6 ⟨100663304,137363732,7926293398⟩ :=
  certify 136314880 (b 26 (u 33554432) e) (by decide +kernel)

theorem c6_390 : Forces 6 ⟨101711880,136347924,7925245846⟩ :=
  certify 136347648 (b 20 (u 33554432) (b 26 (u 1048576) e)) (by decide +kernel)

theorem c6_391 : Forces 6 ⟨100663320,137364228,7926309766⟩ :=
  certify 136314880 (b 26 (u 33554432) e) (by decide +kernel)

theorem c6_392 : Forces 6 ⟨101711896,136348420,7925262214⟩ :=
  certify 260 (b 3 (u 16) e) (by decide +kernel)

theorem c6_393 : Forces 6 ⟨504365080,551584516,33854842758⟩ :=
  certify 545259520 (b 28 (b 2 (b 8 (b 9 (u 8) (b 15 (b 21 (u 134217728) (v c6_365)) (b 21 (u 32768) (v c6_366)))) (u 256)) (b 8 (u 4) (b 9 (b 15 (b 21 (u 134217728) (v c6_389)) (b 21 (u 32768) (v c6_390))) (b 15 (b 21 (u 134217728) (v c6_391)) (b 21 (u 32768) (v c6_392)))))) e) (by decide +kernel)

theorem c6_394 : Forces 6 ⟨102760456,139526420,7932717974⟩ :=
  certify 134217728 (b 26 (u 2097152) e) (by decide +kernel)

theorem c6_395 : Forces 6 ⟨103809032,138510612,7931670422⟩ :=
  certify 134250496 (b 20 (u 2097152) (b 26 (u 1048576) e)) (by decide +kernel)

theorem c6_396 : Forces 6 ⟨102760472,139526916,7932734342⟩ :=
  certify 260 (b 3 (u 16) e) (by decide +kernel)

theorem c6_397 : Forces 6 ⟨103809048,138511108,7931686790⟩ :=
  certify 260 (b 3 (u 16) e) (by decide +kernel)

theorem c6_398 : Forces 6 ⟨506462232,549552900,33852747654⟩ :=
  certify 545259520 (b 28 (b 2 (b 8 (b 9 (u 8) (b 15 (b 16 (v c6_365) (b 22 (u 65536) (v c6_368))) (b 16 (v c6_366) (b 22 (u 65536) (v c6_369))))) (u 256)) (b 8 (u 4) (b 9 (b 15 (b 16 (v c6_389) (b 22 (u 65536) (v c6_394))) (b 16 (v c6_390) (b 22 (u 65536) (v c6_395)))) (b 15 (b 16 (v c6_391) (b 22 (u 65536) (v c6_396))) (b 16 (v c6_392) (b 22 (u 65536) (v c6_397))))))) e) (by decide +kernel)

theorem c6_399 : Forces 6 ⟨369099288,682639620,33990500742⟩ :=
  certify 2097152 (b 26 (u 33554432) e) (by decide +kernel)

theorem c6_400 : Forces 6 ⟨503317016,552616196,33856414086⟩ :=
  certify 4194304 (b 27 (u 268435456) e) (by decide +kernel)

theorem c6_401 : Forces 6 ⟨505414168,550584580,33854318982⟩ :=
  certify 16644 (b 3 (u 16) (b 9 (u 8) e)) (by decide +kernel)

theorem c6_402 : Forces 6 ⟨370147864,681623812,33989453190⟩ :=
  certify 16644 (b 3 (u 16) (b 9 (u 8) e)) (by decide +kernel)

theorem c6_403 : Forces 6 ⟨100663832,137380100,7926833542⟩ :=
  certify 136314880 (b 26 (u 33554432) e) (by decide +kernel)

theorem c6_404 : Forces 6 ⟨101712408,136364292,7925785990⟩ :=
  certify 136347648 (b 20 (u 33554432) (b 26 (u 1048576) e)) (by decide +kernel)

theorem c6_405 : Forces 6 ⟨504365592,551600388,33855366534⟩ :=
  certify 545259520 (b 28 (b 2 (b 8 (b 14 (b 15 (b 21 (u 134217728) (v c6_365)) (b 21 (u 32768) (v c6_366))) (u 16384)) (b 14 (u 256) (b 15 (b 21 (u 134217728) (v c6_377)) (b 21 (u 32768) (v c6_378))))) (b 8 (u 4) (b 14 (b 15 (b 21 (u 134217728) (v c6_391)) (b 21 (u 32768) (v c6_392))) (b 15 (b 21 (u 134217728) (v c6_403)) (b 21 (u 32768) (v c6_404)))))) e) (by decide +kernel)

theorem c6_406 : Forces 6 ⟨102760984,139542788,7933258118⟩ :=
  certify 134217728 (b 26 (u 2097152) e) (by decide +kernel)

theorem c6_407 : Forces 6 ⟨103809560,138526980,7932210566⟩ :=
  certify 16644 (b 3 (u 16) (b 9 (u 8) e)) (by decide +kernel)

theorem c6_408 : Forces 6 ⟨506462744,549568772,33853271430⟩ :=
  certify 545259520 (b 28 (b 2 (b 8 (b 14 (b 15 (b 16 (v c6_365) (b 22 (u 65536) (v c6_368))) (b 16 (v c6_366) (b 22 (u 65536) (v c6_369)))) (u 16384)) (b 14 (u 256) (b 15 (b 16 (v c6_377) (b 22 (u 65536) (v c6_382))) (b 16 (v c6_378) (b 22 (u 65536) (v c6_383)))))) (b 8 (u 4) (b 14 (b 15 (b 16 (v c6_391) (b 22 (u 65536) (v c6_396))) (b 16 (v c6_392) (b 22 (u 65536) (v c6_397)))) (b 15 (b 16 (v c6_403) (b 22 (u 65536) (v c6_406))) (b 16 (v c6_404) (b 22 (u 65536) (v c6_407))))))) e) (by decide +kernel)

theorem c6_409 : Forces 6 ⟨1060110872,13222148,33299623302⟩ :=
  certify 524288 (b 24 (b 2 (b 8 (b 14 (b 15 (b 16 (b 22 (b 23 (u 268435456) (v c6_361)) (b 23 (u 536870912) (v c6_362))) (b 22 (u 65536) (b 23 (u 536870912) (v c6_363)))) (b 16 (b 22 (b 23 (u 268435456) (v c6_364)) (b 23 (u 536870912) (v c6_367))) (b 22 (u 65536) (b 23 (u 536870912) (v c6_370))))) (u 16384)) (b 14 (u 256) (b 15 (b 16 (b 22 (b 23 (u 268435456) (v c6_371)) (b 23 (u 536870912) (v c6_372))) (b 22 (u 65536) (b 23 (u 536870912) (v c6_373)))) (b 16 (b 22 (b 23 (u 268435456) (v c6_374)) (b 23 (u 536870912) (v c6_379))) (b 22 (u 65536) (b 23 (u 536870912) (v c6_384))))))) (b 8 (u 4) (b 14 (b 15 (b 16 (b 22 (b 23 (u 268435456) (v c6_385)) (b 23 (u 536870912) (v c6_386))) (b 22 (u 65536) (b 23 (u 536870912) (v c6_387)))) (b 16 (b 22 (b 23 (u 268435456) (v c6_388)) (b 23 (u 536870912) (v c6_393))) (b 22 (u 65536) (b 23 (u 536870912) (v c6_398))))) (b 15 (b 16 (b 22 (b 23 (u 268435456) (v c6_399)) (b 23 (u 536870912) (v c6_400))) (b 22 (u 65536) (b 23 (u 536870912) (v c6_401)))) (b 16 (b 22 (b 23 (u 268435456) (v c6_402)) (b 23 (u 536870912) (v c6_405))) (b 22 (u 65536) (b 23 (u 536870912) (v c6_408)))))))) e) (by decide +kernel)

theorem c6_410 : Forces 6 ⟨1059078680,14229764,33300658566⟩ :=
  certify 260 (b 3 (u 16) (b 9 (u 8) e)) (by decide +kernel)

theorem c6_411 : Forces 6 ⟨1060127256,13213956,33299611014⟩ :=
  certify 260 (b 3 (u 16) (b 9 (u 8) e)) (by decide +kernel)

theorem c6_412 : Forces 6 ⟨1059078936,14229636,33300658374⟩ :=
  certify 8388608 (b 24 (u 536870912) (b 28 (u 16777216) e)) (by decide +kernel)

theorem c6_413 : Forces 6 ⟨1060127512,13213828,33299610822⟩ :=
  certify 8388608 (b 24 (u 536870912) (b 28 (u 16777216) e)) (by decide +kernel)

theorem c6_414 : Forces 6 ⟨1073496856,237700,33286241478⟩ :=
  certify 131072 (b 18 (b 2 (b 7 (b 13 (b 15 (b 16 (b 22 (v c6_268) (v c6_269)) (b 22 (u 65536) (v c6_354))) (b 16 (b 22 (v c6_270) (v c6_271)) (b 22 (u 65536) (v c6_355)))) (b 15 (b 16 (b 22 (v c6_274) (v c6_275)) (b 22 (u 65536) (v c6_356))) (b 16 (b 22 (v c6_276) (v c6_277)) (b 22 (u 65536) (v c6_357))))) (b 13 (u 128) (b 15 (b 16 (b 22 (v c6_280) (v c6_281)) (b 22 (u 65536) (v c6_358))) (b 16 (b 22 (v c6_282) (v c6_283)) (b 22 (u 65536) (v c6_359)))))) (b 7 (b 13 (b 15 (b 16 (b 22 (v c6_286) (v c6_287)) (b 22 (u 65536) (v c6_360))) (b 16 (b 22 (v c6_288) (v c6_289)) (b 22 (u 65536) (v c6_409)))) (b 15 (b 16 (b 22 (v c6_292) (v c6_293)) (b 22 (u 65536) (v c6_410))) (b 16 (b 22 (v c6_294) (v c6_295)) (b 22 (u 65536) (v c6_411))))) (b 13 (u 128) (b 15 (b 16 (b 22 (v c6_298) (v c6_299)) (b 22 (u 65536) (v c6_412))) (b 16 (b 22 (v c6_300) (v c6_301)) (b 22 (u 65536) (v c6_413))))))) (b 22 (b 2 (b 7 (b 13 (b 15 (v c6_303) (v c6_304)) (b 15 (v c6_308) (v c6_312))) (b 13 (u 128) (b 15 (v c6_314) (v c6_315)))) (b 7 (b 13 (b 15 (v c6_317) (v c6_318)) (b 15 (v c6_324) (v c6_335))) (b 13 (u 128) (b 15 (v c6_341) (v c6_352))))) e)) (by decide +kernel)

theorem c6_415 : Forces 6 ⟨553648148,277349002,26185847755⟩ :=
  certify 8912896 (b 24 (u 536870912) e) (by decide +kernel)

theorem c6_416 : Forces 6 ⟨562036756,273416842,26179695563⟩ :=
  certify 524288 (b 24 (u 8388608) e) (by decide +kernel)

theorem c6_417 : Forces 6 ⟨554172436,277103242,26185462731⟩ :=
  certify 8388608 (b 24 (u 524288) e) (by decide +kernel)

theorem c6_418 : Forces 6 ⟨562561044,272908938,26179171275⟩ :=
  certify 272908288 (b 19 (u 16777216) (b 23 (u 524288) (b 29 (u 524288) e))) (by decide +kernel)

theorem c6_419 : Forces 6 ⟨553648156,277349250,26185855939⟩ :=
  certify 8912896 (b 24 (u 536870912) e) (by decide +kernel)

theorem c6_420 : Forces 6 ⟨562036764,273417090,26179695555⟩ :=
  certify 524288 (b 24 (u 8388608) e) (by decide +kernel)

theorem c6_421 : Forces 6 ⟨553648668,277365122,26185855427⟩ :=
  certify 8912896 (b 24 (u 536870912) e) (by decide +kernel)

theorem c6_422 : Forces 6 ⟨554172956,277102978,26185462211⟩ :=
  certify 8388608 (b 24 (u 524288) e) (by decide +kernel)

theorem c6_423 : Forces 6 ⟨562561564,272908674,26179170755⟩ :=
  certify 256 (b 3 (u 4) (b 9 (u 16) e)) (by decide +kernel)

theorem c6_424 : Forces 6 ⟨965214748,71582082,32319631811⟩ :=
  certify 67108864 (b 27 (b 1 (b 7 (b 8 (u 4) (b 14 (b 18 (v c6_194) (b 22 (u 262144) (v c6_195))) (b 18 (v c6_196) (b 22 (v c6_197) (v c6_198))))) (u 128)) (b 7 (u 2) (b 8 (b 14 (b 18 (v c6_415) (b 22 (u 262144) (v c6_416))) (b 18 (u 16384) (b 22 (v c6_417) (v c6_418)))) (b 14 (b 18 (v c6_419) (b 22 (u 262144) (v c6_420))) (b 18 (v c6_421) (b 22 (v c6_422) (v c6_423))))))) e) (by decide +kernel)

theorem c6_425 : Forces 6 ⟨822083604,143131274,30279488459⟩ :=
  certify 143130624 (b 24 (u 536870912) (b 28 (u 16777216) e)) (by decide +kernel)

theorem c6_426 : Forces 6 ⟨822607892,142885514,30279103435⟩ :=
  certify 142606336 (b 24 (u 524288) (b 28 (u 536870912) e)) (by decide +kernel)

theorem c6_427 : Forces 6 ⟨822083612,143131522,30279496643⟩ :=
  certify 256 (b 3 (u 4) e) (by decide +kernel)

theorem c6_428 : Forces 6 ⟨822084124,143147394,30279496131⟩ :=
  certify 143130624 (b 24 (u 536870912) (b 28 (u 16777216) e)) (by decide +kernel)

theorem c6_429 : Forces 6 ⟨822608412,142885250,30279102915⟩ :=
  certify 142606336 (b 24 (u 524288) (b 28 (u 536870912) e)) (by decide +kernel)

theorem c6_430 : Forces 6 ⟨969409052,69616002,32316551619⟩ :=
  certify 2228224 (b 22 (b 1 (b 7 (b 8 (u 4) (b 14 (v c6_200) (b 18 (v c6_201) (v c6_202)))) (u 128)) (b 7 (u 2) (b 8 (b 14 (v c6_425) (b 18 (u 16384) (v c6_426))) (b 14 (v c6_427) (b 18 (v c6_428) (v c6_429)))))) e) (by decide +kernel)

theorem c6_431 : Forces 6 ⟨553665308,277356674,26185838787⟩ :=
  certify 268435456 (b 29 (u 16777216) e) (by decide +kernel)

theorem c6_432 : Forces 6 ⟨524828,17056130,562459075⟩ :=
  certify 256 (b 3 (u 4) (b 9 (u 16) e)) (by decide +kernel)

theorem c6_433 : Forces 6 ⟨541468,17047682,562442435⟩ :=
  certify 2 (b 2 (b 7 (b 13 (b 18 (u 524288) (b 24 (u 262144) (v c6_242))) (b 18 (v c6_235) (b 24 (u 262144) (v c6_243)))) (b 13 (u 128) (b 18 (v c6_236) (b 24 (u 262144) (v c6_244))))) e) (by decide +kernel)

theorem c6_434 : Forces 6 ⟨554189596,277094530,26185445571⟩ :=
  certify 268435456 (b 29 (b 1 (b 7 (b 13 (b 18 (u 524288) (v c6_245)) (b 18 (u 16777216) (v c6_248))) (b 13 (u 128) (b 18 (u 16777216) (v c6_251)))) (b 7 (u 2) (b 13 (b 18 (u 524288) (v c6_432)) (b 18 (u 16777216) (v c6_433))))) e) (by decide +kernel)

theorem c6_435 : Forces 6 ⟨16777744,545800456,17998569868⟩ :=
  certify 16640 (b 9 (u 16) e) (by decide +kernel)

theorem c6_436 : Forces 6 ⟨16794128,545792264,17998557580⟩ :=
  certify 256 (b 9 (u 16) e) (by decide +kernel)

theorem c6_437 : Forces 6 ⟨16794384,545792136,17998557388⟩ :=
  certify 8328 (b 4 (u 512) (b 8 (u 16) (b 14 (u 16) e))) (by decide +kernel)

theorem c6_438 : Forces 6 ⟨562578204,272900226,26179154115⟩ :=
  certify 2 (b 2 (b 7 (b 13 (b 18 (b 22 (b 28 (v c6_435) (v c6_155)) (u 4194304)) (b 22 (b 28 (v c6_189) (v c6_156)) (b 28 (u 4194304) (v c6_157)))) (b 18 (b 22 (b 28 (v c6_436) (v c6_170)) (u 4194304)) (b 22 (b 28 (v c6_190) (v c6_171)) (b 28 (u 4194304) (v c6_172))))) (b 13 (u 128) (b 18 (b 22 (b 28 (v c6_437) (v c6_226)) (u 4194304)) (b 22 (b 28 (v c6_237) (v c6_227)) (b 28 (u 4194304) (v c6_228)))))) e) (by decide +kernel)

theorem c6_439 : Forces 6 ⟨965231388,71573634,32319615171⟩ :=
  certify 67108864 (b 27 (b 1 (b 7 (b 13 (b 18 (v c6_196) (b 22 (v c6_197) (v c6_198))) (b 18 (v c6_204) (b 22 (v c6_205) (v c6_206)))) (b 13 (u 128) (b 18 (v c6_241) (b 22 (v c6_252) (v c6_253))))) (b 7 (u 2) (b 13 (b 18 (v c6_421) (b 22 (v c6_422) (v c6_423))) (b 18 (v c6_431) (b 22 (v c6_434) (v c6_438)))))) e) (by decide +kernel)

theorem c6_440 : Forces 6 ⟨554451480,276963588,26185249158⟩ :=
  certify 260 (b 3 (u 16) (b 9 (u 8) e)) (by decide +kernel)

theorem c6_441 : Forces 6 ⟨554451456,276963600,26185249176⟩ :=
  certify 8527872 (b 14 (u 512) (b 18 (u 524288) (b 24 (u 262144) e))) (by decide +kernel)

theorem c6_442 : Forces 6 ⟨17563648,545415168,17997984512⟩ :=
  certify 16384 (b 19 (u 262144) e) (by decide +kernel)

theorem c6_443 : Forces 6 ⟨554434560,276979712,26185265920⟩ :=
  certify 16384 (b 19 (u 262144) e) (by decide +kernel)

theorem c6_444 : Forces 6 ⟨562823168,272785408,26178974464⟩ :=
  certify 4210688 (b 19 (u 262144) (b 23 (u 262144) e)) (by decide +kernel)

theorem c6_445 : Forces 6 ⟨562840064,272769296,26178957720⟩ :=
  certify 272 (b 9 (b 13 (b 17 (b 22 (b 28 (v c6_166) (v c6_167)) (b 28 (u 4194304) (v c6_168))) (u 131072)) (b 17 (u 8192) (b 22 (b 28 (v c6_442) (v c6_443)) (b 28 (u 4194304) (v c6_444))))) e) (by decide +kernel)

theorem c6_446 : Forces 6 ⟨562840088,272769284,26178957702⟩ :=
  certify 4 (b 3 (b 8 (u 16) (b 13 (b 17 (b 22 (b 28 (v c6_184) (v c6_153)) (b 28 (u 4194304) (v c6_154))) (u 131072)) (b 17 (b 22 (b 28 (v c6_185) (v c6_165)) (b 28 (u 4194304) (v c6_169))) (b 22 (b 28 (v c6_186) (v c6_441)) (b 28 (u 4194304) (v c6_445)))))) e) (by decide +kernel)

theorem c6_447 : Forces 6 ⟨803344,25305352,834875788⟩ :=
  certify 16777216 (b 19 (u 262144) e) (by decide +kernel)

theorem c6_448 : Forces 6 ⟨803600,25305224,834875596⟩ :=
  certify 8519680 (b 18 (b 3 (b 7 (b 13 (u 524288) (v c6_234)) (u 128)) (b 7 (b 13 (u 524288) (v c6_235)) (b 13 (u 128) (v c6_236)))) e) (by decide +kernel)

theorem c6_449 : Forces 6 ⟨803352,25305348,834875782⟩ :=
  certify 16777216 (b 19 (u 262144) e) (by decide +kernel)

theorem c6_450 : Forces 6 ⟨803608,25305220,834875590⟩ :=
  certify 16777216 (b 19 (u 262144) e) (by decide +kernel)

theorem c6_451 : Forces 6 ⟨554451736,276963460,26185248966⟩ :=
  certify 268435456 (b 29 (b 2 (b 7 (b 13 (v c6_242) (b 17 (v c6_243) (b 23 (u 131072) (v c6_447)))) (b 13 (u 128) (b 17 (v c6_244) (b 23 (u 131072) (v c6_448))))) (b 7 (b 13 (v c6_245) (b 17 (v c6_248) (b 23 (u 131072) (v c6_449)))) (b 13 (u 128) (b 17 (v c6_251) (b 23 (u 131072) (v c6_450)))))) e) (by decide +kernel)

theorem c6_452 : Forces 6 ⟨537395728,285491464,26198040972⟩ :=
  certify 256 (b 9 (u 16) e) (by decide +kernel)

theorem c6_453 : Forces 6 ⟨537412112,285483272,26198028684⟩ :=
  certify 8192 (b 14 (u 524288) e) (by decide +kernel)

theorem c6_454 : Forces 6 ⟨537412368,285483144,26198028492⟩ :=
  certify 8328 (b 4 (u 512) (b 8 (u 16) (b 14 (u 16) e))) (by decide +kernel)

theorem c6_455 : Forces 6 ⟨537395736,285491460,26198040966⟩ :=
  certify 260 (b 3 (u 16) (b 9 (u 8) e)) (by decide +kernel)

theorem c6_456 : Forces 6 ⟨537412120,285483268,26198028678⟩ :=
  certify 262144 (b 19 (b 2 (b 8 (u 16384) (b 13 (b 24 (u 536870912) (b 28 (u 16777216) (v c6_212))) (u 8192))) (b 8 (u 4) (b 13 (b 24 (u 536870912) (b 28 (u 16777216) (v c6_214))) (u 8192)))) e) (by decide +kernel)

theorem c6_457 : Forces 6 ⟨537412376,285483140,26198028486⟩ :=
  certify 262144 (b 19 (b 2 (b 7 (b 13 (b 24 (u 536870912) (b 28 (u 16777216) (v c6_212))) (u 8192)) (b 13 (u 128) (b 24 (u 536870912) (b 28 (u 16777216) (v c6_258))))) (b 7 (b 13 (b 24 (u 536870912) (b 28 (u 16777216) (v c6_214))) (u 8192)) (b 13 (u 128) (b 24 (u 536870912) (b 28 (u 16777216) (v c6_260)))))) e) (by decide +kernel)

theorem c6_458 : Forces 6 ⟨562840344,272769156,26178957510⟩ :=
  certify 4194304 (b 23 (b 2 (b 7 (b 13 (b 17 (b 28 (u 536870912) (v c6_452)) (u 131072)) (b 17 (b 28 (u 536870912) (v c6_453)) (u 131072))) (b 13 (u 128) (b 17 (b 28 (u 536870912) (v c6_454)) (u 131072)))) (b 7 (b 13 (b 17 (b 28 (u 536870912) (v c6_455)) (u 131072)) (b 17 (b 28 (u 536870912) (v c6_456)) (u 131072))) (b 13 (u 128) (b 17 (b 28 (u 536870912) (v c6_457)) (u 131072))))) e) (by decide +kernel)

theorem c6_459 : Forces 6 ⟨803612,25305218,834875587⟩ :=
  certify 16777216 (b 19 (u 262144) e) (by decide +kernel)

theorem c6_460 : Forces 6 ⟨554451740,276963458,26185248963⟩ :=
  certify 268435456 (b 29 (b 1 (b 7 (b 13 (v c6_245) (b 17 (v c6_248) (b 23 (u 131072) (v c6_449)))) (b 13 (u 128) (b 17 (v c6_251) (b 23 (u 131072) (v c6_450))))) (b 7 (u 2) (b 13 (v c6_432) (b 17 (v c6_433) (b 23 (u 131072) (v c6_459)))))) e) (by decide +kernel)

theorem c6_461 : Forces 6 ⟨537395740,285491586,26198045123⟩ :=
  certify 256 (b 3 (u 4) (b 9 (u 16) e)) (by decide +kernel)

theorem c6_462 : Forces 6 ⟨536887824,285745416,26198421900⟩ :=
  certify 256 (b 9 (u 16) e) (by decide +kernel)

theorem c6_463 : Forces 6 ⟨536888080,285745288,26198421708⟩ :=
  certify 532616 (b 4 (u 512) (b 8 (u 16) (b 14 (u 16) e))) (by decide +kernel)

theorem c6_464 : Forces 6 ⟨537412380,285483138,26198028483⟩ :=
  certify 2 (b 2 (b 7 (b 13 (b 18 (u 524288) (b 24 (u 262144) (b 28 (u 536870912) (v c6_452)))) (b 18 (b 24 (u 536870912) (b 28 (u 16777216) (v c6_462))) (b 24 (u 262144) (b 28 (u 536870912) (v c6_453))))) (b 13 (u 128) (b 18 (b 24 (u 536870912) (b 28 (u 16777216) (v c6_463))) (b 24 (u 262144) (b 28 (u 536870912) (v c6_454)))))) e) (by decide +kernel)

theorem c6_465 : Forces 6 ⟨562840348,272769154,26178957507⟩ :=
  certify 4194304 (b 23 (b 1 (b 7 (b 13 (b 17 (b 28 (u 536870912) (v c6_455)) (u 131072)) (b 17 (b 28 (u 536870912) (v c6_456)) (u 131072))) (b 13 (u 128) (b 17 (b 28 (u 536870912) (v c6_457)) (u 131072)))) (b 7 (u 2) (b 13 (b 17 (b 28 (u 536870912) (v c6_461)) (u 131072)) (b 17 (b 28 (u 536870912) (v c6_464)) (u 131072))))) e) (by decide +kernel)

theorem c6_466 : Forces 6 ⟨965493532,71442562,32319418563⟩ :=
  certify 67108864 (b 27 (b 1 (b 7 (b 13 (b 17 (b 22 (v c6_197) (v c6_198)) (u 131072)) (b 17 (b 22 (v c6_205) (v c6_206)) (b 22 (v c6_440) (v c6_446)))) (b 13 (u 128) (b 17 (b 22 (v c6_252) (v c6_253)) (b 22 (v c6_451) (v c6_458))))) (b 7 (u 2) (b 13 (b 17 (b 22 (v c6_422) (v c6_423)) (u 131072)) (b 17 (b 22 (v c6_434) (v c6_438)) (b 22 (v c6_460) (v c6_465)))))) e) (by decide +kernel)

theorem c6_467 : Forces 6 ⟨969687836,69345410,32316272835⟩ :=
  certify 67108864 (b 27 (b 1 (b 7 (b 13 (v c6_198) (b 17 (v c6_206) (v c6_446))) (b 13 (u 128) (b 17 (v c6_253) (v c6_458)))) (b 7 (u 2) (b 13 (v c6_423) (b 17 (v c6_438) (v c6_465))))) e) (by decide +kernel)

theorem c6_468 : Forces 6 ⟨1070351132,3285122,33289384131⟩ :=
  certify 1048576 (b 25 (b 1 (b 7 (b 13 (b 17 (v c6_199) (b 21 (u 131072) (v c6_203))) (b 17 (v c6_207) (b 21 (v c6_211) (v c6_221)))) (b 13 (u 128) (b 17 (v c6_254) (b 21 (v c6_257) (v c6_263))))) (b 7 (u 2) (b 13 (b 17 (v c6_424) (b 21 (u 131072) (v c6_430))) (b 17 (v c6_439) (b 21 (v c6_466) (v c6_467)))))) e) (by decide +kernel)

theorem c6_469 : Forces 6 ⟨1032323600,40124680,33327374732⟩ :=
  certify 256 (b 9 (u 16) e) (by decide +kernel)

theorem c6_470 : Forces 6 ⟨1065878032,7618824,33293853068⟩ :=
  certify 2097152 (b 26 (u 33554432) e) (by decide +kernel)

theorem c6_471 : Forces 6 ⟨889192960,178798864,33470374296⟩ :=
  certify 8912896 (b 24 (u 536870912) (b 28 (u 16777216) e)) (by decide +kernel)

theorem c6_472 : Forces 6 ⟨889717248,178536720,33469981080⟩ :=
  certify 8388608 (b 24 (u 524288) (b 28 (u 536870912) e)) (by decide +kernel)

theorem c6_473 : Forces 6 ⟨889192464,178782728,33470366476⟩ :=
  certify 8912896 (b 24 (u 536870912) (b 28 (u 16777216) e)) (by decide +kernel)

theorem c6_474 : Forces 6 ⟨889716752,178536968,33469981452⟩ :=
  certify 8388608 (b 24 (u 524288) (b 28 (u 536870912) e)) (by decide +kernel)

theorem c6_475 : Forces 6 ⟨889192976,178798856,33470374284⟩ :=
  certify 16640 (b 9 (u 16) e) (by decide +kernel)

theorem c6_476 : Forces 6 ⟨889717264,178536712,33469981068⟩ :=
  certify 256 (b 9 (u 16) e) (by decide +kernel)

theorem c6_477 : Forces 6 ⟨1036517904,36061448,33323184524⟩ :=
  certify 131072 (b 22 (b 3 (b 8 (u 16) (b 14 (u 16) (b 18 (b 21 (u 67108864) (b 25 (u 2097152) (v c6_471))) (b 21 (u 67108864) (b 25 (u 2097152) (v c6_472)))))) (b 8 (b 14 (b 18 (b 21 (u 67108864) (b 25 (u 2097152) (v c6_473))) (u 262144)) (b 18 (u 16384) (b 21 (u 67108864) (b 25 (u 2097152) (v c6_474))))) (b 14 (u 256) (b 18 (b 21 (u 67108864) (b 25 (u 2097152) (v c6_475))) (b 21 (u 67108864) (b 25 (u 2097152) (v c6_476))))))) e) (by decide +kernel)

theorem c6_478 : Forces 6 ⟨855638528,211304720,33503895960⟩ :=
  certify 143130624 (b 24 (u 536870912) (b 28 (u 16777216) e)) (by decide +kernel)

theorem c6_479 : Forces 6 ⟨922747392,146293008,33436852632⟩ :=
  certify 2097152 (b 26 (u 33554432) e) (by decide +kernel)

theorem c6_480 : Forces 6 ⟨856162816,211042576,33503502744⟩ :=
  certify 142606336 (b 24 (u 524288) (b 28 (u 536870912) e)) (by decide +kernel)

theorem c6_481 : Forces 6 ⟨923271680,146030864,33436459416⟩ :=
  certify 2097152 (b 26 (u 33554432) e) (by decide +kernel)

theorem c6_482 : Forces 6 ⟨856162320,211042824,33503503116⟩ :=
  certify 142606336 (b 24 (u 524288) (b 28 (u 536870912) e)) (by decide +kernel)

theorem c6_483 : Forces 6 ⟨923271184,146031112,33436459788⟩ :=
  certify 2097152 (b 26 (u 33554432) e) (by decide +kernel)

theorem c6_484 : Forces 6 ⟨1070072336,3555592,33289662860⟩ :=
  certify 131072 (b 22 (b 3 (b 8 (u 16) (b 14 (u 16) (b 18 (b 20 (b 21 (u 33554432) (v c6_471)) (b 21 (v c6_478) (v c6_479))) (b 20 (b 21 (u 33554432) (v c6_472)) (b 21 (v c6_480) (v c6_481)))))) (b 8 (b 14 (b 18 (b 20 (b 21 (u 33554432) (v c6_473)) (b 21 (v c6_306) (v c6_309))) (u 262144)) (b 18 (u 16384) (b 20 (b 21 (u 33554432) (v c6_474)) (b 21 (v c6_482) (v c6_483))))) (b 14 (u 256) (b 18 (b 20 (b 21 (u 33554432) (v c6_475)) (b 21 (v c6_266) (v c6_268))) (b 20 (b 21 (u 33554432) (v c6_476)) (b 21 (v c6_302) (v c6_303))))))) e) (by decide +kernel)

theorem c6_485 : Forces 6 ⟨1067975184,5587208,33291757964⟩ :=
  certify 256 (b 9 (u 16) e) (by decide +kernel)

theorem c6_486 : Forces 6 ⟨1072169488,1523976,33287567756⟩ :=
  certify 131072 (b 22 (b 3 (b 8 (u 16) (b 14 (u 16) (b 16 (b 18 (b 20 (v c6_471) (v c6_479)) (b 20 (v c6_472) (v c6_481))) (u 65536)))) (b 8 (b 14 (b 16 (b 18 (b 20 (v c6_473) (v c6_309)) (u 262144)) (u 65536)) (b 16 (b 18 (u 16384) (b 20 (v c6_474) (v c6_483))) (u 65536))) (b 14 (u 256) (b 16 (b 18 (b 20 (v c6_475) (v c6_268)) (b 20 (v c6_476) (v c6_303))) (u 65536))))) e) (by decide +kernel)

theorem c6_487 : Forces 6 ⟨1032339984,40116488,33327362444⟩ :=
  certify 256 (b 9 (u 16) e) (by decide +kernel)

theorem c6_488 : Forces 6 ⟨1065894416,7610632,33293840780⟩ :=
  certify 2097152 (b 26 (u 33554432) e) (by decide +kernel)

theorem c6_489 : Forces 6 ⟨1036796432,35791112,33322905996⟩ :=
  certify 256 (b 9 (u 16) e) (by decide +kernel)

theorem c6_490 : Forces 6 ⟨965214720,71581968,32319627672⟩ :=
  certify 67108864 (b 27 (b 4 (u 512) (b 8 (u 16) (b 14 (u 16) (b 18 (v c6_152) (b 22 (v c6_153) (v c6_154)))))) e) (by decide +kernel)

theorem c6_491 : Forces 6 ⟨969409024,69615888,32316551576⟩ :=
  certify 2228224 (b 22 (b 4 (u 512) (b 8 (u 16) (b 14 (u 16) (b 18 (v c6_159) (v c6_160))))) e) (by decide +kernel)

theorem c6_492 : Forces 6 ⟨553664512,277357056,26185839376⟩ :=
  certify 268435456 (b 29 (u 16777216) e) (by decide +kernel)

theorem c6_493 : Forces 6 ⟨554188800,277094912,26185446160⟩ :=
  certify 8388608 (b 24 (u 536870912) e) (by decide +kernel)

theorem c6_494 : Forces 6 ⟨562577408,272900608,26179154704⟩ :=
  certify 272891904 (b 19 (u 16384) (b 23 (u 16777216) (b 29 (u 8388608) e))) (by decide +kernel)

theorem c6_495 : Forces 6 ⟨965231104,71573776,32319615384⟩ :=
  certify 67108864 (b 27 (b 4 (b 8 (b 13 (u 512) (b 18 (v c6_492) (b 22 (v c6_493) (v c6_494)))) (u 256)) (b 8 (u 16) (b 13 (b 18 (v c6_152) (b 22 (v c6_153) (v c6_154))) (b 18 (v c6_164) (b 22 (v c6_165) (v c6_169)))))) e) (by decide +kernel)

theorem c6_496 : Forces 6 ⟨822099968,143139328,30279480080⟩ :=
  certify 142606336 (b 24 (u 536870912) (b 28 (u 16777216) e)) (by decide +kernel)

theorem c6_497 : Forces 6 ⟨956317696,80224768,32328528656⟩ :=
  certify 8388608 (b 24 (u 536870912) (b 28 (u 16777216) e)) (by decide +kernel)

theorem c6_498 : Forces 6 ⟨965493248,71442704,32319418776⟩ :=
  certify 131072 (b 18 (b 4 (b 8 (b 13 (u 512) (b 22 (v c6_496) (b 26 (u 4194304) (v c6_497)))) (u 256)) (b 8 (u 16) (b 13 (b 22 (v c6_159) (b 26 (u 4194304) (v c6_174))) (b 22 (v c6_175) (b 26 (u 4194304) (v c6_176)))))) e) (by decide +kernel)

theorem c6_499 : Forces 6 ⟨553648128,277348352,26185842688⟩ :=
  certify 8912896 (b 24 (u 536870912) e) (by decide +kernel)

theorem c6_500 : Forces 6 ⟨822083584,143130624,30279483392⟩ :=
  certify 143130624 (b 24 (u 536870912) (b 28 (u 16777216) e)) (by decide +kernel)

theorem c6_501 : Forces 6 ⟨822624256,142877184,30279086864⟩ :=
  certify 8704 (b 14 (b 18 (b 23 (u 524288) (b 27 (v c6_499) (v c6_500))) (u 262144)) e) (by decide +kernel)

theorem c6_502 : Forces 6 ⟨822886400,142746112,30278890256⟩ :=
  certify 134217728 (b 28 (b 9 (b 13 (b 17 (b 23 (u 536870912) (v c6_166)) (u 131072)) (b 17 (u 8192) (b 23 (u 8192) (v c6_442)))) (b 13 (u 512) (b 17 (b 23 (u 536870912) (v c6_182)) (b 23 (u 131072) (v c6_183))))) e) (by decide +kernel)

theorem c6_503 : Forces 6 ⟨969687552,69345552,32316273048⟩ :=
  certify 2097152 (b 22 (b 4 (b 8 (b 13 (u 512) (b 17 (v c6_501) (v c6_502))) (u 256)) (b 8 (u 16) (b 13 (v c6_160) (b 17 (v c6_181) (v c6_187))))) e) (by decide +kernel)

theorem c6_504 : Forces 6 ⟨1070350864,3285256,33289384332⟩ :=
  certify 1048576 (b 25 (b 3 (b 8 (u 16) (b 13 (b 17 (v c6_490) (b 21 (u 131072) (v c6_491))) (b 17 (v c6_495) (b 21 (v c6_498) (v c6_503))))) (b 8 (b 13 (b 17 (v c6_135) (b 21 (u 131072) (v c6_138))) (b 17 (v c6_142) (b 21 (v c6_145) (v c6_151)))) (b 13 (b 17 (v c6_158) (b 21 (u 131072) (v c6_163))) (b 17 (v c6_173) (b 21 (v c6_180) (v c6_193)))))) e) (by decide +kernel)

theorem c6_505 : Forces 6 ⟨1067991568,5579016,33291745676⟩ :=
  certify 256 (b 9 (u 16) e) (by decide +kernel)

theorem c6_506 : Forces 6 ⟨1072448016,1253640,33287289228⟩ :=
  certify 256 (b 9 (u 16) e) (by decide +kernel)

theorem c6_507 : Forces 6 ⟨1032340240,40116360,33327362252⟩ :=
  certify 8328 (b 4 (u 512) (b 8 (u 16) (b 14 (u 16) e))) (by decide +kernel)

theorem c6_508 : Forces 6 ⟨1065894672,7610504,33293840588⟩ :=
  certify 2097152 (b 26 (u 33554432) e) (by decide +kernel)

theorem c6_509 : Forces 6 ⟨805306880,159400208,30296269208⟩ :=
  certify 142606336 (b 28 (u 536870912) e) (by decide +kernel)

theorem c6_510 : Forces 6 ⟨1023410688,48775440,33336287640⟩ :=
  certify 35651584 (b 26 (b 4 (u 512) (b 8 (u 16) (b 14 (u 16) (b 19 (b 22 (b 23 (u 134217728) (v c6_509)) (u 4194304)) (b 22 (b 23 (u 524288) (v c6_159)) (u 4194304)))))) e) (by decide +kernel)

theorem c6_511 : Forces 6 ⟨889209344,178790672,33470362008⟩ :=
  certify 272 (b 9 (u 16384) e) (by decide +kernel)

theorem c6_512 : Forces 6 ⟨1023427072,48767248,33336275352⟩ :=
  certify 35651584 (b 26 (b 4 (b 8 (b 13 (u 512) (b 19 (u 512) (b 22 (b 23 (u 134217728) (v c6_496)) (u 4194304)))) (u 256)) (b 8 (u 16) (b 13 (b 19 (b 22 (b 23 (u 134217728) (v c6_509)) (u 4194304)) (b 22 (b 23 (u 524288) (v c6_159)) (u 4194304))) (b 19 (u 8192) (b 22 (b 23 (u 134217728) (v c6_175)) (u 4194304)))))) e) (by decide +kernel)

theorem c6_513 : Forces 6 ⟨805306384,159384072,30296261388⟩ :=
  certify 142606336 (b 28 (u 536870912) e) (by decide +kernel)

theorem c6_514 : Forces 6 ⟨1023410704,48775432,33336287628⟩ :=
  certify 35651584 (b 26 (b 3 (b 8 (u 16) (b 14 (u 16) (b 19 (b 22 (b 23 (u 134217728) (v c6_509)) (u 4194304)) (b 22 (b 23 (u 524288) (v c6_159)) (u 4194304))))) (b 8 (b 14 (b 19 (b 22 (b 23 (u 134217728) (v c6_513)) (u 4194304)) (b 22 (b 23 (u 524288) (v c6_136)) (u 4194304))) (u 16384)) (b 14 (u 256) (b 19 (b 22 (b 23 (u 134217728) (v c6_213)) (u 4194304)) (b 22 (b 23 (u 524288) (v c6_161)) (u 4194304)))))) e) (by decide +kernel)

theorem c6_515 : Forces 6 ⟨889209360,178790664,33470361996⟩ :=
  certify 256 (b 9 (u 16) e) (by decide +kernel)

theorem c6_516 : Forces 6 ⟨1023427088,48767240,33336275340⟩ :=
  certify 35651584 (b 26 (b 3 (b 8 (u 16) (b 13 (b 19 (b 22 (b 23 (u 134217728) (v c6_509)) (u 4194304)) (b 22 (b 23 (u 524288) (v c6_159)) (u 4194304))) (b 19 (u 8192) (b 22 (b 23 (u 134217728) (v c6_175)) (u 4194304))))) (b 8 (b 13 (u 16384) (b 19 (u 8192) (b 22 (b 23 (u 134217728) (v c6_143)) (u 4194304)))) (b 13 (b 19 (b 22 (b 23 (u 134217728) (v c6_213)) (u 4194304)) (b 22 (b 23 (u 524288) (v c6_161)) (u 4194304))) (b 19 (u 8192) (b 22 (b 23 (u 134217728) (v c6_178)) (u 4194304)))))) e) (by decide +kernel)

theorem c6_517 : Forces 6 ⟨889209616,178790536,33470361804⟩ :=
  certify 8388608 (b 24 (u 536870912) (b 28 (u 16777216) e)) (by decide +kernel)

theorem c6_518 : Forces 6 ⟨1023427344,48767112,33336275148⟩ :=
  certify 35651584 (b 26 (b 3 (b 7 (b 13 (b 19 (b 22 (b 23 (u 134217728) (v c6_509)) (u 4194304)) (b 22 (b 23 (u 524288) (v c6_159)) (u 4194304))) (b 19 (u 8192) (b 22 (b 23 (u 134217728) (v c6_175)) (u 4194304)))) (u 128)) (b 7 (b 13 (b 19 (b 22 (b 23 (u 134217728) (v c6_213)) (u 4194304)) (b 22 (b 23 (u 524288) (v c6_161)) (u 4194304))) (b 19 (u 8192) (b 22 (b 23 (u 134217728) (v c6_178)) (u 4194304)))) (b 13 (u 128) (b 19 (b 22 (b 23 (u 134217728) (v c6_259)) (u 4194304)) (b 22 (b 23 (u 134217728) (v c6_230)) (u 4194304)))))) e) (by decide +kernel)

theorem c6_519 : Forces 6 ⟨889733632,178528528,33469968792⟩ :=
  certify 8192 (b 14 (u 512) e) (by decide +kernel)

theorem c6_520 : Forces 6 ⟨889733648,178528520,33469968780⟩ :=
  certify 8192 (b 14 (b 3 (u 16) (b 8 (b 18 (b 21 (u 67108864) (b 23 (u 524288) (b 25 (u 2097152) (b 27 (u 2097152) (v c6_473))))) (u 262144)) (u 256))) e) (by decide +kernel)

theorem c6_521 : Forces 6 ⟨889733904,178528392,33469968588⟩ :=
  certify 8388608 (b 24 (u 536870912) (b 28 (u 536870912) e)) (by decide +kernel)

theorem c6_522 : Forces 6 ⟨1036796688,35790984,33322905804⟩ :=
  certify 131072 (b 18 (b 3 (b 7 (b 13 (b 21 (b 22 (u 67108864) (v c6_174)) (b 22 (b 25 (u 2097152) (v c6_471)) (b 25 (u 2097152) (v c6_510)))) (b 21 (b 22 (u 67108864) (v c6_176)) (b 22 (b 25 (u 2097152) (v c6_511)) (b 25 (u 2097152) (v c6_512))))) (u 128)) (b 7 (b 13 (b 21 (b 22 (u 67108864) (v c6_177)) (b 22 (b 25 (u 2097152) (v c6_475)) (b 25 (u 2097152) (v c6_514)))) (b 21 (b 22 (u 67108864) (v c6_179)) (b 22 (b 25 (u 2097152) (v c6_515)) (b 25 (u 2097152) (v c6_516))))) (b 13 (u 128) (b 21 (b 22 (u 67108864) (v c6_231)) (b 22 (b 25 (u 2097152) (v c6_517)) (b 25 (u 2097152) (v c6_518))))))) (b 22 (b 3 (b 7 (b 13 (b 21 (u 67108864) (b 25 (u 2097152) (v c6_472))) (b 21 (u 67108864) (b 25 (u 2097152) (v c6_519)))) (u 128)) (b 7 (b 13 (b 21 (u 67108864) (b 25 (u 2097152) (v c6_476))) (b 21 (u 67108864) (b 25 (u 2097152) (v c6_520)))) (b 13 (u 128) (b 21 (u 67108864) (b 25 (u 2097152) (v c6_521)))))) e)) (by decide +kernel)

theorem c6_523 : Forces 6 ⟨1070351120,3285128,33289384140⟩ :=
  certify 1048576 (b 25 (b 3 (b 7 (b 13 (b 17 (v c6_490) (b 21 (u 131072) (v c6_491))) (b 17 (v c6_495) (b 21 (v c6_498) (v c6_503)))) (u 128)) (b 7 (b 13 (b 17 (v c6_158) (b 21 (u 131072) (v c6_163))) (b 17 (v c6_173) (b 21 (v c6_180) (v c6_193)))) (b 13 (u 128) (b 17 (v c6_229) (b 21 (v c6_232) (v c6_240)))))) e) (by decide +kernel)

theorem c6_524 : Forces 6 ⟨1067991824,5578888,33291745484⟩ :=
  certify 1114112 (b 21 (b 3 (b 7 (b 13 (b 18 (b 22 (u 67108864) (v c6_174)) (b 22 (u 67108864) (v c6_490))) (b 18 (b 22 (u 67108864) (v c6_176)) (b 22 (u 67108864) (v c6_495)))) (u 128)) (b 7 (b 13 (b 18 (b 22 (u 67108864) (v c6_177)) (b 22 (u 67108864) (v c6_158))) (b 18 (b 22 (u 67108864) (v c6_179)) (b 22 (u 67108864) (v c6_173)))) (b 13 (u 128) (b 18 (b 22 (u 67108864) (v c6_231)) (b 22 (u 67108864) (v c6_229)))))) (b 25 (u 2097152) e)) (by decide +kernel)

theorem c6_525 : Forces 6 ⟨1072448272,1253512,33287289036⟩ :=
  certify 1114112 (b 21 (b 3 (b 7 (b 13 (v c6_490) (b 17 (v c6_495) (v c6_498))) (u 128)) (b 7 (b 13 (v c6_158) (b 17 (v c6_173) (v c6_180))) (b 13 (u 128) (b 17 (v c6_229) (v c6_232))))) (b 25 (b 3 (b 7 (b 13 (b 17 (u 2097152) (v c6_491)) (b 17 (u 2097152) (v c6_503))) (u 128)) (b 7 (b 13 (b 17 (u 2097152) (v c6_163)) (b 17 (u 2097152) (v c6_193))) (b 13 (u 128) (b 17 (u 2097152) (v c6_240))))) e)) (by decide +kernel)

theorem c6_526 : Forces 6 ⟨1072448284,1253506,33287289027⟩ :=
  certify 2 (b 2 (b 7 (b 13 (b 16 (b 17 (b 20 (v c6_469) (v c6_470)) (b 20 (v c6_477) (v c6_484))) (b 17 (b 20 (u 65536) (v c6_485)) (b 20 (u 65536) (v c6_486)))) (b 16 (b 17 (b 20 (v c6_487) (v c6_488)) (b 20 (v c6_489) (v c6_504))) (b 17 (b 20 (u 65536) (v c6_505)) (b 20 (u 65536) (v c6_506))))) (b 13 (u 128) (b 16 (b 17 (b 20 (v c6_507) (v c6_508)) (b 20 (v c6_522) (v c6_523))) (b 17 (b 20 (u 65536) (v c6_524)) (b 20 (u 65536) (v c6_525)))))) e) (by decide +kernel)

theorem c6_527 : Forces 6 ⟨998769168,72630536,33360896396⟩ :=
  certify 256 (b 9 (u 16) e) (by decide +kernel)

theorem c6_528 : Forces 6 ⟨1066926608,6603016,33292805516⟩ :=
  certify 256 (b 9 (u 16) e) (by decide +kernel)

theorem c6_529 : Forces 6 ⟨923795968,145277200,33435805080⟩ :=
  certify 8912896 (b 24 (u 536870912) (b 28 (u 16777216) e)) (by decide +kernel)

theorem c6_530 : Forces 6 ⟨924320256,145015056,33435411864⟩ :=
  certify 2129920 (b 20 (u 33554432) (b 26 (u 1048576) e)) (by decide +kernel)

theorem c6_531 : Forces 6 ⟨924319760,145015304,33435412236⟩ :=
  certify 2129920 (b 20 (u 33554432) (b 26 (u 1048576) e)) (by decide +kernel)

theorem c6_532 : Forces 6 ⟨1071120912,2539784,33288615308⟩ :=
  certify 131072 (b 22 (b 3 (b 8 (u 16) (b 14 (u 16) (b 15 (b 18 (b 21 (v c6_478) (v c6_479)) (b 21 (v c6_480) (v c6_481))) (b 18 (b 21 (u 32768) (v c6_529)) (b 21 (u 32768) (v c6_530)))))) (b 8 (b 14 (b 15 (b 18 (b 21 (v c6_306) (v c6_309)) (u 262144)) (b 18 (b 21 (u 32768) (v c6_311)) (u 262144))) (b 15 (b 18 (u 16384) (b 21 (v c6_482) (v c6_483))) (b 18 (u 16384) (b 21 (u 32768) (v c6_531))))) (b 14 (u 256) (b 15 (b 18 (b 21 (v c6_266) (v c6_268)) (b 21 (v c6_302) (v c6_303))) (b 18 (b 21 (u 32768) (v c6_270)) (b 21 (u 32768) (v c6_304))))))) e) (by decide +kernel)

theorem c6_533 : Forces 6 ⟨998785552,72622344,33360884108⟩ :=
  certify 256 (b 9 (u 16) e) (by decide +kernel)

theorem c6_534 : Forces 6 ⟨989856256,81281296,33369809304⟩ :=
  certify 8912896 (b 24 (u 536870912) (b 28 (u 16777216) e)) (by decide +kernel)

theorem c6_535 : Forces 6 ⟨855654912,211296528,33503883672⟩ :=
  certify 272 (b 9 (u 16384) e) (by decide +kernel)

theorem c6_536 : Forces 6 ⟨989872640,81273104,33369797016⟩ :=
  certify 272 (b 9 (u 16384) e) (by decide +kernel)

theorem c6_537 : Forces 6 ⟨855654416,211296776,33503884044⟩ :=
  certify 142606336 (b 24 (u 536870912) (b 28 (u 16777216) e)) (by decide +kernel)

theorem c6_538 : Forces 6 ⟨989872144,81273352,33369797388⟩ :=
  certify 8388608 (b 24 (u 536870912) (b 28 (u 16777216) e)) (by decide +kernel)

theorem c6_539 : Forces 6 ⟨999047696,72491272,33360687500⟩ :=
  certify 131072 (b 18 (b 3 (b 8 (u 16) (b 13 (b 20 (u 33554432) (b 22 (b 26 (u 1048576) (v c6_478)) (b 26 (u 1048576) (v c6_534)))) (b 20 (u 33554432) (b 22 (b 26 (u 1048576) (v c6_535)) (b 26 (u 1048576) (v c6_536)))))) (b 8 (b 13 (u 16384) (b 20 (u 33554432) (b 22 (b 26 (u 1048576) (v c6_537)) (b 26 (u 1048576) (v c6_538))))) (b 13 (b 20 (u 33554432) (b 22 (b 26 (u 1048576) (v c6_266)) (b 26 (u 1048576) (v c6_267)))) (b 20 (u 33554432) (b 22 (b 26 (u 1048576) (v c6_272)) (b 26 (u 1048576) (v c6_273))))))) e) (by decide +kernel)

theorem c6_540 : Forces 6 ⟨1066942992,6594824,33292793228⟩ :=
  certify 256 (b 9 (u 16) e) (by decide +kernel)

theorem c6_541 : Forces 6 ⟨1071399440,2269448,33288336780⟩ :=
  certify 256 (b 9 (u 16) e) (by decide +kernel)

theorem c6_542 : Forces 6 ⟨998785808,72622216,33360883916⟩ :=
  certify 8328 (b 4 (u 512) (b 8 (u 16) (b 14 (u 16) e))) (by decide +kernel)

theorem c6_543 : Forces 6 ⟨999047952,72491144,33360687308⟩ :=
  certify 131072 (b 18 (b 3 (b 7 (b 13 (b 20 (u 33554432) (b 22 (b 26 (u 1048576) (v c6_478)) (b 26 (u 1048576) (v c6_534)))) (b 20 (u 33554432) (b 22 (b 26 (u 1048576) (v c6_535)) (b 26 (u 1048576) (v c6_536))))) (u 128)) (b 7 (b 13 (b 20 (u 33554432) (b 22 (b 26 (u 1048576) (v c6_266)) (b 26 (u 1048576) (v c6_267)))) (b 20 (u 33554432) (b 22 (b 26 (u 1048576) (v c6_272)) (b 26 (u 1048576) (v c6_273))))) (b 13 (u 128) (b 20 (u 33554432) (b 22 (b 26 (u 1048576) (v c6_278)) (b 26 (u 1048576) (v c6_279))))))) e) (by decide +kernel)

theorem c6_544 : Forces 6 ⟨1066943248,6594696,33292793036⟩ :=
  certify 2129920 (b 20 (u 33554432) (b 26 (u 1048576) e)) (by decide +kernel)

theorem c6_545 : Forces 6 ⟨1056965120,16269584,33302765976⟩ :=
  certify 2097152 (b 26 (u 33554432) e) (by decide +kernel)

theorem c6_546 : Forces 6 ⟨1058013696,15253776,33301718424⟩ :=
  certify 8912896 (b 24 (u 536870912) (b 28 (u 16777216) e)) (by decide +kernel)

theorem c6_547 : Forces 6 ⟨922763776,146284816,33436840344⟩ :=
  certify 272 (b 9 (u 16384) e) (by decide +kernel)

theorem c6_548 : Forces 6 ⟨1056981504,16261392,33302753688⟩ :=
  certify 272 (b 9 (u 16384) e) (by decide +kernel)

theorem c6_549 : Forces 6 ⟨923812352,145269008,33435792792⟩ :=
  certify 272 (b 9 (u 16384) e) (by decide +kernel)

theorem c6_550 : Forces 6 ⟨1058030080,15245584,33301706136⟩ :=
  certify 272 (b 9 (u 16384) e) (by decide +kernel)

theorem c6_551 : Forces 6 ⟨856179200,211034384,33503490456⟩ :=
  certify 8192 (b 14 (u 512) e) (by decide +kernel)

theorem c6_552 : Forces 6 ⟨923288064,146022672,33436447128⟩ :=
  certify 2097152 (b 26 (u 33554432) e) (by decide +kernel)

theorem c6_553 : Forces 6 ⟨924336640,145006864,33435399576⟩ :=
  certify 8192 (b 14 (u 512) e) (by decide +kernel)

theorem c6_554 : Forces 6 ⟨1071399696,2269320,33288336588⟩ :=
  certify 131072 (b 18 (b 3 (b 7 (b 13 (b 15 (b 21 (b 22 (v c6_478) (v c6_534)) (b 22 (v c6_479) (v c6_545))) (b 21 (u 32768) (b 22 (v c6_529) (v c6_546)))) (b 15 (b 21 (b 22 (v c6_535) (v c6_536)) (b 22 (v c6_547) (v c6_548))) (b 21 (u 32768) (b 22 (v c6_549) (v c6_550))))) (u 128)) (b 7 (b 13 (b 15 (b 21 (b 22 (v c6_266) (v c6_267)) (b 22 (v c6_268) (v c6_269))) (b 21 (u 32768) (b 22 (v c6_270) (v c6_271)))) (b 15 (b 21 (b 22 (v c6_272) (v c6_273)) (b 22 (v c6_274) (v c6_275))) (b 21 (u 32768) (b 22 (v c6_276) (v c6_277))))) (b 13 (u 128) (b 15 (b 21 (b 22 (v c6_278) (v c6_279)) (b 22 (v c6_280) (v c6_281))) (b 21 (u 32768) (b 22 (v c6_282) (v c6_283))))))) (b 22 (b 3 (b 7 (b 13 (b 15 (b 21 (v c6_480) (v c6_481)) (b 21 (u 32768) (v c6_530))) (b 15 (b 21 (v c6_551) (v c6_552)) (b 21 (u 32768) (v c6_553)))) (u 128)) (b 7 (b 13 (b 15 (b 21 (v c6_302) (v c6_303)) (b 21 (u 32768) (v c6_304))) (b 15 (b 21 (v c6_307) (v c6_308)) (b 21 (u 32768) (v c6_312)))) (b 13 (u 128) (b 15 (b 21 (v c6_313) (v c6_314)) (b 21 (u 32768) (v c6_315)))))) e)) (by decide +kernel)

theorem c6_555 : Forces 6 ⟨1071399708,2269314,33288336579⟩ :=
  certify 2 (b 2 (b 7 (b 13 (b 15 (b 17 (b 21 (v c6_527) (v c6_470)) (b 21 (u 131072) (v c6_484))) (b 17 (b 21 (u 32768) (v c6_528)) (b 21 (u 32768) (v c6_532)))) (b 15 (b 17 (b 21 (v c6_533) (v c6_488)) (b 21 (v c6_539) (v c6_504))) (b 17 (b 21 (u 32768) (v c6_540)) (b 21 (u 32768) (v c6_541))))) (b 13 (u 128) (b 15 (b 17 (b 21 (v c6_542) (v c6_508)) (b 21 (v c6_543) (v c6_523))) (b 17 (b 21 (u 32768) (v c6_544)) (b 21 (u 32768) (v c6_554)))))) e) (by decide +kernel)

theorem c6_556 : Forces 6 ⟨1069023760,4571400,33290710412⟩ :=
  certify 256 (b 9 (u 16) e) (by decide +kernel)

theorem c6_557 : Forces 6 ⟨1073218064,508168,33286520204⟩ :=
  certify 131072 (b 22 (b 3 (b 8 (u 16) (b 14 (u 16) (b 15 (b 16 (b 18 (v c6_479) (v c6_481)) (u 65536)) (b 16 (b 18 (v c6_529) (v c6_530)) (u 65536))))) (b 8 (b 14 (b 15 (v c6_309) (v c6_311)) (b 15 (b 16 (b 18 (u 16384) (v c6_483)) (u 65536)) (b 16 (b 18 (u 16384) (v c6_531)) (u 65536)))) (b 14 (u 256) (b 15 (b 16 (b 18 (v c6_268) (v c6_303)) (u 65536)) (b 16 (b 18 (v c6_270) (v c6_304)) (u 65536)))))) e) (by decide +kernel)

theorem c6_558 : Forces 6 ⟨1069040144,4563208,33290698124⟩ :=
  certify 256 (b 9 (u 16) e) (by decide +kernel)

theorem c6_559 : Forces 6 ⟨1073496592,237832,33286241676⟩ :=
  certify 256 (b 9 (u 16) e) (by decide +kernel)

theorem c6_560 : Forces 6 ⟨1069040400,4563080,33290697932⟩ :=
  certify 8328 (b 4 (u 512) (b 8 (u 16) (b 14 (u 16) e))) (by decide +kernel)

theorem c6_561 : Forces 6 ⟨1059062272,14237968,33300670872⟩ :=
  certify 8912896 (b 24 (u 536870912) (b 28 (u 16777216) e)) (by decide +kernel)

theorem c6_562 : Forces 6 ⟨369099264,682639632,33990500760⟩ :=
  certify 2097152 (b 26 (u 33554432) e) (by decide +kernel)

theorem c6_563 : Forces 6 ⟨503316992,552616208,33856414104⟩ :=
  certify 4194304 (b 27 (u 268435456) e) (by decide +kernel)

theorem c6_564 : Forces 6 ⟨505414144,550584592,33854319000⟩ :=
  certify 5308416 (b 21 (u 67108864) (b 25 (u 2097152) (b 27 (u 2097152) e))) (by decide +kernel)

theorem c6_565 : Forces 6 ⟨370147840,681623824,33989453208⟩ :=
  certify 2129920 (b 20 (u 33554432) (b 26 (u 1048576) e)) (by decide +kernel)

theorem c6_566 : Forces 6 ⟨504365568,551600400,33855366552⟩ :=
  certify 545259520 (b 28 (b 4 (u 512) (b 8 (u 16) (b 14 (u 16) (b 15 (b 21 (u 134217728) (v c6_375)) (b 21 (u 32768) (v c6_376)))))) e) (by decide +kernel)

theorem c6_567 : Forces 6 ⟨506462720,549568784,33853271448⟩ :=
  certify 545259520 (b 28 (b 4 (u 512) (b 8 (u 16) (b 14 (u 16) (b 15 (b 16 (v c6_375) (b 22 (u 65536) (v c6_380))) (b 16 (v c6_376) (b 22 (u 65536) (v c6_381))))))) e) (by decide +kernel)

theorem c6_568 : Forces 6 ⟨1060110848,13222160,33299623320⟩ :=
  certify 524288 (b 24 (b 4 (u 512) (b 8 (u 16) (b 14 (u 16) (b 15 (b 16 (b 22 (b 23 (u 268435456) (v c6_562)) (b 23 (u 536870912) (v c6_563))) (b 22 (u 65536) (b 23 (u 536870912) (v c6_564)))) (b 16 (b 22 (b 23 (u 268435456) (v c6_565)) (b 23 (u 536870912) (v c6_566))) (b 22 (u 65536) (b 23 (u 536870912) (v c6_567)))))))) e) (by decide +kernel)

theorem c6_569 : Forces 6 ⟨1059078656,14229776,33300658584⟩ :=
  certify 272 (b 9 (u 16384) e) (by decide +kernel)

theorem c6_570 : Forces 6 ⟨1060127232,13213968,33299611032⟩ :=
  certify 272 (b 9 (u 16384) e) (by decide +kernel)

theorem c6_571 : Forces 6 ⟨1073496848,237704,33286241484⟩ :=
  certify 131072 (b 18 (b 3 (b 7 (b 13 (b 15 (b 16 (b 22 (v c6_479) (v c6_545)) (b 22 (u 65536) (v c6_561))) (b 16 (b 22 (v c6_529) (v c6_546)) (b 22 (u 65536) (v c6_568)))) (b 15 (b 16 (b 22 (v c6_547) (v c6_548)) (b 22 (u 65536) (v c6_569))) (b 16 (b 22 (v c6_549) (v c6_550)) (b 22 (u 65536) (v c6_570))))) (u 128)) (b 7 (b 13 (b 15 (b 16 (b 22 (v c6_268) (v c6_269)) (b 22 (u 65536) (v c6_354))) (b 16 (b 22 (v c6_270) (v c6_271)) (b 22 (u 65536) (v c6_355)))) (b 15 (b 16 (b 22 (v c6_274) (v c6_275)) (b 22 (u 65536) (v c6_356))) (b 16 (b 22 (v c6_276) (v c6_277)) (b 22 (u 65536) (v c6_357))))) (b 13 (u 128) (b 15 (b 16 (b 22 (v c6_280) (v c6_281)) (b 22 (u 65536) (v c6_358))) (b 16 (b 22 (v c6_282) (v c6_283)) (b 22 (u 65536) (v c6_359))))))) (b 22 (b 3 (b 7 (b 13 (b 15 (v c6_481) (v c6_530)) (b 15 (v c6_552) (v c6_553))) (u 128)) (b 7 (b 13 (b 15 (v c6_303) (v c6_304)) (b 15 (v c6_308) (v c6_312))) (b 13 (u 128) (b 15 (v c6_314) (v c6_315))))) e)) (by decide +kernel)

theorem c6_572 : Forces 6 ⟨1073496860,237698,33286241475⟩ :=
  certify 2 (b 2 (b 7 (b 13 (b 15 (b 16 (b 17 (v c6_470) (v c6_484)) (b 17 (v c6_485) (v c6_486))) (b 16 (b 17 (v c6_528) (v c6_532)) (b 17 (v c6_556) (v c6_557)))) (b 15 (b 16 (b 17 (v c6_488) (v c6_504)) (b 17 (v c6_505) (v c6_506))) (b 16 (b 17 (v c6_540) (v c6_541)) (b 17 (v c6_558) (v c6_559))))) (b 13 (u 128) (b 15 (b 16 (b 17 (v c6_508) (v c6_523)) (b 17 (v c6_524) (v c6_525))) (b 16 (b 17 (v c6_544) (v c6_554)) (b 17 (v c6_560) (v c6_571)))))) e) (by decide +kernel)

theorem c6_573 : Forces 6 ⟨540672,17048064,562443024⟩ :=
  certify 17039360 (b 19 (u 16384) e) (by decide +kernel)

theorem c6_574 : Forces 6 ⟨548864,17044224,562437016⟩ :=
  certify 512 (b 14 (u 8192) e) (by decide +kernel)

theorem c6_575 : Forces 6 ⟨541184,17047824,562442648⟩ :=
  certify 8192 (b 14 (u 512) e) (by decide +kernel)

theorem c6_576 : Forces 6 ⟨549376,17043728,562436504⟩ :=
  certify 17043728 (b 9 (u 16384) (b 13 (u 512) (b 19 (u 512) e))) (by decide +kernel)

theorem c6_577 : Forces 6 ⟨554197504,277090576,26185439640⟩ :=
  certify 268435456 (b 29 (b 4 (b 8 (b 12 (b 18 (u 16777216) (v c6_573)) (u 4096)) (b 12 (u 256) (b 18 (u 256) (v c6_574)))) (b 8 (u 16) (b 12 (b 18 (u 16777216) (v c6_575)) (b 18 (u 4096) (v c6_576))))) e) (by decide +kernel)

theorem c6_578 : Forces 6 ⟨562586112,272896272,26179148184⟩ :=
  certify 4368 (b 9 (b 13 (b 18 (u 16384) (b 22 (b 28 (v c6_166) (v c6_167)) (b 28 (u 4194304) (v c6_168)))) (u 8192)) (b 13 (u 512) e)) (by decide +kernel)

theorem c6_579 : Forces 6 ⟨540688,17048072,562443020⟩ :=
  certify 17039360 (b 19 (u 16384) e) (by decide +kernel)

theorem c6_580 : Forces 6 ⟨549392,17043720,562436492⟩ :=
  certify 17043712 (b 9 (u 16) (b 13 (u 16384) (b 19 (u 8192) e))) (by decide +kernel)

theorem c6_581 : Forces 6 ⟨554197520,277090568,26185439628⟩ :=
  certify 268435456 (b 29 (b 3 (b 8 (u 16) (b 12 (b 18 (u 16777216) (v c6_575)) (b 18 (u 4096) (v c6_576)))) (b 8 (b 12 (b 18 (u 16777216) (v c6_579)) (u 4096)) (b 12 (b 18 (u 16777216) (v c6_243)) (b 18 (u 4096) (v c6_580))))) e) (by decide +kernel)

theorem c6_582 : Forces 6 ⟨562586128,272896264,26179148172⟩ :=
  certify 272629760 (b 23 (b 3 (b 8 (u 16) (b 12 (b 18 (u 16777216) (v c6_575)) (b 18 (u 4096) (v c6_576)))) (b 8 (b 12 (b 18 (u 16777216) (v c6_579)) (u 4096)) (b 12 (b 18 (u 16777216) (v c6_243)) (b 18 (u 4096) (v c6_580))))) (b 29 (u 8388608) e)) (by decide +kernel)

theorem c6_583 : Forces 6 ⟨965239312,71569672,32319609228⟩ :=
  certify 67108864 (b 27 (b 3 (b 8 (u 16) (b 12 (b 18 (v c6_164) (b 22 (v c6_165) (v c6_169))) (b 18 (u 4096) (b 22 (v c6_577) (v c6_578))))) (b 8 (b 12 (b 18 (v c6_139) (b 22 (v c6_140) (v c6_141))) (u 4096)) (b 12 (b 18 (v c6_170) (b 22 (v c6_171) (v c6_172))) (b 18 (u 4096) (b 22 (v c6_581) (v c6_582)))))) e) (by decide +kernel)

theorem c6_584 : Forces 6 ⟨965501456,71438600,32319412620⟩ :=
  certify 131072 (b 18 (b 3 (b 8 (u 16) (b 12 (b 22 (v c6_175) (b 26 (u 4194304) (v c6_176))) (u 4096))) (b 8 (b 12 (b 22 (v c6_143) (b 26 (u 4194304) (v c6_144))) (u 4096)) (b 12 (b 22 (v c6_178) (b 26 (u 4194304) (v c6_179))) (u 4096)))) e) (by decide +kernel)

theorem c6_585 : Forces 6 ⟨562036736,273416192,26179690496⟩ :=
  certify 524288 (b 24 (u 8388608) e) (by decide +kernel)

theorem c6_586 : Forces 6 ⟨830472192,139198464,30273331200⟩ :=
  certify 134742016 (b 24 (u 8388608) (b 28 (u 8388608) e)) (by decide +kernel)

theorem c6_587 : Forces 6 ⟨831012864,138682880,30272795408⟩ :=
  certify 8704 (b 14 (b 18 (b 22 (b 27 (v c6_499) (v c6_500)) (u 4194304)) (b 22 (u 262144) (b 27 (v c6_585) (v c6_586)))) e) (by decide +kernel)

theorem c6_588 : Forces 6 ⟨965230592,71574016,32319615760⟩ :=
  certify 67108864 (b 27 (b 9 (b 13 (b 18 (u 16384) (b 22 (v c6_167) (v c6_168))) (u 8192)) (b 13 (u 512) (b 18 (v c6_492) (b 22 (v c6_493) (v c6_494))))) e) (by decide +kernel)

theorem c6_589 : Forces 6 ⟨831275008,138551808,30272598800⟩ :=
  certify 134217728 (b 28 (b 9 (b 13 (v c6_166) (b 17 (u 8192) (v c6_442))) (b 13 (u 512) (b 17 (v c6_182) (v c6_183)))) e) (by decide +kernel)

theorem c6_590 : Forces 6 ⟨965492736,71442944,32319419152⟩ :=
  certify 131072 (b 18 (b 9 (u 16384) (b 13 (u 512) (b 22 (v c6_496) (b 26 (u 4194304) (v c6_497))))) e) (by decide +kernel)

theorem c6_591 : Forces 6 ⟨822607872,142884864,30279098880⟩ :=
  certify 142606336 (b 24 (u 524288) (b 28 (u 536870912) e)) (by decide +kernel)

theorem c6_592 : Forces 6 ⟨822870016,142761984,30278906624⟩ :=
  certify 139264 (b 18 (b 14 (b 23 (u 524288) (b 27 (v c6_499) (v c6_500))) (u 16384)) e) (by decide +kernel)

theorem c6_593 : Forces 6 ⟨554450944,276963840,26185249552⟩ :=
  certify 8528384 (b 14 (u 524288) (b 18 (u 16384) (b 24 (u 16384) e))) (by decide +kernel)

theorem c6_594 : Forces 6 ⟨835469312,136454656,30269453072⟩ :=
  certify 2097152 (b 22 (b 9 (b 13 (b 17 (b 27 (v c6_167) (v c6_591)) (u 131072)) (b 17 (u 8192) (b 27 (v c6_443) (v c6_592)))) (b 13 (u 512) (b 17 (b 27 (v c6_493) (v c6_501)) (b 27 (v c6_593) (v c6_502))))) e) (by decide +kernel)

theorem c6_595 : Forces 6 ⟨969687040,69345792,32316273424⟩ :=
  certify 2097152 (b 22 (b 9 (b 13 (v c6_591) (b 17 (u 8192) (v c6_592))) (b 13 (u 512) (b 17 (v c6_501) (v c6_502)))) e) (by decide +kernel)

theorem c6_596 : Forces 6 ⟨831021056,138679040,30272789400⟩ :=
  certify 512 (b 14 (u 8192) e) (by decide +kernel)

theorem c6_597 : Forces 6 ⟨965238784,71570176,32319609752⟩ :=
  certify 512 (b 14 (u 8192) e) (by decide +kernel)

theorem c6_598 : Forces 6 ⟨17309696,545542400,17998175112⟩ :=
  certify 545259520 (b 24 (u 524288) e) (by decide +kernel)

theorem c6_599 : Forces 6 ⟨17571840,545411328,17997978504⟩ :=
  certify 131072 (b 18 (u 8192) e) (by decide +kernel)

theorem c6_600 : Forces 6 ⟨17326080,545526528,17998158744⟩ :=
  certify 512 (b 14 (u 8192) e) (by decide +kernel)

theorem c6_601 : Forces 6 ⟨17588224,545395456,17997962136⟩ :=
  certify 131584 (b 14 (u 8192) (b 18 (u 8192) e)) (by decide +kernel)

theorem c6_602 : Forces 6 ⟨831283200,138547968,30272592792⟩ :=
  certify 134217728 (b 28 (b 8 (b 9 (b 12 (b 17 (u 8192) (v c6_442)) (u 4096)) (b 12 (b 17 (v c6_182) (v c6_183)) (u 4096))) (b 9 (b 12 (u 256) (b 17 (v c6_598) (v c6_599))) (b 12 (u 256) (b 17 (v c6_600) (v c6_601))))) e) (by decide +kernel)

theorem c6_603 : Forces 6 ⟨965500928,71439104,32319413144⟩ :=
  certify 131072 (b 18 (b 8 (b 9 (u 8192) (b 12 (b 22 (v c6_496) (b 26 (u 4194304) (v c6_497))) (u 4096))) (u 256)) e) (by decide +kernel)

theorem c6_604 : Forces 6 ⟨554180608,277106944,26185456520⟩ :=
  certify 8388608 (b 24 (u 524288) e) (by decide +kernel)

theorem c6_605 : Forces 6 ⟨822616064,142889216,30279097224⟩ :=
  certify 134217728 (b 28 (b 8 (u 8192) (b 12 (u 256) (b 14 (u 256) (b 18 (u 256) (b 23 (u 536870912) (v c6_598)))))) e) (by decide +kernel)

theorem c6_606 : Forces 6 ⟨554442752,276975872,26185259912⟩ :=
  certify 131072 (b 18 (u 8192) e) (by decide +kernel)

theorem c6_607 : Forces 6 ⟨822878208,142758144,30278900616⟩ :=
  certify 131072 (b 18 (u 8192) e) (by decide +kernel)

theorem c6_608 : Forces 6 ⟨554196992,277091072,26185440152⟩ :=
  certify 8388608 (b 24 (u 536870912) e) (by decide +kernel)

theorem c6_609 : Forces 6 ⟨822632448,142873344,30279080856⟩ :=
  certify 512 (b 14 (u 8192) e) (by decide +kernel)

theorem c6_610 : Forces 6 ⟨554459136,276960000,26185243544⟩ :=
  certify 131584 (b 14 (u 8192) (b 18 (u 8192) e)) (by decide +kernel)

theorem c6_611 : Forces 6 ⟨822894592,142742272,30278884248⟩ :=
  certify 134217728 (b 28 (b 8 (b 9 (b 12 (b 17 (u 8192) (b 23 (u 8192) (v c6_442))) (u 4096)) (b 12 (b 17 (b 23 (u 536870912) (v c6_182)) (b 23 (u 131072) (v c6_183))) (u 4096))) (b 9 (b 12 (u 256) (b 17 (b 23 (u 536870912) (v c6_598)) (b 23 (u 131072) (v c6_599)))) (b 12 (u 256) (b 17 (b 23 (u 536870912) (v c6_600)) (b 23 (u 131072) (v c6_601)))))) e) (by decide +kernel)

theorem c6_612 : Forces 6 ⟨835477504,136450816,30269447064⟩ :=
  certify 2097152 (b 22 (b 8 (b 9 (b 12 (b 17 (u 8192) (b 27 (v c6_443) (v c6_592))) (u 4096)) (b 12 (b 17 (b 27 (v c6_493) (v c6_501)) (b 27 (v c6_593) (v c6_502))) (u 4096))) (b 9 (b 12 (u 256) (b 17 (b 27 (v c6_604) (v c6_605)) (b 27 (v c6_606) (v c6_607)))) (b 12 (u 256) (b 17 (b 27 (v c6_608) (v c6_609)) (b 27 (v c6_610) (v c6_611)))))) e) (by decide +kernel)

theorem c6_613 : Forces 6 ⟨969695232,69341952,32316267416⟩ :=
  certify 2097152 (b 22 (b 8 (b 9 (b 12 (b 17 (u 8192) (v c6_592)) (u 4096)) (b 12 (b 17 (v c6_501) (v c6_502)) (u 4096))) (b 9 (b 12 (u 256) (b 17 (v c6_605) (v c6_607))) (b 12 (u 256) (b 17 (v c6_609) (v c6_611))))) e) (by decide +kernel)

theorem c6_614 : Forces 6 ⟨969695760,69341448,32316266892⟩ :=
  certify 8 (b 4 (b 8 (b 12 (b 17 (b 21 (b 26 (v c6_587) (v c6_588)) (u 2097152)) (b 21 (b 26 (v c6_589) (v c6_590)) (b 26 (v c6_594) (v c6_595)))) (u 4096)) (b 12 (u 256) (b 17 (b 21 (b 26 (v c6_596) (v c6_597)) (u 2097152)) (b 21 (b 26 (v c6_602) (v c6_603)) (b 26 (v c6_612) (v c6_613)))))) e) (by decide +kernel)

theorem c6_615 : Forces 6 ⟨25088,790800,26089880⟩ :=
  certify 524288 (b 14 (u 512) e) (by decide +kernel)

theorem c6_616 : Forces 6 ⟨549400,17043716,562436486⟩ :=
  certify 4 (b 3 (b 8 (u 16) (b 12 (b 18 (v c6_234) (b 24 (u 262144) (v c6_575))) (b 18 (u 4096) (b 24 (v c6_615) (v c6_576))))) e) (by decide +kernel)

theorem c6_617 : Forces 6 ⟨554197528,277090564,26185439622⟩ :=
  certify 268435456 (b 29 (b 2 (b 8 (b 12 (b 18 (u 16777216) (v c6_579)) (u 4096)) (b 12 (b 18 (u 16777216) (v c6_243)) (b 18 (u 4096) (v c6_580)))) (b 8 (u 4) (b 12 (b 18 (u 16777216) (v c6_248)) (b 18 (u 4096) (v c6_616))))) e) (by decide +kernel)

theorem c6_618 : Forces 6 ⟨16777752,545800452,17998569862⟩ :=
  certify 16644 (b 3 (u 16) (b 9 (u 8) e)) (by decide +kernel)

theorem c6_619 : Forces 6 ⟨562586136,272896260,26179148166⟩ :=
  certify 4096 (b 13 (b 2 (b 8 (b 18 (u 16384) (b 22 (b 28 (v c6_147) (v c6_133)) (b 28 (u 4194304) (v c6_134)))) (b 18 (b 22 (b 28 (v c6_435) (v c6_155)) (u 4194304)) (b 22 (b 28 (v c6_189) (v c6_156)) (b 28 (u 4194304) (v c6_157))))) (b 8 (u 4) (b 18 (b 22 (b 28 (v c6_618) (v c6_196)) (u 4194304)) (b 22 (b 28 (v c6_217) (v c6_197)) (b 28 (u 4194304) (v c6_198)))))) e) (by decide +kernel)

theorem c6_620 : Forces 6 ⟨965239320,71569668,32319609222⟩ :=
  certify 67108864 (b 27 (b 2 (b 8 (b 12 (b 18 (v c6_139) (b 22 (v c6_140) (v c6_141))) (u 4096)) (b 12 (b 18 (v c6_170) (b 22 (v c6_171) (v c6_172))) (b 18 (u 4096) (b 22 (v c6_581) (v c6_582))))) (b 8 (u 4) (b 12 (b 18 (v c6_204) (b 22 (v c6_205) (v c6_206))) (b 18 (u 4096) (b 22 (v c6_617) (v c6_619)))))) e) (by decide +kernel)

theorem c6_621 : Forces 6 ⟨965501464,71438596,32319412614⟩ :=
  certify 131072 (b 18 (b 2 (b 8 (b 12 (b 22 (v c6_143) (b 26 (u 4194304) (v c6_144))) (u 4096)) (b 12 (b 22 (v c6_178) (b 26 (u 4194304) (v c6_179))) (u 4096))) (b 8 (u 4) (b 12 (b 22 (v c6_209) (b 26 (u 4194304) (v c6_210))) (u 4096)))) e) (by decide +kernel)

theorem c6_622 : Forces 6 ⟨822632976,142872840,30279080332⟩ :=
  certify 142606336 (b 24 (u 536870912) (b 28 (u 536870912) e)) (by decide +kernel)

theorem c6_623 : Forces 6 ⟨536887808,285745424,26198421912⟩ :=
  certify 532480 (b 14 (u 512) e) (by decide +kernel)

theorem c6_624 : Forces 6 ⟨537412096,285483280,26198028696⟩ :=
  certify 8192 (b 14 (u 512) e) (by decide +kernel)

theorem c6_625 : Forces 6 ⟨537420288,285479184,26198022552⟩ :=
  certify 266512 (b 9 (u 16384) (b 13 (u 512) (b 19 (u 512) e))) (by decide +kernel)

theorem c6_626 : Forces 6 ⟨822632960,142872848,30279080344⟩ :=
  certify 142606336 (b 24 (u 536870912) (b 28 (u 536870912) e)) (by decide +kernel)

theorem c6_627 : Forces 6 ⟨822632984,142872836,30279080326⟩ :=
  certify 4 (b 3 (b 8 (u 16) (b 12 (b 18 (b 23 (v c6_623) (b 27 (v c6_164) (v c6_175))) (b 23 (v c6_624) (b 27 (v c6_165) (v c6_181)))) (b 18 (u 4096) (b 23 (v c6_625) (b 27 (v c6_577) (v c6_626)))))) e) (by decide +kernel)

theorem c6_628 : Forces 6 ⟨969695768,69341444,32316266886⟩ :=
  certify 2228224 (b 18 (b 2 (b 8 (b 12 (b 22 (v c6_143) (b 26 (u 4194304) (v c6_144))) (u 4096)) (b 12 (b 22 (v c6_178) (b 26 (u 4194304) (v c6_179))) (u 4096))) (b 8 (u 4) (b 12 (b 22 (v c6_209) (b 26 (u 4194304) (v c6_210))) (u 4096)))) (b 22 (b 2 (b 8 (v c6_146) (b 12 (v c6_188) (v c6_622))) (b 8 (u 4) (b 12 (v c6_216) (v c6_627)))) e)) (by decide +kernel)

theorem c6_629 : Forces 6 ⟨1070359064,3281156,33289378182⟩ :=
  certify 1048576 (b 25 (b 2 (b 8 (b 12 (b 17 (v c6_142) (b 21 (v c6_145) (v c6_151))) (u 4096)) (b 12 (b 17 (v c6_173) (b 21 (v c6_180) (v c6_193))) (b 17 (v c6_583) (b 21 (v c6_584) (v c6_614))))) (b 8 (u 4) (b 12 (b 17 (v c6_207) (b 21 (v c6_211) (v c6_221))) (b 17 (v c6_620) (b 21 (v c6_621) (v c6_628)))))) e) (by decide +kernel)

theorem c6_630 : Forces 6 ⟨838860816,227541512,33520665356⟩ :=
  certify 142606336 (b 28 (u 536870912) e) (by decide +kernel)

theorem c6_631 : Forces 6 ⟨973078544,97518088,33386578700⟩ :=
  certify 8388608 (b 28 (u 134217728) e) (by decide +kernel)

theorem c6_632 : Forces 6 ⟨981467152,89391624,33378198284⟩ :=
  certify 21233664 (b 23 (u 268435456) (b 27 (u 8388608) (b 29 (u 8388608) e))) (by decide +kernel)

theorem c6_633 : Forces 6 ⟨998768656,72630792,33360896780⟩ :=
  certify 16384 (b 19 (b 3 (u 16) (b 9 (u 8) (b 18 (b 20 (u 33554432) (b 22 (b 26 (u 1048576) (v c6_630)) (b 26 (u 1048576) (v c6_631)))) (b 20 (u 33554432) (b 22 (u 262144) (b 26 (u 1048576) (v c6_632))))))) e) (by decide +kernel)

theorem c6_634 : Forces 6 ⟨1065877520,7619080,33293853452⟩ :=
  certify 2097152 (b 26 (u 33554432) e) (by decide +kernel)

theorem c6_635 : Forces 6 ⟨1070071824,3555848,33289663244⟩ :=
  certify 131072 (b 22 (b 3 (u 16) (b 9 (u 8) (b 14 (b 18 (b 20 (b 21 (u 33554432) (v c6_473)) (b 21 (v c6_306) (v c6_309))) (u 262144)) (b 18 (u 16384) (b 20 (b 21 (u 33554432) (v c6_474)) (b 21 (v c6_482) (v c6_483))))))) e) (by decide +kernel)

theorem c6_636 : Forces 6 ⟨1023410192,48759304,33336279820⟩ :=
  certify 35651584 (b 26 (b 3 (u 16) (b 9 (u 8) (b 19 (b 22 (b 23 (u 134217728) (v c6_513)) (u 4194304)) (b 22 (b 23 (u 524288) (v c6_136)) (u 4194304))))) e) (by decide +kernel)

theorem c6_637 : Forces 6 ⟨813694992,155451912,30290109196⟩ :=
  certify 134217728 (b 28 (u 8388608) e) (by decide +kernel)

theorem c6_638 : Forces 6 ⟨830472208,139198984,30273331980⟩ :=
  certify 134742016 (b 24 (u 8388608) (b 28 (u 8388608) e)) (by decide +kernel)

theorem c6_639 : Forces 6 ⟨1031798800,40632840,33327899404⟩ :=
  certify 35651584 (b 26 (b 3 (u 16) (b 9 (u 8) (b 18 (b 19 (v c6_513) (v c6_136)) (b 19 (b 22 (u 262144) (v c6_637)) (b 22 (u 262144) (v c6_638)))))) e) (by decide +kernel)

theorem c6_640 : Forces 6 ⟨939524112,96469512,32345309964⟩ :=
  certify 8388608 (b 28 (u 134217728) e) (by decide +kernel)

theorem c6_641 : Forces 6 ⟨872415248,195035656,33487143692⟩ :=
  certify 16777216 (b 29 (u 268435456) e) (by decide +kernel)

theorem c6_642 : Forces 6 ⟨1006632976,65012232,33353057036⟩ :=
  certify 8388608 (b 28 (u 536870912) e) (by decide +kernel)

theorem c6_643 : Forces 6 ⟨947912720,88343048,32336929548⟩ :=
  certify 88342528 (b 23 (u 268435456) (b 27 (u 8388608) (b 29 (u 8388608) e))) (by decide +kernel)

theorem c6_644 : Forces 6 ⟨1015021584,56885768,33344676620⟩ :=
  certify 21233664 (b 23 (u 268435456) (b 27 (u 8388608) (b 29 (u 8388608) e))) (by decide +kernel)

theorem c6_645 : Forces 6 ⟨1032323088,40124936,33327375116⟩ :=
  certify 16384 (b 19 (b 3 (u 16) (b 9 (u 8) (b 18 (b 21 (b 22 (u 67108864) (v c6_640)) (b 22 (b 25 (u 2097152) (v c6_641)) (b 25 (u 2097152) (v c6_642)))) (b 21 (b 22 (u 262144) (v c6_643)) (b 22 (u 262144) (b 25 (u 2097152) (v c6_644))))))) e) (by decide +kernel)

theorem c6_646 : Forces 6 ⟨1066926096,6603272,33292805900⟩ :=
  certify 32768 (b 20 (b 3 (u 16) (b 9 (u 8) (b 14 (b 18 (b 21 (u 33554432) (b 22 (v c6_473) (v c6_636))) (b 21 (u 33554432) (b 22 (u 262144) (v c6_639)))) (b 18 (u 16384) (b 21 (u 33554432) (b 22 (v c6_474) (v c6_645))))))) e) (by decide +kernel)

theorem c6_647 : Forces 6 ⟨1071120400,2540040,33288615692⟩ :=
  certify 131072 (b 22 (b 3 (u 16) (b 9 (u 8) (b 14 (b 15 (b 18 (b 21 (v c6_306) (v c6_309)) (u 262144)) (b 18 (b 21 (u 32768) (v c6_311)) (u 262144))) (b 15 (b 18 (u 16384) (b 21 (v c6_482) (v c6_483))) (b 18 (u 16384) (b 21 (u 32768) (v c6_531))))))) e) (by decide +kernel)

theorem c6_648 : Forces 6 ⟨998769176,72630532,33360896390⟩ :=
  certify 260 (b 3 (u 16) (b 9 (u 8) e)) (by decide +kernel)

theorem c6_649 : Forces 6 ⟨1065878040,7618820,33293853062⟩ :=
  certify 2097152 (b 26 (u 33554432) e) (by decide +kernel)

theorem c6_650 : Forces 6 ⟨889192472,178782980,33470374790⟩ :=
  certify 260 (b 3 (u 16) e) (by decide +kernel)

theorem c6_651 : Forces 6 ⟨855638040,211288836,33503896454⟩ :=
  certify 260 (b 3 (u 16) e) (by decide +kernel)

theorem c6_652 : Forces 6 ⟨922746904,146277124,33436853126⟩ :=
  certify 260 (b 3 (u 16) e) (by decide +kernel)

theorem c6_653 : Forces 6 ⟨889192984,178798852,33470374278⟩ :=
  certify 16644 (b 3 (u 16) (b 9 (u 8) e)) (by decide +kernel)

theorem c6_654 : Forces 6 ⟨889717272,178536708,33469981062⟩ :=
  certify 260 (b 3 (u 16) (b 9 (u 8) e)) (by decide +kernel)

theorem c6_655 : Forces 6 ⟨1070072344,3555588,33289662854⟩ :=
  certify 131072 (b 22 (b 2 (b 8 (b 14 (b 18 (b 20 (b 21 (u 33554432) (v c6_473)) (b 21 (v c6_306) (v c6_309))) (u 262144)) (b 18 (u 16384) (b 20 (b 21 (u 33554432) (v c6_474)) (b 21 (v c6_482) (v c6_483))))) (b 14 (u 256) (b 18 (b 20 (b 21 (u 33554432) (v c6_475)) (b 21 (v c6_266) (v c6_268))) (b 20 (b 21 (u 33554432) (v c6_476)) (b 21 (v c6_302) (v c6_303)))))) (b 8 (u 4) (b 14 (b 18 (b 20 (b 21 (u 33554432) (v c6_650)) (b 21 (v c6_651) (v c6_652))) (u 262144)) (b 18 (b 20 (b 21 (u 33554432) (v c6_653)) (b 21 (v c6_284) (v c6_286))) (b 20 (b 21 (u 33554432) (v c6_654)) (b 21 (v c6_316) (v c6_317))))))) e) (by decide +kernel)

theorem c6_656 : Forces 6 ⟨805306376,159383828,30296253334⟩ :=
  certify 142606336 (b 28 (u 536870912) e) (by decide +kernel)

theorem c6_657 : Forces 6 ⟨822083592,143130900,30279492502⟩ :=
  certify 143130624 (b 24 (u 536870912) (b 28 (u 16777216) e)) (by decide +kernel)

theorem c6_658 : Forces 6 ⟨805306392,159384324,30296269702⟩ :=
  certify 142606336 (b 28 (u 536870912) e) (by decide +kernel)

theorem c6_659 : Forces 6 ⟨1023410200,48759556,33336288134⟩ :=
  certify 35651584 (b 26 (b 2 (b 8 (b 9 (u 8) (b 19 (b 22 (b 23 (u 134217728) (v c6_513)) (u 4194304)) (b 22 (b 23 (u 524288) (v c6_136)) (u 4194304)))) (u 256)) (b 8 (u 4) (b 9 (b 19 (b 22 (b 23 (u 134217728) (v c6_656)) (u 4194304)) (b 22 (b 23 (u 524288) (v c6_657)) (u 4194304))) (b 19 (b 22 (b 23 (u 134217728) (v c6_658)) (u 4194304)) (b 22 (b 23 (u 524288) (v c6_200)) (u 4194304)))))) e) (by decide +kernel)

theorem c6_660 : Forces 6 ⟨813694984,155451668,30290092950⟩ :=
  certify 134217728 (b 28 (u 8388608) e) (by decide +kernel)

theorem c6_661 : Forces 6 ⟨830472200,139198740,30273332118⟩ :=
  certify 134742016 (b 24 (u 8388608) (b 28 (u 8388608) e)) (by decide +kernel)

theorem c6_662 : Forces 6 ⟨813695000,155452164,30290109318⟩ :=
  certify 260 (b 3 (u 16) e) (by decide +kernel)

theorem c6_663 : Forces 6 ⟨830472216,139199236,30273332102⟩ :=
  certify 260 (b 3 (u 16) e) (by decide +kernel)

theorem c6_664 : Forces 6 ⟨1031798808,40633092,33327899526⟩ :=
  certify 35651584 (b 26 (b 2 (b 8 (b 9 (u 8) (b 18 (b 19 (v c6_513) (v c6_136)) (b 19 (b 22 (u 262144) (v c6_637)) (b 22 (u 262144) (v c6_638))))) (u 256)) (b 8 (u 4) (b 9 (b 18 (b 19 (v c6_656) (v c6_657)) (b 19 (b 22 (u 262144) (v c6_660)) (b 22 (u 262144) (v c6_661)))) (b 18 (b 19 (v c6_658) (v c6_200)) (b 19 (b 22 (u 262144) (v c6_662)) (b 22 (u 262144) (v c6_663))))))) e) (by decide +kernel)

theorem c6_665 : Forces 6 ⟨1023410712,48775428,33336287622⟩ :=
  certify 35651584 (b 26 (b 2 (b 8 (b 14 (b 19 (b 22 (b 23 (u 134217728) (v c6_513)) (u 4194304)) (b 22 (b 23 (u 524288) (v c6_136)) (u 4194304))) (u 16384)) (b 14 (u 256) (b 19 (b 22 (b 23 (u 134217728) (v c6_213)) (u 4194304)) (b 22 (b 23 (u 524288) (v c6_161)) (u 4194304))))) (b 8 (u 4) (b 14 (b 19 (b 22 (b 23 (u 134217728) (v c6_658)) (u 4194304)) (b 22 (b 23 (u 524288) (v c6_200)) (u 4194304))) (b 19 (b 22 (b 23 (u 134217728) (v c6_215)) (u 4194304)) (b 22 (b 23 (u 524288) (v c6_201)) (u 4194304)))))) e) (by decide +kernel)

theorem c6_666 : Forces 6 ⟨1032323608,40124676,33327374726⟩ :=
  certify 260 (b 3 (u 16) (b 9 (u 8) e)) (by decide +kernel)

theorem c6_667 : Forces 6 ⟨1066926616,6603012,33292805510⟩ :=
  certify 32768 (b 20 (b 2 (b 8 (b 14 (b 18 (b 21 (u 33554432) (b 22 (v c6_473) (v c6_636))) (b 21 (u 33554432) (b 22 (u 262144) (v c6_639)))) (b 18 (u 16384) (b 21 (u 33554432) (b 22 (v c6_474) (v c6_645))))) (b 14 (u 256) (b 18 (b 21 (u 33554432) (b 22 (v c6_475) (v c6_514))) (b 21 (u 33554432) (b 22 (v c6_476) (v c6_469)))))) (b 8 (u 4) (b 14 (b 18 (b 21 (u 33554432) (b 22 (v c6_650) (v c6_659))) (b 21 (u 33554432) (b 22 (u 262144) (v c6_664)))) (b 18 (b 21 (u 33554432) (b 22 (v c6_653) (v c6_665))) (b 21 (u 33554432) (b 22 (v c6_654) (v c6_666))))))) e) (by decide +kernel)

theorem c6_668 : Forces 6 ⟨923795480,145261316,33435805574⟩ :=
  certify 260 (b 3 (u 16) e) (by decide +kernel)

theorem c6_669 : Forces 6 ⟨1071120920,2539780,33288615302⟩ :=
  certify 131072 (b 22 (b 2 (b 8 (b 14 (b 15 (b 18 (b 21 (v c6_306) (v c6_309)) (u 262144)) (b 18 (b 21 (u 32768) (v c6_311)) (u 262144))) (b 15 (b 18 (u 16384) (b 21 (v c6_482) (v c6_483))) (b 18 (u 16384) (b 21 (u 32768) (v c6_531))))) (b 14 (u 256) (b 15 (b 18 (b 21 (v c6_266) (v c6_268)) (b 21 (v c6_302) (v c6_303))) (b 18 (b 21 (u 32768) (v c6_270)) (b 21 (u 32768) (v c6_304)))))) (b 8 (u 4) (b 14 (b 15 (b 18 (b 21 (v c6_651) (v c6_652)) (u 262144)) (b 18 (b 21 (u 32768) (v c6_668)) (u 262144))) (b 15 (b 18 (b 21 (v c6_284) (v c6_286)) (b 21 (v c6_316) (v c6_317))) (b 18 (b 21 (u 32768) (v c6_288)) (b 21 (u 32768) (v c6_318))))))) e) (by decide +kernel)

theorem c6_670 : Forces 6 ⟨1071407640,2265348,33288330630⟩ :=
  certify 4096 (b 13 (b 2 (b 8 (b 15 (b 17 (b 21 (v c6_633) (v c6_634)) (b 21 (u 131072) (v c6_635))) (b 17 (b 21 (u 32768) (v c6_646)) (b 21 (u 32768) (v c6_647)))) (b 15 (b 17 (b 21 (v c6_527) (v c6_470)) (b 21 (u 131072) (v c6_484))) (b 17 (b 21 (u 32768) (v c6_528)) (b 21 (u 32768) (v c6_532))))) (b 8 (u 4) (b 15 (b 17 (b 21 (v c6_648) (v c6_649)) (b 21 (u 131072) (v c6_655))) (b 17 (b 21 (u 32768) (v c6_667)) (b 21 (u 32768) (v c6_669)))))) e) (by decide +kernel)

theorem c6_671 : Forces 6 ⟨831012880,138682888,30272795404⟩ :=
  certify 8192 (b 14 (b 3 (u 16) (b 9 (u 8) (b 18 (b 22 (b 27 (v c6_131) (v c6_136)) (u 4194304)) (b 22 (u 262144) (b 27 (v c6_132) (v c6_638)))))) e) (by decide +kernel)

theorem c6_672 : Forces 6 ⟨965239568,71569544,32319609036⟩ :=
  certify 128 (b 8 (b 3 (u 16) (b 12 (b 18 (b 22 (v c6_143) (b 26 (u 4194304) (v c6_144))) (b 22 (v c6_146) (b 26 (v c6_671) (v c6_142)))) (u 4096))) e) (by decide +kernel)

theorem c6_673 : Forces 6 ⟨965501712,71438472,32319412428⟩ :=
  certify 131072 (b 18 (b 3 (b 7 (b 12 (b 22 (v c6_175) (b 26 (u 4194304) (v c6_176))) (u 4096)) (u 128)) (b 7 (b 12 (b 22 (v c6_178) (b 26 (u 4194304) (v c6_179))) (u 4096)) (b 12 (b 22 (v c6_230) (b 26 (u 4194304) (v c6_231))) (u 4096)))) e) (by decide +kernel)

theorem c6_674 : Forces 6 ⟨831275024,138551816,30272598796⟩ :=
  certify 134217728 (b 28 (b 3 (u 16) (b 9 (u 8) (b 13 (v c6_147) (b 17 (v c6_148) (v c6_149))))) e) (by decide +kernel)

theorem c6_675 : Forces 6 ⟨554450960,276963848,26185249548⟩ :=
  certify 8527872 (b 14 (u 524288) (b 18 (u 16384) (b 24 (u 16384) e))) (by decide +kernel)

theorem c6_676 : Forces 6 ⟨835469328,136454664,30269453068⟩ :=
  certify 2097152 (b 22 (b 3 (u 16) (b 9 (u 8) (b 13 (b 17 (b 27 (v c6_133) (v c6_137)) (u 131072)) (b 17 (b 27 (v c6_140) (v c6_146)) (b 27 (v c6_675) (v c6_150)))))) e) (by decide +kernel)

theorem c6_677 : Forces 6 ⟨969696016,69341320,32316266700⟩ :=
  certify 128 (b 8 (b 3 (u 16) (b 12 (b 17 (b 21 (b 26 (v c6_671) (v c6_142)) (u 2097152)) (b 21 (b 26 (v c6_674) (v c6_145)) (b 26 (v c6_676) (v c6_151)))) (u 4096))) e) (by decide +kernel)

theorem c6_678 : Forces 6 ⟨830997008,138690824,30272807308⟩ :=
  certify 256 (b 9 (u 16) e) (by decide +kernel)

theorem c6_679 : Forces 6 ⟨830997016,138690820,30272807302⟩ :=
  certify 260 (b 3 (u 16) (b 9 (u 8) e)) (by decide +kernel)

theorem c6_680 : Forces 6 ⟨965239576,71569540,32319609030⟩ :=
  certify 4096 (b 13 (b 2 (b 7 (b 18 (b 22 (v c6_161) (b 26 (u 4194304) (v c6_177))) (b 22 (v c6_162) (b 26 (v c6_678) (v c6_158)))) (u 128)) (b 7 (b 18 (b 22 (v c6_201) (b 26 (u 4194304) (v c6_208))) (b 22 (v c6_202) (b 26 (v c6_679) (v c6_199)))) (u 128))) e) (by decide +kernel)

theorem c6_681 : Forces 6 ⟨965501720,71438468,32319412422⟩ :=
  certify 131072 (b 18 (b 2 (b 7 (b 12 (b 22 (v c6_178) (b 26 (u 4194304) (v c6_179))) (u 4096)) (b 12 (b 22 (v c6_230) (b 26 (u 4194304) (v c6_231))) (u 4096))) (b 7 (b 12 (b 22 (v c6_209) (b 26 (u 4194304) (v c6_210))) (u 4096)) (b 12 (b 22 (v c6_255) (b 26 (u 4194304) (v c6_256))) (u 4096)))) e) (by decide +kernel)

theorem c6_682 : Forces 6 ⟨835191312,136724744,30269731212⟩ :=
  certify 2228224 (b 22 (b 3 (b 8 (u 16) (b 14 (u 16) (b 18 (b 27 (v c6_152) (v c6_159)) (b 27 (v c6_153) (v c6_160))))) (b 8 (b 14 (b 18 (b 27 (v c6_131) (v c6_136)) (u 262144)) (b 18 (u 16384) (b 27 (v c6_133) (v c6_137)))) (b 14 (u 256) (b 18 (b 27 (v c6_155) (v c6_161)) (b 27 (v c6_156) (v c6_162)))))) e) (by decide +kernel)

theorem c6_683 : Forces 6 ⟨835191320,136724740,30269731206⟩ :=
  certify 2228224 (b 22 (b 2 (b 8 (b 14 (b 18 (b 27 (v c6_131) (v c6_136)) (u 262144)) (b 18 (u 16384) (b 27 (v c6_133) (v c6_137)))) (b 14 (u 256) (b 18 (b 27 (v c6_155) (v c6_161)) (b 27 (v c6_156) (v c6_162))))) (b 8 (u 4) (b 14 (b 18 (b 27 (v c6_194) (v c6_200)) (u 262144)) (b 18 (b 27 (v c6_196) (v c6_201)) (b 27 (v c6_197) (v c6_202)))))) e) (by decide +kernel)

theorem c6_684 : Forces 6 ⟨969696024,69341316,32316266694⟩ :=
  certify 4096 (b 13 (b 2 (b 7 (b 17 (b 21 (b 26 (v c6_678) (v c6_158)) (u 2097152)) (b 21 (u 131072) (b 26 (v c6_682) (v c6_163)))) (u 128)) (b 7 (b 17 (b 21 (b 26 (v c6_679) (v c6_199)) (u 2097152)) (b 21 (u 131072) (b 26 (v c6_683) (v c6_203)))) (u 128))) e) (by decide +kernel)

theorem c6_685 : Forces 6 ⟨1070359320,3281028,33289377990⟩ :=
  certify 1048576 (b 25 (b 2 (b 7 (b 12 (b 17 (v c6_173) (b 21 (v c6_180) (v c6_193))) (b 17 (v c6_583) (b 21 (v c6_584) (v c6_614)))) (b 12 (b 17 (v c6_229) (b 21 (v c6_232) (v c6_240))) (b 17 (v c6_672) (b 21 (v c6_673) (v c6_677))))) (b 7 (b 12 (b 17 (v c6_207) (b 21 (v c6_211) (v c6_221))) (b 17 (v c6_620) (b 21 (v c6_621) (v c6_628)))) (b 12 (b 17 (v c6_254) (b 21 (v c6_257) (v c6_263))) (b 17 (v c6_680) (b 21 (v c6_681) (v c6_684)))))) e) (by decide +kernel)

theorem c6_686 : Forces 6 ⟨1071407896,2265220,33288330438⟩ :=
  certify 4096 (b 13 (b 2 (b 7 (b 15 (b 17 (b 21 (v c6_527) (v c6_470)) (b 21 (u 131072) (v c6_484))) (b 17 (b 21 (u 32768) (v c6_528)) (b 21 (u 32768) (v c6_532)))) (u 128)) (b 7 (b 15 (b 17 (b 21 (v c6_648) (v c6_649)) (b 21 (u 131072) (v c6_655))) (b 17 (b 21 (u 32768) (v c6_667)) (b 21 (u 32768) (v c6_669)))) (u 128))) e) (by decide +kernel)

theorem c6_687 : Forces 6 ⟨554197784,277090436,26185439430⟩ :=
  certify 8388608 (b 24 (u 536870912) e) (by decide +kernel)

theorem c6_688 : Forces 6 ⟨562586392,272896132,26179147974⟩ :=
  certify 4096 (b 13 (b 2 (b 7 (b 18 (b 22 (b 28 (v c6_435) (v c6_155)) (u 4194304)) (b 22 (b 28 (v c6_189) (v c6_156)) (b 28 (u 4194304) (v c6_157)))) (u 128)) (b 7 (b 18 (b 22 (b 28 (v c6_618) (v c6_196)) (u 4194304)) (b 22 (b 28 (v c6_217) (v c6_197)) (b 28 (u 4194304) (v c6_198)))) (u 128))) e) (by decide +kernel)

theorem c6_689 : Forces 6 ⟨549656,17043588,562436294⟩ :=
  certify 4096 (b 13 (b 2 (b 7 (b 18 (u 524288) (b 24 (u 262144) (v c6_242))) (u 128)) (b 7 (b 18 (u 524288) (b 24 (u 262144) (v c6_245))) (u 128))) e) (by decide +kernel)

theorem c6_690 : Forces 6 ⟨549660,17043586,562436291⟩ :=
  certify 4096 (b 13 (b 1 (b 7 (b 18 (u 524288) (b 24 (u 262144) (v c6_245))) (u 128)) (b 7 (u 2) (b 18 (u 524288) (b 24 (u 262144) (v c6_432))))) e) (by decide +kernel)

theorem c6_691 : Forces 6 ⟨554197788,277090434,26185439427⟩ :=
  certify 268435456 (b 29 (b 1 (b 7 (b 12 (b 18 (u 16777216) (v c6_248)) (b 18 (u 4096) (v c6_616))) (b 12 (b 18 (u 16777216) (v c6_251)) (b 18 (u 4096) (v c6_689)))) (b 7 (u 2) (b 12 (b 18 (u 16777216) (v c6_433)) (b 18 (u 4096) (v c6_690))))) e) (by decide +kernel)

theorem c6_692 : Forces 6 ⟨16777756,545800578,17998574019⟩ :=
  certify 16640 (b 3 (u 4) (b 9 (u 16) e)) (by decide +kernel)

theorem c6_693 : Forces 6 ⟨17302044,545538434,17998180803⟩ :=
  certify 545259520 (b 24 (u 524288) e) (by decide +kernel)

theorem c6_694 : Forces 6 ⟨562586396,272896130,26179147971⟩ :=
  certify 4096 (b 13 (b 1 (b 7 (b 18 (b 22 (b 28 (v c6_618) (v c6_196)) (u 4194304)) (b 22 (b 28 (v c6_217) (v c6_197)) (b 28 (u 4194304) (v c6_198)))) (u 128)) (b 7 (u 2) (b 18 (b 22 (b 28 (v c6_692) (v c6_421)) (u 4194304)) (b 22 (b 28 (v c6_693) (v c6_422)) (b 28 (u 4194304) (v c6_423)))))) e) (by decide +kernel)

theorem c6_695 : Forces 6 ⟨965239580,71569538,32319609027⟩ :=
  certify 67108864 (b 27 (b 1 (b 7 (b 12 (b 18 (v c6_204) (b 22 (v c6_205) (v c6_206))) (b 18 (u 4096) (b 22 (v c6_617) (v c6_619)))) (b 12 (b 18 (v c6_241) (b 22 (v c6_252) (v c6_253))) (b 18 (u 4096) (b 22 (v c6_687) (v c6_688))))) (b 7 (u 2) (b 12 (b 18 (v c6_431) (b 22 (v c6_434) (v c6_438))) (b 18 (u 4096) (b 22 (v c6_691) (v c6_694)))))) e) (by decide +kernel)

theorem c6_696 : Forces 6 ⟨802832,25305608,834876172⟩ :=
  certify 16777216 (b 19 (u 16384) e) (by decide +kernel)

theorem c6_697 : Forces 6 ⟨811536,25301256,834869644⟩ :=
  certify 16781312 (b 13 (u 262144) (b 19 (u 8192) e)) (by decide +kernel)

theorem c6_698 : Forces 6 ⟨279040,9052432,298529176⟩ :=
  certify 272 (b 9 (u 16384) e) (by decide +kernel)

theorem c6_699 : Forces 6 ⟨803328,25305360,834875800⟩ :=
  certify 16777216 (b 19 (u 262144) e) (by decide +kernel)

theorem c6_700 : Forces 6 ⟨287232,9048336,298523032⟩ :=
  certify 4096 (b 13 (u 262144) e) (by decide +kernel)

theorem c6_701 : Forces 6 ⟨811520,25301264,834869656⟩ :=
  certify 16781312 (b 13 (u 262144) (b 19 (u 8192) e)) (by decide +kernel)

theorem c6_702 : Forces 6 ⟨811544,25301252,834869638⟩ :=
  certify 4 (b 3 (b 8 (u 16) (b 12 (b 17 (b 23 (b 24 (u 262144) (v c6_575)) (u 8388608)) (b 23 (u 131072) (b 24 (v c6_698) (v c6_699)))) (b 17 (b 23 (b 24 (v c6_615) (v c6_576)) (u 8388608)) (b 23 (u 131072) (b 24 (v c6_700) (v c6_701)))))) e) (by decide +kernel)

theorem c6_703 : Forces 6 ⟨554459672,276959492,26185243014⟩ :=
  certify 268435456 (b 29 (b 2 (b 8 (b 12 (b 17 (v c6_579) (b 23 (u 131072) (v c6_696))) (u 4096)) (b 12 (b 17 (v c6_243) (b 23 (u 131072) (v c6_447))) (b 17 (v c6_580) (b 23 (u 131072) (v c6_697))))) (b 8 (u 4) (b 12 (b 17 (v c6_248) (b 23 (u 131072) (v c6_449))) (b 17 (v c6_616) (b 23 (u 131072) (v c6_702)))))) e) (by decide +kernel)

theorem c6_704 : Forces 6 ⟨537411600,285483528,26198029068⟩ :=
  certify 262144 (b 19 (u 16384) e) (by decide +kernel)

theorem c6_705 : Forces 6 ⟨537420304,285479176,26198022540⟩ :=
  certify 266496 (b 9 (u 16) (b 13 (u 16384) (b 19 (u 8192) e))) (by decide +kernel)

theorem c6_706 : Forces 6 ⟨537420312,285479172,26198022534⟩ :=
  certify 4 (b 3 (b 8 (u 16) (b 12 (b 18 (b 24 (u 536870912) (b 28 (u 16777216) (v c6_623))) (b 24 (u 262144) (b 28 (u 536870912) (v c6_624)))) (b 18 (u 4096) (b 24 (u 536870912) (b 28 (u 536870912) (v c6_625)))))) e) (by decide +kernel)

theorem c6_707 : Forces 6 ⟨562848280,272765188,26178951558⟩ :=
  certify 4194304 (b 23 (b 2 (b 8 (b 12 (b 17 (b 28 (u 536870912) (v c6_704)) (u 131072)) (u 4096)) (b 12 (b 17 (b 28 (u 536870912) (v c6_453)) (u 131072)) (b 17 (b 28 (u 536870912) (v c6_705)) (u 131072)))) (b 8 (u 4) (b 12 (b 17 (b 28 (u 536870912) (v c6_456)) (u 131072)) (b 17 (b 28 (u 536870912) (v c6_706)) (u 131072))))) e) (by decide +kernel)

theorem c6_708 : Forces 6 ⟨554459928,276959364,26185242822⟩ :=
  certify 4096 (b 13 (b 2 (b 7 (b 17 (b 23 (b 28 (u 536870912) (v c6_452)) (b 28 (v c6_189) (v c6_156))) (u 131072)) (u 128)) (b 7 (b 17 (b 23 (b 28 (u 536870912) (v c6_455)) (b 28 (v c6_217) (v c6_197))) (u 131072)) (u 128))) e) (by decide +kernel)

theorem c6_709 : Forces 6 ⟨562848536,272765060,26178951366⟩ :=
  certify 4096 (b 13 (b 2 (b 7 (b 17 (b 22 (b 28 (v c6_189) (v c6_156)) (b 28 (u 4194304) (v c6_157))) (u 131072)) (u 128)) (b 7 (b 17 (b 22 (b 28 (v c6_217) (v c6_197)) (b 28 (u 4194304) (v c6_198))) (u 131072)) (u 128))) e) (by decide +kernel)

theorem c6_710 : Forces 6 ⟨811800,25301124,834869446⟩ :=
  certify 4096 (b 13 (b 2 (b 7 (b 17 (b 23 (b 24 (u 262144) (v c6_242)) (u 8388608)) (u 131072)) (u 128)) (b 7 (b 17 (b 23 (b 24 (u 262144) (v c6_245)) (u 8388608)) (u 131072)) (u 128))) e) (by decide +kernel)

theorem c6_711 : Forces 6 ⟨811804,25301122,834869443⟩ :=
  certify 4096 (b 13 (b 1 (b 7 (b 17 (b 23 (b 24 (u 262144) (v c6_245)) (u 8388608)) (u 131072)) (u 128)) (b 7 (u 2) (b 17 (b 23 (b 24 (u 262144) (v c6_432)) (u 8388608)) (u 131072)))) e) (by decide +kernel)

theorem c6_712 : Forces 6 ⟨554459932,276959362,26185242819⟩ :=
  certify 268435456 (b 29 (b 1 (b 7 (b 12 (b 17 (v c6_248) (b 23 (u 131072) (v c6_449))) (b 17 (v c6_616) (b 23 (u 131072) (v c6_702)))) (b 12 (b 17 (v c6_251) (b 23 (u 131072) (v c6_450))) (b 17 (v c6_689) (b 23 (u 131072) (v c6_710))))) (b 7 (u 2) (b 12 (b 17 (v c6_433) (b 23 (u 131072) (v c6_459))) (b 17 (v c6_690) (b 23 (u 131072) (v c6_711)))))) e) (by decide +kernel)

theorem c6_713 : Forces 6 ⟨537420568,285479044,26198022342⟩ :=
  certify 4096 (b 13 (b 2 (b 7 (b 18 (u 524288) (b 24 (u 262144) (b 28 (u 536870912) (v c6_452)))) (u 128)) (b 7 (b 18 (u 524288) (b 24 (u 262144) (b 28 (u 536870912) (v c6_455)))) (u 128))) e) (by decide +kernel)

theorem c6_714 : Forces 6 ⟨537420572,285479042,26198022339⟩ :=
  certify 4096 (b 13 (b 1 (b 7 (b 18 (u 524288) (b 24 (u 262144) (b 28 (u 536870912) (v c6_455)))) (u 128)) (b 7 (u 2) (b 18 (u 524288) (b 24 (u 262144) (b 28 (u 536870912) (v c6_461)))))) e) (by decide +kernel)

theorem c6_715 : Forces 6 ⟨562848540,272765058,26178951363⟩ :=
  certify 4194304 (b 23 (b 1 (b 7 (b 12 (b 17 (b 28 (u 536870912) (v c6_456)) (u 131072)) (b 17 (b 28 (u 536870912) (v c6_706)) (u 131072))) (b 12 (b 17 (b 28 (u 536870912) (v c6_457)) (u 131072)) (b 17 (b 28 (u 536870912) (v c6_713)) (u 131072)))) (b 7 (u 2) (b 12 (b 17 (b 28 (u 536870912) (v c6_464)) (u 131072)) (b 17 (b 28 (u 536870912) (v c6_714)) (u 131072))))) e) (by decide +kernel)

theorem c6_716 : Forces 6 ⟨965501724,71438466,32319412419⟩ :=
  certify 67108864 (b 27 (b 1 (b 7 (b 12 (b 17 (b 22 (v c6_205) (v c6_206)) (b 22 (v c6_440) (v c6_446))) (b 17 (b 22 (v c6_617) (v c6_619)) (b 22 (v c6_703) (v c6_707)))) (b 12 (b 17 (b 22 (v c6_252) (v c6_253)) (b 22 (v c6_451) (v c6_458))) (b 17 (b 22 (v c6_687) (v c6_688)) (b 22 (v c6_708) (v c6_709))))) (b 7 (u 2) (b 12 (b 17 (b 22 (v c6_434) (v c6_438)) (b 22 (v c6_460) (v c6_465))) (b 17 (b 22 (v c6_691) (v c6_694)) (b 22 (v c6_712) (v c6_715)))))) e) (by decide +kernel)

theorem c6_717 : Forces 6 ⟨969696028,69341314,32316266691⟩ :=
  certify 67108864 (b 27 (b 1 (b 7 (b 12 (b 17 (v c6_206) (v c6_446)) (b 17 (v c6_619) (v c6_707))) (b 12 (b 17 (v c6_253) (v c6_458)) (b 17 (v c6_688) (v c6_709)))) (b 7 (u 2) (b 12 (b 17 (v c6_438) (v c6_465)) (b 17 (v c6_694) (v c6_715))))) e) (by decide +kernel)

theorem c6_718 : Forces 6 ⟨1070359324,3281026,33289377987⟩ :=
  certify 1048576 (b 25 (b 1 (b 7 (b 12 (b 17 (v c6_207) (b 21 (v c6_211) (v c6_221))) (b 17 (v c6_620) (b 21 (v c6_621) (v c6_628)))) (b 12 (b 17 (v c6_254) (b 21 (v c6_257) (v c6_263))) (b 17 (v c6_680) (b 21 (v c6_681) (v c6_684))))) (b 7 (u 2) (b 12 (b 17 (v c6_439) (b 21 (v c6_466) (v c6_467))) (b 17 (v c6_695) (b 21 (v c6_716) (v c6_717)))))) e) (by decide +kernel)

theorem c6_719 : Forces 6 ⟨998769180,72630658,33360900547⟩ :=
  certify 256 (b 3 (u 4) (b 9 (u 16) e)) (by decide +kernel)

theorem c6_720 : Forces 6 ⟨1065878044,7618946,33293857219⟩ :=
  certify 2097152 (b 26 (u 33554432) e) (by decide +kernel)

theorem c6_721 : Forces 6 ⟨889192468,178782858,33470370763⟩ :=
  certify 8912896 (b 24 (u 536870912) (b 28 (u 16777216) e)) (by decide +kernel)

theorem c6_722 : Forces 6 ⟨855638036,211288714,33503892427⟩ :=
  certify 143130624 (b 24 (u 536870912) (b 28 (u 16777216) e)) (by decide +kernel)

theorem c6_723 : Forces 6 ⟨922746900,146277002,33436849099⟩ :=
  certify 2097152 (b 26 (u 33554432) e) (by decide +kernel)

theorem c6_724 : Forces 6 ⟨889716756,178537098,33469985739⟩ :=
  certify 8388608 (b 24 (u 524288) (b 28 (u 536870912) e)) (by decide +kernel)

theorem c6_725 : Forces 6 ⟨856162324,211042954,33503507403⟩ :=
  certify 142606336 (b 24 (u 524288) (b 28 (u 536870912) e)) (by decide +kernel)

theorem c6_726 : Forces 6 ⟨923271188,146031242,33436464075⟩ :=
  certify 2097152 (b 26 (u 33554432) e) (by decide +kernel)

theorem c6_727 : Forces 6 ⟨889192476,178783106,33470378947⟩ :=
  certify 256 (b 3 (u 4) e) (by decide +kernel)

theorem c6_728 : Forces 6 ⟨855638044,211288962,33503900611⟩ :=
  certify 256 (b 3 (u 4) e) (by decide +kernel)

theorem c6_729 : Forces 6 ⟨922746908,146277250,33436857283⟩ :=
  certify 2097152 (b 26 (u 33554432) e) (by decide +kernel)

theorem c6_730 : Forces 6 ⟨889192988,178798978,33470378435⟩ :=
  certify 8912896 (b 24 (u 536870912) (b 28 (u 16777216) e)) (by decide +kernel)

theorem c6_731 : Forces 6 ⟨855638556,211304834,33503900099⟩ :=
  certify 143130624 (b 24 (u 536870912) (b 28 (u 16777216) e)) (by decide +kernel)

theorem c6_732 : Forces 6 ⟨922747420,146293122,33436856771⟩ :=
  certify 2097152 (b 26 (u 33554432) e) (by decide +kernel)

theorem c6_733 : Forces 6 ⟨889717276,178536834,33469985219⟩ :=
  certify 8388608 (b 24 (u 524288) (b 28 (u 536870912) e)) (by decide +kernel)

theorem c6_734 : Forces 6 ⟨856162844,211042690,33503506883⟩ :=
  certify 142606336 (b 24 (u 524288) (b 28 (u 536870912) e)) (by decide +kernel)

theorem c6_735 : Forces 6 ⟨923271708,146030978,33436463555⟩ :=
  certify 2097152 (b 26 (u 33554432) e) (by decide +kernel)

theorem c6_736 : Forces 6 ⟨1070072348,3555714,33289662915⟩ :=
  certify 131072 (b 22 (b 1 (b 7 (b 8 (u 4) (b 14 (b 18 (b 20 (b 21 (u 33554432) (v c6_650)) (b 21 (v c6_651) (v c6_652))) (u 262144)) (b 18 (b 20 (b 21 (u 33554432) (v c6_653)) (b 21 (v c6_284) (v c6_286))) (b 20 (b 21 (u 33554432) (v c6_654)) (b 21 (v c6_316) (v c6_317)))))) (u 128)) (b 7 (u 2) (b 8 (b 14 (b 18 (b 20 (b 21 (u 33554432) (v c6_721)) (b 21 (v c6_722) (v c6_723))) (u 262144)) (b 18 (u 16384) (b 20 (b 21 (u 33554432) (v c6_724)) (b 21 (v c6_725) (v c6_726))))) (b 14 (b 18 (b 20 (b 21 (u 33554432) (v c6_727)) (b 21 (v c6_728) (v c6_729))) (u 262144)) (b 18 (b 20 (b 21 (u 33554432) (v c6_730)) (b 21 (v c6_731) (v c6_732))) (b 20 (b 21 (u 33554432) (v c6_733)) (b 21 (v c6_734) (v c6_735)))))))) e) (by decide +kernel)

theorem c6_737 : Forces 6 ⟨805306388,159384202,30296265675⟩ :=
  certify 142606336 (b 28 (u 536870912) e) (by decide +kernel)

theorem c6_738 : Forces 6 ⟨1023410196,48759434,33336284107⟩ :=
  certify 35651584 (b 26 (b 1 (u 4) (b 3 (u 2) (b 7 (u 2) (b 9 (u 16) (b 19 (b 22 (b 23 (u 134217728) (v c6_737)) (u 4194304)) (b 22 (b 23 (u 524288) (v c6_425)) (u 4194304))))))) e) (by decide +kernel)

theorem c6_739 : Forces 6 ⟨813694996,155452042,30290113483⟩ :=
  certify 134217728 (b 28 (u 8388608) e) (by decide +kernel)

theorem c6_740 : Forces 6 ⟨830472212,139199114,30273336267⟩ :=
  certify 134742016 (b 24 (u 8388608) (b 28 (u 8388608) e)) (by decide +kernel)

theorem c6_741 : Forces 6 ⟨1031798804,40632970,33327903691⟩ :=
  certify 35651584 (b 26 (b 1 (u 4) (b 3 (u 2) (b 7 (u 2) (b 9 (u 16) (b 18 (b 19 (v c6_737) (v c6_425)) (b 19 (b 22 (u 262144) (v c6_739)) (b 22 (u 262144) (v c6_740)))))))) e) (by decide +kernel)

theorem c6_742 : Forces 6 ⟨939524116,96469642,32345314251⟩ :=
  certify 8388608 (b 28 (u 134217728) e) (by decide +kernel)

theorem c6_743 : Forces 6 ⟨872415252,195035786,33487147979⟩ :=
  certify 16777216 (b 29 (u 268435456) e) (by decide +kernel)

theorem c6_744 : Forces 6 ⟨1006632980,65012362,33353061323⟩ :=
  certify 8388608 (b 28 (u 536870912) e) (by decide +kernel)

theorem c6_745 : Forces 6 ⟨947912724,88343178,32336933835⟩ :=
  certify 88342528 (b 23 (u 268435456) (b 27 (u 8388608) (b 29 (u 8388608) e))) (by decide +kernel)

theorem c6_746 : Forces 6 ⟨1015021588,56885898,33344680907⟩ :=
  certify 21233664 (b 23 (u 268435456) (b 27 (u 8388608) (b 29 (u 8388608) e))) (by decide +kernel)

theorem c6_747 : Forces 6 ⟨1032323092,40125066,33327379403⟩ :=
  certify 16384 (b 19 (b 1 (u 4) (b 3 (u 2) (b 7 (u 2) (b 9 (u 16) (b 18 (b 21 (b 22 (u 67108864) (v c6_742)) (b 22 (b 25 (u 2097152) (v c6_743)) (b 25 (u 2097152) (v c6_744)))) (b 21 (b 22 (u 262144) (v c6_745)) (b 22 (u 262144) (b 25 (u 2097152) (v c6_746))))))))) e) (by decide +kernel)

theorem c6_748 : Forces 6 ⟨805306380,159383954,30296257491⟩ :=
  certify 142606336 (b 28 (u 536870912) e) (by decide +kernel)

theorem c6_749 : Forces 6 ⟨822083596,143131026,30279496659⟩ :=
  certify 272 (b 3 (u 4) e) (by decide +kernel)

theorem c6_750 : Forces 6 ⟨805306396,159384450,30296273859⟩ :=
  certify 142606336 (b 28 (u 536870912) e) (by decide +kernel)

theorem c6_751 : Forces 6 ⟨1023410204,48759682,33336292291⟩ :=
  certify 35651584 (b 26 (b 1 (b 7 (b 8 (u 4) (b 9 (b 19 (b 22 (b 23 (u 134217728) (v c6_656)) (u 4194304)) (b 22 (b 23 (u 524288) (v c6_657)) (u 4194304))) (b 19 (b 22 (b 23 (u 134217728) (v c6_658)) (u 4194304)) (b 22 (b 23 (u 524288) (v c6_200)) (u 4194304))))) (u 128)) (b 7 (u 2) (b 8 (b 9 (u 16) (b 19 (b 22 (b 23 (u 134217728) (v c6_737)) (u 4194304)) (b 22 (b 23 (u 524288) (v c6_425)) (u 4194304)))) (b 9 (b 19 (b 22 (b 23 (u 134217728) (v c6_748)) (u 4194304)) (b 22 (b 23 (u 524288) (v c6_749)) (u 4194304))) (b 19 (b 22 (b 23 (u 134217728) (v c6_750)) (u 4194304)) (b 22 (b 23 (u 524288) (v c6_427)) (u 4194304))))))) e) (by decide +kernel)

theorem c6_752 : Forces 6 ⟨813694988,155451794,30290097107⟩ :=
  certify 272 (b 3 (u 4) e) (by decide +kernel)

theorem c6_753 : Forces 6 ⟨830472204,139198866,30273336275⟩ :=
  certify 272 (b 3 (u 4) e) (by decide +kernel)

theorem c6_754 : Forces 6 ⟨813695004,155452290,30290113475⟩ :=
  certify 134217728 (b 28 (u 8388608) e) (by decide +kernel)

theorem c6_755 : Forces 6 ⟨830472220,139199362,30273336259⟩ :=
  certify 256 (b 3 (u 4) e) (by decide +kernel)

theorem c6_756 : Forces 6 ⟨1031798812,40633218,33327903683⟩ :=
  certify 35651584 (b 26 (b 1 (b 7 (b 8 (u 4) (b 9 (b 18 (b 19 (v c6_656) (v c6_657)) (b 19 (b 22 (u 262144) (v c6_660)) (b 22 (u 262144) (v c6_661)))) (b 18 (b 19 (v c6_658) (v c6_200)) (b 19 (b 22 (u 262144) (v c6_662)) (b 22 (u 262144) (v c6_663)))))) (u 128)) (b 7 (u 2) (b 8 (b 9 (u 16) (b 18 (b 19 (v c6_737) (v c6_425)) (b 19 (b 22 (u 262144) (v c6_739)) (b 22 (u 262144) (v c6_740))))) (b 9 (b 18 (b 19 (v c6_748) (v c6_749)) (b 19 (b 22 (u 262144) (v c6_752)) (b 22 (u 262144) (v c6_753)))) (b 18 (b 19 (v c6_750) (v c6_427)) (b 19 (b 22 (u 262144) (v c6_754)) (b 22 (u 262144) (v c6_755)))))))) e) (by decide +kernel)

theorem c6_757 : Forces 6 ⟨805306908,159400322,30296273347⟩ :=
  certify 142606336 (b 28 (u 536870912) e) (by decide +kernel)

theorem c6_758 : Forces 6 ⟨1023410716,48775554,33336291779⟩ :=
  certify 35651584 (b 26 (b 1 (b 7 (b 8 (u 4) (b 14 (b 19 (b 22 (b 23 (u 134217728) (v c6_658)) (u 4194304)) (b 22 (b 23 (u 524288) (v c6_200)) (u 4194304))) (b 19 (b 22 (b 23 (u 134217728) (v c6_215)) (u 4194304)) (b 22 (b 23 (u 524288) (v c6_201)) (u 4194304))))) (u 128)) (b 7 (u 2) (b 8 (b 14 (b 19 (b 22 (b 23 (u 134217728) (v c6_737)) (u 4194304)) (b 22 (b 23 (u 524288) (v c6_425)) (u 4194304))) (u 16384)) (b 14 (b 19 (b 22 (b 23 (u 134217728) (v c6_750)) (u 4194304)) (b 22 (b 23 (u 524288) (v c6_427)) (u 4194304))) (b 19 (b 22 (b 23 (u 134217728) (v c6_757)) (u 4194304)) (b 22 (b 23 (u 524288) (v c6_428)) (u 4194304))))))) e) (by decide +kernel)

theorem c6_759 : Forces 6 ⟨1032323612,40124802,33327378883⟩ :=
  certify 256 (b 3 (u 4) (b 9 (u 16) e)) (by decide +kernel)

theorem c6_760 : Forces 6 ⟨1066926620,6603138,33292809667⟩ :=
  certify 32768 (b 20 (b 1 (b 7 (b 8 (u 4) (b 14 (b 18 (b 21 (u 33554432) (b 22 (v c6_650) (v c6_659))) (b 21 (u 33554432) (b 22 (u 262144) (v c6_664)))) (b 18 (b 21 (u 33554432) (b 22 (v c6_653) (v c6_665))) (b 21 (u 33554432) (b 22 (v c6_654) (v c6_666)))))) (u 128)) (b 7 (u 2) (b 8 (b 14 (b 18 (b 21 (u 33554432) (b 22 (v c6_721) (v c6_738))) (b 21 (u 33554432) (b 22 (u 262144) (v c6_741)))) (b 18 (u 16384) (b 21 (u 33554432) (b 22 (v c6_724) (v c6_747))))) (b 14 (b 18 (b 21 (u 33554432) (b 22 (v c6_727) (v c6_751))) (b 21 (u 33554432) (b 22 (u 262144) (v c6_756)))) (b 18 (b 21 (u 33554432) (b 22 (v c6_730) (v c6_758))) (b 21 (u 33554432) (b 22 (v c6_733) (v c6_759)))))))) e) (by decide +kernel)

theorem c6_761 : Forces 6 ⟨923795476,145261194,33435801547⟩ :=
  certify 8912896 (b 24 (u 536870912) (b 28 (u 16777216) e)) (by decide +kernel)

theorem c6_762 : Forces 6 ⟨924319764,145015434,33435416523⟩ :=
  certify 2129920 (b 20 (u 33554432) (b 26 (u 1048576) e)) (by decide +kernel)

theorem c6_763 : Forces 6 ⟨923795484,145261442,33435809731⟩ :=
  certify 256 (b 3 (u 4) e) (by decide +kernel)

theorem c6_764 : Forces 6 ⟨923795996,145277314,33435809219⟩ :=
  certify 8912896 (b 24 (u 536870912) (b 28 (u 16777216) e)) (by decide +kernel)

theorem c6_765 : Forces 6 ⟨924320284,145015170,33435416003⟩ :=
  certify 2129920 (b 20 (u 33554432) (b 26 (u 1048576) e)) (by decide +kernel)

theorem c6_766 : Forces 6 ⟨1071120924,2539906,33288615363⟩ :=
  certify 131072 (b 22 (b 1 (b 7 (b 8 (u 4) (b 14 (b 15 (b 18 (b 21 (v c6_651) (v c6_652)) (u 262144)) (b 18 (b 21 (u 32768) (v c6_668)) (u 262144))) (b 15 (b 18 (b 21 (v c6_284) (v c6_286)) (b 21 (v c6_316) (v c6_317))) (b 18 (b 21 (u 32768) (v c6_288)) (b 21 (u 32768) (v c6_318)))))) (u 128)) (b 7 (u 2) (b 8 (b 14 (b 15 (b 18 (b 21 (v c6_722) (v c6_723)) (u 262144)) (b 18 (b 21 (u 32768) (v c6_761)) (u 262144))) (b 15 (b 18 (u 16384) (b 21 (v c6_725) (v c6_726))) (b 18 (u 16384) (b 21 (u 32768) (v c6_762))))) (b 14 (b 15 (b 18 (b 21 (v c6_728) (v c6_729)) (u 262144)) (b 18 (b 21 (u 32768) (v c6_763)) (u 262144))) (b 15 (b 18 (b 21 (v c6_731) (v c6_732)) (b 21 (v c6_734) (v c6_735))) (b 18 (b 21 (u 32768) (v c6_764)) (b 21 (u 32768) (v c6_765)))))))) e) (by decide +kernel)

theorem c6_767 : Forces 6 ⟨1071407900,2265218,33288330435⟩ :=
  certify 4096 (b 13 (b 1 (b 7 (b 15 (b 17 (b 21 (v c6_648) (v c6_649)) (b 21 (u 131072) (v c6_655))) (b 17 (b 21 (u 32768) (v c6_667)) (b 21 (u 32768) (v c6_669)))) (u 128)) (b 7 (u 2) (b 15 (b 17 (b 21 (v c6_719) (v c6_720)) (b 21 (u 131072) (v c6_736))) (b 17 (b 21 (u 32768) (v c6_760)) (b 21 (u 32768) (v c6_766)))))) e) (by decide +kernel)

theorem c6_768 : Forces 6 ⟨1073705756,34946,33286032579⟩ :=
  certify 2048 (b 12 (b 1 (b 7 (b 15 (b 16 (v c6_222) (v c6_223)) (b 16 (v c6_224) (v c6_225))) (b 15 (b 16 (v c6_264) (v c6_265)) (b 16 (v c6_353) (v c6_414)))) (b 7 (u 2) (b 15 (b 16 (v c6_468) (v c6_526)) (b 16 (v c6_555) (v c6_572))))) (b 16 (b 1 (b 7 (b 15 (v c6_629) (v c6_670)) (b 15 (v c6_685) (v c6_686))) (b 7 (u 2) (b 15 (v c6_718) (v c6_767)))) e)) (by decide +kernel)

theorem c6_769 : Forces 6 ⟨1073705756,34947,33286032611⟩ :=
  certify 1 e (by decide +kernel)

theorem c6_770 : Forces 6 ⟨965214208,71581696,32319627776⟩ :=
  certify 67108864 (b 27 (b 14 (b 18 (v c6_499) (b 22 (u 262144) (v c6_585))) (b 18 (u 16384) (b 22 (v c6_167) (v c6_168)))) e) (by decide +kernel)

theorem c6_771 : Forces 6 ⟨939524096,96468992,32345292800⟩ :=
  certify 8388608 (b 28 (u 134217728) e) (by decide +kernel)

theorem c6_772 : Forces 6 ⟨872415232,195035136,33487126528⟩ :=
  certify 16777216 (b 29 (u 268435456) e) (by decide +kernel)

theorem c6_773 : Forces 6 ⟨1006632960,65011712,33353039872⟩ :=
  certify 8388608 (b 28 (u 536870912) e) (by decide +kernel)

theorem c6_774 : Forces 6 ⟨947912704,88342528,32336912384⟩ :=
  certify 88342528 (b 23 (u 268435456) (b 27 (u 8388608) (b 29 (u 8388608) e))) (by decide +kernel)

theorem c6_775 : Forces 6 ⟨1015021568,56885248,33344659456⟩ :=
  certify 21233664 (b 23 (u 268435456) (b 27 (u 8388608) (b 29 (u 8388608) e))) (by decide +kernel)

theorem c6_776 : Forces 6 ⟨1032323072,40124416,33327374848⟩ :=
  certify 16384 (b 19 (b 18 (b 21 (b 22 (u 67108864) (v c6_771)) (b 22 (b 25 (u 2097152) (v c6_772)) (b 25 (u 2097152) (v c6_773)))) (b 21 (b 22 (u 262144) (v c6_774)) (b 22 (u 262144) (b 25 (u 2097152) (v c6_775))))) e) (by decide +kernel)

theorem c6_777 : Forces 6 ⟨969408512,69615616,32316551680⟩ :=
  certify 2228224 (b 22 (b 14 (v c6_500) (b 18 (u 16384) (v c6_591))) e) (by decide +kernel)

theorem c6_778 : Forces 6 ⟨889192448,178782208,33470365696⟩ :=
  certify 8912896 (b 24 (u 536870912) (b 28 (u 16777216) e)) (by decide +kernel)

theorem c6_779 : Forces 6 ⟨889716736,178536448,33469981184⟩ :=
  certify 8388608 (b 24 (u 524288) (b 28 (u 536870912) e)) (by decide +kernel)

theorem c6_780 : Forces 6 ⟨1036517376,36061184,33323184640⟩ :=
  certify 131072 (b 22 (b 14 (b 18 (b 21 (u 67108864) (b 25 (u 2097152) (v c6_778))) (u 262144)) (b 18 (u 16384) (b 21 (u 67108864) (b 25 (u 2097152) (v c6_779))))) e) (by decide +kernel)

theorem c6_781 : Forces 6 ⟨956301312,80216064,32328531968⟩ :=
  certify 8912896 (b 24 (u 536870912) (b 28 (u 16777216) e)) (by decide +kernel)

theorem c6_782 : Forces 6 ⟨965476352,71458816,32319435520⟩ :=
  certify 139264 (b 18 (b 14 (b 22 (v c6_500) (b 26 (u 4194304) (v c6_781))) (u 16384)) e) (by decide +kernel)

theorem c6_783 : Forces 6 ⟨562298880,273293312,26179498240⟩ :=
  certify 4194304 (b 23 (u 262144) e) (by decide +kernel)

theorem c6_784 : Forces 6 ⟨969670656,69361664,32316289792⟩ :=
  certify 67108864 (b 27 (b 13 (b 14 (v c6_585) (v c6_168)) (b 14 (b 17 (u 8192) (v c6_783)) (b 17 (u 8192) (v c6_444)))) e) (by decide +kernel)

theorem c6_785 : Forces 6 ⟨805306368,159383552,30296244224⟩ :=
  certify 142606336 (b 28 (u 536870912) e) (by decide +kernel)

theorem c6_786 : Forces 6 ⟨1023410176,48758784,33336279040⟩ :=
  certify 35651584 (b 26 (b 19 (b 22 (b 23 (u 134217728) (v c6_785)) (u 4194304)) (b 22 (b 23 (u 524288) (v c6_500)) (u 4194304))) e) (by decide +kernel)

theorem c6_787 : Forces 6 ⟨960495616,78249984,32325455872⟩ :=
  certify 2228224 (b 22 (b 19 (b 23 (u 134217728) (v c6_785)) (b 23 (u 524288) (v c6_500))) e) (by decide +kernel)

theorem c6_788 : Forces 6 ⟨402653184,616562688,32881639424⟩ :=
  certify 545259520 (b 28 (u 134217728) e) (by decide +kernel)

theorem c6_789 : Forces 6 ⟨469762048,585105408,33889386496⟩ :=
  certify 4194304 (b 27 (u 67108864) e) (by decide +kernel)

theorem c6_790 : Forces 6 ⟨406847488,614596608,32878563328⟩ :=
  certify 67108864 (b 27 (u 4194304) e) (by decide +kernel)

theorem c6_791 : Forces 6 ⟨473956352,581042176,33885196288⟩ :=
  certify 581042176 (b 22 (u 134217728) (b 26 (u 4194304) (b 28 (u 4194304) e))) (by decide +kernel)

theorem c6_792 : Forces 6 ⟨1027604480,44695552,33332088832⟩ :=
  certify 524288 (b 24 (b 17 (b 21 (b 23 (u 536870912) (v c6_788)) (b 23 (u 536870912) (b 25 (u 2097152) (v c6_789)))) (b 21 (u 131072) (b 23 (u 131072) (b 25 (v c6_790) (v c6_791))))) e) (by decide +kernel)

theorem c6_793 : Forces 6 ⟨1036779520,35807232,33322922752⟩ :=
  certify 8192 (b 18 (b 14 (b 17 (b 21 (v c6_781) (b 25 (u 2097152) (v c6_786))) (b 21 (u 131072) (b 25 (v c6_787) (v c6_792)))) (u 16384)) e) (by decide +kernel)

theorem c6_794 : Forces 6 ⟨1036796416,35791120,33322906008⟩ :=
  certify 272 (b 9 (b 13 (b 17 (b 21 (v c6_770) (b 25 (u 2097152) (v c6_776))) (b 21 (u 131072) (b 25 (v c6_777) (v c6_780)))) (b 17 (u 8192) (b 21 (v c6_782) (b 25 (v c6_784) (v c6_793))))) e) (by decide +kernel)

theorem c6_795 : Forces 6 ⟨838860800,227540992,33520648192⟩ :=
  certify 142606336 (b 28 (u 536870912) e) (by decide +kernel)

theorem c6_796 : Forces 6 ⟨973078528,97517568,33386561536⟩ :=
  certify 8388608 (b 28 (u 134217728) e) (by decide +kernel)

theorem c6_797 : Forces 6 ⟨981467136,89391104,33378181120⟩ :=
  certify 21233664 (b 23 (u 268435456) (b 27 (u 8388608) (b 29 (u 8388608) e))) (by decide +kernel)

theorem c6_798 : Forces 6 ⟨998768640,72630272,33360896512⟩ :=
  certify 16384 (b 19 (b 18 (b 20 (u 33554432) (b 22 (b 26 (u 1048576) (v c6_795)) (b 26 (u 1048576) (v c6_796)))) (b 20 (u 33554432) (b 22 (u 262144) (b 26 (u 1048576) (v c6_797))))) e) (by decide +kernel)

theorem c6_799 : Forces 6 ⟨1065877504,7618560,33293853184⟩ :=
  certify 2097152 (b 26 (u 33554432) e) (by decide +kernel)

theorem c6_800 : Forces 6 ⟨855638016,211288064,33503887360⟩ :=
  certify 143130624 (b 24 (u 536870912) (b 28 (u 16777216) e)) (by decide +kernel)

theorem c6_801 : Forces 6 ⟨922746880,146276352,33436844032⟩ :=
  certify 2097152 (b 26 (u 33554432) e) (by decide +kernel)

theorem c6_802 : Forces 6 ⟨856162304,211042304,33503502848⟩ :=
  certify 142606336 (b 24 (u 524288) (b 28 (u 536870912) e)) (by decide +kernel)

theorem c6_803 : Forces 6 ⟨923271168,146030592,33436459520⟩ :=
  certify 2097152 (b 26 (u 33554432) e) (by decide +kernel)

theorem c6_804 : Forces 6 ⟨1070071808,3555328,33289662976⟩ :=
  certify 131072 (b 22 (b 14 (b 18 (b 20 (b 21 (u 33554432) (v c6_778)) (b 21 (v c6_800) (v c6_801))) (u 262144)) (b 18 (u 16384) (b 20 (b 21 (u 33554432) (v c6_779)) (b 21 (v c6_802) (v c6_803))))) e) (by decide +kernel)

theorem c6_805 : Forces 6 ⟨989855744,81264640,33369800704⟩ :=
  certify 8912896 (b 24 (u 536870912) (b 28 (u 16777216) e)) (by decide +kernel)

theorem c6_806 : Forces 6 ⟨999030784,72507392,33360704256⟩ :=
  certify 139264 (b 18 (b 14 (b 20 (u 33554432) (b 22 (b 26 (u 1048576) (v c6_800)) (b 26 (u 1048576) (v c6_805)))) (u 16384)) e) (by decide +kernel)

theorem c6_807 : Forces 6 ⟨1056964608,16252928,33302757376⟩ :=
  certify 2097152 (b 26 (u 33554432) e) (by decide +kernel)

theorem c6_808 : Forces 6 ⟨436207616,617611264,33922908160⟩ :=
  certify 545259520 (b 28 (u 134217728) e) (by decide +kernel)

theorem c6_809 : Forces 6 ⟨503316480,552599552,33855864832⟩ :=
  certify 4194304 (b 27 (u 268435456) e) (by decide +kernel)

theorem c6_810 : Forces 6 ⟨507510784,548536320,33851674624⟩ :=
  certify 547487744 (b 22 (u 134217728) (b 26 (u 4194304) (b 28 (u 4194304) e))) (by decide +kernel)

theorem c6_811 : Forces 6 ⟨1061158912,12189696,33298567168⟩ :=
  certify 524288 (b 24 (b 17 (b 20 (b 21 (u 33554432) (b 23 (u 536870912) (v c6_789))) (b 21 (b 23 (u 536870912) (v c6_808)) (b 23 (u 536870912) (v c6_809)))) (b 20 (b 21 (u 131072) (b 23 (u 131072) (v c6_791))) (b 21 (u 131072) (b 23 (u 131072) (v c6_810))))) e) (by decide +kernel)

theorem c6_812 : Forces 6 ⟨1070333952,3301376,33289401088⟩ :=
  certify 8192 (b 18 (b 14 (b 17 (b 20 (b 21 (u 33554432) (v c6_786)) (b 21 (v c6_805) (v c6_807))) (b 20 (b 21 (u 131072) (v c6_792)) (b 21 (u 131072) (v c6_811)))) (u 16384)) e) (by decide +kernel)

theorem c6_813 : Forces 6 ⟨1070350848,3285264,33289384344⟩ :=
  certify 272 (b 9 (b 13 (b 17 (b 20 (b 21 (u 33554432) (v c6_776)) (b 21 (v c6_798) (v c6_799))) (b 20 (b 21 (u 131072) (v c6_780)) (b 21 (u 131072) (v c6_804)))) (b 17 (u 8192) (b 20 (b 21 (u 33554432) (v c6_793)) (b 21 (v c6_806) (v c6_812))))) e) (by decide +kernel)

theorem c6_814 : Forces 6 ⟨905969664,162529280,33453604864⟩ :=
  certify 16777216 (b 29 (u 268435456) e) (by decide +kernel)

theorem c6_815 : Forces 6 ⟨1040187392,32505856,33319518208⟩ :=
  certify 8388608 (b 28 (u 536870912) e) (by decide +kernel)

theorem c6_816 : Forces 6 ⟨1048576000,24379392,33311137792⟩ :=
  certify 2097152 (b 26 (u 33554432) e) (by decide +kernel)

theorem c6_817 : Forces 6 ⟨201326592,308281344,16960913408⟩ :=
  certify 272629760 (b 27 (u 67108864) e) (by decide +kernel)

theorem c6_818 : Forces 6 ⟨234881024,275775488,16927391744⟩ :=
  certify 2097152 (b 26 (u 33554432) e) (by decide +kernel)

theorem c6_819 : Forces 6 ⟨236978176,273743872,16925296640⟩ :=
  certify 273743872 (b 21 (u 67108864) (b 25 (u 2097152) (b 27 (u 2097152) e))) (by decide +kernel)

theorem c6_820 : Forces 6 ⟨1042284544,30474240,33317423104⟩ :=
  certify 16777216 (b 29 (b 16 (b 20 (b 22 (u 268435456) (v c6_817)) (b 22 (u 268435456) (v c6_818))) (b 20 (u 65536) (b 22 (u 65536) (v c6_819)))) e) (by decide +kernel)

theorem c6_821 : Forces 6 ⟨1050673152,22347776,33309042688⟩ :=
  certify 17039360 (b 23 (b 16 (b 20 (b 22 (u 268435456) (v c6_817)) (b 22 (u 268435456) (v c6_818))) (b 20 (u 65536) (b 22 (u 65536) (v c6_819)))) (b 29 (u 8388608) e)) (by decide +kernel)

theorem c6_822 : Forces 6 ⟨1067974656,5586944,33291758080⟩ :=
  certify 16384 (b 19 (b 16 (b 18 (b 20 (b 22 (v c6_772) (v c6_773)) (b 22 (v c6_814) (v c6_815))) (b 20 (b 22 (u 262144) (v c6_775)) (b 22 (u 262144) (v c6_816)))) (b 18 (b 20 (u 65536) (b 22 (u 65536) (v c6_820))) (b 20 (u 65536) (b 22 (u 65536) (v c6_821))))) e) (by decide +kernel)

theorem c6_823 : Forces 6 ⟨1072168960,1523712,33287567872⟩ :=
  certify 131072 (b 22 (b 14 (b 16 (b 18 (b 20 (v c6_778) (v c6_801)) (u 262144)) (u 65536)) (b 16 (b 18 (u 16384) (b 20 (v c6_779) (v c6_803))) (u 65536))) e) (by decide +kernel)

theorem c6_824 : Forces 6 ⟨1059061760,14221312,33300662272⟩ :=
  certify 8912896 (b 24 (u 536870912) (b 28 (u 16777216) e)) (by decide +kernel)

theorem c6_825 : Forces 6 ⟨1072431104,1269760,33287305984⟩ :=
  certify 139264 (b 18 (b 14 (b 16 (b 20 (b 22 (v c6_778) (v c6_786)) (b 22 (v c6_801) (v c6_807))) (b 20 (u 65536) (b 22 (u 65536) (v c6_824)))) (u 16384)) (b 22 (b 14 (u 262144) (b 16 (b 20 (v c6_779) (v c6_803)) (u 65536))) e)) (by decide +kernel)

theorem c6_826 : Forces 6 ⟨1072448000,1253648,33287289240⟩ :=
  certify 272 (b 9 (b 13 (b 16 (b 17 (b 20 (v c6_776) (v c6_799)) (b 20 (v c6_780) (v c6_804))) (b 17 (b 20 (u 65536) (v c6_822)) (b 20 (u 65536) (v c6_823)))) (b 16 (b 17 (u 8192) (b 20 (v c6_793) (v c6_812))) (b 17 (u 8192) (b 20 (u 65536) (v c6_825))))) e) (by decide +kernel)

theorem c6_827 : Forces 6 ⟨1036804608,35787024,33322899864⟩ :=
  certify 4368 (b 9 (b 13 (b 17 (b 21 (v c6_770) (b 25 (u 2097152) (v c6_776))) (b 21 (u 131072) (b 25 (v c6_777) (v c6_780)))) (b 17 (u 8192) (b 21 (v c6_782) (b 25 (v c6_784) (v c6_793))))) (b 13 (u 512) e)) (by decide +kernel)

theorem c6_828 : Forces 6 ⟨562585600,272896768,26179148696⟩ :=
  certify 4352 (b 13 (b 9 (b 18 (u 16384) (b 22 (b 28 (v c6_166) (v c6_167)) (b 28 (u 4194304) (v c6_168)))) (u 512)) e) (by decide +kernel)

theorem c6_829 : Forces 6 ⟨965239296,71569680,32319609240⟩ :=
  certify 67108864 (b 27 (b 4 (b 8 (b 12 (b 18 (v c6_492) (b 22 (v c6_493) (v c6_494))) (u 4096)) (b 12 (u 256) (b 18 (u 256) (b 22 (v c6_608) (v c6_828))))) (b 8 (u 16) (b 12 (b 18 (v c6_164) (b 22 (v c6_165) (v c6_169))) (b 18 (u 4096) (b 22 (v c6_577) (v c6_578)))))) e) (by decide +kernel)

theorem c6_830 : Forces 6 ⟨965501440,71438608,32319412632⟩ :=
  certify 131072 (b 18 (b 4 (b 8 (b 12 (b 22 (v c6_496) (b 26 (u 4194304) (v c6_497))) (u 4096)) (u 256)) (b 8 (u 16) (b 12 (b 22 (v c6_175) (b 26 (u 4194304) (v c6_176))) (u 4096)))) e) (by decide +kernel)

theorem c6_831 : Forces 6 ⟨969695744,69341456,32316266904⟩ :=
  certify 2228224 (b 18 (b 4 (b 8 (b 12 (b 22 (v c6_496) (b 26 (u 4194304) (v c6_497))) (u 4096)) (u 256)) (b 8 (u 16) (b 12 (b 22 (v c6_175) (b 26 (u 4194304) (v c6_176))) (u 4096)))) (b 22 (b 4 (b 8 (v c6_501) (b 12 (u 256) (v c6_609))) (b 8 (u 16) (b 12 (v c6_181) (v c6_626)))) e)) (by decide +kernel)

theorem c6_832 : Forces 6 ⟨1070359040,3281168,33289378200⟩ :=
  certify 1048576 (b 25 (b 4 (b 8 (b 12 (b 17 (v c6_588) (b 21 (v c6_590) (v c6_595))) (u 4096)) (b 12 (u 256) (b 17 (v c6_597) (b 21 (v c6_603) (v c6_613))))) (b 8 (u 16) (b 12 (b 17 (v c6_495) (b 21 (v c6_498) (v c6_503))) (b 17 (v c6_829) (b 21 (v c6_830) (v c6_831)))))) e) (by decide +kernel)

theorem c6_833 : Forces 6 ⟨17432576,549801984,18134465152⟩ :=
  certify 545259520 (b 24 (u 524288) e) (by decide +kernel)

theorem c6_834 : Forces 6 ⟨17694720,549548032,18134203264⟩ :=
  certify 16384 (b 19 (u 16777216) e) (by decide +kernel)

theorem c6_835 : Forces 6 ⟨17711104,549532160,18134186896⟩ :=
  certify 545268224 (b 14 (u 524288) (b 18 (u 16384) (b 24 (u 16384) e))) (by decide +kernel)

theorem c6_836 : Forces 6 ⟨831406080,138490368,30272502672⟩ :=
  certify 134217728 (b 28 (b 9 (b 12 (b 13 (u 131072) (v c6_442)) (b 13 (b 16 (u 4096) (b 22 (u 4096) (v c6_833))) (b 16 (u 4096) (b 22 (u 4096) (v c6_834))))) (b 12 (b 13 (u 512) (v c6_183)) (b 13 (u 512) (b 16 (u 4096) (b 22 (u 4096) (v c6_835)))))) e) (by decide +kernel)

theorem c6_837 : Forces 6 ⟨835600384,136393216,30269356944⟩ :=
  certify 2097152 (b 22 (b 9 (b 12 (b 13 (u 131072) (b 16 (b 27 (v c6_443) (v c6_592)) (u 65536))) (u 4096)) (b 12 (b 13 (u 512) (b 16 (b 27 (v c6_593) (v c6_502)) (u 65536))) (u 4096))) e) (by decide +kernel)

theorem c6_838 : Forces 6 ⟨17702912,549540096,18134195080⟩ :=
  certify 545259520 (b 18 (u 8192) (b 24 (u 524288) e)) (by decide +kernel)

theorem c6_839 : Forces 6 ⟨17719296,549524224,18134178712⟩ :=
  certify 545260032 (b 14 (u 8192) (b 18 (u 8192) (b 24 (u 524288) e))) (by decide +kernel)

theorem c6_840 : Forces 6 ⟨831414272,138482432,30272494488⟩ :=
  certify 134217728 (b 28 (b 8 (b 9 (b 12 (v c6_442) (b 16 (u 4096) (b 22 (u 4096) (v c6_834)))) (b 12 (v c6_183) (b 16 (u 4096) (b 22 (u 4096) (v c6_835))))) (b 9 (b 12 (u 256) (b 16 (v c6_599) (b 22 (u 65536) (v c6_838)))) (b 12 (u 256) (b 16 (v c6_601) (b 22 (u 65536) (v c6_839)))))) e) (by decide +kernel)

theorem c6_841 : Forces 6 ⟨835608576,136385280,30269348760⟩ :=
  certify 2097152 (b 22 (b 8 (b 9 (b 12 (b 16 (b 27 (v c6_443) (v c6_592)) (u 65536)) (u 4096)) (b 12 (b 16 (b 27 (v c6_593) (v c6_502)) (u 65536)) (u 4096))) (b 9 (b 12 (u 256) (b 16 (b 27 (v c6_606) (v c6_607)) (u 65536))) (b 12 (u 256) (b 16 (b 27 (v c6_610) (v c6_611)) (u 65536))))) e) (by decide +kernel)

theorem c6_842 : Forces 6 ⟨831275520,138551568,30272598424⟩ :=
  certify 134217728 (b 28 (b 4 (b 8 (b 13 (u 512) (b 17 (v c6_182) (v c6_183))) (u 256)) (b 8 (u 16) (b 13 (v c6_184) (b 17 (v c6_185) (v c6_186))))) e) (by decide +kernel)

theorem c6_843 : Forces 6 ⟨835469824,136454416,30269452696⟩ :=
  certify 2097152 (b 22 (b 4 (b 8 (b 13 (u 512) (b 17 (b 27 (v c6_493) (v c6_501)) (b 27 (v c6_593) (v c6_502)))) (u 256)) (b 8 (u 16) (b 13 (b 17 (b 27 (v c6_153) (v c6_160)) (u 131072)) (b 17 (b 27 (v c6_165) (v c6_181)) (b 27 (v c6_441) (v c6_187)))))) e) (by decide +kernel)

theorem c6_844 : Forces 6 ⟨537411584,285483520,26198029072⟩ :=
  certify 8704 (b 14 (u 524288) e) (by decide +kernel)

theorem c6_845 : Forces 6 ⟨537419776,285479680,26198023064⟩ :=
  certify 512 (b 14 (u 8192) e) (by decide +kernel)

theorem c6_846 : Forces 6 ⟨831283712,138547472,30272592280⟩ :=
  certify 4194304 (b 23 (b 4 (b 8 (v c6_844) (b 12 (u 256) (v c6_845))) (b 8 (u 16) (b 12 (v c6_624) (v c6_625)))) e) (by decide +kernel)

theorem c6_847 : Forces 6 ⟨835478016,136450320,30269446552⟩ :=
  certify 2228224 (b 18 (b 4 (b 8 (b 12 (b 22 (b 27 (v c6_492) (v c6_496)) (u 4194304)) (u 4096)) (u 256)) (b 8 (u 16) (b 12 (b 22 (b 27 (v c6_164) (v c6_175)) (u 4194304)) (u 4096)))) (b 22 (b 4 (b 8 (b 12 (b 27 (v c6_493) (v c6_501)) (u 4096)) (b 12 (u 256) (b 27 (v c6_608) (v c6_609)))) (b 8 (u 16) (b 12 (b 27 (v c6_165) (v c6_181)) (b 27 (v c6_577) (v c6_626))))) e)) (by decide +kernel)

theorem c6_848 : Forces 6 ⟨831258624,138567680,30272615168⟩ :=
  certify 139264 (b 18 (b 14 (b 22 (b 27 (v c6_499) (v c6_500)) (u 4194304)) (u 16384)) e) (by decide +kernel)

theorem c6_849 : Forces 6 ⟨562954240,272723968,26178878336⟩ :=
  certify 69632 (b 17 (b 13 (b 14 (b 22 (u 262144) (b 28 (u 262144) (v c6_585))) (b 22 (b 28 (v c6_166) (v c6_167)) (b 28 (u 4194304) (v c6_168)))) (u 8192)) e) (by decide +kernel)

theorem c6_850 : Forces 6 ⟨831389696,138506240,30272519040⟩ :=
  certify 8192 (b 18 (u 131072) e) (by decide +kernel)

theorem c6_851 : Forces 6 ⟨562831360,272781568,26178968456⟩ :=
  certify 4352 (b 13 (b 14 (b 17 (b 22 (u 262144) (b 28 (u 262144) (v c6_585))) (u 131072)) (b 17 (b 22 (b 28 (v c6_166) (v c6_167)) (b 28 (u 4194304) (v c6_168))) (u 131072))) e) (by decide +kernel)

theorem c6_852 : Forces 6 ⟨831266816,138563840,30272609160⟩ :=
  certify 131072 (b 18 (u 8192) e) (by decide +kernel)

theorem c6_853 : Forces 6 ⟨562962432,272716032,26178870152⟩ :=
  certify 69888 (b 13 (b 14 (b 17 (b 22 (u 262144) (b 28 (u 262144) (v c6_585))) (u 131072)) (b 17 (b 22 (b 28 (v c6_166) (v c6_167)) (b 28 (u 4194304) (v c6_168))) (u 131072))) (b 17 (u 8192) e)) (by decide +kernel)

theorem c6_854 : Forces 6 ⟨831397888,138498304,30272510856⟩ :=
  certify 4280576 (b 13 (u 262144) (b 17 (u 8192) (b 19 (u 8192) (b 23 (u 8192) e)))) (by decide +kernel)

theorem c6_855 : Forces 6 ⟨831414784,138481936,30272493976⟩ :=
  certify 16 (b 9 (b 8 (b 12 (b 16 (b 22 (b 27 (v c6_443) (v c6_592)) (b 27 (v c6_444) (v c6_848))) (u 65536)) (b 16 (u 4096) (b 22 (u 4096) (b 27 (v c6_849) (v c6_850))))) (b 12 (u 256) (b 16 (b 22 (b 27 (v c6_606) (v c6_607)) (b 27 (v c6_851) (v c6_852))) (b 22 (u 65536) (b 27 (v c6_853) (v c6_854)))))) e) (by decide +kernel)

theorem c6_856 : Forces 6 ⟨835609088,136384784,30269348248⟩ :=
  certify 2097168 (b 9 (b 8 (b 12 (b 16 (b 22 (b 27 (v c6_443) (v c6_592)) (b 27 (v c6_444) (v c6_848))) (u 65536)) (b 16 (u 4096) (b 22 (u 4096) (b 27 (v c6_849) (v c6_850))))) (b 12 (u 256) (b 16 (b 22 (b 27 (v c6_606) (v c6_607)) (b 27 (v c6_851) (v c6_852))) (b 22 (u 65536) (b 27 (v c6_853) (v c6_854)))))) (b 22 (b 8 (b 12 (b 16 (b 27 (v c6_593) (v c6_502)) (u 65536)) (u 4096)) (b 12 (u 256) (b 16 (b 27 (v c6_610) (v c6_611)) (u 65536)))) e)) (by decide +kernel)

theorem c6_857 : Forces 6 ⟨1036935680,35721488,33322801560⟩ :=
  certify 33554432 (b 26 (b 4 (b 8 (b 12 (b 16 (b 21 (v c6_589) (v c6_594)) (u 65536)) (b 16 (u 4096) (b 21 (v c6_836) (v c6_837)))) (b 12 (u 256) (b 16 (b 21 (v c6_602) (v c6_612)) (b 21 (v c6_840) (v c6_841))))) (b 8 (u 16) (b 12 (b 16 (b 21 (v c6_842) (v c6_843)) (u 65536)) (b 16 (b 21 (v c6_846) (v c6_847)) (b 21 (v c6_855) (v c6_856)))))) e) (by decide +kernel)

theorem c6_858 : Forces 6 ⟨562167808,273485824,26179664000⟩ :=
  certify 524288 (b 24 (u 8388608) e) (by decide +kernel)

theorem c6_859 : Forces 6 ⟨562692096,272977920,26179140224⟩ :=
  certify 268451840 (b 19 (u 16777216) (b 23 (u 524288) (b 29 (u 524288) e))) (by decide +kernel)

theorem c6_860 : Forces 6 ⟨965345280,71651328,32319601280⟩ :=
  certify 67108864 (b 27 (b 12 (u 131072) (b 14 (b 16 (u 4096) (b 18 (u 4096) (b 22 (u 4096) (v c6_858)))) (b 16 (u 4096) (b 18 (u 4096) (b 22 (u 4096) (v c6_859)))))) e) (by decide +kernel)

theorem c6_861 : Forces 6 ⟨969539584,69554176,32316455552⟩ :=
  certify 67108864 (b 27 (b 12 (u 131072) (b 14 (b 16 (u 4096) (b 18 (u 4096) (v c6_858))) (b 16 (u 4096) (b 18 (u 4096) (v c6_859))))) e) (by decide +kernel)

theorem c6_862 : Forces 6 ⟨813826048,155521024,30290065536⟩ :=
  certify 134217728 (b 28 (u 8388608) e) (by decide +kernel)

theorem c6_863 : Forces 6 ⟨948043776,88412160,32336885888⟩ :=
  certify 83886080 (b 23 (u 268435456) (b 27 (u 8388608) (b 29 (u 8388608) e))) (by decide +kernel)

theorem c6_864 : Forces 6 ⟨830603264,139268096,30273304704⟩ :=
  certify 134742016 (b 24 (u 8388608) (b 28 (u 8388608) e)) (by decide +kernel)

theorem c6_865 : Forces 6 ⟨1036648448,35999744,33323088512⟩ :=
  certify 35667968 (b 19 (b 12 (u 131072) (b 16 (u 4096) (b 18 (u 4096) (b 22 (u 4096) (b 26 (v c6_862) (v c6_863)))))) (b 22 (u 131072) (b 26 (b 12 (u 131072) (b 16 (u 4096) (b 18 (u 4096) (v c6_864)))) e))) (by decide +kernel)

theorem c6_866 : Forces 6 ⟨553910272,277487616,26185789696⟩ :=
  certify 268435456 (b 29 (u 16777216) e) (by decide +kernel)

theorem c6_867 : Forces 6 ⟨562429952,273231872,26179402112⟩ :=
  certify 8192 (b 18 (u 131072) e) (by decide +kernel)

theorem c6_868 : Forces 6 ⟨965607424,71397376,32319339392⟩ :=
  certify 67108864 (b 27 (b 12 (b 13 (u 131072) (b 14 (b 16 (b 22 (v c6_866) (v c6_783)) (u 65536)) (b 16 (b 22 (v c6_443) (v c6_444)) (u 65536)))) (b 13 (b 14 (b 16 (u 4096) (b 22 (u 4096) (v c6_858))) (b 16 (u 4096) (b 22 (u 4096) (v c6_859)))) (b 14 (b 16 (u 4096) (b 22 (u 4096) (v c6_867))) (b 16 (u 4096) (b 22 (u 4096) (v c6_849)))))) e) (by decide +kernel)

theorem c6_869 : Forces 6 ⟨969801728,69300224,32316193664⟩ :=
  certify 67108864 (b 27 (b 12 (b 13 (u 131072) (b 14 (v c6_783) (v c6_444))) (b 13 (b 14 (b 16 (u 4096) (v c6_858)) (b 16 (u 4096) (v c6_859))) (b 14 (b 16 (u 4096) (v c6_867)) (b 16 (u 4096) (v c6_849))))) e) (by decide +kernel)

theorem c6_870 : Forces 6 ⟨1036910592,35745792,33322826624⟩ :=
  certify 8192 (b 18 (b 12 (b 14 (b 16 (b 21 (u 131072) (b 25 (v c6_787) (v c6_792))) (u 65536)) (u 16384)) (u 4096)) e) (by decide +kernel)

theorem c6_871 : Forces 6 ⟨965623808,71381504,32319323024⟩ :=
  certify 67117568 (b 14 (b 12 (u 131072) (b 16 (u 4096) (b 18 (u 4096) (b 22 (u 4096) (b 27 (v c6_858) (v c6_864)))))) (b 18 (u 16384) (b 27 (b 12 (u 131072) (b 16 (u 4096) (b 22 (u 4096) (v c6_859)))) e))) (by decide +kernel)

theorem c6_872 : Forces 6 ⟨969818112,69284352,32316177296⟩ :=
  certify 2097152 (b 22 (b 9 (b 12 (b 13 (u 131072) (v c6_592)) (u 4096)) (b 12 (b 13 (u 512) (v c6_502)) (u 4096))) e) (by decide +kernel)

theorem c6_873 : Forces 6 ⟨1072587264,1118480,33287149976⟩ :=
  certify 1048848 (b 9 (b 12 (b 13 (b 16 (b 21 (u 131072) (b 25 (v c6_777) (v c6_780))) (u 65536)) (b 16 (b 21 (v c6_782) (b 25 (v c6_784) (v c6_793))) (u 65536))) (b 13 (b 16 (u 4096) (b 21 (v c6_860) (b 25 (v c6_861) (v c6_865)))) (b 16 (u 4096) (b 21 (v c6_868) (b 25 (v c6_869) (v c6_870)))))) (b 13 (u 512) (b 21 (b 12 (v c6_590) (b 16 (u 4096) (v c6_871))) (b 25 (b 12 (v c6_595) (b 16 (u 4096) (v c6_872))) e)))) (by decide +kernel)

theorem c6_874 : Forces 6 ⟨1072587288,1118468,33287149958⟩ :=
  certify 4 (b 3 (b 8 (u 16) (b 12 (b 16 (b 20 (v c6_794) (v c6_813)) (b 20 (u 65536) (v c6_826))) (b 16 (b 20 (v c6_827) (v c6_832)) (b 20 (v c6_857) (v c6_873))))) e) (by decide +kernel)

theorem c6_875 : Forces 6 ⟨1072168976,1524232,33287568140⟩ :=
  certify 131072 (b 22 (b 3 (u 16) (b 9 (u 8) (b 14 (b 16 (b 18 (b 20 (v c6_473) (v c6_309)) (u 262144)) (u 65536)) (b 16 (b 18 (u 16384) (b 20 (v c6_474) (v c6_483))) (u 65536))))) e) (by decide +kernel)

theorem c6_876 : Forces 6 ⟨1073217552,508424,33286520588⟩ :=
  certify 131072 (b 22 (b 3 (u 16) (b 9 (u 8) (b 14 (b 15 (v c6_309) (v c6_311)) (b 15 (b 16 (b 18 (u 16384) (v c6_483)) (u 65536)) (b 16 (b 18 (u 16384) (v c6_531)) (u 65536)))))) e) (by decide +kernel)

theorem c6_877 : Forces 6 ⟨738197520,325059080,33621230348⟩ :=
  certify 35651584 (b 26 (u 134217728) e) (by decide +kernel)

theorem c6_878 : Forces 6 ⟨771751952,292553224,33587708684⟩ :=
  certify 2097152 (b 26 (u 33554432) e) (by decide +kernel)

theorem c6_879 : Forces 6 ⟨1040187408,32506376,33319535372⟩ :=
  certify 8388608 (b 28 (u 536870912) e) (by decide +kernel)

theorem c6_880 : Forces 6 ⟨1056964624,16253448,33302758156⟩ :=
  certify 2097152 (b 26 (u 33554432) e) (by decide +kernel)

theorem c6_881 : Forces 6 ⟨773849104,290521608,33585613580⟩ :=
  certify 5308416 (b 21 (u 67108864) (b 25 (u 2097152) (b 27 (u 2097152) e))) (by decide +kernel)

theorem c6_882 : Forces 6 ⟨201326608,308281864,16960930572⟩ :=
  certify 272629760 (b 27 (u 67108864) e) (by decide +kernel)

theorem c6_883 : Forces 6 ⟨234881040,275776008,16927408908⟩ :=
  certify 2097152 (b 26 (u 33554432) e) (by decide +kernel)

theorem c6_884 : Forces 6 ⟨236978192,273744392,16925313804⟩ :=
  certify 273743872 (b 21 (u 67108864) (b 25 (u 2097152) (b 27 (u 2097152) e))) (by decide +kernel)

theorem c6_885 : Forces 6 ⟨1042284560,30474760,33317440268⟩ :=
  certify 16777216 (b 29 (b 3 (u 16) (b 9 (u 8) (b 16 (b 20 (b 22 (u 268435456) (v c6_882)) (b 22 (u 268435456) (v c6_883))) (b 20 (u 65536) (b 22 (u 65536) (v c6_884)))))) e) (by decide +kernel)

theorem c6_886 : Forces 6 ⟨1059061776,14221832,33300663052⟩ :=
  certify 8912896 (b 24 (u 536870912) (b 28 (u 16777216) e)) (by decide +kernel)

theorem c6_887 : Forces 6 ⟨1010827280,60949000,33348866828⟩ :=
  certify 44171264 (b 22 (u 134217728) (b 26 (u 4194304) (b 28 (u 4194304) e))) (by decide +kernel)

theorem c6_888 : Forces 6 ⟨1044381712,28443144,33315345164⟩ :=
  certify 10616832 (b 22 (u 134217728) (b 26 (u 4194304) (b 28 (u 4194304) e))) (by decide +kernel)

theorem c6_889 : Forces 6 ⟨205520912,312607240,16973779724⟩ :=
  certify 268435456 (b 27 (u 4194304) e) (by decide +kernel)

theorem c6_890 : Forces 6 ⟨239075344,280101384,16940258060⟩ :=
  certify 268435456 (b 27 (u 4194304) e) (by decide +kernel)

theorem c6_891 : Forces 6 ⟨241172496,278069768,16938162956⟩ :=
  certify 268500992 (b 21 (u 4194304) (b 27 (u 2097152) e)) (by decide +kernel)

theorem c6_892 : Forces 6 ⟨1046478864,26411528,33313250060⟩ :=
  certify 16777216 (b 29 (b 3 (u 16) (b 9 (u 8) (b 16 (b 17 (b 20 (v c6_882) (v c6_883)) (b 20 (b 23 (u 131072) (v c6_889)) (b 23 (u 131072) (v c6_890)))) (b 17 (b 20 (u 65536) (v c6_884)) (b 20 (u 65536) (b 23 (u 131072) (v c6_891))))))) e) (by decide +kernel)

theorem c6_893 : Forces 6 ⟨1072300048,1397256,33287437196⟩ :=
  certify 282624 (b 17 (b 3 (u 16) (b 9 (u 8) (b 16 (b 19 (b 20 (b 23 (v c6_877) (v c6_642)) (b 23 (v c6_878) (v c6_879))) (b 20 (b 23 (u 524288) (v c6_636)) (b 23 (u 524288) (v c6_880)))) (b 19 (b 20 (u 65536) (b 23 (v c6_881) (v c6_885))) (b 20 (u 65536) (b 23 (u 524288) (v c6_886))))))) (b 19 (b 3 (u 16) (b 9 (u 8) (b 16 (b 20 (b 23 (u 131072) (v c6_887)) (b 23 (u 131072) (v c6_888))) (b 20 (u 65536) (b 23 (u 131072) (v c6_892)))))) (b 23 (u 131072) e))) (by decide +kernel)

theorem c6_894 : Forces 6 ⟨402653200,616563208,32881656588⟩ :=
  certify 545259520 (b 28 (u 134217728) e) (by decide +kernel)

theorem c6_895 : Forces 6 ⟨469762064,585105928,33889403660⟩ :=
  certify 4194304 (b 27 (u 67108864) e) (by decide +kernel)

theorem c6_896 : Forces 6 ⟨406847504,614597128,32878580492⟩ :=
  certify 67108864 (b 27 (u 4194304) e) (by decide +kernel)

theorem c6_897 : Forces 6 ⟨473956368,581042696,33885213452⟩ :=
  certify 581042176 (b 22 (u 134217728) (b 26 (u 4194304) (b 28 (u 4194304) e))) (by decide +kernel)

theorem c6_898 : Forces 6 ⟨1027604496,44696072,33332089612⟩ :=
  certify 524288 (b 24 (b 3 (u 16) (b 9 (u 8) (b 17 (b 21 (b 23 (u 536870912) (v c6_894)) (b 23 (u 536870912) (b 25 (u 2097152) (v c6_895)))) (b 21 (u 131072) (b 23 (u 131072) (b 25 (v c6_896) (v c6_897))))))) e) (by decide +kernel)

theorem c6_899 : Forces 6 ⟨1035993104,36569608,33323709196⟩ :=
  certify 524288 (b 24 (b 3 (u 16) (b 9 (u 8) (b 17 (b 18 (b 21 (v c6_894) (b 25 (u 2097152) (v c6_895))) (u 262144)) (b 18 (b 21 (u 131072) (b 25 (v c6_896) (v c6_897))) (u 262144))))) e) (by decide +kernel)

theorem c6_900 : Forces 6 ⟨1036517392,36061704,33323184908⟩ :=
  certify 131072 (b 22 (b 3 (u 16) (b 9 (u 8) (b 14 (b 18 (b 21 (u 67108864) (b 25 (u 2097152) (v c6_473))) (u 262144)) (b 18 (u 16384) (b 21 (u 67108864) (b 25 (u 2097152) (v c6_474))))))) e) (by decide +kernel)

theorem c6_901 : Forces 6 ⟨402784272,616894984,32882162572⟩ :=
  certify 545259520 (b 28 (u 134217728) e) (by decide +kernel)

theorem c6_902 : Forces 6 ⟨406978576,614797832,32879016844⟩ :=
  certify 67108864 (b 27 (u 268435456) e) (by decide +kernel)

theorem c6_903 : Forces 6 ⟨474087440,581243400,33885649804⟩ :=
  certify 580911104 (b 22 (u 131072) (b 26 (u 134217728) (b 28 (u 67108864) e))) (by decide +kernel)

theorem c6_904 : Forces 6 ⟨1036124176,36508168,33323613068⟩ :=
  certify 524288 (b 24 (b 3 (u 16) (b 9 (u 8) (b 12 (b 16 (b 18 (b 21 (u 131072) (b 25 (v c6_896) (v c6_897))) (u 262144)) (u 65536)) (b 16 (u 4096) (b 18 (u 4096) (b 21 (v c6_901) (b 25 (v c6_902) (v c6_903)))))))) e) (by decide +kernel)

theorem c6_905 : Forces 6 ⟨813826064,155521544,30290082700⟩ :=
  certify 134217728 (b 28 (u 8388608) e) (by decide +kernel)

theorem c6_906 : Forces 6 ⟨948043792,88412680,32336903052⟩ :=
  certify 83886080 (b 23 (u 268435456) (b 27 (u 8388608) (b 29 (u 8388608) e))) (by decide +kernel)

theorem c6_907 : Forces 6 ⟨830603280,139268616,30273305484⟩ :=
  certify 134742016 (b 24 (u 8388608) (b 28 (u 8388608) e)) (by decide +kernel)

theorem c6_908 : Forces 6 ⟨1036648464,36000264,33323088780⟩ :=
  certify 35667968 (b 19 (b 3 (u 16) (b 9 (u 8) (b 12 (u 131072) (b 16 (u 4096) (b 18 (u 4096) (b 22 (u 4096) (b 26 (v c6_905) (v c6_906)))))))) (b 22 (u 131072) (b 26 (b 3 (u 16) (b 9 (u 8) (b 12 (u 131072) (b 16 (u 4096) (b 18 (u 4096) (v c6_907)))))) e))) (by decide +kernel)

theorem c6_909 : Forces 6 ⟨1073348624,381448,33286389644⟩ :=
  certify 32768 (b 20 (b 3 (u 16) (b 9 (u 8) (b 12 (b 14 (b 16 (b 18 (v c6_898) (v c6_899)) (u 65536)) (b 16 (b 18 (u 16384) (v c6_900)) (u 65536))) (b 14 (b 16 (u 4096) (b 18 (u 4096) (v c6_904))) (b 16 (u 4096) (b 18 (u 4096) (v c6_908))))))) e) (by decide +kernel)

theorem c6_910 : Forces 6 ⟨1073635864,102660,33286102406⟩ :=
  certify 260 (b 3 (u 16) (b 9 (u 8) (b 13 (b 12 (b 15 (b 16 (v c6_635) (v c6_875)) (b 16 (v c6_647) (v c6_876))) (b 15 (b 16 (u 4096) (v c6_893)) (b 16 (u 4096) (v c6_909)))) e))) (by decide +kernel)

theorem c6_911 : Forces 6 ⟨1070350352,3285512,33289384716⟩ :=
  certify 1048576 (b 25 (b 3 (u 16) (b 9 (u 8) (b 13 (b 17 (v c6_135) (b 21 (u 131072) (v c6_138))) (b 17 (v c6_142) (b 21 (v c6_145) (v c6_151)))))) e) (by decide +kernel)

theorem c6_912 : Forces 6 ⟨922763280,146285064,33436840716⟩ :=
  certify 2097152 (b 26 (u 33554432) e) (by decide +kernel)

theorem c6_913 : Forces 6 ⟨1056981008,16261640,33302754060⟩ :=
  certify 2097152 (b 26 (u 33554432) e) (by decide +kernel)

theorem c6_914 : Forces 6 ⟨923811856,145269256,33435793164⟩ :=
  certify 2129920 (b 20 (u 33554432) (b 26 (u 1048576) e)) (by decide +kernel)

theorem c6_915 : Forces 6 ⟨1058029584,15245832,33301706508⟩ :=
  certify 2129920 (b 20 (u 33554432) (b 26 (u 1048576) e)) (by decide +kernel)

theorem c6_916 : Forces 6 ⟨856178704,211034632,33503490828⟩ :=
  certify 262144 (b 19 (u 16384) e) (by decide +kernel)

theorem c6_917 : Forces 6 ⟨923287568,146022920,33436447500⟩ :=
  certify 2097152 (b 26 (u 33554432) e) (by decide +kernel)

theorem c6_918 : Forces 6 ⟨924336144,145007112,33435399948⟩ :=
  certify 262144 (b 19 (u 16384) e) (by decide +kernel)

theorem c6_919 : Forces 6 ⟨1071398928,2269704,33288337164⟩ :=
  certify 131072 (b 18 (b 3 (u 16) (b 9 (u 8) (b 13 (u 16384) (b 15 (b 21 (b 22 (v c6_537) (v c6_538)) (b 22 (v c6_912) (v c6_913))) (b 21 (u 32768) (b 22 (v c6_914) (v c6_915))))))) (b 22 (b 3 (u 16) (b 9 (u 8) (b 13 (b 15 (b 21 (v c6_482) (v c6_483)) (b 21 (u 32768) (v c6_531))) (b 15 (b 21 (v c6_916) (v c6_917)) (b 21 (u 32768) (v c6_918)))))) e)) (by decide +kernel)

theorem c6_920 : Forces 6 ⟨1070359056,3281160,33289378188⟩ :=
  certify 1048576 (b 25 (b 3 (b 8 (u 16) (b 12 (b 17 (v c6_495) (b 21 (v c6_498) (v c6_503))) (b 17 (v c6_829) (b 21 (v c6_830) (v c6_831))))) (b 8 (b 12 (b 17 (v c6_142) (b 21 (v c6_145) (v c6_151))) (u 4096)) (b 12 (b 17 (v c6_173) (b 21 (v c6_180) (v c6_193))) (b 17 (v c6_583) (b 21 (v c6_584) (v c6_614)))))) e) (by decide +kernel)

theorem c6_921 : Forces 6 ⟨1071407632,2265352,33288330636⟩ :=
  certify 4352 (b 9 (u 16) (b 13 (b 3 (u 16) (b 15 (b 17 (b 21 (v c6_633) (v c6_634)) (b 21 (u 131072) (v c6_635))) (b 17 (b 21 (u 32768) (v c6_646)) (b 21 (u 32768) (v c6_647))))) e)) (by decide +kernel)

theorem c6_922 : Forces 6 ⟨1073701400,39172,33286036934⟩ :=
  certify 2048 (b 16 (b 2 (b 8 (b 12 (b 15 (v c6_911) (v c6_919)) (u 4096)) (b 12 (b 15 (v c6_504) (v c6_541)) (b 15 (v c6_920) (v c6_921)))) (b 8 (u 4) (b 12 (b 15 (v c6_222) (v c6_224)) (b 15 (v c6_629) (v c6_670))))) e) (by decide +kernel)

theorem c6_923 : Forces 6 ⟨1073705884,34882,33286032483⟩ :=
  certify 64 (b 7 (b 1 (b 11 (b 15 (v c6_874) (v c6_910)) (b 15 (u 2048) (v c6_922))) (u 2)) e) (by decide +kernel)

theorem c6_924 : Forces 6 ⟨1072587544,1118340,33287149766⟩ :=
  certify 4 (b 3 (b 7 (b 12 (b 16 (b 20 (v c6_794) (v c6_813)) (b 20 (u 65536) (v c6_826))) (b 16 (b 20 (v c6_827) (v c6_832)) (b 20 (v c6_857) (v c6_873)))) (u 128)) e) (by decide +kernel)

theorem c6_925 : Forces 6 ⟨1036804624,35787016,33322899852⟩ :=
  certify 4352 (b 9 (u 16) (b 13 (b 3 (u 16) (b 17 (b 21 (v c6_135) (b 25 (u 2097152) (v c6_645))) (b 21 (u 131072) (b 25 (v c6_138) (v c6_900))))) e)) (by decide +kernel)

theorem c6_926 : Forces 6 ⟨17432592,549802504,18134465420⟩ :=
  certify 545259520 (b 24 (u 524288) e) (by decide +kernel)

theorem c6_927 : Forces 6 ⟨17711120,549532168,18134186892⟩ :=
  certify 545267712 (b 14 (u 524288) (b 18 (u 16384) (b 24 (u 16384) e))) (by decide +kernel)

theorem c6_928 : Forces 6 ⟨831406096,138490376,30272502668⟩ :=
  certify 134217728 (b 28 (b 3 (u 16) (b 9 (u 8) (b 12 (b 13 (u 131072) (v c6_149)) (b 13 (b 16 (u 4096) (b 22 (u 4096) (v c6_926))) (b 16 (u 4096) (b 22 (u 4096) (v c6_927))))))) e) (by decide +kernel)

theorem c6_929 : Forces 6 ⟨835600400,136393224,30269356940⟩ :=
  certify 2097152 (b 22 (b 3 (u 16) (b 9 (u 8) (b 12 (b 13 (u 131072) (b 16 (b 27 (v c6_675) (v c6_150)) (u 65536))) (u 4096)))) e) (by decide +kernel)

theorem c6_930 : Forces 6 ⟨831275536,138551560,30272598412⟩ :=
  certify 134217728 (b 28 (b 3 (b 8 (u 16) (b 13 (v c6_184) (b 17 (v c6_185) (v c6_186)))) (b 8 (b 13 (v c6_147) (b 17 (v c6_148) (v c6_149))) (b 13 (v c6_189) (b 17 (v c6_190) (v c6_191))))) e) (by decide +kernel)

theorem c6_931 : Forces 6 ⟨554451472,276963592,26185249164⟩ :=
  certify 256 (b 9 (u 16) e) (by decide +kernel)

theorem c6_932 : Forces 6 ⟨835469840,136454408,30269452684⟩ :=
  certify 2097152 (b 22 (b 3 (b 8 (u 16) (b 13 (b 17 (b 27 (v c6_153) (v c6_160)) (u 131072)) (b 17 (b 27 (v c6_165) (v c6_181)) (b 27 (v c6_441) (v c6_187))))) (b 8 (b 13 (b 17 (b 27 (v c6_133) (v c6_137)) (u 131072)) (b 17 (b 27 (v c6_140) (v c6_146)) (b 27 (v c6_675) (v c6_150)))) (b 13 (b 17 (b 27 (v c6_156) (v c6_162)) (u 131072)) (b 17 (b 27 (v c6_171) (v c6_188)) (b 27 (v c6_931) (v c6_192)))))) e) (by decide +kernel)

theorem c6_933 : Forces 6 ⟨831283728,138547464,30272592268⟩ :=
  certify 4194304 (b 23 (b 3 (b 8 (u 16) (b 12 (v c6_624) (v c6_625))) (b 8 (v c6_704) (b 12 (v c6_453) (v c6_705)))) e) (by decide +kernel)

theorem c6_934 : Forces 6 ⟨835478032,136450312,30269446540⟩ :=
  certify 2228224 (b 18 (b 3 (b 8 (u 16) (b 12 (b 22 (b 27 (v c6_164) (v c6_175)) (u 4194304)) (u 4096))) (b 8 (b 12 (b 22 (b 27 (v c6_139) (v c6_143)) (u 4194304)) (u 4096)) (b 12 (b 22 (b 27 (v c6_170) (v c6_178)) (u 4194304)) (u 4096)))) (b 22 (b 3 (b 8 (u 16) (b 12 (b 27 (v c6_165) (v c6_181)) (b 27 (v c6_577) (v c6_626)))) (b 8 (b 12 (b 27 (v c6_140) (v c6_146)) (u 4096)) (b 12 (b 27 (v c6_171) (v c6_188)) (b 27 (v c6_581) (v c6_622))))) e)) (by decide +kernel)

theorem c6_935 : Forces 6 ⟨831414800,138481928,30272493964⟩ :=
  certify 4259840 (b 17 (b 3 (b 8 (u 16) (b 12 (b 23 (v c6_624) (b 27 (v c6_165) (v c6_181))) (b 23 (v c6_625) (b 27 (v c6_577) (v c6_626))))) (b 8 (b 12 (b 23 (v c6_704) (b 27 (v c6_140) (v c6_146))) (u 4096)) (b 12 (b 23 (v c6_453) (b 27 (v c6_171) (v c6_188))) (b 23 (v c6_705) (b 27 (v c6_581) (v c6_622)))))) (b 23 (u 131072) e)) (by decide +kernel)

theorem c6_936 : Forces 6 ⟨835609104,136384776,30269348236⟩ :=
  certify 136384512 (b 13 (b 3 (b 8 (u 16) (b 17 (b 22 (b 28 (v c6_184) (v c6_153)) (b 28 (u 4194304) (v c6_154))) (u 131072))) (b 8 (b 17 (b 22 (b 28 (v c6_147) (v c6_133)) (b 28 (u 4194304) (v c6_134))) (u 131072)) (b 17 (b 22 (b 28 (v c6_189) (v c6_156)) (b 28 (u 4194304) (v c6_157))) (u 131072)))) (b 17 (b 3 (b 8 (u 16) (b 22 (b 28 (v c6_185) (v c6_165)) (b 28 (u 4194304) (v c6_169)))) (b 8 (b 22 (b 28 (v c6_148) (v c6_140)) (b 28 (u 4194304) (v c6_141))) (b 22 (b 28 (v c6_190) (v c6_171)) (b 28 (u 4194304) (v c6_172))))) (b 22 (b 3 (b 8 (u 16) (b 28 (v c6_186) (v c6_441))) (b 8 (b 28 (v c6_149) (v c6_675)) (b 28 (v c6_191) (v c6_931)))) (b 28 (u 4194304) e)))) (by decide +kernel)

theorem c6_937 : Forces 6 ⟨1036935696,35721480,33322801548⟩ :=
  certify 33554432 (b 26 (b 3 (b 8 (u 16) (b 12 (b 16 (b 21 (v c6_842) (v c6_843)) (u 65536)) (b 16 (b 21 (v c6_846) (v c6_847)) (b 21 (v c6_855) (v c6_856))))) (b 8 (b 12 (b 16 (b 21 (v c6_674) (v c6_676)) (u 65536)) (b 16 (u 4096) (b 21 (v c6_928) (v c6_929)))) (b 12 (b 16 (b 21 (v c6_930) (v c6_932)) (u 65536)) (b 16 (b 21 (v c6_933) (v c6_934)) (b 21 (v c6_935) (v c6_936)))))) e) (by decide +kernel)

theorem c6_938 : Forces 6 ⟨889741824,178524432,33469962648⟩ :=
  certify 8388608 (b 24 (u 536870912) (b 28 (u 536870912) e)) (by decide +kernel)

theorem c6_939 : Forces 6 ⟨889741840,178524424,33469962636⟩ :=
  certify 8388608 (b 24 (u 536870912) (b 28 (u 536870912) e)) (by decide +kernel)

theorem c6_940 : Forces 6 ⟨889742096,178524296,33469962444⟩ :=
  certify 8388608 (b 24 (u 536870912) (b 28 (u 536870912) e)) (by decide +kernel)

theorem c6_941 : Forces 6 ⟨1036804880,35786888,33322899660⟩ :=
  certify 131072 (b 18 (b 3 (b 7 (b 12 (b 21 (b 22 (u 67108864) (v c6_176)) (b 22 (b 25 (u 2097152) (v c6_511)) (b 25 (u 2097152) (v c6_512)))) (u 4096)) (u 128)) (b 7 (b 12 (b 21 (b 22 (u 67108864) (v c6_179)) (b 22 (b 25 (u 2097152) (v c6_515)) (b 25 (u 2097152) (v c6_516)))) (u 4096)) (b 12 (b 21 (b 22 (u 67108864) (v c6_231)) (b 22 (b 25 (u 2097152) (v c6_517)) (b 25 (u 2097152) (v c6_518)))) (u 4096)))) (b 22 (b 3 (b 7 (b 12 (b 21 (u 67108864) (b 25 (u 2097152) (v c6_519))) (b 21 (u 67108864) (b 25 (u 2097152) (v c6_938)))) (u 128)) (b 7 (b 12 (b 21 (u 67108864) (b 25 (u 2097152) (v c6_520))) (b 21 (u 67108864) (b 25 (u 2097152) (v c6_939)))) (b 12 (b 21 (u 67108864) (b 25 (u 2097152) (v c6_521))) (b 21 (u 67108864) (b 25 (u 2097152) (v c6_940)))))) e)) (by decide +kernel)

theorem c6_942 : Forces 6 ⟨831275792,138551432,30272598220⟩ :=
  certify 134217728 (b 28 (b 3 (b 7 (b 13 (v c6_184) (b 17 (v c6_185) (v c6_186))) (u 128)) (b 7 (b 13 (v c6_189) (b 17 (v c6_190) (v c6_191))) (b 13 (u 128) (b 17 (v c6_237) (v c6_238))))) e) (by decide +kernel)

theorem c6_943 : Forces 6 ⟨554451728,276963464,26185248972⟩ :=
  certify 8519680 (b 18 (b 3 (b 7 (b 13 (u 524288) (b 24 (u 536870912) (b 28 (u 16777216) (v c6_623)))) (u 128)) (b 7 (b 13 (u 524288) (b 24 (u 536870912) (b 28 (u 16777216) (v c6_462)))) (b 13 (u 128) (b 24 (u 536870912) (b 28 (u 16777216) (v c6_463)))))) (b 24 (u 262144) e)) (by decide +kernel)

theorem c6_944 : Forces 6 ⟨835470096,136454280,30269452492⟩ :=
  certify 2097152 (b 22 (b 3 (b 7 (b 13 (b 17 (b 27 (v c6_153) (v c6_160)) (u 131072)) (b 17 (b 27 (v c6_165) (v c6_181)) (b 27 (v c6_441) (v c6_187)))) (u 128)) (b 7 (b 13 (b 17 (b 27 (v c6_156) (v c6_162)) (u 131072)) (b 17 (b 27 (v c6_171) (v c6_188)) (b 27 (v c6_931) (v c6_192)))) (b 13 (u 128) (b 17 (b 27 (v c6_227) (v c6_233)) (b 27 (v c6_943) (v c6_239)))))) e) (by decide +kernel)

theorem c6_945 : Forces 6 ⟨831283984,138547336,30272592076⟩ :=
  certify 131072 (b 18 (b 3 (b 7 (b 12 (b 22 (b 27 (v c6_164) (v c6_175)) (u 4194304)) (u 4096)) (u 128)) (b 7 (b 12 (b 22 (b 27 (v c6_170) (v c6_178)) (u 4194304)) (u 4096)) (b 12 (b 22 (b 27 (v c6_226) (v c6_230)) (u 4194304)) (u 4096)))) e) (by decide +kernel)

theorem c6_946 : Forces 6 ⟨554197776,277090440,26185439436⟩ :=
  certify 8388608 (b 24 (u 536870912) e) (by decide +kernel)

theorem c6_947 : Forces 6 ⟨16794112,545792272,17998557592⟩ :=
  certify 272 (b 9 (u 16384) e) (by decide +kernel)

theorem c6_948 : Forces 6 ⟨17326592,545526032,17998158232⟩ :=
  certify 266512 (b 9 (u 16384) (b 13 (u 512) (b 19 (u 512) e))) (by decide +kernel)

theorem c6_949 : Forces 6 ⟨17326608,545526024,17998158220⟩ :=
  certify 266496 (b 9 (u 16) (b 13 (u 16384) (b 19 (u 8192) e))) (by decide +kernel)

theorem c6_950 : Forces 6 ⟨25104,790792,26089868⟩ :=
  certify 524288 (b 14 (u 8192) e) (by decide +kernel)

theorem c6_951 : Forces 6 ⟨25360,790664,26089676⟩ :=
  certify 524416 (b 8 (u 8192) (b 14 (u 256) e)) (by decide +kernel)

theorem c6_952 : Forces 6 ⟨17326864,545525896,17998158028⟩ :=
  certify 545259520 (b 24 (b 3 (b 7 (b 12 (v c6_234) (b 18 (u 4096) (v c6_615))) (u 128)) (b 7 (b 12 (v c6_235) (b 18 (u 4096) (v c6_950))) (b 12 (v c6_236) (b 18 (u 4096) (v c6_951))))) e) (by decide +kernel)

theorem c6_953 : Forces 6 ⟨822633232,142872712,30279080140⟩ :=
  certify 134217728 (b 28 (b 3 (b 7 (b 12 (b 18 (b 23 (u 16777216) (v c6_947)) (b 23 (u 536870912) (v c6_185))) (b 18 (u 4096) (b 23 (u 536870912) (v c6_948)))) (u 128)) (b 7 (b 12 (b 18 (b 23 (u 16777216) (v c6_436)) (b 23 (u 536870912) (v c6_190))) (b 18 (u 4096) (b 23 (u 536870912) (v c6_949)))) (b 12 (b 18 (b 23 (u 16777216) (v c6_437)) (b 23 (u 536870912) (v c6_237))) (b 18 (u 4096) (b 23 (u 536870912) (v c6_952)))))) e) (by decide +kernel)

theorem c6_954 : Forces 6 ⟨835478288,136450184,30269446348⟩ :=
  certify 2228224 (b 18 (b 3 (b 7 (b 12 (b 22 (b 27 (v c6_164) (v c6_175)) (u 4194304)) (u 4096)) (u 128)) (b 7 (b 12 (b 22 (b 27 (v c6_170) (v c6_178)) (u 4194304)) (u 4096)) (b 12 (b 22 (b 27 (v c6_226) (v c6_230)) (u 4194304)) (u 4096)))) (b 22 (b 3 (b 7 (b 12 (b 27 (v c6_165) (v c6_181)) (b 27 (v c6_577) (v c6_626))) (u 128)) (b 7 (b 12 (b 27 (v c6_171) (v c6_188)) (b 27 (v c6_581) (v c6_622))) (b 12 (b 27 (v c6_227) (v c6_233)) (b 27 (v c6_946) (v c6_953))))) e)) (by decide +kernel)

theorem c6_955 : Forces 6 ⟨831415056,138481800,30272493772⟩ :=
  certify 134287360 (b 13 (b 3 (b 7 (b 17 (b 22 (b 28 (v c6_184) (v c6_153)) (b 28 (u 4194304) (v c6_154))) (u 131072)) (u 128)) (b 7 (b 17 (b 22 (b 28 (v c6_189) (v c6_156)) (b 28 (u 4194304) (v c6_157))) (u 131072)) (u 128))) (b 17 (b 3 (b 7 (b 22 (b 28 (v c6_185) (v c6_165)) (b 28 (u 4194304) (v c6_169))) (u 128)) (b 7 (b 22 (b 28 (v c6_190) (v c6_171)) (b 28 (u 4194304) (v c6_172))) (b 22 (b 28 (v c6_237) (v c6_227)) (b 28 (u 4194304) (v c6_228))))) (b 28 (b 3 (v c6_186) (b 7 (v c6_191) (v c6_238))) e))) (by decide +kernel)

theorem c6_956 : Forces 6 ⟨835609360,136384648,30269348044⟩ :=
  certify 136384512 (b 13 (b 3 (b 7 (b 17 (b 22 (b 28 (v c6_184) (v c6_153)) (b 28 (u 4194304) (v c6_154))) (u 131072)) (u 128)) (b 7 (b 17 (b 22 (b 28 (v c6_189) (v c6_156)) (b 28 (u 4194304) (v c6_157))) (u 131072)) (u 128))) (b 17 (b 3 (b 7 (b 22 (b 28 (v c6_185) (v c6_165)) (b 28 (u 4194304) (v c6_169))) (u 128)) (b 7 (b 22 (b 28 (v c6_190) (v c6_171)) (b 28 (u 4194304) (v c6_172))) (b 22 (b 28 (v c6_237) (v c6_227)) (b 28 (u 4194304) (v c6_228))))) (b 22 (b 3 (b 7 (b 28 (v c6_186) (v c6_441)) (u 128)) (b 7 (b 28 (v c6_191) (v c6_931)) (b 28 (v c6_238) (v c6_943)))) (b 28 (u 4194304) e)))) (by decide +kernel)

theorem c6_957 : Forces 6 ⟨1036935952,35721352,33322801356⟩ :=
  certify 33554432 (b 26 (b 3 (b 7 (b 12 (b 16 (b 21 (v c6_842) (v c6_843)) (u 65536)) (b 16 (b 21 (v c6_846) (v c6_847)) (b 21 (v c6_855) (v c6_856)))) (u 128)) (b 7 (b 12 (b 16 (b 21 (v c6_930) (v c6_932)) (u 65536)) (b 16 (b 21 (v c6_933) (v c6_934)) (b 21 (v c6_935) (v c6_936)))) (b 12 (b 16 (b 21 (v c6_942) (v c6_944)) (u 65536)) (b 16 (b 21 (v c6_945) (v c6_954)) (b 21 (v c6_955) (v c6_956)))))) e) (by decide +kernel)

theorem c6_958 : Forces 6 ⟨1036796440,35791108,33322905990⟩ :=
  certify 260 (b 3 (u 16) (b 9 (u 8) e)) (by decide +kernel)

theorem c6_959 : Forces 6 ⟨1036517912,36061444,33323184518⟩ :=
  certify 131072 (b 22 (b 2 (b 8 (b 14 (b 18 (b 21 (u 67108864) (b 25 (u 2097152) (v c6_473))) (u 262144)) (b 18 (u 16384) (b 21 (u 67108864) (b 25 (u 2097152) (v c6_474))))) (b 14 (u 256) (b 18 (b 21 (u 67108864) (b 25 (u 2097152) (v c6_475))) (b 21 (u 67108864) (b 25 (u 2097152) (v c6_476)))))) (b 8 (u 4) (b 14 (b 18 (b 21 (u 67108864) (b 25 (u 2097152) (v c6_650))) (u 262144)) (b 18 (b 21 (u 67108864) (b 25 (u 2097152) (v c6_653))) (b 21 (u 67108864) (b 25 (u 2097152) (v c6_654))))))) e) (by decide +kernel)

theorem c6_960 : Forces 6 ⟨1036804632,35787012,33322899846⟩ :=
  certify 4096 (b 13 (b 2 (b 8 (b 17 (b 21 (v c6_135) (b 25 (u 2097152) (v c6_645))) (b 21 (u 131072) (b 25 (v c6_138) (v c6_900)))) (b 17 (b 21 (v c6_158) (b 25 (u 2097152) (v c6_469))) (b 21 (u 131072) (b 25 (v c6_163) (v c6_477))))) (b 8 (u 4) (b 17 (b 21 (v c6_199) (b 25 (u 2097152) (v c6_666))) (b 21 (u 131072) (b 25 (v c6_203) (v c6_959)))))) e) (by decide +kernel)

theorem c6_961 : Forces 6 ⟨831275544,138551556,30272598406⟩ :=
  certify 134217728 (b 28 (b 2 (b 8 (b 13 (v c6_147) (b 17 (v c6_148) (v c6_149))) (b 13 (v c6_189) (b 17 (v c6_190) (v c6_191)))) (b 8 (u 4) (b 13 (v c6_217) (b 17 (v c6_218) (v c6_219))))) e) (by decide +kernel)

theorem c6_962 : Forces 6 ⟨835469848,136454404,30269452678⟩ :=
  certify 2097152 (b 22 (b 2 (b 8 (b 13 (b 17 (b 27 (v c6_133) (v c6_137)) (u 131072)) (b 17 (b 27 (v c6_140) (v c6_146)) (b 27 (v c6_675) (v c6_150)))) (b 13 (b 17 (b 27 (v c6_156) (v c6_162)) (u 131072)) (b 17 (b 27 (v c6_171) (v c6_188)) (b 27 (v c6_931) (v c6_192))))) (b 8 (u 4) (b 13 (b 17 (b 27 (v c6_197) (v c6_202)) (u 131072)) (b 17 (b 27 (v c6_205) (v c6_216)) (b 27 (v c6_440) (v c6_220)))))) e) (by decide +kernel)

theorem c6_963 : Forces 6 ⟨831283736,138547460,30272592262⟩ :=
  certify 4194304 (b 23 (b 2 (b 8 (v c6_704) (b 12 (v c6_453) (v c6_705))) (b 8 (u 4) (b 12 (v c6_456) (v c6_706)))) e) (by decide +kernel)

theorem c6_964 : Forces 6 ⟨835478040,136450308,30269446534⟩ :=
  certify 2228224 (b 18 (b 2 (b 8 (b 12 (b 22 (b 27 (v c6_139) (v c6_143)) (u 4194304)) (u 4096)) (b 12 (b 22 (b 27 (v c6_170) (v c6_178)) (u 4194304)) (u 4096))) (b 8 (u 4) (b 12 (b 22 (b 27 (v c6_204) (v c6_209)) (u 4194304)) (u 4096)))) (b 22 (b 2 (b 8 (b 12 (b 27 (v c6_140) (v c6_146)) (u 4096)) (b 12 (b 27 (v c6_171) (v c6_188)) (b 27 (v c6_581) (v c6_622)))) (b 8 (u 4) (b 12 (b 27 (v c6_205) (v c6_216)) (b 27 (v c6_617) (v c6_627))))) e)) (by decide +kernel)

theorem c6_965 : Forces 6 ⟨831414808,138481924,30272493958⟩ :=
  certify 4259840 (b 17 (b 2 (b 8 (b 12 (b 23 (v c6_704) (b 27 (v c6_140) (v c6_146))) (u 4096)) (b 12 (b 23 (v c6_453) (b 27 (v c6_171) (v c6_188))) (b 23 (v c6_705) (b 27 (v c6_581) (v c6_622))))) (b 8 (u 4) (b 12 (b 23 (v c6_456) (b 27 (v c6_205) (v c6_216))) (b 23 (v c6_706) (b 27 (v c6_617) (v c6_627)))))) (b 23 (u 131072) e)) (by decide +kernel)

theorem c6_966 : Forces 6 ⟨562848256,272765200,26178951576⟩ :=
  certify 4194304 (b 23 (b 4 (b 8 (b 12 (b 17 (b 28 (u 536870912) (v c6_844)) (u 131072)) (u 4096)) (b 12 (u 256) (b 17 (b 28 (u 536870912) (v c6_845)) (u 131072)))) (b 8 (u 16) (b 12 (b 17 (b 28 (u 536870912) (v c6_624)) (u 131072)) (b 17 (b 28 (u 536870912) (v c6_625)) (u 131072))))) e) (by decide +kernel)

theorem c6_967 : Forces 6 ⟨562979328,272699664,26178853272⟩ :=
  certify 65536 (b 17 (b 4 (b 8 (b 12 (b 22 (b 28 (v c6_182) (v c6_493)) (b 28 (u 4194304) (v c6_494))) (u 4096)) (b 12 (u 256) (b 22 (b 28 (v c6_600) (v c6_608)) (b 28 (u 4194304) (v c6_828))))) (b 8 (u 16) (b 12 (b 22 (b 28 (v c6_185) (v c6_165)) (b 28 (u 4194304) (v c6_169))) (b 22 (b 28 (v c6_948) (v c6_577)) (b 28 (u 4194304) (v c6_578)))))) e) (by decide +kernel)

theorem c6_968 : Forces 6 ⟨835609112,136384772,30269348230⟩ :=
  certify 4 (b 3 (b 8 (u 16) (b 12 (b 16 (b 21 (b 27 (v c6_445) (v c6_842)) (b 27 (u 2097152) (v c6_843))) (u 65536)) (b 16 (b 21 (b 27 (v c6_966) (v c6_846)) (b 27 (u 2097152) (v c6_847))) (b 21 (b 27 (v c6_967) (v c6_855)) (b 27 (u 2097152) (v c6_856)))))) e) (by decide +kernel)

theorem c6_969 : Forces 6 ⟨1036935704,35721476,33322801542⟩ :=
  certify 33554432 (b 26 (b 2 (b 8 (b 12 (b 16 (b 21 (v c6_674) (v c6_676)) (u 65536)) (b 16 (u 4096) (b 21 (v c6_928) (v c6_929)))) (b 12 (b 16 (b 21 (v c6_930) (v c6_932)) (u 65536)) (b 16 (b 21 (v c6_933) (v c6_934)) (b 21 (v c6_935) (v c6_936))))) (b 8 (u 4) (b 12 (b 16 (b 21 (v c6_961) (v c6_962)) (u 65536)) (b 16 (b 21 (v c6_963) (v c6_964)) (b 21 (v c6_965) (v c6_968)))))) e) (by decide +kernel)

theorem c6_970 : Forces 6 ⟨889209368,178790660,33470361990⟩ :=
  certify 260 (b 3 (u 16) (b 9 (u 8) e)) (by decide +kernel)

theorem c6_971 : Forces 6 ⟨1023427096,48767236,33336275334⟩ :=
  certify 35651584 (b 26 (b 2 (b 8 (b 13 (u 16384) (b 19 (u 8192) (b 22 (b 23 (u 134217728) (v c6_143)) (u 4194304)))) (b 13 (b 19 (b 22 (b 23 (u 134217728) (v c6_213)) (u 4194304)) (b 22 (b 23 (u 524288) (v c6_161)) (u 4194304))) (b 19 (u 8192) (b 22 (b 23 (u 134217728) (v c6_178)) (u 4194304))))) (b 8 (u 4) (b 13 (b 19 (b 22 (b 23 (u 134217728) (v c6_215)) (u 4194304)) (b 22 (b 23 (u 524288) (v c6_201)) (u 4194304))) (b 19 (u 8192) (b 22 (b 23 (u 134217728) (v c6_209)) (u 4194304)))))) e) (by decide +kernel)

theorem c6_972 : Forces 6 ⟨889209624,178790532,33470361798⟩ :=
  certify 8388608 (b 24 (u 536870912) (b 28 (u 16777216) e)) (by decide +kernel)

theorem c6_973 : Forces 6 ⟨1023427352,48767108,33336275142⟩ :=
  certify 35651584 (b 26 (b 2 (b 7 (b 13 (b 19 (b 22 (b 23 (u 134217728) (v c6_213)) (u 4194304)) (b 22 (b 23 (u 524288) (v c6_161)) (u 4194304))) (b 19 (u 8192) (b 22 (b 23 (u 134217728) (v c6_178)) (u 4194304)))) (b 13 (u 128) (b 19 (b 22 (b 23 (u 134217728) (v c6_259)) (u 4194304)) (b 22 (b 23 (u 134217728) (v c6_230)) (u 4194304))))) (b 7 (b 13 (b 19 (b 22 (b 23 (u 134217728) (v c6_215)) (u 4194304)) (b 22 (b 23 (u 524288) (v c6_201)) (u 4194304))) (b 19 (u 8192) (b 22 (b 23 (u 134217728) (v c6_209)) (u 4194304)))) (b 13 (u 128) (b 19 (b 22 (b 23 (u 134217728) (v c6_261)) (u 4194304)) (b 22 (b 23 (u 134217728) (v c6_255)) (u 4194304)))))) e) (by decide +kernel)

theorem c6_974 : Forces 6 ⟨603980304,455098632,33755324812⟩ :=
  certify 16640 (b 9 (u 16) e) (by decide +kernel)

theorem c6_975 : Forces 6 ⟨872415760,195051784,33487151500⟩ :=
  certify 16640 (b 9 (u 16) e) (by decide +kernel)

theorem c6_976 : Forces 6 ⟨603980312,455098628,33755324806⟩ :=
  certify 16644 (b 3 (u 16) (b 9 (u 8) e)) (by decide +kernel)

theorem c6_977 : Forces 6 ⟨872415768,195051780,33487151494⟩ :=
  certify 16777216 (b 29 (u 268435456) e) (by decide +kernel)

theorem c6_978 : Forces 6 ⟨889733656,178528516,33469968774⟩ :=
  certify 262144 (b 19 (b 2 (b 8 (u 16384) (b 13 (b 21 (u 67108864) (b 23 (b 25 (u 2097152) (b 27 (u 2097152) (v c6_974))) (b 25 (u 2097152) (b 27 (u 2097152) (v c6_975))))) (u 8192))) (b 8 (u 4) (b 13 (b 21 (u 67108864) (b 23 (b 25 (u 2097152) (b 27 (u 2097152) (v c6_976))) (b 25 (u 2097152) (b 27 (u 2097152) (v c6_977))))) (u 8192)))) e) (by decide +kernel)

theorem c6_979 : Forces 6 ⟨603980560,455106696,33755590860⟩ :=
  certify 16384 (b 9 (u 16) e) (by decide +kernel)

theorem c6_980 : Forces 6 ⟨872416016,195059848,33487155404⟩ :=
  certify 16777216 (b 29 (u 268435456) e) (by decide +kernel)

theorem c6_981 : Forces 6 ⟨603980568,455106692,33755590854⟩ :=
  certify 16388 (b 3 (u 16) (b 9 (u 8) e)) (by decide +kernel)

theorem c6_982 : Forces 6 ⟨872416024,195059844,33487155398⟩ :=
  certify 16777216 (b 29 (u 268435456) e) (by decide +kernel)

theorem c6_983 : Forces 6 ⟨889733912,178528388,33469968582⟩ :=
  certify 262144 (b 19 (b 2 (b 7 (b 13 (b 21 (u 67108864) (b 23 (b 25 (u 2097152) (b 27 (u 2097152) (v c6_974))) (b 25 (u 2097152) (b 27 (u 2097152) (v c6_975))))) (u 8192)) (b 13 (u 128) (b 21 (u 67108864) (b 23 (b 25 (u 2097152) (b 27 (u 2097152) (v c6_979))) (b 25 (u 2097152) (b 27 (u 2097152) (v c6_980))))))) (b 7 (b 13 (b 21 (u 67108864) (b 23 (b 25 (u 2097152) (b 27 (u 2097152) (v c6_976))) (b 25 (u 2097152) (b 27 (u 2097152) (v c6_977))))) (u 8192)) (b 13 (u 128) (b 21 (u 67108864) (b 23 (b 25 (u 2097152) (b 27 (u 2097152) (v c6_981))) (b 25 (u 2097152) (b 27 (u 2097152) (v c6_982)))))))) e) (by decide +kernel)

theorem c6_984 : Forces 6 ⟨1036796696,35790980,33322905798⟩ :=
  certify 131072 (b 18 (b 2 (b 7 (b 13 (b 21 (b 22 (u 67108864) (v c6_177)) (b 22 (b 25 (u 2097152) (v c6_475)) (b 25 (u 2097152) (v c6_514)))) (b 21 (b 22 (u 67108864) (v c6_179)) (b 22 (b 25 (u 2097152) (v c6_515)) (b 25 (u 2097152) (v c6_516))))) (b 13 (u 128) (b 21 (b 22 (u 67108864) (v c6_231)) (b 22 (b 25 (u 2097152) (v c6_517)) (b 25 (u 2097152) (v c6_518)))))) (b 7 (b 13 (b 21 (b 22 (u 67108864) (v c6_208)) (b 22 (b 25 (u 2097152) (v c6_653)) (b 25 (u 2097152) (v c6_665)))) (b 21 (b 22 (u 67108864) (v c6_210)) (b 22 (b 25 (u 2097152) (v c6_970)) (b 25 (u 2097152) (v c6_971))))) (b 13 (u 128) (b 21 (b 22 (u 67108864) (v c6_256)) (b 22 (b 25 (u 2097152) (v c6_972)) (b 25 (u 2097152) (v c6_973))))))) (b 22 (b 2 (b 7 (b 13 (b 21 (u 67108864) (b 25 (u 2097152) (v c6_476))) (b 21 (u 67108864) (b 25 (u 2097152) (v c6_520)))) (b 13 (u 128) (b 21 (u 67108864) (b 25 (u 2097152) (v c6_521))))) (b 7 (b 13 (b 21 (u 67108864) (b 25 (u 2097152) (v c6_654))) (b 21 (u 67108864) (b 25 (u 2097152) (v c6_978)))) (b 13 (u 128) (b 21 (u 67108864) (b 25 (u 2097152) (v c6_983)))))) e)) (by decide +kernel)

theorem c6_985 : Forces 6 ⟨1036804888,35786884,33322899654⟩ :=
  certify 4096 (b 13 (b 2 (b 7 (b 17 (b 21 (v c6_158) (b 25 (u 2097152) (v c6_469))) (b 21 (u 131072) (b 25 (v c6_163) (v c6_477)))) (u 128)) (b 7 (b 17 (b 21 (v c6_199) (b 25 (u 2097152) (v c6_666))) (b 21 (u 131072) (b 25 (v c6_203) (v c6_959)))) (u 128))) e) (by decide +kernel)

theorem c6_986 : Forces 6 ⟨831275800,138551428,30272598214⟩ :=
  certify 4194304 (b 23 (b 2 (b 7 (b 13 (v c6_452) (v c6_453)) (b 13 (u 128) (v c6_454))) (b 7 (b 13 (v c6_455) (v c6_456)) (b 13 (u 128) (v c6_457)))) e) (by decide +kernel)

theorem c6_987 : Forces 6 ⟨835470104,136454276,30269452486⟩ :=
  certify 2228224 (b 18 (b 2 (b 7 (b 13 (b 22 (b 27 (v c6_155) (v c6_161)) (u 4194304)) (b 22 (b 27 (v c6_170) (v c6_178)) (u 4194304))) (b 13 (u 128) (b 22 (b 27 (v c6_226) (v c6_230)) (u 4194304)))) (b 7 (b 13 (b 22 (b 27 (v c6_196) (v c6_201)) (u 4194304)) (b 22 (b 27 (v c6_204) (v c6_209)) (u 4194304))) (b 13 (u 128) (b 22 (b 27 (v c6_241) (v c6_255)) (u 4194304))))) (b 22 (b 2 (b 7 (b 13 (b 27 (v c6_156) (v c6_162)) (b 27 (v c6_171) (v c6_188))) (b 13 (u 128) (b 27 (v c6_227) (v c6_233)))) (b 7 (b 13 (b 27 (v c6_197) (v c6_202)) (b 27 (v c6_205) (v c6_216))) (b 13 (u 128) (b 27 (v c6_252) (v c6_262))))) e)) (by decide +kernel)

theorem c6_988 : Forces 6 ⟨831283992,138547332,30272592070⟩ :=
  certify 131072 (b 18 (b 2 (b 7 (b 12 (b 22 (b 27 (v c6_170) (v c6_178)) (u 4194304)) (u 4096)) (b 12 (b 22 (b 27 (v c6_226) (v c6_230)) (u 4194304)) (u 4096))) (b 7 (b 12 (b 22 (b 27 (v c6_204) (v c6_209)) (u 4194304)) (u 4096)) (b 12 (b 22 (b 27 (v c6_241) (v c6_255)) (u 4194304)) (u 4096)))) e) (by decide +kernel)

theorem c6_989 : Forces 6 ⟨835478296,136450180,30269446342⟩ :=
  certify 4096 (b 13 (b 2 (b 7 (b 17 (b 21 (b 27 (v c6_157) (v c6_678)) (u 2097152)) (b 21 (u 131072) (b 27 (u 131072) (v c6_682)))) (u 128)) (b 7 (b 17 (b 21 (b 27 (v c6_198) (v c6_679)) (u 2097152)) (b 21 (u 131072) (b 27 (u 131072) (v c6_683)))) (u 128))) e) (by decide +kernel)

theorem c6_990 : Forces 6 ⟨831415064,138481796,30272493766⟩ :=
  certify 4263936 (b 13 (b 2 (b 7 (b 17 (b 23 (v c6_452) (b 27 (v c6_156) (v c6_162))) (u 131072)) (u 128)) (b 7 (b 17 (b 23 (v c6_455) (b 27 (v c6_197) (v c6_202))) (u 131072)) (u 128))) (b 17 (b 2 (b 7 (b 23 (v c6_453) (b 27 (v c6_171) (v c6_188))) (b 23 (v c6_454) (b 27 (v c6_227) (v c6_233)))) (b 7 (b 23 (v c6_456) (b 27 (v c6_205) (v c6_216))) (b 23 (v c6_457) (b 27 (v c6_252) (v c6_262))))) (b 23 (u 131072) e))) (by decide +kernel)

theorem c6_991 : Forces 6 ⟨835609368,136384644,30269348038⟩ :=
  certify 4 (b 3 (b 7 (b 12 (b 16 (b 21 (b 27 (v c6_445) (v c6_842)) (b 27 (u 2097152) (v c6_843))) (u 65536)) (b 16 (b 21 (b 27 (v c6_966) (v c6_846)) (b 27 (u 2097152) (v c6_847))) (b 21 (b 27 (v c6_967) (v c6_855)) (b 27 (u 2097152) (v c6_856))))) (u 128)) e) (by decide +kernel)

theorem c6_992 : Forces 6 ⟨1036935960,35721348,33322801350⟩ :=
  certify 33554432 (b 26 (b 2 (b 7 (b 12 (b 16 (b 21 (v c6_930) (v c6_932)) (u 65536)) (b 16 (b 21 (v c6_933) (v c6_934)) (b 21 (v c6_935) (v c6_936)))) (b 12 (b 16 (b 21 (v c6_942) (v c6_944)) (u 65536)) (b 16 (b 21 (v c6_945) (v c6_954)) (b 21 (v c6_955) (v c6_956))))) (b 7 (b 12 (b 16 (b 21 (v c6_961) (v c6_962)) (u 65536)) (b 16 (b 21 (v c6_963) (v c6_964)) (b 21 (v c6_965) (v c6_968)))) (b 12 (b 16 (b 21 (v c6_986) (v c6_987)) (u 65536)) (b 16 (b 21 (v c6_988) (v c6_989)) (b 21 (v c6_990) (v c6_991)))))) e) (by decide +kernel)

theorem c6_993 : Forces 6 ⟨1073636120,102532,33286102214⟩ :=
  certify 32768 (b 20 (b 2 (b 7 (b 12 (v c6_489) (b 16 (v c6_925) (v c6_937))) (b 12 (v c6_522) (b 16 (v c6_941) (v c6_957)))) (b 7 (b 12 (v c6_958) (b 16 (v c6_960) (v c6_969))) (b 12 (v c6_984) (b 16 (v c6_985) (v c6_992))))) e) (by decide +kernel)

theorem c6_994 : Forces 6 ⟨1072591640,1116292,33287146694⟩ :=
  certify 2048 (b 12 (b 2 (b 7 (b 16 (b 20 (v c6_489) (v c6_504)) (b 20 (u 65536) (v c6_506))) (b 16 (b 20 (v c6_522) (v c6_523)) (b 20 (u 65536) (v c6_525)))) (b 7 (b 16 (b 20 (v c6_958) (v c6_222)) (b 20 (u 65536) (v c6_223))) (b 16 (b 20 (v c6_984) (v c6_264)) (b 20 (u 65536) (v c6_265))))) e) (by decide +kernel)

theorem c6_995 : Forces 6 ⟨1070359312,3281032,33289377996⟩ :=
  certify 1048576 (b 25 (b 3 (b 7 (b 12 (b 17 (v c6_495) (b 21 (v c6_498) (v c6_503))) (b 17 (v c6_829) (b 21 (v c6_830) (v c6_831)))) (u 128)) (b 7 (b 12 (b 17 (v c6_173) (b 21 (v c6_180) (v c6_193))) (b 17 (v c6_583) (b 21 (v c6_584) (v c6_614)))) (b 12 (b 17 (v c6_229) (b 21 (v c6_232) (v c6_240))) (b 17 (v c6_672) (b 21 (v c6_673) (v c6_677)))))) e) (by decide +kernel)

theorem c6_996 : Forces 6 ⟨1032339968,40116496,33327362456⟩ :=
  certify 272 (b 9 (b 13 (b 18 (u 16384) (b 21 (b 22 (u 67108864) (v c6_770)) (b 22 (b 25 (u 2097152) (v c6_779)) (b 25 (u 2097152) (v c6_776))))) (u 8192)) e) (by decide +kernel)

theorem c6_997 : Forces 6 ⟨1036808976,35784840,33322896588⟩ :=
  certify 2048 (b 12 (b 3 (b 7 (b 17 (b 21 (v c6_495) (b 25 (u 2097152) (v c6_996))) (b 21 (v c6_498) (b 25 (v c6_503) (v c6_794)))) (u 128)) (b 7 (b 17 (b 21 (v c6_173) (b 25 (u 2097152) (v c6_487))) (b 21 (v c6_180) (b 25 (v c6_193) (v c6_489)))) (b 17 (b 21 (v c6_229) (b 25 (u 2097152) (v c6_507))) (b 21 (v c6_232) (b 25 (v c6_240) (v c6_522)))))) e) (by decide +kernel)

theorem c6_998 : Forces 6 ⟨831013376,138682640,30272795032⟩ :=
  certify 8192 (b 14 (u 512) e) (by decide +kernel)

theorem c6_999 : Forces 6 ⟨965505536,71436688,32319409628⟩ :=
  certify 2176 (b 12 (b 4 (b 8 (b 17 (b 22 (v c6_501) (b 26 (v c6_587) (v c6_588))) (b 22 (v c6_502) (b 26 (v c6_589) (v c6_590)))) (u 256)) (b 8 (u 16) (b 17 (b 22 (v c6_181) (b 26 (v c6_998) (v c6_495))) (b 22 (v c6_187) (b 26 (v c6_842) (v c6_498)))))) e) (by decide +kernel)

theorem c6_1000 : Forces 6 ⟨969699840,69339536,32316263900⟩ :=
  certify 2176 (b 12 (b 4 (b 8 (b 17 (b 21 (b 26 (v c6_587) (v c6_588)) (u 2097152)) (b 21 (b 26 (v c6_589) (v c6_590)) (b 26 (v c6_594) (v c6_595)))) (u 256)) (b 8 (u 16) (b 17 (b 21 (b 26 (v c6_998) (v c6_495)) (u 2097152)) (b 21 (b 26 (v c6_842) (v c6_498)) (b 26 (v c6_843) (v c6_503)))))) e) (by decide +kernel)

theorem c6_1001 : Forces 6 ⟨831013392,138682632,30272795020⟩ :=
  certify 8192 (b 14 (b 3 (u 16) (b 8 (b 18 (b 22 (b 27 (v c6_131) (v c6_136)) (u 4194304)) (b 22 (u 262144) (b 27 (v c6_132) (v c6_638)))) (u 256))) e) (by decide +kernel)

theorem c6_1002 : Forces 6 ⟨831013648,138682504,30272794828⟩ :=
  certify 136 (b 4 (b 8 (b 13 (u 512) (b 18 (b 22 (b 27 (v c6_492) (v c6_496)) (u 4194304)) (b 22 (b 27 (v c6_493) (v c6_501)) (b 27 (v c6_494) (v c6_587))))) (u 256)) (b 8 (u 16) e)) (by decide +kernel)

theorem c6_1003 : Forces 6 ⟨965505808,71436424,32319409356⟩ :=
  certify 2048 (b 12 (b 3 (b 7 (b 17 (b 22 (v c6_181) (b 26 (v c6_998) (v c6_495))) (b 22 (v c6_187) (b 26 (v c6_842) (v c6_498)))) (u 128)) (b 7 (b 17 (b 22 (v c6_188) (b 26 (v c6_1001) (v c6_173))) (b 22 (v c6_192) (b 26 (v c6_930) (v c6_180)))) (b 17 (b 22 (v c6_233) (b 26 (v c6_1002) (v c6_229))) (b 22 (v c6_239) (b 26 (v c6_942) (v c6_232)))))) e) (by decide +kernel)

theorem c6_1004 : Forces 6 ⟨969700112,69339272,32316263628⟩ :=
  certify 2048 (b 12 (b 3 (b 7 (b 17 (b 21 (b 26 (v c6_998) (v c6_495)) (u 2097152)) (b 21 (b 26 (v c6_842) (v c6_498)) (b 26 (v c6_843) (v c6_503)))) (u 128)) (b 7 (b 17 (b 21 (b 26 (v c6_1001) (v c6_173)) (u 2097152)) (b 21 (b 26 (v c6_930) (v c6_180)) (b 26 (v c6_932) (v c6_193)))) (b 17 (b 21 (b 26 (v c6_1002) (v c6_229)) (u 2097152)) (b 21 (b 26 (v c6_942) (v c6_232)) (b 26 (v c6_944) (v c6_240)))))) e) (by decide +kernel)

theorem c6_1005 : Forces 6 ⟨1070363408,3278984,33289374924⟩ :=
  certify 1048576 (b 25 (b 3 (b 7 (b 11 (b 17 (v c6_829) (b 21 (v c6_830) (v c6_831))) (u 2048)) (b 11 (u 128) (b 17 (u 128) (b 21 (v c6_999) (v c6_1000))))) (b 7 (b 11 (b 17 (v c6_583) (b 21 (v c6_584) (v c6_614))) (u 2048)) (b 11 (b 17 (v c6_672) (b 21 (v c6_673) (v c6_677))) (b 17 (u 2048) (b 21 (v c6_1003) (v c6_1004)))))) e) (by decide +kernel)

theorem c6_1006 : Forces 6 ⟨1032348160,40112400,33327356312⟩ :=
  certify 4368 (b 9 (b 13 (b 18 (u 16384) (b 21 (b 22 (u 67108864) (v c6_770)) (b 22 (b 25 (u 2097152) (v c6_779)) (b 25 (u 2097152) (v c6_776))))) (u 8192)) (b 13 (u 512) e)) (by decide +kernel)

theorem c6_1007 : Forces 6 ⟨553914368,277489792,26185788868⟩ :=
  certify 268435456 (b 29 (u 16777216) e) (by decide +kernel)

theorem c6_1008 : Forces 6 ⟨562302976,273295488,26179497412⟩ :=
  certify 4194304 (b 23 (u 262144) e) (by decide +kernel)

theorem c6_1009 : Forces 6 ⟨554438656,276981888,26185265092⟩ :=
  certify 16384 (b 19 (u 262144) e) (by decide +kernel)

theorem c6_1010 : Forces 6 ⟨562827264,272787584,26178973636⟩ :=
  certify 4210688 (b 19 (u 262144) (b 23 (u 262144) e)) (by decide +kernel)

theorem c6_1011 : Forces 6 ⟨965480448,71460992,32319434692⟩ :=
  certify 67108864 (b 27 (b 7 (u 4096) (b 11 (u 128) (b 13 (u 128) (b 14 (b 17 (u 128) (b 22 (v c6_1007) (v c6_1008))) (b 17 (u 128) (b 22 (v c6_1009) (v c6_1010))))))) e) (by decide +kernel)

theorem c6_1012 : Forces 6 ⟨969674752,69363840,32316288964⟩ :=
  certify 67108864 (b 27 (b 7 (u 4096) (b 11 (u 128) (b 13 (u 128) (b 14 (b 17 (u 128) (v c6_1008)) (b 17 (u 128) (v c6_1010)))))) e) (by decide +kernel)

theorem c6_1013 : Forces 6 ⟨813699072,155592832,30290177476⟩ :=
  certify 134217728 (b 28 (u 8388608) e) (by decide +kernel)

theorem c6_1014 : Forces 6 ⟨947916800,88483968,32336997828⟩ :=
  certify 88342528 (b 23 (u 268435456) (b 27 (u 8388608) (b 29 (u 8388608) e))) (by decide +kernel)

theorem c6_1015 : Forces 6 ⟨817893376,153495680,30287031748⟩ :=
  certify 262144 (b 23 (u 4194304) e) (by decide +kernel)

theorem c6_1016 : Forces 6 ⟨952111104,86386816,32333852100⟩ :=
  certify 67371008 (b 23 (u 4194304) (b 27 (u 4194304) e)) (by decide +kernel)

theorem c6_1017 : Forces 6 ⟨830738432,139077760,30273138116⟩ :=
  certify 4194304 (b 23 (u 262144) e) (by decide +kernel)

theorem c6_1018 : Forces 6 ⟨834932736,136980608,30269992388⟩ :=
  certify 136839168 (b 18 (u 8388608) (b 22 (u 262144) (b 24 (u 262144) (b 28 (u 262144) e)))) (by decide +kernel)

theorem c6_1019 : Forces 6 ⟨1036783616,35809408,33322921924⟩ :=
  certify 33570816 (b 19 (b 7 (u 4096) (b 11 (u 128) (b 13 (u 128) (b 17 (u 128) (b 21 (b 26 (v c6_1013) (v c6_1014)) (b 26 (v c6_1015) (v c6_1016))))))) (b 26 (b 7 (u 4096) (b 11 (u 128) (b 13 (u 128) (b 17 (u 128) (b 21 (v c6_1017) (v c6_1018)))))) e)) (by decide +kernel)

theorem c6_1020 : Forces 6 ⟨1036808704,35785104,33322896860⟩ :=
  certify 272 (b 9 (b 7 (u 4096) (b 11 (u 128) (b 13 (u 128) (b 17 (u 128) (b 21 (v c6_1011) (b 25 (v c6_1012) (v c6_1019))))))) (b 13 (u 512) e)) (by decide +kernel)

theorem c6_1021 : Forces 6 ⟨1036808984,35784836,33322896582⟩ :=
  certify 4 (b 3 (b 7 (b 11 (b 17 (b 21 (v c6_829) (b 25 (u 2097152) (v c6_1006))) (b 21 (v c6_830) (b 25 (v c6_831) (v c6_827)))) (u 2048)) (b 11 (u 128) (b 17 (u 128) (b 21 (v c6_999) (b 25 (v c6_1000) (v c6_1020)))))) e) (by decide +kernel)

theorem c6_1022 : Forces 6 ⟨831013400,138682628,30272795014⟩ :=
  certify 8192 (b 14 (b 2 (b 8 (b 18 (b 22 (b 27 (v c6_131) (v c6_136)) (u 4194304)) (b 22 (u 262144) (b 27 (v c6_132) (v c6_638)))) (u 256)) (b 8 (u 4) (b 18 (b 22 (b 27 (v c6_194) (v c6_200)) (u 4194304)) (b 22 (u 262144) (b 27 (v c6_195) (v c6_663)))))) e) (by decide +kernel)

theorem c6_1023 : Forces 6 ⟨965505816,71436420,32319409350⟩ :=
  certify 2176 (b 8 (b 2 (b 12 (b 17 (b 22 (v c6_146) (b 26 (v c6_671) (v c6_142))) (b 22 (v c6_150) (b 26 (v c6_674) (v c6_145)))) (u 4096)) (u 4)) (b 12 (b 2 (b 17 (b 22 (v c6_188) (b 26 (v c6_1001) (v c6_173))) (b 22 (v c6_192) (b 26 (v c6_930) (v c6_180)))) (b 17 (b 22 (v c6_216) (b 26 (v c6_1022) (v c6_207))) (b 22 (v c6_220) (b 26 (v c6_961) (v c6_211))))) e)) (by decide +kernel)

theorem c6_1024 : Forces 6 ⟨969700120,69339268,32316263622⟩ :=
  certify 2176 (b 8 (b 2 (b 12 (b 17 (b 21 (b 26 (v c6_671) (v c6_142)) (u 2097152)) (b 21 (b 26 (v c6_674) (v c6_145)) (b 26 (v c6_676) (v c6_151)))) (u 4096)) (u 4)) (b 12 (b 2 (b 17 (b 21 (b 26 (v c6_1001) (v c6_173)) (u 2097152)) (b 21 (b 26 (v c6_930) (v c6_180)) (b 26 (v c6_932) (v c6_193)))) (b 17 (b 21 (b 26 (v c6_1022) (v c6_207)) (u 2097152)) (b 21 (b 26 (v c6_961) (v c6_211)) (b 26 (v c6_962) (v c6_221))))) e)) (by decide +kernel)

theorem c6_1025 : Forces 6 ⟨1070363416,3278980,33289374918⟩ :=
  certify 1048576 (b 25 (b 2 (b 7 (b 11 (b 17 (v c6_583) (b 21 (v c6_584) (v c6_614))) (u 2048)) (b 11 (b 17 (v c6_672) (b 21 (v c6_673) (v c6_677))) (b 17 (u 2048) (b 21 (v c6_1003) (v c6_1004))))) (b 7 (b 11 (b 17 (v c6_620) (b 21 (v c6_621) (v c6_628))) (u 2048)) (b 11 (b 17 (v c6_680) (b 21 (v c6_681) (v c6_684))) (b 17 (u 2048) (b 21 (v c6_1023) (v c6_1024)))))) e) (by decide +kernel)

theorem c6_1026 : Forces 6 ⟨1036940048,35719304,33322798284⟩ :=
  certify 2048 (b 12 (b 3 (b 7 (b 16 (b 21 (v c6_498) (b 25 (v c6_503) (v c6_794))) (u 65536)) (u 128)) (b 7 (b 16 (b 21 (v c6_180) (b 25 (v c6_193) (v c6_489))) (u 65536)) (b 16 (b 21 (v c6_232) (b 25 (v c6_240) (v c6_522))) (u 65536)))) e) (by decide +kernel)

theorem c6_1027 : Forces 6 ⟨1036940056,35719300,33322798278⟩ :=
  certify 2048 (b 12 (b 2 (b 7 (b 16 (b 21 (v c6_180) (b 25 (v c6_193) (v c6_489))) (u 65536)) (b 16 (b 21 (v c6_232) (b 25 (v c6_240) (v c6_522))) (u 65536))) (b 7 (b 16 (b 21 (v c6_211) (b 25 (v c6_221) (v c6_958))) (u 65536)) (b 16 (b 21 (v c6_257) (b 25 (v c6_263) (v c6_984))) (u 65536)))) e) (by decide +kernel)

theorem c6_1028 : Forces 6 ⟨1073705752,34948,33286032582⟩ :=
  certify 32768 (b 16 (b 2 (b 7 (b 11 (b 20 (v c6_925) (v c6_920)) (u 2048)) (b 11 (b 20 (v c6_941) (v c6_995)) (b 20 (v c6_997) (v c6_1005)))) (b 7 (b 11 (b 20 (v c6_960) (v c6_629)) (u 2048)) (b 11 (b 20 (v c6_985) (v c6_685)) (b 20 (v c6_1021) (v c6_1025))))) (b 20 (b 2 (b 7 (v c6_937) (b 11 (v c6_957) (v c6_1026))) (b 7 (v c6_969) (b 11 (v c6_992) (v c6_1027)))) e)) (by decide +kernel)

theorem c6_1029 : Forces 6 ⟨1072587280,1118472,33287149964⟩ :=
  certify 256 (b 9 (u 16) (b 13 (b 3 (u 16) (b 12 (b 16 (b 20 (v c6_900) (v c6_635)) (b 20 (u 65536) (v c6_875))) (b 16 (u 4096) (b 20 (v c6_908) (v c6_893))))) e)) (by decide +kernel)

theorem c6_1030 : Forces 6 ⟨1072587672,1118276,33287149670⟩ :=
  certify 64 (b 7 (b 2 (b 12 (b 16 (b 20 (v c6_489) (v c6_504)) (b 20 (u 65536) (v c6_506))) (b 16 (b 20 (v c6_925) (v c6_920)) (b 20 (v c6_937) (v c6_1029)))) (b 12 (b 16 (b 20 (v c6_958) (v c6_222)) (b 20 (u 65536) (v c6_223))) (b 16 (b 20 (v c6_960) (v c6_629)) (b 20 (v c6_969) (v c6_874))))) e) (by decide +kernel)

theorem c6_1031 : Forces 6 ⟨1032348176,40112392,33327356300⟩ :=
  certify 4352 (b 9 (u 16) (b 13 (b 3 (u 16) (b 18 (u 16384) (b 21 (b 22 (u 67108864) (v c6_135)) (b 22 (b 25 (u 2097152) (v c6_474)) (b 25 (u 2097152) (v c6_645)))))) e)) (by decide +kernel)

theorem c6_1032 : Forces 6 ⟨1032339992,40116484,33327362438⟩ :=
  certify 260 (b 3 (u 16) (b 9 (u 8) e)) (by decide +kernel)

theorem c6_1033 : Forces 6 ⟨1032348184,40112388,33327356294⟩ :=
  certify 4096 (b 13 (b 2 (b 8 (b 18 (u 16384) (b 21 (b 22 (u 67108864) (v c6_135)) (b 22 (b 25 (u 2097152) (v c6_474)) (b 25 (u 2097152) (v c6_645))))) (b 18 (b 21 (b 22 (u 67108864) (v c6_177)) (b 22 (b 25 (u 2097152) (v c6_475)) (b 25 (u 2097152) (v c6_514)))) (b 21 (b 22 (u 67108864) (v c6_158)) (b 22 (b 25 (u 2097152) (v c6_476)) (b 25 (u 2097152) (v c6_469)))))) (b 8 (u 4) (b 18 (b 21 (b 22 (u 67108864) (v c6_208)) (b 22 (b 25 (u 2097152) (v c6_653)) (b 25 (u 2097152) (v c6_665)))) (b 21 (b 22 (u 67108864) (v c6_199)) (b 22 (b 25 (u 2097152) (v c6_654)) (b 25 (u 2097152) (v c6_666))))))) e) (by decide +kernel)

theorem c6_1034 : Forces 6 ⟨1036805016,35786820,33322899558⟩ :=
  certify 64 (b 7 (b 2 (b 12 (b 17 (b 21 (v c6_173) (b 25 (u 2097152) (v c6_487))) (b 21 (v c6_180) (b 25 (v c6_193) (v c6_489)))) (b 17 (b 21 (v c6_583) (b 25 (u 2097152) (v c6_1031))) (b 21 (v c6_584) (b 25 (v c6_614) (v c6_925))))) (b 12 (b 17 (b 21 (v c6_207) (b 25 (u 2097152) (v c6_1032))) (b 21 (v c6_211) (b 25 (v c6_221) (v c6_958)))) (b 17 (b 21 (v c6_620) (b 25 (u 2097152) (v c6_1033))) (b 21 (v c6_621) (b 25 (v c6_628) (v c6_960)))))) e) (by decide +kernel)

theorem c6_1035 : Forces 6 ⟨536887832,285745412,26198421894⟩ :=
  certify 260 (b 3 (u 16) (b 9 (u 8) e)) (by decide +kernel)

theorem c6_1036 : Forces 6 ⟨16794136,545792260,17998557574⟩ :=
  certify 260 (b 3 (u 16) (b 9 (u 8) e)) (by decide +kernel)

theorem c6_1037 : Forces 6 ⟨553665432,277360708,26185971814⟩ :=
  certify 4160 (b 7 (b 2 (b 13 (b 19 (b 23 (b 28 (u 16777216) (v c6_212)) (u 8388608)) (b 23 (u 524288) (b 28 (v c6_435) (v c6_155)))) (b 19 (u 8192) (b 23 (b 28 (u 16777216) (v c6_462)) (b 28 (v c6_436) (v c6_170))))) (b 13 (b 19 (b 23 (b 28 (u 16777216) (v c6_214)) (u 8388608)) (b 23 (u 524288) (b 28 (v c6_618) (v c6_196)))) (b 19 (u 8192) (b 23 (b 28 (u 16777216) (v c6_1035)) (b 28 (v c6_1036) (v c6_204)))))) e) (by decide +kernel)

theorem c6_1038 : Forces 6 ⟨822100888,143142980,30279612518⟩ :=
  certify 4160 (b 7 (b 2 (b 13 (b 19 (b 23 (v c6_212) (b 27 (u 8388608) (v c6_213))) (b 23 (u 524288) (b 27 (v c6_155) (v c6_161)))) (b 19 (u 8192) (b 23 (v c6_462) (b 27 (v c6_170) (v c6_178))))) (b 13 (b 19 (b 23 (v c6_214) (b 27 (u 8388608) (v c6_215))) (b 23 (u 524288) (b 27 (v c6_196) (v c6_201)))) (b 19 (u 8192) (b 23 (v c6_1035) (b 27 (v c6_204) (v c6_209)))))) e) (by decide +kernel)

theorem c6_1039 : Forces 6 ⟨831284120,138547268,30272591974⟩ :=
  certify 131072 (b 18 (b 2 (b 6 (b 12 (b 22 (b 27 (v c6_226) (v c6_230)) (u 4194304)) (u 4096)) (u 64)) (b 6 (b 12 (b 22 (b 27 (v c6_241) (v c6_255)) (u 4194304)) (u 4096)) (b 12 (u 64) (b 22 (b 27 (v c6_1037) (v c6_1038)) (u 4194304))))) e) (by decide +kernel)

theorem c6_1040 : Forces 6 ⟨822633240,142872708,30279080134⟩ :=
  certify 4096 (b 13 (b 2 (b 7 (b 18 (b 23 (u 524288) (b 27 (v c6_155) (v c6_161))) (b 23 (v c6_452) (b 27 (v c6_156) (v c6_162)))) (u 128)) (b 7 (b 18 (b 23 (u 524288) (b 27 (v c6_196) (v c6_201))) (b 23 (v c6_455) (b 27 (v c6_197) (v c6_202)))) (u 128))) e) (by decide +kernel)

theorem c6_1041 : Forces 6 ⟨554197912,277090372,26185439334⟩ :=
  certify 8388608 (b 24 (u 536870912) e) (by decide +kernel)

theorem c6_1042 : Forces 6 ⟨822633368,142872644,30279080038⟩ :=
  certify 64 (b 7 (b 2 (b 12 (b 18 (b 23 (v c6_462) (b 27 (v c6_170) (v c6_178))) (b 23 (v c6_453) (b 27 (v c6_171) (v c6_188)))) (b 18 (u 4096) (b 23 (v c6_705) (b 27 (v c6_581) (v c6_622))))) (b 12 (b 18 (b 23 (v c6_1035) (b 27 (v c6_204) (v c6_209))) (b 23 (v c6_456) (b 27 (v c6_205) (v c6_216)))) (b 18 (u 4096) (b 23 (v c6_706) (b 27 (v c6_617) (v c6_627)))))) e) (by decide +kernel)

theorem c6_1043 : Forces 6 ⟨835478424,136450116,30269446246⟩ :=
  certify 2228224 (b 18 (b 2 (b 6 (b 12 (b 22 (b 27 (v c6_226) (v c6_230)) (u 4194304)) (u 4096)) (u 64)) (b 6 (b 12 (b 22 (b 27 (v c6_241) (v c6_255)) (u 4194304)) (u 4096)) (b 12 (u 64) (b 22 (b 27 (v c6_1037) (v c6_1038)) (u 4194304))))) (b 22 (b 2 (b 6 (b 12 (b 27 (v c6_227) (v c6_233)) (b 27 (v c6_946) (v c6_953))) (u 64)) (b 6 (b 12 (b 27 (v c6_252) (v c6_262)) (b 27 (v c6_687) (v c6_1040))) (b 12 (u 64) (b 27 (v c6_1041) (v c6_1042))))) e)) (by decide +kernel)

theorem c6_1044 : Forces 6 ⟨831415192,138481732,30272493670⟩ :=
  certify 4264000 (b 7 (b 2 (b 13 (b 17 (b 23 (v c6_452) (b 27 (v c6_156) (v c6_162))) (u 131072)) (b 17 (b 23 (v c6_453) (b 27 (v c6_171) (v c6_188))) (b 23 (u 131072) (b 27 (v c6_931) (v c6_192))))) (b 13 (b 17 (b 23 (v c6_455) (b 27 (v c6_197) (v c6_202))) (u 131072)) (b 17 (b 23 (v c6_456) (b 27 (v c6_205) (v c6_216))) (b 23 (u 131072) (b 27 (v c6_440) (v c6_220)))))) (b 13 (u 128) (b 17 (b 2 (b 23 (v c6_454) (b 27 (v c6_227) (v c6_233))) (b 23 (v c6_457) (b 27 (v c6_252) (v c6_262)))) (b 23 (u 131072) e)))) (by decide +kernel)

theorem c6_1045 : Forces 6 ⟨562840080,272769288,26178957708⟩ :=
  certify 256 (b 9 (u 16) e) (by decide +kernel)

theorem c6_1046 : Forces 6 ⟨562848272,272765192,26178951564⟩ :=
  certify 4194304 (b 23 (b 3 (b 8 (u 16) (b 12 (b 17 (b 28 (u 536870912) (v c6_624)) (u 131072)) (b 17 (b 28 (u 536870912) (v c6_625)) (u 131072)))) (b 8 (b 12 (b 17 (b 28 (u 536870912) (v c6_704)) (u 131072)) (u 4096)) (b 12 (b 17 (b 28 (u 536870912) (v c6_453)) (u 131072)) (b 17 (b 28 (u 536870912) (v c6_705)) (u 131072))))) e) (by decide +kernel)

theorem c6_1047 : Forces 6 ⟨562979344,272699656,26178853260⟩ :=
  certify 65536 (b 17 (b 3 (b 8 (u 16) (b 12 (b 22 (b 28 (v c6_185) (v c6_165)) (b 28 (u 4194304) (v c6_169))) (b 22 (b 28 (v c6_948) (v c6_577)) (b 28 (u 4194304) (v c6_578))))) (b 8 (b 12 (b 22 (b 28 (v c6_148) (v c6_140)) (b 28 (u 4194304) (v c6_141))) (u 4096)) (b 12 (b 22 (b 28 (v c6_190) (v c6_171)) (b 28 (u 4194304) (v c6_172))) (b 22 (b 28 (v c6_949) (v c6_581)) (b 28 (u 4194304) (v c6_582)))))) e) (by decide +kernel)

theorem c6_1048 : Forces 6 ⟨17326616,545526020,17998158214⟩ :=
  certify 4 (b 3 (b 8 (u 16) (b 12 (b 18 (b 23 (u 16777216) (b 29 (u 8388608) (v c6_947))) (b 23 (v c6_575) (b 29 (u 8388608) (v c6_185)))) (b 18 (u 4096) (b 23 (v c6_576) (b 29 (u 8388608) (v c6_948)))))) e) (by decide +kernel)

theorem c6_1049 : Forces 6 ⟨562979352,272699652,26178853254⟩ :=
  certify 65536 (b 17 (b 2 (b 8 (b 12 (b 22 (b 28 (v c6_148) (v c6_140)) (b 28 (u 4194304) (v c6_141))) (u 4096)) (b 12 (b 22 (b 28 (v c6_190) (v c6_171)) (b 28 (u 4194304) (v c6_172))) (b 22 (b 28 (v c6_949) (v c6_581)) (b 28 (u 4194304) (v c6_582))))) (b 8 (u 4) (b 12 (b 22 (b 28 (v c6_218) (v c6_205)) (b 28 (u 4194304) (v c6_206))) (b 22 (b 28 (v c6_1048) (v c6_617)) (b 28 (u 4194304) (v c6_619)))))) e) (by decide +kernel)

theorem c6_1050 : Forces 6 ⟨835609496,136384580,30269347942⟩ :=
  certify 64 (b 7 (b 2 (b 12 (b 16 (b 21 (b 27 (v c6_1045) (v c6_930)) (b 27 (u 2097152) (v c6_932))) (u 65536)) (b 16 (b 21 (b 27 (v c6_1046) (v c6_933)) (b 27 (u 2097152) (v c6_934))) (b 21 (b 27 (v c6_1047) (v c6_935)) (b 27 (u 2097152) (v c6_936))))) (b 12 (b 16 (b 21 (b 27 (v c6_446) (v c6_961)) (b 27 (u 2097152) (v c6_962))) (u 65536)) (b 16 (b 21 (b 27 (v c6_707) (v c6_963)) (b 27 (u 2097152) (v c6_964))) (b 21 (b 27 (v c6_1049) (v c6_965)) (b 27 (u 2097152) (v c6_968)))))) e) (by decide +kernel)

theorem c6_1051 : Forces 6 ⟨1036936088,35721284,33322801254⟩ :=
  certify 33554432 (b 26 (b 2 (b 6 (b 12 (b 16 (b 21 (v c6_942) (v c6_944)) (u 65536)) (b 16 (b 21 (v c6_945) (v c6_954)) (b 21 (v c6_955) (v c6_956)))) (u 64)) (b 6 (b 12 (b 16 (b 21 (v c6_986) (v c6_987)) (u 65536)) (b 16 (b 21 (v c6_988) (v c6_989)) (b 21 (v c6_990) (v c6_991)))) (b 12 (u 64) (b 16 (b 21 (v c6_1039) (v c6_1043)) (b 21 (v c6_1044) (v c6_1050)))))) e) (by decide +kernel)

theorem c6_1052 : Forces 6 ⟨1073636248,102468,33286102118⟩ :=
  certify 32768 (b 20 (b 2 (b 6 (b 12 (v c6_522) (b 16 (v c6_941) (v c6_957))) (u 64)) (b 6 (b 12 (v c6_984) (b 16 (v c6_985) (v c6_992))) (b 12 (u 64) (b 16 (v c6_1034) (v c6_1051))))) e) (by decide +kernel)

theorem c6_1053 : Forces 6 ⟨1072591768,1116228,33287146598⟩ :=
  certify 2048 (b 12 (b 2 (b 6 (b 16 (b 20 (v c6_522) (v c6_523)) (b 20 (u 65536) (v c6_525))) (u 64)) (b 6 (b 16 (b 20 (v c6_984) (v c6_264)) (b 20 (u 65536) (v c6_265))) (u 64))) e) (by decide +kernel)

theorem c6_1054 : Forces 6 ⟨1070350336,3285504,33289384720⟩ :=
  certify 1048576 (b 25 (b 9 (b 13 (b 17 (v c6_770) (b 21 (u 131072) (v c6_777))) (b 17 (u 8192) (b 21 (v c6_782) (v c6_784)))) (b 13 (u 512) (b 17 (v c6_588) (b 21 (v c6_590) (v c6_595))))) e) (by decide +kernel)

theorem c6_1055 : Forces 6 ⟨1072447488,1253888,33287289616⟩ :=
  certify 1114112 (b 21 (b 9 (b 13 (v c6_770) (b 17 (u 8192) (v c6_782))) (b 13 (u 512) (b 17 (v c6_588) (v c6_590)))) (b 25 (b 9 (b 13 (b 17 (u 2097152) (v c6_777)) (b 17 (u 8192) (v c6_784))) (b 13 (u 512) (b 17 (u 2097152) (v c6_595)))) e)) (by decide +kernel)

theorem c6_1056 : Forces 6 ⟨855654400,211296768,33503884048⟩ :=
  certify 142606336 (b 24 (u 536870912) (b 28 (u 16777216) e)) (by decide +kernel)

theorem c6_1057 : Forces 6 ⟨989872128,81273344,33369797392⟩ :=
  certify 8388608 (b 24 (u 536870912) (b 28 (u 16777216) e)) (by decide +kernel)

theorem c6_1058 : Forces 6 ⟨922763264,146285056,33436840720⟩ :=
  certify 2097152 (b 26 (u 33554432) e) (by decide +kernel)

theorem c6_1059 : Forces 6 ⟨1056980992,16261632,33302754064⟩ :=
  certify 2097152 (b 26 (u 33554432) e) (by decide +kernel)

theorem c6_1060 : Forces 6 ⟨923811840,145269248,33435793168⟩ :=
  certify 2129920 (b 20 (u 33554432) (b 26 (u 1048576) e)) (by decide +kernel)

theorem c6_1061 : Forces 6 ⟨1058029568,15245824,33301706512⟩ :=
  certify 2129920 (b 20 (u 33554432) (b 26 (u 1048576) e)) (by decide +kernel)

theorem c6_1062 : Forces 6 ⟨924319744,145014784,33435411968⟩ :=
  certify 2129920 (b 20 (u 33554432) (b 26 (u 1048576) e)) (by decide +kernel)

theorem c6_1063 : Forces 6 ⟨587202560,345505792,29477355520⟩ :=
  certify 8912896 (b 24 (u 536870912) e) (by decide +kernel)

theorem c6_1064 : Forces 6 ⟨856178688,211034624,33503490832⟩ :=
  certify 8704 (b 14 (b 18 (b 20 (u 33554432) (b 23 (u 524288) (b 26 (u 1048576) (b 27 (v c6_1063) (v c6_800))))) (u 262144)) e) (by decide +kernel)

theorem c6_1065 : Forces 6 ⟨923287552,146022912,33436447504⟩ :=
  certify 8704 (b 14 (b 18 (b 20 (b 21 (u 33554432) (b 23 (u 524288) (b 27 (u 2097152) (v c6_778)))) (b 21 (b 23 (u 524288) (b 27 (v c6_1063) (v c6_800))) (b 23 (u 524288) (b 27 (u 2097152) (v c6_801))))) (u 262144)) e) (by decide +kernel)

theorem c6_1066 : Forces 6 ⟨588251136,346587136,29476373504⟩ :=
  certify 8912896 (b 24 (u 536870912) e) (by decide +kernel)

theorem c6_1067 : Forces 6 ⟨923795456,145260544,33435796480⟩ :=
  certify 8912896 (b 24 (u 536870912) (b 28 (u 16777216) e)) (by decide +kernel)

theorem c6_1068 : Forces 6 ⟨924336128,145007104,33435399952⟩ :=
  certify 8704 (b 14 (b 15 (b 18 (b 21 (b 23 (u 524288) (b 27 (v c6_1063) (v c6_800))) (b 23 (u 524288) (b 27 (u 2097152) (v c6_801)))) (u 262144)) (b 18 (b 21 (u 32768) (b 23 (u 524288) (b 27 (v c6_1066) (v c6_1067)))) (u 262144))) e) (by decide +kernel)

theorem c6_1069 : Forces 6 ⟨1071398912,2269696,33288337168⟩ :=
  certify 131072 (b 18 (b 9 (u 16384) (b 13 (u 512) (b 15 (b 21 (b 22 (v c6_1056) (v c6_1057)) (b 22 (v c6_1058) (v c6_1059))) (b 21 (u 32768) (b 22 (v c6_1060) (v c6_1061)))))) (b 22 (b 9 (b 13 (b 15 (b 21 (v c6_802) (v c6_803)) (b 21 (u 32768) (v c6_1062))) (u 8192)) (b 13 (u 512) (b 15 (b 21 (v c6_1064) (v c6_1065)) (b 21 (u 32768) (v c6_1068))))) e)) (by decide +kernel)

theorem c6_1070 : Forces 6 ⟨1059078144,14230016,33300658960⟩ :=
  certify 8388608 (b 24 (u 536870912) (b 28 (u 16777216) e)) (by decide +kernel)

theorem c6_1071 : Forces 6 ⟨1060126720,13214208,33299611408⟩ :=
  certify 8388608 (b 24 (u 536870912) (b 28 (u 16777216) e)) (by decide +kernel)

theorem c6_1072 : Forces 6 ⟨1073496064,238080,33286242064⟩ :=
  certify 131072 (b 18 (b 9 (u 16384) (b 13 (u 512) (b 15 (b 16 (b 22 (v c6_1058) (v c6_1059)) (b 22 (u 65536) (v c6_1070))) (b 16 (b 22 (v c6_1060) (v c6_1061)) (b 22 (u 65536) (v c6_1071)))))) (b 22 (b 9 (b 13 (b 15 (v c6_803) (v c6_1062)) (u 8192)) (b 13 (u 512) (b 15 (v c6_1065) (v c6_1068)))) e)) (by decide +kernel)

theorem c6_1073 : Forces 6 ⟨1035993088,36569088,33323708416⟩ :=
  certify 524288 (b 24 (b 17 (b 18 (b 21 (v c6_788) (b 25 (u 2097152) (v c6_789))) (u 262144)) (b 18 (b 21 (u 131072) (b 25 (v c6_790) (v c6_791))) (u 262144))) e) (by decide +kernel)

theorem c6_1074 : Forces 6 ⟨1069547520,4063232,33290186752⟩ :=
  certify 524288 (b 24 (b 17 (b 18 (b 20 (b 21 (u 33554432) (v c6_789)) (b 21 (v c6_808) (v c6_809))) (u 262144)) (b 18 (b 20 (b 21 (u 131072) (v c6_791)) (b 21 (u 131072) (v c6_810))) (u 262144))) e) (by decide +kernel)

theorem c6_1075 : Forces 6 ⟨738197504,325058560,33621213184⟩ :=
  certify 35651584 (b 26 (u 134217728) e) (by decide +kernel)

theorem c6_1076 : Forces 6 ⟨771751936,292552704,33587691520⟩ :=
  certify 2097152 (b 26 (u 33554432) e) (by decide +kernel)

theorem c6_1077 : Forces 6 ⟨773849088,290521088,33585596416⟩ :=
  certify 5308416 (b 21 (u 67108864) (b 25 (u 2097152) (b 27 (u 2097152) e))) (by decide +kernel)

theorem c6_1078 : Forces 6 ⟨1071644672,2031616,33288091648⟩ :=
  certify 262144 (b 23 (b 16 (b 17 (b 19 (b 20 (v c6_1075) (v c6_1076)) (u 524288)) (u 131072)) (b 17 (b 19 (b 20 (u 65536) (v c6_1077)) (u 524288)) (u 131072))) e) (by decide +kernel)

theorem c6_1079 : Forces 6 ⟨813694976,155451392,30290092032⟩ :=
  certify 134217728 (b 28 (u 8388608) e) (by decide +kernel)

theorem c6_1080 : Forces 6 ⟨817889280,153485312,30287015936⟩ :=
  certify 262144 (b 23 (u 4194304) e) (by decide +kernel)

theorem c6_1081 : Forces 6 ⟨834666496,137232384,30270255104⟩ :=
  certify 2228224 (b 22 (b 18 (b 19 (b 27 (u 8388608) (v c6_785)) (b 27 (v c6_499) (v c6_500))) (u 262144)) e) (by decide +kernel)

theorem c6_1082 : Forces 6 ⟨830734336,139075584,30273138944⟩ :=
  certify 139264 (b 18 (b 19 (b 22 (b 27 (u 8388608) (v c6_785)) (u 4194304)) (b 22 (b 27 (v c6_499) (v c6_500)) (u 4194304))) e) (by decide +kernel)

theorem c6_1083 : Forces 6 ⟨834928640,136978432,30269993216⟩ :=
  certify 2236416 (b 18 (b 19 (b 22 (b 27 (u 8388608) (v c6_785)) (u 4194304)) (b 22 (b 27 (v c6_499) (v c6_500)) (u 4194304))) (b 22 (u 262144) e)) (by decide +kernel)

theorem c6_1084 : Forces 6 ⟨1036255232,36315136,33323446528⟩ :=
  certify 33554432 (b 26 (b 13 (b 17 (b 19 (v c6_1079) (v c6_586)) (b 19 (b 21 (u 131072) (v c6_1080)) (b 21 (u 131072) (v c6_1081)))) (b 17 (u 8192) (b 19 (u 8192) (b 21 (v c6_1082) (v c6_1083))))) e) (by decide +kernel)

theorem c6_1085 : Forces 6 ⟨1010827264,60948480,33348849664⟩ :=
  certify 44171264 (b 22 (u 134217728) (b 26 (u 4194304) (b 28 (u 4194304) e))) (by decide +kernel)

theorem c6_1086 : Forces 6 ⟨1044381696,28442624,33315328000⟩ :=
  certify 10616832 (b 22 (u 134217728) (b 26 (u 4194304) (b 28 (u 4194304) e))) (by decide +kernel)

theorem c6_1087 : Forces 6 ⟨1069809664,3809280,33289924864⟩ :=
  certify 8192 (b 18 (b 17 (b 19 (b 20 (b 21 (u 33554432) (v c6_773)) (b 21 (v c6_796) (v c6_815))) (b 20 (b 21 (u 33554432) (v c6_786)) (b 21 (v c6_805) (v c6_807)))) (b 19 (b 20 (b 21 (u 131072) (v c6_1085)) (b 21 (u 131072) (v c6_1086))) (b 20 (b 21 (u 131072) (v c6_792)) (b 21 (u 131072) (v c6_811))))) e) (by decide +kernel)

theorem c6_1088 : Forces 6 ⟨1071906816,1777664,33287829760⟩ :=
  certify 139264 (b 18 (b 16 (b 19 (b 20 (b 22 (v c6_772) (v c6_773)) (b 22 (v c6_814) (v c6_815))) (b 20 (b 22 (v c6_778) (v c6_786)) (b 22 (v c6_801) (v c6_807)))) (b 19 (b 20 (u 65536) (b 22 (u 65536) (v c6_820))) (b 20 (u 65536) (b 22 (u 65536) (v c6_824))))) (b 22 (u 262144) e)) (by decide +kernel)

theorem c6_1089 : Forces 6 ⟨402784256,616894464,32882145408⟩ :=
  certify 545259520 (b 28 (u 134217728) e) (by decide +kernel)

theorem c6_1090 : Forces 6 ⟨406978560,614797312,32878999680⟩ :=
  certify 67108864 (b 27 (u 268435456) e) (by decide +kernel)

theorem c6_1091 : Forces 6 ⟨474087424,581242880,33885632640⟩ :=
  certify 580911104 (b 22 (u 131072) (b 26 (u 134217728) (b 28 (u 67108864) e))) (by decide +kernel)

theorem c6_1092 : Forces 6 ⟨1036124160,36507648,33323612288⟩ :=
  certify 524288 (b 24 (b 12 (b 16 (b 18 (b 21 (u 131072) (b 25 (v c6_790) (v c6_791))) (u 262144)) (u 65536)) (b 16 (u 4096) (b 18 (u 4096) (b 21 (v c6_1089) (b 25 (v c6_1090) (v c6_1091)))))) e) (by decide +kernel)

theorem c6_1093 : Forces 6 ⟨1071775744,1904640,33287960704⟩ :=
  certify 266240 (b 17 (b 16 (b 19 (b 20 (b 23 (v c6_1075) (v c6_773)) (b 23 (v c6_1076) (v c6_815))) (b 20 (b 23 (u 524288) (v c6_786)) (b 23 (u 524288) (v c6_807)))) (b 19 (b 20 (u 65536) (b 23 (v c6_1077) (v c6_820))) (b 20 (u 65536) (b 23 (u 524288) (v c6_824))))) (b 23 (u 131072) e)) (by decide +kernel)

theorem c6_1094 : Forces 6 ⟨818020352,153423872,30286919808⟩ :=
  certify 2097152 (b 22 (u 131072) e) (by decide +kernel)

theorem c6_1095 : Forces 6 ⟨834797568,137170944,30270158976⟩ :=
  certify 2097152 (b 22 (u 131072) e) (by decide +kernel)

theorem c6_1096 : Forces 6 ⟨830865408,139014144,30273042816⟩ :=
  certify 8192 (b 18 (u 131072) e) (by decide +kernel)

theorem c6_1097 : Forces 6 ⟨835059712,136916992,30269897088⟩ :=
  certify 2105344 (b 18 (u 131072) (b 22 (u 131072) e)) (by decide +kernel)

theorem c6_1098 : Forces 6 ⟨1036386304,36253696,33323350400⟩ :=
  certify 33554432 (b 26 (b 12 (b 13 (b 16 (b 19 (b 21 (u 131072) (v c6_1080)) (b 21 (u 131072) (v c6_1081))) (u 65536)) (b 16 (b 19 (u 8192) (b 21 (v c6_1082) (v c6_1083))) (u 65536))) (b 13 (b 16 (u 4096) (b 19 (b 21 (v c6_862) (v c6_1094)) (b 21 (v c6_864) (v c6_1095)))) (b 16 (u 4096) (b 19 (u 8192) (b 21 (v c6_1096) (v c6_1097)))))) e) (by decide +kernel)

theorem c6_1099 : Forces 6 ⟨1072037888,1650688,33287698816⟩ :=
  certify 602112 (b 17 (b 18 (b 20 (b 21 (u 33554432) (b 24 (v c6_789) (v c6_773))) (b 21 (b 24 (v c6_808) (v c6_796)) (b 24 (v c6_809) (v c6_815)))) (b 20 (b 21 (u 33554432) (b 24 (u 262144) (v c6_775))) (b 21 (b 24 (u 262144) (v c6_797)) (b 24 (u 262144) (v c6_816))))) (b 18 (b 20 (b 21 (u 131072) (b 24 (v c6_791) (v c6_1085))) (b 21 (u 131072) (b 24 (v c6_810) (v c6_1086)))) (b 21 (u 131072) (b 24 (u 262144) e)))) (by decide +kernel)

theorem c6_1100 : Forces 6 ⟨1072578560,1126912,33287158672⟩ :=
  certify 512 (b 14 (b 12 (b 13 (b 16 (b 20 (v c6_1073) (v c6_1074)) (b 20 (u 65536) (v c6_1078))) (b 16 (b 20 (v c6_1084) (v c6_1087)) (b 20 (u 65536) (v c6_1088)))) (b 13 (b 16 (u 4096) (b 20 (v c6_1092) (v c6_1093))) (b 16 (u 4096) (b 20 (v c6_1098) (v c6_1099))))) e) (by decide +kernel)

theorem c6_1101 : Forces 6 ⟨100663296,137363456,7926284288⟩ :=
  certify 136314880 (b 26 (u 33554432) e) (by decide +kernel)

theorem c6_1102 : Forces 6 ⟨101711872,136347648,7925236736⟩ :=
  certify 136347648 (b 20 (u 33554432) (b 26 (u 1048576) e)) (by decide +kernel)

theorem c6_1103 : Forces 6 ⟨504365056,551583744,33854817280⟩ :=
  certify 545259520 (b 28 (b 15 (b 21 (u 134217728) (v c6_1101)) (b 21 (u 32768) (v c6_1102))) e) (by decide +kernel)

theorem c6_1104 : Forces 6 ⟨205520896,312606720,16973762560⟩ :=
  certify 268435456 (b 27 (u 4194304) e) (by decide +kernel)

theorem c6_1105 : Forces 6 ⟨508559360,547520512,33850627072⟩ :=
  certify 32768 (b 20 (b 17 (b 21 (u 33554432) (b 23 (v c6_817) (b 29 (u 8388608) (v c6_789)))) (b 21 (u 131072) (b 23 (u 131072) (b 29 (v c6_1104) (v c6_791))))) e) (by decide +kernel)

theorem c6_1106 : Forces 6 ⟨1070596096,3047424,33289139200⟩ :=
  certify 524288 (b 24 (b 15 (b 17 (b 18 (b 21 (v c6_808) (v c6_809)) (u 262144)) (b 18 (b 21 (u 131072) (v c6_810)) (u 262144))) (b 17 (b 18 (b 21 (u 32768) (v c6_1103)) (u 262144)) (b 18 (b 21 (u 32768) (v c6_1105)) (u 262144)))) e) (by decide +kernel)

theorem c6_1107 : Forces 6 ⟨907018240,161513472,33452557312⟩ :=
  certify 16777216 (b 29 (u 268435456) e) (by decide +kernel)

theorem c6_1108 : Forces 6 ⟨1072693248,1015808,33287044096⟩ :=
  certify 131072 (b 22 (b 15 (b 16 (b 18 (b 19 (v c6_814) (v c6_801)) (u 262144)) (u 65536)) (b 16 (b 18 (b 19 (v c6_1107) (v c6_1067)) (u 262144)) (u 65536))) e) (by decide +kernel)

theorem c6_1109 : Forces 6 ⟨1041235968,31490048,33318470656⟩ :=
  certify 8388608 (b 28 (u 536870912) e) (by decide +kernel)

theorem c6_1110 : Forces 6 ⟨1058013184,15237120,33301709824⟩ :=
  certify 8912896 (b 24 (u 536870912) (b 28 (u 16777216) e)) (by decide +kernel)

theorem c6_1111 : Forces 6 ⟨1045430272,27426816,33314280448⟩ :=
  certify 32768 (b 20 (b 17 (b 21 (u 33554432) (b 23 (b 24 (u 536870912) (v c6_1075)) (b 24 (v c6_789) (v c6_773)))) (b 21 (u 131072) (b 23 (u 131072) (b 24 (v c6_791) (v c6_1085))))) e) (by decide +kernel)

theorem c6_1112 : Forces 6 ⟨1062207488,11173888,33297519616⟩ :=
  certify 524288 (b 24 (b 15 (b 17 (b 21 (b 23 (u 536870912) (v c6_808)) (b 23 (u 536870912) (v c6_809))) (b 21 (u 131072) (b 23 (u 131072) (v c6_810)))) (b 17 (b 21 (u 32768) (b 23 (u 536870912) (v c6_1103))) (b 21 (u 32768) (b 23 (u 131072) (v c6_1105))))) e) (by decide +kernel)

theorem c6_1113 : Forces 6 ⟨1070858240,2793472,33288877312⟩ :=
  certify 8192 (b 18 (b 15 (b 17 (b 19 (b 21 (v c6_796) (v c6_815)) (b 21 (v c6_805) (v c6_807))) (b 19 (b 21 (u 131072) (v c6_1086)) (b 21 (u 131072) (v c6_811)))) (b 17 (b 19 (b 21 (u 32768) (v c6_1109)) (b 21 (u 32768) (v c6_1110))) (b 19 (b 21 (u 32768) (v c6_1111)) (b 21 (u 32768) (v c6_1112))))) e) (by decide +kernel)

theorem c6_1114 : Forces 6 ⟨1043333120,29458432,33316375552⟩ :=
  certify 8388608 (b 28 (u 536870912) e) (by decide +kernel)

theorem c6_1115 : Forces 6 ⟨369098752,682622976,33989951488⟩ :=
  certify 2097152 (b 26 (u 33554432) e) (by decide +kernel)

theorem c6_1116 : Forces 6 ⟨505413632,550567936,33853769728⟩ :=
  certify 5308416 (b 21 (u 67108864) (b 25 (u 2097152) (b 27 (u 2097152) e))) (by decide +kernel)

theorem c6_1117 : Forces 6 ⟨370147328,681607168,33988903936⟩ :=
  certify 2129920 (b 20 (u 33554432) (b 26 (u 1048576) e)) (by decide +kernel)

theorem c6_1118 : Forces 6 ⟨102760448,139526144,7932708864⟩ :=
  certify 134217728 (b 26 (u 2097152) e) (by decide +kernel)

theorem c6_1119 : Forces 6 ⟨103809024,138510336,7931661312⟩ :=
  certify 134250496 (b 20 (u 2097152) (b 26 (u 1048576) e)) (by decide +kernel)

theorem c6_1120 : Forces 6 ⟨506462208,549552128,33852722176⟩ :=
  certify 545259520 (b 28 (b 15 (b 16 (v c6_1101) (b 22 (u 65536) (v c6_1118))) (b 16 (v c6_1102) (b 22 (u 65536) (v c6_1119)))) e) (by decide +kernel)

theorem c6_1121 : Forces 6 ⟨1060110336,13205504,33299614720⟩ :=
  certify 524288 (b 24 (b 15 (b 16 (b 22 (b 23 (u 268435456) (v c6_1115)) (b 23 (u 536870912) (v c6_809))) (b 22 (u 65536) (b 23 (u 536870912) (v c6_1116)))) (b 16 (b 22 (b 23 (u 268435456) (v c6_1117)) (b 23 (u 536870912) (v c6_1103))) (b 22 (u 65536) (b 23 (u 536870912) (v c6_1120))))) e) (by decide +kernel)

theorem c6_1122 : Forces 6 ⟨1072955392,761856,33286782208⟩ :=
  certify 139264 (b 18 (b 15 (b 16 (b 19 (b 22 (v c6_814) (v c6_815)) (b 22 (v c6_801) (v c6_807))) (b 19 (b 22 (u 65536) (v c6_820)) (b 22 (u 65536) (v c6_824)))) (b 16 (b 19 (b 22 (v c6_1107) (v c6_1109)) (b 22 (v c6_1067) (v c6_1110))) (b 19 (b 22 (u 65536) (v c6_1114)) (b 22 (u 65536) (v c6_1121))))) (b 22 (u 262144) e)) (by decide +kernel)

theorem c6_1123 : Forces 6 ⟨1049624576,23363584,33310090240⟩ :=
  certify 2129920 (b 20 (u 33554432) (b 26 (u 1048576) e)) (by decide +kernel)

theorem c6_1124 : Forces 6 ⟨1072824320,888832,33286913152⟩ :=
  certify 593920 (b 17 (b 15 (b 18 (b 21 (b 24 (v c6_808) (v c6_796)) (b 24 (v c6_809) (v c6_815))) (b 21 (b 24 (u 262144) (v c6_797)) (b 24 (u 262144) (v c6_816)))) (b 18 (b 21 (u 32768) (b 24 (v c6_1103) (v c6_1109))) (b 21 (u 32768) (b 24 (u 262144) (v c6_1123))))) (b 21 (u 131072) (b 24 (b 15 (v c6_810) (v c6_1105)) e))) (by decide +kernel)

theorem c6_1125 : Forces 6 ⟨1073086464,634880,33286651264⟩ :=
  certify 602112 (b 17 (b 15 (b 18 (b 21 (b 24 (v c6_808) (v c6_796)) (b 24 (v c6_809) (v c6_815))) (b 21 (b 24 (u 262144) (v c6_797)) (b 24 (u 262144) (v c6_816)))) (b 18 (b 21 (u 32768) (b 24 (v c6_1103) (v c6_1109))) (b 21 (u 32768) (b 24 (u 262144) (v c6_1123))))) (b 18 (b 15 (b 21 (u 131072) (b 24 (v c6_810) (v c6_1086))) (b 21 (u 32768) (b 24 (v c6_1105) (v c6_1111)))) (b 21 (u 131072) (b 24 (u 262144) e)))) (by decide +kernel)

theorem c6_1126 : Forces 6 ⟨1073627136,111104,33286111120⟩ :=
  certify 512 (b 14 (b 12 (b 13 (b 15 (b 16 (v c6_1074) (v c6_1078)) (b 16 (v c6_1106) (v c6_1108))) (b 15 (b 16 (v c6_1087) (v c6_1088)) (b 16 (v c6_1113) (v c6_1122)))) (b 13 (b 15 (b 16 (u 4096) (v c6_1093)) (b 16 (u 4096) (v c6_1124))) (b 15 (b 16 (u 4096) (v c6_1099)) (b 16 (u 4096) (v c6_1125))))) e) (by decide +kernel)

theorem c6_1127 : Forces 6 ⟨1070358528,3281664,33289378712⟩ :=
  certify 4352 (b 13 (b 9 (b 17 (b 20 (b 21 (u 33554432) (v c6_776)) (b 21 (v c6_798) (v c6_799))) (b 20 (b 21 (u 131072) (v c6_780)) (b 21 (u 131072) (v c6_804)))) (u 512)) e) (by decide +kernel)

theorem c6_1128 : Forces 6 ⟨1072586752,1118976,33287150488⟩ :=
  certify 512 (b 14 (b 8 (b 12 (b 16 (b 20 (v c6_1084) (v c6_1087)) (b 20 (u 65536) (v c6_1088))) (b 16 (u 4096) (b 20 (v c6_1098) (v c6_1099)))) (u 256)) e) (by decide +kernel)

theorem c6_1129 : Forces 6 ⟨1031798784,40632320,33327898624⟩ :=
  certify 35651584 (b 26 (b 18 (b 19 (v c6_785) (v c6_500)) (b 19 (b 22 (u 262144) (v c6_1079)) (b 22 (u 262144) (v c6_586)))) e) (by decide +kernel)

theorem c6_1130 : Forces 6 ⟨1066926080,6602752,33292805632⟩ :=
  certify 32768 (b 20 (b 14 (b 18 (b 21 (u 33554432) (b 22 (v c6_778) (v c6_786))) (b 21 (u 33554432) (b 22 (u 262144) (v c6_1129)))) (b 18 (u 16384) (b 21 (u 33554432) (b 22 (v c6_779) (v c6_776))))) e) (by decide +kernel)

theorem c6_1131 : Forces 6 ⟨1071120384,2539520,33288615424⟩ :=
  certify 131072 (b 22 (b 14 (b 15 (b 18 (b 21 (v c6_800) (v c6_801)) (u 262144)) (b 18 (b 21 (u 32768) (v c6_1067)) (u 262144))) (b 15 (b 18 (u 16384) (b 21 (v c6_802) (v c6_803))) (b 18 (u 16384) (b 21 (u 32768) (v c6_1062))))) e) (by decide +kernel)

theorem c6_1132 : Forces 6 ⟨1071407104,2265856,33288331160⟩ :=
  certify 4352 (b 13 (b 9 (b 15 (b 17 (b 21 (v c6_798) (v c6_799)) (b 21 (u 131072) (v c6_804))) (b 17 (b 21 (u 32768) (v c6_1130)) (b 21 (u 32768) (v c6_1131)))) (u 512)) e) (by decide +kernel)

theorem c6_1133 : Forces 6 ⟨1073635328,103168,33286102936⟩ :=
  certify 512 (b 14 (b 8 (b 12 (b 15 (b 16 (v c6_1087) (v c6_1088)) (b 16 (v c6_1113) (v c6_1122))) (b 15 (b 16 (u 4096) (v c6_1099)) (b 16 (u 4096) (v c6_1125)))) (u 256)) e) (by decide +kernel)

theorem c6_1134 : Forces 6 ⟨1073635856,102664,33286102412⟩ :=
  certify 8 (b 4 (b 8 (b 12 (b 15 (b 16 (v c6_1054) (v c6_1055)) (b 16 (v c6_1069) (v c6_1072))) (b 15 (b 16 (u 4096) (v c6_1100)) (b 16 (u 4096) (v c6_1126)))) (b 12 (u 256) (b 15 (b 16 (v c6_1127) (v c6_1128)) (b 16 (v c6_1132) (v c6_1133))))) e) (by decide +kernel)

theorem c6_1135 : Forces 6 ⟨1071382528,2285568,33288353536⟩ :=
  certify 32768 (b 20 (b 13 (b 14 (b 17 (b 21 (u 33554432) (v c6_1129)) (b 21 (u 131072) (v c6_1073))) (b 17 (b 21 (u 33554432) (v c6_776)) (b 21 (u 131072) (v c6_780)))) (b 14 (b 17 (u 8192) (b 21 (u 33554432) (v c6_1084))) (b 17 (u 8192) (b 21 (u 33554432) (v c6_793))))) e) (by decide +kernel)

theorem c6_1136 : Forces 6 ⟨1071399424,2269456,33288336792⟩ :=
  certify 272 (b 9 (b 13 (b 15 (b 17 (b 21 (v c6_798) (v c6_799)) (b 21 (u 131072) (v c6_804))) (b 17 (b 21 (u 32768) (v c6_1130)) (b 21 (u 32768) (v c6_1131)))) (b 15 (b 17 (u 8192) (b 21 (v c6_806) (v c6_812))) (b 17 (u 8192) (b 21 (u 32768) (v c6_1135))))) e) (by decide +kernel)

theorem c6_1137 : Forces 6 ⟨1071407616,2265360,33288330648⟩ :=
  certify 4368 (b 9 (b 13 (b 15 (b 17 (b 21 (v c6_798) (v c6_799)) (b 21 (u 131072) (v c6_804))) (b 17 (b 21 (u 32768) (v c6_1130)) (b 21 (u 32768) (v c6_1131)))) (b 15 (b 17 (u 8192) (b 21 (v c6_806) (v c6_812))) (b 17 (u 8192) (b 21 (u 32768) (v c6_1135))))) (b 13 (u 512) e)) (by decide +kernel)

theorem c6_1138 : Forces 6 ⟨1073701392,39176,33286036940⟩ :=
  certify 2048 (b 16 (b 3 (b 8 (u 16) (b 12 (b 15 (v c6_813) (v c6_1136)) (b 15 (v c6_832) (v c6_1137)))) (b 8 (b 12 (b 15 (v c6_911) (v c6_919)) (u 4096)) (b 12 (b 15 (v c6_504) (v c6_541)) (b 15 (v c6_920) (v c6_921))))) e) (by decide +kernel)

theorem c6_1139 : Forces 6 ⟨1073705880,34884,33286032486⟩ :=
  certify 64 (b 7 (b 2 (b 11 (b 15 (v c6_1029) (v c6_1134)) (b 15 (u 2048) (v c6_1138))) (b 11 (b 15 (v c6_874) (v c6_910)) (b 15 (u 2048) (v c6_922)))) e) (by decide +kernel)

theorem c6_1140 : Forces 6 ⟨1073705886,34881,33286032481⟩ :=
  certify 1 (b 1 (b 6 (b 11 (b 15 (v c6_924) (v c6_993)) (b 15 (v c6_994) (v c6_1028))) (b 11 (b 15 (v c6_1030) (v c6_1052)) (b 15 (v c6_1053) (v c6_1139)))) e) (by decide +kernel)

theorem c6_1141 : Forces 6 ⟨554459664,276959496,26185243020⟩ :=
  certify 268435456 (b 29 (b 3 (b 8 (u 16) (b 12 (b 17 (v c6_575) (b 23 (u 131072) (v c6_699))) (b 17 (v c6_576) (b 23 (u 131072) (v c6_701))))) (b 8 (b 12 (b 17 (v c6_579) (b 23 (u 131072) (v c6_696))) (u 4096)) (b 12 (b 17 (v c6_243) (b 23 (u 131072) (v c6_447))) (b 17 (v c6_580) (b 23 (u 131072) (v c6_697)))))) e) (by decide +kernel)

theorem c6_1142 : Forces 6 ⟨965632536,71373060,32319314310⟩ :=
  certify 71368704 (b 17 (b 2 (b 8 (b 12 (b 23 (v c6_704) (b 27 (v c6_140) (v c6_146))) (u 4096)) (b 12 (b 23 (v c6_453) (b 27 (v c6_171) (v c6_188))) (b 23 (v c6_705) (b 27 (v c6_581) (v c6_622))))) (b 8 (u 4) (b 12 (b 23 (v c6_456) (b 27 (v c6_205) (v c6_216))) (b 23 (v c6_706) (b 27 (v c6_617) (v c6_627)))))) (b 23 (u 131072) (b 27 (b 2 (b 8 (v c6_675) (b 12 (v c6_931) (v c6_1141))) (b 8 (u 4) (b 12 (v c6_440) (v c6_703)))) e))) (by decide +kernel)

theorem c6_1143 : Forces 6 ⟨562167824,273486344,26179664780⟩ :=
  certify 524288 (b 24 (u 8388608) e) (by decide +kernel)

theorem c6_1144 : Forces 6 ⟨562692112,272978440,26179140492⟩ :=
  certify 268451840 (b 19 (u 16777216) (b 23 (u 524288) (b 29 (u 524288) e))) (by decide +kernel)

theorem c6_1145 : Forces 6 ⟨965623824,71381512,32319323020⟩ :=
  certify 67117056 (b 14 (b 3 (u 16) (b 9 (u 8) (b 12 (u 131072) (b 16 (u 4096) (b 18 (u 4096) (b 22 (u 4096) (b 27 (v c6_1143) (v c6_907)))))))) (b 18 (u 16384) (b 27 (b 3 (u 16) (b 9 (u 8) (b 12 (u 131072) (b 16 (u 4096) (b 22 (u 4096) (v c6_1144)))))) e))) (by decide +kernel)

theorem c6_1146 : Forces 6 ⟨965632792,71372932,32319314118⟩ :=
  certify 128 (b 8 (b 2 (b 12 (b 16 (b 22 (v c6_150) (b 26 (v c6_674) (v c6_145))) (u 65536)) (b 16 (u 4096) (b 22 (u 4096) (b 26 (v c6_928) (v c6_1145))))) (u 4)) e) (by decide +kernel)

theorem c6_1147 : Forces 6 ⟨17318680,545529988,17998164166⟩ :=
  certify 262144 (b 19 (u 16777216) e) (by decide +kernel)

theorem c6_1148 : Forces 6 ⟨562979608,272699524,26178853062⟩ :=
  certify 69632 (b 13 (b 2 (b 7 (b 17 (b 22 (b 28 (v c6_189) (v c6_156)) (b 28 (u 4194304) (v c6_157))) (u 131072)) (u 128)) (b 7 (b 17 (b 22 (b 28 (v c6_217) (v c6_197)) (b 28 (u 4194304) (v c6_198))) (u 131072)) (u 128))) (b 17 (b 2 (b 7 (b 22 (b 28 (v c6_190) (v c6_171)) (b 28 (u 4194304) (v c6_172))) (b 22 (b 28 (v c6_237) (v c6_227)) (b 28 (u 4194304) (v c6_228)))) (b 7 (b 22 (b 28 (v c6_218) (v c6_205)) (b 28 (u 4194304) (v c6_206))) (b 22 (b 28 (v c6_1147) (v c6_252)) (b 28 (u 4194304) (v c6_253))))) e)) (by decide +kernel)

theorem c6_1149 : Forces 6 ⟨17326872,545525892,17998158022⟩ :=
  certify 4096 (b 13 (b 2 (b 7 (b 18 (b 23 (u 524288) (b 29 (u 524288) (v c6_435))) (b 23 (v c6_242) (b 29 (u 8388608) (v c6_189)))) (u 128)) (b 7 (b 18 (b 23 (u 524288) (b 29 (u 524288) (v c6_618))) (b 23 (v c6_245) (b 29 (u 8388608) (v c6_217)))) (u 128))) e) (by decide +kernel)

theorem c6_1150 : Forces 6 ⟨17318684,545529986,17998164163⟩ :=
  certify 262144 (b 19 (u 16777216) e) (by decide +kernel)

theorem c6_1151 : Forces 6 ⟨17326876,545525890,17998158019⟩ :=
  certify 4096 (b 13 (b 1 (b 7 (b 18 (b 23 (u 524288) (b 29 (u 524288) (v c6_618))) (b 23 (v c6_245) (b 29 (u 8388608) (v c6_217)))) (u 128)) (b 7 (u 2) (b 18 (b 23 (u 524288) (b 29 (u 524288) (v c6_692))) (b 23 (v c6_432) (b 29 (u 8388608) (v c6_693)))))) e) (by decide +kernel)

theorem c6_1152 : Forces 6 ⟨562979612,272699522,26178853059⟩ :=
  certify 65536 (b 17 (b 1 (b 7 (b 12 (b 22 (b 28 (v c6_218) (v c6_205)) (b 28 (u 4194304) (v c6_206))) (b 22 (b 28 (v c6_1048) (v c6_617)) (b 28 (u 4194304) (v c6_619)))) (b 12 (b 22 (b 28 (v c6_1147) (v c6_252)) (b 28 (u 4194304) (v c6_253))) (b 22 (b 28 (v c6_1149) (v c6_687)) (b 28 (u 4194304) (v c6_688))))) (b 7 (u 2) (b 12 (b 22 (b 28 (v c6_1150) (v c6_434)) (b 28 (u 4194304) (v c6_438))) (b 22 (b 28 (v c6_1151) (v c6_691)) (b 28 (u 4194304) (v c6_694)))))) e) (by decide +kernel)

theorem c6_1153 : Forces 6 ⟨965632796,71372930,32319314115⟩ :=
  certify 67108864 (b 27 (b 1 (b 7 (b 12 (b 16 (b 22 (v c6_440) (v c6_446)) (u 65536)) (b 16 (b 22 (v c6_703) (v c6_707)) (b 22 (u 65536) (v c6_1049)))) (b 12 (b 16 (b 22 (v c6_451) (v c6_458)) (u 65536)) (b 16 (b 22 (v c6_708) (v c6_709)) (b 22 (u 65536) (v c6_1148))))) (b 7 (u 2) (b 12 (b 16 (b 22 (v c6_460) (v c6_465)) (u 65536)) (b 16 (b 22 (v c6_712) (v c6_715)) (b 22 (u 65536) (v c6_1152)))))) e) (by decide +kernel)

theorem c6_1154 : Forces 6 ⟨965484544,71454976,32319429512⟩ :=
  certify 131072 (b 18 (u 8192) e) (by decide +kernel)

theorem c6_1155 : Forces 6 ⟨965615616,71389440,32319331208⟩ :=
  certify 67108864 (b 27 (b 8 (b 12 (b 14 (b 16 (b 22 (v c6_866) (v c6_783)) (u 65536)) (b 16 (b 22 (v c6_443) (v c6_444)) (u 65536))) (b 14 (b 16 (u 4096) (b 22 (u 4096) (v c6_867))) (b 16 (u 4096) (b 22 (u 4096) (v c6_849))))) (b 12 (u 256) (b 14 (u 256) (b 16 (b 22 (v c6_606) (v c6_851)) (b 22 (u 65536) (v c6_853)))))) e) (by decide +kernel)

theorem c6_1156 : Forces 6 ⟨965632512,71373072,32319314328⟩ :=
  certify 16 (b 9 (b 8 (b 12 (b 16 (b 22 (v c6_592) (b 26 (v c6_848) (v c6_782))) (u 65536)) (b 16 (u 4096) (b 22 (u 4096) (b 26 (v c6_850) (v c6_868))))) (b 12 (u 256) (b 16 (b 22 (v c6_607) (b 26 (v c6_852) (v c6_1154))) (b 22 (u 65536) (b 26 (v c6_854) (v c6_1155)))))) e) (by decide +kernel)

theorem c6_1157 : Forces 6 ⟨969826816,69275920,32316168600⟩ :=
  certify 2097168 (b 9 (b 8 (b 12 (b 16 (b 22 (v c6_592) (b 26 (v c6_848) (v c6_782))) (u 65536)) (b 16 (u 4096) (b 22 (u 4096) (b 26 (v c6_850) (v c6_868))))) (b 12 (u 256) (b 16 (b 22 (v c6_607) (b 26 (v c6_852) (v c6_1154))) (b 22 (u 65536) (b 26 (v c6_854) (v c6_1155)))))) (b 22 (b 8 (v c6_502) (b 12 (u 256) (v c6_611))) e)) (by decide +kernel)

theorem c6_1158 : Forces 6 ⟨969826840,69275908,32316168582⟩ :=
  certify 4 (b 3 (b 8 (u 16) (b 12 (b 16 (b 21 (b 26 (v c6_842) (v c6_498)) (b 26 (v c6_843) (v c6_503))) (u 65536)) (b 16 (b 21 (b 26 (v c6_846) (v c6_830)) (b 26 (v c6_847) (v c6_831))) (b 21 (b 26 (v c6_855) (v c6_1156)) (b 26 (v c6_856) (v c6_1157)))))) e) (by decide +kernel)

theorem c6_1159 : Forces 6 ⟨969818128,69284360,32316177292⟩ :=
  certify 2097152 (b 22 (b 3 (u 16) (b 9 (u 8) (b 12 (b 13 (u 131072) (v c6_150)) (u 4096)))) e) (by decide +kernel)

theorem c6_1160 : Forces 6 ⟨969827096,69275780,32316168390⟩ :=
  certify 128 (b 8 (b 2 (b 12 (b 16 (b 21 (b 26 (v c6_674) (v c6_145)) (b 26 (v c6_676) (v c6_151))) (u 65536)) (b 16 (u 4096) (b 21 (b 26 (v c6_928) (v c6_1145)) (b 26 (v c6_929) (v c6_1159))))) (u 4)) e) (by decide +kernel)

theorem c6_1161 : Forces 6 ⟨969827100,69275778,32316168387⟩ :=
  certify 67108864 (b 27 (b 1 (b 7 (b 12 (v c6_446) (b 16 (v c6_707) (v c6_1049))) (b 12 (v c6_458) (b 16 (v c6_709) (v c6_1148)))) (b 7 (u 2) (b 12 (v c6_465) (b 16 (v c6_715) (v c6_1152))))) e) (by decide +kernel)

theorem c6_1162 : Forces 6 ⟨1072587548,1118338,33287149763⟩ :=
  certify 1048576 (b 21 (b 1 (b 7 (b 12 (v c6_211) (b 16 (v c6_621) (v c6_1142))) (b 12 (v c6_257) (b 16 (v c6_681) (v c6_1146)))) (b 7 (u 2) (b 12 (v c6_466) (b 16 (v c6_716) (v c6_1153))))) (b 25 (b 1 (b 7 (b 12 (v c6_221) (b 16 (v c6_628) (v c6_1158))) (b 12 (v c6_263) (b 16 (v c6_684) (v c6_1160)))) (b 7 (u 2) (b 12 (v c6_467) (b 16 (v c6_717) (v c6_1161))))) e)) (by decide +kernel)

theorem c6_1163 : Forces 6 ⟨1036796700,35790978,33322905795⟩ :=
  certify 2 (b 2 (b 7 (b 13 (b 17 (b 21 (v c6_158) (b 25 (u 2097152) (v c6_469))) (b 21 (u 131072) (b 25 (v c6_163) (v c6_477)))) (b 17 (b 21 (v c6_173) (b 25 (u 2097152) (v c6_487))) (b 21 (v c6_180) (b 25 (v c6_193) (v c6_489))))) (b 13 (u 128) (b 17 (b 21 (v c6_229) (b 25 (u 2097152) (v c6_507))) (b 21 (v c6_232) (b 25 (v c6_240) (v c6_522)))))) e) (by decide +kernel)

theorem c6_1164 : Forces 6 ⟨1072591644,1116290,33287146691⟩ :=
  certify 2048 (b 12 (b 1 (b 7 (b 16 (b 20 (v c6_958) (v c6_222)) (b 20 (u 65536) (v c6_223))) (b 16 (b 20 (v c6_984) (v c6_264)) (b 20 (u 65536) (v c6_265)))) (b 7 (u 2) (b 16 (b 20 (v c6_1163) (v c6_468)) (b 20 (u 65536) (v c6_526))))) e) (by decide +kernel)

theorem c6_1165 : Forces 6 ⟨1073738524,3202,33285999843⟩ :=
  certify 1024 (b 15 (b 1 (b 7 (v c6_874) (b 11 (v c6_924) (v c6_994))) (b 7 (u 2) (b 11 (v c6_1162) (v c6_1164)))) e) (by decide +kernel)

theorem c6_1166 : Forces 6 ⟨1073738524,3203,33285999843⟩ :=
  certify 1 e (by decide +kernel)

theorem c6_1167 : Forces 6 ⟨856428544,210921600,33503309764⟩ :=
  certify 16384 (b 19 (u 262144) e) (by decide +kernel)

theorem c6_1168 : Forces 6 ⟨981471232,89532544,33378266564⟩ :=
  certify 21233664 (b 23 (u 268435456) (b 27 (u 8388608) (b 29 (u 8388608) e))) (by decide +kernel)

theorem c6_1169 : Forces 6 ⟨999034880,72509568,33360703428⟩ :=
  certify 16384 (b 19 (b 7 (u 4096) (b 11 (u 128) (b 13 (u 128) (b 17 (u 128) (b 20 (u 33554432) (b 22 (u 262144) (b 26 (u 1048576) (v c6_1168)))))))) e) (by decide +kernel)

theorem c6_1170 : Forces 6 ⟨51122176,613574784,21423714244⟩ :=
  certify 16384 (b 19 (u 262144) e) (by decide +kernel)

theorem c6_1171 : Forces 6 ⟨51138560,613558912,21423697876⟩ :=
  certify 545260032 (b 14 (u 524288) (b 18 (u 16384) (b 24 (u 16384) e))) (by decide +kernel)

theorem c6_1172 : Forces 6 ⟨856444928,210905728,33503293396⟩ :=
  certify 134217728 (b 28 (b 7 (u 4096) (b 9 (b 11 (u 128) (b 13 (u 128) (b 17 (u 128) (b 20 (u 33554432) (b 23 (u 536870912) (b 26 (u 1048576) (v c6_1170))))))) (b 11 (u 128) (b 13 (u 128) (b 17 (u 128) (b 20 (u 33554432) (b 23 (u 536870912) (b 26 (u 1048576) (v c6_1171))))))))) e) (by decide +kernel)

theorem c6_1173 : Forces 6 ⟨1070363136,3279248,33289375196⟩ :=
  certify 2097424 (b 9 (b 7 (u 4096) (b 11 (u 128) (b 13 (u 128) (b 17 (u 128) (b 20 (u 33554432) (b 22 (b 26 (u 1048576) (v c6_1167)) (b 26 (u 1048576) (v c6_1169)))))))) (b 13 (u 512) (b 22 (b 7 (u 4096) (b 11 (u 128) (b 17 (u 128) (b 20 (u 33554432) (b 26 (u 1048576) (v c6_1172)))))) (b 26 (u 33554432) e)))) (by decide +kernel)

theorem c6_1174 : Forces 6 ⟨889208832,178790912,33470362384⟩ :=
  certify 8388608 (b 24 (u 536870912) (b 28 (u 16777216) e)) (by decide +kernel)

theorem c6_1175 : Forces 6 ⟨1023426560,48767488,33336275728⟩ :=
  certify 35651584 (b 26 (b 9 (u 16384) (b 13 (u 512) (b 19 (u 512) (b 22 (b 23 (u 134217728) (v c6_496)) (u 4194304))))) e) (by decide +kernel)

theorem c6_1176 : Forces 6 ⟨889733120,178528768,33469969168⟩ :=
  certify 8704 (b 14 (b 18 (b 21 (u 67108864) (b 23 (u 524288) (b 25 (u 2097152) (b 27 (u 2097152) (v c6_778))))) (u 262144)) e) (by decide +kernel)

theorem c6_1177 : Forces 6 ⟨1036795904,35791360,33322906384⟩ :=
  certify 131072 (b 18 (b 9 (u 16384) (b 13 (u 512) (b 21 (b 22 (u 67108864) (v c6_497)) (b 22 (b 25 (u 2097152) (v c6_1174)) (b 25 (u 2097152) (v c6_1175)))))) (b 22 (b 9 (b 13 (b 21 (u 67108864) (b 25 (u 2097152) (v c6_779))) (u 8192)) (b 13 (u 512) (b 21 (u 67108864) (b 25 (u 2097152) (v c6_1176))))) e)) (by decide +kernel)

theorem c6_1178 : Forces 6 ⟨1036939776,35719568,33322798556⟩ :=
  certify 2176 (b 12 (b 4 (b 8 (b 16 (b 21 (v c6_590) (b 25 (v c6_595) (v c6_1177))) (u 65536)) (u 256)) (b 8 (u 16) (b 16 (b 21 (v c6_498) (b 25 (v c6_503) (v c6_794))) (u 65536)))) e) (by decide +kernel)

theorem c6_1179 : Forces 6 ⟨1073705744,34952,33286032588⟩ :=
  certify 32768 (b 16 (b 3 (b 7 (b 11 (b 20 (v c6_827) (v c6_832)) (u 2048)) (b 11 (u 128) (b 20 (v c6_1020) (v c6_1173)))) (b 7 (b 11 (b 20 (v c6_925) (v c6_920)) (u 2048)) (b 11 (b 20 (v c6_941) (v c6_995)) (b 20 (v c6_997) (v c6_1005))))) (b 20 (b 3 (b 7 (v c6_857) (b 11 (u 128) (v c6_1178))) (b 7 (v c6_937) (b 11 (v c6_957) (v c6_1026)))) e)) (by decide +kernel)

theorem c6_1180 : Forces 6 ⟨1069023232,4571136,33290710528⟩ :=
  certify 32768 (b 20 (b 14 (b 16 (b 18 (b 22 (v c6_778) (v c6_786)) (b 22 (u 262144) (v c6_1129))) (u 65536)) (b 16 (b 18 (u 16384) (b 22 (v c6_779) (v c6_776))) (u 65536))) e) (by decide +kernel)

theorem c6_1181 : Forces 6 ⟨1073217536,507904,33286520320⟩ :=
  certify 131072 (b 22 (b 14 (b 15 (v c6_801) (v c6_1067)) (b 15 (b 16 (b 18 (u 16384) (v c6_803)) (u 65536)) (b 16 (b 18 (u 16384) (v c6_1062)) (u 65536)))) e) (by decide +kernel)

theorem c6_1182 : Forces 6 ⟨1073479680,253952,33286258432⟩ :=
  certify 32768 (b 20 (b 13 (b 14 (b 16 (b 17 (v c6_1129) (v c6_1073)) (u 65536)) (b 16 (b 17 (v c6_776) (v c6_780)) (u 65536))) (b 14 (b 16 (b 17 (u 8192) (v c6_1084)) (u 65536)) (b 16 (b 17 (u 8192) (v c6_793)) (u 65536)))) e) (by decide +kernel)

theorem c6_1183 : Forces 6 ⟨1073496576,237840,33286241688⟩ :=
  certify 272 (b 9 (b 13 (b 15 (b 16 (b 17 (v c6_799) (v c6_804)) (b 17 (v c6_822) (v c6_823))) (b 16 (b 17 (v c6_1130) (v c6_1131)) (b 17 (v c6_1180) (v c6_1181)))) (b 15 (b 16 (b 17 (u 8192) (v c6_812)) (b 17 (u 8192) (v c6_825))) (b 16 (b 17 (u 8192) (v c6_1135)) (b 17 (u 8192) (v c6_1182))))) e) (by decide +kernel)

theorem c6_1184 : Forces 6 ⟨1065893888,7610880,33293841168⟩ :=
  certify 2097152 (b 26 (u 33554432) e) (by decide +kernel)

theorem c6_1185 : Forces 6 ⟨1067991040,5579264,33291746064⟩ :=
  certify 1114112 (b 21 (b 9 (b 13 (b 18 (u 16384) (b 22 (u 67108864) (v c6_770))) (u 8192)) (b 13 (u 512) (b 18 (b 22 (u 67108864) (v c6_497)) (b 22 (u 67108864) (v c6_588))))) (b 25 (u 2097152) e)) (by decide +kernel)

theorem c6_1186 : Forces 6 ⟨1065878016,7618832,33293853080⟩ :=
  certify 2097152 (b 26 (u 33554432) e) (by decide +kernel)

theorem c6_1187 : Forces 6 ⟨960496128,78266640,32325464472⟩ :=
  certify 2228224 (b 22 (b 4 (u 512) (b 8 (u 16) (b 14 (u 16) (b 19 (b 23 (u 134217728) (v c6_509)) (b 23 (u 524288) (v c6_159)))))) e) (by decide +kernel)

theorem c6_1188 : Forces 6 ⟨1070072320,3555600,33289662872⟩ :=
  certify 1048576 (b 25 (b 4 (u 512) (b 8 (u 16) (b 14 (u 16) (b 17 (b 18 (v c6_174) (v c6_490)) (b 18 (b 21 (u 131072) (v c6_1187)) (b 21 (u 131072) (v c6_491))))))) e) (by decide +kernel)

theorem c6_1189 : Forces 6 ⟨1067975168,5587216,33291757976⟩ :=
  certify 1114112 (b 21 (b 4 (u 512) (b 8 (u 16) (b 14 (u 16) (b 18 (b 22 (u 67108864) (v c6_174)) (b 22 (u 67108864) (v c6_490)))))) (b 25 (u 2097152) e)) (by decide +kernel)

theorem c6_1190 : Forces 6 ⟨1072169472,1523984,33287567768⟩ :=
  certify 131072 (b 22 (b 4 (u 512) (b 8 (u 16) (b 14 (u 16) (b 16 (b 18 (b 20 (v c6_471) (v c6_479)) (b 20 (v c6_472) (v c6_481))) (u 65536))))) e) (by decide +kernel)

theorem c6_1191 : Forces 6 ⟨1065894400,7610640,33293840792⟩ :=
  certify 272 (b 9 (b 13 (b 18 (u 16384) (b 20 (b 21 (u 33554432) (b 22 (v c6_779) (v c6_776))) (b 21 (b 22 (v c6_802) (v c6_798)) (b 22 (v c6_803) (v c6_799))))) (u 8192)) e) (by decide +kernel)

theorem c6_1192 : Forces 6 ⟨1067991552,5579024,33291745688⟩ :=
  certify 272 (b 9 (b 13 (b 16 (b 18 (u 16384) (b 20 (b 22 (v c6_779) (v c6_776)) (b 22 (v c6_803) (v c6_799)))) (b 18 (u 16384) (b 20 (u 65536) (b 22 (u 65536) (v c6_822))))) (u 8192)) e) (by decide +kernel)

theorem c6_1193 : Forces 6 ⟨1073529344,206096,33286208952⟩ :=
  certify 1024 (b 15 (b 4 (b 8 (b 13 (u 512) (b 16 (b 17 (v c6_1184) (v c6_1054)) (b 17 (v c6_1185) (v c6_1055)))) (u 256)) (b 8 (u 16) (b 13 (b 16 (b 17 (v c6_1186) (v c6_1188)) (b 17 (v c6_1189) (v c6_1190))) (b 16 (b 17 (v c6_1191) (v c6_813)) (b 17 (v c6_1192) (v c6_826)))))) e) (by decide +kernel)

theorem c6_1194 : Forces 6 ⟨905969680,162529800,33453622028⟩ :=
  certify 16777216 (b 29 (u 268435456) e) (by decide +kernel)

theorem c6_1195 : Forces 6 ⟨1048576016,24379912,33311154956⟩ :=
  certify 2097152 (b 26 (u 33554432) e) (by decide +kernel)

theorem c6_1196 : Forces 6 ⟨1050673168,22348296,33309059852⟩ :=
  certify 17039360 (b 23 (b 3 (u 16) (b 9 (u 8) (b 16 (b 20 (b 22 (u 268435456) (v c6_882)) (b 22 (u 268435456) (v c6_883))) (b 20 (u 65536) (b 22 (u 65536) (v c6_884)))))) (b 29 (u 8388608) e)) (by decide +kernel)

theorem c6_1197 : Forces 6 ⟨1067974672,5587464,33291758348⟩ :=
  certify 16384 (b 19 (b 3 (u 16) (b 9 (u 8) (b 16 (b 18 (b 20 (b 22 (v c6_641) (v c6_642)) (b 22 (v c6_1194) (v c6_879))) (b 20 (b 22 (u 262144) (v c6_644)) (b 22 (u 262144) (v c6_1195)))) (b 18 (b 20 (u 65536) (b 22 (u 65536) (v c6_885))) (b 20 (u 65536) (b 22 (u 65536) (v c6_1196))))))) e) (by decide +kernel)

theorem c6_1198 : Forces 6 ⟨1065893904,7610888,33293841164⟩ :=
  certify 2097152 (b 26 (u 33554432) e) (by decide +kernel)

theorem c6_1199 : Forces 6 ⟨1067991056,5579272,33291746060⟩ :=
  certify 1114112 (b 21 (b 3 (u 16) (b 9 (u 8) (b 13 (b 18 (u 16384) (b 22 (u 67108864) (v c6_135))) (b 18 (b 22 (u 67108864) (v c6_144)) (b 22 (u 67108864) (v c6_142)))))) (b 25 (u 2097152) e)) (by decide +kernel)

theorem c6_1200 : Forces 6 ⟨1072447504,1253896,33287289612⟩ :=
  certify 1114112 (b 21 (b 3 (u 16) (b 9 (u 8) (b 13 (v c6_135) (b 17 (v c6_142) (v c6_145))))) (b 25 (b 3 (u 16) (b 9 (u 8) (b 13 (b 17 (u 2097152) (v c6_138)) (b 17 (u 2097152) (v c6_151))))) e)) (by decide +kernel)

theorem c6_1201 : Forces 6 ⟨1073529360,206088,33286208940⟩ :=
  certify 1024 (b 15 (b 3 (b 8 (u 16) (b 13 (b 16 (b 17 (v c6_1186) (v c6_1188)) (b 17 (v c6_1189) (v c6_1190))) (b 16 (b 17 (v c6_1191) (v c6_813)) (b 17 (v c6_1192) (v c6_826))))) (b 8 (b 13 (b 16 (b 17 (v c6_634) (v c6_635)) (b 17 (v c6_1197) (v c6_875))) (b 16 (b 17 (v c6_1198) (v c6_911)) (b 17 (v c6_1199) (v c6_1200)))) (b 13 (b 16 (b 17 (v c6_470) (v c6_484)) (b 17 (v c6_485) (v c6_486))) (b 16 (b 17 (v c6_488) (v c6_504)) (b 17 (v c6_505) (v c6_506)))))) e) (by decide +kernel)

theorem c6_1202 : Forces 6 ⟨1073529616,205960,33286208748⟩ :=
  certify 1024 (b 15 (b 3 (b 7 (b 13 (b 16 (b 17 (v c6_1186) (v c6_1188)) (b 17 (v c6_1189) (v c6_1190))) (b 16 (b 17 (v c6_1191) (v c6_813)) (b 17 (v c6_1192) (v c6_826)))) (u 128)) (b 7 (b 13 (b 16 (b 17 (v c6_470) (v c6_484)) (b 17 (v c6_485) (v c6_486))) (b 16 (b 17 (v c6_488) (v c6_504)) (b 17 (v c6_505) (v c6_506)))) (b 13 (u 128) (b 16 (b 17 (v c6_508) (v c6_523)) (b 17 (v c6_524) (v c6_525)))))) e) (by decide +kernel)

theorem c6_1203 : Forces 6 ⟨856187392,211030288,33503484312⟩ :=
  certify 142606336 (b 24 (u 536870912) (b 28 (u 536870912) e)) (by decide +kernel)

theorem c6_1204 : Forces 6 ⟨923296256,146018576,33436440984⟩ :=
  certify 2097152 (b 26 (u 33554432) e) (by decide +kernel)

theorem c6_1205 : Forces 6 ⟨924344832,145002768,33435393432⟩ :=
  certify 2129920 (b 20 (u 33554432) (b 26 (u 1048576) e)) (by decide +kernel)

theorem c6_1206 : Forces 6 ⟨856187408,211030280,33503484300⟩ :=
  certify 142606336 (b 24 (u 536870912) (b 28 (u 536870912) e)) (by decide +kernel)

theorem c6_1207 : Forces 6 ⟨923296272,146018568,33436440972⟩ :=
  certify 2097152 (b 26 (u 33554432) e) (by decide +kernel)

theorem c6_1208 : Forces 6 ⟨924344848,145002760,33435393420⟩ :=
  certify 2129920 (b 20 (u 33554432) (b 26 (u 1048576) e)) (by decide +kernel)

theorem c6_1209 : Forces 6 ⟨50348544,613949712,21424288152⟩ :=
  certify 272 (b 9 (u 16384) e) (by decide +kernel)

theorem c6_1210 : Forces 6 ⟨50872832,613687568,21423894936⟩ :=
  certify 262144 (b 19 (u 16777216) e) (by decide +kernel)

theorem c6_1211 : Forces 6 ⟨50881024,613683472,21423888792⟩ :=
  certify 266512 (b 9 (u 16384) (b 13 (u 512) (b 19 (u 512) e))) (by decide +kernel)

theorem c6_1212 : Forces 6 ⟨50348560,613949704,21424288140⟩ :=
  certify 256 (b 9 (u 16) e) (by decide +kernel)

theorem c6_1213 : Forces 6 ⟨50872848,613687560,21423894924⟩ :=
  certify 262144 (b 19 (u 16777216) e) (by decide +kernel)

theorem c6_1214 : Forces 6 ⟨50881040,613683464,21423888780⟩ :=
  certify 266496 (b 9 (u 16) (b 13 (u 16384) (b 19 (u 8192) e))) (by decide +kernel)

theorem c6_1215 : Forces 6 ⟨50348816,613949576,21424287948⟩ :=
  certify 8328 (b 4 (u 512) (b 8 (u 16) (b 14 (u 16) e))) (by decide +kernel)

theorem c6_1216 : Forces 6 ⟨33571328,68690192,3443306904⟩ :=
  certify 532480 (b 14 (u 512) e) (by decide +kernel)

theorem c6_1217 : Forces 6 ⟨33571344,68690184,3443306892⟩ :=
  certify 256 (b 9 (u 16) e) (by decide +kernel)

theorem c6_1218 : Forces 6 ⟨33571600,68690056,3443306700⟩ :=
  certify 532616 (b 4 (u 512) (b 8 (u 16) (b 14 (u 16) e))) (by decide +kernel)

theorem c6_1219 : Forces 6 ⟨50873104,613687432,21423894732⟩ :=
  certify 545259520 (b 24 (b 3 (b 7 (b 13 (u 524288) (b 18 (b 20 (u 33554432) (b 26 (u 1048576) (v c6_1216))) (u 262144))) (u 128)) (b 7 (b 13 (u 524288) (b 18 (b 20 (u 33554432) (b 26 (u 1048576) (v c6_1217))) (u 262144))) (b 13 (u 128) (b 18 (b 20 (u 33554432) (b 26 (u 1048576) (v c6_1218))) (u 262144))))) e) (by decide +kernel)

theorem c6_1220 : Forces 6 ⟨33579520,68948240,3451820440⟩ :=
  certify 524288 (b 14 (u 512) e) (by decide +kernel)

theorem c6_1221 : Forces 6 ⟨33579536,68948232,3451820428⟩ :=
  certify 524288 (b 14 (u 8192) e) (by decide +kernel)

theorem c6_1222 : Forces 6 ⟨33579792,68948104,3451820236⟩ :=
  certify 524416 (b 8 (u 8192) (b 14 (u 256) e)) (by decide +kernel)

theorem c6_1223 : Forces 6 ⟨50881296,613683336,21423888588⟩ :=
  certify 545259520 (b 24 (b 3 (b 7 (b 12 (b 18 (b 20 (u 33554432) (b 26 (u 1048576) (v c6_1216))) (u 262144)) (b 18 (u 4096) (b 20 (u 33554432) (b 26 (u 1048576) (v c6_1220))))) (u 128)) (b 7 (b 12 (b 18 (b 20 (u 33554432) (b 26 (u 1048576) (v c6_1217))) (u 262144)) (b 18 (u 4096) (b 20 (u 33554432) (b 26 (u 1048576) (v c6_1221))))) (b 12 (b 18 (b 20 (u 33554432) (b 26 (u 1048576) (v c6_1218))) (u 262144)) (b 18 (u 4096) (b 20 (u 33554432) (b 26 (u 1048576) (v c6_1222))))))) e) (by decide +kernel)

theorem c6_1224 : Forces 6 ⟨856187664,211030152,33503484108⟩ :=
  certify 134217728 (b 28 (b 3 (b 7 (b 12 (b 18 (b 20 (u 33554432) (b 23 (u 16777216) (b 26 (u 1048576) (v c6_1209)))) (b 20 (u 33554432) (b 23 (u 536870912) (b 26 (u 1048576) (v c6_1210))))) (b 18 (u 4096) (b 20 (u 33554432) (b 23 (u 536870912) (b 26 (u 1048576) (v c6_1211)))))) (u 128)) (b 7 (b 12 (b 18 (b 20 (u 33554432) (b 23 (u 16777216) (b 26 (u 1048576) (v c6_1212)))) (b 20 (u 33554432) (b 23 (u 536870912) (b 26 (u 1048576) (v c6_1213))))) (b 18 (u 4096) (b 20 (u 33554432) (b 23 (u 536870912) (b 26 (u 1048576) (v c6_1214)))))) (b 12 (b 18 (b 20 (u 33554432) (b 23 (u 16777216) (b 26 (u 1048576) (v c6_1215)))) (b 20 (u 33554432) (b 23 (u 536870912) (b 26 (u 1048576) (v c6_1219))))) (b 18 (u 4096) (b 20 (u 33554432) (b 23 (u 536870912) (b 26 (u 1048576) (v c6_1223)))))))) e) (by decide +kernel)

theorem c6_1225 : Forces 6 ⟨923296528,146018440,33436440780⟩ :=
  certify 2097152 (b 26 (u 33554432) e) (by decide +kernel)

theorem c6_1226 : Forces 6 ⟨924345104,145002632,33435393228⟩ :=
  certify 2129920 (b 20 (u 33554432) (b 26 (u 1048576) e)) (by decide +kernel)

theorem c6_1227 : Forces 6 ⟨1071407888,2265224,33288330444⟩ :=
  certify 131072 (b 18 (b 3 (b 7 (b 12 (b 15 (b 21 (b 22 (v c6_535) (v c6_536)) (b 22 (v c6_547) (v c6_548))) (b 21 (u 32768) (b 22 (v c6_549) (v c6_550)))) (u 4096)) (u 128)) (b 7 (b 12 (b 15 (b 21 (b 22 (v c6_272) (v c6_273)) (b 22 (v c6_274) (v c6_275))) (b 21 (u 32768) (b 22 (v c6_276) (v c6_277)))) (u 4096)) (b 12 (b 15 (b 21 (b 22 (v c6_278) (v c6_279)) (b 22 (v c6_280) (v c6_281))) (b 21 (u 32768) (b 22 (v c6_282) (v c6_283)))) (u 4096)))) (b 22 (b 3 (b 7 (b 12 (b 15 (b 21 (v c6_551) (v c6_552)) (b 21 (u 32768) (v c6_553))) (b 15 (b 21 (v c6_1203) (v c6_1204)) (b 21 (u 32768) (v c6_1205)))) (u 128)) (b 7 (b 12 (b 15 (b 21 (v c6_307) (v c6_308)) (b 21 (u 32768) (v c6_312))) (b 15 (b 21 (v c6_1206) (v c6_1207)) (b 21 (u 32768) (v c6_1208)))) (b 12 (b 15 (b 21 (v c6_313) (v c6_314)) (b 21 (u 32768) (v c6_315))) (b 15 (b 21 (v c6_1224) (v c6_1225)) (b 21 (u 32768) (v c6_1226)))))) e)) (by decide +kernel)

theorem c6_1228 : Forces 6 ⟨1073738512,3208,33285999852⟩ :=
  certify 2048 (b 12 (b 3 (b 7 (b 10 (b 16 (v c6_1136) (v c6_1183)) (b 16 (u 1024) (v c6_1193))) (u 128)) (b 7 (b 10 (b 16 (v c6_541) (v c6_559)) (b 16 (u 1024) (v c6_1201))) (b 10 (b 16 (v c6_554) (v c6_571)) (b 16 (u 1024) (v c6_1202))))) (b 16 (b 3 (v c6_1137) (b 7 (v c6_921) (v c6_1227))) e)) (by decide +kernel)

theorem c6_1229 : Forces 6 ⟨1066942480,6595080,33292793612⟩ :=
  certify 2129920 (b 20 (u 33554432) (b 26 (u 1048576) e)) (by decide +kernel)

theorem c6_1230 : Forces 6 ⟨1073561616,174600,33286176588⟩ :=
  certify 2048 (b 16 (b 3 (u 16) (b 9 (u 8) (b 13 (b 15 (b 17 (v c6_634) (v c6_635)) (b 17 (v c6_646) (v c6_647))) (b 15 (b 17 (v c6_1198) (v c6_911)) (b 17 (v c6_1229) (v c6_919)))))) e) (by decide +kernel)

theorem c6_1231 : Forces 6 ⟨1073692688,47624,33286045644⟩ :=
  certify 2048 (b 16 (b 3 (u 16) (b 9 (u 8) (b 12 (b 13 (b 15 (v c6_635) (v c6_647)) (b 15 (v c6_911) (v c6_919))) (u 4096)))) e) (by decide +kernel)

theorem c6_1232 : Forces 6 ⟨1073594384,142856,33286143852⟩ :=
  certify 2048 (b 16 (b 3 (u 16) (b 9 (u 8) (b 10 (b 13 (b 17 (v c6_646) (v c6_647)) (b 17 (v c6_1229) (v c6_919))) (u 1024)))) e) (by decide +kernel)

theorem c6_1233 : Forces 6 ⟨1073725456,15880,33286012908⟩ :=
  certify 2048 (b 16 (b 3 (u 16) (b 9 (u 8) (b 10 (b 12 (b 13 (v c6_647) (v c6_919)) (u 4096)) (u 1024)))) e) (by decide +kernel)

theorem c6_1234 : Forces 6 ⟨436207632,617611784,33922925324⟩ :=
  certify 545259520 (b 28 (u 134217728) e) (by decide +kernel)

theorem c6_1235 : Forces 6 ⟨507510800,548536840,33851691788⟩ :=
  certify 547487744 (b 22 (u 134217728) (b 26 (u 4194304) (b 28 (u 4194304) e))) (by decide +kernel)

theorem c6_1236 : Forces 6 ⟨1061158928,12190216,33298567948⟩ :=
  certify 524288 (b 24 (b 3 (u 16) (b 9 (u 8) (b 17 (b 20 (b 21 (u 33554432) (b 23 (u 536870912) (v c6_895))) (b 21 (b 23 (u 536870912) (v c6_1234)) (b 23 (u 536870912) (v c6_362)))) (b 20 (b 21 (u 131072) (b 23 (u 131072) (v c6_897))) (b 21 (u 131072) (b 23 (u 131072) (v c6_1235))))))) e) (by decide +kernel)

theorem c6_1237 : Forces 6 ⟨772800528,291537416,33586661132⟩ :=
  certify 2129920 (b 20 (u 33554432) (b 26 (u 1048576) e)) (by decide +kernel)

theorem c6_1238 : Forces 6 ⟨1041235984,31490568,33318487820⟩ :=
  certify 8388608 (b 28 (u 536870912) e) (by decide +kernel)

theorem c6_1239 : Forces 6 ⟨1058013200,15237640,33301710604⟩ :=
  certify 8912896 (b 24 (u 536870912) (b 28 (u 16777216) e)) (by decide +kernel)

theorem c6_1240 : Forces 6 ⟨1045430288,27427336,33314297612⟩ :=
  certify 32768 (b 20 (b 3 (u 16) (b 9 (u 8) (b 17 (b 21 (u 33554432) (b 23 (b 24 (u 536870912) (v c6_877)) (b 24 (v c6_895) (v c6_642)))) (b 21 (u 131072) (b 23 (u 131072) (b 24 (v c6_897) (v c6_887))))))) e) (by decide +kernel)

theorem c6_1241 : Forces 6 ⟨508559376,547521032,33850644236⟩ :=
  certify 32768 (b 20 (b 3 (u 16) (b 9 (u 8) (b 17 (b 21 (u 33554432) (b 23 (v c6_882) (b 29 (u 8388608) (v c6_895)))) (b 21 (u 131072) (b 23 (u 131072) (b 29 (v c6_889) (v c6_897))))))) e) (by decide +kernel)

theorem c6_1242 : Forces 6 ⟨1062207504,11174408,33297520396⟩ :=
  certify 524288 (b 24 (b 3 (u 16) (b 9 (u 8) (b 15 (b 17 (b 21 (b 23 (u 536870912) (v c6_1234)) (b 23 (u 536870912) (v c6_362))) (b 21 (u 131072) (b 23 (u 131072) (v c6_1235)))) (b 17 (b 21 (u 32768) (b 23 (u 536870912) (v c6_367))) (b 21 (u 32768) (b 23 (u 131072) (v c6_1241))))))) e) (by decide +kernel)

theorem c6_1243 : Forces 6 ⟨1064370192,9079304,33295359820⟩ :=
  certify 2048 (b 16 (b 3 (u 16) (b 9 (u 8) (b 15 (b 17 (b 19 (b 23 (v c6_878) (v c6_879)) (b 23 (u 524288) (v c6_880))) (b 19 (b 23 (u 131072) (v c6_888)) (b 23 (u 131072) (v c6_1236)))) (b 17 (b 19 (b 23 (v c6_1237) (v c6_1238)) (b 23 (u 524288) (v c6_1239))) (b 19 (b 23 (u 131072) (v c6_1240)) (b 23 (u 131072) (v c6_1242))))))) e) (by decide +kernel)

theorem c6_1244 : Forces 6 ⟨1065353232,8126984,33294377740⟩ :=
  certify 2097152 (b 26 (u 33554432) e) (by decide +kernel)

theorem c6_1245 : Forces 6 ⟨907018256,161513992,33452574476⟩ :=
  certify 16777216 (b 29 (u 268435456) e) (by decide +kernel)

theorem c6_1246 : Forces 6 ⟨1049624592,23364104,33310107404⟩ :=
  certify 2129920 (b 20 (u 33554432) (b 26 (u 1048576) e)) (by decide +kernel)

theorem c6_1247 : Forces 6 ⟨1066401808,7111176,33293330188⟩ :=
  certify 32768 (b 20 (b 3 (u 16) (b 9 (u 8) (b 18 (b 19 (b 21 (u 33554432) (b 22 (v c6_641) (v c6_642))) (b 21 (u 33554432) (b 22 (v c6_473) (v c6_636)))) (b 19 (b 21 (u 33554432) (b 22 (u 262144) (v c6_644))) (b 21 (u 33554432) (b 22 (u 262144) (v c6_639))))))) e) (by decide +kernel)

theorem c6_1248 : Forces 6 ⟨1072758800,952840,33286979404⟩ :=
  certify 133120 (b 16 (b 3 (u 16) (b 9 (u 8) (b 15 (b 18 (b 19 (b 22 (v c6_1194) (v c6_879)) (b 22 (v c6_309) (v c6_880))) (b 19 (b 22 (u 262144) (v c6_1195)) (b 22 (u 262144) (v c6_1244)))) (b 18 (b 19 (b 22 (v c6_1245) (v c6_1238)) (b 22 (v c6_311) (v c6_1239))) (b 19 (b 22 (u 262144) (v c6_1246)) (b 22 (u 262144) (v c6_1247))))))) (b 22 (u 65536) e)) (by decide +kernel)

theorem c6_1249 : Forces 6 ⟨1072889872,825864,33286848460⟩ :=
  certify 301056 (b 16 (b 3 (u 16) (b 9 (u 8) (b 17 (b 19 (b 20 (b 23 (v c6_877) (v c6_642)) (b 23 (v c6_878) (v c6_879))) (b 20 (b 23 (u 524288) (v c6_636)) (b 23 (u 524288) (v c6_880)))) (b 19 (b 20 (b 23 (u 131072) (v c6_887)) (b 23 (u 131072) (v c6_888))) (b 20 (b 23 (u 131072) (v c6_898)) (b 23 (u 131072) (v c6_1236))))))) (b 17 (b 3 (u 16) (b 9 (u 8) (b 19 (b 20 (u 65536) (b 23 (v c6_881) (v c6_885))) (b 20 (u 65536) (b 23 (u 524288) (v c6_886)))))) (b 20 (u 65536) (b 23 (u 131072) e)))) (by decide +kernel)

theorem c6_1250 : Forces 6 ⟨510656528,545489416,33848549132⟩ :=
  certify 131072 (b 22 (b 3 (u 16) (b 9 (u 8) (b 15 (b 16 (b 23 (u 268435456) (b 29 (u 8388608) (v c6_361))) (u 65536)) (b 16 (b 23 (u 268435456) (b 29 (u 8388608) (v c6_364))) (u 65536))))) e) (by decide +kernel)

theorem c6_1251 : Forces 6 ⟨106954768,143852040,7945575180⟩ :=
  certify 65536 (b 21 (u 4194304) e) (by decide +kernel)

theorem c6_1252 : Forces 6 ⟨34603024,69239304,3428960012⟩ :=
  certify 2129920 (b 20 (u 33554432) e) (by decide +kernel)

theorem c6_1253 : Forces 6 ⟨108003344,142836232,7944527628⟩ :=
  certify 8519680 (b 22 (b 3 (u 16) (b 9 (u 8) (b 15 (b 16 (b 27 (u 2097152) (v c6_365)) (u 65536)) (b 16 (b 27 (v c6_1252) (v c6_366)) (u 65536))))) e) (by decide +kernel)

theorem c6_1254 : Forces 6 ⟨103874576,138578440,7931879244⟩ :=
  certify 133120 (b 16 (b 3 (u 16) (b 9 (u 8) (b 15 (b 22 (b 27 (u 2097152) (v c6_365)) (u 4194304)) (b 22 (b 27 (v c6_1252) (v c6_366)) (u 4194304))))) e) (by decide +kernel)

theorem c6_1255 : Forces 6 ⟨108068880,142772744,7944462156⟩ :=
  certify 8521728 (b 16 (b 3 (u 16) (b 9 (u 8) (b 15 (b 22 (b 27 (u 2097152) (v c6_365)) (u 4194304)) (b 22 (b 27 (v c6_1252) (v c6_366)) (u 4194304))))) (b 22 (u 65536) e)) (by decide +kernel)

theorem c6_1256 : Forces 6 ⟨510722064,545425928,33848483660⟩ :=
  certify 536870912 (b 28 (b 3 (u 16) (b 9 (u 8) (b 11 (b 15 (b 17 (v c6_368) (b 23 (u 131072) (v c6_1251))) (b 17 (v c6_369) (b 23 (u 131072) (v c6_1253)))) (b 15 (u 2048) (b 17 (u 2048) (b 23 (v c6_1254) (v c6_1255))))))) e) (by decide +kernel)

theorem c6_1257 : Forces 6 ⟨506494992,549520904,33852706604⟩ :=
  certify 1024 (b 15 (b 3 (u 16) (b 9 (u 8) (b 16 (b 22 (b 23 (u 268435456) (b 29 (u 8388608) (v c6_361))) (b 23 (v c6_883) (b 29 (u 8388608) (v c6_362)))) (b 22 (u 65536) (b 23 (v c6_884) (b 29 (u 8388608) (v c6_363))))))) e) (by decide +kernel)

theorem c6_1258 : Forces 6 ⟨370180112,681641480,33989021484⟩ :=
  certify 2097152 (b 20 (u 32768) (b 26 (u 33554432) e)) (by decide +kernel)

theorem c6_1259 : Forces 6 ⟨510689296,545457672,33848516396⟩ :=
  certify 131072 (b 22 (b 3 (u 16) (b 9 (u 8) (b 10 (b 16 (b 23 (u 268435456) (b 29 (u 8388608) (v c6_364))) (u 65536)) (b 16 (u 1024) (b 23 (u 268435456) (b 29 (u 8388608) (v c6_1258))))))) e) (by decide +kernel)

theorem c6_1260 : Forces 6 ⟨235929616,274760200,16926361356⟩ :=
  certify 2129920 (b 20 (u 33554432) (b 26 (u 1048576) e)) (by decide +kernel)

theorem c6_1261 : Forces 6 ⟨240123920,279085576,16939210508⟩ :=
  certify 8519680 (b 22 (b 3 (u 16) (b 9 (u 8) (b 15 (b 21 (u 134217728) (v c6_365)) (b 21 (u 32768) (v c6_366))))) e) (by decide +kernel)

theorem c6_1262 : Forces 6 ⟨510754832,545394184,33848450924⟩ :=
  certify 2048 (b 16 (b 3 (u 16) (b 9 (u 8) (b 10 (b 17 (b 23 (v c6_1260) (b 29 (u 8388608) (v c6_367))) (b 23 (u 131072) (b 29 (v c6_1261) (v c6_1241)))) (u 1024)))) e) (by decide +kernel)

theorem c6_1263 : Forces 6 ⟨1064402960,9047560,33295327084⟩ :=
  certify 524288 (b 24 (b 3 (u 16) (b 9 (u 8) (b 10 (b 11 (b 17 (b 23 (u 536870912) (v c6_370)) (b 23 (u 131072) (v c6_1250))) (b 17 (u 2048) (b 23 (u 536870912) (v c6_1256)))) (b 11 (b 17 (b 23 (u 536870912) (v c6_1257)) (b 23 (u 131072) (v c6_1259))) (b 17 (u 2048) (b 23 (u 536870912) (v c6_1262))))))) e) (by decide +kernel)

theorem c6_1264 : Forces 6 ⟨1072791568,921096,33286946668⟩ :=
  certify 524288 (b 24 (b 3 (u 16) (b 9 (u 8) (b 10 (b 11 (b 17 (v c6_370) (v c6_1250)) (b 17 (u 2048) (v c6_1256))) (b 11 (b 17 (v c6_1257) (v c6_1259)) (b 17 (u 2048) (v c6_1262)))))) e) (by decide +kernel)

theorem c6_1265 : Forces 6 ⟨201457680,308613640,16961633164⟩ :=
  certify 35651584 (b 26 (u 134217728) e) (by decide +kernel)

theorem c6_1266 : Forces 6 ⟨205651984,312807944,16974216076⟩ :=
  certify 268435456 (b 27 (u 67108864) e) (by decide +kernel)

theorem c6_1267 : Forces 6 ⟨510787600,545624584,33848950668⟩ :=
  certify 32768 (b 20 (b 3 (u 16) (b 9 (u 8) (b 12 (b 16 (b 18 (b 23 (u 131072) (b 29 (v c6_889) (v c6_897))) (u 262144)) (u 65536)) (b 16 (u 4096) (b 18 (u 4096) (b 23 (v c6_1265) (b 29 (v c6_1266) (v c6_903)))))))) e) (by decide +kernel)

theorem c6_1268 : Forces 6 ⟨102891536,139792904,7933393804⟩ :=
  certify 134217728 (b 26 (u 2097152) e) (by decide +kernel)

theorem c6_1269 : Forces 6 ⟨107085840,143987208,7945976716⟩ :=
  certify 8388608 (b 22 (u 131072) e) (by decide +kernel)

theorem c6_1270 : Forces 6 ⟨103940112,138777096,7932346252⟩ :=
  certify 134250496 (b 20 (u 2097152) (b 26 (u 1048576) e)) (by decide +kernel)

theorem c6_1271 : Forces 6 ⟨108134416,142971400,7944929164⟩ :=
  certify 8388608 (b 22 (u 131072) e) (by decide +kernel)

theorem c6_1272 : Forces 6 ⟨104005648,138713608,7932280780⟩ :=
  certify 2048 (b 16 (u 131072) e) (by decide +kernel)

theorem c6_1273 : Forces 6 ⟨108199952,142907912,7944863692⟩ :=
  certify 8390656 (b 16 (u 131072) (b 22 (u 65536) e)) (by decide +kernel)

theorem c6_1274 : Forces 6 ⟨510853136,545561096,33848885196⟩ :=
  certify 536870912 (b 28 (b 3 (u 16) (b 9 (u 8) (b 11 (b 12 (b 15 (b 18 (b 23 (u 131072) (v c6_1251)) (u 262144)) (b 18 (b 23 (u 131072) (v c6_1253)) (u 262144))) (b 15 (b 18 (u 4096) (b 23 (v c6_1268) (v c6_1269))) (b 18 (u 4096) (b 23 (v c6_1270) (v c6_1271))))) (b 12 (b 15 (u 2048) (b 18 (b 23 (v c6_1254) (v c6_1255)) (u 262144))) (b 15 (u 2048) (b 18 (u 4096) (b 23 (v c6_1272) (v c6_1273)))))))) e) (by decide +kernel)

theorem c6_1275 : Forces 6 ⟨237109264,274010632,16925981580⟩ :=
  certify 269484032 (b 21 (u 67108864) (b 25 (u 2097152) (b 27 (u 2097152) e))) (by decide +kernel)

theorem c6_1276 : Forces 6 ⟨510820368,545592840,33848917932⟩ :=
  certify 545260544 (b 15 (b 3 (u 16) (b 9 (u 8) (b 12 (u 131072) (b 16 (u 4096) (b 18 (u 4096) (b 22 (u 4096) (b 28 (v c6_1268) (v c6_1275)))))))) (b 22 (u 131072) (b 28 (b 3 (u 16) (b 9 (u 8) (b 12 (u 131072) (b 16 (u 4096) (b 18 (u 4096) (v c6_1270)))))) e))) (by decide +kernel)

theorem c6_1277 : Forces 6 ⟨510885904,545529352,33848852460⟩ :=
  certify 2048 (b 16 (b 3 (u 16) (b 9 (u 8) (b 10 (b 12 (b 18 (b 23 (u 131072) (b 29 (v c6_1261) (v c6_1241))) (u 262144)) (u 4096)) (u 1024)))) e) (by decide +kernel)

theorem c6_1278 : Forces 6 ⟨1072922640,794120,33286815724⟩ :=
  certify 524288 (b 24 (b 3 (u 16) (b 9 (u 8) (b 10 (b 11 (b 12 (v c6_1250) (b 18 (u 4096) (v c6_1267))) (b 12 (v c6_1256) (b 18 (u 4096) (v c6_1274)))) (b 11 (b 12 (v c6_1259) (b 18 (u 4096) (v c6_1276))) (b 12 (v c6_1262) (b 18 (u 4096) (v c6_1277))))))) e) (by decide +kernel)

theorem c6_1279 : Forces 6 ⟨1083408,35722824,1180923886⟩ :=
  certify 35651584 (b 20 (u 32768) e) (by decide +kernel)

theorem c6_1280 : Forces 6 ⟨101746704,136386120,7925364718⟩ :=
  certify 134217728 (b 26 (b 3 (u 16) (b 6 (u 2048) (b 9 (u 8) (b 10 (u 64) (b 12 (u 64) (b 16 (u 64) (b 21 (u 33554432) (v c6_1279)))))))) e) (by decide +kernel)

theorem c6_1281 : Forces 6 ⟨103843856,138483272,7931656174⟩ :=
  certify 134217728 (b 26 (b 3 (u 16) (b 6 (u 2048) (b 9 (u 8) (b 10 (u 64) (b 12 (u 64) (b 16 (u 64) (v c6_1279))))))) e) (by decide +kernel)

theorem c6_1282 : Forces 6 ⟨506497040,549525064,33852717038⟩ :=
  certify 545259520 (b 28 (b 3 (u 16) (b 6 (u 2048) (b 9 (u 8) (b 10 (u 64) (b 12 (u 64) (b 16 (u 64) (b 22 (v c6_1280) (v c6_1281)))))))) e) (by decide +kernel)

theorem c6_1283 : Forces 6 ⟨103907344,138546696,7931846508⟩ :=
  certify 133120 (b 16 (b 3 (u 16) (b 9 (u 8) (b 10 (b 22 (b 27 (v c6_1252) (v c6_366)) (u 4194304)) (u 1024)))) e) (by decide +kernel)

theorem c6_1284 : Forces 6 ⟨34635792,69273096,3429060396⟩ :=
  certify 2097152 (b 20 (u 32768) e) (by decide +kernel)

theorem c6_1285 : Forces 6 ⟨101744656,136381960,7925354284⟩ :=
  certify 136314880 (b 20 (u 32768) (b 26 (u 33554432) e)) (by decide +kernel)

theorem c6_1286 : Forces 6 ⟨108101648,142741000,7944429420⟩ :=
  certify 8521728 (b 16 (b 3 (u 16) (b 9 (u 8) (b 10 (b 22 (b 27 (v c6_1252) (v c6_366)) (u 4194304)) (u 1024)))) (b 22 (b 3 (u 16) (b 9 (u 8) (b 10 (u 65536) (b 27 (v c6_1284) (v c6_1285))))) e)) (by decide +kernel)

theorem c6_1287 : Forces 6 ⟨103909392,138548808,7931852782⟩ :=
  certify 131072 (b 16 (u 2048) e) (by decide +kernel)

theorem c6_1288 : Forces 6 ⟨34637840,69277256,3429070830⟩ :=
  certify 2097152 (b 20 (u 32768) e) (by decide +kernel)

theorem c6_1289 : Forces 6 ⟨108103696,142743112,7944435694⟩ :=
  certify 8519680 (b 16 (u 2048) (b 22 (b 3 (u 16) (b 6 (u 2048) (b 9 (u 8) (b 10 (u 64) (b 12 (u 64) (b 27 (v c6_1288) (v c6_1280))))))) e)) (by decide +kernel)

theorem c6_1290 : Forces 6 ⟨510756880,545396296,33848457198⟩ :=
  certify 536870912 (b 28 (b 3 (u 16) (b 6 (b 9 (u 8) (b 10 (b 12 (b 17 (u 2048) (b 23 (v c6_1254) (v c6_1255))) (u 4096)) (b 12 (b 17 (u 2048) (b 23 (v c6_1283) (v c6_1286))) (u 4096)))) (b 9 (u 8) (b 10 (u 64) (b 12 (u 64) (b 17 (v c6_1281) (b 23 (v c6_1287) (v c6_1289)))))))) e) (by decide +kernel)

theorem c6_1291 : Forces 6 ⟨1064405008,9049672,33295333358⟩ :=
  certify 524288 (b 24 (b 3 (u 16) (b 6 (b 9 (u 8) (b 10 (b 12 (b 17 (u 2048) (b 23 (u 536870912) (v c6_1256))) (u 4096)) (b 12 (b 17 (u 2048) (b 23 (u 536870912) (v c6_1262))) (u 4096)))) (b 9 (u 8) (b 10 (u 64) (b 12 (u 64) (b 17 (b 23 (u 536870912) (v c6_1282)) (b 23 (u 536870912) (v c6_1290)))))))) e) (by decide +kernel)

theorem c6_1292 : Forces 6 ⟨637534224,422576648,33721795340⟩ :=
  certify 136314880 (b 26 (u 33554432) e) (by decide +kernel)

theorem c6_1293 : Forces 6 ⟨638582800,421560840,33720747788⟩ :=
  certify 136347648 (b 20 (u 33554432) (b 26 (u 1048576) e)) (by decide +kernel)

theorem c6_1294 : Forces 6 ⟨1047527440,25395720,33312202508⟩ :=
  certify 131072 (b 22 (b 3 (u 16) (b 9 (u 8) (b 15 (b 16 (b 23 (b 24 (u 268435456) (v c6_1292)) (b 24 (v c6_361) (v c6_1194))) (u 65536)) (b 16 (b 23 (b 24 (u 268435456) (v c6_1293)) (b 24 (v c6_364) (v c6_1245))) (u 65536))))) e) (by decide +kernel)

theorem c6_1295 : Forces 6 ⟨1064304656,9142792,33295425292⟩ :=
  certify 131072 (b 22 (b 3 (u 16) (b 9 (u 8) (b 15 (b 16 (b 19 (b 23 (v c6_1292) (v c6_1194)) (b 23 (u 524288) (v c6_309))) (u 65536)) (b 16 (b 19 (b 23 (v c6_1293) (v c6_1245)) (b 23 (u 524288) (v c6_311))) (u 65536))))) e) (by decide +kernel)

theorem c6_1296 : Forces 6 ⟨1055916048,17269256,33303822092⟩ :=
  certify 131072 (b 22 (b 3 (u 16) (b 9 (u 8) (b 15 (b 16 (b 18 (b 24 (v c6_361) (v c6_1194)) (u 262144)) (u 65536)) (b 16 (b 18 (b 24 (v c6_364) (v c6_1245)) (u 262144)) (u 65536))))) e) (by decide +kernel)

theorem c6_1297 : Forces 6 ⟨1072693264,1016328,33287044876⟩ :=
  certify 131072 (b 22 (b 3 (u 16) (b 9 (u 8) (b 15 (b 16 (b 18 (b 19 (v c6_1194) (v c6_309)) (u 262144)) (u 65536)) (b 16 (b 18 (b 19 (v c6_1245) (v c6_311)) (u 262144)) (u 65536))))) e) (by decide +kernel)

theorem c6_1298 : Forces 6 ⟨1056047120,17142280,33303691148⟩ :=
  certify 69632 (b 17 (b 3 (u 16) (b 9 (u 8) (b 15 (b 18 (b 21 (b 24 (v c6_1234) (v c6_631)) (b 24 (v c6_362) (v c6_879))) (b 21 (b 24 (u 262144) (v c6_632)) (b 24 (u 262144) (v c6_1195)))) (b 18 (b 21 (u 32768) (b 24 (v c6_367) (v c6_1238))) (b 21 (u 32768) (b 24 (u 262144) (v c6_1246))))))) (b 21 (u 131072) e)) (by decide +kernel)

theorem c6_1299 : Forces 6 ⟨1072824336,889352,33286913932⟩ :=
  certify 593920 (b 17 (b 3 (u 16) (b 9 (u 8) (b 15 (b 18 (b 21 (b 24 (v c6_1234) (v c6_631)) (b 24 (v c6_362) (v c6_879))) (b 21 (b 24 (u 262144) (v c6_632)) (b 24 (u 262144) (v c6_1195)))) (b 18 (b 21 (u 32768) (b 24 (v c6_367) (v c6_1238))) (b 21 (u 32768) (b 24 (u 262144) (v c6_1246))))))) (b 21 (u 131072) (b 24 (b 3 (u 16) (b 9 (u 8) (b 15 (v c6_1235) (v c6_1241)))) e))) (by decide +kernel)

theorem c6_1300 : Forces 6 ⟨638615568,421594632,33720848172⟩ :=
  certify 136314880 (b 20 (u 32768) (b 26 (u 33554432) e)) (by decide +kernel)

theorem c6_1301 : Forces 6 ⟨907051024,161547784,33452674860⟩ :=
  certify 16777216 (b 29 (u 268435456) e) (by decide +kernel)

theorem c6_1302 : Forces 6 ⟨1047560208,25363976,33312169772⟩ :=
  certify 131072 (b 22 (b 3 (u 16) (b 9 (u 8) (b 10 (b 16 (b 23 (b 24 (u 268435456) (v c6_1293)) (b 24 (v c6_364) (v c6_1245))) (u 65536)) (b 16 (u 1024) (b 23 (b 24 (u 268435456) (v c6_1300)) (b 24 (v c6_1258) (v c6_1301))))))) e) (by decide +kernel)

theorem c6_1303 : Forces 6 ⟨1064337424,9111048,33295392556⟩ :=
  certify 524288 (b 24 (b 3 (u 16) (b 9 (u 8) (b 10 (b 16 (b 17 (b 23 (u 536870912) (v c6_367)) (b 23 (u 131072) (v c6_1241))) (b 17 (b 23 (u 536870912) (v c6_370)) (b 23 (u 131072) (v c6_1250)))) (b 16 (u 1024) (b 17 (b 23 (u 536870912) (v c6_1257)) (b 23 (u 131072) (v c6_1259))))))) e) (by decide +kernel)

theorem c6_1304 : Forces 6 ⟨1055948816,17237512,33303789356⟩ :=
  certify 131072 (b 22 (b 3 (u 16) (b 9 (u 8) (b 10 (b 16 (b 18 (b 24 (v c6_364) (v c6_1245)) (u 262144)) (u 65536)) (b 16 (u 1024) (b 18 (b 24 (v c6_1258) (v c6_1301)) (u 262144)))))) e) (by decide +kernel)

theorem c6_1305 : Forces 6 ⟨1072726032,984584,33287012140⟩ :=
  certify 524288 (b 24 (b 3 (u 16) (b 9 (u 8) (b 10 (b 16 (b 17 (v c6_367) (v c6_1241)) (b 17 (v c6_370) (v c6_1250))) (b 16 (u 1024) (b 17 (v c6_1257) (v c6_1259)))))) e) (by decide +kernel)

theorem c6_1306 : Forces 6 ⟨943718416,94503432,32342233868⟩ :=
  certify 67108864 (b 27 (u 4194304) e) (by decide +kernel)

theorem c6_1307 : Forces 6 ⟨952107024,86376968,32333853452⟩ :=
  certify 67371008 (b 23 (u 4194304) (b 27 (u 4194304) e)) (by decide +kernel)

theorem c6_1308 : Forces 6 ⟨1052770320,20316680,33306964748⟩ :=
  certify 1048576 (b 25 (b 3 (u 16) (b 9 (u 8) (b 17 (b 18 (b 21 (b 24 (v c6_894) (v c6_640)) (u 2097152)) (b 21 (b 24 (u 262144) (v c6_643)) (u 2097152))) (b 18 (b 21 (u 131072) (b 24 (v c6_896) (v c6_1306))) (b 21 (u 131072) (b 24 (u 262144) (v c6_1307))))))) e) (by decide +kernel)

theorem c6_1309 : Forces 6 ⟨1056079888,17110536,33303658412⟩ :=
  certify 70656 (b 15 (b 3 (u 16) (b 9 (u 8) (b 17 (b 18 (b 21 (b 24 (v c6_1234) (v c6_631)) (b 24 (v c6_362) (v c6_879))) (b 21 (b 24 (u 262144) (v c6_632)) (b 24 (u 262144) (v c6_1195)))) (b 18 (b 21 (u 131072) (b 24 (v c6_1235) (v c6_888))) (b 21 (u 131072) (b 24 (u 262144) (v c6_1308))))))) (b 17 (b 3 (u 16) (b 9 (u 8) (b 18 (b 21 (u 32768) (b 24 (v c6_367) (v c6_1238))) (b 21 (u 32768) (b 24 (u 262144) (v c6_1246)))))) (b 21 (u 32768) e))) (by decide +kernel)

theorem c6_1310 : Forces 6 ⟨1072857104,857608,33286881196⟩ :=
  certify 524288 (b 24 (b 3 (u 16) (b 9 (u 8) (b 10 (b 12 (b 16 (v c6_1241) (v c6_1250)) (b 16 (u 4096) (b 18 (u 4096) (v c6_1267)))) (b 12 (b 16 (u 1024) (v c6_1259)) (b 16 (u 1024) (b 18 (u 4096) (v c6_1276))))))) e) (by decide +kernel)

theorem c6_1311 : Forces 6 ⟨1072924688,792136,33286813678⟩ :=
  certify 64 (b 11 (b 3 (u 16) (b 9 (u 8) (b 10 (b 12 (b 18 (b 19 (v c6_1294) (v c6_1295)) (b 19 (v c6_1296) (v c6_1297))) (b 18 (u 4096) (b 19 (v c6_1298) (v c6_1299)))) (b 12 (b 18 (b 19 (v c6_1302) (v c6_1303)) (b 19 (v c6_1304) (v c6_1305))) (b 18 (u 4096) (b 19 (v c6_1309) (v c6_1310))))))) e) (by decide +kernel)

theorem c6_1312 : Forces 6 ⟨1073727504,13896,33286010862⟩ :=
  certify 8192 (b 14 (b 3 (u 16) (b 6 (b 9 (u 8) (b 10 (b 12 (b 18 (v c6_1243) (v c6_1248)) (b 18 (u 4096) (v c6_1249))) (b 12 (b 18 (v c6_1263) (v c6_1264)) (b 18 (u 4096) (v c6_1278))))) (b 9 (u 8) (b 10 (u 64) (b 12 (u 64) (b 18 (v c6_1291) (v c6_1311))))))) (b 18 (u 16384) e)) (by decide +kernel)

theorem c6_1313 : Forces 6 ⟨1065353216,8126464,33294376960⟩ :=
  certify 2097152 (b 26 (u 33554432) e) (by decide +kernel)

theorem c6_1314 : Forces 6 ⟨1066401792,7110656,33293329408⟩ :=
  certify 32768 (b 20 (b 18 (b 19 (b 21 (u 33554432) (b 22 (v c6_772) (v c6_773))) (b 21 (u 33554432) (b 22 (v c6_778) (v c6_786)))) (b 19 (b 21 (u 33554432) (b 22 (u 262144) (v c6_775))) (b 21 (u 33554432) (b 22 (u 262144) (v c6_1129))))) e) (by decide +kernel)

theorem c6_1315 : Forces 6 ⟨1073283072,444416,33286454848⟩ :=
  certify 2048 (b 16 (b 14 (b 15 (b 17 (b 18 (v c6_807) (v c6_1313)) (b 18 (v c6_811) (v c6_1074))) (b 17 (b 18 (v c6_1110) (v c6_1314)) (b 18 (v c6_1112) (v c6_1106)))) (b 15 (b 17 (b 18 (u 16384) (v c6_799)) (b 18 (u 16384) (v c6_804))) (b 17 (b 18 (u 16384) (v c6_1130)) (b 18 (u 16384) (v c6_1131))))) e) (by decide +kernel)

theorem c6_1316 : Forces 6 ⟨1073545216,190464,33286192960⟩ :=
  certify 2048 (b 16 (b 13 (b 14 (b 15 (b 17 (v c6_1313) (v c6_1074)) (b 17 (v c6_1314) (v c6_1106))) (b 15 (b 17 (v c6_799) (v c6_804)) (b 17 (v c6_1130) (v c6_1131)))) (b 14 (b 15 (b 17 (u 8192) (v c6_1087)) (b 17 (u 8192) (v c6_1113))) (b 15 (b 17 (u 8192) (v c6_812)) (b 17 (u 8192) (v c6_1135))))) e) (by decide +kernel)

theorem c6_1317 : Forces 6 ⟨1073562112,174352,33286176216⟩ :=
  certify 272 (b 9 (b 11 (b 13 (b 15 (b 17 (v c6_822) (v c6_823)) (b 17 (v c6_1180) (v c6_1181))) (b 15 (b 17 (u 8192) (v c6_825)) (b 17 (u 8192) (v c6_1182)))) (b 13 (b 15 (u 2048) (b 17 (u 2048) (v c6_1315))) (b 15 (u 2048) (b 17 (u 2048) (v c6_1316))))) e) (by decide +kernel)

theorem c6_1318 : Forces 6 ⟨1066942464,6595072,33292793616⟩ :=
  certify 2129920 (b 20 (u 33554432) (b 26 (u 1048576) e)) (by decide +kernel)

theorem c6_1319 : Forces 6 ⟨1066926592,6603024,33292805528⟩ :=
  certify 2129920 (b 20 (u 33554432) (b 26 (u 1048576) e)) (by decide +kernel)

theorem c6_1320 : Forces 6 ⟨1071120896,2539792,33288615320⟩ :=
  certify 131072 (b 22 (b 4 (u 512) (b 8 (u 16) (b 14 (u 16) (b 15 (b 18 (b 21 (v c6_478) (v c6_479)) (b 21 (v c6_480) (v c6_481))) (b 18 (b 21 (u 32768) (v c6_529)) (b 21 (u 32768) (v c6_530))))))) e) (by decide +kernel)

theorem c6_1321 : Forces 6 ⟨1066942976,6594832,33292793240⟩ :=
  certify 272 (b 9 (b 13 (b 15 (b 18 (u 16384) (b 21 (b 22 (v c6_802) (v c6_798)) (b 22 (v c6_803) (v c6_799)))) (b 18 (u 16384) (b 21 (u 32768) (b 22 (v c6_1062) (v c6_1130))))) (u 8192)) e) (by decide +kernel)

theorem c6_1322 : Forces 6 ⟨1073594880,142608,33286143480⟩ :=
  certify 2048 (b 16 (b 4 (b 8 (b 10 (b 13 (u 512) (b 17 (v c6_1318) (v c6_1069))) (u 1024)) (u 256)) (b 8 (u 16) (b 10 (b 13 (b 17 (v c6_1319) (v c6_1320)) (b 17 (v c6_1321) (v c6_1136))) (u 1024)))) e) (by decide +kernel)

theorem c6_1323 : Forces 6 ⟨1073562128,174344,33286176204⟩ :=
  certify 2048 (b 16 (b 3 (b 8 (u 16) (b 13 (b 15 (b 17 (v c6_1186) (v c6_1188)) (b 17 (v c6_1319) (v c6_1320))) (b 15 (b 17 (v c6_1191) (v c6_813)) (b 17 (v c6_1321) (v c6_1136))))) (b 8 (b 13 (b 15 (b 17 (v c6_634) (v c6_635)) (b 17 (v c6_646) (v c6_647))) (b 15 (b 17 (v c6_1198) (v c6_911)) (b 17 (v c6_1229) (v c6_919)))) (b 13 (b 15 (b 17 (v c6_470) (v c6_484)) (b 17 (v c6_528) (v c6_532))) (b 15 (b 17 (v c6_488) (v c6_504)) (b 17 (v c6_540) (v c6_541)))))) e) (by decide +kernel)

theorem c6_1324 : Forces 6 ⟨1073594896,142600,33286143468⟩ :=
  certify 2048 (b 16 (b 3 (b 8 (u 16) (b 10 (b 13 (b 17 (v c6_1319) (v c6_1320)) (b 17 (v c6_1321) (v c6_1136))) (u 1024))) (b 8 (b 10 (b 13 (b 17 (v c6_646) (v c6_647)) (b 17 (v c6_1229) (v c6_919))) (u 1024)) (b 10 (b 13 (b 17 (v c6_528) (v c6_532)) (b 17 (v c6_540) (v c6_541))) (u 1024)))) e) (by decide +kernel)

theorem c6_1325 : Forces 6 ⟨1073740560,1224,33285997806⟩ :=
  certify 128 (b 8 (b 3 (u 16) (b 6 (b 10 (b 12 (v c6_1230) (v c6_1231)) (b 12 (v c6_1232) (v c6_1233))) (b 10 (u 64) (b 12 (u 64) (v c6_1312))))) (b 12 (b 3 (b 6 (b 10 (v c6_1317) (v c6_1322)) (u 64)) (b 6 (b 10 (v c6_1323) (v c6_1324)) (u 64))) e)) (by decide +kernel)

theorem c6_1326 : Forces 6 ⟨1073740700,1090,33285997667⟩ :=
  certify 2 (b 2 (b 6 (b 10 (v c6_1179) (v c6_1228)) (b 10 (u 64) (v c6_1325))) e) (by decide +kernel)

end LinkStones.Seven

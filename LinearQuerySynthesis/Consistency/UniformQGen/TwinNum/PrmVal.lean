import LinearQuerySynthesis.Consistency.UniformQGen.TwinNum.PrmTwin
import LinearQuerySynthesis.Consistency.UniformQGen.TwinNum.PrmSem
import LinearQuerySynthesis.Consistency.UniformQGen.TwinNum.NumsVal
import LinearQuerySynthesis.Consistency.TerminalPrep.TwinNum.PrmVal

set_option autoImplicit false

/-!
Index table of `gv n p` (the table `W12 n p` of `Prm.lean`): `0` `n`, `1` `p`, `6` `J`, `8` `size J`,
`11` `L`, `22` `K₁`, `23` `D`, `26` `qQ`, `28` `Kh`, `37` `rCh`, `45` `KW`, `46` `KE = KM`,
`48` `fieldDeg n`, `51` `estar L`, `53` `∑ e_{u+1}`, `55` `⌈log₂(L + 1)⌉`, `56` `2^Kh`; `59` `gW`, `64` the
scratch, `69` `card EWX`, `71` `card TWrX`, `73` `card TWkX`, `77` `card QA`, `85` `card PrepA`,
`109` `card TPoolX`, `112, 85, 118, 95, 95, 123, 126` the stage pool's parts, `120` `nOutX`,
`121` `nInX`, `132` `card StPoolX`, `133` `card WPE`, `134` `rOff 0`, `137` `card (WL J)`, `141` `card AW`,
`143` the response wire, `144` `card CTop`, `148` `card XTop`, `149` `J gW`, `151` the number of
address wires.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

namespace TNC

open IBC.LP.TN

variable (n p : ℕ)

theorem f0 : gv n p 0 = n := gv_0 n p


































theorem v134 : gv n p 134 = twrxN n p + wpeN n p := by
  rw [gv_134, v71, v133]

theorem v137 : gv n p 137 = wlN n p (Prm.J n) := by
  rw [gv_137, gv_136, gv_135, f6, v69, v134, v77]
  ring

theorem v141 : gv n p 141 = awN n p := by
  simp only [gv_141, gv_140, gv_138, gv_139, f8, f22, f26, awN]

theorem v143 : gv n p 143 = wlN n p (Prm.J n) + kmN n p + awN n p := by
  rw [gv_143, gv_142, v137, f46, v141]

theorem v144 : gv n p 144 = ctopN n p := by
  rw [gv_144, v143]

theorem v148 : gv n p 148 = ctopN n p + (2 + (2 * ((ctopN n p - n) + 2) + 3)) := by
  rw [gv_148, gv_147, gv_146, gv_145, v144, f0]
  omega

theorem v149 : gv n p 149 = Prm.J n * gWN n p := by
  rw [gv_149, f6, v59]

theorem v151 : gv n p 151 = kmN n p + awN n p + Prm.J n * gWN n p := by
  rw [gv_151, gv_150, f46, v141, v149]

end TNC

end GenA2

end RS

end Refined

end LinearQuerySynthesis

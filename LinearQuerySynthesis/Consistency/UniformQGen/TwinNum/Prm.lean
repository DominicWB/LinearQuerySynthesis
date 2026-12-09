import LinearQuerySynthesis.Consistency.UniformQGen.TwinNum.Tbl
import LinearQuerySynthesis.Consistency.TerminalPrep.TwinNum.Prm

set_option autoImplicit false

/-! Definitions and lemmas for `LinearQuerySynthesis.Consistency.UniformQGen.TwinNum.Prm` (`gv_3`, `gv_4`, `gv_7`, `gv_9`, `gv_21`, `gv_27`, ...). -/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

namespace TN

open Exec Gen










section Vals

variable (n p : ℕ)











theorem gv_3 : gv n p 3 = 0 := gv_of n p (W0_pre n p) (by simp [W0])
theorem gv_4 : gv n p 4 = 180 * n := gv_of n p (W0_pre n p) (by simp [W0])
theorem gv_7 : gv n p 7 = 0 := gv_of n p (W0_pre n p) (by simp [W0])
theorem gv_9 : gv n p 9 = p + 10 := gv_of n p (W0_pre n p) (by simp [W0])
theorem gv_21 : gv n p 21 = 0 := by
  have h := (gadget2 n p _ _ (V := W1 n p) (W2_pre n p)).1
  rw [W1_len] at h
  exact h
theorem gv_27 : gv n p 27 = 0 := by
  have h := (gadget2 n p _ _ (V := W3 n p) (W4_pre n p)).1
  rw [W3_len] at h
  exact h
theorem gv_33 : gv n p 33 = 0 := by
  have h := (gadget2 n p _ _ (V := W5 n p) (W6_pre n p)).1
  rw [W5_len] at h
  exact h
theorem gv_50 : gv n p 50 = 0 := by
  have h := (gadget2 n p _ _ (V := W7 n p) (W8_pre n p)).1
  rw [W7_len] at h
  exact h
theorem gv_52 : gv n p 52 = gv n p 11 / 2 ^ gv n p 11 := by
  have h := (gadget2 n p _ _ (V := W8 n p) (W9_pre n p)).1
  rw [W8_len] at h
  rw [h, ← gv_of n p (W8_pre n p) (j := 11) (by rw [W8_len]; omega)]
theorem gv_54 : gv n p 54 = 0 := by
  have h := (gadget2 n p _ _ (V := W9 n p) (W10_pre n p)).1
  rw [W9_len] at h
  exact h
theorem gv_57 : gv n p 57 = 0 := by
  have h := (gadget2 n p _ _ (V := W10 n p) (W11_pre n p)).2
  rw [W10_len] at h
  simp only [Nat.reduceAdd] at h
  exact h
theorem gv_134 : gv n p 134 = gv n p 71 + gv n p 133 := seg5 n p 76 (by decide)
theorem gv_135 : gv n p 135 = gv n p 6 * gv n p 69 := seg5 n p 77 (by decide)
theorem gv_136 : gv n p 136 = gv n p 135 + gv n p 134 := seg5 n p 78 (by decide)
theorem gv_137 : gv n p 137 = gv n p 136 + gv n p 77 := seg5 n p 79 (by decide)
theorem gv_138 : gv n p 138 = gv n p 8 + 3 := seg5 n p 80 (by decide)
theorem gv_139 : gv n p 139 = 4 * gv n p 22 := seg5 n p 81 (by decide)
theorem gv_140 : gv n p 140 = gv n p 138 + gv n p 139 := seg5 n p 82 (by decide)
theorem gv_141 : gv n p 141 = gv n p 140 + gv n p 26 := seg5 n p 83 (by decide)
theorem gv_142 : gv n p 142 = gv n p 137 + gv n p 46 := seg5 n p 84 (by decide)
theorem gv_143 : gv n p 143 = gv n p 142 + gv n p 141 := seg5 n p 85 (by decide)
theorem gv_144 : gv n p 144 = gv n p 143 + 1 := seg5 n p 86 (by decide)
theorem gv_145 : gv n p 145 = gv n p 144 - gv n p 0 := seg5 n p 87 (by decide)
theorem gv_146 : gv n p 146 = 2 * gv n p 145 := seg5 n p 88 (by decide)
theorem gv_147 : gv n p 147 = gv n p 146 + 9 := seg5 n p 89 (by decide)
theorem gv_148 : gv n p 148 = gv n p 144 + gv n p 147 := seg5 n p 90 (by decide)
theorem gv_149 : gv n p 149 = gv n p 6 * gv n p 59 := seg5 n p 91 (by decide)
theorem gv_150 : gv n p 150 = gv n p 46 + gv n p 141 := seg5 n p 92 (by decide)
theorem gv_151 : gv n p 151 = gv n p 150 + gv n p 149 := seg5 n p 93 (by decide)

end Vals

end TN

end LP

end IBC

end LinearQuerySynthesis

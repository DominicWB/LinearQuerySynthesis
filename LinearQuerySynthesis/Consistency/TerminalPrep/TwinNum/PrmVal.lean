import LinearQuerySynthesis.Consistency.TerminalPrep.TwinNum.Prm
import LinearQuerySynthesis.Consistency.TerminalPrep.TwinNum.PrmTwin
import LinearQuerySynthesis.Consistency.TerminalPrep.TwinNum.PrmSem
import LinearQuerySynthesis.Consistency.TerminalPrep.TwinNum.NumsVal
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

theorem f6 : type_of% @_root_.LinearQuerySynthesis.IBC.LP.TN.gv_6 :=
  @_root_.LinearQuerySynthesis.IBC.LP.TN.gv_6
theorem f8 : type_of% @_root_.LinearQuerySynthesis.IBC.LP.TN.gv_8 :=
  @_root_.LinearQuerySynthesis.IBC.LP.TN.gv_8
theorem f11 : type_of% @_root_.LinearQuerySynthesis.IBC.LP.TN.gv_11 :=
  @_root_.LinearQuerySynthesis.IBC.LP.TN.gv_11

theorem f22 : gv n p 22 = Prm.K₁ n p := by
  simp only [gv_22, gv_18, gv_14, gv_13, gv_12, gv_17, gv_16, gv_15, gv_1, gv_2, gv_8, gv_11]
  exact (K1_size n p).symm

theorem f23 : gv n p 23 = Prm.D n p := by
  simp only [gv_23, gv_10]
  exact (D_eq n p).symm

theorem f26 : gv n p 26 = Prm.qQ n p := by
  simp only [gv_26, gv_25, gv_24, f22, f23]
  rfl

theorem f28 : gv n p 28 = Prm.Kh n p := by
  rw [gv_28, f26, Kh_eq]

theorem f37 : gv n p 37 = rCh n p := by
  simp only [gv_37, gv_36, gv_35, gv_34, gv_31, gv_30, gv_29, gv_0, gv_1]
  exact (rCh_eq n p).symm

theorem f45 : gv n p 45 = kwF (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) := by
  simp only [gv_45, gv_41, gv_40, gv_39, gv_38, gv_44, gv_43, gv_42, f26, f23, f28, f37, kwF]
  omega

theorem f46 : gv n p 46 = kmN n p := by
  rw [gv_46, f22, f45]

theorem f48 : gv n p 48 = fieldDeg n := by
  rw [gv_48, gv_47, gv_0, fieldDeg_eq]

theorem f51 : gv n p 51 = estar (Prm.L n p) := by
  rw [gv_51, gv_49, gv_11, estar_size]

theorem f53 : gv n p 53 = eSF (Prm.L n p) := by
  rw [gv_53, gv_11, eSF_eq]

theorem f55 : gv n p 55 = Nat.clog 2 (Prm.L n p + 1) := by
  rw [gv_55, gv_11, clogL]

theorem f56 : gv n p 56 = 2 ^ Prm.Kh n p := by
  rw [gv_56, f28]

theorem v59 : gv n p 59 = gWN n p := by
  rw [gv_59, gv_58, f51, f48, f53]

theorem v64 : gv n p 64 = swxF (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) := by
  simp only [gv_64, gv_63, gv_62, gv_61, gv_60, f22, f45, f26, f37, swxF]

theorem v69 : gv n p 69 = ewxN n p := by
  simp only [gv_69, gv_68, gv_66, gv_65, gv_67, v59, v64, f22, ewxN, ewxF, gWN]
  ring

theorem v71 : gv n p 71 = twrxN n p := by
  simp only [gv_71, gv_70, gv_60, v64, f22, twrxN, twrxF]
  ring

theorem v73 : gv n p 73 = nwtF (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) := by
  simp only [gv_73, gv_72, v64, f22, nwtF]
  ring

theorem v77 : gv n p 77 = qaN n p := by
  simp only [gv_77, gv_76, gv_74, gv_75, f51, f37, qaN, qaF]

theorem v85 : gv n p 85 = prepF (Prm.qQ n p) (Prm.Kh n p) (rCh n p) := by
  simp only [gv_85, gv_84, gv_83, gv_82, gv_78, gv_79, gv_80, gv_81, f37, f26, f28, f56, prepF]
  ring

theorem v93 : gv n p 93 = mixF (Prm.K₁ n p) (Prm.K₁ n p) 0 (min 8 (Prm.K₁ n p)) := by
  simp only [gv_93, gv_92, gv_91, gv_90, gv_89, gv_88, gv_87, gv_86, gv_60, f22]
  rw [show Prm.K₁ n p - (Prm.K₁ n p - 8) = min 8 (Prm.K₁ n p) by omega]
  unfold mixF
  ring

theorem v95 : gv n p 95 = bsF (Prm.K₁ n p) := by
  simp only [gv_95, gv_94, f22, bsF]

theorem v98 : gv n p 98 = ptF (nwtF (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3))
    (Prm.K₁ n p) := by
  simp only [gv_98, gv_97, gv_96, v73, f22, ptF]
  ring

theorem v100 : gv n p 100 = atF (rCh n p) := by
  simp only [gv_100, gv_99, f37, atF]

theorem v104 : gv n p 104 = gvF (Prm.K₁ n p) (rCh n p) := by
  simp only [gv_104, gv_103, gv_101, gv_102, f22, f37, gvF]

theorem v109 : gv n p 109 = tpoolN n p := by
  simp only [gv_109, gv_108, gv_107, gv_106, gv_105, v85, v93, v95, v98, v100, v104, tpoolN, tpoolF]

theorem v112 : gv n p 112 = dtF (estar (Prm.L n p)) (Prm.K₁ n p) := by
  simp only [gv_112, gv_111, gv_110, f51, f22, dtF]
  ring

theorem v118 : gv n p 118 = mixF (Prm.K₁ n p) (Prm.K₁ n p) (Prm.K₁ n p) (Nat.clog 2 (Prm.L n p + 1)) := by
  simp only [gv_118, gv_117, gv_116, gv_115, gv_114, gv_113, gv_65, f22, f55, mixF]
  ring

theorem v120 : gv n p 120 = nOutN n p := by
  simp only [gv_120, gv_119, gv_60, gv_67, v64, f22, nOutN, nOutF, ewxF]
  omega

theorem v121 : gv n p 121 = nInN n p := by
  simp only [gv_121, gv_120, gv_119, gv_60, gv_67, v64, v59, f22, nInN, nInF, ewxF, gWN]
  omega

theorem v123 : gv n p 123 = ptF (nOutN n p) 0 := by
  simp only [gv_123, gv_122, v120, ptF]

theorem v126 : gv n p 126 = ptF (nInN n p) (Prm.K₁ n p) := by
  simp only [gv_126, gv_125, gv_124, v121, f22, ptF]
  ring

theorem v132 : gv n p 132 = (stPartsN n p).sum := by
  simp only [gv_132, gv_131, gv_130, gv_129, gv_128, gv_127, v112, v85, v118, v95, v123, v126,
    stPartsN, stPartsF, List.sum_cons, List.sum_nil, clogL]
  omega

theorem v133 : gv n p 133 = wpeN n p := by
  rw [gv_133, v109, v132]


end TNC

end GenA2

end RS

end Refined

end LinearQuerySynthesis

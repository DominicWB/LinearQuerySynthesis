import LinearQuerySynthesis.Consistency.TerminalRows.W5an.G3eAsm
import LinearQuerySynthesis.Gen.AExpr
import LinearQuerySynthesis.Consistency.TerminalRows.W5ap.P1a
import LinearQuerySynthesis.Consistency.TerminalRows.W5q.G3B
import LinearQuerySynthesis.Consistency.TerminalRows.W5an.G3eSub
set_option autoImplicit false

/-!
`out2_eq`: at the numbers of a configuration (`I1 C es`, phase 1 from `termArgs C es`), the output of
phase 2 is `preRec C es ++ encGtL (RecordTerminalLeaf.pre C es)` when `C.Q = 2 ^ C.prec`. Ingredients:
`base₀ = 2 + 2W + 2 d d (e + 4)` (`RecordRoot.length_formula`), the tag and register words (`word_tag`, `word_reg`), `colD` (`colD_eq`), the tag numbers `0`, `1` (`tag₁_eq`, `tag₂_eq`), the
tag-test length `2 |ps| + 1`, `colBits = size (d + L - 1)` and `fexp` through `Nat.clog 2 n = size (n - 1)`
(`clog_eq_size`).
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace PreTwin

open IBC IBC.LP IBC.LP.TW5 GuardTwin TermTwin.FR TwinRC

theorem clog_eq_size (n : ℕ) : Nat.clog 2 n = Nat.size (n - 1) := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.Gen.clog_eq_size, *]

section Config

variable (C : OracleRecords.Config) (es : ℕ → ℕ)

/-- The numbers of phase 1 at a configuration. -/
def I1 : In1 := mk1 C.d₀ C.L C.Q C.K₁ C.K₂ C.prec C.Bbits (es 0) (AssembledBit.W C)

theorem to2_W : (I1 C es).to2.W = AssembledBit.W C := rfl

theorem b0_eq : (I1 C es).to2.b0 = RecordTerminalLeaf.base₀ C es := by
  show AssembledBit.W C + AssembledBit.W C + 2 + (C.d₀ * C.d₀ * (es 0 + 4) + C.d₀ * C.d₀ * (es 0 + 4)) =
    RecordRoot.cap C.d₀ (AssembledBit.W C) (es 0)
  rw [RecordRoot.length_formula]; ring

theorem g0_eq : (I1 C es).to2.g0 = RecordTerminalLeaf.capG C es := by
  unfold In2.g0 RecordTerminalLeaf.capG; rw [b0_eq]; rfl

theorem b1_eq : (I1 C es).to2.b1 = RecordTerminalLeaf.base₁ C es := by
  unfold In2.b1 RecordTerminalLeaf.base₁; rw [b0_eq, g0_eq]

theorem tag_eq : tagL (AssembledBit.W C) = RecordTerminalLeaf.tagP C es := by
  unfold RecordTerminalLeaf.tagP tagL; rw [TermTwin.word_tag]

theorem reg_eq : regL (AssembledBit.W C) = RecordTerminalLeaf.regP C es := by
  unfold RecordTerminalLeaf.regP regL; rw [TermTwin.word_reg]
  exact List.map_congr_left (fun t _ => by omega)

theorem t1_len : (RecordTerminalLeaf.t1G C es).length = 2 * AssembledBit.W C + 1 := by
  unfold RecordTerminalLeaf.t1G; rw [RecordDispatchTags.length, ← tag_eq]; simp [tagL]

theorem t2_len : (RecordTerminalLeaf.t2G C es).length = 2 * AssembledBit.W C + 1 := by
  unfold RecordTerminalLeaf.t2G; rw [RecordDispatchTags.length, ← tag_eq]; simp [tagL]

theorem t1_eq : (I1 C es).to2.t1 = RecordTerminalLeaf.t1G C es := by
  unfold In2.t1 RecordTerminalLeaf.t1G; rw [b1_eq, TermTwin.tag₁_eq, ← tag_eq]; rfl

theorem q1_eq : RecordTerminalLeaf.q₁ C es = (I1 C es).to2.b1 + ((I1 C es).to2.W + (I1 C es).to2.W) := by
  unfold RecordTerminalLeaf.q₁; rw [t1_len, b1_eq, to2_W]; omega

theorem b2_eq : (I1 C es).to2.b2 = RecordTerminalLeaf.base₂ C es := by
  unfold In2.b2 RecordTerminalLeaf.base₂; rw [b1_eq, t1_len, to2_W]; omega

theorem t2_eq : (I1 C es).to2.t2 = RecordTerminalLeaf.t2G C es := by
  unfold In2.t2 RecordTerminalLeaf.t2G; rw [b2_eq, TermTwin.tag₂_eq, ← tag_eq]; rfl

theorem q2_eq : RecordTerminalLeaf.q₂ C es = (I1 C es).to2.b2 + ((I1 C es).to2.W + (I1 C es).to2.W) := by
  unfold RecordTerminalLeaf.q₂; rw [t2_len, b2_eq, to2_W]; omega

theorem b3_eq : (I1 C es).to2.b3 = RecordTerminalLeaf.base₃ C es := by
  unfold In2.b3 RecordTerminalLeaf.base₃; rw [b2_eq, t2_len, to2_W]; omega

theorem gJ_eq : (I1 C es).to2.gJ = RecordTerminalLeaf.jG C es := by
  unfold In2.gJ RecordTerminalLeaf.jG; rw [b3_eq, ← reg_eq, TermTwin.colD_eq]; rfl

theorem b4_eq : (I1 C es).to2.b4 = RecordTerminalLeaf.base₄ C es := by
  unfold In2.b4 RecordTerminalLeaf.base₄; rw [b3_eq, gJ_eq]

theorem gT_eq : (I1 C es).to2.gT = RecordTerminalLeaf.tG C es := by
  unfold In2.gT RecordTerminalLeaf.tG; rw [b4_eq, ← reg_eq]; rfl

theorem b5_eq : (I1 C es).to2.b5 = RecordTerminalLeaf.base₅ C es := by
  unfold In2.b5 RecordTerminalLeaf.base₅; rw [b4_eq, gT_eq]

theorem gN_eq : (I1 C es).to2.gN = RecordTerminalLeaf.nG C es := by
  unfold In2.gN RecordTerminalLeaf.nG; rw [b5_eq, ← reg_eq]; rfl

theorem b6_eq : (I1 C es).to2.b6 = RecordTerminalLeaf.base₆ C es := by
  unfold In2.b6 RecordTerminalLeaf.base₆; rw [b5_eq, gN_eq]

theorem cb_eq : (I1 C es).to2.cb = RecordTerminalLeaf.colBits C := by
  show (sizeOut (C.d₀ + C.L - 1) (C.d₀ + C.L)).length = Nat.clog 2 (C.d₀ + C.L)
  rw [sizeOut_length _ _ (Nat.size_le.2 (lt_of_le_of_lt (Nat.sub_le _ _) Nat.lt_two_pow_self)),
    clog_eq_size]

theorem cl_bound (hQ : C.Q = 2 ^ C.prec) :
    (C.d₀ + 1) * (C.Q + 1) + (C.d₀ + 1) * (C.Q + 1) - 1 < 2 ^ (C.d₀ + C.prec + 3) := by
  have h1 : C.d₀ + 1 ≤ 2 ^ C.d₀ := Nat.lt_two_pow_self
  have h2 : C.Q + 1 ≤ 2 ^ (C.prec + 1) := by
    rw [hQ, pow_succ]; have : 1 ≤ 2 ^ C.prec := Nat.one_le_two_pow; omega
  have h3 : (C.d₀ + 1) * (C.Q + 1) ≤ 2 ^ C.d₀ * 2 ^ (C.prec + 1) := Nat.mul_le_mul h1 h2
  have h4 : 2 ^ (C.d₀ + C.prec + 3) = 4 * (2 ^ C.d₀ * 2 ^ (C.prec + 1)) := by
    rw [show C.d₀ + C.prec + 3 = (C.d₀ + (C.prec + 1)) + 2 by omega, pow_add, pow_add]; ring
  have h5 : 1 ≤ 2 ^ C.d₀ * 2 ^ (C.prec + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
  omega

theorem iw_eq (hQ : C.Q = 2 ^ C.prec) : (I1 C es).to2.iw = RecordTerminalLeaf.idxW C := by
  show (C.K₁ + C.K₂ + C.Bbits + (I1 C es).cl + 1 + 2) * 40 + 2 =
    (RecordTerminalLeaf.fexp C + 2) * 40 + 2
  have hcl : (I1 C es).cl = Nat.clog 2 (2 * (C.d₀ + 1) * (C.Q + 1)) := by
    show (sizeOut ((C.d₀ + 1) * (C.Q + 1) + (C.d₀ + 1) * (C.Q + 1) - 1) (C.d₀ + C.prec + 3)).length = _
    rw [sizeOut_length _ _ (Nat.size_le.2 (cl_bound C hQ)), clog_eq_size]
    congr 2; ring
  rw [hcl, RecordTerminalLeaf.fexp]

theorem pJ_eq : (I1 C es).to2.pJ = RecordTerminalLeaf.jP C es := by
  unfold In2.pJ RecordTerminalLeaf.jP; rw [b3_eq, ← reg_eq, TermTwin.colD_eq, cb_eq]; rfl

theorem pT_eq (hQ : C.Q = 2 ^ C.prec) : (I1 C es).to2.pT = RecordTerminalLeaf.tP C es := by
  unfold In2.pT RecordTerminalLeaf.tP; rw [b4_eq, ← reg_eq, iw_eq C es hQ]; rfl

theorem pN_eq (hQ : C.Q = 2 ^ C.prec) : (I1 C es).to2.pN = RecordTerminalLeaf.nP C es := by
  unfold In2.pN RecordTerminalLeaf.nP; rw [b5_eq, ← reg_eq, iw_eq C es hQ]; rfl

theorem flag_eq : WiredArrayCap.flag (I1 C es).to2.b0 (I1 C es).to2.d ((I1 C es).to2.e + 4) (I1 C es).to2.e =
    RecordTerminalLeaf.flagP C es := by
  unfold RecordTerminalLeaf.flagP; rw [b0_eq]; rfl

theorem jP_len : type_of% @_root_.LinearQuerySynthesis.RandomSubcubic.TermAsm.jP_length :=
  @_root_.LinearQuerySynthesis.RandomSubcubic.TermAsm.jP_length

theorem tP_len : type_of% @_root_.LinearQuerySynthesis.RandomSubcubic.TermAsm.tP_length :=
  @_root_.LinearQuerySynthesis.RandomSubcubic.TermAsm.tP_length

theorem nP_len : type_of% @_root_.LinearQuerySynthesis.RandomSubcubic.TermAsm.nP_length :=
  @_root_.LinearQuerySynthesis.RandomSubcubic.TermAsm.nP_length

/-- **The output of phase 2 is the target value.** -/
theorem out2_eq (hQ : C.Q = 2 ^ C.prec) :
    (I1 C es).to2.out2 = TermTwin.preRec C es ++ encGtL (RecordTerminalLeaf.pre C es) := by
  unfold In2.out2
  rw [pJ_eq, pT_eq C es hQ, pN_eq C es hQ, g0_eq, t1_eq, t2_eq, gJ_eq, gT_eq, gN_eq, b6_eq, flag_eq, cb_eq,
    iw_eq C es hQ]
  unfold TermTwin.preRec RecordTerminalLeaf.pre
  rw [q1_eq, q2_eq, jP_len, tP_len, nP_len, encGtL_append, encGtL_append, encGtL_append, encGtL_append,
    encGtL_append]
  simp only [List.append_assoc, List.cons_append, List.nil_append]

end Config

end PreTwin

end RandomSubcubic

end LinearQuerySynthesis

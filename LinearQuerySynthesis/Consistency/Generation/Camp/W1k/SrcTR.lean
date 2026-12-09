import LinearQuerySynthesis.Refined.GenFirst
import LinearQuerySynthesis.Refined.WireTerm
import LinearQuerySynthesis.Refined.WireRowV

set_option autoImplicit false

/-! Supporting definitions and lemmas (`src1N`, `Src1OK`, `src1N_eval`, `prmSrc1`, `envSrc1`, `src1OK_envSrc1`, ...). -/

namespace LinearQuerySynthesis

namespace Refined

namespace GenS

namespace W1kSrc

open Exec SLC SLC.WExp Gen RT XC Bin

/-! ### The terminal stage -/

/-- **The source of input word `q`** of the terminal stage (`WireT.src1`); numbers: `K_M`, `n_in` of
the first stage, the first matrix word `m_B`, the label field `p_Lb`, and `o_A + b_0`. -/
def src1N : NE :=
  let q : NE := .lv 0
  let K : NE := .prm 0
  .ite .lt q K q <|
  .ite .eq q K (.add (.prm 1) (.lit 4)) <|
  .ite .eq q (.add K (.lit 1)) (.prm 1) <|
  .ite .eq q (.add K (.lit 2)) (.add (.prm 1) (.lit 1)) <|
  .ite .eq q (.add K (.lit 3)) (.add (.prm 1) (.lit 3)) <|
  .ite .eq q (.add K (.lit 4)) (.add (.prm 1) (.lit 2)) <|
  .ite .lt q (.prm 2) (.add (.prm 3) (.sub q (.add K (.lit 5))))
    (.add (.prm 4) (.sub q (.prm 2)))

/-- The environment fits the source map `WireT.src1 n p r`. -/
structure Src1OK (n p r : ℕ) (E : Env) : Prop where
  hK : E.en 0 = OW.KM n p r
  hnIn : E.en 1 = WireP.nIn n p r
  hmB : E.en 2 = WireT.mB n p r
  hLb : E.en 3 = OW.pLb n p r
  hoA : E.en 4 = WireP.oA n p r + AddrT.b0 n p

/-- **The template is the source map** at every input word. -/
theorem src1N_eval {n p r : ℕ} {E : Env} (hE : Src1OK n p r E) (q : ℕ) :
    src1N.eval E [q] = WireT.src1 n p r q := by
  simp only [src1N, NE.eval, Cmp.sel_lt, Cmp.sel_eq, List.getD_cons_zero, hE.hK, hE.hnIn, hE.hmB, hE.hLb,
    hE.hoA]
  unfold WireT.src1
  have e : WireT.mB n p r = OW.KM n p r + 5 + Prm.K₁ n p := rfl
  have eK : WireT.KMt n p r = OW.KM n p r := rfl
  have eb : WireT.b0 n p = AddrT.b0 n p := rfl
  split_ifs <;> omega

/-- The numbers of the source map. -/
def prmSrc1 (n p r : ℕ) : List ℕ :=
  [OW.KM n p r, WireP.nIn n p r, WireT.mB n p r, OW.pLb n p r, WireP.oA n p r + AddrT.b0 n p]

/-- **The environment of the source map**, computed from `(n, p, r)`. -/
def envSrc1 (n p r : ℕ) : Env := envG (prmSrc1 n p r) [] [] []

theorem src1OK_envSrc1 (n p r : ℕ) : Src1OK n p r (envSrc1 n p r) := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The counted source map. -/
def src1C (E : Env) (q : ℕ) : Cnt ℕ := src1N.evalC E [q]

theorem src1C_val {n p r : ℕ} {E : Env} (hE : Src1OK n p r E) (q : ℕ) :
    (src1C E q).val = WireT.src1 n p r q := by
  rw [src1C, NE.evalC_val, src1N_eval hE q]

theorem src1N_ob : src1N.ob = 20 := by decide

theorem src1N_cdA : src1N.cdA [(1, 1)] = (6, 1) := by decide

/-- **The cost of the counted source map**: at most `20 cB Z` at every `q ≤ M`, the numbers of the
environment at most `M` and `6 M < 2^Z`. -/
theorem src1C_cost_le {E : Env} {M Z q : ℕ} (hM : 1 ≤ M) (hE : EnvB E M) (hq : q ≤ M)
    (hZ : 6 * M ^ 1 < 2 ^ Z) : (src1C E q).cost ≤ 20 * cB Z := by
  have hB : BndCD M [q] [(1, 1)] := by
    have := (BndCD.nil M).snoc (r := q) (x := (1, 1))
      (by show q ≤ 1 * M ^ 1; rw [pow_one, one_mul]; exact hq)
    simpa using this
  have hL := NE.lt_of_cdA hM hE.1 hB src1N (by rw [src1N_cdA]; exact hZ)
  have := NE.cost_le E [q] src1N hL
  rwa [src1N_ob] at this

/-! ### The row stage -/

/-- **The source of input word `q`** of the row stage (`WireR.srcR`); numbers: `K_M`, `n_in` of the
first stage, `K₁`, the label, degree and index fields `p_Lb`, `p_M`, `p_A` of the address, and `o_A`. -/
def srcRWN : NE :=
  let q : NE := .lv 0
  let K : NE := .prm 0
  let b0 : NE := .add K (.lit 4)
  let b1 : NE := .add b0 (.prm 2)
  let b2 : NE := .add b1 (.prm 2)
  let b3 : NE := .add b2 (.prm 2)
  .ite .lt q K q <|
  .ite .eq q K (.add (.prm 1) (.lit 4)) <|
  .ite .eq q (.add K (.lit 1)) (.prm 1) <|
  .ite .eq q (.add K (.lit 2)) (.add (.prm 1) (.lit 1)) <|
  .ite .eq q (.add K (.lit 3)) (.add (.prm 1) (.lit 3)) <|
  .ite .lt q b1 (.add (.prm 3) (.sub q b0)) <|
  .ite .lt q b2 (.add (.prm 4) (.sub q b1)) <|
  .ite .lt q b3 (.add (.prm 5) (.sub q b2)) (.add (.prm 6) (.sub q b3))

/-- The environment fits the source map `WireR.srcR n p r`. -/
structure SrcROK (n p r : ℕ) (E : Env) : Prop where
  hK : E.en 0 = OW.KM n p r
  hnIn : E.en 1 = WireP.nIn n p r
  hK1 : E.en 2 = Prm.K₁ n p
  hLb : E.en 3 = OW.pLb n p r
  hM : E.en 4 = OW.pM n p r
  hA : E.en 5 = OW.pA n p r
  hoA : E.en 6 = WireP.oA n p r

/-- **The template is the source map** at every input word. -/
theorem srcRWN_eval {n p r : ℕ} {E : Env} (hE : SrcROK n p r E) (q : ℕ) :
    srcRWN.eval E [q] = WireR.srcR n p r q := by
  simp only [srcRWN, NE.eval, Cmp.sel_lt, Cmp.sel_eq, List.getD_cons_zero, hE.hK, hE.hnIn, hE.hK1, hE.hLb,
    hE.hM, hE.hA, hE.hoA]
  unfold WireR.srcR
  have e1 : WireR.pLb n p r = OW.KM n p r + 4 := rfl
  have e2 : WireR.pMb n p r = OW.KM n p r + 4 + Prm.K₁ n p := rfl
  have e3 : WireR.pAb n p r = OW.KM n p r + 4 + 2 * Prm.K₁ n p := rfl
  have e4 : WireR.KMr n p r = OW.KM n p r := rfl
  split_ifs <;> omega

/-- The numbers of the source map. -/
def prmSrcR (n p r : ℕ) : List ℕ :=
  [OW.KM n p r, WireP.nIn n p r, Prm.K₁ n p, OW.pLb n p r, OW.pM n p r, OW.pA n p r, WireP.oA n p r]

/-- **The environment of the source map**, computed from `(n, p, r)`. -/
def envSrcR (n p r : ℕ) : Env := envG (prmSrcR n p r) [] [] []

theorem srcROK_envSrcR (n p r : ℕ) : SrcROK n p r (envSrcR n p r) := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The counted source map. -/
def srcRWC (E : Env) (q : ℕ) : Cnt ℕ := srcRWN.evalC E [q]

theorem srcRWC_val {n p r : ℕ} {E : Env} (hE : SrcROK n p r E) (q : ℕ) :
    (srcRWC E q).val = WireR.srcR n p r q := by
  rw [srcRWC, NE.evalC_val, srcRWN_eval hE q]

theorem srcRWN_ob : srcRWN.ob = 41 := by decide

theorem srcRWN_cdA : srcRWN.cdA [(1, 1)] = (8, 1) := by decide

/-- **The cost of the counted source map**: at most `41 cB Z` at every `q ≤ M`, the numbers of the
environment at most `M` and `8 M < 2^Z`. -/
theorem srcRWC_cost_le {E : Env} {M Z q : ℕ} (hM : 1 ≤ M) (hE : EnvB E M) (hq : q ≤ M)
    (hZ : 8 * M ^ 1 < 2 ^ Z) : (srcRWC E q).cost ≤ 41 * cB Z := by
  have hB : BndCD M [q] [(1, 1)] := by
    have := (BndCD.nil M).snoc (r := q) (x := (1, 1))
      (by show q ≤ 1 * M ^ 1; rw [pow_one, one_mul]; exact hq)
    simpa using this
  have hL := NE.lt_of_cdA hM hE.1 hB srcRWN (by rw [srcRWN_cdA]; exact hZ)
  have := NE.cost_le E [q] srcRWN hL
  rwa [srcRWN_ob] at this

end W1kSrc

end GenS

end Refined

end LinearQuerySynthesis


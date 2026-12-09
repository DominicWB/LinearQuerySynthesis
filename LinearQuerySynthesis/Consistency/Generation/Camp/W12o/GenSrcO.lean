import LinearQuerySynthesis.Consistency.Generation.Camp.W12f.Arith
import LinearQuerySynthesis.Consistency.Generation.Camp.W12e.TermV
import LinearQuerySynthesis.Consistency.Generation.Camp.W12o.GenSrc1
import LinearQuerySynthesis.Consistency.Generation.Camp.W12j.SrcJ
import LinearQuerySynthesis.Consistency.Generation.Camp.W1k.A1Skel

set_option autoImplicit false

/-!
* `envSrcR`: its seven numbers reflect over atoms `aG = [n, p, J, gS]` (`srcRE`, `1123` operations),
 so the numbers program writes them (`genNumsS`, `NumsS.lean`): budget `BdS = (n+p+1)³ + (n+p+1) vA2³`;
* `envSrc1`: its last number `o_A + b_0` needs the frame base `b_0 = ∑_{j<J} (inCh (j+1) + lvLen j)`, a loop
 over the levels (`genSrc1S`, `GenSrc1.lean`): budget `BdS1 = (n+1)(n+p+1)³ + (n+p+1) vA2³`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W12o

open Exec Gen Gen.AE SLC Refined Refined.XC RandomSubcubic Refined.GenS Refined.Bin W1jB W1ga

/-! ### The row source environment -/

/-- **The numbers of the row source environment** `prmSrcR n p (rCh n p)` over `aG n p`. -/
aeL_def srcRE (n p : ℕ) : (aG n p) ↦ W1kSrc.prmSrcR n p (RS.rCh n p)

theorem srcRE_wf : wfL 1 caG srcRE = true := by decide
theorem srcRE_mx : mxL caG srcRE ≤ 50000 := by decide
theorem srcRE_ops : opsL srcRE ≤ 2000 := by decide
theorem srcRE_len : srcRE.length ≤ 20 := by decide

/-- **The row source environment at `BdS`**, unconditional (no input promise), every `g`, `T`. -/
theorem genSrcRS (g T : ℕ) : EnvGenZB BdS (fun n p _ => W1kSrc.envSrcR n p (RS.rCh n p)) g T :=
  genNumsS srcRE srcRE_wf srcRE_mx srcRE_ops srcRE_len (fun n p => W1kSrc.prmSrcR n p (RS.rCh n p))
    (fun n p => srcRE_val n p) g T

/-- An unconditional generator within a budget is one within every budget above a constant multiple. -/
theorem envGenZB_monoC {Bd Bd' : ℕ → ℕ → ℕ} {E : (n p : ℕ) → UM n p → Env} {g T : ℕ} (C : ℕ)
    (hB : ∀ n p, Bd n p ≤ C * Bd' n p) (h : EnvGenZB Bd E g T) : EnvGenZB Bd' E g T := by
  obtain ⟨P, K, hP⟩ := h
  refine ⟨P, K * C, fun b a Zi hb ha hg hZ n p Uin s hs => ?_⟩
  obtain ⟨h1, h2⟩ := hP b a Zi hb ha hg hZ n p Uin s hs
  refine ⟨h1, h2.trans ?_⟩
  calc K * Bd n p * cB Zi ≤ K * (C * Bd' n p) * cB Zi :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (hB n p))
    _ = K * C * Bd' n p * cB Zi := by ring

/-! ### Every budget satisfying the fit -/

/-- **The terminal source generator, strongest form**: for every budget `Bd` above a constant multiple of
`BdS1`, unconditional (`EnvGenZB`), at every block `g` and table count `T`. -/
theorem genSrc1Z_of_fitS {Bd : ℕ → ℕ → ℕ} (h : ∃ C : ℕ, ∀ n p : ℕ, BdS1 n p ≤ C * Bd n p) (T g : ℕ) :
    EnvGenZB Bd (fun n p _ => W1kSrc.envSrc1 n p (RS.rCh n p)) g T := by
  obtain ⟨C, hC⟩ := h
  exact envGenZB_monoC C hC (genSrc1S g T)

/-- **The row source generator, strongest form**: for every budget `Bd` above a constant multiple of `BdS`. -/
theorem genSrcRZ_of_fitS {Bd : ℕ → ℕ → ℕ} (h : ∃ C : ℕ, ∀ n p : ℕ, BdS n p ≤ C * Bd n p) (T g : ℕ) :
    EnvGenZB Bd (fun n p _ => W1kSrc.envSrcR n p (RS.rCh n p)) g T := by
  obtain ⟨C, hC⟩ := h
  exact envGenZB_monoC C hC (genSrcRS g T)

/-- **`GenSrc1 Bd`** for every budget `Bd` above a constant multiple of `BdS1`. -/
theorem genSrc1_of_fitS {Bd : ℕ → ℕ → ℕ} (h : ∃ C : ℕ, ∀ n p : ℕ, BdS1 n p ≤ C * Bd n p) :
    W12jG.GenSrc1 Bd :=
  fun T g _ => (genSrc1Z_of_fitS h T g).toA

/-- **`GenSrcR Bd`** for every budget `Bd` above a constant multiple of `BdS`. -/
theorem genSrcR_of_fitS {Bd : ℕ → ℕ → ℕ} (h : ∃ C : ℕ, ∀ n p : ℕ, BdS n p ≤ C * Bd n p) :
    W12jG.GenSrcR Bd :=
  fun T g _ => (genSrcRZ_of_fitS h T g).toA

/-- `BdS1 ≤ 2 · BdG`. -/
theorem BdS1_le_BdG (n p : ℕ) : BdS1 n p ≤ 2 * BdG n p := by
  have h1 := BdG_ge2 n p
  have h2 := (BdG_ge n p).2.1
  unfold BdS1
  omega

/-- A fit of `BdG` is one of `BdS1` (and so of `BdS`), with twice the constant. -/
theorem fitS1_of_fit {Bd : ℕ → ℕ → ℕ} (h : ∃ C : ℕ, ∀ n p : ℕ, BdG n p ≤ C * Bd n p) :
    ∃ C : ℕ, ∀ n p : ℕ, BdS1 n p ≤ C * Bd n p := by
  obtain ⟨C, hC⟩ := h
  refine ⟨2 * C, fun n p => (BdS1_le_BdG n p).trans ?_⟩
  rw [mul_assoc]
  exact Nat.mul_le_mul_left 2 (hC n p)

theorem fitS_of_fitS1 {Bd : ℕ → ℕ → ℕ} (h : ∃ C : ℕ, ∀ n p : ℕ, BdS1 n p ≤ C * Bd n p) :
    ∃ C : ℕ, ∀ n p : ℕ, BdS n p ≤ C * Bd n p := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C, fun n p => (BdS_le_BdS1 n p).trans (hC n p)⟩

/-- **`GenSrc1 Bd`** for every budget `Bd` satisfying the fit `BdG ≤ C · Bd`. -/
theorem genSrc1_of_fit {Bd : ℕ → ℕ → ℕ} (h : ∃ C : ℕ, ∀ n p : ℕ, BdG n p ≤ C * Bd n p) :
    W12jG.GenSrc1 Bd :=
  genSrc1_of_fitS (fitS1_of_fit h)

/-- **`GenSrcR Bd`** for every budget `Bd` satisfying the fit `BdG ≤ C · Bd`. -/
theorem genSrcR_of_fit {Bd : ℕ → ℕ → ℕ} (h : ∃ C : ℕ, ∀ n p : ℕ, BdG n p ≤ C * Bd n p) :
    W12jG.GenSrcR Bd :=
  genSrcR_of_fitS (fitS_of_fitS1 (fitS1_of_fit h))

/-! ## Section definitions (`BdS1_le_b4`, `BdS1_le_A2`, `BdS1_le_A1`, `genSrc1_BdG`, `genSrcR_BdG`, ...) -/


/-- `BdS1 ≤ 65 (n+p+1)⁴`. -/
theorem BdS1_le_b4 (n p : ℕ) : BdS1 n p ≤ 65 * (n + p + 1) ^ 4 := by
  have hv := _root_.LinearQuerySynthesis.IBC.D12.W12e.vA2_le n p
  unfold BdS1
  set b := n + p + 1 with hb
  have t1 : (n + 1) * b ^ 3 ≤ b * b ^ 3 := Nat.mul_le_mul_right _ (by omega)
  have t2 : b * vA2 n p ^ 3 ≤ b * (4 * b) ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hv 3)
  have e1 : b * b ^ 3 = b ^ 4 := by ring
  have e2 : b * (4 * b) ^ 3 = 64 * b ^ 4 := by ring
  omega

/--  `BdS1 ≤ 5 · BdA2` (`BdA2 = SA2 · vA2²`, `SA2 = N² (N + p) (n+p+1)²`). -/
theorem BdS1_le_A2 (n p : ℕ) : BdS1 n p ≤ 5 * D12.BdA2 n p := by
  have hv := _root_.LinearQuerySynthesis.IBC.D12.W12e.vA2_le n p
  have hv1 : 1 ≤ vA2 n p := _root_.LinearQuerySynthesis.IBC.W12f.v_pos n p
  have hn : n < 2 ^ n := Nat.lt_two_pow_self
  have hN1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  unfold BdS1
  set b := n + p + 1 with hb
  set v := vA2 n p with hvd
  set N := 2 ^ n with hNd
  have e : D12.BdA2 n p = N ^ 2 * (N + p) * b ^ 2 * v ^ 2 := by
    show SA2 n p * vA2 n p ^ 2 = _
    unfold SA2; rfl
  have hbN : b ≤ N + p := by omega
  have hnN : n + 1 ≤ N ^ 2 := by
    have : N ≤ N ^ 2 := Nat.le_self_pow (by norm_num) _
    omega
  have hN2 : 1 ≤ N ^ 2 := Nat.one_le_pow _ _ hN1
  have hv2 : 1 ≤ v ^ 2 := Nat.one_le_pow _ _ hv1
  have t1 : (n + 1) * b ^ 3 ≤ N ^ 2 * (N + p) * b ^ 2 * v ^ 2 :=
    calc (n + 1) * b ^ 3 = (n + 1) * b * b ^ 2 * 1 := by ring
      _ ≤ N ^ 2 * (N + p) * b ^ 2 * v ^ 2 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hnN hbN) le_rfl) hv2
  have t2 : b * v ^ 3 ≤ 4 * (N ^ 2 * (N + p) * b ^ 2 * v ^ 2) :=
    calc b * v ^ 3 = 1 * 1 * (b * v) * v ^ 2 := by ring
      _ ≤ N ^ 2 * (N + p) * (b * (4 * b)) * v ^ 2 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hN2 (by omega)) (Nat.mul_le_mul_left _ hv)) le_rfl
      _ = 4 * (N ^ 2 * (N + p) * b ^ 2 * v ^ 2) := by ring
  rw [e]
  omega

/--  `BdS1 ≤ 65 · BdA1 k` for `k ≥ 4` (`BdA1 k = (p+1)^k N³ (n+1)⁴`). -/
theorem BdS1_le_A1 (k : ℕ) (hk : 4 ≤ k) (n p : ℕ) : BdS1 n p ≤ 65 * W1k.BdA1 k n p := by
  have h4 := BdS1_le_b4 n p
  have hb : n + p + 1 ≤ (n + 1) * (p + 1) := by nlinarith [Nat.zero_le (n * p)]
  have t1 : (n + p + 1) ^ 4 ≤ (n + 1) ^ 4 * (p + 1) ^ 4 := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left hb 4
  have t2 : (p + 1) ^ 4 ≤ (p + 1) ^ k := Nat.pow_le_pow_right (by omega) hk
  have t3 : 1 ≤ (2 ^ n) ^ 3 := Nat.one_le_pow _ _ Nat.one_le_two_pow
  have t4 : (n + 1) ^ 4 * (p + 1) ^ 4 ≤ W1k.BdA1 k n p := by
    unfold W1k.BdA1
    calc (n + 1) ^ 4 * (p + 1) ^ 4 = (p + 1) ^ 4 * (1 * (n + 1) ^ 4) := by ring
      _ ≤ (p + 1) ^ k * ((2 ^ n) ^ 3 * (n + 1) ^ 4) :=
        Nat.mul_le_mul t2 (Nat.mul_le_mul_right _ t3)
  omega

theorem genSrc1_BdG : W12jG.GenSrc1 BdG := genSrc1_of_fit ⟨1, fun n p => by omega⟩
theorem genSrcR_BdG : W12jG.GenSrcR BdG := genSrcR_of_fit ⟨1, fun n p => by omega⟩

/--  **`GenSrc1` at `BdA2`**, with no hypothesis (no `BdG_fit` needed). -/
theorem genSrc1_A2 : W12jG.GenSrc1 D12.BdA2 := genSrc1_of_fitS ⟨5, BdS1_le_A2⟩
/--  **`GenSrcR` at `BdA2`**, with no hypothesis (no `BdG_fit` needed). -/
theorem genSrcR_A2 : W12jG.GenSrcR D12.BdA2 := genSrcR_of_fitS (fitS_of_fitS1 ⟨5, BdS1_le_A2⟩)

/--  **`GenSrc1` at `BdA1 k`**, `k ≥ 4`, with no hypothesis. -/
theorem genSrc1_A1 (k : ℕ) (hk : 4 ≤ k) : W12jG.GenSrc1 (W1k.BdA1 k) := genSrc1_of_fitS ⟨65, BdS1_le_A1 k hk⟩
/--  **`GenSrcR` at `BdA1 k`**, `k ≥ 4`, with no hypothesis. -/
theorem genSrcR_A1 (k : ℕ) (hk : 4 ≤ k) : W12jG.GenSrcR (W1k.BdA1 k) :=
  genSrcR_of_fitS (fitS_of_fitS1 ⟨65, BdS1_le_A1 k hk⟩)

/-- `GenSrc1` at the polynomial budget `(n+p+1)⁴`. -/
theorem genSrc1_b4 : W12jG.GenSrc1 (fun n p => (n + p + 1) ^ 4) := genSrc1_of_fitS ⟨65, BdS1_le_b4⟩
/-- `GenSrcR` at the polynomial budget `(n+p+1)⁴`. -/
theorem genSrcR_b4 : W12jG.GenSrcR (fun n p => (n + p + 1) ^ 4) :=
  genSrcR_of_fitS (fitS_of_fitS1 ⟨65, BdS1_le_b4⟩)

/-!  ### The source inputs of the terminal and row stages, closed (the consumers) -/

/--  **`TStageInV.src` of `STA`** at `BdA2`, with no hypothesis left. -/
theorem src1_A2_closed (T : ℕ) :
    W1jB.SrcInGB D12.BdA2 (fun n p _ => WireT.src1 n p (RS.rCh n p)) (fun n p _ => WireT.nT n p (RS.rCh n p)) T :=
  W12j.src1_of genSrc1_A2 T

/--  **`TStageInV.src` of `SRB`** at `BdA2`, with no hypothesis left. -/
theorem srcR_A2_closed (T : ℕ) :
    W1jB.SrcInGB D12.BdA2 (fun n p _ => WireR.srcR n p (RS.rCh n p)) (fun n p _ => WireR.nIn n p (RS.rCh n p)) T :=
  W12j.srcR_of genSrcR_A2 T

/--  **`TStageInB.src` of `ST`** at `BdA1 k`, `k ≥ 4`, with no hypothesis left. -/
theorem src1_A1_closed (k : ℕ) (hk : 4 ≤ k) (T : ℕ) :
    W1jB.SrcInGB (W1k.BdA1 k) (fun n p _ => WireT.src1 n p (RS.rCh n p))
      (fun n p _ => WireT.nT n p (RS.rCh n p)) T :=
  W12j.src1_of (genSrc1_A1 k hk) T

/--  **`TStageInB.src` of `SR`** at `BdA1 k`, `k ≥ 4`, with no hypothesis left. -/
theorem srcR_A1_closed (k : ℕ) (hk : 4 ≤ k) (T : ℕ) :
    W1jB.SrcInGB (W1k.BdA1 k) (fun n p _ => WireR.srcR n p (RS.rCh n p))
      (fun n p _ => WireR.nIn n p (RS.rCh n p)) T :=
  W12j.srcR_of (genSrcR_A1 k hk) T

end W12o

end IBC

end LinearQuerySynthesis


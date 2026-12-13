import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Machine
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Statements
import LinearQuerySynthesis.Consistency.CitedSources
import LinearQuerySynthesis.Consistency.CitedEndpointsRz
import LinearQuerySynthesis.Consistency.PromiseWElementaryQueryCost
import LinearQuerySynthesis.Consistency.PromiseWAddressBuffer
import LinearQuerySynthesis.Consistency.QueryEvalUncond
import LinearQuerySynthesis.Consistency.DenseGenerator

/-!
# Machine-costed deterministic rotation synthesis in the indexed bit-cost model

The interface `Elem.RzGen` uses the bare pair `Exec.Cnt`, so `Elem.rzGen_of_rzSynth`
constructs an instance of cost `0` from `Elem.RzSynth` alone. This module replaces that
uninterpreted cost annotation with a genuine published-algorithm hypothesis formulated
directly in the deep-embedded indexed bit-cost machine `IBC.Prog` / `IBC.Writes`,
where every executed instruction, memory access, arithmetic operation, loop iteration,
and bit written to the output tape is charged by `IBC.Prog.run`.

* `Cited.VMW_Theorem_4_3_IBC`: the general finite-precision algorithmic clause of
  van Melkebeek and Watson (Theorems 4.3 and 4.5, Algorithm 1) for any constant dimension
  `d ≥ 2` and any finite inverse-closed projectively universal gate set `S ⊆ U(d)`.
* `Cited.VMW_PolyTimeGen`: the `{H, T, T†}` specialization emitting the encoded gate word
  `Cited.serOG w` on the `IBC` output tape in `poly(log(1/η) + b)` bit operations from
  `b`-bit fixed-point approximations of the target unitary and gate alphabet.
* `Cited.vmwPolyTimeGen_of_published`: derives `Cited.VMW_PolyTimeGen` from
  `Cited.VMW_Theorem_4_3_IBC` and `Cited.Boykin_Sec3`.
* `Cited.vmwPolyTimeGen_bits_charged`: confirms computational non-vacuity via
  `IBC.Prog.steps_le_cost` and `IBC.Writes.length_le` (`2 * w.length ≤ cost`).
* `Cited.rzSynth_of_vmwPolyTimeGen`, `Cited.rzSynthesis_of_vmwPolyTimeGen`,
  `Cited.rzGen_of_vmwPolyTimeGen`: bridge theorems to `Elem.RzSynth`,
  `Sec6.FlagRotProof.RzSynthesis`, and `Elem.RzGen` (with actual `IBC` execution cost).
* Elementary endpoint corollaries parameterized by `Cited.VMW_PolyTimeGen` for the
  equal-register elementary circuits, dense state preparation, and Appendix F labelled
  columns. Note that the refined lookup-based constructions for Theorem A.1 and its corollaries
  (`Refined.RS.*`) use exact lookup-based circuits and require no rotation-synthesis
  hypothesis at all.
-/

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator Kronecker

namespace LinearQuerySynthesis

namespace Cited

open Matrix Elem IBC

/-! ### Bit-tape and matrix encodings for the indexed bit-cost machine -/

/-- Canonical integer code of a one-qubit gate in the inverse-closed alphabet `{H, T, T†}`. -/
def ogCode : OG → ℕ
  | .H => 0
  | .T => 1
  | .Tdg => 2

theorem ogCode_lt (g : OG) : ogCode g < 4 := by
  cases g <;> decide

theorem ogCode_injective : Function.Injective ogCode := by
  intro a b h
  cases a <;> cases b <;> first | rfl | cases h

/-- Two-bit-per-gate tape serialization of a `{H, T, T†}` word in application order. -/
def serOG (w : List OG) : List Bool :=
  IBC.serN 2 (w.map ogCode)

theorem serOG_length (w : List OG) : (serOG w).length = 2 * w.length := by
  induction w with
  | nil => rfl
  | cons g ws ih =>
    simp only [serOG, IBC.serN, List.map_cons, List.flatMap_cons, List.length_append,
      IBC.bitsN_length, List.length_cons] at ih ⊢
    omega

theorem bitsN_two_injective {a b : ℕ} (ha : a < 4) (hb : b < 4)
    (h : IBC.bitsN 2 a = IBC.bitsN 2 b) : a = b := by
  interval_cases a <;> interval_cases b <;> first | rfl | (simp [IBC.bitsN] at h)

theorem serOG_injective : Function.Injective serOG := by
  intro w₁
  induction w₁ with
  | nil =>
    intro w₂ h
    cases w₂ with
    | nil => rfl
    | cons b bs =>
      have hl := congrArg List.length h
      simp [serOG_length] at hl
  | cons a as ih =>
    intro w₂ h
    cases w₂ with
    | nil =>
      have hl := congrArg List.length h
      simp [serOG_length] at hl
    | cons b bs =>
      simp only [serOG, IBC.serN, List.map_cons, List.flatMap_cons] at h
      have hlen : (IBC.bitsN 2 (ogCode a)).length = (IBC.bitsN 2 (ogCode b)).length := by
        simp [IBC.bitsN_length]
      obtain ⟨hhead, htail⟩ := List.append_inj h hlen
      have hab : a = b := ogCode_injective (bitsN_two_injective (ogCode_lt a) (ogCode_lt b) hhead)
      subst hab
      exact congrArg (List.cons a) (ih htail)

/-- Fixed-point numerator list of a `d × d` dyadic matrix at scale `2^{-b}`. -/
def matCellsD {d b : ℕ} (M : Matrix (Fin d) (Fin d) (DyC b)) : List ℤ :=
  (List.finRange d).flatMap fun i => (List.finRange d).flatMap fun j => [(M i j).re, (M i j).im]

/-- Complex matrix represented by a `d × d` dyadic matrix at scale `2^{-b}`. -/
noncomputable def dyMatD {d b : ℕ} (M : Matrix (Fin d) (Fin d) (DyC b)) : Matrix (Fin d) (Fin d) ℂ :=
  fun i j => (M i j).toC

/-- Product `U_k ⋯ U_1` of a sequence of gates `[U_1, …, U_k]` listed in application order. -/
noncomputable def evalSeq {d m : ℕ} (S : Fin m → Matrix (Fin d) (Fin d) ℂ) :
    List (Fin m) → Matrix (Fin d) (Fin d) ℂ
  | [] => 1
  | j :: js => evalSeq S js * S j

theorem evalSeq_eq_prod {d m : ℕ} (S : Fin m → Matrix (Fin d) (Fin d) ℂ) :
    ∀ js : List (Fin m), evalSeq S js = ((js.map S).reverse).prod
  | [] => by simp [evalSeq]
  | j :: js => by
    rw [evalSeq, evalSeq_eq_prod S js, List.map_cons, List.reverse_cons, List.prod_append,
      List.prod_singleton]

/-- Machine input for general `d`-dimensional finite-precision Solovay–Kitaev synthesis:
registers `0, 1` hold the target accuracy exponent `t` (`η = 2^{-t}`) and fractional bit width `b`;
array `0` holds the numerators of `Uhat` and arrays `1, …, m` hold those of `Shat 0, …, Shat (m - 1)`. -/
def vmwGenInput {d m : ℕ} (t b : ℕ) (Uhat : Matrix (Fin d) (Fin d) (DyC b))
    (Shat : Fin m → Matrix (Fin d) (Fin d) (DyC b)) : IBC.Input :=
  IBC.Input.ofLists [(t : ℤ), (b : ℤ)]
    (matCellsD Uhat :: List.ofFn (fun j => matCellsD (Shat j)))

/-- Fixed-point numerator list of a `2 × 2` dyadic matrix on `ZMod 2`. -/
def mat2Cells {b : ℕ} (M : Matrix (ZMod 2) (ZMod 2) (DyC b)) : List ℤ :=
  matCellsD M

/-- Complex `2 × 2` matrix represented by a dyadic matrix at scale `2^{-b}`. -/
noncomputable def dyMat2 {b : ℕ} (M : Matrix (ZMod 2) (ZMod 2) (DyC b)) :
    Matrix (ZMod 2) (ZMod 2) ℂ :=
  fun i j => (M i j).toC

/-- Entrywise rounding of a `2 × 2` complex matrix to the dyadic grid `2^{-b}(ℤ + ℤ i)`. -/
noncomputable def round2 (b : ℕ) (M : Matrix (ZMod 2) (ZMod 2) ℂ) :
    Matrix (ZMod 2) (ZMod 2) (DyC b) :=
  fun i j => DyC.round (M i j)

theorem norm_dyMat2_round2_sub (b : ℕ) (M : Matrix (ZMod 2) (ZMod 2) ℂ) :
    ‖dyMat2 (round2 b M) - M‖ ≤ 2 * (1 / 2 : ℝ) ^ b := by
  have h := Exec.frobenius_entry_bound (X := dyMat2 (round2 b M) - M) (h := (1 / 2 : ℝ) ^ b)
    (by positivity) (fun i j => DyC.norm_round_sub (M i j))
  refine h.trans (le_of_eq ?_)
  simp only [ZMod.card]
  norm_num

/-- Machine input for `{H, T, T†}` rotation synthesis: registers `0, 1` hold the target accuracy
exponent `t` (`η = 2^{-t}`) and input fractional precision `b`; arrays `0..3` hold the `b`-bit
fixed-point approximations of `U`, `H`, `T`, and `T†`. -/
def vmwInput (t b : ℕ)
    (Uhat Hhat That Tdghat : Matrix (ZMod 2) (ZMod 2) (DyC b)) : IBC.Input :=
  vmwGenInput t b Uhat ![Hhat, That, Tdghat]

/-! ### Published algorithmic statements in the indexed bit-cost model -/

/-- **van Melkebeek and Watson, Theorems 4.3 and 4.5 / Algorithm 1 (indexed bit-cost model)**:
for every constant dimension `d ≥ 2`, there is a polynomial accuracy requirement `f(ε) = 2^{-cf} ε^{df}`
depending only on `d` such that for every finite inverse-closed projectively universal gate set
`S : Fin m → U(d)` (`m ≥ 1`), there exist a deterministic program `P : IBC.Prog` and constants
`c, e` (depending on `d` and `S`) that, given target precision parameter `t` (`ε = 2^{-t}`),
fractional bit width `b`, and `b`-bit fixed-point matrix approximations of `U ∈ U(d)` and each
`g ∈ S` within `f(2^{-t})`, emits on the output tape a sequence `js` of gate labels in application
order of length at most `c (t + 1)^e` approximating `U` up to a global phase within `2^{-t}`,
in at most `c (t + b + 1)^e` indexed bit operations. -/
def VMW_Theorem_4_3_IBC : Prop :=
  ∀ d : ℕ, 2 ≤ d →
    ∃ df cf : ℕ,
      ∀ (m : ℕ), 1 ≤ m → ∀ S : Fin m → Matrix (Fin d) (Fin d) ℂ,
        (∀ j, S j ∈ unitaryGroup (Fin d) ℂ) →
        (∀ j, ∃ j', (S j)ᴴ = S j') →
        (∀ U ∈ unitaryGroup (Fin d) ℂ, ∀ ε : ℝ, 0 < ε →
          ∃ (js : List (Fin m)) (θ : ℝ),
            ‖U - Complex.exp ((θ : ℂ) * Complex.I) • evalSeq S js‖ ≤ ε) →
        ∃ (P : IBC.Prog) (c e : ℕ),
          ∀ U ∈ unitaryGroup (Fin d) ℂ, ∀ (t b : ℕ)
            (Uhat : Matrix (Fin d) (Fin d) (DyC b))
            (Shat : Fin m → Matrix (Fin d) (Fin d) (DyC b)),
            ‖dyMatD Uhat - U‖ ≤ (1 / 2 : ℝ) ^ (df * t + cf) →
            (∀ j, ‖dyMatD (Shat j) - S j‖ ≤ (1 / 2 : ℝ) ^ (df * t + cf)) →
            ∃ (js : List (Fin m)) (θ : ℝ),
              IBC.Writes P (vmwGenInput t b Uhat Shat)
                (IBC.serN (max 1 (Nat.clog 2 m)) (js.map Fin.val))
                (c * (t + b + 1) ^ e) ∧
              js.length ≤ c * (t + 1) ^ e ∧
              ‖U - Complex.exp ((θ : ℂ) * Complex.I) • evalSeq S js‖ ≤ (1 / 2 : ℝ) ^ t

/-- **Machine-costed `{H, T, T†}` synthesis (van Melkebeek and Watson, Theorems 4.3 and 4.5,
Algorithm 1)**: there exist a fixed deterministic program `P : IBC.Prog` and constants
`c, e, df, cf` such that for every `U ∈ U(2)`, target accuracy parameter `t` (`η = 2^{-t}`),
fractional bit width `b`, and `b`-bit fixed-point approximations `Uhat, Hhat, That, Tdghat`
within `2^{-(df * t + cf)}` of `U, H, T, T†`, `P` writes the 2-bit-encoded word `serOG w`
on its output tape in at most `c (t + b + 1)^e` indexed bit operations (`poly(log(1/η) + b)`),
with word length at most `c (t + 1)^e` and `‖U - e^{iθ} owEval w‖ ≤ 2^{-t}`. -/
def VMW_PolyTimeGen : Prop :=
  ∃ (P : IBC.Prog) (c e df cf : ℕ),
    ∀ U ∈ unitaryGroup (ZMod 2) ℂ, ∀ (t b : ℕ)
      (Uhat Hhat That Tdghat : Matrix (ZMod 2) (ZMod 2) (DyC b)),
      ‖dyMat2 Uhat - U‖ ≤ (1 / 2 : ℝ) ^ (df * t + cf) →
      ‖dyMat2 Hhat - Elem.matH‖ ≤ (1 / 2 : ℝ) ^ (df * t + cf) →
      ‖dyMat2 That - Elem.matT‖ ≤ (1 / 2 : ℝ) ^ (df * t + cf) →
      ‖dyMat2 Tdghat - Elem.matTdg‖ ≤ (1 / 2 : ℝ) ^ (df * t + cf) →
      ∃ (w : List OG) (θ : ℝ),
        IBC.Writes P (vmwInput t b Uhat Hhat That Tdghat) (serOG w) (c * (t + b + 1) ^ e) ∧
        w.length ≤ c * (t + 1) ^ e ∧
        ‖U - Complex.exp ((θ : ℂ) * Complex.I) • owEval w‖ ≤ (1 / 2 : ℝ) ^ t

/-! ### Derivation of `VMW_PolyTimeGen` from the general theorem and Boykin et al. -/

/-- The indexed gate alphabet `![H, T, T†]` on `Fin 3`. -/
noncomputable def htAlphabet : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![Elem.matH, Elem.matT, Elem.matTdg]

/-- Conversion from `Fin 3` to `Elem.OG`. -/
def fin3ToOG : Fin 3 → OG
  | ⟨0, _⟩ => .H
  | ⟨1, _⟩ => .T
  | ⟨2, _⟩ => .Tdg

/-- Conversion from `Elem.OG` to `Fin 3`. -/
def ogToFin3 : OG → Fin 3
  | .H => ⟨0, by decide⟩
  | .T => ⟨1, by decide⟩
  | .Tdg => ⟨2, by decide⟩

theorem ogCode_fin3ToOG (j : Fin 3) : ogCode (fin3ToOG j) = j.val := by
  fin_cases j <;> rfl

theorem htAlphabet_eq_mat (j : Fin 3) : htAlphabet j = (fin3ToOG j).mat := by
  fin_cases j <;> rfl

theorem htAlphabet_ogToFin3 (g : OG) : htAlphabet (ogToFin3 g) = g.mat := by
  cases g <;> rfl

theorem evalSeq_htAlphabet (js : List (Fin 3)) :
    evalSeq htAlphabet js = owEval (js.map fin3ToOG) := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    change evalSeq htAlphabet js * htAlphabet j = owEval (js.map fin3ToOG) * (fin3ToOG j).mat
    rw [ih, htAlphabet_eq_mat]
    rfl

/-- **`VMW_PolyTimeGen` follows from `VMW_Theorem_4_3_IBC` and `Boykin_Sec3`.** -/
theorem vmwPolyTimeGen_of_published (hV : VMW_Theorem_4_3_IBC) (hB : Boykin_Sec3) :
    VMW_PolyTimeGen := by
  obtain ⟨df, cf, hS⟩ := hV 2 le_rfl
  have hU : ∀ j : Fin 3, htAlphabet j ∈ unitaryGroup (Fin 2) ℂ := by
    intro j
    fin_cases j
    · exact matH_mem_unitaryGroup
    · exact matT_mem_unitaryGroup
    · exact matTdg_mem_unitaryGroup
  have hadj : ∀ j : Fin 3, ∃ j' : Fin 3, (htAlphabet j)ᴴ = htAlphabet j' := by
    intro j
    fin_cases j
    · exact ⟨0, matH_conjTranspose⟩
    · exact ⟨2, matTdg_eq.symm⟩
    · exact ⟨1, by
        change matTdgᴴ = matT
        rw [matTdg_eq, conjTranspose_conjTranspose]⟩
  have hdense : ∀ U ∈ unitaryGroup (Fin 2) ℂ, ∀ ε : ℝ, 0 < ε →
      ∃ (js : List (Fin 3)) (θ : ℝ),
        ‖U - Complex.exp ((θ : ℂ) * Complex.I) • evalSeq htAlphabet js‖ ≤ ε := by
    intro U hUm ε hε
    obtain ⟨l, θ, hl, herr⟩ := dense_of_boykin hB U hUm ε hε
    classical
    let toF : Matrix (Fin 2) (Fin 2) ℂ → Fin 3 := fun g =>
      if h : ∃ j : Fin 3, htAlphabet j = g then h.choose else 0
    have hmat : ∀ g ∈ htSet, htAlphabet (toF g) = g := by
      intro g hg
      have hex : ∃ j : Fin 3, htAlphabet j = g := by
        simp only [htSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hg
        rcases hg with rfl | rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
      simp only [toF, dite_eq_left hex]
      exact hex.choose_spec
    let lF : List (Matrix (Fin 2) (Fin 2) ℂ) := l
    refine ⟨(lF.map toF).reverse, θ, ?_⟩
    rw [evalSeq_eq_prod htAlphabet, List.map_reverse, List.reverse_reverse, List.map_map]
    have hmap : lF.map (htAlphabet ∘ toF) = lF := by
      conv_rhs => rw [← List.map_id lF]
      exact List.map_congr_left fun g hg => hmat g (hl g hg)
    rw [hmap]
    exact herr
  obtain ⟨P, c, e, hP⟩ := hS 3 (by decide) htAlphabet hU hadj hdense
  refine ⟨P, c, e, df, cf, fun U hUm t b Uhat Hhat That Tdghat hUhat hH hT hTdg => ?_⟩
  have hShat : ∀ j : Fin 3, ‖dyMatD (![Hhat, That, Tdghat] j) - htAlphabet j‖ ≤
      (1 / 2 : ℝ) ^ (df * t + cf) := by
    intro j
    fin_cases j
    · exact hH
    · exact hT
    · exact hTdg
  obtain ⟨js, θ, hW, hlen, herr⟩ := hP U hUm t b Uhat ![Hhat, That, Tdghat] hUhat hShat
  refine ⟨js.map fin3ToOG, θ, ?_, ?_, ?_⟩
  · have hser : IBC.serN (max 1 (Nat.clog 2 3)) (js.map Fin.val) = serOG (js.map fin3ToOG) := by
      have hclog : max 1 (Nat.clog 2 3) = 2 := by decide
      rw [hclog, serOG, List.map_map]
      congr 1
      exact List.map_congr_left fun j _ => (ogCode_fin3ToOG j).symm
    rw [hser] at hW
    exact hW
  · simpa only [List.length_map] using hlen
  · change ‖U - Complex.exp ((θ : ℂ) * Complex.I) • owEval (js.map fin3ToOG)‖ ≤ (1 / 2 : ℝ) ^ t
    rw [← evalSeq_htAlphabet]
    exact herr

/-! ### Computational non-vacuity and continuous-precision form -/

/-- **Non-vacuity of `VMW_PolyTimeGen`**: every executed machine step and every emitted gate bit
is charged by the deep-embedded interpreter `IBC.Prog.run`. In particular `2 * w.length` and
`P.steps` are both bounded by the machine cost, which is bounded by `c (t + b + 1)^e`. -/
theorem vmwPolyTimeGen_bits_charged (h : VMW_PolyTimeGen) :
    ∃ (P : IBC.Prog) (c e df cf : ℕ),
      ∀ U ∈ unitaryGroup (ZMod 2) ℂ, ∀ (t b : ℕ)
        (Uhat Hhat That Tdghat : Matrix (ZMod 2) (ZMod 2) (DyC b)),
        ‖dyMat2 Uhat - U‖ ≤ (1 / 2 : ℝ) ^ (df * t + cf) →
        ‖dyMat2 Hhat - Elem.matH‖ ≤ (1 / 2 : ℝ) ^ (df * t + cf) →
        ‖dyMat2 That - Elem.matT‖ ≤ (1 / 2 : ℝ) ^ (df * t + cf) →
        ‖dyMat2 Tdghat - Elem.matTdg‖ ≤ (1 / 2 : ℝ) ^ (df * t + cf) →
        ∃ (w : List OG) (θ : ℝ),
          let inp := vmwInput t b Uhat Hhat That Tdghat
          IBC.Writes P inp (serOG w) (c * (t + b + 1) ^ e) ∧
          P.steps (IBC.St.init inp) ≤ (P.run (IBC.St.init inp)).cost ∧
          2 * w.length ≤ (P.run (IBC.St.init inp)).cost ∧
          (P.run (IBC.St.init inp)).cost ≤ c * (t + b + 1) ^ e ∧
          w.length ≤ c * (t + 1) ^ e ∧
          ‖U - Complex.exp ((θ : ℂ) * Complex.I) • owEval w‖ ≤ (1 / 2 : ℝ) ^ t := by
  obtain ⟨P, c, e, df, cf, hP⟩ := h
  refine ⟨P, c, e, df, cf, fun U hU t b Uhat Hhat That Tdghat h1 h2 h3 h4 => ?_⟩
  obtain ⟨w, θ, hW, hlen, herr⟩ := hP U hU t b Uhat Hhat That Tdghat h1 h2 h3 h4
  refine ⟨w, θ, hW, IBC.Prog.steps_le_cost P _, ?_, hW.2, hlen, herr⟩
  have hbits : (serOG w).length ≤ (P.run (IBC.St.init (vmwInput t b Uhat Hhat That Tdghat))).cost :=
    IBC.Writes.length_le ⟨hW.1, le_rfl⟩
  rw [serOG_length] at hbits
  exact hbits

/-- **Continuous-precision form**: for every real accuracy `0 < η ≤ 1`, letting
`t = ⌈log₂(1/η)⌉₊`, the machine `P` emits a `{H, T, T†}` word approximating `U` up to a
phase within `η` in `poly(log₂(1/η) + b)` indexed bit operations. -/
theorem vmwPolyTimeGen_real (h : VMW_PolyTimeGen) :
    ∃ (P : IBC.Prog) (c e df cf : ℕ),
      ∀ U ∈ unitaryGroup (ZMod 2) ℂ, ∀ (η : ℝ), 0 < η → η ≤ 1 → ∀ (b : ℕ)
        (Uhat Hhat That Tdghat : Matrix (ZMod 2) (ZMod 2) (DyC b)),
        let t : ℕ := ⌈Real.logb 2 (1 / η)⌉₊
        ‖dyMat2 Uhat - U‖ ≤ (1 / 2 : ℝ) ^ (df * t + cf) →
        ‖dyMat2 Hhat - Elem.matH‖ ≤ (1 / 2 : ℝ) ^ (df * t + cf) →
        ‖dyMat2 That - Elem.matT‖ ≤ (1 / 2 : ℝ) ^ (df * t + cf) →
        ‖dyMat2 Tdghat - Elem.matTdg‖ ≤ (1 / 2 : ℝ) ^ (df * t + cf) →
        ∃ (w : List OG) (θ : ℝ),
          IBC.Writes P (vmwInput t b Uhat Hhat That Tdghat) (serOG w) (c * (t + b + 1) ^ e) ∧
          ((P.run (IBC.St.init (vmwInput t b Uhat Hhat That Tdghat))).cost : ℝ) ≤
            (c : ℝ) * (Real.logb 2 (1 / η) + (b : ℝ) + 2) ^ e ∧
          (w.length : ℝ) ≤ (c : ℝ) * (Real.logb 2 (1 / η) + 2) ^ e ∧
          ‖U - Complex.exp ((θ : ℂ) * Complex.I) • owEval w‖ ≤ η := by
  obtain ⟨P, c, e, df, cf, hP⟩ := h
  refine ⟨P, c, e, df, cf, fun U hU η hη0 hη1 b Uhat Hhat That Tdghat h1 h2 h3 h4 => ?_⟩
  set t : ℕ := ⌈Real.logb 2 (1 / η)⌉₊ with ht
  have hl0 : 0 ≤ Real.logb 2 (1 / η) :=
    Real.logb_nonneg (by norm_num) (by rw [le_div_iff₀ hη0]; linarith)
  have hpow : (1 / 2 : ℝ) ^ t ≤ η := by
    have hle : Real.logb 2 (1 / η) ≤ (t : ℝ) := Nat.le_ceil _
    have h2 : (1 / η) ≤ (2 : ℝ) ^ (t : ℝ) := by
      rw [← Real.logb_le_iff_le_rpow (by norm_num) (by positivity)]
      exact hle
    rw [Real.rpow_natCast] at h2
    rw [_root_.one_div_pow, div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ hη0] at h2
    linarith
  have htlt : (t : ℝ) < Real.logb 2 (1 / η) + 1 := Nat.ceil_lt_add_one hl0
  obtain ⟨w, θ, hW, hlen, herr⟩ := hP U hU t b Uhat Hhat That Tdghat h1 h2 h3 h4
  refine ⟨w, θ, hW, ?_, ?_, herr.trans hpow⟩
  · have hcost : ((P.run (IBC.St.init (vmwInput t b Uhat Hhat That Tdghat))).cost : ℝ) ≤
        (c : ℝ) * ((t : ℝ) + (b : ℝ) + 1) ^ e := by
      have h0 : ((P.run (IBC.St.init (vmwInput t b Uhat Hhat That Tdghat))).cost : ℝ) ≤
          ((c * (t + b + 1) ^ e : ℕ) : ℝ) := by exact_mod_cast hW.2
      simpa [Nat.cast_mul, Nat.cast_pow, Nat.cast_add] using h0
    exact hcost.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith) e) (Nat.cast_nonneg c))
  · have hlenR : (w.length : ℝ) ≤ (c : ℝ) * ((t : ℝ) + 1) ^ e := by
      have h0 : (w.length : ℝ) ≤ ((c * (t + 1) ^ e : ℕ) : ℝ) := by exact_mod_cast hlen
      simpa [Nat.cast_mul, Nat.cast_pow, Nat.cast_add] using h0
    exact hlenR.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith) e) (Nat.cast_nonneg c))

/-! ### Bridges to `Elem.RzSynth`, `Sec6.FlagRotProof.RzSynthesis`, and `Elem.RzGen` -/

/-- Flipping the scalar phase between `‖U - e^{iθ} W‖` and `‖W - e^{-iθ} U‖`. -/
theorem norm_sub_phase_flip {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U W : Matrix ι ι ℂ) (θ : ℝ) :
    ‖W - Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) • U‖ =
      ‖U - Complex.exp ((θ : ℂ) * Complex.I) • W‖ := by
  have e : W - Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) • U =
      -(Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) •
        (U - Complex.exp ((θ : ℂ) * Complex.I) • W)) := by
    rw [smul_sub, smul_smul, ← Complex.exp_add]
    rw [show ((-θ : ℝ) : ℂ) * Complex.I + (θ : ℂ) * Complex.I = 0 by push_cast; ring,
      Complex.exp_zero, one_smul]
    abel
  rw [e, norm_neg, norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- Rounding any `2 × 2` matrix to `b = df * t + cf + 1` fractional bits meets the VMW input
distance bound `(1/2)^(df * t + cf)`. -/
theorem round2_meets_vmw (df cf t : ℕ) (M : Matrix (ZMod 2) (ZMod 2) ℂ) :
    ‖dyMat2 (round2 (df * t + cf + 1) M) - M‖ ≤ (1 / 2 : ℝ) ^ (df * t + cf) := by
  refine (norm_dyMat2_round2_sub (df * t + cf + 1) M).trans ?_
  rw [pow_succ]
  have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (df * t + cf) := by positivity
  linarith

/-- **`Elem.RzSynth` follows from `Cited.VMW_PolyTimeGen`.** -/
theorem rzSynth_of_vmwPolyTimeGen (h : VMW_PolyTimeGen) : Elem.RzSynth := by
  obtain ⟨P, c, e, df, cf, hP⟩ := h
  refine ⟨(c : ℝ) * 2 ^ e, e, fun β η hη0 hη1 => ?_⟩
  set t : ℕ := ⌈Real.logb 2 (1 / η)⌉₊ with ht
  have hl0 : 0 ≤ Real.logb 2 (1 / η) :=
    Real.logb_nonneg (by norm_num) (by rw [le_div_iff₀ hη0]; linarith)
  have hpow : (1 / 2 : ℝ) ^ t ≤ η := by
    have hle : Real.logb 2 (1 / η) ≤ (t : ℝ) := Nat.le_ceil _
    have h2 : (1 / η) ≤ (2 : ℝ) ^ (t : ℝ) := by
      rw [← Real.logb_le_iff_le_rpow (by norm_num) (by positivity)]
      exact hle
    rw [Real.rpow_natCast] at h2
    rw [_root_.one_div_pow, div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ hη0] at h2
    linarith
  set b : ℕ := df * t + cf + 1 with hb
  obtain ⟨w, θ, -, hlen, herr⟩ := hP (Elem.rz β) (Elem.rz_mem_unitaryGroup β) t b
    (round2 b (Elem.rz β)) (round2 b Elem.matH) (round2 b Elem.matT) (round2 b Elem.matTdg)
    (round2_meets_vmw df cf t _) (round2_meets_vmw df cf t _)
    (round2_meets_vmw df cf t _) (round2_meets_vmw df cf t _)
  refine ⟨w, -θ, ?_, ?_⟩
  · have ht1 : (t : ℝ) + 1 ≤ 2 * (Real.logb 2 (1 / η) + 1) := by
      have := Nat.ceil_lt_add_one hl0
      linarith
    have hlenR : (w.length : ℝ) ≤ (c : ℝ) * ((t : ℝ) + 1) ^ e := by
      have : (w.length : ℝ) ≤ ((c * (t + 1) ^ e : ℕ) : ℝ) := by exact_mod_cast hlen
      simpa using this
    calc (w.length : ℝ) ≤ (c : ℝ) * ((t : ℝ) + 1) ^ e := hlenR
      _ ≤ (c : ℝ) * (2 * (Real.logb 2 (1 / η) + 1)) ^ e := by gcongr
      _ = (c : ℝ) * 2 ^ e * (Real.logb 2 (1 / η) + 1) ^ e := by rw [mul_pow]; ring
  · rw [norm_sub_phase_flip]
    exact herr.trans hpow

/-- **`Sec6.FlagRotProof.RzSynthesis` follows from `Cited.VMW_PolyTimeGen`.** -/
theorem rzSynthesis_of_vmwPolyTimeGen (h : VMW_PolyTimeGen) : Sec6.FlagRotProof.RzSynthesis :=
  Sec6.FlagRotProof.rzSynthesis_of_rzSynth (rzSynth_of_vmwPolyTimeGen h)

/-- **`Nonempty Elem.RzGen` from `Cited.VMW_PolyTimeGen`**, recording the genuine `IBC.Prog.run`
execution cost rather than a zero cost annotation. -/
theorem rzGen_of_vmwPolyTimeGen (h : VMW_PolyTimeGen) : Nonempty Elem.RzGen := by
  classical
  obtain ⟨P, c, e, df, cf, hP⟩ := h
  let bOf : ℕ → ℕ := fun t => df * t + cf + 1
  let inpOf : ℤ → ℕ → ℕ → IBC.Input := fun m k t =>
    vmwInput t (bOf t)
      (round2 (bOf t) (Elem.rz ((m : ℝ) / 2 ^ k)))
      (round2 (bOf t) Elem.matH)
      (round2 (bOf t) Elem.matT)
      (round2 (bOf t) Elem.matTdg)
  have hex : ∀ (m : ℤ) (k t : ℕ), ∃ (w : List OG) (θ : ℝ),
      IBC.Writes P (inpOf m k t) (serOG w) (c * (t + bOf t + 1) ^ e) ∧
      w.length ≤ c * (t + 1) ^ e ∧
      ‖Elem.rz ((m : ℝ) / 2 ^ k) - Complex.exp ((θ : ℂ) * Complex.I) • owEval w‖ ≤ (1 / 2 : ℝ) ^ t :=
    fun m k t => hP (Elem.rz ((m : ℝ) / 2 ^ k)) (Elem.rz_mem_unitaryGroup _) t (bOf t)
      (round2 (bOf t) (Elem.rz ((m : ℝ) / 2 ^ k)))
      (round2 (bOf t) Elem.matH) (round2 (bOf t) Elem.matT) (round2 (bOf t) Elem.matTdg)
      (round2_meets_vmw df cf t _) (round2_meets_vmw df cf t _)
      (round2_meets_vmw df cf t _) (round2_meets_vmw df cf t _)
  choose w θ hW hlen herr using hex
  let c' : ℕ := c * (df + cf + 2) ^ e
  refine ⟨⟨fun m k t => ⟨w m k t, (P.run (IBC.St.init (inpOf m k t))).cost⟩, c', e, ?_, ?_, ?_⟩⟩
  · intro m k t
    refine ⟨-(θ m k t), ?_⟩
    rw [norm_sub_phase_flip]
    exact herr m k t
  · intro m k t
    have h1 : 1 ≤ (df + cf + 2) ^ e := Nat.one_le_pow _ _ (by omega)
    calc (w m k t).length ≤ c * (t + 1) ^ e := hlen m k t
      _ ≤ c * (df + cf + 2) ^ e * (t + 1) ^ e := by
        rw [Nat.mul_assoc]
        exact Nat.mul_le_mul_left c (Nat.le_mul_of_pos_left _ h1)
  · intro m k t
    have hlin : t + bOf t + 1 ≤ (df + cf + 2) * (t + k + m.natAbs.size + 1) := by
      dsimp only [bOf]
      nlinarith
    calc (P.run (IBC.St.init (inpOf m k t))).cost
        ≤ c * (t + bOf t + 1) ^ e := (hW m k t).2
      _ ≤ c * ((df + cf + 2) * (t + k + m.natAbs.size + 1)) ^ e :=
        Nat.mul_le_mul_left c (Nat.pow_le_pow_left hlin e)
      _ = c' * (t + k + m.natAbs.size + 1) ^ e := by
        dsimp only [c']
        rw [Nat.mul_pow, Nat.mul_assoc]

end Cited

/-! ### Elementary endpoint corollaries parameterized by `Cited.VMW_PolyTimeGen`

Note: the refined lookup-based constructions for Theorem A.1 and its corollaries (`Refined.RS.*`) use
exact lookup-based circuits in `{H, T, T†, CNOT}` and need no rotation-synthesis
hypothesis at all. The corollaries below cover the equal-register elementary endpoints,
dense state preparation, and Appendix F labelled-column endpoints that do consume
Solovay–Kitaev rotation synthesis. -/

namespace Elem

/-- Equal-register three-traversal elementary endpoint (at the operator-norm input promise `tolW`),
parameterized by the machine-costed rotation-synthesis hypothesis `Cited.VMW_PolyTimeGen`. -/
theorem thm11_elementary_amp_gen_closed_w_of_vmwPolyTimeGen (h : Cited.VMW_PolyTimeGen) :
    type_of% (thm11_elementary_amp_gen_closed_w (Cited.rzSynth_of_vmwPolyTimeGen h)) :=
  thm11_elementary_amp_gen_closed_w (Cited.rzSynth_of_vmwPolyTimeGen h)

/-- Equal-register address-buffer three-traversal elementary endpoint (at the operator-norm promise
`tolW`), parameterized by `Cited.VMW_PolyTimeGen`. -/
theorem thm11_elementary_addr_amp_w_of_vmwPolyTimeGen (h : Cited.VMW_PolyTimeGen) :
    type_of% (thm11_elementary_addr_amp_w (Cited.rzSynth_of_vmwPolyTimeGen h)) :=
  thm11_elementary_addr_amp_w (Cited.rzSynth_of_vmwPolyTimeGen h)

/-- Equal-register address-buffer discarded-workspace elementary endpoint (at the operator-norm
promise `tolW`), parameterized by `Cited.VMW_PolyTimeGen`. -/
theorem thm11_elementary_addr_bit_rz_w_of_vmwPolyTimeGen (h : Cited.VMW_PolyTimeGen) :
    type_of% (thm11_elementary_addr_bit_rz_w (Cited.rzSynth_of_vmwPolyTimeGen h)) :=
  thm11_elementary_addr_bit_rz_w (Cited.rzSynth_of_vmwPolyTimeGen h)

/-- Unconditional query-evaluation elementary three-traversal endpoint, parameterized by
`Cited.VMW_PolyTimeGen`. -/
theorem thm11_elementary_amp_query_of_vmwPolyTimeGen (h : Cited.VMW_PolyTimeGen) :
    type_of% (thm11_elementary_amp_query (Cited.rzSynth_of_vmwPolyTimeGen h)) :=
  thm11_elementary_amp_query (Cited.rzSynth_of_vmwPolyTimeGen h)

/-- Dense state-preparation elementary endpoint with generator, parameterized by
`Cited.VMW_PolyTimeGen`. -/
theorem cor42_elementary_gen_of_vmwPolyTimeGen (h : Cited.VMW_PolyTimeGen) :
    type_of% (cor42_elementary_gen (Cited.rzSynth_of_vmwPolyTimeGen h)) :=
  cor42_elementary_gen (Cited.rzSynth_of_vmwPolyTimeGen h)

end Elem

namespace Sec6

/-- Appendix F labelled-column main endpoint parameterized by `Cited.VMW_PolyTimeGen`. -/
theorem labelled_columns_main_of_vmwPolyTimeGen (h : Cited.VMW_PolyTimeGen) :
    type_of% (labelled_columns_main_of_rzSynthesis (Cited.rzSynthesis_of_vmwPolyTimeGen h)) :=
  labelled_columns_main_of_rzSynthesis (Cited.rzSynthesis_of_vmwPolyTimeGen h)

/-- Appendix F labelled-column one-event endpoint parameterized by `Cited.VMW_PolyTimeGen`. -/
theorem labelled_columns_one_event_of_vmwPolyTimeGen (h : Cited.VMW_PolyTimeGen) :
    type_of% (labelled_columns_one_event_of_rzSynthesis (Cited.rzSynthesis_of_vmwPolyTimeGen h)) :=
  labelled_columns_one_event_of_rzSynthesis (Cited.rzSynthesis_of_vmwPolyTimeGen h)

/-- Appendix F labelled-column linear-precision main endpoint parameterized by
`Cited.VMW_PolyTimeGen`. -/
theorem labelled_columns_main_lin_of_vmwPolyTimeGen (h : Cited.VMW_PolyTimeGen) :
    type_of% (labelled_columns_main_of_rzSynthesis_lin (Cited.rzSynthesis_of_vmwPolyTimeGen h)) :=
  labelled_columns_main_of_rzSynthesis_lin (Cited.rzSynthesis_of_vmwPolyTimeGen h)

/-- Appendix F labelled-column linear-precision one-event endpoint parameterized by
`Cited.VMW_PolyTimeGen`. -/
theorem labelled_columns_one_event_lin_of_vmwPolyTimeGen (h : Cited.VMW_PolyTimeGen) :
    type_of% (labelled_columns_one_event_of_rzSynthesis_lin (Cited.rzSynthesis_of_vmwPolyTimeGen h)) :=
  labelled_columns_one_event_of_rzSynthesis_lin (Cited.rzSynthesis_of_vmwPolyTimeGen h)

end Sec6

end LinearQuerySynthesis

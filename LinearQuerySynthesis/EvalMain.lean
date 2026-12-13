/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Evaluator
import LinearQuerySynthesis.MainTheorem

/-!
# Equal-register synthesis for any evaluator meeting the tolerances

The parameters of the construction are fixed explicitly in terms of `n` and `p` (`Prm`): the
number of stages `J`, the truncation `L`, the prime `P` (the least prime in `(N + L, 2(N + L)]`),
the grid size `M = 2^{K_M}`, the interval sizes `Q = 2^{K₁ + 2D + 3}` and `B = 2^{D + 3}`, the
widths, the dimensions `d_i` of the schedule, and the tolerances `η`, `δ`, `τ₀` and `ν = δ + τ₀/2`.
All the natural-number parameters are computable. `PrmOK n p` collects the facts about them.

* `LevelSpecG.reindex`, `topW_of_levelSpecG`, `top_of_levelSpecG`: the top of the recursion for any
  evaluator, compiled to an oracle circuit.
* **`oracle_synthesis_good`**: one target-independent oracle circuit `C` with at most `4680 n + 106`
  queries and register in `464500 (n+1) ℓ (n + ⌈log₂(ℓ+1)⌉)` bits, and a map `F` from evaluator
  outputs to Boolean oracles, such that for every unitary `U` and **every** evaluator output `o`
  meeting the tolerances for `U` (`Prm.GoodTop`), the channel of `C[F o]` is within diamond norm
  `2^{-p}` of `U`.
* **`exEval_goodTop`**: the evaluator of `oracle_synthesis` (exact arithmetic on a supplied matrix)
  meets the tolerances when the entries are within `2^{-800(n+p+1)}`, so
  `oracle_synthesis_exEval` recovers the equal-register result through `oracle_synthesis_good`.
-/

open scoped Matrix Matrix.Norms.L2Operator

set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1000000

namespace LinearQuerySynthesis

open Matrix

section TopG

variable {J L K₁ K₂ : ℕ}

/-- Reindexing a level along an equivalence of its index type. -/
theorem LevelSpecG.reindex {i d d' w : ℕ} {α : ℝ} {Tr : Type}
    {good : Matrix (Fin d) (Fin d) ℂ → Tr → Prop} {cR : ℕ}
    {W : Tr → Fin (J + 1) × Fin 8 → ℕ → Fin (K₁ + K₂) → ZMod 2}
    (h : LevelSpecG J L K₁ K₂ i d α w Tr good cR W) (e : Fin d' ≃ Fin d) :
    LevelSpecG J L K₁ K₂ i d' α w Tr (fun U o => good (U.submatrix e.symm e.symm) o) cR W := by
  obtain ⟨R, RW, iR, jR, iW, jW, idxEq, rw₀, c, wd, encR, h0, h1, h2, h3, hW, h4⟩ := h
  refine ⟨R, RW, iR, jR, iW, jW,
    idxEq.trans (Equiv.prodCongr (Equiv.sumCongr e.symm (Equiv.refl _)) (Equiv.refl _)), rw₀, c,
    wd, encR, h0, h1, h2, h3, hW, fun U hU o ho => ?_⟩
  have hU' : U.submatrix e.symm e.symm ∈ unitaryGroup (Fin d) ℂ :=
    WCirc.submatrix_equiv_mem_unitaryGroup hU e.symm
  have hb := h4 _ hU' o ho
  refine le_trans (le_of_eq ?_) ((norm_submatrix_le _ e.injective e.injective).trans hb)
  congr 1
  ext a a'
  simp only [Matrix.of_apply, Matrix.sub_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
  rfl

/-- **The top of the recursion as a word circuit, for any evaluator**: from the level-`J` circuit on
`Fin N`, one word circuit on `Fin N × R` with `26 J + 106` lookups and words `G o` built from an
evaluator output, whose block on the data register is within `α` of `U` for every unitary `U` and
every output `o` with `good U o`. -/
theorem topW_of_levelSpecG {N w : ℕ} {α : ℝ} {Tr : Type}
    {good : Matrix (Fin N) (Fin N) ℂ → Tr → Prop} {cR : ℕ}
    {W : Tr → Fin (J + 1) × Fin 8 → ℕ → Fin (K₁ + K₂) → ZMod 2}
    (h : LevelSpecG J L K₁ K₂ J N α w Tr good cR W) [NeZero N] :
    ∃ (R : Type) (_ : Fintype R) (_ : DecidableEq R) (r₀ : R) (encR : R ≃ Fin cR)
      (c : WCirc (Fin (J + 1) × Fin 8) (K₁ + K₂) (Fin N × R)),
      Fintype.card R ≤ 2 ^ w ∧ c.IsUnitary ∧ c.queries = 26 * J + 106 ∧
      ∀ U : unitaryGroup (Fin N) ℂ, ∀ o : Tr, good U o →
        ‖(Matrix.of fun u' u => c.evalW (fun t y => W o t (encR y.2)) (u', r₀) (u, r₀)) -
          (U : Matrix (Fin N) (Fin N) ℂ)‖ ≤ α := by
  obtain ⟨R, RW, iR, jR, iW, jW, idxEq, rw₀, c, wd, encR, hcR, hcU, hcT, hcq, hW, hcb⟩ := h
  obtain ⟨code, hcode⟩ : ∃ code : Fin N ↪ Fin N ⊕ Fin L, ∀ u, code u = Sum.inl u :=
    ⟨⟨fun u => Sum.inl u, fun u u' h => Sum.inl_injective h⟩, fun _ => rfl⟩
  set eS : Fin N × R ≃ (Fin N × (Fin N ⊕ Fin L)) × RW :=
    (Equiv.prodCongr (Equiv.refl _) idxEq).trans (Equiv.prodAssoc _ _ _).symm with heS
  set swT : Equiv.Perm (Fin N × R) :=
    eS.trans ((Equiv.prodCongr (decEquiv code) (Equiv.refl RW)).trans eS.symm) with hswT
  set topC : WCirc (Fin (J + 1) × Fin 8) (K₁ + K₂) (Fin N × R) :=
    .seq (.gate (permMat swT)) (.seq (.lift (Equiv.refl _) c) (.gate (permMat swT))) with htopC
  set cleanR : R := idxEq.symm (Sum.inl 0, rw₀) with hcleanR
  have hsw : ∀ u u'' : Fin N, swT (u, idxEq.symm (Sum.inl u'', rw₀)) =
      (u'', idxEq.symm (Sum.inl u, rw₀)) := by
    intro u u''
    have h2 : decEquiv code (u, code u'') = (u'', code u) := decEquiv_code code u u''
    rw [hcode, hcode] at h2
    simp [hswT, heS, h2]
  have hinv : ∀ u : Fin N, swT⁻¹ (u, cleanR) = (0, idxEq.symm (Sum.inl u, rw₀)) := by
    intro u
    rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq, hsw]
  refine ⟨R, iR, jR, cleanR, encR, topC, hcR,
    ⟨permMat_mem_unitaryGroup _, WCirc.isUnitary_lift _ hcU, permMat_mem_unitaryGroup _⟩,
    by simp [htopC, hcq], fun U o ho => ?_⟩
  have hWo : (fun t (y : Fin N × R) => W o t (encR y.2)) = fun t y => wd o t y.2 := by
    funext t y; exact (hW o t y.2).symm
  rw [hWo]
  have hb := hcb U U.2 o ho
  have hev : topC.evalW (fun t y => wd o t y.2) =
      permMat swT * (ctrl fun _ : Fin N => c.evalW (wd o)) * permMat swT := by
    simp only [htopC, WCirc.evalW, WCirc.evalW_lift]
    rfl
  have hK : (Matrix.of fun u' u => topC.evalW (fun t y => wd o t y.2) (u', cleanR) (u, cleanR)) =
      (Matrix.of fun a a' => c.evalW (wd o) (idxEq.symm (Sum.inl a, rw₀))
        (idxEq.symm (Sum.inl a', rw₀))) := by
    ext u' u
    simp only [Matrix.of_apply]
    rw [hev, mul_permMat_apply, permMat_mul_apply, hinv, hcleanR, hsw, ctrl_apply,
      ite_eq_left rfl]
  rw [hK]
  exact hb

/-- **The top of the recursion, compiled, with the explicit oracle**: the compiled circuit `C` on
the addresses `(word buffer, tag, data register, register)`, with `26 J + 106` queries, whose
channel with the tagged oracle of the words `W o t (encR r)` is within diamond norm `4α` of `U`
for every unitary `U` and every output `o` with `good U o`. The register values are numbered by
`encR`. -/
theorem topTag_of_levelSpecG {N w : ℕ} {α : ℝ} {Tr : Type}
    {good : Matrix (Fin N) (Fin N) ℂ → Tr → Prop} {cR : ℕ}
    {W : Tr → Fin (J + 1) × Fin 8 → ℕ → Fin (K₁ + K₂) → ZMod 2}
    (h : LevelSpecG J L K₁ K₂ J N α w Tr good cR W) [NeZero N] :
    ∃ (R : Type) (_ : Fintype R) (_ : DecidableEq R) (encR : R ≃ Fin cR) (Wk : Type)
      (_ : Fintype Wk) (_ : DecidableEq Wk) (w₀ : Wk)
      (eR : (CAddr (Fin (J + 1) × Fin 8) (K₁ + K₂) (Fin N × R) × ZMod 2) × Unit ≃ Fin N × Wk)
      (C : OCirc (CAddr (Fin (J + 1) × Fin 8) (K₁ + K₂) (Fin N × R)) Unit),
      Fintype.card R ≤ 2 ^ w ∧ C.IsUnitary ∧ C.queries = 26 * J + 106 ∧
      ∀ U : unitaryGroup (Fin N) ℂ, ∀ o : Tr, good U o →
        Channels.HasDiscardedWorkspaceError
          ((C.eval (tagOracle fun t y => W o t (encR y.2))).submatrix eR.symm eR.symm *
            basisEmb fun u => (u, w₀))
          (U : Matrix (Fin N) (Fin N) ℂ) (4 * α) := by
  obtain ⟨R, iR, jR, r₀, encR, c, hcR, hcU, hcq, hcb⟩ := topW_of_levelSpecG h
  refine ⟨R, iR, jR, encR,
    (((Fin (K₁ + K₂) → ZMod 2) × (Option (Fin (J + 1) × Fin 8) × R)) × ZMod 2) × Unit,
    inferInstance, inferInstance, (((0, (none, r₀)), 0), ()),
    regSplit _ _ _ _, compile c, hcR, isUnitary_compile hcU, by simp [hcq], fun U o ho => ?_⟩
  obtain ⟨G, hGdef⟩ : ∃ G, G = fun t (y : Fin N × R) => W o t (encR y.2) := ⟨_, rfl⟩
  have hG := hcb U o ho
  rw [← hGdef] at hG ⊢
  have hsub := WCirc.submatrix_equiv_mem_unitaryGroup
    (OCirc.eval_mem_unitaryGroup (tagOracle G) (isUnitary_compile hcU))
    (regSplit (Fin (J + 1) × Fin 8) (K₁ + K₂) (Fin N) R).symm
  refine channel_error_le_four_mul _ (isometry_mul_basisEmb hsub fun u u' h => by simpa using h)
    ((((0 : Fin (K₁ + K₂) → ZMod 2), ((none : Option (Fin (J + 1) × Fin 8)), r₀)), (0 : ZMod 2)),
      ()) U ?_
  have hK : Channels.workspaceKraus (((compile c).eval (tagOracle G)).submatrix
      (regSplit _ _ _ _).symm (regSplit _ _ _ _).symm * basisEmb fun u : Fin N =>
        (u, ((((0 : Fin (K₁ + K₂) → ZMod 2), ((none : Option (Fin (J + 1) × Fin 8)), r₀)),
          (0 : ZMod 2)), ()))) ((((0 : Fin (K₁ + K₂) → ZMod 2),
            ((none : Option (Fin (J + 1) × Fin 8)), r₀)), (0 : ZMod 2)), ()) =
      Matrix.of fun u' u => c.evalW G (u', r₀) (u, r₀) := by
    ext u' u
    simp only [Channels.workspaceKraus, Matrix.of_apply, Matrix.submatrix_apply,
      mul_basisEmb_apply]
    have e1 : (regSplit (Fin (J + 1) × Fin 8) (K₁ + K₂) (Fin N) R).symm
        (u', ((((0 : Fin (K₁ + K₂) → ZMod 2), ((none : Option (Fin (J + 1) × Fin 8)), r₀)),
          (0 : ZMod 2)), ())) = cleanPt (u', r₀) := rfl
    have e2 : (regSplit (Fin (J + 1) × Fin 8) (K₁ + K₂) (Fin N) R).symm
        (u, ((((0 : Fin (K₁ + K₂) → ZMod 2), ((none : Option (Fin (J + 1) × Fin 8)), r₀)),
          (0 : ZMod 2)), ())) = cleanPt (u, r₀) := rfl
    rw [e1, e2, compile_entry]
  rw [hK]
  exact hG

/-- **The top of the recursion, compiled, for any evaluator**: one oracle circuit `C` with
`26 J + 106` queries and a map `F` from evaluator outputs to Boolean oracles such that the channel
of `C[F o]` is within diamond norm `4α` of `U` for every unitary `U` and every output `o` with
`good U o`. -/
theorem top_of_levelSpecG {N w : ℕ} {α : ℝ} {Tr : Type}
    {good : Matrix (Fin N) (Fin N) ℂ → Tr → Prop} {cR : ℕ}
    {W : Tr → Fin (J + 1) × Fin 8 → ℕ → Fin (K₁ + K₂) → ZMod 2}
    (h : LevelSpecG J L K₁ K₂ J N α w Tr good cR W) [NeZero N] :
    ∃ (A Wk : Type) (_ : Fintype A) (_ : DecidableEq A) (_ : Fintype Wk) (_ : DecidableEq Wk)
      (w₀ : Wk) (eR : (A × ZMod 2) × Unit ≃ Fin N × Wk) (C : OCirc A Unit) (F : Tr → A → ZMod 2),
      C.IsUnitary ∧ C.queries = 26 * J + 106 ∧
      Fintype.card ((A × ZMod 2) × Unit) ≤
        2 ^ (K₁ + K₂ + Nat.clog 2 (8 * (J + 1) + 1) + (Nat.clog 2 N + w) + 1) ∧
      ∀ U : unitaryGroup (Fin N) ℂ, ∀ o : Tr, good U o →
        Channels.HasDiscardedWorkspaceError
          ((C.eval (F o)).submatrix eR.symm eR.symm * basisEmb fun u => (u, w₀))
          (U : Matrix (Fin N) (Fin N) ℂ) (4 * α) := by
  obtain ⟨R, iR, jR, encR, Wk, iW, jW, w₀, eR, C, hcR, hCU, hCq, hC⟩ := topTag_of_levelSpecG h
  have hY : Fintype.card (Fin N × R) ≤ 2 ^ (Nat.clog 2 N + w) := by
    rw [Fintype.card_prod, Fintype.card_fin, pow_add]
    exact Nat.mul_le_mul (Nat.le_pow_clog (by norm_num) N) hcR
  exact ⟨CAddr (Fin (J + 1) × Fin 8) (K₁ + K₂) (Fin N × R), Wk, inferInstance, inferInstance, iW,
    jW, w₀, eR, C, fun o => tagOracle fun t y => W o t (encR y.2), hCU, hCq,
    card_creg_le (card_tags_le J) hY, hC⟩

end TopG


namespace Prm

variable (n p : ℕ)

theorem schedule_exists : ∃ k, scheduleNext^[k] (2 ^ n) < 256 := ⟨180 * n, schedule_reaches n⟩

/-- The number of stages: the least `k` with `d_k < 256` along the schedule from `N = 2^n`. -/
def J : ℕ := Nat.find (schedule_exists n)

/-- `⌈log₂(J + 1)⌉`. -/
def cJ : ℕ := Nat.clog 2 (J n + 1)

/-- The truncation `L = ⌊(p + 10 + ⌈log₂(J+1)⌉)/2⌋`, so that `4^{-L} ≤ η`. -/
def L : ℕ := (p + 10 + cJ n) / 2

/-- `λ = ⌈log₂(ℓ + 1)⌉`. -/
def lam : ℕ := Nat.clog 2 (ellN n p + 1)

theorem prime_exists : ∃ q, 2 ^ n + L n p < q ∧ q ≤ 2 * (2 ^ n + L n p) ∧ q.Prime := by
  obtain ⟨q, hq, h1, h2⟩ := Nat.exists_prime_lt_and_le_two_mul (2 ^ n + L n p) (by positivity)
  exact ⟨q, h1, h2, hq⟩

/-- The prime of the grid: the least prime in `(N + L, 2(N + L)]` (Bertrand's postulate). -/
def P : ℕ := Nat.find (prime_exists n p)

/-- **The prime-independent phase modulus** (`sec:phasegrid`): `K_M = ⌈log₂(X + 1)⌉` for
`X = max(2L(2(N + L) - 1), 4L + 1)`, so that `M = 2^{K_M}` is the smallest power of two strictly
greater than `X`. It is computed from `n` and `p` alone; the prime `P` stays in the classical
compiler. Since `N + L < P ≤ 2(N + L)`, `M > 2L(P - 1)` and `M ≥ 4L + 2` (`KM_spec`). -/
def KM : ℕ := Nat.clog 2 (max (2 * L n p * (2 * (2 ^ n + L n p) - 1)) (4 * L n p + 1) + 1)

/-- The grid size `M = 2^{K_M}`, a power of two, the smallest above `max(2L(2(N+L)-1), 4L+1)`. -/
def M : ℕ := 2 ^ KM n p

theorem KM_spec : max (2 * L n p * (2 * (2 ^ n + L n p) - 1)) (4 * L n p + 1) + 1 ≤ M n p :=
  Nat.le_pow_clog (by norm_num) _

omit n p in
/-- The modulus bound: `max(2L(2(N + L) - 1), 4L + 1) + 1 ≤ 4L(N + L)` for `L, N ≥ 1`. -/
theorem modX_le {L N : ℕ} (hL : 1 ≤ L) (hN : 1 ≤ N) :
    max (2 * L * (2 * (N + L) - 1)) (4 * L + 1) + 1 ≤ 4 * (L * (N + L)) := by
  obtain ⟨q, hq⟩ : ∃ q, 2 * (N + L) = q + 1 := ⟨2 * (N + L) - 1, by omega⟩
  have hq' : 2 * (N + L) - 1 = q := by omega
  rw [hq']
  have e : 4 * (L * (N + L)) = 2 * L * q + 2 * L := by
    rw [show 4 * (L * (N + L)) = 2 * L * (2 * (N + L)) by ring, hq]; ring
  have h2 : 2 * L ≤ L * (N + L) := by nlinarith
  rcases le_total (2 * L * q) (4 * L + 1) with h | h
  · rw [max_eq_right h]; omega
  · rw [max_eq_left h]; omega

omit n p in
/-- `K_M ≤ n + 2L + 3`. -/
theorem KM_le_pub {L N n : ℕ} (hN : N = 2 ^ n) (hL : 1 ≤ L) :
    Nat.clog 2 (max (2 * L * (2 * (N + L) - 1)) (4 * L + 1) + 1) ≤ n + 2 * L + 3 := by
  have hN1 : 1 ≤ N := by rw [hN]; exact Nat.one_le_two_pow
  refine Nat.clog_le_of_le_pow ((modX_le hL hN1).trans ?_)
  have hL2 : L ≤ 2 ^ L := Nat.lt_two_pow_self.le
  have h1 : L * (N + L) ≤ 2 ^ L * (2 ^ n + 2 ^ L) := by
    rw [hN]; exact Nat.mul_le_mul hL2 (by omega)
  have a1 : 2 ^ L * 2 ^ n ≤ 2 ^ (n + 2 * L) := by
    rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have a2 : 2 ^ L * 2 ^ L ≤ 2 ^ (n + 2 * L) := by
    rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : 2 ^ L * (2 ^ n + 2 ^ L) ≤ 2 * 2 ^ (n + 2 * L) := by rw [Nat.mul_add]; omega
  have e : 2 ^ (n + 2 * L + 3) = 8 * 2 ^ (n + 2 * L) := by rw [pow_add]; ring
  omega

omit n p in
/-- `K_M ≤ n + 2λ + 9` when `L + 1 ≤ 5 · 2^λ`. -/
theorem KM_le_pub_lam {L N n lam : ℕ} (hN : N = 2 ^ n) (hL : 1 ≤ L) (hL5 : L + 1 ≤ 5 * 2 ^ lam) :
    Nat.clog 2 (max (2 * L * (2 * (N + L) - 1)) (4 * L + 1) + 1) ≤ n + 2 * lam + 9 := by
  have hN1 : 1 ≤ N := by rw [hN]; exact Nat.one_le_two_pow
  refine Nat.clog_le_of_le_pow ((modX_le hL hN1).trans ?_)
  have h1 : L * (N + L) ≤ (L + 1) * (L + 1) * N := by nlinarith [Nat.mul_le_mul_left (L * L) hN1]
  have h2 : (L + 1) * (L + 1) * N ≤ (5 * 2 ^ lam) * (5 * 2 ^ lam) * 2 ^ n := by
    rw [hN]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hL5 hL5)
  have e : (5 * 2 ^ lam) * (5 * 2 ^ lam) * 2 ^ n = 25 * 2 ^ (n + 2 * lam) := by
    rw [show n + 2 * lam = n + lam + lam by ring, pow_add, pow_add]; ring
  have e2 : 2 ^ (n + 2 * lam + 9) = 512 * 2 ^ (n + 2 * lam) := by rw [pow_add]; ring
  omega

/-- The label width `K₁ = ⌈log₂(2(L+1)N + L)⌉`. -/
def K₁ : ℕ := Nat.clog 2 (2 * (L n p + 1) * 2 ^ n + L n p)

/-- The precision exponent `D`, with `2^{-D} ≤ δ`. -/
def D : ℕ := 85 + (p + 9 + cJ n)

/-- The interval size `Q = 2^{K₁ + 2D + 3} ≥ 8·2^{K₁}/δ²`. -/
def Q : ℕ := 2 ^ (K₁ n p + 2 * D n p + 3)

/-- The phase resolution `B = 2^{D + 3} ≥ 2π/δ`. -/
def B : ℕ := 2 ^ (D n p + 3)

/-- The record width `K₂ = ⌈log₂((Q+1)² B)⌉`. -/
def K₂ : ℕ := Nat.clog 2 ((Q n p + 1) * (Q n p + 1) * B n p)

/-- The dimension of level `i` (counted from the terminal): `d_i = S^{J-i}(N)` for the schedule
step `S`. -/
def dim (i : ℕ) : ℕ := scheduleNext^[J n - i] (2 ^ n)

/-- The dimension of the terminal. -/
def d₀ : ℕ := dim n 0

/-- The number of eliminated indices at level `i`: `s_i = ⌊d_i/128⌋`. -/
def s (i : ℕ) : ℕ := dim n i / 128

/-- The register width. -/
def w : ℕ :=
  4 * K₁ n p + 2 * K₂ n p + 1 + J n * (6 * K₁ n p + 4 * K₂ n p + 1 + KM n p * (L n p + 1))

/-- `ε = 2^{-(p+1)}`. -/
noncomputable def ε : ℝ := (1 / 2 : ℝ) ^ (p + 1)

/-- `η = ε/(256(J+1))`. -/
noncomputable def η : ℝ := ε p / (256 * ((J n : ℝ) + 1))

/-- The interval budget `δ = min(η/16, 8η/(L_{26} + 1))`. -/
noncomputable def δ : ℝ := min (η n p / 16) (8 * η n p / (ampLip 26 + 1))

/-- The input tolerance of the terminal, `τ₀ = 2^{-(D + 2λ + 13)}`. -/
noncomputable def τ₀ : ℝ := (1 / 2 : ℝ) ^ (D n p + 2 * lam n p + 13)

/-- The terminal tolerance `ν = δ + τ₀/2`. -/
noncomputable def ν : ℝ := δ n p + τ₀ n p / 2

instance : NeZero (M n p) := ⟨by unfold M; positivity⟩
instance : NeZero (Q n p) := ⟨by unfold Q; positivity⟩
instance : NeZero (B n p) := ⟨by unfold B; positivity⟩

theorem J_le : J n ≤ 180 * n := Nat.find_min' (schedule_exists n) (schedule_reaches n)

theorem J_spec : scheduleNext^[J n] (2 ^ n) < 256 := Nat.find_spec (schedule_exists n)

theorem J_min {m : ℕ} (hm : m < J n) : 256 ≤ scheduleNext^[m] (2 ^ n) := by
  have := Nat.find_min (schedule_exists n) hm; omega

/-- The dimensions of `Evaluator.lean` along the schedule are the schedule's dimensions. -/
theorem dimR_eq (i : ℕ) (hi : i ≤ J n) : dimR (d₀ n) (s n) i = dim n i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have hm := J_min n (m := J n - (i + 1)) (by omega)
    have e : J n - i = J n - (i + 1) + 1 := by omega
    simp only [dimR, ih (by omega), s, dim]
    rw [e, Function.iterate_succ_apply', scheduleNext_of_le hm]
    have := Nat.div_le_self (scheduleNext^[J n - (i + 1)] (2 ^ n)) 128
    omega

theorem dimR_top : dimR (d₀ n) (s n) (J n) = 2 ^ n := by
  rw [dimR_eq n _ le_rfl]; simp [dim]

/-- The data register `Fin (2^n)` as the index type of the top level. -/
def topEquiv : Fin (dimR (d₀ n) (s n) (J n)) ≃ Fin (2 ^ n) := finCongr (dimR_top n)

/-- The exact matrix of the top level. -/
def toTop (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    Matrix (Fin (dimR (d₀ n) (s n) (J n))) (Fin (dimR (d₀ n) (s n) (J n))) ℂ :=
  U.submatrix (topEquiv n) (topEquiv n)

/-- The evaluator outputs for `n` qubits and precision `p`. -/
abbrev Tree : Type := EvalTree (M n p) (L n p) (d₀ n) (s n) (J n)

/-- **The tolerances at the top**: an output is good for a unitary `U` on `n` qubits when it meets
the tolerances `Good` for the parameters `Prm` along the evaluator's own permutations. -/
def GoodTop (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (o : Tree n p) : Prop :=
  Good (P n p) (Q n p) (B n p) (η n p) (ν n p) (d₀ n) (s n) (J n) (toTop n U) o

/-- The evaluator of `oracle_synthesis`: exact arithmetic on the supplied matrix. -/
noncomputable def exEval (U' : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) : Tree n p :=
  exTree (M := M n p) (L := L n p) (P n p) (Q n p) (B n p) (d₀ n) (s n) (J n) (toTop n U')

/-- The facts about the parameters used by the construction and by the evaluators. -/
structure OK : Prop where
  hJ : J n ≤ 180 * n
  hd0 : 1 ≤ d₀ n
  hd0' : d₀ n < 256
  hDmax : ∀ i ≤ J n, dimR (d₀ n) (s n) i ≤ 2 ^ n
  hstep : ∀ i < J n, 256 ≤ dimR (d₀ n) (s n) (i + 1) ∧
    s n (i + 1) = dimR (d₀ n) (s n) (i + 1) / 128
  hP : (P n p).Prime
  hNP : 2 ^ n < P n p
  hLP : L n p < P n p
  hM : L n p * (P n p - 1) < M n p
  hL1 : 1 ≤ L n p
  hLM : 2 * L n p < M n p
  hη : 0 < η n p
  hδ : 0 < δ n p
  hτ₀ : 0 ≤ τ₀ n p
  hτ1 : τ₀ n p ≤ 1 / 16
  hτ3 : 2 * ((L n p : ℝ) + 1) ^ 2 * τ₀ n p ≤ 1 / 3
  hδτ : δ n p + 2 * ((L n p : ℝ) + 1) ^ 2 * τ₀ n p ≤ η n p / 8
  hK : 2 * (L n p + 1) * 2 ^ n ≤ 2 ^ K₁ n p
  hK' : 2 ^ n + L n p ≤ 2 ^ K₁ n p
  hrec : (Q n p + 1) * (Q n p + 1) * B n p ≤ 2 ^ K₂ n p
  hMK : M n p ≤ 2 ^ KM n p
  hQ : 8 * (2 ^ K₁ n p : ℝ) / δ n p ^ 2 ≤ Q n p
  hBB : 2 * Real.pi / δ n p ≤ B n p
  hacc : ampLip 26 * ν n p + J n * (16 * ((1 / 2 : ℝ) ^ (2 * L n p) + η n p)) ≤
    (1 / 2 : ℝ) ^ (p + 1) / 8
  htol : (1 / 2 : ℝ) ^ (799 * (n + p + 1)) ≤ τ₀ n p * (1 / 16) ^ J n
  hwidth : K₁ n p + K₂ n p + Nat.clog 2 (8 * (J n + 1) + 1) + (n + w n p) + 3 ≤
    464500 * ((n + 1) * ellN n p * (n + Nat.clog 2 (ellN n p + 1)))
  hδD : (1 / 2 : ℝ) ^ D n p ≤ δ n p
  hδη : δ n p ≤ η n p / 16
  hη1 : η n p ≤ 1
  hL2 : L n p + 1 ≤ 2 ^ (lam n p + 4)
  hτL : 2 * ((L n p : ℝ) + 1) ^ 2 * τ₀ n p ≤ δ n p / 16
  htol17 : (1 / 2 : ℝ) ^ (799 * (n + p + 1)) ≤ τ₀ n p * (1 / 17) ^ J n

/-- **The parameters meet the constraints** (with `256` in place of
`128`). -/
theorem ok : OK n p := by
  have hL0 : 0 ≤ ampLip 26 := Finset.sum_nonneg fun m _ => by positivity
  obtain ⟨cL, hcL⟩ : ∃ cL : ℕ, cL = 85 := ⟨_, rfl⟩
  have hcL2 : ampLip 26 + 8 ≤ (2 : ℝ) ^ cL := hcL ▸ ampLip_26_le
  have hcL16 : (16 : ℝ) ≤ 2 ^ cL := by rw [hcL]; norm_num
  have hN1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hJ180 := J_le n
  -- the dimensions
  have hd0 : 1 ≤ d₀ n := one_le_schedule_iter hN1 _
  have hd0' : d₀ n < 256 := by simpa [d₀, dim] using J_spec n
  have hDmax : ∀ i ≤ J n, dimR (d₀ n) (s n) i ≤ 2 ^ n := fun i hi => by
    rw [dimR_eq n i hi]; exact schedule_iter_le _ _
  have hstep : ∀ i < J n, 256 ≤ dimR (d₀ n) (s n) (i + 1) ∧
      s n (i + 1) = dimR (d₀ n) (s n) (i + 1) / 128 := fun i hi => by
    rw [dimR_eq n (i + 1) hi]
    exact ⟨J_min n (by omega), rfl⟩
  -- the length parameters
  have hcJ2 : J n + 1 ≤ 2 ^ cJ n := Nat.le_pow_clog (by norm_num) _
  have hℓ1 : 1 ≤ ellN n p := by rw [ellN]; omega
  have hlam1 : 1 ≤ lam n p := one_le_clog_succ hℓ1
  have hlam2 : ellN n p + 1 ≤ 2 ^ lam n p := Nat.le_pow_clog (by norm_num) _
  have hcn : n + 1 ≤ 2 ^ Nat.clog 2 (n + 1) := Nat.le_pow_clog (by norm_num) _
  have hpl : ellN n p = 1 + p + Nat.clog 2 (n + 1) := rfl
  have hcJb : cJ n ≤ 8 + Nat.clog 2 (n + 1) := by
    unfold cJ
    refine Nat.clog_le_of_le_pow ?_
    rw [pow_add]
    calc J n + 1 ≤ 256 * (n + 1) := by omega
      _ ≤ 2 ^ 8 * 2 ^ Nat.clog 2 (n + 1) := by
          rw [show (2 : ℕ) ^ 8 = 256 by norm_num]; exact Nat.mul_le_mul_left _ hcn
  have hLdef : L n p = (p + 10 + cJ n) / 2 := rfl
  have hL1 : 1 ≤ L n p := by rw [hLdef]; omega
  have hLb : L n p ≤ ellN n p + 8 := by rw [hLdef, hpl]; omega
  have hL2 : L n p + 1 ≤ 2 ^ (lam n p + 4) := by
    have e : 2 ^ (lam n p + 4) = 16 * 2 ^ lam n p := by ring
    rw [e]; omega
  -- the precision parameters
  have hηdef : η n p = (1 / 2 : ℝ) ^ (p + 1) / (256 * ((J n : ℝ) + 1)) := rfl
  have hη : 0 < η n p := by rw [hηdef]; positivity
  have hη1 : η n p ≤ 1 := by
    rw [hηdef, div_le_one (by positivity)]
    have h1 : ((1 : ℝ) / 2) ^ (p + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have : (1 : ℝ) ≤ 256 * (J n + 1) := by
      have := (Nat.cast_nonneg (J n) : (0 : ℝ) ≤ J n); linarith
    linarith
  have hηb : ((1 : ℝ) / 2) ^ (p + 9 + cJ n) ≤ η n p := by rw [hηdef]; exact eta_lower hcJ2
  have hPspec := Nat.find_spec (prime_exists n p)
  have hP : (P n p).Prime := hPspec.2.2
  have hPgt : 2 ^ n + L n p < P n p := hPspec.1
  have hPle : P n p ≤ 2 * (2 ^ n + L n p) := hPspec.2.1
  have hXM := KM_spec n p
  have hK₁le : 2 * (L n p + 1) * 2 ^ n + L n p ≤ 2 ^ K₁ n p := Nat.le_pow_clog (by norm_num) _
  have hδdef : δ n p = min (η n p / 16) (8 * η n p / (ampLip 26 + 1)) := rfl
  have hδ : 0 < δ n p := by rw [hδdef]; exact lt_min (by positivity) (by positivity)
  have hδη : δ n p ≤ η n p / 16 := hδdef ▸ min_le_left _ _
  have hδL : ampLip 26 * δ n p ≤ 8 * η n p := by
    have h1 : δ n p ≤ 8 * η n p / (ampLip 26 + 1) := hδdef ▸ min_le_right _ _
    have h2 : ampLip 26 * δ n p ≤ (ampLip 26 + 1) * δ n p := by nlinarith
    calc ampLip 26 * δ n p ≤ (ampLip 26 + 1) * δ n p := h2
      _ ≤ (ampLip 26 + 1) * (8 * η n p / (ampLip 26 + 1)) := by gcongr
      _ = 8 * η n p := by field_simp
  have hDdef : D n p = cL + (p + 9 + cJ n) := by rw [hcL]; rfl
  have hδD : ((1 : ℝ) / 2) ^ D n p ≤ δ n p := by
    rw [hDdef, hδdef]; exact delta_lower hη hL0 hcL2 hcL16 hηb
  have hτ₀def : τ₀ n p = (1 / 2 : ℝ) ^ (D n p + 2 * lam n p + 13) := rfl
  have hτ₀ : 0 ≤ τ₀ n p := by rw [hτ₀def]; positivity
  have hτ1 : τ₀ n p ≤ 1 / 16 := by
    rw [hτ₀def]
    calc ((1 : ℝ) / 2) ^ (D n p + 2 * lam n p + 13) ≤ (1 / 2) ^ 4 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = 1 / 16 := by norm_num
  have hτL : 2 * ((L n p : ℝ) + 1) ^ 2 * τ₀ n p ≤ δ n p / 16 := by
    rw [hτ₀def]
    exact (tol_bound hL2).trans (by linarith)
  have hτδ : τ₀ n p / 2 ≤ δ n p := by
    have : τ₀ n p ≤ (1 / 2 : ℝ) ^ D n p := by
      rw [hτ₀def]; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    linarith
  -- the interval sizes
  have hinv := inv_le_two_pow hδ hδD
  have hQ : 8 * (2 ^ K₁ n p : ℝ) / δ n p ^ 2 ≤ Q n p := by
    have h3 : 1 / δ n p ^ 2 ≤ ((2 : ℝ) ^ D n p) ^ 2 := by
      rw [← _root_.one_div_pow]; exact pow_le_pow_left₀ (by positivity) hinv 2
    calc 8 * (2 ^ K₁ n p : ℝ) / δ n p ^ 2 = 8 * 2 ^ K₁ n p * (1 / δ n p ^ 2) := by ring
      _ ≤ 8 * 2 ^ K₁ n p * ((2 : ℝ) ^ D n p) ^ 2 := by gcongr
      _ = (Q n p : ℝ) := by unfold Q; push_cast; ring
  have hQb : Q n p + 1 ≤ 2 ^ (K₁ n p + 2 * D n p + 4) := by
    unfold Q
    have : 1 ≤ 2 ^ (K₁ n p + 2 * D n p + 3) := Nat.one_le_two_pow
    have e : 2 ^ (K₁ n p + 2 * D n p + 4) = 2 * 2 ^ (K₁ n p + 2 * D n p + 3) := by ring
    rw [e]; omega
  have hBB : 2 * Real.pi / δ n p ≤ B n p := by
    have hpi := Real.pi_lt_d2
    have hD0 : (0 : ℝ) < 2 ^ D n p := by positivity
    calc 2 * Real.pi / δ n p = 2 * Real.pi * (1 / δ n p) := by ring
      _ ≤ 2 * Real.pi * 2 ^ D n p := by gcongr
      _ ≤ 8 * 2 ^ D n p := by nlinarith [Real.pi_pos]
      _ = (B n p : ℝ) := by unfold B; push_cast; ring
  have hBb : B n p ≤ 2 ^ (D n p + 4) := by
    unfold B; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hrec : (Q n p + 1) * (Q n p + 1) * B n p ≤ 2 ^ K₂ n p := Nat.le_pow_clog (by norm_num) _
  -- the accuracy budget
  have hhalf : ((1 : ℝ) / 2) ^ (2 * L n p) ≤ η n p :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)).trans hηb
  have hacc : ampLip 26 * ν n p + J n * (16 * ((1 / 2 : ℝ) ^ (2 * L n p) + η n p)) ≤
      (1 / 2 : ℝ) ^ (p + 1) / 8 := by
    have e : (1 / 2 : ℝ) ^ (p + 1) / 8 = 32 * ((J n : ℝ) + 1) * η n p := by
      rw [hηdef]; field_simp; ring
    rw [e]
    have hδL' : ampLip 26 * ν n p ≤ 16 * η n p := by
      have hν : ν n p = δ n p + τ₀ n p / 2 := rfl
      have := mul_le_mul_of_nonneg_left hτδ hL0
      rw [hν]; nlinarith
    exact acc_arith hη hδL' hhalf
  -- the input tolerance of the top level
  have hlamℓ : lam n p ≤ ellN n p := Nat.clog_le_of_le_pow Nat.lt_two_pow_self
  have hcnn : Nat.clog 2 (n + 1) ≤ n := Nat.clog_le_of_le_pow Nat.lt_two_pow_self
  have htol : (1 / 2 : ℝ) ^ (799 * (n + p + 1)) ≤ τ₀ n p * (1 / 16) ^ J n := by
    have e : τ₀ n p * (1 / 16 : ℝ) ^ J n = (1 / 2) ^ (D n p + 2 * lam n p + 13 + 4 * J n) := by
      rw [hτ₀def, pow_add _ (D n p + 2 * lam n p + 13) (4 * J n), pow_mul]; norm_num
    rw [e]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  -- the widths
  have hK₁b : K₁ n p ≤ n + lam n p + 6 := K1_bound rfl hN1 hL2
  have hL5 : L n p + 1 ≤ 5 * 2 ^ lam n p := by
    have : 2 ≤ 2 ^ lam n p := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ lam n p := Nat.pow_le_pow_right (by norm_num) hlam1
    omega
  have hKMb : KM n p ≤ n + 2 * lam n p + 9 := KM_le_pub_lam rfl hL1 hL5
  have hDb : D n p ≤ cL + ellN n p + 16 := by rw [hDdef]; omega
  have hK₂b : K₂ n p ≤ 2 * K₁ n p + 5 * D n p + 12 := by
    refine Nat.clog_le_of_le_pow ?_
    calc (Q n p + 1) * (Q n p + 1) * B n p ≤ 2 ^ (K₁ n p + 2 * D n p + 4) *
          2 ^ (K₁ n p + 2 * D n p + 4) * 2 ^ (D n p + 4) :=
          Nat.mul_le_mul (Nat.mul_le_mul hQb hQb) hBb
      _ = 2 ^ (2 * K₁ n p + 5 * D n p + 12) := by ring
  have hKJb : Nat.clog 2 (8 * (J n + 1) + 1) ≤ ellN n p + 11 := by
    have h1 : Nat.clog 2 (8 * (J n + 1) + 1) ≤ cJ n + 4 := by
      refine Nat.clog_le_of_le_pow ?_
      have e : 2 ^ (cJ n + 4) = 16 * 2 ^ cJ n := by ring
      rw [e]; omega
    omega
  have hwidth : K₁ n p + K₂ n p + Nat.clog 2 (8 * (J n + 1) + 1) + (n + w n p) + 3 ≤
      464500 * ((n + 1) * ellN n p * (n + Nat.clog 2 (ellN n p + 1))) := by
    show K₁ n p + K₂ n p + Nat.clog 2 (8 * (J n + 1) + 1) + (n + (4 * K₁ n p + 2 * K₂ n p + 1 +
      J n * (6 * K₁ n p + 4 * K₂ n p + 1 + KM n p * (L n p + 1)))) + 3 ≤
      464500 * ((n + 1) * ellN n p * (n + lam n p))
    rw [show (464500 : ℕ) = 150000 + 3700 * cL by rw [hcL]]
    exact width_arith hℓ1 hlam1 hJ180 hK₁b hKMb hLb hDb hK₂b hKJb
  -- the input tolerance of the top level for the dyadic evaluator (`17^8 ≤ 2^33`)
  have htol17 : (1 / 2 : ℝ) ^ (799 * (n + p + 1)) ≤ τ₀ n p * (1 / 17) ^ J n := by
    have h1 : ((1 : ℝ) / 17) ^ (184 * n) ≤ (1 / 17) ^ J n :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have h2 : ((1 : ℝ) / 2) ^ (759 * n) ≤ (1 / 17) ^ (184 * n) := by
      rw [show 759 * n = 33 * (23 * n) by ring, show 184 * n = 8 * (23 * n) by ring,
        pow_mul (1 / 2 : ℝ) 33 (23 * n), pow_mul (1 / 17 : ℝ) 8 (23 * n)]
      exact pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ (1 / 2) ^ 33)
        (by norm_num : (1 / 2 : ℝ) ^ 33 ≤ (1 / 17) ^ 8) _
    have h3 : (1 / 2 : ℝ) ^ (799 * (n + p + 1)) ≤
        (1 / 2) ^ (D n p + 2 * lam n p + 13 + 759 * n) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have e : (1 / 2 : ℝ) ^ (D n p + 2 * lam n p + 13 + 759 * n) =
        τ₀ n p * (1 / 2) ^ (759 * n) := by
      rw [pow_add, hτ₀def]
    rw [e] at h3
    exact h3.trans (mul_le_mul_of_nonneg_left (h2.trans h1) hτ₀)
  -- the modulus: `L(P - 1) ≤ L(2(N + L) - 1) < M` and `2L < 4L + 2 ≤ M`
  have hMP : L n p * (P n p - 1) < M n p := by
    have h1 : L n p * (P n p - 1) ≤ L n p * (2 * (2 ^ n + L n p) - 1) :=
      Nat.mul_le_mul_left _ (by omega)
    have h3 : 2 * L n p * (2 * (2 ^ n + L n p) - 1) = 2 * (L n p * (2 * (2 ^ n + L n p) - 1)) :=
      Nat.mul_assoc _ _ _
    have h4 := le_max_left (2 * L n p * (2 * (2 ^ n + L n p) - 1)) (4 * L n p + 1)
    omega
  have hLM : 2 * L n p < M n p := by
    have h4 := le_max_right (2 * L n p * (2 * (2 ^ n + L n p) - 1)) (4 * L n p + 1)
    omega
  exact ⟨hJ180, hd0, hd0', hDmax, hstep, hP, by omega, by omega, hMP, hL1, hLM, hη, hδ, hτ₀, hτ1,
    hτL.trans (by linarith), by linarith,
    le_trans (Nat.le_add_right _ _) hK₁le,
    by have : 2 ^ n ≤ 2 * (L n p + 1) * 2 ^ n := Nat.le_mul_of_pos_left _ (by omega); omega,
    hrec, le_rfl, hQ, hBB, hacc, htol, hwidth, hδD, hδη, hη1, hL2, hτL, htol17⟩

end Prm


section Main

/-- **Equal-register synthesis for any evaluator meeting the tolerances**. For every `n` and `p`
there is one oracle circuit `C` (fixed gates, at most `4680 n + 106` Boolean queries, register and
addresses in `464500 (n + 1) ℓ (n + ⌈log₂(ℓ + 1)⌉)` bits), a splitting of its register into the
data register and a workspace with clean state `w₀`, and a map `F` from evaluator outputs to
Boolean oracles, such that for **every** unitary `U` on `n` qubits and **every** evaluator output
`o` that meets the tolerances `Prm.GoodTop n p U o` (at every stage, for the exact matrices along
the permutations that the evaluator chose: the contraction test, records within `η/8`, and at the
terminal records within `ν`), the channel of `C[F o]` is within diamond norm `2^{-p}` of
`ρ ↦ U ρ U†`. The circuit and `F` do not depend on how the output was computed. -/
theorem oracle_synthesis_good (n p : ℕ) :
    ∃ (A Wk : Type) (_ : Fintype A) (_ : DecidableEq A) (_ : Fintype Wk) (_ : DecidableEq Wk)
      (w₀ : Wk) (eR : (A × ZMod 2) × Unit ≃ Fin (2 ^ n) × Wk) (C : OCirc A Unit)
      (F : Prm.Tree n p → A → ZMod 2),
      C.IsUnitary ∧ C.queries ≤ 4680 * n + 106 ∧
      Fintype.card ((A × ZMod 2) × Unit) ≤
        2 ^ (464500 * ((n + 1) * ellN n p * (n + Nat.clog 2 (ellN n p + 1)))) ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ, ∀ o : Prm.Tree n p,
        Prm.GoodTop n p (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) o →
        Channels.HasDiscardedWorkspaceError
          ((C.eval (F o)).submatrix eR.symm eR.symm * basisEmb fun u => (u, w₀))
          (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ((1 / 2 : ℝ) ^ p) := by
  have h := Prm.ok n p
  have hν : 0 ≤ Prm.ν n p := by
    show 0 ≤ Prm.δ n p + Prm.τ₀ n p / 2
    linarith [h.hδ, h.hτ₀]
  have hchain := levelSpecG_chain (J := Prm.J n) (L := Prm.L n p) (K₁ := Prm.K₁ n p)
    (K₂ := Prm.K₂ n p) (d₀ := Prm.d₀ n) (s := Prm.s n) h.hd0 h.hd0' (Nmax := 2 ^ n) h.hDmax
    (P := Prm.P n p) (M := Prm.M n p) (Q := Prm.Q n p) (B := Prm.B n p) (KM := Prm.KM n p) h.hP
    h.hNP h.hLP h.hM h.hL1 h.hLM h.hη hν h.hK h.hK' h.hrec h.hMK h.hδ
    (by have := h.hδτ; have : 0 ≤ 2 * ((Prm.L n p : ℝ) + 1) ^ 2 * Prm.τ₀ n p :=
      mul_nonneg (by positivity) h.hτ₀; linarith) h.hQ h.hBB (Prm.J n) le_rfl
  have hle : (1 / 2 : ℝ) ^ (p + 1) / 8 ≤ (1 / 2 : ℝ) ^ p / 4 := by
    rw [pow_succ]
    have : (0 : ℝ) ≤ (1 / 2) ^ p := by positivity
    nlinarith
  have hJ' := (hchain.mono (h.hacc.trans hle) le_rfl).reindex (Prm.topEquiv n).symm
  have : NeZero (2 ^ n) := ⟨by positivity⟩
  obtain ⟨A, Wk, iA, jA, iW, jW, w₀, eR, C, F, hCU, hCq, hCw, hC⟩ := top_of_levelSpecG hJ'
  rw [Nat.clog_pow 2 n (by norm_num)] at hCw
  have hreg : Fintype.card ((A × ZMod 2) × Unit) ≤
      2 ^ (464500 * ((n + 1) * ellN n p * (n + Nat.clog 2 (ellN n p + 1)))) :=
    hCw.trans (Nat.pow_le_pow_right (by norm_num) (by have := h.hwidth; unfold Prm.w at this; omega))
  refine ⟨A, Wk, iA, jA, iW, jW, w₀, eR, C, F, hCU, by have := h.hJ; omega, hreg,
    fun U o ho => ?_⟩
  have hf := hC U o ho
  have e : 4 * ((1 / 2 : ℝ) ^ p / 4) = (1 / 2 : ℝ) ^ p := by ring
  rw [e] at hf
  exact hf

/-- **The evaluator of `oracle_synthesis` meets the tolerances**: for a unitary `U` on `n` qubits
and a supplied matrix `U'` with entries within `2^{-800(n+p+1)}` of those of `U`, the output of
exact arithmetic on `U'` (the robust row choice, the computed feedback targets and the records of
Corollary D.2) is good for `U`. -/
theorem exEval_goodTop (n p : ℕ) (U : unitaryGroup (Fin (2 ^ n)) ℂ)
    (U' : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (hU' : ∀ i j, ‖U' i j - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
      (1 / 2 : ℝ) ^ (800 * (n + p + 1))) :
    Prm.GoodTop n p (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (Prm.exEval n p U') := by
  have h := Prm.ok n p
  have hnorm : ‖U' - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
      (1 / 2 : ℝ) ^ (799 * (n + p + 1)) :=
    entry_tol fun i j => by rw [Matrix.sub_apply]; exact hU' i j
  have hnorm' : ‖Prm.toTop n U' - Prm.toTop n (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
      Prm.τ₀ n p * (1 / 16) ^ Prm.J n :=
    ((norm_submatrix_le (U' - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ))
      (Prm.topEquiv n).injective (Prm.topEquiv n).injective).trans hnorm).trans h.htol
  have hUt : Prm.toTop n (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ∈ unitaryGroup _ ℂ :=
    WCirc.submatrix_equiv_mem_unitaryGroup U.2 _
  exact exTree_good (M := Prm.M n p) (L := Prm.L n p) (Prm.P n p) (Prm.Q n p) (Prm.B n p)
    (K₁ := Prm.K₁ n p) h.hd0 h.hstep h.hδ h.hτ₀ h.hτ1 h.hτ3 h.hδτ
    (fun i hi => (Nat.mul_le_mul_left _ (h.hDmax i hi)).trans h.hK)
    (fun i hi => (Nat.add_le_add_right (h.hDmax i hi) _).trans h.hK') h.hQ h.hBB (Prm.J n) le_rfl
    _ hUt _ hnorm'

/-- **Equal-register synthesis through the evaluator interface**: the circuit of `oracle_synthesis_good` with the
oracle `F (exEval U')` of the exact evaluator works for every unitary `U` and every supplied `U'`
with entries within `2^{-800(n+p+1)}`. -/
theorem oracle_synthesis_exEval (n p : ℕ) :
    ∃ (A Wk : Type) (_ : Fintype A) (_ : DecidableEq A) (_ : Fintype Wk) (_ : DecidableEq Wk)
      (w₀ : Wk) (eR : (A × ZMod 2) × Unit ≃ Fin (2 ^ n) × Wk) (C : OCirc A Unit)
      (F : Prm.Tree n p → A → ZMod 2),
      C.IsUnitary ∧ C.queries ≤ 4680 * n + 106 ∧
      Fintype.card ((A × ZMod 2) × Unit) ≤
        2 ^ (464500 * ((n + 1) * ellN n p * (n + Nat.clog 2 (ellN n p + 1)))) ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ, ∀ U' : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ,
        (∀ i j, ‖U' i j - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
          (1 / 2 : ℝ) ^ (800 * (n + p + 1))) →
        Channels.HasDiscardedWorkspaceError
          ((C.eval (F (Prm.exEval n p U'))).submatrix eR.symm eR.symm *
            basisEmb fun u => (u, w₀))
          (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ((1 / 2 : ℝ) ^ p) := by
  obtain ⟨A, Wk, iA, jA, iW, jW, w₀, eR, C, F, hCU, hCq, hCw, hC⟩ := oracle_synthesis_good n p
  exact ⟨A, Wk, iA, jA, iW, jW, w₀, eR, C, F, hCU, hCq, hCw, fun U U' hU' =>
    hC U _ (exEval_goodTop n p U U' hU')⟩

end Main

end LinearQuerySynthesis

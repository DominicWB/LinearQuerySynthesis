import LinearQuerySynthesis.Consistency.UniformQGen.W3j.U6Gen

/-!
# Clause transfer, polynomial circuit sizes, and output bit-width bounds

* **`goodA2_oE_of`**: the generator output `oE n p` satisfies `GoodA2` once the explicit chain
  satisfies `ClausesA2` (`osE_clauses`).
* **`sizes_le_of`**: any circuit satisfying the Theorem A.2 clauses has polynomial wire and gate
  counts in `m = n + p + 1` (`≤ 2^44 m³` wires, `≤ 2^46 m³` three-call wires, `≤ 2^62 m³` and
  `≤ 2^64 m³` operations).
* **`code_lt_of_good`**: for every output satisfying `GoodA2`, every emitted integer lies strictly
  below `2^66 m³ < 2 ^ wQ n p`.
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 400000

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

open Matrix SLC Elem PrepX PrepG PrepGW CoefG Bin WireA Elem.GenQ Gen

/-! ### The clauses -/

/-- **The value of the generator has every clause of Theorem A.2**, given the clauses of the
explicit chain. -/
theorem goodA2_oE_of (n p : ℕ) (hc : ClausesE n p) : GoodA2 n p (oE n p) := by
  unfold GoodA2
  refine ⟨WL n p (Prm.J n), AW n p, inferInstance, inferInstance, inferInstance, inferInstance,
    osE n p, selE n p, dWE n p, awE n p, eRE n p, num, num_injective, ?_, ?_, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, hc⟩
  · intro x
    show num x < Fintype.card (XTop n p)
    rw [Enum.card_eq]
    exact num_lt x
  · intro x
    show num x < Fintype.card (CTop n p)
    rw [Enum.card_eq]
    exact num_lt x

/-! ### Polynomial sizes from the clauses -/

theorem length_eq_gates_looks {T : Type*} {K : ℕ} {W : Type*} :
    ∀ l : List (EOp T K W), l.length = EOps.gates l + EOps.looks l
  | [] => rfl
  | .g _ :: l => by
    simp only [List.length_cons, EOps.gates, EOps.looks, length_eq_gates_looks l]; omega
  | .look _ _ :: l => by
    simp only [List.length_cons, EOps.gates, EOps.looks, length_eq_gates_looks l]; omega

/-- `B = (J + 1)((n + 1) L + n + p + 1) ≤ 3420 m³` and `R = r ⌈log₂(L + 1)⌉ ≤ 2286 m²`
(`m = n + p + 1`), and the parameter bounds behind them. -/
theorem params_le (n p : ℕ) :
    Prm.J n + 1 ≤ 180 * (n + p + 1) ∧ Prm.L n p ≤ 18 * (n + p + 1) ∧
    rCh n p ≤ 127 * (n + p + 1) ∧
    (Prm.J n + 1) * ((n + 1) * Prm.L n p + (n + p + 1)) ≤ 3420 * (n + p + 1) ^ 3 ∧
    rCh n p * Nat.clog 2 (Prm.L n p + 1) ≤ 2286 * (n + p + 1) ^ 2 := by
  obtain ⟨m, hm⟩ : ∃ m, n + p + 1 = m := ⟨_, rfl⟩
  have hm1 : 1 ≤ m := by omega
  have hJ1 : Prm.J n + 1 ≤ 180 * m := by have := Prm.J_le n; omega
  have hcl : Nat.clog 2 (n + 1) ≤ n :=
    Nat.clog_le_of_le_pow (by have := Nat.lt_two_pow_self (n := n); omega)
  have hcJ : Prm.cJ n ≤ 8 + Nat.clog 2 (n + 1) := by
    unfold Prm.cJ
    apply Nat.clog_le_of_le_pow
    have h1 : n + 1 ≤ 2 ^ Nat.clog 2 (n + 1) := Nat.le_pow_clog (by norm_num) _
    rw [pow_add]
    have := Prm.J_le n
    omega
  have hL : Prm.L n p ≤ 18 * m := by
    unfold Prm.L
    have : (p + 10 + Prm.cJ n) / 2 ≤ p + 10 + Prm.cJ n := Nat.div_le_self _ _
    omega
  have hr : rCh n p ≤ 127 * m := by have := rCh_le n p; omega
  have hB : (Prm.J n + 1) * ((n + 1) * Prm.L n p + (n + p + 1)) ≤ 3420 * m ^ 3 := by
    have h1 : (n + 1) * Prm.L n p ≤ m * (18 * m) := Nat.mul_le_mul (by omega) hL
    have e1 : m * (18 * m) = 18 * m ^ 2 := by ring
    have hmm : m ≤ m ^ 2 := Nat.le_self_pow two_ne_zero m
    have h2 : (n + 1) * Prm.L n p + (n + p + 1) ≤ 19 * m ^ 2 := by omega
    have h3 := Nat.mul_le_mul hJ1 h2
    have e2 : 180 * m * (19 * m ^ 2) = 3420 * m ^ 3 := by ring
    omega
  have hR : rCh n p * Nat.clog 2 (Prm.L n p + 1) ≤ 2286 * m ^ 2 := by
    have h2 : Nat.clog 2 (Prm.L n p + 1) ≤ 18 * m :=
      (Nat.clog_le_of_le_pow (by have := Nat.lt_two_pow_self (n := Prm.L n p); omega)).trans hL
    have h3 := Nat.mul_le_mul hr h2
    have e : 127 * m * (18 * m) = 2286 * m ^ 2 := by ring
    omega
  subst hm
  exact ⟨hJ1, hL, hr, hB, hR⟩

/--
 **The sizes of every circuit with the clauses of Theorem A.2 are polynomial** (the arithmetic of
`thm_main_elementary`), for all wire types `W`, `A` and all `os`, `sel`, `dW`, `aw`, `eR`.
-/
theorem sizes_le_of {n p : ℕ} {W A : Type} [Fintype W] [DecidableEq W] [Fintype A] [DecidableEq A]
    {os : List (EOp Unit 1 (CW W (OW.KM n p (rCh n p)) A))}
    {sel : (Fin (OW.KM n p (rCh n p)) → ZMod 2) × (St A × St W) →
      Fin (OW.width n p (rCh n p)) → ZMod 2}
    {dW : Fin n ↪ CW W (OW.KM n p (rCh n p)) A}
    {aw : Fin (OW.width n p (rCh n p)) ↪ CW W (OW.KM n p (rCh n p)) A}
    {eR : RIn dW ≃ Fin (rk dW)} (hc : ClausesA2 n p W A os sel dW aw eR) :
    Fintype.card (CW W (OW.KM n p (rCh n p)) A) ≤ 2 ^ 44 * (n + p + 1) ^ 3 ∧
    Fintype.card (CW W (OW.KM n p (rCh n p)) A ⊕ Sc dW) ≤ 2 ^ 46 * (n + p + 1) ^ 3 ∧
    os.length ≤ 2 ^ 62 * (n + p + 1) ^ 3 ∧
    (amp3OpsP dW eR os).length ≤ 2 ^ 64 * (n + p + 1) ^ 3 := by
  obtain ⟨-, hlk, hg, hq, -, hlk3, hg3, hq3, -⟩ := hc
  obtain ⟨-, -, -, hB, hR⟩ := params_le n p
  rw [length_eq_gates_looks, length_eq_gates_looks]
  obtain ⟨B, hBe⟩ : ∃ B, (Prm.J n + 1) * ((n + 1) * Prm.L n p + (n + p + 1)) = B := ⟨_, rfl⟩
  obtain ⟨R, hRe⟩ : ∃ R, rCh n p * Nat.clog 2 (Prm.L n p + 1) = R := ⟨_, rfl⟩
  rw [hBe] at hB hg hq hg3 hq3
  rw [hRe] at hR hg hg3
  obtain ⟨m, hm⟩ : ∃ m, n + p + 1 = m := ⟨_, rfl⟩
  have hm1 : 1 ≤ m := by omega
  have hmm : m ≤ m ^ 2 := Nat.le_self_pow two_ne_zero m
  have hm23 : m ^ 2 ≤ m ^ 3 := Nat.pow_le_pow_right hm1 (by norm_num)
  rw [hm] at hB hR
  obtain ⟨M2, hM2⟩ : ∃ M2, m ^ 2 = M2 := ⟨_, rfl⟩
  obtain ⟨M3, hM3⟩ : ∃ M3, m ^ 3 = M3 := ⟨_, rfl⟩
  rw [hM2] at hR hm23 hmm
  rw [hM3] at hB hm23
  have e32 : (2 : ℕ) ^ 32 = 4294967296 := by norm_num
  have e34 : (2 : ℕ) ^ 34 = 17179869184 := by norm_num
  have e44 : (2 : ℕ) ^ 44 = 17592186044416 := by norm_num
  have e46 : (2 : ℕ) ^ 46 = 70368744177664 := by norm_num
  have e50 : (2 : ℕ) ^ 50 = 1125899906842624 := by norm_num
  have e52 : (2 : ℕ) ^ 52 = 4503599627370496 := by norm_num
  have e62 : (2 : ℕ) ^ 62 = 4611686018427387904 := by norm_num
  have e64 : (2 : ℕ) ^ 64 = 18446744073709551616 := by norm_num
  rw [e32] at hq
  rw [e34] at hq3
  rw [e50] at hg
  rw [e52] at hg3
  rw [hm, hM3, e44, e46, e62, e64]
  refine ⟨by omega, by omega, by omega, by omega⟩

/-- `2^66 m³ < 2^(128 m)` for `m ≥ 1`. -/
theorem big_lt (m : ℕ) (hm : 1 ≤ m) : 2 ^ 66 * m ^ 3 < 2 ^ (128 * m) := by
  have h1 : m ^ 3 < (2 ^ m) ^ 3 := Nat.pow_lt_pow_left (Nat.lt_two_pow_self) (by norm_num)
  have h2 : (2 ^ m) ^ 3 = 2 ^ (3 * m) := by rw [← pow_mul, mul_comm]
  have h3 : 2 ^ 66 * 2 ^ (3 * m) = 2 ^ (66 + 3 * m) := (pow_add 2 66 (3 * m)).symm
  have h4 : 2 ^ (66 + 3 * m) ≤ 2 ^ (128 * m) := Nat.pow_le_pow_right (by norm_num) (by omega)
  calc 2 ^ 66 * m ^ 3 < 2 ^ 66 * 2 ^ (3 * m) := by
        rw [← h2]; exact Nat.mul_lt_mul_of_pos_left h1 (by positivity)
    _ ≤ 2 ^ (128 * m) := by rw [h3]; exact h4

/-! ### The written numbers fit in `wQ n p` bits -/

theorem code_num_mem {W : Type*} (ν : W → ℕ) (o : EOp Unit 1 W) (x : ℕ)
    (hx : x ∈ NOp.code (EOp.num ν o)) : x ≤ 4 ∨ ∃ w, x = ν w := by
  cases o with
  | g e =>
    cases e with
    | H i =>
      simp only [EOp.num, EG.map, NOp.code, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with h | h
      · left; omega
      · right; exact ⟨i, h⟩
    | T i =>
      simp only [EOp.num, EG.map, NOp.code, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with h | h
      · left; omega
      · right; exact ⟨i, h⟩
    | Tdg i =>
      simp only [EOp.num, EG.map, NOp.code, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with h | h
      · left; omega
      · right; exact ⟨i, h⟩
    | CNOT c t =>
      simp only [EOp.num, EG.map, NOp.code, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with h | h | h
      · left; omega
      · right; exact ⟨c, h⟩
      · right; exact ⟨t, h⟩
  | look t tgt =>
    simp only [EOp.num, NOp.code, List.mem_cons, List.length_ofFn, List.mem_ofFn] at hx
    rcases hx with h | h | ⟨i, h⟩
    · left; omega
    · left; omega
    · right; exact ⟨tgt i, h.symm⟩

theorem code_num_length {W : Type*} (ν : W → ℕ) (o : EOp Unit 1 W) :
    (NOp.code (EOp.num ν o)).length ≤ 3 := by
  cases o with
  | g e => cases e <;> simp [EOp.num, EG.map, NOp.code]
  | look t tgt => simp [EOp.num, NOp.code]

theorem flatMap_code_length {W : Type*} (ν : W → ℕ) :
    ∀ l : List (EOp Unit 1 W), ((l.map (EOp.num ν)).flatMap NOp.code).length ≤ 3 * l.length
  | [] => by simp
  | o :: l => by
    simp only [List.map_cons, List.flatMap_cons, List.length_append, List.length_cons]
    have := code_num_length ν o
    have := flatMap_code_length ν l
    omega

theorem flatMap_code_mem {W : Type*} (ν : W → ℕ) (l : List (EOp Unit 1 W)) (x : ℕ)
    (hx : x ∈ (l.map (EOp.num ν)).flatMap NOp.code) : x ≤ 4 ∨ ∃ w, x = ν w := by
  rw [List.mem_flatMap] at hx
  obtain ⟨a, ha, hxa⟩ := hx
  rw [List.mem_map] at ha
  obtain ⟨o, -, rfl⟩ := ha
  exact code_num_mem ν o x hxa

/-- **Every number written for an output with the clauses of Theorem A.2 is below `2^66 m³`**
(`m = n + p + 1`), for EVERY output `o` with `GoodA2 n p o`. -/
theorem code_lt_of_good' (n p : ℕ) (o : QOut) (h : GoodA2 n p o) :
    ∀ x ∈ o.code, x < 2 ^ 66 * (n + p + 1) ^ 3 := by
  obtain ⟨W, A, _, _, _, _, os, sel, dW, aw, eR, ν, -, hν3, -, hw, hw3, hops, hops3, hd, ha, hr,
    hc⟩ := h
  obtain ⟨hq, hq3, hos, hos3⟩ := sizes_le_of hc
  have hm1 : 1 ≤ (n + p + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
  have hn : n ≤ (n + p + 1) ^ 3 :=
    (show n ≤ n + p + 1 by omega).trans (Nat.le_self_pow (by norm_num) _)
  have haw : OW.width n p (rCh n p) ≤ Fintype.card (CW W (OW.KM n p (rCh n p)) A) := by
    have := Fintype.card_le_of_embedding aw
    simpa only [Fintype.card_fin] using this
  obtain ⟨M, hM⟩ : ∃ M, (n + p + 1) ^ 3 = M := ⟨_, rfl⟩
  rw [hM] at hq hq3 hos hos3 hm1 hn ⊢
  have e44 : (2 : ℕ) ^ 44 = 17592186044416 := by norm_num
  have e46 : (2 : ℕ) ^ 46 = 70368744177664 := by norm_num
  have e62 : (2 : ℕ) ^ 62 = 4611686018427387904 := by norm_num
  have e64 : (2 : ℕ) ^ 64 = 18446744073709551616 := by norm_num
  have e66 : (2 : ℕ) ^ 66 = 73786976294838206464 := by norm_num
  rw [e44] at hq
  rw [e46] at hq3
  rw [e62] at hos
  rw [e64] at hos3
  rw [e66]
  have hν : ∀ w, ν w < 70368744177664 * M := fun w => by have := hν3 w; omega
  intro x hx
  simp only [QOut.code, codeL, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with ((((hx | hx | hx) | hx | hx) | hx | hx) | hx | hx) | hx | hx
  · omega
  · omega
  · rw [hx, hr]; exact (hν _).trans_le (by omega)
  · rw [hx, hd, List.length_ofFn]; omega
  · rw [hd, List.mem_ofFn] at hx
    obtain ⟨j, rfl⟩ := hx
    exact (hν _).trans_le (by omega)
  · rw [hx, ha, List.length_ofFn]; omega
  · rw [ha, List.mem_ofFn] at hx
    obtain ⟨j, rfl⟩ := hx
    exact (hν _).trans_le (by omega)
  · rw [hx, hops]
    have := flatMap_code_length (ν ∘ Sum.inl) os
    omega
  · rw [hops] at hx
    rcases flatMap_code_mem _ os x hx with h4 | ⟨w, rfl⟩
    · omega
    · exact (hν _).trans_le (by omega)
  · rw [hx, hops3]
    have := flatMap_code_length ν (amp3OpsP dW eR os)
    omega
  · rw [hops3] at hx
    rcases flatMap_code_mem _ _ x hx with h4 | ⟨w, rfl⟩
    · omega
    · exact (hν _).trans_le (by omega)

/-- **Every number written for an output with `GoodA2` fits in `wQ n p` bits.** -/
theorem code_lt_of_good (n p : ℕ) (o : QOut) (h : GoodA2 n p o) :
    ∀ x ∈ o.code, x < 2 ^ wQ n p := fun x hx =>
  (code_lt_of_good' n p o h x hx).trans (big_lt (n + p + 1) (by omega))

end GenA2

end RS

end Refined

end LinearQuerySynthesis


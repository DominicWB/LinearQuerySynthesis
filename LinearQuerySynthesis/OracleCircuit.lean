/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.WordQuery
import LinearQuerySynthesis.ChildPort
import LinearQuerySynthesis.IntervalLookup
import LinearQuerySynthesis.TerminalBlock

/-!
# Oracle circuits, lookups and the structural query count (Model)

A first step towards the query theorem for one recursively constructed circuit.

* `OCirc A R`: circuits on the register `(A × ZMod 2) × R` built from fixed (oracle-independent)
  gates, Boolean queries `O_f|a, b⟩ = |a, b ⊕ f(a)⟩` on the address buffer `A` and the response
  qubit, and composition. `OCirc.eval f` is the semantics for the oracle `f`, `OCirc.queries` the
  number of query gates (a syntactic count, independent of `f` and of the gates), `OCirc.adj` the
  reversed circuit. `eval_adj`, `eval_mem_unitaryGroup`, `queries_adj`.
* `bitOracle_eq_permMat`: `O_f` is a permutation matrix and an involution.
* **`lookup_gadget`** (word lookup): Hadamards on the mask, the response turned to
  `|−⟩`, one query of `f(y, x) = g(x)·y`, and the inverses give `|y, x⟩|0⟩ ↦ |y ⊕ g(x), x⟩|0⟩`
  exactly, with the response returned clean. `queries_lookupC`: one query.
* **`eval_liftHist`**: a circuit whose oracle addresses carry the inherited
  history `γ` and whose gates are the same for every `γ` is one circuit, with the same number of
  queries (`queries_liftHist`), whose semantics is the direct sum over `γ` of the circuits with
  the history-restricted oracles `f(γ, ·)`. The coherent operation over all phase histories calls the
  child once.
* `EncoderGates.eval_amp`: the amplified encoder circuit is `oaaRound` of the unamplified one;
  `StageGates.eval_circ`: the semantics of a stage. **`stage_circuit_bound`**: `stage_bound` for
  the stage circuit itself, with the encoder, child and permutation hypotheses stated for the
  semantics of its sub-circuits. `TermGates.eval_circ`, **`terminal_circuit_bound`**: the same for
  the terminal circuit.
* **`queries_recCircuit`**: for the gate arrangement of Appendix E — two lookups per
  interval preparation (Lemma D.1), two preparations per unamplified encoder, three appearances per
  amplified encoder, two lookups for the permutation, and `2q + 1` appearances of a two-lookup
  terminal preparation — the recursive circuit with `J` stages makes exactly `26J + 106` queries at
  `q = 26`, whatever the gates and the oracle.

The gates of `C_{n,p}`, the tagged oracle `f_U` and the proof that `eval f_U C_{n,p}` implements `U`
are not in this file: they are built on the word-lookup circuits of `WordCircuit.lean` (compiled to
`OCirc` by `compile`) and assembled in `Construction.lean` and `MainTheorem.lean`
(`oracle_synthesis`).
-/

open scoped Matrix Matrix.Norms.L2Operator

namespace LinearQuerySynthesis

open Matrix

section BitOracle

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem zmod2_add_add_self (a c : ZMod 2) : a + c + c = a := by revert a c; decide

/-- The permutation `(u, b) ↦ (u, b + f(u))` of the bit oracle; it is an involution. -/
def oracleEquiv (f : ι → ZMod 2) : Equiv.Perm (ι × ZMod 2) where
  toFun p := (p.1, p.2 + f p.1)
  invFun p := (p.1, p.2 + f p.1)
  left_inv p := by simp [zmod2_add_add_self]
  right_inv p := by simp [zmod2_add_add_self]

theorem bitOracle_eq_permMat (f : ι → ZMod 2) : bitOracle f = permMat (oracleEquiv f) := by
  ext p q
  simp [bitOracle, permMat, oracleEquiv, Prod.ext_iff]

theorem oracleEquiv_inv (f : ι → ZMod 2) : (oracleEquiv f)⁻¹ = oracleEquiv f :=
  Equiv.ext fun _ => rfl

theorem bitOracle_conjTranspose (f : ι → ZMod 2) : (bitOracle f)ᴴ = bitOracle f := by
  rw [bitOracle_eq_permMat, permMat_conjTranspose, oracleEquiv_inv]

theorem bitOracle_mem_unitaryGroup (f : ι → ZMod 2) : bitOracle f ∈ unitaryGroup _ ℂ := by
  rw [bitOracle_eq_permMat]; exact permMat_mem_unitaryGroup _

end BitOracle

section LiftR

variable {G R : Type*} [Fintype G] [Fintype R] [DecidableEq G] [DecidableEq R]

theorem liftR_mul (A B : Matrix G G ℂ) :
    (liftR A : Matrix (G × R) (G × R) ℂ) * liftR B = liftR (A * B) := by
  ext p q
  simp only [liftR, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type]
  by_cases h : p.2 = q.2
  · rw [ite_eq_left h]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Finset.sum_eq_single p.2]
    · simp [h]
    · intro ρ _ hρ; simp [Ne.symm hρ]
    · simp
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun g _ => Finset.sum_eq_zero fun ρ _ => ?_
    by_cases h1 : p.2 = ρ
    · subst h1; simp [h]
    · simp [h1]

theorem liftR_one : (liftR (1 : Matrix G G ℂ) : Matrix (G × R) (G × R) ℂ) = 1 := by
  ext p q
  by_cases h1 : p.1 = q.1 <;> by_cases h2 : p.2 = q.2 <;>
    simp [liftR, Matrix.one_apply, Prod.ext_iff, h1, h2]

theorem liftR_mem_unitaryGroup {F : Matrix G G ℂ} (hF : F ∈ unitaryGroup G ℂ) :
    (liftR F : Matrix (G × R) (G × R) ℂ) ∈ unitaryGroup _ ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, liftR_conjTranspose, liftR_mul,
    ← star_eq_conjTranspose, mem_unitaryGroup_iff.1 hF, liftR_one]

end LiftR

/-- Oracle circuits on the register `(A × ZMod 2) × R`: fixed gates (independent of the oracle),
Boolean queries on the address buffer `A` and the response qubit, and composition. -/
inductive OCirc (A R : Type*) where
  | gate : Matrix ((A × ZMod 2) × R) ((A × ZMod 2) × R) ℂ → OCirc A R
  | query : OCirc A R
  | seq : OCirc A R → OCirc A R → OCirc A R

namespace OCirc

variable {A R : Type*} [Fintype A] [DecidableEq A] [Fintype R] [DecidableEq R]

/-- The semantics for the oracle `f`; `seq c₁ c₂` applies `c₁` first. -/
noncomputable def eval (f : A → ZMod 2) :
    OCirc A R → Matrix ((A × ZMod 2) × R) ((A × ZMod 2) × R) ℂ
  | gate G => G
  | query => liftR (bitOracle f)
  | seq c₁ c₂ => eval f c₂ * eval f c₁

/-- The number of Boolean queries: a syntactic count, independent of the oracle and the gates. -/
def queries : OCirc A R → ℕ
  | gate _ => 0
  | query => 1
  | seq c₁ c₂ => queries c₁ + queries c₂

/-- The reversed circuit: adjoint gates in reverse order; a query is its own inverse. -/
def adj : OCirc A R → OCirc A R
  | gate G => gate Gᴴ
  | query => query
  | seq c₁ c₂ => seq (adj c₂) (adj c₁)

/-- All fixed gates are unitary. -/
def IsUnitary : OCirc A R → Prop
  | gate G => G ∈ unitaryGroup _ ℂ
  | query => True
  | seq c₁ c₂ => IsUnitary c₁ ∧ IsUnitary c₂

@[simp] theorem queries_gate (G : Matrix ((A × ZMod 2) × R) ((A × ZMod 2) × R) ℂ) :
    (gate G : OCirc A R).queries = 0 := rfl

@[simp] theorem queries_query : (query : OCirc A R).queries = 1 := rfl

@[simp] theorem queries_seq (c₁ c₂ : OCirc A R) : (seq c₁ c₂).queries = c₁.queries + c₂.queries :=
  rfl

@[simp] theorem queries_adj (c : OCirc A R) : (adj c).queries = c.queries := by
  induction c with
  | gate G => rfl
  | query => rfl
  | seq c₁ c₂ ih₁ ih₂ => simp only [adj, queries_seq, ih₁, ih₂]; ring

theorem eval_adj (f : A → ZMod 2) (c : OCirc A R) : eval f (adj c) = (eval f c)ᴴ := by
  induction c with
  | gate G => rfl
  | query => simp only [adj, eval, liftR_conjTranspose, bitOracle_conjTranspose]
  | seq c₁ c₂ ih₁ ih₂ => simp only [adj, eval, ih₁, ih₂, conjTranspose_mul]

theorem eval_mem_unitaryGroup (f : A → ZMod 2) {c : OCirc A R} (hc : c.IsUnitary) :
    eval f c ∈ unitaryGroup _ ℂ := by
  induction c with
  | gate G => exact hc
  | query => exact liftR_mem_unitaryGroup (bitOracle_mem_unitaryGroup f)
  | seq c₁ c₂ ih₁ ih₂ => exact Submonoid.mul_mem _ (ih₂ hc.2) (ih₁ hc.1)

theorem isUnitary_adj {c : OCirc A R} (hc : c.IsUnitary) : (adj c).IsUnitary := by
  induction c with
  | gate G =>
    show Gᴴ ∈ unitaryGroup _ ℂ
    rw [← star_eq_conjTranspose]; exact Unitary.star_mem hc
  | query => trivial
  | seq c₁ c₂ ih₁ ih₂ => exact ⟨ih₂ hc.2, ih₁ hc.1⟩

end OCirc

section Lookup

variable {k : ℕ} {X : Type*} [Fintype X] [DecidableEq X]

/-- The response preparation `H X`: `|0⟩ ↦ |−⟩`, `|1⟩ ↦ |+⟩`. -/
noncomputable def minusPrep : Matrix (ZMod 2) (ZMod 2) ℂ :=
  Matrix.of fun b b' => ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * sgn (b * (b' + 1))

/-- The clean-response embedding `|a⟩ ↦ |a⟩|0⟩`. -/
abbrev respZero (A : Type*) [Fintype A] [DecidableEq A] : Matrix (A × ZMod 2) A ℂ :=
  withZero (1 : Matrix A A ℂ) 0

/-- The word function of a lookup: `f(y, x) = g(x)·y`. -/
def wordFn (g : X → Fin k → ZMod 2) (a : (Fin k → ZMod 2) × X) : ZMod 2 := dot (g a.2) a.1

/-- The fixed gates around a lookup: Hadamards on the mask and the response preparation. -/
noncomputable def lookupIn : Matrix (((Fin k → ZMod 2) × X) × ZMod 2)
    (((Fin k → ZMod 2) × X) × ZMod 2) ℂ :=
  liftR (blockDiagonal fun _ : X => hadamard k) * ctrl fun _ : (Fin k → ZMod 2) × X => minusPrep

noncomputable def lookupOut : Matrix (((Fin k → ZMod 2) × X) × ZMod 2)
    (((Fin k → ZMod 2) × X) × ZMod 2) ℂ :=
  (ctrl fun _ : (Fin k → ZMod 2) × X => minusPrepᴴ) * liftR (blockDiagonal fun _ : X => hadamard k)

theorem star_sgn (a : ZMod 2) : star (sgn a) = sgn a := by
  unfold sgn; split_ifs <;> simp

theorem star_invSqrtTwo : star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
  rw [Complex.star_def, map_inv₀, Complex.conj_ofReal]

theorem invSqrtTwo_mul_self :
    ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num

theorem minusPrep_conjTranspose_mul : minusPrepᴴ * minusPrep = 1 := by
  ext b b'
  simp only [Matrix.mul_apply, conjTranspose_apply, minusPrep, Matrix.of_apply, Matrix.one_apply]
  have key : ∀ t b b' : ZMod 2, t * (b + 1) + t * (b' + 1) = (b + b') * t := by decide
  have hb : (b + b' = 0) ↔ (b = b') := by revert b b'; decide
  have e : ∀ t : ZMod 2, star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * sgn (t * (b + 1))) *
      (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * sgn (t * (b' + 1))) = (2 : ℂ)⁻¹ * sgn ((b + b') * t) := by
    intro t
    rw [star_mul', star_invSqrtTwo, star_sgn, ← key t b b', sgn_add, ← invSqrtTwo_mul_self]
    ring
  simp only [e, ← Finset.mul_sum, sum_sgn_mul, hb]
  split_ifs <;> norm_num

theorem minusPrep_apply_zero (b : ZMod 2) :
    minusPrep b 0 = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * sgn b := by
  simp [minusPrep]

section Gadget

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- The minus-response embedding `|a⟩ ↦ |a⟩|−⟩`. -/
noncomputable def minusEmb (A : Type*) [Fintype A] [DecidableEq A] : Matrix (A × ZMod 2) A ℂ :=
  Matrix.of fun p a => if p.1 = a then minusPrep p.2 0 else 0

theorem ctrl_minusPrep_mul_respZero :
    (ctrl fun _ : A => minusPrep) * respZero A = minusEmb A := by
  ext p a
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [ctrl, withZero, minusEmb, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single p.1]
  · rw [Finset.sum_eq_single 0]
    · by_cases h : p.1 = a <;> simp [h]
    · intro b _ hb; simp [hb]
    · simp
  · intro a' _ ha; simp [Ne.symm ha]
  · simp

theorem ctrl_minusPrep_conjTranspose_mul_minusEmb :
    (ctrl fun _ : A => minusPrepᴴ) * minusEmb A = respZero A := by
  rw [← ctrl_minusPrep_mul_respZero, ← Matrix.mul_assoc, ctrl_mul_ctrl]
  simp only [minusPrep_conjTranspose_mul]
  rw [ctrl_one, Matrix.one_mul]

theorem permMat_mul_apply {S Z : Type*} [Fintype S] [DecidableEq S] (σ : Equiv.Perm S)
    (W : Matrix S Z ℂ) (p : S) (z : Z) : (permMat σ * W) p z = W (σ⁻¹ p) z := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ⁻¹ p)]
  · simp [permMat]
  · intro q _ hq
    have : ¬ p = σ q := fun h => hq (by rw [h]; simp)
    simp [permMat, this]
  · simp

/-- **Phase kickback**, as matrices: `O_f (1 ⊗ |−⟩) = (1 ⊗ |−⟩) (-1)^{f}`. -/
theorem bitOracle_mul_minusEmb (f : A → ZMod 2) :
    bitOracle f * minusEmb A = minusEmb A * diagonal fun a => sgn (f a) := by
  ext p a
  rw [bitOracle_eq_permMat, permMat_mul_apply, oracleEquiv_inv, Matrix.mul_diagonal]
  simp only [minusEmb, Matrix.of_apply, oracleEquiv, Equiv.coe_fn_mk]
  by_cases h : p.1 = a
  · subst h
    simp only [ite_true, minusPrep_apply_zero, sgn_add]; ring
  · simp [h]

theorem liftR_mul_ctrl_const (B : Matrix A A ℂ) (C : Matrix (ZMod 2) (ZMod 2) ℂ) :
    (liftR B : Matrix (A × ZMod 2) (A × ZMod 2) ℂ) * (ctrl fun _ : A => C) =
      (ctrl fun _ : A => C) * liftR B := by
  ext p q
  simp only [liftR, ctrl, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single q.1, Finset.sum_eq_single p.1]
  · rw [Finset.sum_eq_single p.2, Finset.sum_eq_single q.2]
    · simp; ring
    · intro c _ hc; simp [hc]
    · simp
    · intro c _ hc; simp [Ne.symm hc]
    · simp
  · intro a _ ha; refine Finset.sum_eq_zero fun c _ => ?_; simp [Ne.symm ha]
  · simp
  · intro a _ ha; refine Finset.sum_eq_zero fun c _ => ?_; simp [ha]
  · simp

theorem liftR_mul_minusEmb (B : Matrix A A ℂ) :
    (liftR B : Matrix (A × ZMod 2) (A × ZMod 2) ℂ) * minusEmb A = minusEmb A * B := by
  rw [← ctrl_minusPrep_mul_respZero, ← Matrix.mul_assoc, liftR_mul_ctrl_const, Matrix.mul_assoc,
    liftR_mul_withZero, Matrix.mul_one, Matrix.mul_assoc, withZero_mul, Matrix.one_mul]

end Gadget

theorem diagonal_wordFn (g : X → Fin k → ZMod 2) :
    diagonal (fun a => sgn (wordFn g a)) = blockDiagonal fun x => phaseDiag (g x) := by
  ext ⟨y, x⟩ ⟨y', x'⟩
  simp only [diagonal_apply, blockDiagonal_apply, phaseDiag, wordFn, Prod.mk.injEq]
  by_cases hx : x = x'
  · subst hx; by_cases hy : y = y' <;> simp [hy]
  · simp [hx]

/-- **A lookup costs one query and leaves the response clean** (eq. (A.1)): Hadamards on
the mask, the response turned to `|−⟩`, one query of `f(y, x) = g(x)·y`, and the inverses map
`|y, x⟩|0⟩` to `|y ⊕ g(x), x⟩|0⟩`. -/
theorem lookup_gadget (g : X → Fin k → ZMod 2) :
    lookupOut * bitOracle (wordFn g) * lookupIn * respZero ((Fin k → ZMod 2) × X) =
      respZero ((Fin k → ZMod 2) × X) * blockDiagonal fun x => xorPerm (g x) := by
  rw [lookupOut, lookupIn]
  simp only [Matrix.mul_assoc]
  rw [ctrl_minusPrep_mul_respZero, liftR_mul_minusEmb, ← Matrix.mul_assoc (bitOracle _),
    bitOracle_mul_minusEmb, Matrix.mul_assoc, ← Matrix.mul_assoc (liftR _), liftR_mul_minusEmb]
  simp only [← Matrix.mul_assoc]
  rw [ctrl_minusPrep_conjTranspose_mul_minusEmb, diagonal_wordFn, ← word_query g]
  simp only [Matrix.mul_assoc]

end Lookup

namespace OCirc

variable {A R : Type*} [Fintype A] [DecidableEq A] [Fintype R] [DecidableEq R]

/-- A lookup site: one query between fixed gates. -/
def site (Gin Gout : Matrix ((A × ZMod 2) × R) ((A × ZMod 2) × R) ℂ) : OCirc A R :=
  seq (gate Gin) (seq query (gate Gout))

@[simp] theorem queries_site (Gin Gout : Matrix ((A × ZMod 2) × R) ((A × ZMod 2) × R) ℂ) :
    (site Gin Gout).queries = 1 := rfl

theorem eval_site (f : A → ZMod 2) (Gin Gout : Matrix ((A × ZMod 2) × R) ((A × ZMod 2) × R) ℂ) :
    (site Gin Gout).eval f = Gout * liftR (bitOracle f) * Gin := rfl

end OCirc

/-- The lookup of `lookup_gadget` as an oracle circuit, with the identity on the other registers. -/
noncomputable def lookupC (k : ℕ) (X R : Type*) [Fintype X] [DecidableEq X] [Fintype R]
    [DecidableEq R] : OCirc ((Fin k → ZMod 2) × X) R :=
  OCirc.site (liftR lookupIn) (liftR lookupOut)

theorem queries_lookupC (k : ℕ) (X R : Type*) [Fintype X] [DecidableEq X] [Fintype R]
    [DecidableEq R] : (lookupC k X R).queries = 1 := rfl

theorem eval_lookupC {k : ℕ} {X R : Type*} [Fintype X] [DecidableEq X] [Fintype R]
    [DecidableEq R] (f : (Fin k → ZMod 2) × X → ZMod 2) :
    (lookupC k X R).eval f = liftR (lookupOut * bitOracle f * lookupIn) := by
  rw [lookupC, OCirc.eval_site, liftR_mul, liftR_mul]

section History

variable {Γ A R : Type*} [Fintype Γ] [DecidableEq Γ] [Fintype A] [DecidableEq A] [Fintype R]
  [DecidableEq R]

/-- Moving the history register `γ` into the oracle address. -/
def histEquiv : Γ × ((A × ZMod 2) × R) ≃ ((Γ × A) × ZMod 2) × R where
  toFun p := (((p.1, p.2.1.1), p.2.1.2), p.2.2)
  invFun q := (q.1.1.1, ((q.1.1.2, q.1.2), q.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- The same circuit for every inherited history: each gate is the identity on the history, and
every oracle address carries the history. -/
def liftHist : OCirc A R → OCirc (Γ × A) R
  | .gate G => .gate ((ctrl fun _ : Γ => G).submatrix histEquiv.symm histEquiv.symm)
  | .query => .query
  | .seq c₁ c₂ => .seq (liftHist c₁) (liftHist c₂)

@[simp] theorem queries_liftHist (c : OCirc A R) : (liftHist (Γ := Γ) c).queries = c.queries := by
  induction c with
  | gate G => rfl
  | query => rfl
  | seq c₁ c₂ ih₁ ih₂ => simp only [liftHist, OCirc.queries_seq, ih₁, ih₂]

/-- **The coherent operation over all histories is one circuit**: its semantics with the tagged
oracle `f(γ, a) = F γ a` is the direct sum over `γ` of the semantics with `F γ`, and it makes the
queries of one copy. -/
theorem eval_liftHist (F : Γ → A → ZMod 2) (c : OCirc A R) :
    (liftHist (Γ := Γ) c).eval (fun a => F a.1 a.2) =
      (ctrl fun γ => c.eval (F γ)).submatrix histEquiv.symm histEquiv.symm := by
  induction c with
  | gate G => rfl
  | query =>
    ext ⟨⟨⟨γ, a⟩, b⟩, r⟩ ⟨⟨⟨γ', a'⟩, b'⟩, r'⟩
    simp only [liftHist, OCirc.eval, liftR, bitOracle, ctrl, histEquiv, Matrix.of_apply,
      Matrix.submatrix_apply, Equiv.coe_fn_symm_mk, Prod.mk.injEq]
    by_cases hγ : γ = γ'
    · subst hγ; by_cases hr : r = r' <;> simp [hr]
    · simp [hγ]
  | seq c₁ c₂ ih₁ ih₂ =>
    simp only [liftHist, OCirc.eval, ih₁, ih₂]
    rw [Matrix.submatrix_mul_equiv _ _ _ histEquiv.symm, ctrl_mul_ctrl]

end History

section Skeleton

variable {A R : Type*} [Fintype A] [DecidableEq A] [Fintype R] [DecidableEq R]

/-- The fixed gates of one interval preparation (Lemma D.1): `H`; the first lookup site; the
subtraction, `U_{d_x}†` and the phase; the second lookup site; a final gate. -/
structure IntervalGates (A R : Type*) where
  g₀ : Matrix ((A × ZMod 2) × R) ((A × ZMod 2) × R) ℂ
  in₁ : Matrix ((A × ZMod 2) × R) ((A × ZMod 2) × R) ℂ
  out₁ : Matrix ((A × ZMod 2) × R) ((A × ZMod 2) × R) ℂ
  g₁ : Matrix ((A × ZMod 2) × R) ((A × ZMod 2) × R) ℂ
  in₂ : Matrix ((A × ZMod 2) × R) ((A × ZMod 2) × R) ℂ
  out₂ : Matrix ((A × ZMod 2) × R) ((A × ZMod 2) × R) ℂ
  g₂ : Matrix ((A × ZMod 2) × R) ((A × ZMod 2) × R) ℂ

/-- Lemma D.1 as an oracle circuit: two lookups between fixed gates. -/
def IntervalGates.circ (G : IntervalGates A R) : OCirc A R :=
  .seq (.gate G.g₀) (.seq (OCirc.site G.in₁ G.out₁) (.seq (.gate G.g₁)
    (.seq (OCirc.site G.in₂ G.out₂) (.gate G.g₂))))

@[simp] theorem IntervalGates.queries_circ (G : IntervalGates A R) : G.circ.queries = 2 := by
  simp [IntervalGates.circ]

/-- The fixed gates of an amplified encoder: the column preparation and the row preparation
(Lemma D.1), the inverse transform, the degree test, the forward transform, and the two
reflections and sign of one amplification round. -/
structure EncoderGates (A R : Type*) where
  col : IntervalGates A R
  row : IntervalGates A R
  ift : Matrix ((A × ZMod 2) × R) ((A × ZMod 2) × R) ℂ
  deg : Matrix ((A × ZMod 2) × R) ((A × ZMod 2) × R) ℂ
  ft : Matrix ((A × ZMod 2) × R) ((A × ZMod 2) × R) ℂ
  refl₀ : Matrix ((A × ZMod 2) × R) ((A × ZMod 2) × R) ℂ
  refl₁ : Matrix ((A × ZMod 2) × R) ((A × ZMod 2) × R) ℂ

/-- The unamplified encoder: prepare the column, inverse transform, unprepare the row (the adjoint
of a Lemma D.1 circuit), degree test, forward transform. -/
def EncoderGates.unamp (E : EncoderGates A R) : OCirc A R :=
  .seq E.col.circ (.seq (.gate E.ift) (.seq E.row.circ.adj (.seq (.gate E.deg) (.gate E.ft))))

/-- One round of amplification uses three appearances of the unamplified encoder or its adjoint. -/
def EncoderGates.amp (E : EncoderGates A R) : OCirc A R :=
  .seq E.unamp (.seq (.gate E.refl₀) (.seq E.unamp.adj (.seq (.gate E.refl₁) E.unamp)))

@[simp] theorem EncoderGates.queries_unamp (E : EncoderGates A R) : E.unamp.queries = 4 := by
  simp [EncoderGates.unamp]

@[simp] theorem EncoderGates.queries_amp (E : EncoderGates A R) : E.amp.queries = 12 := by
  simp [EncoderGates.amp]

/-- **The amplified encoder circuit realises one round of oblivious amplitude amplification**:
with the reflection about the output port after the first appearance and the negated
reflection about the input port after the second, `eval E.amp = oaaRound (eval E.unamp) ι_D ι_G`,
the amplified encoder of `stage_bound`. -/
theorem EncoderGates.eval_amp (f : A → ZMod 2) (E : EncoderGates A R) {X₀ X₁ : Type*}
    [Fintype X₀] [Fintype X₁] (ιD : Matrix ((A × ZMod 2) × R) X₀ ℂ)
    (ιG : Matrix ((A × ZMod 2) × R) X₁ ℂ) (h₀ : E.refl₀ = 1 - (2 : ℂ) • (ιG * ιGᴴ))
    (h₁ : E.refl₁ = -(1 - (2 : ℂ) • (ιD * ιDᴴ))) :
    E.amp.eval f = oaaRound (E.unamp.eval f) ιD ιG := by
  simp only [EncoderGates.amp, OCirc.eval, OCirc.eval_adj, h₀, h₁, oaaRound, Matrix.mul_neg,
    Matrix.neg_mul, Matrix.mul_assoc]

/-- The fixed gates of one stage: the two encoders and the permutation (forward image lookup,
swap, inverse image lookup). -/
structure StageGates (A R : Type*) where
  encIn : EncoderGates A R
  encOut : EncoderGates A R
  permIn₁ : Matrix ((A × ZMod 2) × R) ((A × ZMod 2) × R) ℂ
  permOut₁ : Matrix ((A × ZMod 2) × R) ((A × ZMod 2) × R) ℂ
  swap : Matrix ((A × ZMod 2) × R) ((A × ZMod 2) × R) ℂ
  permIn₂ : Matrix ((A × ZMod 2) × R) ((A × ZMod 2) × R) ℂ
  permOut₂ : Matrix ((A × ZMod 2) × R) ((A × ZMod 2) × R) ℂ

/-- The permutation of valid indices: two lookups around a swap. -/
def StageGates.perm (S : StageGates A R) : OCirc A R :=
  .seq (OCirc.site S.permIn₁ S.permOut₁) (.seq (.gate S.swap) (OCirc.site S.permIn₂ S.permOut₂))

/-- A stage: the amplified input encoder, the single smaller call, the adjoint amplified output
encoder and the permutation. -/
def StageGates.circ (S : StageGates A R) (child : OCirc A R) : OCirc A R :=
  .seq S.encIn.amp (.seq child (.seq S.encOut.amp.adj S.perm))

/-- The semantics of a stage: input encoder, child, adjoint output encoder, permutation. -/
theorem StageGates.eval_circ (f : A → ZMod 2) (S : StageGates A R) (child : OCirc A R) :
    (S.circ child).eval f =
      S.perm.eval f * (S.encOut.amp.eval f)ᴴ * child.eval f * S.encIn.amp.eval f := by
  simp only [StageGates.circ, OCirc.eval, OCirc.eval_adj, Matrix.mul_assoc]

@[simp] theorem StageGates.queries_circ (S : StageGates A R) (child : OCirc A R) :
    (S.circ child).queries = child.queries + 26 := by
  simp [StageGates.circ, StageGates.perm]; ring

/-- **The stage bound for the stage circuit**: if the reflections of both
encoders are those of one amplification round, the unamplified encoder circuits meet the encoder
hypotheses on their clean sides, the child circuit is a contraction whose block between the grid
ports is `⊕_z A_z` with `‖A_z - F(Z(z))‖ ≤ α'`, and the permutation circuit acts on the data port as
`Pm†`, then the compressed block of the stage circuit is within `α' + 16(4^{-L} + η)` of `Pm† V`. -/
theorem stage_circuit_bound {κ : Type*} [Fintype κ] [DecidableEq κ] {s M L P : ℕ} [NeZero M]
    {V : Matrix (κ ⊕ Fin s) (κ ⊕ Fin s) ℂ} (hV : V ∈ unitaryGroup (κ ⊕ Fin s) ℂ)
    (hD : ‖blkD V‖ ≤ 1 / 2) (hL1 : 1 ≤ L) (hLM : 2 * L < M) (f : A → ZMod 2)
    (S : StageGates A R) (child : OCirc A R)
    {ιD : Matrix ((A × ZMod 2) × R) (κ ⊕ Fin s) ℂ} (hιD : ιDᴴ * ιD = 1)
    {ιG : Matrix ((A × ZMod 2) × R) (Grid M L × κ) ℂ} (hιG : ιGᴴ * ιG = 1)
    (hin₀ : S.encIn.refl₀ = 1 - (2 : ℂ) • (ιG * ιGᴴ))
    (hin₁ : S.encIn.refl₁ = -(1 - (2 : ℂ) • (ιD * ιDᴴ)))
    (hout₀ : S.encOut.refl₀ = 1 - (2 : ℂ) • (ιG * ιGᴴ))
    (hout₁ : S.encOut.refl₁ = -(1 - (2 : ℂ) • (ιD * ιDᴴ)))
    (hUin : S.encIn.unamp.IsUnitary) (hUout : S.encOut.unamp.IsUnitary) {η α' : ℝ}
    (hα' : 0 ≤ α')
    (hin : ‖(2 : ℂ) • (ιGᴴ * S.encIn.unamp.eval f * ιD) - gridInFieldMap P V L‖ ≤ η)
    (hout : ‖(2 : ℂ) • (ιGᴴ * S.encOut.unamp.eval f * ιD) - gridOutFieldMap P V L‖ ≤ η)
    (hC : ‖child.eval f‖ ≤ 1) {Achild : Grid M L → Matrix κ κ ℂ}
    (hchild : ιGᴴ * child.eval f * ιG = ctrl Achild)
    (hz : ∀ z, ‖Achild z - feedback V (gridPhase P z)‖ ≤ α')
    {Pm : Matrix (κ ⊕ Fin s) (κ ⊕ Fin s) ℂ} (hPm : Pm ∈ unitaryGroup _ ℂ)
    (hperm : ιDᴴ * S.perm.eval f = Pmᴴ * ιDᴴ) :
    ‖ιDᴴ * (S.circ child).eval f * ιD - Pmᴴ * V‖ ≤ α' + 16 * ((1 / 2 : ℝ) ^ (2 * L) + η) := by
  have h := stage_bound_coherent hV hD hL1 hLM hιD hιG (OCirc.eval_mem_unitaryGroup f hUin)
    (OCirc.eval_mem_unitaryGroup f hUout) hC hα' hin hout hchild hz
  rw [StageGates.eval_circ, S.encIn.eval_amp f ιD ιG hin₀ hin₁,
    S.encOut.eval_amp f ιD ιG hout₀ hout₁]
  have e : ιDᴴ * (S.perm.eval f * (oaaRound (S.encOut.unamp.eval f) ιD ιG)ᴴ * child.eval f *
        oaaRound (S.encIn.unamp.eval f) ιD ιG) * ιD - Pmᴴ * V =
      Pmᴴ * (ιDᴴ * ((oaaRound (S.encOut.unamp.eval f) ιD ιG)ᴴ * child.eval f *
        oaaRound (S.encIn.unamp.eval f) ιD ιG) * ιD - V) := by
    rw [Matrix.mul_sub]
    simp only [← Matrix.mul_assoc]
    rw [hperm]
  rw [e]
  have hPm' : ‖Pmᴴ‖ ≤ 1 := by rw [norm_conjTranspose']; exact norm_le_one_of_mem_unitaryGroup hPm
  exact norm_mul_le_of_norm_le_one hPm' h

/-- The fixed gates of the terminal: the column preparation (Lemma D.1), the fixed uniform row and
attenuation, and the two reflections. -/
structure TermGates (A R : Type*) where
  col : IntervalGates A R
  rest : Matrix ((A × ZMod 2) × R) ((A × ZMod 2) × R) ℂ
  refl₀ : Matrix ((A × ZMod 2) × R) ((A × ZMod 2) × R) ℂ
  refl₁ : Matrix ((A × ZMod 2) × R) ((A × ZMod 2) × R) ℂ

/-- The unamplified terminal circuit: only the column uses queries. -/
def TermGates.unamp (T : TermGates A R) : OCirc A R := .seq T.col.circ (.gate T.rest)

/-- `q` rounds of amplification of the terminal circuit. -/
def TermGates.circ (T : TermGates A R) : ℕ → OCirc A R
  | 0 => T.unamp
  | q + 1 => .seq (T.circ q) (.seq (.gate T.refl₀) (.seq T.unamp.adj (.seq (.gate T.refl₁) T.unamp)))

theorem TermGates.queries_circ (T : TermGates A R) (q : ℕ) :
    (T.circ q).queries = 2 * (2 * q + 1) := by
  induction q with
  | zero => simp [TermGates.circ, TermGates.unamp]
  | succ q ih => simp [TermGates.circ, TermGates.unamp, ih]; ring

/-- One round of the terminal circuit is `-groverIterate` of its unamplified circuit, when the
reflections are those about the output port and (negated) the input port. -/
theorem TermGates.eval_circ (f : A → ZMod 2) (T : TermGates A R) (hT : T.unamp.IsUnitary)
    {d : ℕ} (ι υ : Matrix ((A × ZMod 2) × R) (Fin d) ℂ)
    (h₀ : T.refl₀ = 1 - (2 : ℂ) • (υ * υᴴ)) (h₁ : T.refl₁ = -(1 - (2 : ℂ) • (ι * ιᴴ))) (q : ℕ) :
    (T.circ q).eval f = (-groverIterate (T.unamp.eval f) ι υ) ^ q * T.unamp.eval f := by
  have hU := OCirc.eval_mem_unitaryGroup f hT
  have hUU : T.unamp.eval f * (T.unamp.eval f)ᴴ = 1 := by
    simpa [star_eq_conjTranspose] using hU.2
  have hround : T.unamp.eval f * T.refl₁ * (T.unamp.eval f)ᴴ * T.refl₀ =
      -groverIterate (T.unamp.eval f) ι υ := by
    rw [h₀, h₁, groverIterate, conjTranspose_mul]
    simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (T.unamp.eval f) ((T.unamp.eval f)ᴴ), hUU, Matrix.one_mul]
    module
  induction q with
  | zero => simp [TermGates.circ]
  | succ q ih =>
    rw [TermGates.circ, OCirc.eval, OCirc.eval, OCirc.eval, OCirc.eval, OCirc.eval_adj, ih,
      pow_succ', ← hround]
    simp only [OCirc.eval, Matrix.mul_assoc]

/-- **The terminal bound for the terminal circuit**: with the reflections of `TermGates.eval_circ`
and the unamplified block of `terminal_block_error`, the terminal circuit amplified with `q` rounds
has compressed block within `L_q (ν₁ + ν₂ + ν₃)` of `U`. -/
theorem terminal_circuit_bound (f : A → ZMod 2) (T : TermGates A R) (hT : T.unamp.IsUnitary)
    {d : ℕ} (hd : 1 ≤ d) {U : Matrix (Fin d) (Fin d) ℂ} (hU : U ∈ unitaryGroup (Fin d) ℂ) {q : ℕ}
    (hq : Real.pi * Real.sqrt d / 2 ≤ q) {ι υ : Matrix ((A × ZMod 2) × R) (Fin d) ℂ}
    (hι : ιᴴ * ι = 1) (hυ : υᴴ * υ = 1) (h₀ : T.refl₀ = 1 - (2 : ℂ) • (υ * υᴴ))
    (h₁ : T.refl₁ = -(1 - (2 : ℂ) • (ι * ιᴴ)))
    {b : Fin d → Fin d → ℂ} (hb1 : ∀ j, ∑ i, ‖b j i‖ ^ 2 ≤ 1) {ν₁ : ℝ} (hν₁ : 0 ≤ ν₁)
    (hb : ∀ j, ∑ i, ‖b j i - U i j / 2‖ ^ 2 ≤ ν₁ ^ 2)
    {r : Fin d → Fin d → ℂ} (hr1 : ∀ i, ∑ j, ‖r i j‖ ^ 2 ≤ 1) {ν₂ : ℝ} (hν₂ : 0 ≤ ν₂)
    (hr : ∀ i, ∑ j, ‖r i j - ((Real.sqrt d : ℝ) : ℂ)⁻¹‖ ^ 2 ≤ ν₂ ^ 2)
    {a' : ℂ} {ν₃ : ℝ}
    (ha' : ‖a' - ((2 * Real.sqrt d * Real.sin (Real.pi / (4 * q + 2)) : ℝ) : ℂ)‖ ≤ ν₃)
    (hB : υᴴ * T.unamp.eval f * ι = a' • (rowCtrl r * colCtrl b)) :
    ‖υᴴ * (T.circ q).eval f * ι - U‖ ≤ ampLip q * (ν₁ + ν₂ + ν₃) := by
  rw [T.eval_circ f hT ι υ h₀ h₁, Matrix.mul_assoc, Matrix.mul_assoc]
  exact terminal_circuit_error hd hU hq (OCirc.eval_mem_unitaryGroup f hT) hι hυ hb1 hν₁ hb hr1
    hν₂ hr ha' hB

/-- The recursive circuit: `J` stages above a terminal amplified with `26` rounds. -/
def recCircuit (S : ℕ → StageGates A R) (T : TermGates A R) : ℕ → OCirc A R
  | 0 => T.circ 26
  | J + 1 => (S J).circ (recCircuit S T J)

/-- **The structural query count**: whatever the gates and the oracle, the
recursive circuit with `J` stages makes exactly `26J + 106` queries. The premises of `query_count`
are derived from the gate arrangement: `4` lookups per unamplified encoder, `12` per amplified
encoder, `2` for the permutation, one call of the child, and `2(2q+1) = 106` at the terminal. -/
theorem queries_recCircuit (S : ℕ → StageGates A R) (T : TermGates A R) (J : ℕ) :
    (recCircuit S T J).queries = 26 * J + 106 := by
  induction J with
  | zero => simp [recCircuit, TermGates.queries_circ]
  | succ J ih => simp [recCircuit, ih]; ring

end Skeleton

end LinearQuerySynthesis

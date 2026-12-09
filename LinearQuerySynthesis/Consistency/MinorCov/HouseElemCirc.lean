import LinearQuerySynthesis.Consistency.LinCorL
import LinearQuerySynthesis.Consistency.HouseMain
import LinearQuerySynthesis.Refined.PrepGW4
import LinearQuerySynthesis.Elem.AmpEG

set_option autoImplicit false
set_option synthInstance.maxSize 8192

/-!
# Elementary-gate Householder unitary synthesis circuit

Constructs a target-independent elementary-gate (`H`, `T`, `T†`, `CNOT`) quantum oracle circuit
for the Householder synthesis of an `n`-qubit unitary `U` to operator-norm accuracy `2^{-p}`
(`p ≥ 1`), reusing the linear-width state-preparation circuit (`Elem.dOpsL`) per reflection and
a linear-width reflection about the zero state on the preparation wires.

Main results:
* `cRefl0_impl`, `length_cRefl0_le`: exact reflection `1 - 2 |0⟩⟨0|` on `WDL D e` using
  `13 * |WDL D e| + 31` clean ancillas and `O(K₂ D e)` elementary gates.
* `hhElemCirc_queries`, `hhElemCirc_gates_le`, `card_WHH_le`: `4 * 2^n + 2` Boolean queries,
  `O(n + p)` total qubits, and `O(2^n (n + p + 1) (ℓ_w + 1))` elementary gates.
* `householder_elementary_of_vecs`: operator-norm error `≤ 2^{-p}` for any supplied unit-vector
  approximations within `2^{-hhE n p}/10` of the normalized QR Householder vectors.
* `householder_elementary_synthesis`: end-to-end elementary-gate Householder synthesis theorem
  from entrywise input accuracy `(1/64) * 2^{-p} / (2^n)^2`.
-/

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate Kronecker

namespace LinearQuerySynthesis

namespace MinorCov

open Matrix SLC Refined LX PrepGW Elem Householder Exec
open _root_.LinearQuerySynthesis.Dense

/-! ### 1. Zero-state encoding and linear-width zero reflection on `WDL D e` -/

section ZeroRefl

variable (D e : ℕ) [NeZero D]

/-- Clean `gClean 0` encodes to the all-zero bitstring on `WDL D e`. -/
theorem dgEnc_gClean_zero (P : Type*) [Fintype P] [DecidableEq P] :
    (dgEnc D e P).enc (gClean (K₁ := K₁ D) (K₂ := K₂ D e + Kx D e) (Q := Qn D e) (0 : Fin D)) = 0 := by
  funext w
  rcases w with (((j | (j | (j | j))) | (j | j)) | p)
  · rw [dg_tgt]; show natBits (K₁ D) 0 j = 0; simp [natBits_zero_word]
  · rw [dg_lab]; rfl
  · rw [dg_rec]; rfl
  · rw [dg_pad]; rfl
  · rw [dg_off]; show natBits (q D e) 0 j = 0; simp [natBits_zero_word]
  · have hj : j = 0 := Fin.eq_zero j
    subst hj
    apply ZMod.val_injective
    rw [dg_flag]; rfl
  · rw [dg_pool]; rfl

/-- Number of wires in `WDL D e`. -/
abbrev nwDL : ℕ := Fintype.card (WDL D e)

omit [NeZero D] in
theorem nwDL_le : nwDL D e ≤ 610 * K₂ D e := by
  have h := card_wiresL_le (D := D) (e := e)
  have hle : Fintype.card (WDL D e) ≤ Fintype.card (CW (WDL D e) (KD D e) Unit) := by
    simp [CW]
  exact hle.trans h

/-- Clean ancilla pool for the exact zero reflection on `WDL D e`. -/
abbrev PRef : Type :=
  (Fin 1 × Fin 2) ⊕ (Fin (2 + 13 * (nwDL D e + 2)) ⊕ Unit)

instance instDecidableEqPRef : DecidableEq (PRef D e) := inferInstance
instance instFintypePRef : Fintype (PRef D e) := inferInstance

omit [NeZero D] in
theorem card_PRef : Fintype.card (PRef D e) = 13 * nwDL D e + 31 := by
  simp [PRef]; omega

/-- Identity-plus-zero encoding of `St (WDL D e)` inside `WDL D e ⊕ PRef D e`. -/
def refEnc : Enc (St (WDL D e)) (WDL D e ⊕ PRef D e) where
  enc x := Sum.elim x (fun _ => 0)
  dec y := fun w => y (Sum.inl w)
  dec_enc _ := rfl

/-- Data wires `Fin (1 * nwDL D e)` embedded into the left summand `WDL D e`. -/
noncomputable def refInW : Fin (1 * nwDL D e) ↪ WDL D e ⊕ PRef D e :=
  ⟨fun i => Sum.inl ((Fintype.equivFin (WDL D e)).symm ⟨i.val, by simpa [nwDL] using i.2⟩),
   fun a b h => by
     have h' := Sum.inl.inj h
     have h'' := (Fintype.equivFin (WDL D e)).symm.injective h'
     exact Fin.ext (by simpa [Fin.ext_iff] using h'')⟩

def refPad (p : Fin 1 × Fin ((nwDL D e + 2) - nwDL D e)) : WDL D e ⊕ PRef D e :=
  Sum.inr (Sum.inl ⟨p.1, ⟨p.2.val, by have := p.2.2; omega⟩⟩)

def refWork (g : Fin (2 + 13 * (nwDL D e + 2))) : WDL D e ⊕ PRef D e :=
  Sum.inr (Sum.inr (Sum.inl g))

def refAnc : WDL D e ⊕ PRef D e := Sum.inr (Sum.inr (Sum.inr ()))

/-- Global phase `-1` on any state whose ancilla `a` is `|0⟩`, implemented by `X Z X` on `a`. -/
def negPhaseC {W : Type*} [DecidableEq W] (a : W) : ECirc W :=
  xW a ++ zW a ++ xW a

omit [NeZero D] in
theorem negPhaseC_eval_ket {W : Type*} [DecidableEq W] [Fintype W] (a : W) (x : St W)
    (ha : x a = 0) :
    (negPhaseC a).eval * ket x = (-1 : ℂ) • ket x := by
  unfold negPhaseC
  rw [ECirc.eval_append, ECirc.eval_append, Matrix.mul_assoc, Matrix.mul_assoc,
      eval_xW, eval_zW, permMat_mul_ket]
  have h1 : (xPerm a x) a = 1 := by rw [xPerm, flipW_apply]; simp [ha]
  have hdiag : (diagonal fun y : St W => sgn (y a)) * ket (xPerm a x) =
      (-1 : ℂ) • ket (xPerm a x) := by
    ext p u
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, ket, Matrix.of_apply, Matrix.smul_apply,
      smul_eq_mul, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    by_cases hp : p = xPerm a x
    · subst hp; simp [h1, sgn]
    · simp [hp]
  rw [hdiag, Matrix.mul_smul, permMat_mul_ket]
  have hflip2 : xPerm a (xPerm a x) = x := by
    rw [xPerm, flipW_apply, flipW_apply]
    funext w
    by_cases hw : w = a
    · subst hw
      simp only [Function.update_self, add_assoc]
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      rw [h11, add_zero]
    · simp [hw]
  rw [hflip2]

omit [NeZero D] in
theorem negPhaseC_impl {Y W : Type*} [Fintype Y] [DecidableEq Y] [Fintype W] [DecidableEq W]
    (E : Enc Y W) (a : W) (ha : ∀ y, E.enc y a = 0) :
    Impl E (negPhaseC a).eval ((-1 : ℂ) • (1 : Matrix Y Y ℂ)) 0 := by
  have heq : (negPhaseC a).eval * E.emb = E.emb * ((-1 : ℂ) • (1 : Matrix Y Y ℂ)) := by
    rw [Matrix.mul_smul, Matrix.mul_one]
    ext w y
    have hk := congrFun (congrFun (negPhaseC_eval_ket a (E.enc y) (ha y)) w) ()
    simp only [Enc.emb, basisEmb, ket, Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte] at hk ⊢
    exact hk
  unfold Impl; rw [heq, sub_self, norm_zero]

/-- Elementary circuit implementing `1 - 2 |0⟩⟨0|` on `St (WDL D e)` with clean `PRef D e`. -/
noncomputable def cRefl0 : ECirc (WDL D e ⊕ PRef D e) :=
  lwordPhaseC (nwDL D e + 2) (nwDL D e) (n := 1) (refInW D e) (refPad D e) (refWork D e)
    (refAnc D e) (refAnc D e) (nzProg (nwDL D e)) (1, 0) ++ negPhaseC (refAnc D e)

omit [NeZero D] in
theorem length_cRefl0_le : (cRefl0 D e).length ≤ 1300000 * K₂ D e := by
  have h1 := length_lwordPhaseC_le (nwDL D e + 2) (nwDL D e) (refInW D e) (refPad D e)
    (refWork D e) (refAnc D e) (refAnc D e) (nzProg (nwDL D e)) (1, 0)
  rw [lletsCost_nzProg] at h1
  have h2 : (negPhaseC (refAnc D e)).length = 16 := rfl
  have hnw := nwDL_le D e
  have hK := (K₂_ge D e).1
  unfold cRefl0
  rw [List.length_append, h2]
  omega

omit [NeZero D] in
/-- Exact reflection `1 - 2 |0⟩⟨0|` on `St (WDL D e)` through `refEnc`. -/
theorem cRefl0_impl :
    Impl (refEnc D e) (cRefl0 D e).eval
      (1 - (2 : ℂ) • (ket (0 : St (WDL D e)) * (ket (0 : St (WDL D e)))ᴴ)) 0 := by
  have hinj : Function.Injective (Sum.elim (refInW D e) (Sum.elim (refPad D e) (refWork D e))) := by
    rintro (i | p | g) (i' | p' | g') h
    · exact congrArg Sum.inl ((refInW D e).injective h)
    · simp [refInW, refPad] at h
    · simp [refInW, refWork] at h
    · simp [refInW, refPad] at h
    · simp only [Sum.elim_inr, Sum.elim_inl, refPad, Sum.inr.injEq, Sum.inl.injEq,
        Prod.mk.injEq, Fin.ext_iff] at h
      exact congrArg (Sum.inr ∘ Sum.inl) (Prod.ext (Fin.ext h.1) (Fin.ext h.2))
    · simp [refPad, refWork] at h
    · simp [refInW, refWork] at h
    · simp [refPad, refWork] at h
    · simp only [Sum.elim_inr, refWork, Sum.inr.injEq, Sum.inl.injEq] at h
      exact congrArg (Sum.inr ∘ Sum.inr) h
  have ha : ∀ x, Sum.elim (refInW D e) (Sum.elim (refPad D e) (refWork D e)) x ≠ refAnc D e := by
    rintro (i | p | g) <;> simp [refInW, refPad, refWork, refAnc]
  have hG : 2 + lletsCost (nwDL D e + 2) (nzProg (nwDL D e)) ≤ 2 + 13 * (nwDL D e + 2) := by
    rw [lletsCost_nzProg]
  have hP := Impl.of_lwordPhase (E := refEnc D e) (y₀ := (0 : St (WDL D e)))
    (Wd := nwDL D e + 2) (K := nwDL D e) (n := 1) (G := 2 + 13 * (nwDL D e + 2))
    (dflt := refAnc D e)
    (by omega) hinj ha (nzProg_ok _) hG (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
    (fun x => if x = 0 then 0 else 1) (fun x => by
      have hnz := nzProg_bits (N := nwDL D e) (fun i => (refEnc D e).enc x (refInW D e i))
      refine LProgBits_of_eq hnz ?_
      funext _
      have hiff : wordsZ (fun i => (refEnc D e).enc x (refInW D e i)) 0 = 0 ↔ x = 0 := by
        rw [wordsZ_one_eq_zero_iff]
        constructor
        · intro h
          funext w
          set idx := Fintype.equivFin (WDL D e) w
          have h1 := h ⟨idx.val, by simpa [nwDL] using idx.2⟩
          change x ((Fintype.equivFin (WDL D e)).symm idx) = 0 at h1
          simpa [idx] using h1
        · intro hx i
          subst hx; rfl
      by_cases hx : x = 0
      · have h0 : wordsZ (fun i => (refEnc D e).enc x (refInW D e i)) 0 = 0 := hiff.2 hx
        rw [ite_eq_left h0, ite_eq_left hx]
      · simp [hx, show wordsZ (fun i => (refEnc D e).enc x (refInW D e i)) 0 ≠ 0 from
          fun h => hx (hiff.1 h)])
  have hN := negPhaseC_impl (refEnc D e) (refAnc D e) (fun _ => rfl)
  have hmul := Impl.mul hP hN (ECirc.eval_mem_unitaryGroup _)
    (hh_norm_diagonal_le zero_le_one fun x => by
      by_cases hx : x = 0 <;> simp [hx, sgn])
  have heq : ((-1 : ℂ) • (1 : Matrix (St (WDL D e)) (St (WDL D e)) ℂ)) *
      diagonal (fun x : St (WDL D e) => sgn (if x = 0 then 0 else 1)) =
      1 - (2 : ℂ) • (ket (0 : St (WDL D e)) * (ket (0 : St (WDL D e)))ᴴ) := by
    rw [Matrix.smul_mul, Matrix.one_mul]
    ext x x'
    simp only [Matrix.sub_apply, Matrix.one_apply,
      Matrix.smul_apply, Matrix.diagonal_apply, ket, Matrix.mul_apply, Matrix.of_apply,
      conjTranspose_apply, smul_eq_mul, Fintype.sum_unique]
    by_cases hxx' : x = x'
    · subst hxx'
      by_cases hx : x = 0
      · simp [hx, sgn]; norm_num
      · simp [hx, sgn]
    · by_cases hx : x = 0
      · have hx' : x' ≠ 0 := fun h => hxx' (hx.trans h.symm)
        simp [hx, hx', hx'.symm]
      · simp [hxx', hx]
  rw [heq, add_zero] at hmul
  rw [cRefl0, ECirc.eval_append]
  exact hmul

end ZeroRefl

/-! ### 2. Householder wire space, address computation, and single Boolean oracle -/

section HouseCirc

variable (n p : ℕ)

/-- Total wires of the elementary Householder oracle circuit: preparation wires + zero-reflection
pool, wrapped with the word buffer (`KD`) and `n + 2` address wires `(tag, σ)`. -/
abbrev WHH : Type :=
  CW (WDL (2 ^ n) (hhE n p) ⊕ PRef (2 ^ n) (hhE n p)) (KD (2 ^ n) (hhE n p)) (Fin (n + 2))

instance instDecidableEqWHH : DecidableEq (WHH n p) := inferInstance
instance instFintypeWHH : Fintype (WHH n p) := inferInstance

/-- Total qubit count is `O(n + p)`. -/
theorem card_WHH_le : Fintype.card (WHH n p) ≤ 500000 * (n + p + 1) := by
  have hnw := nwDL_le (2 ^ n) (hhE n p)
  have hpr := card_PRef (2 ^ n) (hhE n p)
  have hKD := KD_le (D := 2 ^ n) (e := hhE n p)
  have hK2 : K₂ (2 ^ n) (hhE n p) = 2 * n + 5 * (p + n + 6) + 22 := by
    unfold K₂ q bP hhE
    simp only [Nat.clog_pow 2 n (by norm_num)]
    ring
  have hcard : Fintype.card (WHH n p) =
      nwDL (2 ^ n) (hhE n p) + Fintype.card (PRef (2 ^ n) (hhE n p)) +
        KD (2 ^ n) (hhE n p) + (n + 2) + 1 := by
    simp only [WHH, CW, nwDL, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
    omega
  omega

/-- Clean basis state on `WHH n p` holding logical index `x : Fin (2 ^ n)`. -/
noncomputable def clHH (x : Fin (2 ^ n)) : St (WHH n p) :=
  cleanSt (Sum.elim ((dgEnc (2 ^ n) (hhE n p) (PoolDL (2 ^ n) (hhE n p))).enc
    (gClean (K₁ := K₁ (2 ^ n)) (K₂ := K₂ (2 ^ n) (hhE n p) + Kx (2 ^ n) (hhE n p))
      (Q := Qn (2 ^ n) (hhE n p)) x)) (fun _ => 0))

theorem clHH_injective : Function.Injective (clHH n p) := fun x x' h => by
  have h1 : ∀ w, clHH n p x (Sum.inl (Sum.inl w)) = clHH n p x' (Sum.inl (Sum.inl w)) :=
    fun w => congrFun h _
  have h2 : (dgEnc (2 ^ n) (hhE n p) (PoolDL (2 ^ n) (hhE n p))).enc
      (gClean (K₁ := K₁ (2 ^ n)) (K₂ := K₂ (2 ^ n) (hhE n p) + Kx (2 ^ n) (hhE n p))
        (Q := Qn (2 ^ n) (hhE n p)) x) =
      (dgEnc (2 ^ n) (hhE n p) (PoolDL (2 ^ n) (hhE n p))).enc
      (gClean (K₁ := K₁ (2 ^ n)) (K₂ := K₂ (2 ^ n) (hhE n p) + Kx (2 ^ n) (hhE n p))
        (Q := Qn (2 ^ n) (hhE n p)) x') := funext h1
  have h3 := (dgEnc (2 ^ n) (hhE n p) (PoolDL (2 ^ n) (hhE n p))).enc_injective h2
  exact congrArg (fun r : RegG (2 ^ n) (hhE n p) => r.1.1) h3

/-- Clean embedding `J : Fin (2^n) → St (WHH n p)` of logical data states with clean workspace. -/
noncomputable def hhEmbL : Matrix (St (WHH n p)) (Fin (2 ^ n)) ℂ :=
  basisEmb (clHH n p)

theorem hhEmbL_isometry : (hhEmbL n p)ᴴ * hhEmbL n p = 1 :=
  basisEmb_isometry (clHH_injective n p)

/-- The address state for step `σ : Fin (2^n + 1)` and lookup tag `t : Bool`. -/
def αHH (σ : Fin (2 ^ n + 1)) (t : Bool)
    (_ : St (WDL (2 ^ n) (hhE n p) ⊕ PRef (2 ^ n) (hhE n p))) : St (Fin (n + 2)) :=
  fun i =>
    if h : i.val = 0 then (if t then 1 else 0)
    else natBits (n + 1) σ.val ⟨i.val - 1, by have := i.2; omega⟩

/-- Reversible address-computation circuit writing `αHH σ t` onto `auxW` using `≤ n + 2` `X` gates. -/
def convHH (σ : Fin (2 ^ n + 1)) (t : Bool) : RCirc (WHH n p) :=
  (List.finRange (n + 2)).filterMap fun i =>
    if αHH n p σ t 0 i = 1 then some (RG.X (auxW (KD (2 ^ n) (hhE n p)) i)) else none

theorem length_convHH_le (σ : Fin (2 ^ n + 1)) (t : Bool) : (convHH n p σ t).length ≤ n + 2 := by
  unfold convHH
  calc ((List.finRange (n + 2)).filterMap _).length
      ≤ (List.finRange (n + 2)).length := List.length_filterMap_le ..
    _ = n + 2 := List.length_finRange

/-- Applying `RG.X` on a list of distinct `auxW` indices flips exactly those address wires. -/
theorem perm_xList_auxW {W : Type*} [DecidableEq W] [Fintype W] {K m : ℕ} (f : Fin m → ZMod 2) :
    ∀ (l : List (Fin m)), l.Nodup →
      ∀ (s : St (CW W K (Fin m))),
        RCirc.perm (l.filterMap fun i => if f i = 1 then some (RG.X (auxW K i)) else none) s =
        fun v => match v with
          | Sum.inr (Sum.inl (Sum.inr i)) => if i ∈ l then s v + f i else s v
          | _ => s v
  | [], _, s => by
      funext v; rcases v with v | (k | i) | u <;> simp [RCirc.perm_nil]
  | a :: l, hnd, s => by
      rw [List.nodup_cons] at hnd
      obtain ⟨ha, hnd'⟩ := hnd
      have ih := perm_xList_auxW (W := W) (K := K) f l hnd'
      by_cases hfa : f a = 1
      · rw [List.filterMap_cons]
        simp only [hfa, ↓reduceIte]
        rw [RCirc.perm_cons, Equiv.Perm.mul_apply, ih, RG.perm_X]
        funext v
        rcases v with v | (k | i) | u
        · simp [auxW]
        · simp [auxW]
        · by_cases hia : i = a
          · subst hia
            simp [auxW, ha, hfa]
          · have hne : (Sum.inr (Sum.inl (Sum.inr i)) : CW W K (Fin m)) ≠ auxW K a := by
              simp [auxW, hia]
            by_cases hil : i ∈ l <;> simp [hia, hil, Function.update_of_ne hne]
        · simp [auxW]
      · have hf0 : f a = 0 := by
          have hlt : (f a).val < 2 := ZMod.val_lt (f a)
          have hcases : (f a).val = 0 ∨ (f a).val = 1 := by omega
          rcases hcases with h | h
          · exact ZMod.val_injective 2 (by rw [h]; rfl)
          · exfalso; exact hfa (ZMod.val_injective 2 (by rw [h]; rfl))
        rw [List.filterMap_cons]
        simp only [hfa, ↓reduceIte]
        rw [ih]
        funext v
        rcases v with v | (k | i) | u
        · rfl
        · rfl
        · by_cases hia : i = a
          · subst hia; simp [ha, hf0]
          · by_cases hil : i ∈ l <;> simp [hia, hil]
        · rfl

theorem convHH_spec (σ : Fin (2 ^ n + 1)) (t : Bool) :
    ConvSpec (convHH n p σ t) (αHH n p σ t) := by
  intro w x
  unfold convHH
  rw [perm_xList_auxW (αHH n p σ t 0) (List.finRange (n + 2)) (List.nodup_finRange _)]
  funext v
  rcases v with v | (k | i) | u
  · rfl
  · rfl
  · simp only [List.mem_finRange, ↓reduceIte]
    show (0 : ZMod 2) + αHH n p σ t 0 i = αHH n p σ t x i
    rw [zero_add]; rfl
  · rfl

/-- Helper: `bitsNat` on `K₁ (2^n)` bits lies in `Fin (2^n)`. -/
theorem bitsNat_K1_pow_lt (w : Fin (K₁ (2 ^ n)) → ZMod 2) : bitsNat w < 2 ^ n :=
  lt_of_lt_of_eq (bitsNat_lt w) (congrArg (2 ^ ·) (Nat.clog_pow 2 n (by norm_num)))

/-- The single Boolean oracle word function of the elementary Householder circuit:
at `σ = 0`, returns the phase record `recCode (0, 0, κ x)` for target `x` (padded with `0`);
at `1 ≤ σ ≤ 2^n`, returns `Dense.wordsG (2^n) (hhE n p) (y σ) tag` on the decoded `WDL` register. -/
noncomputable def gHH (y : Fin (2 ^ n + 1) → Fin (2 ^ n) → QC) (κ : Fin (2 ^ n) → Fin (Bn (hhE n p)))
    (q_in : St (Fin (n + 2)) × St (WDL (2 ^ n) (hhE n p) ⊕ PRef (2 ^ n) (hhE n p))) :
    Fin (KD (2 ^ n) (hhE n p)) → ZMod 2 :=
  let σ := bitsNat fun j : Fin (n + 1) => q_in.1 j.succ
  let tag := decide (q_in.1 0 = 1)
  let xw : St (WDL (2 ^ n) (hhE n p)) := fun w => q_in.2 (Sum.inl w)
  if σ = 0 then
    let x : Fin (2 ^ n) :=
      ⟨bitsNat fun j : Fin (K₁ (2 ^ n)) => xw (Sum.inl (Sum.inl (Sum.inl j))),
        bitsNat_K1_pow_lt n _⟩
    Fin.append (0 : Fin (K₁ (2 ^ n)) → ZMod 2)
      (Fin.append (recCode (K₂ (2 ^ n) (hhE n p)) (Qn (2 ^ n) (hhE n p)) (Bn (hhE n p)) (0, 0, κ x))
        (0 : Fin (Kx (2 ^ n) (hhE n p)) → ZMod 2))
  else if h : σ < 2 ^ n + 1 then
    wordsG (2 ^ n) (hhE n p) (y ⟨σ, h⟩) tag
      ((dgEnc (2 ^ n) (hhE n p) (PoolDL (2 ^ n) (hhE n p))).dec xw)
  else 0

theorem bitsNat_αHH (σ : Fin (2 ^ n + 1)) (t : Bool) (xw) :
    bitsNat (fun j : Fin (n + 1) => αHH n p σ t xw j.succ) = σ.val := by
  have hlt : σ.val < 2 ^ (n + 1) := by
    have h1 := σ.2
    have h2 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    rw [pow_succ]; omega
  have heq : (fun j : Fin (n + 1) => αHH n p σ t xw j.succ) = natBits (n + 1) σ.val := by
    funext j
    simp [αHH]
  rw [heq, bitsNat_natBits hlt]

theorem gHH_at_zero (y : Fin (2 ^ n + 1) → Fin (2 ^ n) → QC)
    (κ : Fin (2 ^ n) → Fin (Bn (hhE n p))) (t : Bool) (xw : St (WDL (2 ^ n) (hhE n p)))
    (rp : St (PRef (2 ^ n) (hhE n p))) :
    gHH n p y κ (αHH n p 0 t (Sum.elim xw rp), Sum.elim xw rp) =
      let x : Fin (2 ^ n) :=
        ⟨bitsNat fun j : Fin (K₁ (2 ^ n)) => xw (Sum.inl (Sum.inl (Sum.inl j))),
          bitsNat_K1_pow_lt n _⟩
      Fin.append (0 : Fin (K₁ (2 ^ n)) → ZMod 2)
        (Fin.append (recCode (K₂ (2 ^ n) (hhE n p)) (Qn (2 ^ n) (hhE n p)) (Bn (hhE n p)) (0, 0, κ x))
          (0 : Fin (Kx (2 ^ n) (hhE n p)) → ZMod 2)) := by
  unfold gHH
  dsimp only
  rw [bitsNat_αHH]
  simp

theorem gHH_at_pos (y : Fin (2 ^ n + 1) → Fin (2 ^ n) → QC)
    (κ : Fin (2 ^ n) → Fin (Bn (hhE n p))) {σ : Fin (2 ^ n + 1)} (hσ : σ ≠ 0) (t : Bool)
    (xw : St (WDL (2 ^ n) (hhE n p))) (rp : St (PRef (2 ^ n) (hhE n p))) :
    gHH n p y κ (αHH n p σ t (Sum.elim xw rp), Sum.elim xw rp) =
      wordsG (2 ^ n) (hhE n p) (y σ) t
        ((dgEnc (2 ^ n) (hhE n p) (PoolDL (2 ^ n) (hhE n p))).dec xw) := by
  unfold gHH
  dsimp only
  rw [bitsNat_αHH]
  have hne : σ.val ≠ 0 := fun h => hσ (Fin.ext h)
  have htag : decide (αHH n p σ t (Sum.elim xw rp) 0 = 1) = t := by
    cases t <;> simp [αHH]
  simp only [hne, ↓reduceIte, σ.2, ↓reduceDIte, htag, Fin.eta]
  rfl

/-! ### 3. Diagonal stage, reflection stage, and full Householder elementary circuit -/

/-- Lifted elementary word circuit on `WDL ⊕ PRef` for the diagonal stage (`2` lookups). -/
noncomputable def diagOpsL (cP : ECirc (WDL (2 ^ n) (hhE n p))) :
    List (EOp Bool (KD (2 ^ n) (hhE n p)) (WDL (2 ^ n) (hhE n p))) :=
  [EOp.look false (tgtL (2 ^ n) (hhE n p))] ++ EOps.ofCirc cP ++
    [EOp.look false (tgtL (2 ^ n) (hhE n p))]

/-- Compiled diagonal stage on `WHH n p` (`2` Boolean queries). -/
noncomputable def diagStageL (cP : ECirc (WDL (2 ^ n) (hhE n p))) :
    List (EOp Unit 1 (WHH n p)) :=
  ecompile (convHH n p 0) ((diagOpsL n p cP).map (EOp.map inlEmb))

/-- Compiled state preparation on `WHH n p` at step `σ` (`2` Boolean queries). -/
noncomputable def prepStageL (cS cU cP cDec : ECirc (WDL (2 ^ n) (hhE n p)))
    (σ : Fin (2 ^ n + 1)) : List (EOp Unit 1 (WHH n p)) :=
  ecompile (convHH n p σ) ((dOpsL (2 ^ n) (hhE n p) cS cU cP cDec).map (EOp.map inlEmb))

/-- Compiled reflection stage on `WHH n p` at step `σ` (`4` Boolean queries):
`M_σ * R_0 * M_σ†`, implemented in list order as `M_σ† ++ R_0 ++ M_σ`. -/
noncomputable def reflStageL (cS cU cP cDec : ECirc (WDL (2 ^ n) (hhE n p)))
    (σ : Fin (2 ^ n + 1)) : List (EOp Unit 1 (WHH n p)) :=
  EOps.adj (prepStageL n p cS cU cP cDec σ) ++
    EOps.ofCirc ((cRefl0 (2 ^ n) (hhE n p)).map Sum.inl) ++
    prepStageL n p cS cU cP cDec σ

/-- **Target-independent elementary Householder synthesis circuit** on `WHH n p`:
diagonal stage at `σ = 0`, followed by `2^n` reflections at `σ = 1, …, 2^n`. -/
noncomputable def hhElemCirc (cS cU cP cDec : ECirc (WDL (2 ^ n) (hhE n p))) :
    List (EOp Unit 1 (WHH n p)) :=
  diagStageL n p cP ++
    ((List.finRange (2 ^ n)).flatMap fun j => reflStageL n p cS cU cP cDec j.succ)

private theorem hh_ecompile_look_tgt {W A T : Type*} [DecidableEq W] [DecidableEq A] {K : ℕ}
    (conv : T → RCirc (CW W K A)) (os : List (EOp T K W)) :
    ∀ t tgt, EOp.look t tgt ∈ ecompile conv os → tgt = respEmb W K A := by
  induction os with
  | nil => intro t tgt h; simp [ecompile] at h
  | cons op rest ih =>
    cases op with
    | g e =>
      intro t tgt h
      simp only [ecompile, List.mem_cons] at h
      rcases h with hEq | hMem
      · cases hEq
      · exact ih t tgt hMem
    | look t0 tgt0 =>
      intro t tgt h
      simp only [ecompile, List.mem_append, List.mem_cons] at h
      rcases h with (hin | (hlook | hout)) | hrest
      · simp only [EOps.ofCirc, List.mem_map] at hin
        obtain ⟨_, _, hEq⟩ := hin; cases hEq
      · cases hlook; rfl
      · simp only [EOps.ofCirc, List.mem_map] at hout
        obtain ⟨_, _, hEq⟩ := hout; cases hEq
      · exact ih t tgt hrest

private theorem hh_mem_adj_look {W T : Type*} {K : ℕ} {os : List (EOp T K W)} {t : T} {tgt : Fin K ↪ W}
    (h : EOp.look t tgt ∈ EOps.adj os) : EOp.look t tgt ∈ os := by
  simp only [EOps.adj, List.mem_reverse, List.mem_map] at h
  obtain ⟨op, hop, hEq⟩ := h
  cases op with
  | g e => simp [EOp.adj] at hEq
  | look t' tgt' =>
    simp [EOp.adj] at hEq
    obtain ⟨rfl, rfl⟩ := hEq
    exact hop

/-- Every Boolean-oracle lookup in `hhElemCirc` (across the diagonal stage, every forward
state-preparation stage, and every adjoint state-preparation stage) targets the dedicated response
wire `respEmb`. -/
theorem hhElemCirc_look_tgt (cS cU cP cDec : ECirc (WDL (2 ^ n) (hhE n p))) :
    ∀ t tgt, EOp.look t tgt ∈ hhElemCirc n p cS cU cP cDec →
      tgt = respEmb (WDL (2 ^ n) (hhE n p) ⊕ PRef (2 ^ n) (hhE n p))
        (KD (2 ^ n) (hhE n p)) (Fin (n + 2)) := by
  intro t tgt h
  simp only [hhElemCirc, List.mem_append, List.mem_flatMap] at h
  rcases h with hD | ⟨j, _, hR⟩
  · exact hh_ecompile_look_tgt (convHH n p 0) ((diagOpsL n p cP).map (EOp.map inlEmb)) t tgt hD
  · simp only [reflStageL, List.mem_append] at hR
    rcases hR with (hAdj | hMid) | hPrep
    · exact hh_ecompile_look_tgt (convHH n p j.succ)
        ((dOpsL (2 ^ n) (hhE n p) cS cU cP cDec).map (EOp.map inlEmb)) t tgt (hh_mem_adj_look hAdj)
    · simp only [EOps.ofCirc, List.mem_map] at hMid
      obtain ⟨_, _, hEq⟩ := hMid; cases hEq
    · exact hh_ecompile_look_tgt (convHH n p j.succ)
        ((dOpsL (2 ^ n) (hhE n p) cS cU cP cDec).map (EOp.map inlEmb)) t tgt hPrep

/-! #### Query and gate counts -/

theorem EOps.looks_map {K : ℕ} {A B T' : Type*} (f : A ↪ B) :
    ∀ os : List (EOp T' K A), EOps.looks (os.map (EOp.map f)) = EOps.looks os
  | [] => rfl
  | .g _ :: os => EOps.looks_map f os
  | .look _ _ :: os => by simp [EOp.map, EOps.looks, EOps.looks_map f os]

theorem EOps.gates_map {K : ℕ} {A B T' : Type*} (f : A ↪ B) :
    ∀ os : List (EOp T' K A), EOps.gates (os.map (EOp.map f)) = EOps.gates os
  | [] => rfl
  | .g _ :: os => by simp [EOp.map, EOps.gates, EOps.gates_map f os]
  | .look _ _ :: os => EOps.gates_map f os

theorem EOps.looks_adj {T' : Type*} {K : ℕ} {W : Type*} [DecidableEq W] [Fintype W] :
    ∀ os : List (EOp T' K W), EOps.looks (EOps.adj os) = EOps.looks os
  | [] => rfl
  | .g e :: os => by
      rw [show EOp.g e :: os = [EOp.g e] ++ os from rfl, EOps.adj_append, EOps.looks_append,
          EOps.looks_adj os]; rfl
  | .look t tgt :: os => by
      rw [show EOp.look t tgt :: os = [EOp.look t tgt] ++ os from rfl, EOps.adj_append,
          EOps.looks_append, EOps.looks_adj os]
      simp [EOps.adj, EOp.adj, EOps.looks]

theorem EOps.gates_adj {T' : Type*} {K : ℕ} {W : Type*} [DecidableEq W] [Fintype W] :
    ∀ os : List (EOp T' K W), EOps.gates (EOps.adj os) = EOps.gates os
  | [] => rfl
  | .g e :: os => by
      rw [show EOp.g e :: os = [EOp.g e] ++ os from rfl, EOps.adj_append, EOps.gates_append,
          EOps.gates_adj os]
      simp [EOps.adj, EOp.adj, EOps.gates]
  | .look t tgt :: os => by
      rw [show EOp.look t tgt :: os = [EOp.look t tgt] ++ os from rfl, EOps.adj_append,
          EOps.gates_append, EOps.gates_adj os]
      simp [EOps.adj, EOp.adj, EOps.gates]

theorem EOps.looks_flatMap {T' : Type*} {K : ℕ} {W α : Type*} [DecidableEq W] [Fintype W]
    (f : α → List (EOp T' K W)) :
    ∀ l : List α, EOps.looks (l.flatMap f) = (l.map fun a => EOps.looks (f a)).sum
  | [] => rfl
  | a :: l => by simp [List.flatMap_cons, EOps.looks_append, EOps.looks_flatMap f l]

theorem EOps.gates_flatMap {T' : Type*} {K : ℕ} {W α : Type*} [DecidableEq W] [Fintype W]
    (f : α → List (EOp T' K W)) :
    ∀ l : List α, EOps.gates (l.flatMap f) = (l.map fun a => EOps.gates (f a)).sum
  | [] => rfl
  | a :: l => by simp [List.flatMap_cons, EOps.gates_append, EOps.gates_flatMap f l]

/-- **Exact query count**: `4 * 2^n + 2` Boolean queries. -/
theorem hhElemCirc_queries (cS cU cP cDec : ECirc (WDL (2 ^ n) (hhE n p))) :
    EOps.looks (hhElemCirc n p cS cU cP cDec) = 4 * 2 ^ n + 2 := by
  have hd : EOps.looks (diagStageL n p cP) = 2 := by
    rw [diagStageL, looks_ecompile, EOps.looks_map]
    simp [diagOpsL, EOps.looks_append, EOps.looks_ofCirc, EOps.looks]
  have hr : ∀ σ, EOps.looks (reflStageL n p cS cU cP cDec σ) = 4 := fun σ => by
    unfold reflStageL
    rw [EOps.looks_append, EOps.looks_append, EOps.looks_adj, EOps.looks_ofCirc,
        prepStageL, looks_ecompile, EOps.looks_map, looks_dOpsL]
  unfold hhElemCirc
  rw [EOps.looks_append, hd, EOps.looks_flatMap]
  simp only [hr, List.map_const', List.sum_replicate, List.length_finRange, smul_eq_mul]
  ring

/-- **Elementary gate count**: `≤ 4 * 10^7 * 2^n * K₂ (2^n) (hhE n p) * (L + 1)`. -/
theorem hhElemCirc_gates_le {L : ℕ} {cS cU cP cDec : ECirc (WDL (2 ^ n) (hhE n p))}
    (hS : cS.length ≤ 20000 * K₂ (2 ^ n) (hhE n p))
    (hU : cU.length ≤ 1000000 * K₂ (2 ^ n) (hhE n p) * (L + 1))
    (hP : cP.length ≤ 1000000 * K₂ (2 ^ n) (hhE n p) * (L + 1))
    (hDec : cDec.length ≤ lbsB (K₁ (2 ^ n))) :
    EOps.gates (hhElemCirc n p cS cU cP cDec) ≤
      4 * 10 ^ 7 * 2 ^ n * K₂ (2 ^ n) (hhE n p) * (L + 1) := by
  have hKD := KD_le (D := 2 ^ n) (e := hhE n p)
  have hg := K₂_ge (2 ^ n) (hhE n p)
  have hq := two_q_le_K₂ (D := 2 ^ n) (e := hhE n p)
  have hnK : n + 2 ≤ K₂ (2 ^ n) (hhE n p) := by
    have : K₁ (2 ^ n) = n := by unfold K₁; exact Nat.clog_pow 2 n (by norm_num)
    omega
  have hb : lbsB (K₁ (2 ^ n)) = 19 * (8 * (2 + 20 * (K₁ (2 ^ n) + 2)) + 5 * (2 * K₁ (2 ^ n))) := rfl
  rw [hb] at hDec
  set K := K₂ (2 ^ n) (hhE n p)
  set X := K * (L + 1)
  have hKX : K ≤ X := Nat.le_mul_of_pos_right K (Nat.succ_pos L)
  have hU' : cU.length ≤ 1000000 * X := by simpa [X, mul_assoc] using hU
  have hP' : cP.length ≤ 1000000 * X := by simpa [X, mul_assoc] using hP
  have hdiag : EOps.gates (diagStageL n p cP) ≤ 2000000 * X := by
    have h1 := gates_ecompile_le (conv := convHH n p 0) (c := n + 2)
      (length_convHH_le n p 0) ((diagOpsL n p cP).map (EOp.map inlEmb))
    rw [EOps.gates_map, EOps.looks_map] at h1
    have h2 : EOps.gates (diagOpsL n p cP) = cP.length := by
      simp [diagOpsL, EOps.gates_append, EOps.gates_ofCirc, EOps.gates]
    have h3 : EOps.looks (diagOpsL n p cP) = 2 := by
      simp [diagOpsL, EOps.looks_append, EOps.looks_ofCirc, EOps.looks]
    rw [h2, h3] at h1
    change EOps.gates (ecompile _ _) ≤ _
    omega
  have hprep : ∀ σ, EOps.gates (prepStageL n p cS cU cP cDec σ) ≤ 10000000 * X := fun σ => by
    have h1 := gates_ecompile_le (conv := convHH n p σ) (c := n + 2)
      (length_convHH_le n p σ) ((dOpsL (2 ^ n) (hhE n p) cS cU cP cDec).map (EOp.map inlEmb))
    rw [EOps.gates_map, EOps.looks_map, looks_dOpsL, gates_dOpsL] at h1
    have h0 := length_hadC (D := 2 ^ n) (e := hhE n p) (P := PoolDL (2 ^ n) (hhE n p))
    change EOps.gates (ecompile _ _) ≤ _
    omega
  have href : ∀ σ, EOps.gates (reflStageL n p cS cU cP cDec σ) ≤ 22000000 * X := fun σ => by
    unfold reflStageL
    rw [EOps.gates_append, EOps.gates_append, EOps.gates_adj, EOps.gates_ofCirc]
    have hmap : (ECirc.map (W' := WHH n p) Sum.inl (cRefl0 (2 ^ n) (hhE n p))).length =
        (cRefl0 (2 ^ n) (hhE n p)).length := List.length_map _
    rw [hmap]
    have hp := hprep σ
    have hr0 := length_cRefl0_le (2 ^ n) (hhE n p)
    omega
  have hsum : ((List.finRange (2 ^ n)).map fun j =>
      EOps.gates (reflStageL n p cS cU cP cDec j.succ)).sum ≤ 2 ^ n * (22000000 * X) := by
    have h1 := List.sum_le_length_nsmul
      ((List.finRange (2 ^ n)).map fun j => EOps.gates (reflStageL n p cS cU cP cDec j.succ))
      (22000000 * X) (fun _ hm => by
        obtain ⟨j, _, rfl⟩ := List.mem_map.1 hm; exact href j.succ)
    simpa [smul_eq_mul] using h1
  unfold hhElemCirc
  rw [EOps.gates_append, EOps.gates_flatMap]
  have h2n : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hXle : X ≤ 2 ^ n * X := Nat.le_mul_of_pos_left X h2n
  have hmul1 : 2 ^ n * (22000000 * X) = 22000000 * (2 ^ n * X) := by ring
  have hmul2 : 4 * 10 ^ 7 * 2 ^ n * K * (L + 1) = 40000000 * (2 ^ n * X) := by
    dsimp only [X]; ring
  rw [hmul1] at hsum
  rw [hmul2]
  omega

/-! ### 4. Intertwining on `cleanE * (refEnc).emb` and end-to-end operator-norm error -/

/-- Combined isometry `St (WDL) → St (WHH)` placing `PRef`, word buffer, address, and response clean. -/
def hhBaseEmb : Matrix (St (WHH n p)) (St (WDL (2 ^ n) (hhE n p))) ℂ :=
  cleanE * (refEnc (2 ^ n) (hhE n p)).emb

theorem hhBaseEmb_isometry : (hhBaseEmb n p)ᴴ * hhBaseEmb n p = 1 := by
  unfold hhBaseEmb
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc cleanEᴴ,
      ← cleanEnc_emb, cleanEnc.emb_isometry, Matrix.one_mul, (refEnc _ _).emb_isometry]

/-- Embedding `Fin (2^n) → St (WDL)` of logical states `gClean x`. -/
noncomputable def wdlEmb : Matrix (St (WDL (2 ^ n) (hhE n p))) (Fin (2 ^ n)) ℂ :=
  basisEmb fun x =>
    (dgEnc (2 ^ n) (hhE n p) (PoolDL (2 ^ n) (hhE n p))).enc
      (gClean (K₁ := K₁ (2 ^ n)) (K₂ := K₂ (2 ^ n) (hhE n p) + Kx (2 ^ n) (hhE n p))
        (Q := Qn (2 ^ n) (hhE n p)) x)

theorem wdlEmb_isometry : (wdlEmb n p)ᴴ * wdlEmb n p = 1 :=
  basisEmb_isometry fun x x' h => by
    have h1 := (dgEnc (2 ^ n) (hhE n p) (PoolDL (2 ^ n) (hhE n p))).enc_injective h
    exact congrArg (fun r : RegG (2 ^ n) (hhE n p) => r.1.1) h1

theorem hhEmbL_eq_mul : hhEmbL n p = hhBaseEmb n p * wdlEmb n p := by
  unfold hhEmbL hhBaseEmb wdlEmb cleanE Enc.emb
  rw [basisEmb_mul_basisEmb, basisEmb_mul_basisEmb]
  rfl

/-- Helper: `EOps.eval` of a circuit lifted via `inlEmb` intertwines `(refEnc).emb` cleanly. -/
theorem eval_map_inl_mul_refEnc {T' : Type*} {K : ℕ}
    (G : T' → St (WDL (2 ^ n) (hhE n p)) → Fin K → ZMod 2)
    (os : List (EOp T' K (WDL (2 ^ n) (hhE n p)))) :
    EOps.eval (fun t y => G t (y ∘ Sum.inl)) (os.map (EOp.map inlEmb)) *
        (refEnc (2 ^ n) (hhE n p)).emb =
      (refEnc (2 ^ n) (hhE n p)).emb * EOps.eval G os := by
  rw [EOps.eval_map_inl]
  ext y x
  simp only [Matrix.mul_apply, Enc.emb, basisEmb, Matrix.of_apply,
    Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, sumSt, refEnc]
  rw [Finset.sum_eq_single (Sum.elim x (fun _ => 0))]
  · simp only [↓reduceIte, mul_one]
    change (EOps.eval G os (fun w => y (Sum.inl w)) x *
        if (fun r => y (Sum.inr r)) = (fun _ => 0) then 1 else 0) =
      ∑ x', (if y = Sum.elim x' (fun _ => 0) then (1 : ℂ) else 0) * EOps.eval G os x' x
    by_cases hy : (fun r => y (Sum.inr r)) = (fun _ => 0)
    · have hy' : y = Sum.elim (fun w => y (Sum.inl w)) (fun _ => 0) := by
        funext v
        rcases v with w | r
        · rfl
        · exact congrFun hy r
      have hiff : ∀ x' : St (WDL (2 ^ n) (hhE n p)),
          (y = Sum.elim x' fun _ => 0) ↔ (fun w => y (Sum.inl w)) = x' := fun x' =>
        ⟨fun h => by rw [h]; rfl, fun h => by rw [hy', h]⟩
      simp only [hy, ↓reduceIte, mul_one, hiff, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ]
    · have hne : ∀ x' : St (WDL (2 ^ n) (hhE n p)), y ≠ Sum.elim x' fun _ => 0 := fun x' h =>
        hy (by funext r; exact congrFun h (Sum.inr r))
      simp [hy, hne]
  · intro j _ hj; simp [hj]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Compiled lifted circuit intertwines `hhBaseEmb`. -/
theorem ecompile_inl_intertwine (y : Fin (2 ^ n + 1) → Fin (2 ^ n) → QC)
    (κ : Fin (2 ^ n) → Fin (Bn (hhE n p))) (σ : Fin (2 ^ n + 1))
    (os : List (EOp Bool (KD (2 ^ n) (hhE n p)) (WDL (2 ^ n) (hhE n p))))
    (G : Bool → St (WDL (2 ^ n) (hhE n p)) → Fin (KD (2 ^ n) (hhE n p)) → ZMod 2)
    (hG : ∀ t xw rp, gHH n p y κ (αHH n p σ t (Sum.elim xw rp), Sum.elim xw rp) = G t xw) :
    EOps.eval (qWord (wordFn (gHH n p y κ))) (ecompile (convHH n p σ) (os.map (EOp.map inlEmb))) *
        hhBaseEmb n p =
      hhBaseEmb n p * EOps.eval G os := by
  have h1 := ecompile_correct (convHH_spec n p σ) (gHH n p y κ) (os.map (EOp.map inlEmb))
  have hGe : (fun t z => gHH n p y κ (αHH n p σ t z, z)) = (fun t z => G t (z ∘ Sum.inl)) := by
    funext t z
    have hz : z = Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) := by
      funext v; cases v <;> rfl
    conv_lhs => rw [hz]
    exact hG t (z ∘ Sum.inl) (z ∘ Sum.inr)
  rw [hhBaseEmb, ← Matrix.mul_assoc, h1, hGe, Matrix.mul_assoc,
      eval_map_inl_mul_refEnc n p G os, Matrix.mul_assoc]

/-- Adjoint of a compiled lifted circuit intertwines `hhBaseEmb` with the adjoint on `WDL`. -/
theorem ecompile_inl_adj_intertwine (y : Fin (2 ^ n + 1) → Fin (2 ^ n) → QC)
    (κ : Fin (2 ^ n) → Fin (Bn (hhE n p))) (σ : Fin (2 ^ n + 1))
    (os : List (EOp Bool (KD (2 ^ n) (hhE n p)) (WDL (2 ^ n) (hhE n p))))
    (G : Bool → St (WDL (2 ^ n) (hhE n p)) → Fin (KD (2 ^ n) (hhE n p)) → ZMod 2)
    (hG : ∀ t xw rp, gHH n p y κ (αHH n p σ t (Sum.elim xw rp), Sum.elim xw rp) = G t xw) :
    EOps.eval (qWord (wordFn (gHH n p y κ)))
        (EOps.adj (ecompile (convHH n p σ) (os.map (EOp.map inlEmb)))) * hhBaseEmb n p =
      hhBaseEmb n p * (EOps.eval G os)ᴴ := by
  rw [EOps.eval_adj]
  exact intertwine_adj (EOps.eval_mem_unitaryGroup _ _) (EOps.eval_mem_unitaryGroup _ _)
    (ecompile_inl_intertwine n p y κ σ os G hG)

/-- Zero reflection on `WHH n p` intertwines `hhBaseEmb` with `1 - 2 |0⟩⟨0|` on `WDL`. -/
theorem cRefl0_whh_intertwine (y : Fin (2 ^ n + 1) → Fin (2 ^ n) → QC)
    (κ : Fin (2 ^ n) → Fin (Bn (hhE n p))) :
    EOps.eval (qWord (wordFn (gHH n p y κ)))
        (EOps.ofCirc ((cRefl0 (2 ^ n) (hhE n p)).map Sum.inl)) * hhBaseEmb n p =
      hhBaseEmb n p * (1 - (2 : ℂ) • (ket (0 : St (WDL (2 ^ n) (hhE n p))) *
        (ket (0 : St (WDL (2 ^ n) (hhE n p))))ᴴ)) := by
  have h1 : EOps.eval (qWord (wordFn (gHH n p y κ)))
      (EOps.ofCirc ((cRefl0 (2 ^ n) (hhE n p)).map Sum.inl)) * cleanE =
      cleanE * (cRefl0 (2 ^ n) (hhE n p)).eval := by
    rw [EOps.eval_ofCirc]
    induction (cRefl0 (2 ^ n) (hhE n p)) with
    | nil =>
      change ECirc.eval ([] : ECirc (WHH n p)) * cleanE =
        cleanE * ECirc.eval ([] : ECirc (WDL (2 ^ n) (hhE n p) ⊕ PRef (2 ^ n) (hhE n p)))
      rw [ECirc.eval_nil, ECirc.eval_nil, Matrix.one_mul, Matrix.mul_one]
    | cons g gs ih =>
      change ECirc.eval (g.map Sum.inl :: ECirc.map Sum.inl gs) * cleanE =
        cleanE * ECirc.eval (g :: gs)
      rw [ECirc.eval_cons, ECirc.eval_cons, Matrix.mul_assoc,
          mat_map_inl_mul_cleanE, ← Matrix.mul_assoc, ih, Matrix.mul_assoc]
  have h2 := cRefl0_impl (2 ^ n) (hhE n p)
  have h2eq : (cRefl0 (2 ^ n) (hhE n p)).eval * (refEnc (2 ^ n) (hhE n p)).emb =
      (refEnc (2 ^ n) (hhE n p)).emb *
        (1 - (2 : ℂ) • (ket (0 : St (WDL (2 ^ n) (hhE n p))) *
          (ket (0 : St (WDL (2 ^ n) (hhE n p))))ᴴ)) :=
    sub_eq_zero.1 (norm_le_zero_iff.1 h2)
  rw [hhBaseEmb, ← Matrix.mul_assoc, h1, Matrix.mul_assoc, h2eq, Matrix.mul_assoc]

/-- Diagonal-stage word function on `WDL` at `σ = 0`. -/
def gDiagWDL (κ : Fin (2 ^ n) → Fin (Bn (hhE n p))) (_t : Bool)
    (xw : St (WDL (2 ^ n) (hhE n p))) : Fin (KD (2 ^ n) (hhE n p)) → ZMod 2 :=
  let x : Fin (2 ^ n) :=
    ⟨bitsNat fun j : Fin (K₁ (2 ^ n)) => xw (Sum.inl (Sum.inl (Sum.inl j))),
      bitsNat_K1_pow_lt n _⟩
  Fin.append (0 : Fin (K₁ (2 ^ n)) → ZMod 2)
    (Fin.append (recCode (K₂ (2 ^ n) (hhE n p)) (Qn (2 ^ n) (hhE n p)) (Bn (hhE n p)) (0, 0, κ x))
      (0 : Fin (Kx (2 ^ n) (hhE n p)) → ZMod 2))

/-- **Diagonal stage error**: `‖diagStageL * hhEmbL - hhEmbL * diagonal (hhB κ)‖ ≤ 2 * η * bP (hhE n p)`. -/
theorem diagStageL_err (y : Fin (2 ^ n + 1) → Fin (2 ^ n) → QC)
    (κ : Fin (2 ^ n) → Fin (Bn (hhE n p))) {cP : ECirc (WDL (2 ^ n) (hhE n p))} {η : ℝ}
    (hP : Impl (dgEnc (2 ^ n) (hhE n p) (PoolDL (2 ^ n) (hhE n p))) cP.eval
      (ctrl fun c : PCtl (Fin (2 ^ n)) (K₁ (2 ^ n)) (K₂ (2 ^ n) (hhE n p) + Kx (2 ^ n) (hhE n p)) =>
        binPhase (Bn (hhE n p)) (kFld (K₂ (2 ^ n) (hhE n p)) (Qn (2 ^ n) (hhE n p)) (Bn (hhE n p))
          (splitL c.2.2.1)) • (1 : Matrix (Fin (Qn (2 ^ n) (hhE n p)) × Bool)
            (Fin (Qn (2 ^ n) (hhE n p)) × Bool) ℂ)) (2 * η * bP (hhE n p))) :
    ‖EOps.eval (qWord (wordFn (gHH n p y κ))) (diagStageL n p cP) * hhEmbL n p -
        hhEmbL n p * diagonal (hhB κ)‖ ≤ 2 * η * bP (hhE n p) := by
  have hinter := ecompile_inl_intertwine n p y κ 0 (diagOpsL n p cP) (gDiagWDL n p κ)
    (fun t xw rp => gHH_at_zero n p y κ t xw rp)
  rw [hhEmbL_eq_mul, ← Matrix.mul_assoc, show diagStageL n p cP =
      ecompile (convHH n p 0) ((diagOpsL n p cP).map (EOp.map inlEmb)) from rfl,
      hinter, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_sub,
      norm_isometry_mul (hhBaseEmb_isometry n p)]
  -- Evaluate `diagOpsL` on `wdlEmb`
  set L := permMat ((wireLens (tgtL (2 ^ n) (hhE n p))).xorEquiv (gDiagWDL n p κ false))
  have hdiagEq : EOps.eval (gDiagWDL n p κ) (diagOpsL n p cP) = L * (cP.eval * L) := by
    simp only [diagOpsL, EOps.eval_append, EOps.eval_ofCirc, EOps.eval, Matrix.one_mul, L]
  rw [hdiagEq]
  -- Define loaded state `loadR x` in `RegG`
  let loadR : Fin (2 ^ n) → RegG (2 ^ n) (hhE n p) := fun x =>
    ((x, (0, (Fin.append (recCode (K₂ (2 ^ n) (hhE n p)) (Qn (2 ^ n) (hhE n p)) (Bn (hhE n p))
      (0, 0, κ x)) 0, 0))), (0, false))
  set E := dgEnc (2 ^ n) (hhE n p) (PoolDL (2 ^ n) (hhE n p))
  -- Action of lookup `L` on `E.enc r` for any `r : RegG`
  let gReg : RegG (2 ^ n) (hhE n p) → Fin (KD (2 ^ n) (hhE n p)) → ZMod 2 := fun r =>
    Fin.append 0 (Fin.append (recCode (K₂ (2 ^ n) (hhE n p)) (Qn (2 ^ n) (hhE n p))
      (Bn (hhE n p)) (0, 0, κ r.1.1)) 0)
  have hLx_tgt : ∀ r : RegG (2 ^ n) (hhE n p), gDiagWDL n p κ false (E.enc r) = gReg r := by
    intro r
    unfold gDiagWDL
    dsimp only [gReg]
    have hxNat : bitsNat (fun j : Fin (K₁ (2 ^ n)) => E.enc r (Sum.inl (Sum.inl (Sum.inl j)))) =
        r.1.1.val := by
      have heq : (fun j : Fin (K₁ (2 ^ n)) => E.enc r (Sum.inl (Sum.inl (Sum.inl j)))) =
          natBits (K₁ (2 ^ n)) r.1.1.val := by
        funext j; rw [dg_tgt]
      rw [heq, bitsNat_natBits (r.1.1.2.trans_le (card_le (2 ^ n)))]
    have hxEq : (⟨bitsNat fun j : Fin (K₁ (2 ^ n)) => E.enc r (Sum.inl (Sum.inl (Sum.inl j))),
        bitsNat_K1_pow_lt n _⟩ : Fin (2 ^ n)) = r.1.1 := Fin.ext hxNat
    rw [hxEq]
  have hL_clean : ∀ x : Fin (2 ^ n),
      (wireLens (tgtL (2 ^ n) (hhE n p))).xorEquiv (gDiagWDL n p κ false)
        (E.enc (gClean (K₁ := K₁ (2 ^ n)) (K₂ := K₂ (2 ^ n) (hhE n p) + Kx (2 ^ n) (hhE n p))
          (Q := Qn (2 ^ n) (hhE n p)) x)) = E.enc (loadR x) := by
    intro x
    have hlens := lensL_enc (D := 2 ^ n) (e := hhE n p) (P := PoolDL (2 ^ n) (hhE n p))
    rw [hlens.xor_enc' gReg hLx_tgt]
    congr 1
    change ((x, (splitL (Fin.append 0 0 + gReg _), (splitR (Fin.append 0 0 + gReg _), 0))), (0, false)) = loadR x
    have h0 : (Fin.append (0 : Fin (K₁ (2 ^ n)) → ZMod 2)
        (0 : Fin (K₂ (2 ^ n) (hhE n p) + Kx (2 ^ n) (hhE n p)) → ZMod 2)) = 0 := by
      funext i; exact Fin.addCases (fun _ => by simp) (fun _ => by simp) i
    rw [h0, zero_add]
    dsimp only [gReg, loadR]
    rw [splitL_append, splitR_append]
    rfl
  have hL_load : ∀ x : Fin (2 ^ n),
      (wireLens (tgtL (2 ^ n) (hhE n p))).xorEquiv (gDiagWDL n p κ false)
        (E.enc (loadR x)) =
      E.enc (gClean (K₁ := K₁ (2 ^ n)) (K₂ := K₂ (2 ^ n) (hhE n p) + Kx (2 ^ n) (hhE n p))
        (Q := Qn (2 ^ n) (hhE n p)) x) := by
    intro x
    have hlens := lensL_enc (D := 2 ^ n) (e := hhE n p) (P := PoolDL (2 ^ n) (hhE n p))
    rw [hlens.xor_enc' gReg hLx_tgt]
    congr 1
    set w := Fin.append (recCode (K₂ (2 ^ n) (hhE n p)) (Qn (2 ^ n) (hhE n p)) (Bn (hhE n p)) (0, 0, κ x))
      (0 : Fin (Kx (2 ^ n) (hhE n p)) → ZMod 2)
    change ((x, (splitL (Fin.append 0 w + Fin.append 0 w), (splitR (Fin.append 0 w + Fin.append 0 w), 0))), (0, false)) = _
    have hself : Fin.append (0 : Fin (K₁ (2 ^ n)) → ZMod 2) w + Fin.append 0 w = 0 := hh_add_self _
    rw [hself]
    rfl
  set Jload : Matrix (RegG (2 ^ n) (hhE n p)) (Fin (2 ^ n)) ℂ := basisEmb loadR
  have hJload : Jloadᴴ * Jload = 1 :=
    basisEmb_isometry fun x x' h => congrArg (fun r : RegG (2 ^ n) (hhE n p) => r.1.1) h
  have hL_emb1 : L * wdlEmb n p = E.emb * Jload := by
    rw [wdlEmb, Enc.emb, basisEmb_mul_basisEmb, permMat_mul_basisEmb]
    congr 1; funext x; exact hL_clean x
  have hL_emb2 : L * (E.emb * Jload) = wdlEmb n p := by
    rw [wdlEmb, Enc.emb, basisEmb_mul_basisEmb, permMat_mul_basisEmb]
    congr 1; funext x; exact hL_load x
  -- Ideal diagonal phase gate acts as `diagonal (hhB κ)` on `Jload`
  set P_id := ctrl fun c : PCtl (Fin (2 ^ n)) (K₁ (2 ^ n)) (K₂ (2 ^ n) (hhE n p) + Kx (2 ^ n) (hhE n p)) =>
    binPhase (Bn (hhE n p)) (kFld (K₂ (2 ^ n) (hhE n p)) (Qn (2 ^ n) (hhE n p)) (Bn (hhE n p))
      (splitL c.2.2.1)) • (1 : Matrix (Fin (Qn (2 ^ n) (hhE n p)) × Bool)
        (Fin (Qn (2 ^ n) (hhE n p)) × Bool) ℂ)
  have hPid_J : P_id * Jload = Jload * diagonal (hhB κ) := by
    refine hh_mul_basisEmb_of_eig P_id loadR (hhB κ) fun x => ?_
    have hk : kFld (K₂ (2 ^ n) (hhE n p)) (Qn (2 ^ n) (hhE n p)) (Bn (hhE n p))
        (splitL (loadR x).1.2.2.1) = ((κ x : ℕ) : ℤ) := by
      simp only [loadR, splitL_append, kFld, recDec_recCode (rec_fits (2 ^ n) (hhE n p))]
    show P_id * ket ((loadR x).1, (loadR x).2) = hhB κ x • ket ((loadR x).1, (loadR x).2)
    rw [ket_pair, ctrl_mul_ketC]
    simp only [hk, Matrix.smul_mul, Matrix.one_mul, ketC_smul, ← ket_pair, hhB]
  have hLmem : L ∈ unitaryGroup _ ℂ := permMat_mem_unitaryGroup _
  have hsub : L * (cP.eval * L) * wdlEmb n p - wdlEmb n p * diagonal (hhB κ) =
      L * ((cP.eval * E.emb - E.emb * P_id) * Jload) := by
    rw [Matrix.mul_assoc L (cP.eval * L), Matrix.mul_assoc cP.eval L, hL_emb1]
    have hrhs : wdlEmb n p * diagonal (hhB κ) = L * (E.emb * P_id * Jload) := by
      rw [Matrix.mul_assoc E.emb P_id, hPid_J, ← Matrix.mul_assoc E.emb,
          ← Matrix.mul_assoc L, hL_emb2]
    rw [hrhs, ← Matrix.mul_sub, ← Matrix.mul_assoc cP.eval E.emb, ← Matrix.sub_mul]
  rw [hsub, norm_unitary_mul hLmem]
  calc ‖(cP.eval * E.emb - E.emb * P_id) * Jload‖
      ≤ ‖cP.eval * E.emb - E.emb * P_id‖ * ‖Jload‖ := norm_mul_le' _ _
    _ ≤ (2 * η * bP (hhE n p)) * 1 :=
        mul_le_mul hP (norm_le_one_of_isometry hJload) (norm_nonneg _) hP.nonneg
    _ = 2 * η * bP (hhE n p) := mul_one _

/-- **One reflection stage error**: `‖reflStageL σ * hhEmbL - hhEmbL * refl (v σ)‖ ≤ 4 * 2^{-hhE n p}`. -/
theorem reflStageL_err (y : Fin (2 ^ n + 1) → Fin (2 ^ n) → QC)
    (κ : Fin (2 ^ n) → Fin (Bn (hhE n p)))
    {cS cU cP cDec : ECirc (WDL (2 ^ n) (hhE n p))} {η : ℝ}
    (hS : Impl (dgEnc (2 ^ n) (hhE n p) (PoolDL (2 ^ n) (hhE n p))) cS.eval
      (permMat (subPermg (Tg := Fin (2 ^ n)) (K₁ := K₁ (2 ^ n))
        (K₂ := K₂ (2 ^ n) (hhE n p) + Kx (2 ^ n) (hhE n p)) (Q := Qn (2 ^ n) (hhE n p))
        (dLF (2 ^ n) (hhE n p)))) 0)
    (hU : Impl (dgEnc (2 ^ n) (hhE n p) (PoolDL (2 ^ n) (hhE n p))) cU.eval
      (ctrl fun c : DCtl (2 ^ n) (hhE n p) => (recU (2 ^ n) (hhE n p) c.2.2.1)ᴴ)
      (6 * η * bF (hhE n p)))
    (hP : Impl (dgEnc (2 ^ n) (hhE n p) (PoolDL (2 ^ n) (hhE n p))) cP.eval
      (ctrl fun c : PCtl (Fin (2 ^ n)) (K₁ (2 ^ n)) (K₂ (2 ^ n) (hhE n p) + Kx (2 ^ n) (hhE n p)) =>
        binPhase (Bn (hhE n p)) (kFld (K₂ (2 ^ n) (hhE n p)) (Qn (2 ^ n) (hhE n p)) (Bn (hhE n p))
          (splitL c.2.2.1)) • (1 : Matrix (Fin (Qn (2 ^ n) (hhE n p)) × Bool)
            (Fin (Qn (2 ^ n) (hhE n p)) × Bool) ℂ)) (2 * η * bP (hhE n p)))
    (hDec : Impl (dgEnc (2 ^ n) (hhE n p) (PoolDL (2 ^ n) (hhE n p))) cDec.eval
      (decGateg (K₂ := K₂ (2 ^ n) (hhE n p) + Kx (2 ^ n) (hhE n p)) (Q := Qn (2 ^ n) (hhE n p))
        (code (2 ^ n))) 0)
    (hη : (8 * hhE n p + 44) * η ≤ (1 / 2 : ℝ) ^ hhE n p / 10)
    {σ : Fin (2 ^ n + 1)} (hσ : σ ≠ 0) {v : Fin (2 ^ n) → ℂ} (hv : ∑ x, ‖v x‖ ^ 2 = 1)
    (hy : ∑ x, ‖QC.toC (y σ x) - v x‖ ^ 2 ≤ ((1 / 2 : ℝ) ^ hhE n p / 10) ^ 2) :
    ‖EOps.eval (qWord (wordFn (gHH n p y κ))) (reflStageL n p cS cU cP cDec σ) * hhEmbL n p -
        hhEmbL n p * refl v‖ ≤ 4 * (1 / 2 : ℝ) ^ hhE n p := by
  set Gσ : Bool → St (WDL (2 ^ n) (hhE n p)) → Fin (KD (2 ^ n) (hhE n p)) → ZMod 2 :=
    fun t xw => wordsG (2 ^ n) (hhE n p) (y σ) t
      ((dgEnc (2 ^ n) (hhE n p) (PoolDL (2 ^ n) (hhE n p))).dec xw)
  have hM := ecompile_inl_intertwine n p y κ σ (dOpsL (2 ^ n) (hhE n p) cS cU cP cDec) Gσ
    (fun t xw rp => gHH_at_pos n p y κ hσ t xw rp)
  have hMadj := ecompile_inl_adj_intertwine n p y κ σ (dOpsL (2 ^ n) (hhE n p) cS cU cP cDec) Gσ
    (fun t xw rp => gHH_at_pos n p y κ hσ t xw rp)
  have hR0 := cRefl0_whh_intertwine n p y κ
  set Uσ := EOps.eval Gσ (dOpsL (2 ^ n) (hhE n p) cS cU cP cDec)
  have hUσ_mem : Uσ ∈ unitaryGroup _ ℂ := EOps.eval_mem_unitaryGroup _ _
  have hRefl_inter :
      EOps.eval (qWord (wordFn (gHH n p y κ))) (reflStageL n p cS cU cP cDec σ) * hhBaseEmb n p =
        hhBaseEmb n p * (1 - (2 : ℂ) • ((Uσ * ket (0 : St (WDL (2 ^ n) (hhE n p)))) *
          (Uσ * ket (0 : St (WDL (2 ^ n) (hhE n p))))ᴴ)) := by
    unfold reflStageL
    rw [EOps.eval_append, EOps.eval_append, Matrix.mul_assoc, Matrix.mul_assoc,
        show prepStageL n p cS cU cP cDec σ =
          ecompile (convHH n p σ) ((dOpsL (2 ^ n) (hhE n p) cS cU cP cDec).map (EOp.map inlEmb))
          from rfl,
        hMadj, ← Matrix.mul_assoc _ (hhBaseEmb n p), hR0, Matrix.mul_assoc (hhBaseEmb n p),
        ← Matrix.mul_assoc _ (hhBaseEmb n p), hM, Matrix.mul_assoc]
    congr 1
    rw [← Matrix.mul_assoc Uσ]
    exact householder_reflection hUσ_mem _
  rw [hhEmbL_eq_mul, ← Matrix.mul_assoc, hRefl_inter,
      Matrix.mul_assoc (hhBaseEmb n p) _ (wdlEmb n p),
      Matrix.mul_assoc (hhBaseEmb n p) (wdlEmb n p),
      ← Matrix.mul_sub, norm_isometry_mul (hhBaseEmb_isometry n p), hh_refl_eq_of_unit hv]
  refine (hh_refl_cmp (wdlEmb n p) (wdlEmb_isometry n p) (hh_unitary_ket hUσ_mem 0)
    (hh_col_isometry hv)).trans ?_
  -- Bound `‖Uσ * ket 0 - wdlEmb * hhCol v‖ ≤ (1/2)^(hhE n p)` via `dOpsL_wimpl` + `prepG_evalW_err`
  have hWimpl := (dOpsL_wimpl hS hU hP hDec).bound' prepG_isUnitary
    (wordsG (2 ^ n) (hhE n p) (y σ)) (G' := Gσ) (fun t r => by simp [Gσ, Enc.dec_enc])
  set E := dgEnc (2 ^ n) (hhE n p) (PoolDL (2 ^ n) (hhE n p))
  set g₀ := gClean (K₁ := K₁ (2 ^ n)) (K₂ := K₂ (2 ^ n) (hhE n p) + Kx (2 ^ n) (hhE n p))
    (Q := Qn (2 ^ n) (hhE n p)) (0 : Fin (2 ^ n))
  set T := ∑ x, v x • ket (gClean (K₁ := K₁ (2 ^ n))
    (K₂ := K₂ (2 ^ n) (hhE n p) + Kx (2 ^ n) (hhE n p)) (Q := Qn (2 ^ n) (hhE n p)) x)
  have h0eq : ket (0 : St (WDL (2 ^ n) (hhE n p))) = E.emb * ket g₀ := by
    rw [Enc.emb_mul_ket, dgEnc_gClean_zero]
  have hColEq : wdlEmb n p * hhCol v = E.emb * T := by
    dsimp only [T]
    rw [wdlEmb, hh_basisEmb_mul_col, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun x _ => by rw [Matrix.mul_smul, Enc.emb_mul_ket]
  have h1 : ‖Uσ * (E.emb * ket g₀) - E.emb * ((Dense.prepG (2 ^ n) (hhE n p)).evalW
      (wordsG (2 ^ n) (hhE n p) (y σ)) * ket g₀)‖ ≤
      6 * η * bF (hhE n p) + 2 * η * bP (hhE n p) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.sub_mul]
    have hk : ‖ket g₀‖ ≤ 1 := norm_le_one_of_isometry (ket_isometry _)
    have hW' : Impl E Uσ ((Dense.prepG (2 ^ n) (hhE n p)).evalW (wordsG (2 ^ n) (hhE n p) (y σ)))
        (6 * η * bF (hhE n p) + 2 * η * bP (hhE n p)) :=
      hWimpl.mono (le_of_eq (by ring))
    exact (norm_mul_le' _ _).trans (by
      simpa using mul_le_mul hW' hk (norm_nonneg _) hW'.nonneg)
  have h2 : ‖E.emb * ((Dense.prepG (2 ^ n) (hhE n p)).evalW
      (wordsG (2 ^ n) (hhE n p) (y σ)) * ket g₀) - E.emb * T‖ ≤
      9 / 10 * (1 / 2 : ℝ) ^ hhE n p := by
    rw [← Matrix.mul_sub, norm_isometry_mul E.emb_isometry]
    exact prepG_evalW_err v hv (y σ) hy
  have hprep : ‖Uσ * ket (0 : St (WDL (2 ^ n) (hhE n p))) - wdlEmb n p * hhCol v‖ ≤
      (1 / 2 : ℝ) ^ hhE n p := by
    rw [h0eq, hColEq]
    have htri := norm_sub_le_norm_sub_add_norm_sub (Uσ * (E.emb * ket g₀))
      (E.emb * ((Dense.prepG (2 ^ n) (hhE n p)).evalW (wordsG (2 ^ n) (hhE n p) (y σ)) * ket g₀))
      (E.emb * T)
    have hb : 6 * η * bF (hhE n p) + 2 * η * bP (hhE n p) = (8 * hhE n p + 44) * η := by
      unfold bF bP; push_cast; ring
    linarith
  linarith

/-- Telescoping product of `k` reflections on `WHH n p`. -/
theorem reflList_err (y : Fin (2 ^ n + 1) → Fin (2 ^ n) → QC)
    (κ : Fin (2 ^ n) → Fin (Bn (hhE n p)))
    {cS cU cP cDec : ECirc (WDL (2 ^ n) (hhE n p))} {η : ℝ}
    (hS : Impl (dgEnc (2 ^ n) (hhE n p) (PoolDL (2 ^ n) (hhE n p))) cS.eval
      (permMat (subPermg (Tg := Fin (2 ^ n)) (K₁ := K₁ (2 ^ n))
        (K₂ := K₂ (2 ^ n) (hhE n p) + Kx (2 ^ n) (hhE n p)) (Q := Qn (2 ^ n) (hhE n p))
        (dLF (2 ^ n) (hhE n p)))) 0)
    (hU : Impl (dgEnc (2 ^ n) (hhE n p) (PoolDL (2 ^ n) (hhE n p))) cU.eval
      (ctrl fun c : DCtl (2 ^ n) (hhE n p) => (recU (2 ^ n) (hhE n p) c.2.2.1)ᴴ)
      (6 * η * bF (hhE n p)))
    (hP : Impl (dgEnc (2 ^ n) (hhE n p) (PoolDL (2 ^ n) (hhE n p))) cP.eval
      (ctrl fun c : PCtl (Fin (2 ^ n)) (K₁ (2 ^ n)) (K₂ (2 ^ n) (hhE n p) + Kx (2 ^ n) (hhE n p)) =>
        binPhase (Bn (hhE n p)) (kFld (K₂ (2 ^ n) (hhE n p)) (Qn (2 ^ n) (hhE n p)) (Bn (hhE n p))
          (splitL c.2.2.1)) • (1 : Matrix (Fin (Qn (2 ^ n) (hhE n p)) × Bool)
            (Fin (Qn (2 ^ n) (hhE n p)) × Bool) ℂ)) (2 * η * bP (hhE n p)))
    (hDec : Impl (dgEnc (2 ^ n) (hhE n p) (PoolDL (2 ^ n) (hhE n p))) cDec.eval
      (decGateg (K₂ := K₂ (2 ^ n) (hhE n p) + Kx (2 ^ n) (hhE n p)) (Q := Qn (2 ^ n) (hhE n p))
        (code (2 ^ n))) 0)
    (hη : (8 * hhE n p + 44) * η ≤ (1 / 2 : ℝ) ^ hhE n p / 10)
    (v : Fin (2 ^ n + 1) → Fin (2 ^ n) → ℂ)
    (hv : ∀ σ, σ ≠ 0 → ∑ x, ‖v σ x‖ ^ 2 = 1)
    (hy : ∀ σ, σ ≠ 0 → ∑ x, ‖QC.toC (y σ x) - v σ x‖ ^ 2 ≤ ((1 / 2 : ℝ) ^ hhE n p / 10) ^ 2) :
    ∀ l : List (Fin (2 ^ n)),
      ‖EOps.eval (qWord (wordFn (gHH n p y κ)))
          (l.flatMap fun j => reflStageL n p cS cU cP cDec j.succ) * hhEmbL n p -
          hhEmbL n p * (l.reverse.map fun j => refl (v j.succ)).prod‖ ≤
        4 * (l.length : ℝ) * (1 / 2 : ℝ) ^ hhE n p
  | [] => by simp
  | j :: l => by
    have ih := reflList_err y κ hS hU hP hDec hη v hv hy l
    have hstep := reflStageL_err n p y κ hS hU hP hDec hη (Fin.succ_ne_zero j)
      (hv j.succ (Fin.succ_ne_zero j)) (hy j.succ (Fin.succ_ne_zero j))
    set A := EOps.eval (qWord (wordFn (gHH n p y κ)))
      (l.flatMap fun j' => reflStageL n p cS cU cP cDec j'.succ)
    set B := EOps.eval (qWord (wordFn (gHH n p y κ))) (reflStageL n p cS cU cP cDec j.succ)
    set P := (l.reverse.map fun j' => refl (v j'.succ)).prod
    set Q := refl (v j.succ)
    have hAmem : A ∈ unitaryGroup _ ℂ := EOps.eval_mem_unitaryGroup _ _
    have hQmem : Q ∈ unitaryGroup _ ℂ := hh_refl_mem (hv j.succ (Fin.succ_ne_zero j))
    have h1 : EOps.eval (qWord (wordFn (gHH n p y κ)))
        ((j :: l).flatMap fun j' => reflStageL n p cS cU cP cDec j'.succ) = A * B := by
      simp [List.flatMap_cons, EOps.eval_append, A, B]
    have h2 : ((j :: l).reverse.map fun j' => refl (v j'.succ)).prod = P * Q := by
      simp [List.reverse_cons, List.map_append, List.prod_append, P, Q]
    rw [h1, h2]
    have hsplit : A * B * hhEmbL n p - hhEmbL n p * (P * Q) =
        A * (B * hhEmbL n p - hhEmbL n p * Q) + (A * hhEmbL n p - hhEmbL n p * P) * Q := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel
    rw [hsplit]
    calc ‖A * (B * hhEmbL n p - hhEmbL n p * Q) + (A * hhEmbL n p - hhEmbL n p * P) * Q‖
        ≤ ‖A * (B * hhEmbL n p - hhEmbL n p * Q)‖ + ‖(A * hhEmbL n p - hhEmbL n p * P) * Q‖ :=
          norm_add_le _ _
      _ = ‖B * hhEmbL n p - hhEmbL n p * Q‖ + ‖A * hhEmbL n p - hhEmbL n p * P‖ := by
          rw [norm_unitary_mul hAmem, norm_mul_unitary hQmem]
      _ ≤ 4 * (1 / 2 : ℝ) ^ hhE n p + 4 * (l.length : ℝ) * (1 / 2 : ℝ) ^ hhE n p :=
          add_le_add hstep ih
      _ = 4 * (((j :: l).length : ℕ) : ℝ) * (1 / 2 : ℝ) ^ hhE n p := by
          simp only [List.length_cons, Nat.cast_add, Nat.cast_one]; ring

/-- **Whole elementary Householder circuit error against `Q * diagonal φ`**. -/
theorem hhElemCirc_err (y : Fin (2 ^ n + 1) → Fin (2 ^ n) → QC)
    (κ : Fin (2 ^ n) → Fin (Bn (hhE n p)))
    {cS cU cP cDec : ECirc (WDL (2 ^ n) (hhE n p))} {η : ℝ}
    (hS : Impl (dgEnc (2 ^ n) (hhE n p) (PoolDL (2 ^ n) (hhE n p))) cS.eval
      (permMat (subPermg (Tg := Fin (2 ^ n)) (K₁ := K₁ (2 ^ n))
        (K₂ := K₂ (2 ^ n) (hhE n p) + Kx (2 ^ n) (hhE n p)) (Q := Qn (2 ^ n) (hhE n p))
        (dLF (2 ^ n) (hhE n p)))) 0)
    (hU : Impl (dgEnc (2 ^ n) (hhE n p) (PoolDL (2 ^ n) (hhE n p))) cU.eval
      (ctrl fun c : DCtl (2 ^ n) (hhE n p) => (recU (2 ^ n) (hhE n p) c.2.2.1)ᴴ)
      (6 * η * bF (hhE n p)))
    (hP : Impl (dgEnc (2 ^ n) (hhE n p) (PoolDL (2 ^ n) (hhE n p))) cP.eval
      (ctrl fun c : PCtl (Fin (2 ^ n)) (K₁ (2 ^ n)) (K₂ (2 ^ n) (hhE n p) + Kx (2 ^ n) (hhE n p)) =>
        binPhase (Bn (hhE n p)) (kFld (K₂ (2 ^ n) (hhE n p)) (Qn (2 ^ n) (hhE n p)) (Bn (hhE n p))
          (splitL c.2.2.1)) • (1 : Matrix (Fin (Qn (2 ^ n) (hhE n p)) × Bool)
            (Fin (Qn (2 ^ n) (hhE n p)) × Bool) ℂ)) (2 * η * bP (hhE n p)))
    (hDec : Impl (dgEnc (2 ^ n) (hhE n p) (PoolDL (2 ^ n) (hhE n p))) cDec.eval
      (decGateg (K₂ := K₂ (2 ^ n) (hhE n p) + Kx (2 ^ n) (hhE n p)) (Q := Qn (2 ^ n) (hhE n p))
        (code (2 ^ n))) 0)
    (hη : (8 * hhE n p + 44) * η ≤ (1 / 2 : ℝ) ^ hhE n p / 10)
    (v : Fin (2 ^ n + 1) → Fin (2 ^ n) → ℂ)
    (hv : ∀ σ, σ ≠ 0 → ∑ x, ‖v σ x‖ ^ 2 = 1)
    (hy : ∀ σ, σ ≠ 0 → ∑ x, ‖QC.toC (y σ x) - v σ x‖ ^ 2 ≤ ((1 / 2 : ℝ) ^ hhE n p / 10) ^ 2)
    (φ : Fin (2 ^ n) → ℂ) {α : ℝ} (hφ : ∀ x, ‖binPhase (Bn (hhE n p)) ((κ x : ℕ) : ℤ) - φ x‖ ≤ α) :
    ‖EOps.eval (qWord (wordFn (gHH n p y κ))) (hhElemCirc n p cS cU cP cDec) * hhEmbL n p -
        hhEmbL n p * (((List.finRange (2 ^ n)).reverse.map fun j => refl (v j.succ)).prod *
          diagonal φ)‖ ≤
      4 * (2 ^ n : ℝ) * (1 / 2 : ℝ) ^ hhE n p + α + 2 * η * bP (hhE n p) := by
  set R := EOps.eval (qWord (wordFn (gHH n p y κ)))
    ((List.finRange (2 ^ n)).flatMap fun j => reflStageL n p cS cU cP cDec j.succ)
  set D_op := EOps.eval (qWord (wordFn (gHH n p y κ))) (diagStageL n p cP)
  set Q := ((List.finRange (2 ^ n)).reverse.map fun j => refl (v j.succ)).prod
  have hRmem : R ∈ unitaryGroup _ ℂ := EOps.eval_mem_unitaryGroup _ _
  have hQmem : Q ∈ unitaryGroup _ ℂ := by
    refine Submonoid.list_prod_mem _ fun M hM => ?_
    obtain ⟨j, _, rfl⟩ := List.mem_map.1 hM
    exact hh_refl_mem (hv j.succ (Fin.succ_ne_zero j))
  have hRerr : ‖R * hhEmbL n p - hhEmbL n p * Q‖ ≤ 4 * (2 ^ n : ℝ) * (1 / 2 : ℝ) ^ hhE n p := by
    have h := reflList_err n p y κ hS hU hP hDec hη v hv hy (List.finRange (2 ^ n))
    rw [List.length_finRange, Nat.cast_pow, Nat.cast_ofNat] at h
    exact h
  have hDerr := diagStageL_err n p y κ hP
  have hα : 0 ≤ α := (norm_nonneg _).trans (hφ ⟨0, Nat.two_pow_pos n⟩)
  have hb : ‖diagonal (hhB κ)‖ ≤ 1 :=
    hh_norm_diagonal_le zero_le_one fun x => by rw [hhB, norm_binPhase]
  have hd : ‖diagonal fun x => hhB κ x - φ x‖ ≤ α := hh_norm_diagonal_le hα hφ
  have hfull : EOps.eval (qWord (wordFn (gHH n p y κ))) (hhElemCirc n p cS cU cP cDec) = R * D_op := by
    unfold hhElemCirc; rw [EOps.eval_append]
  rw [hfull]
  have hdecomp : R * D_op * hhEmbL n p - hhEmbL n p * (Q * diagonal φ) =
      R * (D_op * hhEmbL n p - hhEmbL n p * diagonal (hhB κ)) +
      (R * hhEmbL n p - hhEmbL n p * Q) * diagonal (hhB κ) +
      hhEmbL n p * (Q * diagonal fun x => hhB κ x - φ x) := by
    rw [← diagonal_sub]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel
  rw [hdecomp]
  have h1 : ‖R * (D_op * hhEmbL n p - hhEmbL n p * diagonal (hhB κ))‖ ≤ 2 * η * bP (hhE n p) := by
    rw [norm_unitary_mul hRmem]; exact hDerr
  have h2 : ‖(R * hhEmbL n p - hhEmbL n p * Q) * diagonal (hhB κ)‖ ≤
      4 * (2 ^ n : ℝ) * (1 / 2 : ℝ) ^ hhE n p := by
    calc _ ≤ ‖R * hhEmbL n p - hhEmbL n p * Q‖ * ‖diagonal (hhB κ)‖ := norm_mul_le' _ _
      _ ≤ (4 * (2 ^ n : ℝ) * (1 / 2 : ℝ) ^ hhE n p) * 1 :=
          mul_le_mul hRerr hb (norm_nonneg _) (by positivity)
      _ = _ := mul_one _
  have h3 : ‖hhEmbL n p * (Q * diagonal fun x => hhB κ x - φ x)‖ ≤ α := by
    rw [norm_isometry_mul (hhEmbL_isometry n p), norm_unitary_mul hQmem]; exact hd
  have hadd := norm_add₃_le (a := R * (D_op * hhEmbL n p - hhEmbL n p * diagonal (hhB κ)))
    (b := (R * hhEmbL n p - hhEmbL n p * Q) * diagonal (hhB κ))
    (c := hhEmbL n p * (Q * diagonal fun x => hhB κ x - φ x))
  linarith

/-- Normalized Householder reflection vectors produced by the fixed-point QR. -/
noncomputable def hhNormVecs (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) QC)
    (σ : Fin (2 ^ n + 1)) (x : Fin (2 ^ n)) : ℂ :=
  if h : (σ : ℕ) = 0 then 0 else
    let j : Fin (2 ^ n) := ⟨2 ^ n - (σ : ℕ), by have := σ.2; omega⟩
    let w : Fin (2 ^ n) → ℂ := fun i => QC.toC ((qrRun (hhT n p) Uin).V i j)
    w x / (Real.sqrt (∑ i, ‖w i‖ ^ 2) : ℂ)

/-- **Elementary Householder synthesis error** for ANY vector approximation `y` within
`2^{-hhE n p}/10` of `hhNormVecs n p Uin` (works both for `hhVecs` and for computable
fixed-point normalized vectors). -/
theorem householder_elementary_of_vecs (hp : 1 ≤ p)
    (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (hU : U ∈ unitaryGroup (Fin (2 ^ n)) ℂ)
    (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) QC)
    (hin : ∀ i j, ‖QC.toC (Uin i j) - U i j‖ ≤ (1 / 64) * (1 / 2 : ℝ) ^ p / ((2 : ℝ) ^ n) ^ 2)
    (y : Fin (2 ^ n + 1) → Fin (2 ^ n) → QC)
    (hy : ∀ σ, σ ≠ 0 → ∑ x, ‖QC.toC (y σ x) - hhNormVecs n p Uin σ x‖ ^ 2 ≤
      ((1 / 2 : ℝ) ^ hhE n p / 10) ^ 2)
    {cS cU cP cDec : ECirc (WDL (2 ^ n) (hhE n p))} {η : ℝ}
    (hS : Impl (dgEnc (2 ^ n) (hhE n p) (PoolDL (2 ^ n) (hhE n p))) cS.eval
      (permMat (subPermg (Tg := Fin (2 ^ n)) (K₁ := K₁ (2 ^ n))
        (K₂ := K₂ (2 ^ n) (hhE n p) + Kx (2 ^ n) (hhE n p)) (Q := Qn (2 ^ n) (hhE n p))
        (dLF (2 ^ n) (hhE n p)))) 0)
    (hU' : Impl (dgEnc (2 ^ n) (hhE n p) (PoolDL (2 ^ n) (hhE n p))) cU.eval
      (ctrl fun c : DCtl (2 ^ n) (hhE n p) => (recU (2 ^ n) (hhE n p) c.2.2.1)ᴴ)
      (6 * η * bF (hhE n p)))
    (hP : Impl (dgEnc (2 ^ n) (hhE n p) (PoolDL (2 ^ n) (hhE n p))) cP.eval
      (ctrl fun c : PCtl (Fin (2 ^ n)) (K₁ (2 ^ n)) (K₂ (2 ^ n) (hhE n p) + Kx (2 ^ n) (hhE n p)) =>
        binPhase (Bn (hhE n p)) (kFld (K₂ (2 ^ n) (hhE n p)) (Qn (2 ^ n) (hhE n p)) (Bn (hhE n p))
          (splitL c.2.2.1)) • (1 : Matrix (Fin (Qn (2 ^ n) (hhE n p)) × Bool)
            (Fin (Qn (2 ^ n) (hhE n p)) × Bool) ℂ)) (2 * η * bP (hhE n p)))
    (hDec : Impl (dgEnc (2 ^ n) (hhE n p) (PoolDL (2 ^ n) (hhE n p))) cDec.eval
      (decGateg (K₂ := K₂ (2 ^ n) (hhE n p) + Kx (2 ^ n) (hhE n p)) (Q := Qn (2 ^ n) (hhE n p))
        (code (2 ^ n))) 0)
    (hη : (8 * hhE n p + 44) * η ≤ (1 / 2 : ℝ) ^ hhE n p / 10) :
    ‖EOps.eval (qWord (wordFn (gHH n p y (hhPhases n p Uin)))) (hhElemCirc n p cS cU cP cDec) *
        hhEmbL n p - hhEmbL n p * U‖ ≤ (1 / 2 : ℝ) ^ p := by
  have hNcast : ((2 ^ n : ℕ) : ℝ) = (2 : ℝ) ^ n := by push_cast; ring
  have h2n : (2 : ℝ) ^ n * (1 / 2) ^ n = 1 := by rw [← mul_pow]; norm_num
  obtain ⟨hNA, hAle, hε1⟩ := hh_numbers n p hp
  set ε : ℝ := (1 / 2 : ℝ) ^ p
  set A : ℝ := (1 / 2 : ℝ) ^ hhE n p
  have hA0 : 0 < A := by positivity
  -- Input error + QR guarantee (exact same calculation as `householder_synthesis`)
  have hδ0 : ‖cm Uin - U‖ ≤ A := by
    have h := norm_le_card_mul_of_entry_le (M := cm Uin - U)
      (h := (1 / 64) * (1 / 2 : ℝ) ^ p / ((2 : ℝ) ^ n) ^ 2) (by positivity)
      (fun i j => by simpa only [Matrix.sub_apply, cm_apply] using hin i j)
    refine h.trans (le_of_eq ?_)
    rw [hNcast]; field_simp; linarith [hNA]
  have htA : 2 ^ 10 * ((2 ^ n : ℕ) : ℝ) ^ 2 * (1 / 2 : ℝ) ^ hhT n p = A := by
    rw [hNcast, hhT, show A = (1 / 2 : ℝ) ^ hhE n p from rfl, hhE]
    have h2 : (1 / 2 : ℝ) ^ (p + 3 * n + 16) =
        (1 / 2) ^ (p + n + 6) * ((1 / 2) ^ n) ^ 2 * (1 / 2) ^ 10 := by
      rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; ring
    rw [h2]
    calc (2 : ℝ) ^ 10 * ((2 : ℝ) ^ n) ^ 2 * ((1 / 2) ^ (p + n + 6) * ((1 / 2) ^ n) ^ 2 * (1 / 2) ^ 10)
        = (1 / 2) ^ (p + n + 6) * ((2 : ℝ) ^ n * (1 / 2) ^ n) ^ 2 * ((2 : ℝ) ^ 10 * (1 / 2) ^ 10) := by ring
      _ = _ := by rw [h2n]; norm_num
  have hA4 : A ≤ 1 / 4 := by linarith
  obtain ⟨hup, hV, hQR⟩ := qrRun_spec Uin hU hδ0 hA4 (by rw [htA]; exact hA4)
  rw [htA, ← two_mul] at hQR
  have hVpos : ∀ j, 0 < ∑ i, ‖QC.toC ((qrRun (hhT n p) Uin).V i j)‖ ^ 2 :=
    fun j => by linarith [(hV j).1]
  set R := cm (qrRun (hhT n p) Uin).M
  set Q := qH (qrRun (hhT n p) Uin).V
  have hQ : Q ∈ unitaryGroup _ ℂ := hh_qH_mem _ hVpos
  have hδ5 : 2 * A ≤ 1 / 5 := by linarith
  have hRne := hh_diag_ne_zero hQ hU hup hQR hδ5
  have hTri := triangular_remainder_error hQ hU hup hQR hδ5
  -- Diagonal phase approximation bound `≤ A / 2`
  have hφ : ∀ x, ‖binPhase (Bn (hhE n p)) ((hhPhases n p Uin x : ℕ) : ℤ) -
      R x x / (‖R x x‖ : ℂ)‖ ≤ A / 2 := by
    intro x
    have hz : (qrRun (hhT n p) Uin).M x x ≠ 0 :=
      fun h => hRne x (by rw [show R x x = QC.toC ((qrRun (hhT n p) Uin).M x x) from rfl, h, QC.toC_zero])
    have hk : ((hhPhases n p Uin x : ℕ)) =
        angleIdx (prec (hhE n p)) (bP (hhE n p)) ((qrRun (hhT n p) Uin).M x x) := by
      rw [hhPhases, Fin.val_ofNat]
      exact Nat.mod_eq_of_lt (by unfold angleIdx; exact Nat.mod_lt _ (by positivity))
    have hprec : 7 ≤ prec (hhE n p) := by unfold prec; omega
    have hb : 1 ≤ bP (hhE n p) := by unfold bP; omega
    have hε1' : 28 * (1 / 2 : ℝ) ^ prec (hhE n p) ≤ 1 / 2 := by
      have : (1 / 2 : ℝ) ^ prec (hhE n p) ≤ (1 / 2) ^ 18 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by unfold prec; omega)
      norm_num at this ⊢; linarith
    have hpb := Dense.phase_budget (hhE n p)
    have hbε : ((bP (hhE n p) - 1 : ℕ) : ℝ) * (Real.pi * (28 * (1 / 2 : ℝ) ^ prec (hhE n p))) ≤
        Real.pi / 8 := by
      have hpi := Real.pi_gt_three
      have h0 : 0 ≤ Real.pi / 2 ^ bP (hhE n p) := by positivity
      have hr' : (1 / 2 : ℝ) ^ hhE n p ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    have := angleIdx_err hprec hb hz hbε hε1'
    rw [hk]
    exact this.trans (by linarith)
  -- Normalized vectors are unit and match `Q`
  have hv : ∀ σ, σ ≠ 0 → ∑ x, ‖hhNormVecs n p Uin σ x‖ ^ 2 = 1 := by
    intro σ hσ
    have hσ' : (σ : ℕ) ≠ 0 := fun h => hσ (Fin.ext h)
    have heq : hhNormVecs n p Uin σ = fun x =>
        QC.toC ((qrRun (hhT n p) Uin).V x ⟨2 ^ n - (σ : ℕ), by have := σ.2; omega⟩) /
        (Real.sqrt (∑ i, ‖QC.toC ((qrRun (hhT n p) Uin).V i
          ⟨2 ^ n - (σ : ℕ), by have := σ.2; omega⟩)‖ ^ 2) : ℂ) := by
      funext x; simp [hhNormVecs, hσ']
    rw [heq]; exact hh_normalize_unit (hVpos _)
  have hPv : ((List.finRange (2 ^ n)).reverse.map fun j : Fin (2 ^ n) =>
      refl (hhNormVecs n p Uin j.succ)).prod = Q := by
    rw [List.finRange_reverse, List.map_map, show Q = qH (qrRun (hhT n p) Uin).V from rfl, qH]
    congr 1
    refine List.map_congr_left fun j _ => ?_
    have hσ' : ((Fin.rev j).succ : ℕ) ≠ 0 := by simp
    have hj : (⟨2 ^ n - ((Fin.rev j).succ : ℕ), by have := (Fin.rev j).succ.2; omega⟩ : Fin (2 ^ n)) = j := by
      apply Fin.ext; simp [Fin.val_rev]; have := j.2; omega
    have heq : hhNormVecs n p Uin (Fin.rev j).succ = fun x =>
        QC.toC ((qrRun (hhT n p) Uin).V x j) /
        (Real.sqrt (∑ i, ‖QC.toC ((qrRun (hhT n p) Uin).V i j)‖ ^ 2) : ℂ) := by
      funext x; simp only [hhNormVecs, hσ', ↓reduceDIte, hj]
    simp only [Function.comp_apply, heq]
    exact hh_refl_normalize (hVpos j)
  have hCirc := hhElemCirc_err n p y (hhPhases n p Uin) hS hU' hP hDec hη
    (hhNormVecs n p Uin) hv hy (fun x => R x x / (‖R x x‖ : ℂ)) hφ
  rw [hPv] at hCirc
  have hη0 : 0 ≤ η := by
    have := hP.nonneg
    have hbP : (0 : ℝ) < bP (hhE n p) := by unfold bP; positivity
    nlinarith
  have hPerr : 2 * η * bP (hhE n p) ≤ A / 10 := by
    have hbP : 2 * (bP (hhE n p) : ℝ) ≤ 8 * hhE n p + 44 := by unfold bP; push_cast; linarith
    nlinarith
  have hs2 : Real.sqrt 2 ≤ 3 / 2 := by
    rw [show (3 / 2 : ℝ) = Real.sqrt ((3 / 2) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hD : Real.sqrt 2 * ((2 ^ n : ℕ) : ℝ) * (2 * (2 * A) + (2 * A) ^ 2) =
      Real.sqrt 2 * (ε / 64) * (2 * (2 + 2 * A)) := by
    rw [hNcast]
    calc Real.sqrt 2 * (2 : ℝ) ^ n * (2 * (2 * A) + (2 * A) ^ 2)
        = Real.sqrt 2 * ((2 : ℝ) ^ n * A) * (2 * (2 + 2 * A)) := by ring
      _ = _ := by rw [hNA]
  have h3 : Real.sqrt 2 * (ε / 64) * (2 * (2 + 2 * A)) ≤ (3 / 2) * (ε / 64) * (2 * (67 / 32)) := by
    have hin1 : 2 * (2 + 2 * A) ≤ 2 * (67 / 32) := by linarith
    have hsε : Real.sqrt 2 * (ε / 64) ≤ (3 / 2) * (ε / 64) :=
      mul_le_mul_of_nonneg_right hs2 (by positivity)
    exact mul_le_mul hsε hin1 (by positivity) (by positivity)
  calc _ ≤ ‖EOps.eval (qWord (wordFn (gHH n p y (hhPhases n p Uin))))
              (hhElemCirc n p cS cU cP cDec) * hhEmbL n p -
            hhEmbL n p * (Q * diagonal fun x => R x x / (‖R x x‖ : ℂ))‖ +
          ‖hhEmbL n p * (Q * diagonal fun x => R x x / (‖R x x‖ : ℂ)) - hhEmbL n p * U‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ = ‖EOps.eval (qWord (wordFn (gHH n p y (hhPhases n p Uin))))
              (hhElemCirc n p cS cU cP cDec) * hhEmbL n p -
            hhEmbL n p * (Q * diagonal fun x => R x x / (‖R x x‖ : ℂ))‖ +
          ‖Q * (diagonal fun x => R x x / (‖R x x‖ : ℂ)) - U‖ := by
        rw [← Matrix.mul_sub, norm_isometry_mul (hhEmbL_isometry n p)]
    _ ≤ (4 * (2 ^ n : ℝ) * A + A / 2 + 2 * η * bP (hhE n p)) +
        (Real.sqrt 2 * ((2 ^ n : ℕ) : ℝ) * (2 * (2 * A) + (2 * A) ^ 2) + 2 * A) :=
        add_le_add hCirc hTri
    _ ≤ ε := by rw [hD]; linarith

/-- **Elementary-gate Householder synthesis theorem (Proposition G.1)**:
for every rotation-synthesis bound `hRz`, there exist constants `c, k` such that for all `n` and
`p ≥ 1`, there is ONE target-independent elementary-gate (`H, T, T†, CNOT`) oracle circuit `circ`
on `WHH n p` satisfying:
1. `4 * 2^n + 2` Boolean queries;
2. `O(n + p)` total qubits (`≤ 500000 * (n + p + 1)`);
3. `O(2^n * (n + p + 1) * (ℓ_w + 1))` elementary gates;
4. for every `n`-qubit unitary `U`, every `Uin` within `(1/64) * 2^{-p} / (2^n)^2` entrywise, and
   every vector approximation `y` within `2^{-hhE n p}/10` of the normalized QR columns (in
   particular `hhVecs n p Uin`), `‖eval (qWord (wordFn (gHH n p y (hhPhases n p Uin)))) circ * hhEmbL - hhEmbL * U‖ ≤ 2^{-p}`. -/
theorem householder_elementary_synthesis (hRz : RzSynth) :
    ∃ (c : ℝ) (k : ℕ), ∀ (n p : ℕ), 1 ≤ p →
      ∃ circ : List (EOp Unit 1 (WHH n p)),
        EOps.looks circ = 4 * 2 ^ n + 2 ∧
        (∀ t tgt, EOp.look t tgt ∈ circ →
          tgt = respEmb (WDL (2 ^ n) (hhE n p) ⊕ PRef (2 ^ n) (hhE n p))
            (KD (2 ^ n) (hhE n p)) (Fin (n + 2))) ∧
        Fintype.card (WHH n p) ≤ 500000 * (n + p + 1) ∧
        EOps.gates circ ≤
          4 * 10 ^ 7 * 2 ^ n * K₂ (2 ^ n) (hhE n p) *
            (⌈c * (Real.logb 2 (10 * (8 * hhE n p + 44) * 2 ^ hhE n p) + 1) ^ k⌉₊ + 1) ∧
        ∀ (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ), U ∈ unitaryGroup (Fin (2 ^ n)) ℂ →
          ∀ (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) QC),
            (∀ i j, ‖QC.toC (Uin i j) - U i j‖ ≤
              (1 / 64) * (1 / 2 : ℝ) ^ p / ((2 : ℝ) ^ n) ^ 2) →
          ∀ (y : Fin (2 ^ n + 1) → Fin (2 ^ n) → QC),
            (∀ σ, σ ≠ 0 → ∑ x, ‖QC.toC (y σ x) - hhNormVecs n p Uin σ x‖ ^ 2 ≤
              ((1 / 2 : ℝ) ^ hhE n p / 10) ^ 2) →
          ‖EOps.eval (qWord (wordFn (gHH n p y (hhPhases n p Uin)))) circ * hhEmbL n p -
              hhEmbL n p * U‖ ≤ (1 / 2 : ℝ) ^ p := by
  obtain ⟨c, k, hw⟩ := hRz.words
  refine ⟨c, k, fun n p hp => ?_⟩
  set e := hhE n p
  set η : ℝ := (1 / 2 : ℝ) ^ e / (10 * (8 * e + 44)) with hη
  have hden : (0 : ℝ) < 10 * (8 * e + 44) := by positivity
  have hη0 : 0 < η := div_pos (by positivity) hden
  have hη1 : η ≤ 1 := by
    rw [hη, div_le_one hden]
    have h1 : (1 / 2 : ℝ) ^ e ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h2 : (1 : ℝ) ≤ 10 * (8 * e + 44) := by have := (Nat.cast_nonneg e : (0 : ℝ) ≤ e); linarith
    linarith
  obtain ⟨wd, hok, hlen⟩ := hw η hη0 hη1
  have hinv : 1 / η = 10 * (8 * e + 44) * 2 ^ e := by
    rw [hη, one_div_div, div_eq_mul_inv, one_div, inv_pow, inv_inv]
  rw [hinv] at hlen
  have hK := (K₂_ge (2 ^ n) e).1
  obtain ⟨AS, _, hAS, hcS⟩ := subLG_lin (D := 2 ^ n) (e := e)
  obtain ⟨AU, _, hAU, hcU⟩ := udLG_lin (D := 2 ^ n) (e := e) hok hlen
  obtain ⟨AP, _, hAP, hcP⟩ := phLG_lin (D := 2 ^ n) (e := e) hok hlen
  obtain ⟨AD, _, hAD, hcD⟩ := decLG_lin (D := 2 ^ n) (e := e)
  obtain ⟨cS, lS, iS⟩ := hcS (PoolDL (2 ^ n) e) (embFin (hAS.trans (by omega)))
  obtain ⟨cU, lU, iU⟩ := hcU (PoolDL (2 ^ n) e) (embFin (hAU.trans (by omega)))
  obtain ⟨cP, lP, iP⟩ := hcP (PoolDL (2 ^ n) e) (embFin (hAP.trans (by omega)))
  obtain ⟨cD, lD, iD⟩ := hcD (PoolDL (2 ^ n) e) (embFin (hAD.trans (by omega)))
  refine ⟨hhElemCirc n p cS cU cP cD, hhElemCirc_queries n p cS cU cP cD,
    hhElemCirc_look_tgt n p cS cU cP cD,
    card_WHH_le n p, hhElemCirc_gates_le n p lS lU lP lD,
    fun U hU Uin hin y hy => householder_elementary_of_vecs n p hp U hU Uin hin y hy
      iS iU iP iD ?_⟩
  apply le_of_eq
  rw [hη]
  have h8 : (8 * (e : ℝ) + 44) ≠ 0 := by positivity
  dsimp only [e] at h8 ⊢
  field_simp

end HouseCirc

end MinorCov

end LinearQuerySynthesis

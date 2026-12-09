/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.PaperRoute.S5.Build

/-!
# Appendix F, Theorem F.1, block B: the entry stage

`Spec_B_entry` (`S5/Build.lean`) is proved here along column by column on basis states: the selection of `Ā_{aj}` from the loaded column,
the load of the row `B̄_{a,:}`, the dot product `y_a = Ā_{aj} + B̄_{a,:} w` (eq. (F.9)), the clear
of the row, and the scaling by the constant word of `γ√k'`.

## Structure

* Generic facts: the Toffoli ladder `mcx` on basis states (`clRun_mcx`), and relabelled circuits
  on basis columns (`liftMat_mul_basisCols`, the relabel/ket step).
* Basis states with ancilla values (`mkSt`), the equality flag (`clRun_eqF`), gate lists on one
  word register (`clRun_regList`), blocks on distinct registers (`clRun_outerReg`) and the label
  scans in which only the block of the current output index acts (`clRun_labels`).
* The stages on basis columns: `sel_stage` (`selT`), `row_stage` (`rowT`, load and clear, as an
  XOR with the stored row), `dot_stage` (`dotT`, `s` multiply–accumulates by `MulSem`),
  `scale_stage` (`scaleT`), and the resulting words `words_eq` (`entWords`).

Helpers live in the namespace `SpecBEntryPf`; only `Col.Spec_B_entry_holds` is exported for the
assembly. No hypothesis is added: the only premise used is the multiply–accumulate semantics
`MulSem mul g` of the statement.
-/

open scoped Matrix

namespace LinearQuerySynthesis

namespace Sec6

open LinearQuerySynthesis.Gates

namespace SpecBEntryPf

open Matrix Col

/-! ### Generic facts on classical runs -/

section Generic

variable {W : Type*} [DecidableEq W]

theorem clRun_cons (g : Gate W) (c : Circ W) (y : W → Bool) :
    clRun (g :: c) y = clRun c (clFun g y) := rfl

/-- **The Toffoli ladder** flips the target by the AND of the controls and restores its clean
ancillas. -/
theorem clRun_mcx (t : W) : ∀ (as cs : List W) (y : W → Bool), (∀ x ∈ as, y x = false) →
    t ∉ cs → t ∉ as → (∀ x ∈ as, x ∉ cs) → as.Nodup → cs.length ≤ as.length + 1 →
    clRun (mcx cs t as) y = Function.update y t (xor (y t) (cs.all y))
  | _, [], y, _, _, _, _, _, _ => by
    simp [mcx, clRun, clFun]
  | _, [c], y, _, _, _, _, _, _ => by
    simp [mcx, clRun, clFun, Gate.cnotFun]
  | [], _ :: _ :: _, _, _, _, _, _, _, hl => by simp at hl
  | a :: as, c₁ :: c₂ :: cs, y, h0, ht, hta, hdis, hnd, hl => by
    simp only [List.mem_cons, not_or] at ht hta
    rw [List.nodup_cons] at hnd
    have ha := hdis a List.mem_cons_self
    simp only [List.mem_cons, not_or] at ha
    have h0a : y a = false := h0 a List.mem_cons_self
    set y1 := clFun (Gate.CCX c₁ c₂ a) y with hy1
    have hy1' : y1 = Function.update y a (y c₁ && y c₂) := by
      rw [hy1]; simp only [clFun, Gate.ccxFun, h0a, Bool.false_xor]
    have ih := clRun_mcx t as (a :: cs) y1
      (fun x hx => by
        rw [hy1', Function.update_of_ne (by rintro rfl; exact hnd.1 hx)]
        exact h0 x (List.mem_cons_of_mem _ hx))
      (by simp only [List.mem_cons, not_or]; exact ⟨hta.1, ht.2.2⟩) hta.2
      (fun x hx => by
        have := hdis x (List.mem_cons_of_mem _ hx)
        simp only [List.mem_cons, not_or] at this ⊢
        exact ⟨by rintro rfl; exact hnd.1 hx, this.2.2⟩) hnd.2
      (by simp only [List.length_cons] at hl ⊢; omega)
    have hall : cs.all y1 = cs.all y := by
      have hx' : ∀ x ∈ cs, y1 x = y x := fun x hx => by
        rw [hy1']; exact Function.update_of_ne (by rintro rfl; exact ha.2.2 hx) _ _
      apply Bool.eq_iff_iff.2
      simp only [List.all_eq_true]
      exact forall₂_congr fun x hx => by rw [hx' x hx]
    show clRun (mcx (a :: cs) t as ++ [Gate.CCX c₁ c₂ a]) y1 = _
    rw [clRun_append, ih]
    simp only [clRun, clFun, Gate.ccxFun, List.all_cons, hall]
    rw [hy1']
    funext w
    simp only [Function.update_apply]
    by_cases hwa : w = a
    · subst hwa
      simp [Ne.symm hta.1, Ne.symm ha.1, Ne.symm ha.2.1, Ne.symm ht.1, Ne.symm ht.2.1, h0a]
    · by_cases hwt : w = t
      · subst hwt
        simp [hta.1, Bool.and_assoc]
      · simp [hwa, hwt]

omit [DecidableEq W] in
/-- The Toffoli ladder is classical. -/
theorem isCl_mcx (t : W) : ∀ (as cs : List W), ∀ g ∈ mcx cs t as, IsCl g
  | _, [] => by simp [mcx, IsCl]
  | _, [_] => by simp [mcx, IsCl]
  | [], _ :: _ :: _ => by simp [mcx]
  | a :: as, c₁ :: c₂ :: cs => by
    intro g hg
    simp only [mcx, List.mem_cons, List.mem_append, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | hg | rfl
    · trivial
    · exact isCl_mcx t as (a :: cs) g hg
    · trivial

/-- **Relabelling on basis columns**: if `M` maps the restriction of each column to the range of
`f` as a basis state, and the new column agrees with the old one off that range, then
`liftMat f M` maps the basis columns accordingly. -/
theorem liftMat_mul_basisCols {W' ι : Type*} [Fintype W] [Fintype W'] [DecidableEq W']
    {f : W → W'} (M : Matrix (W → Bool) (W → Bool) ℂ) (F G : ι → W' → Bool)
    (hM : ∀ p, M * ket (F p ∘ f) = ket (G p ∘ f))
    (hoff : ∀ p w', (∀ w, f w ≠ w') → G p w' = F p w') :
    liftMat f M * basisCols F = basisCols G := by
  ext x p
  simp only [Matrix.mul_apply, basisCols, Matrix.of_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hMp : ∀ u, M u (F p ∘ f) = if u = G p ∘ f then 1 else 0 := fun u => by
    have := congrFun (congrFun (hM p) u) ()
    simpa [Matrix.mul_apply, ket, Matrix.of_apply] using this
  simp only [liftMat, Matrix.of_apply, hMp]
  by_cases hx : x = G p
  · subst hx
    rw [ite_eq_left (fun w' hw' => hoff p w' hw'), ite_eq_left rfl, ite_eq_left rfl]
  · rw [ite_eq_right hx]
    split_ifs with h1 h2
    · exfalso
      apply hx
      funext w'
      by_cases hr : ∃ w, f w = w'
      · obtain ⟨w, rfl⟩ := hr
        exact congrFun h2 w
      · push Not at hr
        rw [h1 w' hr, hoff p w' hr]
    · rfl
    · rfl

end Generic

variable {b k s h m P t wM wR wP : ℕ}

/-! ### Distinct registers -/

theorem rBr_ne_rY (i : Fin s) : (rBr i : WordReg s h m t) ≠ rY := by simp [rBr, rY, rMisc]
theorem rZv_ne_rY (τ : Fin (t + 1)) (i : Fin s) : (rZv τ i : WordReg s h m t) ≠ rY := by
  simp [rZv, rY, rMisc]
theorem rAj_ne_rY (a : Fin m → Bool) : (rAj a : WordReg s h m t) ≠ rY := by simp [rAj, rY, rMisc]
theorem rYs_ne_rY : (rYs : WordReg s h m t) ≠ rY := by simp [rYs, rY, rMisc]
theorem rCst_ne_rY : (rCst : WordReg s h m t) ≠ rY := by simp [rCst, rY, rMisc]
theorem rCst_ne_rYs : (rCst : WordReg s h m t) ≠ rYs := by simp [rCst, rYs, rMisc]
theorem rBr_ne_rZv (τ : Fin (t + 1)) (i i' : Fin s) : (rBr i : WordReg s h m t) ≠ rZv τ i' := by
  simp [rBr, rZv]

/-! ### Enumerations -/

theorem labels_eq (m : ℕ) :
    labels m = (List.finRange (2 ^ m)).map fun v : Fin (2 ^ m) => binCode m v := by
  simp only [labels]
  simp only [List.bind_eq_flatMap, List.pure_def, ← List.map_eq_flatMap, List.map_map]
  rfl

theorem nodup_labels (m : ℕ) : (labels m).Nodup := by
  rw [labels_eq]
  exact List.Nodup.map (fun u v huv => Fin.ext (binCode_injective u.2 v.2 huv))
    (List.nodup_finRange _)

/-- Every output label occurs in the scan (`binCode` is a bijection onto the labels). -/
theorem mem_labels (a : Fin m → Bool) : a ∈ labels m := by
  have hinj : Function.Injective (fun v : Fin (2 ^ m) => binCode m v) :=
    fun u v huv => Fin.ext (binCode_injective u.2 v.2 huv)
  have hbij := ((Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, by simp⟩)
  obtain ⟨v, hv⟩ := hbij.2 a
  rw [labels_eq]
  exact List.mem_map.2 ⟨v, List.mem_finRange v, hv⟩

theorem mem_wordBits {n : ℕ} (c : CWord n) : c ∈ wordBits n := by
  rcases c with ⟨_ | _, i⟩ <;> simp [wordBits]

theorem nodup_wordBits (n : ℕ) : (wordBits n).Nodup := by
  rw [wordBits, List.nodup_append]
  refine ⟨List.Nodup.map (fun i i' e => by simpa using e) (List.nodup_finRange n),
    List.Nodup.map (fun i i' e => by simpa using e) (List.nodup_finRange n), ?_⟩
  intro x hx y hy
  simp only [List.mem_map] at hx hy
  obtain ⟨i, -, rfl⟩ := hx
  obtain ⟨i', -, rfl⟩ := hy
  simp

/-! ### Basis states with ancilla values -/

/-- The basis state with label `λ`, column code `jc`, output index `a`, flag `f`, ancillas `an`,
word registers `wd`, phase words `pw`, and every scratch wire zero. -/
def mkSt (l : Fin b → Bool) (jc a : Fin m → Bool) (f : Bool) (an : Fin (m + 1) → Bool)
    (wd : WordReg s h m t → CWord (wl P) → Bool) (pw : Fin s → CWord (P + 2) → Bool) :
    Wire b s h m P t wM wR wP → Bool :=
  Sum.elim l <| Sum.elim jc <| Sum.elim a <| Sum.elim (fun _ => f) <| Sum.elim an <|
    Sum.elim (fun p => wd p.1 p.2) <| Sum.elim (fun p => pw p.1 p.2) fun _ => false

theorem mkState_eq (l : Fin b → Bool) (jc a : Fin m → Bool) (f : Bool)
    (wd : WordReg s h m t → CWord (wl P) → Bool) (pw : Fin s → CWord (P + 2) → Bool) :
    (mkState l jc a f wd pw : Wire b s h m P t wM wR wP → Bool) =
      mkSt l jc a f (fun _ => false) wd pw := rfl

section MkSt

variable (l : Fin b → Bool) (jc a : Fin m → Bool) (f : Bool) (an : Fin (m + 1) → Bool)
  (wd : WordReg s h m t → CWord (wl P) → Bool) (pw : Fin s → CWord (P + 2) → Bool)

@[simp] theorem mkSt_wA (i : Fin m) :
    (mkSt l jc a f an wd pw : Wire b s h m P t wM wR wP → Bool) (wA i) = a i := rfl
@[simp] theorem mkSt_wAnc (i : Fin (m + 1)) :
    (mkSt l jc a f an wd pw : Wire b s h m P t wM wR wP → Bool) (wAnc i) = an i := rfl
@[simp] theorem mkSt_wWd (r : WordReg s h m t) (c : CWord (wl P)) :
    (mkSt l jc a f an wd pw : Wire b s h m P t wM wR wP → Bool) (wWd r c) = wd r c := rfl

theorem update_mkSt_wA (i : Fin m) (v : Bool) :
    Function.update (mkSt l jc a f an wd pw : Wire b s h m P t wM wR wP → Bool) (wA i) v =
      mkSt l jc (Function.update a i v) f an wd pw := by
  simp only [mkSt, wA, Sum.update_elim_inr, Sum.update_elim_inl]

set_option synthInstance.maxSize 8192 in
theorem update_mkSt_wAnc (i : Fin (m + 1)) (v : Bool) :
    Function.update (mkSt l jc a f an wd pw : Wire b s h m P t wM wR wP → Bool) (wAnc i) v =
      mkSt l jc a f (Function.update an i v) wd pw := by
  simp only [mkSt, wAnc, wk, Sum.update_elim_inr, Sum.update_elim_inl]

set_option synthInstance.maxSize 8192 in
theorem update_mkSt_wWd (r : WordReg s h m t) (c : CWord (wl P)) (v : Bool) :
    Function.update (mkSt l jc a f an wd pw : Wire b s h m P t wM wR wP → Bool) (wWd r c) v =
      mkSt l jc a f an (Function.update wd r (Function.update (wd r) c v)) pw := by
  have e : Function.update (fun p : WordReg s h m t × CWord (wl P) => wd p.1 p.2) (r, c) v =
      fun p => Function.update wd r (Function.update (wd r) c v) p.1 p.2 := by
    funext ⟨r', c'⟩
    simp only [Function.update_apply, Prod.mk.injEq]
    by_cases hr : r' = r
    · subst hr; simp [Function.update_apply]
    · simp [hr]
  simp only [mkSt, wWd, wk, Sum.update_elim_inr, Sum.update_elim_inl, e]

end MkSt

/-! ### Classical blocks on the basis states -/

section Blocks

theorem clRun_xIfZero_aux (l : Fin b → Bool) (jc : Fin m → Bool) (f : Bool)
    (an : Fin (m + 1) → Bool) (wd : WordReg s h m t → CWord (wl P) → Bool)
    (pw : Fin s → CWord (P + 2) → Bool) (c : Fin m → Bool) (L : List (Fin m)) (hL : L.Nodup) :
    ∀ a : Fin m → Bool,
    clRun (L.filterMap fun i => if c i then none else some (Gate.X (wA i)))
        (mkSt l jc a f an wd pw : Wire b s h m P t wM wR wP → Bool) =
      mkSt l jc (fun i => if i ∈ L ∧ c i = false then !a i else a i) f an wd pw := by
  induction L with
  | nil => intro a; simp [clRun]
  | cons i L ih =>
    intro a
    rw [List.nodup_cons] at hL
    rw [List.filterMap_cons]
    by_cases hci : c i = true
    · simp only [hci, ite_true]
      rw [ih hL.2 a]
      congr 5
      funext i'
      by_cases hi : i' = i
      · subst hi; simp [hci]
      · simp [hi]
    · simp only [hci, Bool.false_eq_true, ite_false]
      rw [clRun_cons, clFun, update_mkSt_wA, ih hL.2]
      congr 5
      funext i'
      by_cases hi : i' = i
      · subst hi; simp [hL.1, hci]
      · simp [hi]

theorem clRun_xIfZero (l : Fin b → Bool) (jc : Fin m → Bool) (f : Bool)
    (an : Fin (m + 1) → Bool) (wd : WordReg s h m t → CWord (wl P) → Bool)
    (pw : Fin s → CWord (P + 2) → Bool) (c a : Fin m → Bool) :
    clRun (xIfZero wA c) (mkSt l jc a f an wd pw : Wire b s h m P t wM wR wP → Bool) =
      mkSt l jc (fun i => if c i then a i else !a i) f an wd pw := by
  rw [xIfZero, clRun_xIfZero_aux l jc f an wd pw c _ (List.nodup_finRange m)]
  congr 5
  funext i
  cases c i <;> simp

theorem all_ofFn_wA (l : Fin b → Bool) (jc : Fin m → Bool) (f : Bool)
    (an : Fin (m + 1) → Bool) (wd : WordReg s h m t → CWord (wl P) → Bool)
    (pw : Fin s → CWord (P + 2) → Bool) (c a : Fin m → Bool) :
    (List.ofFn (wA : Fin m → Wire b s h m P t wM wR wP)).all
        (mkSt l jc (fun i => if c i then a i else !a i) f an wd pw) = decide (a = c) := by
  apply Bool.eq_iff_iff.2
  simp only [List.all_eq_true, List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff,
    mkSt_wA, decide_eq_true_iff, funext_iff]
  exact forall_congr' fun i => by cases a i <;> cases c i <;> simp

/-- **The equality flag**: on a state whose ladder ancillas are zero, `eqF wA c`
flips the equality flag `anc 0` exactly when the output index is `c`, and restores the rest. -/
theorem clRun_eqF (l : Fin b → Bool) (jc : Fin m → Bool) (f : Bool)
    (an : Fin (m + 1) → Bool) (wd : WordReg s h m t → CWord (wl P) → Bool)
    (pw : Fin s → CWord (P + 2) → Bool) (c a : Fin m → Bool) (han : ∀ i : Fin m, an i.succ = false) :
    clRun (eqF wA c) (mkSt l jc a f an wd pw : Wire b s h m P t wM wR wP → Bool) =
      mkSt l jc a f (Function.update an 0 (xor (an 0) (decide (a = c)))) wd pw := by
  have h0 : ∀ x ∈ (ancs : List (Wire b s h m P t wM wR wP)),
      mkSt l jc (fun i => if c i then a i else !a i) f an wd pw x = false := by
    simp only [ancs, List.mem_map]
    rintro x ⟨i, -, rfl⟩
    exact han i
  have ht : (wAnc 0 : Wire b s h m P t wM wR wP) ∉ List.ofFn wA := by
    simp [List.mem_ofFn, wA, wAnc, wk]
  have hta : (wAnc 0 : Wire b s h m P t wM wR wP) ∉ ancs := by
    simp [ancs, wAnc, wk, Fin.succ_ne_zero]
  have hdis : ∀ x ∈ (ancs : List (Wire b s h m P t wM wR wP)), x ∉ List.ofFn wA := by
    simp [ancs, List.mem_ofFn, wA, wAnc, wk]
  have hnd : (ancs : List (Wire b s h m P t wM wR wP)).Nodup :=
    List.Nodup.map (fun i i' e => by simpa [wAnc, wk] using e) (List.nodup_finRange m)
  have hl : (List.ofFn (wA : Fin m → Wire b s h m P t wM wR wP)).length ≤
      (ancs : List (Wire b s h m P t wM wR wP)).length + 1 := by
    simp [ancs]
  rw [eqF, eqFlag, clRun_append, clRun_append, clRun_xIfZero,
    clRun_mcx (wAnc 0) ancs (List.ofFn wA) _ h0 ht hta hdis hnd hl, mkSt_wAnc, all_ofFn_wA,
    update_mkSt_wAnc, clRun_xIfZero]
  congr 5
  funext i
  cases c i <;> simp

/-- A list of gates, gate `c` flipping bit `c` of the word register `r` by a value read off the
other registers. -/
theorem clRun_regList (l : Fin b → Bool) (jc a : Fin m → Bool) (f : Bool)
    (an : Fin (m + 1) → Bool) (pw : Fin s → CWord (P + 2) → Bool) (r : WordReg s h m t)
    (G : CWord (wl P) → Circ (Wire b s h m P t wM wR wP))
    (V : CWord (wl P) → (WordReg s h m t → CWord (wl P) → Bool) → Bool)
    (hG : ∀ c wd, clRun (G c) (mkSt l jc a f an wd pw) =
      mkSt l jc a f an (Function.update wd r (Function.update (wd r) c (xor (wd r c) (V c wd)))) pw)
    (hV : ∀ c wd u, V c (Function.update wd r u) = V c wd) (L : List (CWord (wl P)))
    (hL : L.Nodup) : ∀ wd, clRun (L.flatMap G) (mkSt l jc a f an wd pw) =
      mkSt l jc a f an
        (Function.update wd r (fun c => if c ∈ L then xor (wd r c) (V c wd) else wd r c)) pw := by
  induction L with
  | nil =>
    intro wd
    simp only [List.flatMap_nil, clRun, List.not_mem_nil, ite_false, Function.update_eq_self]
  | cons c L ih =>
    intro wd
    rw [List.nodup_cons] at hL
    rw [List.flatMap_cons, clRun_append, hG, ih hL.2, Function.update_idem]
    congr 2
    funext c'
    simp only [Function.update_self, hV, List.mem_cons]
    by_cases h1 : c' = c
    · subst h1; simp [hL.1]
    · simp [h1]

set_option synthInstance.maxSize 8192 in
/-- Blocks on distinct word registers. -/
theorem clRun_outerReg (l : Fin b → Bool) (jc a : Fin m → Bool) (f : Bool)
    (an : Fin (m + 1) → Bool) (pw : Fin s → CWord (P + 2) → Bool) {ι : Type*}
    (R : ι → WordReg s h m t) (hR : Function.Injective R)
    (B : ι → Circ (Wire b s h m P t wM wR wP))
    (U : WordReg s h m t → (CWord (wl P) → Bool) → CWord (wl P) → Bool)
    (hB : ∀ i wd, clRun (B i) (mkSt l jc a f an wd pw) =
      mkSt l jc a f an (Function.update wd (R i) (U (R i) (wd (R i)))) pw)
    (L : List ι) (hL : L.Nodup) : ∀ wd, clRun (L.flatMap B) (mkSt l jc a f an wd pw) =
      mkSt l jc a f an (fun r => if r ∈ L.map R then U r (wd r) else wd r) pw := by
  induction L with
  | nil => intro wd; simp [clRun]
  | cons i L ih =>
    intro wd
    rw [List.nodup_cons] at hL
    rw [List.flatMap_cons, clRun_append, hB, ih hL.2]
    congr 2
    funext r
    by_cases hr : r = R i
    · subst hr
      have : R i ∉ L.map R := by simpa [hR.eq_iff] using hL.1
      simp [this]
    · simp [hr]

/-- A scan over the output labels in which only the block of the current label acts. -/
theorem clRun_labels (l : Fin b → Bool) (jc a : Fin m → Bool) (f : Bool)
    (pw : Fin s → CWord (P + 2) → Bool) (B : (Fin m → Bool) → Circ (Wire b s h m P t wM wR wP))
    (Φ : (WordReg s h m t → CWord (wl P) → Bool) → WordReg s h m t → CWord (wl P) → Bool)
    (hB : ∀ a₀ wd, clRun (B a₀) (mkSt l jc a f (fun _ => false) wd pw) =
      mkSt l jc a f (fun _ => false) (if a = a₀ then Φ wd else wd) pw)
    (L : List (Fin m → Bool)) (hL : L.Nodup) :
    ∀ wd, clRun (L.flatMap B) (mkSt l jc a f (fun _ => false) wd pw) =
      mkSt l jc a f (fun _ => false) (if a ∈ L then Φ wd else wd) pw := by
  induction L with
  | nil => intro wd; simp [clRun]
  | cons a₀ L ih =>
    intro wd
    rw [List.nodup_cons] at hL
    rw [List.flatMap_cons, clRun_append, hB]
    by_cases ha : a = a₀
    · subst ha
      rw [ite_eq_left rfl, ih hL.2, ite_eq_right hL.1, ite_eq_left List.mem_cons_self]
    · rw [ite_eq_right ha, ih hL.2]
      simp [ha]

end Blocks

/-! ### Column states and the words of the stages -/

/-- The column states with word data `wd` and phase words `pw`. -/
def stF (wd : Sm b k m → WordReg s h m t → CWord (wl P) → Bool)
    (pw : Sm b k m → Fin s → CWord (P + 2) → Bool) :
    Sm b k m → Wire b s h m P t wM wR wP → Bool :=
  fun p => mkState p.1.1 (binCode m p.1.2) p.2.1 p.2.2 (wd p) (pw p)

theorem JW_eq (wd : Sm b k m → WordReg s h m t → CWord (wl P) → Bool)
    (pw : Sm b k m → Fin s → CWord (P + 2) → Bool) :
    (JW wd pw : Matrix (Wire b s h m P t wM wR wP → Bool) (Sm b k m) ℂ) = basisCols (stF wd pw) :=
  rfl

/-- After the selection: `y ← y ⊕ Ā_{a,:}` in the entry word. -/
def selW (a : Fin m → Bool) (wd : WordReg s h m t → CWord (wl P) → Bool) :
    WordReg s h m t → CWord (wl P) → Bool :=
  Function.update wd rY (fun c => xor (wd rY c) (wd (rAj a) c))

/-- The stored bits of the row `B̄_{a₀,:}`, on the row registers. -/
def rowW (mem : ColMem k s h m P → Bool) (a₀ : Fin m → Bool) :
    WordReg s h m t → CWord (wl P) → Bool :=
  Sum.elim (fun _ _ => false) <| Sum.elim (fun _ _ => false) <| Sum.elim (fun _ _ => false) <|
    Sum.elim (fun _ _ => false) <| Sum.elim (fun _ _ => false) <| Sum.elim (fun _ _ => false) <|
    Sum.elim (fun i c => mem (mBit (eB a₀ i) c)) fun _ _ => false

/-- After a row scan: the row registers XORed with the stored row `B̄_{a,:}`. -/
def rowU (mem : ColMem k s h m P → Bool) (a : Fin m → Bool)
    (wd : WordReg s h m t → CWord (wl P) → Bool) : WordReg s h m t → CWord (wl P) → Bool :=
  fun r c => xor (wd r c) (rowW mem a r c)

/-- After the dot product: `y ← y ⊞ ⊞_i g(B̄_{ai}, w_i)`. -/
def dotU (g : (CWord (wl P) → Bool) → (CWord (wl P) → Bool) → ℤ × ℤ)
    (wd : WordReg s h m t → CWord (wl P) → Bool) : WordReg s h m t → CWord (wl P) → Bool :=
  Function.update wd rY ((List.finRange s).foldl
    (fun acc i => cwAdd (wl P) acc (g (wd (rBr i)) (wd (rZv (Fin.last t) i)))) (wd rY))

/-- After the scaling: `y_s ← y_s ⊞ g(c ⊕ cst, y)`, the constant register restored. -/
def scU (g : (CWord (wl P) → Bool) → (CWord (wl P) → Bool) → ℤ × ℤ) (cst : CWord (wl P) → Bool)
    (wd : WordReg s h m t → CWord (wl P) → Bool) : WordReg s h m t → CWord (wl P) → Bool :=
  Function.update wd rYs (cwAdd (wl P) (wd rYs) (g (fun c => xor (wd rCst c) (cst c)) (wd rY)))

/-! ### The selection, the row scan and the constant on one basis state -/

theorem ancs_clean (a₀ a : Fin m → Bool) (i : Fin m) :
    (Function.update (fun _ => false) 0 (xor false (decide (a = a₀))) : Fin (m + 1) → Bool)
      i.succ = false := by
  simp [Fin.succ_ne_zero]

theorem anc_restored (a₀ a : Fin m → Bool) :
    (Function.update (Function.update (fun _ => false) 0 (xor false (decide (a = a₀))))
      0 (xor (Function.update (fun _ => false) 0 (xor false (decide (a = a₀))) 0)
        (decide (a = a₀))) : Fin (m + 1) → Bool) = fun _ => false := by
  funext i
  by_cases hi : i = 0 <;> simp [hi]

/-- **One block of the selection** ("selecting the `a`th entry of the loaded column"):
the flag `[a = a₀]`, the Toffolis from it and `Ā_{a₀ j}` into the entry word, the flag
uncomputed. -/
theorem clRun_selBlk (l : Fin b → Bool) (jc : Fin m → Bool) (f : Bool)
    (pw : Fin s → CWord (P + 2) → Bool) (a a₀ : Fin m → Bool)
    (wd : WordReg s h m t → CWord (wl P) → Bool) :
    clRun (eqF wA a₀ ++
        (wordBits (wl P)).map (fun c => Gate.CCX (wAnc 0) (wWd (rAj a₀) c) (wWd rY c)) ++
        eqF wA a₀)
      (mkSt l jc a f (fun _ => false) wd pw : Wire b s h m P t wM wR wP → Bool) =
      mkSt l jc a f (fun _ => false) (if a = a₀ then selW a wd else wd) pw := by
  rw [clRun_append, clRun_append, clRun_eqF l jc f _ wd pw a₀ a (fun _ => rfl),
    List.map_eq_flatMap,
    clRun_regList l jc a f _ pw rY _
      (fun c wd => Function.update (fun _ => false) 0 (xor false (decide (a = a₀))) 0 &&
        wd (rAj a₀) c) ?hG ?hV _ (nodup_wordBits _),
    clRun_eqF l jc f _ _ pw a₀ a (ancs_clean a₀ a)]
  case hG =>
    intro c wd
    simp only [clRun, clFun, Gate.ccxFun, mkSt_wWd, mkSt_wAnc, update_mkSt_wWd]
    rfl
  case hV =>
    intro c wd u
    simp only [Function.update_of_ne (rAj_ne_rY a₀)]
  congr 2
  · exact anc_restored a₀ a
  · by_cases ha : a = a₀
    · subst ha
      simp [selW, mem_wordBits]
    · simp [ha, mem_wordBits]

theorem rowW_of_not_mem (mem : ColMem k s h m P → Bool) (a₀ : Fin m → Bool)
    (r : WordReg s h m t) (hr : r ∉ (List.finRange s).map rBr) (c : CWord (wl P)) :
    rowW mem a₀ r c = false := by
  rcases r with r | r | r | r | r | r | r | r
  any_goals rfl
  exact absurd (List.mem_map.2 ⟨r, List.mem_finRange r, rfl⟩) hr

set_option synthInstance.maxSize 8192 in
/-- **One block of the row scan** ("a transformed row `B̄_{a,:}` can be loaded and
cleared"): the flag `[a = a₀]`, a CNOT from it to every bit of the row register whose stored bit
of `B̄_{a₀,:}` is one, the flag uncomputed. -/
theorem clRun_rowBlk (l : Fin b → Bool) (jc : Fin m → Bool) (f : Bool)
    (pw : Fin s → CWord (P + 2) → Bool) (mem : ColMem k s h m P → Bool) (a a₀ : Fin m → Bool)
    (wd : WordReg s h m t → CWord (wl P) → Bool) :
    clRun (eqF wA a₀ ++
        ((List.finRange s).flatMap fun i => (wordBits (wl P)).flatMap fun c =>
          MGate.inst mem (MGate.ctl (mBit (eB a₀ i) c) (Gate.CNOT (wAnc 0) (wWd (rBr i) c)))) ++
        eqF wA a₀)
      (mkSt l jc a f (fun _ => false) wd pw : Wire b s h m P t wM wR wP → Bool) =
      mkSt l jc a f (fun _ => false) (if a = a₀ then rowU mem a wd else wd) pw := by
  set an1 : Fin (m + 1) → Bool := Function.update (fun _ => false) 0 (xor false (decide (a = a₀)))
    with han1
  have hinner : ∀ i wd', clRun ((wordBits (wl P)).flatMap fun c =>
        MGate.inst mem (MGate.ctl (mBit (eB a₀ i) c) (Gate.CNOT (wAnc 0) (wWd (rBr i) c))))
        (mkSt l jc a f an1 wd' pw : Wire b s h m P t wM wR wP → Bool) =
      mkSt l jc a f an1 (Function.update wd' (rBr i)
        (fun c => xor (wd' (rBr i) c) (an1 0 && rowW mem a₀ (rBr i : WordReg s h m t) c))) pw := by
    intro i wd'
    rw [clRun_regList l jc a f an1 pw (rBr i) _ (fun c _ => an1 0 && mem (mBit (eB a₀ i) c)) ?hG
      (fun _ _ _ => rfl) _ (nodup_wordBits _)]
    case hG =>
      intro c wd
      cases hm : mem (mBit (eB a₀ i) c)
      · simp [MGate.inst, hm, clRun]
      · simp only [MGate.inst, hm, ite_true, clRun, clFun, Gate.cnotFun, mkSt_wWd, mkSt_wAnc,
          update_mkSt_wWd, Bool.and_true]
    congr 2
    funext c
    simp only [mem_wordBits, ite_true]
    rfl
  rw [clRun_append, clRun_append, clRun_eqF l jc f _ wd pw a₀ a (fun _ => rfl),
    clRun_outerReg l jc a f an1 pw rBr (fun i i' e => by simpa [rBr] using e) _
      (fun (r : WordReg s h m t) u c => xor (u c) (an1 0 && rowW mem a₀ r c)) hinner _
      (List.nodup_finRange s),
    clRun_eqF l jc f _ _ pw a₀ a (ancs_clean a₀ a)]
  congr 2
  · exact anc_restored a₀ a
  · funext r
    by_cases ha : a = a₀
    · subst ha
      simp only [han1, ite_true]
      funext c
      split_ifs with hr
      · rfl
      · show wd r c = xor (wd r c) (rowW mem a r c)
        rw [rowW_of_not_mem mem a r hr c, Bool.xor_false]
    · simp only [han1, ha, ite_false]
      split_ifs <;> simp

/-- **The constant word** `γ√k'` loaded into (or cleared from) its register. -/
theorem clRun_cstT (l : Fin b → Bool) (jc a : Fin m → Bool) (f : Bool)
    (an : Fin (m + 1) → Bool) (pw : Fin s → CWord (P + 2) → Bool) (cst : CWord (wl P) → Bool)
    (wd : WordReg s h m t → CWord (wl P) → Bool) :
    clRun (cstT cst) (mkSt l jc a f an wd pw : Wire b s h m P t wM wR wP → Bool) =
      mkSt l jc a f an (Function.update wd rCst (fun c => xor (wd rCst c) (cst c))) pw := by
  rw [cstT, List.filterMap_eq_flatMap_toList,
    clRun_regList l jc a f an pw rCst _ (fun c _ => cst c) ?hG (fun _ _ _ => rfl) _
      (nodup_wordBits _)]
  case hG =>
    intro c wd
    cases hc : cst c
    · simp [clRun]
    · simp only [ite_true, Option.toList_some, clRun, clFun, mkSt_wWd, update_mkSt_wWd,
        Bool.xor_true]
  congr 2
  funext c
  simp [mem_wordBits]

/-! ### Classical gates -/

theorem isCl_xIfZero {W : Type*} {n : ℕ} (reg : Fin n → W) (c : Fin n → Bool) :
    ∀ g ∈ xIfZero reg c, IsCl g := by
  intro g hg
  simp only [xIfZero, List.mem_filterMap] at hg
  obtain ⟨i, -, hi⟩ := hg
  split_ifs at hi
  cases hi
  trivial

theorem isCl_eqF (c : Fin m → Bool) :
    ∀ g ∈ (eqF wA c : Circ (Wire b s h m P t wM wR wP)), IsCl g := by
  intro g hg
  simp only [eqF, eqFlag, List.mem_append] at hg
  rcases hg with (hg | hg) | hg
  exacts [isCl_xIfZero _ _ g hg, isCl_mcx _ _ _ g hg, isCl_xIfZero _ _ g hg]

theorem isCl_selT : ∀ g ∈ (selT : Circ (Wire b s h m P t wM wR wP)), IsCl g := by
  intro g hg
  simp only [selT, List.mem_flatMap, List.mem_append, List.mem_map] at hg
  obtain ⟨a₀, -, (hg | ⟨c, -, rfl⟩) | hg⟩ := hg
  · exact isCl_eqF _ g hg
  · trivial
  · exact isCl_eqF _ g hg

theorem isCl_cstT (cst : CWord (wl P) → Bool) :
    ∀ g ∈ (cstT cst : Circ (Wire b s h m P t wM wR wP)), IsCl g := by
  intro g hg
  simp only [cstT, List.mem_filterMap] at hg
  obtain ⟨c, -, hc⟩ := hg
  split_ifs at hc
  cases hc
  trivial

theorem inst_flatMap' {W M α : Type*} (L : List α) (F : α → MCirc W M) (mem : M → Bool) :
    MCirc.inst (L.flatMap F) mem = L.flatMap fun x => (F x).inst mem := by
  simp [MCirc.inst, List.flatMap_assoc]

theorem inst_map' {W M α : Type*} (L : List α) (F : α → MGate W M) (mem : M → Bool) :
    MCirc.inst (L.map F) mem = L.flatMap fun x => (F x).inst mem := by
  simp [MCirc.inst, List.flatMap_map]

/-- The row scan for the memory contents `mem`. -/
theorem rowT_inst (mem : ColMem k s h m P → Bool) :
    (rowT : TM b k s h m P t wM wR wP).inst mem = (labels m).flatMap fun a₀ => eqF wA a₀ ++
      ((List.finRange s).flatMap fun i => (wordBits (wl P)).flatMap fun c =>
        MGate.inst mem (MGate.ctl (mBit (eB a₀ i) c) (Gate.CNOT (wAnc 0) (wWd (rBr i) c)))) ++
      eqF wA a₀ := by
  simp only [rowT, inst_flatMap', inst_append', inst_lift, inst_map']

theorem isCl_rowT (mem : ColMem k s h m P → Bool) :
    ∀ g ∈ (rowT : TM b k s h m P t wM wR wP).inst mem, IsCl g := by
  rw [rowT_inst]
  intro g hg
  simp only [List.mem_flatMap, List.mem_append] at hg
  obtain ⟨a₀, -, (hg | ⟨i, -, c, -, hg⟩) | hg⟩ := hg
  · exact isCl_eqF _ g hg
  · simp only [MGate.inst] at hg
    split_ifs at hg
    · rw [List.mem_singleton] at hg; subst hg; trivial
    · simp at hg
  · exact isCl_eqF _ g hg

/-! ### The multiply–accumulate circuit on basis columns -/

theorem wWd_injective (r : WordReg s h m t) :
    Function.Injective (wWd r : CWord (wl P) → Wire b s h m P t wM wR wP) :=
  fun c c' e => by simpa [wWd, wk] using e

theorem mulEmb_injective {rx ry ra : WordReg s h m t} (hxy : rx ≠ ry) (hxa : rx ≠ ra)
    (hya : ry ≠ ra) :
    Function.Injective (mulEmb rx ry ra : MW P wM → Wire b s h m P t wM wR wP) := by
  refine (wWd_injective rx).sumElim ((wWd_injective ry).sumElim
    ((wWd_injective ra).sumElim ?_ ?_) ?_) ?_
  · intro i i' e; simpa [wMulS, wk] using e
  · intro c i; simp [wWd, wMulS, wk]
  · intro c q; rcases q with c' | i <;> simp [wWd, wMulS, wk, hya]
  · intro c q; rcases q with c' | c' | i <;> simp [wWd, wMulS, wk, hxy, hxa]

/-- **One multiply–accumulate** on basis columns (`MulSem` on clean scratch, relabelled onto the
registers `rx, ry, ra`): `ra ← ra ⊞ g(rx, ry)`. -/
theorem mulT_stage {mul : Circ (MW P wM)}
    {g : (CWord (wl P) → Bool) → (CWord (wl P) → Bool) → ℤ × ℤ} (hmul : MulSem mul g)
    (rx ry ra : WordReg s h m t) (hxy : rx ≠ ry) (hxa : rx ≠ ra) (hya : ry ≠ ra)
    (wd : Sm b k m → WordReg s h m t → CWord (wl P) → Bool)
    (pw : Sm b k m → Fin s → CWord (P + 2) → Bool) :
    (mulT mul rx ry ra : Circ (Wire b s h m P t wM wR wP)).eval * basisCols (stF wd pw) =
      basisCols (stF (fun p => Function.update (wd p) ra
        (cwAdd (wl P) (wd p ra) (g (wd p rx) (wd p ry)))) pw) := by
  rw [mulT, Circ.eval_relabel (mulEmb_injective hxy hxa hya)]
  apply liftMat_mul_basisCols
  · intro p
    have e1 : (stF wd pw p : Wire b s h m P t wM wR wP → Bool) ∘ mulEmb rx ry ra =
        Sum.elim (wd p rx) (Sum.elim (wd p ry) (Sum.elim (wd p ra) (zeros (Fin wM)))) := by
      funext q; rcases q with c | c | c | i <;> rfl
    have e2 : (stF (fun p => Function.update (wd p) ra
          (cwAdd (wl P) (wd p ra) (g (wd p rx) (wd p ry)))) pw p :
          Wire b s h m P t wM wR wP → Bool) ∘ mulEmb rx ry ra =
        Sum.elim (wd p rx) (Sum.elim (wd p ry)
          (Sum.elim (cwAdd (wl P) (wd p ra) (g (wd p rx) (wd p ry))) (zeros (Fin wM)))) := by
      funext q
      rcases q with c | c | c | i
      · exact congrFun (Function.update_of_ne hxa _ _) c
      · exact congrFun (Function.update_of_ne hya _ _) c
      · exact congrFun (Function.update_self ra _ (wd p)) c
      · rfl
    rw [e1, e2]
    exact hmul _ _ _
  · intro p w' hw'
    rcases w' with x | x | x | x | x | ⟨r', c'⟩ | x | x | x | x
    any_goals rfl
    show Function.update (wd p) ra _ r' c' = wd p r' c'
    by_cases hr : r' = ra
    · subst hr; exact absurd rfl (hw' (Sum.inr (Sum.inr (Sum.inl c'))))
    · rw [Function.update_of_ne hr]

/-- The dot product over a list of row indices. -/
theorem dot_list {mul : Circ (MW P wM)}
    {g : (CWord (wl P) → Bool) → (CWord (wl P) → Bool) → ℤ × ℤ} (hmul : MulSem mul g)
    (L : List (Fin s)) : ∀ (wd : Sm b k m → WordReg s h m t → CWord (wl P) → Bool)
      (pw : Sm b k m → Fin s → CWord (P + 2) → Bool),
    Circ.eval (L.flatMap fun i => mulT mul (rBr i) (rZv (Fin.last t) i) rY :
        Circ (Wire b s h m P t wM wR wP)) * basisCols (stF wd pw) =
      basisCols (stF (fun p => Function.update (wd p) rY (L.foldl (fun acc i =>
        cwAdd (wl P) acc (g (wd p (rBr i)) (wd p (rZv (Fin.last t) i)))) (wd p rY))) pw) := by
  induction L with
  | nil => intro wd pw; simp [Circ.eval]
  | cons i L ih =>
    intro wd pw
    rw [List.flatMap_cons, Circ.eval_append, Matrix.mul_assoc,
      mulT_stage hmul _ _ _ (rBr_ne_rZv _ _ _) (rBr_ne_rY i) (rZv_ne_rY _ i), ih]
    congr 2
    funext p
    simp only [Function.update_idem, Function.update_self, List.foldl_cons,
      Function.update_apply, rBr_ne_rY, rZv_ne_rY, ite_false]

/-! ### The stages on basis columns -/

theorem sel_stage (wd : Sm b k m → WordReg s h m t → CWord (wl P) → Bool)
    (pw : Sm b k m → Fin s → CWord (P + 2) → Bool) :
    (selT : Circ (Wire b s h m P t wM wR wP)).eval * basisCols (stF wd pw) =
      basisCols (stF (fun p => selW p.2.1 (wd p)) pw) := by
  rw [eval_mul_basisCols isCl_selT]
  congr 1
  funext p
  simp only [stF, mkState_eq]
  rw [selT, clRun_labels _ _ p.2.1 _ _ _ (selW p.2.1)
    (fun a₀ wd => clRun_selBlk _ _ _ _ p.2.1 a₀ wd) _ (nodup_labels m),
    ite_eq_left (mem_labels _)]

theorem row_stage (mem : ColMem k s h m P → Bool)
    (wd : Sm b k m → WordReg s h m t → CWord (wl P) → Bool)
    (pw : Sm b k m → Fin s → CWord (P + 2) → Bool) :
    ((rowT : TM b k s h m P t wM wR wP).inst mem).eval * basisCols (stF wd pw) =
      basisCols (stF (fun p => rowU mem p.2.1 (wd p)) pw) := by
  rw [eval_mul_basisCols (isCl_rowT mem)]
  congr 1
  funext p
  simp only [stF, mkState_eq]
  rw [rowT_inst, clRun_labels _ _ p.2.1 _ _ _ (rowU mem p.2.1)
    (fun a₀ wd => clRun_rowBlk _ _ _ _ mem p.2.1 a₀ wd) _ (nodup_labels m),
    ite_eq_left (mem_labels _)]

theorem dot_stage {mul : Circ (MW P wM)} {g : (CWord (wl P) → Bool) → (CWord (wl P) → Bool) → ℤ × ℤ}
    (hmul : MulSem mul g) (wd : Sm b k m → WordReg s h m t → CWord (wl P) → Bool)
    (pw : Sm b k m → Fin s → CWord (P + 2) → Bool) :
    (dotT mul : Circ (Wire b s h m P t wM wR wP)).eval * basisCols (stF wd pw) =
      basisCols (stF (fun p => dotU g (wd p)) pw) :=
  dot_list hmul _ wd pw

theorem scale_stage {mul : Circ (MW P wM)}
    {g : (CWord (wl P) → Bool) → (CWord (wl P) → Bool) → ℤ × ℤ} (hmul : MulSem mul g)
    (cst : CWord (wl P) → Bool) (wd : Sm b k m → WordReg s h m t → CWord (wl P) → Bool)
    (pw : Sm b k m → Fin s → CWord (P + 2) → Bool) :
    (scaleT mul cst : Circ (Wire b s h m P t wM wR wP)).eval * basisCols (stF wd pw) =
      basisCols (stF (fun p => scU g cst (wd p)) pw) := by
  have hc : ∀ wd' : Sm b k m → WordReg s h m t → CWord (wl P) → Bool,
      (fun p => clRun (cstT cst) (stF wd' pw p : Wire b s h m P t wM wR wP → Bool)) =
        stF (fun p => Function.update (wd' p) rCst (fun c => xor (wd' p rCst c) (cst c))) pw := by
    intro wd'
    funext p
    simp only [stF, mkState_eq, clRun_cstT]
  rw [scaleT, Circ.eval_append, Circ.eval_append, Matrix.mul_assoc, Matrix.mul_assoc,
    eval_mul_basisCols (isCl_cstT cst), hc,
    mulT_stage hmul rCst rY rYs rCst_ne_rY rCst_ne_rYs (Ne.symm rYs_ne_rY),
    eval_mul_basisCols (isCl_cstT cst), hc]
  congr 2
  funext p r
  by_cases h1 : r = rCst
  · subst h1
    funext c
    simp only [scU, Function.update_self, Function.update_of_ne rCst_ne_rYs]
    rw [Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  · by_cases h2 : r = rYs
    · subst h2
      simp only [scU, Function.update_of_ne h1, Function.update_self,
        Function.update_of_ne (Ne.symm rCst_ne_rY)]
    · simp only [scU, Function.update_of_ne h1, Function.update_of_ne h2]

/-! ### The words of the entry stage -/

theorem words_eq (g : (CWord (wl P) → Bool) → (CWord (wl P) → Bool) → ℤ × ℤ)
    (mem : ColMem k s h m P → Bool) (yph : (Fin b → Bool) → Fin s → CWord (P + 2) → Bool)
    (cst : CWord (wl P) → Bool) (l : Fin b → Bool) (j : Fin k) (a : Fin m → Bool) :
    scU g cst (rowU mem a (dotU g (rowU mem a (selW a (ldWords g mem yph t l j))))) =
      entWords g mem yph cst t l j a := by
  set LD := ldWords g mem yph t l j with hLD
  set W2 := rowU mem a (selW a LD) with hW2
  have hBr : ∀ i, W2 (rBr i) = mWord mem (eB a i) := fun i => by
    funext c
    simp only [hW2, rowU, selW, Function.update_of_ne (rBr_ne_rY i)]
    exact Bool.false_xor _
  have hZv : ∀ i, W2 (rZv (Fin.last t) i) = wHat g mem yph t l j i := fun i => by
    funext c
    simp only [hW2, rowU, selW, Function.update_of_ne (rZv_ne_rY _ i)]
    exact Bool.xor_false _
  have hY : W2 rY = mWord mem (Col.eA a j) := by
    funext c
    simp only [hW2, rowU, selW, Function.update_self]
    show xor (xor false (mWord mem (Col.eA a j) c)) false = _
    rw [Bool.xor_false, Bool.false_xor]
  have hfold : dotU g W2 = Function.update W2 rY (yHat g mem yph t l j a) := by
    rw [dotU, hY]
    simp only [hBr, hZv]
    rfl
  have hW4 : rowU mem a (dotU g W2) = Function.update LD rY (yHat g mem yph t l j a) := by
    rw [hfold]
    funext r c
    by_cases hr : r = rY
    · subst hr
      simp only [rowU, Function.update_self]
      exact Bool.xor_false _
    · simp only [hW2, rowU, selW, Function.update_of_ne hr]
      rw [Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  rw [hW4, scU]
  simp only [Function.update_of_ne rYs_ne_rY, Function.update_of_ne rCst_ne_rY,
    Function.update_self]
  have h0 : (fun c => xor (LD rCst c) (cst c)) = cst := funext fun c => Bool.false_xor _
  rw [h0]
  rfl

end SpecBEntryPf

namespace Col

open SpecBEntryPf

/-- **Block B, the entry stage** of Theorem F.1. -/
theorem Spec_B_entry_holds : Spec_B_entry := by
  intro b k s h m P t wM wR wP mul cst g yph mem hmul
  have e : ((entryT mul cst : TM b k s h m P t wM wR wP).inst mem).eval =
      (scaleT mul cst : Circ (Wire b s h m P t wM wR wP)).eval *
        (((rowT : TM b k s h m P t wM wR wP).inst mem).eval *
          ((dotT mul : Circ (Wire b s h m P t wM wR wP)).eval *
            (((rowT : TM b k s h m P t wM wR wP).inst mem).eval *
              (selT : Circ (Wire b s h m P t wM wR wP)).eval))) := by
    simp only [entryT, inst_append', inst_lift, Circ.eval_append]
  rw [e, Jd, JL, JW_eq]
  simp only [Matrix.mul_assoc, sel_stage, row_stage, dot_stage hmul, scale_stage hmul]
  rw [Je, JW_eq]
  congr 1
  funext p
  simp only [stF]
  rw [words_eq]

end Col

end Sec6

end LinearQuerySynthesis

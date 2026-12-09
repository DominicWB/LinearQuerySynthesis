/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.PaperRoute.S5.Build

/-!
# Appendix F, Theorem F.1, block B: the phase evaluations

`Spec_B_phase` (`S5/Build.lean`) is the step of the proof of Theorem F.1 that evaluates the `s`
phases once, outside the amplification loop: after
the memory scan, the phase circuit of each index `i` (relabelled onto the label `λ`, the phase word
`i` and the shared phase scratch) writes the phase word `yph λ i` and returns the scratch to zero,
and the sign-extended copy (CNOTs) writes `ẑ_i = sextW (yph λ i)` into the zero register `rZx i`.

The proof is a column computation.

* `relabel_mul_ket`: a circuit relabelled along an injection acts on a basis state through the
  restriction of the state to the range, and leaves the other wires alone (`Circ.eval_relabel`,
  `liftMat`). Generic; the semantics `PhSem` of the phase circuits enters here, on clean scratch.
* `clRun_cnots`: a list of CNOTs with distinct targets, none of them a control, XORs each control
  into its target.
* `step_ket`: one index `i`; `list_ket`: the indices of a duplicate-free list, by induction, with
  the states `wdS`, `pwS` of the processed set `S`.

This file adds no hypothesis: the only premise used is `PhSem`, the premise of `Spec_B_phase`.
-/

namespace LinearQuerySynthesis

namespace Sec6

open LinearQuerySynthesis.Gates

namespace Col

open Matrix

namespace BPhase

/-! ### Generic facts on basis states -/

section Generic

variable {W W' : Type*} [Fintype W] [DecidableEq W] [Fintype W'] [DecidableEq W']

/-- A matrix applied to a basis column, read at a basis state. -/
theorem mul_ket_apply (A : Matrix (W → Bool) (W → Bool) ℂ) (x u : W → Bool) :
    (A * ket x) u () = A u x := by
  simp [Matrix.mul_apply, ket]

omit [DecidableEq W] in
theorem ket_apply (x u : W → Bool) :
    (ket x : Matrix (W → Bool) Unit ℂ) u () = if u = x then 1 else 0 := rfl

/-- A matrix maps the basis columns `F` to the basis columns `G` when it does so column by
column. -/
theorem mul_basisCols_of_ket {ι : Type*} (A : Matrix (W → Bool) (W → Bool) ℂ)
    (F G : ι → W → Bool) (hFG : ∀ p, A * ket (F p) = ket (G p)) :
    A * basisCols F = basisCols G := by
  ext x p
  have hp := congrFun (congrFun (hFG p) x) ()
  rw [mul_ket_apply, ket_apply] at hp
  simp only [Matrix.mul_apply, basisCols, Matrix.of_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact hp

/-- **A relabelled circuit on a basis state.** If `c` maps `|x⟩` to `|y⟩`, then `c` relabelled
along an injection `f` maps every `|z⟩` with `z ∘ f = x` to `|z'⟩`, where `z' ∘ f = y` and `z'`
agrees with `z` off the range of `f`. -/
theorem relabel_mul_ket {f : W → W'} (hf : Function.Injective f) {c : Circ W} {x y : W → Bool}
    (hc : c.eval * ket x = ket y) {z z' : W' → Bool} (hz : z ∘ f = x) (hz' : z' ∘ f = y)
    (hoff : ∀ w', (∀ w, f w ≠ w') → z' w' = z w') :
    (c.relabel f).eval * ket z = ket z' := by
  rw [Circ.eval_relabel hf]
  ext u ⟨⟩
  rw [mul_ket_apply, ket_apply]
  have hu := congrFun (congrFun hc (u ∘ f)) ()
  rw [mul_ket_apply, ket_apply] at hu
  simp only [liftMat, Matrix.of_apply, hz, hu]
  by_cases h1 : u = z'
  · subst h1
    rw [ite_eq_left (fun w' hw => hoff w' hw), ite_eq_left hz', ite_eq_left rfl]
  · rw [ite_eq_right h1]
    by_cases h2 : ∀ w', (∀ w, f w ≠ w') → u w' = z w'
    · rw [ite_eq_left h2, ite_eq_right]
      intro e
      apply h1
      funext w'
      by_cases hr : ∃ w, f w = w'
      · obtain ⟨w, rfl⟩ := hr
        exact (congrFun e w).trans (congrFun hz' w).symm
      · simp only [not_exists] at hr
        exact (h2 w' hr).trans (hoff w' hr).symm
    · rw [ite_eq_right h2]

/-- A classical circuit on a basis state (`eval_mul_basisCols` with one column). -/
theorem eval_mul_ket_of_cl {c : Circ W} (hc : ∀ g ∈ c, IsCl g) (x : W → Bool) :
    c.eval * ket x = ket (clRun c x) :=
  eval_mul_basisCols hc (fun _ : Unit => x)

omit [Fintype W] in
/-- **A list of CNOTs** with distinct targets, none of them a control, XORs each control into its
target and leaves every other wire alone. -/
theorem clRun_cnots {α : Type*} (L : List α) (ctl tgt : α → W) (hL : (L.map tgt).Nodup)
    (hct : ∀ a ∈ L, ∀ a' ∈ L, ctl a ≠ tgt a') (y z : W → Bool)
    (hz : ∀ a ∈ L, z (tgt a) = xor (y (tgt a)) (y (ctl a)))
    (hoff : ∀ w, (∀ a ∈ L, tgt a ≠ w) → z w = y w) :
    clRun (L.map fun a => Gate.CNOT (ctl a) (tgt a)) y = z := by
  induction L generalizing y with
  | nil => funext w; exact (hoff w (by simp)).symm
  | cons a L ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hL
    change clRun _ (Gate.cnotFun (ctl a) (tgt a) y) = z
    refine ih hL.2 (fun a₁ h₁ a₂ h₂ => hct a₁ (List.mem_cons_of_mem _ h₁) a₂
      (List.mem_cons_of_mem _ h₂)) _ (fun a' ha' => ?_) (fun w hw => ?_)
    · have hne : tgt a' ≠ tgt a := fun e => hL.1 a' ha' e
      have hne' : ctl a' ≠ tgt a := hct a' (List.mem_cons_of_mem _ ha') a List.mem_cons_self
      rw [Gate.cnotFun, Function.update_of_ne hne, Function.update_of_ne hne']
      exact hz a' (List.mem_cons_of_mem _ ha')
    · rw [Gate.cnotFun]
      by_cases hwa : w = tgt a
      · subst hwa
        rw [Function.update_self]
        exact hz a List.mem_cons_self
      · rw [Function.update_of_ne hwa]
        refine hoff w fun a' ha' => ?_
        rcases List.mem_cons.1 ha' with rfl | ha'
        · exact fun e => hwa e.symm
        · exact hw a' ha'

end Generic

/-! ### The wires and words of the phase stage -/

theorem mem_wordBits {n : ℕ} (c : CWord n) : c ∈ wordBits n := by
  rcases c with ⟨_ | _, i⟩ <;> simp [wordBits]

theorem nodup_wordBits (n : ℕ) : (wordBits n).Nodup :=
  List.nodup_append.2 ⟨(List.nodup_finRange n).map fun _ _ e => by simpa using e,
    (List.nodup_finRange n).map fun _ _ e => by simpa using e, by simp⟩

section Phase

variable {b k s h m P t wM wR wP : ℕ}

theorem phEmb_injective (i : Fin s) {w : ℕ} (hw : w ≤ wP) :
    Function.Injective
      (phEmb i hw : (Fin b ⊕ CWord (P + 2)) ⊕ Fin w → Wire b s h m P t wM wR wP) := by
  rintro ((u | u) | u) ((v | v) | v) e <;> simp_all [phEmb, wLam, wPh, wPhS, wk]

/-- **The phase circuit of index `i`** on a basis state whose phase word `i` is zero (and whose
phase scratch is zero, as in every `mkState`): by `PhSem`, the phase word becomes `yph λ i`. -/
theorem phase_relabel_ket {phW : Fin s → ℕ} (phLe : ∀ i, phW i ≤ wP)
    {phC : (i : Fin s) → Circ ((Fin b ⊕ CWord (P + 2)) ⊕ Fin (phW i))}
    {yph : (Fin b → Bool) → Fin s → CWord (P + 2) → Bool} (hph : PhSem phC yph) (i : Fin s)
    (l : Fin b → Bool) (jc a : Fin m → Bool) (f : Bool)
    (wd : WordReg s h m t → CWord (wl P) → Bool) (pw : Fin s → CWord (P + 2) → Bool)
    (hpw : pw i = zeros _) :
    ((phC i).relabel (phEmb i (phLe i))).eval *
        ket (mkState l jc a f wd pw : Wire b s h m P t wM wR wP → Bool) =
      ket (mkState l jc a f wd (Function.update pw i (yph l i)) :
        Wire b s h m P t wM wR wP → Bool) := by
  refine relabel_mul_ket (phEmb_injective i (phLe i)) (hph i l) ?_ ?_ ?_
  · funext u
    rcases u with (u | u) | u <;> simp [phEmb, mkState, wLam, wPh, wPhS, wk, hpw, zeros]
  · funext u
    rcases u with (u | u) | u <;> simp [phEmb, mkState, wLam, wPh, wPhS, wk, zeros]
  · intro w' hw'
    rcases w' with _ | _ | _ | _ | _ | _ | ⟨i', c⟩ | _ | _ | _
    all_goals try rfl
    simp only [mkState, Sum.elim_inr, Sum.elim_inl]
    by_cases hi : i' = i
    · subst hi
      exact absurd rfl (hw' (Sum.inl (Sum.inr c)))
    · exact congrFun (Function.update_of_ne hi _ _) c

/-- **The sign-extended copy of index `i`** (CNOTs from the phase word `i` into the zero word
register `rZx i`) writes `ẑ_i = sextW (yph λ i)`. -/
theorem sextCopy_ket (yph : (Fin b → Bool) → Fin s → CWord (P + 2) → Bool) (i : Fin s)
    (l : Fin b → Bool) (jc a : Fin m → Bool) (f : Bool)
    (wd : WordReg s h m t → CWord (wl P) → Bool) (pw : Fin s → CWord (P + 2) → Bool)
    (hwd : wd (rZx i) = zw _) (hpw : pw i = yph l i) :
    (sextCopy i).eval * ket (mkState l jc a f wd pw : Wire b s h m P t wM wR wP → Bool) =
      ket (mkState l jc a f (Function.update wd (rZx i) (zxOf yph l i)) pw :
        Wire b s h m P t wM wR wP → Bool) := by
  rw [eval_mul_ket_of_cl (fun g hg => by
    obtain ⟨c, _, rfl⟩ := List.mem_map.1 hg
    trivial)]
  congr 1
  refine clRun_cnots (wordBits (wl P)) (fun c => wPh i (sx c)) (fun c => wWd (rZx i) c) ?_
    (fun _ _ _ _ => by simp [wPh, wWd, wk]) _ _ (fun c _ => ?_) (fun w hw => ?_)
  · exact (nodup_wordBits _).map fun _ _ e => by simpa [wWd, wk] using e
  · simp [mkState, wWd, wPh, wk, hwd, hpw, zxOf, sextW, zeros]
  · rcases w with _ | _ | _ | _ | _ | ⟨r, c⟩ | _ | _ | _ | _
    all_goals try rfl
    simp only [mkState, Sum.elim_inr, Sum.elim_inl]
    by_cases hr : r = rZx i
    · subst hr
      exact absurd rfl (hw c (mem_wordBits c))
    · exact congrFun (Function.update_of_ne hr _ _) c

/-- **One index `i`** of the phase stage: the phase circuit, then the sign-extended copy. -/
theorem step_ket {phW : Fin s → ℕ} (phLe : ∀ i, phW i ≤ wP)
    {phC : (i : Fin s) → Circ ((Fin b ⊕ CWord (P + 2)) ⊕ Fin (phW i))}
    {yph : (Fin b → Bool) → Fin s → CWord (P + 2) → Bool} (hph : PhSem phC yph) (i : Fin s)
    (l : Fin b → Bool) (jc a : Fin m → Bool) (f : Bool)
    (wd : WordReg s h m t → CWord (wl P) → Bool) (pw : Fin s → CWord (P + 2) → Bool)
    (hwd : wd (rZx i) = zw _) (hpw : pw i = zeros _) :
    ((phC i).relabel (phEmb i (phLe i)) ++ sextCopy i).eval *
        ket (mkState l jc a f wd pw : Wire b s h m P t wM wR wP → Bool) =
      ket (mkState l jc a f (Function.update wd (rZx i) (zxOf yph l i))
        (Function.update pw i (yph l i)) : Wire b s h m P t wM wR wP → Bool) := by
  rw [Circ.eval_append, Matrix.mul_assoc, phase_relabel_ket phLe hph i l jc a f wd pw hpw,
    sextCopy_ket yph i l jc a f wd _ hwd (Function.update_self _ _ _)]

/-- The phase words once the indices of `S` are processed. -/
def pwS (yph : (Fin b → Bool) → Fin s → CWord (P + 2) → Bool) (S : Finset (Fin s))
    (l : Fin b → Bool) : Fin s → CWord (P + 2) → Bool :=
  fun i => if i ∈ S then yph l i else zeros _

/-- The data words once the indices of `S` are processed: the scanned `C_j`, `Ā_{:,j}` and the
sign-extended phase words of the indices in `S`. -/
def wdS (mem : ColMem k s h m P → Bool) (yph : (Fin b → Bool) → Fin s → CWord (P + 2) → Bool)
    (S : Finset (Fin s)) (l : Fin b → Bool) (j : Fin k) : WordReg s h m t → CWord (wl P) → Bool :=
  Sum.elim (fun i => mWord mem (eC i j)) <| Sum.elim (fun a => mWord mem (eA a j)) <|
    Sum.elim (fun i => if i ∈ S then zxOf yph l i else zw _) fun _ => zw _

theorem pwS_insert (yph : (Fin b → Bool) → Fin s → CWord (P + 2) → Bool) (S : Finset (Fin s))
    (l : Fin b → Bool) (i : Fin s) :
    Function.update (pwS yph S l) i (yph l i) = pwS yph (insert i S) l := by
  funext i'
  by_cases hi : i' = i
  · subst hi; simp [pwS]
  · simp [pwS, hi]

theorem wdS_insert (mem : ColMem k s h m P → Bool)
    (yph : (Fin b → Bool) → Fin s → CWord (P + 2) → Bool) (S : Finset (Fin s))
    (l : Fin b → Bool) (j : Fin k) (i : Fin s) :
    Function.update (wdS mem yph S l j) (rZx i) (zxOf yph l i) =
      (wdS mem yph (insert i S) l j : WordReg s h m t → CWord (wl P) → Bool) := by
  funext r
  by_cases hr : r = rZx i
  · subst hr; simp [wdS, rZx]
  · rw [Function.update_of_ne hr]
    rcases r with _ | _ | i' | _
    · rfl
    · rfl
    · have hi : i' ≠ i := fun e => hr (by rw [e]; rfl)
      simp [wdS, hi]
    · rfl

/-- **The indices of a duplicate-free list**, processed in order, from the state of a set `S`
disjoint from the list. -/
theorem list_ket {phW : Fin s → ℕ} (phLe : ∀ i, phW i ≤ wP)
    {phC : (i : Fin s) → Circ ((Fin b ⊕ CWord (P + 2)) ⊕ Fin (phW i))}
    {yph : (Fin b → Bool) → Fin s → CWord (P + 2) → Bool} (hph : PhSem phC yph)
    (mem : ColMem k s h m P → Bool) (l : Fin b → Bool) (jc a : Fin m → Bool) (f : Bool)
    (j : Fin k) (L : List (Fin s)) (hL : L.Nodup) (S : Finset (Fin s)) (hS : ∀ i ∈ L, i ∉ S) :
    Circ.eval (W := Wire b s h m P t wM wR wP)
        (L.flatMap fun i => (phC i).relabel (phEmb i (phLe i)) ++ sextCopy i) *
        ket (mkState l jc a f (wdS mem yph S l j) (pwS yph S l) :
          Wire b s h m P t wM wR wP → Bool) =
      ket (mkState l jc a f (wdS mem yph (S ∪ L.toFinset) l j) (pwS yph (S ∪ L.toFinset) l) :
        Wire b s h m P t wM wR wP → Bool) := by
  induction L generalizing S with
  | nil => simp [Circ.eval]
  | cons i L ih =>
    have hiS : i ∉ S := hS i List.mem_cons_self
    rw [List.flatMap_cons, Circ.eval_append, Matrix.mul_assoc,
      step_ket phLe hph i l jc a f _ _ (by simp [wdS, rZx, hiS]) (by simp [pwS, hiS]),
      wdS_insert, pwS_insert,
      ih (List.nodup_cons.1 hL).2 (insert i S) (fun i' hi' => ?_)]
    · rw [List.toFinset_cons, Finset.insert_union, Finset.union_insert]
    · have hne : i' ≠ i := fun e => (List.nodup_cons.1 hL).1 (e ▸ hi')
      simp [hne, hS i' (List.mem_cons_of_mem _ hi')]

/-- The embeddings `JW` are basis columns. -/
theorem JW_eq_basisCols (wd : Sm b k m → WordReg s h m t → CWord (wl P) → Bool)
    (pw : Sm b k m → Fin s → CWord (P + 2) → Bool) :
    (JW wd pw : Matrix (Wire b s h m P t wM wR wP → Bool) (Sm b k m) ℂ) =
      basisCols fun p => mkState p.1.1 (binCode m p.1.2) p.2.1 p.2.2 (wd p) (pw p) := rfl

theorem pwS_empty (yph : (Fin b → Bool) → Fin s → CWord (P + 2) → Bool) (l : Fin b → Bool) :
    pwS yph ∅ l = fun _ => zeros _ := by
  funext i; simp [pwS]

theorem pwS_univ (yph : (Fin b → Bool) → Fin s → CWord (P + 2) → Bool) (l : Fin b → Bool) :
    pwS yph Finset.univ l = yph l := by
  funext i; simp [pwS]

theorem wdS_empty (mem : ColMem k s h m P → Bool)
    (yph : (Fin b → Bool) → Fin s → CWord (P + 2) → Bool) (l : Fin b → Bool) (j : Fin k) :
    (wdS mem yph ∅ l j : WordReg s h m t → CWord (wl P) → Bool) = scWords mem j := by
  funext r
  rcases r with _ | _ | _ | _ <;> simp [wdS, scWords]

theorem wdS_univ (mem : ColMem k s h m P → Bool)
    (yph : (Fin b → Bool) → Fin s → CWord (P + 2) → Bool) (l : Fin b → Bool) (j : Fin k) :
    (wdS mem yph Finset.univ l j : WordReg s h m t → CWord (wl P) → Bool) =
      phWords mem yph l j := by
  funext r
  rcases r with _ | _ | _ | _ <;> simp [wdS, phWords]

end Phase

end BPhase

open BPhase

/-- **Block B (phases)** of Theorem F.1: the interface `Spec_B_phase` holds.
After the scan, the `s` phase circuits, each run once on the label, its phase word and the shared
scratch, write the phase words `yph λ i` (by `PhSem`, on clean scratch) and return the scratch to
zero; the sign-extended copies write `ẑ_i = sextW (yph λ i)`. -/
theorem Spec_B_phase_holds : Spec_B_phase := by
  intro b k s h m P t wM wR wP phW phLe phC yph mem hph
  rw [phaseT, inst_lift, Js, Jp, JL, JL, JW_eq_basisCols, JW_eq_basisCols]
  refine mul_basisCols_of_ket _ _ _ fun p => ?_
  have key := list_ket (t := t) (wM := wM) (wR := wR) phLe hph mem p.1.1 (binCode m p.1.2) p.2.1
    p.2.2 p.1.2 (List.finRange s) (List.nodup_finRange s) ∅ (by simp)
  rw [wdS_empty, pwS_empty, Finset.empty_union, List.toFinset_finRange, wdS_univ, pwS_univ]
    at key
  exact key

end Col

end Sec6

end LinearQuerySynthesis

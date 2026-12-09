/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.PaperRoute.S5.Build

/-!
# Appendix F, Theorem F.1: well-formedness of the template stages (`Spec_WF`)

The gate-model side condition of the template of Theorem F.1: every gate of every
stage has distinct wires, and every memory-controlled gate is Clifford (`CNOT`, `X` or `S`).

* Lists: well-formedness is closed under `cons`, `++`, `map`, `filterMap` and `flatMap`.
* `WF_mcx`: the Toffoli ladder `mcx cs t as` is well formed when `t`, the controls `cs` and the
  ancillas `as` are pairwise distinct.
* The relabelling maps of the kit circuits (`phEmb i`, `mulEmb rx ry ra` for distinct registers,
  `rotEmb`) are injective, so the relabelled kit circuits are well formed (`WF_relabel`).
* `Spec_WF_holds`: the nine stages are well formed.

The helpers are in the namespace `Col.SpecWF`.
-/

namespace LinearQuerySynthesis

namespace Sec6

namespace Col

open Gates

namespace SpecWF

/-! ### Well-formedness of lists of gates -/

section Lists

variable {W M α : Type*}

theorem cWF_nil : Circ.WF ([] : Circ W) := fun _ hg => absurd hg List.not_mem_nil

theorem cWF_cons {g : Gate W} {c : Circ W} (hg : g.WF) (hc : c.WF) : Circ.WF (g :: c) := by
  intro g' hg'
  rcases List.mem_cons.1 hg' with rfl | hg'
  exacts [hg, hc g' hg']

theorem cWF_append {c₁ c₂ : Circ W} (h₁ : c₁.WF) (h₂ : c₂.WF) : Circ.WF (c₁ ++ c₂) := by
  intro g hg
  rcases List.mem_append.1 hg with hg | hg
  exacts [h₁ g hg, h₂ g hg]

theorem cWF_flatMap {l : List α} {f : α → Circ W} (h : ∀ x ∈ l, (f x).WF) :
    Circ.WF (l.flatMap f) := by
  intro g hg
  obtain ⟨x, hx, hg⟩ := List.mem_flatMap.1 hg
  exact h x hx g hg

theorem cWF_map {l : List α} {f : α → Gate W} (h : ∀ x ∈ l, (f x).WF) :
    Circ.WF (l.map f) := by
  intro g hg
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hg
  exact h x hx

theorem cWF_filterMap {l : List α} {f : α → Option (Gate W)}
    (h : ∀ x ∈ l, ∀ g, f x = some g → g.WF) : Circ.WF (l.filterMap f) := by
  intro g hg
  obtain ⟨x, hx, hfx⟩ := List.mem_filterMap.1 hg
  exact h x hx g hfx

theorem mWF_nil : MCirc.WF ([] : MCirc W M) := fun _ hg => absurd hg List.not_mem_nil

theorem mWF_cons {g : MGate W M} {T : MCirc W M} (hg : g.WF) (hT : T.WF) :
    MCirc.WF (g :: T) := by
  intro g' hg'
  rcases List.mem_cons.1 hg' with rfl | hg'
  exacts [hg, hT g' hg']

theorem mWF_flatMap {l : List α} {f : α → MCirc W M} (h : ∀ x ∈ l, (f x).WF) :
    MCirc.WF (l.flatMap f) := by
  intro g hg
  obtain ⟨x, hx, hg⟩ := List.mem_flatMap.1 hg
  exact h x hx g hg

theorem mWF_map {l : List α} {f : α → MGate W M} (h : ∀ x ∈ l, (f x).WF) :
    MCirc.WF (l.map f) := by
  intro g hg
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hg
  exact h x hx

/-- A memory-controlled CNOT on distinct wires is well formed (Clifford). -/
theorem mWF_ctl_CNOT {a : M} {c t : W} (h : c ≠ t) : (MGate.ctl a (Gate.CNOT c t)).WF :=
  ⟨h, rfl⟩

/-- A memory-controlled `X` is well formed (Clifford). -/
theorem mWF_ctl_X {a : M} {i : W} : (MGate.ctl a (Gate.X i)).WF := ⟨trivial, rfl⟩

/-- A memory-controlled `S` is well formed (Clifford). -/
theorem mWF_ctl_S {a : M} {i : W} : (MGate.ctl a (Gate.S i)).WF := ⟨trivial, rfl⟩

end Lists

/-! ### The Toffoli ladder and the equality flag -/

section Ladder

variable {W : Type*}

/-- **The Toffoli ladder is well formed** when the target, the controls and the ancillas are
pairwise distinct (by induction on the ladder). -/
theorem WF_mcx : ∀ (cs : List W) (t : W) (as : List W), (t :: (cs ++ as)).Nodup →
    (mcx cs t as).WF
  | [], t, _, _ => by
      rw [mcx]; exact cWF_cons trivial cWF_nil
  | [c], t, as, h => by
      rw [mcx]
      refine cWF_cons ?_ cWF_nil
      show c ≠ t
      rintro rfl
      exact (List.nodup_cons.1 h).1 (by simp)
  | c₁ :: c₂ :: cs, t, a :: as, h => by
      rw [mcx]
      have h₁ := List.nodup_cons.1 h
      have h₂ : (c₁ :: c₂ :: a :: (cs ++ as)).Nodup := by
        have h₃ := h₁.2
        rw [List.cons_append, List.cons_append, List.nodup_cons, List.nodup_cons,
          List.nodup_middle] at h₃
        rw [List.nodup_cons, List.nodup_cons]
        refine ⟨?_, ?_, h₃.2.2⟩
        · intro hm; apply h₃.1; simp only [List.mem_cons, List.mem_append] at hm ⊢; tauto
        · intro hm; apply h₃.2.1; simp only [List.mem_cons, List.mem_append] at hm ⊢; tauto
      have hc : (Gate.CCX c₁ c₂ a).WF := by
        simp only [List.nodup_cons, List.mem_cons, not_or] at h₂
        exact ⟨h₂.1.1, h₂.1.2.1, h₂.2.1.1⟩
      have hrec : (t :: (a :: cs ++ as)).Nodup := by
        rw [List.cons_append, List.nodup_cons]
        refine ⟨?_, (List.nodup_cons.1 (List.nodup_cons.1 h₂).2).2⟩
        intro hm; apply h₁.1; simp only [List.mem_cons, List.mem_append] at hm ⊢; tauto
      exact cWF_cons hc (cWF_append (WF_mcx (a :: cs) t as hrec) (cWF_cons hc cWF_nil))
  | _ :: _ :: _, _, [], _ => by
      rw [mcx]; exact cWF_nil

theorem WF_xIfZero {m : ℕ} (reg : Fin m → W) (c : Fin m → Bool) : (xIfZero reg c).WF := by
  refine cWF_filterMap fun i _ g hg => ?_
  split_ifs at hg
  cases Option.some.inj hg; trivial

theorem WF_eqFlag {m : ℕ} (reg : Fin m → W) (c : Fin m → Bool) (e : W) (anc : List W)
    (h : (e :: (List.ofFn reg ++ anc)).Nodup) : (eqFlag reg c e anc).WF :=
  cWF_append (cWF_append (WF_xIfZero reg c) (WF_mcx _ e anc h)) (WF_xIfZero reg c)

end Ladder

/-! ### Wires -/

section Wires

variable {b k s h m P t wM wR wP : ℕ}

theorem wAnc_injective :
    Function.Injective (wAnc : Fin (m + 1) → Wire b s h m P t wM wR wP) := by
  intro i j hij; simpa [wAnc, wk] using hij

theorem wWd_injective (r : WordReg s h m t) :
    Function.Injective (wWd r : CWord (wl P) → Wire b s h m P t wM wR wP) := by
  intro i j hij; simpa [wWd, wk] using hij

theorem wWd_ne_wWd {r r' : WordReg s h m t} (hr : r ≠ r') (c c' : CWord (wl P)) :
    (wWd r c : Wire b s h m P t wM wR wP) ≠ wWd r' c' := by
  simp [wWd, wk, hr]

theorem wAnc_ne_wWd (i : Fin (m + 1)) (r : WordReg s h m t) (c : CWord (wl P)) :
    (wAnc i : Wire b s h m P t wM wR wP) ≠ wWd r c := by
  simp [wAnc, wWd, wk]

/-- The ladder ancillas with a fresh target and injective controls disjoint from the ancillas
are pairwise distinct. -/
theorem nodup_ladder (reg : Fin m → Wire b s h m P t wM wR wP) (e : Wire b s h m P t wM wR wP)
    (hreg : Function.Injective reg) (hre : ∀ i, reg i ≠ e) (hra : ∀ i j, reg i ≠ wAnc j)
    (hea : ∀ j : Fin m, e ≠ wAnc j.succ) :
    (e :: (List.ofFn reg ++ (ancs : List (Wire b s h m P t wM wR wP)))).Nodup := by
  rw [List.nodup_cons, List.nodup_append]
  refine ⟨?_, List.nodup_ofFn.2 hreg,
    (List.nodup_finRange m).map (wAnc_injective.comp (Fin.succ_injective m)), ?_⟩
  · simp only [List.mem_append, List.mem_ofFn, ancs, List.mem_map, List.mem_finRange, true_and,
      not_or, not_exists]
    exact ⟨fun i hi => hre i hi, fun j hj => hea j hj.symm⟩
  · simp only [ancs, List.mem_ofFn, List.mem_map, List.mem_finRange, true_and]
    rintro x ⟨i, rfl⟩ y ⟨j, rfl⟩
    exact hra i j.succ

theorem WF_eqF (reg : Fin m → Wire b s h m P t wM wR wP) (c : Fin m → Bool)
    (hreg : Function.Injective reg) (hra : ∀ i j, reg i ≠ wAnc j) : (eqF reg c).WF :=
  WF_eqFlag reg c _ _ (nodup_ladder reg _ hreg (fun i => hra i 0) hra
    (fun j h => Fin.succ_ne_zero j (wAnc_injective h).symm))

theorem WF_eqF_wJ (c : Fin m → Bool) : (eqF (wJ : Fin m → Wire b s h m P t wM wR wP) c).WF :=
  WF_eqF _ c (fun i j hij => by simpa [wJ] using hij) (fun i j => by simp [wJ, wAnc, wk])

theorem WF_eqF_wA (c : Fin m → Bool) : (eqF (wA : Fin m → Wire b s h m P t wM wR wP) c).WF :=
  WF_eqF _ c (fun i j hij => by simpa [wA] using hij) (fun i j => by simp [wA, wAnc, wk])

end Wires

/-! ### The relabelling maps of the kit circuits -/

section Emb

variable {b k s h m P t wM wR wP : ℕ}

theorem phEmb_injective (i : Fin s) {w : ℕ} (hw : w ≤ wP) :
    Function.Injective (phEmb i hw : _ → Wire b s h m P t wM wR wP) := by
  refine Function.Injective.sumElim (Function.Injective.sumElim ?_ ?_ ?_) ?_ ?_
  · intro x y hxy; simpa [wLam] using hxy
  · intro x y hxy; simpa [wPh, wk] using hxy
  · intro x y; simp [wLam, wPh, wk]
  · intro x y hxy; simpa [wPhS, wk, Fin.ext_iff] using hxy
  · rintro (x | x) y <;> simp [wLam, wPh, wPhS, wk]

theorem mulEmb_injective {rx ry ra : WordReg s h m t} (h₁ : rx ≠ ry) (h₂ : rx ≠ ra)
    (h₃ : ry ≠ ra) :
    Function.Injective (mulEmb rx ry ra : MW P wM → Wire b s h m P t wM wR wP) := by
  refine Function.Injective.sumElim (wWd_injective rx)
    (Function.Injective.sumElim (wWd_injective ry)
      (Function.Injective.sumElim (wWd_injective ra) ?_ ?_) ?_) ?_
  · intro x y hxy; simpa [wMulS, wk] using hxy
  · intro x y; simp [wWd, wMulS, wk]
  · rintro x (y | y)
    · exact wWd_ne_wWd h₃ x y
    · simp [wWd, wMulS, wk]
  · rintro x (y | y | y)
    · exact wWd_ne_wWd h₁ x y
    · exact wWd_ne_wWd h₂ x y
    · simp [wWd, wMulS, wk]

theorem WF_mulT {mul : Circ (MW P wM)} (hmul : mul.WF) {rx ry ra : WordReg s h m t}
    (h₁ : rx ≠ ry) (h₂ : rx ≠ ra) (h₃ : ry ≠ ra) :
    (mulT mul rx ry ra : Circ (Wire b s h m P t wM wR wP)).WF :=
  WF_relabel (mulEmb_injective h₁ h₂ h₃) hmul

theorem rotEmb_injective :
    Function.Injective (rotEmb : RW P wR → Wire b s h m P t wM wR wP) := by
  refine Function.Injective.sumElim ?_ (Function.Injective.sumElim ?_ ?_ ?_) ?_
  · rintro ⟨x₁, x₂⟩ ⟨y₁, y₂⟩ hxy
    have := wWd_injective _ hxy
    simp only [Prod.mk.injEq, Fin.ext_iff, Fin.val_castLE] at this
    simp [this.1, Fin.ext_iff, this.2]
  · intro x y _; rfl
  · intro x y hxy; simpa [wRotS, wk] using hxy
  · intro x y; simp [wFlag, wRotS, wk]
  · rintro x (y | y) <;> simp [wWd, wFlag, wRotS, wk]

end Emb

/-! ### The stages -/

section Stages

variable {b k s h m P t wM wR wP : ℕ}

theorem WF_scanCol : (scanCol : TM b k s h m P t wM wR wP).WF := by
  refine mWF_flatMap fun j₀ _ => ?_
  refine WF_append' (WF_append' (WF_append' (WF_lift (WF_eqF_wJ _)) ?_) ?_) (WF_lift (WF_eqF_wJ _))
  · exact mWF_flatMap fun i _ => mWF_map fun c _ => mWF_ctl_CNOT (wAnc_ne_wWd _ _ _)
  · exact mWF_flatMap fun a _ => mWF_map fun c _ => mWF_ctl_CNOT (wAnc_ne_wWd _ _ _)

theorem WF_phaseT (phW : Fin s → ℕ) (phLe : ∀ i, phW i ≤ wP)
    (phC : (i : Fin s) → Circ ((Fin b ⊕ CWord (P + 2)) ⊕ Fin (phW i))) (hph : ∀ i, (phC i).WF) :
    (phaseT phW phLe phC : TM b k s h m P t wM wR wP).WF := by
  refine WF_lift (cWF_flatMap fun i _ => cWF_append (WF_relabel (phEmb_injective i _) (hph i)) ?_)
  exact cWF_map fun c _ => (by simp [wPh, wWd, wk] : (wPh i (sx c) : Wire b s h m P t wM wR wP) ≠
    wWd (rZx i) c)

theorem WF_loadM (e : ColEntry k s h m) (r : WordReg s h m t) :
    (loadM e r : TM b k s h m P t wM wR wP).WF :=
  mWF_map fun _ _ => mWF_ctl_X

theorem WF_copyW {src dst : WordReg s h m t} (hsd : src ≠ dst) :
    (copyW src dst : Circ (Wire b s h m P t wM wR wP)).WF :=
  cWF_map fun c _ => wWd_ne_wWd hsd c c

theorem WF_stepT {mul : Circ (MW P wM)} (hmul : mul.WF) (τ : Fin t) :
    (stepT mul τ : TM b k s h m P t wM wR wP).WF := by
  refine WF_append' (WF_append' ?_ ?_) ?_
  · exact WF_lift (cWF_flatMap fun i _ => WF_mulT hmul (by simp [rZx, rV]) (by simp [rZx, rZv])
      (by simp [rV, rZv]))
  · refine mWF_flatMap fun l _ => mWF_flatMap fun i _ => ?_
    exact WF_append' (WF_append' (WF_loadM _ _) (WF_lift (WF_mulT hmul
      (by simp [rCoef, rMisc, rZv]) (by simp [rCoef, rMisc, rU]) (by simp [rZv, rU]))))
      (WF_loadM _ _)
  · refine mWF_flatMap fun i _ => WF_append' (WF_lift (WF_copyW (by simp [rCj, rV]))) ?_
    refine mWF_flatMap fun l _ => ?_
    exact WF_append' (WF_append' (WF_loadM _ _) (WF_lift (WF_mulT hmul
      (by simp [rCoef, rMisc, rU]) (by simp [rCoef, rMisc, rV]) (by simp [rU, rV]))))
      (WF_loadM _ _)

theorem WF_recT {mul : Circ (MW P wM)} (hmul : mul.WF) :
    (recT mul : TM b k s h m P t wM wR wP).WF := by
  refine WF_append' (mWF_flatMap fun τ _ => WF_stepT hmul τ) ?_
  exact WF_lift (cWF_flatMap fun i _ => WF_mulT hmul (by simp [rZx, rV]) (by simp [rZx, rZv])
    (by simp [rV, rZv]))

theorem WF_loadT {mul : Circ (MW P wM)} (hmul : mul.WF) (phW : Fin s → ℕ)
    (phLe : ∀ i, phW i ≤ wP)
    (phC : (i : Fin s) → Circ ((Fin b ⊕ CWord (P + 2)) ⊕ Fin (phW i))) (hph : ∀ i, (phC i).WF) :
    (loadT mul phW phLe phC : TM b k s h m P t wM wR wP).WF :=
  WF_append' (WF_append' WF_scanCol (WF_phaseT phW phLe phC hph)) (WF_recT hmul)

theorem WF_selT : (selT : Circ (Wire b s h m P t wM wR wP)).WF := by
  refine cWF_flatMap fun a₀ _ => cWF_append (cWF_append (WF_eqF_wA _) ?_) (WF_eqF_wA _)
  exact cWF_map fun c _ => ⟨wAnc_ne_wWd _ _ _, wAnc_ne_wWd _ _ _,
    wWd_ne_wWd (by simp [rAj, rY, rMisc]) c c⟩

theorem WF_rowT : (rowT : TM b k s h m P t wM wR wP).WF := by
  refine mWF_flatMap fun a₀ _ => WF_append' (WF_append' (WF_lift (WF_eqF_wA _)) ?_)
    (WF_lift (WF_eqF_wA _))
  exact mWF_flatMap fun i _ => mWF_map fun c _ => mWF_ctl_CNOT (wAnc_ne_wWd _ _ _)

theorem WF_dotT {mul : Circ (MW P wM)} (hmul : mul.WF) :
    (dotT mul : Circ (Wire b s h m P t wM wR wP)).WF :=
  cWF_flatMap fun i _ => WF_mulT hmul (by simp [rBr, rZv]) (by simp [rBr, rY, rMisc])
    (by simp [rZv, rY, rMisc])

theorem WF_cstT (cst : CWord (wl P) → Bool) :
    (cstT cst : Circ (Wire b s h m P t wM wR wP)).WF := by
  refine cWF_filterMap fun c _ g hg => ?_
  split_ifs at hg
  cases Option.some.inj hg; trivial

theorem WF_scaleT {mul : Circ (MW P wM)} (hmul : mul.WF) (cst : CWord (wl P) → Bool) :
    (scaleT mul cst : Circ (Wire b s h m P t wM wR wP)).WF :=
  cWF_append (cWF_append (WF_cstT cst) (WF_mulT hmul (by simp [rCst, rY, rMisc])
    (by simp [rCst, rYs, rMisc]) (by simp [rY, rYs, rMisc]))) (WF_cstT cst)

theorem WF_entryT {mul : Circ (MW P wM)} (hmul : mul.WF) (cst : CWord (wl P) → Bool) :
    (entryT mul cst : TM b k s h m P t wM wR wP).WF :=
  WF_append' (WF_append' (WF_append' (WF_append' (WF_lift WF_selT) WF_rowT)
    (WF_lift (WF_dotT hmul))) WF_rowT) (WF_lift (WF_scaleT hmul cst))

theorem WF_hadT : (hadT : Circ (Wire b s h m P t wM wR wP)).WF :=
  cWF_map fun _ _ => trivial

theorem WF_rotT {rot : Circ (RW P wR)} (hrot : rot.WF) :
    (rotT rot : Circ (Wire b s h m P t wM wR wP)).WF :=
  WF_relabel rotEmb_injective hrot

theorem WF_xAll : (xAll : Circ (Wire b s h m P t wM wR wP)).WF :=
  cWF_cons trivial (cWF_map fun _ _ => trivial)

theorem WF_refl0T : (refl0T : Circ (Wire b s h m P t wM wR wP)).WF := by
  have hl : (mcx (List.ofFn wA) wFlag ancs : Circ (Wire b s h m P t wM wR wP)).WF :=
    WF_mcx _ _ _ (nodup_ladder _ _ (fun i j hij => by simpa [wA] using hij)
      (fun i => by simp [wA, wFlag, wk]) (fun i j => by simp [wA, wAnc, wk])
      (fun j => by simp [wFlag, wAnc, wk]))
  exact cWF_append (cWF_append (cWF_append (cWF_append WF_xAll (cWF_cons trivial cWF_nil)) hl)
    (cWF_cons trivial cWF_nil)) WF_xAll

theorem WF_piT : (piT : Circ (Wire b s h m P t wM wR wP)).WF :=
  cWF_cons trivial (cWF_cons trivial cWF_nil)

theorem WF_negT : (negT : Circ (Wire b s h m P t wM wR wP)).WF :=
  cWF_cons trivial (cWF_cons trivial (cWF_cons trivial (cWF_cons trivial (cWF_cons trivial
    (cWF_cons trivial cWF_nil)))))

theorem WF_flipT : (flipT : Circ (Wire b s h m P t wM wR wP)).WF :=
  cWF_cons trivial cWF_nil

theorem WF_signT : (signT : TM b k s h m P t wM wR wP).WF := by
  refine mWF_flatMap fun a₀ _ => WF_append' (WF_append' (WF_lift (WF_eqF_wA _)) ?_)
    (WF_lift (WF_eqF_wA _))
  exact mWF_cons mWF_ctl_S (mWF_cons mWF_ctl_S mWF_nil)

end Stages

end SpecWF

open SpecWF in
/-- **`Spec_WF`**: every stage of the template is well formed for well-formed kit circuits. -/
theorem Spec_WF_holds : Spec_WF := by
  intro b k s h m P t wM wR wP mul rot cst phW phLe phC hmul hrot hph
  exact ⟨WF_loadT hmul phW phLe phC hph, WF_entryT hmul cst, WF_hadT, WF_rotT hrot, WF_refl0T,
    WF_piT, WF_negT, WF_flipT, WF_signT⟩

end Col

end Sec6

end LinearQuerySynthesis

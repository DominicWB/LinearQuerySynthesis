/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.PrepG2
import LinearQuerySynthesis.Refined.LinAct

/-!
# The coefficient gadget on a register whose coefficients are on known wires

`PrepG.roundW_impl_reg` runs the round of `CoefG` on any register whose codes are, after a
relabelling of the wires, the codes `encB` of a system register `CoefG.Sys`. Here the system
register is built from the register itself: `GadgetReg E ψ e cw a b` states that, through the
relabelling `ψ : Wg X r ≃ W` and the split `e : Y ≃ R × Sp r (ZMod 2)` of the register,

* the gadget's workspace wires hold the uniform register and the failure bit of the split, and its
  gate wires are clean;
* the system wires `X` depend only on the record part `ρ` and the target, and the target is stored
  on its wire `cw (iT r)`, the other system wires not depending on it;
* the coefficients `a ρ`, `b ρ` are stored on their wires as magnitude bits and signs (`|a| < 2^{r+1}`).

* **`GadgetReg.sys`**: the system register of such a register;
* **`GadgetReg.impl`**: the relabelled round implements the controlled round
  `ctrl ρ ↦ oaaRound (coefV …) J₀ J₀`, exactly; **`GadgetReg.impl_adj`**: its reverse implements
  the adjoint, exactly.
-/

open scoped Matrix Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false

namespace LinearQuerySynthesis

namespace Refined

namespace PrepG

open Matrix SLC Elem CoefG

section Reg

variable {r : ℕ} {X W Y R : Type*} [Fintype X] [DecidableEq X] [Fintype W] [DecidableEq W]
  [Fintype Y] [DecidableEq Y] [Fintype R] [DecidableEq R]

/-- **A register whose coefficients are on known wires** (see the module docstring). -/
structure GadgetReg (E : Enc Y W) (ψ : Wg X r ≃ W) (e : Y ≃ R × Gadget.Sp r (ZMod 2))
    (cw : Fin (2 * r + 5) ↪ X) (a b : R → ℤ) : Prop where
  ws : ∀ y j, E.enc y (ψ (.inr j)) = wsSt (e y).2.1 (e y).2.2.1 j
  tgt : ∀ y, E.enc y (ψ (.inl (cw (iT r)))) = (e y).2.2.2
  rest : ∀ y y', (e y).1 = (e y').1 → ∀ x, x ≠ cw (iT r) →
    E.enc y (ψ (.inl x)) = E.enc y' (ψ (.inl x))
  abit : ∀ y (i : Fin (r + 1)), E.enc y (ψ (.inl (cw (iA i)))) = zbit (a (e y).1).natAbs i
  bbit : ∀ y (i : Fin (r + 1)), E.enc y (ψ (.inl (cw (iB i)))) = zbit (b (e y).1).natAbs i
  asgn : ∀ y, E.enc y (ψ (.inl (cw (iSa r)))) = if a (e y).1 < 0 then 1 else 0
  bsgn : ∀ y, E.enc y (ψ (.inl (cw (iSb r)))) = if b (e y).1 < 0 then 1 else 0
  alt : ∀ ρ, (a ρ).natAbs < 2 ^ (r + 1)
  blt : ∀ ρ, (b ρ).natAbs < 2 ^ (r + 1)

variable {E : Enc Y W} {ψ : Wg X r ≃ W} {e : Y ≃ R × Gadget.Sp r (ZMod 2)}
  {cw : Fin (2 * r + 5) ↪ X} {a b : R → ℤ}

namespace GadgetReg

variable (h : GadgetReg E ψ e cw a b)
include h

/-- The system wires of a register value: those of the code. -/
theorem sys_eq (y y' : Y) (h1 : (e y).1 = (e y').1) (h2 : (e y).2.2.2 = (e y').2.2.2) (x : X) :
    E.enc y (ψ (.inl x)) = E.enc y' (ψ (.inl x)) := by
  by_cases hx : x = cw (iT r)
  · subst hx; rw [h.tgt, h.tgt, h2]
  · exact h.rest y y' h1 x hx

/-- The full code from the system wires and a clean workspace. -/
theorem enc_of_sys (q : R × ZMod 2) :
    (fun w => Sum.elim (fun x => E.enc (e.symm (q.1, (Gadget.u0 r, 0, q.2))) (ψ (.inl x)))
      (wsSt (Gadget.u0 r) 0) (ψ.symm w)) = E.enc (e.symm (q.1, (Gadget.u0 r, 0, q.2))) := by
  funext w
  obtain ⟨v, rfl⟩ := ψ.surjective w
  rw [Equiv.symm_apply_apply]
  rcases v with x | j
  · rfl
  · show wsSt (Gadget.u0 r) 0 j = _
    rw [h.ws, Equiv.apply_symm_apply]

/-- **The system register of a register with coefficients on known wires.** -/
noncomputable def sys : Sys r cw R where
  E := { enc := fun q x => E.enc (e.symm (q.1, (Gadget.u0 r, 0, q.2))) (ψ (.inl x))
         dec := fun z => ((e (E.dec fun w => Sum.elim z (wsSt (Gadget.u0 r) 0) (ψ.symm w))).1,
           (e (E.dec fun w => Sum.elim z (wsSt (Gadget.u0 r) 0) (ψ.symm w))).2.2.2)
         dec_enc := fun q => by
           rw [h.enc_of_sys q, E.dec_enc, Equiv.apply_symm_apply] }
  a := a
  b := b
  tgt ρ t := by
    funext x
    simp only
    by_cases hx : x = cw (iT r)
    · subst hx
      rw [Function.update_self, h.tgt, Equiv.apply_symm_apply]
    · rw [Function.update_of_ne hx]
      exact h.rest _ _ (by simp) x hx
  abit ρ t i := by
    show E.enc _ _ = _
    rw [h.abit, Equiv.apply_symm_apply]
  bbit ρ t i := by
    show E.enc _ _ = _
    rw [h.bbit, Equiv.apply_symm_apply]
  asgn ρ t := by
    show E.enc _ _ = _
    rw [h.asgn, Equiv.apply_symm_apply]
  bsgn ρ t := by
    show E.enc _ _ = _
    rw [h.bsgn, Equiv.apply_symm_apply]
  alt := h.alt
  blt := h.blt

theorem encB_sys (y : Y) (w : Wg X r) : E.enc y (ψ w) = encB h.sys (e y) w := by
  rcases w with x | j
  · show E.enc y (ψ (.inl x)) = E.enc (e.symm ((e y).1, (Gadget.u0 r, 0, (e y).2.2.2))) (ψ (.inl x))
    exact h.sys_eq _ _ (by simp) (by simp) x
  · show E.enc y (ψ (.inr j)) = wsSt (e y).2.1 (e y).2.2.1 j
    exact h.ws y j

/-- **The relabelled round implements the controlled round**, exactly. -/
theorem impl (k : PK) :
    Impl E ((roundW cw k).map ψ).eval
      ((ctrl fun ρ => oaaRound (Gadget.coefV r (Qh r) (a ρ) (b ρ) (PK.mat k))
        (Gadget.port r) (Gadget.port r)).submatrix e e) 0 :=
  roundW_impl_reg h.sys ψ E e h.encB_sys k

theorem round_mem (k : PK) :
    ((ctrl fun ρ => oaaRound (Gadget.coefV r (Qh r) (a ρ) (b ρ) (PK.mat k))
      (Gadget.port r) (Gadget.port r)).submatrix e e) ∈ unitaryGroup Y ℂ :=
  WCirc.submatrix_equiv_mem_unitaryGroup (ctrl_mem_unitaryGroup fun _ =>
    oaaRound_mem_unitaryGroup
      (Gadget.coefV_mem_unitaryGroup (Qh_mem_unitaryGroup r) _ _ (PK.mat_mem k))
      Gadget.port_isometry Gadget.port_isometry) e

/-- **The reversed round implements the adjoint of the controlled round**, exactly. -/
theorem impl_adj (k : PK) :
    Impl E ((roundW cw k).map ψ).adj.eval
      ((ctrl fun ρ => oaaRound (Gadget.coefV r (Qh r) (a ρ) (b ρ) (PK.mat k))
        (Gadget.port r) (Gadget.port r)).submatrix e e)ᴴ 0 :=
  (h.impl k).adj_circ (h.round_mem k)

end GadgetReg

end Reg

/-! ### Compute the coefficients, run the gadget, uncompute -/

section Computed

variable {r : ℕ} {W Y R : Type*} [Fintype W] [DecidableEq W] [Fintype Y] [DecidableEq Y]
  [Fintype R] [DecidableEq R]

/-- The canonical bits of a pair of coefficients: the magnitude bits of `a`, of `b`, the signs. -/
def coefBits (r : ℕ) (a b : ℤ) (j : Fin (2 * r + 4)) : ZMod 2 :=
  if (j : ℕ) < r + 1 then zbit a.natAbs j
  else if (j : ℕ) < 2 * r + 2 then zbit b.natAbs (j - (r + 1))
  else if (j : ℕ) = 2 * r + 2 then (if a < 0 then 1 else 0)
  else (if b < 0 then 1 else 0)

/-- The gadget's wires: the workspace on `gw`, the system wires the others. -/
noncomputable def gψ (gw : Fin (nW r) ↪ W) : Wg (Comp gw) r ≃ W :=
  (Equiv.sumComm (Comp gw) (Fin (nW r))).trans (compEquiv gw)

theorem gψ_inl (gw : Fin (nW r) ↪ W) (x : Comp gw) : gψ gw (.inl x) = x.1 := rfl

theorem gψ_inr (gw : Fin (nW r) ↪ W) (j : Fin (nW r)) : gψ gw (.inr j) = gw j := rfl

/-- The record wires of the gadget: the computed coefficients on `outW`, the target on `tW`. -/
def gcwF (gw : Fin (nW r) ↪ W) (outW : Fin (2 * r + 4) ↪ W) (tW : W)
    (hout : ∀ j k, outW j ≠ gw k) (ht : ∀ k, tW ≠ gw k) (i : Fin (2 * r + 5)) : Comp gw :=
  if h : (i : ℕ) < 2 * r + 4 then ⟨outW ⟨i, h⟩, fun ⟨k, hk⟩ => hout _ k hk.symm⟩
  else ⟨tW, fun ⟨k, hk⟩ => ht k hk.symm⟩

theorem gcwF_inj (gw : Fin (nW r) ↪ W) (outW : Fin (2 * r + 4) ↪ W) (tW : W)
    (hout : ∀ j k, outW j ≠ gw k) (ht : ∀ k, tW ≠ gw k) (hot : ∀ j, outW j ≠ tW) :
    Function.Injective (gcwF gw outW tW hout ht) := by
  intro i i' h
  have hi := i.2
  have hi' := i'.2
  unfold gcwF at h
  split_ifs at h with h1 h2 h2
  · have := outW.injective (congrArg Subtype.val h)
    ext; simpa using this
  · exact absurd (congrArg Subtype.val h) (hot _)
  · exact absurd (congrArg Subtype.val h).symm (hot _)
  · ext; omega

/-- The record wires of the gadget. -/
def gcw (gw : Fin (nW r) ↪ W) (outW : Fin (2 * r + 4) ↪ W) (tW : W)
    (hout : ∀ j k, outW j ≠ gw k) (ht : ∀ k, tW ≠ gw k) (hot : ∀ j, outW j ≠ tW) :
    Fin (2 * r + 5) ↪ Comp gw :=
  ⟨gcwF gw outW tW hout ht, gcwF_inj gw outW tW hout ht hot⟩

/-- The encoding with the computed bits written on `outW`. -/
def withOutE (E : Enc Y W) {m : ℕ} (outW : Fin m ↪ W) (cv : Y → Fin m → ZMod 2)
    (h0 : ∀ y j, E.enc y (outW j) = 0) : Enc Y W where
  enc y := (wireLens outW).set (E.enc y) (cv y)
  dec x := E.dec ((wireLens outW).set x 0)
  dec_enc y := by
    have : (wireLens outW).set ((wireLens outW).set (E.enc y) (cv y)) 0 = E.enc y := by
      rw [BitLens.set_set]
      funext w
      by_cases hw : ∃ j, outW j = w
      · obtain ⟨j, rfl⟩ := hw
        rw [wireLens_set_tgt, h0]; rfl
      · simp only [not_exists] at hw
        rw [wireLens_set_of_not hw]
    show E.dec ((wireLens outW).set ((wireLens outW).set (E.enc y) (cv y)) 0) = y
    rw [this, E.dec_enc]

/-- **The register with the canonical coefficient bits written on `outW` is a gadget register.** -/
theorem gadgetReg_withOut (E : Enc Y W) (e : Y ≃ R × Gadget.Sp r (ZMod 2))
    (gw : Fin (nW r) ↪ W) (tW : W) (outW : Fin (2 * r + 4) ↪ W)
    (hout : ∀ j k, outW j ≠ gw k) (ht : ∀ k, tW ≠ gw k) (hot : ∀ j, outW j ≠ tW)
    (hws : ∀ y j, E.enc y (gw j) = wsSt (e y).2.1 (e y).2.2.1 j)
    (htgt : ∀ y, E.enc y tW = (e y).2.2.2)
    (hrest : ∀ y y', (e y).1 = (e y').1 → ∀ w, w ≠ tW → (∀ k, w ≠ gw k) → E.enc y w = E.enc y' w)
    (a b : R → ℤ) (halt : ∀ ρ, (a ρ).natAbs < 2 ^ (r + 1)) (hblt : ∀ ρ, (b ρ).natAbs < 2 ^ (r + 1))
    (hout0 : ∀ y j, E.enc y (outW j) = 0) :
    GadgetReg (withOutE E outW (fun y => coefBits r (a (e y).1) (b (e y).1)) hout0) (gψ gw) e
      (gcw gw outW tW hout ht hot) a b := by
  set cv : Y → Fin (2 * r + 4) → ZMod 2 := fun y => coefBits r (a (e y).1) (b (e y).1) with hcv
  set E' := withOutE E outW cv hout0 with hE'
  have hE'enc : ∀ y w, E'.enc y w = (wireLens outW).set (E.enc y) (cv y) w := fun _ _ => rfl
  have hoff : ∀ y w, (∀ j, outW j ≠ w) → E'.enc y w = E.enc y w := fun y w hw => by
    rw [hE'enc, wireLens_set_of_not hw]
  have hon : ∀ y j, E'.enc y (outW j) = cv y j := fun y j => by rw [hE'enc, wireLens_set_tgt]
  show GadgetReg E' (gψ gw) e (gcw gw outW tW hout ht hot) a b
  refine ⟨fun y j => ?_, fun y => ?_, fun y y' h1 x hx => ?_, fun y i => ?_, fun y i => ?_,
    fun y => ?_, fun y => ?_, halt, hblt⟩
  · rw [gψ_inr, hoff y _ (fun j' h => hout j' j h), hws]
  · show E'.enc y (gcwF gw outW tW hout ht (CoefG.iT r)).1 = _
    rw [gcwF, dite_eq_right (by simp [CoefG.iT])]
    rw [hoff y _ (fun j h => hot j h), htgt]
  · rw [gψ_inl]
    by_cases hxo : ∃ j, outW j = x.1
    · obtain ⟨j, hj⟩ := hxo
      rw [← hj, hon, hon, hcv]
      simp only [h1]
    · simp only [not_exists] at hxo
      rw [hoff y _ hxo, hoff y' _ hxo]
      refine hrest y y' h1 x.1 (fun h => hx ?_) (fun k h => x.2 ⟨k, h.symm⟩)
      apply Subtype.ext
      show x.1 = (gcwF gw outW tW hout ht (CoefG.iT r)).1
      rw [gcwF, dite_eq_right (by simp [CoefG.iT])]
      exact h
  · show E'.enc y (gcwF gw outW tW hout ht (CoefG.iA i)).1 = _
    rw [gcwF, dite_eq_left (by simp [CoefG.iA]; omega)]
    rw [hon, hcv]
    have h1 : ((⟨(CoefG.iA i : ℕ), by simp [CoefG.iA]; omega⟩ : Fin (2 * r + 4)) : ℕ) < r + 1 := by
      simp only [CoefG.iA, Fin.val_mk]; omega
    simp only [coefBits]
    rw [ite_eq_left h1]
    rfl
  · show E'.enc y (gcwF gw outW tW hout ht (CoefG.iB i)).1 = _
    rw [gcwF, dite_eq_left (by simp [CoefG.iB]; omega)]
    rw [hon, hcv]
    have h1 : ¬ ((⟨(CoefG.iB i : ℕ), by simp [CoefG.iB]; omega⟩ : Fin (2 * r + 4)) : ℕ) < r + 1 := by
      simp only [CoefG.iB, Fin.val_mk]; omega
    have h2 : ((⟨(CoefG.iB i : ℕ), by simp [CoefG.iB]; omega⟩ : Fin (2 * r + 4)) : ℕ) <
        2 * r + 2 := by simp only [CoefG.iB, Fin.val_mk]; omega
    simp only [coefBits]
    rw [ite_eq_right h1, ite_eq_left h2]
    simp [CoefG.iB]
  · show E'.enc y (gcwF gw outW tW hout ht (CoefG.iSa r)).1 = _
    rw [gcwF, dite_eq_left (by simp [CoefG.iSa])]
    rw [hon, hcv]
    have h1 : ¬ ((⟨(CoefG.iSa r : ℕ), by simp [CoefG.iSa]⟩ : Fin (2 * r + 4)) : ℕ) < r + 1 := by
      simp only [CoefG.iSa, Fin.val_mk]; omega
    have h2 : ¬ ((⟨(CoefG.iSa r : ℕ), by simp [CoefG.iSa]⟩ : Fin (2 * r + 4)) : ℕ) <
        2 * r + 2 := by simp only [CoefG.iSa, Fin.val_mk]; omega
    have h3 : ((⟨(CoefG.iSa r : ℕ), by simp [CoefG.iSa]⟩ : Fin (2 * r + 4)) : ℕ) = 2 * r + 2 := by
      simp [CoefG.iSa]
    simp only [coefBits]
    rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
  · show E'.enc y (gcwF gw outW tW hout ht (CoefG.iSb r)).1 = _
    rw [gcwF, dite_eq_left (by simp [CoefG.iSb])]
    rw [hon, hcv]
    have h1 : ¬ ((⟨(CoefG.iSb r : ℕ), by simp [CoefG.iSb]⟩ : Fin (2 * r + 4)) : ℕ) < r + 1 := by
      simp only [CoefG.iSb, Fin.val_mk]; omega
    have h2 : ¬ ((⟨(CoefG.iSb r : ℕ), by simp [CoefG.iSb]⟩ : Fin (2 * r + 4)) : ℕ) <
        2 * r + 2 := by simp only [CoefG.iSb, Fin.val_mk]; omega
    have h3 : ¬ ((⟨(CoefG.iSb r : ℕ), by simp [CoefG.iSb]⟩ : Fin (2 * r + 4)) : ℕ) = 2 * r + 2 := by
      simp only [CoefG.iSb, Fin.val_mk]; omega
    simp only [coefBits]
    rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]

/-- **Compute the coefficients, run the gadget, uncompute.** For a register split as
`e : Y ≃ R × Sp r (ZMod 2)` whose gadget workspace is on the wires `gw` (`hws`) and whose target is
on the wire `tW` (`htgt`), every other wire depending only on the record part (`hrest`), a
let-program that writes the canonical bits of the coefficients `a ρ`, `b ρ` on the clean wires
`outW` gives a circuit implementing the controlled round exactly. -/
theorem gadget_wordAct_impl (E : Enc Y W) (e : Y ≃ R × Gadget.Sp r (ZMod 2))
    (gw : Fin (nW r) ↪ W) (tW : W) (outW : Fin (2 * r + 4) ↪ W)
    (hout : ∀ j k, outW j ≠ gw k) (ht : ∀ k, tW ≠ gw k) (hot : ∀ j, outW j ≠ tW)
    (hws : ∀ y j, E.enc y (gw j) = wsSt (e y).2.1 (e y).2.2.1 j)
    (htgt : ∀ y, E.enc y tW = (e y).2.2.2)
    (hrest : ∀ y y', (e y).1 = (e y').1 → ∀ w, w ≠ tW → (∀ k, w ≠ gw k) → E.enc y w = E.enc y' w)
    (a b : R → ℤ) (halt : ∀ ρ, (a ρ).natAbs < 2 ^ (r + 1)) (hblt : ∀ ρ, (b ρ).natAbs < 2 ^ (r + 1))
    {Wd n G : ℕ} (hWd : 2 ≤ Wd) {inW : Fin n ↪ W} {pad : Fin n × Fin (Wd - 1) → W}
    {work : Fin G → W} {dflt : W}
    (hinj : Function.Injective (Sum.elim inW (Sum.elim pad work)))
    (hdis : ∀ x j, Sum.elim inW (Sum.elim pad work) x ≠ outW j)
    {es : List WExp} (hok : LetsOK es n) (hG : 2 + 6 * Wd ^ 2 * letsSize es ≤ G)
    {o : Fin (2 * r + 4) → ℕ × ℕ}
    (hpad : ∀ y p, E.enc y (pad p) = 0) (hwork : ∀ y g, E.enc y (work g) = 0)
    (hout0 : ∀ y j, E.enc y (outW j) = 0)
    (hP : ∀ y, ProgBits Wd es o (fun i => E.enc y (inW i)) (coefBits r (a (e y).1) (b (e y).1)))
    (k : PK) :
    Impl E (wordActC Wd inW outW pad work dflt es o
        ((roundW (gcw gw outW tW hout ht hot) k).map (gψ gw))).eval
      ((ctrl fun ρ => oaaRound (Gadget.coefV r (Qh r) (a ρ) (b ρ) (PK.mat k))
        (Gadget.port r) (Gadget.port r)).submatrix e e) 0 := by
  set cv : Y → Fin (2 * r + 4) → ZMod 2 := fun y => coefBits r (a (e y).1) (b (e y).1) with hcv
  set E' := withOutE E outW cv hout0 with hE'
  have hg : GadgetReg E' (gψ gw) e (gcw gw outW tW hout ht hot) a b :=
    gadgetReg_withOut E e gw tW outW hout ht hot hws htgt hrest a b halt hblt hout0
  exact Impl.of_wordAct hWd hinj hdis hok hG hpad hwork hout0 cv hP (E' := E')
    (fun _ => rfl) (hg.impl k)

/-- **Compute the coefficients with a let-program with selections and word inputs, run the
gadget, uncompute** (`LinAct.lean`): the same implementation as `gadget_wordAct_impl`, the
coefficient bits computed with `2 + lletsCost` gates. -/
theorem lgadget_wordAct_impl (E : Enc Y W) (e : Y ≃ R × Gadget.Sp r (ZMod 2))
    (gw : Fin (nW r) ↪ W) (tW : W) (outW : Fin (2 * r + 4) ↪ W)
    (hout : ∀ j k, outW j ≠ gw k) (ht : ∀ k, tW ≠ gw k) (hot : ∀ j, outW j ≠ tW)
    (hws : ∀ y j, E.enc y (gw j) = wsSt (e y).2.1 (e y).2.2.1 j)
    (htgt : ∀ y, E.enc y tW = (e y).2.2.2)
    (hrest : ∀ y y', (e y).1 = (e y').1 → ∀ w, w ≠ tW → (∀ k, w ≠ gw k) → E.enc y w = E.enc y' w)
    (a b : R → ℤ) (halt : ∀ ρ, (a ρ).natAbs < 2 ^ (r + 1)) (hblt : ∀ ρ, (b ρ).natAbs < 2 ^ (r + 1))
    {Wd K n G : ℕ} (hK : K < Wd) {inW : Fin (n * K) ↪ W} {pad : Fin n × Fin (Wd - K) → W}
    {work : Fin G → W} {dflt : W}
    (hinj : Function.Injective (Sum.elim inW (Sum.elim pad work)))
    (hdis : ∀ x j, Sum.elim inW (Sum.elim pad work) x ≠ outW j)
    {xs : List LX.LE} (hok : LX.LLetsOK xs n) (hG : 2 + LX.lletsCost Wd xs ≤ G)
    {o : Fin (2 * r + 4) → ℕ × ℕ}
    (hpad : ∀ y p, E.enc y (pad p) = 0) (hwork : ∀ y g, E.enc y (work g) = 0)
    (hout0 : ∀ y j, E.enc y (outW j) = 0)
    (hP : ∀ y, LX.LProgBits Wd xs o (fun i => E.enc y (inW i))
      (coefBits r (a (e y).1) (b (e y).1)))
    (k : PK) :
    Impl E (LX.lwordActC Wd K inW outW pad work dflt xs o
        ((roundW (gcw gw outW tW hout ht hot) k).map (gψ gw))).eval
      ((ctrl fun ρ => oaaRound (Gadget.coefV r (Qh r) (a ρ) (b ρ) (PK.mat k))
        (Gadget.port r) (Gadget.port r)).submatrix e e) 0 := by
  have hg := gadgetReg_withOut E e gw tW outW hout ht hot hws htgt hrest a b halt hblt hout0
  exact LX.Impl.of_lwordAct hK hinj hdis hok hG hpad hwork hout0 _ hP (fun _ => rfl) (hg.impl k)

end Computed

end PrepG

end Refined

end LinearQuerySynthesis

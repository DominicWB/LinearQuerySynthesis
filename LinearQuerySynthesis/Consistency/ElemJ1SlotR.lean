import LinearQuerySynthesis.Consistency.ElemJ1WordGate

/-! # Theorem J.1 in elementary gates: the word-controlled gate through a word reader -/

/-!
* `ctlPR`, `slotMR`: the control and the slot matrix through the reader;
* `slotMR_eq_ctrlG`, `Impl.of_slotCoreR`: as `slotM_eq_ctrlG`, `Impl.of_slotCore`;
* **`Impl.of_slotR`**: the slot circuit `slotC` (with `k'` digit inputs) implements `slotMR` exactly
  on any encoding with `rd w` on the first `k'` input wires and the port flag on the last one.
  For `rd = id` this is `Impl.of_slot`.
-/

open scoped Matrix

namespace LinearQuerySynthesis.RandomSubcubic.ElemJ1
open Matrix Elem RecursiveBuffer

section SlotR

variable {Y : Type} [Fintype Y] [DecidableEq Y] {d m t k k' : ℕ}
  (e : Fin d ≃ St (Fin m) ⊕ Fin t) (port : Fin d → Y) (rd : Word k → Word k')

/-- **The control of slot `(j, a)` through the reader**: digit `j` of `rd w` is `a` and the port
flag is on. -/
def ctlPR (j a : ℕ) (z : Word k × Y) : Prop :=
  digitR (GateFields.radix m) j (bitsNat (rd z.1)) = a ∧ IsAct e port z.2

instance (j a : ℕ) : DecidablePred (ctlPR e port rd j a) := fun z => by
  unfold ctlPR; infer_instance

/-- **The slot matrix through the reader.** -/
noncomputable def slotMR (j a : ℕ) : Matrix (Word k × Y) (Word k × Y) ℂ :=
  ctrl fun w => if digitR (GateFields.radix m) j (bitsNat (rd w)) = a then
    embed (basisEmb port) (letM e a) else 1

/-- As `slotM_eq_ctrlG`, through the reader. -/
theorem slotMR_eq_ctrlG {W : Type*} [DecidableEq W] [Fintype W] (Ec : Enc (Word k × Y) W)
    (q : Fin m ↪ W) (hp : Function.Injective port) {j a : ℕ} {g : EG (Fin m)}
    (hg : GateFields.localGate m a = some g)
    (hq : ∀ w s s', Ec.enc (w, aSt e port s') = (wireLens q).set (Ec.enc (w, aSt e port s)) s') :
    slotMR e port rd j a = ctrlG Ec q (ctlPR e port rd j a) g.adj.mat := by
  have hbits : ∀ w s, bitsQ q (Ec.enc (w, aSt e port s)) = s := fun w s => by
    rw [hq w s s, bitsQ_set]
  have hoff : ∀ w s z', OffQ q (Ec.enc z') (Ec.enc (w, aSt e port s)) ↔
      ∃ s', z' = (w, aSt e port s') := by
    intro w s z'
    constructor
    · intro h
      refine ⟨bitsQ q (Ec.enc z'), Ec.enc_injective ?_⟩
      rw [hq w s]
      exact eq_set_of_offQ q h
    · rintro ⟨s', rfl⟩
      rw [hq w s s']
      exact offQ_set q _ _
  ext ⟨w', y'⟩ ⟨w, y⟩
  rw [slotMR, ctrl_apply, ctrlG, Matrix.of_apply]
  dsimp only
  by_cases hw : w' = w
  · subst hw
    rw [ite_eq_left rfl]
    by_cases hd : digitR (GateFields.radix m) j (bitsNat (rd w')) = a
    · rw [ite_eq_left hd]
      by_cases hy : IsAct e port y
      · obtain ⟨s, rfl⟩ := hy
        have hc : ctlPR e port rd j a (w', aSt e port s) := by unfold ctlPR; exact ⟨hd, s, rfl⟩
        rw [ite_eq_left hc]
        by_cases hy' : IsAct e port y'
        · obtain ⟨s', rfl⟩ := hy'
          rw [ite_eq_left ((hoff w' s _).2 ⟨s', rfl⟩), hbits, hbits, aSt, aSt, embed_port port hp,
            letM_apply e hg, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
          rfl
        · have hno : ¬ OffQ q (Ec.enc (w', y')) (Ec.enc (w', aSt e port s)) := fun h => by
            obtain ⟨s', hs'⟩ := (hoff w' s _).1 h
            exact hy' ⟨s', (Prod.mk.inj hs').2⟩
          rw [ite_eq_right hno]
          by_cases hr : ∃ x', y' = port x'
          · obtain ⟨x', rfl⟩ := hr
            rw [aSt, embed_port port hp, letM_apply e hg, Equiv.apply_symm_apply]
            rcases hx : e x' with s' | r'
            · exact absurd ⟨s', aSt_of_inl e port hx⟩ hy'
            · simp [UndoBasis.active]
          · simp only [not_exists] at hr
            rw [aSt, embed_port_out port hp hr]
      · have hc : ¬ ctlPR e port rd j a (w', y) := fun h => hy (by unfold ctlPR at h; exact h.2)
        rw [ite_eq_right hc]
        by_cases hr : ∃ x, y = port x
        · obtain ⟨x, rfl⟩ := hr
          rcases hx : e x with s | r
          · exact absurd ⟨s, aSt_of_inl e port hx⟩ hy
          · by_cases hr' : ∃ x', y' = port x'
            · obtain ⟨x', rfl⟩ := hr'
              rw [embed_port port hp, letM_apply e hg, hx]
              rcases hx' : e x' with s' | r'
              · have hne : x' ≠ x := fun h => by rw [h, hx] at hx'; exact Sum.inr_ne_inl hx'
                simp [UndoBasis.active, hp.eq_iff, hne]
              · have hiff : x' = x ↔ r' = r := by
                  constructor
                  · intro h; rw [h, hx] at hx'; exact (Sum.inr_injective hx').symm
                  · intro h; apply e.injective; rw [hx, hx', h]
                simp [UndoBasis.active, hp.eq_iff, hiff, one_apply]
            · simp only [not_exists] at hr'
              rw [embed_port_out port hp hr']
              have : (w', y') ≠ (w', port x) := fun h => hr' x (Prod.mk.inj h).2
              rw [ite_eq_right this]
        · simp only [not_exists] at hr
          rw [embed_out port hr]
          simp
    · have hc : ¬ ctlPR e port rd j a (w', y) := fun h => hd (by unfold ctlPR at h; exact h.1)
      rw [ite_eq_right hd, ite_eq_right hc, one_apply]
      simp
  · rw [ite_eq_right hw]
    split_ifs with hc ho h2
    · exfalso
      unfold ctlPR at hc
      obtain ⟨s, rfl⟩ := hc.2
      obtain ⟨s', hs'⟩ := (hoff w s _).1 ho
      exact hw (Prod.mk.inj hs').1
    · rfl
    · exact absurd (Prod.mk.inj h2).1 hw
    · rfl

/-- As `Impl.of_slotCore`, through the reader. -/
theorem Impl.of_slotCoreR {W : Type*} [DecidableEq W] [Fintype W] {Ec : Enc (Word k × Y) W}
    (q : Fin m ↪ W) {cw ta : W} (hca : cw ≠ ta) (hqc : ∀ i, q i ≠ cw) (hqa : ∀ i, q i ≠ ta)
    (hp : Function.Injective port) {j a : ℕ} {g : EG (Fin m)}
    (hg : GateFields.localGate m a = some g)
    (hq : ∀ w s s', Ec.enc (w, aSt e port s') = (wireLens q).set (Ec.enc (w, aSt e port s)) s')
    (hc : ∀ z, Ec.enc z cw = if ctlPR e port rd j a z then 1 else 0) (ha : ∀ z, Ec.enc z ta = 0) :
    Impl Ec (cEG cw ta (g.adj.map q)).eval (slotMR e port rd j a) 0 := by
  rw [slotMR_eq_ctrlG e port rd Ec q hp hg hq]
  refine Impl.of_ctrlGate q hca hqc hqa _ hc ha (fun z hz s => ?_) g.adj
  unfold ctlPR at hz
  obtain ⟨s₀, hs₀⟩ := hz.2
  refine ⟨(z.1, aSt e port s), ?_⟩
  rw [hq z.1 s₀ s, ← hs₀]

/-- **Word-controlled embedded elementary gate through a reader (`Impl.of_slotR`).** On an encoding `Ef` of `Word k × Y` with `rd w` on the first `k'`
wires of `inW`, the port flag `[IsAct]` on its last wire, the active qubits of the port on `q`, and
the wires `cw`, `ta`, `pad`, `work` clean, the slot circuit (digit test on `k'` inputs) implements
the slot matrix through the reader with error `0`. -/
theorem Impl.of_slotR {W : Type*} [DecidableEq W] [Fintype W] {Ef : Enc (Word k × Y) W}
    {Wi Gi : ℕ} (hW1 : 3 * k' + 2 ≤ Wi) (hW2 : GateFields.radix m + 2 ≤ Wi)
    (hGi : 2 + 6 * Wi ^ 2 * (3 * k' + 30) ≤ Gi)
    {inW : Fin (k' + 1) ↪ W} {cw ta : W} {pad : Fin (k' + 1) × Fin (Wi - 1) → W}
    {work : Fin Gi → W} (q : Fin m ↪ W)
    (hinj : Function.Injective (Sum.elim inW (Sum.elim pad work)))
    (hout : ∀ x, Sum.elim inW (Sum.elim pad work) x ≠ cw)
    (hca : cw ≠ ta) (hqc : ∀ i, q i ≠ cw) (hqa : ∀ i, q i ≠ ta)
    (hpad : ∀ z p, Ef.enc z (pad p) = 0) (hwork : ∀ z g, Ef.enc z (work g) = 0)
    (hcw : ∀ z, Ef.enc z cw = 0) (hta : ∀ z, Ef.enc z ta = 0)
    (hword : ∀ z i, Ef.enc z (inW (Fin.castSucc i)) = rd z.1 i)
    (hflag : ∀ z, Ef.enc z (inW (Fin.last k')) = if IsAct e port z.2 then 1 else 0)
    (hp : Function.Injective port)
    (hq : ∀ w s s', Ef.enc (w, aSt e port s') = (wireLens q).set (Ef.enc (w, aSt e port s)) s')
    (j a : ℕ) :
    Impl Ef (slotC Wi Gi inW cw ta pad work q j a).eval (slotMR e port rd j a) 0 := by
  unfold slotC
  rcases hg : GateFields.localGate m a with _ | g
  · have : slotMR e port rd j a = 1 := by
      have h1 : embed (basisEmb port) (letM e a) = 1 := by
        rw [letM_none e hg]; simp [embed]
      rw [slotMR]
      simp only [h1, ite_self]
      exact ctrl_one
    rw [this]
    exact Impl.one
  · have hR : 0 < GateFields.radix m := lt_max_of_lt_left Nat.one_pos
    have ha := localGate_lt hg
    have hRB : GateFields.radix m ≤ 2 ^ GateFields.radix m := Nat.lt_two_pow_self.le
    set cv : Word k × Y → Fin 1 → ZMod 2 := fun z _ =>
      if digitR (GateFields.radix m) j (bitsNat (rd z.1)) = a then Ef.enc z (inW (Fin.last k'))
      else 0 with hcv
    let Ec := Enc.setOut Ef (oneEmb cw) cv (fun z _ => hcw z)
    have hEc : ∀ z, Ec.enc z = (wireLens (oneEmb cw)).set (Ef.enc z) (cv z) := fun _ => rfl
    have hcwc : ∀ z, Ec.enc z cw = if ctlPR e port rd j a z then 1 else 0 := fun z => by
      rw [hEc]
      refine (wireLens_set_tgt (oneEmb cw) (Ef.enc z) (cv z) 0).trans ?_
      rw [hcv]
      dsimp only
      unfold ctlPR
      rw [hflag]
      by_cases h1 : digitR (GateFields.radix m) j (bitsNat (rd z.1)) = a <;>
        by_cases h2 : IsAct e port z.2 <;> simp [h1, h2]
    have htac : ∀ z, Ec.enc z ta = 0 := fun z => by
      rw [hEc, wireLens_set_of_not (fun _ e => hca e), hta]
    have hqc' : ∀ w s s', Ec.enc (w, aSt e port s') =
        (wireLens q).set (Ec.enc (w, aSt e port s)) s' := fun w s s' => by
      have hcv' : cv (w, aSt e port s') = cv (w, aSt e port s) := by
        rw [hcv]; dsimp only
        rw [hflag, hflag, ite_eq_left (isAct_aSt e port s'), ite_eq_left (isAct_aSt e port s)]
      rw [hEc, hEc, hcv', hq w s s',
        wireLens_set_comm (oneEmb cw) q (fun _ i e => hqc i e.symm)]
    refine Impl.of_wordAct (by omega) hinj (fun x _ => hout x) (digProg_ok _ _ _ _ _)
      (by rw [letsSize_digProg]; exact hGi) hpad hwork (fun z _ => hcw z) cv (fun z => ?_)
      (E' := Ec) (fun _ => rfl) (Impl.of_slotCoreR e port rd q hca hqc hqa hp hg hqc' hcwc htac)
    exact digBits (fun i => Ef.enc z (inW i)) hR ha hRB hW1 hW2 (bitsNat_lt (rd z.1))
      (fun i => by rw [hword, natBits_bitsNat])

end SlotR

end LinearQuerySynthesis.RandomSubcubic.ElemJ1

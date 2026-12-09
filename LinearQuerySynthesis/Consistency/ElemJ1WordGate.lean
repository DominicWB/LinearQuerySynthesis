import LinearQuerySynthesis.Consistency.ElemJ1CtrlGate
import LinearQuerySynthesis.Consistency.ElemJ1DigitProg
import LinearQuerySynthesis.RandomSubcubic.RecursiveBuffer

/-! # Theorem J.1 in elementary gates: one word-controlled embedded elementary gate, exactly -/

/-!
`RecursiveBuffer.wrap` applies `ctrl fun w => embed (basisEmb port) (F w)ᴴ` where `F w` is the
physical word decoded from `w` (`GateBank.matrix`). Its factor for slot `(j, a)` (digit `j` of the
stored word equal to the code `a`) is

  `slotM e port j a = ctrl fun w => if digit_j(w) = a then embed (basisEmb port) (letM e a) else 1`,

with `letM e a` the adjoint physical letter of code `a` (`GateFields.localGate`, `GateRows.physical`).

* `slotM_eq_ctrlG`: on an encoding where the active qubits of the port sit on wires `q`, the slot
  matrix is the gate `g†` on the bits of `q`, controlled by `[digit_j = a] ∧ [port flag]`.
* `Impl.of_slotCore`: the controlled gate `cEG` (controlled `H` by `V† · CNOT · V`, controlled `T`,
  `T†` by a clean Toffoli pair, Toffoli for CNOT; at most 39 gates, `length_cEG_le`) implements it
  exactly when the control bit is on a wire.
* `Impl.of_slot`: with the control bit computed and uncomputed by the reversible digit test
  `digProg` (the package's let-program compiler `wordActC`, Bennett's compute-act-uncompute), the
  slot circuit `slotC` implements `slotM e port j a` exactly (error `0`) on any encoding with the
  word on `inW`, the port flag on the last input wire and all ancillas clean.
-/

open scoped Matrix

namespace LinearQuerySynthesis.RandomSubcubic.ElemJ1
open Matrix Elem RecursiveBuffer

/-! ### Writing an output register into an encoding -/

section SetOut

variable {Y W : Type*} [DecidableEq W] [Fintype W] {n : ℕ}

/-- The encoding `E` with the bits `cv y` written on its clean wires `outW`. -/
def Enc.setOut (E : Enc Y W) (outW : Fin n ↪ W) (cv : Y → Fin n → ZMod 2)
    (h0 : ∀ y j, E.enc y (outW j) = 0) : Enc Y W where
  enc y := (wireLens outW).set (E.enc y) (cv y)
  dec x := E.dec ((wireLens outW).set x 0)
  dec_enc y := by
    have : (wireLens outW).set ((wireLens outW).set (E.enc y) (cv y)) 0 = E.enc y := by
      rw [(wireLens outW).set_set]
      funext w
      by_cases hw : ∃ j, outW j = w
      · obtain ⟨j, rfl⟩ := hw
        rw [wireLens_set_tgt, h0]; rfl
      · simp only [not_exists] at hw
        rw [wireLens_set_of_not hw]
    rw [this, E.dec_enc]

theorem wireLens_set_comm {n' : ℕ} (a : Fin n ↪ W) (b : Fin n' ↪ W) (hab : ∀ i j, a i ≠ b j)
    (x : St W) (u : Fin n → ZMod 2) (v : Fin n' → ZMod 2) :
    (wireLens a).set ((wireLens b).set x v) u = (wireLens b).set ((wireLens a).set x u) v := by
  funext w
  by_cases ha : ∃ i, a i = w
  · obtain ⟨i, rfl⟩ := ha
    rw [wireLens_set_tgt, wireLens_set_of_not (fun j e => hab i j e.symm), wireLens_set_tgt]
  · simp only [not_exists] at ha
    rw [wireLens_set_of_not ha]
    by_cases hb : ∃ j, b j = w
    · obtain ⟨j, rfl⟩ := hb
      rw [wireLens_set_tgt, wireLens_set_tgt]
    · simp only [not_exists] at hb
      rw [wireLens_set_of_not hb, wireLens_set_of_not hb, wireLens_set_of_not ha]

/-- One wire as a register. -/
def oneEmb (c : W) : Fin 1 ↪ W := ⟨fun _ => c, fun a b _ => Subsingleton.elim a b⟩

end SetOut

/-! ### The slot matrix -/

section Slot

variable {Y : Type} [Fintype Y] [DecidableEq Y] {d m t k : ℕ}
  (e : Fin d ≃ St (Fin m) ⊕ Fin t) (port : Fin d → Y)

/-- The child state of the port in the qubit sector with qubits `s`. -/
def aSt (s : St (Fin m)) : Y := port (e.symm (.inl s))

/-- **The port flag**: the child state is in the port, in the qubit sector. -/
def IsAct (y : Y) : Prop := ∃ s, y = aSt e port s

instance : DecidablePred (IsAct e port) := fun y => by unfold IsAct; infer_instance

/-- The adjoint physical letter of code `a` (the identity for the idle codes). -/
noncomputable def letM (a : ℕ) : Matrix (Fin d) (Fin d) ℂ :=
  (GateFields.localGate m a).elim 1 fun g => (GateRows.physical e g)ᴴ

/-- **The control of slot `(j, a)`**: digit `j` of the word is `a` and the port flag is on. -/
def ctlP (j a : ℕ) (z : Word k × Y) : Prop :=
  digitR (GateFields.radix m) j (bitsNat z.1) = a ∧ IsAct e port z.2

instance (j a : ℕ) : DecidablePred (ctlP (k := k) e port j a) := fun z => by
  unfold ctlP; infer_instance

/-- **The slot matrix**: the embedded adjoint letter `a`, controlled by digit `j` of the word. -/
noncomputable def slotM (j a : ℕ) : Matrix (Word k × Y) (Word k × Y) ℂ :=
  ctrl fun w => if digitR (GateFields.radix m) j (bitsNat w) = a then
    embed (basisEmb port) (letM e a) else 1

omit [Fintype Y] [DecidableEq Y] in
theorem letM_apply {a : ℕ} {g : EG (Fin m)} (hg : GateFields.localGate m a = some g)
    (x' x : Fin d) : letM e a x' x = UndoBasis.active (B := Fin t) g.adj.mat (e x') (e x) := by
  have : letM e a = (GateRows.physical e g)ᴴ := by rw [letM, hg]; rfl
  rw [this, GateRows.physical, conjTranspose_submatrix, UndoBasis.active_adjoint, ← EG.mat_adj,
    submatrix_apply]

omit [Fintype Y] [DecidableEq Y] in
theorem letM_none {a : ℕ} (hg : GateFields.localGate m a = none) : letM e a = 1 := by
  rw [letM, hg]; rfl

omit [Fintype Y] in
theorem embed_port {V : Matrix (Fin d) (Fin d) ℂ} (hp : Function.Injective port) (x' x : Fin d) :
    embed (basisEmb port) V (port x') (port x) = V x' x := by
  simp [embed, Matrix.mul_apply, basisEmb, conjTranspose_apply, one_apply, hp.eq_iff]

omit [Fintype Y] in
theorem embed_port_out {V : Matrix (Fin d) (Fin d) ℂ} (hp : Function.Injective port) {y' : Y}
    (hy' : ∀ x, y' ≠ port x) (x : Fin d) : embed (basisEmb port) V y' (port x) = 0 := by
  simp [embed, Matrix.mul_apply, basisEmb, conjTranspose_apply, one_apply, hp.eq_iff, hy']

omit [Fintype Y] in
theorem embed_out {V : Matrix (Fin d) (Fin d) ℂ} {y : Y} (hy : ∀ x, y ≠ port x) (y' : Y) :
    embed (basisEmb port) V y' y = if y' = y then 1 else 0 := by
  simp [embed, Matrix.mul_apply, basisEmb, conjTranspose_apply, one_apply, hy]

omit [Fintype Y] [DecidableEq Y] in
theorem isAct_aSt (s : St (Fin m)) : IsAct e port (aSt e port s) := ⟨s, rfl⟩

omit [Fintype Y] [DecidableEq Y] in
theorem aSt_of_inl {x : Fin d} {s : St (Fin m)} (hx : e x = .inl s) : port x = aSt e port s := by
  rw [aSt, ← hx, Equiv.symm_apply_apply]

/-- **The slot matrix is a gate on the bits of `q` controlled by `ctlP`**, on any encoding where the
active qubits of the port sit on the wires `q`. -/
theorem slotM_eq_ctrlG {W : Type*} [DecidableEq W] [Fintype W] (Ec : Enc (Word k × Y) W)
    (q : Fin m ↪ W) (hp : Function.Injective port) {j a : ℕ} {g : EG (Fin m)}
    (hg : GateFields.localGate m a = some g)
    (hq : ∀ w s s', Ec.enc (w, aSt e port s') = (wireLens q).set (Ec.enc (w, aSt e port s)) s') :
    slotM e port j a = ctrlG Ec q (ctlP e port j a) g.adj.mat := by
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
  rw [slotM, ctrl_apply, ctrlG, Matrix.of_apply]
  dsimp only
  by_cases hw : w' = w
  · subst hw
    rw [ite_eq_left rfl]
    by_cases hd : digitR (GateFields.radix m) j (bitsNat w') = a
    · rw [ite_eq_left hd]
      by_cases hy : IsAct e port y
      · obtain ⟨s, rfl⟩ := hy
        have hc : ctlP e port j a (w', aSt e port s) := by unfold ctlP; exact ⟨hd, s, rfl⟩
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
      · have hc : ¬ ctlP e port j a (w', y) := fun h => hy (by unfold ctlP at h; exact h.2)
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
    · have hc : ¬ ctlP e port j a (w', y) := fun h => hd (by unfold ctlP at h; exact h.1)
      rw [ite_eq_right hd, ite_eq_right hc, one_apply]
      simp
  · rw [ite_eq_right hw]
    split_ifs with hc ho h2
    · exfalso
      unfold ctlP at hc
      obtain ⟨s, rfl⟩ := hc.2
      obtain ⟨s', hs'⟩ := (hoff w s _).1 ho
      exact hw (Prod.mk.inj hs').1
    · rfl
    · exact absurd (Prod.mk.inj h2).1 hw
    · rfl

/-- **The controlled letter implements the slot matrix exactly** when the control bit is on the
wire `cw` and the ancilla `ta` is clean. -/
theorem Impl.of_slotCore {W : Type*} [DecidableEq W] [Fintype W] {Ec : Enc (Word k × Y) W}
    (q : Fin m ↪ W) {cw ta : W} (hca : cw ≠ ta) (hqc : ∀ i, q i ≠ cw) (hqa : ∀ i, q i ≠ ta)
    (hp : Function.Injective port) {j a : ℕ} {g : EG (Fin m)}
    (hg : GateFields.localGate m a = some g)
    (hq : ∀ w s s', Ec.enc (w, aSt e port s') = (wireLens q).set (Ec.enc (w, aSt e port s)) s')
    (hc : ∀ z, Ec.enc z cw = if ctlP e port j a z then 1 else 0) (ha : ∀ z, Ec.enc z ta = 0) :
    Impl Ec (cEG cw ta (g.adj.map q)).eval (slotM e port j a) 0 := by
  rw [slotM_eq_ctrlG e port Ec q hp hg hq]
  refine Impl.of_ctrlGate q hca hqc hqa _ hc ha (fun z hz s => ?_) g.adj
  unfold ctlP at hz
  obtain ⟨s₀, hs₀⟩ := hz.2
  refine ⟨(z.1, aSt e port s), ?_⟩
  rw [hq z.1 s₀ s, ← hs₀]

omit [Fintype Y] [DecidableEq Y] in
theorem localGate_lt {a : ℕ} {g : EG (Fin m)} (hg : GateFields.localGate m a = some g) :
    a < GateFields.radix m := by
  unfold GateFields.localGate at hg
  unfold GateFields.radix
  split_ifs at hg with h
  · have : a < 9 * (m - 1) := by omega
    exact lt_of_lt_of_le this (le_max_right _ _)

/-- **The slot circuit**: the digit test of the word and the port flag written on `cw`, the
controlled adjoint letter on the qubit wires `q` with ancilla `ta`, the test uncomputed. The idle
codes give the empty circuit. -/
def slotC {W : Type*} [DecidableEq W] (Wi Gi : ℕ) (inW : Fin (k + 1) ↪ W) (cw ta : W)
    (pad : Fin (k + 1) × Fin (Wi - 1) → W) (work : Fin Gi → W) (q : Fin m ↪ W) (j a : ℕ) :
    ECirc W :=
  match GateFields.localGate m a with
  | some g => wordActC Wi inW (oneEmb cw) pad work cw
      (digProg k (GateFields.radix m) (GateFields.radix m) j a) (fun _ => (k + 1 + 6, 0))
      (cEG cw ta (g.adj.map q))
  | none => []

/-- **Exact word-controlled embedded elementary gate.** On an encoding `Ef` of
`Word k × Y` with the word on the first `k` wires of `inW`, the port flag `[IsAct]` on its last wire,
the active qubits of the port on `q`, and the wires `cw`, `ta`, `pad`, `work` clean, the slot circuit
implements the slot matrix with error `0`. Ancillas: `cw`, `ta`, `(k+1)(Wi-1)` padding and `Gi` work
wires, all returned clean. -/
theorem Impl.of_slot {W : Type*} [DecidableEq W] [Fintype W] {Ef : Enc (Word k × Y) W}
    {Wi Gi : ℕ} (hW1 : 3 * k + 2 ≤ Wi) (hW2 : GateFields.radix m + 2 ≤ Wi)
    (hGi : 2 + 6 * Wi ^ 2 * (3 * k + 30) ≤ Gi)
    {inW : Fin (k + 1) ↪ W} {cw ta : W} {pad : Fin (k + 1) × Fin (Wi - 1) → W} {work : Fin Gi → W}
    (q : Fin m ↪ W)
    (hinj : Function.Injective (Sum.elim inW (Sum.elim pad work)))
    (hout : ∀ x, Sum.elim inW (Sum.elim pad work) x ≠ cw)
    (hca : cw ≠ ta) (hqc : ∀ i, q i ≠ cw) (hqa : ∀ i, q i ≠ ta)
    (hpad : ∀ z p, Ef.enc z (pad p) = 0) (hwork : ∀ z g, Ef.enc z (work g) = 0)
    (hcw : ∀ z, Ef.enc z cw = 0) (hta : ∀ z, Ef.enc z ta = 0)
    (hword : ∀ z i, Ef.enc z (inW (Fin.castSucc i)) = z.1 i)
    (hflag : ∀ z, Ef.enc z (inW (Fin.last k)) = if IsAct e port z.2 then 1 else 0)
    (hp : Function.Injective port)
    (hq : ∀ w s s', Ef.enc (w, aSt e port s') = (wireLens q).set (Ef.enc (w, aSt e port s)) s')
    (j a : ℕ) :
    Impl Ef (slotC Wi Gi inW cw ta pad work q j a).eval (slotM e port j a) 0 := by
  unfold slotC
  rcases hg : GateFields.localGate m a with _ | g
  · have : slotM (k := k) e port j a = 1 := by
      have h1 : embed (basisEmb port) (letM e a) = 1 := by
        rw [letM_none e hg]; simp [embed]
      rw [slotM]
      simp only [h1, ite_self]
      exact ctrl_one
    rw [this]
    exact Impl.one
  · have hR : 0 < GateFields.radix m := lt_max_of_lt_left Nat.one_pos
    have ha := localGate_lt hg
    have hRB : GateFields.radix m ≤ 2 ^ GateFields.radix m := Nat.lt_two_pow_self.le
    set cv : Word k × Y → Fin 1 → ZMod 2 := fun z _ =>
      if digitR (GateFields.radix m) j (bitsNat z.1) = a then Ef.enc z (inW (Fin.last k)) else 0 with hcv
    let Ec := Enc.setOut Ef (oneEmb cw) cv (fun z _ => hcw z)
    have hEc : ∀ z, Ec.enc z = (wireLens (oneEmb cw)).set (Ef.enc z) (cv z) := fun _ => rfl
    have hcwc : ∀ z, Ec.enc z cw = if ctlP e port j a z then 1 else 0 := fun z => by
      rw [hEc]
      refine (wireLens_set_tgt (oneEmb cw) (Ef.enc z) (cv z) 0).trans ?_
      rw [hcv]
      dsimp only
      unfold ctlP
      rw [hflag]
      by_cases h1 : digitR (GateFields.radix m) j (bitsNat z.1) = a <;> by_cases h2 : IsAct e port z.2 <;> simp [h1, h2]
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
      (E' := Ec) (fun _ => rfl) (Impl.of_slotCore e port q hca hqc hqa hp hg hqc' hcwc htac)
    exact digBits (fun i => Ef.enc z (inW i)) hR ha hRB hW1 hW2 (bitsNat_lt z.1)
      (fun i => by rw [hword, natBits_bitsNat])

end Slot

end LinearQuerySynthesis.RandomSubcubic.ElemJ1

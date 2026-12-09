import LinearQuerySynthesis.Consistency.ElemJ1Wrap
import LinearQuerySynthesis.Consistency.ElemJ1LevelRE

/-! # Theorem J.1 in elementary gates: the word-buffer step in the form `RecursiveCircuitF.WrapImpl` -/

/-!
* `portIfaceOf`: the port interface `PortIface` of `ElemJ1Wrap.lean` holds for **any** numbered stage
 encoding with its index on known wires (`ChildIdx`) and its clean port encoded as zeros: the port
 is injective (`childPort_injective`); the index wires hold the port index in binary, so the qubits
 of the active sector `x < 2^m` are the low `m` index wires (`move_of_childIdx`); the port flag is
 "all non-index wires of the stage register clean and the index (mod `2^K₁`) below `2^m`"
 (`act_of_childIdx`, by injectivity of the encoding); `m ≤ K₁` and `dim ≤ 2^K₁` follow from the
 injectivity of the encoding (`card_le_of_childIdx`).
* `ungW_eq`: the undo gate reads the first `K₁ + K₂` word bits (`rdW (Fin.castLEEmb _)`).
* `WImpl.relabelE`, `WImpl.congrEnc`: word implementations along a wire equivalence and between
 encodings with the same codes; the wires `k ⊕ ((WS ⊕ PS) ⊕ A)` of `ElemJ1Wrap.lean` are reordered to
 `(k ⊕ WS) ⊕ (PS ⊕ A)`.

Counts: `PA = WAnc nz K₁ (K₁+K₂) m` with `nz ≤ |WS| ≤ nRw` non-index wires, `m = GateBank.wires C i`;
the fixed gate has at most `gAW` gates; the error is the child's (`εA = 0`).
-/

open scoped Matrix Matrix.Norms.L2Operator

set_option synthInstance.maxSize 8192

namespace LinearQuerySynthesis.RandomSubcubic.ElemJ1
open Matrix Elem RecursiveBuffer OracleRecords

/-! ### Relabelling word implementations -/

section Relabel

variable {Y : Type*} [Fintype Y] [DecidableEq Y] {V W : Type*} [Fintype V] [DecidableEq V]
  [Fintype W] [DecidableEq W] {T : Type*} {K : ℕ}

/-- A lens encoding along a wire equivalence. -/
theorem LensEnc.relabelE {E : Enc Y V} {L : BitLens Y K} {tgt : Fin K ↪ V}
    (h : LensEnc E L tgt) (φ : V ≃ W) : LensEnc (E.relabel φ) L (tgt.trans φ.toEmbedding) where
  get_enc y := by
    rw [← h.get_enc y]
    funext j
    rw [wireLens_get, wireLens_get, Enc.relabel_enc]
    simp
  enc_set y v := by
    funext w
    rw [Enc.relabel_enc, h.enc_set]
    by_cases hw : ∃ j, (tgt.trans φ.toEmbedding) j = w
    · obtain ⟨j, rfl⟩ := hw
      rw [wireLens_set_tgt]
      simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.symm_apply_apply]
      rw [wireLens_set_tgt]
    · simp only [not_exists] at hw
      rw [wireLens_set_of_not hw, Enc.relabel_enc, wireLens_set_of_not]
      intro j hj
      exact hw j (by simp [hj])

/-- **Word implementations along a wire equivalence.** -/
theorem WImpl.relabelE {E : Enc Y V} {e : List (EOp T K V)} {c : WCirc T K Y} {ε : ℝ}
    (h : WImpl E e c ε) (φ : V ≃ W) :
    WImpl (E.relabel φ) (e.map (EOp.map φ.toEmbedding)) c ε := by
  induction h with
  | gate h =>
    rw [← EOps.ofCirc_map]
    exact WImpl.gate (Impl.relabel h φ)
  | look h => exact WImpl.look (LensEnc.relabelE h φ)
  | seq _ _ ih₁ ih₂ =>
    rw [List.map_append]
    exact WImpl.seq ih₁ ih₂

/-- **Word implementations depend only on the codes.** -/
theorem WImpl.congrEnc {E E' : Enc Y W} (hE : ∀ y, E.enc y = E'.enc y) {e : List (EOp T K W)}
    {c : WCirc T K Y} {ε : ℝ} (h : WImpl E e c ε) : WImpl E' e c ε := by
  induction h with
  | gate h => exact WImpl.gate (Impl.congr_enc hE h)
  | look h =>
    exact WImpl.look ⟨fun y => by rw [← hE]; exact h.get_enc y,
      fun y v => by rw [← hE, ← hE]; exact h.enc_set y v⟩
  | seq _ _ ih₁ ih₂ => exact WImpl.seq ih₁ ih₂

end Relabel

/-! ### Bits -/

theorem natBits_mod' (K v : ℕ) : natBits K (v % 2 ^ K) = natBits K v := by
  funext i
  apply ZMod.val_injective
  rw [natBits_apply, natBits_apply, Nat.mod_mod]

theorem natBits_bitsNat_castLE {m K : ℕ} (h : m ≤ K) (s : Fin m → ZMod 2) (j : Fin m) :
    natBits K (bitsNat s) (Fin.castLE h j) = s j := by
  have hs := bitsNat_lt s
  have hK : bitsNat s < 2 ^ K := lt_of_lt_of_le hs (Nat.pow_le_pow_right (by norm_num) h)
  conv_rhs => rw [← natBits_bitsNat s]
  apply ZMod.val_injective
  rw [natBits_apply, natBits_apply, Nat.mod_eq_of_lt hK, Nat.mod_eq_of_lt hs, Fin.val_castLE]

theorem natBits_bitsNat_high {m K : ℕ} (s : Fin m → ZMod 2) (j : Fin K) (hj : m ≤ (j : ℕ)) :
    natBits K (bitsNat s) j = 0 := by
  apply ZMod.val_injective
  rw [natBits_apply, ZMod.val_zero]
  have hlt : bitsNat s % 2 ^ K < 2 ^ (j : ℕ) :=
    lt_of_le_of_lt (Nat.mod_le _ _)
      (lt_of_lt_of_le (bitsNat_lt s) (Nat.pow_le_pow_right (by norm_num) hj))
  rw [Nat.div_eq_of_lt hlt]

/-- The active sector of the layout: the qubits `s` sit at the index `bitsNat s`. -/
theorem layout_symm_inl_val {d m : ℕ} (h : 2 ^ m ≤ d) (s : St (Fin m)) :
    (((GateRows.layout (d := d) m h).symm (.inl s) : Fin d) : ℕ) = bitsNat s := rfl

/-! ### The port interface of any stage encoding with its index on known wires -/

section FromIdx

variable {Y : Type} [Fintype Y] [DecidableEq Y] {d L m K : ℕ} {SWt : Type*}
  {WS : Type} [Fintype WS] [DecidableEq WS]
  {idxEq : Y ≃ (Fin d ⊕ Fin L) × SWt} {z₀ : SWt} {NS : NumEnc Y WS}

omit [Fintype Y] [DecidableEq Y] in
theorem idx_childPort (x : Fin d) : idxEq (childPort idxEq z₀ x) = (Sum.inl x, z₀) := by
  simp [childPort]

omit [Fintype Y] [DecidableEq Y] in
theorem childPort_injective : Function.Injective (childPort idxEq z₀) := fun x x' h => by
  have h' := congrArg idxEq h
  rw [idx_childPort, idx_childPort] at h'
  exact Sum.inl_injective (Prod.mk.inj h').1

omit [Fintype Y] [DecidableEq Y] [DecidableEq WS] in
theorem enc_childPort_idx (ci : ChildIdx NS idxEq K) (x : Fin d) (j : Fin K) :
    NS.E.enc (childPort idxEq z₀ x) (ci.ι j) = natBits K x j := by
  rw [ci.idx, idx_childPort]
  rfl

omit [Fintype Y] [DecidableEq Y] [DecidableEq WS] in
theorem enc_childPort_off (ci : ChildIdx NS idxEq K) {x₀ : Fin d}
    (hz : NS.E.enc (childPort idxEq z₀ x₀) = 0) (x : Fin d) {w : WS} (hw : ∀ j, ci.ι j ≠ w) :
    NS.E.enc (childPort idxEq z₀ x) w = 0 := by
  rw [ci.rest _ (childPort idxEq z₀ x₀) (by rw [idx_childPort, idx_childPort]) w hw, hz]
  rfl

/-- The ports are distinct codes, so the dimension fits the index wires. -/
theorem card_le_of_childIdx (ci : ChildIdx NS idxEq K) {x₀ : Fin d}
    (hz : NS.E.enc (childPort idxEq z₀ x₀) = 0) : d ≤ 2 ^ K := by
  have hinj : Function.Injective fun x : Fin d =>
      (⟨x % 2 ^ K, Nat.mod_lt _ (Nat.two_pow_pos K)⟩ : Fin (2 ^ K)) := by
    intro x x' hxx
    have hmod : (x : ℕ) % 2 ^ K = x' % 2 ^ K := congrArg Fin.val hxx
    apply childPort_injective (idxEq := idxEq) (z₀ := z₀)
    apply NS.E.enc_injective
    funext w
    by_cases hw : ∃ j, ci.ι j = w
    · obtain ⟨j, rfl⟩ := hw
      rw [enc_childPort_idx, enc_childPort_idx, ← natBits_mod', hmod, natBits_mod']
    · simp only [not_exists] at hw
      rw [enc_childPort_off ci hz x hw, enc_childPort_off ci hz x' hw]
  simpa using Fintype.card_le_of_injective _ hinj

theorem le_of_childIdx (ci : ChildIdx NS idxEq K) {x₀ : Fin d}
    (hz : NS.E.enc (childPort idxEq z₀ x₀) = 0) (hm : 2 ^ m ≤ d) : m ≤ K := by
  by_contra hlt
  have h1 := Nat.pow_lt_pow_right (show 1 < 2 by norm_num) (Nat.lt_of_not_le hlt)
  have h2 := card_le_of_childIdx ci hz
  omega

/-- The non-index wires of the stage register. -/
abbrev Rest (ci : ChildIdx NS idxEq K) := {w : WS // ∀ j, ci.ι j ≠ w}

variable (PS : Type) [Fintype PS] [DecidableEq PS]

/-- The non-index wires, enumerated. -/
noncomputable def ιzI (ci : ChildIdx NS idxEq K) : Fin (Fintype.card (Rest ci)) ↪ WS ⊕ PS :=
  ((Fintype.equivFin (Rest ci)).symm.toEmbedding.trans (Function.Embedding.subtype _)).trans
    Function.Embedding.inl

omit [Fintype Y] [DecidableEq Y] [Fintype PS] [DecidableEq PS] in
theorem ιzI_equivFin (ci : ChildIdx NS idxEq K) (w : WS) (hw : ∀ j, ci.ι j ≠ w) :
    ιzI PS ci (Fintype.equivFin (Rest ci) ⟨w, hw⟩) = Sum.inl w := by
  simp [ιzI]

omit [Fintype Y] [DecidableEq Y] [Fintype PS] [DecidableEq PS] in
theorem ιzI_mem (ci : ChildIdx NS idxEq K) (i : Fin (Fintype.card (Rest ci))) :
    ∃ w, (∀ j, ci.ι j ≠ w) ∧ ιzI PS ci i = Sum.inl w :=
  ⟨((Fintype.equivFin (Rest ci)).symm i).1, ((Fintype.equivFin (Rest ci)).symm i).2, rfl⟩

omit [DecidableEq PS] in
/-- **The port flag of the stage**: in the active sector of the port iff all non-index wires are
clean and the index is below `2^m`. -/
theorem act_of_childIdx (ci : ChildIdx NS idxEq K) {x₀ : Fin d}
    (hz : NS.E.enc (childPort idxEq z₀ x₀) = 0) (hm : 2 ^ m ≤ d) (y : Y) :
    IsAct (GateRows.layout m hm) (childPort idxEq z₀) y ↔
      (∀ i, (NS.addClean PS).E.enc y (ιzI PS ci i) = 0) ∧
        (Enum.equiv (idxEq y).1 : ℕ) % 2 ^ K < 2 ^ m := by
  have hmK := le_of_childIdx ci hz hm
  have h2 : 2 ^ m ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) hmK
  constructor
  · rintro ⟨s, rfl⟩
    refine ⟨fun i => ?_, ?_⟩
    · obtain ⟨w, hw, hi⟩ := ιzI_mem PS ci i
      rw [hi]
      exact enc_childPort_off ci hz _ hw
    · show (Enum.equiv (idxEq (childPort idxEq z₀ ((GateRows.layout m hm).symm (.inl s)))).1 : ℕ) %
        2 ^ K < 2 ^ m
      rw [idx_childPort]
      show (((GateRows.layout m hm).symm (.inl s) : Fin d) : ℕ) % 2 ^ K < 2 ^ m
      rw [layout_symm_inl_val, Nat.mod_eq_of_lt (lt_of_lt_of_le (bitsNat_lt s) h2)]
      exact bitsNat_lt s
  · rintro ⟨hz', hv⟩
    set r := (Enum.equiv (idxEq y).1 : ℕ) % 2 ^ K with hr
    have hrd : r < d := lt_of_lt_of_le hv hm
    have hy : y = childPort idxEq z₀ ⟨r, hrd⟩ := by
      apply NS.E.enc_injective
      funext w
      by_cases hw : ∃ j, ci.ι j = w
      · obtain ⟨j, rfl⟩ := hw
        rw [enc_childPort_idx, ci.idx]
        show _ = natBits K r j
        rw [hr, natBits_mod']
      · simp only [not_exists] at hw
        rw [enc_childPort_off ci hz _ hw]
        have h0 := hz' (Fintype.equivFin (Rest ci) ⟨w, hw⟩)
        rw [ιzI_equivFin] at h0
        exact h0
    refine ⟨(wordEquiv m).symm ⟨r, hv⟩, ?_⟩
    rw [hy, aSt]
    congr 1
    apply Fin.ext
    rw [layout_symm_inl_val]
    show r = ((wordEquiv m) ((wordEquiv m).symm ⟨r, hv⟩) : ℕ)
    rw [Equiv.apply_symm_apply]

omit [Fintype Y] [DecidableEq Y] in
/-- **The active qubits of the port lie on the low `m` index wires.** -/
theorem move_of_childIdx (ci : ChildIdx NS idxEq K) {x₀ : Fin d}
    (hz : NS.E.enc (childPort idxEq z₀ x₀) = 0) (hm : 2 ^ m ≤ d) (hmK : m ≤ K)
    (s s' : St (Fin m)) :
    (NS.addClean PS).E.enc (aSt (GateRows.layout m hm) (childPort idxEq z₀) s') =
      (wireLens ((Fin.castLEEmb hmK).trans (ci.ι.trans Function.Embedding.inl))).set
        ((NS.addClean PS).E.enc (aSt (GateRows.layout m hm) (childPort idxEq z₀) s)) s' := by
  funext w
  rcases w with u | p
  · by_cases hu : ∃ j, ci.ι j = u
    · obtain ⟨j, rfl⟩ := hu
      by_cases hj : (j : ℕ) < m
      · have hq : ((Fin.castLEEmb hmK).trans (ci.ι.trans Function.Embedding.inl)) ⟨j, hj⟩ =
            (Sum.inl (ci.ι j) : WS ⊕ PS) := rfl
        conv_rhs => rw [← hq]
        rw [wireLens_set_tgt]
        show NS.E.enc (childPort idxEq z₀ ((GateRows.layout m hm).symm (.inl s'))) (ci.ι j) = _
        rw [enc_childPort_idx, layout_symm_inl_val]
        have hjj : j = Fin.castLE hmK ⟨j, hj⟩ := Fin.ext rfl
        exact (congrArg (natBits K (bitsNat s')) hjj).trans (natBits_bitsNat_castLE hmK s' _)
      · rw [wireLens_set_of_not]
        · show NS.E.enc (childPort idxEq z₀ ((GateRows.layout m hm).symm (.inl s'))) (ci.ι j) =
            NS.E.enc (childPort idxEq z₀ ((GateRows.layout m hm).symm (.inl s))) (ci.ι j)
          rw [enc_childPort_idx, enc_childPort_idx, layout_symm_inl_val, layout_symm_inl_val,
            natBits_bitsNat_high _ _ (Nat.le_of_not_lt hj),
            natBits_bitsNat_high _ _ (Nat.le_of_not_lt hj)]
        · intro j' hj'
          apply hj
          have h1 : ci.ι (Fin.castLE hmK j') = ci.ι j := Sum.inl_injective hj'
          rw [← ci.ι.injective h1]
          exact j'.2
    · simp only [not_exists] at hu
      rw [wireLens_set_of_not]
      · show NS.E.enc (childPort idxEq z₀ ((GateRows.layout m hm).symm (.inl s'))) u =
          NS.E.enc (childPort idxEq z₀ ((GateRows.layout m hm).symm (.inl s))) u
        rw [enc_childPort_off ci hz _ hu, enc_childPort_off ci hz _ hu]
      · intro j' hj'
        exact hu _ (Sum.inl_injective hj')
  · rw [wireLens_set_of_not]
    · rfl
    · intro j' hj'
      exact Sum.inl_ne_inr hj'

/-- **The port interface of a stage encoding with its index on known wires and its clean port
encoded as zeros.** -/
noncomputable def portIfaceOf (ci : ChildIdx NS idxEq K) {x₀ : Fin d}
    (hz : NS.E.enc (childPort idxEq z₀ x₀) = 0) (hm : 2 ^ m ≤ d) :
    PortIface (GateRows.layout m hm) (childPort idxEq z₀) (NS.addClean PS).E
      (Fintype.card (Rest ci)) K where
  inj := childPort_injective
  q := (Fin.castLEEmb (le_of_childIdx ci hz hm)).trans (ci.ι.trans Function.Embedding.inl)
  move := move_of_childIdx PS ci hz hm _
  ιz := ιzI PS ci
  ιb := ci.ι.trans Function.Embedding.inl
  hzb i j h := by
    obtain ⟨w, hw, hi⟩ := ιzI_mem PS ci i
    rw [hi] at h
    exact hw j (Sum.inl_injective h).symm
  fb y := (Enum.equiv (idxEq y).1 : ℕ) % 2 ^ K
  hfb _ := Nat.mod_lt _ (Nat.two_pow_pos K)
  hb y j := by
    show NS.E.enc y (ci.ι j) = _
    rw [ci.idx, natBits_mod']
  hmK := le_of_childIdx ci hz hm
  act := act_of_childIdx PS ci hz hm

end FromIdx

/-! ### The undo gate reads the first `K₁ + K₂` bits -/

theorem ungW_eq {K₁ K₂ Kh bF : ℕ} (h : K₁ + K₂ ≤ K₁ + (K₂ + (Kh + bF)))
    (w : Fin (K₁ + (K₂ + (Kh + bF))) → ZMod 2) :
    RecursiveCircuitF.ungW (Kh := Kh) (bF := bF) w = rdW (Fin.castLEEmb h) w := by
  funext i
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i
  · rw [RecursiveCircuitF.ungW, Fin.append_left]
    show w _ = w _
    exact congrArg w (Fin.ext rfl)
  · rw [RecursiveCircuitF.ungW, Fin.append_right]
    show w _ = w _
    exact congrArg w (Fin.ext rfl)

/-! ### `WrapImpl` instantiation for the flagged recursion -/

/-- The further clean wires of one level: `card_WAnc` at `nz = nRw`, `K = K₁`, `k' = K₁ + K₂`. -/
def nAW (C : Config) (i nRw : ℕ) : ℕ :=
  3 + (nRw + C.K₁) * (nRw + C.K₁ + 1) + ptG nRw C.K₁ (nRw + C.K₁ + 2) +
    (C.K₁ + C.K₂ + 1) * (3 * (C.K₁ + C.K₂) + GateFields.radix (GateBank.wires C i) + 1) +
      gi (C.K₁ + C.K₂) (GateBank.wires C i)

/-- The further gates of one level: `length_gateC_le` at `nz = nRw`, `K = K₁`, `k' = K₁ + K₂`,
`g = length i`. -/
def gAW (C : Config) (length : ℕ → ℕ) (i nRw : ℕ) : ℕ :=
  2 * (19 * (4 * (2 + 6 * wf nRw C.K₁ ^ 2 * (3 * nRw + 3 * C.K₁ + 15)) + 1)) +
    length i * GateFields.radix (GateBank.wires C i) *
      (2 * (19 * (4 * (2 + 6 * wi (C.K₁ + C.K₂) (GateBank.wires C i) ^ 2 *
        (3 * (C.K₁ + C.K₂) + 30)) + 1)) + 39)

attribute [local instance] RecursiveCircuit.nzDim RecursiveCircuit.nzD0

/-- **`RecursiveCircuitF.WrapImpl` holds for the elementary wrap.** For every level `i` and every
bound `nRw` on the stage wires, `RecursiveCircuitF.WrapImpl` holds with `nAW` additional clean wires,
`gAW` additional elementary gates, and zero additional error. -/
theorem wrapImpl_holds {C : Config} [NeZero C.Q] {Kh bF : ℕ}
    (F : PrepFam (C.K₂ + (Kh + bF)) C.Q (2 ^ C.Bbits)) (length : ℕ → ℕ) (i nRw : ℕ) :
    RecursiveCircuitF.WrapImpl F length i nRw (nAW C i nRw) (gAW C length i nRw) 0 := by
  intro n WS _ _ NS ci hz hcard PS _ _ eS εS hS
  have hm : 2 ^ GateBank.wires C i ≤ dim C (i + 1) :=
    (Nat.le_log2 (Nat.ne_of_gt (dimR_pos C.drop C.positive (i + 1)))).mp (le_refl _)
  have hkk : C.K₁ + C.K₂ ≤ C.K₁ + (C.K₂ + (Kh + bF)) := by omega
  have hW := WImpl.of_wrap (k' := C.K₁ + C.K₂) (portIfaceOf PS ci hz hm) (Fin.castLEEmb hkk)
    (length i) (undoTag C (i + 1)) hS
  have hprog : (RecursiveCircuitF.nextF F length n).prog = wrap (undoTag C (i + 1))
      (basisEmb (childPort (RecursiveCircuitF.splitStageF n) (RecursiveCircuitF.stageZeroF n)))
      (fun w => UndoBasis.eval (GateRows.physical (GateRows.layout (GateBank.wires C i) hm))
        (GateFields.decode (GateBank.wires C i) (length i) (rdW (Fin.castLEEmb hkk) w)))
      (RecursiveCircuitF.ordinaryF F n) := by
    show wrap _ _ (fun w => GateBank.matrix C length i (RecursiveCircuitF.ungW w)) _ = _
    congr 1
    funext w
    rw [ungW_eq hkk]
    rfl
  let σ := (Equiv.sumCongr (Equiv.refl (Fin (C.K₁ + (C.K₂ + (Kh + bF)))))
      (Equiv.sumAssoc WS PS
        (WAnc (Fintype.card (Rest ci)) C.K₁ (C.K₁ + C.K₂) (GateBank.wires C i)))).trans
    (Equiv.sumAssoc (Fin (C.K₁ + (C.K₂ + (Kh + bF)))) WS
      (PS ⊕ WAnc (Fintype.card (Rest ci)) C.K₁ (C.K₁ + C.K₂) (GateBank.wires C i))).symm
  have hEnc : ∀ y, ((encW (NS.addClean PS).E (Fintype.card (Rest ci)) C.K₁ :
      Enc (Word (C.K₁ + (C.K₂ + (Kh + bF))) × RecursiveCircuitF.SRF n)
        (WW (WS ⊕ PS) (Fintype.card (Rest ci)) C.K₁ (C.K₁ + (C.K₂ + (Kh + bF))) (C.K₁ + C.K₂)
          (GateBank.wires C i))).relabel σ).enc y =
      ((NumEnc.prod (wordLeaf (C.K₁ + (C.K₂ + (Kh + bF)))) NS).addClean
        (PS ⊕ WAnc (Fintype.card (Rest ci)) C.K₁ (C.K₁ + C.K₂) (GateBank.wires C i))).E.enc y := by
    intro y
    funext x
    rw [Enc.relabel_enc]
    rcases x with (a | w) | (p | b)
    · show y.1 a = (wordLeaf (C.K₁ + (C.K₂ + (Kh + bF)))).E.enc y.1 a
      rw [wordLeaf_enc]
    · rfl
    · rfl
    · rfl
  have hfin : WImpl ((NumEnc.prod (wordLeaf (C.K₁ + (C.K₂ + (Kh + bF)))) NS).addClean
      (PS ⊕ WAnc (Fintype.card (Rest ci)) C.K₁ (C.K₁ + C.K₂) (GateBank.wires C i))).E
      ((eS.map (EOp.map childW) ++ ([EOp.look (undoTag C (i + 1)) wordW] ++
        (EOps.ofCirc (gateC (portIfaceOf PS ci hz hm) (Fin.castLEEmb hkk) (length i)) ++
          [EOp.look (undoTag C (i + 1)) wordW]))).map (EOp.map σ.toEmbedding))
      (RecursiveCircuitF.nextF F length n).prog (εS + 0) := by
    rw [hprog, add_zero]
    exact WImpl.congrEnc hEnc (WImpl.relabelE hW σ)
  have hnzR : Fintype.card (Rest ci) ≤ nRw := (Fintype.card_subtype_le _).trans hcard
  refine ⟨WAnc (Fintype.card (Rest ci)) C.K₁ (C.K₁ + C.K₂) (GateBank.wires C i), inferInstance,
    inferInstance, _, ?_, ?_, hfin⟩
  · rw [card_WAnc]
    unfold nAW
    have hpt : ptG (Fintype.card (Rest ci)) C.K₁ (Fintype.card (Rest ci) + C.K₁ + 2) ≤
        ptG nRw C.K₁ (nRw + C.K₁ + 2) := by
      unfold ptG; gcongr
    gcongr
  · rw [EOps.gates_map, (counts_wrap eS (undoTag C (i + 1)) _).1]
    have h1 := length_gateC_le (portIfaceOf PS ci hz hm) (Fin.castLEEmb hkk) (length i)
    have h2 : 2 * (19 * (4 * (2 + 6 * wf (Fintype.card (Rest ci)) C.K₁ ^ 2 *
        (3 * Fintype.card (Rest ci) + 3 * C.K₁ + 15)) + 1)) ≤
        2 * (19 * (4 * (2 + 6 * wf nRw C.K₁ ^ 2 * (3 * nRw + 3 * C.K₁ + 15)) + 1)) := by
      simp only [wf]; gcongr
    unfold gAW
    omega

/-- **`WrapImpl` at any larger counts** (the form `levelSpecRE_chain` takes, with `nA`, `gA` bounding
`nAW C i nRw`, `gAW C length i nRw` at every level). -/
theorem wrapImpl_of_le {C : Config} [NeZero C.Q] {Kh bF : ℕ}
    (F : PrepFam (C.K₂ + (Kh + bF)) C.Q (2 ^ C.Bbits)) (length : ℕ → ℕ) (i nRw nA gA : ℕ)
    (hA : nAW C i nRw ≤ nA) (hG : gAW C length i nRw ≤ gA) :
    RecursiveCircuitF.WrapImpl F length i nRw nA gA 0 := by
  intro n WS _ _ NS ci hz hcard PS _ _ eS εS hS
  obtain ⟨PA, i1, i2, eW, h1, h2, h3⟩ :=
    wrapImpl_holds F length i nRw n WS NS ci hz hcard PS eS εS hS
  exact ⟨PA, i1, i2, eW, h1.trans hA, h2.trans (Nat.add_le_add_left hG _), h3⟩

end LinearQuerySynthesis.RandomSubcubic.ElemJ1

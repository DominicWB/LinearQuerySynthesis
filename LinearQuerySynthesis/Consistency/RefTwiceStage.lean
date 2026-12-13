/-
* `xst_encGate_implM`: `xst_encGate_impl` for a matrix (the matrix version of `Impl.sub`).
* `xcore₅_impl`, `xcore₂_impl`: the cores on the encoder wires; **`c5X_impl_ideal`,
  `c2X_impl_ideal`, `c6X_impl_ideal`**: `Bin.gate₅`, `Bin.gate₂`, `Bin.gate₆` by the cores `c5X`,
  `c2X`, `c6X` on the ideal reference, error `0`.
* `xst_child_vimpl`: `VImpl.liftPart` for the child of a stage.
* **`xst_vimpl`**: `stOpsXO` implements `stageCL` on the ideal reference within `stErrX 0 εc`
  (the proof of `xst_wimpl`, `StgW5.lean`, with the transforms replaced by their cores).
-/
import LinearQuerySynthesis.Consistency.RefTwiceIdeal

/-! # Appendix H.2: the cores of the grid transforms are exact on the ideal reference; a stage on the ideal reference -/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 1000000
set_option linter.unusedSectionVars false

namespace LinearQuerySynthesis

namespace Refined

namespace RS

open Matrix SLC Elem PrepX PrepG PrepGW Bin RefTwice

/-! ### Matrices on the encoder wires, lifted to the stage -/

section EncM

variable {K₁ q Kh r β L nR mb s : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] [Enum κ]
  [Nonempty κ] {CW Wch : Type*} [Fintype CW] [DecidableEq CW] [Nonempty CW] [Fintype Wch]
  [DecidableEq Wch] (h : StOK (ppW K₁ q Kh r β) L s mb κ) (Ech : Enc CW Wch) {PS : Type*}
  [Fintype PS] [DecidableEq PS] {P' : Type*} [Fintype P'] [DecidableEq P']

/-- **A matrix on the encoder wires, lifted to the stage** (`xst_encGate_impl` for a matrix). -/
theorem xst_encGate_implM (pE : P' ↪ PS)
    {M : Matrix (St (EWX K₁ q Kh r β L nR mb ⊕ P')) (St (EWX K₁ q Kh r β L nR mb ⊕ P')) ℂ}
    {G : Matrix (ERX K₁ q Kh r β L nR s κ) (ERX K₁ q Kh r β L nR s κ) ℂ} {ε : ℝ}
    (hG : Impl (encPool (encXE h) P') M G ε) :
    Impl (stXE h Ech PS) (liftM (xEWEmb pE) M) (liftR G) ε := by
  rw [liftR_eq_kron]
  have := Impl.subM (Equiv.refl (SRX K₁ q Kh r β L nR s κ CW)) (xEWEmb pE)
    (EZ := encPool (encXE h) P') (E := stXE h Ech PS)
    (Classical.arbitrary _) (Classical.arbitrary _) (fun y w => ?_) (fun y y' hyy w hw => ?_) hG
  · simpa using this
  · rcases w with w | p
    · rfl
    · rfl
  · rcases w with ((w | w) | p)
    · exact absurd ⟨Sum.inl w, rfl⟩ hw
    · show Ech.enc y.2 w = Ech.enc y'.2 w
      rw [show y.2 = y'.2 from hyy]
    · rfl

/-- **`Bin.gate₅` by the core of the grid transform on the ideal reference**, exactly. -/
theorem xcore₅_impl (pq : QA r L ↪ P') (y₀ : ERX K₁ q Kh r β L nR s κ) :
    Impl (encPool (encXE h) P')
      (liftM (ιQ K₁ q Kh β nR mb pq) ((idealF (GridQ.GW L nR) (estar L) r)ᴴ *
        (RefP.liftC (r := r) (GridQ.bgQft L nR)).eval * idealF (GridQ.GW L nR) (estar L) r))
      (Bin.gate₅ (L := L) (nR := nR) (s := s) (κ := κ)
        (Wc := WcTX K₁ (CoefW.KW q Kh r β) (2 ^ q) (IvC.FW r))
        (Wr := ScrX K₁ (CoefW.KW q Kh r β) (2 ^ q) (IvC.FW r))) 0 := by
  rw [Bin.gate₅, regGate_unit_eq]
  exact Impl.subM ePhX (ιQ K₁ q Kh β nR mb pq) 0 (ePhX y₀).2 (qft_h1 h pq) (qft_h2 h pq)
    (bgQft_impl_ideal L nR r)

/-- **`Bin.gate₂` by the inverse core of the grid transform on the ideal reference**, exactly. -/
theorem xcore₂_impl (pq : QA r L ↪ P') (y₀ : ERX K₁ q Kh r β L nR s κ) :
    Impl (encPool (encXE h) P')
      (liftM (ιQ K₁ q Kh β nR mb pq) ((idealF (GridQ.GW L nR) (estar L) r)ᴴ *
        ((RefP.liftC (r := r) (GridQ.bgQft L nR)).eval)ᴴ * idealF (GridQ.GW L nR) (estar L) r))
      (Bin.gate₂ (L := L) (nR := nR) (s := s) (κ := κ)
        (Wc := WcTX K₁ (CoefW.KW q Kh r β) (2 ^ q) (IvC.FW r))
        (Wr := ScrX K₁ (CoefW.KW q Kh r β) (2 ^ q) (IvC.FW r))) 0 := by
  rw [Bin.gate₂, regGate_unit_eq]
  exact Impl.subM ePhX (ιQ K₁ q Kh β nR mb pq) 0 (ePhX y₀).2 (qft_h1 h pq) (qft_h2 h pq)
    (bgQft_adj_impl_ideal L nR r)

end EncM

/-! ### The cores on the stage wires -/

section Cores

variable {K₁ q Kh r β L nR mb s : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] [Enum κ]
  [Nonempty κ] {CW Wch : Type*} [Fintype CW] [DecidableEq CW] [Nonempty CW] [Fintype Wch]
  [DecidableEq Wch] (h : StOK (ppW K₁ q Kh r β) L s mb κ) (Ech : Enc CW Wch) {WP : Type*}
  [Fintype WP] [DecidableEq WP]

variable (K₁ q Kh r β L nR mb Wch WP) in
/-- The ideal preparation of a grid transform, lifted to the stage, is the ideal preparation of
the shared reference. -/
theorem lift_ideal :
    liftM (ιEncX K₁ q Kh r β L nR mb Wch WP) (liftM (ιQ K₁ q Kh β nR mb (qaR r L WP))
      (liftM (ρf (GridQ.GW L nR) (estar L) r) (idealU (estar L)))) =
      liftM (ρX r L (EWX K₁ q Kh r β L nR mb ⊕ Wch) WP) (idealU (estar L)) := by
  rw [liftM_trans, liftM_trans]
  congr 1

variable (K₁ q Kh r β L nR mb Wch WP) in
/-- The conjugation by the ideal preparation of a grid transform, lifted to the stage. -/
theorem lift_conj (M : Matrix (St (RefP.Wf (GridQ.GW L nR) (estar L) r))
    (St (RefP.Wf (GridQ.GW L nR) (estar L) r)) ℂ) :
    liftM (ιEncX K₁ q Kh r β L nR mb Wch WP) (liftM (ιQ K₁ q Kh β nR mb (qaR r L WP))
      ((idealF (GridQ.GW L nR) (estar L) r)ᴴ * M * idealF (GridQ.GW L nR) (estar L) r)) =
      (idealV r L (EWX K₁ q Kh r β L nR mb ⊕ Wch) WP)ᴴ *
        liftM (ιEncX K₁ q Kh r β L nR mb Wch WP) (liftM (ιQ K₁ q Kh β nR mb (qaR r L WP)) M) *
        idealV r L (EWX K₁ q Kh r β L nR mb ⊕ Wch) WP := by
  rw [liftM_mul, liftM_mul, liftM_mul, liftM_mul, liftM_conjTranspose, liftM_conjTranspose]
  show (liftM (ιEncX K₁ q Kh r β L nR mb Wch WP) (liftM (ιQ K₁ q Kh β nR mb (qaR r L WP))
      (liftM (ρf (GridQ.GW L nR) (estar L) r) (idealU (estar L)))))ᴴ * _ *
    liftM (ιEncX K₁ q Kh r β L nR mb Wch WP) (liftM (ιQ K₁ q Kh β nR mb (qaR r L WP))
      (liftM (ρf (GridQ.GW L nR) (estar L) r) (idealU (estar L)))) = _
  rw [lift_ideal]

variable (K₁ q Kh r β L nR mb Wch WP) in
theorem c5X_eval :
    (c5X K₁ q Kh r β L nR mb Wch WP).eval =
      liftM (ιEncX K₁ q Kh r β L nR mb Wch WP) (liftM (ιQ K₁ q Kh β nR mb (qaR r L WP))
        (RefP.liftC (r := r) (GridQ.bgQft L nR)).eval) := by
  rw [c5X, liftM_eval, qftCoreX, liftM_eval]

variable (K₁ q Kh r β L nR mb Wch WP) in
theorem c2X_eval :
    (c2X K₁ q Kh r β L nR mb Wch WP).eval =
      liftM (ιEncX K₁ q Kh r β L nR mb Wch WP) (liftM (ιQ K₁ q Kh β nR mb (qaR r L WP))
        ((RefP.liftC (r := r) (GridQ.bgQft L nR)).eval)ᴴ) := by
  rw [c2X, liftM_eval, ECirc.eval_adj, qftCoreX, liftM_eval, ← liftM_conjTranspose]

/-- **`Bin.gate₅` on the stage by the core `c5X` on the ideal reference**, exactly. -/
theorem c5X_impl_ideal (y₀ : ERX K₁ q Kh r β L nR s κ) :
    Impl (stXE h Ech (WP ⊕ QA r L))
      ((idealV r L (EWX K₁ q Kh r β L nR mb ⊕ Wch) WP)ᴴ * (c5X K₁ q Kh r β L nR mb Wch WP).eval *
        idealV r L (EWX K₁ q Kh r β L nR mb ⊕ Wch) WP)
      (liftR (Bin.gate₅ (L := L) (nR := nR) (s := s) (κ := κ)
        (Wc := WcTX K₁ (CoefW.KW q Kh r β) (2 ^ q) (IvC.FW r))
        (Wr := ScrX K₁ (CoefW.KW q Kh r β) (2 ^ q) (IvC.FW r)))) 0 := by
  have h5 := xst_encGate_implM h Ech (PS := WP ⊕ QA r L) (Function.Embedding.refl _)
    (xcore₅_impl h (qaR r L WP) y₀)
  rw [c5X_eval, ← lift_conj]
  exact h5

/-- **`Bin.gate₂` on the stage by the core `c2X` on the ideal reference**, exactly. -/
theorem c2X_impl_ideal (y₀ : ERX K₁ q Kh r β L nR s κ) :
    Impl (stXE h Ech (WP ⊕ QA r L))
      ((idealV r L (EWX K₁ q Kh r β L nR mb ⊕ Wch) WP)ᴴ * (c2X K₁ q Kh r β L nR mb Wch WP).eval *
        idealV r L (EWX K₁ q Kh r β L nR mb ⊕ Wch) WP)
      (liftR (Bin.gate₂ (L := L) (nR := nR) (s := s) (κ := κ)
        (Wc := WcTX K₁ (CoefW.KW q Kh r β) (2 ^ q) (IvC.FW r))
        (Wr := ScrX K₁ (CoefW.KW q Kh r β) (2 ^ q) (IvC.FW r)))) 0 := by
  have h2 := xst_encGate_implM h Ech (PS := WP ⊕ QA r L) (Function.Embedding.refl _)
    (xcore₂_impl h (qaR r L WP) y₀)
  rw [c2X_eval, ← lift_conj]
  exact h2

/-- **`Bin.gate₆` on the stage by the core `c6X` (two inverse cores) on the ideal reference**,
exactly. -/
theorem c6X_impl_ideal (y₀ : ERX K₁ q Kh r β L nR s κ) :
    Impl (stXE h Ech (WP ⊕ QA r L))
      ((idealV r L (EWX K₁ q Kh r β L nR mb ⊕ Wch) WP)ᴴ * (c6X K₁ q Kh r β L nR mb Wch WP).eval *
        idealV r L (EWX K₁ q Kh r β L nR mb ⊕ Wch) WP)
      (liftR (Bin.gate₆ (L := L) (nR := nR) (s := s) (κ := κ)
        (Wc := WcTX K₁ (CoefW.KW q Kh r β) (2 ^ q) (IvC.FW r))
        (Wr := ScrX K₁ (CoefW.KW q Kh r β) (2 ^ q) (IvC.FW r)))) (0 + 0) := by
  have hV := idealV_mem r L (EWX K₁ q Kh r β L nR mb ⊕ Wch) WP
  have h2 := c2X_impl_ideal h Ech (WP := WP) y₀
  have hU : (idealV r L (EWX K₁ q Kh r β L nR mb ⊕ Wch) WP)ᴴ *
      (c2X K₁ q Kh r β L nR mb Wch WP).eval * idealV r L (EWX K₁ q Kh r β L nR mb ⊕ Wch) WP ∈
        unitaryGroup _ ℂ :=
    Submonoid.mul_mem _ (Submonoid.mul_mem _ (conj_mem hV) (ECirc.eval_mem_unitaryGroup _)) hV
  have hm := Impl.mul h2 h2 hU (norm_le_one_of_mem_unitaryGroup (liftR_mem_unitaryGroup
    (gate₂_memX (L := L) (nR := nR) (s := s) (κ := κ) (K₁ := K₁) (KW := CoefW.KW q Kh r β)
      (Q := 2 ^ q) (F := IvC.FW r))))
  rw [liftR_mul, ← gate₆_eq_sq] at hm
  have e : (idealV r L (EWX K₁ q Kh r β L nR mb ⊕ Wch) WP)ᴴ *
      (c6X K₁ q Kh r β L nR mb Wch WP).eval * idealV r L (EWX K₁ q Kh r β L nR mb ⊕ Wch) WP =
      (idealV r L (EWX K₁ q Kh r β L nR mb ⊕ Wch) WP)ᴴ *
        (c2X K₁ q Kh r β L nR mb Wch WP).eval * idealV r L (EWX K₁ q Kh r β L nR mb ⊕ Wch) WP *
      ((idealV r L (EWX K₁ q Kh r β L nR mb ⊕ Wch) WP)ᴴ *
        (c2X K₁ q Kh r β L nR mb Wch WP).eval *
          idealV r L (EWX K₁ q Kh r β L nR mb ⊕ Wch) WP) := by
    rw [c6X, ECirc.eval_append]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (idealV r L (EWX K₁ q Kh r β L nR mb ⊕ Wch) WP)
      (idealV r L (EWX K₁ q Kh r β L nR mb ⊕ Wch) WP)ᴴ, self_mul_conj hV, Matrix.one_mul]
  rw [e]
  exact hm

end Cores

/-! ### The child -/

section Child

variable {K₁ q Kh r β L nR mb s : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] [Enum κ]
  [Nonempty κ] {CW Wch : Type*} [Fintype CW] [DecidableEq CW] [Nonempty CW] [Fintype Wch]
  [DecidableEq Wch] (h : StOK (ppW K₁ q Kh r β) L s mb κ) (Ech : Enc CW Wch) {WP : Type*}
  [Fintype WP] [DecidableEq WP]

/-- **The child's circuit on the ideal reference implements the lifted child circuit** on the
ideal reference of the stage, with the same error (`xst_child_wimpl` for `VImpl`). -/
theorem xst_child_vimpl {T : Type*} {K : ℕ} {eo : List (EOp T K (Wch ⊕ (WP ⊕ QA r L)))}
    {c : WCirc T K CW} {ε : ℝ}
    (hc : VImpl (qaS Wch WP (QA r L)) (idealV r L Wch WP) (encPool Ech (WP ⊕ QA r L)) eo c ε) :
    VImpl (qaS (EWX K₁ q Kh r β L nR mb ⊕ Wch) WP (QA r L))
      (idealV r L (EWX K₁ q Kh r β L nR mb ⊕ Wch) WP) (stXE h Ech (WP ⊕ QA r L))
      (eo.map (EOp.map (ιChX K₁ q Kh r β L nR mb (Function.Embedding.refl (WP ⊕ QA r L)))))
      (WCirc.lift (Equiv.refl (SRX K₁ q Kh r β L nR s κ CW)) c) ε := by
  have hl := VImpl.liftPart (Equiv.refl (SRX K₁ q Kh r β L nR s κ CW))
    (ιChX K₁ q Kh r β L nR mb (Function.Embedding.refl (WP ⊕ QA r L)))
    (EZ := encPool Ech (WP ⊕ QA r L)) (E := stXE h Ech (WP ⊕ QA r L))
    (Classical.arbitrary _) (Classical.arbitrary _) (fun y w => ?_) (fun y y' hyy w hw => ?_)
    (SW := qaS (EWX K₁ q Kh r β L nR mb ⊕ Wch) WP (QA r L)) (fun w hw => ?_) hc
  · have e : liftM (ιChX K₁ q Kh r β L nR mb (Function.Embedding.refl (WP ⊕ QA r L)))
        (idealV r L Wch WP) = idealV r L (EWX K₁ q Kh r β L nR mb ⊕ Wch) WP := by
      show liftM _ (liftM (ρX r L Wch WP) (idealU (estar L))) = liftM _ _
      rw [liftM_trans]
      congr 1
    rwa [e] at hl
  · rcases w with w | p
    · rfl
    · rfl
  · rcases w with ((w | w) | p)
    · show (encXE h).enc y.1 w = (encXE h).enc y'.1 w
      rw [show y.1 = y'.1 from hyy]
    · exact absurd ⟨Sum.inl w, rfl⟩ hw
    · rfl
  · obtain ⟨a, ha⟩ := hw
    rcases w with w | p | a'
    · exact absurd ha (by simp [ιChX])
    · exact absurd ha (by simp [ιChX])
    · exact ⟨a', rfl⟩

end Child

/-! ### The stage -/

section Stage

variable {K₁ q Kh r β L nR mb s : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] [Enum κ]
  [Nonempty κ] {CW Wch : Type*} [Fintype CW] [DecidableEq CW] [Nonempty CW] [Fintype Wch]
  [DecidableEq Wch] (h : StOK (ppW K₁ q Kh r β) L s mb κ) (Ech : Enc CW Wch) {CWr : Type*}
  {idxEq : CW ≃ (κ ⊕ Fin L) × CWr} {WP : Type*} [Fintype WP] [DecidableEq WP]

/-- **A stage of Appendix H.2 on the ideal reference**: the elementary word circuit `stOpsXO`
(the stage with the cores of its grid transforms) implements the stage with local reflections on
the ideal reference within `stErrX 0 εc`, for a child implemented on the ideal reference within
`εc`: the cores return the ideal reference exactly, every other operation is off the reference
(Appendix H.2, phase-gradient reference). -/
theorem xst_vimpl (hKh : flagH (2 ^ q) < 2 ^ Kh) (hq : q < 2 ^ Kh) {T : Type*} (tg : Fin 8 → T)
    (ci : ChildIdxE Ech idxEq K₁) (a₀ : κ) (ha₀ : (Enum.equiv a₀ : ℕ) = 0)
    {child : WCirc T (K₁ + CoefW.KW q Kh r β) CW}
    {eo : List (EOp T (K₁ + CoefW.KW q Kh r β) (Wch ⊕ (WP ⊕ QA r L)))} {εc : ℝ}
    (hc : VImpl (qaS Wch WP (QA r L)) (idealV r L Wch WP) (encPool Ech (WP ⊕ QA r L)) eo child εc)
    (ιS : StPoolX K₁ q Kh r β L nR mb ↪ WP) :
    VImpl (qaS (EWX K₁ q Kh r β L nR mb ⊕ Wch) WP (QA r L))
      (idealV r L (EWX K₁ q Kh r β L nR mb ⊕ Wch) WP) (stXE h Ech (WP ⊕ QA r L))
      (stOpsXO K₁ q Kh r β L nR mb s κ Wch WP ιS tg ci eo)
      (stageCL (nR := nR) (s := s) (IvB.famXW q Kh r β hKh) (enumCode (TgC L κ) K₁)
        (enumCode (TgR L s κ) K₁) (enumCode (TgR L s κ) K₁) tg a₀ idxEq child)
      (stErrX 0 εc) := by
  have hV := idealV_mem r L (EWX K₁ q Kh r β L nR mb ⊕ Wch) WP
  have hVS := idealV_localOn r L (EWX K₁ q Kh r β L nR mb ⊕ Wch) WP
  have y₀ : ERX K₁ q Kh r β L nR s κ :=
    Bin.pt₀ (Bin.tgt₀ (L := L) (nR := nR) a₀) (wc₀X (IvC.fw₀ r)) (scr₀X (IvC.fw₀ r))
      (Sum.inl a₀ : κ ⊕ Fin s)
  have yS : SRX K₁ q Kh r β L nR s κ CW := (y₀, Classical.arbitrary CW)
  -- the encoder gates: the cores of the transforms on the ideal reference
  have h5 := c5X_impl_ideal h Ech (WP := WP) y₀
  have h2 := c2X_impl_ideal h Ech (WP := WP) y₀
  have h6 := c6X_impl_ideal h Ech (WP := WP) y₀
  -- the degree test, off the reference
  have h4 := VImpl.of_wimpl hV hVS (WImpl.extPool (Q := QA r L) yS
    (WImpl.gate (T := T) (K := K₁ + CoefW.KW q Kh r β)
      (xst_encGate_impl h Ech (PS := WP) (Function.Embedding.refl _)
        (xgate₄_impl (nR := nR) h (pxDt ιS))))) (opOff_liftQ _)
  -- the preparations, off the reference
  have hcol := fun t₁ t₂ : T => VImpl.of_wimpl hV hVS (WImpl.extPool (Q := QA r L) yS
    (xst_col_wimpl h Ech (PS := WP) (nR := nR) hKh hq (pxPr ιS) (pxMx ιS) t₁ t₂)) (opOff_liftQ _)
  have hrow := xst_row_wimpl h Ech (PS := WP) (nR := nR) hKh hq (pxPr ιS) (pxDc ιS) (T := T)
  have hrowA := fun t₁ t₂ : T => VImpl.of_wimpl hV hVS (WImpl.extPool (Q := QA r L) yS
    ((hrow t₁ t₂).adj (isUnitary_rowPrepCX _ _ _ _))) (opOff_liftQ _)
  -- the encoders
  have hIn : VImpl (qaS (EWX K₁ q Kh r β L nR mb ⊕ Wch) WP (QA r L))
      (idealV r L (EWX K₁ q Kh r β L nR mb ⊕ Wch) WP) (stXE h Ech (WP ⊕ QA r L))
      (unInOpsG K₁ q Kh r β L nR mb s κ Wch WP ιS (c5X K₁ q Kh r β L nR mb Wch WP)
        (c2X K₁ q Kh r β L nR mb Wch WP) (tg 0) (tg 1) (tg 2) (tg 3))
      (unampInCX (nR := nR) (s := s) (CW := CW) (IvB.famXW q Kh r β hKh)
        (enumCode (TgC L κ) K₁) (enumCode (TgR L s κ) K₁) (tg 0) (tg 1) (tg 2) (tg 3))
      (uInErr 0) :=
    .seq (.seq (.gate h5) (hcol (tg 0) (tg 1))) (.seq (.gate h2)
      (.seq (hrowA (tg 2) (tg 3)) (.seq h4 (.gate h5))))
  have hOut : VImpl (qaS (EWX K₁ q Kh r β L nR mb ⊕ Wch) WP (QA r L))
      (idealV r L (EWX K₁ q Kh r β L nR mb ⊕ Wch) WP) (stXE h Ech (WP ⊕ QA r L))
      (unOutOpsG K₁ q Kh r β L nR mb s κ Wch WP ιS (c5X K₁ q Kh r β L nR mb Wch WP)
        (c2X K₁ q Kh r β L nR mb Wch WP) (c6X K₁ q Kh r β L nR mb Wch WP)
        (tg 4) (tg 5) (tg 2) (tg 3))
      (unampOutCX (nR := nR) (s := s) (CW := CW) (IvB.famXW q Kh r β hKh)
        (enumCode (TgC L κ) K₁) (enumCode (TgR L s κ) K₁) (tg 4) (tg 5) (tg 2) (tg 3))
      (uOutErr 0) :=
    .seq (.seq (.gate h5) (hcol (tg 4) (tg 5))) (.seq (.gate h2)
      (.seq (hrowA (tg 2) (tg 3)) (.seq h4 (.seq (.gate h5) (.gate h6)))))
  -- the reflections, off the reference
  have hrO := VImpl.of_wimpl hV hVS (WImpl.extPool (Q := QA r L) yS (WImpl.gate (T := T)
    (K := K₁ + CoefW.KW q Kh r β) (xst_encGate_impl h Ech (PS := WP)
      (Function.Embedding.refl _) (xrOut_impl h a₀ ha₀ (pxTo ιS))))) (opOff_liftQ _)
  have hrI0 := xst_encGate_impl h Ech (PS := WP)
    (Function.Embedding.refl _) (xrIn_impl h a₀ ha₀ (pxTi ιS))
  rw [liftR_neg'] at hrI0
  have hrI := VImpl.of_wimpl hV hVS (WImpl.extPool (Q := QA r L) yS (WImpl.gate (T := T)
    (K := K₁ + CoefW.KW q Kh r β) hrI0)) (opOff_liftQ _)
  have hAIn := VImpl.seq hIn (VImpl.seq hrO (VImpl.seq
    (VImpl.adj hV hIn (isUnitary_unampInCX _ _ _ _ _ _ _)) (VImpl.seq hrI hIn)))
  have hAOut := VImpl.seq hOut (VImpl.seq hrO (VImpl.seq
    (VImpl.adj hV hOut (isUnitary_unampOutCX _ _ _ _ _ _ _)) (VImpl.seq hrI hOut)))
  -- the child call
  have hsw := VImpl.of_wimpl hV hVS (WImpl.extPool (Q := QA r L) yS (WImpl.gate (T := T)
    (K := K₁ + CoefW.KW q Kh r β) (xst_swap_impl h (nR := nR) (PS := WP) ci (pxBs ιS))))
    (opOff_liftQ _)
  have hChild := VImpl.seq hsw (VImpl.seq (xst_child_vimpl h Ech hc) hsw)
  -- the permutation, off the reference
  have hperm := VImpl.of_wimpl hV hVS (WImpl.extPool (Q := QA r L) yS
    (xst_perm_wimpl h Ech (nR := nR) (PS := WP) (pxDc ιS) (tg 6) (tg 7))) (opOff_liftQ _)
  have hAOutU := isUnitary_ampCL (isUnitary_unampOutCX (IvB.famXW q Kh r β hKh) (nR := nR)
    (s := s) (CW := CW) (enumCode (TgC L κ) K₁) (enumCode (TgR L s κ) K₁) (tg 4) (tg 5) (tg 2)
    (tg 3)) (IvC.fw₀ r) a₀
  exact VImpl.seq hAIn (VImpl.seq hChild (VImpl.seq (VImpl.adj hV hAOut hAOutU) hperm))

end Stage

end RS

end Refined

end LinearQuerySynthesis

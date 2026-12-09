/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.StgW4

/-!
# A stage of Appendix H.4 in elementary gates: assembly

The stage with local reflections `Bin.stageCL` (the amplified input encoder, the child call, the
adjoint amplified output encoder, the row permutation), with the preparations of the wire oracle
`IvB.famXW`, as an elementary word circuit on the stage wires: the encoder registers, the child's
register wires, the pool shared with the child, which contains the stage pool `StPoolX`, and the
reference `QA` shared by every grid transform of every level.

* `StPoolX` and its parts `pxDt`, …, inside a shared pool `WP` (`ιS : StPoolX ↪ WP`: every
  level uses the same pool); the wires `StW0X` without the reference and `StWqX` with it; the
  circuits `g5X`, `g2X`, `g6X` (grid transforms on the reference) and their cores `c5X`, `c2X`,
  `c6X`; `g4X`, `rOutX`, `rInX`, `swX` off the reference.
* `colPX`, `rowOpsX`, `permX` off the reference, lifted by `liftQ`; `unInOpsG`, `unOutOpsG`,
  `ampOpsX`, `chOpsX`, `stOpsG` for any transforms; **`stOpsX`** with the transforms, **`stOpsXO`**
  with their cores.
* **`xst_wimpl`**: `stOpsX` implements `stageCL` within `stErrX εg εc` for the grid transforms
  within `εg = 2·e_*·8·2^{-r}` and the child within `εc`; `stErrX_eq`: `24 εg + εc`. The
  preparations, the degree test, the reflections, the exchanges and the permutation are exact.
* **`xst_refRel`**: `stOpsXO` is `stOpsX` with the preparations of the reference removed
  (`RefC.RefRel` for `prefX`), given the same for the child.
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

namespace LinearQuerySynthesis

namespace Refined

namespace RS

open Matrix SLC Elem PrepX PrepG PrepGW Bin

/-! ### The pool -/

section Pool

variable (K₁ q Kh r β L nR mb : ℕ)

/-- **The pool of a stage**: the degree test, the preparations, the two exchanges of the
preparations, the binary exchange with the child, the two port tests. The ancillas of the grid
transforms are the shared reference `QA`, outside the pool. -/
abbrev StPoolX := LX.LDtA (estar L) mb ⊕ (PrepA K₁ q Kh r β ⊕
  (LX.LPMixA (ppW K₁ q Kh r β) mb K₁ (Nat.clog 2 (L + 1)) ⊕
    (LX.LPDecA (ppW K₁ q Kh r β) ⊕ (LX.LBsA K₁ ⊕ (LX.LPtA (nOutX K₁ q Kh r β L nR mb) 0 ⊕
      LX.LPtA (nInX K₁ q Kh r β L nR mb) K₁)))))

set_option synthInstance.maxSize 100000 in
noncomputable instance (priority := high) instFintypeStPoolX :
    Fintype (StPoolX K₁ q Kh r β L nR mb) := by
  unfold StPoolX; infer_instance

set_option synthInstance.maxSize 100000 in
noncomputable instance (priority := high) instDecEqStPoolX :
    DecidableEq (StPoolX K₁ q Kh r β L nR mb) := by
  unfold StPoolX; infer_instance

variable {K₁ q Kh r β L nR mb} {WP : Type*} (ιS : StPoolX K₁ q Kh r β L nR mb ↪ WP)

/-! The parts of the stage pool inside the shared pool `WP` (the stage pool is a part of the
child's pool, shared by every level). -/

def pxDt : LX.LDtA (estar L) mb ↪ WP :=
  ⟨fun a => ιS (.inl a), fun a b e => by simpa using ιS.injective e⟩
def pxPr : PrepA K₁ q Kh r β ↪ WP :=
  ⟨fun a => ιS (.inr (.inl a)), fun a b e => by simpa using ιS.injective e⟩
def pxMx : LX.LPMixA (ppW K₁ q Kh r β) mb K₁ (Nat.clog 2 (L + 1)) ↪ WP :=
  ⟨fun a => ιS (.inr (.inr (.inl a))), fun a b e => by simpa using ιS.injective e⟩
def pxDc : LX.LPDecA (ppW K₁ q Kh r β) ↪ WP :=
  ⟨fun a => ιS (.inr (.inr (.inr (.inl a)))), fun a b e => by simpa using ιS.injective e⟩
def pxBs : LX.LBsA K₁ ↪ WP :=
  ⟨fun a => ιS (.inr (.inr (.inr (.inr (.inl a))))),
    fun a b e => by simpa using ιS.injective e⟩
def pxTo : LX.LPtA (nOutX K₁ q Kh r β L nR mb) 0 ↪ WP :=
  ⟨fun a => ιS (.inr (.inr (.inr (.inr (.inr (.inl a)))))),
    fun a b e => by simpa using ιS.injective e⟩
def pxTi : LX.LPtA (nInX K₁ q Kh r β L nR mb) K₁ ↪ WP :=
  ⟨fun a => ιS (.inr (.inr (.inr (.inr (.inr (.inr a)))))),
    fun a b e => by simpa using ιS.injective e⟩

end Pool

/-! ### The circuits and the operations -/

section Ops

variable (K₁ q Kh r β L nR mb s : ℕ) (κ : Type*) [Fintype κ] [DecidableEq κ] [Enum κ]
  (Wch : Type*) [Fintype Wch] [DecidableEq Wch] (WP : Type*) [Fintype WP] [DecidableEq WP]
  (ιS : StPoolX K₁ q Kh r β L nR mb ↪ WP)

/-- The stage wires without the reference: the encoder registers and the child's register
wires; the shared pool. -/
abbrev StW0X := SWires K₁ q Kh r β L nR mb Wch WP

/-- **The stage wires**: the encoder registers and the child's register wires; the shared pool
and the shared reference. -/
abbrev StWqX := SWires K₁ q Kh r β L nR mb Wch (WP ⊕ QA r L)

/-- The encoder wires, the pool and the reference in the stage. -/
abbrev ιEncX : EWX K₁ q Kh r β L nR mb ⊕ (WP ⊕ QA r L) ↪ StWqX K₁ q Kh r β L nR mb Wch WP :=
  xEWEmb (Function.Embedding.refl _)

/-- The encoder wires and the pool in the stage without the reference. -/
abbrev ιEnc0 : EWX K₁ q Kh r β L nR mb ⊕ WP ↪ StW0X K₁ q Kh r β L nR mb Wch WP :=
  xEWEmb (Function.Embedding.refl _)

/-- `gate₅` in elementary gates on the stage: a grid transform on the shared reference. -/
noncomputable def g5X (ab : Fin (estar L) → ℤ × ℤ) : ECirc (StWqX K₁ q Kh r β L nR mb Wch WP) :=
  (qftX K₁ q Kh β nR mb ab (qaR r L WP)).map (ιEncX K₁ q Kh r β L nR mb Wch WP)

/-- `gate₂` in elementary gates on the stage. -/
noncomputable def g2X (ab : Fin (estar L) → ℤ × ℤ) : ECirc (StWqX K₁ q Kh r β L nR mb Wch WP) :=
  (qftAdjX K₁ q Kh β nR mb ab (qaR r L WP)).map (ιEncX K₁ q Kh r β L nR mb Wch WP)

/-- `gate₆` in elementary gates on the stage. -/
noncomputable def g6X (ab : Fin (estar L) → ℤ × ℤ) : ECirc (StWqX K₁ q Kh r β L nR mb Wch WP) :=
  (qftAdjX K₁ q Kh β nR mb ab (qaR r L WP) ++ qftAdjX K₁ q Kh β nR mb ab (qaR r L WP)).map
    (ιEncX K₁ q Kh r β L nR mb Wch WP)

/-- The core of `gate₅`: the transform on the ideal reference. -/
noncomputable def c5X : ECirc (StWqX K₁ q Kh r β L nR mb Wch WP) :=
  (qftCoreX K₁ q Kh β nR mb (qaR r L WP)).map (ιEncX K₁ q Kh r β L nR mb Wch WP)

/-- The core of `gate₂`. -/
noncomputable def c2X : ECirc (StWqX K₁ q Kh r β L nR mb Wch WP) :=
  (ECirc.adj (qftCoreX K₁ q Kh β nR mb (qaR r L WP))).map (ιEncX K₁ q Kh r β L nR mb Wch WP)

/-- The core of `gate₆`. -/
noncomputable def c6X : ECirc (StWqX K₁ q Kh r β L nR mb Wch WP) :=
  c2X K₁ q Kh r β L nR mb Wch WP ++ c2X K₁ q Kh r β L nR mb Wch WP

/-- `gate₄` in elementary gates on the stage. -/
noncomputable def g4X : ECirc (StW0X K₁ q Kh r β L nR mb Wch WP) :=
  (dtCX K₁ q Kh r β L nR mb (pxDt ιS)).map (ιEnc0 K₁ q Kh r β L nR mb Wch WP)

/-- The output-port reflection on the stage. -/
noncomputable def rOutX : ECirc (StW0X K₁ q Kh r β L nR mb Wch WP) :=
  (rOutCX K₁ q Kh r β L nR mb (pxTo ιS)).map (ιEnc0 K₁ q Kh r β L nR mb Wch WP)

/-- The negated input-port reflection on the stage. -/
noncomputable def rInX : ECirc (StW0X K₁ q Kh r β L nR mb Wch WP) :=
  (rInCX K₁ q Kh r β L nR mb (Enum.card (κ ⊕ Fin s)) (pxTi ιS)).map
    (ιEnc0 K₁ q Kh r β L nR mb Wch WP)

variable {T : Type*}

/-- The column preparation, after its transform. -/
noncomputable def colPX (t₁ t₂ : T) :
    List (EOp T (K₁ + CoefW.KW q Kh r β) (StW0X K₁ q Kh r β L nR mb Wch WP)) :=
  (pOpsW K₁ Kh β (MixW mb K₁) (pxPr ιS)
    (LX.lpMixC (ppW K₁ q Kh r β) mb K₁ (Nat.clog 2 (L + 1)) (Enum.card κ) (Enum.card (TgC L κ))
      (pxMx ιS)) t₁ t₂).map
    (EOp.map (ιCX K₁ q Kh r β L nR mb Wch _))

/-- The row preparation. -/
noncomputable def rowOpsX (t₁ t₂ : T) :
    List (EOp T (K₁ + CoefW.KW q Kh r β) (StW0X K₁ q Kh r β L nR mb Wch WP)) :=
  (pOpsW K₁ Kh β (Fin K₁) (pxPr ιS) (LX.lpDecC (ppW K₁ q Kh r β) (Enum.card (TgR L s κ))
    (pxDc ιS)) t₁ t₂).map
    (EOp.map (ιRX K₁ q Kh r β L nR mb Wch _))

/-- The row permutation. -/
noncomputable def permX (t₁ t₂ : T) :
    List (EOp T (K₁ + CoefW.KW q Kh r β) (StW0X K₁ q Kh r β L nR mb Wch WP)) :=
  (permOpsX K₁ q Kh r β (pxDc ιS) (Enum.card (TgR L s κ)) t₁ t₂).map
    (EOp.map (ιRX K₁ q Kh r β L nR mb Wch _))

/-- The unamplified input encoder, with the transforms `c₅`, `c₂`. -/
noncomputable def unInOpsG (c₅ c₂ : ECirc (StWqX K₁ q Kh r β L nR mb Wch WP))
    (tc₁ tc₂ tr₁ tr₂ : T) :
    List (EOp T (K₁ + CoefW.KW q Kh r β) (StWqX K₁ q Kh r β L nR mb Wch WP)) :=
  (EOps.ofCirc c₅ ++ liftQ (colPX K₁ q Kh r β L nR mb κ Wch WP ιS tc₁ tc₂)) ++
    (EOps.ofCirc c₂ ++
      (liftQ (EOps.adj (rowOpsX K₁ q Kh r β L nR mb s κ Wch WP ιS tr₁ tr₂)) ++
        (liftQ (EOps.ofCirc (g4X K₁ q Kh r β L nR mb Wch WP ιS)) ++ EOps.ofCirc c₅)))

/-- The unamplified output encoder, with the transforms `c₅`, `c₂`, `c₆`. -/
noncomputable def unOutOpsG (c₅ c₂ c₆ : ECirc (StWqX K₁ q Kh r β L nR mb Wch WP))
    (tc₁ tc₂ tr₁ tr₂ : T) :
    List (EOp T (K₁ + CoefW.KW q Kh r β) (StWqX K₁ q Kh r β L nR mb Wch WP)) :=
  (EOps.ofCirc c₅ ++ liftQ (colPX K₁ q Kh r β L nR mb κ Wch WP ιS tc₁ tc₂)) ++
    (EOps.ofCirc c₂ ++
      (liftQ (EOps.adj (rowOpsX K₁ q Kh r β L nR mb s κ Wch WP ιS tr₁ tr₂)) ++
        (liftQ (EOps.ofCirc (g4X K₁ q Kh r β L nR mb Wch WP ιS)) ++
          (EOps.ofCirc c₅ ++ EOps.ofCirc c₆))))

/-- One round of amplification with the local reflections. -/
noncomputable def ampOpsX
    (u : List (EOp T (K₁ + CoefW.KW q Kh r β) (StWqX K₁ q Kh r β L nR mb Wch WP))) :
    List (EOp T (K₁ + CoefW.KW q Kh r β) (StWqX K₁ q Kh r β L nR mb Wch WP)) :=
  u ++ (liftQ (EOps.ofCirc (rOutX K₁ q Kh r β L nR mb Wch WP ιS)) ++ (EOps.adj u ++
    (liftQ (EOps.ofCirc (rInX K₁ q Kh r β L nR mb s κ Wch WP ιS)) ++ u)))

variable {CW : Type*} [Fintype CW] [DecidableEq CW] {Ech : Enc CW Wch} {CWr : Type*}
  {idxEq : CW ≃ (κ ⊕ Fin L) × CWr}

/-- The exchange with the child. -/
noncomputable def swX (ci : ChildIdxE Ech idxEq K₁) : ECirc (StW0X K₁ q Kh r β L nR mb Wch WP) :=
  LX.lbinSwapC (Enum.card κ) (wKapE K₁ q Kh r β L nR mb Wch _) (wChI K₁ q Kh r β L nR mb _ ci)
    (wKapE_ne_wChI ci) ⟨fun a => wPool ((pxBs ιS) a), fun a b e => by simpa [wPool] using e⟩

/-- The child call. -/
noncomputable def chOpsX (ci : ChildIdxE Ech idxEq K₁)
    (eCh : List (EOp T (K₁ + CoefW.KW q Kh r β) (Wch ⊕ (WP ⊕ QA r L)))) :
    List (EOp T (K₁ + CoefW.KW q Kh r β) (StWqX K₁ q Kh r β L nR mb Wch WP)) :=
  liftQ (EOps.ofCirc (swX K₁ q Kh r β L nR mb κ Wch WP ιS ci)) ++
    (eCh.map (EOp.map (ιChX K₁ q Kh r β L nR mb (Function.Embedding.refl (WP ⊕ QA r L)))) ++
      liftQ (EOps.ofCirc (swX K₁ q Kh r β L nR mb κ Wch WP ιS ci)))

/-- The elementary word circuit of a stage, with the transforms `c₅`, `c₂`, `c₆`. -/
noncomputable def stOpsG (c₅ c₂ c₆ : ECirc (StWqX K₁ q Kh r β L nR mb Wch WP)) (tg : Fin 8 → T)
    (ci : ChildIdxE Ech idxEq K₁)
    (eCh : List (EOp T (K₁ + CoefW.KW q Kh r β) (Wch ⊕ (WP ⊕ QA r L)))) :
    List (EOp T (K₁ + CoefW.KW q Kh r β) (StWqX K₁ q Kh r β L nR mb Wch WP)) :=
  ampOpsX K₁ q Kh r β L nR mb s κ Wch WP ιS
      (unInOpsG K₁ q Kh r β L nR mb s κ Wch WP ιS c₅ c₂ (tg 0) (tg 1) (tg 2) (tg 3)) ++
    (chOpsX K₁ q Kh r β L nR mb κ Wch WP ιS ci eCh ++
      (EOps.adj (ampOpsX K₁ q Kh r β L nR mb s κ Wch WP ιS
        (unOutOpsG K₁ q Kh r β L nR mb s κ Wch WP ιS c₅ c₂ c₆ (tg 4) (tg 5) (tg 2) (tg 3))) ++
        liftQ (permX K₁ q Kh r β L nR mb s κ Wch WP ιS (tg 6) (tg 7))))

/-- **The elementary word circuit of a stage**, with the grid transforms on the reference. -/
noncomputable def stOpsX (ab : Fin (estar L) → ℤ × ℤ) (tg : Fin 8 → T)
    (ci : ChildIdxE Ech idxEq K₁)
    (eCh : List (EOp T (K₁ + CoefW.KW q Kh r β) (Wch ⊕ (WP ⊕ QA r L)))) :
    List (EOp T (K₁ + CoefW.KW q Kh r β) (StWqX K₁ q Kh r β L nR mb Wch WP)) :=
  stOpsG K₁ q Kh r β L nR mb s κ Wch WP ιS (g5X K₁ q Kh r β L nR mb Wch WP ab)
    (g2X K₁ q Kh r β L nR mb Wch WP ab) (g6X K₁ q Kh r β L nR mb Wch WP ab) tg ci eCh

/-- **The elementary word circuit of a stage with the cores of its transforms**, for a child
circuit `eo` (with the cores of its transforms). -/
noncomputable def stOpsXO (tg : Fin 8 → T) (ci : ChildIdxE Ech idxEq K₁)
    (eo : List (EOp T (K₁ + CoefW.KW q Kh r β) (Wch ⊕ (WP ⊕ QA r L)))) :
    List (EOp T (K₁ + CoefW.KW q Kh r β) (StWqX K₁ q Kh r β L nR mb Wch WP)) :=
  stOpsG K₁ q Kh r β L nR mb s κ Wch WP ιS (c5X K₁ q Kh r β L nR mb Wch WP)
    (c2X K₁ q Kh r β L nR mb Wch WP) (c6X K₁ q Kh r β L nR mb Wch WP) tg ci eo

end Ops

/-! ### The error -/

/-- The error of the exact preparations, in the form of `pOpsW_wimpl`. -/
abbrev e0X : ℝ := 0 + (0 + (0 + (0 + (0 + (0 + 0)))))

/-- The error of the unamplified input encoder. -/
noncomputable def uInErr (εg : ℝ) : ℝ := (εg + e0X) + (εg + (e0X + (0 + εg)))

/-- The error of the unamplified output encoder. -/
noncomputable def uOutErr (εg : ℝ) : ℝ := (εg + e0X) + (εg + (e0X + (0 + (εg + (εg + εg)))))

/-- **The error of a stage**, in the form of the derivation: the grid transforms `εg` and the
child `εc`. -/
noncomputable def stErrX (εg εc : ℝ) : ℝ :=
  (uInErr εg + (0 + (uInErr εg + (0 + uInErr εg)))) + ((0 + (εc + 0)) +
    ((uOutErr εg + (0 + (uOutErr εg + (0 + uOutErr εg)))) + (0 + (0 + 0))))

theorem stErrX_eq (εg εc : ℝ) : stErrX εg εc = 24 * εg + εc := by
  unfold stErrX uInErr uOutErr; ring

/-! ### The implementation -/

section Impl

theorem liftR_neg' {G R : Type*} [Fintype G] [DecidableEq G] [DecidableEq R] (X : Matrix G G ℂ) :
    (liftR (-X) : Matrix (G × R) (G × R) ℂ) = -liftR X := by
  ext p p'
  simp only [liftR, Matrix.of_apply, Matrix.neg_apply]
  split_ifs <;> simp

variable {K₁ q Kh r β L nR mb s : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] [Enum κ]
  [Nonempty κ] {CW Wch : Type*} [Fintype CW] [DecidableEq CW] [Nonempty CW] [Fintype Wch]
  [DecidableEq Wch] (h : StOK (ppW K₁ q Kh r β) L s mb κ) (Ech : Enc CW Wch) {CWr : Type*}
  {idxEq : CW ≃ (κ ⊕ Fin L) × CWr} {WP : Type*} [Fintype WP] [DecidableEq WP]

/-- **A stage of Appendix H.4 in elementary gates**: for reference coefficients `ab` admissible at
`r`, a child index on known wires, a clean index `a₀` of number `0`, and a child circuit
implemented within `εc` on its register wires, the pool and the reference, the elementary word
circuit `stOpsX` implements the stage with local reflections and the preparations of the wire
oracle within `stErrX εg εc`, `εg = 2·e_*·8·2^{-r}`. -/
theorem xst_wimpl (hKh : flagH (2 ^ q) < 2 ^ Kh) (hq : q < 2 ^ Kh)
    {ab : Fin (estar L) → ℤ × ℤ} (hab : RefP.CoefOK r (estar L) ab) {T : Type*} (tg : Fin 8 → T)
    (ci : ChildIdxE Ech idxEq K₁) (a₀ : κ) (ha₀ : (Enum.equiv a₀ : ℕ) = 0)
    {child : WCirc T (K₁ + CoefW.KW q Kh r β) CW}
    {eCh : List (EOp T (K₁ + CoefW.KW q Kh r β) (Wch ⊕ (WP ⊕ QA r L)))} {εc : ℝ}
    (hc : WImpl (encPool Ech (WP ⊕ QA r L)) eCh child εc)
    (ιS : StPoolX K₁ q Kh r β L nR mb ↪ WP) :
    WImpl (stXE h Ech (WP ⊕ QA r L))
      (stOpsX K₁ q Kh r β L nR mb s κ Wch WP ιS ab tg ci eCh)
      (stageCL (nR := nR) (s := s) (IvB.famXW q Kh r β hKh) (enumCode (TgC L κ) K₁)
        (enumCode (TgR L s κ) K₁) (enumCode (TgR L s κ) K₁) tg a₀ idxEq child)
      (stErrX (2 * (estar L * (8 * (1 / 2 ^ r)))) εc) := by
  have y₀ : ERX K₁ q Kh r β L nR s κ :=
    Bin.pt₀ (Bin.tgt₀ (L := L) (nR := nR) a₀) (wc₀X (IvC.fw₀ r)) (scr₀X (IvC.fw₀ r))
      (Sum.inl a₀ : κ ⊕ Fin s)
  have yS : SRX K₁ q Kh r β L nR s κ CW := (y₀, Classical.arbitrary CW)
  -- the encoder gates: the transforms on the reference
  have h5 := xst_encGate_impl h Ech (PS := WP ⊕ QA r L)
    (Function.Embedding.refl _) (xgate₅_impl h (qaR r L WP) y₀ hab)
  have h2 := xst_encGate_impl h Ech (PS := WP ⊕ QA r L)
    (Function.Embedding.refl _) (xgate₂_impl h (qaR r L WP) y₀ hab)
  have h6 := xst_encGate_impl h Ech (PS := WP ⊕ QA r L)
    (Function.Embedding.refl _) (xgate₆_impl h (qaR r L WP) y₀ hab)
  -- the degree test, off the reference
  have h4 := WImpl.extPool (Q := QA r L) yS (WImpl.gate (T := T) (K := K₁ + CoefW.KW q Kh r β)
    (xst_encGate_impl h Ech (PS := WP) (Function.Embedding.refl _)
      (xgate₄_impl (nR := nR) h (pxDt ιS))))
  -- the preparations, off the reference
  have hcol := fun t₁ t₂ : T => WImpl.extPool (Q := QA r L) yS
    (xst_col_wimpl h Ech (PS := WP) (nR := nR) hKh hq (pxPr ιS) (pxMx ιS) t₁ t₂)
  have hrow := xst_row_wimpl h Ech (PS := WP) (nR := nR) hKh hq (pxPr ιS) (pxDc ιS) (T := T)
  have hrowA := fun t₁ t₂ : T => WImpl.extPool (Q := QA r L) yS
    ((hrow t₁ t₂).adj (isUnitary_rowPrepCX _ _ _ _))
  -- the encoders
  have hIn : WImpl (stXE h Ech (WP ⊕ QA r L))
      (unInOpsG K₁ q Kh r β L nR mb s κ Wch WP ιS (g5X K₁ q Kh r β L nR mb Wch WP ab)
        (g2X K₁ q Kh r β L nR mb Wch WP ab) (tg 0) (tg 1) (tg 2) (tg 3))
      (unampInCX (nR := nR) (s := s) (CW := CW) (IvB.famXW q Kh r β hKh)
        (enumCode (TgC L κ) K₁) (enumCode (TgR L s κ) K₁) (tg 0) (tg 1) (tg 2) (tg 3))
      (uInErr (2 * (estar L * (8 * (1 / 2 ^ r))))) :=
    .seq (.seq (.gate h5) (hcol (tg 0) (tg 1))) (.seq (.gate h2)
      (.seq (hrowA (tg 2) (tg 3)) (.seq h4 (.gate h5))))
  have hOut : WImpl (stXE h Ech (WP ⊕ QA r L))
      (unOutOpsG K₁ q Kh r β L nR mb s κ Wch WP ιS (g5X K₁ q Kh r β L nR mb Wch WP ab)
        (g2X K₁ q Kh r β L nR mb Wch WP ab) (g6X K₁ q Kh r β L nR mb Wch WP ab)
        (tg 4) (tg 5) (tg 2) (tg 3))
      (unampOutCX (nR := nR) (s := s) (CW := CW) (IvB.famXW q Kh r β hKh)
        (enumCode (TgC L κ) K₁) (enumCode (TgR L s κ) K₁) (tg 4) (tg 5) (tg 2) (tg 3))
      (uOutErr (2 * (estar L * (8 * (1 / 2 ^ r))))) :=
    .seq (.seq (.gate h5) (hcol (tg 4) (tg 5))) (.seq (.gate h2)
      (.seq (hrowA (tg 2) (tg 3)) (.seq h4 (.seq (.gate h5) (.gate h6)))))
  -- the reflections, off the reference
  have hrO := WImpl.extPool (Q := QA r L) yS (WImpl.gate (T := T)
    (K := K₁ + CoefW.KW q Kh r β) (xst_encGate_impl h Ech (PS := WP)
      (Function.Embedding.refl _) (xrOut_impl h a₀ ha₀ (pxTo ιS))))
  have hrI0 := xst_encGate_impl h Ech (PS := WP)
    (Function.Embedding.refl _) (xrIn_impl h a₀ ha₀ (pxTi ιS))
  rw [liftR_neg'] at hrI0
  have hrI := WImpl.extPool (Q := QA r L) yS (WImpl.gate (T := T)
    (K := K₁ + CoefW.KW q Kh r β) hrI0)
  have hAIn := WImpl.seq hIn (WImpl.seq hrO (WImpl.seq
    (hIn.adj (isUnitary_unampInCX _ _ _ _ _ _ _)) (WImpl.seq hrI hIn)))
  have hAOut := WImpl.seq hOut (WImpl.seq hrO (WImpl.seq
    (hOut.adj (isUnitary_unampOutCX _ _ _ _ _ _ _)) (WImpl.seq hrI hOut)))
  -- the child call
  have hsw := WImpl.extPool (Q := QA r L) yS (WImpl.gate (T := T)
    (K := K₁ + CoefW.KW q Kh r β) (xst_swap_impl h (nR := nR) (PS := WP) ci (pxBs ιS)))
  have hChild := WImpl.seq hsw (WImpl.seq (xst_child_wimpl h Ech
    (PS := WP ⊕ QA r L) (Function.Embedding.refl _) hc) hsw)
  -- the permutation, off the reference
  have hperm := WImpl.extPool (Q := QA r L) yS
    (xst_perm_wimpl h Ech (nR := nR) (PS := WP) (pxDc ιS) (tg 6) (tg 7))
  have hAOutU := isUnitary_ampCL (isUnitary_unampOutCX (IvB.famXW q Kh r β hKh) (nR := nR)
    (s := s) (CW := CW) (enumCode (TgC L κ) K₁) (enumCode (TgR L s κ) K₁) (tg 4) (tg 5) (tg 2)
    (tg 3)) (IvC.fw₀ r) a₀
  exact WImpl.seq hAIn (WImpl.seq hChild (WImpl.seq (hAOut.adj hAOutU) hperm))

end Impl

/-! ### The shared reference -/

section Ref

variable {K₁ q Kh r β L nR mb s : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] [Enum κ]
  {Wch : Type*} [Fintype Wch] [DecidableEq Wch] {WP : Type*} [Fintype WP] [DecidableEq WP]
  (ιS : StPoolX K₁ q Kh r β L nR mb ↪ WP) {T : Type*} {CW : Type*} [Fintype CW] [DecidableEq CW]
  {Ech : Enc CW Wch} {CWr : Type*} {idxEq : CW ≃ (κ ⊕ Fin L) × CWr}

/-- **`gate₅` is the preparation of the reference, its core and the unpreparation.** -/
theorem g5X_eq (ab : Fin (estar L) → ℤ × ℤ) :
    g5X K₁ q Kh r β L nR mb Wch WP ab =
      prefX r L ab (EWX K₁ q Kh r β L nR mb ⊕ Wch) WP ++ c5X K₁ q Kh r β L nR mb Wch WP ++
        ECirc.adj (prefX r L ab (EWX K₁ q Kh r β L nR mb ⊕ Wch) WP) := by
  rw [g5X, qftX_ref, c5X, ECirc.map, List.map_append, List.map_append, ← ECirc.map, ← ECirc.map,
    ← ECirc.map, ← RefC.ECirc.adj_map, prefX_map ab _ (fun a => rfl)]

/-- **`gate₂` is the preparation of the reference, its core and the unpreparation.** -/
theorem g2X_eq (ab : Fin (estar L) → ℤ × ℤ) :
    g2X K₁ q Kh r β L nR mb Wch WP ab =
      prefX r L ab (EWX K₁ q Kh r β L nR mb ⊕ Wch) WP ++ c2X K₁ q Kh r β L nR mb Wch WP ++
        ECirc.adj (prefX r L ab (EWX K₁ q Kh r β L nR mb ⊕ Wch) WP) := by
  rw [g2X, qftAdjX_ref, c2X, ECirc.map, List.map_append, List.map_append, ← ECirc.map, ← ECirc.map,
    ← ECirc.map, ← RefC.ECirc.adj_map, ← RefC.ECirc.adj_map, prefX_map ab _ (fun a => rfl)]

theorem g6X_eq (ab : Fin (estar L) → ℤ × ℤ) :
    g6X K₁ q Kh r β L nR mb Wch WP ab =
      g2X K₁ q Kh r β L nR mb Wch WP ab ++ g2X K₁ q Kh r β L nR mb Wch WP ab := by
  rw [g6X, g2X, ECirc.map, List.map_append]
  rfl

variable {K : ℕ}

theorem refRel_g5X (ab : Fin (estar L) → ℤ × ℤ) :
    RefC.RefRel (prefX r L ab (EWX K₁ q Kh r β L nR mb ⊕ Wch) WP)
      (EOps.ofCirc (g5X K₁ q Kh r β L nR mb Wch WP ab) : List (EOp T K _))
      (EOps.ofCirc (c5X K₁ q Kh r β L nR mb Wch WP)) := by
  rw [g5X_eq]
  exact RefC.RefRel.qft _

theorem refRel_g2X (ab : Fin (estar L) → ℤ × ℤ) :
    RefC.RefRel (prefX r L ab (EWX K₁ q Kh r β L nR mb ⊕ Wch) WP)
      (EOps.ofCirc (g2X K₁ q Kh r β L nR mb Wch WP ab) : List (EOp T K _))
      (EOps.ofCirc (c2X K₁ q Kh r β L nR mb Wch WP)) := by
  rw [g2X_eq]
  exact RefC.RefRel.qft _

theorem refRel_g6X (ab : Fin (estar L) → ℤ × ℤ) :
    RefC.RefRel (prefX r L ab (EWX K₁ q Kh r β L nR mb ⊕ Wch) WP)
      (EOps.ofCirc (g6X K₁ q Kh r β L nR mb Wch WP ab) : List (EOp T K _))
      (EOps.ofCirc (c6X K₁ q Kh r β L nR mb Wch WP)) := by
  rw [g6X_eq, c6X, EOps.ofCirc, EOps.ofCirc, List.map_append, List.map_append]
  exact RefC.RefRel.append (refRel_g2X ab) (refRel_g2X ab)

/-- **The stage with the cores of its transforms**: `stOpsXO` with the cores is `stOpsX` with the
preparations of the reference removed, when the same holds for the child. -/
theorem xst_refRel (ab : Fin (estar L) → ℤ × ℤ) (tg : Fin 8 → T) (ci : ChildIdxE Ech idxEq K₁)
    {eCh eo : List (EOp T (K₁ + CoefW.KW q Kh r β) (Wch ⊕ (WP ⊕ QA r L)))}
    (hch : RefC.RefRel (prefX r L ab Wch WP) eCh eo) :
    RefC.RefRel (prefX r L ab (EWX K₁ q Kh r β L nR mb ⊕ Wch) WP)
      (stOpsX K₁ q Kh r β L nR mb s κ Wch WP ιS ab tg ci eCh)
      (stOpsXO K₁ q Kh r β L nR mb s κ Wch WP ιS tg ci eo) := by
  have hL : ∀ l : List (EOp T (K₁ + CoefW.KW q Kh r β) (StW0X K₁ q Kh r β L nR mb Wch WP)),
      RefC.RefRel (prefX r L ab (EWX K₁ q Kh r β L nR mb ⊕ Wch) WP) (liftQ l) (liftQ l) :=
    refRel_liftQ _ (fun w hw => wiresC_prefX hw)
  have h5 := refRel_g5X (T := T) (K := K₁ + CoefW.KW q Kh r β) (K₁ := K₁) (r := r) (q := q) (Kh := Kh)
    (β := β) (nR := nR) (mb := mb) (Wch := Wch) (WP := WP) ab
  have h2 := refRel_g2X (T := T) (K := K₁ + CoefW.KW q Kh r β) (K₁ := K₁) (r := r) (q := q) (Kh := Kh)
    (β := β) (nR := nR) (mb := mb) (Wch := Wch) (WP := WP) ab
  have h6 := refRel_g6X (T := T) (K := K₁ + CoefW.KW q Kh r β) (K₁ := K₁) (r := r) (q := q) (Kh := Kh)
    (β := β) (nR := nR) (mb := mb) (Wch := Wch) (WP := WP) ab
  have hc := RefC.RefRel.map (ιChX K₁ q Kh r β L nR mb (Function.Embedding.refl (WP ⊕ QA r L)))
    hch
  rw [prefX_map ab _ (fun a => rfl)] at hc
  have hAmp : ∀ u uo, RefC.RefRel (prefX r L ab (EWX K₁ q Kh r β L nR mb ⊕ Wch) WP) u uo →
      RefC.RefRel (prefX r L ab (EWX K₁ q Kh r β L nR mb ⊕ Wch) WP)
        (ampOpsX K₁ q Kh r β L nR mb s κ Wch WP ιS u)
        (ampOpsX K₁ q Kh r β L nR mb s κ Wch WP ιS uo) := fun u uo hu =>
    .append hu (.append (hL _) (.append hu.adj (.append (hL _) hu)))
  unfold stOpsX stOpsXO stOpsG chOpsX
  refine RefC.RefRel.append (hAmp _ _ ?_) (RefC.RefRel.append (RefC.RefRel.append (hL _)
    (RefC.RefRel.append hc (hL _))) (RefC.RefRel.append (RefC.RefRel.adj (hAmp _ _ ?_)) (hL _)))
  · unfold unInOpsG
    exact RefC.RefRel.append (RefC.RefRel.append h5 (hL _)) (RefC.RefRel.append h2
      (RefC.RefRel.append (hL _) (RefC.RefRel.append (hL _) h5)))
  · unfold unOutOpsG
    exact RefC.RefRel.append (RefC.RefRel.append h5 (hL _)) (RefC.RefRel.append h2
      (RefC.RefRel.append (hL _) (RefC.RefRel.append (hL _) (RefC.RefRel.append h5 h6))))

end Ref

end RS

end Refined

end LinearQuerySynthesis

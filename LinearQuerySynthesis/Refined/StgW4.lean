/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.StgW3
import LinearQuerySynthesis.Refined.LinPort

/-!
# A stage of Appendix H.4 in elementary gates: the exchange with the child and the reflections

The child register is stored with its index (`κ ⊕ Fin L`) as the binary number of its enumeration
on `K₁` known wires (`ChildIdxE`), its other wires depending only on the rest. The reflections of
the amplification rounds of `stageCL` are local: they act on the encoder registers only.

* `ChildIdxE`, `wKapE`, `wChI`, **`xst_swap_impl`**: the exchange `swapPermX` of the selected index
  with the child's index, by the linear binary exchange of `LX.Impl.of_lbinSwap`, exactly.
* `clOutX`, `clInX`, `frOutX`, `frInX`, `ιTestX`: the cleanings, free wires and tested wires of the
  two ports of the encoder registers.
* `reflOutL_eq`, `negReflInL_eq`: the reflections as diagonals.
* `rOutCX`, `rInCX`, **`xrOut_impl`**, **`xrIn_impl`**: the reflection about the clean output point
  and the negated reflection about the clean input point, by port tests, exactly.
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 1000000
set_option linter.unusedSectionVars false

namespace LinearQuerySynthesis

namespace Refined

namespace RS

open Matrix SLC Elem PrepX PrepG PrepGW Bin

/-! ### The child's index -/

/-- **The child's index on known wires**: the index of the child register as the binary number of
its enumeration on the wires `ι`, the other wires depending only on the rest. -/
structure ChildIdxE {CW Wch : Type*} (Ech : Enc CW Wch) {κ CWr : Type*} [Enum κ]
    {L : ℕ} (idxEq : CW ≃ (κ ⊕ Fin L) × CWr) (K : ℕ) where
  ι : Fin K ↪ Wch
  idx : ∀ c j, Ech.enc c (ι j) = natBits K (Enum.equiv (idxEq c).1) j
  rest : ∀ c c', (idxEq c).2 = (idxEq c').2 → ∀ w, (∀ j, ι j ≠ w) → Ech.enc c w = Ech.enc c' w

section Swap

variable {K₁ q Kh r β L nR mb s : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] [Enum κ]
  {CW Wch : Type*} [Fintype CW] [DecidableEq CW] [Fintype Wch] [DecidableEq Wch]
  (h : StOK (ppW K₁ q Kh r β) L s mb κ) {Ech : Enc CW Wch} {PS : Type*} [Fintype PS]
  [DecidableEq PS] {CWr : Type*} {idxEq : CW ≃ (κ ⊕ Fin L) × CWr}

variable (K₁ q Kh r β L nR mb Wch PS) in
/-- The output-index wires of the stage. -/
def wKapE : Fin K₁ ↪ SWires K₁ q Kh r β L nR mb Wch PS :=
  ⟨fun j => wKap j, fun a b e => by simpa [wKap] using e⟩

variable (K₁ q Kh r β L nR mb PS) in
/-- The child's index wires in the stage. -/
def wChI (ci : ChildIdxE Ech idxEq K₁) : Fin K₁ ↪ SWires K₁ q Kh r β L nR mb Wch PS :=
  ⟨fun j => wCh (ci.ι j), fun a b e => by simpa [wCh] using e⟩

theorem wKapE_ne_wChI (ci : ChildIdxE Ech idxEq K₁) (i j : Fin K₁) :
    wKapE K₁ q Kh r β L nR mb Wch PS i ≠ wChI K₁ q Kh r β L nR mb PS ci j := by
  simp [wKapE, wChI, wKap, wCh]

theorem swapPermX_apply' (y : SRX K₁ q Kh r β L nR s κ CW) :
    swapPermX idxEq y =
      ((y.1.1, (((y.1.2.1.1.1, (y.1.2.1.1.2.1,
        (decFun ⟨Sum.inl, Sum.inl_injective⟩ (y.1.2.1.1.2.2, (idxEq y.2).1)).1)), y.1.2.1.2),
          y.1.2.2)),
        idxEq.symm ((decFun ⟨Sum.inl, Sum.inl_injective⟩ (y.1.2.1.1.2.2, (idxEq y.2).1)).2,
          (idxEq y.2).2)) := rfl

/-- **The exchange of the selected index with the child's index, exactly**, by the binary
exchange of the output-index wires with the child's index wires on clean pool wires `pb`. -/
theorem xst_swap_impl (ci : ChildIdxE Ech idxEq K₁) (pb : LX.LBsA K₁ ↪ PS) :
    Impl (stXE h Ech PS)
      (ECirc.eval (LX.lbinSwapC (Enum.card κ) (wKapE K₁ q Kh r β L nR mb Wch PS)
        (wChI K₁ q Kh r β L nR mb PS ci) (wKapE_ne_wChI ci)
        ⟨fun a => wPool (pb a), fun a b e => by simpa [wPool] using e⟩))
      (permMat (swapPermX (nR := nR) (s := s) (K₁ := K₁) (KW := CoefW.KW q Kh r β) (Q := 2 ^ q)
        (F := IvC.FW r) idxEq)) 0 := by
  refine LX.Impl.of_lbinSwap (fa := fun y => (Enum.equiv y.1.2.1.1.2.2 : ℕ))
    (fc := fun y => (Enum.equiv (idxEq y.2).1 : ℕ)) h.hκ
    (fun y => (Enum.equiv y.1.2.1.1.2.2).2.trans_le h.hκ)
    (fun y => (Enum.equiv (idxEq y.2).1).2.trans_le (card_kapL_le h))
    (fun y j => rfl) (fun y j => ci.idx y.2 j) (fun y => ?_) (fun y => ?_)
    (fun a i => ⟨by simp [wKapE, wPool, wKap], by simp [wChI, wPool, wCh]⟩) (fun y a => rfl)
    (fun y w h1 h2 => ?_) (swapPermX_invol idxEq)
  · rw [swapPermX_apply']
    exact (decFun_inl_num _ _).1
  · rw [swapPermX_apply']
    simp only [Equiv.apply_symm_apply]
    exact (decFun_inl_num _ _).2
  · rw [swapPermX_apply']
    rcases w with (((i | (((g | (t | t)) | c) | rb)) | ch) | p)
    · rfl
    · rfl
    · rfl
    · exact absurd rfl (h1 t)
    · rfl
    · rfl
    · show Ech.enc _ ch = Ech.enc y.2 ch
      refine ci.rest _ _ (by simp) ch fun j e => h2 j ?_
      show wCh (ci.ι j) = _
      rw [e]; rfl
    · rfl

end Swap

/-! ### The ports of the encoder registers -/

section Ports

variable {K₁ q Kh r β L nR mb s : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] [Enum κ]
  (h : StOK (ppW K₁ q Kh r β) L s mb κ) {P' : Type*} [Fintype P'] [DecidableEq P'] (a₀ : κ)

/-- The cleaned version of the encoder registers for the output port: the clean index, degree
`0`, clean work; the phase and the output index kept. -/
def clOutX (y : ERX K₁ q Kh r β L nR s κ) : ERX K₁ q Kh r β L nR s κ :=
  Bin.pt₄ (ix₀ a₀) (wc₀X (IvC.fw₀ r)) (scr₀X (IvC.fw₀ r)) (y.2.1.1.1, y.2.1.1.2.2)

/-- The cleaned version of the encoder registers for the input port: the index kept, everything
else clean. -/
def clInX (y : ERX K₁ q Kh r β L nR s κ) : ERX K₁ q Kh r β L nR s κ :=
  (y.1, (((0, (0, a₀)), wc₀X (IvC.fw₀ r)), (scr₀X (IvC.fw₀ r), false)))

variable (K₁ q Kh r β L nR mb) in
/-- The free wires of the output port: the phase and the output index. -/
def frOutX : EWX K₁ q Kh r β L nR mb → Bool
  | .inr (.inl (.inl (.inl _))) => true
  | .inr (.inl (.inl (.inr (.inr _)))) => true
  | _ => false

variable (K₁ q Kh r β L nR mb) in
/-- The free wires of the input port: the index. -/
def frInX : EWX K₁ q Kh r β L nR mb → Bool
  | .inl _ => true
  | _ => false

variable (K₁ q Kh r β L nR mb P') in
/-- The tested wires of a port: the encoder wires that are not free, enumerated. -/
noncomputable def ιTestX (fr : EWX K₁ q Kh r β L nR mb → Bool) :
    Fin (Fintype.card {w // fr w = false}) ↪ EWX K₁ q Kh r β L nR mb ⊕ P' :=
  ((Fintype.equivFin {w // fr w = false}).symm.toEmbedding.trans
    (Function.Embedding.subtype _)).trans ⟨Sum.inl, Sum.inl_injective⟩

theorem ιTestX_iff (fr : EWX K₁ q Kh r β L nR mb → Bool) (x : St (EWX K₁ q Kh r β L nR mb ⊕ P'))
    (hpool : ∀ p, x (.inr p) = 0) :
    (∀ i, x (ιTestX K₁ q Kh r β L nR mb P' fr i) = 0) ↔
      ∀ w : EWX K₁ q Kh r β L nR mb ⊕ P', (Sum.elim fr (fun _ => false) w = false) → x w = 0 := by
  constructor
  · intro hx w hw
    rcases w with w | p
    · have := hx (Fintype.equivFin {w // fr w = false} ⟨w, hw⟩)
      simpa [ιTestX] using this
    · exact hpool p
  · intro hx i
    exact hx _ (Fintype.equivFin {w // fr w = false} |>.symm i).2

theorem eq_clOutX_iff (ha₀ : (Enum.equiv a₀ : ℕ) = 0) (y : ERX K₁ q Kh r β L nR s κ) :
    y = clOutX a₀ y ↔
      ∀ w : EWX K₁ q Kh r β L nR mb ⊕ P', Sum.elim (frOutX K₁ q Kh r β L nR mb) (fun _ => false) w =
        false → (encPool (encXE h) P').enc y w = 0 := by
  refine Enc.eq_retract_iff (encPool (encXE h) P')
    (fun w => Sum.elim (frOutX K₁ q Kh r β L nR mb) (fun _ => false) w = true) (clOutX a₀)
    (fun y w hw => ?_) (fun y w hw => ?_) y |>.trans (by simp only [Bool.not_eq_true])
  · rcases w with ((i | (((g | (t | t)) | c) | rb)) | p)
    all_goals first | rfl | exact absurd hw (by simp [frOutX])
  · rcases w with ((i | (((g | (t | t)) | (c | c)) | (rs | b))) | p)
    · show natBits K₁ (Enum.equiv (ix₀ (s := s) (L := L) a₀)) i = 0
      rw [show (Enum.equiv (ix₀ (s := s) (L := L) a₀) : ℕ) = Enum.equiv a₀ from rfl, ha₀,
        natBits_zero_word]; rfl
    · exact absurd rfl hw
    · show natBits mb (Enum.equiv (0 : Fin (L + 1))) t = 0
      rw [show (Enum.equiv (0 : Fin (L + 1)) : ℕ) = 0 from rfl, natBits_zero_word]; rfl
    · exact absurd rfl hw
    · exact boolLeaf_false c
    · show (scrE K₁ (CoefW.KW q Kh r β) q r).enc (scr₀X (IvC.fw₀ r)) c = 0
      rw [scrE_zero]; rfl
    · show (scrE K₁ (CoefW.KW q Kh r β) q r).enc (scr₀X (IvC.fw₀ r)) rs = 0
      rw [scrE_zero]; rfl
    · exact boolLeaf_false b
    · rfl

theorem eq_clInX_iff (ha₀ : (Enum.equiv a₀ : ℕ) = 0) (y : ERX K₁ q Kh r β L nR s κ) :
    y = clInX a₀ y ↔
      ∀ w : EWX K₁ q Kh r β L nR mb ⊕ P', Sum.elim (frInX K₁ q Kh r β L nR mb) (fun _ => false) w =
        false → (encPool (encXE h) P').enc y w = 0 := by
  refine Enc.eq_retract_iff (encPool (encXE h) P')
    (fun w => Sum.elim (frInX K₁ q Kh r β L nR mb) (fun _ => false) w = true) (clInX a₀)
    (fun y w hw => ?_) (fun y w hw => ?_) y |>.trans (by simp only [Bool.not_eq_true])
  · rcases w with ((i | e) | p)
    all_goals first | rfl | exact absurd hw (by simp [frInX])
  · rcases w with ((i | (((g | (t | t)) | (c | c)) | (rs | b))) | p)
    · exact absurd rfl hw
    · show (GridQ.bgEnc L nR).enc 0 g = 0
      rcases g with j | ⟨u, hh, j⟩
      · show natBits (estar L) (0 : ZMod (2 ^ estar L)).val j = 0
        rw [ZMod.val_zero, natBits_zero_word]; rfl
      · show natBits (eu L (u + 1)) (0 : ZMod (2 ^ eu L (u + 1))).val j = 0
        rw [ZMod.val_zero, natBits_zero_word]; rfl
    · show natBits mb (Enum.equiv (0 : Fin (L + 1))) t = 0
      rw [show (Enum.equiv (0 : Fin (L + 1)) : ℕ) = 0 from rfl, natBits_zero_word]; rfl
    · show natBits K₁ (Enum.equiv a₀) t = 0
      rw [ha₀, natBits_zero_word]; rfl
    · exact boolLeaf_false c
    · show (scrE K₁ (CoefW.KW q Kh r β) q r).enc (scr₀X (IvC.fw₀ r)) c = 0
      rw [scrE_zero]; rfl
    · show (scrE K₁ (CoefW.KW q Kh r β) q r).enc (scr₀X (IvC.fw₀ r)) rs = 0
      rw [scrE_zero]; rfl
    · exact boolLeaf_false b
    · rfl

theorem portOutX_iff (y : ERX K₁ q Kh r β L nR s κ) :
    y = clOutX a₀ y ↔
      ∃ p, Bin.pt₄ (ix₀ a₀) (wc₀X (IvC.fw₀ r)) (scr₀X (IvC.fw₀ r)) p = y := by
  constructor
  · intro e; exact ⟨_, e.symm⟩
  · rintro ⟨p, rfl⟩; rfl

theorem portInX_iff (y : ERX K₁ q Kh r β L nR s κ) :
    ((Enum.equiv y.1 : ℕ) < Enum.card (κ ⊕ Fin s) ∧ y = clInX a₀ y) ↔
      ∃ x, Bin.pt₀ (Bin.tgt₀ (L := L) (nR := nR) a₀) (wc₀X (IvC.fw₀ r)) (scr₀X (IvC.fw₀ r)) x = y := by
  constructor
  · rintro ⟨hl, e⟩
    obtain ⟨x, hx⟩ := (enum_inl_iff (L := L) y.1).1 hl
    refine ⟨x, ?_⟩
    rw [e]; simp only [clInX, hx]; rfl
  · rintro ⟨x, rfl⟩
    exact ⟨(Enum.equiv x).2, rfl⟩

theorem reflOutL_eq :
    reflOutL (L := L) (nR := nR) (s := s) (K₁ := K₁) (KW := CoefW.KW q Kh r β) (Q := 2 ^ q)
        (IvC.fw₀ r) a₀ =
      diagonal fun y => sgn (if y = clOutX a₀ y then 1 else 0) := by
  rw [reflOutL]
  refine refl_eq_diagonal (fun p p' e => ?_) _ (portOutX_iff a₀)
  have e1 := congrArg (fun y : ERX K₁ q Kh r β L nR s κ => (y.2.1.1.1, y.2.1.1.2.2)) e
  simpa [Bin.pt₄] using e1

theorem negReflInL_eq :
    -reflInL (L := L) (nR := nR) (s := s) (K₁ := K₁) (KW := CoefW.KW q Kh r β) (Q := 2 ^ q)
        (IvC.fw₀ r) a₀ =
      diagonal fun y => sgn (if (Enum.equiv y.1 : ℕ) < Enum.card (κ ⊕ Fin s) ∧
        y = clInX a₀ y then 0 else 1) := by
  rw [reflInL]
  refine neg_refl_eq_diagonal (fun x x' e => ?_) _ (portInX_iff a₀)
  have e1 := congrArg (fun y : ERX K₁ q Kh r β L nR s κ => y.1) e
  simpa [Bin.pt₀] using e1

variable (K₁ q Kh r β L nR mb) in
/-- The number of tested wires of the output port. -/
noncomputable abbrev nOutX : ℕ := Fintype.card {w // frOutX K₁ q Kh r β L nR mb w = false}

variable (K₁ q Kh r β L nR mb) in
/-- The number of tested wires of the input port. -/
noncomputable abbrev nInX : ℕ := Fintype.card {w // frInX K₁ q Kh r β L nR mb w = false}

variable (K₁ q Kh r β L nR mb) in
/-- The width of the output-port test. -/
noncomputable abbrev wdOutX : ℕ := Nat.clog 2 (nOutX K₁ q Kh r β L nR mb + 1) + 2

variable (K₁ q Kh r β L nR mb) in
/-- The width of the input-port test. -/
noncomputable abbrev wdInX : ℕ := Nat.clog 2 (nInX K₁ q Kh r β L nR mb + 1) + K₁ + 2

variable (K₁ q Kh r β L nR mb P') in
/-- The index wires among the encoder wires. -/
def ιIdxX : Fin K₁ ↪ EWX K₁ q Kh r β L nR mb ⊕ P' :=
  ⟨fun j => .inl (.inl j), fun a b e => by simpa using e⟩

theorem ιTestX_ne_none (fr : EWX K₁ q Kh r β L nR mb → Bool) :
    ∀ i j, ιTestX K₁ q Kh r β L nR mb P' fr i ≠ ιNone j := fun _ j => Fin.elim0 j

theorem ιTestX_ne_idx :
    ∀ i j, ιTestX K₁ q Kh r β L nR mb P' (frInX K₁ q Kh r β L nR mb) i ≠
      ιIdxX K₁ q Kh r β L nR mb P' j := by
  intro i j e
  have h1 := ((Fintype.equivFin {w // frInX K₁ q Kh r β L nR mb w = false}).symm i).2
  have e2 : (.inl ((Fintype.equivFin {w // frInX K₁ q Kh r β L nR mb w = false}).symm i).1 :
      EWX K₁ q Kh r β L nR mb ⊕ P') = .inl (.inl j) := e
  have e' := Sum.inl.inj e2
  rw [e'] at h1
  simp [frInX] at h1

/-- The pool wires of a port test. -/
def ptEmbX {n K : ℕ} (pa : LX.LPtA n K ↪ P') : LX.LPtA n K ↪ EWX K₁ q Kh r β L nR mb ⊕ P' :=
  ⟨fun a => .inr (pa a), fun a b e => by simpa using e⟩

variable (K₁ q Kh r β L nR mb) in
/-- **The output-port reflection in elementary gates.** -/
noncomputable def rOutCX (pa : LX.LPtA (nOutX K₁ q Kh r β L nR mb) 0 ↪ P') :
    ECirc (EWX K₁ q Kh r β L nR mb ⊕ P') :=
  LX.lportC 1
    (ιTestX K₁ q Kh r β L nR mb P' (frOutX K₁ q Kh r β L nR mb)) ιNone (ιTestX_ne_none _)
    (ptEmbX pa) false

variable (K₁ q Kh r β L nR mb) in
/-- **The input-port reflection in elementary gates.** -/
noncomputable def rInCX (D : ℕ)
    (pa : LX.LPtA (nInX K₁ q Kh r β L nR mb) K₁ ↪ P') :
    ECirc (EWX K₁ q Kh r β L nR mb ⊕ P') :=
  LX.lportC D
    (ιTestX K₁ q Kh r β L nR mb P' (frInX K₁ q Kh r β L nR mb))
    (ιIdxX K₁ q Kh r β L nR mb P') ιTestX_ne_idx
    (ptEmbX pa) true

/-- **The reflection about the clean output point, exactly.** -/
theorem xrOut_impl (ha₀ : (Enum.equiv a₀ : ℕ) = 0)
    (pa : LX.LPtA (nOutX K₁ q Kh r β L nR mb) 0 ↪ P') :
    Impl (encPool (encXE h) P') (rOutCX K₁ q Kh r β L nR mb pa).eval
      (reflOutL (L := L) (nR := nR) (s := s) (K₁ := K₁) (KW := CoefW.KW q Kh r β) (Q := 2 ^ q)
        (IvC.fw₀ r) a₀) 0 := by
  rw [reflOutL_eq]
  have := LX.Impl.of_lportTest (E := encPool (encXE h) P') (D := 1)
    (ιz := ιTestX K₁ q Kh r β L nR mb P' (frOutX K₁ q Kh r β L nR mb)) (ιb := ιNone)
    (hzb := ιTestX_ne_none _) (pa := ptEmbX pa) (fb := fun _ => 0)
    (Bin.pt₀ (Bin.tgt₀ (L := L) (nR := nR) a₀) (wc₀X (IvC.fw₀ r)) (scr₀X (IvC.fw₀ r))
      (Sum.inl a₀ : κ ⊕ Fin s))
    (by norm_num)
    (fun a => ⟨fun i e => by simp [ptEmbX, ιTestX] at e, fun j => Fin.elim0 j⟩) (fun y a => rfl)
    (fun _ => by norm_num) (fun y j => Fin.elim0 j)
    (fun y : ERX K₁ q Kh r β L nR s κ => y = clOutX a₀ y)
    (fun y => by
      rw [eq_clOutX_iff h (P' := P') a₀ ha₀ y, ← ιTestX_iff (frOutX K₁ q Kh r β L nR mb) _ (fun p => rfl)]
      exact ⟨fun h => ⟨h, by norm_num⟩, fun h => h.1⟩) false
  convert this using 2
  all_goals rfl

/-- **The negated reflection about the clean input point, exactly.** -/
theorem xrIn_impl (ha₀ : (Enum.equiv a₀ : ℕ) = 0)
    (pa : LX.LPtA (nInX K₁ q Kh r β L nR mb) K₁ ↪ P') :
    Impl (encPool (encXE h) P') (rInCX K₁ q Kh r β L nR mb (Enum.card (κ ⊕ Fin s)) pa).eval
      (-reflInL (L := L) (nR := nR) (s := s) (K₁ := K₁) (KW := CoefW.KW q Kh r β) (Q := 2 ^ q)
        (IvC.fw₀ r) a₀) 0 := by
  rw [negReflInL_eq]
  have hVR : Enum.card (κ ⊕ Fin s) ≤ 2 ^ K₁ := by
    have := h.hR
    have e : Enum.card (TgR L s κ) = Enum.card (κ ⊕ Fin s) + L := rfl
    show Enum.card (κ ⊕ Fin s) ≤ 2 ^ (ppW K₁ q Kh r β).K₁
    omega
  have := LX.Impl.of_lportTest (E := encPool (encXE h) P')
    (D := Enum.card (κ ⊕ Fin s)) (ιz := ιTestX K₁ q Kh r β L nR mb P' (frInX K₁ q Kh r β L nR mb))
    (ιb := ιIdxX K₁ q Kh r β L nR mb P') (hzb := ιTestX_ne_idx) (pa := ptEmbX pa)
    (fb := fun y : ERX K₁ q Kh r β L nR s κ => (Enum.equiv y.1 : ℕ))
    (Bin.pt₀ (Bin.tgt₀ (L := L) (nR := nR) a₀) (wc₀X (IvC.fw₀ r)) (scr₀X (IvC.fw₀ r))
      (Sum.inl a₀ : κ ⊕ Fin s)) hVR
    (fun a => ⟨fun i e => by simp [ptEmbX, ιTestX] at e, fun j e => by simp [ptEmbX, ιIdxX] at e⟩)
    (fun y a => rfl) (fun y => (Enum.equiv y.1).2.trans_le h.hR) (fun y j => rfl)
    (fun y : ERX K₁ q Kh r β L nR s κ =>
      (Enum.equiv y.1 : ℕ) < Enum.card (κ ⊕ Fin s) ∧ y = clInX a₀ y)
    (fun y => by
      rw [eq_clInX_iff h (P' := P') a₀ ha₀ y, ← ιTestX_iff (frInX K₁ q Kh r β L nR mb) _ (fun p => rfl)]
      tauto) true
  convert this using 2
  all_goals rfl

end Ports

end RS

end Refined

end LinearQuerySynthesis

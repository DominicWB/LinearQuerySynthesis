import LinearQuerySynthesis.Consistency.FlaggedTermF
import LinearQuerySynthesis.RandomSubcubic.RecursiveRoot
import LinearQuerySynthesis.ConstructionF
import LinearQuerySynthesis.GateRecord

/-! # Theorem J.1: the flagged randomised recursion `buildF` -/

/-!
The address read at a register value forgets the flags and the gate fields (`fgTW`, `fgEW`), so
the flagged circuit reads the same address numbers `Fin (card C i)` as the unflagged one; its words
(`valuesF`) are the complete words `gWord` of the bank's words, as queried by `ElemJ1.fastBitE`.

* `fgScrW`, `fgTW`, `fgEW`, `ungW`, `ungW_gWord`;
* `NodeF`, `portF`, `valuesF`, `baseF`, `ordinaryF`, `inStageF`, `nextF`, **`buildF`**;
* `queriesF` (`28 i + 2(2 rounds + 1)`, as `RecursiveCircuit.queries`), `isUnitaryF`,
  `rangeTagsF`, `inStageF_iso`, `portF_next`, `ontoF`.
-/

namespace LinearQuerySynthesis.RandomSubcubic.RecursiveCircuitF
noncomputable section
open Matrix OracleRecords RecursiveCircuit
open scoped Matrix Matrix.Norms.L2Operator
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1600000
set_option maxRecDepth 8000
attribute [local instance] RecursiveCircuit.nzDim RecursiveCircuit.nzD0

/-! ### Forgetting the flags and the gate fields -/

section Forget

variable {K₁ K₂ Kh bF Q : ℕ}

/-- The flagged scratch without its flag and without the gate fields of its record word (the
matrix-level scratch; as `Elem.fgScr`, for any parameters). -/
def fgScrW (sc : ScrF K₁ (K₂ + (Kh + bF)) Q) : Scr K₁ K₂ Q :=
  ((sc.1.1, (splitL sc.1.2.1, sc.1.2.2)), sc.2.1)

/-- The flagged terminal register without flags and gate fields (as `Elem.fgT`). -/
def fgTW {d L : ℕ} (y : TRegF d L K₁ (K₂ + (Kh + bF)) Q) : TReg d L K₁ K₂ Q :=
  (y.1, (y.2.1, fgScrW y.2.2))

/-- The flagged encoder registers without flags and gate fields (as `Elem.fgE`). -/
def fgEW {M L s : ℕ} {κ : Type*}
    (e : EncReg M L s κ (WcTF K₁ (K₂ + (Kh + bF)) Q) (ScrF K₁ (K₂ + (Kh + bF)) Q)) :
    EncReg M L s κ (WcT K₁ K₂ Q) (Scr K₁ K₂ Q) :=
  (e.1, (((e.2.1.1, (e.2.1.2.1, fgScrW e.2.1.2.2)), (fgScrW e.2.2.1, e.2.2.2))))

/-- A flagged scratch with clean flag and zero gate fields over a matrix-level scratch. -/
def unScrW (sc : Scr K₁ K₂ Q) : ScrF K₁ (K₂ + (Kh + bF)) Q :=
  ((sc.1.1, (Fin.append sc.1.2.1 0, sc.1.2.2)), (sc.2, false))

theorem fgScrW_unScrW (sc : Scr K₁ K₂ Q) : fgScrW (Kh := Kh) (bF := bF) (unScrW sc) = sc := by
  simp [fgScrW, unScrW, splitL_append]

/-- The label and record part of a complete word (the gate fields dropped). -/
def ungW (w : Fin (K₁ + (K₂ + (Kh + bF))) → ZMod 2) : Fin (K₁ + K₂) → ZMod 2 :=
  Fin.append (splitL w) (splitL (splitR w))

/-- `ungW` inverts `gWord`. -/
theorem ungW_gWord (Qr B : ℕ) (w : Fin (K₁ + K₂) → ZMod 2) :
    ungW (Kh := Kh) (bF := bF) (gWord K₁ K₂ Qr B Kh bF w) = w := by
  rw [ungW, gWord, splitL_append, splitR_append, splitL_gRec]
  exact Fin.append_castAdd_natAdd

end Forget

/-! ### The flagged nodes -/

variable {C : Config} {Kh bF : ℕ}

/-- A flagged level circuit: as `RecursiveCircuit.Node`, on words of `K₁ + (K₂ + (Kh + bF))`
bits. -/
structure NodeF (C : Config) (Kh bF : ℕ) (i : ℕ) where
  R : Type
  W : Type
  fR : Fintype R
  deR : DecidableEq R
  fW : Fintype W
  deW : DecidableEq W
  idx : R ≃ (Fin (dim C i) ⊕ Fin C.L) × W
  z : W
  read : R → Fin (card C i)
  prog : WCirc (Tag C) (C.K₁ + (C.K₂ + (Kh + bF))) R
attribute [instance] NodeF.fR NodeF.deR NodeF.fW NodeF.deW

variable [NeZero C.Q]

/-- The data port of a flagged node. -/
def portF {i : ℕ} (n : NodeF C Kh bF i) : Matrix n.R (Fin (dim C i)) ℂ :=
  basisEmb (childPort n.idx n.z)

omit [NeZero C.Q] in
theorem portF_iso {i : ℕ} (n : NodeF C Kh bF i) : (portF n)ᴴ * portF n = 1 := by
  apply basisEmb_isometry
  intro x y h
  have a := congrArg (fun v => (n.idx v).1) h
  simpa [childPort] using a

/-- **The words of a flagged node**: the complete word `gWord` (gate fields of the record part
appended) of the bank's word at the address read from the register. -/
def valuesF {i : ℕ} (n : NodeF C Kh bF i) (b : Bank C) (X : ArrayAt C i) :
    Tag C → n.R → Fin (C.K₁ + (C.K₂ + (Kh + bF))) → ZMod 2 :=
  fun t y => gWord C.K₁ C.K₂ C.Q (2^C.Bbits) Kh bF (word b i X t (n.read y))

/-- Auxiliary specification `baseF`. -/
def baseF (F : PrepFam (C.K₂ + (Kh + bF)) C.Q (2^C.Bbits)) (cut : ℕ) : NodeF C Kh bF 0 where
  R := TRegF C.d₀ C.L C.K₁ (C.K₂ + (Kh + bF)) C.Q
  W := TWF C.d₀ C.K₁ (C.K₂ + (Kh + bF)) C.Q
  fR := inferInstance
  deR := inferInstance
  fW := inferInstance
  deW := inferInstance
  idx := Equiv.refl _
  z := tw₀F
  read y := Enum.equiv (fgTW y)
  prog := FreeTerminalF.termCF F (FixedTerminal.atten C.d₀ (FixedTerminal.rounds cut))
    (recordTag C 0 0) (recordTag C 0 1) (FixedTerminal.rounds cut)

/-- The registers of a flagged stage. -/
abbrev SRF {i : ℕ} (n : NodeF C Kh bF i) :=
  SRegF (2^C.K) C.L (C.drop (i+1)) C.K₁ (C.K₂ + (Kh + bF)) C.Q (Fin (dim C i)) n.R

/-- The registers of a flagged stage other than the index. -/
abbrev SWF {i : ℕ} (n : NodeF C Kh bF i) :=
  (((Grid (2^C.K) C.L × (Fin (C.L+1) × Fin (dim C i))) × WcTF C.K₁ (C.K₂ + (Kh + bF)) C.Q) ×
    (ScrF C.K₁ (C.K₂ + (Kh + bF)) C.Q × Bool)) × n.R

def splitStageF {i : ℕ} (n : NodeF C Kh bF i) : SRF n ≃ (Fin (dim C (i+1)) ⊕ Fin C.L) × SWF n :=
  (Equiv.prodAssoc _ _ _).trans
    (Equiv.prodCongr (Equiv.sumCongr finSumFinEquiv (Equiv.refl _)) (Equiv.refl _))

/-- The clean value of the non-index registers of a flagged stage. -/
def stageZeroF {i : ℕ} (n : NodeF C Kh bF i) : SWF n :=
  (((tgt₀ (0 : Fin (dim C i)), wc₀F), (scr₀F, false)), childPort n.idx n.z 0)

/-- The flagged stage over the child `n` (tags `recordTag C (i+1)`). -/
def ordinaryF (F : PrepFam (C.K₂ + (Kh + bF)) C.Q (2^C.Bbits)) {i : ℕ} (n : NodeF C Kh bF i) :
    WCirc (Tag C) (C.K₁ + (C.K₂ + (Kh + bF))) (SRF n) :=
  stageCF (M := 2^C.K) (s := C.drop (i+1)) F (codeCol (0 : Fin (dim C i))) (codeRow 0) codePerm
    (recordTag C (i+1)) 0 n.idx n.z n.prog

def inStageF {i : ℕ} (n : NodeF C Kh bF i) : Matrix (SRF n) (Fin (dim C (i+1))) ℂ :=
  basisEmb (childPort (splitStageF n) (stageZeroF n))

/-- One flagged level: the flagged stage with the fresh word buffer of `K₁ + (K₂ + (Kh + bF))`
bits (`RecursiveBuffer.wrap`); the undo gate reads the label and record part of the buffer. -/
def nextF (F : PrepFam (C.K₂ + (Kh + bF)) C.Q (2^C.Bbits)) (length : ℕ → ℕ) {i : ℕ}
    (n : NodeF C Kh bF i) : NodeF C Kh bF (i+1) where
  R := (Fin (C.K₁ + (C.K₂ + (Kh + bF))) → ZMod 2) × SRF n
  W := SWF n × (Fin (C.K₁ + (C.K₂ + (Kh + bF))) → ZMod 2)
  fR := inferInstance
  deR := inferInstance
  fW := inferInstance
  deW := inferInstance
  idx := (Equiv.prodComm _ _).trans
    ((Equiv.prodCongr (splitStageF n) (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _))
  z := (stageZeroF n, 0)
  read y := finProdFinEquiv (Enum.equiv (fgEW y.2.1), n.read y.2.2)
  prog := RecursiveBuffer.wrap (undoTag C (i+1)) (inStageF n)
    (fun w => GateBank.matrix C length i (ungW w)) (ordinaryF F n)

/-- **The flagged randomised recursion.** -/
def buildF (C : Config) [NeZero C.Q] (F : PrepFam (C.K₂ + (Kh + bF)) C.Q (2^C.Bbits))
    (cut : ℕ) (length : ℕ → ℕ) : (i : ℕ) → NodeF C Kh bF i
  | 0 => baseF F cut
  | i+1 => nextF F length (buildF C F cut length i)

/-! ### Queries, unitarity, tags, surjective reading -/

variable (F : PrepFam (C.K₂ + (Kh + bF)) C.Q (2^C.Bbits))

/-- **The query count**: `28 i + 2(2 rounds + 1)`, as for `RecursiveCircuit.build`. -/
theorem queriesF (cut : ℕ) (length : ℕ → ℕ) (i : ℕ) :
    (buildF C F cut length i).prog.queries = 28*i + 2*(2*FixedTerminal.rounds cut + 1) := by
  induction i with
  | zero =>
    change (FreeTerminalF.termCF F _ _ _ _).queries = _
    rw [FreeTerminalF.queries_termCF]
    ring
  | succ i ih =>
    change (RecursiveBuffer.wrap _ _ _ (ordinaryF F _)).queries = _
    rw [RecursiveBuffer.queries, ordinaryF, queries_stageCF, ih]
    ring

theorem inStageF_iso {i : ℕ} (n : NodeF C Kh bF i) : (inStageF n)ᴴ * inStageF n = 1 := by
  apply basisEmb_isometry
  intro x y h
  have a := congrArg (fun v => (splitStageF n v).1) h
  simpa [childPort] using a

theorem isUnitaryF (cut : ℕ) (length : ℕ → ℕ) (i : ℕ) :
    (buildF C F cut length i).prog.IsUnitary := by
  induction i with
  | zero => exact FreeTerminalF.isUnitary_termCF F _ _ _ _
  | succ i ih =>
    exact RecursiveBuffer.unitary _ (inStageF_iso (buildF C F cut length i))
      (fun w => GateBank.unitary length i (ungW w))
      (isUnitary_stageCF F _ _ _ _ _ _ _ ih)

theorem portF_next (length : ℕ → ℕ) {i : ℕ} (n : NodeF C Kh bF i) :
    portF (nextF F length n) =
      RecursiveBuffer.inj (Y := SRF n) (0 : Fin (C.K₁ + (C.K₂ + (Kh + bF))) → ZMod 2) *
        inStageF n := by
  rw [RecursiveBuffer.inj, inStageF, basisEmb_mul_basisEmb]
  rfl

omit [NeZero C.Q] in
theorem tag_record_val {i : ℕ} (hi : i ≤ C.J) (k : Fin 8) :
    (recordTag C i k).1.val = 2*i := by
  simp [recordTag, Nat.mod_eq_of_lt (by omega : 2*i < 2*C.J+1+1)]

omit [NeZero C.Q] in
theorem tag_undo_val {i : ℕ} (hi : i ≤ C.J) : (undoTag C i).1.val = 2*i+1 := by
  simp [undoTag, Nat.mod_eq_of_lt (by omega : 2*i+1 < 2*C.J+1+1)]

/-- Level `i` reads only tags of level at most `i`. -/
theorem rangeTagsF (cut : ℕ) (length : ℕ → ℕ) (i : ℕ) (hi : i ≤ C.J) :
    (buildF C F cut length i).prog.TagsIn (fun t => t.1.val ≤ 2*i+1) := by
  induction i with
  | zero =>
    refine WCirc.tagsIn_mono ?_ (FreeTerminalF.termCF_tagsIn F _ _ _ _)
    rintro t (rfl | rfl) <;> rw [tag_record_val (Nat.zero_le _)] <;> omega
  | succ i ih =>
    apply RecursiveBuffer.tags (P := fun t : Tag C => t.1.val ≤ 2*(i+1)+1)
      (le_of_eq (tag_undo_val hi))
    apply stageCF_tagsIn
    · intro k; rw [tag_record_val hi]; omega
    · exact WCirc.tagsIn_mono (fun t ht => by omega) (ih (by omega))

/-- The address reader of every flagged level is onto (as `RecursiveCircuit.onto`). -/
theorem ontoF (cut : ℕ) (length : ℕ → ℕ) (i : ℕ) :
    Function.Surjective (buildF C F cut length i).read := by
  induction i with
  | zero =>
    intro x
    let r : TReg C.d₀ C.L C.K₁ C.K₂ C.Q := Enum.equiv.symm x
    refine ⟨((r.1, (r.2.1, unScrW r.2.2)) : TRegF C.d₀ C.L C.K₁ (C.K₂ + (Kh + bF)) C.Q), ?_⟩
    change Enum.equiv (fgTW ((r.1, (r.2.1, unScrW r.2.2)) :
      TRegF C.d₀ C.L C.K₁ (C.K₂ + (Kh + bF)) C.Q)) = x
    rw [fgTW, fgScrW_unScrW]
    exact Equiv.apply_symm_apply _ _
  | succ i ih =>
    intro x
    let n := buildF C F cut length i
    let p : Fin (Enum.card (EncReg (2^C.K) C.L (C.drop (i+1)) (Fin (dim C i))
        (WcT C.K₁ C.K₂ C.Q) (Scr C.K₁ C.K₂ C.Q))) × Fin (card C i) := finProdFinEquiv.symm x
    obtain ⟨y, hy⟩ := ih p.2
    let e : EncReg (2^C.K) C.L (C.drop (i+1)) (Fin (dim C i)) (WcT C.K₁ C.K₂ C.Q)
      (Scr C.K₁ C.K₂ C.Q) := Enum.equiv.symm p.1
    let e' : EncReg (2^C.K) C.L (C.drop (i+1)) (Fin (dim C i))
        (WcTF C.K₁ (C.K₂ + (Kh + bF)) C.Q) (ScrF C.K₁ (C.K₂ + (Kh + bF)) C.Q) :=
      (e.1, (((e.2.1.1, (e.2.1.2.1, unScrW e.2.1.2.2)), (unScrW e.2.2.1, e.2.2.2))))
    have he : fgEW e' = e := by
      simp only [e', fgEW, fgScrW_unScrW]
    refine ⟨(0, e', y), ?_⟩
    change finProdFinEquiv (Enum.equiv (fgEW e'), n.read y) = x
    rw [he, hy]
    simp only [e, Equiv.apply_symm_apply]
    exact finProdFinEquiv.apply_symm_apply _

end
end LinearQuerySynthesis.RandomSubcubic.RecursiveCircuitF

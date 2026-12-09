import LinearQuerySynthesis.Consistency.FlaggedBuildF

/-! # Theorem J.1: the block error of the flagged randomised recursion -/

/-!
* `CompleteWords F`: the preparation family reads complete record words (record code, then its gate
  fields); `prepFamE_complete`: the exact-angle family `prepFamE` does.
* `wordF₁_complete`, `wordF₂_complete`, `termWords_complete`, `stageWords_complete`: the flagged
  words are the complete words of the matrix-level words at the register without flags.
* `valuesF_base`, `stageValuesF`, `coreWordF`, `child_tagsF`, `stage_tagsF`;
* **`mixed_stageF`** (one level), **`boundF`** (every level).
-/

namespace LinearQuerySynthesis.RandomSubcubic.RecursiveCircuitF
noncomputable section
open Matrix OracleRecords RecursiveCircuit
open scoped Matrix Matrix.Norms.L2Operator
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000
attribute [local instance] RecursiveCircuit.nzDim RecursiveCircuit.nzD0

/-! ### The flagged words are the complete words -/

section Words

variable {K₁ K₂ Q B Kh bF : ℕ} [NeZero Q] [NeZero B]

/-- **The family reads complete record words**: the record word of a record is its code followed
by the gate fields of the length it encodes (`gRec`), as in `prepFamE`. -/
def CompleteWords (F : PrepFam (K₂ + (Kh + bF)) Q B) : Prop :=
  ∀ ρ, F.cw ρ = gRec K₂ Q B Kh bF (recCode K₂ Q B ρ)

/-- The exact-angle family of the deterministic elementary theorem reads complete words. -/
theorem prepFamE_complete (q K₂ Kh b B : ℕ) [NeZero B]
    (hrec : (2 ^ q + 1) * (2 ^ q + 1) * B ≤ 2 ^ K₂) (hKh : flagH (2 ^ q) < 2 ^ Kh) (hb : 2 ≤ b) :
    CompleteWords (prepFamE q K₂ Kh b B hrec hKh hb) := fun _ => rfl

variable {F : PrepFam (K₂ + (Kh + bF)) Q B}

theorem wordF₁_complete (hF : CompleteWords F) {Tg X : Type*} [Fintype Tg] [DecidableEq Tg]
    [Fintype X] [DecidableEq X] [Enum X]
    (code : Tg → Fin K₁ → ZMod 2) (r : Recs X) (lg : X → Tg) (t : Fin Q) :
    wordF₁ F code r lg t = gWord K₁ K₂ Q B Kh bF (wordR₁ K₁ K₂ Q B code r lg t) := by
  unfold wordF₁ wordR₁
  split_ifs
  · rw [gWord_append, hF]
  · exact gWord_zero.symm

theorem wordF₂_complete (hF : CompleteWords F) {X : Type*} [Fintype X] [DecidableEq X] [Enum X]
    (dec : (Fin K₁ → ZMod 2) → X) (r : Recs X) (lb : Fin K₁ → ZMod 2) :
    wordF₂ F dec r lb = gWord K₁ K₂ Q B Kh bF (wordR₂ K₁ K₂ Q B dec r lb) := by
  unfold wordF₂ wordR₂
  rw [gWord_append, hF]

/-- **The terminal words**: the flagged words at `y` are the complete words of `termWordR` at the
register without flags and gate fields (as `Elem.fgT_words`, for any family with complete
words). -/
theorem termWords_complete (hF : CompleteWords F) {T : Type*} [DecidableEq T] {d L : ℕ} [NeZero d]
    (rt : Fin d ⊕ Fin L → Recs (Fin d ⊕ Unit)) (t₁ t₂ t : T)
    (y : TRegF d L K₁ (K₂ + (Kh + bF)) Q) :
    termWordRF F rt t₁ t₂ t y = gWord K₁ K₂ Q B Kh bF (termWordR B rt t₁ t₂ t (fgTW y)) := by
  unfold termWordRF termWordR
  split_ifs
  · exact wordF₁_complete hF _ _ _ _
  · exact wordF₂_complete hF _ _ _
  · exact gWord_zero.symm

/-- **The stage words**: the flagged words at `y` are the complete words of `stageWordR` at the
encoder registers without flags and gate fields, when the child's words are (as
`Elem.fgS_words`, for any family with complete words and any child register). -/
theorem stageWords_complete (hF : CompleteWords F) {T : Type*} [DecidableEq T] {M L s : ℕ}
    [NeZero M] {κ CW : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ] [Enum κ]
    (tg : Fin 8 → T) (a₀ : κ)
    (rcIn rcOut : (κ ⊕ Fin s) ⊕ Fin L → Grid M L → Recs ((Fin (L + 1) × κ) ⊕ Unit))
    (rr : Grid M L × (Fin (L + 1) × κ) → Recs (TgR L s κ)) (π : Equiv.Perm (κ ⊕ Fin s))
    (GchF : Grid M L → T → CW → Fin (K₁ + (K₂ + (Kh + bF))) → ZMod 2)
    (GchM : Grid M L → T → CW → Fin (K₁ + K₂) → ZMod 2)
    (y : SRegF M L s K₁ (K₂ + (Kh + bF)) Q κ CW)
    (hch : ∀ z t, GchF z t y.2 = gWord K₁ K₂ Q B Kh bF (GchM z t y.2)) (t : T) :
    stageWordRF F tg a₀ rcIn rcOut rr π GchF t y =
      gWord K₁ K₂ Q B Kh bF
        (stageWordR (Q := Q) B tg a₀ rcIn rcOut rr π GchM t (fgEW y.1, y.2)) := by
  unfold stageWordRF stageWordR
  split_ifs
  · exact wordF₁_complete hF _ _ _ _
  · exact wordF₂_complete hF _ _ _
  · exact wordF₁_complete hF _ _ _ _
  · exact wordF₂_complete hF _ _ _
  · exact wordF₁_complete hF _ _ _ _
  · exact wordF₂_complete hF _ _ _
  · rw [gWord_append, gRec_zero]; rfl
  · rw [gWord_append, gRec_zero]; rfl
  · exact hch _ _

end Words

/-! ### One level -/

variable {C : Config} {Kh bF : ℕ} [NeZero C.Q]

theorem valuesF_base {F : PrepFam (C.K₂ + (Kh + bF)) C.Q (2^C.Bbits)} (hF : CompleteWords F)
    (cut : ℕ) (b : Bank C) (X : ArrayAt C 0) (hf : fits X = true) :
    valuesF (baseF F cut) b X = termWordRF (d := C.d₀) (L := C.L) (K₁ := C.K₁) F
      (Exec.termRecsQ C.Q C.prec C.Bbits X.get) (recordTag C 0 0) (recordTag C 0 1) := by
  funext t y
  refine Eq.trans ?_ (termWords_complete (d := C.d₀) (L := C.L) hF
    (Exec.termRecsQ C.Q C.prec C.Bbits X.get) (recordTag C 0 0) (recordTag C 0 1) t y).symm
  exact congrArg (gWord C.K₁ C.K₂ C.Q (2^C.Bbits) Kh bF)
    (congrFun (congrFun (FixedTerminal.base_words b X hf) t) (fgTW y))

/-- The words of a flagged stage: the flagged words of the stage records, the child's complete
words on the phase register. -/
def stageValuesF (F : PrepFam (C.K₂ + (Kh + bF)) C.Q (2^C.Bbits)) {i : ℕ} (n : NodeF C Kh bF i)
    (b : Bank C) (A : ArrayAt C (i+1)) :
    Tag C → SRF n → Fin (C.K₁ + (C.K₂ + (Kh + bF))) → ZMod 2 :=
  let o := out b i A
  stageWordRF F (recordTag C (i+1)) (0 : Fin (dim C i)) o.colIn o.colOut
    (fun t => Exec.rowRecsQ (s := C.drop (i+1)) C.prime C.Q t) o.perm
    (fun z => valuesF n b (child b i A z))

/-- Away from the undo tag, the complete words of level `i+1` at an empty buffer are the flagged
stage words. -/
theorem coreWordF {F : PrepFam (C.K₂ + (Kh + bF)) C.Q (2^C.Bbits)} (hF : CompleteWords F)
    {i : ℕ} (n : NodeF C Kh bF i) (b : Bank C) (length : ℕ → ℕ)
    (X A : ArrayAt C (i+1)) (w : Code C) (hf : fits X = true)
    (hp : choose b i X = some (w,A)) (t : Tag C) (ht : t ≠ undoTag C (i+1)) (y : SRF n) :
    valuesF (nextF F length n) b X t (0,y) = stageValuesF F n b A t y := by
  have h1 : word b (i+1) X t (finProdFinEquiv (Enum.equiv (fgEW y.1), n.read y.2)) =
      stageWordR (Q := C.Q) (2^C.Bbits) (recordTag C (i+1)) (0 : Fin (dim C i))
        (out b i A).colIn (out b i A).colOut
        (fun u => Exec.rowRecsQ (s := C.drop (i+1)) C.prime C.Q u) (out b i A).perm
        (fun z t' y' => word b i (child b i A z) t' (n.read y')) t (fgEW y.1, y.2) := by
    unfold word
    simp only [readWord, reference, hf, ite_true, hp, ht, ite_false]
    exact ProjectedAddress.stageWordN_project _ _ (out b i A, fun z => child b i A z) n.read t
      (fgEW y.1, y.2)
  have h2 := stageWords_complete hF (recordTag C (i+1)) (0 : Fin (dim C i))
    (out b i A).colIn (out b i A).colOut
    (fun u => Exec.rowRecsQ (s := C.drop (i+1)) C.prime C.Q u) (out b i A).perm
    (fun z => valuesF n b (child b i A z)) (fun z t' y' => word b i (child b i A z) t' (n.read y'))
    y (fun z t => rfl) t
  exact (h2.trans (congrArg (gWord C.K₁ C.K₂ C.Q (2^C.Bbits) Kh bF) h1.symm)).symm

omit [NeZero C.Q] in
theorem child_tagsF {i : ℕ} (n : NodeF C Kh bF i) (hi : i+1 ≤ C.J)
    (hh : n.prog.TagsIn (fun t => t.1.val ≤ 2*i+1)) :
    n.prog.TagsIn (fun t => t ∉ Set.range (recordTag C (i+1))) := by
  apply WCirc.tagsIn_mono _ hh
  intro t ht h
  obtain ⟨k, rfl⟩ := h
  rw [tag_record_val hi] at ht
  omega

theorem stage_tagsF (F : PrepFam (C.K₂ + (Kh + bF)) C.Q (2^C.Bbits)) {i : ℕ}
    (n : NodeF C Kh bF i) (hi : i+1 ≤ C.J) (hh : n.prog.TagsIn (fun t => t.1.val ≤ 2*i+1)) :
    (ordinaryF F n).TagsIn (fun t => t ≠ undoTag C (i+1)) := by
  apply stageCF_tagsIn
  · intro k; exact tags_disjoint hi hi k
  · apply WCirc.tagsIn_mono _ hh
    intro t ht h
    subst t
    rw [tag_undo_val hi] at ht
    omega

/-- **One flagged level** (as `RecursiveCircuit.mixed_stage`): the stage bound `stageCF_boundR`
with the executable row records, then the buffer: error `α + 16(4^{-L} + η)`. -/
theorem mixed_stageF {F : PrepFam (C.K₂ + (Kh + bF)) C.Q (2^C.Bbits)} (hF : CompleteWords F)
    {i : ℕ} (n : NodeF C Kh bF i) (b : Bank C) (length : ℕ → ℕ)
    (X A : ArrayAt C (i+1)) (w : Code C) (hf : fits X = true) (hp : choose b i X = some (w,A))
    (U : RecordHistory.Mat C (i+1)) (hU : U ∈ unitaryGroup _ ℂ)
    {α η δ : ℝ} (S : StageBud C i η δ) (hα : 0 ≤ α)
    (hg : StageGood C.prime C.Q (2^C.Bbits) η (GateBank.matrix C length i w * U) (out b i A))
    (hc : n.prog.IsUnitary) (ht : n.prog.TagsIn (fun t => t.1.val ≤ 2*i+1))
    (hi : i+1 ≤ C.J)
    (hch : ∀ z, ‖(portF n)ᴴ * n.prog.evalW (valuesF n b (child b i A z)) * portF n -
      feedback (stageMat (GateBank.matrix C length i w * U) (b.perm i)) (gridPhase C.prime z)‖ ≤ α) :
    ‖(portF (nextF F length n))ᴴ * (nextF F length n).prog.evalW (valuesF (nextF F length n) b X) *
      portF (nextF F length n) - U‖ ≤ α + 16*((1/2:ℝ)^(2*C.L)+η) := by
  let R := GateBank.matrix C length i w
  let M := R * U
  let e : Split C i ≃ Fin (dim C (i+1)) := finSumFinEquiv
  let Mr := M.submatrix e e
  let V := stageMat M (b.perm i)
  have hR := GateBank.unitary (C:=C) length i w
  have hMu : M ∈ unitaryGroup _ ℂ := Submonoid.mul_mem _ hR hU
  have hV : V ∈ unitaryGroup _ ℂ := Submonoid.mul_mem _ (permMat_mem_unitaryGroup _)
    (WCirc.submatrix_equiv_mem_unitaryGroup hMu e)
  obtain ⟨hD, hIn, hOut⟩ := hg
  have hKC : Fintype.card (TgC C.L (Fin (dim C i))) ≤ 2^C.K₁ := by
    simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    calc (C.L+1)*dim C i*2 = 2*(C.L+1)*dim C i := by ring
         _ ≤ _ := S.capacity
  have hKR : Fintype.card (TgR C.L (C.drop (i+1)) (Fin (dim C i))) ≤ 2^C.K₁ := by
    simp only [Fintype.card_sum,Fintype.card_fin]; exact S.row
  have hRows := Exec.rowRecsQ_good (P:=C.prime) (M:=2^C.K) (L:=C.L) (s:=C.drop (i+1))
    (κ:=Fin (dim C i)) (Q:=C.Q) (B:=2^C.Bbits) S.prime S.sP S.LP S.wrap
    (by positivity) S.posδ S.small (q_bound S.posδ hKR S.certQ)
  have hh (z : Grid (2^C.K) C.L) := hch z
  simp only [portF,basisEmb_compress] at hh
  have htg : Function.Injective (recordTag C (i+1)) := fun _ _ h => congrArg Prod.snd h
  have hraw := stageCF_boundR (P:=C.prime) (M:=2^C.K) (Q:=C.Q) (B:=2^C.Bbits) F S.prime S.sP S.LP
    S.wrap S.posL S.size hV hD S.posη hKC hKR (fun x z => (hIn x z).1)
    (fun x z => (hOut x z).1) (fun t => (hRows t).1) (fun x z => (hIn x z).2)
    (fun x z => (hOut x z).2) (fun t => (hRows t).2) htg 0 n.idx n.z hc
    (child_tagsF n hi ht) (fun z => valuesF n b (child b i A z)) hα hh (b.perm i)
  have hvv : permMat (b.perm i)*V = Mr := by
    change permMat _ * (permMat _ * _) = _
    rw [←Matrix.mul_assoc,permMat_mul,mul_inv_cancel,permMat_one,Matrix.one_mul]
    rfl
  rw [hvv] at hraw
  have hm : ‖(inStageF n)ᴴ * (ordinaryF F n).evalW (stageValuesF F n b A) * inStageF n - M‖ ≤
      α+16*((1/2:ℝ)^(2*C.L)+η) := by
    apply le_trans (le_of_eq ?_) ((norm_submatrix_le _ e.symm.injective e.symm.injective).trans hraw)
    congr 1
    rw [inStageF,basisEmb_compress,portInF,withZero_basisEmb,basisEmb_compress]
    ext a a'
    simp only [Matrix.of_apply,Matrix.sub_apply,Matrix.submatrix_apply,Mr,Equiv.apply_symm_apply]
    rfl
  have hword := WCirc.evalW_congr (stage_tagsF F n hi ht)
    (fun t ht => funext (fun y => coreWordF hF n b length X A w hf hp t ht y))
  have hget (y) : valuesF (nextF F length n) b X (undoTag C (i+1)) y =
      gWord C.K₁ C.K₂ C.Q (2^C.Bbits) Kh bF w := by
    show gWord C.K₁ C.K₂ C.Q (2^C.Bbits) Kh bF (word b (i+1) X (undoTag C (i+1)) _) = _
    rw [word_undo b X A w hf hp]
  have hb := RecursiveBuffer.block (undoTag C (i+1)) (inStageF_iso n)
    (fun w' => GateBank.matrix C length i (ungW w')) (ordinaryF F n)
    (valuesF (nextF F length n) b X) _ hget
  have he : (portF (nextF F length n))ᴴ *
      (nextF F length n).prog.evalW (valuesF (nextF F length n) b X) *
      portF (nextF F length n) = (GateBank.matrix C length i w)ᴴ *
        ((inStageF n)ᴴ * (ordinaryF F n).evalW (stageValuesF F n b A) * inStageF n) := by
    rw [portF_next]
    rw [hword] at hb
    simp only [ungW_gWord] at hb
    exact hb
  rw [he, ←norm_unitary_mul hR,Matrix.mul_sub,←Matrix.mul_assoc]
  have hOne : GateBank.matrix C length i w * (GateBank.matrix C length i w)ᴴ = 1 :=
    by simpa [star_eq_conjTranspose] using hR.2
  rw [hOne,Matrix.one_mul]
  exact hm

/-! ### Every level -/

/--
 **The block error of the flagged randomised recursion**: under the success event
`localGood` and the public budgets `Public` of `RecursiveCircuit.bound`, level `i` of `buildF`,
evaluated with the complete words `valuesF` (the words queried by `ElemJ1.fastBitE`), has
compressed block within `err C cut ν η i` of the target: the same error as the unflagged circuit.
The preparation family is any family reading complete record words (`prepFamE` does).
-/
theorem boundF {F : PrepFam (C.K₂ + (Kh + bF)) C.Q (2^C.Bbits)} (hF : CompleteWords F)
    (length : ℕ → ℕ) (b : Bank C) (cut : ℕ) {ν η δ : ℝ} (P : Public C cut ν η δ)
    (i : ℕ) (hi : i≤C.J) (X : ArrayAt C i) (U : RecordHistory.Mat C i)
    (hU : U∈unitaryGroup _ ℂ) (good : localGood length b η ν i X U) :
    let n := buildF C F cut length i
    ‖(portF n)ᴴ * n.prog.evalW (valuesF n b X) * portF n - U‖ ≤ err C cut ν η i := by
  induction i with
  | zero =>
    obtain ⟨hf,hr⟩ := good
    have ht : recordTag C 0 0 ≠ recordTag C 0 1 :=
      fun h => (by decide : (0 : Fin 8) ≠ 1) (congrArg Prod.snd h)
    have h := FreeTerminalF.termCF_cutoff (L := C.L) (K₁ := C.K₁) F cut P.small hU P.label
      (fun j => (hr j).1) P.nu (fun j => (hr j).2) ht
    have hh := h.2.2.2
    simp only [buildF,err,Nat.cast_zero,zero_mul,add_zero]
    rw [valuesF_base hF cut b X hf]
    exact hh
  | succ i ih =>
    obtain ⟨hf,w,A,hp,sg,all⟩ := good
    have hv : stageMat (GateBank.matrix C length i w * U) (b.perm i) ∈ unitaryGroup _ ℂ :=
      Submonoid.mul_mem _ (permMat_mem_unitaryGroup _)
        (WCirc.submatrix_equiv_mem_unitaryGroup
          (Submonoid.mul_mem _ (GateBank.unitary length i w) hU) finSumFinEquiv)
    have hch (z : Grid (2^C.K) C.L) := ih (by omega) _ _
      (feedback_mem_unitaryGroup hv (gridPhase_mem_unitaryGroup C.prime z) sg.1 (by norm_num))
      (all z)
    have h0 : 0 ≤ ampLip (FixedTerminal.rounds cut) := Finset.sum_nonneg fun _ _ => by positivity
    have en : 0 ≤ err C cut ν η i := by
      unfold err
      exact add_nonneg (mul_nonneg h0 P.nu) (mul_nonneg (by positivity)
        (mul_nonneg (by norm_num) (add_nonneg (by positivity) P.eta)))
    have y := mixed_stageF hF (buildF C F cut length i) b length X A w hf hp U hU (P.stage i hi)
      en sg (isUnitaryF F cut length i) (rangeTagsF F cut length i (by omega)) hi hch
    have er : err C cut ν η (i+1) = err C cut ν η i + 16*((1/2:ℝ)^(2*C.L)+η) := by
      unfold err; push_cast; ring
    rw [er]; exact y

/-- `boundF` in entry form (the form used by `Elem.LevelSpecEG`). -/
theorem boundF_entries {F : PrepFam (C.K₂ + (Kh + bF)) C.Q (2^C.Bbits)} (hF : CompleteWords F)
    (length : ℕ → ℕ) (b : Bank C) (cut : ℕ) {ν η δ : ℝ} (P : Public C cut ν η δ)
    (i : ℕ) (hi : i≤C.J) (X : ArrayAt C i) (U : RecordHistory.Mat C i)
    (hU : U∈unitaryGroup _ ℂ) (good : localGood length b η ν i X U) :
    ‖(Matrix.of fun a a' => (buildF C F cut length i).prog.evalW
        (valuesF (buildF C F cut length i) b X)
        (childPort (buildF C F cut length i).idx (buildF C F cut length i).z a)
        (childPort (buildF C F cut length i).idx (buildF C F cut length i).z a')) - U‖ ≤
      err C cut ν η i := by
  have h := boundF hF length b cut P i hi X U hU good
  simp only [portF, basisEmb_compress] at h
  exact h

/-- **The oracle of the flagged circuit**: the Boolean function `ElemJ1.fastBitE` (whose body is
the left side) is the raw oracle of the complete words `gWord (word b J X t v)` that `valuesF`
reads at the top level; the fast bilinear evaluator gives the reference words (as
`OracleRecords.fastBit_eq`). -/
theorem fastBitE_words {k r : ℕ} (S : Bilinear.Scheme k r) (hS : Bilinear.BaseIdentity S)
    (hk : 1 < k) (b : Bank C) (X : ArrayAt C C.J) :
    oracleN (2*C.J+1) (C.K₁ + (C.K₂ + (Kh + bF))) (dim C C.J) (card C C.J) (fun t v =>
      gWord C.K₁ C.K₂ C.Q (2^C.Bbits) Kh bF
        (readWord b (engine b (ExactQArr.fastKernel S hk)) C.J X t v)) =
    oracleN (2*C.J+1) (C.K₁ + (C.K₂ + (Kh + bF))) (dim C C.J) (card C C.J) (fun t v =>
      gWord C.K₁ C.K₂ C.Q (2^C.Bbits) Kh bF (word b C.J X t v)) := by
  rw [ExactQArr.kernel_eq S hS hk, engine_ref]
  rfl

end
end LinearQuerySynthesis.RandomSubcubic.RecursiveCircuitF

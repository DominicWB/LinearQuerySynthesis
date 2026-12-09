import LinearQuerySynthesis.RandomSubcubic.RecursiveCircuit
/-! Error induction for the *constructed* recursively corrected circuit. The
premises are local validity and accuracy of the classical preparation records;
no compressed-block estimate of the parent circuit is a premise. -/
namespace LinearQuerySynthesis.RandomSubcubic.RecursiveCircuit
noncomputable section
open Matrix OracleRecords
open scoped Matrix Matrix.Norms.L2Operator
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000
variable {C : Config} [NeZero C.Q]
attribute [local instance] nzDim nzD0

def out (b : Bank C) (i : ℕ) (A : ArrayAt C (i+1)) : StageOut (2^C.K) C.L (dim C i) (C.drop (i+1)) :=
  Exec.qOut C.Q C.prec C.Bbits C.rowBits C.zBits C.K C.prime (pre (C:=C) (i:=i) A) (b.perm i)

def localGood (length : ℕ → ℕ) (b : Bank C) (η ν : ℝ) :
    (i : ℕ) → ArrayAt C i → RecordHistory.Mat C i → Prop
  | 0, X, U => fits X=true ∧ TermGood (L:=C.L) C.Q (2^C.Bbits) ν C.d₀ U
      (Exec.termRecsQ C.Q C.prec C.Bbits X.get)
  | i+1, X, U => fits X=true ∧ ∃ w A, choose b i X=some (w,A) ∧
      StageGood C.prime C.Q (2^C.Bbits) η (GateBank.matrix C length i w * U) (out b i A) ∧
      ∀ z, localGood length b η ν i (child b i A z)
        (feedback (stageMat (GateBank.matrix C length i w * U) (b.perm i)) (gridPhase C.prime z))

structure StageBud (C : Config) (i : ℕ) (η δ : ℝ) : Prop where
  prime : C.prime.Prime
  sP : C.drop (i+1)<C.prime
  LP : C.L<C.prime
  wrap : C.L*(C.prime-1)<2^C.K
  posL : 1≤C.L
  size : 2*C.L<2^C.K
  posη : 0<η
  capacity : 2*(C.L+1)*dim C i≤2^C.K₁
  row : dim C i+C.drop (i+1)+C.L≤2^C.K₁
  record : (C.Q+1)*(C.Q+1)*2^C.Bbits≤2^C.K₂
  posδ : 0<δ
  small : δ≤η/8
  certQ : 8*(2^C.K₁:ℝ)/δ^2≤C.Q

omit [NeZero C.Q] in
private theorem tag_record_eq {i : ℕ} (hi : i≤C.J) (k : Fin 8) :
    (recordTag C i k).1.val=2*i := by simp [recordTag,Nat.mod_eq_of_lt (by omega : 2*i<2*C.J+1+1)]
omit [NeZero C.Q] in
private theorem tag_undo_eq {i : ℕ} (hi : i≤C.J) :
    (undoTag C i).1.val=2*i+1 := by
  simp [undoTag,Nat.mod_eq_of_lt (by omega : 2*i+1<2*C.J+1+1)]

private theorem amp_tags {T : Type} [DecidableEq T] {k d L K₁ K₂ Q B : ℕ} [NeZero d] [NeZero Q] [NeZero B]
    {a : ℝ} {x y : T} {P : T → Prop} (hx : P x) (hy : P y) :
    (FixedTerminal.amplify (d:=d) (L:=L) (K₁:=K₁) (K₂:=K₂) (Q:=Q) B a x y k).TagsIn P := by
  have hh : (FixedTerminal.unamp (att:=a) (d:=d) (L:=L) (K₁:=K₁) (K₂:=K₂) (Q:=Q) B x y).TagsIn P :=
    ⟨WCirc.tagsIn_lift _ (stdPrep_tagsIn' B codeT hx hy),trivial,trivial,trivial⟩
  induction k with
  | zero => exact hh
  | succ k ih => exact ⟨ih,trivial,WCirc.tagsIn_adj hh,trivial,hh⟩

theorem rangeTags (C : Config) [NeZero C.Q] (cut : ℕ) (length : ℕ → ℕ) (i : ℕ) (hi : i≤C.J) :
    (build C cut length i).prog.TagsIn (fun t => t.1.val ≤ 2*i+1) := by
  induction i with
  | zero =>
    simp only [build,base]
    apply amp_tags <;> rw [tag_record_eq (Nat.zero_le _)] <;> omega
  | succ i ih =>
    simp only [build,next]
    apply RecursiveBuffer.tags (P:=fun t : Tag C => t.1.val≤2*(i+1)+1) (le_of_eq (tag_undo_eq hi))
    apply stageC_tagsIn
    · intro k; rw [tag_record_eq hi]; omega
    · exact WCirc.tagsIn_mono (fun t ht => by omega) (ih (by omega))

private theorem stage_tags {i : ℕ} (b : Node C i) (hi : i+1≤C.J)
    (hh : b.prog.TagsIn (fun t => t.1.val≤2*i+1)) :
    (ordinary b).TagsIn (fun t => t ≠ undoTag C (i+1)) := by
  apply stageC_tagsIn
  · intro k; exact tags_disjoint hi hi k
  · apply WCirc.tagsIn_mono _ hh
    intro t ht h
    subst t; rw [tag_undo_eq hi] at ht; omega

omit [NeZero C.Q] in
private theorem child_tags {i : ℕ} (b : Node C i) (hi : i+1≤C.J)
    (hh : b.prog.TagsIn (fun t => t.1.val≤2*i+1)) :
    b.prog.TagsIn (fun t => t ∉ Set.range (recordTag C (i+1))) := by
  apply WCirc.tagsIn_mono _ hh
  intro t ht h
  obtain ⟨k,rfl⟩ := h; rw [tag_record_eq hi] at ht; omega

def stageValues {i : ℕ} (n : Node C i) (b : Bank C) (A : ArrayAt C (i+1)) : Tag C → SR n → Code C :=
  let o := out b i A
  stageWordR (Q:=C.Q) (2^C.Bbits) (recordTag C (i+1)) (0:Fin (dim C i))
    o.colIn o.colOut (fun t => Exec.rowRecsQ (s:=C.drop (i+1)) C.prime C.Q t)
    o.perm (fun z => values n b (child b i A z))

private theorem coreWord {i : ℕ} (n : Node C i) (b : Bank C) (length : ℕ → ℕ)
    (X A : ArrayAt C (i+1)) (w : Code C) (hf : fits X=true)
    (hp : choose b i X=some (w,A)) (t : Tag C) (ht : t ≠ undoTag C (i+1)) (y : SR n) :
    values (next length n) b X t (0,y) = stageValues n b A t y := by
  unfold values word
  simp only [readWord,reference,hf,ite_true,hp,ht,ite_false]
  exact ProjectedAddress.stageWordN_project _ _ (out b i A,fun z => child b i A z) n.read t y

theorem mixed_stage {i : ℕ} (n : Node C i) (b : Bank C) (length : ℕ → ℕ)
    (X A : ArrayAt C (i+1)) (w : Code C) (hf : fits X=true) (hp : choose b i X=some (w,A))
    (U : RecordHistory.Mat C (i+1)) (hU : U ∈ unitaryGroup _ ℂ)
    {α η δ : ℝ} (S : StageBud C i η δ) (hα : 0≤α)
    (hg : StageGood C.prime C.Q (2^C.Bbits) η (GateBank.matrix C length i w * U) (out b i A))
    (hc : n.prog.IsUnitary) (ht : n.prog.TagsIn (fun t => t.1.val≤2*i+1))
    (hi : i+1≤C.J)
    (hch : ∀ z, ‖(port n)ᴴ * n.prog.evalW (values n b (child b i A z)) * port n -
      feedback (stageMat (GateBank.matrix C length i w * U) (b.perm i)) (gridPhase C.prime z)‖ ≤ α) :
    ‖(port (next length n))ᴴ * (next length n).prog.evalW (values (next length n) b X) *
      port (next length n) - U‖ ≤ α+16*((1/2:ℝ)^(2*C.L)+η) := by
  let R := GateBank.matrix C length i w
  let M := R * U
  let o := out b i A
  let e : Split C i ≃ Fin (dim C (i+1)) := finSumFinEquiv
  let Mr := M.submatrix e e
  let V := stageMat M (b.perm i)
  have hR := GateBank.unitary (C:=C) length i w
  have hMu : M ∈ unitaryGroup _ ℂ := Submonoid.mul_mem _ hR hU
  have hV : V ∈ unitaryGroup _ ℂ := Submonoid.mul_mem _ (permMat_mem_unitaryGroup _) (WCirc.submatrix_equiv_mem_unitaryGroup hMu e)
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
  simp only [port,basisEmb_compress] at hh
  have htg : Function.Injective (recordTag C (i+1)) := fun _ _ h => congrArg Prod.snd h
  have hraw := stageC_boundR (P:=C.prime) (M:=2^C.K) (Q:=C.Q) (B:=2^C.Bbits) S.prime S.sP S.LP S.wrap
    S.posL S.size hV hD S.posη hKC hKR S.record (fun x z => (hIn x z).1)
    (fun x z => (hOut x z).1) (fun t => (hRows t).1) (fun x z => (hIn x z).2)
    (fun x z => (hOut x z).2) (fun t => (hRows t).2) htg 0 n.idx n.z hc
    (child_tags n hi ht) (fun z => values n b (child b i A z)) hα hh (b.perm i)
  have hvv : permMat (b.perm i)*V = Mr := by
    change permMat _ * (permMat _ * _) = _
    rw [←Matrix.mul_assoc,permMat_mul,mul_inv_cancel,permMat_one,Matrix.one_mul]
    rfl
  rw [hvv] at hraw
  have hm : ‖(inStage n)ᴴ * (ordinary n).evalW (stageValues n b A) * inStage n - M‖ ≤ α+16*((1/2:ℝ)^(2*C.L)+η) := by
    apply le_trans (le_of_eq ?_) ((norm_submatrix_le _ e.symm.injective e.symm.injective).trans hraw)
    congr 1
    rw [inStage,basisEmb_compress,portIn,withZero_basisEmb,basisEmb_compress]
    ext a a'
    simp only [Matrix.of_apply,Matrix.sub_apply,Matrix.submatrix_apply,Mr,Equiv.apply_symm_apply]
    rfl
  have hword := WCirc.evalW_congr (stage_tags n hi ht) (fun t ht => funext (fun y => coreWord n b length X A w hf hp t ht y))
  have hget (y) : values (next length n) b X (undoTag C (i+1)) y = w :=
    word_undo b X A w hf hp _
  have hb := RecursiveBuffer.block (undoTag C (i+1)) (inStage_iso n)
    (GateBank.matrix C length i) (ordinary n) (values (next length n) b X) w hget
  have he : (port (next length n))ᴴ * (next length n).prog.evalW (values (next length n) b X) *
      port (next length n) = (GateBank.matrix C length i w)ᴴ *
        ((inStage n)ᴴ * (ordinary n).evalW (stageValues n b A) * inStage n) := by
    rw [port_next]; rw [hword] at hb; exact hb
  rw [he, ←norm_unitary_mul hR,Matrix.mul_sub,←Matrix.mul_assoc]
  have hOne : GateBank.matrix C length i w * (GateBank.matrix C length i w)ᴴ = 1 :=
    by simpa [star_eq_conjTranspose] using hR.2
  rw [hOne,Matrix.one_mul]
  exact hm

end
end LinearQuerySynthesis.RandomSubcubic.RecursiveCircuit

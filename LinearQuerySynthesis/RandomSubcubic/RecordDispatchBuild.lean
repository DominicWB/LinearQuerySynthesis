import LinearQuerySynthesis.RandomSubcubic.RecordDispatchSetup

/-! A counted one-level driver. Given the already built numerical/record
body and public field widths, generate the remaining control gates, output
identifiers and complete list. No complete phase/tag table is emitted. -/
namespace LinearQuerySynthesis.RandomSubcubic.RecordDispatchEmit
open SLC Exec Gen OracleRecords WiredProduct WiredChain WiredChainEmit RecordDispatchStage RecordDispatchGates
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 8192

def after (n i W K : ℕ) (B : Body) : Cnt Step := do
  let s ← lenC B.code
  let b ← addN n s
  let tags ← publicTags i W b
  let Q : Inputs := ⟨B.active,tags.u,tags.r,B.childOK,B.winner,B.payload,B.child⟩
  let out ← suffixC tags.next K Q
  let t ← prependC tags.gs out.code
  let gs ← prependC B.code t
  pure {out with code:=gs}

theorem after_spec {C : Config} [NeZero C.Q] (B : Body) (es : ℕ→ℕ) (i : ℕ) (hi : i<C.J)
    (ok : Body.Layout C es i B) {Z : ℕ} :
    let n := width C es (i+1)
    let W := AssembledBit.W C
    let K := AssembledBit.K C
    n+B.code.length+4*W+8*(2*(i+1)+1)+6*K+24<2^Z →
    let G := after n i W K B
    G.val=B.step C es i ∧
    G.cost≤(B.code.length+24*W+7*K+25)*cB Z+B.code.length+12*W+3*K+26 := by
  intro n W K fit
  let b := B.base C es i
  let t := B.tests C es i
  let Q := B.port C es i
  have bq : n+B.code.length=b := rfl
  have H := publicTags_spec C i b es hi (Z:=Z) (by dsimp [b,Body.base];change _+B.code.length+4*W+8*(2*(i+1)+1)+12<_;omega)
  let demo : WiredChainOracle.State C (i+1) := (QArr.ofMat 0,recordTag C (i+1) 0,0)
  obtain ⟨_,hsz,hu,hr,_,_⟩ := B.decoded es i demo
  change t.length≤4*W+2 at hsz
  have extb : b≤b+t.length := Nat.le_add_right ..
  have ps : Fits (b+t.length) (width C es i) K Q :=
    ⟨ok.active.trans_le extb,hu,hr,ok.live.trans_le extb,ok.winner.mono extb,ok.payload.mono extb,
      ok.child.mono extb,ok.nw,ok.np,ok.nc⟩
  obtain ⟨sv,sc⟩ := suffix_spec Q ps (Z:=Z) (by omega)
  have hc : (lenC B.code).cost≤B.code.length*cB Z := lenC_cost_le (by omega : B.code.length<2^Z)
  have bc := cN_le_cB (by omega : n<2^Z) (by omega : B.code.length<2^Z)
  obtain ⟨tv,tc⟩ := H
  change (publicTags i W b).val=⟨t,b+t.length,Q.record,Q.undo⟩ at tv
  change (publicTags i W b).cost≤(24*W+15)*cB Z+8*W+6 at tc
  constructor
  · simp only [after,val_bind,lenC_val,addN_val,bq,tv,val_pure]
    change (⟨(prependC B.code (prependC t (suffixC (b+t.length) K Q).val.code).val).val,
      (suffixC (b+t.length) K Q).val.flag,(suffixC (b+t.length) K Q).val.answer,
      (suffixC (b+t.length) K Q).val.child⟩ : Step)=_
    rw [sv,(prepend_spec ..).1,(prepend_spec ..).1]
    have h : n+(B.code++t).length=b+t.length := by rw [List.length_append,←Nat.add_assoc,bq]
    change (⟨_,_,_,_⟩ : Step)=RecordDispatchLocal.composed n K (B.code++t) Q
    unfold RecordDispatchLocal.composed
    rw [h]
    simp only [List.append_assoc]
  · simp only [after,cost_bind,lenC_val,addN_val,bq,tv,addN_cost,cost_pure,Nat.add_zero]
    change (lenC B.code).cost+(cN n B.code.length+((publicTags i W b).cost+
      ((suffixC (b+t.length) K Q).cost+((prependC t _).cost+(prependC B.code _).cost))))≤_
    rw [(prepend_spec ..).2,(prepend_spec ..).2]
    simp only [Nat.add_mul,Nat.mul_assoc] at tc sc ⊢
    rw [show K*(7*cB Z)=7*(K*cB Z) by ring] at sc
    omega
end LinearQuerySynthesis.RandomSubcubic.RecordDispatchEmit

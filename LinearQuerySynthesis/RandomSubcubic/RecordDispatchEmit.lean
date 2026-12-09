import LinearQuerySynthesis.RandomSubcubic.RecordDispatchTags
import LinearQuerySynthesis.RandomSubcubic.WiredChainEmit

/-! Count the gate-list generation for the tag comparisons. The emitter
walks the live word once after obtaining its length; low comparison gates
are consed onto a continuation, so no growing prefix is recopied. -/
namespace LinearQuerySynthesis.RandomSubcubic.RecordDispatchEmit
open SLC Gen Exec WiredProduct RecordDispatchTags
set_option maxHeartbeats 500000

def emit (b : ℕ) : ℕ → List ℕ → ℕ → List Gt → Cnt (List Gt)
  | _,[],c,tail => do
    let a ← eqN c 0
    ⟨.const (if a then 1 else 0)::tail,2⟩
  | m,j::js,c,tail => do
    let l ← subN m 1
    let s ← mulN 2 l
    let s' ← addN s 1
    let k ← addN b s'
    let p ← subN k 1
    let hi ← divN c 2
    let lo ← modN c 2
    let one ← eqN lo 1
    let tail' ← (⟨Gt.not j::Gt.and p (if one then j else k)::tail,3⟩ : Cnt _)
    emit b l js hi tail'

theorem value (b : ℕ) (ps : List ℕ) (c : ℕ) (tail : List Gt) :
    (emit b ps.length ps c tail).val = test b ps c++tail := by
  induction ps generalizing c tail with
  | nil => simp [emit,test]
  | cons j js ih => simp [emit,test,ih,RecordDispatchTags.length,List.append_assoc]

theorem charge {Z b c : ℕ} (ps : List ℕ) (tail : List Gt) (hc : c<2^Z) (hz : 2<2^Z)
    (hb : b+2*ps.length+1<2^Z) :
    (emit b ps.length ps c tail).cost≤ps.length*(8*cB Z+3)+cB Z+2 := by
  induction ps generalizing tail c with
  | nil =>
    simp only [emit,cost_bind,eqN_cost,List.length_nil,Nat.zero_mul,Nat.zero_add]
    exact Nat.add_le_add_right (cN_le_cB hc (by omega)) _
  | cons j js ih =>
    rw [List.length_cons] at hb ⊢
    have b1 : b+2*js.length+1<2^Z := by omega
    have a₁ := cN_le_cB (by omega : js.length+1<2^Z) (by omega : 1<2^Z)
    have a₂ := cN_le_cB hz (by omega : js.length<2^Z)
    have a₃ := cN_le_cB (by omega : 2*js.length<2^Z) (by omega : 1<2^Z)
    have a₄ := cN_le_cB (by omega : b<2^Z) (by omega : 2*js.length+1<2^Z)
    have a₅ := cN_le_cB (by omega : b+(2*js.length+1)<2^Z) (by omega : 1<2^Z)
    have a₆ := cN_le_cB hc hz
    have a₈ := cN_le_cB (by omega : c%2<2^Z) (by omega : 1<2^Z)
    let tail' := .not j :: Gt.and (b+(2*js.length+1)-1)
      (if c%2=1 then j else b+(2*js.length+1)) :: tail
    have h := ih tail' (c:=c/2) (by omega) b1
    simp only [emit,cost_bind,subN_val,mulN_val,addN_val,divN_val,modN_val,eqN_val,
      subN_cost,mulN_cost,addN_cost,divN_cost,modN_cost,eqN_cost,
      Nat.add_sub_cancel,decide_eq_true_eq]
    rw [Nat.succ_mul js.length]
    dsimp only [tail'] at h
    omega

def standalone (b : ℕ) (ps : List ℕ) (c : ℕ) : Cnt (List Gt) := do
  let m ← lenC ps
  emit b m ps c []

theorem standalone_spec {Z b c : ℕ} (ps : List ℕ) (hc : c<2^Z) (hz : 2<2^Z)
    (hb : b+2*ps.length+1<2^Z) :
    (standalone b ps c).val=test b ps c ∧
    (standalone b ps c).cost≤ps.length*(9*cB Z+3)+cB Z+2 := by
  have v := value b ps c []
  have h := charge ps [] hc hz hb
  have k := lenC_cost_le (l:=ps) (show ps.length<2^Z by omega)
  simp only [standalone,val_bind,cost_bind,lenC_val,v,List.append_nil]
  constructor
  · trivial
  · calc
      _ ≤ ps.length*cB Z + (ps.length*(8*cB Z+3)+cB Z+2) := Nat.add_le_add k h
      _ = _ := by ring

end LinearQuerySynthesis.RandomSubcubic.RecordDispatchEmit

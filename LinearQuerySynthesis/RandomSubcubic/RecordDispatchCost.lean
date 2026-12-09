import LinearQuerySynthesis.RandomSubcubic.RecordDispatchEmit
import LinearQuerySynthesis.RandomSubcubic.RecordDispatchStage

/-! Count every generated selector wire and mux wire in the guarded current
record/undo/zero dispatcher. Child IDs and the two payloads are live inputs. -/
namespace LinearQuerySynthesis.RandomSubcubic.RecordDispatchEmit
open SLC Gen Exec WiredProduct WiredChain WiredChainEmit WiredChoiceEmit RecordDispatchGates
set_option maxHeartbeats 550000

def suffixC (b K : ℕ) (P : Inputs) : Cnt Step := do
  let p1 ← addN b 1
  let p2 ← addN b 2
  let p3 ← addN b 3
  let p4 ← addN b 4
  let p5 ← addN b 5
  let p6 ← addN b 6
  let p7 ← addN b 7
  let p8 ← addN b 8
  let p9 ← addN b 9
  let start ← (⟨[Gt.and P.active P.undo,.and P.active P.record,.not P.undo,.not P.record,
    .and p2 p3,.and P.active p4,.and p5 P.childOK,.not p6,.const 0],9⟩ : Cnt (List Gt))
  let fb ← repC K p8
  let a ← mux p1 p9 P.payload fb
  let d ← mux b a.next P.winner a.out
  let tail ← prependC a.gs d.gs
  let body ← prependC start tail
  pure ⟨body,p7,d.out,P.child⟩

theorem suffix_spec {Z b K m : ℕ} (P : Inputs) (h : Fits b m K P)
    (cap : b+9+6*K<2^Z) :
    (suffixC b K P).val=suffix b K P ∧
      (suffixC b K P).cost≤(9+K*7)*cB Z+18+3*K := by
  let fb := List.replicate K (b+8)
  let a := mux (b+1) (b+9) P.payload fb
  have lp : P.payload.length=fb.length := h.payload_len.trans (List.length_replicate ..).symm
  have av := mux_val (b+1) (b+9) _ _ lp
  change a.val=_ at av
  have next : a.val.next=b+9+3*K := by rw [av,h.payload_len]
  have ao : a.val.out.length=K := by rw [av]; exact (Refined.XC.muxOut_length _ _ _ lp).trans h.payload_len
  have ag : a.val.gs.length=3*K := by rw [av]; exact (muxW_length _ _ _ _ lp).trans (by rw [h.payload_len])
  let d := mux b a.val.next P.winner a.val.out
  have lw : P.winner.length=a.val.out.length := h.winner_len.trans ao.symm
  have dv := mux_val b a.val.next P.winner a.val.out lw
  change d.val=_ at dv
  have f : (flags b P).length=9 := rfl
  let hZ : 3<2^Z := by omega
  have c0 := mux_cost hZ (b+1) (b+9) P.payload fb lp (by rw [h.payload_len];omega)
  change a.cost≤_ at c0
  have c1 := mux_cost hZ b a.val.next P.winner a.val.out lw (by rw [next,h.winner_len];omega)
  change d.cost≤_ at c1
  rw [h.payload_len] at c0
  rw [h.winner_len] at c1
  have add (i : ℕ) (hi : i≤9) := cN_le_cB (by omega : b<2^Z) (by omega : i<2^Z)
  have cK := Nat.mul_le_mul_left K (cN_le_cB (by omega : K<2^Z) (by omega : 1<2^Z))
  constructor
  · simp only [suffixC,val_bind,addN_val,repC_val,val_pure]
    change (⟨(prependC (flags b P) (prependC a.val.gs d.val.gs).val).val,b+7,d.val.out,P.child⟩ : Step)=_
    rw [(prepend_spec ..).1,(prepend_spec ..).1,dv,av]
    unfold suffix plan CS
    simp only [SelectArray.select,SelectArray.extend,SelectArray.gates,
      List.reverse_cons,List.reverse_nil,List.flatten_append,List.flatten_cons,List.flatten_nil,List.nil_append,
      List.append_nil,h.payload_len,h.winner_len]
    rfl
  · simp only [suffixC,cost_bind,addN_val,addN_cost,repC_val,cost_pure,Nat.add_zero]
    change cN b 1+(cN b 2+(cN b 3+(cN b 4+(cN b 5+(cN b 6+(cN b 7+(cN b 8+(cN b 9+
      (9+(K*cN K 1+(a.cost+(d.cost+((prependC a.val.gs d.val.gs).cost+
      (prependC (flags b P) (prependC a.val.gs d.val.gs).val).cost)))))))))))))≤_
    rw [(prepend_spec ..).2,(prepend_spec ..).2,ag,f]
    have h1 := add 1 (by decide);have h2 := add 2 (by decide);have h3 := add 3 (by decide)
    have h4 := add 4 (by decide);have h5 := add 5 (by decide);have h6 := add 6 (by decide)
    have h7 := add 7 (by decide);have h8 := add 8 (by decide);have h9 := add 9 (by decide)
    simp only [Nat.add_mul,Nat.mul_assoc,Nat.mul_left_comm K 7]
    rw [show K*(3*cB Z)=3*(K*cB Z) by ring] at c0 c1
    omega

end LinearQuerySynthesis.RandomSubcubic.RecordDispatchEmit

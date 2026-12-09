import LinearQuerySynthesis.RandomSubcubic.RecordTerminalPayload
import LinearQuerySynthesis.RandomSubcubic.RecordWordPerm

/-! Numbered wires for every floor/phase record. The generator installs
exactly d+1 fixed-size arithmetic modules; lookup flags, offsets and label
registers do not affect that list. -/
namespace LinearQuerySynthesis.RandomSubcubic.RecordTerminalBatch
open SLC Exec TermS WiredProduct ComplexWireChain WiredTerminal RecordTerminalPayload
set_option maxHeartbeats 1000000

def flat (W n : ℕ) (P : ℕ → List ℕ) : List ℕ := List.ofFn (fun j : Fin (n*W) => (P (j.val/W)).getD (j.val%W) 0)

theorem pin_spec {W n base : ℕ} (hw : 0<W) (v : ℕ → ℤ) (x : Mem) (P : ℕ → List ℕ)
    (C : ∀ i<n,Holds x (P i) W (v i) ∧ Below base (P i)) :
    Below base (flat W n P) ∧ input x (flat W n P)=inBits W n v := by
  have val (j : Fin (n*W)) :
      (P (j.val/W)).getD (j.val%W) 0<base ∧
      x ((P (j.val/W)).getD (j.val%W) 0)=digit W (v (j.val/W)) (j.val%W) := by
    obtain ⟨h,b⟩ := C (j.val/W) ((Nat.div_lt_iff_lt_mul hw).mpr j.isLt)
    have ix := Nat.mod_lt j.val hw
    refine ⟨b _ ?_,word_digit h _ ix⟩
    rw [List.getD_eq_getElem _ _ (h.1.symm ▸ ix)]; exact List.getElem_mem ..
  refine ⟨?_,?_⟩
  · intro j hj;obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hj;exact (val i).1
  · funext j
    by_cases h:j<n*W
    · simp only [input,flat,List.length_ofFn,dite_eq_left h,List.getElem_ofFn,inBits,ite_eq_left h]
      exact (val ⟨j,h⟩).2
    · simp [input,flat,inBits,h]

def cost (a Q B : ℕ) := 3*width a+(code a Q B).length+1
def one (a Q B base : ℕ) (P : ℕ → List ℕ) := link base (flat (width a) 3 P) (code a Q B)
def loc (a Q B base : ℕ) := (out a Q B).map (port base (3*width a+(code a Q B).length))
theorem one_size (a Q B base : ℕ) (P : ℕ → List ℕ) : (one a Q B base P).length=cost a Q B := by
  simp [one,cost,WiredProduct.length,flat]

theorem one_spec {a Q B base : ℕ} (x : Mem) (v : ℕ → ℕ) (P : ℕ → List ℕ)
    (ha : 0<a) (hq : Q+1≤2^a) (hB : 0<B) (hb : B≤2^a) (hv : ∀ j<3,v j≤2^a)
    (H : ∀ j<3,Holds x (P j) (width a) (v j:ℤ) ∧ Below base (P j)) :
    WF base (one a Q B base P) ∧
      Holds (run x base (one a Q B base P)) (loc a Q B base) (width a)
        (recIdx Q B (v 0%(Q+1)) ((v 1-v 0)%(Q+1)) (v 2%B):ℕ) ∧
      Below (base+cost a Q B) (loc a Q B base) := by
  let ps := flat (width a) 3 P
  have len : ps.length=3*width a := List.length_ofFn
  obtain ⟨bb,dd⟩ := pin_spec (by unfold width;omega :0<width a) (fun j=>(v j:ℤ)) x P H
  obtain ⟨wf,_,vout⟩ := raw a Q B v ha hq hB hb hv
  have wf' : WF ps.length (code a Q B) := len.symm ▸ wf
  have localV : Holds (run (input x ps) ps.length (code a Q B)) (out a Q B) (width a)
      (recIdx Q B (v 0%(Q+1)) ((v 1-v 0)%(Q+1)) (v 2%B):ℕ) := by
    change input x ps=inBits (width a) 3 (fun j=>(v j:ℤ)) at dd
    rw [dd,len]; exact vout
  obtain ⟨V,L⟩ := WiredPhaseGrid.linked_word x ps (code a Q B) _ bb wf' localV
  rw [len] at V L
  exact ⟨link_wf _ _ _ bb wf',V,one_size a Q B base P ▸ L⟩

def layer (a Q B base : ℕ) (P : ℕ → ℕ → List ℕ) : ℕ → List Gt
  | 0 => []
  | k+1 => layer a Q B base P k ++ one a Q B (base+k*cost a Q B) (P k)
theorem size_layer (a Q B base : ℕ) (P : ℕ → ℕ → List ℕ) (k : ℕ) :
    (layer a Q B base P k).length=k*cost a Q B := by
  induction k with
  | zero => simp [layer]
  | succ k ih => rw [layer,List.length_append,ih,one_size,Nat.succ_mul]

def fields (Q : ℕ) {d : ℕ} (ms : Fin d → ℚ) (ph : Fin d → ℕ) (k j : ℕ) : ℕ :=
  if j=0 then cumF Q ms k else if j=1 then (if k<d then cumF Q ms (k+1) else Q)
    else if h:k<d then ph ⟨k,h⟩ else 0

theorem fields_value {d Q B : ℕ} (ms : Fin d → ℚ) (ph : Fin d → ℕ) (k : ℕ) (hk:k≤d) :
    let v := fields Q ms ph k
    recIdx Q B (v 0%(Q+1)) ((v 1-v 0)%(Q+1)) (v 2%B) = digits Q B ms ph (label (d:=d) k) := by
  by_cases h:k<d
  · simp [fields,digits,label,h,leftOf,lenOf,phOf]
  · have eq : k=d := by omega
    subst k;simp [fields,digits,label,leftOf,lenOf,phOf]

/-- Every label's actual packed fields, including label d on an overfull
column (where Q-F_d truncates to zero before modular reduction). -/
theorem records {a d Q B base : ℕ} (x : Mem) (ms : Fin d → ℚ) (ph : Fin d → ℕ)
    (P : ℕ → ℕ → List ℕ) (ha : 0<a) (hq : Q+1≤2^a) (hB : 0<B) (hb : B≤2^a)
    (hv : ∀ k≤d,∀ j<3,fields Q ms ph k j≤2^a)
    (H : ∀ k≤d,∀ j<3,Holds x (P k j) (width a) (fields Q ms ph k j:ℤ) ∧ Below base (P k j)) :
    let G := layer a Q B base P (d+1)
    WF base G ∧ G.length=(d+1)*cost a Q B ∧
      ∀ k≤d, let p := loc a Q B (base+k*cost a Q B);
              Holds (run x base G) p (width a) (digits Q B ms ph (label (d:=d) k):ℤ) ∧
              Below (base+G.length) p := by
  let c := cost a Q B
  let gs := layer a Q B base P
  have ls (k) : (gs k).length=k*c := size_layer a Q B base P k
  have go (k) (hk:k≤d+1) : WF base (gs k) ∧ ∀ i<k, let p:=loc a Q B (base+i*c);
      Holds (run x base (gs k)) p (width a) (digits Q B ms ph (label (d:=d) i):ℤ) ∧
      Below (base+(gs k).length) p := by
    induction k with
    | zero => exact ⟨(fun i hi => by simp [gs,layer] at hi),fun i hi => by omega⟩
    | succ k ih =>
      obtain ⟨wf,vals⟩ := ih (by omega)
      let y := run x base (gs k)
      have hkd : k≤d := by omega
      have source (j : ℕ) (hj:j<3) : Holds y (P k j) (width a) (fields Q ms ph k j:ℤ) ∧ Below (base+k*c) (P k j) :=
        ⟨(H k hkd j hj).1.run (H k hkd j hj).2 _, (H k hkd j hj).2.mono (Nat.le_add_right ..)⟩
      obtain ⟨f,new,bd⟩ := one_spec (base:=base+k*c) y _ (P k) ha hq hB hb (hv k hkd) source
      rw [fields_value ms ph k hkd] at new
      have model : gs (k+1)=gs k++one a Q B (base+k*c) (P k) := rfl
      rw [model,run_append,ls k,List.length_append,one_size]
      refine ⟨WF_append wf ((ls k).symm ▸ f),?_⟩
      intro i hi
      by_cases eq:i=k
      · subst i; refine ⟨new,?_⟩
        change Below (base+((gs k).length+c)) _;rw [ls k,←Nat.add_assoc]; exact bd
      · obtain ⟨h,b⟩ := vals i (by omega)
        refine ⟨?_,b.mono (by omega)⟩
        have Hrun := h.run b (one a Q B (base+k*c) (P k))
        rw [ls k] at Hrun
        exact Hrun
  obtain ⟨h,v⟩ := go (d+1) le_rfl
  exact ⟨h,ls _,fun i hi => v i (by omega)⟩

end LinearQuerySynthesis.RandomSubcubic.RecordTerminalBatch

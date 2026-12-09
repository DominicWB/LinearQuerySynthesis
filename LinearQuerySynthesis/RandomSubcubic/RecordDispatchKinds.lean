import LinearQuerySynthesis.RandomSubcubic.RecordDispatchStage
import LinearQuerySynthesis.RandomSubcubic.RecordTerminalTable

/-! The three low bits select one of eight live record payloads; the exact
same read circuit is used for column, row and permutation answers. -/
namespace LinearQuerySynthesis.RandomSubcubic.RecordDispatchKinds
open SLC Exec OracleRecords WiredProduct WiredChain RecordDispatchStage
set_option maxHeartbeats 1000000
variable {C : Config}

def row (p : Fin 8 → List ℕ) (j : ℕ) := p (Fin.ofNat 8 j)
def mux (base : ℕ) (tag : List ℕ) (p : Fin 8 → List ℕ) :=
  RecordTerminalTable.emit base (row p) (tag.take 3)

theorem select {K base : ℕ} (tag : List ℕ) (p : Fin 8 → List ℕ) (x : Mem) (t : Tag C)
    (bd : Below base tag) (num : numW x tag=(Enum.equiv t).val)
    (fit : ∀ j, Below base (p j) ∧ (p j).length=K) :
    let c := mux base tag p
    CircuitOK base K c ∧ c.code.length≤21*K ∧ evaluate base c x=(p t.2).map x := by
  have H := RecordTerminalTable.circuit x (tag.take 3) base K (row p)
    (fun j hj => bd _ (List.mem_of_mem_take hj)) (fun i _ => fit (Fin.ofNat 8 i))
  have siz : (tag.take 3).length≤3 := by simp
  have exp : 2^(tag.take 3).length≤8 := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) siz
  have tval : numW x (tag.take 3)=t.2.val := by
    rw [numW_take,num]
    change (t.2.val+8*t.1.val)%8=t.2.val
    have s := t.2.isLt
    omega
  obtain ⟨a,b,c⟩ := H
  refine ⟨a,?_,?_⟩
  · change (RecordTerminalTable.emit base (row p) (tag.take 3)).code.length≤_
    rw [b]
    have s := Nat.mul_le_mul_left (3*K) (show 2^(tag.take 3).length-1≤7 by omega)
    omega
  · rw [tval] at c
    exact c.trans (congrArg (fun j : Fin 8 => (p j).map x) (Fin.ext (Nat.mod_eq_of_lt t.2.isLt)))

/-- Append the eight-way read after all payload bits have become available.
Only live pin maps are duplicated; computations of the entries of the table
are not part of the read tree. -/
def install (base : ℕ) (tag : List ℕ) (B : Body) (p : Fin 8 → List ℕ) : Body :=
  let c := mux (base+B.code.length) tag p
  {B with code:=B.code++c.code,payload:=c.out}

theorem output {base K : ℕ} (tag : List ℕ) (B : Body) (p : Fin 8 → List ℕ) (src : Mem)
    (t : Tag C) (bd : Below base tag) (num : numW src tag=(Enum.equiv t).val)
    (fit : ∀ j, Below (base+B.code.length) (p j) ∧ (p j).length=K) (wf : WF base B.code) :
    let v := run src base B.code
    let Q := install base tag B p
    let result := run src base Q.code
    WF base Q.code ∧ Q.code.length≤B.code.length+21*K ∧
    Q.payload.length=K ∧ Below (base+Q.code.length) Q.payload ∧
    Q.payload.map result=(p t.2).map v ∧ ∀ j<base+B.code.length,result j=v j := by
  let v := run src base B.code
  let b := base+B.code.length
  let c := mux b tag p
  have inp : numW v tag=(Enum.equiv t).val := (numW_run _ _ bd).trans num
  have H := select tag p v t (bd.mono (Nat.le_add_right ..)) inp fit
  obtain ⟨hw,sz,hv⟩ := H
  have endEq : base+(install base tag B p).code.length=b+c.code.length := by
    change base+(B.code++c.code).length=_
    rw [List.length_append];omega
  refine ⟨WF_append wf hw.wf,?_,hw.width,endEq.symm ▸ hw.live,?_,?_⟩
  · change (B.code++c.code).length≤_
    rw [List.length_append]
    exact Nat.add_le_add_left sz _
  · change c.out.map (run src base (B.code++c.code))=_
    rw [run_append];exact hv
  · intro j hj
    change run src base (B.code++c.code) j=v j
    rw [run_append];exact run_lt _ _ _ hj

end LinearQuerySynthesis.RandomSubcubic.RecordDispatchKinds

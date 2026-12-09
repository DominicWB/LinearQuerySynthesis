import LinearQuerySynthesis.RandomSubcubic.RecordWordUndo
import LinearQuerySynthesis.RandomSubcubic.LocalRecordWords

/-! For immediate record answers the mask is the parent-winner bit, not
the post-feedback child-validity bit. These gates mask a whole noncontiguous
word in one AND per bit, even when inputs alias. -/
namespace LinearQuerySynthesis.RandomSubcubic.RecordWordMask
open SLC Exec OracleRecords WiredProduct WiredChainOracle
attribute [local instance 2000] Enum.instPi
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 8192

def gates (flag : ℕ) (ps : List ℕ) := ps.map (Gt.and flag)
def pins (base w : ℕ) := (List.range w).map (base+·)

theorem physical (x : Mem) (base flag : ℕ) (ps : List ℕ) (hf : flag<base) (hb : Below base ps) :
    let G := gates flag ps
    let out := pins base ps.length
    WF base G ∧ G.length=ps.length ∧ Below (base+G.length) out ∧
      out.map (run x base G) = if x flag=1 then ps.map x else List.replicate ps.length 0 := by
  let G := gates flag ps
  have len : G.length=ps.length := List.length_map _
  have gs (j : ℕ) (hj : j<G.length) : G[j]=Gt.and flag (ps[j]'(len ▸ hj)) := List.getElem_map ..
  have wf : WF base G := by
    intro j hj
    rw [gs j hj]
    exact ⟨hf.trans_le (Nat.le_add_right ..),(hb _ (List.getElem_mem ..)).trans_le (Nat.le_add_right ..)⟩
  refine ⟨wf,len,?_,?_⟩
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
    exact Nat.add_lt_add_left (len.symm ▸ (List.mem_range.mp hi)) _
  · change (pins base ps.length).map (run x base G)=_
    have atj (j : ℕ) (hj : j<ps.length) :
        run x base G (base+j)=x flag*x ps[j] := by
      have h := run_spec x base G wf j (len.symm ▸ hj)
      rw [gs,Gt.val,run_lt _ _ _ hf,run_lt _ _ _ (hb _ (List.getElem_mem ..))] at h
      exact h
    have held : (pins base ps.length).map (run x base G) = ps.map (fun p => x flag*x p) := by
      apply List.ext_getElem
      · simp [pins]
      · intro j hj h'
        simpa [pins] using atj j (by simpa using h')
    rw [held]
    have binary : ∀ a : ZMod 2, a=0 ∨ a=1 := by decide
    rcases binary (x flag) with h|h
    · simp [h]
    · simp [h]

def field (inv : Bool) : Fin 8 := if inv then 7 else 6

theorem perm_rec (C : Config) {i k s : ℕ} [NeZero k]
    (W : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC) (π : Equiv.Perm (Fin k ⊕ Fin s))
    (inv : Bool) (y : EncReg (2^C.K) C.L s (Fin k) (WcT C.K₁ C.K₂ C.Q) (Scr C.K₁ C.K₂ C.Q)) :
    (LocalRecordWords.recWordC C W π (recordTag C (i+1) (field inv)) y).val =
      (permWordC C.K₁ C.K₂ π inv y.1).val := by
  cases inv <;> rfl

/-- Validity of a register and an admissible parent are separate from
candidate success. On a valid permutation request do not examine the child. -/
theorem at_perm {C : Config} [NeZero C.Q] (b : Bank C) (E : Engine C) (i r : ℕ)
    (X : ArrayAt C (i+1)) (inv : Bool) (hr : r/card C i < Enum.card (LocalRecordWords.Reg C i))
    (live : fits X=true) (hi : i<C.J) :
    let t := recordTag C (i+1) (field inv)
    let y : LocalRecordWords.Reg C i := Enum.equiv.symm ⟨r/card C i,hr⟩
    advance b E i (X,t,r) = .inl
      (if (E.select i X).isSome then (permWordC C.K₁ C.K₂ (b.perm i) inv y.1).val else 0) := by
  let _ : NeZero (dim C i) := ⟨Nat.ne_of_gt (dimR_pos C.drop C.positive i)⟩
  have hu := tags_disjoint (C:=C) (a:=i+1) (b:=i+1) (Nat.succ_le_of_lt hi) (Nat.succ_le_of_lt hi) (field inv)
  dsimp only
  rw [LocalRecordWords.advance_eq]
  simp only [LocalRecordWords.dispatch,live,ite_true]
  cases e : E.select i X with
  | none => rfl
  | some t =>
    obtain ⟨u,Y⟩ := t
    simp only [Option.isSome_some,ite_true,hu,ite_false]
    split
    · rename_i good
      have same : recordTag C (i+1) (field inv)=recordTag C (i+1) (recordTag C (i+1) (field inv)).2 := rfl
      rw [ite_eq_left same]
      exact congrArg Sum.inl (perm_rec C (i:=i) (pre (C:=C) (i:=i) Y) (b.perm i) inv (Enum.equiv.symm ⟨r/card C i,good⟩))
    · contradiction


end LinearQuerySynthesis.RandomSubcubic.RecordWordMask

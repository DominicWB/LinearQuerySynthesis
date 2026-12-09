import LinearQuerySynthesis.RandomSubcubic.WiredChainOracle
import LinearQuerySynthesis.Exec.RowWordCount

/-! Counted local record-word arithmetic for the *randomised* stage: every
field of its own configuration is used. The matrix input is the actual
winner, or its adjoint for the reverse column tags. The equality is total,
including overfull columns on unsuccessful tapes. These are counted word
algorithms, not a claim that a Boolean circuit has already been emitted. -/
namespace LinearQuerySynthesis.RandomSubcubic.LocalRecordWords
open Matrix Exec OracleRecords WiredChainOracle
set_option maxHeartbeats 1400000
variable (C : Config)

abbrev Reg (C : Config) (i : ℕ) := EncReg (2^C.K) C.L (C.drop (i+1)) (Fin (dim C i))
  (WcT C.K₁ C.K₂ C.Q) (Scr C.K₁ C.K₂ C.Q)

def recWordC {k s' : ℕ} [NeZero k] (W : Matrix (Fin k ⊕ Fin s') (Fin k ⊕ Fin s') QC)
    (π : Equiv.Perm (Fin k ⊕ Fin s')) (t : Fin ((2*C.J+1)+1) × Fin 8)
    (y : EncReg (2^C.K) C.L s' (Fin k) (WcT C.K₁ C.K₂ C.Q)
      (Scr C.K₁ C.K₂ C.Q)) : Cnt (Fin (C.K₁ + C.K₂) → ZMod 2) :=
  let w : Cnt (Fin (C.K₁ + C.K₂) → ZMod 2) :=
    if t.2 = 0 then colWord₁C C.Q C.prec C.Bbits C.rowBits C.zBits C.K C.prime
      C.K₁ C.K₂ (2^C.Bbits) (permRowsQ π W) y.1 y.2.1.1.1
      (codeColC (L := C.L) (K₁ := C.K₁) (0 : Fin k)) (lgC 0) y.2.1.2.2.2
    else if t.2 = 1 then colWord₂C C.Q C.prec C.Bbits C.rowBits C.zBits C.K C.prime
      C.K₁ C.K₂ (2^C.Bbits) (permRowsQ π W) y.1 y.2.1.1.1
      (decColC (L := C.L) (K₁ := C.K₁) (0 : Fin k)) y.2.1.2.2.1.1
    else if t.2 = 2 then rowWord₁C (s := s') C.prime C.K₁ C.K₂ C.Q (2^C.Bbits) (0 : Fin k)
      y.2.1.1 y.2.2.1.2
    else if t.2 = 3 then rowWord₂C (s := s') C.prime C.K₁ C.K₂ C.Q (2^C.Bbits) (0 : Fin k)
      y.2.1.1 y.2.2.1.1.1
    else if t.2 = 4 then colWord₁C C.Q C.prec C.Bbits C.rowBits C.zBits C.K C.prime
      C.K₁ C.K₂ (2^C.Bbits) (permRowsQ π W)ᴴ y.1 y.2.1.1.1
      (codeColC (L := C.L) (K₁ := C.K₁) (0 : Fin k)) (lgC 0) y.2.1.2.2.2
    else if t.2 = 5 then colWord₂C C.Q C.prec C.Bbits C.rowBits C.zBits C.K C.prime
      C.K₁ C.K₂ (2^C.Bbits) (permRowsQ π W)ᴴ y.1 y.2.1.1.1
      (decColC (L := C.L) (K₁ := C.K₁) (0 : Fin k)) y.2.1.2.2.1.1
    else if t.2 = 6 then permWordC (L := C.L) C.K₁ C.K₂ π false y.1
    else permWordC (L := C.L) C.K₁ C.K₂ π true y.1
  ⟨w.val, cN t.2 8 + w.cost⟩

/-- **The counted record word is the stage word** at a tag of level `i + 1`. -/

theorem value [NeZero C.Q] {i k s : ℕ} [NeZero k]
    (W : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC)
    (π : Equiv.Perm (Fin k ⊕ Fin s)) (knd : Fin 8)
    (y : EncReg (2^C.K) C.L s (Fin k) (WcT C.K₁ C.K₂ C.Q) (Scr C.K₁ C.K₂ C.Q)) :
    (recWordC C W π (recordTag C (i+1) knd) y).val =
      stageWordR (CW:=Unit) (Q:=C.Q) (2^C.Bbits) (recordTag C (i+1)) (0 : Fin k)
        (qOut C.Q C.prec C.Bbits C.rowBits C.zBits C.K C.prime W π).colIn
        (qOut C.Q C.prec C.Bbits C.rowBits C.zBits C.K C.prime W π).colOut
        (fun t => rowRecsQ (s:=s) C.prime C.Q t) π (fun _ _ _ => 0) (recordTag C (i+1) knd) (y,()) := by
  have key (j : Fin 8) : (recordTag C (i+1) knd=recordTag C (i+1) j) ↔ knd=j :=
    ⟨fun h => congrArg Prod.snd h,fun h => congrArg _ h⟩
  have ks : (recordTag C (i+1) knd).2 = knd := rfl
  simp only [recWordC,stageWordR,key,Cnt.val_mk,qOut,ks]
  by_cases h0 : knd = 0
  · simp only [ite_eq_left h0]
    exact colWord₁C_val _ _ _ _ _ _ _ _ _ _ _ _ _ (fun _ => rfl) _ _
  simp only [ite_eq_right h0]
  by_cases h1 : knd = 1
  · simp only [ite_eq_left h1]
    exact colWord₂C_val _ _ _ _ _ _ _ _ _ _ _ _ _ (fun _ => rfl) _
  simp only [ite_eq_right h1]
  by_cases h2 : knd = 2
  · simp only [ite_eq_left h2]
    exact rowWord₁C_val _ _ _ _ _ _ _ _
  simp only [ite_eq_right h2]
  by_cases h3 : knd = 3
  · simp only [ite_eq_left h3]
    exact rowWord₂C_val _ _ _ _ _ _ _ _
  simp only [ite_eq_right h3]
  by_cases h4 : knd = 4
  · simp only [ite_eq_left h4]
    exact colWord₁C_val _ _ _ _ _ _ _ _ _ _ _ _ _ (fun _ => rfl) _ _
  simp only [ite_eq_right h4]
  by_cases h5 : knd = 5
  · simp only [ite_eq_left h5]
    exact colWord₂C_val _ _ _ _ _ _ _ _ _ _ _ _ _ (fun _ => rfl) _
  simp only [ite_eq_right h5]
  by_cases h6 : knd = 6
  · simp only [ite_eq_left h6]
    exact rfl
  simp only [ite_eq_right h6]
  have h7 : knd=7 := by omega
  rw [ite_eq_left h7]
  rfl

/-- Dispatch the actual selector result: a miss or invalid encoder is zero,
an undo request returns the selected gate word, a record returns one of the
eight words above, and only the remaining legal tags trigger feedback. -/
def dispatch [NeZero C.Q] (b : Bank C) (E : Engine C) (i : ℕ)
    (X : ArrayAt C (i+1)) (t : Tag C) (r : ℕ) : Code C ⊕ State C i :=
  haveI : NeZero (dim C i) := ⟨Nat.ne_of_gt (dimR_pos C.drop C.positive i)⟩
  if fits X then
    match E.select i X with
    | none => .inl 0
    | some (w,A) =>
      if t=undoTag C (i+1) then .inl w
      else if h : r / card C i < Enum.card (Reg C i) then
        let y : Reg C i := Enum.equiv.symm ⟨r/card C i,h⟩
        if t=recordTag C (i+1) t.2 then .inl
          (recWordC C (pre (C:=C) (i:=i) A) (b.perm i) t y).val
        else .inr (E.next i A y.2.1.1.1,t,r%card C i)
      else .inl 0
  else .inl 0

theorem advance_eq [NeZero C.Q] (b : Bank C) (E : Engine C) (i : ℕ) (X : ArrayAt C (i+1))
    (t : Tag C) (r : ℕ) :
    advance b E i (X,t,r) = dispatch C b E i X t r := by
  let _ : NeZero (dim C i) := ⟨Nat.ne_of_gt (dimR_pos C.drop C.positive i)⟩
  by_cases hf : fits X = true
  · cases hs : E.select i X with
    | none => simp [advance,SinglePath.step,dispatch,hf,hs]
    | some wx =>
      obtain ⟨w,A⟩ := wx
      by_cases hu : t = undoTag C (i+1)
      · simp [advance,SinglePath.step,dispatch,hf,hs,hu]
      · by_cases hr : r / card C i < Enum.card (Reg C i)
        · by_cases ht : t = recordTag C (i+1) t.2
          · obtain ⟨k,rfl⟩ : ∃ k,t=recordTag C (i+1) k := ⟨t.2,ht⟩
            have hit : recordTag C (i+1) k = recordTag C (i+1) (recordTag C (i+1) k).2 := rfl
            simp only [advance,SinglePath.step,dispatch,hf,hs,ite_true,hu,ite_false,dite_eq_left hr,
              ite_eq_left hit,Sum.map_inl,id_eq,Sum.inl.injEq]
            exact (value C (i:=i) (pre (C:=C) (i:=i) A) (b.perm i) k (Enum.equiv.symm ⟨_,hr⟩)).symm
          · simp only [advance,SinglePath.step,dispatch,hf,hs,ite_true,hu,ite_false,dite_eq_left hr,
              ht,Sum.map_inr]
        · simp only [advance,SinglePath.step,dispatch,hf,hs,ite_true,hu,ite_false,dite_eq_right hr,
            Sum.map_inl,id_eq]
  · simp [advance,SinglePath.step,dispatch,hf]

end LinearQuerySynthesis.RandomSubcubic.LocalRecordWords

import LinearQuerySynthesis.Consistency.TerminalRows.W5ag.Lib
import LinearQuerySynthesis.Consistency.RowLayout.W5bg.Scheduled13
import LinearQuerySynthesis.Consistency.RowLayout.W5bg.PinCore
set_option autoImplicit false
namespace LinearQuerySynthesis.RandomSubcubic.W5bgF
open IBC IBC.LP IBC.LP.TW5 IBC.LP.W5ag TwinRC SLC RowTwin RowTwin.RowNumbers
open OracleRecords RecordRoot RecordDispatchStage RecursiveSchedule BodyTwin

def selectP (T F : LProg) : LProg :=
  .bind .sub (av 27) (al 2) (.ite (av 28) (F.call 27 29 a27) (T.call 27 29 a27))

theorem select_pt {T F : LProg} (L : List ℤ) (O₁ O₂ : List ℤ) (k : Fin 8) (W B : ℕ)
    (lh : L.length=27) (b3 : 3≤B)
    (ht : IsTwin T 27 (fun xs _=>xs=L) (fun _ _=>O₁) (fun _=>W) (fun _=>B))
    (hf : IsTwin F 27 (fun xs _=>xs=L) (fun _ _=>O₂) (fun _=>W) (fun _=>B)) :
    PT (selectP T F) (L++[((k:ℕ):ℤ)]) (fun _=>True) (if k=2 then O₁ else O₂) (2+W) B := by
  let x := ((k:ℕ):ℤ)-2
  let E₀ := L++[((k:ℕ):ℤ)]
  let E := E₀++[x]
  have e28 : E₀.length=28 := by simp [E₀,lh]
  have e29 : E.length=29 := by simp [E,e28]
  have get28 : (av 28).ev E=x := by
    change (E₀++[x]).getD 28 0=x
    have h := getD_app E₀ [x] 0
    rw [e28] at h;exact h
  have get27 : (av 27).ev E₀=((k:ℕ):ℤ) := by
    change (L++[_]).getD 27 0=_
    have h := getD_app L [((k:ℕ):ℤ)] 0
    rw [lh] at h;exact h
  have eqs : argVals E a27 = L := by
    unfold E E₀
    rw [List.append_assoc];exact argVals_a27 _ _ lh
  have runT := pt_call (L:=E) (Q:=fun _=>True) ht a27 (by simp [a27]) (a27_ws _ (by omega))
    (fun _ _=>eqs) (fun _ _=>rfl)
  have runF := pt_call (L:=E) (Q:=fun _=>True) hf a27 (by simp [a27]) (a27_ws _ (by omega))
    (fun _ _=>eqs) (fun _ _=>rfl)
  rw [e29,a27_lmax,Nat.max_zero] at runT runF
  have same : x=0 ↔ k=2 := by
    constructor
    · intro h; apply Fin.ext; change (k:ℕ)=2; dsimp [x] at h;omega
    · rintro rfl;rfl
  have arm : PT (.ite (av 28) (F.call 27 29 a27) (T.call 27 29 a27)) E (fun _=>True)
      (if k=2 then O₁ else O₂) (1+W) B := by
    by_cases hk : k=2
    · rw [ite_eq_left hk]
      exact pt_iteF _ (by simp [Atom.WS,e29]) (get28.trans (same.2 hk)) runT runF.ws
    · rw [ite_eq_right hk]
      exact pt_iteT _ (by simp [Atom.WS,e29]) (by rw [get28];exact fun hw=>hk (same.1 hw)) runF runT.ws
  have absx : x.natAbs≤5 := by fin_cases k <;> decide
  have h := pt_bind (L:=E₀) (Q:=fun _=>True) .sub (av 27) (al 2) (by simp [Atom.WS,e28]) (by simp [Atom.WS])
    (x:=x) (by rw [get27];rfl) arm (fun Z _ hz _ _ _ _=>by
      have p : 8≤2^Z := calc 8=2^3 := by decide
                              _≤2^Z := Nat.pow_le_pow_right (by decide) (by omega)
      omega)
  exact pt_mono h (by omega) le_rfl

end LinearQuerySynthesis.RandomSubcubic.W5bgF

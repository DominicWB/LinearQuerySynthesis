import LinearQuerySynthesis.Consistency.Candidates.W5ao.CompK
import LinearQuerySynthesis.Consistency.Candidates.W5ao.CandSem
import LinearQuerySynthesis.Consistency.Candidates.W5k.G1aPure
import LinearQuerySynthesis.Consistency.Candidates.W5k.G1aRho4
import LinearQuerySynthesis.Consistency.TerminalRows.W5j.G0Table
set_option autoImplicit false
namespace LinearQuerySynthesis.RandomSubcubic.RowsTwin.Candidate
open IBC IBC.LP IBC.LP.TW5 SLC TwinRC Elem OracleRecords WordNumerics HornerTwin GateTwin
noncomputable section
variable {Cf : Config} (L : WiredRowsCandidate.Layout Cf)
abbrev gates (m g : ℕ) := GateFields.decode m g L.code
abbrev cells := WiredRows.cells L.d L.d
abbrev program := TwinLX.encLEs ((zesC L).map Refined.LX.LE.e)
abbrev circuit := (compC L).1
abbrev source (src : ℕ → List ℕ) := encWords (cells L) fun j => WiredScreen.resize (src j) L.W
abbrev corners := encL ((usC L).flatMap (wordC L))
abbrev cornerCount := L.s*(L.s*2)

theorem pair_heap (x y : List ℤ) : ∃ m : Mem, HeapAt m 0 x ∧ HeapAt m x.length y := by
  refine ⟨⟨[],x++y⟩, ⟨by simp, fun j hj=>?_⟩, ⟨by simp, fun j _=>?_⟩⟩
  · simpa only [Nat.zero_add] using (List.getD_append x y 0 j hj)
  · change (x++y).getD (x.length+j) 0=y.getD j 0
    rw [List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left]

theorem rows_len {m g w₀ : ℕ} {src : ℕ → List ℕ} (h : CandOK L m g w₀ src) :
    L.rs.length = (gates L m g).length := by rw [h.rows,List.length_map]

theorem width (L : WiredRowsCandidate.Layout Cf) : L.W=L.w+L.b+(L.rs.length+L.rs.length)+4 := by
  unfold WiredRowsCandidate.Layout.W WiredRowsFinish.width
  omega

theorem pinlens {m g w₀ : ℕ} {src : ℕ → List ℕ} (h : CandOK L m g w₀ src) :
    ∀ i < cells L, (L.pins i).length = L.W := fun i hi => by rw [h.pins i hi, WiredScreen.resize_length]

theorem wordlen {m g w₀ : ℕ} {src : ℕ → List ℕ} (h : CandOK L m g w₀ src) {u : ℕ}
    (hu : u < cells L+(zesC L).length) : (wordC L u).length=L.W :=
  word_len (letsOK_zero_complete L.b L.E L.rs) (pinlens L h) hu

theorem listWords (us : List ℕ) (wd : ℕ → List ℕ) :
    encL (us.flatMap wd) = encWords us.length (fun j=>wd (us.getD j 0)) := by
  unfold encWords
  rw [show (List.range us.length).flatMap (fun j=>wd (us.getD j 0)) =
    ((List.range us.length).map (fun j=>us.getD j 0)).flatMap wd by simp only [List.flatMap_map],
    ←eq_map_getD]

theorem source_eq {m g w₀ : ℕ} {src : ℕ → List ℕ} (h : CandOK L m g w₀ src) :
    encL (srcTab (cells L) L.pins L.z₀ L.z₁) = source L src ++ [(L.z₀:ℤ),(L.z₁:ℤ)] :=
  encL_srcTab _ _ _ _ _ _ h.pins

theorem elp {m g w₀ aG aPw : ℕ} {src : ℕ → List ℕ} (h : CandOK L m g w₀ src)
    {Q : Mem → Prop} (hQ : HMono Q) (hh : ∀ mm, Q mm → QE (gates L m g) aG aPw mm) :
    PT elpP [(L.d:ℤ),(m:ℤ),(L.rs.length:ℤ),(aG:ℤ),(aPw:ℤ),((L.E+L.rs.length:ℕ):ℤ)] Q
      (program L) (elpW L.d L.rs.length) (bndE L.d L.rs.length (L.E+L.rs.length)+64).size := by
  have hv : (List.range (gates L m g).length).flatMap (fun t=>gateOut L.d m ((gcs (gates L m g)).getD t (0,0,0)) t) ++
      finSpec L.d ((gates L m g).length * (L.d*(L.d*4))) (L.E+(gates L m g).length) = program L := by
    unfold program zesC
    rw [h.rows]
    exact elp_spec h.pow L.b L.E (gates L m g)
  rw [rows_len L h]
  exact pt_eq (elpP_pt (E:=L.E+(gates L m g).length) (gates L m g) hQ hh h.pow) hv

theorem prog_size {m g w₀ : ℕ} {src : ℕ → List ℕ} (h : CandOK L m g w₀ src) :
    (program L).length ≤ elpW L.d L.rs.length := by
  let x := encGs (gates L m g)
  let y := encL (pows m)
  obtain ⟨mm,hm⟩ := pair_heap x y
  exact pt_out_le (elp L h (hmono_and (hmono_heapAt 0 x) (hmono_heapAt x.length y)) (fun _ h=>h)) hm

theorem circuit_size {m g w₀ : ℕ} {src : ℕ → List ℕ} (h : CandOK L m g w₀ src) {T : LProg} {c : ℕ}
    (ht : ∀ (W n k z0 z1 : ℕ) (R : ℕ → List ℕ) (es : List WExp) (aE aR : ℕ),
      IsTwin T 8 (fun xs mm => xs = [(W:ℤ),(n:ℤ),(k:ℤ),(z0:ℤ),(z1:ℤ),(aE:ℤ),
        ((TwinLX.encLEs (es.map Refined.LX.LE.e)).length:ℤ),(aR:ℤ)] ∧
        HeapAt mm aE (TwinLX.encLEs (es.map Refined.LX.LE.e)) ∧ HeapAt mm aR (encL (srcTab n R z0 z1)) ∧
        LetsOK es n ∧ 1≤W ∧ ∀ i<n,(R i).length=W)
      (fun _ _=>encGtL (SLC.comp W z0 z1 k R n (letsProg n es)).1)
      (fun _=>c*(n+(TwinLX.encLEs (es.map Refined.LX.LE.e)).length+1)*(W+1)^2)
      (fun _=>(k+c*(n+(TwinLX.encLEs (es.map Refined.LX.LE.e)).length+1)*(W+1)^2).size+c)) :
    (circuit L).length ≤ c*(cells L+(program L).length+1)*(L.W+1)^2 := by
  let x := program L
  let y := encL (srcTab (cells L) L.pins L.z₀ L.z₁)
  obtain ⟨mm,h1,h2⟩ := pair_heap x y
  have hW : 1≤L.W := by rw [width]; omega
  have tw := ht L.W (cells L) L.base L.z₀ L.z₁ L.pins (zesC L) 0 x.length
  have len := twin_out_le tw (xs:=[(L.W:ℤ),(cells L:ℤ),(L.base:ℤ),(L.z₀:ℤ),(L.z₁:ℤ),0,(x.length:ℤ),(x.length:ℤ)]) (m:=mm) rfl ⟨rfl,h1,h2,letsOK_zero_complete L.b L.E L.rs,hW,pinlens L h⟩
  change (encGtL (circuit L)).length ≤ _ at len
  rw [encGtL_length] at len
  change (circuit L).length*3 ≤ c*(cells L+(program L).length+1)*(L.W+1)^2 at len
  omega

end
end LinearQuerySynthesis.RandomSubcubic.RowsTwin.Candidate

import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ac.BuildIntegrated
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5l.MuxPins
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ad.HBases

set_option autoImplicit false

/-!
`(H.F.layout.mux b H.ds).pins = (WiredChoice.plan t m lanes).out` with `t = b + |batch gates|`
(`bseq … |ds|`, `batch_len`) and `m = matrixWidth d outW`; `ScreenTwin.muxPins_twin'` (`W5l/MuxPins.lean:155`) writes it
from `t, K₁ + K₂, m, |lanes|`. The program copies the bases (`HBases.basesP`) to the heap, reads `t`,
computes `m`, and calls the twin.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace FrontTwin

namespace HorW

open IBC IBC.LP SLC TwinRC HornerTwin OracleRecords RecursiveSchedule RecordRoot
open IBC.LP.HorE Exec Gen

/-- Interface predicate for the 4-argument component `ScreenTwin.muxPins_twin'` (`W5l/MuxPins.lean:155`, wrapped below by `FrontTwin.HorW.muxPins_twin'`). -/
abbrev MuxPinsTwin (TP : LProg) (Cp : ℕ) : Prop := ∀ (K t m : ℕ) (ls : List (WiredChoice.Lane K)),
    (∀ l ∈ ls, l.payload.length = m) →
    IsTwin TP 4 (fun xs _ => xs = [(t : ℤ), (K : ℤ), (m : ℤ), (ls.length : ℤ)])
      (fun _ _ => encL (WiredChoice.plan t m ls).out)
      (fun _ => Cp * (K + m + 1)) (fun _ => (t + 3 * (K + m + 1) * (ls.length + 1)).size + Cp)

theorem muxPinsE {TP : LProg} {Cp : ℕ} (h : MuxPinsTwin TP Cp) {K t m : ℕ} (ls : List (WiredChoice.Lane K))
    (hl : ∀ l ∈ ls, l.payload.length = m) :
    IsTwin TP 4 (fun xs _ => xs = [(t : ℤ), (K : ℤ), (m : ℤ), (ls.length : ℤ)] ∧ True)
      (fun _ _ => encL (WiredChoice.plan t m ls).out)
      (fun _ => Cp * (K + m + 1)) (fun _ => (t + 3 * (K + m + 1) * (ls.length + 1)).size + Cp) :=
  TW5.weaken (h K t m ls hl) (fun _ _ _ hp => hp.1) (fun _ _ _ _ => rfl) (fun _ _ _ _ => le_rfl)
    (fun _ _ _ _ => le_rfl)

theorem horB_mono {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p)) (b : ℕ) {C C' : ℕ} (h : C ≤ C') :
    horB H b C ≤ horB H b C' := by
  unfold horB
  have := Nat.size_le_size (show frontNum H + b + C * frontWork H ≤ frontNum H + b + C' * frontWork H from
    Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _)
  omega

/-- A size below the front's numbers fits `horB`. -/
theorem size_le_horB {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p)) (b C x c : ℕ)
    (hx : x ≤ b + C * frontWork H) (hc : c ≤ C) : x.size + c ≤ horB H b C := by
  unfold horB
  have := Nat.size_le_size (show x ≤ frontNum H + b + C * frontWork H by omega)
  omega

theorem dd_le {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p)) : H.d * H.d ≤ frontX H := by
  have := ddw_le H (d := H.d) (w := 1) (by unfold frontDim; omega) (by unfold frontWid; omega)
  simpa using this

theorem cntX_le {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p)) :
    frontCnt H * frontCnt H * frontX H ≤ frontWork H := by
  rw [frontWork_eq]
  exact Nat.mul_le_mul_right _ (by
    calc frontCnt H * frontCnt H = frontCnt H ^ 2 := by ring
      _ ≤ frontCnt H ^ 4 := cnt_pow_le H (by omega))

/-- `K₁ + K₂ + m + 1 ≤ 4 · frontCnt · frontX` for the payload width `m = 2 d d outW`. -/
theorem kmm_le {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p)) :
    H.C.K₁ + H.C.K₂ + WiredChoice.matrixWidth H.d H.F.layout.outW + 1 ≤ 4 * (frontCnt H * frontX H) := by
  have h1 := cnt_K H
  have h4 := cnt_four H
  have hX := frontX_pos H
  have hm : WiredChoice.matrixWidth H.d H.F.layout.outW ≤ 2 * frontX H := by
    have := ddw_le H (d := H.d) (w := H.F.layout.outW) (by unfold frontDim; omega) (outW_le H)
    unfold WiredChoice.matrixWidth
    nlinarith
  nlinarith

/--
 The body after the bases are on the heap: `t` (level 44), `d d` (45), `d d outW` (46), `m` (47), then
the selector pins on `t, K₁ + K₂, m, |ds|`.
-/
def muxBody (TP : LProg) : LProg :=
  .bind .add (.var 42) (.var 26)
    (.hget (.var 43)
      (.bind .mul (.var 1) (.var 1)
        (.bind .mul (.var 45) (.var 20)
          (.bind .add (.var 46) (.var 46)
            (TP.call 4 48 [.var 44, .var 25, .var 47, .var 26])))))

/-- **The program**: the bases to the heap, then `muxBody`. -/
def muxPinsP (TB TP : LProg) : LProg := matP 40 (shiftP TB 40 1) (muxBody TP)

/-- The work of `muxPinsP`. -/
def muxPinsW (Cm Cp D c K m : ℕ) : ℕ :=
  basesW Cm D c + 7 * (D + 1) + (1 + (2 + (1 + (1 + (1 + Cp * (K + m + 1)))))) + 10

theorem batch_lanes_length {C : Config} (f : WiredScreenBank.Builder C) (b : ℕ) (us : List (Code C)) :
    (WiredScreenBank.batch f b us).lanes.length = us.length := by
  rw [batch_lanes, List.length_map, List.length_range]

theorem mux_pins_eq {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p)) (b : ℕ) :
    (H.F.layout.mux b H.ds).pins =
      (WiredChoice.plan (bseq H.F.layout.make b H.ds H.ds.length)
        (WiredChoice.matrixWidth H.d H.F.layout.outW) (WiredScreenBank.batch H.F.layout.make b H.ds).lanes).out := by
  simp only [WiredScreenCandidate.Public.mux, WiredScreenBank.choose]
  rw [batch_len]
  rfl

theorem muxPins_core {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p)) (aK aU aS b : ℕ)
    {Tm TP : LProg} {Cm Cp : ℕ} (hm : MakeTwin Tm Cm H aK aU aS) (hp : MuxPinsTwin TP Cp) (C : ℕ)
    (hC : Cm + 4 * Cp + 200 ≤ C) :
    IsTwin (muxPinsP (basesP Tm) TP) 40
      (fun ys m => ys = frontArgs H aK aU ++ [(aS : ℤ), (b : ℤ)] ∧ BQ H aK aU aS m)
      (fun _ _ => encL (H.F.layout.mux b H.ds).pins)
      (fun _ => muxPinsW Cm Cp H.ds.length (candW H) (H.C.K₁ + H.C.K₂) (WiredChoice.matrixWidth H.d H.F.layout.outW))
      (fun _ => horB H b C) := by
  have hQ : HP (BQ H aK aU aS) := hp_buildQ H aK aU aS _
  have hE : (frontArgs H aK aU ++ [(aS : ℤ), (b : ℤ)]).length = 40 := by simp [frontArgs_length]
  have hol : (bst H.F.layout.make b H.ds H.ds.length).length = H.ds.length + 1 := bst_length _ _ _ _
  have hlsl : (WiredScreenBank.batch H.F.layout.make b H.ds).lanes.length = H.ds.length :=
    batch_lanes_length _ _ _
  have hpay : ∀ l ∈ (WiredScreenBank.batch H.F.layout.make b H.ds).lanes,
      l.payload.length = WiredChoice.matrixWidth H.d H.F.layout.outW := lanes_payload H.F.layout b H.ds
  have hB4 : 4 ≤ horB H b C := (by omega : 4 ≤ C).trans (horB_ge H b C)
  have hX := frontX_pos H
  have hdd := dd_le H
  have hddw := ddw_le H (d := H.d) (w := H.F.layout.outW) (by unfold frontDim; omega) (outW_le H)
  have hXW : frontX H ≤ frontWork H := by
    rw [frontWork_eq]; exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by have := cnt_four H; omega))
  have hkmm := kmm_le H
  have hcx := cntX_le H
  have hTB := wmono (bases_core H aK aU aS b hm (Cm + 100) (by omega)) le_rfl
    (horB_mono H b (by omega : Cm + 100 ≤ C))
  have hbody : ∀ a : ℕ, IsTwin (muxBody TP) 43
      (fun ys m => ys = frontArgs H aK aU ++ [(aS : ℤ), (b : ℤ)] ++ [((bst H.F.layout.make b H.ds H.ds.length).length : ℤ), ((a + (bst H.F.layout.make b H.ds H.ds.length).length : ℕ) : ℤ), (a : ℤ)] ∧ (fun m => BQ H aK aU aS m ∧ HeapAt m a (bst H.F.layout.make b H.ds H.ds.length)) m)
      (fun _ _ => encL (WiredChoice.plan (bseq H.F.layout.make b H.ds H.ds.length) (WiredChoice.matrixWidth H.d H.F.layout.outW) (WiredScreenBank.batch H.F.layout.make b H.ds).lanes).out)
      (fun _ => 1 + (2 + (1 + (1 + (1 + Cp * (H.C.K₁ + H.C.K₂ + WiredChoice.matrixWidth H.d H.F.layout.outW + 1)))))) (fun _ => horB H b C) := by
    intro a
    have h6 := callE (k := 48) (P := (fun m => BQ H aK aU aS m ∧ HeapAt m a (bst H.F.layout.make b H.ds H.ds.length))) (B := horB H b C) (L := frontArgs H aK aU ++ [(aS : ℤ), (b : ℤ)] ++ [((bst H.F.layout.make b H.ds H.ds.length).length : ℤ), ((a + (bst H.F.layout.make b H.ds H.ds.length).length : ℕ) : ℤ), (a : ℤ)] ++ [((a + H.ds.length : ℕ) : ℤ)] ++ [((bseq H.F.layout.make b H.ds H.ds.length : ℕ) : ℤ)] ++ [((H.d * H.d : ℕ) : ℤ)] ++ [((H.d * H.d * H.F.layout.outW : ℕ) : ℤ)] ++ [((WiredChoice.matrixWidth H.d H.F.layout.outW : ℕ) : ℤ)])
      (muxPinsE hp (K := H.C.K₁ + H.C.K₂) (t := bseq H.F.layout.make b H.ds H.ds.length) (WiredScreenBank.batch H.F.layout.make b H.ds).lanes hpay) (args := [.var 44, .var 25, .var 47, .var 26]) rfl
      (by simp [Atom.WS]) (by simp [Atom.lmax])
      (fun m hpm => by
        have h1' := bseq_le_work hm hpm.1 b H.ds.length le_rfl
        refine size_le_horB H b C _ _ ?_ (by omega)
        have e1 : 3 * (H.C.K₁ + H.C.K₂ + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * ((WiredScreenBank.batch H.F.layout.make b H.ds).lanes.length + 1) ≤
            12 * frontWork H := by
          rw [hlsl]
          have hD1 : H.ds.length + 1 ≤ frontCnt H := by have := cnt_ds H; omega
          calc 3 * (H.C.K₁ + H.C.K₂ + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * (H.ds.length + 1) ≤
                3 * (4 * (frontCnt H * frontX H)) * frontCnt H :=
                Nat.mul_le_mul (Nat.mul_le_mul_left _ hkmm) hD1
            _ = 12 * (frontCnt H * frontCnt H * frontX H) := by ring
            _ ≤ 12 * frontWork H := Nat.mul_le_mul_left _ hcx
        have e2 : Cm * frontWork H + 12 * frontWork H ≤ C * frontWork H := by
          rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)
        omega)
      (by fsimp0_hb; simp only [hlsl]) (fun _ _ => trivial)
    have h5 := bindE (L := frontArgs H aK aU ++ [(aS : ℤ), (b : ℤ)] ++ [((bst H.F.layout.make b H.ds H.ds.length).length : ℤ), ((a + (bst H.F.layout.make b H.ds H.ds.length).length : ℕ) : ℤ), (a : ℤ)] ++ [((a + H.ds.length : ℕ) : ℤ)] ++ [((bseq H.F.layout.make b H.ds H.ds.length : ℕ) : ℤ)] ++ [((H.d * H.d : ℕ) : ℤ)] ++ [((H.d * H.d * H.F.layout.outW : ℕ) : ℤ)]) (o := .add) (a := .var 46) (b := .var 46) (x := ((WiredChoice.matrixWidth H.d H.F.layout.outW : ℕ) : ℤ))
      (by simp [Atom.WS]) (by simp [Atom.WS]) (by simp only [WiredChoice.matrixWidth]; fsimp_hb)
      (natB_hor H b C _ (fun _ _ => by
        have : WiredChoice.matrixWidth H.d H.F.layout.outW ≤ 2 * frontX H := by simp only [WiredChoice.matrixWidth]; nlinarith
        have : 2 * frontWork H ≤ C * frontWork H := Nat.mul_le_mul_right _ (by omega)
        omega)) h6
    have h4 := bindE (L := frontArgs H aK aU ++ [(aS : ℤ), (b : ℤ)] ++ [((bst H.F.layout.make b H.ds H.ds.length).length : ℤ), ((a + (bst H.F.layout.make b H.ds H.ds.length).length : ℕ) : ℤ), (a : ℤ)] ++ [((a + H.ds.length : ℕ) : ℤ)] ++ [((bseq H.F.layout.make b H.ds H.ds.length : ℕ) : ℤ)] ++ [((H.d * H.d : ℕ) : ℤ)]) (o := .mul) (a := .var 45) (b := .var 20) (x := ((H.d * H.d * H.F.layout.outW : ℕ) : ℤ))
      (by simp [Atom.WS]) (by simp [Atom.WS]) (by fsimp_hb)
      (natB_hor H b C _ (fun _ _ => by
        have : frontWork H ≤ C * frontWork H := Nat.le_mul_of_pos_left _ (by omega)
        omega)) h5
    have h3 := bindE (L := frontArgs H aK aU ++ [(aS : ℤ), (b : ℤ)] ++ [((bst H.F.layout.make b H.ds H.ds.length).length : ℤ), ((a + (bst H.F.layout.make b H.ds H.ds.length).length : ℕ) : ℤ), (a : ℤ)] ++ [((a + H.ds.length : ℕ) : ℤ)] ++ [((bseq H.F.layout.make b H.ds H.ds.length : ℕ) : ℤ)]) (o := .mul) (a := .var 1) (b := .var 1) (x := ((H.d * H.d : ℕ) : ℤ))
      (by simp [Atom.WS]) (by simp [Atom.WS]) (by fsimp_hb)
      (natB_hor H b C _ (fun _ _ => by
        have : frontWork H ≤ C * frontWork H := Nat.le_mul_of_pos_left _ (by omega)
        omega)) h4
    have h2 := hgetE (L := frontArgs H aK aU ++ [(aS : ℤ), (b : ℤ)] ++ [((bst H.F.layout.make b H.ds H.ds.length).length : ℤ), ((a + (bst H.F.layout.make b H.ds H.ds.length).length : ℕ) : ℤ), (a : ℤ)] ++ [((a + H.ds.length : ℕ) : ℤ)]) (a := .var 43) (x := ((bseq H.F.layout.make b H.ds H.ds.length : ℕ) : ℤ)) (by simp [Atom.WS])
      (fun m hpm => by
        have e : (Atom.var 43).ev (frontArgs H aK aU ++ [(aS : ℤ), (b : ℤ)] ++ [((bst H.F.layout.make b H.ds H.ds.length).length : ℤ), ((a + (bst H.F.layout.make b H.ds H.ds.length).length : ℕ) : ℤ), (a : ℤ)] ++ [((a + H.ds.length : ℕ) : ℤ)]) = ((a + H.ds.length : ℕ) : ℤ) := by fsimp_hb
        rw [e, Int.toNat_natCast]
        have hc := heapAt_cell hpm.2 (j := H.ds.length) (by rw [hol]; omega)
        exact ⟨hc.1, hc.2.trans (bst_getD _ b H.ds _ _ le_rfl)⟩) h3
    have h1 := bindE (L := frontArgs H aK aU ++ [(aS : ℤ), (b : ℤ)] ++ [((bst H.F.layout.make b H.ds H.ds.length).length : ℤ), ((a + (bst H.F.layout.make b H.ds H.ds.length).length : ℕ) : ℤ), (a : ℤ)]) (o := .add) (a := .var 42) (b := .var 26) (x := ((a + H.ds.length : ℕ) : ℤ))
      (by simp [Atom.WS]) (by simp [Atom.WS]) (by fsimp_hb)
      (fun Z m hpm _ hM => by
        have h := hpm.2.1; have hz := hM.2.2.2; rw [hol] at h
        rw [Int.natAbs_natCast]; omega) h2
    exact h1
  have hm' := matE hQ hE hTB hbody
  refine wmono (omono hm' ?_) ?_ le_rfl
  · rw [mux_pins_eq]
  · simp only [muxPinsW, hol]
    omega

theorem muxPinsW_le {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p)) (Cm Cp : ℕ) :
    muxPinsW Cm Cp H.ds.length (candW H) (H.C.K₁ + H.C.K₂) (WiredChoice.matrixWidth H.d H.F.layout.outW) ≤
      (Cm + 4 * Cp + 200) * frontWork H := by
  have h1 := basesW_le H Cm
  have h2 := ds_sq_le H
  have h3 := kmm_le H
  have h4 := cntX_le H
  have h5 : frontCnt H * frontX H ≤ frontWork H := by
    have := cnt_four H
    calc frontCnt H * frontX H ≤ frontCnt H * frontCnt H * frontX H :=
          Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by omega))
      _ ≤ frontWork H := h4
  have h6 : Cp * (H.C.K₁ + H.C.K₂ + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) ≤
      4 * Cp * frontWork H := by
    calc _ ≤ Cp * (4 * (frontCnt H * frontX H)) := Nat.mul_le_mul_left _ h3
      _ ≤ Cp * (4 * frontWork H) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h5)
      _ = 4 * Cp * frontWork H := by ring
  simp only [muxPinsW]
  nlinarith

/-- **Selector output-pins twin `muxPins_twin'`** for `(H.F.layout.mux b H.ds).pins`. -/
theorem muxPins_twin' : ∃ (T : LProg) (C : ℕ), ∀ (C₀ n p i : ℕ) (H : ChildFrame C₀ n p i (final C₀ n p))
    (aK aU aS b : ℕ), FrontOK H →
    IsTwin T 40 (fun xs mm => xs = frontArgs H aK aU ++ [(aS : ℤ), (b : ℤ)] ∧
        BuildQ H aK aU aS (frontArgs H aK aU ++ [(aS : ℤ)]) mm)
      (fun _ _ => encL (H.F.layout.mux b H.ds).pins)
      (fun _ => C * frontWork H)
      (fun _ => (frontNum H + b + C * frontWork H).size + frontLit H + C) := by
  obtain ⟨Tm, Cm, hm⟩ := BuildB.make_from_components
  obtain ⟨TP, Cp, hp⟩ := ScreenTwin.muxPins_twin'
  exact ⟨muxPinsP (basesP Tm) TP, Cm + 4 * Cp + 200, fun C₀ n p i H aK aU aS b hOK =>
    wmono (muxPins_core H aK aU aS b (hm C₀ n p i H aK aU aS hOK) hp _ le_rfl) (muxPinsW_le H Cm Cp) le_rfl⟩

/-- The statement is the target one. -/
example : FrontTwin.muxPins_twin_stmt := muxPins_twin'

end HorW

end FrontTwin

end RandomSubcubic

end LinearQuerySynthesis


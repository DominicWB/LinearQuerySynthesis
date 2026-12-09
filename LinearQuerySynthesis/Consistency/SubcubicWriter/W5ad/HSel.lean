import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ac.LanePublic
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ah.Mux
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ad.HLay

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-!
`(H.F.layout.mux b H.ds).gs = batch.gs ++ WiredChoice.gates t m lanes`: the program writes the bases
(`HBases`), then every candidate's gates (`make_twin_explicit` at its base), copies every lane
(`lane_twin_explicit`) to the heap and calls `mux_twin`. This yields the level selector-gates
twin `selGates_twin` with a one-size bit bound (the own bound is a sum of two sizes, see `HMux.lean`).
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace FrontTwin

namespace HorW

open IBC IBC.LP SLC TwinRC HornerTwin OracleRecords RecursiveSchedule RecordRoot
open IBC.LP.HorE Exec Gen

section Shapes

variable {C₀ n p i : ℕ}

/-- The candidate-lane twin contract (`lane_twin_explicit`) at one front. -/
abbrev LaneTwin (Tl : LProg) (Cl : ℕ) (H : ChildFrame C₀ n p i (final C₀ n p)) (aK aU aS : ℕ) : Prop :=
  IsTwin Tl 41 (fun xs mm => ∃ (ys : List ℤ) (b j : ℕ), xs = ys ++ [(b : ℤ), (j : ℤ)] ∧
      BuildQ H aK aU aS ys mm ∧ j < H.ds.length)
    (fun xs _ => encL (ScreenTwin.encLane ((H.F.layout.make (TW5.px xs 39)
      (H.ds.getD (TW5.px xs 40) 0)).lane (H.ds.getD (TW5.px xs 40) 0))))
    (fun _ => Cl * candW H)
    (fun xs => (frontNum H + TW5.px xs 39 + Cl * candW H).size + frontLit H + Cl)

theorem laneE {H : ChildFrame C₀ n p i (final C₀ n p)} {aK aU aS : ℕ} {Tl : LProg} {Cl : ℕ}
    (h : LaneTwin Tl Cl H aK aU aS) (b j : ℕ) (hj : j < H.ds.length) :
    IsTwin Tl 41 (fun ys m => ys = frontArgs H aK aU ++ [(aS : ℤ), (b : ℤ), (j : ℤ)] ∧ BQ H aK aU aS m)
      (fun _ _ => encL (ScreenTwin.encLane ((H.F.layout.make b (H.ds.getD j 0)).lane (H.ds.getD j 0))))
      (fun _ => Cl * candW H) (fun _ => (frontNum H + b + Cl * candW H).size + frontLit H + Cl) := by
  have e39 : TW5.px (frontArgs H aK aU ++ [(aS : ℤ), (b : ℤ), (j : ℤ)]) 39 = b :=
    px_fa _ 39 b (by norm_num) rfl
  have e40 : TW5.px (frontArgs H aK aU ++ [(aS : ℤ), (b : ℤ), (j : ℤ)]) 40 = j :=
    px_fa _ 40 j (by norm_num) rfl
  refine TW5.weaken h ?_ ?_ ?_ ?_
  · rintro xs m - ⟨rfl, hq⟩
    exact ⟨frontArgs H aK aU ++ [(aS : ℤ)], b, j, by simp, hq, hj⟩
  · rintro xs m - ⟨rfl, -⟩
    rw [e39, e40]
  · intros; exact le_rfl
  · rintro xs m - ⟨rfl, -⟩
    rw [e39]

end Shapes

/--  The shape of `mux_twin`. -/
abbrev MuxTwin (TX : LProg) (Cx : ℕ) : Prop := ∀ (K t m : ℕ) (ls : List (WiredChoice.Lane K)) (aL : ℕ),
    (∀ l ∈ ls, l.payload.length = m) →
    IsTwin TX 5 (fun xs mem => xs = [(t : ℤ), (K : ℤ), (m : ℤ), (aL : ℤ), (ls.length : ℤ)] ∧
        HeapAt mem aL (encL (ls.flatMap ScreenTwin.encLane)))
      (fun _ _ => encGtL (WiredChoice.gates t m ls))
      (fun _ => Cx * (ls.length + 1) * (K + m + 1))
      (fun _ => (t + 3 * (K + m + 1) * (ls.length + 1)).size + Cx)

theorem encLane_length {K : ℕ} (l : WiredChoice.Lane K) :
    (ScreenTwin.encLane l).length = 1 + K + l.payload.length := by
  simp [ScreenTwin.encLane]; omega

theorem encGtL_flatMap {α : Type} (l : List α) (f : α → List Gt) :
    encGtL (l.flatMap f) = l.flatMap fun x => encGtL (f x) := by
  simp only [encGtL, List.flatMap_assoc]

theorem encL_flatMap {α : Type} (l : List α) (f : α → List ℕ) :
    encL (l.flatMap f) = l.flatMap fun x => encL (f x) := by
  simp only [encL, List.map_flatMap]

/-- The candidate loop (level `48`: index `j`; `49` = address of base `j`, `50` = base `j`). -/
def candLoop (T : LProg) : LProg :=
  .loop (.var 26) (.bind .add (.var 42) (.var 48) (.hget (.var 49) (T.call 41 51 (idArgs 39 ++ [.var 50, .var 48]))))

/-- After the bases are on the heap: `t` (44), `m` (47), the candidates' gates, the lanes to the heap
(`48`–`50`), the selector's gates. -/
def selBody (Tm Tl TX : LProg) : LProg :=
  .bind .add (.var 42) (.var 26)
    (.hget (.var 43)
      (.bind .mul (.var 1) (.var 1)
        (.bind .mul (.var 45) (.var 20)
          (.bind .add (.var 46) (.var 46)
            (.seq (candLoop Tm)
              (matP 48 (shiftP (candLoop Tl) 48 1) (TX.call 5 51 [.var 44, .var 25, .var 47, .var 50, .var 26])))))))

/-- **The selector's gates** over `frontArgs ++ [aS, b]`. -/
def selP (Tm Tl TX : LProg) : LProg := matP 40 (shiftP (basesP Tm) 40 1) (selBody Tm Tl TX)

theorem lanes_enc_length {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p)) (b : ℕ) :
    ((encL ((WiredScreenBank.batch H.F.layout.make b H.ds).lanes.flatMap ScreenTwin.encLane))).length = H.ds.length * (1 + (H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW) := by
  have hpay : ∀ l ∈ (WiredScreenBank.batch H.F.layout.make b H.ds).lanes, l.payload.length = WiredChoice.matrixWidth H.d H.F.layout.outW := lanes_payload H.F.layout b H.ds
  simp only [encL, List.length_map, List.length_flatMap]
  rw [List.map_congr_left (fun l hl => by rw [encLane_length, hpay l hl])]
  simp [batch_lanes_length]

theorem mux_gs_eq {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p)) (b : ℕ) :
    encGtL (H.F.layout.mux b H.ds).gs =
      (List.range H.ds.length).flatMap (fun j => encGtL (H.F.layout.make (bseq H.F.layout.make b H.ds j) (H.ds.getD j 0)).gs) ++
        encGtL (WiredChoice.gates (bseq H.F.layout.make b H.ds H.ds.length) (WiredChoice.matrixWidth H.d H.F.layout.outW) (WiredScreenBank.batch H.F.layout.make b H.ds).lanes) := by
  simp only [WiredScreenCandidate.Public.mux, WiredScreenBank.choose]
  rw [batch_len]
  simp only [encGtL, List.flatMap_append]
  rw [batch_gs, List.flatMap_assoc]
  rfl

theorem lanes_eq {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p)) (b : ℕ) :
    (List.range H.ds.length).flatMap (fun j => encL (ScreenTwin.encLane
      ((H.F.layout.make (bseq H.F.layout.make b H.ds j) (H.ds.getD j 0)).lane (H.ds.getD j 0)))) = (encL ((WiredScreenBank.batch H.F.layout.make b H.ds).lanes.flatMap ScreenTwin.encLane)) := by
  rw [batch_lanes, List.flatMap_map, encL_flatMap]

/-- The work of `selP`. -/
def selW (Cm Cl Cx D c K m : ℕ) : ℕ :=
  basesW Cm D c + 7 * (D + 1) + (1 + (2 + (1 + (1 + (1 + ((2 + D * (1 + (2 + Cm * c) + 2)) +
    ((2 + D * (1 + (2 + Cl * c) + 2)) + 7 * (D * (1 + K + m)) + Cx * (D + 1) * (K + m + 1) + 10))))))) + 10

theorem sel_core {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p)) (aK aU aS b : ℕ)
    {Tm Tl TX : LProg} {Cm Cl Cx : ℕ} (hm : MakeTwin Tm Cm H aK aU aS) (hl : LaneTwin Tl Cl H aK aU aS)
    (hx : MuxTwin TX Cx) (C : ℕ) (hC : 2 * Cm + Cl + 4 * Cx + 300 ≤ C) :
    IsTwin (selP Tm Tl TX) 40
      (fun ys m => ys = frontArgs H aK aU ++ [(aS : ℤ), (b : ℤ)] ∧ BQ H aK aU aS m)
      (fun _ _ => encGtL (H.F.layout.mux b H.ds).gs)
      (fun _ => selW Cm Cl Cx H.ds.length (candW H) (H.C.K₁ + H.C.K₂) (WiredChoice.matrixWidth H.d H.F.layout.outW))
      (fun _ => horB H b C) := by
  have hQ : HP (BQ H aK aU aS) := hp_buildQ H aK aU aS _
  have hE : (frontArgs H aK aU ++ [(aS : ℤ), (b : ℤ)]).length = 40 := by simp [frontArgs_length]
  have hol : (bst H.F.layout.make b H.ds H.ds.length).length = H.ds.length + 1 := bst_length _ _ _ _
  have hlsl : (WiredScreenBank.batch H.F.layout.make b H.ds).lanes.length = H.ds.length := batch_lanes_length _ _ _
  have hpay : ∀ l ∈ (WiredScreenBank.batch H.F.layout.make b H.ds).lanes, l.payload.length = WiredChoice.matrixWidth H.d H.F.layout.outW := lanes_payload H.F.layout b H.ds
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
  have hbody : ∀ a : ℕ, IsTwin (selBody Tm Tl TX) 43
      (fun ys m => ys = frontArgs H aK aU ++ [(aS : ℤ), (b : ℤ)] ++ [((bst H.F.layout.make b H.ds H.ds.length).length : ℤ), ((a + (bst H.F.layout.make b H.ds H.ds.length).length : ℕ) : ℤ), (a : ℤ)] ∧ (fun m => BQ H aK aU aS m ∧ HeapAt m a (bst H.F.layout.make b H.ds H.ds.length)) m)
      (fun _ _ => (List.range H.ds.length).flatMap (fun j => encGtL (H.F.layout.make (bseq H.F.layout.make b H.ds j) (H.ds.getD j 0)).gs) ++
        encGtL (WiredChoice.gates (bseq H.F.layout.make b H.ds H.ds.length) (WiredChoice.matrixWidth H.d H.F.layout.outW) (WiredScreenBank.batch H.F.layout.make b H.ds).lanes))
      (fun _ => 1 + (2 + (1 + (1 + (1 + ((2 + H.ds.length * (1 + (2 + Cm * candW H) + 2)) +
        ((2 + H.ds.length * (1 + (2 + Cl * candW H) + 2)) + 7 * (encL ((WiredScreenBank.batch H.F.layout.make b H.ds).lanes.flatMap ScreenTwin.encLane)).length +
          Cx * ((WiredScreenBank.batch H.F.layout.make b H.ds).lanes.length + 1) * (H.C.K₁ + H.C.K₂ + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) + 10)))))))
      (fun _ => horB H b C) := by
    intro a
    have hP : HP (fun m => BQ H aK aU aS m ∧ HeapAt m a (bst H.F.layout.make b H.ds H.ds.length)) := hQ.and (hp_heapAt _ _)
    -- one candidate: its base from the heap, then the builder's twin
    have cand : ∀ (T : LProg) (o : ℕ → List ℤ) (Ct : ℕ),
        (∀ j, j < H.ds.length → IsTwin T 41
          (fun ys m => ys = frontArgs H aK aU ++ [(aS : ℤ), (bseq H.F.layout.make b H.ds j : ℤ), (j : ℤ)] ∧ BQ H aK aU aS m)
          (fun _ _ => o j) (fun _ => Ct * candW H)
          (fun _ => (frontNum H + bseq H.F.layout.make b H.ds j + Ct * candW H).size + frontLit H + Ct)) →
        Cm + Ct + 4 ≤ C →
        ∀ j < H.ds.length, IsTwin (.bind .add (.var 42) (.var 48) (.hget (.var 49)
            (T.call 41 51 (idArgs 39 ++ [.var 50, .var 48])))) 49
          (fun ys m => ys = frontArgs H aK aU ++ [(aS : ℤ), (b : ℤ)] ++ [((bst H.F.layout.make b H.ds H.ds.length).length : ℤ), ((a + (bst H.F.layout.make b H.ds H.ds.length).length : ℕ) : ℤ), (a : ℤ)] ++ [((a + H.ds.length : ℕ) : ℤ)] ++ [((bseq H.F.layout.make b H.ds H.ds.length : ℕ) : ℤ)] ++ [((H.d * H.d : ℕ) : ℤ)] ++ [((H.d * H.d * H.F.layout.outW : ℕ) : ℤ)] ++ [((WiredChoice.matrixWidth H.d H.F.layout.outW : ℕ) : ℤ)] ++ [((j : ℕ) : ℤ)] ∧ (fun m => BQ H aK aU aS m ∧ HeapAt m a (bst H.F.layout.make b H.ds H.ds.length)) m) (fun _ _ => o j)
          (fun _ => 1 + (2 + Ct * candW H)) (fun _ => horB H b C) := by
      intro T o Ct hT hCt j hj
      have hc := callE (k := 51) (P := (fun m => BQ H aK aU aS m ∧ HeapAt m a (bst H.F.layout.make b H.ds H.ds.length))) (B := horB H b C)
        (L := frontArgs H aK aU ++ [(aS : ℤ), (b : ℤ)] ++ [((bst H.F.layout.make b H.ds H.ds.length).length : ℤ), ((a + (bst H.F.layout.make b H.ds H.ds.length).length : ℕ) : ℤ), (a : ℤ)] ++ [((a + H.ds.length : ℕ) : ℤ)] ++ [((bseq H.F.layout.make b H.ds H.ds.length : ℕ) : ℤ)] ++ [((H.d * H.d : ℕ) : ℤ)] ++ [((H.d * H.d * H.F.layout.outW : ℕ) : ℤ)] ++ [((WiredChoice.matrixWidth H.d H.F.layout.outW : ℕ) : ℤ)] ++ [((j : ℕ) : ℤ)] ++ [((a + j : ℕ) : ℤ)] ++ [((bseq H.F.layout.make b H.ds j : ℕ) : ℤ)])
        (hT j hj) (args := idArgs 39 ++ [.var 50, .var 48]) (by simp [idArgs_length])
        (ws_args39 51 _ (by norm_num) (by simp [Atom.WS]))
        (fun a ha => by rw [lmax_args39 _ (by simp [Atom.lmax]) a ha]; omega)
        (fun m hpm => by
          have h1 := bseq_le_work hm hpm.1 b j hj.le
          have hb := (bseq_le_of hm hpm.1 b j hj.le)
          have h2 : (j + 1) * (Cm * candW H) ≤ Cm * frontWork H := by
            calc (j + 1) * (Cm * candW H) ≤ (H.ds.length + 1) * (Cm * candW H) :=
                  Nat.mul_le_mul_right _ (by omega)
              _ = Cm * ((H.ds.length + 1) * candW H) := by ring
              _ ≤ Cm * frontWork H := Nat.mul_le_mul_left _ (ds_candW_le H)
          have h3 : Ct * candW H ≤ Ct * frontWork H := Nat.mul_le_mul_left _ (candW_le H)
          have h4 : Cm * frontWork H + Ct * frontWork H ≤ C * frontWork H := by
            rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)
          unfold horB
          have := Nat.size_le_size (show frontNum H + bseq H.F.layout.make b H.ds j + Ct * candW H ≤
            frontNum H + b + C * frontWork H by rw [Nat.succ_mul] at h2; nlinarith)
          omega)
        (by
          simp only [List.append_assoc, List.cons_append, List.nil_append]
          rw [argVals, List.map_append, ← argVals, argVals_fa39]
          fsimp_hb)
        (fun _ hpm => hpm.1)
      have hg := hgetE (L := frontArgs H aK aU ++ [(aS : ℤ), (b : ℤ)] ++ [((bst H.F.layout.make b H.ds H.ds.length).length : ℤ), ((a + (bst H.F.layout.make b H.ds H.ds.length).length : ℕ) : ℤ), (a : ℤ)] ++ [((a + H.ds.length : ℕ) : ℤ)] ++ [((bseq H.F.layout.make b H.ds H.ds.length : ℕ) : ℤ)] ++ [((H.d * H.d : ℕ) : ℤ)] ++ [((H.d * H.d * H.F.layout.outW : ℕ) : ℤ)] ++ [((WiredChoice.matrixWidth H.d H.F.layout.outW : ℕ) : ℤ)] ++ [((j : ℕ) : ℤ)] ++ [((a + j : ℕ) : ℤ)]) (a := .var 49) (x := ((bseq H.F.layout.make b H.ds j : ℕ) : ℤ))
        (by simp [Atom.WS])
        (fun m hpm => by
          have e : (Atom.var 49).ev (frontArgs H aK aU ++ [(aS : ℤ), (b : ℤ)] ++ [((bst H.F.layout.make b H.ds H.ds.length).length : ℤ), ((a + (bst H.F.layout.make b H.ds H.ds.length).length : ℕ) : ℤ), (a : ℤ)] ++ [((a + H.ds.length : ℕ) : ℤ)] ++ [((bseq H.F.layout.make b H.ds H.ds.length : ℕ) : ℤ)] ++ [((H.d * H.d : ℕ) : ℤ)] ++ [((H.d * H.d * H.F.layout.outW : ℕ) : ℤ)] ++ [((WiredChoice.matrixWidth H.d H.F.layout.outW : ℕ) : ℤ)] ++ [((j : ℕ) : ℤ)] ++ [((a + j : ℕ) : ℤ)]) = ((a + j : ℕ) : ℤ) := by fsimp_hb
          rw [e, Int.toNat_natCast]
          have hc := heapAt_cell hpm.2 (j := j) (by rw [hol]; omega)
          exact ⟨hc.1, hc.2.trans (bst_getD _ b H.ds _ _ hj.le)⟩) hc
      exact bindE (L := frontArgs H aK aU ++ [(aS : ℤ), (b : ℤ)] ++ [((bst H.F.layout.make b H.ds H.ds.length).length : ℤ), ((a + (bst H.F.layout.make b H.ds H.ds.length).length : ℕ) : ℤ), (a : ℤ)] ++ [((a + H.ds.length : ℕ) : ℤ)] ++ [((bseq H.F.layout.make b H.ds H.ds.length : ℕ) : ℤ)] ++ [((H.d * H.d : ℕ) : ℤ)] ++ [((H.d * H.d * H.F.layout.outW : ℕ) : ℤ)] ++ [((WiredChoice.matrixWidth H.d H.F.layout.outW : ℕ) : ℤ)] ++ [((j : ℕ) : ℤ)]) (o := .add) (a := .var 42) (b := .var 48) (x := ((a + j : ℕ) : ℤ))
        (by simp [Atom.WS]) (by simp [Atom.WS]) (by fsimp_hb)
        (bda (fun m hpm => by have h := hpm.2.1; rw [hol] at h; omega)) hg
    have hloopM := loopE (k := 48) (L := frontArgs H aK aU ++ [(aS : ℤ), (b : ℤ)] ++ [((bst H.F.layout.make b H.ds H.ds.length).length : ℤ), ((a + (bst H.F.layout.make b H.ds H.ds.length).length : ℕ) : ℤ), (a : ℤ)] ++ [((a + H.ds.length : ℕ) : ℤ)] ++ [((bseq H.F.layout.make b H.ds H.ds.length : ℕ) : ℤ)] ++ [((H.d * H.d : ℕ) : ℤ)] ++ [((H.d * H.d * H.F.layout.outW : ℕ) : ℤ)] ++ [((WiredChoice.matrixWidth H.d H.F.layout.outW : ℕ) : ℤ)]) (P := (fun m => BQ H aK aU aS m ∧ HeapAt m a (bst H.F.layout.make b H.ds H.ds.length))) (c := .var 26) (K := H.ds.length)
      (B := horB H b C) hP (by simp only [List.length_append, List.length_cons, List.length_nil, frontArgs_length]) (by simp [Atom.WS]) (by fsimp_hb) (by simp [Atom.lmax])
      (by
        simp only [LProg.WS, Atom.WS]
        refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
        simpa using ws_call (k := 41) (d := 51) (args := idArgs 39 ++ [.var 50, .var 48])
          (by simp [idArgs_length]) (ws_args39 51 _ (by norm_num) (by simp [Atom.WS])) Tm 0 (by simpa using hm.ws))
      (cand Tm (fun j => encGtL (H.F.layout.make (bseq H.F.layout.make b H.ds j) (H.ds.getD j 0)).gs) Cm
        (fun j hj => makeE hm _ j hj) (by omega))
    have hloopL := loopE (k := 48) (L := frontArgs H aK aU ++ [(aS : ℤ), (b : ℤ)] ++ [((bst H.F.layout.make b H.ds H.ds.length).length : ℤ), ((a + (bst H.F.layout.make b H.ds H.ds.length).length : ℕ) : ℤ), (a : ℤ)] ++ [((a + H.ds.length : ℕ) : ℤ)] ++ [((bseq H.F.layout.make b H.ds H.ds.length : ℕ) : ℤ)] ++ [((H.d * H.d : ℕ) : ℤ)] ++ [((H.d * H.d * H.F.layout.outW : ℕ) : ℤ)] ++ [((WiredChoice.matrixWidth H.d H.F.layout.outW : ℕ) : ℤ)]) (P := (fun m => BQ H aK aU aS m ∧ HeapAt m a (bst H.F.layout.make b H.ds H.ds.length))) (c := .var 26) (K := H.ds.length)
      (B := horB H b C) hP (by simp only [List.length_append, List.length_cons, List.length_nil, frontArgs_length]) (by simp [Atom.WS]) (by fsimp_hb) (by simp [Atom.lmax])
      (by
        simp only [LProg.WS, Atom.WS]
        refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
        simpa using ws_call (k := 41) (d := 51) (args := idArgs 39 ++ [.var 50, .var 48])
          (by simp [idArgs_length]) (ws_args39 51 _ (by norm_num) (by simp [Atom.WS])) Tl 0 (by simpa using hl.ws))
      (cand Tl (fun j => encL (ScreenTwin.encLane ((H.F.layout.make (bseq H.F.layout.make b H.ds j) (H.ds.getD j 0)).lane
          (H.ds.getD j 0)))) Cl (fun j hj => laneE hl _ j hj) (by omega))
    have hloopL' := omono hloopL (lanes_eq H b)
    have hmux : ∀ aL : ℕ, IsTwin (TX.call 5 51 [.var 44, .var 25, .var 47, .var 50, .var 26]) 51
        (fun ys m => ys = frontArgs H aK aU ++ [(aS : ℤ), (b : ℤ)] ++ [((bst H.F.layout.make b H.ds H.ds.length).length : ℤ), ((a + (bst H.F.layout.make b H.ds H.ds.length).length : ℕ) : ℤ), (a : ℤ)] ++ [((a + H.ds.length : ℕ) : ℤ)] ++ [((bseq H.F.layout.make b H.ds H.ds.length : ℕ) : ℤ)] ++ [((H.d * H.d : ℕ) : ℤ)] ++ [((H.d * H.d * H.F.layout.outW : ℕ) : ℤ)] ++ [((WiredChoice.matrixWidth H.d H.F.layout.outW : ℕ) : ℤ)] ++ [((encL ((WiredScreenBank.batch H.F.layout.make b H.ds).lanes.flatMap ScreenTwin.encLane)).length : ℤ), ((aL + (encL ((WiredScreenBank.batch H.F.layout.make b H.ds).lanes.flatMap ScreenTwin.encLane)).length : ℕ) : ℤ), (aL : ℤ)] ∧ ((fun m => BQ H aK aU aS m ∧ HeapAt m a (bst H.F.layout.make b H.ds H.ds.length)) m ∧ HeapAt m aL (encL ((WiredScreenBank.batch H.F.layout.make b H.ds).lanes.flatMap ScreenTwin.encLane))))
        (fun _ _ => encGtL (WiredChoice.gates (bseq H.F.layout.make b H.ds H.ds.length) (WiredChoice.matrixWidth H.d H.F.layout.outW) (WiredScreenBank.batch H.F.layout.make b H.ds).lanes))
        (fun _ => Cx * ((WiredScreenBank.batch H.F.layout.make b H.ds).lanes.length + 1) * (H.C.K₁ + H.C.K₂ + WiredChoice.matrixWidth H.d H.F.layout.outW + 1)) (fun _ => horB H b C) := by
      intro aL
      have hX5 := TW5.weaken (hx (H.C.K₁ + H.C.K₂) (bseq H.F.layout.make b H.ds H.ds.length) (WiredChoice.matrixWidth H.d H.F.layout.outW) (WiredScreenBank.batch H.F.layout.make b H.ds).lanes aL hpay)
        (pre' := fun ys mem => ys = [((bseq H.F.layout.make b H.ds H.ds.length : ℕ) : ℤ), ((H.C.K₁ + H.C.K₂ : ℕ) : ℤ), ((WiredChoice.matrixWidth H.d H.F.layout.outW : ℕ) : ℤ), (aL : ℤ),
          ((WiredScreenBank.batch H.F.layout.make b H.ds).lanes.length : ℤ)] ∧ HeapAt mem aL (encL ((WiredScreenBank.batch H.F.layout.make b H.ds).lanes.flatMap ScreenTwin.encLane)))
        (fun _ _ _ h => h) (fun _ _ _ _ => rfl) (fun _ _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
      refine callE hX5 rfl (by simp [Atom.WS]) (by simp [Atom.lmax]) ?_ ?_ (fun _ h => h.2)
      · intro m hpm
        have h1' := bseq_le_work hm hpm.1.1 b H.ds.length le_rfl
        refine size_le_horB H b C _ _ ?_ (by omega)
        have e1 : 3 * (H.C.K₁ + H.C.K₂ + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * ((WiredScreenBank.batch H.F.layout.make b H.ds).lanes.length + 1) ≤ 12 * frontWork H := by
          rw [hlsl]
          have hD1 : H.ds.length + 1 ≤ frontCnt H := by have := cnt_ds H; omega
          calc 3 * (H.C.K₁ + H.C.K₂ + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) * (H.ds.length + 1) ≤
                3 * (4 * (frontCnt H * frontX H)) * frontCnt H :=
                Nat.mul_le_mul (Nat.mul_le_mul_left _ hkmm) hD1
            _ = 12 * (frontCnt H * frontCnt H * frontX H) := by ring
            _ ≤ 12 * frontWork H := Nat.mul_le_mul_left _ hcx
        have e2 : Cm * frontWork H + 12 * frontWork H ≤ C * frontWork H := by
          rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)
        omega
      · fsimp0_hb
        simp only [hlsl]
    have hP48 : HP (fun m => BQ H aK aU aS m ∧ HeapAt m a (bst H.F.layout.make b H.ds H.ds.length)) := hP
    have hmat := matE (k := 48) hP48 (by simp [frontArgs_length]) hloopL' hmux
    have hseq := seqE hP hloopM hmat
    have h5 := bindE (L := frontArgs H aK aU ++ [(aS : ℤ), (b : ℤ)] ++ [((bst H.F.layout.make b H.ds H.ds.length).length : ℤ), ((a + (bst H.F.layout.make b H.ds H.ds.length).length : ℕ) : ℤ), (a : ℤ)] ++ [((a + H.ds.length : ℕ) : ℤ)] ++ [((bseq H.F.layout.make b H.ds H.ds.length : ℕ) : ℤ)] ++ [((H.d * H.d : ℕ) : ℤ)] ++ [((H.d * H.d * H.F.layout.outW : ℕ) : ℤ)]) (o := .add) (a := .var 46) (b := .var 46) (x := ((WiredChoice.matrixWidth H.d H.F.layout.outW : ℕ) : ℤ))
      (by simp [Atom.WS]) (by simp [Atom.WS]) (by simp only [WiredChoice.matrixWidth]; fsimp_hb)
      (natB_hor H b C _ (fun _ _ => by
        have : WiredChoice.matrixWidth H.d H.F.layout.outW ≤ 2 * frontX H := by simp only [WiredChoice.matrixWidth]; nlinarith
        have : 2 * frontWork H ≤ C * frontWork H := Nat.mul_le_mul_right _ (by omega)
        omega)) hseq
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
  refine wmono (omono hm' (mux_gs_eq H b).symm) ?_ le_rfl
  simp only [selW, hol, lanes_enc_length, hlsl]
  ring_nf
  omega

theorem selW_le {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p)) (Cm Cl Cx : ℕ) :
    selW Cm Cl Cx H.ds.length (candW H) (H.C.K₁ + H.C.K₂) (WiredChoice.matrixWidth H.d H.F.layout.outW) ≤
      (2 * Cm + Cl + 4 * Cx + 300) * frontWork H := by
  have h1 := basesW_le H Cm
  have h2 := ds_sq_le H
  have h3 := kmm_le H
  have h4 := cntX_le H
  have h5 := ds_cm_le H Cm
  have h6 := ds_cm_le H Cl
  have h0 := one_le_work H
  have hD1 : H.ds.length + 1 ≤ frontCnt H := by have := cnt_ds H; omega
  have h7 : (H.ds.length + 1) * (H.C.K₁ + H.C.K₂ + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) ≤ 4 * frontWork H := by
    calc _ ≤ frontCnt H * (4 * (frontCnt H * frontX H)) := Nat.mul_le_mul hD1 h3
      _ = 4 * (frontCnt H * frontCnt H * frontX H) := by ring
      _ ≤ 4 * frontWork H := Nat.mul_le_mul_left _ h4
  have h8 : Cx * (H.ds.length + 1) * (H.C.K₁ + H.C.K₂ + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) ≤ 4 * Cx * frontWork H := by
    calc _ = Cx * ((H.ds.length + 1) * (H.C.K₁ + H.C.K₂ + WiredChoice.matrixWidth H.d H.F.layout.outW + 1)) := by ring
      _ ≤ Cx * (4 * frontWork H) := Nat.mul_le_mul_left _ h7
      _ = 4 * Cx * frontWork H := by ring
  have h9 : H.ds.length * (1 + (H.C.K₁ + H.C.K₂) + WiredChoice.matrixWidth H.d H.F.layout.outW) ≤ 4 * frontWork H := by
    calc _ ≤ (H.ds.length + 1) * (H.C.K₁ + H.C.K₂ + WiredChoice.matrixWidth H.d H.F.layout.outW + 1) := Nat.mul_le_mul (by omega) (by omega)
      _ ≤ 4 * frontWork H := h7
  simp only [selW]
  nlinarith

/-- **The selector's gates** `(H.F.layout.mux b H.ds).gs` (the first part of `circ`). -/
theorem selGates_twin : ∃ (T : LProg) (C : ℕ), ∀ (C₀ n p i : ℕ) (H : ChildFrame C₀ n p i (final C₀ n p))
    (aK aU aS b : ℕ), FrontOK H →
    IsTwin T 40 (fun xs mm => xs = frontArgs H aK aU ++ [(aS : ℤ), (b : ℤ)] ∧
        BuildQ H aK aU aS (frontArgs H aK aU ++ [(aS : ℤ)]) mm)
      (fun _ _ => encGtL (H.F.layout.mux b H.ds).gs)
      (fun _ => C * frontWork H)
      (fun _ => (frontNum H + b + C * frontWork H).size + frontLit H + C) := by
  obtain ⟨Tm, Cm, hm⟩ := BuildB.make_from_components
  obtain ⟨Tl, Cl, hl⟩ := BuildB.lane_from_components
  obtain ⟨TX, Cx, hx⟩ := ScreenTwin.mux_twin'
  exact ⟨selP Tm Tl TX, 2 * Cm + Cl + 4 * Cx + 300, fun C₀ n p i H aK aU aS b hOK =>
    wmono (sel_core H aK aU aS b (hm C₀ n p i H aK aU aS hOK) (hl C₀ n p i H aK aU aS hOK) hx _ le_rfl)
      (selW_le H Cm Cl Cx) le_rfl⟩

end HorW

end FrontTwin

end RandomSubcubic

end LinearQuerySynthesis


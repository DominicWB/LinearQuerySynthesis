import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ac.BTwin

set_option autoImplicit false

/-!
`make_pt`, `lane_pt`: the builder at one candidate (`X0`, `Q0`). `lift41`: from every candidate
`j < |ds|` and base `b` to the candidate precondition (`BuildQ`, `k0 = 39`). `make_twin_of`,
`lane_twin_of`: the interface statements `make_twin_S`, `lane_twin_S` from the candidate-row and kernel-twin
interface hypotheses they use, with the explicit constants
`C = 128 (Cd + Ca + Cp + Cb + 1)` (gates) and `C = 128 (Cd + Ca + Cp + Cf + Cg + 1)` (lane).
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace FrontTwin

namespace BuildB

open IBC IBC.LP IBC.LP.BuildB IBC.LP.TW5 SLC TwinRC HornerTwin OracleRecords RecursiveSchedule RecordRoot
open ComplexFeedbackInput ComplexWireChain

noncomputable section

variable {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p)) (aK aU aS b j : ℕ)

section One

variable {Tdec Tfront Tport Tcomp Tflag Tfull : LProg} {Cd Ca Cp Cb Cg Cf : ℕ}

/-- The prefix's own work. -/
theorem pre_work (Cd Ca Cp : ℕ) :
    42 + 11 * H.C.drop (i + 1) + Cd * (stp H + 1) * (KK H + 1) + Ca * RowsTwin.candWork (LL H b j) (stp H) +
      Cp * RowsTwin.candWork (LL H b j) (stp H) + 7 * (portV H b j).length ≤
    42 * candW H + 11 * candW H + 2 * (Cd * candW H) + 32 * (Ca * candW H) + 32 * (Cp * candW H) +
      28 * candW H := by
  have s1 := (dim_ge H).2
  have s2 := fd_le H
  have c1 : Cd * (stp H + 1) * (KK H + 1) ≤ 2 * (Cd * candW H) :=
    calc Cd * (stp H + 1) * (KK H + 1) = Cd * ((stp H + 1) * (KK H + 1)) := by ring
      _ ≤ Cd * (2 * candW H) := cmul Cd (cnt2_le H)
      _ = 2 * (Cd * candW H) := by ring
  have c2 := mul32 H Ca (candWork_le H b j)
  have c3 := mul32 H Cp (candWork_le H b j)
  have c4 := portV_le H b j
  have c5 := (candW_ge H).2.1
  omega

/-- **The gates of candidate `j` at base `b`.** -/
theorem make_pt (hok : FrontOK H) (hj : j < H.ds.length) (hdec : DecH Tdec Cd) (hfront : FrontH Tfront Ca)
    (hport : PortH Tport Cp) (hcomp : CompH Tcomp Cb) :
    PT (makeP Tdec Tfront Tport Tcomp) (X0 H aK aU aS b j) (Q0 H aK aU aS)
      (encGtL (H.F.layout.make b (H.ds.getD j 0)).gs) (128 * (Cd + Ca + Cp + Cb + 1) * candW H)
      (Btot H b (128 * (Cd + Ca + Cp + Cb + 1))) := by
  have hK : 128 * (Cd + Ca + Cp + 1) ≤ 128 * (Cd + Ca + Cp + Cb + 1) := by omega
  have kexp : 128 * (Cd + Ca + Cp + Cb + 1) * candW H = 128 * (Cd * candW H) + 128 * (Ca * candW H) +
      128 * (Cp * candW H) + 128 * (Cb * candW H) + 128 * candW H := by ring
  have cw1 := (candW_ge H).2.1
  have hfr := fr_le H b j hfront
  have c2 := mul32 H Ca (candWork_le H b j)
  have kl := (ker_le H).1
  have dw := dimW_le H (scrW_le H j) (k := 2) (by omega)
  have wc : Cb * ((power H.C i + 1) * ((H.F.K.k ^ H.F.K.h + 1) ^ 2 * (H.F.K.W + 1) + H.F.K.gs.length) +
      (H.C.drop (i + 1) + 1) * (scrW H j + 1) ^ 2) ≤ 2 * (Cb * candW H) :=
    calc _ ≤ Cb * (2 * candW H) := cmul Cb (by omega)
      _ = 2 * (Cb * candW H) := by ring
  have htail : ∀ aR aA, PT (.seq (Tfront.call 18 61 candA) (Tcomp.call 14 61 compA))
      (L6 H aK aU aS b j aR aA) (Q2 H aK aU aS b j aR aA)
      (frV H b j ++ encGtL (WiredScreen.complete H.F.K (b + fr H b j) 0 1 H.F.layout.padded (LL H b j).P
        (power H.C i) (H.C.testBits i) (H.F.layout.work (cu H j)) H.F.layout.c).1)
      (Ca * RowsTwin.candWork (LL H b j) (stp H) + Cb * ((power H.C i + 1) * ((H.F.K.k ^ H.F.K.h + 1) ^ 2 *
        (H.F.K.W + 1) + H.F.K.gs.length) + (H.C.drop (i + 1) + 1) * (scrW H j + 1) ^ 2))
      (Btot H b (128 * (Cd + Ca + Cp + Cb + 1))) := fun aR aA =>
    pt_mono (pt_seq (hm_Q2 H aK aU aS b j aR aA).stable
      (front6_pt H aK aU aS b j aR aA hok hj hfront (K₀ := 128 * (Cd + Ca + Cp + Cb + 1)) (by omega) (by omega)
        (by omega))
      (comp_pt H aK aU aS b j aR aA hok hcomp (K₀ := 128 * (Cd + Ca + Cp + Cb + 1)) (by omega) (by omega)
        (by omega))) le_rfl (by simp)
  have h := pre_pt H aK aU aS b j hok hj hdec hfront hport hK htail
  have hw := pre_work H b j Cd Ca Cp
  refine pt_mono (pt_eq h ?_) (by omega) le_rfl
  rw [make_gs, encGtL_append]
  rfl

/-- **The lane of candidate `j` at base `b`.** -/
theorem lane_pt (hok : FrontOK H) (hj : j < H.ds.length) (hdec : DecH Tdec Cd) (hfront : FrontH Tfront Ca)
    (hport : PortH Tport Cp) (hflag : FlagH Tflag Cg) (hfull : FullH Tfull Cf) :
    PT (laneP Tdec Tfront Tport Tflag Tfull) (X0 H aK aU aS b j) (Q0 H aK aU aS)
      (encL (ScreenTwin.encLane ((H.F.layout.make b (H.ds.getD j 0)).lane (H.ds.getD j 0))))
      (128 * (Cd + Ca + Cp + Cf + Cg + 1) * candW H) (Btot H b (128 * (Cd + Ca + Cp + Cf + Cg + 1))) := by
  have hK : 128 * (Cd + Ca + Cp + 1) ≤ 128 * (Cd + Ca + Cp + Cf + Cg + 1) := by omega
  have kexp : 128 * (Cd + Ca + Cp + Cf + Cg + 1) * candW H = 128 * (Cd * candW H) + 128 * (Ca * candW H) +
      128 * (Cp * candW H) + 128 * (Cf * candW H) + 128 * (Cg * candW H) + 128 * candW H := by ring
  have cw1 := (candW_ge H).2.1
  have cw2 := (candW_ge H).1
  have kk := (cnt_ge H).2.1
  have hfr := fr_le H b j hfront
  have c2 := mul32 H Ca (candWork_le H b j)
  have kl := (ker_le H).1
  have dw := dimW_le H (scrW_le H j) (k := 3) (by omega)
  have wg : Cg * ((power H.C i + 1) * ((H.F.K.k ^ H.F.K.h + 1) ^ 2 * (H.F.K.W + 1) + H.F.K.gs.length) +
      (H.C.drop (i + 1) + 1) * (scrW H j + 1) ^ 3) ≤ 2 * (Cg * candW H) :=
    calc _ ≤ Cg * (2 * candW H) := cmul Cg (by omega)
      _ = 2 * (Cg * candW H) := by ring
  have wf : Cf * (RowsTwin.candWork (LL H b j) (stp H) + H.d * H.d * (H.F.layout.outW + 1)) ≤
      33 * (Cf * candW H) :=
    calc _ ≤ Cf * (33 * candW H) := cmul Cf (by have := candWork_le H b j; have := full_le H; omega)
      _ = 33 * (Cf * candW H) := by ring
  have htail : ∀ aR aA, PT (.seq (Tflag.call 14 61 compA) (.seq (outHP.call 2 61 [.var 45, .var 25])
        (Tfull.call 19 61 (candA ++ [.var 20])))) (L6 H aK aU aS b j aR aA) (Q2 H aK aU aS b j aR aA)
      ([(((WiredScreen.complete H.F.K (b + fr H b j) 0 1 H.F.layout.padded (LL H b j).P (power H.C i)
        (H.C.testBits i) (H.F.layout.work (cu H j)) H.F.layout.c).2 : ℕ) : ℤ)] ++
        (RowsTwin.encBits (cu H j) ++ encAP fun x y c => WiredScreen.resize ((LL H b j).full x y c) H.F.layout.outW))
      (Cg * ((power H.C i + 1) * ((H.F.K.k ^ H.F.K.h + 1) ^ 2 * (H.F.K.W + 1) + H.F.K.gs.length) +
        (H.C.drop (i + 1) + 1) * (scrW H j + 1) ^ 3) + (7 * KK H + 2 +
        Cf * (RowsTwin.candWork (LL H b j) (stp H) + H.d * H.d * (H.F.layout.outW + 1))))
      (Btot H b (128 * (Cd + Ca + Cp + Cf + Cg + 1))) := fun aR aA =>
    pt_mono (pt_seq (hm_Q2 H aK aU aS b j aR aA).stable
      (flag_pt H aK aU aS b j aR aA hok hflag (K₀ := 128 * (Cd + Ca + Cp + Cf + Cg + 1)) (by omega) (by omega)
        (by omega))
      (pt_mono (pt_seq (hm_Q2 H aK aU aS b j aR aA).stable (code6_pt H aK aU aS b j aR aA hj (K₀ := 128 * (Cd + Ca + Cp + Cf + Cg + 1)))
        (full6_pt H aK aU aS b j aR aA hok hj hfull (K₀ := 128 * (Cd + Ca + Cp + Cf + Cg + 1)) (by omega)
          (by omega) (by omega))) le_rfl (B' := Btot H b (128 * (Cd + Ca + Cp + Cf + Cg + 1))) (by simp)))
      le_rfl (by simp)
  have h := pre_pt H aK aU aS b j hok hj hdec hfront hport hK htail
  have hw := pre_work H b j Cd Ca Cp
  refine pt_mono (pt_eq h ?_) (by omega) le_rfl
  rw [lane_enc]
  rfl

end One

/-! ## From one candidate to the candidate precondition -/

theorem px_X0_39 : TW5.px (X0 H aK aU aS b j) 39 = b := by
  simp only [TW5.px, X0, frontArgs, frontPub, encL, List.map_cons, List.map_nil, List.cons_append,
    List.nil_append, List.getD_cons_succ, List.getD_cons_zero, Int.toNat_natCast]

theorem px_X0_40 : TW5.px (X0 H aK aU aS b j) 40 = j := by
  simp only [TW5.px, X0, frontArgs, frontPub, encL, List.map_cons, List.map_nil, List.cons_append,
    List.nil_append, List.getD_cons_succ, List.getD_cons_zero, Int.toNat_natCast]

/-- **Every candidate and base** gives the target form (`BuildQ`, `k0 = 39`). -/
theorem lift41 {T : LProg} {C : ℕ} (OUT : ℕ → ℕ → List ℤ) (hws : T.WS 41)
    (hpt : ∀ b j, j < H.ds.length →
      PT T (X0 H aK aU aS b j) (Q0 H aK aU aS) (OUT b j) (C * candW H) (Btot H b C)) :
    IsTwin T 41 (fun xs mm => ∃ (ys : List ℤ) (b j : ℕ), xs = ys ++ [(b : ℤ), (j : ℤ)] ∧
        BuildQ H aK aU aS ys mm ∧ j < H.ds.length)
      (fun xs _ => OUT (TW5.px xs 39) (TW5.px xs 40)) (fun _ => C * candW H)
      (fun xs => (frontNum H + TW5.px xs 39 + C * candW H).size + frontLit H + C) := by
  have h : IsTwin T 41 (fun xs mm => ∃ q : ℕ × ℕ, xs = X0 H aK aU aS q.1 q.2 ∧ Q0 H aK aU aS mm ∧
        q.2 < H.ds.length)
      (fun xs _ => OUT (TW5.px xs 39) (TW5.px xs 40)) (fun _ => C * candW H)
      (fun xs => (frontNum H + TW5.px xs 39 + C * candW H).size + frontLit H + C) := by
    refine isTwin_ex fun q => ?_
    by_cases hq : q.2 < H.ds.length
    · have h1 := hpt q.1 q.2 hq
      unfold PT at h1
      rw [X0_length] at h1
      exact TW5.weaken h1 (fun xs m _ hp => ⟨hp.1, hp.2.1⟩)
        (fun xs m _ hp => by rw [hp.1, px_X0_39, px_X0_40]) (fun _ _ _ _ => le_rfl)
        (fun xs m _ hp => by rw [hp.1, px_X0_39]; rfl)
    · exact TW5.weaken (vac hws) (fun xs m _ hp => absurd hp.2.2 hq) (fun _ _ _ _ => rfl)
        (fun _ _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
  refine TW5.weaken h (fun xs mm _ hp => ?_) (fun _ _ _ _ => rfl) (fun _ _ _ _ => le_rfl)
    (fun _ _ _ _ => le_rfl)
  obtain ⟨ys, b, j, rfl, ⟨hys, hF, hS⟩, hj⟩ := hp
  exact ⟨(b, j), by rw [hys, X0, List.append_assoc]; rfl, ⟨hF, hS⟩, hj⟩

/-- The candidate frame with the one code `0` (only its program's scope is read). -/
def H1 : ChildFrame C₀ n p i (final C₀ n p) := ⟨H.recipe, [0]⟩

theorem frontOK_H1 (hok : FrontOK H) : FrontOK (H1 H) := ⟨hok.perm, hok.cert⟩

end

/-!  ## The interface statements, with explicit programs and constants -/

/-- **`make_twin_explicit`**: explicit program `makeP` and constant `128 (Cd + Ca + Cp + Cb + 1)`
from the component contracts `DecH`, `FrontH`, `PortH`, and `CompH`. -/
theorem make_twin_explicit {Tdec Tfront Tport Tcomp : LProg} {Cd Ca Cp Cb : ℕ} (hdec : DecH Tdec Cd)
    (hfront : FrontH Tfront Ca) (hport : PortH Tport Cp) (hcomp : CompH Tcomp Cb) (C₀ n p i : ℕ)
    (H : ChildFrame C₀ n p i (final C₀ n p)) (aK aU aS : ℕ) (hok : FrontOK H) :
    IsTwin (makeP Tdec Tfront Tport Tcomp) 41 (fun xs mm => ∃ (ys : List ℤ) (b j : ℕ), xs = ys ++ [(b : ℤ), (j : ℤ)] ∧
        BuildQ H aK aU aS ys mm ∧ j < H.ds.length)
      (fun xs _ => encGtL (H.F.layout.make (TW5.px xs 39) (H.ds.getD (TW5.px xs 40) 0)).gs)
      (fun _ => 128 * (Cd + Ca + Cp + Cb + 1) * candW H)
      (fun xs => (frontNum H + TW5.px xs 39 + 128 * (Cd + Ca + Cp + Cb + 1) * candW H).size + frontLit H +
        128 * (Cd + Ca + Cp + Cb + 1)) := by
  have hws : (makeP Tdec Tfront Tport Tcomp).WS 41 := by
    have h := (make_pt (H1 H) 0 0 0 0 0 (frontOK_H1 H hok) (by simp [H1]) hdec hfront hport hcomp).ws
    rwa [X0_length] at h
  exact lift41 H aK aU aS (fun b j => encGtL (H.F.layout.make b (H.ds.getD j 0)).gs) hws
    (fun b j hj => make_pt H aK aU aS b j hok hj hdec hfront hport hcomp)

/-- **`lane_twin_explicit`**: explicit program `laneP` and constant `128 (Cd + Ca + Cp + Cf + Cg + 1)`
from the component contracts `DecH`, `FrontH`, `PortH`, `FlagH`, and `FullH`. -/
theorem lane_twin_explicit {Tdec Tfront Tport Tflag Tfull : LProg} {Cd Ca Cp Cg Cf : ℕ} (hdec : DecH Tdec Cd)
    (hfront : FrontH Tfront Ca) (hport : PortH Tport Cp) (hflag : FlagH Tflag Cg) (hfull : FullH Tfull Cf)
    (C₀ n p i : ℕ) (H : ChildFrame C₀ n p i (final C₀ n p)) (aK aU aS : ℕ) (hok : FrontOK H) :
    IsTwin (laneP Tdec Tfront Tport Tflag Tfull) 41 (fun xs mm => ∃ (ys : List ℤ) (b j : ℕ),
        xs = ys ++ [(b : ℤ), (j : ℤ)] ∧ BuildQ H aK aU aS ys mm ∧ j < H.ds.length)
      (fun xs _ => encL (ScreenTwin.encLane ((H.F.layout.make (TW5.px xs 39)
        (H.ds.getD (TW5.px xs 40) 0)).lane (H.ds.getD (TW5.px xs 40) 0))))
      (fun _ => 128 * (Cd + Ca + Cp + Cf + Cg + 1) * candW H)
      (fun xs => (frontNum H + TW5.px xs 39 + 128 * (Cd + Ca + Cp + Cf + Cg + 1) * candW H).size + frontLit H +
        128 * (Cd + Ca + Cp + Cf + Cg + 1)) := by
  have hws : (laneP Tdec Tfront Tport Tflag Tfull).WS 41 := by
    have h := (lane_pt (H1 H) 0 0 0 0 0 (frontOK_H1 H hok) (by simp [H1]) hdec hfront hport hflag hfull).ws
    rwa [X0_length] at h
  exact lift41 H aK aU aS
    (fun b j => encL (ScreenTwin.encLane ((H.F.layout.make b (H.ds.getD j 0)).lane (H.ds.getD j 0)))) hws
    (fun b j hj => lane_pt H aK aU aS b j hok hj hdec hfront hport hflag hfull)

/-- **`make_twin_of`**: conditional twin for `make` from `decode_twin_S`, `front_twin_S`, `port_twin_S`, and `complete_twin_S`. -/
theorem make_twin_of (hDec : RowsTwin.decode_twin_S) (hFr : RowsTwin.front_twin_S)
    (hPo : RowsTwin.port_twin_S) (hCo : ScreenTwin.complete_twin_S) : FrontTwin.make_twin_S := by
  unfold RowsTwin.decode_twin_S at hDec
  unfold RowsTwin.front_twin_S at hFr
  unfold RowsTwin.port_twin_S at hPo
  unfold ScreenTwin.complete_twin_S at hCo
  obtain ⟨Tdec, Cd, hdec⟩ := hDec
  obtain ⟨Tfront, Ca, hfront⟩ := hFr
  obtain ⟨Tport, Cp, hport⟩ := hPo
  obtain ⟨Tcomp, Cb, hcomp⟩ := hCo
  unfold FrontTwin.make_twin_S
  exact ⟨makeP Tdec Tfront Tport Tcomp, 128 * (Cd + Ca + Cp + Cb + 1),
    make_twin_explicit hdec hfront hport hcomp⟩

/-- **`lane_twin_of`**: conditional twin for `lane` from `decode_twin_S`, `front_twin_S`, `port_twin_S`, `full_twin_S`, and `completeFlag_twin_S`. -/
theorem lane_twin_of (hDec : RowsTwin.decode_twin_S) (hFr : RowsTwin.front_twin_S)
    (hPo : RowsTwin.port_twin_S) (hFu : RowsTwin.full_twin_S) (hFl : ScreenTwin.completeFlag_twin_S) :
    FrontTwin.lane_twin_S := by
  unfold RowsTwin.decode_twin_S at hDec
  unfold RowsTwin.front_twin_S at hFr
  unfold RowsTwin.port_twin_S at hPo
  unfold RowsTwin.full_twin_S at hFu
  unfold ScreenTwin.completeFlag_twin_S at hFl
  obtain ⟨Tdec, Cd, hdec⟩ := hDec
  obtain ⟨Tfront, Ca, hfront⟩ := hFr
  obtain ⟨Tport, Cp, hport⟩ := hPo
  obtain ⟨Tfull, Cf, hfull⟩ := hFu
  obtain ⟨Tflag, Cg, hflag⟩ := hFl
  unfold FrontTwin.lane_twin_S
  exact ⟨laneP Tdec Tfront Tport Tflag Tfull, 128 * (Cd + Ca + Cp + Cf + Cg + 1),
    lane_twin_explicit hdec hfront hport hflag hfull⟩

end BuildB

end FrontTwin

end RandomSubcubic

end LinearQuerySynthesis


import LinearQuerySynthesis.Consistency.TerminalPrep.TW13.Parts1
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

/-!
Each an `NPTwin` by `np_sel` on `scalL` (indices `0 qQ, 1 rCh, 2 Kh, 3 K₁, 4 d₀, 5 2^qQ, 6 2^rCh,
7 2^(rCh+2), 8 2^Kh, 9 2^(Kh+1)`).
-/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

namespace TW13

open IBC IBC.LP Exec Gen Elem Elem.GenQ NumL SLC Refined.LX TwinRC TwinLX PrepGW

theorem scalL_his (is : List ℕ) (h : ∀ i ∈ is, i < 10) : ∀ n p, ∀ i ∈ is, i < (scalL n p).length :=
  fun n p i hi => by rw [scalL_length]; exact h i hi

theorem K₁_pos (n p : ℕ) : 1 ≤ Prm.K₁ n p := by
  unfold Prm.K₁
  apply Nat.clog_pos (by norm_num)
  have := Nat.one_le_two_pow (n := n)
  nlinarith

/-- The linear envelope `m = n + p + 1` of the scalars, all at once. -/
theorem scal_lin (n p : ℕ) :
    Prm.K₁ n p ≤ 748 * (n + p + 1) ∧ Prm.qQ n p ≤ 748 * (n + p + 1) ∧ Prm.Kh n p ≤ 748 * (n + p + 1) ∧
      rCh n p ≤ 748 * (n + p + 1) ∧ 2 ^ Prm.Kh n p ≤ 1497 * (n + p + 1) ∧ Prm.d₀ n ≤ 256 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := scal_le n p
  refine ⟨by omega, h2, h3, by omega, by omega, h5⟩

/-! ### Let-programs -/

theorem subT_np : NPTwin fun n p => encLEs (subWProg (Prm.qQ n p) true) :=
  np_sel scalL_np [5] (scalL_his _ (by decide)) (Poly.const 32) 0 fun n p B _ hB =>
    (subT_twin (Prm.qQ n p) B hB).mono (fun _ _ _ hp => ⟨hp.1.trans (by selv13), trivial⟩)
      (fun _ _ _ _ => rfl) (fun _ => le_rfl) (fun _ => le_rfl)

theorem subF_np : NPTwin fun n p => encLEs (subWProg (Prm.qQ n p) false) :=
  np_sel (T := outsP subFAtoms) scalL_np [] (scalL_his _ (by decide)) (Poly.const 16) 0 fun n p B _ hB =>
    outsK (k := 0) (xs₀ := []) (Q := fun _ => True) subFAtoms
      (by rw [← subFAtoms_ev (Prm.qQ n p)]; rfl) B hB rfl rfl

theorem subO_np : NPTwin fun n p => TwinRC.encPr (List.ofFn (subWO (Prm.qQ n p))) :=
  np_sel (Wt := fun n p => (2 + Prm.qQ n p * (4 + 2)) + (2 + Prm.qQ n p * (4 + 2))) scalL_np [0]
    (scalL_his _ (by decide))
    (Poly.mono (Poly.np (2 * (6 * 748) + 4) 1) fun n p => by
      have := (scal_lin n p).2.1; simp only [pow_one]; nlinarith) 0 fun n p B _ hB =>
    (subO_twin (Prm.qQ n p) B hB).mono (fun _ _ _ hp => ⟨hp.1.trans (by selv13), trivial⟩)
      (fun _ _ _ _ => rfl) (fun _ => le_rfl) (fun _ => le_rfl)

theorem lxorW_le (Kh q M : ℕ) (hK : Kh ≤ M) (hq : q ≤ M) (hX : 2 ^ Kh ≤ M) :
    lxorW Kh q ≤ 1000 * M ^ 2 + 1000 := by
  have e1 := Nat.mul_le_mul hK hX
  have e2 := Nat.mul_le_mul hK hK
  have e3 : M ≤ M ^ 2 + 1 := by nlinarith
  unfold lxorW thW xorW
  nlinarith

theorem lxor_np : NPTwin fun n p => encLEs (lxorProg (Prm.Kh n p) (Prm.qQ n p)) :=
  np_sel (Wt := fun n p => lxorW (Prm.Kh n p) (Prm.qQ n p)) scalL_np [2, 0] (scalL_his _ (by decide))
    (Poly.mono ((Poly.np (1000 * 1497 ^ 2) 2).add (Poly.const 1000)) fun n p => by
      obtain ⟨-, h2, h3, -, h5, -⟩ := scal_lin n p
      have := lxorW_le (Prm.Kh n p) (Prm.qQ n p) (1497 * (n + p + 1)) (by omega) (by omega) h5
      calc lxorW (Prm.Kh n p) (Prm.qQ n p) ≤ 1000 * (1497 * (n + p + 1)) ^ 2 + 1000 := this
        _ = 1000 * 1497 ^ 2 * (n + p + 1) ^ 2 + 1000 := by ring) 6000 fun n p B hB hB5 =>
    (lxor_twin (Prm.Kh n p) (Prm.qQ n p) B hB5 (by
      obtain ⟨-, h2, h3, -, h5, -⟩ := scal_lin n p; nlinarith)).mono
      (fun _ _ _ hp => ⟨hp.1.trans (by selv13), trivial⟩)
      (fun _ _ _ _ => rfl) (fun _ => le_rfl) (fun _ => le_rfl)

/-- The writer of `lxorO Kh q` over `[Kh, q, 2^(Kh+1)]`. -/
def lxorOT : LProg :=
  .bind .add (.var 0) (.var 1) <| .bind .add (.var 3) (.var 2) <| .bind .sub (.var 4) (.lit 1) <|
    lxorOP.call 3 6 [.var 0, .var 1, .var 5]

theorem lxorO_np : NPTwin fun n p => TwinRC.encPr (List.ofFn (lxorO (Prm.Kh n p) (Prm.qQ n p))) := by
  refine np_sel (T := lxorOT) (Wt := fun n p => 1 + (1 + (1 + ((2 + Prm.Kh n p * (4 + 2)) +
      (2 + Prm.qQ n p * ((1 + 4) + 2)))))) scalL_np [2, 0, 9] (scalL_his _ (by decide))
    (Poly.mono (Poly.np (3 + 2 + 6 * 748 + 2 + 7 * 748) 1) fun n p => by
      obtain ⟨-, h2, h3, -, -, -⟩ := scal_lin n p; simp only [pow_one]; nlinarith) 12000 fun n p B hB hB5 => ?_
  obtain ⟨-, h2, h3, -, h5, -⟩ := scal_lin n p
  have hp2 : 2 ^ (Prm.Kh n p + 1) = 2 * 2 ^ Prm.Kh n p := by ring
  have hp1 : 1 ≤ 2 ^ (Prm.Kh n p + 1) := Nat.one_le_two_pow
  have hsub : 2 ^ (Prm.Kh n p + 1) - 1 + 1 = 2 ^ (Prm.Kh n p + 1) := Nat.sub_add_cancel hp1
  have hBv : Prm.Kh n p + Prm.qQ n p + 2 ^ (Prm.Kh n p + 1) + Prm.qQ n p ≤ B := by nlinarith
  have h : IsTwin lxorOT 3 (fun xs _ => xs = [(Prm.Kh n p : ℤ), (Prm.qQ n p : ℤ),
      ((2 ^ (Prm.Kh n p + 1) : ℕ) : ℤ)] ∧ True)
      (fun _ _ => TwinRC.encPr (List.ofFn (lxorO (Prm.Kh n p) (Prm.qQ n p))))
      (fun _ => 1 + (1 + (1 + ((2 + Prm.Kh n p * (4 + 2)) + (2 + Prm.qQ n p * ((1 + 4) + 2)))))) (fun _ => B) :=
    bindN (x := Prm.Kh n p + Prm.qQ n p) .add (ws_var (by norm_num)) (ws_var (by norm_num)) (by bx13)
      (by omega) <|
    bindN (x := Prm.Kh n p + Prm.qQ n p + 2 ^ (Prm.Kh n p + 1)) .add (ws_var (by norm_num))
      (ws_var (by norm_num)) (by bx13) (by omega) <|
    bindN (x := Prm.Kh n p + Prm.qQ n p + (2 ^ (Prm.Kh n p + 1) - 1)) .sub (ws_var (by norm_num)) trivial
      (by show ((Prm.Kh n p + Prm.qQ n p + 2 ^ (Prm.Kh n p + 1) : ℕ) : ℤ) - 1 = _; omega) (by omega) <|
    call_A (lxorO_twin (Prm.Kh n p) (Prm.qQ n p) B hB5 hBv) (atoms_ws (by rfl)) (fun _ _ => trivial) B le_rfl
      (fun _ _ a ha => by simp at ha; rcases ha with rfl | rfl | rfl <;> trivial)
  exact h.mono (fun _ _ _ hp => ⟨hp.1.trans (by selv13), trivial⟩) (fun _ _ _ _ => rfl)
    (fun _ => le_rfl) (fun _ => le_rfl)

/-- The writer of `crProg q r` over `[q, r, 2^r]`. -/
def crTT : LProg :=
  .bind .add (.var 0) (.lit 1) <| .bind .add (.var 1) (.lit 1) <| .bind .add (.var 1) (.lit 2) <|
    (outsP crTAtoms).call 5 6 [.var 0, .var 3, .var 4, .var 5, .var 2]

theorem crT_np : NPTwin fun n p => encLEs (crProg (Prm.qQ n p) (rCh n p)) := by
  refine np_sel (T := crTT) scalL_np [0, 1, 6] (scalL_his _ (by decide)) (Poly.const 451) 800
    fun n p B hB hB5 => ?_
  obtain ⟨-, h2, -, h4, -, -⟩ := scal_lin n p
  have h : IsTwin crTT 3 (fun xs _ => xs = [(Prm.qQ n p : ℤ), (rCh n p : ℤ), ((2 ^ rCh n p : ℕ) : ℤ)] ∧ True)
      (fun _ _ => encLEs (crProg (Prm.qQ n p) (rCh n p))) (fun _ => 1 + (1 + (1 + 448))) (fun _ => B) :=
    bindN (x := Prm.qQ n p + 1) .add (ws_var (by norm_num)) trivial (by bx13) (by nlinarith) <|
    bindN (x := rCh n p + 1) .add (ws_var (by norm_num)) trivial (by bx13) (by nlinarith) <|
    bindN (x := rCh n p + 2) .add (ws_var (by norm_num)) trivial (by bx13) (by nlinarith) <|
    call_A (crT_twin (Prm.qQ n p) (rCh n p) B hB5) (atoms_ws (by rfl)) (fun _ _ => trivial) B le_rfl
      (fun _ _ a ha => by simp at ha; rcases ha with rfl | rfl | rfl | rfl | rfl <;> trivial)
  exact h.mono (fun _ _ _ hp => ⟨hp.1.trans (by selv13), trivial⟩) (fun _ _ _ _ => rfl)
    (fun _ => le_rfl) (fun _ => le_rfl)

/-- `r + 1`, then a twin over `[r + 1]`. -/
def succP (T : LProg) : LProg := .bind .add (.var 0) (.lit 1) (T.call 1 2 [.var 1])

theorem succ_np {T : LProg} {out : ℕ → ℕ → List ℤ} {Wt : ℕ → ℕ → ℕ} (hWt : Poly Wt)
    (hT : ∀ n p B : ℕ, 5 ≤ B → IsTwin T 1 (fun xs _ => xs = [((rCh n p + 1 : ℕ) : ℤ)] ∧ True)
      (fun _ _ => out n p) (fun _ => Wt n p) (fun _ => B)) :
    NPTwin out :=
  np_sel (T := succP T) scalL_np [1] (scalL_his _ (by decide)) (hWt.add (Poly.const 1)) 800
    fun n p B hB hB5 => by
      obtain ⟨-, -, -, h4, -, -⟩ := scal_lin n p
      have h : IsTwin (succP T) 1 (fun xs _ => xs = [(rCh n p : ℤ)] ∧ True) (fun _ _ => out n p)
          (fun _ => 1 + Wt n p) (fun _ => B) := by
        unfold succP
        exact bindN (x := rCh n p + 1) .add (ws_var (by norm_num)) trivial (by bx13) (by nlinarith) <|
          call_A (hT n p B hB5) (atoms_ws (by rfl)) (fun _ _ => trivial) B le_rfl
            (fun _ _ a ha => by simp at ha; subst ha; trivial)
      exact h.mono (fun _ _ _ hp => ⟨hp.1.trans (by selv13), trivial⟩) (fun _ _ _ _ => rfl)
        (fun _ => by omega) (fun _ => le_rfl)

theorem crO_np : NPTwin fun n p => TwinRC.encPr (List.ofFn (crO (rCh n p))) :=
  succ_np (Wt := fun n p => (2 + (rCh n p + 1) * (4 + 2)) + ((2 + (rCh n p + 1) * (4 + 2)) + 8)) (Poly.mono (Poly.np (12 * 748 + 30) 1) fun n p => by
      have := (scal_lin n p).2.2.2.1; simp only [pow_one]; nlinarith)
    fun n p B hB => crO_twin (rCh n p) B hB

theorem phO_np : NPTwin fun n p => TwinRC.encPr (List.ofFn (PrepGW.phO (rCh n p))) :=
  succ_np (Wt := fun n p => (2 + (rCh n p + 1) * (4 + 2)) + ((2 + (rCh n p + 1) * (4 + 2)) + 8)) (Poly.mono (Poly.np (12 * 748 + 30) 1) fun n p => by
      have := (scal_lin n p).2.2.2.1; simp only [pow_one]; nlinarith)
    fun n p B hB => phO_twin (rCh n p) B hB

theorem phT_np : NPTwin fun n p => encLEs (PrepGW.phProg (rCh n p)) :=
  succ_np (Poly.const _) fun n p B hB => phT_twin (rCh n p) B hB

/-- The writer of `nzProg (q + (r + 2) + 1)` over `[q, r]`. -/
def nzTT : LProg :=
  .bind .add (.var 1) (.lit 2) <| .bind .add (.var 0) (.var 2) <| .bind .add (.var 3) (.lit 1) <|
    (outsP nzTAtoms).call 1 5 [.var 4]

theorem nzT_np : NPTwin fun n p => encLEs (nzProg (Prm.qQ n p + (rCh n p + 2) + 1)) := by
  refine np_sel (T := nzTT) scalL_np [0, 1] (scalL_his _ (by decide)) (Poly.const 51) 1600
    fun n p B hB hB5 => ?_
  obtain ⟨-, h2, -, h4, -, -⟩ := scal_lin n p
  have h : IsTwin nzTT 2 (fun xs _ => xs = [(Prm.qQ n p : ℤ), (rCh n p : ℤ)] ∧ True)
      (fun _ _ => encLEs (nzProg (Prm.qQ n p + (rCh n p + 2) + 1))) (fun _ => 1 + (1 + (1 + 48)))
      (fun _ => B) :=
    bindN (x := rCh n p + 2) .add (ws_var (by norm_num)) trivial (by bx13) (by nlinarith) <|
    bindN (x := Prm.qQ n p + (rCh n p + 2)) .add (ws_var (by norm_num)) (ws_var (by norm_num)) (by bx13)
      (by nlinarith) <|
    bindN (x := Prm.qQ n p + (rCh n p + 2) + 1) .add (ws_var (by norm_num)) trivial (by bx13)
      (by nlinarith) <|
    call_A (nzT_twin (Prm.qQ n p + (rCh n p + 2) + 1) B hB5) (atoms_ws (by rfl)) (fun _ _ => trivial) B
      le_rfl (fun _ _ a ha => by simp at ha; subst ha; trivial)
  exact h.mono (fun _ _ _ hp => ⟨hp.1.trans (by selv13), trivial⟩) (fun _ _ _ _ => rfl)
    (fun _ => le_rfl) (fun _ => le_rfl)

/-- The writer of `eqProg ((r + 2) + 1) (2^(r+2))` over `[r, 2^(r+2)]`. -/
def eqTT : LProg :=
  .bind .add (.var 0) (.lit 2) <| .bind .add (.var 2) (.lit 1) <| .bind .add (.var 1) (.lit 1) <|
    (outsP eqTAtoms).call 3 5 [.var 3, .var 1, .var 4]

theorem eqT_np : NPTwin fun n p => encLEs (eqProg ((rCh n p + 2) + 1) (2 ^ (rCh n p + 2))) := by
  refine np_sel (T := eqTT) scalL_np [1, 7] (scalL_his _ (by decide)) (Poly.const 67) 800
    fun n p B hB hB5 => ?_
  obtain ⟨-, -, -, h4, -, -⟩ := scal_lin n p
  have h : IsTwin eqTT 2 (fun xs _ => xs = [(rCh n p : ℤ), ((2 ^ (rCh n p + 2) : ℕ) : ℤ)] ∧ True)
      (fun _ _ => encLEs (eqProg ((rCh n p + 2) + 1) (2 ^ (rCh n p + 2)))) (fun _ => 1 + (1 + (1 + 64)))
      (fun _ => B) :=
    bindN (x := rCh n p + 2) .add (ws_var (by norm_num)) trivial (by bx13) (by nlinarith) <|
    bindN (x := (rCh n p + 2) + 1) .add (ws_var (by norm_num)) trivial (by bx13) (by nlinarith) <|
    bind_A (x := ((2 ^ (rCh n p + 2) + 1 : ℕ) : ℤ)) .add (ws_var (by norm_num)) trivial (by bx13)
      (fun Z _ hZ _ _ => by
        rw [Int.natAbs_natCast]
        have e1 : 2 ^ (rCh n p + 2) + 1 ≤ 2 ^ (rCh n p + 3) := by
          have e0 : 2 ^ (rCh n p + 3) = 2 * 2 ^ (rCh n p + 2) := by ring
          have := Nat.one_le_two_pow (n := rCh n p + 2); omega
        have e2 : rCh n p + 3 < Z := by nlinarith
        exact lt_of_le_of_lt e1 (Nat.pow_lt_pow_right (by norm_num) e2)) <|
    call_A (eqT_twin ((rCh n p + 2) + 1) (2 ^ (rCh n p + 2)) B hB5) (atoms_ws (by rfl)) (fun _ _ => trivial)
      B le_rfl (fun _ _ a ha => by simp at ha; rcases ha with rfl | rfl | rfl <;> trivial)
  exact h.mono (fun _ _ _ hp => ⟨hp.1.trans (by selv13), trivial⟩) (fun _ _ _ _ => rfl)
    (fun _ => le_rfl) (fun _ => le_rfl)

end TW13

end GenA2

end RS

end Refined

end LinearQuerySynthesis

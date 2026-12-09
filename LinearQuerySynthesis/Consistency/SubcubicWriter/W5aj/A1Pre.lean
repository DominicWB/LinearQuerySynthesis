import LinearQuerySynthesis.Consistency.SubcubicWriter.W5aj.A1Prog

set_option autoImplicit false

/-! Supporting definitions and lemmas (`pre_pt`). -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace ColTwin

namespace A1

open IBC IBC.LP IBC.LP.TW5 TwinRC

theorem pre_pt {Tq Tqr body : LProg} {Cq Cqr : ℕ}
    (hq : ∀ (base d m : ℕ) (ws : List ℕ) (a : ℕ),
      IsTwin Tq 5 (fun xs mm => xs = [(base : ℤ), (d : ℤ), (m : ℤ), (a : ℤ), (ws.length : ℤ)] ∧
          HeapAt mm a (encL ws))
        (fun _ _ => encGtL (WiredPhaseQuot.gates base d m ws))
        (fun _ => Cq * (ws.length + (d + 1) ^ 2))
        (fun _ => (base + 4 * m + ws.length + Cq * (d + 1) ^ 2).size + Cq))
    (hqr : ∀ (base d m B : ℕ) (ws : List ℕ),
      IsTwin Tqr 4 (fun xs _ => xs = [(base : ℤ), (d : ℤ), (m : ℤ), (B : ℤ)])
        (fun _ _ => encL (WiredPhaseQuot.refs base d m B ws))
        (fun _ => Cqr * (d + 1) ^ 3)
        (fun _ => (base + 4 * m + B + Cqr * (d + 1) ^ 3).size + Cqr))
    (x0 x1 x2 x8 x9 x10 x11 x14 x16 x17 x18 x21 x23 x24 x25 : ℤ)
    (L K K₁ K₂ Q e s dI W D cI b : ℕ) (U V Bf Wb : ℕ) {o : List ℤ}
    (hQ : 1 ≤ Q) (hdI : 1 ≤ dI) (hcI : 1 ≤ cI)
    (hsz : (mval K₁ K₂ Q L dI cI).size ≤ D + 1)
    (ht : K * 2 + 11 + Nat.clog 2 s ≤ e)
    (hUp : CfP.powW (K₁ * 2 + K₂) ≤ U) (hUc1 : CfP.clogW (D + 1) ≤ U) (hUc2 : CfP.clogW e ≤ U)
    (hUr : 5 * W + 2 ≤ U)
    (hUq : Cq * (W + (dval W K L (mval K₁ K₂ Q L dI cI) + 1) ^ 2) ≤ U)
    (hUqr : Cqr * (dval W K L (mval K₁ K₂ Q L dI cI) + 1) ^ 3 ≤ U)
    (hVm : mval K₁ K₂ Q L dI cI + 1 ≤ V)
    (hVs : K * 2 + 11 + e + D + 2 + 2 * W + 2 + K * (L + 1) + K₁ * 2 + K₂ + L + 1 ≤ V)
    (hVb : b + U ≤ V)
    (hVf : ∀ Z, Bf ≤ Z → V < 2 ^ Z)
    (hBp : K₁ * 2 + K₂ + 2 ≤ Bf) (hBc1 : D + 3 ≤ Bf) (hBc2 : e + 2 ≤ Bf)
    (hBq : (b + 4 * mval K₁ K₂ Q L dI cI + W +
      Cq * (dval W K L (mval K₁ K₂ Q L dI cI) + 1) ^ 2).size + Cq ≤ Bf)
    (hBqr : (b + 4 * mval K₁ K₂ Q L dI cI + K * (L + 1) +
      Cqr * (dval W K L (mval K₁ K₂ Q L dI cI) + 1) ^ 3).size + Cqr ≤ Bf)
    (hbody : ∀ a1 a2 a3 aR aG aQ : ℕ,
      PT body (L0 x0 x1 x2 x8 x9 x10 x11 x14 x16 x17 x18 x21 x23 x24 x25 L K K₁ K₂ Q e s dI W D cI b ++
          extL K₁ K₂ Q L dI cI D W K e s b a1 a2 a3 aR aG aQ)
        (fun mm => HeapAt mm aG (encGtL (WiredPhaseQuot.gates b (dval W K L (mval K₁ K₂ Q L dI cI))
            (mval K₁ K₂ Q L dI cI) (regL W))) ∧
          HeapAt mm aQ (encL (WiredPhaseQuot.refs b (dval W K L (mval K₁ K₂ Q L dI cI))
            (mval K₁ K₂ Q L dI cI) (K * (L + 1)) (regL W))))
        o Wb Bf) :
    PT (preP Tq Tqr body) (L0 x0 x1 x2 x8 x9 x10 x11 x14 x16 x17 x18 x21 x23 x24 x25 L K K₁ K₂ Q e s dI W D cI b)
      (fun _ => True) o (Wb + 33 * (8 * U + 20)) Bf := by
  -- abbreviations
  have vl := vlt hVf
  have hpw : 1 ≤ 2 ^ (K₁ * 2 + K₂) := Nat.one_le_two_pow
  have hrl : (regL W).length = W := by simp [regL]
  have hlW : (encL (regL W)).length = W := by simp [encL, regL]
  generalize hyv : K₁ * 2 + K₂ = y at *
  generalize hmv : mval K₁ K₂ Q L dI cI = m at *
  generalize hdv : dval W K L m = d at *
  generalize hBv : K * (L + 1) = B at *
  have hS1 : 2 ^ y ≤ 2 ^ y * Q := Nat.le_mul_of_pos_right _ hQ
  have hS2 : 2 ^ y * Q ≤ 2 ^ y * Q * 2 := by omega
  have hS3 : 2 ^ y * Q * 2 ≤ 2 ^ y * Q * 2 * (2 ^ y * Q * 2) := Nat.le_mul_of_pos_right _ (by positivity)
  have hld : L + 1 ≤ (L + 1) * dI := Nat.le_mul_of_pos_right _ hdI
  have hlow1 : 2 ^ y * Q * 2 * (2 ^ y * Q * 2) ≤ 2 ^ y * Q * 2 * (2 ^ y * Q * 2) * ((L + 1) * dI) :=
    Nat.le_mul_of_pos_right _ (by positivity)
  have hlow2 : (L + 1) * dI ≤ 2 ^ y * Q * 2 * (2 ^ y * Q * 2) * ((L + 1) * dI) :=
    Nat.le_mul_of_pos_left _ (by positivity)
  have hmlow : 2 ^ y * Q * 2 * (2 ^ y * Q * 2) * ((L + 1) * dI) ≤ m := by
    rw [← hmv, mval, hyv]; exact Nat.le_mul_of_pos_left _ hcI
  have hmsz : m.size = min (D + 1) (Nat.clog 2 (m + 1)) := by rw [← size_eq_clog]; omega
  have hcs : Nat.clog 2 s = min e (Nat.clog 2 s) := by omega
  have hdle : d ≤ W + B + m.size + 1 := by rw [← hdv, dval, hBv]; omega
  have hl5 : (encGtL (WiredPhaseQuot.gates b d m (regL W))).length ≤ U := by
    have := out_le_work (hq b d m (regL W) 0) (xs := [(b : ℤ), (d : ℤ), (m : ℤ), ((0 : ℕ) : ℤ),
      ((regL W).length : ℤ)]) (m := ⟨[], encL (regL W)⟩) rfl ⟨rfl, by simp [HeapAt]⟩
    rw [hrl] at this
    omega
  have hl6 : (encL (WiredPhaseQuot.refs b d m B (regL W))).length ≤ U := by
    have := out_le_work (hqr b d m B (regL W)) (xs := [(b : ℤ), (d : ℤ), (m : ℤ), (B : ℤ)])
      (m := ⟨[], []⟩) rfl rfl
    omega
  unfold preP
  -- level 27
  refine pt_mono (pt_bind (Wb := Wb + 32 * (8 * U + 20)) (Bb := Bf) .mul (.var 5) (.lit 2)
    (ws_var (k := 27) (by simp only [L0, List.length_cons, List.length_nil]) (by norm_num)) trivial (x := ((K₁ * 2 : ℕ) : ℤ))
    (by simp only [Atom.ev, Op.app, L0, List.getD_cons_succ, List.getD_cons_zero]; push_cast; ring) ?_
    (fun Z _ hZ _ _ _ _ => vl Z hZ _ (by omega))) (by omega) le_rfl
  -- level 28
  refine pt_mono (pt_bind (Wb := Wb + 31 * (8 * U + 20)) (Bb := Bf) .add (.var 27) (.var 6)
    (ws_var (k := 28) (by simp only [L0, List.length_append, List.length_cons, List.length_nil]) (by norm_num)) (ws_var (k := 28) (by simp only [L0, List.length_append, List.length_cons, List.length_nil]) (by norm_num)) (x := ((y : ℕ) : ℤ))
    (by simp only [Atom.ev, Op.app, L0, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero]; (rw [← hyv]; push_cast; ring)) ?_
    (fun Z _ hZ _ _ _ _ => vl Z hZ _ (by omega))) (by omega) le_rfl
  -- levels 29-31
  refine pt_mono (pt_mat' (WB := Wb + 30 * (8 * U + 20)) (BB := Bf) (WT := U) (BT := Bf) (k := 29) (by simp only [L0, List.length_append, List.length_cons, List.length_nil]) (by hmono_tac)
    (pt_mono (pt_call' (by simp only [L0, List.length_append, List.length_cons, List.length_nil]) (CfP.pow_twin 2 y (y + 2) (by norm_num) (by omega) (Nat.pow_lt_pow_right (by norm_num) (by omega))) [.lit 2, .var 28] rfl (by simp [Atom.WS])
        (fun mm hm => ⟨by simp only [argVals, List.map_cons, List.map_nil, Atom.ev, L0, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero, Nat.cast_ofNat], trivial⟩) (fun _ _ => rfl))
      (hUp) (by simp [argsLmax, Atom.lmax]; omega))
    (fun a1 => ?_)) (by simp only [List.length_cons, List.length_nil]; omega) (max_self _).le
  -- level 32
  refine pt_mono (pt_hget (Wb := Wb + 29 * (8 * U + 20)) (Bb := Bf) (.var 31) (ws_var (k := 32) (by simp only [L0, List.length_append, List.length_cons, List.length_nil]) (by norm_num)) (x := ((2 ^ y : ℕ) : ℤ))
    (fun mm hm => by
      simp only [Atom.ev, L0, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero, Int.toNat_natCast]
      simpa using (heap_read hm.2 (j := 0) (by simp)).1)
    (fun mm hm => by
      simp only [Atom.ev, L0, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero, Int.toNat_natCast]
      simpa using (heap_read hm.2 (j := 0) (by simp)).2) ?_) (by omega) le_rfl
  -- level 33
  refine pt_mono (pt_bind (Wb := Wb + 28 * (8 * U + 20)) (Bb := Bf) .mul (.var 32) (.var 7)
    (ws_var (k := 33) (by simp only [L0, List.length_append, List.length_cons, List.length_nil]) (by norm_num)) (ws_var (k := 33) (by simp only [L0, List.length_append, List.length_cons, List.length_nil]) (by norm_num)) (x := ((2 ^ y * Q : ℕ) : ℤ))
    (by simp only [Atom.ev, Op.app, L0, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero]; push_cast; ring) ?_
    (fun Z _ hZ _ _ _ _ => vl Z hZ _ (by omega))) (by omega) le_rfl
  -- level 34
  refine pt_mono (pt_bind (Wb := Wb + 27 * (8 * U + 20)) (Bb := Bf) .mul (.var 33) (.lit 2)
    (ws_var (k := 34) (by simp only [L0, List.length_append, List.length_cons, List.length_nil]) (by norm_num)) trivial (x := ((2 ^ y * Q * 2 : ℕ) : ℤ))
    (by simp only [Atom.ev, Op.app, L0, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero]; push_cast; ring) ?_
    (fun Z _ hZ _ _ _ _ => vl Z hZ _ (by omega))) (by omega) le_rfl
  -- level 35
  refine pt_mono (pt_bind (Wb := Wb + 26 * (8 * U + 20)) (Bb := Bf) .mul (.var 34) (.var 34)
    (ws_var (k := 35) (by simp only [L0, List.length_append, List.length_cons, List.length_nil]) (by norm_num)) (ws_var (k := 35) (by simp only [L0, List.length_append, List.length_cons, List.length_nil]) (by norm_num)) (x := ((2 ^ y * Q * 2 * (2 ^ y * Q * 2) : ℕ) : ℤ))
    (by simp only [Atom.ev, Op.app, L0, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero]; push_cast; ring) ?_
    (fun Z _ hZ _ _ _ _ => vl Z hZ _ (by omega))) (by omega) le_rfl
  -- level 36
  refine pt_mono (pt_bind (Wb := Wb + 25 * (8 * U + 20)) (Bb := Bf) .add (.var 3) (.lit 1)
    (ws_var (k := 36) (by simp only [L0, List.length_append, List.length_cons, List.length_nil]) (by norm_num)) trivial (x := ((L + 1 : ℕ) : ℤ))
    (by simp only [Atom.ev, Op.app, L0, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero]; push_cast; ring) ?_
    (fun Z _ hZ _ _ _ _ => vl Z hZ _ (by omega))) (by omega) le_rfl
  -- level 37
  refine pt_mono (pt_bind (Wb := Wb + 24 * (8 * U + 20)) (Bb := Bf) .mul (.var 36) (.var 15)
    (ws_var (k := 37) (by simp only [L0, List.length_append, List.length_cons, List.length_nil]) (by norm_num)) (ws_var (k := 37) (by simp only [L0, List.length_append, List.length_cons, List.length_nil]) (by norm_num)) (x := (((L + 1) * dI : ℕ) : ℤ))
    (by simp only [Atom.ev, Op.app, L0, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero]; push_cast; ring) ?_
    (fun Z _ hZ _ _ _ _ => vl Z hZ _ (by omega))) (by omega) le_rfl
  -- level 38
  refine pt_mono (pt_bind (Wb := Wb + 23 * (8 * U + 20)) (Bb := Bf) .mul (.var 35) (.var 37)
    (ws_var (k := 38) (by simp only [L0, List.length_append, List.length_cons, List.length_nil]) (by norm_num)) (ws_var (k := 38) (by simp only [L0, List.length_append, List.length_cons, List.length_nil]) (by norm_num)) (x := ((2 ^ y * Q * 2 * (2 ^ y * Q * 2) * ((L + 1) * dI) : ℕ) : ℤ))
    (by simp only [Atom.ev, Op.app, L0, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero]; push_cast; ring) ?_
    (fun Z _ hZ _ _ _ _ => vl Z hZ _ (by omega))) (by omega) le_rfl
  -- level 39
  refine pt_mono (pt_bind (Wb := Wb + 22 * (8 * U + 20)) (Bb := Bf) .mul (.var 22) (.var 38)
    (ws_var (k := 39) (by simp only [L0, List.length_append, List.length_cons, List.length_nil]) (by norm_num)) (ws_var (k := 39) (by simp only [L0, List.length_append, List.length_cons, List.length_nil]) (by norm_num)) (x := ((m : ℕ) : ℤ))
    (by simp only [Atom.ev, Op.app, L0, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero]; (rw [← hmv, mval, hyv]; push_cast; ring)) ?_
    (fun Z _ hZ _ _ _ _ => vl Z hZ _ (by omega))) (by omega) le_rfl
  -- level 40
  refine pt_mono (pt_bind (Wb := Wb + 21 * (8 * U + 20)) (Bb := Bf) .add (.var 39) (.lit 1)
    (ws_var (k := 40) (by simp only [L0, List.length_append, List.length_cons, List.length_nil]) (by norm_num)) trivial (x := ((m + 1 : ℕ) : ℤ))
    (by simp only [Atom.ev, Op.app, L0, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero]; push_cast; ring) ?_
    (fun Z _ hZ _ _ _ _ => vl Z hZ _ (by omega))) (by omega) le_rfl
  -- level 41
  refine pt_mono (pt_bind (Wb := Wb + 20 * (8 * U + 20)) (Bb := Bf) .add (.var 20) (.lit 1)
    (ws_var (k := 41) (by simp only [L0, List.length_append, List.length_cons, List.length_nil]) (by norm_num)) trivial (x := ((D + 1 : ℕ) : ℤ))
    (by simp only [Atom.ev, Op.app, L0, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero]; push_cast; ring) ?_
    (fun Z _ hZ _ _ _ _ => vl Z hZ _ (by omega))) (by omega) le_rfl
  -- levels 42-44
  refine pt_mono (pt_mat' (WB := Wb + 19 * (8 * U + 20)) (BB := Bf) (WT := U) (BT := Bf) (k := 42) (by simp only [L0, List.length_append, List.length_cons, List.length_nil]) (by hmono_tac)
    (pt_mono (pt_call' (by simp only [L0, List.length_append, List.length_cons, List.length_nil]) (CfP.clog_twin (m + 1) (D + 1) (D + 3) (by omega) (by omega)) [.var 40, .var 41] rfl (by simp [Atom.WS])
        (fun mm hm => ⟨by simp only [argVals, List.map_cons, List.map_nil, Atom.ev, L0, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero], trivial⟩) (fun _ _ => rfl))
      (hUc1) (by simp [argsLmax, Atom.lmax]; omega))
    (fun a2 => ?_)) (by simp only [List.length_cons, List.length_nil]; omega) (max_self _).le
  -- level 45
  refine pt_mono (pt_hget (Wb := Wb + 18 * (8 * U + 20)) (Bb := Bf) (.var 44) (ws_var (k := 45) (by simp only [L0, List.length_append, List.length_cons, List.length_nil]) (by norm_num)) (x := ((m.size : ℕ) : ℤ))
    (fun mm hm => by
      simp only [Atom.ev, L0, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero, Int.toNat_natCast]
      rw [hmsz]
      simpa using (heap_read hm.2 (j := 0) (by simp)).1)
    (fun mm hm => by
      simp only [Atom.ev, L0, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero, Int.toNat_natCast]
      simpa using (heap_read hm.2 (j := 0) (by simp)).2) ?_) (by omega) le_rfl
  -- level 46
  refine pt_mono (pt_bind (Wb := Wb + 17 * (8 * U + 20)) (Bb := Bf) .mul (.var 4) (.var 36)
    (ws_var (k := 46) (by simp only [L0, List.length_append, List.length_cons, List.length_nil]) (by norm_num)) (ws_var (k := 46) (by simp only [L0, List.length_append, List.length_cons, List.length_nil]) (by norm_num)) (x := ((B : ℕ) : ℤ))
    (by simp only [Atom.ev, Op.app, L0, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero]; (rw [← hBv]; push_cast; ring)) ?_
    (fun Z _ hZ _ _ _ _ => vl Z hZ _ (by omega))) (by omega) le_rfl
  -- level 47
  refine pt_mono (pt_bind (Wb := Wb + 16 * (8 * U + 20)) (Bb := Bf) .monus (.var 46) (.var 19)
    (ws_var (k := 47) (by simp only [L0, List.length_append, List.length_cons, List.length_nil]) (by norm_num)) (ws_var (k := 47) (by simp only [L0, List.length_append, List.length_cons, List.length_nil]) (by norm_num)) (x := ((B - W : ℕ) : ℤ))
    (by simp only [Atom.ev, Op.app, L0, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero]; omega) ?_
    (fun Z _ hZ _ _ _ _ => vl Z hZ _ (by omega))) (by omega) le_rfl
  -- level 48
  refine pt_mono (pt_bind (Wb := Wb + 15 * (8 * U + 20)) (Bb := Bf) .add (.var 19) (.var 47)
    (ws_var (k := 48) (by simp only [L0, List.length_append, List.length_cons, List.length_nil]) (by norm_num)) (ws_var (k := 48) (by simp only [L0, List.length_append, List.length_cons, List.length_nil]) (by norm_num)) (x := ((W + (B - W) : ℕ) : ℤ))
    (by simp only [Atom.ev, Op.app, L0, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero]; push_cast; ring) ?_
    (fun Z _ hZ _ _ _ _ => vl Z hZ _ (by omega))) (by omega) le_rfl
  -- level 49
  refine pt_mono (pt_bind (Wb := Wb + 14 * (8 * U + 20)) (Bb := Bf) .monus (.var 45) (.var 48)
    (ws_var (k := 49) (by simp only [L0, List.length_append, List.length_cons, List.length_nil]) (by norm_num)) (ws_var (k := 49) (by simp only [L0, List.length_append, List.length_cons, List.length_nil]) (by norm_num)) (x := ((m.size - (W + (B - W)) : ℕ) : ℤ))
    (by simp only [Atom.ev, Op.app, L0, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero]; omega) ?_
    (fun Z _ hZ _ _ _ _ => vl Z hZ _ (by omega))) (by omega) le_rfl
  -- level 50
  refine pt_mono (pt_bind (Wb := Wb + 13 * (8 * U + 20)) (Bb := Bf) .add (.var 48) (.var 49)
    (ws_var (k := 50) (by simp only [L0, List.length_append, List.length_cons, List.length_nil]) (by norm_num)) (ws_var (k := 50) (by simp only [L0, List.length_append, List.length_cons, List.length_nil]) (by norm_num)) (x := ((W + (B - W) + (m.size - (W + (B - W))) : ℕ) : ℤ))
    (by simp only [Atom.ev, Op.app, L0, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero]; push_cast; ring) ?_
    (fun Z _ hZ _ _ _ _ => vl Z hZ _ (by omega))) (by omega) le_rfl
  -- level 51
  refine pt_mono (pt_bind (Wb := Wb + 12 * (8 * U + 20)) (Bb := Bf) .add (.var 50) (.lit 1)
    (ws_var (k := 51) (by simp only [L0, List.length_append, List.length_cons, List.length_nil]) (by norm_num)) trivial (x := ((d : ℕ) : ℤ))
    (by simp only [Atom.ev, Op.app, L0, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero]; (rw [← hdv, dval, hBv]; omega)) ?_
    (fun Z _ hZ _ _ _ _ => vl Z hZ _ (by omega))) (by omega) le_rfl
  -- levels 52-54
  refine pt_mono (pt_mat' (WB := Wb + 11 * (8 * U + 20)) (BB := Bf) (WT := U) (BT := Bf) (k := 52) (by simp only [L0, List.length_append, List.length_cons, List.length_nil]) (by hmono_tac)
    (pt_mono (pt_call' (by simp only [L0, List.length_append, List.length_cons, List.length_nil]) (CfP.clog_twin s e (e + 2) (by omega) (by omega)) [.var 13, .var 12] rfl (by simp [Atom.WS])
        (fun mm hm => ⟨by simp only [argVals, List.map_cons, List.map_nil, Atom.ev, L0, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero], trivial⟩) (fun _ _ => rfl))
      (hUc2) (by simp [argsLmax, Atom.lmax]; omega))
    (fun a3 => ?_)) (by simp only [List.length_cons, List.length_nil]; omega) (max_self _).le
  -- level 55
  refine pt_mono (pt_hget (Wb := Wb + 10 * (8 * U + 20)) (Bb := Bf) (.var 54) (ws_var (k := 55) (by simp only [L0, List.length_append, List.length_cons, List.length_nil]) (by norm_num)) (x := ((Nat.clog 2 s : ℕ) : ℤ))
    (fun mm hm => by
      simp only [Atom.ev, L0, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero, Int.toNat_natCast]
      rw [hcs]
      simpa using (heap_read hm.2 (j := 0) (by simp)).1)
    (fun mm hm => by
      simp only [Atom.ev, L0, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero, Int.toNat_natCast]
      simpa using (heap_read hm.2 (j := 0) (by simp)).2) ?_) (by omega) le_rfl
  -- level 56
  refine pt_mono (pt_bind (Wb := Wb + 9 * (8 * U + 20)) (Bb := Bf) .mul (.var 4) (.lit 2)
    (ws_var (k := 56) (by simp only [L0, List.length_append, List.length_cons, List.length_nil]) (by norm_num)) trivial (x := ((K * 2 : ℕ) : ℤ))
    (by simp only [Atom.ev, Op.app, L0, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero]; push_cast; ring) ?_
    (fun Z _ hZ _ _ _ _ => vl Z hZ _ (by omega))) (by omega) le_rfl
  -- level 57
  refine pt_mono (pt_bind (Wb := Wb + 8 * (8 * U + 20)) (Bb := Bf) .add (.var 56) (.lit 11)
    (ws_var (k := 57) (by simp only [L0, List.length_append, List.length_cons, List.length_nil]) (by norm_num)) trivial (x := ((K * 2 + 11 : ℕ) : ℤ))
    (by simp only [Atom.ev, Op.app, L0, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero]; push_cast; ring) ?_
    (fun Z _ hZ _ _ _ _ => vl Z hZ _ (by omega))) (by omega) le_rfl
  -- level 58
  refine pt_mono (pt_bind (Wb := Wb + 7 * (8 * U + 20)) (Bb := Bf) .add (.var 57) (.var 55)
    (ws_var (k := 58) (by simp only [L0, List.length_append, List.length_cons, List.length_nil]) (by norm_num)) (ws_var (k := 58) (by simp only [L0, List.length_append, List.length_cons, List.length_nil]) (by norm_num)) (x := ((K * 2 + 11 + Nat.clog 2 s : ℕ) : ℤ))
    (by simp only [Atom.ev, Op.app, L0, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero]; push_cast; ring) ?_
    (fun Z _ hZ _ _ _ _ => vl Z hZ _ (by omega))) (by omega) le_rfl
  -- level 59
  refine pt_mono (pt_bind (Wb := Wb + 6 * (8 * U + 20)) (Bb := Bf) .sub (.var 12) (.var 58)
    (ws_var (k := 59) (by simp only [L0, List.length_append, List.length_cons, List.length_nil]) (by norm_num)) (ws_var (k := 59) (by simp only [L0, List.length_append, List.length_cons, List.length_nil]) (by norm_num)) (x := ((tval K e s : ℕ) : ℤ))
    (by simp only [Atom.ev, Op.app, L0, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero]; (simp only [tval]; omega)) ?_
    (fun Z _ hZ _ _ _ _ => vl Z hZ _ (by simp only [tval]; omega))) (by omega) le_rfl
  -- level 60
  refine pt_mono (pt_bind (Wb := Wb + 5 * (8 * U + 20)) (Bb := Bf) .add (.var 19) (.lit 2)
    (ws_var (k := 60) (by simp only [L0, List.length_append, List.length_cons, List.length_nil]) (by norm_num)) trivial (x := ((W + 2 : ℕ) : ℤ))
    (by simp only [Atom.ev, Op.app, L0, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero]; push_cast; ring) ?_
    (fun Z _ hZ _ _ _ _ => vl Z hZ _ (by omega))) (by omega) le_rfl
  -- levels 61-63: the register word
  refine pt_mono (pt_mat' (WB := Wb + 4 * (8 * U + 20)) (BB := Bf) (k := 61) (by simp only [L0, List.length_append, List.length_cons, List.length_nil]) (by hmono_tac)
    (T := regP) (v := encL (regL W)) (WT := U) (BT := Bf) ?_ (fun aR => ?_)) (by rw [hlW]; omega) (max_self _).le
  · rw [encL_regL]
    unfold regP
    refine pt_mono (pt_loop (.var 19) (ws_var (k := 61) (by simp only [L0, List.length_append, List.length_cons, List.length_nil]) (by norm_num)) rfl (C := W)
      (by simp only [Atom.ev, L0, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero, Int.toNat_natCast]) (HMono.stableM (by hmono_tac))
      (by simp only [L0, List.length_append, List.length_cons, List.length_nil]; exact ⟨by simp [Atom.WS], by simp [Atom.WS], by simp [LProg.WS, Atom.WS], trivial⟩)
      (fun u => [((2 + W + u : ℕ) : ℤ)]) (fun _ => 1 + 2) Bf
      (fun u _ => pt_bind (Wb := 2) (Bb := Bf) .add (.var 60) (.var 61) (ws_var (k := 62) (by simp only [L0, List.length_append, List.length_cons, List.length_nil]) (by norm_num))
        (ws_var (k := 62) (by simp only [L0, List.length_append, List.length_cons, List.length_nil]) (by norm_num))
        (x := ((2 + W + u : ℕ) : ℤ)) (by simp only [Atom.ev, Op.app, L0, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero]; push_cast; ring)
        (pt_mono (W' := 2) (B' := Bf) (pt_eq (pt_outs [.var 62] (fun a ha => by
            rw [List.mem_singleton.1 ha]; exact ws_var (k := 63) (by simp only [L0, List.length_append, List.length_cons, List.length_nil]) (by norm_num)))
            (by simp only [List.map_cons, List.map_nil, Atom.ev, L0, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero]))
          (by simp) (by simp [argsLmax, Atom.lmax]))
        (fun Z _ hZ _ _ _ _ => vl Z hZ _ (by omega)))) ?_ le_rfl
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
    omega
  -- levels 64-66
  refine pt_mono (pt_mat' (WB := Wb + 3 * (8 * U + 20)) (BB := Bf) (WT := U) (BT := Bf) (k := 64) (by simp only [L0, List.length_append, List.length_cons, List.length_nil]) (by hmono_tac)
    (pt_mono (pt_call' (by simp only [L0, List.length_append, List.length_cons, List.length_nil]) (hq b d m (regL W) aR) [.var 26, .var 51, .var 39, .var 63, .var 19] rfl (by simp [Atom.WS])
        (fun mm hm => ⟨by simp only [argVals, List.map_cons, List.map_nil, Atom.ev, L0, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero, hrl], hm.2⟩) (fun _ _ => rfl))
      (by rw [hrl]; exact hUq) (by simp only [argsLmax, Atom.lmax, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, hrl]; omega))
    (fun aG => ?_)) (by omega) (max_self _).le
  -- level 67
  refine pt_mono (pt_bind (Wb := Wb + 2 * (8 * U + 20)) (Bb := Bf) .div (.var 64) (.lit 3)
    (ws_var (k := 67) (by simp only [L0, List.length_append, List.length_cons, List.length_nil]) (by norm_num)) trivial (x := (((encGtL (WiredPhaseQuot.gates b d m (regL W))).length / 3 : ℕ) : ℤ))
    (by simp only [Atom.ev, Op.app, L0, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero]; omega) ?_
    (fun Z _ hZ _ _ _ _ => vl Z hZ _ (by omega))) (by omega) le_rfl
  -- level 68
  refine pt_mono (pt_bind (Wb := Wb + 1 * (8 * U + 20)) (Bb := Bf) .add (.var 26) (.var 67)
    (ws_var (k := 68) (by simp only [L0, List.length_append, List.length_cons, List.length_nil]) (by norm_num)) (ws_var (k := 68) (by simp only [L0, List.length_append, List.length_cons, List.length_nil]) (by norm_num)) (x := ((b + (encGtL (WiredPhaseQuot.gates b d m (regL W))).length / 3 : ℕ) : ℤ))
    (by simp only [Atom.ev, Op.app, L0, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero]; push_cast; ring) ?_
    (fun Z _ hZ _ _ _ _ => vl Z hZ _ (by omega))) (by omega) le_rfl
  -- levels 69-71
  refine pt_mono (pt_mat' (WB := Wb) (BB := Bf) (WT := U) (BT := Bf) (k := 69) (by simp only [L0, List.length_append, List.length_cons, List.length_nil]) (by hmono_tac)
    (pt_mono (pt_call' (by simp only [L0, List.length_append, List.length_cons, List.length_nil]) (hqr b d m B (regL W)) [.var 26, .var 51, .var 39, .var 46] rfl (by simp [Atom.WS])
        (fun mm hm => by simp only [argVals, List.map_cons, List.map_nil, Atom.ev, L0, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero]) (fun _ _ => rfl))
      (hUqr) (by simp only [argsLmax, Atom.lmax, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]; omega))
    (fun aQ => ?_)) (by omega) (max_self _).le
  subst hBv hdv hmv hyv
  exact pt_congrL (pt_weak (hbody a1 a2 a3 aR aG aQ) (fun mm hm => ⟨hm.1.2, hm.2⟩))
    (by simp only [extL, mval, L0, List.cons_append, List.nil_append, List.length_cons, List.length_nil])

end A1

end ColTwin

end RandomSubcubic

end LinearQuerySynthesis

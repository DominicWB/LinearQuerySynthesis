import LinearQuerySynthesis.Consistency.TerminalRows.W5r.FrontCode
set_option autoImplicit false

/-!
`pcode_twin`: from `[M, prec, b]`, `encGtL (WiredTerminalPhase.code M prec b)`, with work
`C (M + prec + b + 1)^6` and fit width `C (M + prec + b + 1)`.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace TermTwin

namespace FrontW5r

open IBC IBC.LP SLC TwinRC

theorem width_lt (M prec b : ℕ) :
    WiredTerminalPhase.width M prec b < 2 ^ (2 * (M + prec + b + 1) + 4) := by
  set S := M + prec + b + 1
  have hS : S ≤ S ^ 2 := Nat.le_self_pow (by norm_num) S
  have h3 : (prec + 3) * (b + 1) ≤ 3 * S ^ 2 := by
    have := Nat.mul_le_mul (show prec + 3 ≤ 3 * S by omega) (show b + 1 ≤ S by omega)
    calc (prec + 3) * (b + 1) ≤ 3 * S * S := this
      _ = 3 * S ^ 2 := by ring
  have h1 : WiredTerminalPhase.width M prec b ≤ 16 * S ^ 2 := by
    unfold WiredTerminalPhase.width; omega
  have h2 : S ^ 2 < 2 ^ (2 * S) := by
    have := Nat.pow_lt_pow_left (Nat.lt_two_pow_self (n := S)) (show (2 : ℕ) ≠ 0 by norm_num)
    rwa [← pow_mul, Nat.mul_comm] at this
  calc WiredTerminalPhase.width M prec b ≤ 16 * S ^ 2 := h1
    _ < 16 * 2 ^ (2 * S) := by omega
    _ = 2 ^ (2 * S + 4) := by rw [pow_add]; ring

theorem width_le_sq (M prec b : ℕ) : WiredTerminalPhase.width M prec b + 1 ≤ 16 * (M + prec + b + 1) ^ 2 := by
  unfold WiredTerminalPhase.width
  have : (prec + 3) * (b + 1) ≤ (3 * (M + prec + b + 1)) * (M + prec + b + 1) := Nat.mul_le_mul (by omega) (by omega)
  nlinarith

theorem pcode_PT {TA TL : LProg} {CA CL : ℕ}
    (hA : ∀ W prec b : ℕ, IsTwin TA 3 (fun xs _ => xs = [(W : ℤ), (prec : ℤ), (b : ℤ)])
      (fun _ _ => TwinLX.encLEs ((AngC.Ang W prec b 0 1 2).map Refined.LX.LE.e))
      (fun _ => CA * (prec + b + 1) ^ 4) (fun _ => CA * (prec + b + 1)))
    (hL : ∀ (W n : ℕ) (es : List WExp) (aE : ℕ),
      IsTwin TL 4 (fun xs m => xs = [(W : ℤ), (n : ℤ), (aE : ℤ),
            ((TwinLX.encLEs (es.map Refined.LX.LE.e)).length : ℤ)] ∧
          HeapAt m aE (TwinLX.encLEs (es.map Refined.LX.LE.e)) ∧ LetsOK es n ∧ 1 ≤ W)
        (fun _ _ => encGtL (wcirc W n (letsProg n es)))
        (fun _ => CL * (n + (TwinLX.encLEs (es.map Refined.LX.LE.e)).length + 1) * (W + 1) ^ 2)
        (fun _ => CL)) (M prec b : ℕ) :
    PT (pcodeP TA TL) 3 [(M : ℤ), (prec : ℤ), (b : ℤ)] (fun _ => True)
      (encGtL (WiredTerminalPhase.code M prec b))
      (6 + (CA * (prec + b + 1) ^ 4 +
        7 * (TwinLX.encLEs ((AngC.Ang (WiredTerminalPhase.width M prec b) prec b 0 1 2).map Refined.LX.LE.e)).length +
        CL * (2 + (TwinLX.encLEs ((AngC.Ang (WiredTerminalPhase.width M prec b) prec b 0 1 2).map
          Refined.LX.LE.e)).length + 1) * (WiredTerminalPhase.width M prec b + 1) ^ 2 + 10))
      (max (max (max (CA * (prec + b + 1)) 0) (max CL 2)) (2 * (M + prec + b + 1) + 4)) := by
  set pw := WiredTerminalPhase.width M prec b with hpw
  set enc := TwinLX.encLEs ((AngC.Ang pw prec b 0 1 2).map Refined.LX.LE.e) with henc
  set X9 : List ℤ := [(M : ℤ), (prec : ℤ), (b : ℤ), 2 * (M : ℤ), (prec : ℤ) + 3, (b : ℤ) + 1,
    ((prec : ℤ) + 3) * ((b : ℤ) + 1), 2 * (M : ℤ) + ((prec : ℤ) + 3) * ((b : ℤ) + 1), (pw : ℤ)] with hX9
  have hpwz : (pw : ℤ) = 2 * (M : ℤ) + ((prec : ℤ) + 3) * ((b : ℤ) + 1) + 10 := by
    simp only [hpw, WiredTerminalPhase.width]; push_cast; ring
  have hF := PT.call (X := X9) (P := fun _ => True) (k := 3 + 6) (hA pw prec b) [.var 8, .var 1, .var 2]
    rfl (by simp [Atom.WS]) (fun _ _ => by simp [argVals, Atom.ev, hX9]) enc (fun _ _ => rfl)
    (CA * (prec + b + 1) ^ 4) (max (CA * (prec + b + 1)) 0) le_rfl (by simp [TW5.argsLmax, Atom.lmax])
  have hbody : ∀ h a : ℕ, PT (TL.call 4 12 [.var 8, .lit 2, .var 11, .var 9]) (3 + 6 + 3)
      (X9 ++ [(enc.length : ℤ), (h : ℤ), (a : ℤ)]) (fun m => True ∧ HeapAt m a enc)
      (encGtL (WiredTerminalPhase.code M prec b)) (CL * (2 + enc.length + 1) * (pw + 1) ^ 2) (max CL 2) := by
    intro h a
    exact PT.call (X := X9 ++ [(enc.length : ℤ), (h : ℤ), (a : ℤ)]) (P := fun m => True ∧ HeapAt m a enc)
      (k := 3 + 6 + 3) (hL pw 2 (AngC.Ang pw prec b 0 1 2) a) [.var 8, .lit 2, .var 11, .var 9] rfl
      (by simp [Atom.WS]) (fun m hm => ⟨by simp [argVals, Atom.ev, hX9, henc], hm.2,
        AngC.Ang_ok _ prec b (by decide) (by decide), by simp only [hpw, WiredTerminalPhase.width]; omega⟩)
      _ (fun _ _ => rfl) _ _ le_rfl (by simp [TW5.argsLmax, Atom.lmax])
  have hlet := (PT.let hmp_true hF hbody).mono (fun _ h => h) rfl le_rfl
    (B' := max (max (max (CA * (prec + b + 1)) 0) (max CL 2)) (2 * (M + prec + b + 1) + 4)) (le_max_left _ _)
  refine (PT.chain (ss := pSS) hlet (by simp [pSS, cWS, Stp.WS, Atom.WS])
    (fun m _ => ?_) (fun Z m _ hB hE _ => ?_)).mono (fun _ h => h) rfl (by simp [cCost, pSS, Stp.cost])
    le_rfl
  · simp only [pSS, cEnv, Stp.val, Atom.ev, Op.app, List.cons_append, List.nil_append,
      List.getD_cons_succ, List.getD_cons_zero, hX9, hpwz]
  · have hb : 2 * (M + prec + b + 1) + 4 ≤ Z := le_trans (le_max_right _ _) hB
    have hw := width_lt M prec b
    have hwZ : pw < 2 ^ Z := lt_of_lt_of_le hw (Nat.pow_le_pow_right (by norm_num) hb)
    have lt := fun (v : ℤ) (h0 : 0 ≤ v) (hv : v ≤ (pw : ℤ)) => (show v.natAbs < 2 ^ Z by omega)
    simp only [pSS, cOK, Stp.OK, Stp.val, Atom.ev, Op.app, List.cons_append, List.nil_append,
      List.getD_cons_succ, List.getD_cons_zero]
    have h1 : ((prec : ℤ) + 3) * ((b : ℤ) + 1) ≥ 0 := by positivity
    refine ⟨lt _ (by omega) (by rw [hpwz]; nlinarith), lt _ (by omega) (by rw [hpwz]; nlinarith),
      lt _ (by omega) (by rw [hpwz]; nlinarith), lt _ (by positivity) (by rw [hpwz]; nlinarith),
      lt _ (by positivity) (by rw [hpwz]; nlinarith), lt _ (by positivity) (by rw [hpwz]), trivial⟩

/-- **The phase block's gates** (uniform program). -/
theorem pcode_twin : ∃ (T : LProg) (C : ℕ), ∀ M prec b : ℕ,
    IsTwin T 3 (fun xs _ => xs = [(M : ℤ), (prec : ℤ), (b : ℤ)])
      (fun _ _ => encGtL (WiredTerminalPhase.code M prec b))
      (fun _ => C * (M + prec + b + 1) ^ 6) (fun _ => C * (M + prec + b + 1)) := by
  obtain ⟨TA, CA, hA⟩ := angEnc_twin
  obtain ⟨TL, CL, hL⟩ := GateTwin.wcircLets_twin
  refine ⟨pcodeP TA TL, CA + 300000 * CL + 20000, fun M prec b => ?_⟩
  have h := pcode_PT hA hL M prec b
  set S := M + prec + b + 1 with hS
  have hS1 : 1 ≤ S := by omega
  have hle := encAng_length_le (WiredTerminalPhase.width M prec b) prec b
  refine TW5.weaken h (fun _ _ _ hx => ⟨hx, trivial⟩) (fun _ _ _ _ => rfl) (fun _ _ _ _ => ?_)
    (fun _ _ _ _ => ?_)
  · set e := (TwinLX.encLEs ((AngC.Ang (WiredTerminalPhase.width M prec b) prec b 0 1 2).map
      Refined.LX.LE.e)).length
    have he : e ≤ 1100 * S ^ 2 := by
      have : (3 * b + 8) * (3 * b + 20) ≤ (11 * S) * (23 * S) := Nat.mul_le_mul (by omega) (by omega)
      nlinarith
    have hw := width_le_sq M prec b
    have hw2 : (WiredTerminalPhase.width M prec b + 1) ^ 2 ≤ 256 * S ^ 4 := by
      calc (WiredTerminalPhase.width M prec b + 1) ^ 2 ≤ (16 * S ^ 2) ^ 2 := Nat.pow_le_pow_left hw 2
        _ = 256 * S ^ 4 := by ring
    have h4 : (prec + b + 1) ^ 4 ≤ S ^ 6 := le_trans (Nat.pow_le_pow_left (by omega) 4)
      (Nat.pow_le_pow_right hS1 (by norm_num))
    have h2 : S ^ 2 ≤ S ^ 6 := Nat.pow_le_pow_right hS1 (by norm_num)
    have h1 : 1 ≤ S ^ 6 := Nat.one_le_pow _ _ hS1
    have hc : CL * (2 + e + 1) * (WiredTerminalPhase.width M prec b + 1) ^ 2 ≤ CL * (1103 * S ^ 2) * (256 * S ^ 4) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (by nlinarith)) hw2
    have e6 : CL * (1103 * S ^ 2) * (256 * S ^ 4) = 282368 * CL * S ^ 6 := by ring
    have ea : CA * (prec + b + 1) ^ 4 ≤ CA * S ^ 6 := Nat.mul_le_mul_left _ h4
    have : (CA + 300000 * CL + 20000) * S ^ 6 = CA * S ^ 6 + 300000 * CL * S ^ 6 + 20000 * S ^ 6 := by ring
    rw [this]
    nlinarith
  · have : CA * (prec + b + 1) ≤ CA * S := Nat.mul_le_mul_left _ (by omega)
    have e : (CA + 300000 * CL + 20000) * S = CA * S + 300000 * CL * S + 20000 * S := by ring
    rw [e]
    have : CL ≤ 300000 * CL * S := by nlinarith
    omega

end FrontW5r

end TermTwin

end RandomSubcubic

end LinearQuerySynthesis

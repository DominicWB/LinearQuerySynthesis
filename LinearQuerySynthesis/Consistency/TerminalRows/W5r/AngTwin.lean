import LinearQuerySynthesis.Consistency.TerminalRows.W5r.AngRest
set_option autoImplicit false

/-! Supporting definitions and lemmas (`angS0`, `angEncP`, `angW`, `angB`, `angEnc_PT`, `pow_le_four`, ...). -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace TermTwin

namespace FrontW5r

open IBC IBC.LP SLC

def angS0 : List Stp :=
  [.bd .monus (.var 0) (.lit 1), .bd .monus (.var 2) (.lit 1), .bd .add (.var 2) (.lit 2),
    .bd .add (.var 1) (.var 2), .bd .add (.var 6) (.lit 1)]

/-- The program of the angle block's encoding, with `TA` the program of `angle_twin`. -/
def angEncP (TA : LProg) : LProg :=
  chain angS0 (.seq (outsP (tokA (.var 3)))
    (matP 8 (shiftP (TA.call 2 8 [.var 1, .var 5]) 8 1)
      (matP 11 (shiftP (powP.call 1 11 [.var 7]) 11 1) restP)))

/-- The work of `angEncP` with the constant `Ca` of `angle_twin`. -/
def angW (Ca prec b : ℕ) : ℕ :=
  5 + (2 * 204 + (Ca * (b + 2 + 1) ^ 2 * (prec + 1) ^ 2 + 7 * (2 * (b + 2)) +
    ((2 + 10 * (prec + b + 1)) + 7 * (prec + b + 1) + restW b + 10) + 10))

/-- The fit width of `angEncP`. -/
def angB (Ca prec b : ℕ) : ℕ := max (angB0 prec b) (max (max (Ca * (prec + 1)) 0) (max (prec + b + 1 + 2) 0))

set_option maxRecDepth 10000 in
theorem angEnc_PT {TA : LProg} {Ca : ℕ}
    (hA : ∀ prec n : ℕ, IsTwin TA 2 (fun xs _ => xs = [(prec : ℤ), (n : ℤ)])
      (fun _ _ => (List.range n).flatMap fun K => [AngC.rre prec K, AngC.rim prec K])
      (fun _ => Ca * (n + 1) ^ 2 * (prec + 1) ^ 2) (fun _ => Ca * (prec + 1))) (W prec b : ℕ) :
    PT (angEncP TA) 3 [(W : ℤ), (prec : ℤ), (b : ℤ)] (fun _ => True) (encAng W prec b) (angW Ca prec b)
      (angB Ca prec b) := by
  set X8 : List ℤ := [(W : ℤ), (prec : ℤ), (b : ℤ), ((W - 1 : ℕ) : ℤ), ((b - 1 : ℕ) : ℤ), ((b + 2 : ℕ) : ℤ),
    ((prec + b : ℕ) : ℤ), ((prec + b + 1 : ℕ) : ℤ)] with hX8
  have hpA := PT.outs (k := 3 + 5) (X := X8) (P := fun _ => True) (tokA (.var 3)) (atomsWS_spec (by decide))
    (angB0 prec b) (atoms_lmax (c := 6) (by decide) (by unfold angB0; omega)) _
    (partA_eq W prec b X8 (by simp [hX8]))
  have hT1 := PT.call (X := X8) (P := fun _ => True) (k := 3 + 5) (hA prec (b + 2)) [.var 1, .var 5] rfl
    (by simp [Atom.WS]) (fun _ _ => by simp [argVals, Atom.ev, hX8]) (angTab prec (b + 2)) (fun _ _ => rfl)
    (Ca * (b + 2 + 1) ^ 2 * (prec + 1) ^ 2) (max (Ca * (prec + 1)) 0) le_rfl
    (by simp [TW5.argsLmax, Atom.lmax])
  have hlet : ∀ h a : ℕ, PT (matP 11 (shiftP (powP.call 1 11 [.var 7]) 11 1) restP) (3 + 5 + 3)
      (X8 ++ [((angTab prec (b + 2)).length : ℤ), (h : ℤ), (a : ℤ)])
      (fun m => True ∧ HeapAt m a (angTab prec (b + 2)))
      ((List.range (AngC.nS b)).flatMap (fun s => angEnt W prec b (6 + 3 * s) ++
        (angEnt W prec b (7 + 3 * s) ++ angEnt W prec b (8 + 3 * s))) ++
        (angEnt W prec b (6 + 3 * AngC.nS b) ++ angEnt W prec b (7 + 3 * AngC.nS b)))
      ((2 + 10 * (prec + b + 1)) + 7 * (prec + b + 1) + restW b + 10) (max (max (prec + b + 1 + 2) 0)
        (angB0 prec b)) := by
    intro h a
    have hT2 := PT.call (X := X8 ++ [((angTab prec (b + 2)).length : ℤ), (h : ℤ), (a : ℤ)])
      (P := fun m => True ∧ HeapAt m a (angTab prec (b + 2))) (k := 3 + 5 + 3) (pow_twin (prec + b + 1))
      [.var 7] rfl (by simp [Atom.WS]) (fun _ _ => by simp [argVals, Atom.ev, hX8])
      (pows (prec + b + 1)) (fun _ _ => rfl) (2 + 10 * (prec + b + 1)) (max (prec + b + 1 + 2) 0) le_rfl
      (by simp [TW5.argsLmax, Atom.lmax])
    have := PT.let (hmp_and hmp_true (hmp_heapAt a _)) hT2 (fun h' a' => rest_PT W prec b h a h' a')
    rw [pows_length] at this
    exact this
  have h1 := PT.let hmp_true hT1 hlet
  rw [angTab_length] at h1
  have hall := PT.seq hmp_true hpA h1
  refine (PT.chain (ss := angS0) hall (by simp [angS0, cWS, Stp.WS, Atom.WS])
    (fun m _ => ?_) (fun Z m _ hB hE _ => ?_)).mono (fun _ h => h) ?_ ?_ ?_
  · simp only [angS0, cEnv, Stp.val, Atom.ev, Op.app, hX8, List.cons_append, List.nil_append,
      List.getD_cons_succ, List.getD_cons_zero]
    simp only [List.cons.injEq, and_true, true_and]
    refine ⟨by omega, by omega, by push_cast; ring, by push_cast; ring, by push_cast; ring⟩
  · have hb : angB0 prec b ≤ Z := le_trans (le_max_left _ _) hB
    have lt := fun (v : ℤ) (hv : v.natAbs ≤ angB0 prec b) => natAbs_lt_two_pow hv hb
    have hW : (W : ℤ).natAbs < 2 ^ Z := hE _ (by simp)
    simp only [angS0, cOK, Stp.OK, Stp.val, Atom.ev, Op.app, List.cons_append, List.nil_append,
      List.getD_cons_succ, List.getD_cons_zero]
    refine ⟨by omega, lt _ (by unfold angB0; omega), lt _ (by unfold angB0; omega),
      lt _ (by unfold angB0; omega), lt _ (by unfold angB0; omega), trivial⟩
  · simp only [encAng]
  · have ht : (tokA (.var 3)).length = 204 := by decide
    simp only [angW, cCost, angS0, Stp.cost, ht]; omega
  · simp only [angB]; omega

theorem pow_le_four {S x y : ℕ} (hx : x ≤ 3 * S) (hy : y ≤ S) : x ^ 2 * y ^ 2 ≤ 9 * S ^ 4 := by
  have h1 : x ^ 2 ≤ (3 * S) ^ 2 := Nat.pow_le_pow_left hx 2
  have h2 : y ^ 2 ≤ S ^ 2 := Nat.pow_le_pow_left hy 2
  calc x ^ 2 * y ^ 2 ≤ (3 * S) ^ 2 * S ^ 2 := Nat.mul_le_mul h1 h2
    _ = 9 * S ^ 4 := by ring

/-- **The angle block's encoding** (uniform program). -/
theorem angEnc_twin : ∃ (T : LProg) (C : ℕ), ∀ W prec b : ℕ,
    IsTwin T 3 (fun xs _ => xs = [(W : ℤ), (prec : ℤ), (b : ℤ)])
      (fun _ _ => TwinLX.encLEs ((AngC.Ang W prec b 0 1 2).map Refined.LX.LE.e))
      (fun _ => C * (prec + b + 1) ^ 4) (fun _ => C * (prec + b + 1)) := by
  obtain ⟨TA, Ca, hA⟩ := angle_twin
  refine ⟨angEncP TA, 9 * Ca + 3000, fun W prec b => ?_⟩
  have h := angEnc_PT hA W prec b
  set S := prec + b + 1 with hS
  have hS1 : 1 ≤ S := by omega
  have hS4 : S ≤ S ^ 4 := by
    calc S = S ^ 1 := (pow_one S).symm
      _ ≤ S ^ 4 := Nat.pow_le_pow_right hS1 (by norm_num)
  refine TW5.weaken h (fun _ _ _ hx => ⟨hx, trivial⟩) (fun _ _ _ _ => (encAng_eq W prec b).symm)
    (fun _ _ _ _ => ?_) (fun _ _ _ _ => ?_)
  · have hp := pow_le_four (S := S) (x := b + 2 + 1) (y := prec + 1) (by omega) (by omega)
    have hr : restW b ≤ 400 * S := by unfold restW; omega
    have hCa : Ca * ((b + 2 + 1) ^ 2 * (prec + 1) ^ 2) ≤ Ca * (9 * S ^ 4) := Nat.mul_le_mul_left _ hp
    simp only [angW]
    have e : Ca * (b + 2 + 1) ^ 2 * (prec + 1) ^ 2 = Ca * ((b + 2 + 1) ^ 2 * (prec + 1) ^ 2) := by ring
    rw [e]
    have : (9 * Ca + 3000) * S ^ 4 = Ca * (9 * S ^ 4) + 3000 * S ^ 4 := by ring
    rw [this]
    have : 3000 * S ≤ 3000 * S ^ 4 := Nat.mul_le_mul_left _ hS4
    omega
  · simp only [angB, angB0]
    have : Ca * (prec + 1) ≤ Ca * S := Nat.mul_le_mul_left _ (by omega)
    have e : (9 * Ca + 3000) * S = 9 * (Ca * S) + 3000 * S := by ring
    rw [e]
    omega

end FrontW5r

end TermTwin

end RandomSubcubic

end LinearQuerySynthesis

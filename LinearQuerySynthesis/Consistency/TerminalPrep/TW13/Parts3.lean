import LinearQuerySynthesis.Consistency.TerminalPrep.TW13.Parts2
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

/-!
The parameter lists `[Wd, K, n, G, dflt]` (permutation circuits), `[Wd, K, n, m, G]` (Bennett
circuits), `[Wd, K, n, G]` (phase oracles) of the terminal preparation's parts, the mixed exchange's
let-program and output map, and the one-qubit words, each an `NPTwin` on `scalL`.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

namespace TW13

open IBC IBC.LP Exec Gen Elem Elem.GenQ NumL SLC Refined.LX TwinRC TwinLX PrepGW

theorem np_congr {f g : ℕ → ℕ → List ℤ} (h : NPTwin f) (e : ∀ n p, f n p = g n p) : NPTwin g := by
  have : f = g := funext fun n => funext fun p => e n p
  exact this ▸ h

/-- A selection twin whose body binds values, then writes some of them. -/
theorem outs_tail {k : ℕ} {xs₀ : List ℤ} (as : List Atom) {v : List ℤ} (hv : as.map (Atom.ev xs₀) = v)
    (B : ℕ) (hB : 5 ≤ B) (hws : as.all (Atom.wsb k) = true) (hlit : as.all (Atom.litb 32) = true)
    (hk : xs₀.length = k := by rfl) :
    IsTwin (outsP as) k (fun xs _ => xs = xs₀ ∧ True) (fun _ _ => v) (fun _ => 2 * as.length)
      (fun _ => B) := by
  subst hk
  exact outsK as hv B hB hws hlit

/-! ### Words -/

theorem word_np (w : List OG) (hw : ∀ g ∈ w, encOG g < 32) : NPTwin fun _ _ => encOGL w :=
  np_sel (T := outsP (w.map fun g => .lit (encOG g))) scalL_np [] (scalL_his _ (by decide))
    (Poly.const _) 0 fun n p B _ hB =>
      outsK (k := 0) (xs₀ := []) (Q := fun _ => True) _ (by simp [encOGL, Atom.ev]) B hB
        (by simp [Atom.wsb]) (by simpa [Atom.litb] using fun g hg => (by
          have := hw g hg; cases g <;> simp [encOG] at this ⊢))

/-! ### Parameter lists -/

/-- `[sWd q, q, 2, sG q, 4 q + 6]` over `[q]`. -/
def subParP : LProg :=
  .bind .add (.var 0) (.lit 3) <| .bind .mul (.var 1) (.lit 12) <| .bind .add (.var 2) (.lit 2) <|
  .bind .mul (.var 0) (.lit 4) <| .bind .add (.var 4) (.lit 6) <|
  outsP [.var 1, .var 0, .lit 2, .var 3, .var 5]

theorem subPar_np : NPTwin fun n p => [((Prm.qQ n p + 3 : ℕ) : ℤ), (Prm.qQ n p : ℤ), 2,
    ((2 + 12 * (Prm.qQ n p + 3) : ℕ) : ℤ), ((4 * Prm.qQ n p + 6 : ℕ) : ℤ)] := by
  refine np_sel (T := subParP) scalL_np [0] (scalL_his _ (by decide)) (Poly.const 15) 12000
    fun n p B hB hB5 => ?_
  obtain ⟨-, h2, -, -, -, -⟩ := scal_lin n p
  refine (bindN (xs₀ := [(Prm.qQ n p : ℤ)]) (x := Prm.qQ n p + 3) .add (ws_var (by norm_num)) (by trivial) (by bx13) (by nlinarith) <|
    bindN (x := 12 * (Prm.qQ n p + 3)) .mul (ws_var (by norm_num)) (by trivial) (by bx13) (by nlinarith) <|
    bindN (x := 2 + 12 * (Prm.qQ n p + 3)) .add (ws_var (by norm_num)) (by trivial) (by bx13) (by nlinarith) <|
    bindN (x := 4 * Prm.qQ n p) .mul (ws_var (by norm_num)) (by trivial) (by bx13) (by nlinarith) <|
    bindN (x := 4 * Prm.qQ n p + 6) .add (ws_var (by norm_num)) (by trivial) (by bx13) (by nlinarith) <|
    outs_tail _ (by simp [Atom.ev]) B hB5 rfl rfl).mono
    (fun _ _ _ hp => ⟨hp.1.trans (by selv13), trivial⟩) (fun _ _ _ _ => rfl)
    (fun _ => by simp) (fun _ => le_rfl)

/-- `[3, 1, Kh + q, 5 + 48 2^Kh + 78 q, 4 (Kh + q)]` over `[Kh, q, 2^Kh]`. -/
def xorParP : LProg :=
  .bind .add (.var 0) (.var 1) <| .bind .mul (.var 2) (.lit 48) <| .bind .mul (.var 1) (.lit 78) <|
  .bind .add (.var 4) (.lit 5) <| .bind .add (.var 6) (.var 5) <| .bind .mul (.var 3) (.lit 4) <|
  outsP [.lit 3, .lit 1, .var 3, .var 7, .var 8]

theorem xorPar_np : NPTwin fun n p => [3, 1, ((Prm.Kh n p + Prm.qQ n p : ℕ) : ℤ),
    ((5 + 48 * 2 ^ Prm.Kh n p + 78 * Prm.qQ n p : ℕ) : ℤ), ((4 * (Prm.Kh n p + Prm.qQ n p) : ℕ) : ℤ)] := by
  refine np_sel (T := xorParP) scalL_np [2, 0, 8] (scalL_his _ (by decide)) (Poly.const 16) 200000
    fun n p B hB hB5 => ?_
  obtain ⟨-, h2, h3, -, h5, -⟩ := scal_lin n p
  refine (bindN (xs₀ := [(Prm.Kh n p : ℤ), (Prm.qQ n p : ℤ), ((2 ^ Prm.Kh n p : ℕ) : ℤ)])
      (x := Prm.Kh n p + Prm.qQ n p) .add (ws_var (by norm_num)) (ws_var (by norm_num)) (by bx13)
      (by nlinarith) <|
    bindN (x := 48 * 2 ^ Prm.Kh n p) .mul (ws_var (by norm_num)) (by trivial) (by bx13) (by nlinarith) <|
    bindN (x := 78 * Prm.qQ n p) .mul (ws_var (by norm_num)) (by trivial) (by bx13) (by nlinarith) <|
    bindN (x := 5 + 48 * 2 ^ Prm.Kh n p) .add (ws_var (by norm_num)) (by trivial) (by bx13) (by nlinarith) <|
    bindN (x := 5 + 48 * 2 ^ Prm.Kh n p + 78 * Prm.qQ n p) .add (ws_var (by norm_num)) (ws_var (by norm_num))
      (by bx13) (by nlinarith) <|
    bindN (x := 4 * (Prm.Kh n p + Prm.qQ n p)) .mul (ws_var (by norm_num)) (by trivial) (by bx13) (by nlinarith) <|
    outs_tail _ (by simp [Atom.ev]) B hB5 rfl rfl).mono
    (fun _ _ _ hp => ⟨hp.1.trans (by selv13), trivial⟩) (fun _ _ _ _ => rfl)
    (fun _ => by simp) (fun _ => le_rfl)

/-- The mixed exchange's parameters over `[K₁]` (`ℓ = tLX K₁`). -/
def mixParP : LProg :=
  .bind .monus (.var 0) (.lit 8) <| .bind .sub (.var 0) (.var 1) <| .bind .add (.var 0) (.var 0) <|
  .bind .add (.var 3) (.lit 4) <| .bind .add (.var 3) (.lit 1) <| .bind .mul (.var 2) (.lit 42) <|
  .bind .add (.var 6) (.lit 55) <| .bind .mul (.var 7) (.var 4) <| .bind .add (.var 8) (.lit 2) <|
  .bind .mul (.var 0) (.lit 4) <| .bind .add (.var 10) (.lit 5) <|
  outsP [.var 4, .var 5, .lit 1, .var 9, .var 11]

theorem mixPar_np : NPTwin fun n p => [((Prm.K₁ n p + 0 + Prm.K₁ n p + 4 : ℕ) : ℤ),
    ((Prm.K₁ n p + 0 + 1 + Prm.K₁ n p : ℕ) : ℤ), 1,
    ((2 + (55 + 42 * tLX (Prm.K₁ n p)) * (Prm.K₁ n p + 0 + Prm.K₁ n p + 4) : ℕ) : ℤ),
    ((4 * Prm.K₁ n p + 5 : ℕ) : ℤ)] := by
  refine np_sel (T := mixParP) scalL_np [3] (scalL_his _ (by decide)) (Poly.const 25) 2000000
    fun n p B hB hB5 => ?_
  obtain ⟨h1, -, -, -, -, -⟩ := scal_lin n p
  have hl : tLX (Prm.K₁ n p) ≤ 8 := min_le_left _ _
  refine (bindN (xs₀ := [(Prm.K₁ n p : ℤ)]) (x := Prm.K₁ n p - 8) .monus (ws_var (by norm_num)) (by trivial)
      (by show max ((Prm.K₁ n p : ℤ) - 8) 0 = _; omega) (by omega) <|
    bindN (x := tLX (Prm.K₁ n p)) .sub (ws_var (by norm_num)) (ws_var (by norm_num))
      (by show (Prm.K₁ n p : ℤ) - ((Prm.K₁ n p - 8 : ℕ) : ℤ) = _; simp only [tLX]; omega) (by omega) <|
    bindN (x := Prm.K₁ n p + 0 + Prm.K₁ n p) .add (ws_var (by norm_num)) (ws_var (by norm_num)) (by bx13)
      (by omega) <|
    bindN (x := Prm.K₁ n p + 0 + Prm.K₁ n p + 4) .add (ws_var (by norm_num)) (by trivial) (by bx13) (by omega) <|
    bindN (x := Prm.K₁ n p + 0 + 1 + Prm.K₁ n p) .add (ws_var (by norm_num)) (by trivial) (by bx13) (by omega) <|
    bindN (x := 42 * tLX (Prm.K₁ n p)) .mul (ws_var (by norm_num)) (by trivial) (by bx13) (by omega) <|
    bindN (x := 55 + 42 * tLX (Prm.K₁ n p)) .add (ws_var (by norm_num)) (by trivial) (by bx13) (by omega) <|
    bindN (x := (55 + 42 * tLX (Prm.K₁ n p)) * (Prm.K₁ n p + 0 + Prm.K₁ n p + 4)) .mul (ws_var (by norm_num))
      (ws_var (by norm_num)) (by bx13) (by nlinarith) <|
    bindN (x := 2 + (55 + 42 * tLX (Prm.K₁ n p)) * (Prm.K₁ n p + 0 + Prm.K₁ n p + 4)) .add
      (ws_var (by norm_num)) (by trivial) (by bx13) (by nlinarith) <|
    bindN (x := 4 * Prm.K₁ n p) .mul (ws_var (by norm_num)) (by trivial) (by bx13) (by omega) <|
    bindN (x := 4 * Prm.K₁ n p + 5) .add (ws_var (by norm_num)) (by trivial) (by bx13) (by omega) <|
    outs_tail _ (by simp [Atom.ev]) B hB5 rfl rfl).mono
    (fun _ _ _ hp => ⟨hp.1.trans (by selv13), trivial⟩) (fun _ _ _ _ => rfl)
    (fun _ => by simp) (fun _ => le_rfl)

/-- `[Wd, K, 1, m, G]` of the coefficient rotation's Bennett circuit over `[q, r]`. -/
def crParP : LProg :=
  .bind .add (.var 0) (.var 0) <| .bind .add (.var 1) (.var 1) <| .bind .add (.var 2) (.var 3) <|
  .bind .add (.var 4) (.lit 7) <| .bind .add (.var 4) (.lit 5) <| .bind .add (.var 3) (.lit 4) <|
  .bind .mul (.var 5) (.lit 100) <| .bind .add (.var 8) (.lit 2) <|
  outsP [.var 5, .var 6, .lit 1, .var 7, .var 9]

theorem crPar_np : NPTwin fun n p => [((2 * Prm.qQ n p + 2 * rCh n p + 7 : ℕ) : ℤ),
    ((2 * Prm.qQ n p + 2 * rCh n p + 5 : ℕ) : ℤ), 1, ((2 * rCh n p + 4 : ℕ) : ℤ),
    ((2 + 100 * (2 * Prm.qQ n p + 2 * rCh n p + 7) : ℕ) : ℤ)] := by
  refine np_sel (T := crParP) scalL_np [0, 1] (scalL_his _ (by decide)) (Poly.const 26) 400000
    fun n p B hB hB5 => ?_
  obtain ⟨-, h2, -, h4, -, -⟩ := scal_lin n p
  refine (bindN (xs₀ := [(Prm.qQ n p : ℤ), (rCh n p : ℤ)]) (x := Prm.qQ n p + Prm.qQ n p) .add (ws_var (by norm_num)) (ws_var (by norm_num)) (by bx13)
      (by nlinarith) <|
    bindN (x := rCh n p + rCh n p) .add (ws_var (by norm_num)) (ws_var (by norm_num)) (by bx13) (by nlinarith) <|
    bindN (x := Prm.qQ n p + Prm.qQ n p + (rCh n p + rCh n p)) .add (ws_var (by norm_num))
      (ws_var (by norm_num)) (by bx13) (by nlinarith) <|
    bindN (x := 2 * Prm.qQ n p + 2 * rCh n p + 7) .add (ws_var (by norm_num)) (by trivial) (by bx13) (by nlinarith) <|
    bindN (x := 2 * Prm.qQ n p + 2 * rCh n p + 5) .add (ws_var (by norm_num)) (by trivial) (by bx13) (by nlinarith) <|
    bindN (x := 2 * rCh n p + 4) .add (ws_var (by norm_num)) (by trivial) (by bx13) (by nlinarith) <|
    bindN (x := 100 * (2 * Prm.qQ n p + 2 * rCh n p + 7)) .mul (ws_var (by norm_num)) (by trivial) (by bx13)
      (by nlinarith) <|
    bindN (x := 2 + 100 * (2 * Prm.qQ n p + 2 * rCh n p + 7)) .add (ws_var (by norm_num)) (by trivial) (by bx13)
      (by nlinarith) <|
    outs_tail _ (by simp [Atom.ev]) B hB5 rfl rfl).mono
    (fun _ _ _ hp => ⟨hp.1.trans (by selv13), trivial⟩) (fun _ _ _ _ => rfl)
    (fun _ => by simp) (fun _ => le_rfl)

/-- `[r + 4, r + 2, 2, 2 r + 4, 2 + 48 (r + 4)]` of the phase gate's Bennett circuit over `[r]`. -/
def phParP : LProg :=
  .bind .add (.var 0) (.lit 4) <| .bind .add (.var 0) (.lit 2) <| .bind .add (.var 0) (.var 0) <|
  .bind .add (.var 3) (.lit 4) <| .bind .mul (.var 1) (.lit 48) <| .bind .add (.var 5) (.lit 2) <|
  outsP [.var 1, .var 2, .lit 2, .var 4, .var 6]

theorem phPar_np : NPTwin fun n p => [((rCh n p + 4 : ℕ) : ℤ), ((rCh n p + 2 : ℕ) : ℤ), 2,
    ((2 * rCh n p + 4 : ℕ) : ℤ), ((2 + 48 * (rCh n p + 4) : ℕ) : ℤ)] := by
  refine np_sel (T := phParP) scalL_np [1] (scalL_his _ (by decide)) (Poly.const 16) 200000
    fun n p B hB hB5 => ?_
  obtain ⟨-, -, -, h4, -, -⟩ := scal_lin n p
  refine (bindN (xs₀ := [(rCh n p : ℤ)]) (x := rCh n p + 4) .add (ws_var (by norm_num)) (by trivial) (by bx13) (by nlinarith) <|
    bindN (x := rCh n p + 2) .add (ws_var (by norm_num)) (by trivial) (by bx13) (by nlinarith) <|
    bindN (x := rCh n p + rCh n p) .add (ws_var (by norm_num)) (ws_var (by norm_num)) (by bx13) (by nlinarith) <|
    bindN (x := 2 * rCh n p + 4) .add (ws_var (by norm_num)) (by trivial) (by bx13) (by nlinarith) <|
    bindN (x := 48 * (rCh n p + 4)) .mul (ws_var (by norm_num)) (by trivial) (by bx13) (by nlinarith) <|
    bindN (x := 2 + 48 * (rCh n p + 4)) .add (ws_var (by norm_num)) (by trivial) (by bx13) (by nlinarith) <|
    outs_tail _ (by simp [Atom.ev]) B hB5 rfl rfl).mono
    (fun _ _ _ hp => ⟨hp.1.trans (by selv13), trivial⟩) (fun _ _ _ _ => rfl)
    (fun _ => by simp) (fun _ => le_rfl)

/-- `[(q + (r + 2) + 1) + 2, q + (r + 2) + 1, 1, gNι q r]` over `[q, r]`. -/
def niParP : LProg :=
  .bind .add (.var 1) (.lit 2) <| .bind .add (.var 0) (.var 2) <| .bind .add (.var 3) (.lit 1) <|
  .bind .add (.var 4) (.lit 2) <| .bind .mul (.var 5) (.lit 13) <| .bind .add (.var 6) (.lit 2) <|
  outsP [.var 5, .var 4, .lit 1, .var 7]

theorem niPar_np : NPTwin fun n p => [((Prm.qQ n p + (rCh n p + 2) + 1 + 2 : ℕ) : ℤ),
    ((Prm.qQ n p + (rCh n p + 2) + 1 : ℕ) : ℤ), 1,
    ((2 + 13 * ((Prm.qQ n p + (rCh n p + 2) + 1) + 2) : ℕ) : ℤ)] := by
  refine np_sel (T := niParP) scalL_np [0, 1] (scalL_his _ (by decide)) (Poly.const 14) 200000
    fun n p B hB hB5 => ?_
  obtain ⟨-, h2, -, h4, -, -⟩ := scal_lin n p
  refine (bindN (xs₀ := [(Prm.qQ n p : ℤ), (rCh n p : ℤ)]) (x := rCh n p + 2) .add (ws_var (by norm_num))
      (by trivial) (by bx13) (by nlinarith) <|
    bindN (x := Prm.qQ n p + (rCh n p + 2)) .add (ws_var (by norm_num)) (ws_var (by norm_num)) (by bx13)
      (by nlinarith) <|
    bindN (x := Prm.qQ n p + (rCh n p + 2) + 1) .add (ws_var (by norm_num)) (by trivial) (by bx13) (by nlinarith) <|
    bindN (x := Prm.qQ n p + (rCh n p + 2) + 1 + 2) .add (ws_var (by norm_num)) (by trivial) (by bx13)
      (by nlinarith) <|
    bindN (x := 13 * ((Prm.qQ n p + (rCh n p + 2) + 1) + 2)) .mul (ws_var (by norm_num)) (by trivial) (by bx13)
      (by nlinarith) <|
    bindN (x := 2 + 13 * ((Prm.qQ n p + (rCh n p + 2) + 1) + 2)) .add (ws_var (by norm_num)) (by trivial)
      (by bx13) (by nlinarith) <|
    outs_tail _ (by simp [Atom.ev]) B hB5 rfl rfl).mono
    (fun _ _ _ hp => ⟨hp.1.trans (by selv13), trivial⟩) (fun _ _ _ _ => rfl)
    (fun _ => by simp) (fun _ => le_rfl)

/-- `[((r + 2) + 1) + 2, (r + 2) + 1, 1, gNυ r]` over `[r]`. -/
def ruParP : LProg :=
  .bind .add (.var 0) (.lit 3) <| .bind .add (.var 1) (.lit 2) <| .bind .mul (.var 2) (.lit 20) <|
  .bind .add (.var 3) (.lit 2) <| outsP [.var 2, .var 1, .lit 1, .var 4]

theorem ruPar_np : NPTwin fun n p => [((rCh n p + 2 + 1 + 2 : ℕ) : ℤ), ((rCh n p + 2 + 1 : ℕ) : ℤ), 1,
    ((2 + 20 * ((rCh n p + 2 + 1) + 2)) : ℕ)] := by
  refine np_sel (T := ruParP) scalL_np [1] (scalL_his _ (by decide)) (Poly.const 12) 200000
    fun n p B hB hB5 => ?_
  obtain ⟨-, -, -, h4, -, -⟩ := scal_lin n p
  refine (bindN (xs₀ := [(rCh n p : ℤ)]) (x := rCh n p + 2 + 1) .add (ws_var (by norm_num)) (by trivial) (by bx13) (by nlinarith) <|
    bindN (x := rCh n p + 2 + 1 + 2) .add (ws_var (by norm_num)) (by trivial) (by bx13) (by nlinarith) <|
    bindN (x := 20 * ((rCh n p + 2 + 1) + 2)) .mul (ws_var (by norm_num)) (by trivial) (by bx13) (by nlinarith) <|
    bindN (x := 2 + 20 * ((rCh n p + 2 + 1) + 2)) .add (ws_var (by norm_num)) (by trivial) (by bx13)
      (by nlinarith) <|
    outs_tail _ (by simp [Atom.ev]) B hB5 rfl rfl).mono
    (fun _ _ _ hp => ⟨hp.1.trans (by selv13), trivial⟩) (fun _ _ _ _ => rfl)
    (fun _ => by simp) (fun _ => le_rfl)

/-! ### The mixed exchange's let-program and output map -/

theorem tLX_succ (K : ℕ) (hK : 1 ≤ K) : tLX K - 1 + 1 = tLX K := by
  simp only [tLX]; omega

theorem lmixW_le (s : ℕ) (hs : s ≤ 8) : lmixW s ≤ 100000 := by
  interval_cases s <;> simp [lmixW, mulBW, midW, divFW, divBW]

/-- The writer of the mixed exchange's program over `[K₁, d₀]`. -/
def lmixTT : LProg :=
  .bind .mul (.var 1) (.lit 2) <| .bind .monus (.var 0) (.lit 8) <| .bind .sub (.var 0) (.var 3) <|
  .bind .sub (.var 4) (.lit 1) <| lmixP.call 3 6 [.var 0, .var 2, .var 5]

theorem lmix_np : NPTwin fun n p =>
    encLEs (lmixProg (Prm.K₁ n p) 0 (Prm.K₁ n p) (tLX (Prm.K₁ n p)) 1 (Prm.d₀ n * 1 * 2)) := by
  refine np_sel (T := lmixTT) scalL_np [3, 4] (scalL_his _ (by decide)) (Poly.const 100004) 2000
    fun n p B hB hB5 => ?_
  obtain ⟨h1, -, -, -, -, h6⟩ := scal_lin n p
  have hK := K₁_pos n p
  have hl : tLX (Prm.K₁ n p) ≤ 8 := min_le_left _ _
  have hl1 : 1 ≤ tLX (Prm.K₁ n p) := by simp only [tLX]; omega
  have h : IsTwin lmixTT 2 (fun xs _ => xs = [(Prm.K₁ n p : ℤ), (Prm.d₀ n : ℤ)] ∧ True)
      (fun _ _ => encLEs (lmixProg (Prm.K₁ n p) 0 (Prm.K₁ n p) (tLX (Prm.K₁ n p) - 1 + 1) 1
        (Prm.d₀ n * 1 * 2)))
      (fun _ => 1 + (1 + (1 + (1 + lmixW (tLX (Prm.K₁ n p) - 1))))) (fun _ => B) :=
    bindN (x := Prm.d₀ n * 1 * 2) .mul (ws_var (by norm_num)) (by trivial) (by bx13) (by nlinarith) <|
    bindN (x := Prm.K₁ n p - 8) .monus (ws_var (by norm_num)) (by trivial)
      (by show max ((Prm.K₁ n p : ℤ) - 8) 0 = _; omega) (by omega) <|
    bindN (x := tLX (Prm.K₁ n p)) .sub (ws_var (by norm_num)) (ws_var (by norm_num))
      (by show (Prm.K₁ n p : ℤ) - ((Prm.K₁ n p - 8 : ℕ) : ℤ) = _; simp only [tLX]; omega) (by omega) <|
    bindN (x := tLX (Prm.K₁ n p) - 1) .sub (ws_var (by norm_num)) (by trivial)
      (by show ((tLX (Prm.K₁ n p) : ℕ) : ℤ) - 1 = _; omega) (by omega) <|
    call_A (lmix_twin (Prm.K₁ n p) (Prm.d₀ n * 1 * 2) (tLX (Prm.K₁ n p) - 1) B hB5 (by omega))
      (atoms_ws (by rfl)) (fun _ _ => trivial) B le_rfl
      (fun _ _ a ha => by simp at ha; rcases ha with rfl | rfl | rfl <;> trivial)
  refine h.mono (fun _ _ _ hp => ⟨hp.1.trans (by selv13), trivial⟩)
    (fun _ _ _ _ => by rw [tLX_succ _ hK]) (fun _ => ?_) (fun _ => le_rfl)
  have := lmixW_le (tLX (Prm.K₁ n p) - 1) (by omega)
  omega

theorem dqPos_succ : ∀ i t qv : ℕ, dqPos t qv (i + 1) = t + 7 * i + 6
  | 0, t, qv => by simp [dqPos]
  | i + 1, t, qv => by rw [dqPos, dqPos_succ i (t + 7) (t + 6)]; ring

/-- The writer of the mixed exchange's output map over `[K₁]`. -/
def lmixOT : LProg :=
  .bind .monus (.var 0) (.lit 8) <| .bind .sub (.var 0) (.var 1) <| .bind .mul (.var 2) (.lit 13) <|
  .bind .add (.var 3) (.lit 19) <| .bind .mul (.var 2) (.lit 6) <| .bind .add (.var 5) (.lit 19) <|
  .bind .add (.var 5) (.lit 16) <| lmixOP.call 4 8 [.var 0, .var 4, .var 6, .var 7]

theorem lmixO_np : NPTwin fun n p =>
    TwinRC.encPr (List.ofFn (lmixO (Prm.K₁ n p) 0 (Prm.K₁ n p) (tLX (Prm.K₁ n p)))) := by
  refine np_sel (T := lmixOT) (Wt := fun n p => 1 + (1 + (1 + (1 + (1 + (1 + (1 + ((2 + Prm.K₁ n p * (4 + 2)) +
      (4 + (2 + Prm.K₁ n p * (4 + 2))))))))))) scalL_np [3] (scalL_his _ (by decide))
    (Poly.mono (Poly.np (7 + 2 * (12 * 748) + 4) 1) fun n p => by
      have := (scal_lin n p).1; simp only [pow_one]; nlinarith) 2000 fun n p B hB hB5 => ?_
  obtain ⟨h1, -, -, -, -, -⟩ := scal_lin n p
  have hK := K₁_pos n p
  have hl : tLX (Prm.K₁ n p) ≤ 8 := min_le_left _ _
  have hl1 : 1 ≤ tLX (Prm.K₁ n p) := by simp only [tLX]; omega
  have hdq : dqPos (20 + 6 * tLX (Prm.K₁ n p)) 10 (tLX (Prm.K₁ n p)) = 13 * tLX (Prm.K₁ n p) + 19 := by
    obtain ⟨i, hi⟩ : ∃ i, tLX (Prm.K₁ n p) = i + 1 := ⟨tLX (Prm.K₁ n p) - 1, by omega⟩
    rw [hi, dqPos_succ]; ring
  have h : IsTwin lmixOT 1 (fun xs _ => xs = [(Prm.K₁ n p : ℤ)] ∧ True)
      (fun _ _ => TwinRC.encPr (List.ofFn (lmixO (Prm.K₁ n p) 0 (Prm.K₁ n p) (tLX (Prm.K₁ n p)))))
      (fun _ => 1 + (1 + (1 + (1 + (1 + (1 + (1 + ((2 + Prm.K₁ n p * (4 + 2)) +
        (4 + (2 + Prm.K₁ n p * (4 + 2))))))))))) (fun _ => B) :=
    bindN (x := Prm.K₁ n p - 8) .monus (ws_var (by norm_num)) (by trivial)
      (by show max ((Prm.K₁ n p : ℤ) - 8) 0 = _; omega) (by omega) <|
    bindN (x := tLX (Prm.K₁ n p)) .sub (ws_var (by norm_num)) (ws_var (by norm_num))
      (by show (Prm.K₁ n p : ℤ) - ((Prm.K₁ n p - 8 : ℕ) : ℤ) = _; simp only [tLX]; omega) (by omega) <|
    bindN (x := 13 * tLX (Prm.K₁ n p)) .mul (ws_var (by norm_num)) (by trivial) (by bx13) (by omega) <|
    bindN (x := dqPos (20 + 6 * tLX (Prm.K₁ n p)) 10 (tLX (Prm.K₁ n p))) .add (ws_var (by norm_num)) (by trivial)
      (by rw [hdq]; bx13) (by omega) <|
    bindN (x := 6 * tLX (Prm.K₁ n p)) .mul (ws_var (by norm_num)) (by trivial) (by bx13) (by omega) <|
    bindN (x := 19 + 6 * tLX (Prm.K₁ n p)) .add (ws_var (by norm_num)) (by trivial) (by bx13) (by omega) <|
    bindN (x := 16 + 6 * tLX (Prm.K₁ n p)) .add (ws_var (by norm_num)) (by trivial) (by bx13) (by omega) <|
    call_A (lmixO_twin (Prm.K₁ n p) (tLX (Prm.K₁ n p)) B hB5) (atoms_ws (by rfl)) (fun _ _ => trivial) B
      le_rfl (fun _ _ a ha => by simp at ha; rcases ha with rfl | rfl | rfl | rfl <;> trivial)
  exact h.mono (fun _ _ _ hp => ⟨hp.1.trans (by selv13), trivial⟩) (fun _ _ _ _ => rfl)
    (fun _ => le_rfl) (fun _ => le_rfl)

end TW13

end GenA2

end RS

end Refined

end LinearQuerySynthesis

import LinearQuerySynthesis.Consistency.UniformQGen.TW3.LeafG4T
import LinearQuerySynthesis.Consistency.UniformQGen.TW3.LeafMixV

set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

/-!
* `loop_K`: a loop over fixed parameters whose body is a twin for each index;
* `outs_K`: a template whose evaluation is known;
* `mulBodyP`, `divBodyP`, `midP`: one multiplication step, one division step and the exchange, each a
  chain of values then a template (`mulAtoms`, `divAtoms`, `midAtoms`);
* **`mixWP_twin`**: the writer `mixWP` over `[K, ℓ, c, D, a]` (the powers of two `2^t`, `t ≤ ℓ`, on the
  heap at `a`) writes `encLEs (lmixProg K K K ℓ c D)`.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

open IBC IBC.LP Elem Elem.GenQ NumL SLC Refined.LX TwinRC TwinLX

/-- Flatten a parameter list built by appends. -/
local macro "flat" : tactic => `(tactic| simp only [List.append_assoc, List.cons_append, List.nil_append])

/-! ### Two combinators over fixed parameters -/

/-- **A loop over fixed parameters**, its body a twin for each index. -/
theorem loop_K {T : LProg} {k : ℕ} {xs₀ : List ℤ} (hk : xs₀.length = k) {Q : Mem → Prop} (hQ : StableH Q)
    {c : Atom} (hc : c.WS k) {K : ℕ} (hK : (c.ev xs₀).toNat = K) {f : ℕ → List ℤ} {Wb B : ℕ}
    (hws : T.WS (k + 1))
    (hb : ∀ j, j < K → IsTwin T (k + 1) (fun ys m => ys = xs₀ ++ [(j : ℤ)] ∧ Q m) (fun _ _ => f j)
      (fun _ => Wb) (fun _ => B)) :
    IsTwin (.loop c T) k (fun xs m => xs = xs₀ ∧ Q m) (fun _ _ => (List.range K).flatMap f)
      (fun _ => 2 + K * (Wb + 2)) (fun _ => B) := by
  have hb' : ∀ j : ℕ, IsTwin T (k + 1) (fun ys m => ys = xs₀ ++ [(j : ℤ)] ∧ (j < K ∧ Q m))
      (fun ys _ => f (ys.getD k 0).toNat) (fun _ => Wb) (fun _ => B) := fun j =>
    (IsTwin.of_imp hws (fun hj => hb j hj)).mono (fun _ _ _ h => h)
      (fun ys m _ hp => by rw [hp.1, getD_snoc_len hk.symm]; simp) (fun _ => le_rfl) (fun _ => le_rfl)
  have hE := IsTwin.exI hb'
  refine (hE.loop c hc (fun _ => K) (fun _ => Wb) ?_ ?_ ?_ ?_ (fun _ => B) ?_).mono (fun _ _ _ h => h) ?_
    (fun _ => le_rfl) (fun _ => le_rfl)
  · rintro xs m - ⟨rfl, -⟩
    exact hK
  · rintro xs m i - ⟨rfl, hq⟩ hi
    exact ⟨i, rfl, hi, hq⟩
  · rintro xs m i - ⟨rfl, hq⟩ -
    exact ⟨rfl, stableH_run hQ T _ hq⟩
  · intros
    exact le_rfl
  · intros
    exact le_rfl
  · rintro xs m - ⟨rfl, -⟩
    congr 1
    funext i
    rw [getD_snoc_len hk.symm]
    simp

/-- **A template** whose evaluation is known, over fixed parameters. -/
theorem outs_K {k : ℕ} {xs₀ : List ℤ} {Q : Mem → Prop} {B : ℕ} (as : List Atom) (hws : ∀ a ∈ as, a.WS k)
    (hlit : ∀ Z, B ≤ Z → ∀ a ∈ as, a.Lit Z) {v : List ℤ} (hv : as.map (Atom.ev xs₀) = v) :
    IsTwin (outsP as) k (fun xs m => xs = xs₀ ∧ Q m) (fun _ _ => v) (fun _ => 2 * as.length) (fun _ => B) :=
  (isTwin_outs (B := fun _ => B) as hws (fun _ Z hZ => hlit Z hZ)).mono (fun _ _ _ h => h)
    (fun _ _ _ hp => by rw [hp.1, hv]) (fun _ => le_rfl) (fun _ => le_rfl)

theorem bit_lt {Z : ℕ} (b : Prop) [Decidable b] (c : ℕ) (hc : c < 2 ^ Z) :
    (if b then (c : ℤ) else 0).natAbs < 2 ^ Z := by
  split_ifs
  · rw [Int.natAbs_natCast]
    exact hc
  · simp only [Int.natAbs_zero]
    exact Nat.two_pow_pos Z

/-! ### One multiplication step -/

/-- `x_j`: the shifted number's variable of step `j`. -/
def mxi (j : ℕ) : ℕ := if j = 0 then 3 else 6 * j + 5

/-- One multiplication step over `[K, ℓ, c, D, a, j]`. -/
def mulBodyP : LProg :=
  .bind .mul (.var 5) (.lit 6) <| .bind .eq (.var 5) (.lit 0) <| .bind .mul (.var 7) (.lit 2) <|
  .bind .add (.var 6) (.lit 5) <| .bind .add (.var 4) (.var 5) <| .hget (.var 10) <|
  .bind .add (.var 6) (.lit 11) <| .bind .add (.var 6) (.lit 12) <| .bind .add (.var 6) (.lit 13) <|
  .bind .add (.var 6) (.lit 14) <| .bind .add (.var 6) (.lit 15) <| .bind .sub (.var 9) (.var 8) <|
  .bind .add (.var 6) (.lit 10) <| .bind .mul (.var 2) (.var 11) <| outsP (mulAtoms 12)

theorem mulBody_twin (K ℓ c D a j B : ℕ) (vW : List ℤ) (hj : j < ℓ)
    (hvW : vW.getD j 0 = ((2 ^ j : ℕ) : ℤ)) (hvWl : j < vW.length) (hB : 6 * ℓ + 100 ≤ B)
    (hcB : c * 2 ^ j < 2 ^ B) :
    ∃ W, W ≤ 200 ∧ IsTwin mulBodyP 6
      (fun ys m => ys = [(K : ℤ), (ℓ : ℤ), (c : ℤ), (D : ℤ), (a : ℤ)] ++ [(j : ℤ)] ∧ HeapAt m a vW)
      (fun _ _ => encLEs (LX.mulStep (6 * j + 11) (mxi j) (6 * j + 10) 10 c j)) (fun _ => W) (fun _ => B) := by
  have hB5 : 5 ≤ B := by omega
  have h2 : (2 : ℕ) < 2 ^ B := by
    calc (2 : ℕ) < 2 ^ 2 := by norm_num
      _ ≤ 2 ^ B := Nat.pow_le_pow_right (by norm_num) (by omega)
  apply Exists.intro
  refine ⟨?bound, ?twin⟩
  case twin =>
    unfold mulBodyP
    exact
    bind_A (x := ((6 * j : ℕ) : ℤ)) .mul (ws_var (by norm_num)) trivial
      (fun Z m hZ _ _ => val_lt (by omega) hZ) <|
    bind_A (x := (if j = 0 then ((1 : ℕ) : ℤ) else 0)) .eq (ws_var (by norm_num)) trivial
      (fun Z m hZ _ _ => bit_lt _ 1 (lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num)
        (show 1 ≤ Z by omega))))
      (hx := by evs; simp) <|
    bind_A (x := (if j = 0 then ((2 : ℕ) : ℤ) else 0)) .mul (ws_var (by norm_num)) trivial
      (fun Z m hZ _ _ => bit_lt _ 2 (lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by norm_num) hZ)))
      (hx := by evs; split_ifs <;> simp) <|
    bind_A (x := ((6 * j + 5 : ℕ) : ℤ)) .add (ws_var (by norm_num)) trivial
      (fun Z m hZ _ _ => val_lt (by omega) hZ) <|
    bind_A (x := ((a + j : ℕ) : ℤ)) .add (ws_var (by norm_num)) (ws_var (by norm_num))
      (fun Z m _ hq hM => heapAt_addr hq hvWl hM) <|
    hget_A (A := a + j) (x := ((2 ^ j : ℕ) : ℤ)) (ws_var (by norm_num))
      (fun m hq => heapAt_read hq hvWl hvW) <|
    bind_A (x := ((6 * j + 11 : ℕ) : ℤ)) .add (ws_var (by norm_num)) trivial
      (fun Z m hZ _ _ => val_lt (by omega) hZ) <|
    bind_A (x := ((6 * j + 11 + 1 : ℕ) : ℤ)) .add (ws_var (by norm_num)) trivial
      (fun Z m hZ _ _ => val_lt (by omega) hZ) <|
    bind_A (x := ((6 * j + 11 + 2 : ℕ) : ℤ)) .add (ws_var (by norm_num)) trivial
      (fun Z m hZ _ _ => val_lt (by omega) hZ) <|
    bind_A (x := ((6 * j + 11 + 3 : ℕ) : ℤ)) .add (ws_var (by norm_num)) trivial
      (fun Z m hZ _ _ => val_lt (by omega) hZ) <|
    bind_A (x := ((6 * j + 11 + 4 : ℕ) : ℤ)) .add (ws_var (by norm_num)) trivial
      (fun Z m hZ _ _ => val_lt (by omega) hZ) <|
    bind_A (x := ((mxi j : ℕ) : ℤ)) .sub (ws_var (by norm_num)) (ws_var (by norm_num))
      (fun Z m hZ _ _ => val_lt (by unfold mxi; split_ifs <;> omega) hZ)
      (hx := by evs; unfold mxi; split_ifs with h0 <;> simp [h0]) <|
    bind_A (x := ((6 * j + 10 : ℕ) : ℤ)) .add (ws_var (by norm_num)) trivial
      (fun Z m hZ _ _ => val_lt (by omega) hZ) <|
    bind_A (x := ((c * 2 ^ j : ℕ) : ℤ)) .mul (ws_var (by norm_num)) (ws_var (by norm_num))
      (fun Z m hZ _ _ => by
        rw [Int.natAbs_natCast]
        exact lt_of_lt_of_le hcB (Nat.pow_le_pow_right (by norm_num) hZ)) <|
    outs_K (mulAtoms 12) (atoms_ws (by rfl)) (fun Z hZ => atoms_lit (by rfl) Z (le_trans hB5 hZ))
      (by flat; exact (mulAtoms_ev [(K : ℤ), (ℓ : ℤ), (c : ℤ), (D : ℤ), (a : ℤ), (j : ℤ), ((6 * j : ℕ) : ℤ),
        (if j = 0 then ((1 : ℕ) : ℤ) else 0), (if j = 0 then ((2 : ℕ) : ℤ) else 0), ((6 * j + 5 : ℕ) : ℤ),
        ((a + j : ℕ) : ℤ), ((2 ^ j : ℕ) : ℤ)] (6 * j + 11) (mxi j) (6 * j + 10) c j))
  case bound =>
    simp only [mulAtoms, List.length_cons, List.length_nil]
    omega

/-! ### One division step -/

/-- The quotient's variable of division step `j`. -/
def dqv (ℓ j : ℕ) : ℕ := if j = 0 then 10 else 6 * ℓ + 7 * j + 19

/-- One division step over `[K, ℓ, c, D, a, j]`. -/
def divBodyP : LProg :=
  .bind .mul (.var 1) (.lit 6) <| .bind .mul (.var 5) (.lit 7) <| .bind .add (.var 6) (.var 7) <|
  .bind .eq (.var 5) (.lit 0) <| .bind .sub (.var 1) (.lit 1) <| .bind .sub (.var 10) (.var 5) <|
  .bind .add (.var 4) (.var 11) <| .hget (.var 12) <|
  .bind .add (.var 6) (.lit 9) <| .bind .mul (.var 14) (.var 9) <| .bind .add (.var 8) (.lit 19) <|
  .bind .add (.var 8) (.lit 20) <| .bind .add (.var 8) (.lit 21) <| .bind .add (.var 8) (.lit 22) <|
  .bind .add (.var 8) (.lit 23) <| .bind .add (.var 8) (.lit 25) <| .bind .add (.var 8) (.lit 17) <|
  .bind .sub (.var 16) (.var 15) <| .bind .mul (.var 2) (.var 13) <| .bind .add (.var 0) (.var 0) <|
  .bind .add (.var 11) (.lit 0) <| outsP (divAtoms 17)

theorem divBody_twin (K ℓ c D a j B : ℕ) (vW : List ℤ) (hj : j < ℓ)
    (hvW : vW.getD (ℓ - 1 - j) 0 = ((2 ^ (ℓ - 1 - j) : ℕ) : ℤ)) (hvWl : ℓ < vW.length)
    (hB : 13 * ℓ + 2 * K + 100 ≤ B) (hcB : c * 2 ^ (ℓ - 1 - j) < 2 ^ B) :
    ∃ W, W ≤ 300 ∧ IsTwin divBodyP 6
      (fun ys m => ys = [(K : ℤ), (ℓ : ℤ), (c : ℤ), (D : ℤ), (a : ℤ)] ++ [(j : ℤ)] ∧ HeapAt m a vW)
      (fun _ _ => encLEs (divStep (6 * ℓ + 7 * j + 20) (6 * ℓ + 7 * j + 17) (dqv ℓ j) 10 c (K + K)
        (ℓ - 1 - j))) (fun _ => W) (fun _ => B) := by
  have hB5 : 5 ≤ B := by omega
  have hl : ℓ - 1 - j < vW.length := by omega
  apply Exists.intro
  refine ⟨?bound, ?twin⟩
  case twin =>
    unfold divBodyP
    exact
    bind_A (x := ((6 * ℓ : ℕ) : ℤ)) .mul (ws_var (by norm_num)) trivial
      (fun Z m hZ _ _ => val_lt (by omega) hZ) <|
    bind_A (x := ((7 * j : ℕ) : ℤ)) .mul (ws_var (by norm_num)) trivial
      (fun Z m hZ _ _ => val_lt (by omega) hZ) <|
    bind_A (x := ((6 * ℓ + 7 * j : ℕ) : ℤ)) .add (ws_var (by norm_num)) (ws_var (by norm_num))
      (fun Z m hZ _ _ => val_lt (by omega) hZ) <|
    bind_A (x := (if j = 0 then ((1 : ℕ) : ℤ) else 0)) .eq (ws_var (by norm_num)) trivial
      (fun Z m hZ _ _ => bit_lt _ 1 (lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num)
        (show 1 ≤ Z by omega))))
      (hx := by evs; simp) <|
    bind_A (x := ((ℓ - 1 : ℕ) : ℤ)) .sub (ws_var (by norm_num)) trivial
      (fun Z m hZ _ _ => val_lt (by omega) hZ) <|
    bind_A (x := ((ℓ - 1 - j : ℕ) : ℤ)) .sub (ws_var (by norm_num)) (ws_var (by norm_num))
      (fun Z m hZ _ _ => val_lt (by omega) hZ) <|
    bind_A (x := ((a + (ℓ - 1 - j) : ℕ) : ℤ)) .add (ws_var (by norm_num)) (ws_var (by norm_num))
      (fun Z m _ hq hM => heapAt_addr hq hl hM) <|
    hget_A (A := a + (ℓ - 1 - j)) (x := ((2 ^ (ℓ - 1 - j) : ℕ) : ℤ)) (ws_var (by norm_num))
      (fun m hq => heapAt_read hq hl hvW) <|
    bind_A (x := ((6 * ℓ + 9 : ℕ) : ℤ)) .add (ws_var (by norm_num)) trivial
      (fun Z m hZ _ _ => val_lt (by omega) hZ) <|
    bind_A (x := (if j = 0 then ((6 * ℓ + 9 : ℕ) : ℤ) else 0)) .mul (ws_var (by norm_num))
      (ws_var (by norm_num))
      (fun Z m hZ _ _ => bit_lt _ _ (lt_of_lt_of_le Nat.lt_two_pow_self
        (Nat.pow_le_pow_right (by norm_num) (by omega))))
      (hx := by evs; split_ifs <;> simp) <|
    bind_A (x := ((6 * ℓ + 7 * j + 19 : ℕ) : ℤ)) .add (ws_var (by norm_num)) trivial
      (fun Z m hZ _ _ => val_lt (by omega) hZ) <|
    bind_A (x := ((6 * ℓ + 7 * j + 20 : ℕ) : ℤ)) .add (ws_var (by norm_num)) trivial
      (fun Z m hZ _ _ => val_lt (by omega) hZ) <|
    bind_A (x := ((6 * ℓ + 7 * j + 20 + 1 : ℕ) : ℤ)) .add (ws_var (by norm_num)) trivial
      (fun Z m hZ _ _ => val_lt (by omega) hZ) <|
    bind_A (x := ((6 * ℓ + 7 * j + 20 + 2 : ℕ) : ℤ)) .add (ws_var (by norm_num)) trivial
      (fun Z m hZ _ _ => val_lt (by omega) hZ) <|
    bind_A (x := ((6 * ℓ + 7 * j + 20 + 3 : ℕ) : ℤ)) .add (ws_var (by norm_num)) trivial
      (fun Z m hZ _ _ => val_lt (by omega) hZ) <|
    bind_A (x := ((6 * ℓ + 7 * j + 20 + 5 : ℕ) : ℤ)) .add (ws_var (by norm_num)) trivial
      (fun Z m hZ _ _ => val_lt (by omega) hZ) <|
    bind_A (x := ((6 * ℓ + 7 * j + 17 : ℕ) : ℤ)) .add (ws_var (by norm_num)) trivial
      (fun Z m hZ _ _ => val_lt (by omega) hZ) <|
    bind_A (x := ((dqv ℓ j : ℕ) : ℤ)) .sub (ws_var (by norm_num)) (ws_var (by norm_num))
      (fun Z m hZ _ _ => val_lt (by unfold dqv; split_ifs <;> omega) hZ)
      (hx := by
        evs
        unfold dqv
        split_ifs with h0
        · subst h0
          push_cast
          ring
        · push_cast
          ring) <|
    bind_A (x := ((c * 2 ^ (ℓ - 1 - j) : ℕ) : ℤ)) .mul (ws_var (by norm_num)) (ws_var (by norm_num))
      (fun Z m hZ _ _ => by
        rw [Int.natAbs_natCast]
        exact lt_of_lt_of_le hcB (Nat.pow_le_pow_right (by norm_num) hZ)) <|
    bind_A (x := ((K + K : ℕ) : ℤ)) .add (ws_var (by norm_num)) (ws_var (by norm_num))
      (fun Z m hZ _ _ => val_lt (by omega) hZ) <|
    bind_A (x := ((ℓ - 1 - j : ℕ) : ℤ)) .add (ws_var (by norm_num)) trivial
      (fun Z m hZ _ _ => val_lt (by omega) hZ) <|
    outs_K (divAtoms 17) (atoms_ws (by rfl)) (fun Z hZ => atoms_lit (by rfl) Z (le_trans hB5 hZ))
      (by flat; exact (divAtoms_ev [(K : ℤ), (ℓ : ℤ), (c : ℤ), (D : ℤ), (a : ℤ), (j : ℤ), ((6 * ℓ : ℕ) : ℤ),
        ((7 * j : ℕ) : ℤ), ((6 * ℓ + 7 * j : ℕ) : ℤ), (if j = 0 then ((1 : ℕ) : ℤ) else 0),
        ((ℓ - 1 : ℕ) : ℤ), ((ℓ - 1 - j : ℕ) : ℤ), ((a + (ℓ - 1 - j) : ℕ) : ℤ), ((2 ^ (ℓ - 1 - j) : ℕ) : ℤ),
        ((6 * ℓ + 9 : ℕ) : ℤ), (if j = 0 then ((6 * ℓ + 9 : ℕ) : ℤ) else 0), ((6 * ℓ + 7 * j + 19 : ℕ) : ℤ)]
        (6 * ℓ + 7 * j + 20) (6 * ℓ + 7 * j + 17) (dqv ℓ j) c (K + K) (ℓ - 1 - j)))
  case bound =>
    simp only [divAtoms, List.length_cons, List.length_nil]
    omega

/-! ### The exchange -/

/-- The exchange over `[K, ℓ, c, D, a]`. -/
def midP : LProg :=
  .bind .mul (.var 1) (.lit 6) <| .bind .add (.var 0) (.lit 0) <| .bind .add (.var 3) (.lit 0) <|
  .bind .add (.var 5) (.lit 10) <| .bind .add (.var 5) (.lit 11) <| .bind .add (.var 5) (.lit 12) <|
  .bind .add (.var 5) (.lit 13) <| .bind .add (.var 5) (.lit 14) <| .bind .add (.var 5) (.lit 15) <|
  .bind .add (.var 5) (.lit 17) <| .bind .add (.var 5) (.lit 18) <| outsP (midAtoms 6)

theorem mid_twin (K ℓ c D a B : ℕ) (vW : List ℤ) (hB : 6 * ℓ + K + 100 ≤ B) (hDB : D < 2 ^ B) :
    ∃ W, W ≤ 200 ∧ IsTwin midP 5
      (fun ys m => ys = [(K : ℤ), (ℓ : ℤ), (c : ℤ), (D : ℤ), (a : ℤ)] ∧ HeapAt m a vW)
      (fun _ _ => encLEs (lmixMid K D (6 * ℓ + 10) (6 * ℓ + 11))) (fun _ => W) (fun _ => B) := by
  have hB5 : 5 ≤ B := by omega
  apply Exists.intro
  refine ⟨?bound, ?twin⟩
  case twin =>
    unfold midP
    exact
    bind_A (x := ((6 * ℓ : ℕ) : ℤ)) .mul (ws_var (by norm_num)) trivial
      (fun Z m hZ _ _ => val_lt (by omega) hZ) <|
    bind_A (x := (K : ℤ)) .add (ws_var (by norm_num)) trivial
      (fun Z m hZ _ _ => val_lt (by omega) hZ) <|
    bind_A (x := (D : ℤ)) .add (ws_var (by norm_num)) trivial
      (fun Z m hZ _ _ => by
        rw [Int.natAbs_natCast]
        exact lt_of_lt_of_le hDB (Nat.pow_le_pow_right (by norm_num) hZ)) <|
    bind_A (x := ((6 * ℓ + 10 : ℕ) : ℤ)) .add (ws_var (by norm_num)) trivial
      (fun Z m hZ _ _ => val_lt (by omega) hZ) <|
    bind_A (x := ((6 * ℓ + 11 : ℕ) : ℤ)) .add (ws_var (by norm_num)) trivial
      (fun Z m hZ _ _ => val_lt (by omega) hZ) <|
    bind_A (x := ((6 * ℓ + 11 + 1 : ℕ) : ℤ)) .add (ws_var (by norm_num)) trivial
      (fun Z m hZ _ _ => val_lt (by omega) hZ) <|
    bind_A (x := ((6 * ℓ + 11 + 2 : ℕ) : ℤ)) .add (ws_var (by norm_num)) trivial
      (fun Z m hZ _ _ => val_lt (by omega) hZ) <|
    bind_A (x := ((6 * ℓ + 11 + 3 : ℕ) : ℤ)) .add (ws_var (by norm_num)) trivial
      (fun Z m hZ _ _ => val_lt (by omega) hZ) <|
    bind_A (x := ((6 * ℓ + 11 + 4 : ℕ) : ℤ)) .add (ws_var (by norm_num)) trivial
      (fun Z m hZ _ _ => val_lt (by omega) hZ) <|
    bind_A (x := ((6 * ℓ + 11 + 6 : ℕ) : ℤ)) .add (ws_var (by norm_num)) trivial
      (fun Z m hZ _ _ => val_lt (by omega) hZ) <|
    bind_A (x := ((6 * ℓ + 11 + 7 : ℕ) : ℤ)) .add (ws_var (by norm_num)) trivial
      (fun Z m hZ _ _ => val_lt (by omega) hZ) <|
    outs_K (midAtoms 6) (atoms_ws (by rfl)) (fun Z hZ => atoms_lit (by rfl) Z (le_trans hB5 hZ))
      (by flat; exact (midAtoms_ev [(K : ℤ), (ℓ : ℤ), (c : ℤ), (D : ℤ), (a : ℤ), ((6 * ℓ : ℕ) : ℤ)]
        K D (6 * ℓ + 10) (6 * ℓ + 11)))
  case bound =>
    simp only [midAtoms, List.length_cons, List.length_nil]
    omega

/-! ### The program, piece by piece -/

theorem encLEs_flatMap {α : Type} (l : List α) (g : α → List LE) :
    encLEs (l.flatMap g) = l.flatMap fun x => encLEs (g x) := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.flatMap_cons, encLEs_append, ih]

theorem maPos_succ : ∀ (s t acc : ℕ), maPos t acc (s + 1) = t + 6 * s + 5
  | 0, t, acc => by simp [maPos]
  | s + 1, t, acc => by rw [maPos, maPos_succ s (t + 6) (t + 5)]; ring

theorem mul_enc (l c : ℕ) :
    encLEs (mulSteps 10 c 11 3 10 0 (l + 1)) =
      (List.range (l + 1)).flatMap fun j => encLEs (LX.mulStep (6 * j + 11) (mxi j) (6 * j + 10) 10 c j) := by
  rw [mulSteps_succ, encLEs_append, encLEs_flatMap, List.range_succ_eq_map, List.flatMap_cons,
    List.flatMap_map]
  congr 1
  apply List.flatMap_congr
  intro j _
  have e : mxi (j + 1) = 6 * (j + 1) + 5 := by simp [mxi]
  simp only [Nat.succ_eq_add_one, e]
  congr 2 <;> omega

theorem div_enc (l K c : ℕ) :
    encLEs (divSteps 10 c (K + K) (20 + 6 * (l + 1)) (17 + 6 * (l + 1)) 10 (l + 1)) =
      (List.range (l + 1)).flatMap fun j => encLEs (divStep (6 * (l + 1) + 7 * j + 20)
        (6 * (l + 1) + 7 * j + 17) (dqv (l + 1) j) 10 c (K + K) (l + 1 - 1 - j)) := by
  rw [divSteps_succ, encLEs_append, encLEs_flatMap, List.range_succ_eq_map, List.flatMap_cons,
    List.flatMap_map]
  congr 1
  · simp only [dqv, ite_true]
    congr 2 <;> omega
  · apply List.flatMap_congr
    intro j _
    have e : dqv (l + 1) (j + 1) = 6 * (l + 1) + 7 * (j + 1) + 19 := by simp [dqv]
    simp only [Nat.succ_eq_add_one, e]
    congr 2 <;> omega

theorem lmixProg_enc (K ℓ c D : ℕ) (hℓ : 1 ≤ ℓ) :
    encLEs (lmixProg K K K ℓ c D) = encLEs (lmixHead K K) ++
      (((List.range ℓ).flatMap fun j => encLEs (LX.mulStep (6 * j + 11) (mxi j) (6 * j + 10) 10 c j)) ++
      (encLEs (lmixMid K D (6 * ℓ + 10) (6 * ℓ + 11)) ++
      (List.range ℓ).flatMap fun j => encLEs (divStep (6 * ℓ + 7 * j + 20) (6 * ℓ + 7 * j + 17) (dqv ℓ j) 10 c
        (K + K) (ℓ - 1 - j)))) := by
  obtain ⟨l, rfl⟩ : ∃ l, ℓ = l + 1 := ⟨ℓ - 1, by omega⟩
  unfold lmixProg
  rw [encLEs_append, encLEs_append, encLEs_append, mul_enc, div_enc, maPos_succ,
    show 11 + 6 * l + 5 = 6 * (l + 1) + 10 by ring, show 11 + 6 * (l + 1) = 6 * (l + 1) + 11 by ring]

/-! ### The writer -/

/-- **The writer of the mixed exchange's let-program** over `[K, ℓ, c, D, a]`. -/
def mixWP : LProg :=
  .seq (outsP headAtoms) (.seq (.loop (.var 1) mulBodyP) (.seq midP (.loop (.var 1) divBodyP)))

theorem mixWP_twin (K ℓ c D a B : ℕ) (vW : List ℤ) (hℓ : 1 ≤ ℓ)
    (hvW : ∀ t ≤ ℓ, vW.getD t 0 = ((2 ^ t : ℕ) : ℤ)) (hvWl : ℓ < vW.length)
    (hB : 13 * ℓ + 2 * K + 100 ≤ B) (hcB : c * 2 ^ ℓ < 2 ^ B) (hDB : D < 2 ^ B) :
    IsTwin mixWP 5 (fun xs m => xs = [(K : ℤ), (ℓ : ℤ), (c : ℤ), (D : ℤ), (a : ℤ)] ∧ HeapAt m a vW)
      (fun _ _ => encLEs (lmixProg K K K ℓ c D))
      (fun _ => 2 * headAtoms.length + ((2 + ℓ * (200 + 2)) + (200 + (2 + ℓ * (300 + 2))))) (fun _ => B) := by
  have hB5 : 5 ≤ B := by omega
  have hQ : StableH fun m => HeapAt m a vW := stableH_heapAt a vW
  have hc : ∀ t ≤ ℓ, c * 2 ^ t < 2 ^ B := fun t ht =>
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) ht)) hcB
  have hmul : ∀ j, j < ℓ → IsTwin mulBodyP 6
      (fun ys m => ys = [(K : ℤ), (ℓ : ℤ), (c : ℤ), (D : ℤ), (a : ℤ)] ++ [(j : ℤ)] ∧ HeapAt m a vW)
      (fun _ _ => encLEs (LX.mulStep (6 * j + 11) (mxi j) (6 * j + 10) 10 c j)) (fun _ => 200) (fun _ => B) := by
    intro j hj
    obtain ⟨W, hW, hT⟩ := mulBody_twin K ℓ c D a j B vW hj (hvW j hj.le) (by omega) (by omega) (hc j hj.le)
    exact mono_K hT hW le_rfl
  have hdiv : ∀ j, j < ℓ → IsTwin divBodyP 6
      (fun ys m => ys = [(K : ℤ), (ℓ : ℤ), (c : ℤ), (D : ℤ), (a : ℤ)] ++ [(j : ℤ)] ∧ HeapAt m a vW)
      (fun _ _ => encLEs (divStep (6 * ℓ + 7 * j + 20) (6 * ℓ + 7 * j + 17) (dqv ℓ j) 10 c (K + K)
        (ℓ - 1 - j))) (fun _ => 300) (fun _ => B) := by
    intro j hj
    obtain ⟨W, hW, hT⟩ := divBody_twin K ℓ c D a j B vW hj (hvW _ (by omega)) hvWl (by omega)
      (hc _ (by omega))
    exact mono_K hT hW le_rfl
  obtain ⟨Wm, hWm, hM⟩ := mid_twin K ℓ c D a B vW (by omega) hDB
  have h0 : IsTwin (outsP headAtoms) 5
      (fun xs m => xs = [(K : ℤ), (ℓ : ℤ), (c : ℤ), (D : ℤ), (a : ℤ)] ∧ HeapAt m a vW)
      (fun _ _ => encLEs (lmixHead K K)) (fun _ => 2 * headAtoms.length) (fun _ => B) :=
    outs_K headAtoms (atoms_ws (by rfl)) (fun Z hZ => atoms_lit (by rfl) Z (le_trans hB5 hZ))
      (by simp [headAtoms, Atom.ev, encLEs, lmixHead, encLE, encWE, opd])
  have h1 := loop_K (Q := fun m => HeapAt m a vW) (k := 5)
    (xs₀ := [(K : ℤ), (ℓ : ℤ), (c : ℤ), (D : ℤ), (a : ℤ)]) rfl hQ (c := .var 1) (ws_var (by norm_num))
    (K := ℓ) (by simp [Atom.ev]) (hmul 0 hℓ).ws hmul
  have h3 := loop_K (Q := fun m => HeapAt m a vW) (k := 5)
    (xs₀ := [(K : ℤ), (ℓ : ℤ), (c : ℤ), (D : ℤ), (a : ℤ)]) rfl hQ (c := .var 1) (ws_var (by norm_num))
    (K := ℓ) (by simp [Atom.ev]) (hdiv 0 hℓ).ws hdiv
  have h2 := mono_K hM hWm le_rfl
  refine (seqK hQ h0 (seqK hQ h1 (seqK hQ h2 h3))).mono (fun _ _ _ h => h) ?_ (fun _ => le_rfl)
    (fun _ => le_rfl)
  intro _ _ _ _
  rw [lmixProg_enc K ℓ c D hℓ]

end GenA2

end RS

end Refined

end LinearQuerySynthesis

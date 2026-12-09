import LinearQuerySynthesis.Consistency.UniformQGen.TW21.HhVal

set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

/-!
* **`hhFW_twin`**: `hhFW` over `[Kh + q, Kh, q, a, 2^Kh]` (the powers `2^s`, `s ≤ Kh`, on the heap at
  `a`) writes `encLEs (lxorProg Kh q)`: the head, the thermometer levels `k < Kh` (two loops over
  `j < 2^k` each, `2^k` read from the heap), the `q` exclusive ors;
* **`hhOW_twin`**: `hhOW` over `[Kh, q, Kh + q, 2^(Kh+1)]` writes `encPr (ofFn (lxorO Kh q))`.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

open IBC IBC.LP Elem Elem.GenQ NumL SLC Refined.LX TwinRC TwinLX

/-- Read a parameter at a natural number. -/
local macro "evt" : tactic => `(tactic| simp only [Atom.ev, List.getD_cons_succ, List.getD_cons_zero,
  List.cons_append, List.nil_append, Int.toNat_natCast])

theorem pow_le_pow2 {k K : ℕ} (h : k ≤ K) : 2 ^ k ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) h

/-! ### One thermometer level -/

theorem hhOrB_twin (t Kh q a k j B : ℕ) (vW : List ℤ) (hB : t + (2 ^ k - 1) + j ≤ B) (hB5 : 5 ≤ B) :
    ∃ W, W ≤ 41 ∧ IsTwin hhOrB 11
      (fun ys m => ys = [(t : ℤ), (Kh : ℤ), (q : ℤ), (a : ℤ), ((2 ^ Kh : ℕ) : ℤ), (k : ℤ), ((a + k : ℕ) : ℤ),
        ((2 ^ k : ℕ) : ℤ), ((t + 2 ^ k : ℕ) : ℤ), ((t + (2 ^ k - 1) : ℕ) : ℤ)] ++ [(j : ℤ)] ∧ HeapAt m a vW)
      (fun _ _ => encLE (thOrN t k j)) (fun _ => W) (fun _ => B) := by
  apply Exists.intro
  refine ⟨?bound, ?twin⟩
  case twin =>
    unfold hhOrB
    exact bind_A (x := ((t + (2 ^ k - 1) + j : ℕ) : ℤ)) .add (ws_var (by norm_num)) (ws_var (by norm_num))
        (fun Z m hZ _ _ => val_lt hB hZ) <|
      outs_K (hhOrA 5 11) (atoms_ws (by rfl)) (fun Z hZ => atoms_lit (by rfl) Z (le_trans hB5 hZ))
        (by simp [hhOrA, Atom.ev, encLE, thOrN, encWE, LX.orE, opd, WExp.size])
  case bound =>
    simp only [hhOrA, List.length_cons, List.length_nil]
    omega

theorem hhAndB_twin (t Kh q a k j B : ℕ) (vW : List ℤ) (hB : t + (2 ^ k - 1) + j ≤ B) (hB5 : 5 ≤ B) :
    ∃ W, W ≤ 25 ∧ IsTwin hhAndB 11
      (fun ys m => ys = [(t : ℤ), (Kh : ℤ), (q : ℤ), (a : ℤ), ((2 ^ Kh : ℕ) : ℤ), (k : ℤ), ((a + k : ℕ) : ℤ),
        ((2 ^ k : ℕ) : ℤ), ((t + 2 ^ k : ℕ) : ℤ), ((t + (2 ^ k - 1) : ℕ) : ℤ)] ++ [(j : ℤ)] ∧ HeapAt m a vW)
      (fun _ _ => encLE (thAndN t k j)) (fun _ => W) (fun _ => B) := by
  apply Exists.intro
  refine ⟨?bound, ?twin⟩
  case twin =>
    unfold hhAndB
    exact bind_A (x := ((t + (2 ^ k - 1) + j : ℕ) : ℤ)) .add (ws_var (by norm_num)) (ws_var (by norm_num))
        (fun Z m hZ _ _ => val_lt hB hZ) <|
      outs_K (hhAndA 5 11) (atoms_ws (by rfl)) (fun Z hZ => atoms_lit (by rfl) Z (le_trans hB5 hZ))
        (by simp [hhAndA, Atom.ev, encLE, thAndN, encWE, LX.andE, opd])
  case bound =>
    simp only [hhAndA, List.length_cons, List.length_nil]
    omega

theorem hhOrL_twin (t Kh q a k B : ℕ) (vW : List ℤ) (hk : k ≤ Kh) (hB : t + 2 * 2 ^ Kh ≤ B) (hB5 : 5 ≤ B) :
    IsTwin (.loop (.var 7) hhOrB) 10
      (fun xs m => xs = [(t : ℤ), (Kh : ℤ), (q : ℤ), (a : ℤ), ((2 ^ Kh : ℕ) : ℤ), (k : ℤ), ((a + k : ℕ) : ℤ),
        ((2 ^ k : ℕ) : ℤ), ((t + 2 ^ k : ℕ) : ℤ), ((t + (2 ^ k - 1) : ℕ) : ℤ)] ∧ HeapAt m a vW)
      (fun _ _ => (List.range (2 ^ k)).flatMap fun j => encLE (thOrN t k j))
      (fun _ => 2 + 2 ^ k * (41 + 2)) (fun _ => B) := by
  have hp := pow_le_pow2 hk
  have h1 := Nat.one_le_two_pow (n := k)
  have hb : ∀ j : ℕ, j < 2 ^ k → IsTwin hhOrB 11
      (fun ys m => ys = [(t : ℤ), (Kh : ℤ), (q : ℤ), (a : ℤ), ((2 ^ Kh : ℕ) : ℤ), (k : ℤ), ((a + k : ℕ) : ℤ),
        ((2 ^ k : ℕ) : ℤ), ((t + 2 ^ k : ℕ) : ℤ), ((t + (2 ^ k - 1) : ℕ) : ℤ)] ++ [(j : ℤ)] ∧ HeapAt m a vW)
      (fun _ _ => encLE (thOrN t k j)) (fun _ => 41) (fun _ => B) := fun j hj => by
    obtain ⟨W, hW, hT⟩ := hhOrB_twin t Kh q a k j B vW (by omega) hB5
    exact mono_K hT hW le_rfl
  obtain ⟨_, _, h0⟩ := hhOrB_twin t Kh q a k 0 B vW (by omega) hB5
  exact loop_K (k := 10) (xs₀ := [(t : ℤ), (Kh : ℤ), (q : ℤ), (a : ℤ), ((2 ^ Kh : ℕ) : ℤ), (k : ℤ), ((a + k : ℕ) : ℤ),
        ((2 ^ k : ℕ) : ℤ), ((t + 2 ^ k : ℕ) : ℤ), ((t + (2 ^ k - 1) : ℕ) : ℤ)]) rfl (stableH_heapAt a vW)
    (ws_var (by norm_num)) (by evt) h0.ws hb

theorem hhAndL_twin (t Kh q a k B : ℕ) (vW : List ℤ) (hk : k ≤ Kh) (hB : t + 2 * 2 ^ Kh ≤ B) (hB5 : 5 ≤ B) :
    IsTwin (.loop (.var 7) hhAndB) 10
      (fun xs m => xs = [(t : ℤ), (Kh : ℤ), (q : ℤ), (a : ℤ), ((2 ^ Kh : ℕ) : ℤ), (k : ℤ), ((a + k : ℕ) : ℤ),
        ((2 ^ k : ℕ) : ℤ), ((t + 2 ^ k : ℕ) : ℤ), ((t + (2 ^ k - 1) : ℕ) : ℤ)] ∧ HeapAt m a vW)
      (fun _ _ => (List.range (2 ^ k)).flatMap fun j => encLE (thAndN t k j))
      (fun _ => 2 + 2 ^ k * (25 + 2)) (fun _ => B) := by
  have hp := pow_le_pow2 hk
  have h1 := Nat.one_le_two_pow (n := k)
  have hb : ∀ j : ℕ, j < 2 ^ k → IsTwin hhAndB 11
      (fun ys m => ys = [(t : ℤ), (Kh : ℤ), (q : ℤ), (a : ℤ), ((2 ^ Kh : ℕ) : ℤ), (k : ℤ), ((a + k : ℕ) : ℤ),
        ((2 ^ k : ℕ) : ℤ), ((t + 2 ^ k : ℕ) : ℤ), ((t + (2 ^ k - 1) : ℕ) : ℤ)] ++ [(j : ℤ)] ∧ HeapAt m a vW)
      (fun _ _ => encLE (thAndN t k j)) (fun _ => 25) (fun _ => B) := fun j hj => by
    obtain ⟨W, hW, hT⟩ := hhAndB_twin t Kh q a k j B vW (by omega) hB5
    exact mono_K hT hW le_rfl
  obtain ⟨_, _, h0⟩ := hhAndB_twin t Kh q a k 0 B vW (by omega) hB5
  exact loop_K (k := 10) (xs₀ := [(t : ℤ), (Kh : ℤ), (q : ℤ), (a : ℤ), ((2 ^ Kh : ℕ) : ℤ), (k : ℤ), ((a + k : ℕ) : ℤ),
        ((2 ^ k : ℕ) : ℤ), ((t + 2 ^ k : ℕ) : ℤ), ((t + (2 ^ k - 1) : ℕ) : ℤ)]) rfl (stableH_heapAt a vW)
    (ws_var (by norm_num)) (by evt) h0.ws hb

theorem sub_one_cast (t k : ℕ) : ((t : ℤ) + ((2 ^ k : ℕ) : ℤ)) - 1 = (t : ℤ) + ((2 ^ k - 1 : ℕ) : ℤ) := by
  have := Nat.one_le_two_pow (n := k)
  push_cast [Nat.cast_sub this]
  ring

theorem hhLvB_twin (t Kh q a k B : ℕ) (vW : List ℤ) (hk : k ≤ Kh) (hvW : vW.getD k 0 = ((2 ^ k : ℕ) : ℤ))
    (hkl : k < vW.length) (hB : t + 2 * 2 ^ Kh ≤ B) (hB5 : 5 ≤ B) :
    ∃ W, W ≤ 8 + 2 * (2 + 2 ^ Kh * 43) ∧ IsTwin hhLvB 6
      (fun ys m => ys = [(t : ℤ), (Kh : ℤ), (q : ℤ), (a : ℤ), ((2 ^ Kh : ℕ) : ℤ)] ++ [(k : ℤ)] ∧ HeapAt m a vW)
      (fun _ _ => hhThV t k) (fun _ => W) (fun _ => B) := by
  have hp := pow_le_pow2 hk
  have h1 := Nat.one_le_two_pow (n := k)
  apply Exists.intro
  refine ⟨?bound, ?twin⟩
  case twin =>
    unfold hhLvB
    exact bind_A (x := ((a + k : ℕ) : ℤ)) .add (ws_var (by norm_num)) (ws_var (by norm_num))
        (fun Z m _ hq hM => heapAt_addr hq hkl hM) <|
      hget_A (A := a + k) (x := ((2 ^ k : ℕ) : ℤ)) (ws_var (by norm_num))
        (fun m hq => heapAt_read hq hkl hvW) <|
      bind_A (x := ((t + 2 ^ k : ℕ) : ℤ)) .add (ws_var (by norm_num)) (ws_var (by norm_num))
        (fun Z m hZ _ _ => val_lt (by omega) hZ) <|
      bind_A (x := ((t + (2 ^ k - 1) : ℕ) : ℤ)) .sub (ws_var (by norm_num)) trivial
        (fun Z m hZ _ _ => val_lt (by omega) hZ) (hx := by evs; exact sub_one_cast t k) <|
      seqK (stableH_heapAt a vW) (hhOrL_twin t Kh q a k B vW hk hB hB5) (hhAndL_twin t Kh q a k B vW hk hB hB5)
  case bound =>
    have : 2 ^ k * 43 ≤ 2 ^ Kh * 43 := Nat.mul_le_mul_right _ hp
    have : 2 ^ k * 27 ≤ 2 ^ Kh * 43 := le_trans (Nat.mul_le_mul_left _ (by norm_num)) this
    omega

/-! ### The exclusive ors -/

theorem hhXB_twin (Kh q a j B : ℕ) (vW : List ℤ) (hj : j < q) (hB : Kh + q + 2 ^ Kh + q ≤ B) (hB5 : 5 ≤ B) :
    ∃ W, W ≤ 100 ∧ IsTwin hhXB 6
      (fun ys m => ys = [((Kh + q : ℕ) : ℤ), (Kh : ℤ), (q : ℤ), (a : ℤ), ((2 ^ Kh : ℕ) : ℤ)] ++ [(j : ℤ)] ∧
        HeapAt m a vW)
      (fun _ _ => encLE (lxorXN Kh q j)) (fun _ => W) (fun _ => B) := by
  have h1 := Nat.one_le_two_pow (n := Kh)
  apply Exists.intro
  refine ⟨?bound, ?twin⟩
  case twin =>
    unfold hhXB
    exact bind_A (x := ((Kh + j : ℕ) : ℤ)) .add (ws_var (by norm_num)) (ws_var (by norm_num))
        (fun Z m hZ _ _ => val_lt (by omega) hZ) <|
      bind_A (x := ((Kh + q + 2 ^ Kh : ℕ) : ℤ)) .add (ws_var (by norm_num)) (ws_var (by norm_num))
        (fun Z m hZ _ _ => val_lt (by omega) hZ) <|
      bind_A (x := ((Kh + q + (2 ^ Kh - 1) : ℕ) : ℤ)) .sub (ws_var (by norm_num)) trivial
        (fun Z m hZ _ _ => val_lt (by omega) hZ)
        (hx := by evs; have := sub_one_cast (Kh + q) Kh; push_cast at this ⊢; linarith) <|
      bind_A (x := ((Kh + q + (2 ^ Kh - 1) + j : ℕ) : ℤ)) .add (ws_var (by norm_num)) (ws_var (by norm_num))
        (fun Z m hZ _ _ => val_lt (by omega) hZ) <|
      outs_K (hhXorA 6 9) (atoms_ws (by rfl)) (fun Z hZ => atoms_lit (by rfl) Z (le_trans hB5 hZ))
        (by simp [hhXorA, Atom.ev, encLE, lxorXN, encWE, LX.xorE, opd, WExp.size])
  case bound =>
    simp only [hhXorA, List.length_cons, List.length_nil]
    omega

/-! ### The writer -/

theorem hhFW_twin (Kh q a B : ℕ) (vW : List ℤ) (hvW : ∀ s ≤ Kh, vW.getD s 0 = ((2 ^ s : ℕ) : ℤ))
    (hvWl : Kh < vW.length) (hB : Kh + q + 2 * 2 ^ Kh + q ≤ B) (hB5 : 5 ≤ B) :
    IsTwin hhFW 5
      (fun xs m => xs = [((Kh + q : ℕ) : ℤ), (Kh : ℤ), (q : ℤ), (a : ℤ), ((2 ^ Kh : ℕ) : ℤ)] ∧ HeapAt m a vW)
      (fun _ _ => encLEs (lxorProg Kh q))
      (fun _ => 2 * hhHeadA.length + ((2 + Kh * ((8 + 2 * (2 + 2 ^ Kh * 43)) + 2)) + (2 + q * (100 + 2))))
      (fun _ => B) := by
  have hQ : StableH fun m => HeapAt m a vW := stableH_heapAt a vW
  have hLv : ∀ k, k < Kh → IsTwin hhLvB 6
      (fun ys m => ys = [((Kh + q : ℕ) : ℤ), (Kh : ℤ), (q : ℤ), (a : ℤ), ((2 ^ Kh : ℕ) : ℤ)] ++ [(k : ℤ)] ∧
        HeapAt m a vW)
      (fun _ _ => hhThV (Kh + q) k) (fun _ => 8 + 2 * (2 + 2 ^ Kh * 43)) (fun _ => B) := fun k hk => by
    obtain ⟨W, hW, hT⟩ := hhLvB_twin (Kh + q) Kh q a k B vW hk.le (hvW k hk.le) (by omega) (by omega) hB5
    exact mono_K hT hW le_rfl
  have hX : ∀ j, j < q → IsTwin hhXB 6
      (fun ys m => ys = [((Kh + q : ℕ) : ℤ), (Kh : ℤ), (q : ℤ), (a : ℤ), ((2 ^ Kh : ℕ) : ℤ)] ++ [(j : ℤ)] ∧
        HeapAt m a vW)
      (fun _ _ => encLE (lxorXN Kh q j)) (fun _ => 100) (fun _ => B) := fun j hj => by
    obtain ⟨W, hW, hT⟩ := hhXB_twin Kh q a j B vW hj (by omega) hB5
    exact mono_K hT hW le_rfl
  obtain ⟨_, _, hLv0⟩ := hhLvB_twin 0 0 0 0 0 5 [1] le_rfl rfl (by norm_num) (by norm_num) le_rfl
  obtain ⟨_, _, hX0⟩ := hhXB_twin 0 1 0 0 5 [] (by norm_num) (by norm_num) le_rfl
  have h0 : IsTwin (outsP hhHeadA) 5
      (fun xs m => xs = [((Kh + q : ℕ) : ℤ), (Kh : ℤ), (q : ℤ), (a : ℤ), ((2 ^ Kh : ℕ) : ℤ)] ∧ HeapAt m a vW)
      (fun _ _ => [1, 0, 0, 0, 6, -1, 0, 0]) (fun _ => 2 * hhHeadA.length) (fun _ => B) :=
    outs_K hhHeadA (atoms_ws (by rfl)) (fun Z hZ => atoms_lit (by rfl) Z (le_trans hB5 hZ))
      (by simp [hhHeadA, Atom.ev])
  have h1 := loop_K (Q := fun m => HeapAt m a vW) (k := 5)
    (xs₀ := [((Kh + q : ℕ) : ℤ), (Kh : ℤ), (q : ℤ), (a : ℤ), ((2 ^ Kh : ℕ) : ℤ)]) rfl hQ (c := .var 1)
    (ws_var (by norm_num)) (K := Kh) (by evt) hLv0.ws hLv
  have h2 := loop_K (Q := fun m => HeapAt m a vW) (k := 5)
    (xs₀ := [((Kh + q : ℕ) : ℤ), (Kh : ℤ), (q : ℤ), (a : ℤ), ((2 ^ Kh : ℕ) : ℤ)]) rfl hQ (c := .var 2)
    (ws_var (by norm_num)) (K := q) (by evt) hX0.ws hX
  refine (seqK hQ h0 (seqK hQ h1 h2)).mono (fun _ _ _ h => h) ?_ (fun _ => le_rfl) (fun _ => le_rfl)
  intro _ _ _ _
  rw [encLEs_lxorProg]

/-! ### The output map -/

theorem hhOB_twin (Kh q j B : ℕ) (hj : j < q) (hB : Kh + q + 2 ^ (Kh + 1) + q ≤ B) (hB5 : 5 ≤ B) :
    ∃ W, W ≤ 7 ∧ IsTwin hhOB 5
      (fun ys _ => ys = [(Kh : ℤ), (q : ℤ), ((Kh + q : ℕ) : ℤ), ((2 ^ (Kh + 1) : ℕ) : ℤ)] ++ [(j : ℤ)] ∧ True)
      (fun _ _ => [((Kh + q + (2 ^ (Kh + 1) - 1) + j : ℕ) : ℤ), 0]) (fun _ => W) (fun _ => B) := by
  have h1 := Nat.one_le_two_pow (n := Kh + 1)
  apply Exists.intro
  refine ⟨?bound, ?twin⟩
  case twin =>
    unfold hhOB
    exact bind_A (x := ((Kh + q + 2 ^ (Kh + 1) : ℕ) : ℤ)) .add (ws_var (by norm_num)) (ws_var (by norm_num))
        (fun Z m hZ _ _ => val_lt (by omega) hZ) <|
      bind_A (x := ((Kh + q + (2 ^ (Kh + 1) - 1) : ℕ) : ℤ)) .sub (ws_var (by norm_num)) trivial
        (fun Z m hZ _ _ => val_lt (by omega) hZ)
        (hx := by evs; have := sub_one_cast (Kh + q) (Kh + 1); push_cast at this ⊢; linarith) <|
      bind_A (x := ((Kh + q + (2 ^ (Kh + 1) - 1) + j : ℕ) : ℤ)) .add (ws_var (by norm_num)) (ws_var (by norm_num))
        (fun Z m hZ _ _ => val_lt (by omega) hZ) <|
      outs_K [.var 7, .lit 0] (atoms_ws (by rfl)) (fun Z hZ => atoms_lit (by rfl) Z (le_trans hB5 hZ))
        (by simp [Atom.ev])
  case bound =>
    simp only [List.length_cons, List.length_nil]
    omega

theorem hhOA_twin (Kh q i B : ℕ) (hB5 : 5 ≤ B) :
    IsTwin (outsP [.var 4, .lit 0]) 5
      (fun ys _ => ys = [(Kh : ℤ), (q : ℤ), ((Kh + q : ℕ) : ℤ), ((2 ^ (Kh + 1) : ℕ) : ℤ)] ++ [(i : ℤ)] ∧ True)
      (fun _ _ => [(i : ℤ), 0]) (fun _ => 2 * 2) (fun _ => B) :=
  outs_K _ (atoms_ws (by rfl)) (fun Z hZ => atoms_lit (by rfl) Z (le_trans hB5 hZ)) (by simp [Atom.ev])

theorem hhOW_twin (Kh q B : ℕ) (hB : Kh + q + 2 ^ (Kh + 1) + q ≤ B) (hB5 : 5 ≤ B) :
    IsTwin hhOW 4
      (fun xs _ => xs = [(Kh : ℤ), (q : ℤ), ((Kh + q : ℕ) : ℤ), ((2 ^ (Kh + 1) : ℕ) : ℤ)] ∧ True)
      (fun _ _ => TwinRC.encPr (List.ofFn (lxorO Kh q))) (fun _ => (2 + Kh * (4 + 2)) + (2 + q * (7 + 2)))
      (fun _ => B) := by
  have hQ : StableH fun _ : Mem => True := stableH_const True
  have hb : ∀ j : ℕ, j < q → IsTwin hhOB 5
      (fun ys _ => ys = [(Kh : ℤ), (q : ℤ), ((Kh + q : ℕ) : ℤ), ((2 ^ (Kh + 1) : ℕ) : ℤ)] ++ [(j : ℤ)] ∧ True)
      (fun _ _ => [((Kh + q + (2 ^ (Kh + 1) - 1) + j : ℕ) : ℤ), 0]) (fun _ => 7) (fun _ => B) := fun j hj => by
    obtain ⟨W, hW, hT⟩ := hhOB_twin Kh q j B hj hB hB5
    exact mono_K hT hW le_rfl
  obtain ⟨_, _, hOB0⟩ := hhOB_twin 0 1 0 5 (by norm_num) (by norm_num) le_rfl
  have h1 := loop_K (Q := fun _ : Mem => True) (k := 4)
    (xs₀ := [(Kh : ℤ), (q : ℤ), ((Kh + q : ℕ) : ℤ), ((2 ^ (Kh + 1) : ℕ) : ℤ)]) rfl hQ (c := .var 0)
    (ws_var (by norm_num)) (K := Kh) (by evt) (hhOA_twin 0 0 0 B hB5).ws
    (fun i _ => hhOA_twin Kh q i B hB5)
  have h2 := loop_K (Q := fun _ : Mem => True) (k := 4)
    (xs₀ := [(Kh : ℤ), (q : ℤ), ((Kh + q : ℕ) : ℤ), ((2 ^ (Kh + 1) : ℕ) : ℤ)]) rfl hQ (c := .var 1)
    (ws_var (by norm_num)) (K := q) (by evt) hOB0.ws hb
  refine (seqK hQ h1 h2).mono (fun _ _ _ h => h) ?_ (fun _ => le_rfl) (fun _ => le_rfl)
  intro _ _ _ _
  rw [encPr_lxorO]

end GenA2

end RS

end Refined

end LinearQuerySynthesis

import LinearQuerySynthesis.Consistency.TerminalRows.W3i.LPBase
import LinearQuerySynthesis.Consistency.TerminalRows.W5j.G0TabPure
import LinearQuerySynthesis.Consistency.TerminalRows.W5q.AngGen
import LinearQuerySynthesis.Consistency.TerminalRows.W5j.G0Acc
set_option autoImplicit false

/-! Powers of two; per leaf `L`: its ones `pcB`, trailing ones `tOB` and bit reversal `brB`, one bit per step. -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace GateTwin

open IBC IBC.LP SLC TwinRC

/-- The powers `1, 2, …, 2^K`. -/
def pows (K : ℕ) : List ℤ := (List.range (K + 1)).map fun i => ((2 ^ i : ℕ) : ℤ)

/-- The reversal of the first `i` bits, at width `K`. -/
def brP (K i L : ℕ) : ℕ := ∑ e ∈ Finset.range i, bitB L e * 2 ^ (K - 1 - e)

theorem pows_read {m : Mem} {aP K i : ℕ} (h : HeapAt m aP (pows K)) (hi : i ≤ K) :
    m.heap.getD (aP + i) 0 = ((2 ^ i : ℕ) : ℤ) ∧ aP + i < m.heap.length := by
  refine ⟨?_, by have := h.1; simp [pows] at this; omega⟩
  rw [h.2 i (by simp [pows]; omega)]
  simp [pows, List.getD_eq_getElem?_getD, show i < K + 1 by omega]

theorem getD_pre' (xs l : List ℤ) {j : ℕ} (h : j < xs.length) : (xs ++ l).getD j 0 = xs.getD j 0 := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.IBC.LP.getD_append_lt, *]

theorem pc_le_i (i L : ℕ) : pcB i L ≤ i := by
  unfold pcB
  calc _ ≤ ∑ d ∈ Finset.range i, 1 := Finset.sum_le_sum (fun d _ => bit_le_one L d)
    _ = i := by simp

theorem tO_le_i (i L : ℕ) : tOB i L ≤ i := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.RandomSubcubic.GateTwin.tO_le, *]

theorem brP_le (K L : ℕ) : ∀ i, i ≤ K → brP K i L + 2 ^ (K - i) ≤ 2 ^ K
  | 0, _ => by simp [brP]
  | i + 1, h => by
    have ih := brP_le K L i (by omega)
    have hb := bit_le_one L i
    have e : 2 ^ (K - i) = 2 * 2 ^ (K - 1 - i) := by
      rw [show K - i = (K - 1 - i) + 1 by omega, pow_succ]; ring
    have : bitB L i * 2 ^ (K - 1 - i) ≤ 2 ^ (K - 1 - i) := by
      calc _ ≤ 1 * 2 ^ (K - 1 - i) := Nat.mul_le_mul_right _ hb
        _ = _ := Nat.one_mul _
    unfold brP at ih ⊢
    rw [Finset.sum_range_succ, show K - (i + 1) = K - 1 - i by omega]
    omega

/-! ## Steps -/

/-- Powers (level `9` over `[b, w, aR, aZ, K, i, ℓ, ℓ - 1, v]`): `2 v`. -/
def powStep : LProg := .bind .mul (.var 8) (.lit 2) (.out (.var 9))

theorem powStep_twin (K BB : ℕ) (hBB : ∀ Z, BB ≤ Z → 2 * (2 ^ K + K) + 2 < 2 ^ Z) (hB2 : 2 ≤ BB)
    {Q : List ℤ → Mem → Prop} :
    IsTwin powStep 9 (fun ys m => ∃ (xs : List ℤ) (i ℓ : ℕ),
        ys = xs ++ [(i : ℤ), (ℓ : ℤ), (ℓ : ℤ) - 1, ((2 ^ i : ℕ) : ℤ)] ∧ xs.length = 5 ∧ i < K ∧ Q xs m)
      (fun ys _ => [((2 ^ ((ys.getD 5 0).toNat + 1) : ℕ) : ℤ)]) (fun _ => 3) (fun _ => BB) := by
  refine TW5.ofFits (by simp [powStep, LProg.WS, Atom.WS]) ?_ ?_ ?_
    (fun _ => by simp only [powStep, LProg.lmax, Atom.lmax]; simp; omega)
  · rintro ys m - ⟨xs, i, ℓ, rfl, hxl, -, -⟩
    simp only [powStep, LProg.run, Atom.ev, Op.app, List.append_assoc, List.cons_append, List.nil_append,
      List.getD_append_right, hxl, List.getD_cons_succ, List.getD_cons_zero,
      Int.toNat_natCast, Nat.reduceSub, Nat.le_refl, Nat.reduceLeDiff]
    push_cast; ring_nf
  · intro _ _ _ _; simp [powStep, LProg.work]
  · rintro Z ys m - ⟨xs, i, ℓ, rfl, hxl, hi, -⟩ hB - - h1 -
    have h2 := hBB Z hB
    have hp : 2 ^ (i + 1) ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) hi
    simp only [powStep, LProg.Fits, Atom.ev, Op.app, List.getD_append_right, hxl, List.getD_cons_succ,
      List.getD_cons_zero, Nat.reduceSub, Nat.reduceLeDiff]
    refine ⟨?_, by omega⟩
    rw [show ((2 ^ i : ℕ) : ℤ) * 2 = ((2 ^ (i + 1) : ℕ) : ℤ) by push_cast; ring]
    simp only [Int.natAbs_natCast]; omega

theorem getD_app0 (xs l : List ℤ) : (xs ++ l).getD xs.length 0 = l.getD 0 0 := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.IBC.LP.W5q.getD_append_len0, *]

/-- What a step needs of the parameters: `K` at `4`, the powers at `aP` (at `7`), the leaf at `iL`. -/
def StepQ (K iL : ℕ) (xs : List ℤ) (m : Mem) : Prop :=
  ∃ (aP L : ℕ), xs.getD 4 0 = K ∧ xs.getD 7 0 = aP ∧ xs.getD iL 0 = L ∧ L < 2 ^ K ∧ HeapAt m aP (pows K)

/-- The ones (level `k + 4`): `v + bit_i L`. -/
def pcStep (k : ℕ) : LProg :=
  .bind .add (.var 7) (.var k) <| .hget (.var (k + 4)) <| .bind .div (.var 10) (.var (k + 5)) <|
  .bind .mod (.var (k + 6)) (.lit 2) <| .bind .add (.var (k + 3)) (.var (k + 7)) <| .out (.var (k + 8))

theorem pcStep_twin (k K BB : ℕ) (hk : 11 ≤ k) (hBB : ∀ Z, BB ≤ Z → 2 * (2 ^ K + K) + 2 < 2 ^ Z) (hB2 : 2 ≤ BB)
    {Q : List ℤ → Mem → Prop} (hQ : ∀ xs m, Q xs m → StepQ K 10 xs m) :
    IsTwin (pcStep k) (k + 4) (fun ys m => ∃ (xs : List ℤ) (i ℓ : ℕ),
        ys = xs ++ [(i : ℤ), (ℓ : ℤ), (ℓ : ℤ) - 1, ((pcB i (xs.getD 10 0).toNat : ℕ) : ℤ)] ∧ xs.length = k ∧
          i < K ∧ Q xs m)
      (fun ys _ => [((pcB ((ys.getD k 0).toNat + 1) ((ys.take k).getD 10 0).toNat : ℕ) : ℤ)])
      (fun _ => 8) (fun _ => BB) := by
  refine TW5.ofFits (by simp [pcStep, LProg.WS, Atom.WS]; omega) ?_ ?_ ?_
    (fun _ => by simp only [pcStep, LProg.lmax, Atom.lmax]; simp; omega)
  all_goals
    first
    | (rintro ys m - ⟨xs, i, ℓ, rfl, rfl, hi, hq⟩)
    | (rintro Z ys m - ⟨xs, i, ℓ, rfl, rfl, hi, hq⟩ hB - hM h1 -)
  all_goals
    obtain ⟨aP, L, h4, h7, h10, hL, hP⟩ := hQ xs m hq
    have g7 : ∀ l, (xs ++ l).getD 7 0 = aP := fun l => by rw [getD_pre' _ _ (by omega), h7]
    have g10 : ∀ l, (xs ++ l).getD 10 0 = L := fun l => by rw [getD_pre' _ _ (by omega), h10]
    obtain ⟨hPi, hPl⟩ := pows_read hP (i := i) (by omega)
    have e1 : (L : ℤ) / ((2 ^ i : ℕ) : ℤ) = ((L / 2 ^ i : ℕ) : ℤ) := (Int.natCast_div _ _).symm
    have e2 : ((L / 2 ^ i : ℕ) : ℤ) % 2 = ((bitB L i : ℕ) : ℤ) := by
      rw [bitB, Int.natCast_mod]; rfl
    have e3 : ((pcB i L : ℕ) : ℤ) + ((bitB L i : ℕ) : ℤ) = ((pcB (i + 1) L : ℕ) : ℤ) := by
      rw [pcB, pcB, Finset.sum_range_succ]; push_cast; rfl
    rw [h10, Int.toNat_natCast]
  · simp only [pcStep, LProg.run, Atom.ev, Op.app, List.append_assoc, List.cons_append, List.nil_append,
      getD_app, getD_app0, List.getD_cons_succ, List.getD_cons_zero, g7, g10, TW5.toNat_cast_add, hPi, e1, e2,
      e3, take_app, Int.toNat_natCast, h10]
  · simp [pcStep, LProg.work]
  · have h2 := hBB Z hB
    have hHL := hM.2.2.2
    have hb := bit_le_one L i
    have hpc := pc_le_i (i + 1) L
    have hd : L / 2 ^ i ≤ L := Nat.div_le_self _ _
    simp only [pcStep, LProg.Fits, Atom.ev, Op.app, List.append_assoc, List.cons_append, List.nil_append,
      getD_app, getD_app0, List.getD_cons_succ, List.getD_cons_zero, g7, g10, TW5.toNat_cast_add, hPi, e1, e2,
      e3, Int.natAbs_natCast]
    refine ⟨by omega, hPl, by omega, by omega, by omega, by omega⟩

/-- The trailing ones (level `k + 4`): `v + [2^(i+1) ∣ L + 1]`. -/
def tOStep (k : ℕ) : LProg :=
  .bind .add (.var 7) (.var k) <| .bind .add (.var (k + 4)) (.lit 1) <| .hget (.var (k + 5)) <|
  .bind .add (.var 10) (.lit 1) <| .bind .mod (.var (k + 7)) (.var (k + 6)) <|
  .bind .eq (.var (k + 8)) (.lit 0) <| .bind .add (.var (k + 3)) (.var (k + 9)) <| .out (.var (k + 10))

theorem tOStep_twin (k K BB : ℕ) (hk : 11 ≤ k) (hBB : ∀ Z, BB ≤ Z → 2 * (2 ^ K + K) + 2 < 2 ^ Z) (hB2 : 2 ≤ BB)
    {Q : List ℤ → Mem → Prop} (hQ : ∀ xs m, Q xs m → StepQ K 10 xs m) :
    IsTwin (tOStep k) (k + 4) (fun ys m => ∃ (xs : List ℤ) (i ℓ : ℕ),
        ys = xs ++ [(i : ℤ), (ℓ : ℤ), (ℓ : ℤ) - 1, ((tOB i (xs.getD 10 0).toNat : ℕ) : ℤ)] ∧ xs.length = k ∧
          i < K ∧ Q xs m)
      (fun ys _ => [((tOB ((ys.getD k 0).toNat + 1) ((ys.take k).getD 10 0).toNat : ℕ) : ℤ)])
      (fun _ => 10) (fun _ => BB) := by
  refine TW5.ofFits (by simp [tOStep, LProg.WS, Atom.WS]; omega) ?_ ?_ ?_
    (fun _ => by simp only [tOStep, LProg.lmax, Atom.lmax]; simp; omega)
  all_goals
    first
    | (rintro ys m - ⟨xs, i, ℓ, rfl, rfl, hi, hq⟩)
    | (rintro Z ys m - ⟨xs, i, ℓ, rfl, rfl, hi, hq⟩ hB - hM h1 -)
  all_goals
    obtain ⟨aP, L, h4, h7, h10, hL, hP⟩ := hQ xs m hq
    have g7 : ∀ l, (xs ++ l).getD 7 0 = aP := fun l => by rw [getD_pre' _ _ (by omega), h7]
    have g10 : ∀ l, (xs ++ l).getD 10 0 = L := fun l => by rw [getD_pre' _ _ (by omega), h10]
    obtain ⟨hPi, hPl⟩ := pows_read hP (i := i + 1) (by omega)
    have ea : (aP : ℤ) + (i : ℤ) + 1 = ((aP + (i + 1) : ℕ) : ℤ) := by push_cast; ring
    have e1 : ((L : ℤ) + 1) % ((2 ^ (i + 1) : ℕ) : ℤ) = (((L + 1) % 2 ^ (i + 1) : ℕ) : ℤ) := by
      rw [Int.natCast_mod]; push_cast; rfl
    have e2 : (if ((((L + 1) % 2 ^ (i + 1) : ℕ) : ℤ)) = 0 then (1 : ℤ) else 0) =
        (((if (L + 1) % 2 ^ (i + 1) = 0 then 1 else 0 : ℕ)) : ℤ) := by
      by_cases h : (L + 1) % 2 ^ (i + 1) = 0
      · simp only [h, Nat.cast_zero, ↓reduceIte, Nat.cast_one]
      · have hx : ((((L + 1) % 2 ^ (i + 1) : ℕ) : ℤ)) ≠ 0 := by exact_mod_cast h
        simp only [hx, h, ↓reduceIte, Nat.cast_zero]
    have e3 : ((tOB i L : ℕ) : ℤ) + (((if (L + 1) % 2 ^ (i + 1) = 0 then 1 else 0 : ℕ)) : ℤ) =
        ((tOB (i + 1) L : ℕ) : ℤ) := by
      rw [tOB, tOB, Finset.sum_range_succ]; push_cast; rfl
    rw [h10, Int.toNat_natCast]
  · simp only [tOStep, LProg.run, Atom.ev, Op.app, List.append_assoc, List.cons_append, List.nil_append,
      getD_app, getD_app0, List.getD_cons_succ, List.getD_cons_zero, g7, g10, ea, Int.toNat_natCast, hPi, e1, e2,
      e3, take_app, h10]
  · simp [tOStep, LProg.work]
  · have h2 := hBB Z hB
    have hHL := hM.2.2.2
    have hpc := tO_le_i (i + 1) L
    have hm : (L + 1) % 2 ^ (i + 1) ≤ L + 1 := Nat.mod_le _ _
    simp only [tOStep, LProg.Fits, Atom.ev, Op.app, List.append_assoc, List.cons_append, List.nil_append,
      getD_app, getD_app0, List.getD_cons_succ, List.getD_cons_zero, g7, g10, ea, Int.toNat_natCast, hPi, e1, e2,
      e3, Int.natAbs_natCast]
    refine ⟨by omega, by omega, hPl, by omega, by omega, by split_ifs <;> omega, by omega, by omega⟩

/-- The bit reversal (level `k + 4`, the leaf at `iL`): `v + bit_i L · 2^(K - 1 - i)`. -/
def brStep (k iL : ℕ) : LProg :=
  .bind .add (.var 7) (.var k) <| .hget (.var (k + 4)) <| .bind .div (.var iL) (.var (k + 5)) <|
  .bind .mod (.var (k + 6)) (.lit 2) <| .bind .sub (.var 4) (.var k) <| .bind .sub (.var (k + 8)) (.lit 1) <|
  .bind .add (.var 7) (.var (k + 9)) <| .hget (.var (k + 10)) <| .bind .mul (.var (k + 7)) (.var (k + 11)) <|
  .bind .add (.var (k + 3)) (.var (k + 12)) <| .out (.var (k + 13))

theorem brStep_twin (k iL K BB : ℕ) (hk : 11 ≤ k) (hiL : iL < k) (hBB : ∀ Z, BB ≤ Z → 2 * (2 ^ K + K) + 2 < 2 ^ Z)
    (hB2 : 2 ≤ BB) {Q : List ℤ → Mem → Prop} (hQ : ∀ xs m, Q xs m → StepQ K iL xs m) :
    IsTwin (brStep k iL) (k + 4) (fun ys m => ∃ (xs : List ℤ) (i ℓ : ℕ),
        ys = xs ++ [(i : ℤ), (ℓ : ℤ), (ℓ : ℤ) - 1, ((brP K i (xs.getD iL 0).toNat : ℕ) : ℤ)] ∧ xs.length = k ∧
          i < K ∧ Q xs m)
      (fun ys _ => [((brP K ((ys.getD k 0).toNat + 1) ((ys.take k).getD iL 0).toNat : ℕ) : ℤ)])
      (fun _ => 16) (fun _ => BB) := by
  refine TW5.ofFits (by simp [brStep, LProg.WS, Atom.WS]; omega) ?_ ?_ ?_
    (fun _ => by simp only [brStep, LProg.lmax, Atom.lmax]; simp; omega)
  all_goals
    first
    | (rintro ys m - ⟨xs, i, ℓ, rfl, rfl, hi, hq⟩)
    | (rintro Z ys m - ⟨xs, i, ℓ, rfl, rfl, hi, hq⟩ hB - hM h1 -)
  all_goals
    obtain ⟨aP, L, h4, h7, h10, hL, hP⟩ := hQ xs m hq
    have g4 : ∀ l, (xs ++ l).getD 4 0 = K := fun l => by rw [getD_pre' _ _ (by omega), h4]
    have g7 : ∀ l, (xs ++ l).getD 7 0 = aP := fun l => by rw [getD_pre' _ _ (by omega), h7]
    have g10 : ∀ l, (xs ++ l).getD iL 0 = L := fun l => by rw [getD_pre' _ _ (by omega), h10]
    obtain ⟨hPi, hPl⟩ := pows_read hP (i := i) (by omega)
    obtain ⟨hPj, hPjl⟩ := pows_read hP (i := K - 1 - i) (by omega)
    have e1 : (L : ℤ) / ((2 ^ i : ℕ) : ℤ) = ((L / 2 ^ i : ℕ) : ℤ) := (Int.natCast_div _ _).symm
    have e2 : ((L / 2 ^ i : ℕ) : ℤ) % 2 = ((bitB L i : ℕ) : ℤ) := by
      rw [bitB, Int.natCast_mod]; rfl
    have ek : (K : ℤ) - (i : ℤ) - 1 = ((K - 1 - i : ℕ) : ℤ) := by omega
    have e3 : ((brP K i L : ℕ) : ℤ) + ((bitB L i : ℕ) : ℤ) * ((2 ^ (K - 1 - i) : ℕ) : ℤ) =
        ((brP K (i + 1) L : ℕ) : ℤ) := by
      rw [brP, brP, Finset.sum_range_succ]; push_cast; rfl
    rw [h10, Int.toNat_natCast]
  · simp only [brStep, LProg.run, Atom.ev, Op.app, List.append_assoc, List.cons_append, List.nil_append,
      getD_app, getD_app0, List.getD_cons_succ, List.getD_cons_zero, g4, g7, g10, TW5.toNat_cast_add, hPi, e1,
      e2, ek, hPj, e3, take_app, h10, Int.toNat_natCast]
  · simp [brStep, LProg.work]
  · have h2 := hBB Z hB
    have hHL := hM.2.2.2
    have hb := bit_le_one L i
    have hbr := brP_le K L (i + 1) (by omega)
    have ht0 : 0 < 2 ^ (K - (i + 1)) := by positivity
    have hd : L / 2 ^ i ≤ L := Nat.div_le_self _ _
    have hpj : 2 ^ (K - 1 - i) ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hbm : bitB L i * 2 ^ (K - 1 - i) ≤ 2 ^ K := by
      calc _ ≤ 1 * 2 ^ (K - 1 - i) := Nat.mul_le_mul_right _ hb
        _ ≤ 2 ^ K := by omega
    simp only [brStep, LProg.Fits, Atom.ev, Op.app, List.append_assoc, List.cons_append, List.nil_append,
      getD_app, getD_app0, List.getD_cons_succ, List.getD_cons_zero, g4, g7, g10, TW5.toNat_cast_add, hPi, e1,
      e2, ek, hPj, e3, Int.natAbs_natCast]
    rw [← Nat.cast_mul]
    refine ⟨by omega, hPl, by omega, by omega, by omega, by omega, by omega, hPjl, ?_, by omega, by omega⟩
    simp only [Int.natAbs_natCast]; omega

end GateTwin

end RandomSubcubic

end LinearQuerySynthesis

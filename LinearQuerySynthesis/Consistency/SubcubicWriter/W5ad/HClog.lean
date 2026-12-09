import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ad.HComb

set_option autoImplicit false

/-!
The state is `[c, 2^c]`, `c = min j (clog 2 s)` after `j` steps; a step adds `1` to `c` and doubles the
power while the power is below `s`. After `s` steps `c = clog 2 s` (`clog 2 s ≤ s`). Every value is at
most `4 s + 2`. Used for the phase width `phaseBits s K t = t + 2 K + 11 + clog 2 s`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

namespace HorE

open Exec Gen

theorem clog_le_self (s : ℕ) : Nat.clog 2 s ≤ s := by
  rcases Nat.lt_or_ge s 2 with h | h
  · rw [Nat.clog_of_right_le_one (by omega)]; exact Nat.zero_le _
  · have hp : 0 < Nat.clog 2 s := Nat.clog_pos (by norm_num) (by omega : 1 < s)
    have h1 : 2 ^ (Nat.clog 2 s - 1) < s := (Nat.lt_clog_iff_pow_lt (by norm_num)).1 (by omega)
    have h2 : Nat.clog 2 s - 1 < 2 ^ (Nat.clog 2 s - 1) := Nat.lt_two_pow_self
    omega

theorem clog_pow_le (s : ℕ) : 2 ^ Nat.clog 2 s ≤ 2 * s + 1 := by
  rcases Nat.lt_or_ge s 2 with h | h
  · rw [Nat.clog_of_right_le_one (by omega)]; omega
  · have hp := Nat.clog_pos (b := 2) (by norm_num) (show 1 < s by omega)
    have h1 : 2 ^ (Nat.clog 2 s - 1) < s := (Nat.lt_clog_iff_pow_lt (by norm_num)).1 (by omega)
    have e : 2 ^ Nat.clog 2 s = 2 * 2 ^ (Nat.clog 2 s - 1) := by
      rw [← pow_succ']; congr 1; omega
    omega

/-- The state after `j` steps. -/
def clogSt (s j : ℕ) : List ℤ := [((min j (Nat.clog 2 s) : ℕ) : ℤ), ((2 ^ min j (Nat.clog 2 s) : ℕ) : ℤ)]

theorem clogSt_step (s j : ℕ) :
    clogSt s (j + 1) = [((min j (Nat.clog 2 s) : ℕ) : ℤ) +
        (if ((2 ^ min j (Nat.clog 2 s) : ℕ) : ℤ) < (s : ℤ) then 1 else 0),
      ((2 ^ min j (Nat.clog 2 s) : ℕ) : ℤ) + ((2 ^ min j (Nat.clog 2 s) : ℕ) : ℤ) *
        (if ((2 ^ min j (Nat.clog 2 s) : ℕ) : ℤ) < (s : ℤ) then 1 else 0)] := by
  simp only [clogSt]
  by_cases h : 2 ^ min j (Nat.clog 2 s) < s
  · have hc : min j (Nat.clog 2 s) < Nat.clog 2 s := (Nat.lt_clog_iff_pow_lt (by norm_num)).2 h
    have hj : min j (Nat.clog 2 s) = j := by omega
    have hj1 : min (j + 1) (Nat.clog 2 s) = j + 1 := by omega
    have h' : ((2 ^ min j (Nat.clog 2 s) : ℕ) : ℤ) < (s : ℤ) := by exact_mod_cast h
    simp only [h', ↓reduceIte]
    simp only [hj1, hj, pow_succ]
    push_cast; ring_nf
  · have hc : ¬ min j (Nat.clog 2 s) < Nat.clog 2 s := fun hc =>
      h ((Nat.lt_clog_iff_pow_lt (by norm_num)).1 hc)
    have hj : min j (Nat.clog 2 s) = Nat.clog 2 s := by omega
    have hj1 : min (j + 1) (Nat.clog 2 s) = Nat.clog 2 s := by omega
    have h' : ¬ ((2 ^ min j (Nat.clog 2 s) : ℕ) : ℤ) < (s : ℤ) := by exact_mod_cast h
    simp only [h', ↓reduceIte]
    simp only [hj1, hj]
    simp

theorem clogSt_final (s : ℕ) : clogSt s s = [((Nat.clog 2 s : ℕ) : ℤ), ((2 ^ Nat.clog 2 s : ℕ) : ℤ)] := by
  simp only [clogSt, min_eq_right (clog_le_self s)]

/-- One step at level `4` (`s, i, a, 2`). -/
def clogStep : LProg :=
  .hget (.var 2)
    (.bind .add (.var 2) (.lit 1)
      (.hget (.var 5)
        (.bind .lt (.var 6) (.var 0)
          (.bind .add (.var 4) (.var 7)
            (.bind .mul (.var 6) (.var 7)
              (.bind .add (.var 6) (.var 9)
                (outsP [.var 8, .var 10])))))))

/-- **The doubling fold** over the parameter `[s]`. -/
def clogP : LProg := foldSP 1 (.var 0) (outsP [.lit 0, .lit 1]) clogStep

theorem natB' {x N B : ℕ} (hx : x ≤ N) (hB : N.size ≤ B) {P : Mem → Prop} :
    ∀ Z m, P m → B ≤ Z → MemB Z m → ((x : ℤ)).natAbs < 2 ^ Z := natB hx hB

theorem clogStep_twin (s : ℕ) (B : ℕ) (hB : (4 * s + 2).size ≤ B) (j a : ℕ) (hj : j < s) :
    IsTwin clogStep 4
      (fun ys m => ys = [(s : ℤ)] ++ [(j : ℤ), (a : ℤ), ((clogSt s j).length : ℤ)] ∧
        ((fun _ => True) m ∧ HeapAt m a (clogSt s j)))
      (fun _ _ => clogSt s (j + 1)) (fun _ => 13) (fun _ => B) := by
  set c := min j (Nat.clog 2 s) with hc
  have hcs : c ≤ s := (min_le_right _ _).trans (clog_le_self s)
  have hpw : 2 ^ c ≤ 2 * s + 1 :=
    (Nat.pow_le_pow_right (by norm_num) (min_le_right _ _)).trans (clog_pow_le s)
  set f : ℤ := if ((2 ^ c : ℕ) : ℤ) < (s : ℤ) then 1 else 0 with hf
  have hf01 : f = 0 ∨ f = 1 := by rw [hf]; split_ifs <;> simp
  set P : Mem → Prop := fun m => (fun _ => True) m ∧ HeapAt m a (clogSt s j) with hPdef
  set L : List ℤ := [(s : ℤ)] ++ [(j : ℤ), (a : ℤ), ((clogSt s j).length : ℤ)] with hL
  have hlen : (clogSt s j).length = 2 := rfl
  have h7 := outsE (k := 11) (P := P) (B := B)
    (L := L ++ [(c : ℤ)] ++ [(a : ℤ) + 1] ++ [((2 ^ c : ℕ) : ℤ)] ++ [f] ++ [(c : ℤ) + f] ++
      [((2 ^ c : ℕ) : ℤ) * f] ++ [((2 ^ c : ℕ) : ℤ) + ((2 ^ c : ℕ) : ℤ) * f])
    (as := [.var 8, .var 10]) (vals := clogSt s (j + 1)) (by simp [Atom.WS]) (by simp [Atom.lmax])
    (by rw [clogSt_step s j, ← hc, ← hf]; simp [Atom.ev, hL])
  have hbig : ∀ Z m, P m → B ≤ Z → MemB Z m → ∀ x : ℕ, x ≤ 4 * s + 2 → ((x : ℤ)).natAbs < 2 ^ Z :=
    fun Z m hp hZ hM x hx => natB hx hB Z m hp hZ hM
  have h6 := bindE (L := L ++ [(c : ℤ)] ++ [(a : ℤ) + 1] ++ [((2 ^ c : ℕ) : ℤ)] ++ [f] ++ [(c : ℤ) + f] ++
      [((2 ^ c : ℕ) : ℤ) * f]) (o := .add) (a := .var 6) (b := .var 9)
    (x := ((2 ^ c : ℕ) : ℤ) + ((2 ^ c : ℕ) : ℤ) * f) (by simp [Atom.WS]) (by simp [Atom.WS])
    (by simp [Op.app, Atom.ev, hL])
    (fun Z m hp hZ hM => by
      rcases hf01 with h0 | h1
      · rw [h0, mul_zero, add_zero]; exact hbig Z m hp hZ hM _ (by omega)
      · rw [h1, mul_one, ← Nat.cast_add]; exact hbig Z m hp hZ hM _ (by omega)) h7
  have h5 := bindE (L := L ++ [(c : ℤ)] ++ [(a : ℤ) + 1] ++ [((2 ^ c : ℕ) : ℤ)] ++ [f] ++ [(c : ℤ) + f])
    (o := .mul) (a := .var 6) (b := .var 7) (x := ((2 ^ c : ℕ) : ℤ) * f) (by simp [Atom.WS])
    (by simp [Atom.WS]) (by simp [Op.app, Atom.ev, hL])
    (fun Z m hp hZ hM => by
      rcases hf01 with h0 | h1
      · rw [h0, mul_zero]; exact hbig Z m hp hZ hM 0 (by omega)
      · rw [h1, mul_one]; exact hbig Z m hp hZ hM _ (by omega)) h6
  have h4 := bindE (L := L ++ [(c : ℤ)] ++ [(a : ℤ) + 1] ++ [((2 ^ c : ℕ) : ℤ)] ++ [f]) (o := .add)
    (a := .var 4) (b := .var 7) (x := (c : ℤ) + f) (by simp [Atom.WS]) (by simp [Atom.WS])
    (by simp [Op.app, Atom.ev, hL])
    (fun Z m hp hZ hM => by
      rcases hf01 with h0 | h1
      · rw [h0, add_zero]; exact hbig Z m hp hZ hM _ (by omega)
      · rw [h1, ← Nat.cast_one, ← Nat.cast_add]; exact hbig Z m hp hZ hM _ (by omega)) h5
  have h3 := bindE (L := L ++ [(c : ℤ)] ++ [(a : ℤ) + 1] ++ [((2 ^ c : ℕ) : ℤ)]) (o := .lt) (a := .var 6)
    (b := .var 0) (x := f) (by simp [Atom.WS]) (by simp [Atom.WS])
    (by simp [Op.app, Atom.ev, hL, hf])
    (fun Z m hp hZ hM => by
      rcases hf01 with h0 | h1
      · rw [h0]; exact hbig Z m hp hZ hM 0 (by omega)
      · rw [h1]; exact hbig Z m hp hZ hM 1 (by omega)) h4
  have h2 := hgetE (L := L ++ [(c : ℤ)] ++ [(a : ℤ) + 1]) (a := .var 5) (x := ((2 ^ c : ℕ) : ℤ))
    (by simp [Atom.WS])
    (fun m hp => by
      have e : (Atom.var 5).ev (L ++ [(c : ℤ)] ++ [(a : ℤ) + 1]) = ((a + 1 : ℕ) : ℤ) := by
        simp [Atom.ev, hL]
      rw [e, Int.toNat_natCast]
      have hc1 := heapAt_cell hp.2 (j := 1) (by rw [hlen]; omega)
      exact ⟨hc1.1, hc1.2.trans rfl⟩) h3
  have h1 := bindE (L := L ++ [(c : ℤ)]) (o := .add) (a := .var 2) (b := .lit 1) (x := (a : ℤ) + 1)
    (by simp [Atom.WS]) (by simp [Atom.WS]) (by simp [Op.app, Atom.ev, hL])
    (fun Z m hp _ hM => by
      have h := hp.2.1; have hz := hM.2.2.2; rw [hlen] at h
      rw [← Nat.cast_one, ← Nat.cast_add, Int.natAbs_natCast]; omega) h2
  have h0 := hgetE (L := L) (a := .var 2) (x := (c : ℤ)) (by simp [Atom.WS])
    (fun m hp => by
      have e : (Atom.var 2).ev L = (a : ℤ) := by simp [Atom.ev, hL]
      rw [e, Int.toNat_natCast]
      have hc0 := heapAt_cell hp.2 (j := 0) (by rw [hlen]; omega)
      simp only [Nat.add_zero] at hc0
      exact ⟨hc0.1, hc0.2.trans rfl⟩) h1
  exact h0

/-- **`clog 2 s`** (and `2 ^ clog 2 s`) by the doubling fold. -/
theorem clog_twin (s B : ℕ) (hB : (4 * s + 2).size ≤ B) (hB2 : 2 ≤ B) :
    IsTwin clogP 1 (fun ys _ => ys = [(s : ℤ)] ∧ True)
      (fun _ _ => [((Nat.clog 2 s : ℕ) : ℤ), ((2 ^ Nat.clog 2 s : ℕ) : ℤ)]) (fun _ => 59 * s + 64)
      (fun _ => B) := by
  have h := foldE (init := outsP [.lit 0, .lit 1]) (step := clogStep) (k := 1) (L := [(s : ℤ)])
    (P := fun _ => True) (c := .var 0) (K := s) (s := clogSt s)
    (WI := 2 * 2) (Wu := 13) (B := B) 2 hp_true rfl (by simp [Atom.WS]) (by simp [Atom.ev]) hB2
    (by simp [Atom.lmax]) (fun _ _ => by simp [clogSt])
    (by
      simp only [clogStep, LProg.WS, Atom.WS, outsP]
      norm_num)
    (outsE (by simp [Atom.WS]) (by simp [Atom.lmax]; omega) (by simp [Atom.ev, clogSt]))
    (fun j a hj => clogStep_twin s B hB j a hj)
  rw [clogSt_final] at h
  exact wmono h (by omega) le_rfl

end HorE

end LP

end IBC

end LinearQuerySynthesis


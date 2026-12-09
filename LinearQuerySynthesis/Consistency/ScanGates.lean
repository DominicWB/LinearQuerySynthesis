/-
Lemma H.1 (`lem:stream-rows`): Boolean gate count of the one-pass scan.
-/
import LinearQuerySynthesis.Refined.LevelSize

/-! # Lemma H.1: the gate count of the one-pass scan -/

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

/-!
## The Boolean gate count of the one-pass scan alone (Lemma H.1)

**Model.** A Boolean circuit over `const`, `not`, `and`, `xor` (`SLC.Gt`), obtained with the
package's straight-line compiler (`xwcirc`, `xletsProg`) from the sub-program `scanProg` of
`selProg`: the initial stored inverse, the `d` scan steps, and the counts that keep the first `s`
acceptance flags. Its input words are the first `oR0 k s` variables of the layout of `selProg`:
the `2 d s` numerators of the selection copy (at scale `2^{bs+3}`), preceded by the `2 d²` matrix
words of the layout, which no entry of `scanProg` reads. Every gate is counted (`List.length`).

* `scan_circuit`: for any word length that fits the values, the circuit is well formed, has at most
  `2 + 32 W² · size` gates, and its words hold the acceptance flags and the flags of the first `s`
  acceptances.
* `scanProg_size`: `size ≤ 2 s² + d ((4s+2)(4s+1) + 5 (8s²+4)) + 45 d`.
* `scanW_ok`: at the bits of Lemma H.1, with the selection copy as the only data, the word length
  `scanW d = 27 ⌈log₂ d⌉ + 215` fits.
* **`onePass_scan_gates`**: for `V'` with dyadic entries and `‖cm V' - U‖ ≤ ε ≤ 1/16` for some `U` with `‖U‖ ≤ 1` (whole-matrix closeness, not the last-`s`-column hypothesis of Lemma H.1), the circuit on the numerators of the
  selection copy `onePassCopy V'` has at most `2^28 · d · s² · (1 + ⌈log₂ d⌉)²` gates and its output
  word of row `u` holds `1` if `u ∈ onePassRows V'` and `0` otherwise.

Not charged, because the lemma takes the selection copy as given: forming the copy from the
full-precision columns, and applying the row permutation to the full-precision matrix (both are in
`selProg`, `Refined.SelC.sel_perm_out`).
-/

namespace LinearQuerySynthesis

namespace Refined

namespace SelC

open SLC XC Exec Exec.OnePass Matrix

/-! ### The scan as a program of its own -/

section Prog

variable (k s bs b W B : ℕ)

/-- **The program of the scan alone**: the initial stored inverse, the `d` steps, and the counts.
It is the contiguous part of `selProg` after the selection copy and before the indicators. -/
def scanProg : List XE :=
  List.ofFn (fun p : Fin (2 * (s * s)) => r0Ent s b p) ++
    (List.ofFn (fun p : Fin ((k + s) * SS s) => stepEnt k s bs b W B p) ++
      List.ofFn (fun p : Fin (5 * (k + s)) => cntEnt k s W p))

theorem scanProg_length :
    (scanProg k s bs b W B).length = 2 * (s * s) + ((k + s) * SS s + 5 * (k + s)) := by
  simp [scanProg]

/-- **The size of the scan program**: `2 s² + d ((4s+2)(4s+1) + 5 (8s²+4)) + 45 d`. -/
theorem scanProg_size :
    xletsSize (scanProg k s bs b W B) ≤
      2 * (s * s) + (k + s) * ((4 * s + 2) * (4 * s + 1) + (8 * (s * s) + 4) * 5) +
        45 * (k + s) := by
  unfold scanProg
  simp only [xletsSize_append, xletsSize_ofFn]
  have h2 : ∑ p : Fin (2 * (s * s)), (r0Ent s b p).size ≤ 2 * (s * s) := by
    calc _ ≤ ∑ _p : Fin (2 * (s * s)), 1 := Finset.sum_le_sum fun p _ => r0Ent_size s b p
      _ = _ := by simp
  have h3 : ∑ p : Fin ((k + s) * SS s), (stepEnt k s bs b W B p).size ≤
      (k + s) * ((4 * s + 2) * (4 * s + 1) + (8 * (s * s) + 4) * 5) := by
    calc _ ≤ ∑ p : Fin ((k + s) * SS s), slotB s (p % SS s) :=
          Finset.sum_le_sum fun p _ => slotE_size k s bs b W B _ _
      _ = ∑ p ∈ Finset.range ((k + s) * SS s), slotB s (p % SS s) :=
          Fin.sum_univ_eq_sum_range (fun p => slotB s (p % SS s)) _
      _ = _ := by rw [sum_mod_range, slotB_sum]
  have h4 : ∑ p : Fin (5 * (k + s)), (cntEnt k s W p).size ≤ 9 * (5 * (k + s)) := by
    calc _ ≤ ∑ _p : Fin (5 * (k + s)), 9 := Finset.sum_le_sum fun p _ => cntE_size k s W _ _
      _ = _ := by simp [Nat.mul_comm]
  omega

/-- The circuit of the scan: `oR0 k s` input words. -/
def scanCirc : List Gt :=
  xwcirc W (oR0 k s) (xletsProg (oR0 k s) (scanProg k s bs b W B))

/-- The output word of variable `u` of the scan circuit. -/
def scanOut (u : ℕ) : List ℕ :=
  xwout W (oR0 k s) (xletsProg (oR0 k s) (scanProg k s bs b W B))
    (xletsReg (oR0 k s) (scanProg k s bs b W B) u)

end Prog

section Circuit

variable {k s e bs b W B : ℕ} {V' : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC} {vr vi : ℕ → ℕ → ℤ}

/-- **The Boolean circuit of the scan alone.** Under the hypotheses of `sel_circuit`, on input words
`x` that agree with the values of the layout below `oR0 k s` (the matrix words, which are not read,
and the numerators of the selection copy), the circuit of `scanProg` is well formed, has at most
`2 + 32 W² · size` gates, and for every row `u` its words hold the acceptance flag and the flag
"`u` is one of the first `s` accepted rows". -/
theorem scan_circuit (hV : ChildC.VNum (k := k) e V' vr vi) (H : SelBounds k s e bs b V' vr vi)
    (hBP : 15 * Pb k s bs b ≤ B * (8 * 2 ^ (b + 2 * (bs + 3))))
    (hWM : Tb k s (Mv k s e bs b B) < 2 ^ (W - 1)) {x : ℕ → ℤ}
    (hx : ∀ u < oR0 k s, x u = selV k s e bs b B V' vr vi u) :
    WF (oR0 k s * W) (scanCirc k s bs b W B) ∧
      (scanCirc k s bs b W B).length ≤ 2 + 32 * W ^ 2 * xletsSize (scanProg k s bs b W B) ∧
      ∀ u < k + s,
        Holds (run (inBits W (oR0 k s) x) (oR0 k s * W) (scanCirc k s bs b W B))
          (scanOut k s bs b W B (accI k s u)) W (accT k s e bs b V' vr vi u) ∧
        Holds (run (inBits W (oR0 k s) x) (oR0 k s * W) (scanCirc k s bs b W B))
          (scanOut k s bs b W B (selI k s u)) W (selT k s e bs b V' vr vi u) := by
  obtain ⟨hfix, hall, hrng⟩ := sel_parts (W := W) (B := B) hV H hBP hWM
  have hok := selProg_ok (k := k) (s := s) (e := e) (bs := bs) (b := b) (W := W) (B := B)
  unfold selProg at hfix hok hall
  -- split off the selection copy, and the indicators and the permuted matrix
  obtain ⟨-, hfix1⟩ := xIsFix_append.1 hfix
  obtain ⟨fR, hfix2⟩ := xIsFix_append.1 hfix1
  obtain ⟨fS, hfix3⟩ := xIsFix_append.1 hfix2
  obtain ⟨fC, -⟩ := xIsFix_append.1 hfix3
  obtain ⟨-, hok1⟩ := xLetsOK_append.1 hok
  obtain ⟨oR, hok2⟩ := xLetsOK_append.1 hok1
  obtain ⟨oS', hok3⟩ := xLetsOK_append.1 hok2
  obtain ⟨oC', -⟩ := xLetsOK_append.1 hok3
  have e0 : StageC.nW k s + (List.ofFn fun p : Fin (2 * ((k + s) * s)) => yEnt k s e bs p).length =
      oR0 k s := by simp [oR0, oY]
  rw [e0] at fR fS fC oR oS' oC'
  have hfixS : XIsFix (scanProg k s bs b W B) (selV k s e bs b B V' vr vi) (oR0 k s) :=
    xIsFix_append.2 ⟨fR, xIsFix_append.2 ⟨fS, fC⟩⟩
  have hokS : XLetsOK (scanProg k s bs b W B) (oR0 k s) :=
    xLetsOK_append.2 ⟨oR, xLetsOK_append.2 ⟨oS', oC'⟩⟩
  have hallS : ∀ y ∈ scanProg k s bs b W B, y.AllIn W (selV k s e bs b B V' vr vi) ∧
      y.Pre (selV k s e bs b B V' vr vi) := by
    intro y hy
    refine hall y ?_
    simp only [scanProg, List.mem_append] at hy ⊢
    tauto
  have hle : oR0 k s ≤ oO k s + 2 * ((k + s) * (k + s)) := by unfold oO oI oC oS; omega
  have hin : ∀ u < oR0 k s, InRange W (selV k s e bs b B V' vr vi u) := fun u hu =>
    hrng u (by omega)
  have hW1 : 1 ≤ W := by
    have hM : 1 ≤ Mv k s e bs b B := one_le_Mv
    have hMT : Mv k s e bs b B < 2 ^ (W - 1) :=
      lt_of_le_of_lt (le_Tb_of (k := k) (s := s) hM (by nlinarith)) hWM
    by_contra h
    have h0 : W - 1 = 0 := by omega
    rw [h0] at hMT; norm_num at hMT; linarith
  obtain ⟨c1, c2, c3⟩ := xletCirc_of_fix hW1 hokS hx hin hfixS hallS
  refine ⟨c1, c3, fun u hu => ⟨?_, ?_⟩⟩
  · have hlt : accI k s u < oR0 k s + (scanProg k s bs b W B).length := by
      have h1 : u * SS s + SS s ≤ (k + s) * SS s := by
        have := Nat.mul_le_mul_right (SS s) (show u + 1 ≤ k + s by omega)
        rwa [Nat.add_one_mul] at this
      have hSS : 4 * s + 3 < SS s := by unfold SS; omega
      rw [scanProg_length]; unfold accI stB oS; omega
    have := c2 _ hlt
    rwa [selV_acc hu] at this
  · have hlt : selI k s u < oR0 k s + (scanProg k s bs b W B).length := by
      rw [scanProg_length]; unfold selI oC oS; omega
    have := c2 _ hlt
    rwa [selV_selI hu] at this

end Circuit

/-! ### A word length of `O(1 + log d)` bits -/

section Words

theorem p2_mul {x y : ℤ} {m n : ℕ} (hx0 : 0 ≤ x) (hx : x ≤ 2 ^ m) (hy0 : 0 ≤ y) (hy : y ≤ 2 ^ n) :
    x * y ≤ 2 ^ (m + n) := by
  rw [pow_add]; exact mul_le_mul hx hy hy0 (le_trans hx0 hx)

theorem p2_mono {x : ℤ} {m n : ℕ} (hx : x ≤ 2 ^ m) (h : m ≤ n) : x ≤ 2 ^ n :=
  hx.trans (pow_le_pow_right₀ (by norm_num) h)

theorem p2_add {x y : ℤ} {m n t : ℕ} (hx : x ≤ 2 ^ m) (hy : y ≤ 2 ^ n) (hm : m ≤ t) (hn : n ≤ t) :
    x + y ≤ 2 ^ (t + 1) := by
  have h1 := p2_mono hx hm
  have h2 := p2_mono hy hn
  rw [pow_succ]; linarith

/-- With `d ≤ 2^L`, mesh bits `b ≤ 2L + 14`, copy bits `L + 10` on both sides and the offset of
`selB`, every range condition of the program is met below `2^{27L+213}`. -/
theorem Tb_Mv_le {k s b L : ℕ} (hdN : k + s ≤ 2 ^ L) (hd1N : 1 ≤ k + s) (hb : b ≤ 2 * L + 14) :
    Tb k s (Mv k s (L + 10) (L + 10) b (2 ^ (b + 24) * (k + s + 1) ^ 4)) ≤ 2 ^ (27 * L + 213) := by
  have hk0 : (0 : ℤ) ≤ k := Nat.cast_nonneg k
  have hs0 : (0 : ℤ) ≤ s := Nat.cast_nonneg s
  have hd : (k : ℤ) + s ≤ 2 ^ L := by exact_mod_cast hdN
  have hdp : (1 : ℤ) ≤ (k : ℤ) + s := by exact_mod_cast hd1N
  have hs : (s : ℤ) ≤ 2 ^ L := by linarith
  have hd1 : (k : ℤ) + s + 1 ≤ 2 ^ (L + 1) := by rw [pow_succ]; linarith
  have h2p : ∀ {a c : ℕ}, a ≤ c → (2 : ℤ) ^ a ≤ 2 ^ c := fun h =>
    pow_le_pow_right₀ (by norm_num) h
  have h2n : ∀ a : ℕ, (0 : ℤ) ≤ 2 ^ a := fun a => by positivity
  have hR0 := Rb_nonneg (k := k) (s := s) (b := b)
  have hY0 := Yb_nonneg (bs := L + 10)
  have hV0 := Vb_nonneg (k := k) (s := s) (bs := L + 10) (b := b)
  have hL0 := Lb_nonneg (k := k) (s := s) (bs := L + 10) (b := b)
  have hQ0 := Qb_nonneg (k := k) (s := s) (bs := L + 10) (b := b)
  have hP0 := Pb_nonneg (k := k) (s := s) (bs := L + 10) (b := b)
  have hD0 := Db_nonneg (k := k) (s := s) (bs := L + 10) (b := b)
  have hR : Rb k s b ≤ 2 ^ (3 * L + 23) := by
    unfold Rb
    exact p2_mono (p2_mul (h2n _) (h2p (show b + 9 ≤ 2 * L + 23 by omega)) (by linarith) hd)
      (by omega)
  have hY : Yb (L + 10) ≤ 2 ^ (L + 14) := by unfold Yb; exact h2p (by omega)
  have hRY : Rb k s b * Yb (L + 10) ≤ 2 ^ (4 * L + 37) := p2_mono (p2_mul hR0 hR hY0 hY) (by omega)
  have hV : Vb k s (L + 10) b ≤ 2 ^ (5 * L + 38) := by
    unfold Vb
    exact p2_mono (p2_mul hs0 hs (add_nonneg (mul_nonneg hR0 hY0) (mul_nonneg hR0 hY0))
      (p2_add hRY hRY le_rfl le_rfl)) (by omega)
  have hVY : Vb k s (L + 10) b * Yb (L + 10) ≤ 2 ^ (6 * L + 52) :=
    p2_mono (p2_mul hV0 hV hY0 hY) (by omega)
  have hLb : Lb k s (L + 10) b ≤ 2 ^ (7 * L + 53) := by
    unfold Lb
    exact p2_mono (p2_mul hs0 hs (add_nonneg (mul_nonneg hV0 hY0) (mul_nonneg hV0 hY0))
      (p2_add hVY hVY le_rfl le_rfl)) (by omega)
  have hVV : Vb k s (L + 10) b * Vb k s (L + 10) b ≤ 2 ^ (10 * L + 76) :=
    p2_mono (p2_mul hV0 hV hV0 hV) (by omega)
  have hPb : Pb k s (L + 10) b ≤ 2 ^ (10 * L + 77) := by
    unfold Pb; exact p2_add hVV hVV le_rfl le_rfl
  have hQb : Qb k s (L + 10) b ≤ 2 ^ (11 * L + 77) := by
    unfold Qb
    exact p2_mono (p2_mul hs0 hs (add_nonneg (mul_nonneg hV0 hV0) (mul_nonneg hV0 hV0))
      (p2_add hVV hVV le_rfl le_rfl)) (by omega)
  have hxa : xab k s (L + 10) b ≤ 2 ^ (11 * L + 78) := by
    unfold xab
    have t1 : (2 : ℤ) ^ (2 * b + 2 * (L + 10 + 3) + 7) ≤ 2 ^ (6 * L + 61) := h2p (by omega)
    have t2 : (2 : ℤ) ^ (b + 8) * Lb k s (L + 10) b ≤ 2 ^ (9 * L + 75) :=
      p2_mono (p2_mul (h2n _) (h2p (show b + 8 ≤ 2 * L + 22 by omega)) hL0 hLb) (by omega)
    exact p2_add (p2_add t1 t2 (by omega) le_rfl) hQb (by omega) le_rfl
  have hDb : Db k s (L + 10) b ≤ 2 ^ (7 * L + 58) := by
    unfold Db
    have t1 : (16 : ℤ) * 2 ^ (b + 2 * (L + 10 + 3)) ≤ 2 ^ (4 * L + 44) :=
      p2_mono (p2_mul (by norm_num) (show (16 : ℤ) ≤ 2 ^ 4 by norm_num) (h2n _)
        (h2p (show b + 2 * (L + 10 + 3) ≤ 4 * L + 40 by omega))) (by omega)
    have t2 : (15 : ℤ) * Lb k s (L + 10) b ≤ 2 ^ (7 * L + 57) :=
      p2_mono (p2_mul (by norm_num) (show (15 : ℤ) ≤ 2 ^ 4 by norm_num) hL0 hLb) (by omega)
    exact p2_add t1 t2 (by omega) le_rfl
  have hB0 : (0 : ℤ) ≤ ((2 ^ (b + 24) * (k + s + 1) ^ 4 : ℕ) : ℤ) := Nat.cast_nonneg _
  have hB : ((2 ^ (b + 24) * (k + s + 1) ^ 4 : ℕ) : ℤ) ≤ 2 ^ (6 * L + 42) := by
    push_cast
    have t1 : ((k : ℤ) + s + 1) ^ 4 ≤ 2 ^ ((L + 1) * 4) := by
      rw [pow_mul]; exact pow_le_pow_left₀ (by linarith) hd1 4
    exact p2_mono (p2_mul (h2n _) (h2p (show b + 24 ≤ 2 * L + 38 by omega)) (by positivity) t1)
      (by omega)
  have hnum : numb k s (L + 10) b (2 ^ (b + 24) * (k + s + 1) ^ 4) ≤ 2 ^ (13 * L + 101) := by
    unfold numb
    have t1 := p2_mul hB0 hB hD0 hDb
    have t2 : (15 : ℤ) * Pb k s (L + 10) b ≤ 2 ^ (10 * L + 81) :=
      p2_mono (p2_mul (by norm_num) (show (15 : ℤ) ≤ 2 ^ 4 by norm_num) hP0 hPb) (by omega)
    exact p2_add t1 t2 (by omega) (by omega)
  have hM1 := one_le_Mv (k := k) (s := s) (e := L + 10) (bs := L + 10) (b := b)
    (B := 2 ^ (b + 24) * (k + s + 1) ^ 4)
  have hMv : Mv k s (L + 10) (L + 10) b (2 ^ (b + 24) * (k + s + 1) ^ 4) ≤ 2 ^ (13 * L + 105) := by
    have m1 : (2 : ℤ) ^ (L + 10 + 1) * ((k : ℤ) + s + 1) ≤ 2 ^ (13 * L + 101) :=
      p2_mono (p2_mul (h2n _) le_rfl (by linarith) hd1) (by omega)
    have m2 : (8 : ℤ) * Yb (L + 10) ≤ 2 ^ (13 * L + 101) :=
      p2_mono (p2_mul (by norm_num) (show (8 : ℤ) ≤ 2 ^ 3 by norm_num) hY0 hY) (by omega)
    have m3 : (16 : ℤ) * 2 ^ b ≤ 2 ^ (13 * L + 101) :=
      p2_mono (p2_mul (by norm_num) (show (16 : ℤ) ≤ 2 ^ 4 by norm_num) (h2n _) le_rfl) (by omega)
    have m13 : (4 : ℤ) * ((k : ℤ) + s + 1) ≤ 2 ^ (13 * L + 101) :=
      p2_mono (p2_mul (by norm_num) (show (4 : ℤ) ≤ 2 ^ 2 by norm_num) (by linarith) hd1) (by omega)
    have m14 : (2 : ℤ) ^ (b + 8) ≤ 2 ^ (13 * L + 101) := h2p (by omega)
    have m4 := p2_mono hR (show 3 * L + 23 ≤ 13 * L + 101 by omega)
    have m5 := p2_mono hV (show 5 * L + 38 ≤ 13 * L + 101 by omega)
    have m6 := p2_mono hLb (show 7 * L + 53 ≤ 13 * L + 101 by omega)
    have m7 := p2_mono hQb (show 11 * L + 77 ≤ 13 * L + 101 by omega)
    have m8 := p2_mono hPb (show 10 * L + 77 ≤ 13 * L + 101 by omega)
    have m9 := p2_mono hxa (show 11 * L + 78 ≤ 13 * L + 101 by omega)
    have m10 := p2_mono hDb (show 7 * L + 58 ≤ 13 * L + 101 by omega)
    have m12 := p2_mono hB (show 6 * L + 42 ≤ 13 * L + 101 by omega)
    have e16 : (2 : ℤ) ^ (13 * L + 105) = 16 * 2 ^ (13 * L + 101) := by ring
    have hT := h2n (13 * L + 101)
    rw [e16]
    unfold Mv
    linarith
  unfold Tb
  have t1 : 2 * ((k : ℤ) + s) + 6 ≤ 2 ^ (L + 3) := by
    have : (2 : ℤ) ^ (L + 3) = 8 * 2 ^ L := by ring
    linarith
  exact p2_mono (p2_mul (by linarith) t1 (mul_nonneg (by linarith) (by linarith))
    (p2_mul (by linarith) hMv (by linarith) hMv)) (by omega)

/-- The word length of the scan circuit: `27 ⌈log₂ d⌉ + 215` bits. -/
def scanW (d : ℕ) : ℕ := 27 * Nat.clog 2 d + 215

/-- **The word length `scanW d` fits** at the bits of Lemma H.1 when the data are the selection
copy (input scale `2^{bs}`, `bs = ⌈log₂ d⌉ + 10`). -/
theorem scanW_ok (k s : ℕ) (hs1 : 1 ≤ s) :
    Tb k s (Mv k s (onePassSelBits (k + s)) (onePassSelBits (k + s)) (onePassMeshBits (k + s) s)
      (selB k s)) < 2 ^ (scanW (k + s) - 1) := by
  have hdN : k + s ≤ 2 ^ Nat.clog 2 (k + s) := Nat.le_pow_clog one_lt_two _
  have hb : onePassMeshBits (k + s) s ≤ 2 * Nat.clog 2 (k + s) + 14 := by
    unfold onePassMeshBits
    apply Nat.clog_le_of_le_pow
    calc 2 ^ 14 * (k + s) * s ≤ 2 ^ 14 * 2 ^ Nat.clog 2 (k + s) * 2 ^ Nat.clog 2 (k + s) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hdN) (by omega)
      _ = 2 ^ (2 * Nat.clog 2 (k + s) + 14) := by ring
  have h := Tb_Mv_le hdN (by omega) hb
  have e1 : scanW (k + s) - 1 = 27 * Nat.clog 2 (k + s) + 214 := by unfold scanW; omega
  rw [e1]
  exact lt_of_le_of_lt h (pow_lt_pow_right₀ (by norm_num) (by omega))

end Words

/-! ### The selection copy as the only data -/

section Copy

variable {k s : ℕ}

/-- The selection copy before its factor `7/8`, as a matrix in the layout of the program: the
rounded last `s` columns, and zero in the first `k` columns. -/
def copyMat (bs : ℕ) (V' : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC) :
    Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC :=
  fun x y => Sum.elim (fun _ => 0) (fun j => rndC bs (V' x (Sum.inr j))) y

theorem rndQ_idem (b : ℕ) (x : ℚ) : rndQ b (rndQ b x) = rndQ b x := by
  unfold rndQ
  rw [div_mul_cancel₀ _ (by positivity), Int.floor_intCast]

/-- The scan of `copyMat` is the scan of `V'`: both have the same selection copy. -/
theorem selCopy_copyMat (bs : ℕ) (V' : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC) :
    selCopy k s bs (copyMat bs V') = selCopy k s bs V' := by
  unfold selCopy
  congr 1
  funext x j
  exact QC.ext (rndQ_idem bs _) (rndQ_idem bs _)

theorem copyMat_den (bs : ℕ) (V' : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC) (x y : Fin k ⊕ Fin s) :
    DenC (2 ^ bs) (copyMat bs V' x y) := by
  cases y with
  | inl i => exact DenC.zero _
  | inr j => exact DenC.rnd bs _

theorem floor_scale (n : ℤ) (e bs : ℕ) : ⌊(n : ℚ) / 2 ^ e * 2 ^ bs⌋ = n * 2 ^ bs / 2 ^ e := by
  rw [show (n : ℚ) / 2 ^ e * 2 ^ bs = ((n * 2 ^ bs : ℤ) : ℚ) / ((2 ^ e : ℕ) : ℚ) by
    push_cast; ring, Rat.floor_intCast_div_natCast]
  push_cast; rfl

/-- The numerators of `copyMat` at scale `2^{bs}` in its last `s` columns. -/
theorem copyMat_num {e bs : ℕ} {V' : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC}
    (hden : ∀ x y, DenC (2 ^ e) (V' x y)) {x y : ℕ} (hx : x < k + s) (hy : y < k + s)
    (hky : k ≤ y) :
    StageC.vrOf bs (copyMat bs V') x y = StageC.vrOf e V' x y * 2 ^ bs / 2 ^ e ∧
      StageC.viOf bs (copyMat bs V') x y = StageC.viOf e V' x y * 2 ^ bs / 2 ^ e := by
  obtain ⟨j, hj⟩ : ∃ j, ChildC.toIx y hy = Sum.inr j := by
    unfold ChildC.toIx; rw [dite_eq_right (by omega)]; exact ⟨_, rfl⟩
  have hp : (2 : ℚ) ^ e ≠ 0 := by positivity
  unfold StageC.vrOf StageC.viOf
  rw [dite_eq_left ⟨hx, hy⟩, dite_eq_left ⟨hx, hy⟩, dite_eq_left ⟨hx, hy⟩, dite_eq_left ⟨hx, hy⟩, hj]
  have key : ∀ q : ℚ, q.den ∣ 2 ^ e → numQ bs (rndQ bs q) = numQ e q * 2 ^ bs / 2 ^ e := by
    intro q hq
    have h1 : numQ bs (rndQ bs q) = ⌊q * 2 ^ bs⌋ := StageC.numQ_div bs _
    have h2 : q = ((numQ e q : ℤ) : ℚ) / 2 ^ e := by rw [numQ_eq hq, mul_div_cancel_right₀ _ hp]
    rw [h1, ← floor_scale, ← h2]
  exact ⟨key _ (hden _ _).1, key _ (hden _ _).2⟩

theorem copyMat_num_zero {bs : ℕ} {V' : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC} {x y : ℕ}
    (hy : y < k) :
    StageC.vrOf bs (copyMat bs V') x y = 0 ∧ StageC.viOf bs (copyMat bs V') x y = 0 := by
  unfold StageC.vrOf StageC.viOf
  by_cases h : x < k + s ∧ y < k + s
  · have ht : ChildC.toIx y h.2 = Sum.inl ⟨y, hy⟩ := by unfold ChildC.toIx; rw [dite_eq_left hy]
    rw [dite_eq_left h, dite_eq_left h, ht]
    simp [copyMat, numQ]
  · rw [dite_eq_right h, dite_eq_right h]; exact ⟨rfl, rfl⟩

theorem YT_copyMat {e bs : ℕ} {V' : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC}
    (hden : ∀ x y, DenC (2 ^ e) (V' x y)) :
    YrT k bs bs (StageC.vrOf bs (copyMat bs V')) = YrT k e bs (StageC.vrOf e V') ∧
      YiT k bs bs (StageC.viOf bs (copyMat bs V')) = YiT k e bs (StageC.viOf e V') := by
  have hp : (2 : ℤ) ^ bs ≠ 0 := by positivity
  constructor
  · funext u j
    unfold YrT
    by_cases h : u < k + s ∧ k + j < k + s
    · rw [(copyMat_num hden h.1 h.2 (by omega)).1, Int.mul_ediv_cancel _ hp]
    · have h1 : StageC.vrOf bs (copyMat bs V') u (k + j) = 0 := by
        unfold StageC.vrOf; rw [dite_eq_right h]
      have h2 : StageC.vrOf e V' u (k + j) = 0 := by unfold StageC.vrOf; rw [dite_eq_right h]
      rw [h1, h2]; simp
  · funext u j
    unfold YiT
    by_cases h : u < k + s ∧ k + j < k + s
    · rw [(copyMat_num hden h.1 h.2 (by omega)).2, Int.mul_ediv_cancel _ hp]
    · have h1 : StageC.viOf bs (copyMat bs V') u (k + j) = 0 := by
        unfold StageC.viOf; rw [dite_eq_right h]
      have h2 : StageC.viOf e V' u (k + j) = 0 := by unfold StageC.viOf; rw [dite_eq_right h]
      rw [h1, h2]; simp

theorem RT_copyMat (bs b : ℕ) (V' : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC) :
    RrT k s bs b (copyMat bs V') = RrT k s bs b V' ∧
      RiT k s bs b (copyMat bs V') = RiT k s bs b V' := by
  constructor
  · funext u a j; unfold RrT stAt; rw [selCopy_copyMat]
  · funext u a j; unfold RiT stAt; rw [selCopy_copyMat]

/-- **The size hypotheses hold for the selection copy as the data**, at input scale `2^{bs}`, under
the hypotheses of Lemma H.1 on the supplied matrix `V'` (whose own scale `2^e` plays no part). -/
theorem selBounds_copyMat (V' : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC) {e : ℕ}
    (hden : ∀ x y, DenC (2 ^ e) (V' x y)) (hs1 : 1 ≤ s)
    {U : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) ℂ} (hU : ‖U‖ ≤ 1)
    {ε : ℝ} (hUe : ‖cm V' - U‖ ≤ ε) (he1 : ε ≤ 1 / 16) :
    SelBounds k s (onePassSelBits (k + s)) (onePassSelBits (k + s)) (onePassMeshBits (k + s) s)
      (copyMat (onePassSelBits (k + s)) V')
      (StageC.vrOf (onePassSelBits (k + s)) (copyMat (onePassSelBits (k + s)) V'))
      (StageC.viOf (onePassSelBits (k + s)) (copyMat (onePassSelBits (k + s)) V')) := by
  have H := selBounds V' hden hs1 hU hUe he1
  obtain ⟨hRr, hRi⟩ := RT_copyMat (onePassSelBits (k + s)) (onePassMeshBits (k + s) s) V'
  obtain ⟨hYr, hYi⟩ := YT_copyMat (bs := onePassSelBits (k + s)) hden
  refine ⟨?_, ?_, ?_⟩
  · intro x y hx hy
    by_cases hky : k ≤ y
    · obtain ⟨g1, g2⟩ := copyMat_num (bs := onePassSelBits (k + s)) hden hx hy hky
      obtain ⟨i1, i2⟩ := H.hin x y hx hy
      have key : ∀ n : ℤ, |n| ≤ 2 ^ (e + 1) →
          |n * 2 ^ onePassSelBits (k + s) / 2 ^ e| ≤ 2 ^ (onePassSelBits (k + s) + 1) := by
        intro n hn
        refine ChildC.abs_ediv_pow_le ?_
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℤ) < 2 ^ onePassSelBits (k + s))]
        calc |n| * 2 ^ onePassSelBits (k + s) ≤ 2 ^ (e + 1) * 2 ^ onePassSelBits (k + s) := by
              gcongr
          _ = 2 ^ (onePassSelBits (k + s) + 1) * 2 ^ e := by ring
      rw [g1, g2]
      exact ⟨key _ i1, key _ i2⟩
    · obtain ⟨g1, g2⟩ := copyMat_num_zero (s := s) (bs := onePassSelBits (k + s)) (V' := V')
        (x := x) (show y < k by omega)
      rw [g1, g2]
      simp
  · intro u hu a j ha hj
    rw [hRr, hRi]
    exact H.hR u hu a j ha hj
  · intro u hu
    have h := H.hD u hu
    unfold dU accT at h ⊢
    rw [hRr, hRi, hYr, hYi]
    exact h

/-- The flag of row `u` computed by the scan is `1` exactly on the rows of `onePassRows V'`. -/
theorem selT_copyMat (V' : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC) {u : ℕ} (hu : u < k + s) :
    selT k s (onePassSelBits (k + s)) (onePassSelBits (k + s)) (onePassMeshBits (k + s) s)
        (copyMat (onePassSelBits (k + s)) V')
        (StageC.vrOf (onePassSelBits (k + s)) (copyMat (onePassSelBits (k + s)) V'))
        (StageC.viOf (onePassSelBits (k + s)) (copyMat (onePassSelBits (k + s)) V')) u =
      if ChildC.toIx u hu ∈ onePassRows V' then 1 else 0 := by
  have hV := StageC.vnum_of_den (copyMat_den (onePassSelBits (k + s)) V')
  have hm := selRows_map (bs := onePassSelBits (k + s)) (b := onePassMeshBits (k + s) s) hV
  have hrows : selRowsI k s (onePassSelBits (k + s)) (onePassMeshBits (k + s) s)
      (copyMat (onePassSelBits (k + s)) V') = onePassRows V' := by
    rw [← selRowsI_eq]; unfold selRowsI stAt; rw [selCopy_copyMat]
  rw [hrows] at hm
  have h01 := selT_01 (k := k) (s := s) (e := onePassSelBits (k + s))
    (bs := onePassSelBits (k + s)) (b := onePassMeshBits (k + s) s)
    (V' := copyMat (onePassSelBits (k + s)) V')
    (vr := StageC.vrOf (onePassSelBits (k + s)) (copyMat (onePassSelBits (k + s)) V'))
    (vi := StageC.viOf (onePassSelBits (k + s)) (copyMat (onePassSelBits (k + s)) V')) u
  have hiff : ChildC.toIx u hu ∈ onePassRows V' ↔ u ∈ (onePassRows V').map ChildC.ix := by
    rw [List.mem_map]
    constructor
    · intro h; exact ⟨_, h, ChildC.ix_toIx u hu⟩
    · rintro ⟨x, hx, hxu⟩
      have : x = ChildC.toIx u hu := ix_injective (hxu.trans (ChildC.ix_toIx u hu).symm)
      rwa [← this]
  split_ifs with h
  · rw [hiff, hm, List.mem_filter, List.mem_range, decide_eq_true_eq] at h
    exact h.2
  · rw [hiff, hm, List.mem_filter, List.mem_range, decide_eq_true_eq, not_and] at h
    have h2 := h hu
    omega

/-- **The input words of the scan circuit**: the matrix words of the layout (those of `copyMat`,
never read by the scan), then the numerators of the selection copy at scale `2^{bs+3}`. -/
def scanIn (k s bs : ℕ) (V' : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC) (u : ℕ) : ℤ :=
  if u < StageC.nW k s then
    selIn k s (StageC.vrOf bs (copyMat bs V')) (StageC.viOf bs (copyMat bs V')) u
  else yV k s bs bs (StageC.vrOf bs (copyMat bs V')) (StageC.viOf bs (copyMat bs V'))
    (u - StageC.nW k s)

theorem scanIn_eq (bs b B : ℕ) (V' : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC) {u : ℕ}
    (hu : u < oR0 k s) :
    scanIn k s bs V' u = selV k s bs bs b B (copyMat bs V') (StageC.vrOf bs (copyMat bs V'))
      (StageC.viOf bs (copyMat bs V')) u := by
  unfold scanIn selV
  split_ifs with h
  · rfl
  · rfl

/-- The input words of the copy block are the numerators of the selection copy `onePassCopy V'`. -/
theorem scanIn_copy (V' : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC) {u : ℕ} (hu : u < k + s)
    (j : Fin s) :
    onePassCopy V' (ChildC.toIx u hu) j =
      ⟨(scanIn k s (onePassSelBits (k + s)) V' (yrI k s u j) : ℚ) /
          2 ^ (onePassSelBits (k + s) + 3),
        (scanIn k s (onePassSelBits (k + s)) V' (yiI k s u j) : ℚ) /
          2 ^ (onePassSelBits (k + s) + 3)⟩ := by
  have hV := StageC.vnum_of_den (copyMat_den (onePassSelBits (k + s)) V')
  have h := ynum_row (bs := onePassSelBits (k + s)) hV hu j
  have h1 : yrI k s u j < oR0 k s := by
    have := CholC.lt_block hu j.2; unfold yrI oR0; omega
  have h2 : yiI k s u j < oR0 k s := by
    have := CholC.lt_block hu j.2; unfold yiI oR0; omega
  rw [scanIn_eq _ 0 0 V' h1, scanIn_eq _ 0 0 V' h2, selV_yr hu j.2, selV_yi hu j.2, ← h,
    selCopy_copyMat, onePassCopy_eq]
  rfl

end Copy

/-! ### The gate count of the scan in the form of Lemma H.1 -/

section Main

variable {k s : ℕ}

/-- **Lemma H.1, the gate count of the scan.** Let `d = k + s`, `s ≥ 1`, and let the supplied
matrix `V'` (dyadic entries) be within `ε ≤ 1/16` of a contraction `U`. Given the selection copy
`onePassCopy V'` (its numerators are the input words `scanIn`, see `scanIn_copy`), the Boolean
circuit `scanCirc` over `const`, `not`, `and`, `xor` with words of `scanW d = 27 ⌈log₂ d⌉ + 215`
bits is well formed, has at most `2^28 · d · s² · (1 + ⌈log₂ d⌉)²` gates, and for every row `u` its
output word `selI u` holds `1` if `u` is one of the rows `onePassRows V'` chosen by the one-pass
scan, and `0` otherwise. -/
theorem onePass_scan_gates (V' : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC) {e : ℕ}
    (hden : ∀ x y, DenC (2 ^ e) (V' x y)) (hs1 : 1 ≤ s)
    {U : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) ℂ} (hU : ‖U‖ ≤ 1)
    {ε : ℝ} (hUe : ‖cm V' - U‖ ≤ ε) (he1 : ε ≤ 1 / 16) :
    WF (oR0 k s * scanW (k + s))
        (scanCirc k s (onePassSelBits (k + s)) (onePassMeshBits (k + s) s) (scanW (k + s))
          (selB k s)) ∧
      (scanCirc k s (onePassSelBits (k + s)) (onePassMeshBits (k + s) s) (scanW (k + s))
          (selB k s)).length ≤ 2 ^ 28 * (k + s) * s ^ 2 * (1 + Nat.clog 2 (k + s)) ^ 2 ∧
      ∀ (u : ℕ) (hu : u < k + s),
        Holds (run (inBits (scanW (k + s)) (oR0 k s) (scanIn k s (onePassSelBits (k + s)) V'))
            (oR0 k s * scanW (k + s))
            (scanCirc k s (onePassSelBits (k + s)) (onePassMeshBits (k + s) s) (scanW (k + s))
              (selB k s)))
          (scanOut k s (onePassSelBits (k + s)) (onePassMeshBits (k + s) s) (scanW (k + s))
            (selB k s) (selI k s u)) (scanW (k + s))
          (if ChildC.toIx u hu ∈ onePassRows V' then 1 else 0) := by
  have hV := StageC.vnum_of_den (copyMat_den (onePassSelBits (k + s)) V')
  obtain ⟨c1, c2, c3⟩ := scan_circuit (W := scanW (k + s)) (B := selB k s) hV
    (selBounds_copyMat V' hden hs1 hU hUe he1) (offset_ok _ _) (scanW_ok k s hs1)
    (x := scanIn k s (onePassSelBits (k + s)) V') (fun u hu => scanIn_eq _ _ _ V' hu)
  refine ⟨c1, ?_, fun u hu => ?_⟩
  · have hsz := scanProg_size k s (onePassSelBits (k + s)) (onePassMeshBits (k + s) s)
      (scanW (k + s)) (selB k s)
    set L := Nat.clog 2 (k + s) with hL
    set d := k + s with hd
    have hq1 : 1 ≤ s * s := Nat.mul_pos hs1 hs1
    have hsq : s ≤ s * s := Nat.le_mul_self s
    have hd1 : 1 ≤ d := by omega
    have e3 : (4 * s + 2) * (4 * s + 1) + (8 * (s * s) + 4) * 5 = 56 * (s * s) + 12 * s + 22 := by
      ring
    have h90 : d * (56 * (s * s) + 12 * s + 22) ≤ d * (90 * (s * s)) :=
      Nat.mul_le_mul_left _ (by omega)
    have e90 : d * (90 * (s * s)) = 90 * (d * (s * s)) := by ring
    have hdq : d ≤ d * (s * s) := Nat.le_mul_of_pos_right _ hq1
    have hqd : s * s ≤ d * (s * s) := Nat.le_mul_of_pos_left _ hd1
    rw [e3] at hsz
    have hS : xletsSize (scanProg k s (onePassSelBits d) (onePassMeshBits d s) (scanW d)
        (selB k s)) ≤ 137 * (d * (s * s)) := by omega
    have hW : scanW d ^ 2 ≤ 46225 * (1 + L) ^ 2 := by
      have h1 : scanW d ≤ 215 * (1 + L) := by unfold scanW; omega
      calc scanW d ^ 2 ≤ (215 * (1 + L)) ^ 2 := Nat.pow_le_pow_left h1 2
        _ = 46225 * (1 + L) ^ 2 := by ring
    have hZ : 1 ≤ d * (s * s) * (1 + L) ^ 2 :=
      Nat.mul_pos (Nat.mul_pos hd1 hq1) (Nat.pow_pos (by omega))
    calc _ ≤ 2 + 32 * scanW d ^ 2 * xletsSize (scanProg k s (onePassSelBits d)
          (onePassMeshBits d s) (scanW d) (selB k s)) := c2
      _ ≤ 2 + 32 * (46225 * (1 + L) ^ 2) * (137 * (d * (s * s))) := by gcongr
      _ = 2 + 202650400 * (d * (s * s) * (1 + L) ^ 2) := by ring
      _ ≤ 268435456 * (d * (s * s) * (1 + L) ^ 2) := by omega
      _ = 2 ^ 28 * d * s ^ 2 * (1 + L) ^ 2 := by ring
  · have h := (c3 u hu).2
    rwa [selT_copyMat V' hu] at h

end Main

end SelC

end Refined

end LinearQuerySynthesis

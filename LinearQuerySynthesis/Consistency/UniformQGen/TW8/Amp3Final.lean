import LinearQuerySynthesis.Consistency.UniformQGen.TW8.Amp3Top

/-! Supporting definitions and lemmas (`prmB_le`, `big_lt`, `card_le`, `data_len`, `addr_len_le`, `qL_len`, ...). -/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 400000

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

namespace Amp3T

open SLC Elem Elem.GenQ NumL IBC IBC.LP

/-! ### Sizes -/

/-- `(J + 1)((n + 1) L + n + p + 1) ≤ 3420 (n + p + 1)^3` (matching `Refined.RS.GenA2.params_le` in `UniformQGen/W3j/U6.lean`). -/
theorem prmB_le (n p : ℕ) :
    (Prm.J n + 1) * ((n + 1) * Prm.L n p + (n + p + 1)) ≤ 3420 * (n + p + 1) ^ 3 := by
  obtain ⟨m, hm⟩ : ∃ m, n + p + 1 = m := ⟨_, rfl⟩
  have hJ1 : Prm.J n + 1 ≤ 180 * m := by have := Prm.J_le n; omega
  have hcl : Nat.clog 2 (n + 1) ≤ n :=
    Nat.clog_le_of_le_pow (by have := Nat.lt_two_pow_self (n := n); omega)
  have hcJ : Prm.cJ n ≤ 8 + Nat.clog 2 (n + 1) := by
    unfold Prm.cJ
    apply Nat.clog_le_of_le_pow
    have h1 : n + 1 ≤ 2 ^ Nat.clog 2 (n + 1) := Nat.le_pow_clog (by norm_num) _
    rw [pow_add]
    have := Prm.J_le n
    omega
  have hL : Prm.L n p ≤ 18 * m := by
    unfold Prm.L
    have : (p + 10 + Prm.cJ n) / 2 ≤ p + 10 + Prm.cJ n := Nat.div_le_self _ _
    omega
  have h1 : (n + 1) * Prm.L n p ≤ m * (18 * m) := Nat.mul_le_mul (by omega) hL
  have e1 : m * (18 * m) = 18 * m ^ 2 := by ring
  have hmm : m ≤ m ^ 2 := Nat.le_self_pow two_ne_zero m
  have h2 : (n + 1) * Prm.L n p + (n + p + 1) ≤ 19 * m ^ 2 := by omega
  have h3 := Nat.mul_le_mul hJ1 h2
  have e2 : 180 * m * (19 * m ^ 2) = 3420 * m ^ 3 := by ring
  subst hm
  omega

/-- `2^66 m³ < 2^(128 m)` for `m ≥ 1` (matching `Refined.RS.GenA2.big_lt` in `UniformQGen/W3j/U6.lean`). -/
theorem big_lt (m : ℕ) (hm : 1 ≤ m) : 2 ^ 66 * m ^ 3 < 2 ^ (128 * m) := by
  have h1 : m ^ 3 < (2 ^ m) ^ 3 := Nat.pow_lt_pow_left (Nat.lt_two_pow_self) (by norm_num)
  have h2 : (2 ^ m) ^ 3 = 2 ^ (3 * m) := by rw [← pow_mul, mul_comm]
  have h3 : 2 ^ 66 * 2 ^ (3 * m) = 2 ^ (66 + 3 * m) := (pow_add 2 66 (3 * m)).symm
  have h4 : 2 ^ (66 + 3 * m) ≤ 2 ^ (128 * m) := Nat.pow_le_pow_right (by norm_num) (by omega)
  calc 2 ^ 66 * m ^ 3 < 2 ^ 66 * 2 ^ (3 * m) := by
        rw [← h2]; exact Nat.mul_lt_mul_of_pos_left h1 (by positivity)
    _ ≤ 2 ^ (128 * m) := by rw [h3]; exact h4

/-- **The width**: `|CTop n p| ≤ 2^44 (n + p + 1)^3` (from `osE_clauses_pf`). -/
theorem card_le (n p : ℕ) : Fintype.card (CTop n p) ≤ 2 ^ 44 * (n + p + 1) ^ 3 := by
  have h := (osE_clauses_pf n p).2.2.2.1
  have hB := prmB_le n p
  have e : (2 : ℕ) ^ 44 = 2 ^ 32 * 4096 := by norm_num
  calc Fintype.card (CTop n p) ≤ 2 ^ 32 * ((Prm.J n + 1) * ((n + 1) * Prm.L n p + (n + p + 1))) := h
    _ ≤ 2 ^ 32 * (3420 * (n + p + 1) ^ 3) := Nat.mul_le_mul_left _ hB
    _ ≤ 2 ^ 44 * (n + p + 1) ^ 3 := by
        rw [e, Nat.mul_assoc]
        exact Nat.mul_le_mul_left _ (by omega)

theorem data_len (n p : ℕ) : (numsE n p).data.length = n := by
  rw [data_eq, List.length_ofFn]

theorem addr_len_le (n p : ℕ) : (numsE n p).addrIn.length ≤ (numsE n p).width := by
  have h := Fintype.card_le_of_embedding (awE n p)
  rw [Fintype.card_fin] at h
  show (List.ofFn fun u => num (Sum.inl (awE n p u) : XTop n p)).length ≤ Fintype.card (CTop n p)
  rw [List.length_ofFn]
  exact h

theorem qL_len (W : ℕ) (D : List ℕ) : (qL W D).length ≤ W + 2 := by
  have h := List.length_filter_le (fun k => decide (k ∉ D)) (List.range W)
  rw [List.length_range] at h
  simp only [qL, List.length_append, List.length_cons, List.length_nil]
  omega

theorem nopTlen_num {X : Type*} (f : X → ℕ) (o : EOp Unit 1 X) : nopTlen (EOp.num f o) ≤ 1 := by
  cases o <;> simp [EOp.num, nopTlen]

/-! ### The top level (depth 4) -/

/-- **The value at the top level.** -/
theorem top_out (n p : ℕ) (os : List (EOp Unit 1 (CTop n p))) :
    mainO (numsE n p).width (qL (numsE n p).width (numsE n p).data) (os.map (EOp.num num)) =
      encNL (fun _ => 0) 1 ((amp3OpsP (dWE n p) (eRE n p) os).map (EOp.num (num : XTop n p → ℕ))) := by
  rw [amp3_val n p os, mainM_val]
  rfl

/-- **The work, as arithmetic.** -/
theorem work_arith {Cn jn W d A q len m0 M wsz : ℕ} (hm1 : 1 ≤ m0) (hmM : m0 ≤ M)
    (hW : W ≤ 17592186044416 * m0 ^ 3) (hd : d < m0) (hA : A ≤ W) (hq : q ≤ W + 2) (hlen : len ≤ M) :
    Cn * m0 ^ jn + 7 * (11 + d + A) +
      (1 + (2 + (1 + (2 + (1 + (((2 + W * (4 + (2 + 9 * d) + 3 + 2)) + (1 + 2 * 2)) + 7 * q +
        (1 + (1 + (1 + (1 + (1 + (1 + (100 * len + 1744 * q + 800))))))) + 10)))))) + 10 ≤
      64 * wsz + (Cn + 2 ^ 56) * M ^ (jn + 4) := by
  have hM1 : 1 ≤ M := by omega
  have h34 : m0 ^ 3 ≤ M ^ 4 :=
    le_trans (Nat.pow_le_pow_left hmM 3) (Nat.pow_le_pow_right hM1 (by norm_num))
  have hX : W * (4 + (2 + 9 * d) + 3 + 2) ≤ 17592186044416 * 20 * M ^ 4 := by
    calc _ ≤ (17592186044416 * m0 ^ 3) * (20 * m0) := Nat.mul_le_mul hW (by omega)
      _ = 17592186044416 * 20 * m0 ^ 4 := by ring
      _ ≤ 17592186044416 * 20 * M ^ 4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hmM 4)
  have hPj : Cn * m0 ^ jn ≤ Cn * M ^ (jn + 4) :=
    Nat.mul_le_mul_left _ (le_trans (Nat.pow_le_pow_left hmM jn) (Nat.pow_le_pow_right hM1 (by omega)))
  have hP4 : M ^ 4 ≤ M ^ (jn + 4) := Nat.pow_le_pow_right hM1 (by omega)
  have hM4 : M ≤ M ^ 4 := Nat.le_self_pow (by norm_num) M
  have hsplit : (Cn + 2 ^ 56) * M ^ (jn + 4) = Cn * M ^ (jn + 4) + 72057594037927936 * M ^ (jn + 4) := by
    rw [add_mul]; norm_num
  rw [hsplit]
  omega

/-- **The bits at the top level.** -/
theorem bits_arith {Cn W q m0 : ℕ} (hm1 : 1 ≤ m0) (hW : W ≤ 17592186044416 * m0 ^ 3) (hq : q ≤ W + 2) :
    4 ≤ (Cn + 2 ^ 56) * m0 ∧ W + 2 + q * 2 + 2 < 2 ^ ((Cn + 2 ^ 56) * m0) := by
  have e66 : (2 : ℕ) ^ 66 = 73786976294838206464 := by norm_num
  have hC : 128 ≤ Cn + 2 ^ 56 := le_trans (by norm_num) (Nat.le_add_left _ _)
  have hm3 : 1 ≤ m0 ^ 3 := Nat.one_le_pow _ _ hm1
  have hbig := big_lt m0 hm1
  rw [e66] at hbig
  refine ⟨le_trans (by omega) (Nat.mul_le_mul hC hm1), ?_⟩
  have h1 : W + 2 + q * 2 + 2 < 2 ^ (128 * m0) := by omega
  exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ hC))

/-- **The top level**, with its own work. -/
theorem top_twin {Tn : LProg} {Cn jn : ℕ} (n p : ℕ) (os : List (EOp Unit 1 (CTop n p))) (a : ℕ)
    (hN : IsTwin Tn 2 (fun xs _ => xs = [(n : ℤ), (p : ℤ)]) (fun _ _ => numsO n p)
      (fun _ => Cn * (n + p + 1) ^ jn) (fun _ => Cn * (n + p + 1))) :
    IsTwin (amp3P Tn) 4 (fun xs m => xs = [(n : ℤ), (p : ℤ), (a : ℤ), (os.length : ℤ)] ∧
        (HeapAt m a (encNL (fun _ => 0) 1 (os.map (EOp.num num)))))
      (fun _ _ => mainO (numsE n p).width (qL (numsE n p).width (numsE n p).data) (os.map (EOp.num num)))
      (fun _ => Cn * (n + p + 1) ^ jn + 7 * (numsO n p).length +
        (1 + (2 + (1 + (2 + (1 + wM (numsE n p).width (numsE n p).data (os.map (EOp.num num)).length))))) + 10)
      (fun _ => (Cn + 2 ^ 56) * (n + p + 1)) := by
  have hK : ∀ o ∈ os.map (EOp.num (num : CTop n p → ℕ)), nopTlen o ≤ 1 := by
    intro o ho
    obtain ⟨o', -, rfl⟩ := List.mem_map.1 ho
    exact nopTlen_num _ o'
  have hW : (numsE n p).width ≤ 17592186044416 * (n + p + 1) ^ 3 := by
    have := card_le n p
    rwa [show (2 : ℕ) ^ 44 = 17592186044416 by norm_num] at this
  obtain ⟨hBc4, hV⟩ := bits_arith (Cn := Cn) (by omega) hW (qL_len (numsE n p).width (numsE n p).data)
  have hb1 := body1T n p (os.map (EOp.num num)) a ((Cn + 2 ^ 56) * (n + p + 1)) hK hBc4 hV
  have hT : IsTwin (Tn.call 2 4 [v 0, v 1]) 4
      (fun xs m => xs = [(n : ℤ), (p : ℤ), (a : ℤ), (os.length : ℤ)] ∧
        HeapAt m a (encNL (fun _ => 0) 1 (os.map (EOp.num num))))
      (fun _ _ => numsO n p) (fun _ => Cn * (n + p + 1) ^ jn) (fun _ => (Cn + 2 ^ 56) * (n + p + 1)) := by
    refine hN.callT rfl ?_ _ ?_ _ _ (fun _ _ _ _ => le_rfl) ?_
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact ws_var (by omega)
      · exact ws_var (by omega)
    · rintro ys m - ⟨rfl, -⟩
      rfl
    · intro Z ys m _ _ hZ
      refine ⟨le_trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)) hZ, ?_⟩
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> trivial
  refine IsTwin.mat hT hb1 ?_ _ _ (fun _ _ _ _ => le_rfl) (fun _ _ _ _ => ⟨le_rfl, le_rfl⟩)
  rintro xs m - ⟨rfl, hE⟩
  refine ⟨[n, p, a, os.length, (numsO n p).length,
    ((Tn.call 2 4 [v 0, v 1]).run [(n : ℤ), (p : ℤ), (a : ℤ), (os.length : ℤ)] m).heap.length +
      (numsO n p).length,
    ((Tn.call 2 4 [v 0, v 1]).run [(n : ℤ), (p : ℤ), (a : ℤ), (os.length : ℤ)] m).heap.length],
    rfl, by simp [matEnv], rfl, by simp, heapAt_ext (TW5.heapAt_run hE _ _) _ _, heapAt_top _ _ _⟩

theorem encL_len (l : List ℕ) : (encL l).length = l.length := by simp [encL]

/-- **The twin T-amp3 for any numbers twin** `Tn` (row T-nums) of work `Cn (n + p + 1)^jn` and
bits `Cn (n + p + 1)`: work `64 · wsz + (Cn + 2^56)(n + p + |os| + 1)^(jn + 4)`. -/
theorem amp3_twin_of {Tn : LProg} {Cn jn : ℕ}
    (hN : ∀ n p : ℕ, IsTwin Tn 2 (fun xs _ => xs = [(n : ℤ), (p : ℤ)]) (fun _ _ => numsO n p)
      (fun _ => Cn * (n + p + 1) ^ jn) (fun _ => Cn * (n + p + 1))) :
    ∀ (n p : ℕ) (os : List (EOp Unit 1 (CTop n p))) (a : ℕ),
    IsTwin (amp3P Tn) 4 (fun xs m => xs = [(n : ℤ), (p : ℤ), (a : ℤ), (os.length : ℤ)] ∧
        (HeapAt m a (encNL (fun _ => 0) 1 (os.map (EOp.num num)))))
      (fun _ _ => encNL (fun _ => 0) 1 ((amp3OpsP (dWE n p) (eRE n p) os).map (EOp.num (num : XTop n p → ℕ))))
      (fun _ => 64 * wszT ((amp3OpsP (dWE n p) (eRE n p) os).map (EOp.num (num : XTop n p → ℕ))) +
        (Cn + 2 ^ 56) * (n + p + os.length + 1) ^ (jn + 4))
      (fun _ => (Cn + 2 ^ 56) * (n + p + 1)) := by
  intro n p os a
  have hW : (numsE n p).width ≤ 17592186044416 * (n + p + 1) ^ 3 := by
    have := card_le n p
    rwa [show (2 : ℕ) ^ 44 = 17592186044416 by norm_num] at this
  have hw := work_arith (Cn := Cn) (jn := jn) (M := n + p + os.length + 1)
    (wsz := wszT ((amp3OpsP (dWE n p) (eRE n p) os).map (EOp.num (num : XTop n p → ℕ))))
    (d := (numsE n p).data.length) (A := (numsE n p).addrIn.length) (len := os.length) (by omega) (by omega) hW
    (by rw [data_len]; omega) (addr_len_le n p) (qL_len (numsE n p).width (numsE n p).data) (by omega)
  refine TW5.weaken (top_twin n p os a (hN n p)) (fun _ _ _ h => h) (fun _ _ _ _ => top_out n p os) ?_
    (fun _ _ _ _ => le_rfl)
  intro xs m _ _
  refine le_trans (le_of_eq ?_) hw
  rw [length_numsO, List.length_map]
  show _ + _ + (1 + (2 + (1 + (2 + (1 + (wQ _ _ + 7 * (encL _).length + wB2 _ _ + 10)))))) + 10 = _
  rw [encL_len]
  rfl

end Amp3T

open IBC IBC.LP
open Elem Elem.GenQ

/-- **Row T-amp3, as target**. -/
theorem amp3_twin : ∃ (T : LProg) (C j : ℕ), ∀ (n p : ℕ) (os : List (EOp Unit 1 (CTop n p))) (a : ℕ),
    IsTwin T 4 (fun xs m => xs = [(n : ℤ), (p : ℤ), (a : ℤ), (os.length : ℤ)] ∧ (HeapAt m a (encNL (fun _ => 0) 1 (os.map (EOp.num num)))))
      (fun _ _ => encNL (fun _ => 0) 1 ((amp3OpsP (dWE n p) (eRE n p) os).map (EOp.num (num : XTop n p → ℕ))))
      (fun _ => 64 * wszT ((amp3OpsP (dWE n p) (eRE n p) os).map (EOp.num (num : XTop n p → ℕ))) + C * (n + p + os.length + 1) ^ j) (fun _ => C * (n + p + 1)) := by
  obtain ⟨Tn, Cn, jn, hN⟩ := nums_twin
  exact ⟨Amp3T.amp3P Tn, Cn + 2 ^ 56, jn + 4, Amp3T.amp3_twin_of hN⟩

end GenA2

end RS

end Refined

end LinearQuerySynthesis


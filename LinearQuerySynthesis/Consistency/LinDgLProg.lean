import LinearQuerySynthesis.Consistency.LinStatements

/-! # Corollary D.2: the programs of the linear flag rotation -/

/-!
`Elem.dgProg` (`Elem/DenseU2.lean`) decodes the interval length of the record word with a
reversible division (`WExp.divE`, a multiplication) and forms the controls `[V < d̃] m_i` with `b`
multiplications. Here, with no multiplication (see `lletsEval_append`, `LLetsIn_append`, `LLetsOK_append`, `subLProg_lletsOK`, `subLProg_length`, `dgLTail`, ...).
-/

namespace LinearQuerySynthesis

namespace Elem

open SLC Refined LX

/-! ### Let-programs in sequence -/

theorem lletsEval_append : ∀ (xs ys : List LE) (v : ℕ → ℤ) (t : ℕ),
    lletsEval (xs ++ ys) v t = lletsEval ys (lletsEval xs v t) (t + xs.length)
  | [], ys, v, t => by simp [lletsEval]
  | x :: xs, ys, v, t => by
    rw [List.cons_append, lletsEval, lletsEval, lletsEval_append xs ys]
    congr 1
    simp only [List.length_cons]
    omega

theorem LLetsIn_append (W : ℕ) : ∀ (xs ys : List LE) (v : ℕ → ℤ) (t : ℕ),
    LLetsIn W xs v t → LLetsIn W ys (lletsEval xs v t) (t + xs.length) →
      LLetsIn W (xs ++ ys) v t
  | [], ys, v, t, _, h => by simpa [lletsEval] using h
  | x :: xs, ys, v, t, h1, h2 => by
    refine ⟨h1.1, LLetsIn_append W xs ys _ (t + 1) h1.2 ?_⟩
    rw [lletsEval] at h2
    have e : t + (x :: xs).length = t + 1 + xs.length := by simp only [List.length_cons]; omega
    rw [e] at h2
    exact h2

theorem LLetsOK_append {xs ys : List LE} {t : ℕ} (h1 : LLetsOK xs t)
    (h2 : LLetsOK ys (t + xs.length)) : LLetsOK (xs ++ ys) t := by
  intro j hj
  by_cases hjx : j < xs.length
  · rw [List.getElem_append_left hjx]; exact h1 j hjx
  · rw [List.getElem_append_right (by omega)]
    have := h2 (j - xs.length) (by simp only [List.length_append] at hj; omega)
    rwa [show t + xs.length + (j - xs.length) = t + j by omega] at this

/-! ### The length program -/

theorem subLProg_lletsOK (K q b N l₀ : ℕ) (fwd : Bool) : LLetsOK (subLProg K q b N l₀ fwd) 2 := by
  cases fwd <;>
  · refine lletsOK_cons ?_ (lletsOK_cons ?_ (lletsOK_cons ?_ (lletsOK_cons ?_ (lletsOK_cons ?_
      (lletsOK_cons ?_ (lletsOK_cons ?_ (lletsOK_cons ?_ (lletsOK_cons ?_ (lletsOK_cons ?_
      (lletsOK_cons ?_ (lletsOK_nil _)))))))))))
    all_goals simp only [LE.VarsLt, WExp.VarsLt, true_and, and_true, Bool.false_eq_true,
      ite_false, ite_true]
    all_goals omega

theorem subLProg_length (K q b N l₀ : ℕ) (fwd : Bool) : (subLProg K q b N l₀ fwd).length = 11 :=
  rfl

/-- The tail of the length program (variables `13, …, 17`). -/
def dgLTail (K q d₀ : ℕ) : List LE :=
  [.shl 11 q, .e (.sub (.var 3) (.add (.var 13) (.var 11))), .e (.cst (d₀ : ℤ)), .sel 2 14 15,
    .e (.sub (.cst 0) (.sar (.sub (.var 1) (.var 16)) K))]

/-- **The length program with word inputs and no multiplication.** Input word `0` is the number
`R` of the `K`-bit record word, input word `1` the offset `V`. Variables `2, …, 12` are those of
`subLProg K q b N 0 true` (`2` is `[R < N]`, `3` is `x = ⌊R / 2^b⌋`, `11` the left end `ℓ`);
`13` is `ℓ 2^q`, `14` is `x - (ℓ 2^q + ℓ)`, `15` the default `d₀`, `16` the length `d̃` (`14` for a
code word, `d₀` otherwise), `17` is `[V < d̃]`. It replaces the head of `Elem.dgProg`, whose `divE`
multiplies. -/
def dgLProg (K q b N d₀ : ℕ) : List LE := subLProg K q b N 0 true ++ dgLTail K q d₀

theorem dgLTail_lletsOK (K q d₀ : ℕ) : LLetsOK (dgLTail K q d₀) 13 := by
  refine lletsOK_cons ?_ (lletsOK_cons ?_ (lletsOK_cons ?_ (lletsOK_cons ?_ (lletsOK_cons ?_
    (lletsOK_nil _)))))
  all_goals simp only [LE.VarsLt, WExp.VarsLt, true_and]
  all_goals omega

theorem dgLProg_ok (K q b N d₀ : ℕ) : LLetsOK (dgLProg K q b N d₀) 2 :=
  LLetsOK_append (subLProg_lletsOK K q b N 0 true) (dgLTail_lletsOK K q d₀)

theorem dgLProg_length (K q b N d₀ : ℕ) : (dgLProg K q b N d₀).length = 16 := rfl

theorem dgLProg_mulFree (K q b N d₀ : ℕ) : ∀ x ∈ dgLProg K q b N d₀, x.MulFree := by
  intro x hx
  rcases List.mem_append.1 hx with h | h
  · exact subLProg_mulFree K q b N 0 true x h
  · simp only [dgLTail, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> simp [LE.MulFree, WExp.MulFree]

/-- The gates charged to the length program: at most `108 (K + 3)`. -/
theorem lletsCost_dgLProg_le (K q b N d₀ : ℕ) :
    lletsCost (K + 3) (dgLProg K q b N d₀) ≤ 108 * (K + 3) := by
  have h1 := lletsCost_subLProg_le K q b N 0 true
  have h2 : lletsCost (K + 3) (dgLTail K q d₀) = 28 * (K + 3) := by
    simp only [lletsCost, dgLTail, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      LE.cost, wcostE]
    ring
  have e : lletsCost (K + 3) (dgLProg K q b N d₀) =
      lletsCost (K + 3) (subLProg K q b N 0 true) + lletsCost (K + 3) (dgLTail K q d₀) := by
    simp [lletsCost, dgLProg, List.map_append, List.sum_append]
  omega

/-- **The tail of the length program** on abstract values: if variable `1` is `V`, `2` the bit
`[c]`, `3` the number `x` and `11` the left end `ℓ`, with `(2^q + 1) ℓ ≤ x < 2^K`, then the tail is
in range and variable `17` is `[V < d̃]`, `d̃ = x - (ℓ 2^q + ℓ)` if `c` and `d₀` otherwise. -/
theorem dgLTail_spec {K q d₀ : ℕ} {G : ℕ → ℤ} {V x ℓ : ℤ} (c : Prop) [Decidable c]
    (g1 : G 1 = V) (g2 : G 2 = if c then 1 else 0) (g3 : G 3 = x) (g11 : G 11 = ℓ)
    (hV0 : 0 ≤ V) (hV : V < 2 ^ q) (hd₀ : (d₀ : ℤ) ≤ 2 ^ q) (hℓ0 : 0 ≤ ℓ)
    (hℓx : ℓ * 2 ^ q + ℓ ≤ x) (hx : x < 2 ^ K) (hqK : (2 : ℤ) ^ q < 2 ^ K) :
    LLetsIn (K + 3) (dgLTail K q d₀) G 13 ∧
      lletsEval (dgLTail K q d₀) G 13 17 =
        if V < (if c then x - (ℓ * 2 ^ q + ℓ) else (d₀ : ℤ)) then 1 else 0 := by
  obtain ⟨F, hF⟩ : ∃ F, lletsEval (dgLTail K q d₀) G 13 = F := ⟨_, rfl⟩
  have htok := dgLTail_lletsOK K q d₀
  have hfix : ∀ j (hj : j < 5), F (13 + j) =
      ((dgLTail K q d₀)[j]'(by simp [dgLTail]; omega)).eval F :=
    fun j hj => by rw [← hF]; exact lletsEval_fix _ _ _ htok j _
  have hlt : ∀ u < 13, F u = G u := fun u hu => by rw [← hF]; exact lletsEval_lt _ _ _ hu
  have hQ0 : (0 : ℤ) < 2 ^ q := by positivity
  have hz0 : (0 : ℤ) ≤ ℓ * 2 ^ q := mul_nonneg hℓ0 hQ0.le
  have hd₀0 : (0 : ℤ) ≤ d₀ := by positivity
  have f13 : F 13 = ℓ * 2 ^ q := by
    rw [hfix 0 (by omega)]
    show F 11 * 2 ^ q = _
    rw [hlt 11 (by omega), g11]
  have f14 : F 14 = x - (ℓ * 2 ^ q + ℓ) := by
    rw [hfix 1 (by omega)]
    show F 3 - (F 13 + F 11) = _
    rw [f13, hlt 3 (by omega), hlt 11 (by omega), g3, g11]
  have f15 : F 15 = d₀ := by rw [hfix 2 (by omega)]; rfl
  obtain ⟨dt, hdt⟩ : ∃ dt, (if c then x - (ℓ * 2 ^ q + ℓ) else (d₀ : ℤ)) = dt := ⟨_, rfl⟩
  have hdt0 : 0 ≤ dt ∧ dt < 2 ^ K := by
    rw [← hdt]; split_ifs <;> constructor <;> omega
  have f16 : F 16 = dt := by
    rw [hfix 3 (by omega)]
    show (if F 2 % 2 = 1 then F 14 else F 15) = _
    rw [hlt 2 (by omega), g2, f14, f15, ← hdt]
    by_cases h : c <;> simp [h]
  have hs2 : (V - dt) / 2 ^ K = if V < dt then -1 else 0 := by
    split_ifs with h
    · exact ediv_pow_neg_one (by omega) (by omega)
    · exact Int.ediv_eq_zero_of_lt (by omega) (by omega)
  have f17 : F 17 = if V < dt then 1 else 0 := by
    rw [hfix 4 (by omega)]
    show 0 - (F 1 - F 16) / 2 ^ K = _
    rw [hlt 1 (by omega), g1, f16, hs2]
    split_ifs <;> simp
  refine ⟨?_, by rw [hF, f17, hdt]⟩
  have hin : ∀ z : ℤ, InRange (K + 3) z ↔ -(4 * 2 ^ K) ≤ z ∧ z < 4 * 2 ^ K := fun z => by
    have : (2 : ℤ) ^ (K + 3 - 1) = 4 * 2 ^ K := by
      rw [show K + 3 - 1 = K + 2 by omega, pow_add]; ring
    rw [InRange, this]
  refine LLetsIn_of_fix _ _ _ _ htok fun j hj => ?_
  rw [hF]
  have hj5 : j < 5 := by simpa [dgLTail] using hj
  interval_cases j
  · simp only [dgLTail, List.getElem_cons_zero, LE.AllIn, hin, hlt 11 (by omega), g11]
    constructor <;> omega
  · simp only [dgLTail, List.getElem_cons_succ, List.getElem_cons_zero, LE.AllIn, WExp.AllIn,
      WExp.eval, hin, hlt 3 (by omega), hlt 11 (by omega), g3, g11, f13]
    refine ⟨⟨by omega, by omega⟩, ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
      by omega, by omega⟩, by omega, by omega⟩
  · simp only [dgLTail, List.getElem_cons_succ, List.getElem_cons_zero, LE.AllIn, WExp.AllIn, hin]
    constructor <;> omega
  · simp only [dgLTail, List.getElem_cons_succ, List.getElem_cons_zero, LE.AllIn, hin]
    have h16 : (if F 2 % 2 = 1 then F 14 else F 15) = dt := by
      rw [← f16, hfix 3 (by omega)]; rfl
    rw [h16]
    constructor <;> omega
  · simp only [dgLTail, List.getElem_cons_succ, List.getElem_cons_zero, LE.AllIn, WExp.AllIn,
      WExp.eval, hin, hlt 1 (by omega), g1, f16, hs2]
    split_ifs <;> refine ⟨⟨by omega, by omega⟩, ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
      by omega, by omega⟩, by omega, by omega⟩, by omega, by omega⟩

/-- **The length program is in range and computes `[V < d̃]`**, `d̃ = ⌊R / 2^b⌋ mod (2^q + 1)` for
a code word (`R < N`) and `d₀` otherwise. Hypotheses: `hN`, `hNK` are those of
`Elem.subLProg_spec`; `hd₀` bounds the default length. -/
theorem dgLProg_spec {K q b N d₀ R V : ℕ} (hN : N = (2 ^ q + 1) ^ 2 * 2 ^ b) (hNK : N ≤ 2 ^ K)
    (hR : R < 2 ^ K) (hV : V < 2 ^ q) (hd₀ : d₀ ≤ 2 ^ q) {v : ℕ → ℤ} (h0 : v 0 = R)
    (h1 : v 1 = V) :
    LLetsIn (K + 3) (dgLProg K q b N d₀) v 2 ∧
      lletsEval (dgLProg K q b N d₀) v 2 17 =
        if V < (if R < N then R / 2 ^ b % (2 ^ q + 1) else d₀) then 1 else 0 := by
  obtain ⟨hS, hL11, -⟩ := subLProg_spec true hN hNK hR hV (Nat.zero_le _) h0 h1
  obtain ⟨G, hG⟩ : ∃ G, lletsEval (subLProg K q b N 0 true) v 2 = G := ⟨_, rfl⟩
  rw [hG] at hL11
  have hsok := subLProg_lletsOK K q b N 0 true
  have g0 : G 0 = R := by rw [← hG, lletsEval_lt _ _ _ (by norm_num), h0]
  have g1 : G 1 = V := by rw [← hG, lletsEval_lt _ _ _ (by norm_num), h1]
  have pK : (0 : ℤ) < 2 ^ K := by positivity
  have hRz : (R : ℤ) < 2 ^ K := by exact_mod_cast hR
  have hNz : (N : ℤ) ≤ 2 ^ K := by exact_mod_cast hNK
  have hs : ((R : ℤ) - N) / 2 ^ K = if R < N then -1 else 0 := by
    split_ifs with h
    · exact ediv_pow_neg_one (by omega) (by omega)
    · exact Int.ediv_eq_zero_of_lt (by omega) (by omega)
  have g2 : G 2 = if R < N then 1 else 0 := by
    have := lletsEval_fix _ v 2 hsok 0 (by simp [subLProg])
    rw [hG] at this
    rw [this]
    show 0 - (G 0 - N) / 2 ^ K = _
    rw [g0, hs]; split_ifs <;> simp
  obtain ⟨x, hx⟩ : ∃ x, R / 2 ^ b = x := ⟨_, rfl⟩
  have g3 : G 3 = (x : ℤ) := by
    have := lletsEval_fix _ v 2 hsok 1 (by simp [subLProg])
    rw [hG] at this
    rw [this]
    show G 0 / 2 ^ b = _
    rw [g0, ← hx]; push_cast; rfl
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, (if R < N then R / ((2 ^ q + 1) * 2 ^ b) else 0) = ℓ := ⟨_, rfl⟩
  rw [hℓ] at hL11
  have hQQ : 2 ^ q * (2 ^ q + 1) ≤ N := by
    rw [hN]
    have h2b : 1 ≤ 2 ^ b := Nat.one_le_two_pow
    calc 2 ^ q * (2 ^ q + 1) ≤ (2 ^ q + 1) * (2 ^ q + 1) := Nat.mul_le_mul_right _ (by omega)
      _ = (2 ^ q + 1) ^ 2 * 1 := by ring
      _ ≤ (2 ^ q + 1) ^ 2 * 2 ^ b := Nat.mul_le_mul_left _ h2b
  have hQ : 0 < 2 ^ q := Nat.two_pow_pos q
  have hqK : 2 ^ q < 2 ^ K := by
    have : 2 ^ q * 2 ≤ 2 ^ q * (2 ^ q + 1) := Nat.mul_le_mul_left _ (by omega)
    omega
  have hxK : x < 2 ^ K := by rw [← hx]; exact lt_of_le_of_lt (Nat.div_le_self _ _) hR
  have hℓx : (2 ^ q + 1) * ℓ ≤ x := by
    rw [← hℓ]
    split_ifs with h
    · rw [mul_comm (2 ^ q + 1) (2 ^ b), ← Nat.div_div_eq_div_mul, hx]
      exact Nat.mul_div_le x _
    · simp
  have hd : R < N → x - (2 ^ q + 1) * ℓ = R / 2 ^ b % (2 ^ q + 1) := fun h => by
    rw [← hℓ, ite_eq_left h, mul_comm (2 ^ q + 1) (2 ^ b), ← Nat.div_div_eq_div_mul, hx]
    have := Nat.div_add_mod x (2 ^ q + 1)
    omega
  have hℓxz : (ℓ : ℤ) * 2 ^ q + ℓ ≤ x := by
    have : (((2 ^ q + 1) * ℓ : ℕ) : ℤ) ≤ (x : ℤ) := by exact_mod_cast hℓx
    push_cast at this; linarith
  obtain ⟨hT, hT17⟩ := dgLTail_spec (K := K) (q := q) (d₀ := d₀) (R < N) g1 g2 g3 hL11
    (by positivity) (by exact_mod_cast hV) (by exact_mod_cast hd₀) (by positivity) hℓxz
    (by exact_mod_cast hxK) (by exact_mod_cast hqK)
  refine ⟨?_, ?_⟩
  · rw [dgLProg]
    refine LLetsIn_append _ _ _ _ _ hS ?_
    rw [hG, subLProg_length]
    exact hT
  · rw [dgLProg, lletsEval_append, hG, subLProg_length, hT17]
    by_cases h : R < N
    · have e : (x : ℤ) - ((ℓ : ℤ) * 2 ^ q + ℓ) = ((R / 2 ^ b % (2 ^ q + 1) : ℕ) : ℤ) := by
        rw [← hd h, Nat.cast_sub hℓx]; push_cast; ring
      rw [ite_eq_left h, ite_eq_left h, e]
      by_cases h' : V < R / 2 ^ b % (2 ^ q + 1)
      · rw [ite_eq_left h', ite_eq_left (by exact_mod_cast h')]
      · rw [ite_eq_right h', ite_eq_right (by exact_mod_cast h')]
    · rw [ite_eq_right h, ite_eq_right h]
      by_cases h' : V < d₀
      · rw [ite_eq_left h', ite_eq_left (by exact_mod_cast h')]
      · rw [ite_eq_right h', ite_eq_right (by exact_mod_cast h')]

/-! ### The selection program -/

/-- **The selection program** on the word `w = f + 2 m` (variable `0`): `1` is `m`, `2` is `0`,
`3` is `m` if `f` is odd and `0` otherwise. -/
def selLProg : List LE := [.e (.sar (.var 0) 1), .e (.cst 0), .sel 0 1 2]

theorem selLProg_ok : LLetsOK selLProg 1 := by
  refine lletsOK_cons ?_ (lletsOK_cons ?_ (lletsOK_cons ?_ (lletsOK_nil _)))
  all_goals simp only [LE.VarsLt, WExp.VarsLt]
  all_goals omega

theorem selLProg_mulFree : ∀ x ∈ selLProg, x.MulFree := by
  intro x hx
  simp only [selLProg, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl <;> simp [LE.MulFree, WExp.MulFree]

theorem lletsCost_selLProg (W : ℕ) : lletsCost W selLProg = 4 * W := by
  simp only [lletsCost, selLProg, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    LE.cost, wcostE]
  ring

/-- **The selection program is in range and computes `[f = 1] m`.** -/
theorem selLProg_spec {f m c : ℕ} (hf : f ≤ 1) (hm : m < 2 ^ c) {v : ℕ → ℤ}
    (h0 : v 0 = ((f + 2 * m : ℕ) : ℤ)) :
    LLetsIn (1 + c + 1) selLProg v 1 ∧
      lletsEval selLProg v 1 3 = ((if f = 1 then m else 0 : ℕ) : ℤ) := by
  obtain ⟨F, hF⟩ : ∃ F, lletsEval selLProg v 1 = F := ⟨_, rfl⟩
  have hfix : ∀ j (hj : j < 3), F (1 + j) = (selLProg[j]'(by simp [selLProg]; omega)).eval F :=
    fun j hj => by rw [← hF]; exact lletsEval_fix _ _ _ selLProg_ok j _
  have f0 : F 0 = ((f + 2 * m : ℕ) : ℤ) := by rw [← hF, lletsEval_lt _ _ _ (by norm_num), h0]
  have hmz : (m : ℤ) < 2 ^ c := by exact_mod_cast hm
  have hfz : (f : ℤ) ≤ 1 := by exact_mod_cast hf
  have hf0 : (0 : ℤ) ≤ f := by positivity
  have hdiv : ((f + 2 * m : ℕ) : ℤ) / 2 ^ 1 = m := by
    rw [pow_one]; push_cast; omega
  have hmod : ((f + 2 * m : ℕ) : ℤ) % 2 = f := by
    push_cast; omega
  have f1 : F 1 = m := by
    rw [hfix 0 (by omega)]
    show F 0 / 2 ^ 1 = _
    rw [f0, hdiv]
  have f2 : F 2 = 0 := by rw [hfix 1 (by omega)]; rfl
  have f3 : F 3 = ((if f = 1 then m else 0 : ℕ) : ℤ) := by
    rw [hfix 2 (by omega)]
    show (if F 0 % 2 = 1 then F 1 else F 2) = _
    rw [f0, hmod, f1, f2]
    by_cases h : f = 1
    · simp [h]
    · have : (f : ℤ) ≠ 1 := by exact_mod_cast h
      simp [h, this]
  have hin : ∀ z : ℤ, InRange (1 + c + 1) z ↔ -(2 * 2 ^ c) ≤ z ∧ z < 2 * 2 ^ c := fun z => by
    have : (2 : ℤ) ^ (1 + c + 1 - 1) = 2 * 2 ^ c := by
      rw [show 1 + c + 1 - 1 = c + 1 by omega, pow_succ]; ring
    rw [InRange, this]
  have hm0 : (0 : ℤ) ≤ m := by positivity
  have hc0 : (0 : ℤ) < 2 ^ c := by positivity
  refine ⟨?_, by rw [hF]; exact f3⟩
  refine LLetsIn_of_fix _ _ _ _ selLProg_ok fun j hj => ?_
  rw [hF]
  have hj3 : j < 3 := by simpa [selLProg] using hj
  interval_cases j
  · simp only [selLProg, List.getElem_cons_zero, LE.AllIn, WExp.AllIn, WExp.eval, hin, f0, hdiv]
    push_cast
    refine ⟨⟨by omega, by omega⟩, by omega, by omega⟩
  · simp only [selLProg, List.getElem_cons_succ, List.getElem_cons_zero, LE.AllIn, WExp.AllIn, hin]
    constructor <;> omega
  · simp only [selLProg, List.getElem_cons_succ, List.getElem_cons_zero, LE.AllIn, hin, f0, f1, f2,
      hmod]
    split_ifs <;> constructor <;> omega

end Elem

end LinearQuerySynthesis

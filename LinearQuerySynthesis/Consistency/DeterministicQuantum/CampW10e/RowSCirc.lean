import LinearQuerySynthesis.FbCirc.RowCirc
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Statements
import LinearQuerySynthesis.Consistency.Generation.Camp.D4.Statements
import LinearQuerySynthesis.Consistency.Generation.AFExtra.RowLayout

/- Supporting definitions and lemmas (`RInS`, `fixPre`, `atP`, `atA`, `atB`, `atC`, ...). -/


set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
## The row-word block with one product per floor: well-formedness and values

* `aES_vars`, `bES_vars`: word `15` is the magic multiplier, words `16, …, 14 + L` are `0`, the floor
  `FgES` reads the prefix count and word `15`;
* `RInS.atA`: only the words `0, …, 14` are those of `aE`;
* `RInS.M_val`, `RInS.M_le`, `RInS.Z_val` (replacing `RIn.ind_val` at `FbCirc/RowCirc.lean:561`): word `15` is
  `⌈2^{t_D}/m⌉` for `1 ≤ m` and `0` otherwise, at most `2^{t_D}`; words `16, …, 14 + L` are `0`;
* `RInS.Fg_val`: `⌊Q C_x M / 2^{t_D}⌋ = ⌊Q C_x / m⌋` by `SLC.WExp.eval_divE` at offset `0`; it has the
  statement of `RIn.Fg_val` (`FbCirc/RowCirc.lean:635`), so `F_val`, the labels and the two row words (`row1_parity`,
  `row2_parity`) follow by the package's proofs.
-/

namespace LinearQuerySynthesis

namespace RwC

open SLC SLC.WExp Exec FbC

namespace RPar

variable (R : RPar)



section Vars

variable {pq pm pu pok o : ℕ} (hpq : pq < o) (hpm : pm < o) (hpu : pu + R.s ≤ o) (hpok : pok < o)
include hpq hpm hpu hpok


end Vars

/-! ### The values -/

/-- The inputs of the row-word block with one product per floor (`RowS`): a fixed point whose inputs hold the register index `q`, the
degree `m₀`, the memberships and the acceptance in `{0, 1}`, with the radices and the word size
large enough for the divisions and the comparisons. -/
structure RInS (pq pm pu pok o : ℕ) (G : ℕ → ℤ) (q m₀ Aq : ℕ) (uN : ℕ → ℕ) (okN : ℕ) : Prop where
  fix : IsFix (R.RowS pq pm pu pok o) G o
  hq : G pq = (q : ℤ)
  hqA : q < 2 ^ Aq
  hm0 : G pm = (m₀ : ℤ)
  hm0A : m₀ < 2 ^ Aq
  hu : ∀ i < R.s, G (pu + i) = (uN i : ℤ) ∧ uN i ≤ 1
  hok : G pok = (okN : ℤ) ∧ okN ≤ 1
  hcWB : 0 < R.cWB ∧ R.cWB ≤ 2 ^ Aq
  hcWc : 0 < R.cWc ∧ R.cWc ≤ 2 ^ Aq
  hcMA : 0 < R.cMA ∧ R.cMA ≤ 2 ^ Aq
  hcMA' : R.cMA = (R.L + 1) * R.k
  hk : 0 < R.k
  hX : R.Q * (R.X + 1) + R.X + R.L + R.s ≤ 2 ^ Aq
  htD : 2 ^ Aq * 2 ^ Aq ≤ 2 ^ R.tD
  hW : Aq + 4 < R.W - 1
  hbF : 1 ≤ R.bF
  hWg : 3 * GtC.Ks R.qQ R.bF + (GtC.pF R.bF + 3) * (R.bF + 1) + 8 < R.W - 1


namespace RInS

variable {R} {pq pm pu pok o : ℕ} {G : ℕ → ℤ} {q m₀ Aq : ℕ} {uN : ℕ → ℕ} {okN : ℕ}
variable (S : R.RInS pq pm pu pok o G q m₀ Aq uN okN)
include S

theorem fixPre : IsFix (List.ofFn fun u : Fin R.nPre => R.preES pq pm pu pok o u) G o :=
  S.fix.left.left.left

theorem atP {u : ℕ} (hu : u < R.nPre) : G (o + u) = (R.preES pq pm pu pok o u).eval G :=
  S.fixPre.ofFn ⟨u, hu⟩

theorem atA {u : ℕ} (hu : u < 15) : G (o + u) = (R.aE pq pm pu pok o u).eval G := by
  rw [S.atP (by romega), preES, ite_eq_left (by romega), R.aES_lt hu]

theorem atB {v : ℕ} (hv : v < 2 * (R.X + 1)) : G (o + R.oB + v) = (R.bES pu o v).eval G := by
  rw [show o + R.oB + v = o + (R.oB + v) by omega, S.atP (by romega), preES, ite_eq_right (by romega),
    ite_eq_left (by romega), show R.oB + v - R.oB = v by omega]

theorem atC {v : ℕ} (hv : v < 2 * R.X) : G (o + R.oC + v) = (R.cE o v).eval G := by
  rw [show o + R.oC + v = o + (R.oC + v) by omega, S.atP (by romega), preES, ite_eq_right (by romega),
    ite_eq_right (by romega), ite_eq_left (by romega), show R.oC + v - R.oC = v by omega]

theorem atD {j : ℕ} (hj : j < 9) : G (o + R.oD + j) = (R.dE o j).eval G := by
  rw [show o + R.oD + j = o + (R.oD + j) by omega, S.atP (by romega), preES, ite_eq_right (by romega),
    ite_eq_right (by romega), ite_eq_right (by romega), show R.oD + j - R.oD = j by omega]


export _root_.LinearQuerySynthesis.RwC.RPar.RIn (absN)

/-- A division by a constant of a word holding a natural number below `2^{A_q}`. -/
theorem divN {u N m : ℕ} (hG : G u = (N : ℤ)) (hN : N < 2 ^ Aq) (hm : 0 < m) (hmA : m ≤ 2 ^ Aq) :
    (divE (var u) m 0 R.tD).eval G = ((N / m : ℕ) : ℤ) := by
  have ht : m * 2 ^ Aq ≤ 2 ^ R.tD := (Nat.mul_le_mul_right _ hmA).trans S.htD
  rw [eval_divE G (var u) (Q := Aq) hm (by simp [eval, hG]) (by simp [eval, hG]; exact_mod_cast hN) ht]
  simp only [eval, hG]
  push_cast; rfl

theorem inRq {x : ℤ} (h : |x| ≤ 2 ^ (Aq + 2)) : InRange R.W x := by
  have hW := S.hW
  have h1 : (2 : ℤ) ^ (Aq + 2) ≤ 2 ^ (R.W - 3) := pow_le_pow_right₀ (by norm_num) (by omega)
  have e : (2 : ℤ) ^ (R.W - 1) = 4 * 2 ^ (R.W - 3) := by
    rw [show R.W - 1 = R.W - 3 + 2 by omega, pow_add]; ring
  have h0 : (0 : ℤ) < 2 ^ (R.W - 3) := by positivity
  rw [abs_le] at h
  constructor <;> linarith

theorem qB_val : G (o + 0) = ((q / R.cWB : ℕ) : ℤ) := by
  rw [S.atA (by romega)]; exact S.divN S.hq S.hqA S.hcWB.1 S.hcWB.2

theorem rB_val : G (o + 1) = ((q % R.cWB : ℕ) : ℤ) := by
  rw [S.atA (by romega)]
  show G pq - (R.cWB : ℤ) * G (o + 0) = _
  rw [S.hq, S.qB_val, Prm.sub_mul_div]

theorem q2_val : G (o + 2) = ((q / R.cWB / R.cWc : ℕ) : ℤ) := by
  rw [S.atA (by romega)]
  exact S.divN S.qB_val (lt_of_le_of_lt (Nat.div_le_self _ _) S.hqA) S.hcWc.1 S.hcWc.2

theorem q3_val : G (o + 3) = ((q / R.cWB / R.cWc / R.cMA : ℕ) : ℤ) := by
  rw [S.atA (by romega)]
  exact S.divN S.q2_val (lt_of_le_of_lt ((Nat.div_le_self _ _).trans (Nat.div_le_self _ _)) S.hqA)
    S.hcMA.1 S.hcMA.2

theorem ma_val : G (o + 4) = ((q / R.cWB / R.cWc % R.cMA : ℕ) : ℤ) := by
  rw [S.atA (by romega)]
  show G (o + 2) - (R.cMA : ℤ) * G (o + 3) = _
  rw [S.q2_val, S.q3_val, Prm.sub_mul_div]

theorem QX : R.X + 1 ≤ R.Q * (R.X + 1) := Nat.le_mul_of_pos_left _ Nat.one_le_two_pow

theorem kA : R.k ≤ 2 ^ Aq := by
  have h := S.hX
  have := S.QX
  simp only [RPar.X] at *; omega

theorem m_val : G (o + 5) = ((mN R q : ℕ) : ℤ) := by
  rw [S.atA (by romega)]
  exact S.divN S.ma_val (lt_of_lt_of_le (Nat.mod_lt _ S.hcMA.1) S.hcMA.2) S.hk S.kA

theorem a_val : G (o + 6) = ((aN R q : ℕ) : ℤ) := by
  rw [S.atA (by romega)]
  show G (o + 4) - (R.k : ℤ) * G (o + 5) = _
  rw [S.ma_val, S.m_val, Prm.sub_mul_div]

theorem s1_val : G (o + 7) = ((q % R.cWB / 2 : ℕ) : ℤ) := by
  rw [S.atA (by romega)]
  show G (o + 1) / 2 ^ 1 = _
  rw [S.rB_val, Prm.cast_div_pow]; rfl

theorem s2_val : G (o + 8) = ((q % R.cWB / 2 / R.Q : ℕ) : ℤ) := by
  rw [S.atA (by romega)]
  show G (o + 7) / 2 ^ R.qQ = _
  rw [S.s1_val, Prm.cast_div_pow]

theorem off_val : G (o + 9) = ((offN R q : ℕ) : ℤ) := by
  rw [S.atA (by romega)]
  show G (o + 7) - (R.Q : ℤ) * G (o + 8) = _
  rw [S.s1_val, S.s2_val, Prm.sub_mul_div]

theorem N_val : G (o + 10) = ((NN R q : ℕ) : ℤ) := by
  rw [S.atA (by romega)]
  show G (o + 8) / 2 ^ (R.K₂ + R.K₁) = _
  rw [S.s2_val, Prm.cast_div_pow]

theorem m_bd : mN R q < 2 ^ Aq :=
  lt_of_le_of_lt (Nat.div_le_self _ _) (lt_of_lt_of_le (Nat.mod_lt _ S.hcMA.1) S.hcMA.2)

theorem c_val : G (o + 11) = ((cN R uN : ℕ) : ℤ) := by
  rw [S.atA (by romega)]
  show (sumE ((List.range R.s).map fun i => var (pu + i))).eval G = _
  rw [eval_sumE, List.map_map, SelC.listSum_range, cN]
  push_cast
  exact Finset.sum_congr rfl fun i hi => (S.hu i (Finset.mem_range.1 hi)).1

theorem mc_val : G (o + 12) = (mN R q : ℤ) - (cN R uN : ℤ) := by
  rw [S.atA (by romega)]
  show G (o + 5) - G (o + 11) = _
  rw [S.m_val, S.c_val]

theorem gd_val : G (o + 13) = ((gdN R q m₀ okN : ℕ) : ℤ) := by
  have hm := S.m_bd
  have hm0 := S.hm0A
  have h1A : 1 ≤ 2 ^ Aq := Nat.one_le_two_pow
  rw [S.atA (by romega)]
  show G pok * ((geZ R.W (sub (var (o + 5)) (cst 1))).eval G *
    (Prm.eqW R.W (var pm) (var (o + 5))).eval G) = _
  have e1 : ((mN R q : ℕ) : ℤ) - 1 = ((mN R q : ℕ) : ℤ) - ((1 : ℕ) : ℤ) := by push_cast; rfl
  rw [FqC.geZ_eq (x := G (o + 5) - 1) rfl (S.inRq (by rw [S.m_val, e1]; exact absN hm.le h1A)),
    FqC.eqW_eq (x := G pm) (y := G (o + 5)) rfl rfl
      (S.inRq (by rw [S.m_val, S.hm0]; exact absN hm0.le hm.le))
      (S.inRq (by rw [S.m_val, S.hm0]; exact absN hm.le hm0.le)),
    (S.hok).1, S.m_val, S.hm0]
  unfold gdN
  have hok := S.hok.2
  generalize mN R q = mm
  by_cases h1 : okN = 1
  · by_cases h2 : 1 ≤ mm
    · have c1 : (0 : ℤ) ≤ (mm : ℤ) - 1 := by omega
      by_cases h3 : m₀ = mm
      · rw [ite_eq_left c1, ite_eq_left (show (m₀ : ℤ) = (mm : ℤ) by rw [h3]), ite_eq_left ⟨h1, h2, h3⟩, h1]
        norm_num
      · rw [ite_eq_left c1, ite_eq_right (show ¬ (m₀ : ℤ) = (mm : ℤ) by intro h; exact h3 (by exact_mod_cast h)),
          ite_eq_right (show ¬ (okN = 1 ∧ 1 ≤ mm ∧ m₀ = mm) by tauto)]
        simp
    · rw [ite_eq_right (show ¬ (0 : ℤ) ≤ (mm : ℤ) - 1 by omega),
        ite_eq_right (show ¬ (okN = 1 ∧ 1 ≤ mm ∧ m₀ = mm) by tauto)]
      simp
  · have : okN = 0 := by omega
    rw [ite_eq_right (show ¬ (okN = 1 ∧ 1 ≤ mm ∧ m₀ = mm) by tauto), this]
    simp

theorem x2_val : G (o + 14) = ((x2N R q : ℕ) : ℤ) := by
  have hN : NN R q < 2 ^ Aq := lt_of_le_of_lt (by
    unfold NN
    exact (Nat.div_le_self _ _).trans ((Nat.div_le_self _ _).trans ((Nat.div_le_self _ _).trans
      (Nat.mod_le _ _)))) S.hqA
  have hX := S.hX
  have hQX := S.QX
  have hXA : R.X - 1 ≤ 2 ^ Aq := by omega
  rw [S.atA (by romega)]
  show (geZ R.W (sub (cst ((R.X - 1 : ℕ) : ℤ)) (var (o + 10)))).eval G * G (o + 10) = _
  rw [FqC.geZ_eq (x := ((R.X - 1 : ℕ) : ℤ) - G (o + 10)) rfl (S.inRq (by
      rw [S.N_val]; exact absN hXA hN.le)), S.N_val]
  unfold x2N
  generalize NN R q = nn
  by_cases h : nn ≤ R.X - 1
  · rw [ite_eq_left (by omega), ite_eq_left h]; ring
  · rw [ite_eq_right (by omega), ite_eq_right h]; simp

/-- **The magic multiplier**: word `15` holds `⌈2^{t_D} / m⌉` for `1 ≤ m` and `0` otherwise (for
`L = 0` it is the first prefix count `0`, and `m = 0`). -/
theorem M_val : G (o + 15) =
    if 1 ≤ mN R q then (((2 ^ R.tD + mN R q - 1) / mN R q : ℕ) : ℤ) else 0 := by
  have hmL := R.mN_le S.hcMA' S.hk q
  rcases Nat.eq_zero_or_pos R.L with hL | hL
  · have h0 := S.atB (v := 0) (by romega)
    rw [show o + R.oB + 0 = o + 15 by romega, bES] at h0
    rw [h0, ite_eq_right (show ¬ 1 ≤ mN R q by omega)]
    simp [eval]
  have hm := S.m_bd
  have hX := S.hX
  rw [S.atP (by romega), preES, ite_eq_left (by romega)]
  show (sumE ((List.range R.L).map fun j => mul (Prm.eqW R.W (var (o + 5)) (cst ((j + 1 : ℕ) : ℤ)))
    (cst (((2 ^ R.tD + (j + 1) - 1) / (j + 1) : ℕ) : ℤ)))).eval G = _
  rw [eval_sumE, List.map_map, SelC.listSum_range]
  have e : ∀ j ∈ Finset.range R.L, ((fun e => e.eval G) ∘ fun j =>
      mul (Prm.eqW R.W (var (o + 5)) (cst ((j + 1 : ℕ) : ℤ)))
        (cst (((2 ^ R.tD + (j + 1) - 1) / (j + 1) : ℕ) : ℤ))) j =
      if mN R q = j + 1 then (((2 ^ R.tD + (j + 1) - 1) / (j + 1) : ℕ) : ℤ) else 0 := by
    intro j hj
    have hj' := Finset.mem_range.1 hj
    have hjA : j + 1 ≤ 2 ^ Aq := by omega
    simp only [Function.comp_apply, eval]
    rw [FqC.eqW_eq (x := G (o + 5)) (y := ((j + 1 : ℕ) : ℤ)) rfl rfl
      (S.inRq (by rw [S.m_val]; exact absN hm.le hjA))
      (S.inRq (by rw [S.m_val]; exact absN hjA hm.le)), S.m_val]
    simp only [Nat.cast_inj]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl e]
  split_ifs with h
  · rw [Finset.sum_eq_single (mN R q - 1)]
    · rw [ite_eq_left (by omega), show mN R q - 1 + 1 = mN R q by omega]
    · intro j _ hne; rw [ite_eq_right (by omega)]
    · intro hn; exact absurd (Finset.mem_range.2 (by omega)) hn
  · exact Finset.sum_eq_zero fun j _ => ite_eq_right (by omega)

/-- The multiplier word is at most `2^{t_D}`. -/
theorem M_le : (G (o + 15)).natAbs ≤ 2 ^ R.tD := by
  rw [S.M_val]
  split_ifs with h
  · rw [Int.natAbs_natCast]; exact ceil_le _ _ h
  · simp

/-- The words `16, …, 14 + L` are `0`. -/
theorem Z_val {u : ℕ} (h1 : 16 ≤ u) (h2 : u < R.nA) : G (o + u) = 0 := by
  rw [S.atP (by romega), preES, ite_eq_left h2, R.aES_ge h1]
  rfl

/-! #### The prefix counts and the floors -/

theorem huN : ∀ i < R.s, uN i ≤ 1 := fun i hi => (S.hu i hi).2

theorem sel_val {x : ℕ} (hx : x ≤ R.X) : (R.selE pu o x).eval G = ((selN R q uN x : ℕ) : ℤ) := by
  unfold selE selN
  by_cases h1 : x < R.k
  · rw [ite_eq_left h1, ite_eq_left h1]; rfl
  by_cases h2 : x < R.k + R.s
  · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h1, ite_eq_left h2]
    exact (S.hu (x - R.k) (by omega)).1
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h1, ite_eq_right h2]
  have hc := cN_le (R := R) S.huN
  have hm := S.m_bd
  have hX := S.hX
  have hQX := S.QX
  have hr : |G (o + 12) - ((x - (R.k + R.s) + 1 : ℕ) : ℤ)| ≤ 2 ^ (Aq + 2) := by
    rw [S.mc_val, abs_le]
    have h3 : ((x - (R.k + R.s) + 1 : ℕ) : ℤ) ≤ 2 ^ Aq := by
      have : x - (R.k + R.s) + 1 ≤ 2 ^ Aq := by omega
      exact_mod_cast this
    have h4 : ((cN R uN : ℕ) : ℤ) ≤ 2 ^ Aq := by
      have : cN R uN ≤ 2 ^ Aq := by omega
      exact_mod_cast this
    have h5 : ((mN R q : ℕ) : ℤ) < 2 ^ Aq := by exact_mod_cast hm
    have e : (2 : ℤ) ^ (Aq + 2) = 4 * 2 ^ Aq := by ring
    have h6 : (0 : ℤ) ≤ ((x - (R.k + R.s) + 1 : ℕ) : ℤ) := by positivity
    have h7 : (0 : ℤ) ≤ ((cN R uN : ℕ) : ℤ) := by positivity
    have h8 : (0 : ℤ) ≤ ((mN R q : ℕ) : ℤ) := by positivity
    constructor <;> linarith
  rw [FqC.geZ_eq (x := G (o + 12) - ((x - (R.k + R.s) + 1 : ℕ) : ℤ)) rfl (S.inRq hr), S.mc_val]
  by_cases h3 : ((x - (R.k + R.s) + 1 : ℕ) : ℤ) ≤ (mN R q : ℤ) - (cN R uN : ℤ)
  · rw [ite_eq_left (by linarith), ite_eq_left h3]; rfl
  · rw [ite_eq_right (by linarith), ite_eq_right h3]; rfl

theorem C_val : ∀ x ≤ R.X, G (R.pCc o x) = ((CN R q uN x : ℕ) : ℤ)
  | 0, _ => by
    have := S.atB (v := 0) (by romega)
    rw [show R.pCc o 0 = o + R.oB + 0 by romega, this]
    simp [bES, CN, eval]
  | x + 1, hx => by
    have := S.atB (v := 2 * (x + 1)) (by romega)
    rw [show R.pCc o (x + 1) = o + R.oB + 2 * (x + 1) from rfl, this, bES,
      ite_eq_left (by omega), ite_eq_right (by omega), show 2 * (x + 1) / 2 - 1 = x by omega]
    simp only [eval]
    rw [C_val x (by omega), S.sel_val (by omega), CN, CN, Finset.sum_range_succ]
    push_cast; ring

/-- A division by a constant of an expression holding a natural number below `2^{A_q}`. -/
theorem divEN {e : WExp} {N m : ℕ} (he : e.eval G = (N : ℤ)) (hN : N < 2 ^ Aq) (hm : 0 < m)
    (hmA : m ≤ 2 ^ Aq) : (divE e m 0 R.tD).eval G = ((N / m : ℕ) : ℤ) := by
  have ht : m * 2 ^ Aq ≤ 2 ^ R.tD := (Nat.mul_le_mul_right _ hmA).trans S.htD
  rw [eval_divE G e (Q := Aq) hm (by rw [he]; simp) (by rw [he]; simp; exact_mod_cast hN) ht, he]
  push_cast; rfl

theorem QC_lt {x : ℕ} (hx : x ≤ R.X) : R.Q * CN R q uN x < 2 ^ Aq := by
  have h1 := CN_le (R := R) S.huN q x
  have h2 : R.Q * CN R q uN x ≤ R.Q * R.X := Nat.mul_le_mul_left _ (h1.trans hx)
  have hX := S.hX
  have : R.Q * (R.X + 1) = R.Q * R.X + R.Q := by ring
  have hQ : 1 ≤ R.Q := Nat.one_le_two_pow
  omega

/-- **The floor by one product**: `⌊Q C_x M / 2^{t_D}⌋ = ⌊Q C_x / m⌋` for `1 ≤ m` (by
`SLC.WExp.eval_divE` at offset `0`, through `divEN`), else `0`; matches the statement of `RIn.Fg_val` (`FbCirc/RowCirc.lean:635`). -/
theorem Fg_val {x : ℕ} (hx : x ≤ R.X) :
    (R.FgES o x).eval G = if 1 ≤ mN R q then ((R.Q * CN R q uN x / mN R q : ℕ) : ℤ) else 0 := by
  have hmL := R.mN_le S.hcMA' S.hk q
  have hX := S.hX
  have hC := S.C_val x hx
  have e0 : (R.FgES o x).eval G = (R.Q : ℤ) * G (R.pCc o x) * G (o + 15) / 2 ^ R.tD := rfl
  rw [e0, S.M_val]
  split_ifs with h
  · have hd := S.divEN (e := mul (cst (R.Q : ℤ)) (var (R.pCc o x))) (N := R.Q * CN R q uN x)
      (m := mN R q) (by simp only [eval]; rw [hC]; push_cast; rfl) (S.QC_lt hx) h (by omega)
    rw [← hd]
    simp only [divE, eval, Nat.zero_mul, Nat.cast_zero, add_zero, sub_zero]
  · simp

theorem Fb_val {x : ℕ} (hx : x ≤ R.X) :
    (R.FbE o x).eval G = if aN R q + 1 ≤ x then (R.Q : ℤ) else 0 := by
  have hX := S.hX
  have ha : aN R q < 2 ^ Aq := lt_of_lt_of_le (Nat.mod_lt _ S.hk) S.kA
  unfold FbE
  simp only [eval]
  rw [FqC.geZ_eq (x := (x : ℤ) - (G (o + 6) + 1)) rfl (S.inRq (by
      rw [S.a_val, show (x : ℤ) - ((aN R q : ℕ) + 1) = ((x : ℕ) : ℤ) - ((aN R q + 1 : ℕ) : ℤ) by
        push_cast; ring]
      exact absN (by omega) (by omega))), S.a_val]
  generalize aN R q = aa at *
  by_cases h : aa + 1 ≤ x
  · rw [ite_eq_left (by omega), ite_eq_left h]; ring
  · rw [ite_eq_right (by omega), ite_eq_right h]; ring

theorem gd01 : gdN R q m₀ okN = 0 ∨ gdN R q m₀ okN = 1 := by
  unfold gdN; split_ifs <;> simp

/-- **The floors.** -/
theorem F_val {x : ℕ} (hx : x ≤ R.X) : G (R.pFl o x) = ((FN R q m₀ okN uN x : ℕ) : ℤ) := by
  have := S.atB (v := 2 * x + 1) (by romega)
  rw [show R.pFl o x = o + R.oB + (2 * x + 1) by romega, this, bES, ite_eq_right (by omega),
    show (2 * x + 1) / 2 = x by omega]
  simp only [eval]
  rw [S.gd_val, S.Fg_val hx, S.Fb_val hx]
  unfold FN
  rcases S.gd01 with h | h
  · have e1 : (if gdN R q m₀ okN = 1 then R.Q * CN R q uN x / mN R q
        else if aN R q + 1 ≤ x then R.Q else 0) = (if aN R q + 1 ≤ x then R.Q else 0) := by
      rw [ite_eq_right (by omega)]
    rw [e1, h]
    split_ifs <;> simp
  · have h1 : 1 ≤ mN R q := by
      unfold gdN at h; split_ifs at h with hh
      · exact hh.2.1
    have e1 : (if gdN R q m₀ okN = 1 then R.Q * CN R q uN x / mN R q
        else if aN R q + 1 ≤ x then R.Q else 0) = R.Q * CN R q uN x / mN R q := ite_eq_left h
    rw [e1, h, ite_eq_left h1]
    simp

theorem FN_le {x : ℕ} (hx : x ≤ R.X) : FN R q m₀ okN uN x ≤ R.Q * R.X := by
  have hk := S.hk
  unfold FN
  split_ifs with h1 h2
  · calc R.Q * CN R q uN x / mN R q ≤ R.Q * CN R q uN x := Nat.div_le_self _ _
      _ ≤ R.Q * R.X := Nat.mul_le_mul_left _ ((CN_le (R := R) S.huN q x).trans hx)
  · exact Nat.le_mul_of_pos_right _ (by simp only [RPar.X]; omega)
  · exact Nat.zero_le _

/-! #### The interval tests and the two labels -/

theorem off_lt : offN R q < R.Q := Nat.mod_lt _ (Nat.two_pow_pos _)

theorem QX_A : R.Q * R.X ≤ 2 ^ Aq := by
  have hX := S.hX
  have : R.Q * (R.X + 1) = R.Q * R.X + R.Q := by ring
  omega

theorem e_val {x : ℕ} (hx : x < R.X) :
    G (R.pEs o x) = if FN R q m₀ okN uN x ≤ offN R q ∧ offN R q < FN R q m₀ okN uN (x + 1)
      then 1 else 0 := by
  have h1 := S.FN_le hx.le
  have h2 := S.FN_le (x := x + 1) (by omega)
  have hQX := S.QX_A
  have hoff := S.off_lt
  have hQA : R.Q ≤ 2 ^ Aq := le_trans (Nat.le_mul_of_pos_right _ (by simp only [RPar.X]; have := S.hk; omega)) hQX
  have := S.atC (v := 2 * x) (by romega)
  rw [show R.pEs o x = o + R.oC + 2 * x from rfl, this, cE, ite_eq_left (by omega),
    show 2 * x / 2 = x by omega]
  simp only [eval]
  rw [FqC.geZ_eq (x := G (o + 9) - G (R.pFl o x)) rfl (S.inRq (by
      rw [S.off_val, S.F_val hx.le]; exact absN (by omega) (by omega))),
    FqC.geZ_eq (x := G (R.pFl o (x + 1)) - G (o + 9) - 1) rfl (S.inRq (by
      rw [S.off_val, S.F_val (by omega), abs_le]
      have hf : ((FN R q m₀ okN uN (x + 1) : ℕ) : ℤ) ≤ 2 ^ Aq := by exact_mod_cast (h2.trans hQX)
      have ho : ((offN R q : ℕ) : ℤ) < 2 ^ Aq := by exact_mod_cast (lt_of_lt_of_le hoff hQA)
      have e : (2 : ℤ) ^ (Aq + 2) = 4 * 2 ^ Aq := by ring
      have h0 : (0 : ℤ) ≤ ((FN R q m₀ okN uN (x + 1) : ℕ) : ℤ) := by positivity
      have h0' : (0 : ℤ) ≤ ((offN R q : ℕ) : ℤ) := by positivity
      constructor <;> linarith)),
    S.off_val, S.F_val hx.le, S.F_val (by omega)]
  generalize FN R q m₀ okN uN x = a at *
  generalize FN R q m₀ okN uN (x + 1) = c at *
  generalize offN R q = t at *
  by_cases h3 : a ≤ t
  · by_cases h4 : t < c
    · rw [ite_eq_left (show (0 : ℤ) ≤ (t : ℤ) - (a : ℤ) by omega),
        ite_eq_left (show (0 : ℤ) ≤ (c : ℤ) - (t : ℤ) - 1 by omega), ite_eq_left ⟨h3, h4⟩]; ring
    · rw [ite_eq_left (show (0 : ℤ) ≤ (t : ℤ) - (a : ℤ) by omega),
        ite_eq_right (show ¬ (0 : ℤ) ≤ (c : ℤ) - (t : ℤ) - 1 by omega),
        ite_eq_right (show ¬ (a ≤ t ∧ t < c) by tauto)]; ring
  · rw [ite_eq_right (show ¬ (0 : ℤ) ≤ (t : ℤ) - (a : ℤ) by omega),
      ite_eq_right (show ¬ (a ≤ t ∧ t < c) by tauto)]; ring

theorem x2_lt : x2N R q < R.X := by
  unfold x2N; split_ifs with h
  · have := S.hk; simp only [RPar.X] at *; omega
  · have := S.hk; simp only [RPar.X]; omega

theorem d_val {x : ℕ} (hx : x < R.X) : G (R.pDs o x) = if x2N R q = x then 1 else 0 := by
  have h2 := S.x2_lt
  have hX := S.hX
  have hQX := S.QX
  have := S.atC (v := 2 * x + 1) (by romega)
  rw [show R.pDs o x = o + R.oC + (2 * x + 1) by romega, this, cE, ite_eq_right (by omega),
    show (2 * x + 1) / 2 = x by omega]
  rw [FqC.eqW_eq (x := G (o + 14)) (y := ((x : ℕ) : ℤ)) rfl rfl
    (S.inRq (by rw [S.x2_val]; exact absN (by omega) (by omega)))
    (S.inRq (by rw [S.x2_val]; exact absN (by omega) (by omega))), S.x2_val]
  simp only [Nat.cast_inj]

/-- A sum over the labels selected by indicators. -/
theorem sum_sel {f : ℕ → ℤ} {g : ℕ → ℤ} {x₁ : ℕ} (hx₁ : x₁ < R.X)
    (hf : ∀ x < R.X, f x = if x = x₁ then 1 else 0) :
    ∑ x ∈ Finset.range R.X, f x * g x = g x₁ := by
  rw [Finset.sum_eq_single x₁]
  · rw [hf x₁ hx₁, ite_eq_left rfl, one_mul]
  · intro x hx hne; rw [hf x (Finset.mem_range.1 hx), ite_eq_right hne, zero_mul]
  · intro h; exact absurd (Finset.mem_range.2 hx₁) h

theorem dsum {g : ℕ → WExp} (pp : ℕ → ℕ) :
    (sumE ((List.range R.X).map fun x => mul (var (pp x)) (g x))).eval G =
      ∑ x ∈ Finset.range R.X, G (pp x) * (g x).eval G := by
  rw [eval_sumE, List.map_map, SelC.listSum_range]
  rfl

/-- **The first label**: the label whose interval holds the offset, its left end and right end. -/
theorem agg1 {x₁ : ℕ} (hx₁ : x₁ < R.X)
    (hsel : ∀ x < R.X, (FN R q m₀ okN uN x ≤ offN R q ∧ offN R q < FN R q m₀ okN uN (x + 1)) ↔
      x = x₁) :
    G (o + R.oD + 0) = (x₁ : ℤ) ∧ G (o + R.oD + 1) = (FN R q m₀ okN uN x₁ : ℤ) ∧
      G (o + R.oD + 2) = (FN R q m₀ okN uN (x₁ + 1) : ℤ) := by
  have he : ∀ x < R.X, G (R.pEs o x) = if x = x₁ then 1 else 0 := fun x hx => by
    rw [S.e_val hx]
    by_cases h : x = x₁
    · rw [ite_eq_left ((hsel x hx).2 h), ite_eq_left h]
    · rw [ite_eq_right (fun h' => h ((hsel x hx).1 h')), ite_eq_right h]
  refine ⟨?_, ?_, ?_⟩
  · rw [S.atD (by norm_num), dE, ite_eq_left rfl, S.dsum]
    exact S.sum_sel (g := fun x => (cst (x : ℤ)).eval G) hx₁ he
  · rw [S.atD (by norm_num), dE, ite_eq_right (by norm_num), ite_eq_left rfl, S.dsum]
    rw [S.sum_sel (g := fun x => (var (R.pFl o x)).eval G) hx₁ he]
    exact S.F_val hx₁.le
  · rw [S.atD (by norm_num), dE, ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_left rfl, S.dsum]
    rw [S.sum_sel (g := fun x => (var (R.pFl o (x + 1))).eval G) hx₁ he]
    exact S.F_val (by omega)

/-- **The second label**: the label of the label word, its left end and right end. -/
theorem agg2 :
    G (o + R.oD + 4) = (FN R q m₀ okN uN (x2N R q) : ℤ) ∧
      G (o + R.oD + 5) = (FN R q m₀ okN uN (x2N R q + 1) : ℤ) := by
  have hx2 := S.x2_lt
  have hd : ∀ x < R.X, G (R.pDs o x) = if x = x2N R q then 1 else 0 := fun x hx => by
    rw [S.d_val hx]
    by_cases h : x = x2N R q
    · rw [ite_eq_left h.symm, ite_eq_left h]
    · rw [ite_eq_right (fun h' => h h'.symm), ite_eq_right h]
  refine ⟨?_, ?_⟩
  · rw [S.atD (by norm_num), dE, ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_right (by norm_num),
      ite_eq_right (by norm_num), ite_eq_left rfl, S.dsum]
    rw [S.sum_sel (g := fun x => (var (R.pFl o x)).eval G) hx2 hd]
    exact S.F_val hx2.le
  · rw [S.atD (by norm_num), dE, ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_right (by norm_num),
      ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_left rfl, S.dsum]
    rw [S.sum_sel (g := fun x => (var (R.pFl o (x + 1))).eval G) hx2 hd]
    exact S.F_val (by omega)

theorem len1_val : G (o + R.oD + 3) = G (o + R.oD + 2) - G (o + R.oD + 1) := by
  rw [S.atD (by norm_num), dE, ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_right (by norm_num),
    ite_eq_left rfl]
  rfl

theorem len2_val : G (o + R.oD + 6) = G (o + R.oD + 5) - G (o + R.oD + 4) := by
  rw [S.atD (by norm_num), dE]
  simp only [show (6 : ℕ) ≠ 0 by norm_num, show (6 : ℕ) ≠ 1 by norm_num, show (6 : ℕ) ≠ 2 by norm_num,
    show (6 : ℕ) ≠ 3 by norm_num, show (6 : ℕ) ≠ 4 by norm_num, show (6 : ℕ) ≠ 5 by norm_num,
    ite_false, ite_true]
  rfl

theorem rec1_val :
    G (o + R.oD + 7) = (R.B : ℤ) * (G (o + R.oD + 3) + ((R.Q + 1 : ℕ) : ℤ) * G (o + R.oD + 1)) := by
  rw [S.atD (by norm_num), dE]
  simp only [show (7 : ℕ) ≠ 0 by norm_num, show (7 : ℕ) ≠ 1 by norm_num, show (7 : ℕ) ≠ 2 by norm_num,
    show (7 : ℕ) ≠ 3 by norm_num, show (7 : ℕ) ≠ 4 by norm_num, show (7 : ℕ) ≠ 5 by norm_num,
    show (7 : ℕ) ≠ 6 by norm_num, ite_false, ite_true]
  rfl

theorem rec2_val :
    G (o + R.oD + 8) = (R.B : ℤ) * (G (o + R.oD + 6) + ((R.Q + 1 : ℕ) : ℤ) * G (o + R.oD + 4)) := by
  rw [S.atD (by norm_num), dE]
  simp only [show (8 : ℕ) ≠ 0 by norm_num, show (8 : ℕ) ≠ 1 by norm_num, show (8 : ℕ) ≠ 2 by norm_num,
    show (8 : ℕ) ≠ 3 by norm_num, show (8 : ℕ) ≠ 4 by norm_num, show (8 : ℕ) ≠ 5 by norm_num,
    show (8 : ℕ) ≠ 6 by norm_num, show (8 : ℕ) ≠ 7 by norm_num, ite_false]
  rfl

/-! #### The gate fields and the parities -/

theorem fixG1 : IsFix (GtC.Gate R.W R.qQ R.bF (o + R.oD + 3) (R.oG1 o)) G (R.oG1 o) := by
  have := S.fix.left.left.right
  simp only [List.length_ofFn] at this
  exact IsFix.congr_t this (by romega)

theorem fixG2 : IsFix (GtC.Gate R.W R.qQ R.bF (o + R.oD + 6) (R.oG2 o)) G (R.oG2 o) := by
  have := S.fix.left.right
  simp only [List.length_append, List.length_ofFn, GtC.Gate_length] at this
  exact IsFix.congr_t this (by romega)


theorem gIn1 {d : ℕ} (hd : G (o + R.oD + 3) = (d : ℤ)) (hdQ : d ≤ 2 ^ R.qQ) :
    GtC.GIn R.W R.qQ R.bF (o + R.oD + 3) (R.oG1 o) G d :=
  ⟨S.fixG1, hd, hdQ, S.hbF, S.hWg⟩

theorem gIn2 {d : ℕ} (hd : G (o + R.oD + 6) = (d : ℤ)) (hdQ : d ≤ 2 ^ R.qQ) :
    GtC.GIn R.W R.qQ R.bF (o + R.oD + 6) (R.oG2 o) G d :=
  ⟨S.fixG2, hd, hdQ, S.hbF, S.hWg⟩

export _root_.LinearQuerySynthesis.RwC.RPar.RIn (bitDot_val')


end RInS

end RPar

end RwC

end LinearQuerySynthesis

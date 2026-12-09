import LinearQuerySynthesis.FbCirc.TermCirc

/-! # The values of the prefix of the terminal block -/

set_option linter.unusedSectionVars false

namespace LinearQuerySynthesis

namespace TmC

open SLC SLC.WExp Exec FbC

namespace TPar

variable (T : TPar)

/-- **The inputs of the prefix of the terminal block** (`TmC.TPar.TIn` for the prefix
`List.ofFn (T.preE pr msrc o)` alone: its fixed point, without the conditions of the angle,
gate and parity blocks). -/
structure PIn (pr : ℕ) (msrc : ℕ → WExp) (o : ℕ) (G : ℕ → ℤ) (r : ℕ)
    (Xn Yn : ℕ → ℕ → ℤ) : Prop where
  fix : IsFix (List.ofFn fun u : Fin T.nPre => T.preE pr msrc o u) G o
  hr : G pr = (r : ℤ)
  hrA : r < 2 ^ T.A
  hcR : 0 < T.cR0
  hcRA : T.cR0 ≤ 2 ^ T.A
  hcT : 0 < T.cTW
  hcTA : T.cTW ≤ 2 ^ T.A
  hdA : T.d ≤ 2 ^ T.A
  hd : 1 ≤ T.d
  hX : ∀ i c, i < T.d → c < T.d → (msrc (2 * (i * T.d + c))).eval G = Xn i c
  hY : ∀ i c, i < T.d → c < T.d → (msrc (2 * (i * T.d + c) + 1)).eval G = Yn i c
  hXb : ∀ i c, i < T.d → c < T.d → (Xn i c).natAbs ≤ 2 ^ (T.E + 1)
  hYb : ∀ i c, i < T.d → c < T.d → (Yn i c).natAbs ≤ 2 ^ (T.E + 1)
  hS : T.FF Xn Yn r T.d ≤ 2 ^ T.qQ
  hWa : T.A + T.qQ + 4 < T.W - 1
  hmask : ∀ m < T.K₁ + T.K₂ + T.Kh + T.bF, 0 ≤ G m ∧ G m ≤ 1
  hmC : ∀ j < 2 * (T.d * T.d), (msrc j).CBd (fun u => (G u).natAbs) (T.E + 1)
  hmS : ∀ j, (msrc j).size ≤ 1
  hWc : 41 * T.V0 + T.d + T.K₁ + T.K₂ + T.Kh + T.bF + 10 < T.W - 1


/-- The package's inputs of the whole terminal block give the inputs of its prefix. -/
theorem TIn.toPIn {T : TPar} {pr p1 p2 : ℕ} {msrc : ℕ → WExp} {o : ℕ} {G : ℕ → ℤ} {r : ℕ}
    {Xn Yn : ℕ → ℕ → ℤ} (S : T.TIn pr p1 p2 msrc o G r Xn Yn) : T.PIn pr msrc o G r Xn Yn where
  fix := S.fixPre
  hr := S.hr
  hrA := S.hrA
  hcR := S.hcR
  hcRA := S.hcRA
  hcT := S.hcT
  hcTA := S.hcTA
  hdA := S.hdA
  hd := S.hd
  hX := S.hX
  hY := S.hY
  hXb := S.hXb
  hYb := S.hYb
  hS := S.hS
  hWa := S.hWa
  hmask := S.hmask
  hmC := S.hmC
  hmS := S.hmS
  hWc := S.hWc

namespace PIn

variable {T} {pr : ℕ} {msrc : ℕ → WExp} {o : ℕ} {G : ℕ → ℤ} {r : ℕ} {Xn Yn : ℕ → ℕ → ℤ}
  (S : T.PIn pr msrc o G r Xn Yn)
include S

theorem fixPre : IsFix (List.ofFn fun u : Fin T.nPre => T.preE pr msrc o u) G o :=
  S.fix

theorem atP {u v : ℕ} (hu : u < T.nPre) (hv : v = o + u) : G v = (T.preE pr msrc o u).eval G := by
  subst hv; exact S.fixPre.ofFn ⟨u, hu⟩

theorem inR {x : ℤ} (h : x.natAbs ≤ 2 ^ (T.A + 2) + 2 ^ (T.qQ + 2)) : InRange T.W x := by
  have hW := S.hWa
  have h1 : 2 ^ (T.A + 2) ≤ 2 ^ (T.W - 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : 2 ^ (T.qQ + 2) ≤ 2 ^ (T.W - 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have e : 2 ^ (T.W - 1) = 4 * 2 ^ (T.W - 3) := by
    rw [show T.W - 1 = T.W - 3 + 2 by omega, pow_add]; ring
  have h3 : (x.natAbs : ℤ) < 2 ^ (T.W - 1) := by
    have : x.natAbs < 2 ^ (T.W - 1) := by
      have := Nat.one_le_two_pow (n := T.W - 3)
      omega
    exact_mod_cast this
  rw [Int.natCast_natAbs] at h3
  constructor
  · have := neg_abs_le x; linarith
  · exact lt_of_le_of_lt (le_abs_self x) h3

theorem nab (a b : ℤ) : (a - b).natAbs ≤ a.natAbs + b.natAbs := Int.natAbs_sub_le a b

theorem inRb {x : ℤ} (h1 : -((2 ^ (T.A + 2) + 2 ^ (T.qQ + 2) : ℕ) : ℤ) ≤ x)
    (h2 : x ≤ ((2 ^ (T.A + 2) + 2 ^ (T.qQ + 2) : ℕ) : ℤ)) : InRange T.W x :=
  S.inR (by omega)

theorem bA : ((2 ^ T.A : ℕ) : ℤ) ≤ ((2 ^ (T.A + 2) + 2 ^ (T.qQ + 2) : ℕ) : ℤ) := by
  exact_mod_cast (Nat.pow_le_pow_right (by norm_num) (by omega)).trans (Nat.le_add_right _ _)

theorem pA : 2 ^ T.A + 1 + 2 ^ T.A ≤ 2 ^ (T.A + 2) := by
  rw [pow_add]; have := Nat.one_le_two_pow (n := T.A); omega

theorem divE_nat {u N m : ℕ} (hG : G u = (N : ℤ)) (hN : N < 2 ^ T.A) (hm : 0 < m)
    (hmA : m ≤ 2 ^ T.A) : (divE (var u) m 0 T.tD).eval G = ((N / m : ℕ) : ℤ) := by
  have ht : m * 2 ^ T.A ≤ 2 ^ T.tD := by
    have : 2 ^ T.tD = 2 ^ T.A * 2 ^ T.A * 4 := by
      rw [show T.tD = T.A + T.A + 2 by unfold tD; ring, pow_add, pow_add]; norm_num
    rw [this]
    calc m * 2 ^ T.A ≤ 2 ^ T.A * 2 ^ T.A := Nat.mul_le_mul_right _ hmA
      _ ≤ _ := Nat.le_mul_of_pos_right _ (by norm_num)
  rw [eval_divE G (var u) (Q := T.A) hm (by simp [eval, hG]) (by simp [eval, hG]; exact_mod_cast hN) ht]
  simp only [eval, hG]
  push_cast; rfl

/-! #### The decoding -/

theorem q0_val : G o = ((r / T.cR0 : ℕ) : ℤ) := by
  rw [S.atP (u := 0) (by tomega) (by ring), preE, ite_eq_left (by tomega), segA, ite_eq_left rfl]
  exact S.divE_nat S.hr S.hrA S.hcR S.hcRA

theorem v_val : G (o + 1) = (T.vOf r : ℤ) := by
  rw [S.atP (u := 1) (by tomega) rfl, preE, ite_eq_left (by tomega), segA, ite_eq_right (by tomega),
    ite_eq_left rfl]
  simp only [eval, S.hr, S.q0_val]
  rw [Prm.sub_mul_div]; rfl

theorem vOf_lt : T.vOf r < 2 ^ T.A := (Nat.mod_le _ _).trans_lt S.hrA

theorem c_val : G (o + 2) = (T.cOf r : ℤ) := by
  rw [S.atP (u := 2) (by tomega) rfl, preE, ite_eq_left (by tomega), segA, ite_eq_right (by tomega),
    ite_eq_right (by tomega), ite_eq_left rfl]
  exact S.divE_nat S.v_val S.vOf_lt S.hcT S.hcTA

theorem cOf_le : T.cOf r ≤ 2 ^ T.A := (Nat.div_le_self _ _).trans S.vOf_lt.le

theorem sc_val : G (o + 3) = (T.scOf r : ℤ) := by
  rw [S.atP (u := 3) (by tomega) rfl, preE, ite_eq_left (by tomega), segA, ite_eq_right (by tomega),
    ite_eq_right (by tomega), ite_eq_right (by tomega), ite_eq_left rfl]
  simp only [eval, S.v_val]
  rw [Prm.cast_div_pow, show ((2 : ℤ) ^ T.eSc) = ((2 ^ T.eSc : ℕ) : ℤ) by push_cast; rfl,
    Prm.sub_mul_div]; rfl

theorem t_val : G (o + 4) = (T.tOf r : ℤ) := by
  rw [S.atP (u := 4) (by tomega) rfl, preE, ite_eq_left (by tomega), segA, ite_eq_right (by tomega),
    ite_eq_right (by tomega), ite_eq_right (by tomega), ite_eq_right (by tomega), ite_eq_left rfl]
  simp only [eval, S.sc_val]
  rw [Prm.cast_div_pow, show ((2 : ℤ) ^ T.qQ) = ((2 ^ T.qQ : ℕ) : ℤ) by push_cast; rfl,
    Prm.sub_mul_div]; rfl

theorem tOf_lt : T.tOf r < 2 ^ T.qQ := Nat.mod_lt _ (by positivity)

theorem lb_val : G (o + 5) = (T.lbOf r : ℤ) := by
  rw [S.atP (u := 5) (by tomega) rfl, preE, ite_eq_left (by tomega), segA, ite_eq_right (by tomega),
    ite_eq_right (by tomega), ite_eq_right (by tomega), ite_eq_right (by tomega), ite_eq_right (by tomega), ite_eq_left rfl]
  simp only [eval, S.sc_val]
  rw [Prm.cast_div_pow]; rfl

theorem lbOf_le : T.lbOf r ≤ 2 ^ T.A :=
  (Nat.div_le_self _ _).trans ((Nat.mod_le _ _).trans S.vOf_lt.le)

theorem cv_val : G (o + 6) = if T.cOf r < T.d then 1 else 0 := by
  rw [S.atP (u := 6) (by tomega) rfl, preE, ite_eq_left (by tomega), segA, ite_eq_right (by tomega),
    ite_eq_right (by tomega), ite_eq_right (by tomega), ite_eq_right (by tomega), ite_eq_right (by tomega), ite_eq_right (by tomega)]
  have hev : (sub (cst ((T.d : ℤ) - 1)) (var (o + 2))).eval G = (T.d : ℤ) - 1 - T.cOf r := by
    simp only [eval, S.c_val]
  have hR : InRange T.W ((sub (cst ((T.d : ℤ) - 1)) (var (o + 2))).eval G) := by
    rw [hev]
    have h1 : ((T.cOf r : ℕ) : ℤ) ≤ ((2 ^ T.A : ℕ) : ℤ) := by exact_mod_cast S.cOf_le
    have h2 : ((T.d : ℕ) : ℤ) ≤ ((2 ^ T.A : ℕ) : ℤ) := by exact_mod_cast S.hdA
    have h3 := S.bA
    have h4 : (1 : ℤ) ≤ T.d := by exact_mod_cast S.hd
    exact S.inRb (by omega) (by omega)
  by_cases hc : T.cOf r < T.d
  · rw [ite_eq_left hc, AngC.geZ_one hR (by rw [hev]; omega)]
  · rw [ite_eq_right hc, AngC.geZ_zero hR (by rw [hev]; omega)]

/-! #### The selected column and its masses -/

theorem eqv {x y : WExp} {a b : ℤ} (ha : x.eval G = a) (hb : y.eval G = b)
    (h : (a - b).natAbs ≤ 2 ^ (T.A + 2) + 2 ^ (T.qQ + 2)) :
    (Prm.eqW T.W x y).eval G = if a = b then 1 else 0 := by
  rw [Prm.eval_eqW (by rw [ha, hb]; exact S.inR h) (by rw [ha, hb]; apply S.inR; omega), ha, hb]

theorem eq_val {c : ℕ} (hc : c < T.d) : G (o + 7 + c) = if c = T.cOf r then 1 else 0 := by
  rw [S.atP (u := 7 + c) (by tomega) (by ring), preE, ite_eq_right (by tomega), ite_eq_left (by tomega)]
  have h1 : ((T.cOf r : ℕ) : ℤ) ≤ ((2 ^ T.A : ℕ) : ℤ) := by exact_mod_cast S.cOf_le
  have h2 : ((T.d : ℕ) : ℤ) ≤ ((2 ^ T.A : ℕ) : ℤ) := by exact_mod_cast S.hdA
  have h3 := S.bA
  have hc' : (((7 + c - 7 : ℕ) : ℤ)) < T.d := by
    rw [show 7 + c - 7 = c by omega]; exact_mod_cast hc
  rw [Prm.eval_eqW (by simp only [eval]; rw [S.c_val]; exact S.inRb (by omega) (by omega))
    (by simp only [eval]; rw [S.c_val]; exact S.inRb (by omega) (by omega))]
  simp only [eval, S.c_val, show 7 + c - 7 = c by omega, Nat.cast_inj]

theorem xs_val {i q : ℕ} (hi : i < T.d) (hq : q < 2) :
    G (o + T.oC + (2 * i + q)) = T.xsel (if q = 0 then Xn else Yn) r i := by
  rw [S.atP (u := T.oC + (2 * i + q)) (by tomega) (by ring), preE, ite_eq_right (by tomega),
    ite_eq_right (by tomega), ite_eq_left (by tomega), show T.oC + (2 * i + q) - T.oC = 2 * i + q by omega,
    xsE, eval_sumE, List.map_map, SelC.listSum_range]
  have hdiv : (2 * i + q) / 2 = i := by omega
  have hmod : (2 * i + q) % 2 = q := by omega
  simp only [hdiv, hmod, Function.comp, eval]
  have e : ∀ c ∈ Finset.range T.d, G (o + 7 + c) * (msrc (2 * (i * T.d + c) + q)).eval G =
      if c = T.cOf r then (if q = 0 then Xn else Yn) i c else 0 := by
    intro c hc
    have hc' := Finset.mem_range.1 hc
    rw [S.eq_val hc']
    have hv : (msrc (2 * (i * T.d + c) + q)).eval G = (if q = 0 then Xn else Yn) i c := by
      rcases (show q = 0 ∨ q = 1 by omega) with h | h
      · subst h; simpa using S.hX i c hi hc'
      · subst h; simpa using S.hY i c hi hc'
    rw [hv]; split_ifs <;> simp
  rw [Finset.sum_congr rfl e, Finset.sum_ite_eq' (Finset.range T.d) (T.cOf r)]
  unfold xsel
  simp only [Finset.mem_range]

theorem x_val {i : ℕ} (hi : i < T.d) : G (o + T.oC + 2 * i) = T.xsel Xn r i := by
  have := S.xs_val (q := 0) hi (by norm_num)
  simpa using this

theorem y_val {i : ℕ} (hi : i < T.d) : G (o + T.oC + 2 * i + 1) = T.xsel Yn r i := by
  have := S.xs_val (q := 1) hi (by norm_num)
  simpa [Nat.add_assoc] using this

theorem n_val {i : ℕ} (hi : i < T.d) :
    G (o + T.oD + i) = T.xsel Xn r i ^ 2 + T.xsel Yn r i ^ 2 := by
  rw [S.atP (u := T.oD + i) (by tomega) (by ring), preE, ite_eq_right (by tomega), ite_eq_right (by tomega),
    ite_eq_right (by tomega), ite_eq_left (by tomega), show T.oD + i - T.oD = i by omega, nE]
  simp only [eval]
  rw [S.x_val hi, S.y_val hi]
  ring

theorem p_val {k : ℕ} (hk : k ≤ T.d) : G (o + T.oP + k) = T.PN Xn Yn r k := by
  rw [S.atP (u := T.oP + k) (by tomega) (by ring), preE, ite_eq_right (by tomega), ite_eq_right (by tomega),
    ite_eq_right (by tomega), ite_eq_right (by tomega), ite_eq_left (by tomega), show T.oP + k - T.oP = k by omega,
    eval_sumE, List.map_map, SelC.listSum_range]
  unfold PN
  refine Finset.sum_congr rfl fun i hi => ?_
  have := Finset.mem_range.1 hi
  simp only [Function.comp, eval]
  rw [S.n_val (by tomega)]

/-! #### The floors and the first word -/

theorem PNn_le_S (k : ℕ) (hk : k ≤ T.d) : T.FF Xn Yn r k ≤ 2 ^ T.qQ :=
  (T.FF_mono Xn Yn r hk).trans S.hS

theorem f_val {k : ℕ} (hk : k ≤ T.d) : G (o + T.oF + k) = (T.FF Xn Yn r k : ℤ) := by
  rw [S.atP (u := T.oF + k) (by tomega) (by ring), preE, ite_eq_right (by tomega), ite_eq_right (by tomega),
    ite_eq_right (by tomega), ite_eq_right (by tomega), ite_eq_right (by tomega), ite_eq_left (by tomega),
    show T.oF + k - T.oF = k by omega, T.FF_eq Xn Yn r hk]
  unfold shE
  have hP : G (o + T.oP + k) = ((T.PNn Xn Yn r k : ℕ) : ℤ) := by rw [S.p_val hk, T.PN_eq]
  split_ifs with h
  · simp only [eval, hP]
    have e : T.PNn Xn Yn r k * 2 ^ T.qQ / 2 ^ (2 * T.E + 2) =
        T.PNn Xn Yn r k * 2 ^ (T.qQ - (2 * T.E + 2)) := by
      rw [show 2 ^ T.qQ = 2 ^ (T.qQ - (2 * T.E + 2)) * 2 ^ (2 * T.E + 2) by
        rw [← pow_add]; congr 1; omega, ← Nat.mul_assoc,
        Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
    rw [e]; push_cast; ring
  · simp only [eval, hP]
    rw [Prm.cast_div_pow]
    congr 1
    rw [show 2 ^ (2 * T.E + 2) = 2 ^ T.qQ * 2 ^ (2 * T.E + 2 - T.qQ) by
      rw [← pow_add]; congr 1; omega, Nat.mul_comm (2 ^ T.qQ),
      Nat.mul_div_mul_right _ _ (Nat.two_pow_pos _)]

theorem fn_val {k : ℕ} (hk : k ≤ T.d) : (T.fNext o k).eval G = (T.FN Xn Yn r k : ℤ) := by
  have _ := hk  -- not needed by this proof; kept in the statement
  unfold fNext FN
  split_ifs with h
  · simp only [eval]; rw [show o + T.oF + k + 1 = o + T.oF + (k + 1) by ring, S.f_val (by omega)]
  · rfl

theorem bQ : ((2 ^ T.qQ : ℕ) : ℤ) + 1 ≤ ((2 ^ (T.A + 2) + 2 ^ (T.qQ + 2) : ℕ) : ℤ) := by
  have : 2 ^ T.qQ + 1 ≤ 2 ^ (T.A + 2) + 2 ^ (T.qQ + 2) := by
    have e : 2 ^ (T.qQ + 2) = 4 * 2 ^ T.qQ := by rw [pow_add]; ring
    have := Nat.one_le_two_pow (n := T.A + 2); omega
  exact_mod_cast this

/-- **The indicators of the first word.** -/
theorem e_val {k : ℕ} (hk : k ≤ T.d) :
    G (o + T.oE + k) = if T.FF Xn Yn r k ≤ T.tOf r ∧ T.tOf r < T.FN Xn Yn r k then 1 else 0 := by
  rw [S.atP (u := T.oE + k) (by tomega) (by ring), preE, ite_eq_right (by tomega), ite_eq_right (by tomega),
    ite_eq_right (by tomega), ite_eq_right (by tomega), ite_eq_right (by tomega), ite_eq_right (by tomega),
    ite_eq_left (by tomega), show T.oE + k - T.oE = k by omega]
  have ht := S.tOf_lt
  have hb := S.bQ
  have hFk := S.PNn_le_S k hk
  have htc : ((T.tOf r : ℕ) : ℤ) < ((2 ^ T.qQ : ℕ) : ℤ) := by exact_mod_cast ht
  have hFc : ((T.FF Xn Yn r k : ℕ) : ℤ) ≤ ((2 ^ T.qQ : ℕ) : ℤ) := by exact_mod_cast hFk
  have hev1 : (sub (var (o + 4)) (var (o + T.oF + k))).eval G =
      (T.tOf r : ℤ) - T.FF Xn Yn r k := by simp only [eval, S.t_val, S.f_val hk]
  have hR1 : InRange T.W ((sub (var (o + 4)) (var (o + T.oF + k))).eval G) := by
    rw [hev1]; exact S.inRb (by omega) (by omega)
  unfold eE
  by_cases hkd : k < T.d
  · rw [ite_eq_left hkd]
    have hFk1 := S.PNn_le_S (k + 1) (by omega)
    have hFc1 : ((T.FF Xn Yn r (k + 1) : ℕ) : ℤ) ≤ ((2 ^ T.qQ : ℕ) : ℤ) := by exact_mod_cast hFk1
    have hev2 : (sub (sub (var (o + T.oF + k + 1)) (cst 1)) (var (o + 4))).eval G =
        (T.FF Xn Yn r (k + 1) : ℤ) - 1 - T.tOf r := by
      simp only [eval, S.t_val]
      rw [show o + T.oF + k + 1 = o + T.oF + (k + 1) by ring, S.f_val (by omega)]
    have hR2 : InRange T.W ((sub (sub (var (o + T.oF + k + 1)) (cst 1)) (var (o + 4))).eval G) := by
      rw [hev2]; exact S.inRb (by omega) (by omega)
    have hFN : T.FN Xn Yn r k = T.FF Xn Yn r (k + 1) := by unfold FN; rw [ite_eq_left hkd]
    rw [hFN]
    simp only [eval]
    rw [eval_geZ G _ hR1, eval_geZ G _ hR2, hev1, hev2]
    by_cases c1 : T.FF Xn Yn r k ≤ T.tOf r
    · by_cases c2 : T.tOf r < T.FF Xn Yn r (k + 1)
      · rw [ite_eq_left (show (0 : ℤ) ≤ (T.tOf r : ℤ) - T.FF Xn Yn r k by omega),
          ite_eq_left (show (0 : ℤ) ≤ (T.FF Xn Yn r (k + 1) : ℤ) - 1 - T.tOf r by omega),
          ite_eq_left ⟨c1, c2⟩]; norm_num
      · rw [ite_eq_left (show (0 : ℤ) ≤ (T.tOf r : ℤ) - T.FF Xn Yn r k by omega),
          ite_eq_right (show ¬ ((0 : ℤ) ≤ (T.FF Xn Yn r (k + 1) : ℤ) - 1 - T.tOf r) by omega),
          mul_zero, ite_eq_right (show ¬ (T.FF Xn Yn r k ≤ T.tOf r ∧ T.tOf r < T.FF Xn Yn r (k + 1)) by tauto)]
    · rw [ite_eq_right (show ¬ ((0 : ℤ) ≤ (T.tOf r : ℤ) - T.FF Xn Yn r k) by omega), zero_mul,
        ite_eq_right (show ¬ (T.FF Xn Yn r k ≤ T.tOf r ∧ T.tOf r < T.FF Xn Yn r (k + 1)) by tauto)]
  · rw [ite_eq_right hkd]
    have hkd' : k = T.d := by omega
    subst hkd'
    have hFN : T.FN Xn Yn r T.d = 2 ^ T.qQ := by unfold FN; rw [ite_eq_right (lt_irrefl _)]
    rw [hFN, eval_geZ G _ hR1, hev1]
    by_cases c1 : T.FF Xn Yn r T.d ≤ T.tOf r
    · rw [ite_eq_left (show (0 : ℤ) ≤ (T.tOf r : ℤ) - T.FF Xn Yn r T.d by omega), ite_eq_left ⟨c1, ht⟩]
    · rw [ite_eq_right (show ¬ ((0 : ℤ) ≤ (T.tOf r : ℤ) - T.FF Xn Yn r T.d) by omega),
        ite_eq_right (show ¬ (T.FF Xn Yn r T.d ≤ T.tOf r ∧ T.tOf r < 2 ^ T.qQ) by tauto)]

theorem e_val' {k : ℕ} (hk : k ≤ T.d) :
    G (o + T.oE + k) = if k = T.k1 Xn Yn r then 1 else 0 := by
  rw [S.e_val hk]
  obtain ⟨h0, h1, h2⟩ := T.k1_spec Xn Yn r S.tOf_lt
  by_cases hc : T.FF Xn Yn r k ≤ T.tOf r ∧ T.tOf r < T.FN Xn Yn r k
  · rw [ite_eq_left hc, ite_eq_left (T.k1_unique Xn Yn r S.tOf_lt hk hc.1 hc.2)]
  · rw [ite_eq_right hc, ite_eq_right (fun h => hc (by rw [h]; exact ⟨h1, h2⟩))]

theorem s1_at {j : ℕ} (hj : j < 6) : G (o + T.oS1 + j) = (T.segS1 o j).eval G := by
  rw [S.atP (u := T.oS1 + j) (by tomega) (by ring), preE, ite_eq_right (by tomega), ite_eq_right (by tomega),
    ite_eq_right (by tomega), ite_eq_right (by tomega), ite_eq_right (by tomega), ite_eq_right (by tomega),
    ite_eq_right (by tomega), ite_eq_left (by tomega), show T.oS1 + j - T.oS1 = j by omega]


/-- **The selected left end.** -/
theorem left1_val : G (o + T.oS1) = (T.FF Xn Yn r (T.k1 Xn Yn r) : ℤ) := by
  have := S.s1_at (j := 0) (by norm_num)
  rw [Nat.add_zero] at this
  rw [this, segS1, ite_eq_left rfl, eval_sumE, List.map_map, SelC.listSum_range]
  simp only [Function.comp, eval]
  calc _ = ∑ j ∈ Finset.range (T.d + 1), G (o + T.oE + j) * (T.FF Xn Yn r j : ℤ) :=
        Finset.sum_congr rfl fun j hj => by
          rw [S.f_val (by have := Finset.mem_range.1 hj; omega)]
    _ = _ := sel_sum (Nat.lt_succ_of_le (T.k1_le Xn Yn r)) (fun j => G (o + T.oE + j))
        (fun j => (T.FF Xn Yn r j : ℤ)) (fun j hj => S.e_val' (by omega))

theorem FF_le_FN {k : ℕ} (hk : k ≤ T.d) : T.FF Xn Yn r k ≤ T.FN Xn Yn r k := by
  unfold FN; split_ifs with h
  · exact T.FF_mono Xn Yn r (Nat.le_succ k)
  · exact S.PNn_le_S k hk

/-- **The selected length.** -/
theorem len1_val : G (o + T.oS1 + 1) =
    ((T.FN Xn Yn r (T.k1 Xn Yn r) - T.FF Xn Yn r (T.k1 Xn Yn r) : ℕ) : ℤ) := by
  rw [S.s1_at (by norm_num), segS1, ite_eq_right (by norm_num), ite_eq_left rfl, eval_sumE, List.map_map,
    SelC.listSum_range]
  simp only [Function.comp, eval]
  calc _ = ∑ j ∈ Finset.range (T.d + 1), G (o + T.oE + j) *
        ((T.FN Xn Yn r j - T.FF Xn Yn r j : ℕ) : ℤ) :=
        Finset.sum_congr rfl fun j hj => by
          have hj' : j ≤ T.d := by have := Finset.mem_range.1 hj; omega
          rw [S.fn_val hj', S.f_val hj', Nat.cast_sub (S.FF_le_FN hj')]
    _ = _ := sel_sum (Nat.lt_succ_of_le (T.k1_le Xn Yn r)) (fun j => G (o + T.oE + j))
        (fun j => ((T.FN Xn Yn r j - T.FF Xn Yn r j : ℕ) : ℤ)) (fun j hj => S.e_val' (by omega))

/-- **The selected label code.** -/
theorem code1_val : G (o + T.oS1 + 2) = T.codeN (T.k1 Xn Yn r) := by
  rw [S.s1_at (by norm_num), segS1, ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_left rfl,
    eval_sumE, List.map_map, SelC.listSum_range]
  simp only [Function.comp, eval]
  exact sel_sum (Nat.lt_succ_of_le (T.k1_le Xn Yn r)) (fun j => G (o + T.oE + j)) (fun j => T.codeN j)
    (fun j hj => S.e_val' (by omega))

/-- **The selected entry.** -/
theorem xy1_val {q : ℕ} (hq : q < 2) : G (o + T.oS1 + 3 + q) =
    if T.k1 Xn Yn r < T.d then T.xsel (if q = 0 then Xn else Yn) r (T.k1 Xn Yn r) else 0 := by
  rw [show o + T.oS1 + 3 + q = o + T.oS1 + (3 + q) by ring, S.s1_at (by omega), segS1,
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  have key : ∀ (f : ℕ → ℤ), (∀ k < T.d, G (o + T.oC + 2 * k + q) = f k) →
      ∑ k ∈ Finset.range T.d, G (o + T.oE + k) * G (o + T.oC + 2 * k + q) =
        if T.k1 Xn Yn r < T.d then f (T.k1 Xn Yn r) else 0 := fun f hf => by
    rw [← sel_sum' (fun j => G (o + T.oE + j)) f (fun j hj => S.e_val' (by omega))]
    exact Finset.sum_congr rfl fun k hk => by rw [hf k (Finset.mem_range.1 hk)]
  rcases (show q = 0 ∨ q = 1 by omega) with h | h
  · subst h
    rw [ite_eq_left rfl, eval_sumE, List.map_map, SelC.listSum_range]
    simp only [Function.comp, eval]
    have := key (T.xsel Xn r) (fun k hk => by simpa using S.x_val hk)
    simpa using this
  · subst h
    rw [ite_eq_right (by norm_num), ite_eq_left rfl, eval_sumE, List.map_map, SelC.listSum_range]
    simp only [Function.comp, eval]
    exact key (T.xsel Yn r) (fun k hk => S.y_val hk)

/-- `[the first word's label is not the failure label]`. -/
theorem nf1_val : G (o + T.oS1 + 5) = if T.k1 Xn Yn r < T.d then 1 else 0 := by
  rw [S.s1_at (by norm_num), segS1, ite_eq_right (by norm_num), ite_eq_right (by norm_num),
    ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_right (by norm_num)]
  simp only [eval]
  rw [S.e_val' le_rfl]
  have := (T.k1_le Xn Yn r)
  split_ifs <;> omega

/-! #### The second word -/

theorem L_at {j : ℕ} (hj : j < 3) : G (o + T.oL + j) = (T.segL o j).eval G := by
  rw [S.atP (u := T.oL + j) (by tomega) (by ring), preE, ite_eq_right (by tomega), ite_eq_right (by tomega),
    ite_eq_right (by tomega), ite_eq_right (by tomega), ite_eq_right (by tomega), ite_eq_right (by tomega),
    ite_eq_right (by tomega), ite_eq_right (by tomega), ite_eq_left (by tomega), show T.oL + j - T.oL = j by omega]

theorem lbH_val : G (o + T.oL) = ((T.lbOf r / 2 : ℕ) : ℤ) := by
  have := S.L_at (j := 0) (by norm_num)
  rw [Nat.add_zero] at this
  rw [this, segL, ite_eq_left rfl]
  simp only [eval, S.lb_val]
  rw [Prm.cast_div_pow, pow_one]

theorem par_val : G (o + T.oL + 1) = ((T.lbOf r % 2 : ℕ) : ℤ) := by
  rw [S.L_at (by norm_num), segL, ite_eq_right (by norm_num), ite_eq_left rfl]
  simp only [eval, S.lb_val]
  have := S.lbH_val
  rw [show o + T.oL = o + T.oL from rfl] at this
  rw [this, show ((2 : ℤ)) = ((2 : ℕ) : ℤ) by norm_num, Prm.sub_mul_div]

theorem ok2_val : G (o + T.oL + 2) =
    if T.lbOf r < 2 * T.d ∧ T.lbOf r % 2 = 0 then 1 else 0 := by
  rw [S.L_at (by norm_num), segL, ite_eq_right (by norm_num), ite_eq_right (by norm_num)]
  have hev : (sub (cst (2 * (T.d : ℤ) - 1)) (var (o + 5))).eval G = 2 * (T.d : ℤ) - 1 - T.lbOf r := by
    simp only [eval, S.lb_val]
  have h1 : ((T.lbOf r : ℕ) : ℤ) ≤ ((2 ^ T.A : ℕ) : ℤ) := by exact_mod_cast S.lbOf_le
  have h2 : ((T.d : ℕ) : ℤ) ≤ ((2 ^ T.A : ℕ) : ℤ) := by exact_mod_cast S.hdA
  have h4 : (1 : ℤ) ≤ T.d := by exact_mod_cast S.hd
  have h5 : ((2 ^ T.A : ℕ) : ℤ) * 2 ≤ ((2 ^ (T.A + 2) + 2 ^ (T.qQ + 2) : ℕ) : ℤ) := by
    have : 2 ^ T.A * 2 ≤ 2 ^ (T.A + 2) + 2 ^ (T.qQ + 2) := by
      have e : 2 ^ (T.A + 2) = 4 * 2 ^ T.A := by rw [pow_add]; ring
      have := Nat.one_le_two_pow (n := T.qQ + 2)
      omega
    exact_mod_cast this
  have hR : InRange T.W ((sub (cst (2 * (T.d : ℤ) - 1)) (var (o + 5))).eval G) := by
    rw [hev]; exact S.inRb (by omega) (by omega)
  simp only [eval]
  rw [eval_geZ G _ hR, hev, S.par_val]
  have hp := Nat.mod_lt (T.lbOf r) (show 0 < 2 by norm_num)
  by_cases c1 : T.lbOf r < 2 * T.d
  · by_cases c2 : T.lbOf r % 2 = 0
    · rw [ite_eq_left (by omega), ite_eq_left ⟨c1, c2⟩, c2]; norm_num
    · rw [ite_eq_left (by omega), ite_eq_right (by tauto), show T.lbOf r % 2 = 1 by omega]; norm_num
  · rw [ite_eq_right (by omega), ite_eq_right (by tauto)]; norm_num

theorem f_at {k : ℕ} (hk : k ≤ T.d) : G (o + T.oE2 + k) = (T.fE o k).eval G := by
  rw [S.atP (u := T.oE2 + k) (by tomega) (by ring), preE, ite_eq_right (by tomega), ite_eq_right (by tomega),
    ite_eq_right (by tomega), ite_eq_right (by tomega), ite_eq_right (by tomega), ite_eq_right (by tomega),
    ite_eq_right (by tomega), ite_eq_right (by tomega), ite_eq_right (by tomega), ite_eq_left (by tomega),
    show T.oE2 + k - T.oE2 = k by omega]

/-- **The indicators of the second word.** -/
theorem f_val' {k : ℕ} (hk : k ≤ T.d) : G (o + T.oE2 + k) = if k = T.k2 r then 1 else 0 := by
  rw [S.f_at hk, fE]
  have hok := S.ok2_val
  by_cases hkd : k < T.d
  · rw [ite_eq_left hkd]
    simp only [eval]
    have h1 : ((T.lbOf r / 2 : ℕ) : ℤ) ≤ ((2 ^ T.A : ℕ) : ℤ) := by
      exact_mod_cast (Nat.div_le_self _ _).trans S.lbOf_le
    have h2 : ((T.d : ℕ) : ℤ) ≤ ((2 ^ T.A : ℕ) : ℤ) := by exact_mod_cast S.hdA
    have h3 := S.bA
    have hk' : (k : ℤ) < T.d := by exact_mod_cast hkd
    rw [Prm.eval_eqW (by simp only [eval]; rw [S.lbH_val]; exact S.inRb (by omega) (by omega))
      (by simp only [eval]; rw [S.lbH_val]; exact S.inRb (by omega) (by omega))]
    simp only [eval, S.lbH_val, hok, Nat.cast_inj]
    unfold k2
    split_ifs with c1 c2 c3 <;> first | rfl | omega
  · rw [ite_eq_right hkd]
    have hkd' : k = T.d := by omega
    subst hkd'
    simp only [eval, hok]
    unfold k2
    split_ifs with c1 c2 <;> first | rfl | omega

theorem s2_at {j : ℕ} (hj : j < 5) : G (o + T.oS2 + j) = (T.segS2 o j).eval G := by
  rw [S.atP (u := T.oS2 + j) (by tomega) (by ring), preE, ite_eq_right (by tomega), ite_eq_right (by tomega),
    ite_eq_right (by tomega), ite_eq_right (by tomega), ite_eq_right (by tomega), ite_eq_right (by tomega),
    ite_eq_right (by tomega), ite_eq_right (by tomega), ite_eq_right (by tomega), ite_eq_right (by tomega),
    show T.oS2 + j - T.oS2 = j by omega]

theorem left2_val : G (o + T.oS2) = (T.FF Xn Yn r (T.k2 r) : ℤ) := by
  have := S.s2_at (j := 0) (by norm_num)
  rw [Nat.add_zero] at this
  rw [this, segS2, ite_eq_left rfl, eval_sumE, List.map_map, SelC.listSum_range]
  simp only [Function.comp, eval]
  calc _ = ∑ j ∈ Finset.range (T.d + 1), G (o + T.oE2 + j) * (T.FF Xn Yn r j : ℤ) :=
        Finset.sum_congr rfl fun j hj => by
          rw [S.f_val (by have := Finset.mem_range.1 hj; omega)]
    _ = _ := sel_sum (Nat.lt_succ_of_le (T.k2_le r)) (fun j => G (o + T.oE2 + j))
        (fun j => (T.FF Xn Yn r j : ℤ)) (fun j hj => S.f_val' (by omega))

theorem len2_val : G (o + T.oS2 + 1) =
    ((T.FN Xn Yn r (T.k2 r) - T.FF Xn Yn r (T.k2 r) : ℕ) : ℤ) := by
  rw [S.s2_at (by norm_num), segS2, ite_eq_right (by norm_num), ite_eq_left rfl, eval_sumE, List.map_map,
    SelC.listSum_range]
  simp only [Function.comp, eval]
  calc _ = ∑ j ∈ Finset.range (T.d + 1), G (o + T.oE2 + j) *
        ((T.FN Xn Yn r j - T.FF Xn Yn r j : ℕ) : ℤ) :=
        Finset.sum_congr rfl fun j hj => by
          have hj' : j ≤ T.d := by have := Finset.mem_range.1 hj; omega
          rw [S.fn_val hj', S.f_val hj', Nat.cast_sub (S.FF_le_FN hj')]
    _ = _ := sel_sum (Nat.lt_succ_of_le (T.k2_le r)) (fun j => G (o + T.oE2 + j))
        (fun j => ((T.FN Xn Yn r j - T.FF Xn Yn r j : ℕ) : ℤ)) (fun j hj => S.f_val' (by omega))

theorem xy2_val {q : ℕ} (hq : q < 2) : G (o + T.oS2 + 2 + q) =
    if T.k2 r < T.d then T.xsel (if q = 0 then Xn else Yn) r (T.k2 r) else 0 := by
  rw [show o + T.oS2 + 2 + q = o + T.oS2 + (2 + q) by ring, S.s2_at (by omega), segS2,
    ite_eq_right (by omega), ite_eq_right (by omega)]
  have key : ∀ (f : ℕ → ℤ), (∀ k < T.d, G (o + T.oC + 2 * k + q) = f k) →
      ∑ k ∈ Finset.range T.d, G (o + T.oE2 + k) * G (o + T.oC + 2 * k + q) =
        if T.k2 r < T.d then f (T.k2 r) else 0 := fun f hf => by
    rw [← sel_sum' (fun j => G (o + T.oE2 + j)) f (fun j hj => S.f_val' (by omega))]
    exact Finset.sum_congr rfl fun k hk => by rw [hf k (Finset.mem_range.1 hk)]
  rcases (show q = 0 ∨ q = 1 by omega) with h | h
  · subst h
    rw [ite_eq_left rfl, eval_sumE, List.map_map, SelC.listSum_range]
    simp only [Function.comp, eval]
    have := key (T.xsel Xn r) (fun k hk => by simpa using S.x_val hk)
    simpa using this
  · subst h
    rw [ite_eq_right (by norm_num), ite_eq_left rfl, eval_sumE, List.map_map, SelC.listSum_range]
    simp only [Function.comp, eval]
    exact key (T.xsel Yn r) (fun k hk => S.y_val hk)

theorem nf2_val : G (o + T.oS2 + 4) = if T.k2 r < T.d then 1 else 0 := by
  rw [S.s2_at (by norm_num), segS2, ite_eq_right (by norm_num), ite_eq_right (by norm_num),
    ite_eq_right (by norm_num), ite_eq_right (by norm_num)]
  simp only [eval]
  rw [S.f_val' le_rfl]
  have := T.k2_le r
  split_ifs <;> omega

theorem xsel_bd {i : ℕ} (hi : i < T.d) (Zn : ℕ → ℕ → ℤ)
    (hZ : ∀ i c, i < T.d → c < T.d → (Zn i c).natAbs ≤ 2 ^ (T.E + 1)) :
    (T.xsel Zn r i).natAbs ≤ 2 ^ (T.E + 1) := by
  unfold xsel; split_ifs with h
  · exact hZ i _ hi h
  · simp

theorem xy1_bd {q : ℕ} (hq : q < 2) : (G (o + T.oS1 + 3 + q)).natAbs ≤ 2 ^ (T.E + 1) := by
  rw [S.xy1_val hq]
  by_cases h : T.k1 Xn Yn r < T.d
  · rw [ite_eq_left h]
    rcases (show q = 0 ∨ q = 1 by omega) with h' | h'
    · subst h'; simpa using S.xsel_bd h Xn S.hXb
    · subst h'; simpa using S.xsel_bd h Yn S.hYb
  · rw [ite_eq_right h]; simp

theorem xy2_bd {q : ℕ} (hq : q < 2) : (G (o + T.oS2 + 2 + q)).natAbs ≤ 2 ^ (T.E + 1) := by
  rw [S.xy2_val hq]
  by_cases h : T.k2 r < T.d
  · rw [ite_eq_left h]
    rcases (show q = 0 ∨ q = 1 by omega) with h' | h'
    · subst h'; simpa using S.xsel_bd h Xn S.hXb
    · subst h'; simpa using S.xsel_bd h Yn S.hYb
  · rw [ite_eq_right h]; simp

theorem FN_le {k : ℕ} (hk : k ≤ T.d) : T.FN Xn Yn r k ≤ 2 ^ T.qQ := by
  have _ := hk  -- not needed by this proof; kept in the statement
  unfold FN; split_ifs with h
  · exact S.PNn_le_S (k + 1) (by omega)
  · exact le_rfl

/-! #### The parities -/

theorem bitDot_val {pv p K v : ℕ} (hv : G pv = (v : ℤ)) : (bitDot pv p K).eval G = bsum G v p K := by
  unfold bitDot bsum
  rw [eval_sumE, List.map_map, SelC.listSum_range]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [Function.comp, bitE, eval, hv]
  rw [Prm.cast_div_pow, Prm.cast_div_pow, pow_succ, ← Nat.div_div_eq_div_mul,
    show (2 : ℤ) = ((2 : ℕ) : ℤ) by norm_num, Prm.sub_mul_div]


end PIn

end TPar

end TmC

end LinearQuerySynthesis

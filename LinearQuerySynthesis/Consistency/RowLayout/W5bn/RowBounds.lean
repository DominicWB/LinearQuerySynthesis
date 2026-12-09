import LinearQuerySynthesis.Consistency.SubcubicCounts.PayCount
import LinearQuerySynthesis.Consistency.RowLayout.W5bf.RowGsSplit
set_option autoImplicit false

/-!
# Row-stage arithmetic bounds `rowBounds_explicit` at the scheduled configuration

Route. At level `i < J` of `C = final C₀ n p` with `qQ = rowQ n p` and `t = tailSmall C₀ n p i`:
* the public facts (`RecordRowKinds.pub_final`): `C.Q = 2^qQ`, `P ≤ 2^K`, `L < 2^K`;
* the level caps (`caps_level`, copied): `dim (i+1) ≤ 2^D`, `card (i+1) ≤ 2^D`, and
 `low C i ≤ divr C i ≤ card (i+1)`, so every radix of the row register is at most `2^D`;
* `L, K, K₁, K₂, Q.size = qQ + 1, Bbits, P.size, D ≤ t`, so all of the above are at most `Y = 2^t`;
* then `A ≤ 3t + 4`, `Aq ≤ 3t + 5` (bit sizes of numbers at most `8 Y^3`, `16 Y^3`) and
 `W ≤ 1000 (t+1)^2`; the operation counts are polynomials in `(L, qQ, K₁, K₂) ≤ t + 1` and
 `(k, s) ≤ dim (i+1) + 1`; the data numbers `fqM`, `rwM` are at most `2^15 Y^4`, `2^26 Y^6`.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace RowTwin

open IBC IBC.LP SLC TwinRC GateTwin OracleRecords RecordDispatchStage RecursiveSchedule BodyTwin
open IBC.LP.TC

attribute [-instance] Refined.instEnumPiFin

namespace W5bn

/-! ## Generic arithmetic -/

/-- The bit size of a number at most `c Y^k` with `c ≤ 2^a`, `Y = 2^t`. -/
theorem size_le_of_le {x c Y t a k : ℕ} (h : x ≤ c * Y ^ k) (hc : c ≤ 2 ^ a) (hY : Y = 2 ^ t) :
    x.size ≤ a + k * t + 1 := by
  apply Nat.size_le.mpr
  calc x ≤ c * Y ^ k := h
    _ ≤ 2 ^ a * (2 ^ t) ^ k := by rw [hY]; exact Nat.mul_le_mul_right _ hc
    _ = 2 ^ (a + k * t) := by rw [← pow_mul, ← pow_add, mul_comm t k]
    _ < 2 ^ (a + k * t + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)

theorem mono_le {T d : ℕ} (hT : 1 ≤ T) (hd : 1 ≤ d) {a b : ℕ} (ha : a ≤ 3) (hb : b ≤ 2) :
    T ^ a * d ^ b ≤ T ^ 3 * d ^ 2 :=
  Nat.mul_le_mul (Nat.pow_le_pow_right hT ha) (Nat.pow_le_pow_right hd hb)

theorem ypow_le {Y : ℕ} (hY : 1 ≤ Y) {a b : ℕ} (h : a ≤ b) : Y ^ a ≤ Y ^ b := Nat.pow_le_pow_right hY h

/-- The decoder's operation count: at most `13720 (T^3 d^2)` for `L ≤ T`, `s ≤ d`. -/
theorem fqOps_le (R : FqC.QPar) {T d : ℕ} (hT : 1 ≤ T) (hd : 1 ≤ d) (hL : R.L ≤ T) (hs : R.s ≤ d) :
    Gen.FqT.fqOps R ≤ 13720 * (T ^ 3 * d ^ 2) := by
  have m (a b : ℕ) (ha : a ≤ 3) (hb : b ≤ 2) : R.L ^ a * R.s ^ b ≤ T ^ 3 * d ^ 2 :=
    (Nat.mul_le_mul (Nat.pow_le_pow_left hL a) (Nat.pow_le_pow_left hs b)).trans (mono_le hT hd ha hb)
  have m00 := m 0 0 (by norm_num) (by norm_num)
  have m10 := m 1 0 (by norm_num) (by norm_num)
  have m20 := m 2 0 (by norm_num) (by norm_num)
  have m30 := m 3 0 (by norm_num) (by norm_num)
  have m01 := m 0 1 (by norm_num) (by norm_num)
  have m11 := m 1 1 (by norm_num) (by norm_num)
  have m21 := m 2 1 (by norm_num) (by norm_num)
  have m31 := m 3 1 (by norm_num) (by norm_num)
  have m02 := m 0 2 (by norm_num) (by norm_num)
  have m12 := m 1 2 (by norm_num) (by norm_num)
  have m22 := m 2 2 (by norm_num) (by norm_num)
  unfold Gen.FqT.fqOps
  rw [FqC.QPar.nR_eq]
  linarith

/-- The prefix's operation count: at most `26210 (T^3 d^2)` for `L, qQ, bF, K₁, K₂, Kh ≤ T` and
`k, s ≤ d`. -/
theorem rowOps_le (R : RwC.RPar) {T d : ℕ} (hT : 1 ≤ T) (hd : 1 ≤ d) (hL : R.L ≤ T) (hk : R.k ≤ d)
    (hs : R.s ≤ d) (hq : R.qQ ≤ T) (hb : R.bF ≤ T) (h1 : R.K₁ ≤ T) (h2 : R.K₂ ≤ T) (hh : R.Kh ≤ T) :
    Gen.RowT.rowOps R ≤ 26210 * (T ^ 3 * d ^ 2) := by
  have m00 := mono_le hT hd (a := 0) (b := 0) (by norm_num) (by norm_num)
  have m10 := mono_le hT hd (a := 1) (b := 0) (by norm_num) (by norm_num)
  have m20 := mono_le hT hd (a := 2) (b := 0) (by norm_num) (by norm_num)
  have m01 := mono_le hT hd (a := 0) (b := 1) (by norm_num) (by norm_num)
  have m11 := mono_le hT hd (a := 1) (b := 1) (by norm_num) (by norm_num)
  have m02 := mono_le hT hd (a := 0) (b := 2) (by norm_num) (by norm_num)
  have e1 : R.L * R.k ≤ T * d := Nat.mul_le_mul hL hk
  have e2 : R.L * R.s ≤ T * d := Nat.mul_le_mul hL hs
  have e3 : R.L ^ 2 ≤ T ^ 2 := Nat.pow_le_pow_left hL 2
  have e4 : R.k * R.s ≤ d * d := Nat.mul_le_mul hk hs
  have e5 : R.k ^ 2 ≤ d ^ 2 := Nat.pow_le_pow_left hk 2
  have e6 : R.s ^ 2 ≤ d ^ 2 := Nat.pow_le_pow_left hs 2
  have e7 : R.qQ ^ 2 ≤ T ^ 2 := Nat.pow_le_pow_left hq 2
  have e8 : R.bF ^ 2 ≤ T ^ 2 := Nat.pow_le_pow_left hb 2
  unfold Gen.RowT.rowOps
  linarith

/-- `A`'s number: `(L+2) 2^K + (2L+2) P²` (here `M` stands for `2^K`). -/
theorem Aval_le {L M P Y : ℕ} (hY : 1 ≤ Y) (hL : L ≤ Y) (hM : M ≤ Y) (hP : P ≤ Y) :
    (L + 2) * M + (2 * L + 2) * P * P ≤ 8 * Y ^ 3 := by
  have h1 : (L + 2) * M ≤ (Y + 2) * Y := Nat.mul_le_mul (by omega) hM
  have h2 : (2 * L + 2) * P * P ≤ (2 * Y + 2) * Y * Y := Nat.mul_le_mul (Nat.mul_le_mul (by omega) hP) hP
  have y1 := ypow_le hY (a := 1) (b := 3) (by norm_num)
  have y2 := ypow_le hY (a := 2) (b := 3) (by norm_num)
  linarith

/-- `bigQ`'s number (here `lo, M, q, B` stand for `low, 2^K, 2^qQ, 2^Bbits`). -/
theorem bigQval_le {lo M q B k s L Y : ℕ} (hY : 1 ≤ Y) (hlo : lo ≤ Y) (hM : M ≤ Y) (hq : q ≤ Y)
    (hB : B ≤ Y) (hk : k ≤ Y) (hs : s ≤ Y) (hL : L ≤ Y) :
    lo + M + (q * (k + s + L + 1) + (k + s + L) + L + s) + B * ((q + 1) * (q + 1)) ≤ 16 * Y ^ 3 := by
  have h1 : q * (k + s + L + 1) ≤ Y * (3 * Y + 1) := Nat.mul_le_mul hq (by omega)
  have h2 : B * ((q + 1) * (q + 1)) ≤ Y * ((Y + 1) * (Y + 1)) :=
    Nat.mul_le_mul hB (Nat.mul_le_mul (by omega) (by omega))
  have y1 := ypow_le hY (a := 1) (b := 3) (by norm_num)
  have y2 := ypow_le hY (a := 2) (b := 3) (by norm_num)
  linarith

/-- The row word width (`RecordRowKinds.W`'s formula) for `A ≤ 4T`, `clog P ≤ T`, `Aq ≤ 5T` and
`qQ, L, K₁, K₂ ≤ T`. -/
theorem Wval_le {A cl Aq qQ L K₁ K₂ T : ℕ} (hT : 1 ≤ T) (hA : A ≤ 4 * T) (hcl : cl ≤ T)
    (hAq : Aq ≤ 5 * T) (hq : qQ ≤ T) (hL : L ≤ T) (h1 : K₁ ≤ T) (h2 : K₂ ≤ T) :
    2 + (2 * A + cl + 4) + 25 * (A + cl) + (Aq + 4) + (3 * GtC.Ks qQ 1 + (GtC.pF 1 + 3) * (1 + 1) + 8) +
      (2 * Aq) * (11 * L + 26) + K₁ + K₂ ≤ 1000 * T ^ 2 := by
  have eK : GtC.Ks qQ 1 = qQ + 14 := rfl
  have eF : GtC.pF 1 = 14 := rfl
  rw [eK, eF]
  have h3 : (2 * Aq) * (11 * L + 26) ≤ (2 * (5 * T)) * (11 * T + 26) := Nat.mul_le_mul (by omega) (by omega)
  have y1 := ypow_le hT (a := 1) (b := 2) (by norm_num)
  have y0 := ypow_le hT (a := 0) (b := 2) (by norm_num)
  linarith

/--  The decoder's numbers `fqM` (`RowLets`): at most `2^15 Y^4`. -/
theorem fqM_le (R : FqC.QPar) (pz o : ℕ) {Y : ℕ} (hY : 1 ≤ Y) (hW : R.W ≤ 1000 * Y ^ 2)
    (hs : R.s ≤ Y) (hL : R.L ≤ Y) (hP : R.P ≤ Y) (hK : R.KM ≤ Y) (hM : 2 ^ R.KM ≤ Y)
    (htq : R.A + Nat.clog 2 R.P ≤ 8 * Y) (h2 : 2 ^ (R.A + Nat.clog 2 R.P) ≤ 16 * Y ^ 4)
    (hpz : pz ≤ Y) (ho : o ≤ 3 * Y) : fqM R pz o ≤ 32768 * Y ^ 4 := by
  have y1 := ypow_le hY (a := 1) (b := 2) (by norm_num)
  have y2 := ypow_le hY (a := 2) (b := 4) (by norm_num)
  have y3 := ypow_le hY (a := 3) (b := 4) (by norm_num)
  have y4 := ypow_le hY (a := 1) (b := 4) (by norm_num)
  have y0 := ypow_le hY (a := 0) (b := 4) (by norm_num)
  have hsL : R.s * (R.L + 4) ≤ Y * (5 * Y) := Nat.mul_le_mul hs (by omega)
  have hnR : R.nR ≤ 15 * Y ^ 2 := by rw [FqC.QPar.nR_eq]; linarith
  have hLn : R.L * R.nR ≤ Y * (15 * Y ^ 2) := Nat.mul_le_mul hL hnR
  have hdiv : (2 ^ (R.A + Nat.clog 2 R.P) + R.P - 1) / R.P ≤ 2 ^ (R.A + Nat.clog 2 R.P) + R.P :=
    (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
  simp only [fqM, Gen.FqT.prms, List.sum_cons, List.sum_nil]
  dsimp only [FqC.QPar.M, FqC.QPar.tq, FqC.QPar.nS0, FqC.QPar.nC, FqC.QPar.oCd, FqC.QPar.oAc,
    FqC.QPar.oD, FqC.QPar.oSt, FqC.QPar.oFin, FqC.QPar.nQ]
  linarith

/--  The prefix's numbers `rwM` (`RowLets`): at most `2^26 Y^6`. -/
theorem rwM_le (R : RwC.RPar) (pq pm pu pok o : ℕ) {Y : ℕ} (hY : 1 ≤ Y) (hW : R.W ≤ 1000 * Y ^ 2)
    (hk : R.k ≤ Y) (hs : R.s ≤ Y) (hL : R.L ≤ Y) (hq : R.qQ ≤ Y) (hQ : 2 ^ R.qQ ≤ Y) (hB : R.B ≤ Y)
    (h1 : R.K₁ ≤ Y) (h2 : R.K₂ ≤ Y) (hh : R.Kh = 0) (hb : R.bF = 1) (hWB : R.cWB ≤ Y)
    (hWc : R.cWc ≤ Y) (hMA : R.cMA ≤ Y) (htD : R.tD ≤ 16 * Y) (h2tD : 2 ^ R.tD ≤ 1024 * Y ^ 6)
    (hpq : pq ≤ Y) (hpm : pm ≤ Y) (hpu : pu ≤ Y) (hpok : pok ≤ 3 * Y) (ho : o ≤ 7 * Y) :
    rwM R pq pm pu pok o ≤ 67108864 * Y ^ 6 := by
  have y2 := ypow_le hY (a := 2) (b := 6) (by norm_num)
  have y1 := ypow_le hY (a := 1) (b := 6) (by norm_num)
  have y0 := ypow_le hY (a := 0) (b := 6) (by norm_num)
  have g1 : Gen.RowT.mg R.tD R.cWB ≤ 2 ^ R.tD + R.cWB := (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
  have g2 : Gen.RowT.mg R.tD R.cWc ≤ 2 ^ R.tD + R.cWc := (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
  have g3 : Gen.RowT.mg R.tD R.cMA ≤ 2 ^ R.tD + R.cMA := (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
  have g4 : Gen.RowT.mg R.tD R.k ≤ 2 ^ R.tD + R.k := (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
  have g5 : R.k + R.s + R.L - 1 ≤ R.k + R.s + R.L := Nat.sub_le _ _
  simp only [rwM, Gen.RowT.prms, List.sum_cons, List.sum_nil]
  dsimp only [RwC.RPar.Q, RwC.RPar.X, RwC.RPar.nA, RwC.RPar.oB, RwC.RPar.oC, RwC.RPar.oD,
    RwC.RPar.nPre, RwC.RPar.oG1, RwC.RPar.oG2, GtC.sF, GtC.pF, GtC.pH, GtC.pR, GtC.nG, GtC.n1,
    GtC.nC, GtC.Ks, AngC.nA, AngC.nS]
  rw [hb, hh]
  norm_num only
  linarith

/-- The decoder's word count `nQ`: at most `20 Y^3`. -/
theorem nQ_le (R : FqC.QPar) {Y : ℕ} (hY : 1 ≤ Y) (hs : R.s ≤ Y) (hL : R.L ≤ Y) :
    R.nQ ≤ 20 * Y ^ 3 := by
  have y1 := ypow_le hY (a := 1) (b := 2) (by norm_num)
  have y2 := ypow_le hY (a := 2) (b := 3) (by norm_num)
  have y3 := ypow_le hY (a := 1) (b := 3) (by norm_num)
  have hsL : R.s * (R.L + 4) ≤ Y * (5 * Y) := Nat.mul_le_mul hs (by omega)
  have hnR : R.nR ≤ 15 * Y ^ 2 := by rw [FqC.QPar.nR_eq]; linarith
  have hLn : R.L * R.nR ≤ Y * (15 * Y ^ 2) := Nat.mul_le_mul hL hnR
  dsimp only [FqC.QPar.nQ]
  linarith

/-! ## Level monotonicity and cardinality bounds -/

theorem dim_mono' (C : Config) {i j : ℕ} (h : i ≤ j) : dim C i ≤ dim C j := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (Nat.le_add_right _ _)

theorem card_succ' (C : Config) (i : ℕ) :
    card C (i + 1) = Enum.card (EncReg (2 ^ C.K) C.L (C.drop (i + 1)) (Fin (dim C i))
      (WcT C.K₁ C.K₂ C.Q) (Scr C.K₁ C.K₂ C.Q)) * card C i := rfl

theorem divr_mul' (C : Config) (i : ℕ) :
    RecordWordPermAddress.divr C i * (dim C (i + 1) + C.L) = card C (i + 1) := by
  rw [card_succ']
  unfold RecordWordPermAddress.divr
  have e : Enum.card (EncReg (2 ^ C.K) C.L (C.drop (i + 1)) (Fin (dim C i))
      (WcT C.K₁ C.K₂ C.Q) (Scr C.K₁ C.K₂ C.Q)) =
      (dim C i + C.drop (i + 1) + C.L) * Enum.card (RecordWordPermAddress.Rest C i) := rfl
  rw [e, show dim C (i + 1) = dim C i + C.drop (i + 1) from rfl]
  ring

theorem divr_le' : type_of% @_root_.LinearQuerySynthesis.RandomSubcubic.SubcubicFile.PayCount.pc_divrLeCard := @_root_.LinearQuerySynthesis.RandomSubcubic.SubcubicFile.PayCount.pc_divrLeCard

/--  Below the top level the divisor and the dimension are at most `2^D` (`caps_level`). -/
theorem caps_level' (C : Config) [NeZero C.Q] {i : ℕ} (hi : i + 1 ≤ C.J) :
    RecordWordPermAddress.divr C i ≤ 2 ^ AssembledBit.D C ∧ dim C (i + 1) ≤ 2 ^ AssembledBit.D C := by
  obtain ⟨_, hr, hnr, hR, _⟩ := AssembledBit.caps C
  have h1 : card C (i + 1) ≤ AssembledBit.R C := RecordRoot.card_mono C hi
  have h2 : dim C (i + 1) ≤ AssembledBit.N C := dim_mono' C hi
  refine ⟨(divr_le' C i).trans (h1.trans hR), h2.trans ?_⟩
  exact (Nat.le_mul_of_pos_right _ hr).trans hnr

/-- The radix product `low C i` of the row register divides into the divisor `divr C i`. -/
theorem low_le_divr (C : Config) [NeZero C.Q] (i : ℕ) :
    WiredPhaseAddressIndex.low C i ≤ RecordWordPermAddress.divr C i := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.RandomSubcubic.SubcubicFile.PayCount.pc_lowLeDivr, *]

/--  The summands of `tailSmall` the row layout uses (`small_le`, extended). -/
theorem small_le (C₀ n p i : ℕ) :
    (final C₀ n p).L ≤ tailSmall C₀ n p i ∧ (final C₀ n p).K ≤ tailSmall C₀ n p i ∧
      (final C₀ n p).K₁ ≤ tailSmall C₀ n p i ∧ (final C₀ n p).K₂ ≤ tailSmall C₀ n p i ∧
      (final C₀ n p).Q.size ≤ tailSmall C₀ n p i ∧ (final C₀ n p).Bbits ≤ tailSmall C₀ n p i ∧
      (final C₀ n p).prime.size ≤ tailSmall C₀ n p i ∧ AssembledBit.D (final C₀ n p) ≤ tailSmall C₀ n p i := by
  simp only [tailSmall]
  omega

/-! ## B: the bounds -/

/-- **(B), explicit constants** `c = 40000`, `j = 3`. -/
theorem rowBounds_explicit (C₀ n p i : ℕ) (hi : i < (final C₀ n p).J) :
    Gen.FqT.fqOps (rowLay C₀ n p i).F.R + Gen.RowT.rowOps (rowLay C₀ n p i).R + (rowLay C₀ n p i).R.s + 1 ≤
        40000 * (dim (final C₀ n p) (i + 1) + 1) ^ 2 * (tailSmall C₀ n p i + 1) ^ 3 ∧
      rowSm (rowLay C₀ n p i) + 1 ≤ 40000 * (tailSmall C₀ n p i + 1) ^ 3 ∧
      rowFitW (rowLay C₀ n p i) ≤ 40000 * (tailSmall C₀ n p i + 1) := by
  have : NeZero (final C₀ n p).Q := inferInstanceAs (NeZero (RecursiveSchedule.config n p).Q)
  obtain ⟨hQ, -, hpK, -, hLK⟩ := RecordRowKinds.pub_final C₀ n p i hi
  obtain ⟨sL, sK, sK1, sK2, sQ, sB, sP, sD⟩ := small_le C₀ n p i
  obtain ⟨hcap, hdim⟩ := caps_level' (final C₀ n p) (show i + 1 ≤ (final C₀ n p).J by omega)
  generalize ht : tailSmall C₀ n p i = t at *
  have hqQ : SubcubicFile.rowQ n p + 1 ≤ t := by
    have e : (final C₀ n p).Q.size = SubcubicFile.rowQ n p + 1 := by rw [hQ, Nat.size_pow]
    omega
  set Y := 2 ^ t with hYdef
  have hY1 : 1 ≤ Y := Nat.one_le_two_pow
  have htY : t + 1 ≤ Y := Nat.lt_two_pow_self
  have p2 (a : ℕ) (h : a ≤ t) : 2 ^ a ≤ Y := Nat.pow_le_pow_right (by norm_num) h
  have hKY := p2 _ sK
  have hDY := p2 _ sD
  have hqY := p2 _ (show SubcubicFile.rowQ n p ≤ t by omega)
  have hBY := p2 _ sB
  have hPY : (final C₀ n p).prime ≤ Y := hpK.trans hKY
  have hLY : (final C₀ n p).L ≤ Y := hLK.le.trans hKY
  have hdY : dim (final C₀ n p) (i + 1) ≤ Y := hdim.trans hDY
  have hdi : dim (final C₀ n p) i ≤ dim (final C₀ n p) (i + 1) := Nat.le_add_right _ _
  have hsd : (final C₀ n p).drop (i + 1) ≤ dim (final C₀ n p) (i + 1) := Nat.le_add_left _ _
  have hlow : WiredPhaseAddressIndex.low (final C₀ n p) i ≤ Y :=
    ((low_le_divr _ i).trans hcap).trans hDY
  -- the radices of the row register are at most `low`
  obtain ⟨c1, c2, c3⟩ := RecordRowKinds.cards_pos (C := final C₀ n p) (i := i)
  have lw := RecordRowKinds.low_eq (C := final C₀ n p) (i := i)
  have le1 : Enum.card (Scr (final C₀ n p).K₁ (final C₀ n p).K₂ (final C₀ n p).Q × Bool) ≤ Y := by
    refine le_trans ?_ hlow
    rw [lw, Nat.mul_assoc]; exact Nat.le_mul_of_pos_right _ (Nat.mul_pos c2 c3)
  have le2 : Enum.card (WcT (final C₀ n p).K₁ (final C₀ n p).K₂ (final C₀ n p).Q) ≤ Y := by
    refine le_trans ?_ hlow
    rw [lw, Nat.mul_comm (Enum.card (Scr (final C₀ n p).K₁ (final C₀ n p).K₂ (final C₀ n p).Q × Bool)),
      Nat.mul_assoc]
    exact Nat.le_mul_of_pos_right _ (Nat.mul_pos c1 c3)
  have le3 : ((final C₀ n p).L + 1) * dim (final C₀ n p) i ≤ Y := by
    refine le_trans ?_ hlow
    rw [lw]; exact Nat.le_mul_of_pos_left _ (Nat.mul_pos c1 c2)
  -- `A`, `Aq`, `clog P`, `W`
  have hA : RecordRowKinds.A (final C₀ n p) ≤ 3 * t + 4 := by
    have := size_le_of_le (Aval_le hY1 hLY hKY hPY) (by norm_num : 8 ≤ 2 ^ 3) hYdef
    exact le_trans this (by omega)
  have hAq : RecordRowKinds.Aq (final C₀ n p) i (SubcubicFile.rowQ n p) ≤ 3 * t + 5 := by
    have := size_le_of_le (bigQval_le hY1 hlow hKY hqY hBY (hdi.trans hdY) (hsd.trans hdY) hLY)
      (by norm_num : 16 ≤ 2 ^ 4) hYdef
    exact le_trans this (by omega)
  have hcl : Nat.clog 2 (final C₀ n p).prime ≤ (final C₀ n p).K := Nat.clog_le_of_le_pow hpK
  have hW : RecordRowKinds.W (final C₀ n p) i (SubcubicFile.rowQ n p) ≤ 1000 * (t + 1) ^ 2 :=
    Wval_le (A := RecordRowKinds.A (final C₀ n p)) (cl := Nat.clog 2 (final C₀ n p).prime)
      (Aq := RecordRowKinds.Aq (final C₀ n p) i (SubcubicFile.rowQ n p)) (qQ := SubcubicFile.rowQ n p)
      (L := (final C₀ n p).L) (K₁ := (final C₀ n p).K₁) (K₂ := (final C₀ n p).K₂) (T := t + 1)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hWY : RecordRowKinds.W (final C₀ n p) i (SubcubicFile.rowQ n p) ≤ 1000 * Y ^ 2 :=
    hW.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left htY 2))
  refine ⟨?_, ?_, ?_⟩
  · -- the operation counts
    have f1 := fqOps_le (rowLay C₀ n p i).F.R (T := t + 1) (d := dim (final C₀ n p) (i + 1) + 1)
      (by omega) (by omega) (show (final C₀ n p).L ≤ t + 1 by omega)
      (show (final C₀ n p).drop (i + 1) ≤ dim (final C₀ n p) (i + 1) + 1 by omega)
    have f2 := rowOps_le (rowLay C₀ n p i).R (T := t + 1) (d := dim (final C₀ n p) (i + 1) + 1)
      (by omega) (by omega) (show (final C₀ n p).L ≤ t + 1 by omega)
      (show dim (final C₀ n p) i ≤ dim (final C₀ n p) (i + 1) + 1 by omega)
      (show (final C₀ n p).drop (i + 1) ≤ dim (final C₀ n p) (i + 1) + 1 by omega)
      (show SubcubicFile.rowQ n p ≤ t + 1 by omega) (show 1 ≤ t + 1 by omega)
      (show (final C₀ n p).K₁ ≤ t + 1 by omega) (show (final C₀ n p).K₂ ≤ t + 1 by omega)
      (show 0 ≤ t + 1 by omega)
    have m01 := mono_le (T := t + 1) (d := dim (final C₀ n p) (i + 1) + 1) (by omega) (by omega)
      (a := 0) (b := 1) (by norm_num) (by norm_num)
    have es : (rowLay C₀ n p i).R.s ≤ dim (final C₀ n p) (i + 1) := hsd
    linarith
  · -- the small sizes
    have e : rowSm (rowLay C₀ n p i) = RecordRowKinds.W (final C₀ n p) i (SubcubicFile.rowQ n p) +
        (final C₀ n p).L + (final C₀ n p).K + RecordRowKinds.A (final C₀ n p) +
        (final C₀ n p).prime.size + (final C₀ n p).K₁ + (final C₀ n p).K₂ + 0 + 1 := rfl
    rw [e]
    have y1 := ypow_le (show 1 ≤ t + 1 by omega) (a := 1) (b := 3) (by norm_num)
    have y2 := ypow_le (show 1 ≤ t + 1 by omega) (a := 2) (b := 3) (by norm_num)
    have y0 := ypow_le (show 1 ≤ t + 1 by omega) (a := 0) (b := 3) (by norm_num)
    linarith
  · -- the bit sizes of the data numbers
    have hY2 : 2 ≤ Y := by omega
    -- the decoder's numbers
    have hq1 := fqM_le (rowLay C₀ n p i).F.R (rowLay C₀ n p i).F.pz (rowLay C₀ n p i).F.o hY1 hWY
      (show (final C₀ n p).drop (i + 1) ≤ Y by omega) hLY hPY (show (final C₀ n p).K ≤ Y by omega) hKY
      (show RecordRowKinds.A (final C₀ n p) + Nat.clog 2 (final C₀ n p).prime ≤ 8 * Y by omega)
      (by
        show 2 ^ (RecordRowKinds.A (final C₀ n p) + Nat.clog 2 (final C₀ n p).prime) ≤ 16 * Y ^ 4
        calc 2 ^ (RecordRowKinds.A (final C₀ n p) + Nat.clog 2 (final C₀ n p).prime) ≤ 2 ^ (4 * t + 4) :=
              Nat.pow_le_pow_right (by norm_num) (by omega)
          _ = 16 * Y ^ 4 := by rw [hYdef]; ring)
      (show 1 ≤ Y by omega) (show (final C₀ n p).L + 2 ≤ 3 * Y by omega)
    have s1 : (13 * fqM (rowLay C₀ n p i).F.R (rowLay C₀ n p i).F.pz (rowLay C₀ n p i).F.o ^ 3).size ≤
        49 + 12 * t + 1 := by
      refine size_le_of_le (c := 13 * 32768 ^ 3) ?_ (by norm_num) hYdef
      calc 13 * fqM (rowLay C₀ n p i).F.R (rowLay C₀ n p i).F.pz (rowLay C₀ n p i).F.o ^ 3
          ≤ 13 * (32768 * Y ^ 4) ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq1 3)
        _ = 13 * 32768 ^ 3 * Y ^ 12 := by ring
    -- the cube of the label count
    have s2 : (64 * ((rowLay C₀ n p i).R.s + (rowLay C₀ n p i).R.L + 1) ^ 3).size ≤ 11 + 3 * t + 1 := by
      refine size_le_of_le (c := 1728) ?_ (by norm_num) hYdef
      have h3 : (rowLay C₀ n p i).R.s + (rowLay C₀ n p i).R.L + 1 ≤ 3 * Y := by
        show (final C₀ n p).drop (i + 1) + (final C₀ n p).L + 1 ≤ 3 * Y
        omega
      calc 64 * ((rowLay C₀ n p i).R.s + (rowLay C₀ n p i).R.L + 1) ^ 3 ≤ 64 * (3 * Y) ^ 3 :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h3 3)
        _ = 1728 * Y ^ 3 := by ring
    -- the prefix's numbers
    have hr1 := rwM_le (rowLay C₀ n p i).R (rowLay C₀ n p i).D.q (rowLay C₀ n p i).D.m
      (rowLay C₀ n p i).D.u (rowLay C₀ n p i).D.ok (rowLay C₀ n p i).D.o hY1 hWY
      (show dim (final C₀ n p) i ≤ Y by omega) (show (final C₀ n p).drop (i + 1) ≤ Y by omega) hLY
      (show SubcubicFile.rowQ n p ≤ Y by omega) hqY hBY (show (final C₀ n p).K₁ ≤ Y by omega)
      (show (final C₀ n p).K₂ ≤ Y by omega) rfl rfl le1 le2 le3
      (show 2 * RecordRowKinds.Aq (final C₀ n p) i (SubcubicFile.rowQ n p) ≤ 16 * Y by omega)
      (by
        show 2 ^ (2 * RecordRowKinds.Aq (final C₀ n p) i (SubcubicFile.rowQ n p)) ≤ 1024 * Y ^ 6
        calc 2 ^ (2 * RecordRowKinds.Aq (final C₀ n p) i (SubcubicFile.rowQ n p)) ≤ 2 ^ (6 * t + 10) :=
              Nat.pow_le_pow_right (by norm_num) (by omega)
          _ = 1024 * Y ^ 6 := by rw [hYdef]; ring)
      (show 0 ≤ Y by omega) (show 1 ≤ Y by omega) (show 2 ≤ Y by omega)
      (show 2 + (final C₀ n p).drop (i + 1) ≤ 3 * Y by omega)
      (show 3 + (final C₀ n p).drop (i + 1) + ((final C₀ n p).K₁ + (final C₀ n p).K₂ + 0 + 1) ≤ 7 * Y by
        omega)
    have s3 : (17 * rwM (rowLay C₀ n p i).R (rowLay C₀ n p i).D.q (rowLay C₀ n p i).D.m
        (rowLay C₀ n p i).D.u (rowLay C₀ n p i).D.ok (rowLay C₀ n p i).D.o).size ≤ 31 + 6 * t + 1 := by
      refine size_le_of_le (c := 17 * 67108864) ?_ (by norm_num) hYdef
      calc 17 * rwM (rowLay C₀ n p i).R (rowLay C₀ n p i).D.q (rowLay C₀ n p i).D.m
            (rowLay C₀ n p i).D.u (rowLay C₀ n p i).D.ok (rowLay C₀ n p i).D.o ≤ 17 * (67108864 * Y ^ 6) :=
            Nat.mul_le_mul_left _ hr1
        _ = 17 * 67108864 * Y ^ 6 := by ring
    -- the wire offsets
    have s4 : ((rowLay C₀ n p i).F.o + (rowLay C₀ n p i).F.R.nQ + (rowLay C₀ n p i).R.W +
        (rowLay C₀ n p i).D.o).size ≤ 11 + 3 * t + 1 := by
      refine size_le_of_le (c := 2048) ?_ (by norm_num) hYdef
      have hn := nQ_le (rowLay C₀ n p i).F.R hY1 (show (final C₀ n p).drop (i + 1) ≤ Y by omega) hLY
      have y1 := ypow_le hY1 (a := 1) (b := 3) (by norm_num)
      have y2 := ypow_le hY1 (a := 2) (b := 3) (by norm_num)
      have ho : (rowLay C₀ n p i).F.o ≤ 3 * Y := show (final C₀ n p).L + 2 ≤ 3 * Y by omega
      have hw : (rowLay C₀ n p i).R.W ≤ 1000 * Y ^ 2 := hWY
      have hd : (rowLay C₀ n p i).D.o ≤ 7 * Y :=
        show 3 + (final C₀ n p).drop (i + 1) + ((final C₀ n p).K₁ + (final C₀ n p).K₂ + 0 + 1) ≤ 7 * Y by
          omega
      linarith
    have k1 : (rowLay C₀ n p i).KM ≤ t := sK
    have k2 : (rowLay C₀ n p i).A ≤ 3 * t + 4 := hA
    have k3 : (rowLay C₀ n p i).P.size ≤ t := sP
    unfold rowFitW
    omega


end W5bn

end RowTwin

end RandomSubcubic

end LinearQuerySynthesis


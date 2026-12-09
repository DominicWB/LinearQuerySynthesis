import LinearQuerySynthesis.Consistency.ElemJ1V5Iface

/-! # Theorem J.1 in elementary gates: polynomial bounds on the wires and gates -/

/-!
* `PolyB f`: `f n p ≤ c (n + p + 1)^k` for natural `c, k`; closure under constants, the variables,
  sums, products, powers, `Nat.clog 2`, the shift `p ↦ p + 1` and pointwise domination.
* `levels_poly`, `trunc_poly`, `precision_poly`, `gbit_poly`, `maxSteps_poly`: the public schedule.
* **`size_le`**, **`size_poly`**: the size of the configuration `final C₀ n p` (the `size` parameter of `TopSpecT`: label, record and gate widths, grid and phase widths, levels, terminal dimension and
  rounds, total walk length) is at most an explicit polynomial `sizeB C₀ n p` in `n + p + 1`
  (constants depending on `C₀`). Uses `PublicDepth.linear`, `RecursiveSchedule.input_width`,
  `PublicDepth.terminal_range`, `ScheduledBank.stage_bounds` (walk length at most
  `maxSteps C₀ n`) and the prime bound of `RecursiveSchedule.primeExists`.
* **`acap_poly`**: the address bound `RecordRoot.Acap` of `RecordRoot.sched_address`.
* **`counts_poly`**: for the `TopSpecT` constants `cW, kW` and the
  rotation-synthesis constants `crz, e`, the wire bound `WXB` and gate bound `GXB` of the one-call
  circuit (`TopSpecT` counts at `(n, p+1)`, rotation words of length at most `crz (p + 6 + Mx)^e`, the
  reversible address computation of every query) and those of the three-call circuit
  (`3 WXB + 9`, `3 GXB + 608 WXB + 1762`) are at most `c (n + p + 1)^k`.
-/

namespace LinearQuerySynthesis.RandomSubcubic.ElemJ1
noncomputable section
open OracleRecords RecursiveSchedule RecordPrecision

/-! ### Polynomial bounds -/

/-- **`f` is polynomially bounded** in `n + p + 1`. -/
def PolyB (f : ℕ → ℕ → ℕ) : Prop := ∃ c k : ℕ, ∀ n p, f n p ≤ c * (n + p + 1) ^ k

namespace PolyB

theorem mono {f g : ℕ → ℕ → ℕ} (hg : PolyB g) (h : ∀ n p, f n p ≤ g n p) : PolyB f := by
  obtain ⟨c, k, hc⟩ := hg
  exact ⟨c, k, fun n p => (h n p).trans (hc n p)⟩

theorem const (a : ℕ) : PolyB fun _ _ => a := ⟨a, 0, fun n p => by simp⟩

theorem var_n : PolyB fun n _ => n := ⟨1, 1, fun n p => by simp; omega⟩

theorem var_p : PolyB fun _ p => p := ⟨1, 1, fun n p => by simp; omega⟩

theorem add {f g : ℕ → ℕ → ℕ} (hf : PolyB f) (hg : PolyB g) : PolyB fun n p => f n p + g n p := by
  obtain ⟨a, i, ha⟩ := hf
  obtain ⟨b, j, hb⟩ := hg
  refine ⟨a + b, max i j, fun n p => ?_⟩
  have hZ : 1 ≤ n + p + 1 := by omega
  have h1 : (n + p + 1) ^ i ≤ (n + p + 1) ^ max i j := Nat.pow_le_pow_right hZ (le_max_left _ _)
  have h2 : (n + p + 1) ^ j ≤ (n + p + 1) ^ max i j := Nat.pow_le_pow_right hZ (le_max_right _ _)
  calc f n p + g n p ≤ a * (n + p + 1) ^ i + b * (n + p + 1) ^ j :=
        Nat.add_le_add (ha n p) (hb n p)
    _ ≤ a * (n + p + 1) ^ max i j + b * (n + p + 1) ^ max i j :=
        Nat.add_le_add (Nat.mul_le_mul_left _ h1) (Nat.mul_le_mul_left _ h2)
    _ = (a + b) * (n + p + 1) ^ max i j := by ring

theorem mul {f g : ℕ → ℕ → ℕ} (hf : PolyB f) (hg : PolyB g) : PolyB fun n p => f n p * g n p := by
  obtain ⟨a, i, ha⟩ := hf
  obtain ⟨b, j, hb⟩ := hg
  refine ⟨a * b, i + j, fun n p => ?_⟩
  calc f n p * g n p ≤ (a * (n + p + 1) ^ i) * (b * (n + p + 1) ^ j) :=
        Nat.mul_le_mul (ha n p) (hb n p)
    _ = a * b * (n + p + 1) ^ (i + j) := by ring

theorem pow {f : ℕ → ℕ → ℕ} (hf : PolyB f) (m : ℕ) : PolyB fun n p => f n p ^ m := by
  induction m with
  | zero => exact (const 1).mono fun n p => by simp
  | succ m ih => exact (ih.mul hf).mono fun n p => by rw [pow_succ]

theorem shift {f : ℕ → ℕ → ℕ} (hf : PolyB f) : PolyB fun n p => f n (p + 1) := by
  obtain ⟨a, i, ha⟩ := hf
  refine ⟨a * 2 ^ i, i, fun n p => ?_⟩
  calc f n (p + 1) ≤ a * (n + (p + 1) + 1) ^ i := ha n (p + 1)
    _ ≤ a * (2 * (n + p + 1)) ^ i := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = a * 2 ^ i * (n + p + 1) ^ i := by rw [mul_pow]; ring

theorem clog {f : ℕ → ℕ → ℕ} (hf : PolyB f) : PolyB fun n p => Nat.clog 2 (f n p) :=
  hf.mono fun _ _ => Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le

end PolyB

/-! ### The public schedule -/

/-- The constant of the precision offset of the fixed terminal. -/
abbrev Clip : ℕ :=
  Nat.clog 2 (RecursiveAccuracy.lipBound (FixedTerminal.rounds PublicDepth.cutoff) + 33)

theorem rounds_cutoff : FixedTerminal.rounds PublicDepth.cutoff = 65538 := by
  change 2 * (Nat.sqrt (32768 ^ 2) + 1) = 65538
  rw [Nat.sqrt_eq']

theorem levels_le (n : ℕ) : PublicDepth.levels n ≤ 131072 * n := PublicDepth.linear n

theorem levels_poly : PolyB fun n _ => PublicDepth.levels n :=
  ((PolyB.const 131072).mul PolyB.var_n).mono fun n _ => levels_le n

theorem trunc_le (n p : ℕ) : trunc n p ≤ p + Clip + 131072 * n + 4 := by
  have h := input_width n p
  have hl : Nat.clog 2 (PublicDepth.levels n + 1) ≤ PublicDepth.levels n + 1 :=
    Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have hj := levels_le n
  show trunc n p ≤ p + Nat.clog 2
    (RecursiveAccuracy.lipBound (FixedTerminal.rounds PublicDepth.cutoff) + 33) + 131072 * n + 4
  omega

theorem trunc_poly : PolyB fun n p => trunc n p :=
  ((((PolyB.var_p.add (PolyB.const Clip)).add ((PolyB.const 131072).mul PolyB.var_n)).add
    (PolyB.const 4))).mono fun n p => trunc_le n p

theorem precision_poly : PolyB fun n p => precision n p :=
  (PolyB.var_n.add trunc_poly).mono fun _ _ => le_rfl

theorem npow_poly (a m : ℕ) : PolyB fun n _ => a * (n + 1) ^ m :=
  (PolyB.const a).mul ((PolyB.var_n.add (PolyB.const 1)).pow m)

theorem gbit_poly (C₀ : ℕ) : PolyB fun n _ => RecordRoot.Gbit C₀ n :=
  (npow_poly (11 * C₀ * (4 ^ 12 * 27)) 16).mono fun _ _ => le_rfl

theorem maxSteps_poly (C₀ : ℕ) : PolyB fun n _ => ScheduledBank.maxSteps C₀ n :=
  (npow_poly (C₀ * (4 ^ 12 * 27)) 15).mono fun _ _ => le_rfl

theorem prime_le (n L : ℕ) : prime n L ≤ 2 ^ (n + L + 2) := by
  have h := (Nat.find_spec (primeExists n L)).2.1
  have h1 : 2 ^ n ≤ 2 ^ (n + L) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : L < 2 ^ L := Nat.lt_two_pow_self
  have h3 : 2 ^ L ≤ 2 ^ (n + L) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have e : 2 ^ (n + L + 2) = 4 * 2 ^ (n + L) := by rw [pow_add]; ring
  show Nat.find (primeExists n L) ≤ _
  omega

/-! ### The size of the configuration -/

/-- **The size bound**: a polynomial expression in `n`, `p` (through `precision n p`,
`trunc n p`, `levels n`), the walk constant and two absolute constants. -/
def sizeB (C₀ n p : ℕ) : ℕ :=
  PublicDepth.levels n + 2 ^ 30 + trunc n p + (2 * precision n p + 3) + (2 * precision n p + 2) +
    (5 * bits (precision n p) + 2 + RecordRoot.Gbit C₀ n) + bits (precision n p) +
    2 * bits (precision n p) + (n + trunc n p + 2) + 2 * bits (precision n p) +
    bits (precision n p) + (bits (precision n p) + 2 * (2 * precision n p + 3)) + 65538 +
    PublicDepth.levels n * ScheduledBank.maxSteps C₀ n

/-- **The size of the configuration of Theorem J.1 is at most `sizeB`.** -/
theorem size_le (C₀ n p : ℕ) :
    size (final C₀ n p) PublicDepth.cutoff (ScheduledBank.steps (scheduled C₀ n p) C₀) ≤
      sizeB C₀ n p := by
  have hd₀ : (final C₀ n p).d₀ ≤ 2 ^ 30 :=
    (PublicDepth.terminal_range (ScheduledBank.pad (config n p) C₀ n) n).2
  have hK₂ : (final C₀ n p).K₂ ≤ 5 * bits (precision n p) + 2 + RecordRoot.Gbit C₀ n := by
    have hw := ScheduledBank.wordBits_bound C₀ n
    change max (5 * bits (precision n p) + 2) (ScheduledBank.wordBits C₀ n) ≤ _
    change ScheduledBank.wordBits C₀ n ≤ RecordRoot.Gbit C₀ n at hw
    omega
  have hQ : Nat.clog 2 (final C₀ n p).Q = 2 * bits (precision n p) :=
    Nat.clog_pow 2 _ (by norm_num)
  have hP : Nat.clog 2 (final C₀ n p).prime ≤ n + trunc n p + 2 :=
    Nat.clog_le_of_le_pow (prime_le n (trunc n p))
  have hS : ∑ i ∈ Finset.range (final C₀ n p).J, ScheduledBank.steps (scheduled C₀ n p) C₀ i ≤
      PublicDepth.levels n * ScheduledBank.maxSteps C₀ n := by
    have h : ∀ i ∈ Finset.range (PublicDepth.levels n),
        ScheduledBank.steps (scheduled C₀ n p) C₀ i ≤ ScheduledBank.maxSteps C₀ n :=
      fun i hi => (ScheduledBank.stage_bounds (config n p) C₀ n i (Finset.mem_range.1 hi)).2.1
    have h2 := Finset.sum_le_sum h
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at h2
    exact h2
  have hr := rounds_cutoff
  unfold size sizeB
  change PublicDepth.levels n + (final C₀ n p).d₀ + trunc n p + (2 * precision n p + 3) +
    (2 * precision n p + 2) + (final C₀ n p).K₂ + bits (precision n p) +
    Nat.clog 2 (final C₀ n p).Q + Nat.clog 2 (final C₀ n p).prime + 2 * bits (precision n p) +
    bits (precision n p) + (bits (precision n p) + 2 * (2 * precision n p + 3)) +
    FixedTerminal.rounds PublicDepth.cutoff +
    ∑ i ∈ Finset.range (final C₀ n p).J, ScheduledBank.steps (scheduled C₀ n p) C₀ i ≤ _
  omega

theorem bits_poly {f : ℕ → ℕ → ℕ} (hf : PolyB f) : PolyB fun n p => bits (f n p) :=
  (((PolyB.const 4).mul hf).add (PolyB.const 16)).mono fun _ _ => le_rfl

theorem sizeB_poly (C₀ : ℕ) : PolyB (sizeB C₀) := by
  have ha := precision_poly
  have hL := trunc_poly
  have hJ := levels_poly
  have hb := bits_poly ha
  have h2a : PolyB fun n p => 2 * precision n p := (PolyB.const 2).mul ha
  have h2b : PolyB fun n p => 2 * bits (precision n p) := (PolyB.const 2).mul hb
  refine (((((((((((((hJ.add (PolyB.const (2 ^ 30))).add hL).add (h2a.add (PolyB.const 3))).add
    (h2a.add (PolyB.const 2))).add ((((PolyB.const 5).mul hb).add (PolyB.const 2)).add
      (gbit_poly C₀))).add hb).add h2b).add ((PolyB.var_n.add hL).add (PolyB.const 2))).add
    h2b).add hb).add (hb.add ((PolyB.const 2).mul (h2a.add (PolyB.const 3))))).add
    (PolyB.const 65538)).add (hJ.mul (maxSteps_poly C₀))).mono fun _ _ => le_rfl

/-- **Polynomial size of the Theorem J.1 configuration in `n + p`.** -/
theorem size_poly (C₀ : ℕ) : PolyB fun n p =>
    size (final C₀ n p) PublicDepth.cutoff (ScheduledBank.steps (scheduled C₀ n p) C₀) :=
  (sizeB_poly C₀).mono fun n p => size_le C₀ n p

/-! ### The address width -/

theorem V_poly : PolyB fun n p => RecordRoot.V n p :=
  (((((PolyB.var_n.add PolyB.var_p).add (PolyB.const Clip)).add
    ((PolyB.const 131072).mul PolyB.var_n)).add (PolyB.const 8))).mono fun _ _ => le_rfl

theorem acap_poly (C₀ : ℕ) : PolyB fun n p => RecordRoot.Acap C₀ n p := by
  have hV := V_poly
  have hG := gbit_poly C₀
  have h4V : PolyB fun n p => 4 * RecordRoot.V n p + 16 :=
    ((PolyB.const 4).mul hV).add (PolyB.const 16)
  have hGscr : PolyB fun n p => RecordRoot.Gscr C₀ n p :=
    ((((PolyB.const 2).mul (((PolyB.const 2).mul hV).add (PolyB.const 2))).add
      ((((PolyB.const 5).mul h4V).add (PolyB.const 2)).add hG)).add
      ((PolyB.const 2).mul h4V)).mono fun _ _ => le_rfl
  have hGround : PolyB fun n p => RecordRoot.Ground C₀ n p :=
    ((((((PolyB.const 3).mul hV).add (PolyB.const 3)).add
      ((((PolyB.const 2).mul hV).add (PolyB.const 3)).mul (hV.add (PolyB.const 1)))).add
      ((PolyB.const 2).mul hGscr))).mono fun _ _ => le_rfl
  have hn := PolyB.var_n
  exact ((((((PolyB.const 2).mul ((PolyB.const 131072).mul hn)).add (PolyB.const 2)).mul
    (PolyB.const 8)).add (PolyB.const 1)).add hn |>.add
      ((((PolyB.const 131072).mul hn).add (PolyB.const 1)).mul hGround)).mono fun _ _ => le_rfl

/-! ### The counts of the elementary circuit of Theorem J.1 -/

section Counts

variable (C₀ cW kW crz e : ℕ)

/-- The `TopSpecT` bound (at target `t = p + 5`) on the gate-field, register and pool wires at
`(n, p + 1)`. -/
def MxB (n p : ℕ) : ℕ :=
  cW * (size (final C₀ n (p + 1)) PublicDepth.cutoff
    (ScheduledBank.steps (scheduled C₀ n (p + 1)) C₀) + (p + 5) + 1) ^ kW

/-- The bound on the length of the rotation words at `(n, p + 1)`. -/
def LwB (n p : ℕ) : ℕ := crz * (p + 6 + MxB C₀ cW kW n p) ^ e

/-- The bound on the address width at `(n, p + 1)`. -/
def AB (n p : ℕ) : ℕ := RecordRoot.Acap C₀ n (p + 1)

/-- The bound on the width of the word buffer at `(n, p + 1)`. -/
def KB (n p : ℕ) : ℕ := (final C₀ n (p + 1)).K₁ + (final C₀ n (p + 1)).K₂ + MxB C₀ cW kW n p

/-- The number of queries of one call at `(n, p + 1)`. -/
def QB (n : ℕ) : ℕ := 28 * PublicDepth.levels n + 2 * (2 * 65538 + 1)

/-- **The wire bound of the one-call circuit**: register and pool wires, the word buffer, the
address arithmetic (padding, Bennett work wires and the address), the response. -/
def WXB (n p : ℕ) : ℕ :=
  MxB C₀ cW kW n p + (KB C₀ cW kW n p + (MxB C₀ cW kW n p * AB C₀ n p +
    (Elem.convG (MxB C₀ cW kW n p) (AB C₀ n p + 1) + AB C₀ n p))) + 1

/-- **The gate bound of the one-call circuit**: the gates of the `TopSpecT` implementation and, per query,
the address computation and its inverse. -/
def GXB (n p : ℕ) : ℕ :=
  MxB C₀ cW kW n p * (LwB C₀ cW kW crz e n p + 1) +
    QB n * (2 * (19 * (3 * KB C₀ cW kW n p +
      (4 * Elem.convG (MxB C₀ cW kW n p) (AB C₀ n p + 1) + AB C₀ n p)) + 7 + KB C₀ cW kW n p))

theorem MxB_poly : PolyB (MxB C₀ cW kW) :=
  ((PolyB.const cW).mul ((((size_poly C₀).shift.add (PolyB.var_p.add (PolyB.const 5))).add
    (PolyB.const 1)).pow kW)).mono fun _ _ => le_rfl

theorem K₁_poly : PolyB fun n p => (final C₀ n p).K₁ :=
  (((PolyB.const 2).mul precision_poly).add (PolyB.const 2)).mono fun _ _ => le_rfl

theorem K₂_poly : PolyB fun n p => (final C₀ n p).K₂ :=
  ((((PolyB.const 5).mul (bits_poly precision_poly)).add (PolyB.const 2)).add
    (gbit_poly C₀)).mono fun n p => by
    have hw := ScheduledBank.wordBits_bound C₀ n
    change max (5 * bits (precision n p) + 2) (ScheduledBank.wordBits C₀ n) ≤ _
    change ScheduledBank.wordBits C₀ n ≤ RecordRoot.Gbit C₀ n at hw
    omega

theorem convG_poly {f g : ℕ → ℕ → ℕ} (hf : PolyB f) (hg : PolyB g) :
    PolyB fun n p => Elem.convG (f n p) (g n p) :=
  ((PolyB.const 2).add (((PolyB.const 6).mul (hg.pow 2)).mul
    (((PolyB.const 3).mul hf).add (PolyB.const 1)))).mono fun _ _ => le_rfl

theorem WXB_poly : PolyB (WXB C₀ cW kW) := by
  have hM := MxB_poly C₀ cW kW
  have hA : PolyB (AB C₀) := (acap_poly C₀).shift
  have hK : PolyB (KB C₀ cW kW) := (((K₁_poly C₀).shift.add (K₂_poly C₀).shift).add hM).mono
    fun _ _ => le_rfl
  exact ((hM.add (hK.add ((hM.mul hA).add ((convG_poly hM (hA.add (PolyB.const 1))).add hA)))).add
    (PolyB.const 1)).mono fun _ _ => le_rfl

theorem GXB_poly : PolyB (GXB C₀ cW kW crz e) := by
  have hM := MxB_poly C₀ cW kW
  have hA : PolyB (AB C₀) := (acap_poly C₀).shift
  have hK : PolyB (KB C₀ cW kW) := (((K₁_poly C₀).shift.add (K₂_poly C₀).shift).add hM).mono
    fun _ _ => le_rfl
  have hL : PolyB (LwB C₀ cW kW crz e) :=
    ((PolyB.const crz).mul (((PolyB.var_p.add (PolyB.const 6)).add hM).pow e)).mono
      fun _ _ => le_rfl
  have hQ : PolyB fun n _ => QB n :=
    (((PolyB.const 28).mul levels_poly).add (PolyB.const (2 * (2 * 65538 + 1)))).mono
      fun _ _ => le_rfl
  exact ((hM.mul (hL.add (PolyB.const 1))).add (hQ.mul ((PolyB.const 2).mul
    (((((PolyB.const 19).mul (((PolyB.const 3).mul hK).add
      (((PolyB.const 4).mul (convG_poly hM (hA.add (PolyB.const 1)))).add hA))).add
      (PolyB.const 7)).add hK))))).mono fun _ _ => le_rfl

/-- **Polynomial gate and wire bounds for the one-call and three-call circuits**: the wires (`3 WXB + 9`) and gates of the
three-call circuit and the gates of the one-call circuit are at most `c (n + p + 1)^k`, with `c, k`
depending on the walk constant `C₀`, the `TopSpecT` constants `cW, kW` and the rotation-synthesis constants
`crz, e`. -/
theorem counts_poly : ∃ c k : ℕ, ∀ n p : ℕ,
    3 * WXB C₀ cW kW n p + 9 ≤ c * (n + p + 1) ^ k ∧
    GXB C₀ cW kW crz e n p ≤ c * (n + p + 1) ^ k ∧
    3 * GXB C₀ cW kW crz e n p + 608 * WXB C₀ cW kW n p + 1762 ≤ c * (n + p + 1) ^ k := by
  have hW := WXB_poly C₀ cW kW
  have hG := GXB_poly C₀ cW kW crz e
  have h1 : PolyB fun n p => 3 * WXB C₀ cW kW n p + 9 := ((PolyB.const 3).mul hW).add (PolyB.const 9)
  have h3 : PolyB fun n p => 3 * GXB C₀ cW kW crz e n p + 608 * WXB C₀ cW kW n p + 1762 :=
    (((PolyB.const 3).mul hG).add ((PolyB.const 608).mul hW)).add (PolyB.const 1762)
  obtain ⟨c, k, h⟩ := (h1.add hG).add h3
  refine ⟨c, k, fun n p => ?_⟩
  have h' := h n p
  beta_reduce at h'
  generalize WXB C₀ cW kW n p = w at h' ⊢
  generalize GXB C₀ cW kW crz e n p = g at h' ⊢
  generalize c * (n + p + 1) ^ k = z at h' ⊢
  refine ⟨?_, ?_, ?_⟩
  · exact le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _) h')
  · exact le_trans (Nat.le_add_left _ _) (le_trans (Nat.le_add_right _ _) h')
  · exact le_trans (Nat.le_add_left _ _) h'

end Counts

end
end LinearQuerySynthesis.RandomSubcubic.ElemJ1

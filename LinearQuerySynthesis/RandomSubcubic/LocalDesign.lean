import LinearQuerySynthesis.RandomSubcubic.TwirlChannel
import LinearQuerySynthesis.RandomSubcubic.PublicCutoff
import LinearQuerySynthesis.RandomSubcubic.TraceQC

/-! # Local endpoint: published design + Haar tail imply the executable screen

The moment is computed on the exact target after the candidate word. The
conditional Haar-tail/design hypotheses concern that same target. The result
`mean` has precisely the unnormalised form used in `Certified.Hyp.meanMoment`.
The stronger absolute cutoff below makes the exponentially small Haar term at
most 64^-t; it is only an asymptotic cutoff, not a practical parameter choice.
-/
namespace LinearQuerySynthesis.RandomSubcubic.LocalDesign
open Matrix MeasureTheory HaarCutoff TwirlChannel TwirlTrace ScreenMatrix Exec Filter
open scoped Matrix Matrix.Norms.L2Operator Topology

/-- An explicit Haar-tail threshold. The public local-walk theorem can impose a
separate dimension restriction. Neither condition depends on the target. -/
def cutoff : ℕ := 2^20

theorem strong_cutoff_exists : ∃ q₀ : ℕ, ∀ q ≥ q₀, ∀ s : ℕ, 0 < s → s ≤ q →
    Real.exp (-(q:ℝ)/1024) ≤ 1 / 64^(order s) :=
  ⟨cutoff, fun _ hq _ hs hsq => PublicCutoff.tail hq hs hsq⟩

variable {W Ω : Type} [MeasurableSpace Ω] {q s k g : ℕ}

/-- The two bases have different laws: `words` with its uniform distribution,
and the reference `Q` drawn from μ. No independence across different targets
is assumed here. -/
structure Setup (W Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (q s k g : ℕ) where
  words : List W
  nonempty : 0 < words.length
  word : W → Matrix (Fin q) (Fin q) ℂ
  Q : Ω → Matrix (Fin q) (Fin q) ℂ
  P : Matrix (Fin s) (Fin q) ℂ
  Y : Matrix (Fin q) (Fin s) ℂ
  proj : P*Pᴴ = 1
  Ybound : ‖Y‖ ≤ 1
  Qbound : ∀ z, ‖Q z‖ ≤ 1
  spos : 0 < s
  size : s ≤ q
  k_eq : k = Nat.clog 2 (s+1)
  order_eq : g+1 = 3*k
  meas : MeasurableSet {z | 1/8 < ‖P*Q z*Y‖}
  integral : ∀ X, Integrable (fun z => Channels.conjMap (tensor (Q z) (g+1)) X) μ
  haar : μ.real {z | 1/8 < ‖P*Q z*Y‖} ≤ Real.exp (-(q:ℝ)/1024)
  design : Channels.DiamondNormLE
    (walkTwirl (fun i : Fin words.length => word (words.get i)) (g+1) -
     lawTwirl μ Q (g+1) integral) (twirlTolerance s (g+1))

variable {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem mean (S : Setup W Ω μ q s k g) (hq : cutoff ≤ q) :
    (64:ℝ)^(3*k) * (S.words.map fun w => moment (S.P*S.word w*S.Y) (3*k)).sum ≤
      (2*(s:ℝ)+1)*S.words.length := by
  let t := g+1
  have ht : t = order s := by simp only [t, order, S.order_eq, S.k_eq]
  have htail := PublicCutoff.tail hq S.spos S.size
  rw [← ht] at htail
  have hP : ‖S.P‖ ≤ 1 := by
    have h1 := Matrix.l2_opNorm_conjTranspose_mul_self (1 : Matrix (Fin s) (Fin s) ℂ)
    rw [Matrix.conjTranspose_one, Matrix.one_mul] at h1
    have h1le : ‖(1 : Matrix (Fin s) (Fin s) ℂ)‖ ≤ 1 := by nlinarith
    have h := Matrix.l2_opNorm_conjTranspose_mul_self S.Pᴴ
    rw [Matrix.conjTranspose_conjTranspose, S.proj, Matrix.l2_opNorm_conjTranspose] at h
    nlinarith [norm_nonneg S.P]
  have hc (z : Ω) : ‖S.P*S.Q z*S.Y‖ ≤ 1 := by
    calc
      _ ≤ ‖S.P*S.Q z‖*‖S.Y‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖S.P‖*‖S.Q z‖)*‖S.Y‖ := mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ 1*1*1 := by gcongr <;> first | exact S.Qbound z | exact S.Ybound
      _ = 1 := by norm_num
  have hi : Integrable (fun z => moment (S.P*S.Q z*S.Y) t) μ := by
    have h := ((probe (test S.P g)).integrable_comp (S.integral (tensor (S.Y*S.Yᴴ) t))).re
    exact h.congr (Filter.Eventually.of_forall fun z => point_probe S.P (S.Q z) S.Y g)
  have hH := haar_moment_split μ _ (t := t) (by dsimp [t]; omega) hc hi S.meas
  have : Nonempty (Fin S.words.length) := Fin.pos_iff_nonempty.mp S.nonempty
  have hx : 0 ≤ twirlTolerance s (g+1) := by unfold twirlTolerance; positivity
  have hd := walk_vs_law S.P S.proj S.Y S.Ybound g _ μ S.Q S.integral hx S.design
  simp only [Fintype.card_fin] at hH hd
  rw [← List.sum_ofFn] at hd
  change (List.ofFn (fun i : Fin S.words.length => moment (S.P*S.word S.words[i.val]*S.Y) t)).sum ≤ _ at hd
  rw [List.ofFn_getElem_eq_map S.words (fun w => moment (S.P*S.word w*S.Y) t)] at hd
  have hs : 0 < (s:ℝ) := by exact_mod_cast S.spos
  have hξ : twirlTolerance s t * (s:ℝ)^t = 1/64^t := by
    unfold twirlTolerance; rw [mul_pow]; field_simp
  change _ ≤ (S.words.length : ℝ) * (_ + twirlTolerance s t * (s:ℝ)^t) at hd
  rw [hξ] at hd
  have hH' : (∫ z, moment (S.P*S.Q z*S.Y) t ∂μ) ≤ s*(1/64^t+1/64^t) :=
    hH.trans (mul_le_mul_of_nonneg_left (add_le_add_right (S.haar.trans htail) _) hs.le)
  rw [← S.order_eq]
  change (64:ℝ)^t * _ ≤ _
  calc
    _ ≤ (64:ℝ)^t * ((S.words.length:ℝ) * ((∫ z, moment (S.P*S.Q z*S.Y) t ∂μ) + 1/64^t)) := mul_le_mul_of_nonneg_left hd (by positivity)
    _ ≤ (64:ℝ)^t * ((S.words.length:ℝ) * ((s:ℝ)*(1/64^t+1/64^t) + 1/64^t)) := by gcongr
    _ = _ := by field_simp; ring

private theorem count_mono (xs : List W) (f h : W → Bool)
    (hn : ∀ x ∈ xs, f x = true → h x = true) :
    Screen.badCount f xs ≤ Screen.badCount h xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hb := ih (fun w hw => hn w (List.mem_cons_of_mem x hw))
    have hh := hn x (by simp)
    cases a : f x <;> cases b : h x <;> simp_all [Screen.badCount]; omega

/-- The actual executable screen rejects at most a quarter of ideal words,
and each passing word certifies strict contraction of its exact block. -/
theorem screen (S : Setup W Ω μ q s k g) (hq : cutoff ≤ q) (R : W → QArr s s)
    (herr : ∀ w ∈ S.words, ‖cm (R w).get - S.P*S.word w*S.Y‖ ≤ 1/64) :
    4 * Screen.badCount (fun w => !TraceQC.accepts (R w) (4*k)) S.words ≤ S.words.length ∧
      ∀ w ∈ S.words, TraceQC.accepts (R w) (4*k) = true → ‖S.P*S.word w*S.Y‖ < 1/2 := by
  have hk : 0 < k := by rw [S.k_eq]; exact Nat.clog_pos (by decide) (by have := S.spos; omega)
  have hs : s ≤ 2^k := by
    rw [S.k_eq]
    exact Nat.le_trans (by omega : s ≤ s+1) (Nat.le_pow_clog (by decide) _)
  have hm := mean S hq
  have hideal := word_bad_quarter S.words (fun w => S.P*S.word w*S.Y) k hk
    (by simpa using hs) (by simpa using hm)
  constructor
  · apply Nat.le_trans _ hideal
    apply Nat.mul_le_mul_left _ (count_mono _ _ _ ?_)
    intro w hw h
    simp only [Bool.not_eq_true'] at h
    simp only [decide_eq_true_eq]
    by_contra! h'
    have p := TraceQC.good_passes _ (R w) hk hs h' (herr w hw)
    simp [h] at p
  · intro w hw hp
    exact TraceQC.pass_certifies _ _ (by omega) (herr w hw) hp

end LinearQuerySynthesis.RandomSubcubic.LocalDesign

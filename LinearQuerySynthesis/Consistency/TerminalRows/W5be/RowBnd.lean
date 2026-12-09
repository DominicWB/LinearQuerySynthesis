import LinearQuerySynthesis.Consistency.TerminalRows.W5be.RLoop
import LinearQuerySynthesis.Consistency.TerminalRows.W5af.RowAsmJ
set_option autoImplicit false

/-!
# The numbers of the row reads are small (RowAsmJ pieces 2a, 2b)

For a configuration `C` and a level `i` with `i + 1 ≤ J`:

* `dm_lt`: the divisor `divs C i j` and the modulus `inMod C i j` of each row read `j < L + 2` are
  below `2^(AssembledBit.W C)`, so the read works at `FieldRead.bits = W` (both are at most
  `card C (i + 1) ≤ card C J ≤ 2^D < 2^W`, `RecordRoot.card_mono`, `AssembledBit.caps`);
* `rowW_le` (with the public facts `Pub C i qQ`): the row word width `RecordRowKinds.W C i qQ` is at most
  `500 (L + K + K₁ + K₂ + Q.size + Bbits + D + 1)^2` (`A ≤ 3K + 3`, `clog 2 P ≤ K`,
  `Aq ≤ Bbits + 2D + 4`, `qQ < Q.size`).
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace RowTwin

namespace ReadsR

open OracleRecords

attribute [-instance] Refined.instEnumPiFin

section Card

variable (C : Config) (i : ℕ)

theorem card_succ_eq : card C (i + 1) = WiredPhaseAddressIndex.count C i * card C i := rfl

theorem count_eq : WiredPhaseAddressIndex.count C i =
    (dim C i + C.drop (i + 1) + C.L) *
      (WiredPhaseAddressIndex.low C i * (2 ^ C.K * (2 ^ C.K) ^ C.L)) := by
  simp only [WiredPhaseAddressIndex.count, WiredPhaseAddressIndex.Reg, EncReg, WiredPhaseAddressIndex.low,
    Grid, Scr, WcT, Enum.card_prod, Enum.card_sum, Enum.card_fin, Enum.card_pi, Enum.card_zmod,
    Enum.card_bool]
  ring

theorem low_eq' : WiredPhaseAddressIndex.low C i =
    (2 ^ C.K₁ * (2 ^ C.K₂ * 2 ^ C.K₁) * C.Q * 2) * (2 * (2 ^ C.K₁ * (2 ^ C.K₂ * 2 ^ C.K₁) * C.Q)) *
      ((C.L + 1) * dim C i) := by
  simp only [WiredPhaseAddressIndex.low, Scr, WcT, Enum.card_prod, Enum.card_fin, Enum.card_pi,
    Enum.card_zmod, Enum.card_bool]

theorem low_pos [NeZero C.Q] : 1 ≤ WiredPhaseAddressIndex.low C i := by
  obtain ⟨p1, p2, p3⟩ := RecordRowKinds.cards_pos (C := C) (i := i)
  rw [RecordRowKinds.low_eq]
  exact Nat.mul_pos (Nat.mul_pos p1 p2) p3

theorem Q_le_low [NeZero C.Q] : C.Q ≤ WiredPhaseAddressIndex.low C i := by
  have hd := dimR_pos C.drop C.positive i
  have hQ := NeZero.pos C.Q
  rw [low_eq']
  have ha : 1 ≤ 2 ^ C.K₁ * (2 ^ C.K₂ * 2 ^ C.K₁) := Nat.one_le_iff_ne_zero.2 (by positivity)
  have s1 : C.Q ≤ 2 ^ C.K₁ * (2 ^ C.K₂ * 2 ^ C.K₁) * C.Q * 2 := by nlinarith
  have s2 : 1 ≤ 2 * (2 ^ C.K₁ * (2 ^ C.K₂ * 2 ^ C.K₁) * C.Q) := by nlinarith
  have s3 : 1 ≤ (C.L + 1) * dim C i := Nat.mul_pos (by omega) hd
  exact s1.trans ((Nat.le_mul_of_pos_right _ s2).trans (Nat.le_mul_of_pos_right _ s3))

theorem lowG_pos [NeZero C.Q] : 1 ≤ WiredPhaseAddressIndex.low C i * (2 ^ C.K * (2 ^ C.K) ^ C.L) :=
  Nat.mul_pos (low_pos C i) (Nat.mul_pos (Nat.two_pow_pos _) (Nat.pow_pos (Nat.two_pow_pos _)))

/-- The low part, the grid, and the level-`i` count fit into the count of level `i + 1`. -/
theorem card_lowG [NeZero C.Q] : card C i * (WiredPhaseAddressIndex.low C i * (2 ^ C.K * (2 ^ C.K) ^ C.L)) ≤
    card C (i + 1) := by
  rw [card_succ_eq, count_eq]
  have hd : 0 < dim C i := dimR_pos C.drop C.positive i
  have h1 : 1 ≤ dim C i + C.drop (i + 1) + C.L := by omega
  calc card C i * (WiredPhaseAddressIndex.low C i * (2 ^ C.K * (2 ^ C.K) ^ C.L))
      = 1 * (WiredPhaseAddressIndex.low C i * (2 ^ C.K * (2 ^ C.K) ^ C.L)) * card C i := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1)

theorem X_le_card [NeZero C.Q] : dim C i + C.drop (i + 1) + C.L ≤ card C (i + 1) := by
  rw [card_succ_eq, count_eq]
  have := lowG_pos C i
  have hc := AssembledBit.card_pos C i
  calc dim C i + C.drop (i + 1) + C.L = (dim C i + C.drop (i + 1) + C.L) * 1 * 1 := by ring
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ this) hc

theorem card_le_D [NeZero C.Q] {i : ℕ} (hi : i + 1 ≤ C.J) : card C (i + 1) ≤ 2 ^ AssembledBit.D C :=
  (RecordRoot.card_mono C hi).trans (AssembledBit.caps C).2.2.2.1

theorem D_lt_W : AssembledBit.D C < AssembledBit.W C := by
  unfold AssembledBit.W SignedDivision.width; omega

/-- **The divisors and moduli of the row reads are below `2^W`.** -/
theorem dm_lt [NeZero C.Q] {i : ℕ} (hi : i + 1 ≤ C.J) {j : ℕ} (hj : j < C.L + 2) :
    RecordRowKinds.divs C i j < 2 ^ AssembledBit.W C ∧ RecordRowKinds.inMod C i j < 2 ^ AssembledBit.W C := by
  have hc := AssembledBit.card_pos C i
  have hl := low_pos C i
  have hK : 1 ≤ 2 ^ C.K := Nat.one_le_two_pow
  have hKL : 1 ≤ (2 ^ C.K) ^ C.L := Nat.one_le_pow _ _ hK
  have hcap := (card_lowG C i).trans (card_le_D C hi)
  have hDW : 2 ^ AssembledBit.D C < 2 ^ AssembledBit.W C := Nat.pow_lt_pow_right (by norm_num) (D_lt_W C)
  have hG : (2 ^ C.K) ^ C.L ≤ 2 ^ C.K * (2 ^ C.K) ^ C.L := Nat.le_mul_of_pos_left _ hK
  have hlow : WiredPhaseAddressIndex.low C i * (2 ^ C.K) ^ C.L ≤
      WiredPhaseAddressIndex.low C i * (2 ^ C.K * (2 ^ C.K) ^ C.L) := Nat.mul_le_mul_left _ hG
  have hinD : RecordRowKinds.inDiv C i j ≤ WiredPhaseAddressIndex.low C i * (2 ^ C.K * (2 ^ C.K) ^ C.L) := by
    unfold RecordRowKinds.inDiv
    split_ifs with h0 h1
    · exact lowG_pos C i
    · exact hlow
    · refine le_trans (Nat.mul_le_mul_left _ ?_) hlow
      exact Nat.pow_le_pow_right hK (by omega)
  have hinM : RecordRowKinds.inMod C i j ≤ WiredPhaseAddressIndex.low C i * (2 ^ C.K * (2 ^ C.K) ^ C.L) := by
    unfold RecordRowKinds.inMod
    split_ifs
    · exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.two_pow_pos _) (Nat.pow_pos (Nat.two_pow_pos _)))
    · calc 2 ^ C.K ≤ 2 ^ C.K * (2 ^ C.K) ^ C.L := Nat.le_mul_of_pos_right _ hKL
        _ ≤ _ := Nat.le_mul_of_pos_left _ hl
  constructor
  · unfold RecordRowKinds.divs
    calc card C i * RecordRowKinds.inDiv C i j
        ≤ card C i * (WiredPhaseAddressIndex.low C i * (2 ^ C.K * (2 ^ C.K) ^ C.L)) :=
          Nat.mul_le_mul_left _ hinD
      _ < 2 ^ AssembledBit.W C := lt_of_le_of_lt hcap hDW
  · calc RecordRowKinds.inMod C i j
        ≤ card C i * (WiredPhaseAddressIndex.low C i * (2 ^ C.K * (2 ^ C.K) ^ C.L)) :=
          hinM.trans (Nat.le_mul_of_pos_left _ hc)
      _ < 2 ^ AssembledBit.W C := lt_of_le_of_lt hcap hDW

end Card

/-! ### The row word width -/

section Width

variable (C : Config)

theorem A_le {i qQ : ℕ} (H : RecordRowKinds.Pub C i qQ) : RecordRowKinds.A C ≤ 3 * C.K + 3 := by
  unfold RecordRowKinds.A
  refine Nat.size_le.2 ?_
  have hL := H.LK
  have hP := H.pK
  have hT : 1 ≤ 2 ^ C.K := Nat.one_le_two_pow
  have e : 2 ^ (3 * C.K + 3) = 8 * (2 ^ C.K * 2 ^ C.K * 2 ^ C.K) := by
    rw [show 3 * C.K + 3 = C.K + C.K + C.K + 3 by ring, pow_add, pow_add, pow_add]; ring
  rw [e]
  have h1 : (C.L + 2) * 2 ^ C.K ≤ (2 ^ C.K + 1) * 2 ^ C.K := Nat.mul_le_mul_right _ (by omega)
  have h2 : (2 * C.L + 2) * C.prime * C.prime ≤ (2 * 2 ^ C.K) * 2 ^ C.K * 2 ^ C.K :=
    Nat.mul_le_mul (Nat.mul_le_mul (by omega) hP) hP
  nlinarith

theorem clog_le {i qQ : ℕ} (H : RecordRowKinds.Pub C i qQ) : Nat.clog 2 C.prime ≤ C.K :=
  Nat.clog_le_of_le_pow H.pK

theorem Aq_le [NeZero C.Q] {i qQ : ℕ} (H : RecordRowKinds.Pub C i qQ) (hi : i + 1 ≤ C.J) :
    RecordRowKinds.Aq C i qQ ≤ C.Bbits + 2 * AssembledBit.D C + 4 := by
  unfold RecordRowKinds.Aq
  refine Nat.size_le.2 ?_
  have hcap := card_le_D C hi
  have hc := AssembledBit.card_pos C i
  have hl := low_pos C i
  have hK : 1 ≤ 2 ^ C.K := Nat.one_le_two_pow
  have hKL : 1 ≤ (2 ^ C.K) ^ C.L := Nat.one_le_pow _ _ hK
  have hlG := card_lowG C i
  -- the parts below `T = 2^D`
  have hlow : WiredPhaseAddressIndex.low C i ≤ 2 ^ AssembledBit.D C := by
    refine le_trans ?_ (hlG.trans hcap)
    calc WiredPhaseAddressIndex.low C i = 1 * (WiredPhaseAddressIndex.low C i * 1) := by ring
      _ ≤ _ := Nat.mul_le_mul hc (Nat.mul_le_mul_left _ (Nat.mul_pos (Nat.two_pow_pos _) (Nat.pow_pos (Nat.two_pow_pos _))))
  have hK' : 2 ^ C.K ≤ 2 ^ AssembledBit.D C := by
    refine le_trans ?_ (hlG.trans hcap)
    calc 2 ^ C.K = 1 * (1 * (2 ^ C.K * 1)) := by ring
      _ ≤ _ := Nat.mul_le_mul hc (Nat.mul_le_mul hl (Nat.mul_le_mul_left _ hKL))
  have hX : RecordRowKinds.X C i ≤ 2 ^ AssembledBit.D C := (X_le_card C i).trans hcap
  have hQ : 2 ^ qQ ≤ 2 ^ AssembledBit.D C := by rw [← H.q]; exact (Q_le_low C i).trans hlow
  have hT : 1 ≤ 2 ^ AssembledBit.D C := Nat.one_le_two_pow
  have hB : 1 ≤ 2 ^ C.Bbits := Nat.one_le_two_pow
  have hXs : C.L + C.drop (i + 1) ≤ RecordRowKinds.X C i := by unfold RecordRowKinds.X; omega
  have e : 2 ^ (C.Bbits + 2 * AssembledBit.D C + 4) =
      2 ^ C.Bbits * (2 ^ AssembledBit.D C * 2 ^ AssembledBit.D C) * 16 := by
    rw [show C.Bbits + 2 * AssembledBit.D C + 4 = C.Bbits + (AssembledBit.D C + AssembledBit.D C) + 4 by ring,
      pow_add, pow_add, pow_add]; norm_num
  rw [e]
  unfold RecordRowKinds.bigQ
  generalize 2 ^ AssembledBit.D C = T at *
  generalize 2 ^ C.Bbits = Bb at *
  generalize 2 ^ qQ = q at *
  generalize RecordRowKinds.X C i = X at *
  have m1 : q * (X + 1) ≤ T * (T + 1) := Nat.mul_le_mul hQ (by omega)
  have m2 : (q + 1) * (q + 1) ≤ (T + 1) * (T + 1) := Nat.mul_le_mul (by omega) (by omega)
  have m3 : Bb * ((q + 1) * (q + 1)) ≤ Bb * ((T + 1) * (T + 1)) := Nat.mul_le_mul_left _ m2
  have e1 : T * (T + 1) = T * T + T := by ring
  have e2 : Bb * ((T + 1) * (T + 1)) = Bb * (T * T) + 2 * (Bb * T) + Bb := by ring
  have f1 : T * T ≤ Bb * (T * T) := Nat.le_mul_of_pos_left _ hB
  have f2 : T ≤ T * T := Nat.le_mul_of_pos_left _ hT
  have f3 : Bb * T ≤ Bb * (T * T) := Nat.mul_le_mul_left _ f2
  have f4 : Bb ≤ Bb * T := Nat.le_mul_of_pos_right _ hT
  omega

theorem Ks_eq (qQ : ℕ) : GtC.Ks qQ 1 = qQ + 14 := by simp [GtC.Ks, GtC.sF]

theorem pF_eq : GtC.pF 1 = 14 := by simp [GtC.pF]

/-- **The row word width is quadratic in the small public sizes.** -/
theorem rowW_le [NeZero C.Q] {i qQ : ℕ} (H : RecordRowKinds.Pub C i qQ) (hi : i + 1 ≤ C.J) :
    RecordRowKinds.W C i qQ ≤
      500 * (C.L + C.K + C.K₁ + C.K₂ + C.Q.size + C.Bbits + AssembledBit.D C + 1) ^ 2 := by
  have hA := A_le C H
  have hcl := clog_le C H
  have hAq := Aq_le C H hi
  have hq : qQ + 1 = C.Q.size := by rw [H.q, Nat.size_pow]
  set S1 := C.L + C.K + C.K₁ + C.K₂ + C.Q.size + C.Bbits + AssembledBit.D C + 1 with hS1
  have h1 : 2 * RecordRowKinds.Aq C i qQ ≤ 8 * S1 := by omega
  have h2 : 11 * C.L + 26 ≤ 26 * S1 := by omega
  have h3 := Nat.mul_le_mul h1 h2
  have e : 8 * S1 * (26 * S1) = 208 * S1 ^ 2 := by ring
  have h4 : S1 ≤ S1 ^ 2 := by nlinarith
  unfold RecordRowKinds.W
  rw [Ks_eq, pF_eq]
  omega

end Width

end ReadsR

end RowTwin

end RandomSubcubic

end LinearQuerySynthesis

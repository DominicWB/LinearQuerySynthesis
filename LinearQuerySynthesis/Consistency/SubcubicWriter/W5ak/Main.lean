import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ak.Frame

set_option autoImplicit false

/-! Supporting definitions and lemmas (`E62_len`, `fit_le'`, `le_cT`, `fpW`, `fp_body`, `pinO_twin_lt`, ...). -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace ColTwin

open IBC IBC.LP IBC.LP.TW5 IBC.LP.W5ak SLC TwinRC GateTwin ColumnKinds W5akF W5akR W5akC W5akP W5akA W5akM
open OracleRecords RecursiveSchedule BodyTwin RecordRoot

attribute [-instance] Refined.instEnumPiFin
attribute [local instance] ColKinds.instQ

theorem E62_len (C₀ n p i b aR : ℕ) : (E62 C₀ n p i b aR).length = 62 := by
  rw [E62_eq]; exact Lc_length C₀ n p i b aR 12 (by norm_num)

theorem fit_le' {x Bs C' c T : ℕ} (hx : x ≤ Bs) (hC : C' ≤ c * (T + 1)) : x.size + C' ≤ Bs.size + c * (T + 1) :=
  Nat.add_le_add (W5ak.size_mono hx) hC

theorem le_cT {C' c T : ℕ} (h : C' ≤ c) : C' ≤ c * (T + 1) := le_trans h (Nat.le_mul_of_pos_right _ (by omega))

/-! ## The pins of the offset and of the label -/

/-- The work of a pins twin. -/
theorem fpW {KPc W T M : ℕ} (hW : W ≤ T) (hM : M ≤ T + 4) :
    KPc * (W + 1) ^ 3 + 10 * (M + 2) ≤ (KPc + 100) * (T + 5) ^ 3 := by
  have hX : (W + 1) ^ 3 ≤ (T + 5) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have hX5 : T + 5 ≤ (T + 5) ^ 3 := by
    calc T + 5 = (T + 5) ^ 1 := (pow_one _).symm
      _ ≤ (T + 5) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
  have h1 : KPc * (W + 1) ^ 3 ≤ KPc * (T + 5) ^ 3 := Nat.mul_le_mul_left _ hX
  have e : (KPc + 100) * (T + 5) ^ 3 = KPc * (T + 5) ^ 3 + 100 * (T + 5) ^ 3 := by ring
  omega

/-- A pins twin in the body, at the final environment. -/
theorem fp_body {Tq Tr Tp Tm TA : LProg} {Cq Cr Cp Cm cA jA Ca : ℕ} (hA : PhT TA cA jA) (hq : QuotT Tq Cq)
    (hr : RefsT Tr Cr) (hm : RemT Tm Cm) (hp : RemPT Tp Cp) (C₀ n p i b : ℕ) (hi : i < (final C₀ n p).J)
    (args : List Atom) (pos D M : ℕ) (hargs : ∀ aR, argVals (E62 C₀ n p i b aR) args =
      [(pos : ℤ), (AssembledBit.W (final C₀ n p) : ℤ), (D : ℤ), (M : ℤ), ((selM (final C₀ n p) i + 2 : ℕ) : ℤ),
        (aR : ℤ)])
    (hal : args.length = 6) (hws : ∀ a ∈ args, a.WS 62) (hlm : argsLmax args = 0)
    (hpos : pos ≤ pos₄ (final C₀ n p) (exponent C₀ n p) i b) (hD : D ≤ card (final C₀ n p) (i + 1))
    (hM : M ≤ card (final C₀ n p) (i + 1)) (hM0 : 0 < M) (o : List ℤ)
    (ho : encL (fpV pos (AssembledBit.W (final C₀ n p)) D M (selM (final C₀ n p) i + 2) (regW C₀ n p i)) = o) :
    ∀ aR, PT ((fpP Tq Tr Tp).call 6 62 args) (E62 C₀ n p i b aR) (QR aR (regW C₀ n p i)) o
      ((KP Cq Cr Cp + 100) * (tailSmall C₀ n p i + 5) ^ 3)
      ((b + tailWork C₀ n p i (cA + 125 * ((KP Cq Cr Cp + 100) + KZ Cq Cr Cm Ca)) (jA + 3)).size +
        (cA + 125 * ((KP Cq Cr Cp + 100) + KZ Cq Cr Cm Ca)) * (tailSmall C₀ n p i + 1)) := by
  intro aR
  obtain ⟨_, _, hW, hDT⟩ := small_le hi
  have hcc := card_le hi
  have hsel := selM_le hi
  have hreg : (regW C₀ n p i).length = AssembledBit.W (final C₀ n p) := cRegP_length _ _ _
  have hMW : M ≤ 2 ^ AssembledBit.W (final C₀ n p) := le_of_lt (lt_W (final C₀ n p) hi hM)
  have h := W5ak.pt_call (L := E62 C₀ n p i b aR) (Q := QR aR (regW C₀ n p i))
    (fp_pt hq hr hp pos (AssembledBit.W (final C₀ n p)) D M (selM (final C₀ n p) i + 2) aR (regW C₀ n p i) hreg
      W_pos hM0 hMW) args hal (by rw [E62_len]; exact hws) (fun m hm => ⟨hargs aR, hm.2⟩) (fun _ _ => rfl)
  refine pt_eq (pt_mono h (fpW hW (by omega)) (max_le ?_ (by rw [hlm]; exact Nat.zero_le _))) ho
  have hroom := room hA hq hr hm (KP Cq Cr Cp + 100) C₀ n p i b hi (Ca := Ca)
  have hX : (AssembledBit.W (final C₀ n p) + 1) ^ 3 ≤ (tailSmall C₀ n p i + 5) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have hK : KP Cq Cr Cp * (AssembledBit.W (final C₀ n p) + 1) ^ 3 ≤
      (KP Cq Cr Cp + 100 + KF Cq Cr Cm) * (tailSmall C₀ n p i + 5) ^ 3 :=
    le_trans (Nat.mul_le_mul_left _ hX) (Nat.mul_le_mul_right _ (by omega))
  have hKZ : 1000 ≤ KZ Cq Cr Cm Ca := by unfold KZ; omega
  exact frB_fit (roomx hpos hK hroom) (hD.trans hcc) (hM.trans hcc) (mulT (by omega) hDT)

/-- **The offset word** `pinO b`, below the top level. -/
theorem pinO_twin_lt : ∃ (T : LProg) (c j : ℕ), ∀ (C₀ n p i b : ℕ), i < (final C₀ n p).J →
    IsTwin T 27 (fun xs _ => xs = partArgs C₀ n p i b)
      (fun _ _ => encL (pinO (final C₀ n p) (exponent C₀ n p) i b))
      (fun _ => tailWork C₀ n p i c j) (fun _ => (b + tailWork C₀ n p i c j).size + c * (tailSmall C₀ n p i + 1)) := by
  obtain ⟨TA, cA, jA, hA⟩ := phT_ex
  obtain ⟨Taf, Ca, haf⟩ := afT_ex
  obtain ⟨Tq, Cq, hq⟩ := quotT_ex
  obtain ⟨Tr, Cr, hr⟩ := refsT_ex
  obtain ⟨Tm, Cm, hm⟩ := remT_ex
  obtain ⟨Tp, Cp, hp⟩ := remPT_ex
  refine ⟨preP TA Taf Tq Tr Tm ((fpP Tq Tr Tp).call 6 62 [av 55, av 19, av 37, av 7, av 45, av 49]),
    cA + 125 * ((KP Cq Cr Cp + 100) + KZ Cq Cr Cm Ca), jA + 3, fun C₀ n p i b hi => ?_⟩
  obtain ⟨_, _, r3, r4, _, _⟩ := reads_le (final C₀ n p) i
  obtain ⟨_, hbO, _⟩ := bits_reads (final C₀ n p) i hi
  refine frame hA haf hq hr hm (KP Cq Cr Cp + 100) C₀ n p i b hi _ _ _ _
    (fp_body hA hq hr hm hp C₀ n p i b hi [av 55, av 19, av 37, av 7, av 45, av 49]
      (pos₂ (final C₀ n p) (exponent C₀ n p) i b) (FieldRead.Div.wct (final C₀ n p) i) (final C₀ n p).Q
      (fun aR => rfl) rfl (by simp [Atom.WS]) (by simp [argsLmax, Atom.lmax])
      (by show pos₂ _ _ i b ≤ pos₂ _ _ i b + _ + _; omega) r3 r4 (NeZero.pos _) _
      (by show encL (fpV _ _ _ _ _ _) = encL (FieldRead.pins _ _ _ _ _ _); rw [fr_pins hbO]; rfl))
    le_rfl le_rfl

/-- **The label word** `pinL b`, below the top level. -/
theorem pinL_twin_lt : ∃ (T : LProg) (c j : ℕ), ∀ (C₀ n p i b : ℕ), i < (final C₀ n p).J →
    IsTwin T 27 (fun xs _ => xs = partArgs C₀ n p i b)
      (fun _ _ => encL (pinL (final C₀ n p) (exponent C₀ n p) i b))
      (fun _ => tailWork C₀ n p i c j) (fun _ => (b + tailWork C₀ n p i c j).size + c * (tailSmall C₀ n p i + 1)) := by
  obtain ⟨TA, cA, jA, hA⟩ := phT_ex
  obtain ⟨Taf, Ca, haf⟩ := afT_ex
  obtain ⟨Tq, Cq, hq⟩ := quotT_ex
  obtain ⟨Tr, Cr, hr⟩ := refsT_ex
  obtain ⟨Tm, Cm, hm⟩ := remT_ex
  obtain ⟨Tp, Cp, hp⟩ := remPT_ex
  refine ⟨preP TA Taf Tq Tr Tm ((fpP Tq Tr Tp).call 6 62 [av 58, av 19, av 39, av 27, av 45, av 49]),
    cA + 125 * ((KP Cq Cr Cp + 100) + KZ Cq Cr Cm Ca), jA + 3, fun C₀ n p i b hi => ?_⟩
  obtain ⟨_, _, _, _, r5, r6⟩ := reads_le (final C₀ n p) i
  obtain ⟨_, _, hbL⟩ := bits_reads (final C₀ n p) i hi
  refine frame hA haf hq hr hm (KP Cq Cr Cp + 100) C₀ n p i b hi _ _ _ _
    (fp_body hA hq hr hm hp C₀ n p i b hi [av 58, av 19, av 39, av 27, av 45, av 49]
      (pos₃ (final C₀ n p) (exponent C₀ n p) i b) (lDiv (final C₀ n p) i) (2 ^ (final C₀ n p).K₁)
      (fun aR => rfl) rfl (by simp [Atom.WS]) (by simp [argsLmax, Atom.lmax])
      (by show pos₃ _ _ i b ≤ pos₃ _ _ i b + _; omega) r5 r6 (Nat.two_pow_pos _) _
      (by show encL (fpV _ _ _ _ _ _) = encL (FieldRead.pins _ _ _ _ _ _); rw [fr_pins hbL]; rfl))
    le_rfl le_rfl

/-! ## The clamp's outputs: the internal index and the control wire -/

theorem coW {KOc M T D : ℕ} (hM : M ≤ D + 2) (hD : D ≤ T) : KOc * (M + 3) ^ 3 ≤ KOc * (T + 5) ^ 3 :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 3)

/-- An output word of the clamp in the body, at the final environment. -/
theorem co_body {Tq Tr Tm TA Tw Tc Taf : LProg} {Cq Cr Cm cA jA Ca Cw Cc : ℕ} (hA : PhT TA cA jA) (hq : QuotT Tq Cq)
    (hr : RefsT Tr Cr) (hm : RemT Tm Cm) (hw : W5akC.WcT Tw Cw) (hc : CoT Tc Cc) (haf : AfT Taf Ca)
    (C₀ n p i b : ℕ) (hi : i < (final C₀ n p).J) (u r : ℕ) (hu : u < 3) (ca : Atom) (hcl : ca.lmax ≤ 1)
    (hcw : ca.WS 23)
    (hcr : ∀ L : List ℤ, L.length = 23 →
      L.getD 20 0 = ((woC (dim (final C₀ n p) i) ((final C₀ n p).drop (i + 1)) (selM (final C₀ n p) i) u).length : ℤ) →
      ca.ev L = (((woC (dim (final C₀ n p) i) ((final C₀ n p).drop (i + 1)) (selM (final C₀ n p) i) u).take r).length : ℤ))
    (o : List ℤ)
    (ho : encL (((woC (dim (final C₀ n p) i) ((final C₀ n p).drop (i + 1)) (selM (final C₀ n p) i) u).take r).map
        fun j => pos₄ (final C₀ n p) (exponent C₀ n p) i b +
          min j (selM (final C₀ n p) i + 2 + (wcC (dim (final C₀ n p) i) ((final C₀ n p).drop (i + 1))
            (selM (final C₀ n p) i)).length)) = o) :
    ∀ aR, PT ((coP Tw Tc Taf ca).call 5 62 [av 61, av 15, av 13, av 44, al (u : ℤ)]) (E62 C₀ n p i b aR)
      (QR aR (regW C₀ n p i)) o (KO Cw Cc Ca * (tailSmall C₀ n p i + 5) ^ 3)
      ((b + tailWork C₀ n p i (cA + 125 * (KO Cw Cc Ca + KZ Cq Cr Cm Ca)) (jA + 3)).size +
        (cA + 125 * (KO Cw Cc Ca + KZ Cq Cr Cm Ca)) * (tailSmall C₀ n p i + 1)) := by
  intro aR
  obtain ⟨_, _, _, hDT⟩ := small_le hi
  have hsel := selM_le hi
  have hks := ks_le (final C₀ n p) i
  have h0 := co_pt hw hc haf (pos₄ (final C₀ n p) (exponent C₀ n p) i b) (dim (final C₀ n p) i)
    ((final C₀ n p).drop (i + 1)) (selM (final C₀ n p) i) u r hu hks ca hcl hcw hcr
  have h := W5ak.pt_call (L := E62 C₀ n p i b aR) (Q := QR aR (regW C₀ n p i)) h0
    [av 61, av 15, av 13, av 44, al (u : ℤ)] rfl (by rw [E62_len]; simp [Atom.WS])
    (fun m _ => ⟨rfl, trivial⟩) (fun _ _ => rfl)
  have hKO : KO Cw Cc Ca + 5 ≤ cA + 125 * (KO Cw Cc Ca + KZ Cq Cr Cm Ca) := by unfold KZ; omega
  refine pt_eq (pt_mono h (coW hsel hDT) (max_le ?_ ?_)) ho
  · have hroom := room hA hq hr hm (KO Cw Cc Ca) C₀ n p i b hi (Ca := Ca)
    have hK : KO Cw Cc Ca * (selM (final C₀ n p) i + 3) ^ 3 ≤
        (KO Cw Cc Ca + KF Cq Cr Cm) * (tailSmall C₀ n p i + 5) ^ 3 :=
      le_trans (coW hsel hDT) (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
    exact fit_le' (roomx le_rfl hK hroom) (le_cT (by omega))
  · have : argsLmax [av 61, av 15, av 13, av 44, al (u : ℤ)] ≤ 2 := by
      apply argsLmax_le
      intro a ha
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl <;> simp [Atom.lmax]; omega
    exact le_trans this (le_trans (le_cT (by unfold KZ; omega)) (Nat.le_add_left _ _))

/-- **The clamped internal index** `idxP b`, below the top level. -/
theorem idx_twin_lt : ∃ (T : LProg) (c j : ℕ), ∀ (C₀ n p i b : ℕ), i < (final C₀ n p).J →
    IsTwin T 27 (fun xs _ => xs = partArgs C₀ n p i b)
      (fun _ _ => encL (idxP (final C₀ n p) (exponent C₀ n p) i b))
      (fun _ => tailWork C₀ n p i c j) (fun _ => (b + tailWork C₀ n p i c j).size + c * (tailSmall C₀ n p i + 1)) := by
  obtain ⟨TA, cA, jA, hA⟩ := phT_ex
  obtain ⟨Taf, Ca, haf⟩ := afT_ex
  obtain ⟨Tq, Cq, hq⟩ := quotT_ex
  obtain ⟨Tr, Cr, hr⟩ := refsT_ex
  obtain ⟨Tm, Cm, hm⟩ := remT_ex
  obtain ⟨Tw, Cw, hw⟩ := wcT_ex
  obtain ⟨Tc, Cc, hc⟩ := coT_ex
  refine ⟨preP TA Taf Tq Tr Tm ((coP Tw Tc Taf (av 20)).call 5 62 [av 61, av 15, av 13, av 44, al ((2 : ℕ) : ℤ)]),
    cA + 125 * (KO Cw Cc Ca + KZ Cq Cr Cm Ca), jA + 3, fun C₀ n p i b hi => ?_⟩
  refine frame hA haf hq hr hm (KO Cw Cc Ca) C₀ n p i b hi _ _ _ _
    (co_body hA hq hr hm hw hc haf C₀ n p i b hi 2 _ (by norm_num) (av 20) (by simp [Atom.lmax])
      (show 20 < 23 by omega) (fun L _ h20 => by show L.getD 20 0 = _; rw [h20, List.take_length]) _
      (by rw [List.take_length]; show _ = encL ((clO _ _).out _ 2); rw [clOut_eq]))
    le_rfl le_rfl

/-- **The control wire of the multiplexers** `ctl b`, below the top level. -/
theorem ctl_twin_lt : ∃ (T : LProg) (c j : ℕ), ∀ (C₀ n p i b : ℕ), i < (final C₀ n p).J →
    IsTwin T 27 (fun xs _ => xs = partArgs C₀ n p i b)
      (fun _ _ => [((ctl (final C₀ n p) (exponent C₀ n p) i b : ℕ) : ℤ)])
      (fun _ => tailWork C₀ n p i c j) (fun _ => (b + tailWork C₀ n p i c j).size + c * (tailSmall C₀ n p i + 1)) := by
  obtain ⟨TA, cA, jA, hA⟩ := phT_ex
  obtain ⟨Taf, Ca, haf⟩ := afT_ex
  obtain ⟨Tq, Cq, hq⟩ := quotT_ex
  obtain ⟨Tr, Cr, hr⟩ := refsT_ex
  obtain ⟨Tm, Cm, hm⟩ := remT_ex
  obtain ⟨Tw, Cw, hw⟩ := wcT_ex
  obtain ⟨Tc, Cc, hc⟩ := coT_ex
  refine ⟨preP TA Taf Tq Tr Tm ((coP Tw Tc Taf (al 1)).call 5 62 [av 61, av 15, av 13, av 44, al ((1 : ℕ) : ℤ)]),
    cA + 125 * (KO Cw Cc Ca + KZ Cq Cr Cm Ca), jA + 3, fun C₀ n p i b hi => ?_⟩
  have hks := ks_le (final C₀ n p) i
  have hlen := woC_length (dim (final C₀ n p) i) ((final C₀ n p).drop (i + 1)) (selM (final C₀ n p) i) 1
    (by norm_num) hks
  refine frame hA haf hq hr hm (KO Cw Cc Ca) C₀ n p i b hi _ _ _ _
    (co_body hA hq hr hm hw hc haf C₀ n p i b hi 1 1 (by norm_num) (al 1) (by simp [Atom.lmax])
      trivial (fun L _ _ => by
        show (1 : ℤ) = _
        rw [List.length_take, hlen, Nat.min_eq_left (by omega)]; rfl) _ ?_)
    le_rfl le_rfl
  show _ = [((((clO (final C₀ n p) i).out (pos₄ (final C₀ n p) (exponent C₀ n p) i b) 1).getD 0 0 : ℕ) : ℤ)]
  rw [clOut_eq]
  have headOfMap (w : List ℕ) (f : ℕ → ℕ) (hne : w ≠ []) :
      encL ((w.take 1).map f) = [(((w.map f).getD 0 0 : ℕ) : ℤ)] := by
    cases w with
    | nil => exact (hne rfl).elim
    | cons a l => rfl
  apply headOfMap
  intro hnil
  rw [hnil] at hlen
  simp at hlen

end ColTwin

end RandomSubcubic

end LinearQuerySynthesis


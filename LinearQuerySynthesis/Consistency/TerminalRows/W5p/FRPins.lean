import LinearQuerySynthesis.Consistency.TerminalRows.W5p.FRGates
set_option autoImplicit false

/-!
The program `pP`: `11 d`, `W`; the encoded division entry and its circuit (copied; only its length is
used), `|prim|`; the encoded remainder program and its circuit (copied), `|remBody|`; the second base
`base + W + |prim| + 1` and `N = W + |remBody|`; the table `0, …, W + 1` and `[3]` (copied); the remainder
word (`compLetsOut`, copied); **the pins** `resize (out.map (port base₂ N)) B` (written).
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace TermTwin

namespace FR

open IBC IBC.LP IBC.LP.TW5 SLC TwinRC GateTwin

/-- **The pins program** over `[base, U, D, M, B, a, |reg|, d]`. -/
def pP (TW TA TO : LProg) : LProg :=
  .bind .mul (.var 7) (.lit 11) <|
  .bind .add (.var 8) (.lit 1) <|
  matP 10 (shiftP (encQP.call 2 10 [.var 7, .var 2]) 10 1) <|
  matP 13 (shiftP (TW.call 4 13 [.var 9, .lit 1, .var 12, .var 10]) 13 1) <|
  .bind .div (.var 13) (.lit 3) <|
  matP 17 (shiftP (encRP.call 2 17 [.var 7, .var 3]) 17 1) <|
  matP 20 (shiftP (TW.call 4 20 [.var 9, .lit 1, .var 19, .var 17]) 20 1) <|
  .bind .div (.var 20) (.lit 3) <|
  .bind .add (.var 9) (.var 16) <|
  .bind .add (.var 24) (.lit 1) <|
  .bind .add (.var 0) (.var 25) <|
  .bind .add (.var 9) (.var 23) <|
  .bind .add (.var 9) (.lit 2) <|
  matP 29 (shiftP (TA.call 3 29 [.lit 0, .lit 1, .var 28]) 29 1) <|
  matP 32 (shiftP (outs [.lit 3]) 32 1) <|
  .bind .add (.var 9) (.lit 1) <|
  matP 36 (shiftP (TO.call 10 36 [.var 9, .lit 1, .var 28, .var 9, .var 35, .var 19, .var 17, .var 31,
    .var 34, .lit 1]) 36 1) <|
  rzP.call 6 39 [.var 38, .var 36, .var 4, .lit 1, .var 26, .var 27]

/-- **Field-read output-pins twin**: the `B` output pins of one field read, with the working
exponent `FieldRead.bits U D M` given as a parameter. -/
theorem fieldPinsD_twin : ∃ (T : LProg) (C : ℕ), ∀ (base U D M B : ℕ) (reg : List ℕ) (a : ℕ),
    IsTwin T 8 (fun xs m => xs = [(base : ℤ), (U : ℤ), (D : ℤ), (M : ℤ), (B : ℤ), (a : ℤ),
          (reg.length : ℤ), (FieldRead.bits U D M : ℤ)] ∧ HeapAt m a (encL reg))
      (fun _ _ => encL (FieldRead.pins base U D M B reg))
      (fun _ => C * (FieldRead.bits U D M + reg.length + B + 1) ^ 3)
      (fun _ => (base + C * (FieldRead.bits U D M + reg.length + 1) ^ 3).size +
        C * (FieldRead.bits U D M + 1)) := by
  obtain ⟨TW, Cw, hWc⟩ := GateTwin.wcircLets_twin
  obtain ⟨TA, Ca, hAc⟩ := GateTwin.affine_twin
  obtain ⟨TO, Co, hOc⟩ := GateTwin.compLetsOut_twin
  refine ⟨pP TW TA TO, 1000000 * (Cw + Ca + Co + 1), fun base U D M B reg a => ?_⟩
  obtain ⟨d, hd⟩ : ∃ d, d = FieldRead.bits U D M := ⟨_, rfl⟩
  obtain ⟨W, hWd⟩ : ∃ W, W = SignedDivision.width d := ⟨_, rfl⟩
  rw [← pins_out base U D M B reg d W hd hWd, ← hd]
  have hW11 : W = 11 * d + 1 := by rw [hWd]; rfl
  have hW1 : 1 ≤ W := by omega
  have hDs : D.size ≤ d := by
    rw [hd, FieldRead.bits]; exact le_trans (le_max_left _ _) (le_max_right _ _)
  have hMs : M.size ≤ d := by
    rw [hd, FieldRead.bits]; exact le_trans (le_max_right _ _) (le_max_right _ _)
  set A := Cw + Ca + Co + 1 with hA
  set K := (d + reg.length + 1) ^ 3 with hK
  set BF := (base + 1000000 * A * K).size + 1000000 * A * (d + 1) with hBF
  obtain ⟨u, hu⟩ : ∃ u, u = A * (d + 1) ^ 3 := ⟨_, rfl⟩
  have hA1 : 1 ≤ A := by omega
  have hd3 : (d + 1) ^ 3 ≤ K := Nat.pow_le_pow_left (by omega) 3
  have hd13 : d + 1 ≤ (d + 1) ^ 3 := by
    calc d + 1 = (d + 1) ^ 1 := (pow_one _).symm
      _ ≤ (d + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hd23 : (d + 1) ^ 2 ≤ (d + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hdu : (d + 1) ^ 3 ≤ u := by rw [hu]; exact Nat.le_mul_of_pos_left _ (by omega)
  have huK : 1000000 * u ≤ 1000000 * A * K := by
    rw [hu, Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hd3)
  have hW2 : (W + 1) ^ 2 ≤ 121 * (d + 1) ^ 3 := by
    have : W + 1 ≤ 11 * (d + 1) := by omega
    calc (W + 1) ^ 2 ≤ (11 * (d + 1)) ^ 2 := Nat.pow_le_pow_left this 2
      _ = 121 * (d + 1) ^ 2 := by ring
      _ ≤ 121 * (d + 1) ^ 3 := Nat.mul_le_mul_left _ hd23
  have hW3 : (W + 1) ^ 3 ≤ 1331 * (d + 1) ^ 3 := by
    have : W + 1 ≤ 11 * (d + 1) := by omega
    calc (W + 1) ^ 3 ≤ (11 * (d + 1)) ^ 3 := Nat.pow_le_pow_left this 3
      _ = 1331 * (d + 1) ^ 3 := by ring
  have hWu : W + 1 ≤ 11 * u := by omega
  have hpQ : (wcirc W 1 (letsProg 1 [SignedDivision.divExpr d D 0])).length ≤ 5084 * u := by
    have h1 := length_wcircQ W d D
    have : W ^ 2 ≤ (W + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  have hpR : (wcirc W 1 (letsProg 1 (AddressKernel.program d M M 1))).length ≤ 15974 * u := by
    have h1 := length_wcircR W d M
    have : W ^ 2 ≤ (W + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  have hmul : ∀ c x k : ℕ, c ≤ A → x ≤ k * (d + 1) ^ 3 → c * x ≤ k * u := by
    intro c x k hc hx
    rw [hu]
    calc c * x ≤ A * (k * (d + 1) ^ 3) := Nat.mul_le_mul hc hx
      _ = k * (A * (d + 1) ^ 3) := by ring
  have hCf : 12 * (d + 1) < 1000000 * A * (d + 1) := by
    have : 12 < 1000000 * A := by omega
    exact Nat.mul_lt_mul_of_pos_right this (by omega)
  have hsm : ∀ Z, BF ≤ Z → ∀ x : ℕ, x ≤ 12 * (d + 1) → ((x : ℕ) : ℤ).natAbs < 2 ^ Z := by
    intro Z hZ x hx
    simp only [Int.natAbs_natCast]
    exact lt_pow_of_lt (by omega)
  have hbg : ∀ Z, BF ≤ Z → ∀ x : ℕ, x ≤ 1000000 * u → ((x : ℕ) : ℤ).natAbs < 2 ^ Z := by
    intro Z hZ x hx
    simp only [Int.natAbs_natCast]
    exact lt_of_le_of_lt (le_trans hx (le_trans huK (Nat.le_add_left _ base)))
      (lt_pow_of_size_le (C := 1000000 * A * (d + 1)) hZ)
  have hfit : ∀ x c : ℕ, x ≤ 1000000 * u → c ≤ 12 * (d + 1) + A → (base + x).size + c ≤ BF := by
    intro x c hx hc
    refine Nat.add_le_add (Nat.size_le_size (by omega)) ?_
    have h1 : d + 1 ≤ A * (d + 1) := Nat.le_mul_of_pos_left _ hA1
    have h2 : A ≤ A * (d + 1) := Nat.le_mul_of_pos_right _ (by omega)
    have h3 : 1000000 * A * (d + 1) = 1000000 * (A * (d + 1)) := Nat.mul_assoc _ _ _
    omega
  have hfit' : ∀ y x c : ℕ, y ≤ base + x → x ≤ 1000000 * u → c ≤ 12 * (d + 1) + A → y.size + c ≤ BF :=
    fun y x c hy hx hc => le_trans (Nat.add_le_add_right (Nat.size_le_size hy) c) (hfit x c hx hc)
  have hcst : ∀ c : ℕ, c ≤ 12 * (d + 1) + A → c ≤ BF := fun c hc =>
    le_trans (by omega) (hfit 0 c (Nat.zero_le _) hc)
  have hlit : ∀ as : List Atom, argsLmax as ≤ 1 → argsLmax as ≤ BF := fun as h => hcst _ (by omega)

  have hWQ := fun aE => wcQ_inst hWc W d D aE hW1
  have hWR := fun aE => wcR_inst hWc W d M aE hW1
  have hCO := fun aE aR aU => co_inst hOc W (AddressKernel.program d M M 1) (encR d M) (encR_eq d M) 3
    aE aR aU hW1 (letsOK_ak d M) (by simp [AddressKernel.program])
  have hAF := aff_inst hAc (W + 2)
  have hb1 : Cw * 34 * (W + 1) ^ 2 ≤ 4114 * u := by
    rw [Nat.mul_assoc]; exact hmul _ _ _ (by omega) (by omega)
  have hb5 : Cw * 106 * (W + 1) ^ 2 ≤ 12826 * u := by
    rw [Nat.mul_assoc]; exact hmul _ _ _ (by omega) (by omega)
  have hb4 : Co * ((encR d M).length + 3) * (W + 1) ^ 3 ≤ 142417 * u := by
    rw [encR_length, Nat.mul_assoc]; exact hmul _ _ _ (by omega) (by omega)
  have hb3 : Ca * (W + 2 + 1) ≤ 14 * u := hmul _ _ _ (by omega) (by omega)
  have e1 : (d + 1) ^ 3 ≤ (d + reg.length + B + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have e2 : B + 1 ≤ (d + reg.length + B + 1) ^ 3 := by
    calc B + 1 ≤ d + reg.length + B + 1 := by omega
      _ = (d + reg.length + B + 1) ^ 1 := (pow_one _).symm
      _ ≤ (d + reg.length + B + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have e3 : u ≤ A * (d + reg.length + B + 1) ^ 3 := by rw [hu]; exact Nat.mul_le_mul_left _ e1
  have e4 : (d + reg.length + B + 1) ^ 3 ≤ A * (d + reg.length + B + 1) ^ 3 :=
    Nat.le_mul_of_pos_left _ (by omega)
  have eG : 1000000 * A * (d + reg.length + B + 1) ^ 3 = 1000000 * (A * (d + reg.length + B + 1) ^ 3) :=
    Nat.mul_assoc _ _ _
  have hG1 : 1000000 * u ≤ 1000000 * A * (d + reg.length + B + 1) ^ 3 := by rw [eG]; omega
  have hG2 : 1000000 * (15 * B + 2) ≤ 17 * (1000000 * A * (d + reg.length + B + 1) ^ 3) := by
    rw [eG]; omega
  show PT (pP TW TA TO) [(base : ℤ), (U : ℤ), (D : ℤ), (M : ℤ), (B : ℤ), (a : ℤ), (reg.length : ℤ), (d : ℤ)]
    (fun m => HeapAt m a (encL reg)) _ _ _
  apply pt_of_ex
  apply Exists.intro
  refine ⟨?_, ?_⟩
  · exact pt_bindK 8 (by lenT) .mul (.var 7) (.lit 11) (by wsT) (by wsT) (x := ((11 * d : ℕ) : ℤ))
      (by ev_simp; push_cast; ring) (fun Z m hB _ _ _ => hsm Z hB _ (by omega)) (
    pt_bindK 9 (by lenT) .add (.var 8) (.lit 1) (by wsT) (by wsT) (x := ((W : ℕ) : ℤ))
      (by ev_simp; rw [hW11]; push_cast; ring) (fun Z m hB _ _ _ => hsm Z hB _ (by omega)) (
    pt_matK 10 (by lenT) (by hmono_tac) (pt_callK 10 (by lenT) (encQP_tw d D) [.var 7, .var 2] rfl
      (by simp [Atom.WS]) (by avT) (fun _ _ => trivial) (hcst _ (by unfold BQ; omega))
      (hlit _ (by simp [argsLmax, Atom.lmax]))) (fun aEQ =>
    pt_matK 13 (by lenT) (by hmono_tac) (pt_callK 13 (by lenT) (hWQ aEQ) [.var 9, .lit 1, .var 12, .var 10] rfl
      (by simp [Atom.WS]) (by avT) (fun m hm => hm.2) (hcst _ (by omega))
      (hlit _ (by simp [argsLmax, Atom.lmax]))) (fun aPQ =>
    pt_bindK 16 (by lenT) .div (.var 13) (.lit 3) (by wsT) (by wsT)
      (x := (((wcirc W 1 (letsProg 1 [SignedDivision.divExpr d D 0])).length : ℕ) : ℤ))
      (by ev_simp; rw [length_encGtL']; push_cast; omega) (fun Z m hB _ _ _ => hbg Z hB _ (by omega)) (
    pt_matK 17 (by lenT) (by hmono_tac) (pt_callK 17 (by lenT) (encRP_tw d M) [.var 7, .var 3] rfl
      (by simp [Atom.WS]) (by avT) (fun _ _ => trivial) (hcst _ (by unfold BR; omega))
      (hlit _ (by simp [argsLmax, Atom.lmax]))) (fun aER =>
    pt_matK 20 (by lenT) (by hmono_tac) (pt_callK 20 (by lenT) (hWR aER) [.var 9, .lit 1, .var 19, .var 17] rfl
      (by simp [Atom.WS]) (by avT) (fun m hm => hm.2) (hcst _ (by omega))
      (hlit _ (by simp [argsLmax, Atom.lmax]))) (fun aPR =>
    pt_bindK 23 (by lenT) .div (.var 20) (.lit 3) (by wsT) (by wsT)
      (x := (((wcirc W 1 (letsProg 1 (AddressKernel.program d M M 1))).length : ℕ) : ℤ))
      (by ev_simp; rw [length_encGtL']; push_cast; omega) (fun Z m hB _ _ _ => hbg Z hB _ (by omega)) (
    pt_bindK 24 (by lenT) .add (.var 9) (.var 16) (by wsT) (by wsT)
      (x := ((W + (wcirc W 1 (letsProg 1 [SignedDivision.divExpr d D 0])).length : ℕ) : ℤ))
      (by ev_simp; push_cast; ring) (fun Z m hB _ _ _ => hbg Z hB _ (by omega)) (
    pt_bindK 25 (by lenT) .add (.var 24) (.lit 1) (by wsT) (by wsT)
      (x := ((W + (wcirc W 1 (letsProg 1 [SignedDivision.divExpr d D 0])).length + 1 : ℕ) : ℤ))
      (by ev_simp; push_cast; ring) (fun Z m hB _ _ _ => hbg Z hB _ (by omega)) (
    pt_bindK 26 (by lenT) .add (.var 0) (.var 25) (by wsT) (by wsT)
      (x := ((base + (W + (wcirc W 1 (letsProg 1 [SignedDivision.divExpr d D 0])).length + 1) : ℕ) : ℤ))
      (by ev_simp; push_cast; ring)
      (fun Z m hB _ _ _ => by
        simp only [Int.natAbs_natCast]
        refine lt_of_le_of_lt ?_ (lt_pow_of_size_le (C := 1000000 * A * (d + 1)) hB)
        have := Nat.lt_size_self (base + 1000000 * A * K)
        omega) (
    pt_bindK 27 (by lenT) .add (.var 9) (.var 23) (by wsT) (by wsT)
      (x := ((W + (wcirc W 1 (letsProg 1 (AddressKernel.program d M M 1))).length : ℕ) : ℤ))
      (by ev_simp; push_cast; ring) (fun Z m hB _ _ _ => hbg Z hB _ (by omega)) (
    pt_bindK 28 (by lenT) .add (.var 9) (.lit 2) (by wsT) (by wsT) (x := ((W + 2 : ℕ) : ℤ))
      (by ev_simp; push_cast; ring) (fun Z m hB _ _ _ => hsm Z hB _ (by omega)) (
    pt_matK 29 (by lenT) (by hmono_tac) (pt_callK 29 (by lenT) hAF [.lit 0, .lit 1, .var 28] rfl
      (by simp [Atom.WS]) (by avT) (fun _ _ => trivial) (hfit' _ (W + 2) Ca (by omega) (by omega) (by omega))
      (hlit _ (by simp [argsLmax, Atom.lmax]))) (fun aS =>
    pt_matK 32 (by lenT) (by hmono_tac) (pt_mono (pt_eq (pt_outs [.lit 3]
        (by intro a ha; simp only [List.mem_singleton] at ha; subst ha; exact True.intro))
      (o' := encL [3]) (by simp only [List.map_cons, List.map_nil, Atom.ev, encL]; rfl)) le_rfl
      (hcst _ (by simp [argsLmax, Atom.lmax]; omega))) (fun aU =>
    pt_bindK 35 (by lenT) .add (.var 9) (.lit 1) (by wsT) (by wsT) (x := ((W + 1 : ℕ) : ℤ))
      (by ev_simp; push_cast; ring) (fun Z m hB _ _ _ => hsm Z hB _ (by omega)) (
    pt_matK 36 (by lenT) (by hmono_tac) (pt_callK 36 (by lenT) (hCO aER aS aU)
      [.var 9, .lit 1, .var 28, .var 9, .var 35, .var 19, .var 17, .var 31, .var 34, .lit 1] rfl
      (by simp [Atom.WS]) (by avT) (fun m hm => ⟨hm.1.1.1.2, hm.1.2, hm.2⟩)
      (hfit' _ (W + 2 + Co * ((encR d M).length + 3) * (W + 1) ^ 3) Co (by omega) (by have := hb4; omega)
        (by omega))
      (hlit _ (by simp [argsLmax, Atom.lmax]))) (fun aOR =>
    pt_callK 39 (by lenT) (rzP_tw aOR W B 1
        (base + (W + (wcirc W 1 (letsProg 1 [SignedDivision.divExpr d D 0])).length + 1))
        (W + (wcirc W 1 (letsProg 1 (AddressKernel.program d M M 1))).length)
        (wout W 1 (letsProg 1 (AddressKernel.program d M M 1)) (letsReg 1 (AddressKernel.program d M M 1) 3))
        (wout_length _ _ _ _))
      [.var 38, .var 36, .var 4, .lit 1, .var 26, .var 27] rfl (by simp [Atom.WS]) (by avT) (fun m hm => hm.2)
      (by
        have := hfit (W + (wcirc W 1 (letsProg 1 [SignedDivision.divExpr d D 0])).length + 1 +
          (W + (wcirc W 1 (letsProg 1 (AddressKernel.program d M M 1))).length)) 1 (by omega) (by omega)
        rw [← Nat.add_assoc] at this; exact this)
      (hlit _ (by simp [argsLmax, Atom.lmax])))))))))))))))))))
  · simp only [encQ_length, encR_length, length_encGtL', length_encL', List.length_map, List.length_range,
      List.length_cons, List.length_nil, wout_length] at hb4 ⊢
    have hd1 : d ≤ u := by omega
    linarith [hb1, hb3, hb4, hb5, hpQ, hpR, hWu, hd1, hG1, hG2]

end FR

end TermTwin

end RandomSubcubic

end LinearQuerySynthesis

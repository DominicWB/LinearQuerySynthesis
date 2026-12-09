import LinearQuerySynthesis.Consistency.TerminalRows.W5p.FRInst
set_option autoImplicit false

/-!
The program `gP`: `11 d`, `W = 11 d + 1`; the encoded division entry (copied to the heap); its canonical
circuit `prim` (copied); `|prim|`; the input pins `resize reg W` (copied); **the first link** (written);
the table `0, …, W + 1` and `[1]` (copied); the quotient word `out` (`compLetsOut`, copied); the quotient
pins `resize (out.map (port base (W + |prim|))) W` (copied); the encoded remainder program (copied); its
circuit (copied); `|remBody|`; the second base; **the second link** (written).
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace TermTwin

namespace FR

open IBC IBC.LP IBC.LP.TW5 SLC TwinRC GateTwin

macro "hmono_tac" : tactic =>
  `(tactic| (repeat' (first | exact hmono_heapAt _ _ | exact hmono_true | apply hmono_and)))

macro "ev_simp" : tactic =>
  `(tactic| simp only [Atom.ev, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero,
    Op.app, Int.toNat_natCast])

theorem pt_bind' {L : List ℤ} {Q : Mem → Prop} (o : Op) (a b : Atom) (ha : a.WS L.length) (hb : b.WS L.length)
    {body : LProg} {x : ℤ} {ob : List ℤ} {Wb Bb : ℕ} (hx : o.app (a.ev L) (b.ev L) = x)
    (hv : ∀ Z m, Bb ≤ Z → EnvB Z L → MemB Z m → Q m → x.natAbs < 2 ^ Z)
    (hT : PT body (L ++ [x]) Q ob Wb Bb) : PT (.bind o a b body) L Q ob (1 + Wb) Bb :=
  pt_bind o a b ha hb hx hT (fun Z m h1 h2 h3 h4 _ => hv Z m h1 h2 h3 h4)

theorem pt_bindK {L : List ℤ} {Q : Mem → Prop} (n : ℕ) (hn : L.length = n) (o : Op) (a b : Atom)
    (ha : a.WS n) (hb : b.WS n) {body : LProg} {x : ℤ} {ob : List ℤ} {Wb Bb : ℕ}
    (hx : o.app (a.ev L) (b.ev L) = x)
    (hv : ∀ Z m, Bb ≤ Z → EnvB Z L → MemB Z m → Q m → x.natAbs < 2 ^ Z)
    (hT : PT body (L ++ [x]) Q ob Wb Bb) : PT (.bind o a b body) L Q ob (1 + Wb) Bb := by
  subst hn; exact pt_bind' o a b ha hb hx hv hT

macro "lenT" : tactic => `(tactic| simp only [List.length_append, List.length_cons, List.length_nil])

macro "wsT" : tactic => `(tactic| first | exact True.intro | (simp only [Atom.WS]; decide))

macro "avT" : tactic => `(tactic| (simp only [argVals, List.map_cons, List.map_nil, Atom.ev, List.cons_append,
  List.nil_append, List.getD_cons_succ, List.getD_cons_zero, length_encL', wout_length] <;> rfl))

theorem pt_matK {L : List ℤ} {Q : Mem → Prop} {T body : LProg} {v o : List ℤ} {WT WB B : ℕ} (k : ℕ)
    (hk : L.length = k) (hQ : HMono Q) (hT : PT T L Q v WT B)
    (hb : ∀ a : ℕ, PT body (L ++ [(v.length : ℤ), ((a + v.length : ℕ) : ℤ), (a : ℤ)])
      (fun m => Q m ∧ HeapAt m a v) o WB B) :
    PT (matP k (shiftP T k 1) body) L Q o (WT + 7 * v.length + WB + 10) B := by
  subst hk; exact pt_mat hQ hT hb

theorem pt_callK {L : List ℤ} {Q : Mem → Prop} {T : LProg} {k : ℕ} {L' : List ℤ} {Q' : Mem → Prop}
    {o : List ℤ} {W B : ℕ} (dep : ℕ) (hdep : L.length = dep)
    (h : IsTwin T k (fun xs m => xs = L' ∧ Q' m) (fun _ _ => o) (fun _ => W) (fun _ => B))
    (args : List Atom) (hk : args.length = k) (hargs : ∀ a ∈ args, a.WS dep)
    (hv : argVals L args = L') (hq : ∀ m, Q m → Q' m) {B' : ℕ} (hB : B ≤ B') (hl : argsLmax args ≤ B') :
    PT (T.call k dep args) L Q o W B' := by
  subst hdep; exact pt_call h args hk hargs hv hq hB hl

theorem pt_of_ex {P : LProg} {L : List ℤ} {Q : Mem → Prop} {o : List ℤ} {B W' : ℕ}
    (h : ∃ W, PT P L Q o W B ∧ W ≤ W') : PT P L Q o W' B :=
  let ⟨_, h1, h2⟩ := h; pt_mono h1 h2 le_rfl

/-- **The gates program** over `[base, U, D, M, a, |reg|, d]`. -/
def gP (TW TA TL TO : LProg) : LProg :=
  .bind .mul (.var 6) (.lit 11) <|
  .bind .add (.var 7) (.lit 1) <|
  matP 9 (shiftP (encQP.call 2 9 [.var 6, .var 2]) 9 1) <|
  matP 12 (shiftP (TW.call 4 12 [.var 8, .lit 1, .var 11, .var 9]) 12 1) <|
  .bind .div (.var 12) (.lit 3) <|
  matP 16 (shiftP (rzP.call 6 16 [.var 4, .var 5, .var 8, .lit 0, .lit 0, .lit 0]) 16 1) <|
  .seq (TL.call 5 19 [.var 0, .var 18, .var 16, .var 14, .var 15]) <|
  .bind .add (.var 8) (.lit 2) <|
  matP 20 (shiftP (TA.call 3 20 [.lit 0, .lit 1, .var 19]) 20 1) <|
  matP 23 (shiftP (outs [.lit 1]) 23 1) <|
  .bind .add (.var 8) (.lit 1) <|
  matP 27 (shiftP (TO.call 10 27 [.var 8, .lit 1, .var 19, .var 8, .var 26, .var 11, .var 9, .var 22,
    .var 25, .lit 1]) 27 1) <|
  .bind .add (.var 8) (.var 15) <|
  matP 31 (shiftP (rzP.call 6 31 [.var 29, .var 27, .var 8, .lit 1, .var 0, .var 30]) 31 1) <|
  matP 34 (shiftP (encRP.call 2 34 [.var 6, .var 3]) 34 1) <|
  matP 37 (shiftP (TW.call 4 37 [.var 8, .lit 1, .var 36, .var 34]) 37 1) <|
  .bind .div (.var 37) (.lit 3) <|
  .bind .add (.var 30) (.lit 1) <|
  .bind .add (.var 0) (.var 41) <|
  TL.call 5 43 [.var 42, .var 33, .var 31, .var 39, .var 40]

/-- **Field-read gates twin**: the gates of one field read, with the working exponent
`FieldRead.bits U D M` given as a parameter. -/
theorem fieldGatesD_twin : ∃ (T : LProg) (C : ℕ), ∀ (base U D M : ℕ) (reg : List ℕ) (a : ℕ),
    IsTwin T 7 (fun xs m => xs = [(base : ℤ), (U : ℤ), (D : ℤ), (M : ℤ), (a : ℤ), (reg.length : ℤ),
          (FieldRead.bits U D M : ℤ)] ∧ HeapAt m a (encL reg))
      (fun _ _ => encGtL (FieldRead.gates base U D M reg))
      (fun _ => C * (FieldRead.bits U D M + reg.length + 1) ^ 3)
      (fun _ => (base + C * (FieldRead.bits U D M + reg.length + 1) ^ 3).size +
        C * (FieldRead.bits U D M + 1)) := by
  obtain ⟨TW, Cw, hWc⟩ := GateTwin.wcircLets_twin
  obtain ⟨TA, Ca, hAc⟩ := GateTwin.affine_twin
  obtain ⟨TL, Cl, hLc⟩ := GateTwin.link_twin
  obtain ⟨TO, Co, hOc⟩ := GateTwin.compLetsOut_twin
  refine ⟨gP TW TA TL TO, 1000000 * (Cw + Ca + Cl + Co + 1), fun base U D M reg a => ?_⟩
  obtain ⟨d, hd⟩ : ∃ d, d = FieldRead.bits U D M := ⟨_, rfl⟩
  obtain ⟨W, hWd⟩ : ∃ W, W = SignedDivision.width d := ⟨_, rfl⟩
  rw [← gates_out base U D M reg d W hd hWd, ← hd]
  have hW11 : W = 11 * d + 1 := by rw [hWd]; rfl
  have hW1 : 1 ≤ W := by omega
  have hDs : D.size ≤ d := by
    rw [hd, FieldRead.bits]; exact le_trans (le_max_left _ _) (le_max_right _ _)
  have hMs : M.size ≤ d := by
    rw [hd, FieldRead.bits]; exact le_trans (le_max_right _ _) (le_max_right _ _)
  set A := Cw + Ca + Cl + Co + 1 with hA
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
    have : 12 * (d + 1) + A ≤ 1000000 * A * (d + 1) := by nlinarith
    omega
  have hfit' : ∀ y x c : ℕ, y ≤ base + x → x ≤ 1000000 * u → c ≤ 12 * (d + 1) + A → y.size + c ≤ BF :=
    fun y x c hy hx hc => le_trans (Nat.add_le_add_right (Nat.size_le_size hy) c) (hfit x c hx hc)
  have hcst : ∀ c : ℕ, c ≤ 12 * (d + 1) + A → c ≤ BF := fun c hc =>
    le_trans (by omega) (hfit 0 c (Nat.zero_le _) hc)
  have hlit : ∀ as : List Atom, argsLmax as ≤ 1 → argsLmax as ≤ BF := fun as h => hcst _ (by omega)
  -- the G0 twins at their instances
  have hWQ := fun aE => wcQ_inst hWc W d D aE hW1
  have hWR := fun aE => wcR_inst hWc W d M aE hW1
  have hCO := fun aE aR aU => co_inst hOc W [SignedDivision.divExpr d D 0] (encQ d D) (encQ_eq d D) 1 aE aR aU
    hW1 (letsOK_div d D) (by simp)
  have hAF := aff_inst hAc (W + 2)
  have hLQ := fun aP aG => hLc base (1 * W + (wcirc W 1 (letsProg 1 [SignedDivision.divExpr d D 0])).length)
    (WiredScreen.resize (reg.map (rzG 0 0 0)) W) (wcirc W 1 (letsProg 1 [SignedDivision.divExpr d D 0])) aP aG
    (wcirc_reads hW1 (wwf_lets (letsOK_div d D)))
  have hLR := fun aP aG => hLc (base + (W + (wcirc W 1 (letsProg 1 [SignedDivision.divExpr d D 0])).length + 1))
    (1 * W + (wcirc W 1 (letsProg 1 (AddressKernel.program d M M 1))).length)
    (WiredScreen.resize ((wout W 1 (letsProg 1 [SignedDivision.divExpr d D 0])
        (letsReg 1 [SignedDivision.divExpr d D 0] 1)).map
      (rzG 1 base (W + (wcirc W 1 (letsProg 1 [SignedDivision.divExpr d D 0])).length))) W)
    (wcirc W 1 (letsProg 1 (AddressKernel.program d M M 1))) aP aG
    (wcirc_reads hW1 (wwf_lets (letsOK_ak d M)))
  have hb1 : Cw * 34 * (W + 1) ^ 2 ≤ 4114 * u := by
    rw [Nat.mul_assoc]; exact hmul _ _ _ (by omega) (by omega)
  have hb5 : Cw * 106 * (W + 1) ^ 2 ≤ 12826 * u := by
    rw [Nat.mul_assoc]; exact hmul _ _ _ (by omega) (by omega)
  have hb4 : Co * ((encQ d D).length + 3) * (W + 1) ^ 3 ≤ 46585 * u := by
    rw [encQ_length, Nat.mul_assoc]; exact hmul _ _ _ (by omega) (by omega)
  have hb3 : Ca * (W + 2 + 1) ≤ 14 * u := hmul _ _ _ (by omega) (by omega)
  have hb2 : Cl * ((WiredScreen.resize (reg.map (rzG 0 0 0)) W).length +
      (wcirc W 1 (letsProg 1 [SignedDivision.divExpr d D 0])).length + 1) ≤ 5096 * u := by
    rw [WiredScreen.resize_length]
    have h1 := length_wcircQ W d D
    have : W ^ 2 ≤ (W + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    exact hmul _ _ _ (by omega) (by omega)
  have hb6 : Cl * ((WiredScreen.resize ((wout W 1 (letsProg 1 [SignedDivision.divExpr d D 0])
        (letsReg 1 [SignedDivision.divExpr d D 0] 1)).map
      (rzG 1 base (W + (wcirc W 1 (letsProg 1 [SignedDivision.divExpr d D 0])).length))) W).length +
      (wcirc W 1 (letsProg 1 (AddressKernel.program d M M 1))).length + 1) ≤ 15986 * u := by
    rw [WiredScreen.resize_length]
    have h1 := length_wcircR W d M
    have : W ^ 2 ≤ (W + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    exact hmul _ _ _ (by omega) (by omega)
  show PT (gP TW TA TL TO) [(base : ℤ), (U : ℤ), (D : ℤ), (M : ℤ), (a : ℤ), (reg.length : ℤ), (d : ℤ)]
    (fun m => HeapAt m a (encL reg)) _ _ _
  apply pt_of_ex
  apply Exists.intro
  refine ⟨?_, ?_⟩
  · 
    exact pt_bindK 7 (by lenT) .mul (.var 6) (.lit 11) (by wsT) (by wsT) (x := ((11 * d : ℕ) : ℤ))
      (by ev_simp; push_cast; ring) (fun Z m hB _ _ _ => hsm Z hB _ (by omega)) (
    pt_bindK 8 (by lenT) .add (.var 7) (.lit 1) (by wsT) (by wsT) (x := ((W : ℕ) : ℤ))
      (by ev_simp; rw [hW11]; push_cast; ring) (fun Z m hB _ _ _ => hsm Z hB _ (by omega)) (
    pt_matK 9 (by lenT) (by hmono_tac) (pt_callK 9 (by lenT) (encQP_tw d D) [.var 6, .var 2] rfl (by simp [Atom.WS])
      (by avT) (fun _ _ => trivial) (hcst _ (by unfold BQ; omega))
      (hlit _ (by simp [argsLmax, Atom.lmax]))) (fun aEQ =>
    pt_matK 12 (by lenT) (by hmono_tac) (pt_callK 12 (by lenT) (hWQ aEQ) [.var 8, .lit 1, .var 11, .var 9] rfl (by simp [Atom.WS])
      (by avT) (fun m hm => hm.2) (hcst _ (by omega))
      (hlit _ (by simp [argsLmax, Atom.lmax]))) (fun aPQ =>
    pt_bindK 15 (by lenT) .div (.var 12) (.lit 3) (by wsT) (by wsT)
      (x := (((wcirc W 1 (letsProg 1 [SignedDivision.divExpr d D 0])).length : ℕ) : ℤ))
      (by ev_simp; rw [length_encGtL']; push_cast; omega) (fun Z m hB _ _ _ => hbg Z hB _ (by omega)) (
    pt_matK 16 (by lenT) (by hmono_tac) (pt_callK 16 (by lenT) (rzP_tw a reg.length W 0 0 0 reg rfl)
      [.var 4, .var 5, .var 8, .lit 0, .lit 0, .lit 0] rfl (by simp [Atom.WS]) (by avT)
      (fun m hm => hm.1.1) (hcst _ (by simp; omega)) (hlit _ (by simp [argsLmax, Atom.lmax]))) (fun aPin =>
    pt_seqB (HMono.stable (by hmono_tac)) (pt_callK 19 (by lenT) (hLQ aPin aPQ) [.var 0, .var 18, .var 16, .var 14, .var 15]
      rfl (by simp [Atom.WS]) (by avT)
      (fun m hm => ⟨hm.2, hm.1.2⟩) (hfit _ _ (by omega) (by omega))
      (hlit _ (by simp [argsLmax, Atom.lmax]))) (
    pt_bindK 19 (by lenT) .add (.var 8) (.lit 2) (by wsT) (by wsT) (x := ((W + 2 : ℕ) : ℤ))
      (by ev_simp; push_cast; ring) (fun Z m hB _ _ _ => hsm Z hB _ (by omega)) (
    pt_matK 20 (by lenT) (by hmono_tac) (pt_callK 20 (by lenT) hAF [.lit 0, .lit 1, .var 19] rfl (by simp [Atom.WS])
      (by avT) (fun _ _ => trivial) (hfit' _ (W + 2) Ca (by omega) (by omega) (by omega))
      (hlit _ (by simp [argsLmax, Atom.lmax]))) (fun aS =>
    pt_matK 23 (by lenT) (by hmono_tac) (pt_mono (pt_eq (pt_outs [.lit 1] (by intro a ha; simp only [List.mem_singleton] at ha; subst ha; exact True.intro))
      (o' := encL [1]) (by simp only [List.map_cons, List.map_nil, Atom.ev, encL]; rfl)) le_rfl (hlit _ (by simp [argsLmax, Atom.lmax]))) (fun aU =>
    pt_bindK 26 (by lenT) .add (.var 8) (.lit 1) (by wsT) (by wsT) (x := ((W + 1 : ℕ) : ℤ))
      (by ev_simp; push_cast; ring) (fun Z m hB _ _ _ => hsm Z hB _ (by omega)) (
    pt_matK 27 (by lenT) (by hmono_tac) (pt_callK 27 (by lenT) (hCO aEQ aS aU)
      [.var 8, .lit 1, .var 19, .var 8, .var 26, .var 11, .var 9, .var 22, .var 25, .lit 1] rfl
      (by simp [Atom.WS]) (by avT) (fun m hm => ⟨hm.1.1.1.1.2, hm.1.2, hm.2⟩)
      (hfit' _ (W + 2 + Co * ((encQ d D).length + 3) * (W + 1) ^ 3) Co (by omega) (by have := hb4; omega)
        (by omega))
      (hlit _ (by simp [argsLmax, Atom.lmax]))) (fun aOQ =>
    pt_bindK 30 (by lenT) .add (.var 8) (.var 15) (by wsT) (by wsT)
      (x := ((W + (wcirc W 1 (letsProg 1 [SignedDivision.divExpr d D 0])).length : ℕ) : ℤ))
      (by ev_simp; push_cast; ring) (fun Z m hB _ _ _ => hbg Z hB _ (by omega)) (
    pt_matK 31 (by lenT) (by hmono_tac) (pt_callK 31 (by lenT) (rzP_tw aOQ W W 1 base
        (W + (wcirc W 1 (letsProg 1 [SignedDivision.divExpr d D 0])).length)
        (wout W 1 (letsProg 1 [SignedDivision.divExpr d D 0]) (letsReg 1 [SignedDivision.divExpr d D 0] 1))
        (wout_length _ _ _ _))
      [.var 29, .var 27, .var 8, .lit 1, .var 0, .var 30] rfl (by simp [Atom.WS])
      (by avT) (fun m hm => hm.2)
      (by have := hfit (W + (wcirc W 1 (letsProg 1 [SignedDivision.divExpr d D 0])).length) 1 (by omega)
            (by omega)
          exact this)
      (hlit _ (by simp [argsLmax, Atom.lmax]))) (fun aQP =>
    pt_matK 34 (by lenT) (by hmono_tac) (pt_callK 34 (by lenT) (encRP_tw d M) [.var 6, .var 3] rfl (by simp [Atom.WS])
      (by avT) (fun _ _ => trivial) (hcst _ (by unfold BR; omega))
      (hlit _ (by simp [argsLmax, Atom.lmax]))) (fun aER =>
    pt_matK 37 (by lenT) (by hmono_tac) (pt_callK 37 (by lenT) (hWR aER) [.var 8, .lit 1, .var 36, .var 34] rfl (by simp [Atom.WS])
      (by avT) (fun m hm => hm.2) (hcst _ (by omega))
      (hlit _ (by simp [argsLmax, Atom.lmax]))) (fun aPR =>
    pt_bindK 40 (by lenT) .div (.var 37) (.lit 3) (by wsT) (by wsT)
      (x := (((wcirc W 1 (letsProg 1 (AddressKernel.program d M M 1))).length : ℕ) : ℤ))
      (by ev_simp; rw [length_encGtL']; push_cast; omega) (fun Z m hB _ _ _ => hbg Z hB _ (by omega)) (
    pt_bindK 41 (by lenT) .add (.var 30) (.lit 1) (by wsT) (by wsT)
      (x := ((W + (wcirc W 1 (letsProg 1 [SignedDivision.divExpr d D 0])).length + 1 : ℕ) : ℤ))
      (by ev_simp; push_cast; ring) (fun Z m hB _ _ _ => hbg Z hB _ (by omega)) (
    pt_bindK 42 (by lenT) .add (.var 0) (.var 41) (by wsT) (by wsT)
      (x := ((base + (W + (wcirc W 1 (letsProg 1 [SignedDivision.divExpr d D 0])).length + 1) : ℕ) : ℤ))
      (by ev_simp; push_cast; ring)
      (fun Z m hB _ _ _ => by
        simp only [Int.natAbs_natCast]
        refine lt_of_le_of_lt ?_ (lt_pow_of_size_le (C := 1000000 * A * (d + 1)) hB)
        have := Nat.lt_size_self (base + 1000000 * A * K)
        omega) (
    pt_callK 43 (by lenT) (hLR aQP aPR) [.var 42, .var 33, .var 31, .var 39, .var 40] rfl (by simp [Atom.WS])
      (by avT)
      (fun m hm => ⟨hm.1.1.2, hm.2⟩)
      (by
        have := hfit (W + (wcirc W 1 (letsProg 1 [SignedDivision.divExpr d D 0])).length + 1 +
          (1 * W + (wcirc W 1 (letsProg 1 (AddressKernel.program d M M 1))).length)) Cl (by omega) (by omega)
        rw [← Nat.add_assoc] at this; exact this)
      (hlit _ (by simp [argsLmax, Atom.lmax])))))))))))))))))))))
  · simp only [encQ_length, encR_length, length_encGtL', length_encL', WiredScreen.resize_length,
      List.length_map, List.length_range, List.length_cons, List.length_nil, wout_length] at hb2 hb4 hb6 ⊢
    have hd1 : d ≤ u := by omega
    linarith [hb1, hb2, hb3, hb4, hb5, hb6, hpQ, hpR, hWu, hd1, huK]

end FR

end TermTwin

end RandomSubcubic

end LinearQuerySynthesis

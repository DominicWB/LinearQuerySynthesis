import LinearQuerySynthesis.Refined.GenParE
import LinearQuerySynthesis.Refined.WireProg

set_option autoImplicit false

/-!
The let-program `WireP.prog n p r M` of the first stage of the wire circuit
(`Refined/WireProg.lean`): the decoder `WireP.decP` (five words, each a weighted sum of address bits),
the inputs of the chain `WireP.adP M` (the grid words of the history, read from the address bits, then
the words of the top matrix as constants) and the chain of levels `AddrP.chainP n p` shifted to
`WireP.oA`. The decoder and the inputs are constant program templates of `Refined/GenTmpl.lean`
(`RT.XP`); the chain is the package's counted chain `GenS.LvT.chC` (`Refined/GenLevel.lean`), as in
the first stage `GenS.FirstT.prog1C` of the address circuit (`Refined/GenFirst.lean`).

* `pwW n p`: the widest field; integer table `0` holds the powers `2^i`, `i < pwW n p`;
* `DecWOK`, **`decWX_eval`**: the decoder template evaluates to `WireP.decP n p r`;
* `AdWOK`, **`adWX_eval`**: the input template evaluates to `WireP.adP n p r M` (integer table `1`: the
  words `ChainC.matIn` of the top matrix `M`, the constants of the stage);
* `progWC`, **`progWC_val`**: the counted first stage emits `WireP.prog n p r M`;
* `pWEnvs n p r U_in`, **`progWC_val_at`**: the environments computed from `(n, p, r)` and the input
  (the matrix words are the package's counted reads `Gen.PrmC.mwsC` of the numerators of `U_in`, the
  chain environments are `Gen.PrmC.chEnvsOf (lvDs n p)`): the counted first stage emits
  `WireP.prog n p r (AddrP.Mtop n p U_in)`, unconditionally;
* `decWX_cdA`, `adWX_cdA`, `decWX_ob`, `adWX_ob`, `progWC_cost_le`: the counted cost.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace GenS

namespace FirstWT

open Exec SLC SLC.WExp Gen RT XC Bin

/-! ### Fields of the address -/

/-- The widest field read by the first stage (depth, kind, index, offset, grid registers). -/
def pwW (n p : ℕ) : ℕ := max (max (OW.jW n) 3) (max (max (Prm.K₁ n p) (Prm.qQ n p)) (estar (Prm.L n p)))

theorem jW_le_pwW (n p : ℕ) : OW.jW n ≤ pwW n p := by unfold pwW; omega
theorem three_le_pwW (n p : ℕ) : 3 ≤ pwW n p := by unfold pwW; omega
theorem K₁_le_pwW (n p : ℕ) : Prm.K₁ n p ≤ pwW n p := by unfold pwW; omega
theorem qQ_le_pwW (n p : ℕ) : Prm.qQ n p ≤ pwW n p := by unfold pwW; omega
theorem estar_le_pwW (n p : ℕ) : estar (Prm.L n p) ≤ pwW n p := by unfold pwW; omega

/-- The field of `K` address bits from position `o` (`WireP.fldE`), the bit index at depth `1`; integer
table `0` holds the powers of two. -/
def fldT (o K : NE) : RE := .sumF K (.mul (.cst (.tab 0 (.lv 1))) (.var (.add o (.lv 1))))

/-- A weighted sum with the powers of two read from a table is the field. -/
theorem sum_pw {E : Env} {o K : ℕ} (hpw : ∀ i < K, E.tz 0 i = 2 ^ i) :
    XC.sumF K (fun i => WExp.mul (.cst (E.tz 0 i)) (.var (o + i))) = WireP.fldE o K :=
  sumF_congr fun i hi => by rw [hpw i hi]

/-! ### The decoder (numbers: `W_h - 1, p_J, j_W, p_C, p_X, K₁, p_O, q_Q, J, n_in`) -/

/-- Decoded word `u` (depth `0`) of `WireP.decEnt`. -/
def decT : XT :=
  let u : NE := .lv 0
  .ite .eq u (.lit 0) (.e (fldT (.prm 1) (.prm 2))) <|
  .ite .eq u (.lit 1) (.e (fldT (.prm 3) (.lit 3))) <|
  .ite .eq u (.lit 2) (.e (fldT (.prm 4) (.prm 5))) <|
  .ite .eq u (.lit 3) (.e (fldT (.prm 6) (.prm 7))) <|
  .e (.add (.cst (SelT.zc 1)) (.sar (.sub (.cst (.ofN (.prm 8))) (.var (.prm 9))) (.prm 0)))

/-- **The decoder template.** -/
def decWX : XP := .ofFn (.lit 5) decT

/-- **The environment fits the decoder** `WireP.decP n p r`. -/
structure DecWOK (n p r : ℕ) (E : Env) : Prop where
  hw1 : E.en 0 = PrmB.Wh n p - 1
  hpJ : E.en 1 = OW.pJ n p r
  hjW : E.en 2 = OW.jW n
  hpC : E.en 3 = OW.pC n p r
  hpX : E.en 4 = OW.pX n p r
  hK : E.en 5 = Prm.K₁ n p
  hpO : E.en 6 = OW.pO n p r
  hqQ : E.en 7 = Prm.qQ n p
  hJ : E.en 8 = Prm.J n
  hnIn : E.en 9 = WireP.nIn n p r
  hpw : ∀ i < pwW n p, E.tz 0 i = 2 ^ i

theorem decT_eval {n p r : ℕ} {E : Env} (hE : DecWOK n p r E) (u : ℕ) :
    decT.eval E [u] = WireP.decEnt n p r u := by
  simp only [decT, fldT, XT.eval, RE.eval, NE.eval, ZE.eval, Cmp.sel_eq, List.getD_cons_zero,
    List.getD_cons_succ, List.cons_append, List.nil_append, hE.hw1, hE.hpJ, hE.hjW, hE.hpC, hE.hpX,
    hE.hK, hE.hpO, hE.hqQ, hE.hJ, hE.hnIn, SelT.zc, Nat.cast_one]
  unfold WireP.decEnt
  split_ifs
  · rw [sum_pw fun i hi => hE.hpw i (lt_of_lt_of_le hi (jW_le_pwW n p))]
  · rw [sum_pw fun i hi => hE.hpw i (lt_of_lt_of_le hi (three_le_pwW n p))]
  · rw [sum_pw fun i hi => hE.hpw i (lt_of_lt_of_le hi (K₁_le_pwW n p))]
  · rw [sum_pw fun i hi => hE.hpw i (lt_of_lt_of_le hi (qQ_le_pwW n p))]
  · simp only [geZ]

/-- **The decoder template evaluates to the decoder of the first stage.** -/
theorem decWX_eval {n p r : ℕ} {E : Env} (hE : DecWOK n p r E) : decWX.eval E [] = WireP.decP n p r := by
  simp only [decWX, XP.eval, NE.eval, List.nil_append]
  exact range_map_eq_ofFn fun u => decT_eval hE u

/-! ### Inputs of the chain

Parameter layout: numbers `n_Ch, n_Z, J n_Z, p_H, J, g_W, e*, m`; integer tables `0, 1` (powers of two
and top-matrix words); number tables `0, 1` (offsets `regOff u 0` and coordinate-register widths `e_{u+1}`). -/

/-- Entry `q` (depth `0`) of the inputs of the chain (`WireP.adEnt`). -/
def adT : XT :=
  let q : NE := .lv 0
  let l : NE := .add (.div q (.prm 1)) (.lit 1)
  let t : NE := .mod q (.prm 1)
  let bl : NE := .add (.prm 3) (.mul (.sub (.prm 4) l) (.prm 5))
  let u : NE := .div (.sub t (.lit 1)) (.prm 7)
  let h : NE := .mod (.sub t (.lit 1)) (.prm 7)
  .ite .lt q (.prm 2)
    (.ite .eq t (.lit 0) (.e (fldT bl (.prm 6)))
      (.e (fldT (.add bl (.add (.tab 0 u) (.mul h (.tab 1 u)))) (.tab 1 u))))
    (.e (.cst (.tab 1 (.sub q (.prm 2)))))

/-- **The template of the inputs of the chain.** -/
def adWX : XP := .ofFn (.prm 0) adT

/-- **The environment fits the inputs of the chain** `WireP.adP n p r M`. -/
structure AdWOK (n p r : ℕ) (M : ChainC.Mat (Prm.d₀ n) (Prm.s n) (Prm.J n)) (E : Env) : Prop where
  hnCh : E.en 0 = AddrP.nCh n p
  hnZ : E.en 1 = WireP.nZ n p
  hJZ : E.en 2 = Prm.J n * WireP.nZ n p
  hpH : E.en 3 = OW.pH n p r
  hJ : E.en 4 = Prm.J n
  hgW : E.en 5 = OW.gW n p
  hes : E.en 6 = estar (Prm.L n p)
  hm : E.en 7 = fieldDeg n
  hpw : ∀ i < pwW n p, E.tz 0 i = 2 ^ i
  hM : ∀ i, E.tz 1 i = ChainC.matIn (dimR (Prm.d₀ n) (Prm.s n) (Prm.J n)) (PrmB.eS n p (Prm.J n)) M i
  hR : ∀ u < Prm.L n p, E.tn 0 u = OW.regOff n p u 0
  heu : ∀ u < Prm.L n p, E.tn 1 u = eu (Prm.L n p) (u + 1)

theorem regOff_split (n p u h : ℕ) :
    OW.regOff n p u 0 + h * eu (Prm.L n p) (u + 1) = OW.regOff n p u h := by
  unfold OW.regOff; ring

theorem adT_eval {n p r : ℕ} {M : ChainC.Mat (Prm.d₀ n) (Prm.s n) (Prm.J n)} {E : Env}
    (hE : AdWOK n p r M E) (q : ℕ) : adT.eval E [q] = WireP.adEnt n p r M q := by
  simp only [adT, fldT, XT.eval, RE.eval, NE.eval, ZE.eval, Cmp.sel_eq, Cmp.sel_lt, List.getD_cons_zero,
    List.getD_cons_succ, List.cons_append, List.nil_append, hE.hnZ, hE.hJZ, hE.hpH, hE.hJ, hE.hgW, hE.hes,
    hE.hm, hE.hM]
  unfold WireP.adEnt WireP.gwE
  by_cases hq : q < Prm.J n * WireP.nZ n p
  · rw [ite_eq_left hq, ite_eq_left hq]
    by_cases h0 : q % WireP.nZ n p = 0
    · rw [ite_eq_left h0, ite_eq_left h0,
        sum_pw fun i hi => hE.hpw i (lt_of_lt_of_le hi (estar_le_pwW n p))]
      rfl
    · rw [ite_eq_right h0, ite_eq_right h0]
      have hlt : q % WireP.nZ n p < 1 + Prm.L n p * fieldDeg n := Nat.mod_lt q (WireP.nZ_pos n p)
      have hm : 0 < fieldDeg n := by
        rcases Nat.eq_zero_or_pos (fieldDeg n) with h | h
        · rw [h, Nat.mul_zero] at hlt
          omega
        · exact h
      have hu : (q % WireP.nZ n p - 1) / fieldDeg n < Prm.L n p := by
        apply Nat.div_lt_of_lt_mul
        rw [Nat.mul_comm]
        omega
      have hel := eu_le_estar (L := Prm.L n p) (u := (q % WireP.nZ n p - 1) / fieldDeg n + 1)
        (Nat.le_add_left 1 _) (Nat.succ_le_of_lt hu)
      simp only [hE.hR _ hu, hE.heu _ hu, regOff_split]
      rw [sum_pw fun i hi => hE.hpw i (lt_of_lt_of_le hi (hel.trans (estar_le_pwW n p)))]
      rfl
  · rw [ite_eq_right hq, ite_eq_right hq]

/-- **The input template evaluates to the inputs of the chain.** -/
theorem adWX_eval {n p r : ℕ} {M : ChainC.Mat (Prm.d₀ n) (Prm.s n) (Prm.J n)} {E : Env}
    (hE : AdWOK n p r M E) : adWX.eval E [] = WireP.adP n p r M := by
  simp only [adWX, XP.eval, NE.eval, List.nil_append, hE.hnCh]
  exact range_map_eq_ofFn fun q => adT_eval hE q

/-! ### The counted first stage -/

/-- The environments of the first stage on wire addresses. -/
structure PWEnvs where
  Edec : Env
  Ead : Env
  ch : LvT.ChEnvs
  oA : ℕ
  J : ℕ

/-- **The counted program of the first stage on wire addresses.** -/
def progWC (P : PWEnvs) : Cnt (List XE) := do
  let D ← decWX.evalC P.Edec 0 []
  let A ← adWX.evalC P.Ead 0 []
  let C ← LvT.chC P.ch P.J P.oA
  pure (D ++ (A ++ C))

/-- **The counted first stage emits the first stage on wire addresses.** -/
theorem progWC_val {n p r : ℕ} {M : ChainC.Mat (Prm.d₀ n) (Prm.s n) (Prm.J n)} {P : PWEnvs}
    (hdec : DecWOK n p r P.Edec) (had : AdWOK n p r M P.Ead) (hoA : P.oA = WireP.oA n p r)
    (hJ : P.J = Prm.J n)
    (hlv : ∀ l < Prm.J n, ∀ c, (LvT.lvC (P.ch.lv l) c).val = (ChainC.PL (Prm.L n p) (fieldDeg n) (Prm.d₀ n)
      (PrmB.Wh n p) (Prm.Dτ n p) (Prm.s n) (PrmB.Kf n) (PrmB.eS n p) l).map (XE.shift c))
    (hcad : ∀ l < Prm.J n, LvT.ChAdOK (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (Prm.s n) l (P.ch.Ead l))
    (hsh : ∀ l < Prm.J n, P.ch.sh l = l * (1 + Prm.L n p * fieldDeg n))
    (hin : ∀ l < Prm.J n, P.ch.inC (l + 1) = ChainC.inCh (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (Prm.s n) (l + 1))
    (hlen : ∀ l < Prm.J n, P.ch.len l = (ChainC.PL (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (PrmB.Wh n p)
      (Prm.Dτ n p) (Prm.s n) (PrmB.Kf n) (PrmB.eS n p) l).length) :
    (progWC P).val = WireP.prog n p r M := by
  simp only [progWC, val_bind, val_pure, XP.evalC_val, map_xshift_zero, decWX_eval hdec, adWX_eval had,
    hoA, hJ, LvT.chC_val (Prm.J n) hlv hcad hsh hin hlen, WireP.prog, AddrP.chainP]

/-! ### The environments from `(n, p, r)` and the input -/

/-- The powers `2^i`, `i < k`. -/
def pw2s (k : ℕ) : List ℤ := (List.range k).map fun i => (2 : ℤ) ^ i

theorem pw2s_get {k i : ℕ} (hi : i < k) : (pw2s k).getD i 0 = 2 ^ i := getD_map_range _ _ hi

/-- The numbers of the decoder. -/
def prmDecW (n p r : ℕ) : List ℕ :=
  [PrmB.Wh n p - 1, OW.pJ n p r, OW.jW n, OW.pC n p r, OW.pX n p r, Prm.K₁ n p, OW.pO n p r, Prm.qQ n p,
    Prm.J n, WireP.nIn n p r]

/-- **The environment of the decoder**, computed from `(n, p, r)`. -/
def envDecW (n p r : ℕ) : Env := envG (prmDecW n p r) [] [] [pw2s (pwW n p)]

theorem decWOK_envDecW (n p r : ℕ) : DecWOK n p r (envDecW n p r) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ hi => pw2s_get hi⟩

/-- The numbers of the inputs of the chain. -/
def prmAdW (n p r : ℕ) : List ℕ :=
  [AddrP.nCh n p, WireP.nZ n p, Prm.J n * WireP.nZ n p, OW.pH n p r, Prm.J n, OW.gW n p, estar (Prm.L n p),
    fieldDeg n]

/-- The tables of the inputs of the chain: the offsets and the widths of the coordinate registers. -/
def tabAdW (n p : ℕ) : List (List ℕ) :=
  [(List.range (Prm.L n p)).map fun u => OW.regOff n p u 0,
    (List.range (Prm.L n p)).map fun u => eu (Prm.L n p) (u + 1)]

/-- **The environment of the inputs of the chain**, computed from `(n, p, r)` and the words `mw` of
the top matrix. -/
def envAdW (n p r : ℕ) (mw : List ℤ) : Env := envG (prmAdW n p r) [] (tabAdW n p) [pw2s (pwW n p), mw]

/-- The words of the top matrix, read from the numerators of the input (`Gen.PrmC.mwsC`). -/
abbrev mwW (n p : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))) : List ℤ :=
  (PrmC.mwsC n Uin (dimR (Prm.d₀ n) (Prm.s n) (Prm.J n))).val

theorem adWOK_envAdW (n p r : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))) :
    AdWOK n p r (AddrP.Mtop n p Uin) (envAdW n p r (mwW n p Uin)) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ hi => pw2s_get hi, fun i => PrmC.mwsC_get Uin i,
    fun _ hu => getD_map_range _ _ hu, fun _ hu => getD_map_range _ _ hu⟩

/-- **The environments of the first stage on wire addresses**, computed from `(n, p, r)` and the
input: the chain environments are those of the address circuit's first stage. -/
def pWEnvs (n p r : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))) : PWEnvs where
  Edec := envDecW n p r
  Ead := envAdW n p r (mwW n p Uin)
  ch := PrmC.chEnvsOf (PrmC.lvDs n p)
  oA := WireP.oA n p r
  J := Prm.J n

/-- **The counted first stage at the environments from `(n, p, r)` and the input emits
`WireP.prog n p r (AddrP.Mtop n p U_in)`.** -/
theorem progWC_val_at (n p r : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))) :
    (progWC (pWEnvs n p r Uin)).val = WireP.prog n p r (AddrP.Mtop n p Uin) :=
  progWC_val (decWOK_envDecW n p r) (adWOK_envAdW n p r Uin) rfl rfl
    (fun _ hl c => PrmC.chEnvsOf_lv n p hl c) (fun _ hl => PrmC.chEnvsOf_ad n p hl)
    (fun _ hl => PrmC.chEnvsOf_sh n p hl) (fun _ hl => PrmC.chEnvsOf_inC n p hl)
    (fun _ hl => PrmC.chEnvsOf_len n p hl)

/-! ### The cost -/

theorem decWX_cdA : decWX.cdA [] = (5, 1) := by decide
theorem adWX_cdA : adWX.cdA [] = (5, 2) := by decide

/-- The operations of the decoder. -/
theorem decWX_ob (E : Env) : decWX.ob E [] = 75 + 15 * E.en 2 + 15 * E.en 5 + 15 * E.en 7 := by
  simp only [decWX, decT, fldT, SelT.zc, XP.ob, XT.ob, RE.ob, NE.ob, NE.vb, ZE.ob]
  ring

/-- The operations of the inputs of the chain. -/
theorem adWX_ob (E : Env) : adWX.ob E [] = 8 * E.en 0 + 8 * (E.en 0 * E.en 6) + 20 * (E.en 0 * E.tnB 1) := by
  simp only [adWX, adT, fldT, XP.ob, XT.ob, RE.ob, NE.ob, NE.vb, ZE.ob]
  ring

/-- The operations charged to the decoder and the inputs of the chain. -/
def pwOps (P : PWEnvs) : ℕ := decWX.ob P.Edec [] + adWX.ob P.Ead []

/-- **The cost of the counted first stage on wire addresses**: the environments bounded by `M`, the
offsets of the chain below `2^Z`, and `431 M³ < 2^Z`. -/
theorem progWC_cost_le {P : PWEnvs} {M Z : ℕ} (hM : 1 ≤ M) (hZ : 1 ≤ Z) (hdec : EnvB P.Edec M)
    (had : EnvB P.Ead M) (tdec : P.Edec.TabOK) (tad : P.Ead.TabOK) (hch : LvT.ChFit P.ch M Z P.J P.oA)
    (h : 431 * M ^ 3 < 2 ^ Z) :
    (progWC P).cost ≤ (pwOps P + LvT.chOps P.ch P.J) * cB Z := by
  have h1 : M ≤ M ^ 3 := Nat.le_self_pow (by norm_num) M
  have h2 : M ^ 2 ≤ M ^ 3 := Nat.pow_le_pow_right hM (by norm_num)
  have h0 : (0 : ℕ) < 2 ^ Z := by positivity
  have c1 := XP.cost_le_of_cdA decWX hM hdec tdec hZ h0
    (by rw [decWX_cdA]; show 5 * M ^ 1 < 2 ^ Z; rw [pow_one]; omega)
  have c2 := XP.cost_le_of_cdA adWX hM had tad hZ h0 (by rw [adWX_cdA]; show 5 * M ^ 2 < 2 ^ Z; omega)
  have c3 := LvT.chC_cost_le hM hZ h P.J P.oA hch
  simp only [progWC, cost_bind, cost_pure, add_zero]
  unfold pwOps
  simp only [Nat.add_mul]
  omega

/-- The operations of the decoder and of the inputs of the chain at the environments from
`(n, p, r)`: `75 + 15 (j_W + K₁ + q_Q) + n_Ch (8 + 8 e* + 20 e_1)`, with `e_1 = max_u e_{u+1}`. -/
theorem pwOps_at (n p r : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))) :
    pwOps (pWEnvs n p r Uin) = 75 + 15 * OW.jW n + 15 * Prm.K₁ n p + 15 * Prm.qQ n p +
      (8 * AddrP.nCh n p + 8 * (AddrP.nCh n p * estar (Prm.L n p)) +
        20 * (AddrP.nCh n p * lmax ((List.range (Prm.L n p)).map fun u => eu (Prm.L n p) (u + 1)))) := by
  unfold pwOps
  rw [decWX_ob, adWX_ob]
  rfl


end FirstWT

end GenS

end Refined

end LinearQuerySynthesis

import LinearQuerySynthesis.Consistency.PromiseA2WireTerm
import LinearQuerySynthesis.Consistency.Generation.CampW9e.TermValA
import LinearQuerySynthesis.Consistency.Generation.CampD10.Statements


/-! # The new terminal stage `WireTA.progTA` -/

open scoped Matrix Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false

namespace LinearQuerySynthesis

namespace Refined

namespace WireTAv

open SLC SLC.WExp XC Exec Bin ChainC WireT

/- The old and the new word lengths are opaque here: the terminal parameters `WireT.T` and `WireTA.T`
differ only in the field `W`, and unifying them field by field must not unfold `WT`, `WTA`. -/
attribute [local irreducible] WireT.WT WireTA.WTA

section Params

variable (n p r : ℕ)

theorem progTA_length : (WireTA.progTA n p r).length = 4 + TmA.nTW (WireTA.T n p r) (Prm.qQ n p) + 1 := by
  simp only [WireTA.progTA, List.length_append, List.length_ofFn, TmA.TermA_length, List.length_singleton]
  omega

theorem outTA_lt : WireTA.outTA n p r < nT n p r + (WireTA.progTA n p r).length := by
  rw [progTA_length]; unfold WireTA.outTA oTm; omega

theorem preWA_vars (u : ℕ) (hu : u < 4) : (WireTA.preWA n p r u).VarsLt (nT n p r + u) := by
  unfold WireTA.preWA
  split_ifs with h0 h1 h2
  · exact ⟨trivial, ⟨trivial, show KMt n p r + 4 < nT n p r + u by unfold nT; omega⟩⟩
  · exact ⟨show nT n p r < nT n p r + u by omega, show KMt n p r + 4 < nT n p r + u by
      unfold nT; omega⟩
  · exact sumF_varsLt _ _ fun i hi => ⟨trivial, show KMt n p r + 5 + i < nT n p r + u by
      unfold nT; omega⟩
  · exact ⟨⟨show nT n p r + 1 < nT n p r + u by omega, trivial⟩,
      ⟨show KMt n p r + 3 < nT n p r + u by unfold nT; omega,
        ⟨trivial, show nT n p r + 2 < nT n p r + u by omega⟩⟩⟩

/--  The new terminal block reads earlier words only. -/
theorem blkTA_ok : XLetsOK (WireTA.blkTA n p r) (oTm n p r) := by
  have hK := KMt_eq n p r
  have h4 : ∀ j, (msrc n p r j).VarsLt (oTm n p r) := fun j =>
    WExp.VarsLt.mono (show nT n p r ≤ oTm n p r by unfold oTm; omega) (msrc_vars n p r j)
  exact TmA.TermA_ok (WireTA.T n p r) (Prm.qQ n p) r (Prm.bB n p) (Prm.Kh n p)
    (show pr n p r < oTm n p r by unfold pr oTm; omega)
    (show KMt n p r + 1 < oTm n p r by unfold oTm nT; omega)
    (show KMt n p r + 2 < oTm n p r by unfold oTm nT; omega) h4
    (show Prm.K₁ n p + KRq n p + (Prm.Kh n p + CoefR.KF r) ≤ nT n p r + 4 by unfold nT; omega)

theorem finWA_ok : XLetsOK [XE.e (WireTA.finWA n p r)] (WireTA.outTA n p r) := by
  intro j hj
  simp only [List.length_singleton] at hj
  obtain rfl : j = 0 := by omega
  show (WireTA.finWA n p r).VarsLt _
  refine ⟨⟨show KMt n p r < _ by unfold WireTA.outTA oTm nT; omega, show nT n p r < _ by
    unfold WireTA.outTA oTm; omega⟩, show WireTA.selTA n p r < _ by
      simp only [WireTA.selTA, WireTA.outTA, TmA.oPW, TmA.oC2, TmA.oC1, TmA.nTW]; omega⟩

theorem progTA_ok : XLetsOK (WireTA.progTA n p r) (nT n p r) := by
  have hb := blkTA_ok n p r
  have hf := finWA_ok n p r
  have hlen : (WireTA.blkTA n p r).length = TmA.nTW (WireTA.T n p r) (Prm.qQ n p) :=
    TmA.TermA_length _ _ _ _ _ _ _ _ _ _
  have hpre : XLetsOK (List.ofFn (fun u : Fin 4 => XE.e (WireTA.preWA n p r u))) (nT n p r) :=
    xLetsOK_ofFn.2 fun u => preWA_vars n p r u u.2
  unfold WireTA.progTA
  generalize WireTA.blkTA n p r = B at hb hlen ⊢
  refine xLetsOK_append.2 ⟨hpre, ?_⟩
  rw [List.length_ofFn]
  refine xLetsOK_append.2 ⟨hb, ?_⟩
  rw [hlen]
  exact hf

end Params

section Values

variable {n p r : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}
  (a : Fin (OW.width n p r) → ZMod 2)

theorem GTA_fix : XIsFix (WireTA.progTA n p r) (WireTA.GTA n p r Uin a) (nT n p r) :=
  fix_xletsEval _ _ _ (progTA_ok n p r)

/-- **The input words of the new terminal stage are those of the old one** (both read `WireT.xT`). -/
theorem GTA_inp {q : ℕ} (hq : q < nT n p r) : WireTA.GTA n p r Uin a q = GT n p r Uin a q := by
  rw [WireTA.GTA, xletsEval_lt _ _ _ hq, GT, xletsEval_lt _ _ _ hq]

theorem GTA_mask {b : ℕ} (hb : b < KMt n p r) :
    WireTA.GTA n p r Uin a b = ((OW.bitAt a b).val : ℤ) := by
  rw [GTA_inp a (by unfold nT; omega)]; exact GT_mask a hb

theorem GTA_valid_w (hA : AddrP.AdmW n p Uin) :
    WireTA.GTA n p r Uin a (KMt n p r) = if OW.depthW a ≤ Prm.J n then 1 else 0 := by
  rw [GTA_inp a (by unfold nT; omega)]; exact GT_valid_w a hA

theorem GTA_depth_w (hA : AddrP.AdmW n p Uin) :
    WireTA.GTA n p r Uin a (KMt n p r + 1) = (OW.depthW a : ℤ) := by
  rw [GTA_inp a (by unfold nT; omega)]; exact GT_depth_w a hA

theorem GTA_kind_w (hA : AddrP.AdmW n p Uin) :
    WireTA.GTA n p r Uin a (KMt n p r + 2) = ((OW.kindW a : ℕ) : ℤ) := by
  rw [GTA_inp a (by unfold nT; omega)]; exact GT_kind_w a hA

theorem GTA_off_w (hA : AddrP.AdmW n p Uin) :
    WireTA.GTA n p r Uin a (KMt n p r + 3) = ((OW.offW a : ℕ) : ℤ) := by
  rw [GTA_inp a (by unfold nT; omega)]; exact GT_off_w a hA

theorem GTA_X_w (hA : AddrP.AdmW n p Uin) :
    WireTA.GTA n p r Uin a (KMt n p r + 4) = (OW.fieldV a (OW.pX n p r) (Prm.K₁ n p) : ℤ) := by
  rw [GTA_inp a (by unfold nT; omega)]; exact GT_X_w a hA

theorem GTA_lab {i : ℕ} (hi : i < Prm.K₁ n p) :
    WireTA.GTA n p r Uin a (KMt n p r + 5 + i) = ((OW.labW a ⟨i, hi⟩).val : ℤ) := by
  rw [GTA_inp a (by unfold nT; omega)]; exact GT_lab a hi

end Values

section Block

variable {n p r : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}
  (a : Fin (OW.width n p r) → ZMod 2)

theorem GTA_pre {u : ℕ} (hu : u < 4) :
    WireTA.GTA n p r Uin a (nT n p r + u) = (WireTA.preWA n p r u).eval (WireTA.GTA n p r Uin a) := by
  have h := GTA_fix (Uin := Uin) a
  unfold WireTA.progTA at h
  generalize WireTA.blkTA n p r = B at h
  exact (xIsFix_ofFn.1 (xIsFix_append.1 h).1) ⟨u, hu⟩

theorem GTA_blkFix : XIsFix (WireTA.blkTA n p r) (WireTA.GTA n p r Uin a) (oTm n p r) := by
  have h := GTA_fix (Uin := Uin) a
  unfold WireTA.progTA at h
  generalize WireTA.blkTA n p r = B at h ⊢
  have h2 := (xIsFix_append.1 h).2
  rw [List.length_ofFn] at h2
  exact (xIsFix_append.1 h2).1

theorem GTA_fin : WireTA.GTA n p r Uin a (WireTA.outTA n p r) = (WireTA.finWA n p r).eval (WireTA.GTA n p r Uin a) := by
  have h := GTA_fix (Uin := Uin) a
  unfold WireTA.progTA at h
  have hlen : (WireTA.blkTA n p r).length = TmA.nTW (WireTA.T n p r) (Prm.qQ n p) :=
    TmA.TermA_length _ _ _ _ _ _ _ _ _ _
  generalize WireTA.blkTA n p r = B at h hlen
  have h2 := (xIsFix_append.1 h).2
  rw [List.length_ofFn] at h2
  have h3 := (xIsFix_append.1 h2).2
  rw [hlen] at h3
  have := h3 0 (by simp)
  simp only [List.getElem_cons_zero, Nat.add_zero] at this
  exact this

theorem WTA_ge : aT n p + Prm.qQ n p + 4 < WireTA.WTA n p r - 1 := by unfold WireTA.WTA; omega

/-- `v_X = [X ≤ d₀ + L - 1]`. -/
theorem GTA_vX_w (hA : AddrP.AdmW n p Uin) :
    WireTA.GTA n p r Uin a (nT n p r) = if Xv a ≤ dT n + Prm.L n p - 1 then 1 else 0 := by
  have h := GTA_pre (Uin := Uin) a (u := 0) (by norm_num)
  rw [add_zero] at h
  rw [h, WireTA.preWA, ite_eq_left rfl]
  have hX : Xv a < 2 ^ Prm.K₁ n p := OW.fieldV_lt a _ _
  have hdL := dL_le (n := n) (p := p)
  have hd := d_pos (n := n)
  have hW := WTA_ge (n := n) (p := p) (r := r)
  have hev : (sub (cst ((dT n + Prm.L n p - 1 : ℕ) : ℤ)) (var (KMt n p r + 4))).eval
      (WireTA.GTA n p r Uin a) = ((dT n + Prm.L n p - 1 : ℕ) : ℤ) - Xv a := by
    simp only [WExp.eval, GTA_X_w a hA]
  have hR : InRange (WireTA.WTA n p r) ((sub (cst ((dT n + Prm.L n p - 1 : ℕ) : ℤ))
      (var (KMt n p r + 4))).eval (WireTA.GTA n p r Uin a)) := by
    rw [hev]
    refine CfB.inR2 (K := Prm.K₁ n p) ?_ (by unfold aT eSc at hW; omega)
    have h1 : (Xv a : ℤ) < 2 ^ Prm.K₁ n p := by exact_mod_cast hX
    have h2 : ((dT n + Prm.L n p - 1 : ℕ) : ℤ) ≤ 2 ^ Prm.K₁ n p := by
      exact_mod_cast (show dT n + Prm.L n p - 1 ≤ 2 ^ Prm.K₁ n p by omega)
    rw [abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α := ℤ) (Xv a),
      Nat.cast_nonneg (α := ℤ) (dT n + Prm.L n p - 1)]
  by_cases hc : Xv a ≤ dT n + Prm.L n p - 1
  · rw [ite_eq_left hc]
    have : (Xv a : ℤ) ≤ ((dT n + Prm.L n p - 1 : ℕ) : ℤ) := by exact_mod_cast hc
    exact AngC.geZ_one hR (by rw [hev]; linarith)
  · rw [ite_eq_right hc]
    have : ((dT n + Prm.L n p - 1 : ℕ) : ℤ) < Xv a := by exact_mod_cast (not_le.1 hc)
    exact AngC.geZ_zero hR (by rw [hev]; linarith)

theorem GTA_Xc_w (hA : AddrP.AdmW n p Uin) : WireTA.GTA n p r Uin a (nT n p r + 1) = (Xc a : ℤ) := by
  rw [GTA_pre a (by norm_num), WireTA.preWA, ite_eq_right (by norm_num), ite_eq_left rfl]
  simp only [WExp.eval]
  rw [GTA_vX_w a hA, GTA_X_w a hA, Xc]
  split_ifs <;> simp

theorem GTA_N : WireTA.GTA n p r Uin a (nT n p r + 2) = (bitsNat (OW.labW a) : ℤ) := by
  rw [GTA_pre a (by norm_num), WireTA.preWA, ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_left rfl,
    sumF_eval, bitsNat_eq_sum, Nat.cast_sum,
    ← Fin.sum_univ_eq_sum_range (fun i => (WExp.mul (cst (2 ^ i)) (var (KMt n p r + 5 + i))).eval
      (WireTA.GTA n p r Uin a)) (Prm.K₁ n p)]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [WExp.eval]
  rw [GTA_lab a i.2]
  push_cast; ring

theorem GTA_r_w (hA : AddrP.AdmW n p Uin) : WireTA.GTA n p r Uin a (pr n p r) = (rW a : ℤ) := by
  show WireTA.GTA n p r Uin a (nT n p r + 3) = _
  rw [GTA_pre a (by norm_num), WireTA.preWA, ite_eq_right (by norm_num), ite_eq_right (by norm_num),
    ite_eq_right (by norm_num)]
  simp only [WExp.eval]
  rw [GTA_Xc_w a hA, GTA_off_w a hA, GTA_N a, rW]
  push_cast; ring

end Block

section PIn

variable {n p r : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}
  (a : Fin (OW.width n p r) → ZMod 2)

theorem idx_lt {i c : ℕ} (hi : i < dT n) (hc : c < dT n) : i * dT n + c < dT n * dT n := by
  have : (i + 1) * dT n ≤ dT n * dT n := Nat.mul_le_mul_right _ hi
  nlinarith

theorem mask_eqA :
    (WireTA.T n p r).K₁ + (WireTA.T n p r).K₂ + (WireTA.T n p r).Kh + (WireTA.T n p r).bF =
      KMt n p r := by
  rw [KMt_eq]
  show Prm.K₁ n p + (KRq n p + CoefR.KF r - 1) + Prm.Kh n p + 1 = _
  have := KF_pos r
  omega

theorem GTA_matB_w (hA : AddrP.AdmW n p Uin) {q : ℕ} (hq : q < dT n * dT n) :
    (WireTA.GTA n p r Uin a (mB n p r + q)).natAbs ≤ 2 ^ (WireT.eT n p + 1) ∧
      (WireTA.GTA n p r Uin a (mB n p r + (dT n * dT n + q))).natAbs ≤ 2 ^ (WireT.eT n p + 1) := by
  rw [GTA_inp a (show mB n p r + q < nT n p r by unfold nT mB; omega),
    GTA_inp a (show mB n p r + (dT n * dT n + q) < nT n p r by unfold nT mB; omega)]
  exact GT_matB_w a hA hq

/--  **The inputs of the prefix of the new terminal block along an address**. -/
theorem pInA (hA : AddrP.AdmW n p Uin) :
    (WireTA.T n p r).PIn (pr n p r) (msrc n p r) (oTm n p r) (WireTA.GTA n p r Uin a) (rW a)
      (XnT (Uin := Uin) a) (YnT (Uin := Uin) a) := by
  have hd := d_pos (n := n)
  have hK1 : Prm.K₁ n p ≤ aT n p := by unfold aT; omega
  have hdK : dT n ≤ 2 ^ Prm.K₁ n p := by have := dL_le (n := n) (p := p); omega
  have hKA : 2 ^ Prm.K₁ n p ≤ 2 ^ aT n p := Nat.pow_le_pow_right (by norm_num) hK1
  obtain ⟨-, hn⟩ := Mh0_facts_w a hA
  have hmk := mask_eqA (n := n) (p := p) (r := r)
  refine
    { fix := TmA.TermA_fix_pre _ _ _ _ _ (GTA_blkFix a)
      hr := GTA_r_w a hA
      hrA := rW_lt a
      hcR := by show 0 < (dT n + Prm.L n p) * 2 ^ eSc n p; positivity
      hcRA := AddrT.cR_le
      hcT := Nat.two_pow_pos _
      hcTA := Nat.pow_le_pow_right (by norm_num) (show eSc n p ≤ aT n p by unfold aT; omega)
      hdA := le_trans hdK hKA
      hd := hd
      hX := fun i c hi hc => by
        show (msrc n p r (2 * (i * dT n + c))).eval (WireTA.GTA n p r Uin a) = XnT a i c
        rw [msrc_even hi hc]
        simp only [WExp.eval, XnT]
        exact GTA_inp a (by have := idx_lt hi hc; unfold nT mB; omega)
      hY := fun i c hi hc => by
        show (msrc n p r (2 * (i * dT n + c) + 1)).eval (WireTA.GTA n p r Uin a) = YnT a i c
        rw [msrc_odd hi hc]
        simp only [WExp.eval, YnT]
        exact GTA_inp a (by have := idx_lt hi hc; unfold nT mB; omega)
      hXb := fun i c hi hc => (XnT_bd_w a hA ⟨i, hi⟩ ⟨c, hc⟩).1
      hYb := fun i c hi hc => (XnT_bd_w a hA ⟨i, hi⟩ ⟨c, hc⟩).2
      hS := AddrT.FF_leG (WireTA.T n p r) (AddrT.msG_sum_leG (WireTA.T n p r)
        (Uq := WireP.Mh n p r Uin a 0) hn (fun i c => repT_w a hA i c))
      hWa := WTA_ge
      hmask := fun m hm => by
        have hm' : m < KMt n p r := by rw [← hmk]; exact hm
        rw [GTA_mask a hm']
        have := ZMod.val_lt (OW.bitAt a m)
        omega
      hmC := fun j hj => by
        have hj' : j < 2 * (dT n * dT n) := hj
        unfold msrc
        rw [ite_eq_left hj']
        have hj2 : j / 2 < dT n * dT n := by omega
        split_ifs with h2
        · exact (GTA_matB_w a hA hj2).1
        · exact (GTA_matB_w a hA hj2).2
      hmS := fun j => by unfold msrc; split_ifs <;> simp [WExp.size]
      hWc := by
        show 41 * (WireTA.T n p r).V0 + dT n + Prm.K₁ n p + (KRq n p + CoefR.KF r - 1) +
          Prm.Kh n p + 1 + 10 < WireTA.WTA n p r - 1
        rw [show (WireTA.T n p r).V0 = (tP n p r 0).V0 from rfl]
        unfold WireTA.WTA; omega }

/--  **The inputs of the new terminal block along an address**: no angle, gate or residue-width condition. -/
theorem twAInA (hA : AddrP.AdmW n p Uin) :
    TmA.TWAIn (WireTA.T n p r) (Prm.qQ n p) r (Prm.bB n p) (Prm.Kh n p) (pr n p r)
      (KMt n p r + 1) (KMt n p r + 2) (msrc n p r) (oTm n p r) (WireTA.GTA n p r Uin a) (rW a)
      (XnT (Uin := Uin) a) (YnT (Uin := Uin) a) where
  fix := GTA_blkFix a
  pin := pInA a hA
  hp1 := by
    rw [GTA_depth_w a hA]
    have := WireP.depth_lt a
    have hjA : 2 ^ OW.jW n ≤ 2 ^ aT n p := Nat.pow_le_pow_right (by norm_num) jW_le_aT
    exact ⟨by positivity, by exact_mod_cast (show OW.depthW a ≤ 2 ^ aT n p by omega)⟩
  hp2 := by
    rw [GTA_kind_w a hA]
    have : (OW.kindW a : ℕ) < 8 := (OW.kindW a).2
    have hA8 : 8 ≤ 2 ^ aT n p := (AddrT.aT_ge (n := n) (p := p)).1
    exact ⟨by positivity, by exact_mod_cast (show (OW.kindW a : ℕ) ≤ 2 ^ aT n p by omega)⟩
  hq := rfl
  hK := by
    show (KRq n p + CoefR.KF r - 1) + Prm.Kh n p + 1 =
      TmW.KR (Prm.qQ n p) (Prm.bB n p) + (Prm.Kh n p + CoefR.KF r)
    have := KF_pos r
    unfold KRq; omega
  hKh := qQ_lt_Kh
  hWA := CfA.hW_WTA n p r

end PIn

section Circuit

variable {n p r : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}
  (a : Fin (OW.width n p r) → ZMod 2)

/-- **The input words of the stage lie in the range of its word length.** -/
theorem in_rangeA (hA : AddrP.AdmW n p Uin) {u : ℕ} (hu : u < nT n p r) :
    InRange (WireTA.WTA n p r) (WireTA.GTA n p r Uin a u) := by
  have w2 : 2 * (WireT.eT n p + 1) + 8 < WireTA.WTA n p r - 1 := by unfold WireTA.WTA; omega
  have hW := WTA_ge (n := n) (p := p) (r := r)
  unfold aT eSc at hW
  have hb01 : ∀ {x : ℤ}, x = 0 ∨ x = 1 → InRange (WireTA.WTA n p r) x := fun h =>
    CfB.inR2 (CfB.abs01 h) (by omega)
  have hnn : ∀ {x : ℤ} {K : ℕ}, 0 ≤ x → x ≤ 2 ^ K → K < WireTA.WTA n p r - 1 →
      InRange (WireTA.WTA n p r) x :=
    fun h0 h1 hK => CfB.inR2 (by rw [abs_of_nonneg h0]; exact h1) hK
  by_cases h1 : u < KMt n p r
  · rw [GTA_mask a h1]; exact hb01 (bit01 _)
  by_cases h2 : u = KMt n p r
  · subst h2; rw [GTA_valid_w a hA]; exact hb01 (by split_ifs <;> simp)
  by_cases h3 : u = KMt n p r + 1
  · subst h3; rw [GTA_depth_w a hA]
    have hd := WireP.depth_lt a
    have hj := jW_le_aT (n := n) (p := p)
    unfold aT eSc at hj
    exact hnn (by positivity) (by exact_mod_cast hd.le) (by omega)
  by_cases h4 : u = KMt n p r + 2
  · subst h4; rw [GTA_kind_w a hA]
    have hk : (OW.kindW a : ℕ) < 2 ^ 3 := (OW.kindW a).2
    exact hnn (by positivity) (by exact_mod_cast hk.le) (by omega)
  by_cases h5 : u = KMt n p r + 3
  · subst h5; rw [GTA_off_w a hA]
    have hk : (OW.offW a : ℕ) < 2 ^ Prm.qQ n p := (OW.offW a).2
    exact hnn (by positivity) (by exact_mod_cast hk.le) (by omega)
  by_cases h6 : u = KMt n p r + 4
  · subst h6; rw [GTA_X_w a hA]
    have hk := OW.fieldV_lt a (OW.pX n p r) (Prm.K₁ n p)
    exact hnn (by positivity) (by exact_mod_cast hk.le) (by omega)
  by_cases h7 : u < mB n p r
  · obtain ⟨i, rfl⟩ : ∃ i, u = KMt n p r + 5 + i := ⟨u - (KMt n p r + 5), by omega⟩
    rw [GTA_lab a (show i < Prm.K₁ n p by unfold mB at h7; omega)]
    exact hb01 (bit01 _)
  obtain ⟨q, rfl⟩ : ∃ q, u = mB n p r + q := ⟨u - mB n p r, by omega⟩
  have hq : q < 2 * (dT n * dT n) := by unfold nT mB at hu; omega
  have hab : ∀ {x : ℤ}, x.natAbs ≤ 2 ^ (WireT.eT n p + 1) → InRange (WireTA.WTA n p r) x := fun h =>
    CfB.inR2 (K := WireT.eT n p + 1) (by rw [Int.abs_eq_natAbs]; exact_mod_cast h) (by omega)
  by_cases hq1 : q < dT n * dT n
  · exact hab (GTA_matB_w a hA hq1).1
  · obtain ⟨q', rfl⟩ : ∃ q', q = dT n * dT n + q' := ⟨q - dT n * dT n, by omega⟩
    exact hab (GTA_matB_w a hA (show q' < dT n * dT n by omega)).2

/-- The words before the block lie in the range of the word length. -/
theorem preWA_allIn (hA : AddrP.AdmW n p Uin) (u : Fin 4) :
    (WireTA.preWA n p r u).AllIn (WireTA.WTA n p r) (WireTA.GTA n p r Uin a) := by
  have hW := WTA_ge (n := n) (p := p) (r := r)
  unfold aT eSc at hW
  have hX : |WireTA.GTA n p r Uin a (KMt n p r + 4)| ≤ 2 ^ Prm.K₁ n p := by
    rw [GTA_X_w a hA, abs_of_nonneg (by positivity)]
    exact_mod_cast (OW.fieldV_lt a _ _).le
  have hv : |WireTA.GTA n p r Uin a (nT n p r)| ≤ 2 ^ Prm.K₁ n p := by
    have h1 : (1 : ℤ) ≤ 2 ^ Prm.K₁ n p := one_le_pow₀ (by norm_num)
    rw [GTA_vX_w a hA]
    split_ifs
    · rw [abs_one]; exact h1
    · rw [abs_zero]; exact le_trans zero_le_one h1
  have heSc : eSc n p = Prm.qQ n p + Prm.K₁ n p := rfl
  have hKe : 2 ^ Prm.K₁ n p ≤ 2 ^ eSc n p := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hQe : 2 ^ Prm.qQ n p ≤ 2 ^ eSc n p := Nat.pow_le_pow_right (by norm_num) (by omega)
  rcases u with ⟨u, hu⟩
  unfold WireTA.preWA
  split_ifs with h0 h1 h2
  · have hdL := dL_le (n := n) (p := p)
    have hc : |((dT n + Prm.L n p - 1 : ℕ) : ℤ)| ≤ 2 ^ Prm.K₁ n p := by
      rw [abs_of_nonneg (by positivity)]
      exact_mod_cast (show dT n + Prm.L n p - 1 ≤ 2 ^ Prm.K₁ n p by omega)
    exact (CfB.BV.gz (CfB.BV.sb (CfB.BV.ct hc) (CfB.BV.vr hX))).allIn (by omega)
  · exact (CfB.BV.ml (CfB.BV.vr hv) (CfB.BV.vr hX)).allIn (by omega)
  · exact WireP.fldE_allIn (o := KMt n p r + 5) (K := Prm.K₁ n p) (by omega)
      fun i hi => by rw [GTA_lab a hi]; exact bit01 _
  · have hXc : |WireTA.GTA n p r Uin a (nT n p r + 1)| ≤ 2 ^ eSc n p := by
      rw [GTA_Xc_w a hA, abs_of_nonneg (by positivity)]
      have h1 := Xc_lt a
      have h2 := dL_le (n := n) (p := p)
      exact_mod_cast (show Xc a ≤ 2 ^ eSc n p by omega)
    have hO : |WireTA.GTA n p r Uin a (KMt n p r + 3)| ≤ 2 ^ eSc n p := by
      rw [GTA_off_w a hA, abs_of_nonneg (by positivity)]
      have h1 : (OW.offW a : ℕ) < 2 ^ Prm.qQ n p := (OW.offW a).2
      exact_mod_cast (show (OW.offW a : ℕ) ≤ 2 ^ eSc n p by omega)
    have hN : |WireTA.GTA n p r Uin a (nT n p r + 2)| ≤ 2 ^ eSc n p := by
      rw [GTA_N a, abs_of_nonneg (by positivity)]
      have h1 := bitsNat_lt (OW.labW a)
      exact_mod_cast (show bitsNat (OW.labW a) ≤ 2 ^ eSc n p by omega)
    exact (CfB.BV.ad (CfB.BV.ml (CfB.BV.vr hXc) (CfB.BV.ct (CfB.abs_pow2 (eSc n p))))
      (CfB.BV.ad (CfB.BV.vr hO)
        (CfB.BV.ml (CfB.BV.ct (CfB.abs_pow2 (Prm.qQ n p))) (CfB.BV.vr hN)))).allIn
      (by unfold eSc; omega)

/-- The output word lies in the range of the word length. -/
theorem finWA_allIn (hA : AddrP.AdmW n p Uin) :
    (WireTA.finWA n p r).AllIn (WireTA.WTA n p r) (WireTA.GTA n p r Uin a) := by
  have hW := WTA_ge (n := n) (p := p) (r := r)
  have hb01 : ∀ {x : ℤ}, x = 0 ∨ x = 1 → InRange (WireTA.WTA n p r) x := fun h =>
    CfB.inR2 (CfB.abs01 h) (by omega)
  have h1 : WireTA.GTA n p r Uin a (KMt n p r) = 0 ∨ WireTA.GTA n p r Uin a (KMt n p r) = 1 := by
    rw [GTA_valid_w a hA]; split_ifs <;> simp
  have h2 : WireTA.GTA n p r Uin a (nT n p r) = 0 ∨ WireTA.GTA n p r Uin a (nT n p r) = 1 := by
    rw [GTA_vX_w a hA]; split_ifs <;> simp
  have hs : InRange (WireTA.WTA n p r) (WireTA.GTA n p r Uin a (WireTA.selTA n p r)) := by
    have := wexp_inRange ((twAInA a hA).pW_allIn (u := 2) (by norm_num))
    rwa [← (twAInA a hA).fixP 2 (by norm_num)] at this
  have h12 : WireTA.GTA n p r Uin a (KMt n p r) * WireTA.GTA n p r Uin a (nT n p r) = 0 ∨
      WireTA.GTA n p r Uin a (KMt n p r) * WireTA.GTA n p r Uin a (nT n p r) = 1 := by
    rcases h1 with h | h <;> rcases h2 with h' | h' <;> simp [h, h']
  unfold WireTA.finWA
  simp only [WExp.AllIn, WExp.eval]
  refine ⟨⟨hb01 h1, hb01 h2, hb01 h12⟩, hs, ?_⟩
  rcases h12 with h | h <;> rw [h]
  · rw [zero_mul]; exact inRange_zero
  · rw [one_mul]; exact hs

/-- **Every word of the program lies in the range of the word length**, and the preconditions
hold. -/
theorem progTA_allIn (hA : AddrP.AdmW n p Uin) :
    ∀ y ∈ WireTA.progTA n p r, y.AllIn (WireTA.WTA n p r) (WireTA.GTA n p r Uin a) ∧ y.Pre (WireTA.GTA n p r Uin a) := by
  have hblk : ∀ y ∈ WireTA.blkTA n p r, y.AllIn (WireTA.WTA n p r) (WireTA.GTA n p r Uin a) ∧ y.Pre (WireTA.GTA n p r Uin a) :=
    (twAInA a hA).allIn_pre
  intro y hy
  unfold WireTA.progTA at hy
  generalize WireTA.blkTA n p r = B at hy hblk
  simp only [List.mem_append, List.mem_singleton] at hy
  rcases hy with h | h | rfl
  · obtain ⟨u, rfl⟩ := List.mem_ofFn.1 h
    exact ⟨preWA_allIn a hA u, trivial⟩
  · exact hblk y h
  · exact ⟨finWA_allIn a hA, trivial⟩

/-- **The Boolean circuit of the terminal stage**, on the words read from the first stage: well
formed, every word holds the value of the run and lies below the end of the circuit, and at most
`2 + 32 W_T² · size` gates. -/
theorem stage_circuitA (hA : AddrP.AdmW n p Uin) :
    WF (nT n p r * WireTA.WTA n p r) (WireTA.circTA n p r) ∧
      (∀ u < nT n p r + (WireTA.progTA n p r).length,
        Holds (run (inBits (WireTA.WTA n p r) (nT n p r) (WireTA.GTA n p r Uin a)) (nT n p r * WireTA.WTA n p r)
            (WireTA.circTA n p r)) (WireTA.outWA n p r u) (WireTA.WTA n p r) (WireTA.GTA n p r Uin a u)) ∧
      (∀ u < nT n p r + (WireTA.progTA n p r).length,
        Below (nT n p r * WireTA.WTA n p r + (WireTA.circTA n p r).length) (WireTA.outWA n p r u)) ∧
      (WireTA.circTA n p r).length ≤ 2 + 32 * WireTA.WTA n p r ^ 2 * xletsSize (WireTA.progTA n p r) := by
  have hW1 : 1 ≤ WireTA.WTA n p r := by have := WTA_ge (n := n) (p := p) (r := r); omega
  obtain ⟨c1, c2, c3⟩ := xletCirc_of_fix hW1 (progTA_ok n p r) (x := WireTA.GTA n p r Uin a)
    (fun _ _ => rfl) (fun u hu => in_rangeA a hA hu) (GTA_fix a) (progTA_allIn a hA)
  exact ⟨c1, c2, xletCirc_below hW1 (progTA_ok n p r) (fun u hu => in_rangeA a hA hu) (GTA_fix a)
    (progTA_allIn a hA), c3⟩

end Circuit

section Slot

/--  The identity matrix on the dyadic grid (copy of `AddrP.idIn`). -/
def idInB (n p : ℕ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)) :=
  fun i j => if i = j then ⟨2 ^ Prm.inExp n p, 0⟩ else ⟨0, 0⟩

/--
 **The identity is an admissible input** (exactly a unitary; copy of
`UC3W12h.idIn_adm`).
-/
theorem idInB_adm (n p : ℕ) : AddrP.Adm n p (idInB n p) := by
  refine ⟨1, fun i j => ?_⟩
  have hE : (0 : ℝ) < 2 ^ Prm.inExp n p := by positivity
  have hval : (idInB n p i j).toC =
      ((1 : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j := by
    show _ = (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j
    apply Complex.ext
    · rw [DyC.toC_re]
      by_cases h : i = j
      · subst h
        simp [idInB, hE.ne']
      · simp [idInB, h, Matrix.one_apply_ne h]
    · rw [DyC.toC_im]
      by_cases h : i = j
      · subst h
        simp [idInB]
      · simp [idInB, h, Matrix.one_apply_ne h]
  rw [hval, sub_self, norm_zero]
  positivity

/-- The identity is within the operator tolerance. -/
theorem idInB_admW (n p : ℕ) : AddrP.AdmW n p (idInB n p) := AddrP.Adm.admW (idInB_adm n p)

variable {n p r : ℕ}

/-- The target slot interface of a slot given by its fields (stated on the fields, so that the
projections of the constructor are never compared with the stage definitions by unfolding). -/
theorem specW_mk {circ : List Gt} {src : ℕ → ℕ} {W nIn : ℕ} {out : List ℕ}
    {v : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)) → (Fin (OW.width n p r) → ZMod 2) → ℤ}
    (h1 : 1 ≤ W) (h2 : WF (nIn * W) circ)
    (h3 : ∀ Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)), AddrP.AdmW n p Uin →
      (∀ k < nIn, src k < WireP.nIn n p r + (WireP.prog n p r (AddrP.Mtop n p Uin)).length) ∧
      ∀ a : Fin (OW.width n p r) → ZMod 2, ∃ F : ℕ → ℤ,
        (∀ k < nIn, F k = WireP.G n p r Uin a (src k)) ∧
        Holds (run (inBits W nIn F) (nIn * W) circ) out W (v Uin a) ∧
        Below (nIn * W + circ.length) out) :
    (WireB.Slot.mk circ src W nIn out).SpecW n p r v :=
  ⟨h1, h2, h3⟩

/--  **The new terminal stage meets the slot interface** at the operator tolerance. -/
theorem termSlotA_specW' (n p r : ℕ) :
    (WireB.Slot.mk (WireTA.circTA n p r) (src1 n p r) (WireTA.WTA n p r) (nT n p r)
      (WireTA.outWA n p r (WireTA.outTA n p r))).SpecW n p r
      (fun Uin a => WireTA.GTA n p r Uin a (WireTA.outTA n p r)) := by
  have hl := outTA_lt n p r
  exact specW_mk (by have := WTA_ge (n := n) (p := p) (r := r); omega)
    (stage_circuitA (r := r) (fun _ => 0) (idInB_admW n p)).1
    fun Uin hA => ⟨fun k hk => WireM.src1_lt hk, fun a => ⟨WireTA.GTA n p r Uin a,
      fun k hk => (GTA_inp a hk).trans (GT_inp a hk),
      (stage_circuitA a hA).2.1 _ hl, (stage_circuitA a hA).2.2.1 _ hl⟩⟩

end Slot

end WireTAv

end Refined

end LinearQuerySynthesis


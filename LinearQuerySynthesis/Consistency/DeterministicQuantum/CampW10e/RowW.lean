import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW10e.WireRS2
import LinearQuerySynthesis.Consistency.PromiseA2WireProg
import LinearQuerySynthesis.Consistency.PromiseA2WireRowV
import LinearQuerySynthesis.Consistency.PromiseA2WireRowS
import LinearQuerySynthesis.Consistency.PromiseA2WireRowO
import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW10e.RowSCirc
import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW10e.RowWS
import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW10e.WireRS1
import LinearQuerySynthesis.Consistency.Generation.AFExtra.RowLayout
import LinearQuerySynthesis.Consistency.Generation.Camp.D4.Statements
import LinearQuerySynthesis.Consistency.PromiseAddrLeafW

/- Supporting definitions and lemmas (`GRS_valid_w`, `GRS_depth_w`, `GRS_kind_w`, `GRS_off_w`, `GRS_grid_w`, `GRS_q_w`, ...). -/


/-! ## The row stage at the operator tolerance `AddrP.AdmW` -/

set_option autoImplicit false

namespace LinearQuerySynthesis

namespace Refined

namespace WireRS

section W1

open SLC SLC.WExp XC Exec FbC Bin CholE Matrix ChainC Decoder WireR

variable {n p r : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}
  (a : Fin (OW.width n p r) → ZMod 2)

theorem GRS_valid_w (hA : AddrP.AdmW n p Uin) :
    GRS n p r Uin a (KMr n p r) = if OW.depthW a ≤ Prm.J n then 1 else 0 := by
  have := nIn_ge n p r
  rw [GRS_inp a (by omega), srcR, ite_eq_right (lt_irrefl _), ite_eq_left rfl]
  exact WireP.G_valid_w a hA

theorem GRS_depth_w (hA : AddrP.AdmW n p Uin) :
    GRS n p r Uin a (KMr n p r + 1) = (OW.depthW a : ℤ) := by
  have := nIn_ge n p r
  rw [GRS_inp a (by omega), srcR, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
  exact WireP.G_depth_w a hA

theorem GRS_kind_w (hA : AddrP.AdmW n p Uin) :
    GRS n p r Uin a (KMr n p r + 2) = ((OW.kindW a : ℕ) : ℤ) := by
  have := nIn_ge n p r
  rw [GRS_inp a (by omega), srcR, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left rfl]
  exact WireP.G_kind_w a hA

theorem GRS_off_w (hA : AddrP.AdmW n p Uin) :
    GRS n p r Uin a (KMr n p r + 3) = ((OW.offW a : ℕ) : ℤ) := by
  have := nIn_ge n p r
  rw [GRS_inp a (by omega), srcR, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
  exact WireP.G_off_w a hA

/-- **The grid words of level `i + 1`.** -/
theorem GRS_grid_w (hA : AddrP.AdmW n p Uin) {i t : ℕ} (hi : i < Prm.J n) (ht : t < nZ n p) :
    GRS n p r Uin a (gB n p r i + t) = PhaseC.gridWord (OW.zAt a (i + 1)) t := by
  have := gB_le n p r hi
  rw [GRS_inp a (by omega), srcR_grid n p r i, G_grid_w a hA hi ht]

theorem GRS_q_w (hA : AddrP.AdmW n p Uin) {i : ℕ} (hi : i < Prm.J n) :
    GRS n p r Uin a (pq n p r i) = (qRv a i : ℤ) := by
  rw [(GRS_blkParts (Uin := Uin) a hi).2.2.2.1, qrE]
  simp only [WExp.eval]
  rw [GRS_mR (Uin := Uin) a hi, GRS_aR (Uin := Uin) a hi, GRS_off_w a hA, GRS_N a, qRv]
  push_cast; ring

/-- **The inputs of the decoder of level `i + 1`**: the grid point `z_{i+1}` of the history. -/
theorem dec_LInS_w (hA : AddrP.AdmW n p Uin) {i : ℕ} (hi : i < Prm.J n) :
    (AddrR.dP n p (WWrS n p r) i).LIn n (gB n p r i) (oDe n p r i) (GRS n p r Uin a)
      (OW.zAt a (i + 1)) where
  lok := { fok := ⟨rfl, fun _ _ _ => rfl⟩, hbn := fun _ _ _ => rfl, hca := fun _ _ _ => rfl,
           hcm := fun _ _ _ _ => rfl }
  fix := (GRS_blkParts (Uin := Uin) a hi).2.2.2.2.1
  hz0 := by
    have := GRS_grid_w a hA hi (t := 0) (WireP.nZ_pos n p)
    rw [Nat.add_zero] at this
    rw [this, AddrR.gridWord_zero (n := n) (p := p)]
    rfl
  hz := fun u h => by
    have hm := one_le_fieldDeg n
    have hlt : 1 + ((u : ℕ) * fieldDeg n + h) < nZ n p := by
      have : ((u : ℕ) + 1) * fieldDeg n ≤ Prm.L n p * fieldDeg n := Nat.mul_le_mul_right _ u.2
      rw [Nat.succ_mul] at this; unfold nZ WireP.nZ; have := h.2; omega
    have := GRS_grid_w a hA hi hlt
    rw [show gB n p r i + (1 + ((u : ℕ) * fieldDeg n + h)) =
      gB n p r i + 1 + ((u : ℕ) * (AddrR.dP n p (WWrS n p r) i).m + h) by
        show _ = gB n p r i + 1 + ((u : ℕ) * fieldDeg n + h); omega] at this
    exact this.trans (AddrR.gridWord_succ (n := n) (p := p) (OW.zAt a (i + 1)) u h)
  heu := fun _ => rfl
  hes := rfl
  hEu := fun u hu => eu_le_estar (by omega) (by show u + 1 ≤ Prm.L n p; exact hu)
  hW := by
    have h := Rl_ltS (n := n) (p := p) (r := r) hi
    have h1 : (AddrR.dP n p (WWrS n p r) i).XL * (AddrR.dP n p (WWrS n p r) i).XL ≤
        DecC.DPar.LIn.Rl (AddrR.dP n p (WWrS n p r) i) := by
      unfold DecC.DPar.LIn.Rl; nlinarith
    exact_mod_cast lt_of_le_of_lt h1 h

/-- **The inputs of the row-word block of level `i + 1`**: the register number and the decoder
outputs. -/
theorem row_RInS_w (hA : AddrP.AdmW n p Uin) {i : ℕ} (hi : i < Prm.J n) :
    (rP n p r (WWrS n p r) i).RInS (pq n p r i) ((AddrR.dP n p (WWrS n p r) i).pSd (oDe n p r i))
      ((AddrR.dP n p (WWrS n p r) i).oU (oDe n p r i))
      ((AddrR.dP n p (WWrS n p r) i).pOk (oDe n p r i)) (oRw n p r i)
      (GRS n p r Uin a) (qRv a i) (m0R a i) (Aqw n p r) (uR a i) (okR a i) where
  fix := RwW.RowWS_fix_row _ _ _ _ _ _ _ (GRS_blkParts (Uin := Uin) a hi).2.2.2.2.2.1
  hq := GRS_q_w a hA hi
  hqA := qR_lt a hi
  hm0 := by
    rw [(dec_LInS_w a hA hi).sd_val]; unfold m0R; push_cast; rfl
  hm0A := m0R_lt a hi
  hu := fun j hj => by
    have hj' : j < AddrR.sL n i := hj
    have h := (dec_LInS_w a hA hi).u_val (i := j) hj
    have e : uR a i j = if (dFR a i).get ⟨j, hj'⟩ = 0 then 0 else 1 := by
      unfold uR; rw [dite_eq_left hj']
    refine ⟨?_, ?_⟩
    · rw [h, e]; simp only [Nat.cast_ite, Nat.cast_zero, Nat.cast_one]; rfl
    · rw [e]; split_ifs <;> omega
  hok := by
    refine ⟨?_, ?_⟩
    · rw [(dec_LInS_w a hA hi).ok_val]; simp only [okR, Nat.cast_ite, Nat.cast_zero, Nat.cast_one]
      rfl
    · unfold okR; split_ifs <;> omega
  hcWB := ⟨cWBw_pos n p r, cWBw_le n p r⟩
  hcWc := ⟨Nat.one_pos, Nat.one_le_two_pow⟩
  hcMA := by
    have h1 := AddrR.Lk_le n p hi
    have h2 : 2 ^ Prm.K₁ n p ≤ 2 ^ Aqw n p r := pow_Aq n p r (by unfold Aqw; omega)
    exact ⟨Nat.mul_pos (by omega) (kL_pos (n := n) i), h1.trans h2⟩
  hcMA' := rfl
  hk := kL_pos (n := n) i
  hX := by
    show 2 ^ Prm.qQ n p * (AddrR.kL n i + AddrR.sL n i + Prm.L n p + 1) +
      (AddrR.kL n i + AddrR.sL n i + Prm.L n p) + Prm.L n p + AddrR.sL n i ≤ 2 ^ Aqw n p r
    have h1 := AddrR.X_le n p hi
    have h2 : 2 ^ Prm.qQ n p * 2 ^ Prm.K₁ n p * 8 ≤ 2 ^ Aqw n p r := by
      rw [← pow_add, show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_add]
      exact pow_Aq n p r (by unfold Aqw; have := AddrR.L_pos n p; omega)
    have h3 : 1 ≤ 2 ^ Prm.qQ n p := Nat.one_le_two_pow
    have h4 : 2 ^ Prm.qQ n p * (AddrR.kL n i + AddrR.sL n i + Prm.L n p + 1) ≤
        2 ^ Prm.qQ n p * (2 ^ Prm.K₁ n p + 1) := Nat.mul_le_mul_left _ (by omega)
    have h5 : 1 ≤ 2 ^ Prm.K₁ n p := Nat.one_le_two_pow
    nlinarith
  htD := by
    show 2 ^ Aqw n p r * 2 ^ Aqw n p r ≤ 2 ^ tDw n p r
    rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by unfold tDw; omega)
  hW := by
    have := WWrS_big n p r
    show Aqw n p r + 4 < WWrS n p r - 1
    omega
  hbF := le_rfl
  hWg := by
    show 3 * GtC.Ks (Prm.qQ n p) 1 + (GtC.pF 1 + 3) * 2 + 8 < WWrS n p r - 1
    unfold WWrS WWr; omega

/-- **The setting of the row-word block of level `i + 1`** along an address: the inputs of the
block with binary coefficient records. -/
theorem row_setupS_w (hA : AddrP.AdmW n p Uin) {i : ℕ} (hi : i < Prm.J n) :
    RwW.RWInS (rP n p r (WWrS n p r) i) (Prm.qQ n p) r (Prm.bB n p) (Prm.Kh n p)
      (WireT.wrR n p r) (WireT.wiR n p r) (pq n p r i)
      ((AddrR.dP n p (WWrS n p r) i).pSd (oDe n p r i))
      ((AddrR.dP n p (WWrS n p r) i).oU (oDe n p r i))
      ((AddrR.dP n p (WWrS n p r) i).pOk (oDe n p r i)) (oRw n p r i)
      (GRS n p r Uin a) (qRv a i) (m0R a i) (Aqw n p r) (uR a i) (okR a i) where
  fix := (GRS_blkParts (Uin := Uin) a hi).2.2.2.2.2.1
  rin := row_RInS_w a hA hi
  hq := rfl
  hK := by
    show K2r n p r + Prm.Kh n p + 1 = _
    exact WireC.K2w_eq n p r
  hm01 := fun m hm => by
    have hmk := mask_eq n p r
    have hm' : m < KMr n p r := by
      have : m < Prm.K₁ n p + K2r n p r + Prm.Kh n p + 1 := hm
      omega
    rw [GRS_mask a hm']
    exact WireT.bit01 _
  hw := ⟨(CfB.dy_rootQ _ _).1.floor_eq, (CfB.dy_rootQ _ _).2.floor_eq⟩
  hKh := WireT.qQ_lt_Kh
  hWc := by
    show 4 * CfB.bP r (Prm.bB n p) + 2 * r + 3 * Prm.qQ n p + 3 * Prm.Kh n p + 60 <
      WWrS n p r - 1
    unfold WWrS WWr; omega

end W1

section W2a

open SLC SLC.WExp XC Exec FbC Bin CholE Matrix ChainC WireR

variable {n p r : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}
  (a : Fin (OW.width n p r) → ZMod 2)

/-- **The selection word of level `i + 1`**: the depth indicator, the bit of the target, and the
two parity words of the block selected by the kind. -/
theorem GRS_selv_w (hA : AddrP.AdmW n p Uin) {i : ℕ} (hi : i < Prm.J n) :
    GRS n p r Uin a (pSel n p r i) =
      (if (OW.depthW a : ℤ) = ((i + 1 : ℕ) : ℤ) then 1 else 0) * GRS n p r Uin a (pv n p r i) *
        ((if ((OW.kindW a : ℕ) : ℤ) = 2 then 1 else 0) *
            GRS n p r Uin a (RwW.oPW (rP n p r (WWrS n p r) i) (Prm.qQ n p) (Prm.bB n p)
              (oRw n p r i)) +
          (if ((OW.kindW a : ℕ) : ℤ) = 3 then 1 else 0) *
            GRS n p r Uin a (RwW.oPW (rP n p r (WWrS n p r) i) (Prm.qQ n p) (Prm.bB n p)
              (oRw n p r i) + 1)) := by
  have hW := WWrS_ge n p r
  have hd : OW.depthW a < 2 ^ OW.jW n := OW.fieldV_lt a _ _
  have hJ := WireP.J_lt_jW (n := n)
  have hk8 : (OW.kindW a : ℕ) < 8 := (OW.kindW a).2
  have hl := GRS_depth_w a hA
  have hκ := GRS_kind_w a hA
  have hXd : (1 : ℤ) ≤ ((2 ^ OW.jW n : ℕ) : ℤ) := by exact_mod_cast Nat.one_le_two_pow
  have hd0 : 0 ≤ GRS n p r Uin a (KMr n p r + 1) := by rw [hl]; positivity
  have hd1 : GRS n p r Uin a (KMr n p r + 1) ≤ ((2 ^ OW.jW n : ℕ) : ℤ) := by
    rw [hl]; exact_mod_cast hd.le
  have hk0 : 0 ≤ GRS n p r Uin a (KMr n p r + 2) := by rw [hκ]; positivity
  have hk1 : GRS n p r Uin a (KMr n p r + 2) ≤ ((8 : ℕ) : ℤ) := by
    rw [hκ]; exact_mod_cast hk8.le
  have h8 : ((8 : ℕ) : ℤ) * ((8 : ℕ) : ℤ) < 2 ^ (WWrS n p r - 1) := by
    have h : (2 : ℤ) ^ 7 ≤ 2 ^ (WWrS n p r - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    push_cast; linarith
  obtain ⟨e1, -⟩ := AddrC.eqE_vc (W := WWrS n p r) (c := ((i + 1 : ℕ) : ℤ)) hd0 hd1
    (by positivity) (by exact_mod_cast (show i + 1 ≤ 2 ^ OW.jW n by omega)) hXd
    (jW_sqRS (n := n) (p := p) (r := r))
  obtain ⟨e2, -⟩ := AddrC.eqE_vc (W := WWrS n p r) (c := 2) hk0 hk1 (by norm_num) (by norm_num)
    (by norm_num) h8
  obtain ⟨e3, -⟩ := AddrC.eqE_vc (W := WWrS n p r) (c := 3) hk0 hk1 (by norm_num) (by norm_num)
    (by norm_num) h8
  rw [(GRS_blkParts (Uin := Uin) a hi).2.2.2.2.2.2]
  simp only [selE, kd2, kd3, WExp.eval]
  rw [e1, e2, e3, hl, hκ]

end W2a

section W2b

open SLC SLC.WExp XC Exec FbC Bin CholE Matrix ChainC WireR

variable {n p r : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}

/-- The parity words of the row-word block of level `i + 1` are those of the existing row stage. -/
theorem par_eqS_w (hA : AddrP.AdmW n p Uin) (a : Fin (OW.width n p r) → ZMod 2) {i : ℕ}
    (hi : i < Prm.J n) :
    GRS n p r Uin a (RwW.oPW (rP n p r (WWrS n p r) i) (Prm.qQ n p) (Prm.bB n p) (oRw n p r i)) =
        GR n p r Uin a (RwW.oPW (rP n p r (WWr n p r) i) (Prm.qQ n p) (Prm.bB n p) (oRw n p r i)) ∧
      GRS n p r Uin a
          (RwW.oPW (rP n p r (WWrS n p r) i) (Prm.qQ n p) (Prm.bB n p) (oRw n p r i) + 1) =
        GR n p r Uin a
          (RwW.oPW (rP n p r (WWr n p r) i) (Prm.qQ n p) (Prm.bB n p) (oRw n p r i) + 1) := by
  have hG : ∀ u, u < KMr n p r → GRS n p r Uin a u = GR n p r Uin a u := fun u hu => by
    rw [GRS_mask a hu, WireR.GR_mask a hu]
  have hb : ∀ (v p' K : ℕ), p' + K ≤ KMr n p r →
      TmC.TPar.bsum (GRS n p r Uin a) v p' K = TmC.TPar.bsum (GR n p r Uin a) v p' K := by
    intro v p' K h
    unfold TmC.TPar.bsum
    exact Finset.sum_congr rfl fun m hm => by rw [hG _ (by have := Finset.mem_range.1 hm; omega)]
  have hd : ∀ {m : ℕ} (w : Fin m → ZMod 2) (pm : ℕ), pm + m ≤ KMr n p r →
      CfB.dotI w (GRS n p r Uin a) pm = CfB.dotI w (GR n p r Uin a) pm := by
    intro m w pm h
    unfold CfB.dotI
    exact Finset.sum_congr rfl fun j _ => by rw [hG _ (by have := j.2; omega)]
  have SS := row_setupS_w a hA hi
  have SR := WireR.row_setup_w a hA hi
  obtain ⟨x₁, V⟩ := row_valid a i (WWr n p r)
  have V' := valid_W (W' := WWrS n p r) V
  have hm := WireR.mask_eq n p r
  have hK : K2r n p r + Prm.Kh n p + 1 =
      (Prm.qQ n p + 1) + ((Prm.qQ n p + 1) + Prm.bB n p) + (Prm.Kh n p + CoefR.KF r) := SR.hK
  have eKR : RwW.KR (Prm.qQ n p) (Prm.bB n p) = (Prm.qQ n p + 1) + ((Prm.qQ n p + 1) + Prm.bB n p) :=
    rfl
  have eKC : CoefR.KC (Prm.Kh n p) r = Prm.Kh n p + CoefR.KF r := rfl
  refine ⟨?_, ?_⟩
  · rw [SS.row1W V'.hx₁ V'.hsel (V'.hFQ _ V'.hx₁), SR.row1W V.hx₁ V.hsel (V.hFQ _ V.hx₁)]
    simp only [FN_W n p r (WWrS n p r) (WWr n p r), K1_W n p r]
    exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·)
      (hb _ 0 (Prm.K₁ n p) (by omega)) (hb _ (Prm.K₁ n p) (Prm.qQ n p + 1) (by omega)))
      (hb _ (Prm.K₁ n p + (Prm.qQ n p + 1)) (Prm.qQ n p + 1) (by omega)))
      (hd _ (Prm.K₁ n p + RwW.KR (Prm.qQ n p) (Prm.bB n p)) (by omega))
  · rw [SS.row2W V'.hm2 (V'.hFQ _ SS.rin.x2_lt), SR.row2W V.hm2 (V.hFQ _ SR.rin.x2_lt)]
    simp only [FN_W n p r (WWrS n p r) (WWr n p r), x2N_W n p r (WWrS n p r) (WWr n p r),
      K1_W n p r]
    exact congrArg₂ (· + ·) (congrArg₂ (· + ·)
      (hb _ (Prm.K₁ n p) (Prm.qQ n p + 1) (by omega))
      (hb _ (Prm.K₁ n p + (Prm.qQ n p + 1)) (Prm.qQ n p + 1) (by omega)))
      (hd _ (Prm.K₁ n p + RwW.KR (Prm.qQ n p) (Prm.bB n p)) (by omega))

theorem GRS_out_w (hA : AddrP.AdmW n p Uin) (a : Fin (OW.width n p r) → ZMod 2) :
    GRS n p r Uin a (WireR.outR n p r) = WireR.GR n p r Uin a (WireR.outR n p r) := by
  have hK := nIn_ge n p r
  rw [GRS_finv a, WireR.GR_finv a, GRS_inp a (by omega), WireR.GR_inp a (by omega)]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.1 hi
  obtain ⟨e1, e2⟩ := par_eqS_w hA a hi'
  rw [GRS_selv_w a hA hi', WireR.GR_selv_w a hA hi', GRS_v a hi', WireR.GR_v a hi', e1, e2]

end W2b

section W2c

open SLC SLC.WExp XC Exec FbC Bin CholE Matrix ChainC WireR

variable {n p r : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}
  (a : Fin (OW.width n p r) → ZMod 2)

/-- **The input words of the row stage are in range.** -/
theorem inp_rangeRS_w (hA : AddrP.AdmW n p Uin) {q : ℕ} (hq : q < nIn n p r) :
    InRange (WWrS n p r) (GRS n p r Uin a q) := by
  have hW := WWrS_big n p r
  have hWl := WWrS_lin n p r
  have hAq : Prm.qQ n p + Prm.L n p + 1 ≤ Aqw n p r := by unfold Aqw; omega
  have e1 : pLb n p r = KMr n p r + 4 := rfl
  have e2 : pMb n p r = KMr n p r + 4 + Prm.K₁ n p := rfl
  have e3 : pAb n p r = KMr n p r + 4 + 2 * Prm.K₁ n p := rfl
  by_cases h1 : q < KMr n p r
  · rw [GRS_mask a h1]; exact bitWS _
  by_cases h2 : q = KMr n p r
  · subst h2; rw [GRS_valid_w a hA]
    split_ifs
    · exact inRWpS (k := 1) (by norm_num) (by norm_num) (by omega)
    · exact inRWpS (k := 1) (by norm_num) (by norm_num) (by omega)
  by_cases h3 : q = KMr n p r + 1
  · subst h3; rw [GRS_depth_w a hA]
    have hd : OW.depthW a < 2 ^ OW.jW n := OW.fieldV_lt a _ _
    exact inRWpS (k := OW.jW n) (by positivity) (by exact_mod_cast hd) (by omega)
  by_cases h4 : q = KMr n p r + 2
  · subst h4; rw [GRS_kind_w a hA]
    have hk8 : (OW.kindW a : ℕ) < 2 ^ 3 := (OW.kindW a).2
    exact inRWpS (k := 3) (by positivity) (by exact_mod_cast hk8) (by omega)
  by_cases h5 : q = KMr n p r + 3
  · subst h5; rw [GRS_off_w a hA]
    have ho : (OW.offW a : ℕ) < 2 ^ Prm.qQ n p := (OW.offW a).2
    exact inRWpS (k := Prm.qQ n p) (by positivity) (by exact_mod_cast ho) (by omega)
  by_cases h6 : q < pMb n p r
  · obtain ⟨b, rfl⟩ : ∃ b, q = pLb n p r + b := ⟨q - pLb n p r, by omega⟩
    rw [GRS_lab a (show b < Prm.K₁ n p by omega)]; exact bitWS _
  by_cases h7 : q < pAb n p r
  · obtain ⟨b, rfl⟩ : ∃ b, q = pMb n p r + b := ⟨q - pMb n p r, by omega⟩
    rw [GRS_mbit a (show b < Prm.K₁ n p by omega)]; exact bitWS _
  by_cases h8 : q < KMr n p r + 4 + 3 * Prm.K₁ n p
  · obtain ⟨b, rfl⟩ : ∃ b, q = pAb n p r + b := ⟨q - pAb n p r, by omega⟩
    rw [GRS_abit a (show b < Prm.K₁ n p by omega)]; exact bitWS _
  -- the grid words of the history
  have hz := WireP.nZ_pos n p
  set i := (q - (KMr n p r + 4 + 3 * Prm.K₁ n p)) / nZ n p with hi
  set t := (q - (KMr n p r + 4 + 3 * Prm.K₁ n p)) % nZ n p with ht
  have hq' : q = gB n p r i + t := by
    have := Nat.div_add_mod (q - (KMr n p r + 4 + 3 * Prm.K₁ n p)) (nZ n p)
    rw [← hi, ← ht] at this
    unfold gB; rw [Nat.mul_comm i]; omega
  have htz : t < nZ n p := Nat.mod_lt _ hz
  have hiJ : i < Prm.J n := by
    have e : nIn n p r = KMr n p r + 4 + 3 * Prm.K₁ n p + Prm.J n * nZ n p := rfl
    have e' : Prm.J n * nZ n p = nZ n p * Prm.J n := Nat.mul_comm _ _
    have h1 : q - (KMr n p r + 4 + 3 * Prm.K₁ n p) < nZ n p * Prm.J n := by omega
    exact Nat.div_lt_of_lt_mul h1
  rw [hq', GRS_grid_w a hA hiJ htz]
  obtain ⟨g0, g1⟩ := AddrR.gridWord_lt (OW.zAt a (i + 1)) t
  have := AddrR.estar_le (n := n) (p := p)
  exact inRWpS (k := estar (Prm.L n p)) g0 g1 (by omega)

/-- The register number of a level is in range. -/
theorem qr_allInS_w (hA : AddrP.AdmW n p Uin) {i : ℕ} (hi : i < Prm.J n) :
    (qrE n p r i).AllIn (WWrS n p r) (GRS n p r Uin a) := by
  have hW := WWrS_big n p r
  have hAq : Prm.qQ n p + K2r n p r + 3 * Prm.K₁ n p ≤ Aqw n p r := by unfold Aqw; omega
  have hX := AddrR.X_le n p hi
  have hks : AddrR.kL n i = AddrC.kL n i := rfl
  have hK1 : 2 ^ Prm.K₁ n p ≤ 2 ^ (Prm.qQ n p + Prm.K₁ n p) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have hqm : 2 ^ Prm.qQ n p ≤ 2 ^ (Prm.qQ n p + Prm.K₁ n p) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have bm : |GRS n p r Uin a (pmR n p r i)| ≤ 2 ^ (Prm.qQ n p + Prm.K₁ n p) := by
    rw [GRS_mR (Uin := Uin) a hi, abs_of_nonneg (by positivity)]
    have := mRv_le a i
    exact_mod_cast (show mRv a i ≤ 2 ^ (Prm.qQ n p + Prm.K₁ n p) by omega)
  have ba : |GRS n p r Uin a (paR n p r i)| ≤ 2 ^ (Prm.qQ n p + Prm.K₁ n p) := by
    rw [GRS_aR (Uin := Uin) a hi, abs_of_nonneg (by positivity)]
    have := aRv_lt a i
    exact_mod_cast (show aRv a i ≤ 2 ^ (Prm.qQ n p + Prm.K₁ n p) by omega)
  have bo : |GRS n p r Uin a (KMr n p r + 3)| ≤ 2 ^ (Prm.qQ n p + Prm.K₁ n p) := by
    rw [GRS_off_w a hA, abs_of_nonneg (by positivity)]
    have : (OW.offW a : ℕ) < 2 ^ Prm.qQ n p := (OW.offW a).2
    exact_mod_cast (show (OW.offW a : ℕ) ≤ 2 ^ (Prm.qQ n p + Prm.K₁ n p) by omega)
  have bN : |GRS n p r Uin a (pN n p r)| ≤ 2 ^ (Prm.qQ n p + Prm.K₁ n p) := by
    rw [GRS_N a, abs_of_nonneg (by positivity)]
    have := bitsNat_lt (OW.labW a)
    exact_mod_cast (show bitsNat (OW.labW a) ≤ 2 ^ (Prm.qQ n p + Prm.K₁ n p) by omega)
  have cW : |((cWBw n p r : ℕ) : ℤ)| ≤ 2 ^ (1 + Prm.qQ n p + K2r n p r + 2 * Prm.K₁ n p) := by
    rw [abs_of_nonneg (by positivity)]; unfold cWBw; push_cast; exact le_rfl
  have ck : |((AddrC.kL n i : ℕ) : ℤ)| ≤ 2 ^ Prm.K₁ n p := by
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast (show AddrC.kL n i ≤ 2 ^ Prm.K₁ n p by omega)
  have c2 : |(2 : ℤ)| ≤ 2 ^ 1 := by norm_num
  exact (CfB.BV.ad
    (CfB.BV.ml (CfB.BV.ct cW) (CfB.BV.ad (CfB.BV.ml (CfB.BV.vr bm) (CfB.BV.ct ck)) (CfB.BV.vr ba)))
    (CfB.BV.ml (CfB.BV.ct c2) (CfB.BV.ad (CfB.BV.vr bo)
      (CfB.BV.ml (CfB.BV.ct (CfB.abs_pow2 (Prm.qQ n p + K2r n p r + Prm.K₁ n p)))
        (CfB.BV.vr bN))))).allIn (by omega)

/-- The parity words of the block of level `i + 1`. -/
theorem par_bdRS_w (hA : AddrP.AdmW n p Uin) {i u : ℕ} (hi : i < Prm.J n) (hu : u < 2) :
    (GRS n p r Uin a (RwW.oPW (rP n p r (WWrS n p r) i) (Prm.qQ n p) (Prm.bB n p) (oRw n p r i) +
      u)).natAbs ≤ 2 ^ (tDw n p r * 8) := by
  obtain ⟨x₁, V⟩ := row_valid a i (WWrS n p r)
  exact (row_setupS_w a hA hi).parW_bd V (htARS (n := n) (p := p) (r := r)) (hWrRS i)
    (Kt_le n p r) (hmaskRS a i) hu

/-- The selection word of level `i + 1` is at most `2^{8 t_D + 1}`. -/
theorem sel_bdRS_w (hA : AddrP.AdmW n p Uin) {i : ℕ} (hi : i < Prm.J n) :
    (GRS n p r Uin a (pSel n p r i)).natAbs ≤ 2 ^ (tDw n p r * 8 + 1) := by
  have h0 := par_bdRS_w a hA hi (u := 0) (by norm_num)
  have h1 := par_bdRS_w a hA hi (u := 1) (by norm_num)
  rw [Nat.add_zero] at h0
  have hv : (GRS n p r Uin a (pv n p r i)).natAbs ≤ 1 := by
    rcases v01S a hi with h | h <;> rw [h] <;> simp
  rw [GRS_selv_w a hA hi, Int.natAbs_mul, Int.natAbs_mul]
  calc _ ≤ 1 * 1 * 2 ^ (tDw n p r * 8 + 1) :=
        Nat.mul_le_mul (Nat.mul_le_mul (WireC.i01 _) hv) (sum2_bd _ _ h0 h1)
    _ = 2 ^ (tDw n p r * 8 + 1) := by ring

set_option maxHeartbeats 2000000 in
/-- **The selection word of level `i + 1` is in range.** -/
theorem sel_allInRS_w (hA : AddrP.AdmW n p Uin) {i : ℕ} (hi : i < Prm.J n) :
    (selE n p r (WWrS n p r) i).AllIn (WWrS n p r) (GRS n p r Uin a) := by
  have hW := WWrS_ge n p r
  have hWl := WWrS_lin n p r
  have hd : OW.depthW a < 2 ^ OW.jW n := OW.fieldV_lt a _ _
  have hJ := WireP.J_lt_jW (n := n)
  have hk8 : (OW.kindW a : ℕ) < 8 := (OW.kindW a).2
  have hl := GRS_depth_w a hA
  have hκ := GRS_kind_w a hA
  have hXd : (1 : ℤ) ≤ ((2 ^ OW.jW n : ℕ) : ℤ) := by exact_mod_cast Nat.one_le_two_pow
  have hd0 : 0 ≤ GRS n p r Uin a (KMr n p r + 1) := by rw [hl]; positivity
  have hd1 : GRS n p r Uin a (KMr n p r + 1) ≤ ((2 ^ OW.jW n : ℕ) : ℤ) := by
    rw [hl]; exact_mod_cast hd.le
  have hk0 : 0 ≤ GRS n p r Uin a (KMr n p r + 2) := by rw [hκ]; positivity
  have hk1 : GRS n p r Uin a (KMr n p r + 2) ≤ ((8 : ℕ) : ℤ) := by
    rw [hκ]; exact_mod_cast hk8.le
  have h8 : ((8 : ℕ) : ℤ) * ((8 : ℕ) : ℤ) < 2 ^ (WWrS n p r - 1) := by
    have h : (2 : ℤ) ^ 7 ≤ 2 ^ (WWrS n p r - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    push_cast; linarith
  obtain ⟨e1, a1⟩ := AddrC.eqE_vc (W := WWrS n p r) (c := ((i + 1 : ℕ) : ℤ)) hd0 hd1
    (by positivity) (by exact_mod_cast (show i + 1 ≤ 2 ^ OW.jW n by omega)) hXd
    (jW_sqRS (n := n) (p := p) (r := r))
  obtain ⟨e2, a2⟩ := AddrC.eqE_vc (W := WWrS n p r) (c := 2) hk0 hk1 (by norm_num) (by norm_num)
    (by norm_num) h8
  obtain ⟨e3, a3⟩ := AddrC.eqE_vc (W := WWrS n p r) (c := 3) hk0 hk1 (by norm_num) (by norm_num)
    (by norm_num) h8
  have h0 := par_bdRS_w a hA hi (u := 0) (by norm_num)
  have h1 := par_bdRS_w a hA hi (u := 1) (by norm_num)
  rw [Nat.add_zero] at h0
  have hv : (GRS n p r Uin a (pv n p r i)).natAbs ≤ 2 ^ 0 := by
    rcases v01S a hi with h | h <;> rw [h] <;> simp
  have rr : ∀ (x : ℤ) (k : ℕ), x.natAbs ≤ 2 ^ k → k ≤ tDw n p r * 8 + 1 →
      InRange (WWrS n p r) x := fun x k hx hk => inRWrS hx (by omega)
  have hs := sum2_bd (GRS n p r Uin a (KMr n p r + 2) = 2) (GRS n p r Uin a (KMr n p r + 2) = 3)
    h0 h1
  have hev : ((if GRS n p r Uin a (KMr n p r + 1) = ((i + 1 : ℕ) : ℤ) then (1 : ℤ) else 0) *
      GRS n p r Uin a (pv n p r i)).natAbs ≤ 2 ^ 0 := by
    rw [Int.natAbs_mul]
    calc _ ≤ 1 * 1 := Nat.mul_le_mul (WireC.i01 _) hv
      _ = 2 ^ 0 := by norm_num
  simp only [selE, kd2, kd3, WExp.AllIn, WExp.eval]
  rw [e1, e2, e3]
  refine ⟨⟨a1, rr _ 0 hv (by omega), rr _ 0 hev (by omega)⟩,
    ⟨⟨a2, rr _ (tDw n p r * 8) h0 (by omega),
        rr _ (tDw n p r * 8) (mb1 _ _ _ (WireC.i01 _) h0) (by omega)⟩,
      ⟨a3, rr _ (tDw n p r * 8) h1 (by omega),
        rr _ (tDw n p r * 8) (mb1 _ _ _ (WireC.i01 _) h1) (by omega)⟩,
      rr _ (tDw n p r * 8 + 1) hs (by omega)⟩,
    rr _ (tDw n p r * 8 + 1) ?_ (by omega)⟩
  rw [Int.natAbs_mul]
  calc _ ≤ 2 ^ 0 * 2 ^ (tDw n p r * 8 + 1) := Nat.mul_le_mul hev hs
    _ = 2 ^ (tDw n p r * 8 + 1) := by ring

set_option maxHeartbeats 2000000 in
/-- **The output word is in range.** -/
theorem fin_allInRS_w (hA : AddrP.AdmW n p Uin) : (finE n p r).AllIn (WWrS n p r) (GRS n p r Uin a) := by
  have hWl := WWrS_lin n p r
  have hJp : Prm.J n < 2 ^ Prm.J n := Nat.lt_two_pow_self
  have hval : GRS n p r Uin a (KMr n p r) = 0 ∨ GRS n p r Uin a (KMr n p r) = 1 := by
    rw [GRS_valid_w a hA]; split_ifs <;> simp
  have hs : ∀ j ≤ Prm.J n, (∑ i ∈ Finset.range j, GRS n p r Uin a (pSel n p r i)).natAbs ≤
      j * 2 ^ (tDw n p r * 8 + 1) := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Finset.sum_range_succ]
      refine (Int.natAbs_add_le _ _).trans ?_
      have := ih (by omega)
      have := sel_bdRS_w a hA (i := j) (by omega)
      rw [Nat.succ_mul]; omega
  have hJb : Prm.J n * 2 ^ (tDw n p r * 8 + 1) ≤ 2 ^ (Prm.J n + (tDw n p r * 8 + 1)) := by
    have := Nat.mul_le_mul_right (2 ^ (tDw n p r * 8 + 1)) hJp.le
    rwa [← pow_add] at this
  have hr : ∀ j ≤ Prm.J n,
      InRange (WWrS n p r) (∑ i ∈ Finset.range j, GRS n p r Uin a (pSel n p r i)) :=
    fun j hj => inRWrS ((hs j hj).trans ((Nat.mul_le_mul_right _ hj).trans hJb)) (by omega)
  have hr' : ∀ j ≤ Prm.J n, InRange (WWrS n p r)
      (∑ i ∈ Finset.range j, (var (pSel n p r i)).eval (GRS n p r Uin a)) := hr
  refine ⟨inp_rangeRS_w a hA (by have := nIn_ge n p r; omega),
    sumF_allIn _ _ (fun i hi => inRWrS (sel_bdRS_w a hA hi) (by omega)) hr', ?_⟩
  rw [sumF_eval]
  show InRange _ (GRS n p r Uin a (KMr n p r) *
    ∑ i ∈ Finset.range (Prm.J n), GRS n p r Uin a (pSel n p r i))
  rcases hval with h0 | h1
  · rw [h0, zero_mul]; exact inRange_zero
  · rw [h1, one_mul]; exact hr _ le_rfl

end W2c

end WireRS

end Refined

end LinearQuerySynthesis

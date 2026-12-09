import LinearQuerySynthesis.Consistency.Generation.CampW9j.LayA
import LinearQuerySynthesis.Consistency.PromiseA2WireColS
import LinearQuerySynthesis.Consistency.Generation.Camp.D9.ColBlkA
import LinearQuerySynthesis.Consistency.PromiseA2WireColV
import LinearQuerySynthesis.Consistency.PromiseAddrLeafW

/-! # The values of the column stage `WireCA` -/

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator

namespace LinearQuerySynthesis

namespace Refined

namespace WireCA

open SLC SLC.WExp XC Exec FbC Bin CholE Matrix ChainC WireC

theorem WWA_ge (n p r : ℕ) :
    PrmB.Wh n p + 20 * VW n p r + 2 * Prm.J n + 4 * OW.jW n + 64 ≤ WWA n p r := by
  unfold WWA; omega

section Values

variable {n p r : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}
  (a : Fin (OW.width n p r) → ZMod 2)

theorem GCA_fix : XIsFix (progCA n p r) (GCA n p r Uin a) (nC n p r) :=
  fix_xletsEval _ _ _ (progCA_ok n p r)

/-- **On the inputs and the two first entries the values are those of `WireC.GC`.** -/
theorem GCA_eq_GC {u : ℕ} (hu : u < nC n p r + 2) : GCA n p r Uin a u = GC n p r Uin a u := by
  unfold GCA GC progCA progC
  simp only [List.cons_append, List.nil_append, xletsEval]
  rw [xletsEval_lt _ _ _ (by omega), xletsEval_lt _ _ _ (by omega)]

theorem GCA_inp {q : ℕ} (hq : q < nC n p r) :
    GCA n p r Uin a q = WireP.G n p r Uin a (srcC n p r q) := by
  rw [GCA_eq_GC a (by omega), GC_inp a hq]

theorem GCA_mask {b : ℕ} (hb : b < KMc n p r) :
    GCA n p r Uin a b = ((OW.bitAt a b).val : ℤ) := by
  have := nC_ge (n := n) (p := p) (r := r)
  rw [GCA_eq_GC a (by omega), GC_mask a hb]

theorem GCA_valid_w (hA : AddrP.AdmW n p Uin) :
    GCA n p r Uin a (KMc n p r) = if OW.depthW a ≤ Prm.J n then 1 else 0 := by
  have := nC_ge (n := n) (p := p) (r := r)
  rw [GCA_eq_GC a (by omega)]; exact GC_valid_w a hA

theorem GCA_depth_w (hA : AddrP.AdmW n p Uin) :
    GCA n p r Uin a (KMc n p r + 1) = (OW.depthW a : ℤ) := by
  have := nC_ge (n := n) (p := p) (r := r)
  rw [GCA_eq_GC a (by omega)]; exact GC_depth_w a hA

theorem GCA_kind_w (hA : AddrP.AdmW n p Uin) :
    GCA n p r Uin a (KMc n p r + 2) = ((OW.kindW a : ℕ) : ℤ) := by
  have := nC_ge (n := n) (p := p) (r := r)
  rw [GCA_eq_GC a (by omega)]; exact GC_kind_w a hA

theorem GCA_off_w (hA : AddrP.AdmW n p Uin) :
    GCA n p r Uin a (KMc n p r + 3) = ((OW.offW a : ℕ) : ℤ) := by
  have := nC_ge (n := n) (p := p) (r := r)
  rw [GCA_eq_GC a (by omega)]; exact GC_off_w a hA

theorem GCA_X_w (hA : AddrP.AdmW n p Uin) :
    GCA n p r Uin a (KMc n p r + 4) = (OW.fieldV a (OW.pX n p r) (Prm.K₁ n p) : ℤ) := by
  have := nC_ge (n := n) (p := p) (r := r)
  rw [GCA_eq_GC a (by omega)]; exact GC_X_w a hA

theorem GCA_lab {i : ℕ} (hi : i < Prm.K₁ n p) :
    GCA n p r Uin a (KMc n p r + 5 + i) = ((OW.labW a ⟨i, hi⟩).val : ℤ) := by
  have := nC_ge (n := n) (p := p) (r := r)
  rw [GCA_eq_GC a (by omega)]; exact GC_lab a hi


theorem GCA_N : GCA n p r Uin a (pN n p r) = (bitsNat (OW.labW a) : ℤ) := by
  rw [GCA_eq_GC a (by unfold pN; omega)]; exact GC_N a

theorem GCA_q_w (hA : AddrP.AdmW n p Uin) : GCA n p r Uin a (pq n p r) = (qW a : ℤ) := by
  rw [GCA_eq_GC a (by unfold pq; omega)]; exact GC_q_w a hA

/-- The matrix words of level `i + 1`. -/
theorem GCA_w_w (hA : AddrP.AdmW n p Uin) {i x y q : ℕ} (hi : i < Prm.J n)
    (hx : x < AddrC.dL n i) (hy : y < AddrC.dL n i) (hq : q < 2) :
    GCA n p r Uin a (WireC.pW n p r i + (2 * (x * AddrC.dL n i + y) + q)) =
      if q = 0 then StageC.vrOf (PrmB.eS n p (i + 1)) (WpL n p r Uin a i) x y
      else StageC.viOf (PrmB.eS n p (i + 1)) (WpL n p r Uin a i) x y := by
  have h1 := iB_le n p r hi
  have h2 := CholC.lt_block hx hy
  have e : WireC.pW n p r i = iB n p r i := rfl
  rw [GCA_eq_GC a (by unfold nB nWL AddrC.nWL at h1; rw [e]; omega)]
  exact GC_w_w a hA hi hx hy hq

/-- The bits of the phase exponents of level `i + 1`. -/
theorem GCA_b_w (hA : AddrP.AdmW n p Uin) {i j b : ℕ} (hi : i < Prm.J n) (hj : j < AddrC.sL n i)
    (hb : b < AddrC.eK n p) :
    GCA n p r Uin a (pB n p r i + (j * AddrC.eK n p + b)) =
      ((czL n p r a i j / 2 ^ b % 2 : ℕ) : ℤ) := by
  have h1 := iB_le n p r hi
  have h2 := CholC.lt_block hj hb
  rw [GCA_eq_GC a (by unfold nB at h1; unfold pB; omega)]
  exact GC_b_w a hA hi hj hb

theorem GCA_parts : XIsFix [XE.e (preN n p r), XE.e (preQ n p r)] (GCA n p r Uin a) (nC n p r) ∧
    XIsFix (blksW n p r (WWA n p r) (Prm.J n)) (GCA n p r Uin a) (nC n p r + 2) ∧
    GCA n p r Uin a (outCA n p r) = (finE n p r).eval (GCA n p r Uin a) := by
  have h := GCA_fix (Uin := Uin) a
  have hlen := blksW_length n p r (WWA n p r) (Prm.J n)
  unfold progCA at h
  generalize blksW n p r (WWA n p r) (Prm.J n) = B at h hlen ⊢
  obtain ⟨h1, h2⟩ := xIsFix_append.1 h
  obtain ⟨h3, h4⟩ := xIsFix_append.1 h2
  refine ⟨h1, h3, ?_⟩
  have := h4 0 (by simp)
  simp only [List.getElem_cons_zero, Nat.add_zero] at this
  rw [show nC n p r + [XE.e (preN n p r), XE.e (preQ n p r)].length + B.length = outCA n p r by
    rw [show [XE.e (preN n p r), XE.e (preQ n p r)].length = 2 from rfl, hlen]] at this
  exact this

theorem GCA_fin : GCA n p r Uin a (outCA n p r) = (finE n p r).eval (GCA n p r Uin a) :=
  (GCA_parts (Uin := Uin) a).2.2

theorem blksW_fix {W : ℕ} {G : ℕ → ℤ} :
    ∀ j, XIsFix (blksW n p r W j) G (nC n p r + 2) → ∀ i < j, XIsFix (blkW n p r W i) G (oc n p r i)
  | 0, _, i, hi => absurd hi (Nat.not_lt_zero _)
  | j + 1, h, i, hi => by
    simp only [blksW] at h
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi' | rfl
    · exact blksW_fix j (xIsFix_append.1 h).1 i hi'
    · have := (xIsFix_append.1 h).2
      rwa [blksW_length] at this

theorem GCA_blk {i : ℕ} (hi : i < Prm.J n) :
    XIsFix (blkW n p r (WWA n p r) i) (GCA n p r Uin a) (oc n p r i) :=
  blksW_fix (Prm.J n) (GCA_parts (Uin := Uin) a).2.1 i hi

/-- The parts of the block of level `i + 1`: the column bit, the padded index, the column-word
block and the selection word. -/
theorem GCA_blkParts {i : ℕ} (hi : i < Prm.J n) :
    GCA n p r Uin a (pv n p r i) = (vxE n p r (WWA n p r) i).eval (GCA n p r Uin a) ∧
    GCA n p r Uin a (pρ n p r i) = (rhoE n p r i).eval (GCA n p r Uin a) ∧
    XIsFix (ClA.ColA (cP n p r (WWA n p r) i) (Prm.qQ n p) r (Prm.bB n p) (Prm.Kh n p) (pq n p r) (pρ n p r i) (KMc n p r + 2) (pW n p r i)
      (pB n p r i) (oCo n p r i)) (GCA n p r Uin a) (oCo n p r i) ∧
    GCA n p r Uin a (pSel n p r i) = (selE n p r (WWA n p r) i).eval (GCA n p r Uin a) := by
  have h := GCA_blk (Uin := Uin) a hi
  have hlen := ClA.ColA_length (cP n p r (WWA n p r) i) (Prm.qQ n p) r (Prm.bB n p) (Prm.Kh n p) (pq n p r) (pρ n p r i) (KMc n p r + 2) (pW n p r i)
    (pB n p r i) (oCo n p r i)
  rw [nCW_eq] at hlen
  unfold blkW at h
  generalize ClA.ColA (cP n p r (WWA n p r) i) (Prm.qQ n p) r (Prm.bB n p) (Prm.Kh n p) (pq n p r) (pρ n p r i) (KMc n p r + 2) (pW n p r i)
    (pB n p r i) (oCo n p r i) = B at h hlen ⊢
  obtain ⟨h1, h2⟩ := xIsFix_append.1 h
  obtain ⟨h3, h4⟩ := xIsFix_append.1 h2
  have e2 : oc n p r i + [XE.e (vxE n p r (WWA n p r) i), XE.e (rhoE n p r i)].length =
      oCo n p r i := rfl
  rw [e2] at h3 h4
  refine ⟨?_, ?_, h3, ?_⟩
  · have := h1 0 (by simp); simpa [XE.eval] using this
  · have := h1 1 (by simp); simpa [XE.eval] using this
  · have := h4 0 (by simp)
    simp only [List.getElem_cons_zero, Nat.add_zero, hlen] at this
    exact this

/-- `v_X = [X ≤ d + L - 1]` at level `i + 1`. -/
theorem GCA_vX_w (hA : AddrP.AdmW n p Uin) {i : ℕ} (hi : i < Prm.J n) :
    GCA n p r Uin a (pv n p r i) = if Xv a ≤ AddrC.dL n i + Prm.L n p - 1 then 1 else 0 := by
  rw [(GCA_blkParts a hi).1, vxE]
  have hX : Xv a < 2 ^ Prm.K₁ n p := OW.fieldV_lt a _ _
  have hdL := dLL_le (n := n) (p := p) hi
  have hW := WWA_ge n p r
  have hV := VW_ge (n := n) (p := p) (r := r)
  have hev : (sub (cst ((AddrC.dL n i + Prm.L n p - 1 : ℕ) : ℤ)) (var (KMc n p r + 4))).eval
      (GCA n p r Uin a) = ((AddrC.dL n i + Prm.L n p - 1 : ℕ) : ℤ) - Xv a := by
    simp only [WExp.eval, GCA_X_w a hA]
  have hR : InRange (WWA n p r) ((sub (cst ((AddrC.dL n i + Prm.L n p - 1 : ℕ) : ℤ))
      (var (KMc n p r + 4))).eval (GCA n p r Uin a)) := by
    rw [hev]
    refine CfB.inR2 (K := Prm.K₁ n p) ?_ (by omega)
    have h1 : (Xv a : ℤ) < 2 ^ Prm.K₁ n p := by exact_mod_cast hX
    have h2 : ((AddrC.dL n i + Prm.L n p - 1 : ℕ) : ℤ) ≤ 2 ^ Prm.K₁ n p := by
      exact_mod_cast (show AddrC.dL n i + Prm.L n p - 1 ≤ 2 ^ Prm.K₁ n p by omega)
    rw [abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α := ℤ) (Xv a),
      Nat.cast_nonneg (α := ℤ) (AddrC.dL n i + Prm.L n p - 1)]
  by_cases hc : Xv a ≤ AddrC.dL n i + Prm.L n p - 1
  · rw [ite_eq_left hc]
    have : (Xv a : ℤ) ≤ ((AddrC.dL n i + Prm.L n p - 1 : ℕ) : ℤ) := by exact_mod_cast hc
    exact AngC.geZ_one hR (by rw [hev]; linarith)
  · rw [ite_eq_right hc]
    have : ((AddrC.dL n i + Prm.L n p - 1 : ℕ) : ℤ) < Xv a := by exact_mod_cast (not_le.1 hc)
    exact AngC.geZ_zero hR (by rw [hev]; linarith)

/-- The padded index of level `i + 1`. -/
theorem GCA_ρ_w (hA : AddrP.AdmW n p Uin) {i : ℕ} (hi : i < Prm.J n) :
    GCA n p r Uin a (pρ n p r i) = (Xc a i : ℤ) := by
  rw [(GCA_blkParts a hi).2.1, rhoE]
  simp only [WExp.eval]
  rw [GCA_vX_w a hA hi, GCA_X_w a hA, Xc]
  split_ifs <;> simp

end Values

end WireCA

end Refined

end LinearQuerySynthesis

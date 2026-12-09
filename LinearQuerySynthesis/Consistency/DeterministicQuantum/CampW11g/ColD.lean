import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW11g.ColBase
import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW11e.F
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.Statements
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11z.Gd
import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampD11.Defs
import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW11b.GadRun

/-! # The column blocks of `LevD` have the values of `Lev`'s words -/

set_option autoImplicit false

namespace LinearQuerySynthesis
namespace Refined
namespace DecC

open SLC SLC.WExp XC YC Gauss GaussO

/-! ### Lists of blocks and words with the same values -/

/-- A list of entries of a let-program with Boolean blocks and a list of words with the same values at
`G`, entry by entry. -/
def EqEvD (G : ℕ → ℤ) (l' : List YE) (l : List WExp) : Prop := l'.map (YE.eval G) = l.map (WExp.eval G)

theorem EqEvD.append {G : ℕ → ℤ} {a' b' : List YE} {a b : List WExp} (ha : EqEvD G a' a)
    (hb : EqEvD G b' b) : EqEvD G (a' ++ b') (a ++ b) := by
  unfold EqEvD at *
  rw [List.map_append, List.map_append, ha, hb]

theorem EqEvD.ofFn {G : ℕ → ℤ} {N : ℕ} {f' : Fin N → YE} {f : Fin N → WExp}
    (h : ∀ u, (f' u).eval G = (f u).eval G) : EqEvD G (List.ofFn f') (List.ofFn f) := by
  unfold EqEvD
  rw [List.map_ofFn, List.map_ofFn]
  congr 1
  funext u
  exact h u

theorem EqEvD.single {G : ℕ → ℤ} {y : YE} {e : WExp} (h : y.eval G = e.eval G) : EqEvD G [y] [e] := by
  unfold EqEvD
  simp [h]

theorem EqEvD.length_eq {G : ℕ → ℤ} {l' : List YE} {l : List WExp} (e : EqEvD G l' l) :
    l'.length = l.length := by
  simpa using congrArg List.length e

/-- **A fixed point of a word program is a fixed point of a block program with the same values.** -/
theorem yIsFix_of_eqEvD {l' : List YE} {l : List WExp} {G : ℕ → ℤ} {t : ℕ} (h : IsFix l G t)
    (e : EqEvD G l' l) : YIsFix l' G t := by
  intro j hj
  have hj2 : j < l.length := e.length_eq ▸ hj
  have h1 := congrArg (fun L => L[j]?) e
  simp only [List.getElem?_map, List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hj2,
    Option.map_some, Option.some.injEq] at h1
  rw [h1]
  exact h j hj2

/-! ### Index decompositions -/

theorem decIdxD {w T m : ℕ} (hw : w < T * m) : 0 < m ∧ w / m < T ∧ w % m < m ∧ w / m * m + w % m = w := by
  have hm : 0 < m := Nat.pos_of_ne_zero fun h => by rw [h, Nat.mul_zero] at hw; exact Nat.not_lt_zero _ hw
  exact ⟨hm, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hw), Nat.mod_lt _ hm, Nat.div_add_mod' w m⟩

/-- A word index of the matrix: row `w / ((t+1) m)`, column `w / m mod (t+1)`, bit `w mod m`. -/
theorem decIdx3D {w t m : ℕ} (hw : w < t * ((t + 1) * m)) :
    0 < m ∧ w / ((t + 1) * m) < t ∧ w / m % (t + 1) < t + 1 ∧ w % m < m ∧ w % ((t + 1) * m) < (t + 1) * m ∧
      w / ((t + 1) * m) * ((t + 1) * m) + w / m % (t + 1) * m + w % m = w ∧
      w % ((t + 1) * m) = w / m % (t + 1) * m + w % m := by
  have hm : 0 < m := Nat.pos_of_ne_zero fun h => by
    rw [h, Nat.mul_zero, Nat.mul_zero] at hw; exact Nat.not_lt_zero _ hw
  have hnm : 0 < (t + 1) * m := Nat.mul_pos (Nat.succ_pos t) hm
  have e1 : w % ((t + 1) * m) = w / m % (t + 1) * m + w % m := by
    rw [Nat.mul_comm (t + 1) m, Nat.mod_mul]; ring
  refine ⟨hm, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hw), Nat.mod_lt _ (Nat.succ_pos t),
    Nat.mod_lt _ hm, Nat.mod_lt _ hnm, ?_, e1⟩
  rw [Nat.add_assoc, ← e1]
  exact Nat.div_add_mod' w _

namespace DPar

variable {D : DPar} {n : ℕ}

theorem idxX {t w : ℕ} (hw : w < D.nX t) :
    0 < D.m ∧ w / D.nM t < t ∧ w / D.m % (t + 1) < t + 1 ∧ w % D.m < D.m ∧ w % D.nM t < D.nM t ∧
      w / D.nM t * D.nM t + w / D.m % (t + 1) * D.m + w % D.m = w ∧
      w % D.nM t = w / D.m % (t + 1) * D.m + w % D.m :=
  decIdx3D hw

/-- Auxiliary specification `UFI`. -/
structure UFI (D : DPar) (n : ℕ) : Prop where
  mul : ∀ {G : ℕ → ℤ} {pa pb : ℕ → ℕ} {a b : Fld n}, (∀ u < D.m, G (pa u) = GFB.bz n a u) →
    (∀ v < D.m, G (pb v) = GFB.bz n b v) → ∀ {h : ℕ}, h < D.m →
    (bcH (varsA D.m pa ++ varsA D.m pb) (fmulL D.m D.rd id (D.m + ·)) h).eval G = GFB.bz n (a * b) h
  addMul : ∀ {G : ℕ → ℤ} {pc pa pb : ℕ → ℕ} {a b c : Fld n}, (∀ v < D.m, G (pc v) = GFB.bz n c v) →
    (∀ u < D.m, G (pa u) = GFB.bz n a u) → (∀ v < D.m, G (pb v) = GFB.bz n b v) → ∀ {h : ℕ}, h < D.m →
    (bcH (varsA D.m pc ++ varsA D.m pa ++ varsA D.m pb) (faddMulL D.m D.rd id (D.m + ·) (2 * D.m + ·)) h).eval G =
      GFB.bz n (c + a * b) h
  sq : ∀ {G : ℕ → ℤ} {pa : ℕ → ℕ} {a : Fld n}, (∀ u < D.m, G (pa u) = GFB.bz n a u) → ∀ {h : ℕ}, h < D.m →
    (bc1 (varsA D.m pa) (fsqL D.m D.rt id h)).eval G = GFB.bz n (a * a) h

/-- Auxiliary specification `UFI.ofFrozen`. -/
theorem UFI.ofFrozen (hD : D.FOK n) : UFI D n :=
  ⟨fun ha hb _ hh => bcH_fmulL_val hD ha hb hh, fun hc ha hb _ hh => bcH_faddMulL_val hD hc ha hb hh,
    fun ha _ hh => bc1_fsqL_val hD ha hh⟩

namespace CIn

variable {t : ℕ} {pM : ℕ → ℕ → ℕ → ℕ} {pr c o : ℕ} {G : ℕ → ℤ} {st : RState t (t + 1) (Fld n)}
  (S : D.CIn n t pM pr c o G st)
include S

/-! ### The operands are bits -/

theorem M01D {x y h : ℕ} (hx : x < t) (hy : y < t + 1) (hh : h < D.m) :
    G (pM x y h) = 0 ∨ G (pM x y h) = 1 := by
  rw [show G (pM x y h) = _ from S.hM ⟨x, hx⟩ ⟨y, hy⟩ h hh]
  exact GFB.bz01 _ _

theorem isr01D {x : ℕ} (hx : x < t) : G (o + x) = 0 ∨ G (o + x) = 1 := S.isr01 ⟨x, hx⟩

theorem fs01D {x : ℕ} (hx : x < t) : G (oFs t o + x) = 0 ∨ G (oFs t o + x) = 1 := S.fs01 ⟨x, hx⟩

theorem ge01D {x : ℕ} (hx : x < t) : G (oGe t o + x) = 0 ∨ G (oGe t o + x) = 1 := by
  rw [show G (oGe t o + x) = _ from S.ge_val ⟨x, hx⟩]
  exact ite01 _

theorem ca01D {x : ℕ} (hx : x < t) : G (oCa t o + x) = 0 ∨ G (oCa t o + x) = 1 := by
  rw [show G (oCa t o + x) = _ from S.cand_val ⟨x, hx⟩]
  exact ite01 _

theorem np01D {x : ℕ} (hx : x ≤ t) : G (oNp t o + x) = 0 ∨ G (oNp t o + x) = 1 := by
  rw [S.np_val x hx]
  exact ite01 _

theorem pr01D {w : ℕ} (hw : w < D.nM t) : G (oPR t o + w) = 0 ∨ G (oPR t o + w) = 1 := by
  obtain ⟨-, h1, h2, h3⟩ := decIdxD (T := t + 1) (m := D.m) hw
  rw [show G (oPR t o + w) = _ from (congrArg (fun k => G (oPR t o + k)) h3).symm.trans
    (S.pr_val ⟨w / D.m, h1⟩ h2)]
  exact GFB.bz01 _ _

theorem rr01D {w : ℕ} (hw : w < D.nM t) : G (D.oRR t o + w) = 0 ∨ G (D.oRR t o + w) = 1 := by
  obtain ⟨-, h1, h2, h3⟩ := decIdxD (T := t + 1) (m := D.m) hw
  rw [show G (D.oRR t o + w) = _ from (congrArg (fun k => G (D.oRR t o + k)) h3).symm.trans
    (S.rr_val ⟨w / D.m, h1⟩ h2)]
  exact GFB.bz01 _ _

theorem nr01D {w : ℕ} (hw : w < D.nM t) : G (D.oNR t o + w) = 0 ∨ G (D.oNR t o + w) = 1 := by
  obtain ⟨-, h1, h2, h3⟩ := decIdxD (T := t + 1) (m := D.m) hw
  rw [show G (D.oNR t o + w) = _ from (congrArg (fun k => G (D.oNR t o + k)) h3).symm.trans
    (S.nr_val ⟨w / D.m, h1⟩ h2)]
  exact GFB.bz01 _ _

theorem el01D (w : Fin (D.nX t)) : G (D.oEl t o + w) = 0 ∨ G (D.oEl t o + w) = 1 := by
  rw [S.fEl.ofFn w]
  simp only [addMulE, bitE_val]
  exact Int.emod_two_eq_zero_or_one _

/-! ### The blocks of the column -/

/-- `[x = r]`: the comparison of the bits of the pivot count with `x`. -/
theorem isrBD_eq : EqEvD G (isrBD t pr) (D.isrB t pr) := by
  unfold isrBD isrB
  refine EqEvD.ofFn fun x => ?_
  refine Eq.trans ?_ (S.fIs.ofFn x)
  have hpr : G pr = (st.piv.length : ℤ) := S.hr
  have hrt := S.hrt
  have hx := x.2
  have ht : t + 1 < 2 ^ bR t := Nat.lt_size_self (t + 1)
  have ht' : ((t : ℤ) + 1) < 2 ^ bR t := by exact_mod_cast ht
  rw [bc1_eqConst_eq G pr (bR t) x (by rw [hpr]; positivity) (by rw [hpr]; omega) (by omega),
    S.isr_val x, hpr]
  by_cases h : (x : ℕ) = st.piv.length
  · rw [ite_eq_left (show (st.piv.length : ℤ) = ((x : ℕ) : ℤ) by rw [h]), ite_eq_left h]
  · rw [ite_eq_right (show ¬ (st.piv.length : ℤ) = ((x : ℕ) : ℤ) from fun h' => h (by exact_mod_cast h'.symm)),
      ite_eq_right h]

/-- `[r ≤ x]` as the parity of the one-hot `[x' = r]`, `x' ≤ x`. -/
theorem geBD_eq : EqEvD G (geBD t o) (geB t o) := by
  unfold geBD geB
  refine EqEvD.ofFn fun x => ?_
  have hx := x.2
  have hfix := S.fGe.ofFn x
  rw [bc1_xorL_varsA G ((x : ℕ) + 1) (o + ·) (fun i hi => S.isr01D (by omega))]
  have hw : (sumF ((x : ℕ) + 1) fun x' => var (o + x')).eval G =
      ∑ i ∈ Finset.range ((x : ℕ) + 1), G (o + i) := by
    rw [sumF_eval]; rfl
  have hb : (sumF ((x : ℕ) + 1) fun x' => var (o + x')).eval G = 0 ∨
      (sumF ((x : ℕ) + 1) fun x' => var (o + x')).eval G = 1 := by
    rw [← hfix, S.ge_val x]; exact ite01 _
  rw [← hw, mod2_of01 hb]

/-- The candidates `[M_{x,c} ≠ 0] ∧ [r ≤ x]`. -/
theorem candBD_eq : EqEvD G (D.candBD t pM c o) (D.candB t pM c o) := by
  unfold candBD candB
  refine EqEvD.ofFn fun x => ?_
  refine Eq.trans ?_ (S.fCa.ofFn x)
  have hx := x.2
  have hins : Below (varsA D.m (pM x c) ++ [(oGe t o + (x : ℕ), 0)]).length (List.range D.m ++ [D.m]) := by
    intro i hi
    simp only [List.length_append, varsA_length, List.length_singleton]
    simp only [List.mem_append, List.mem_range, List.mem_singleton] at hi
    omega
  have hge : ((argW G (varsA D.m (pM x c) ++ [(oGe t o + (x : ℕ), 0)]) D.m).val : ℤ) =
      G (oGe t o + (x : ℕ)) :=
    argW_val_of G (by rw [getElem?_varsA_len]; rfl) (S.ge01D hx)
  have e : ∀ i < D.m, ((argW G (varsA D.m (pM x c) ++ [(oGe t o + (x : ℕ), 0)]) i).val : ℤ) =
      GFB.bz n (st.M x ⟨c, S.hc⟩) i := fun i hi => by
    rw [argW_val_of G (getElem?_varsA_app _ hi) (S.M01D hx S.hc hi)]
    exact S.hM x ⟨c, S.hc⟩ i hi
  have hz : (∀ i ∈ List.range D.m, argW G (varsA D.m (pM x c) ++ [(oGe t o + (x : ℕ), 0)]) i = 0) ↔
      st.M x ⟨c, S.hc⟩ = 0 := by
    constructor
    · intro h
      apply GFB.ext_bz
      intro i hi
      have hi' : i < D.m := by rw [S.hmn]; exact hi
      rw [GFB.bz_zero, ← e i hi', h i (List.mem_range.2 hi')]
      rfl
    · intro h i hi
      have hi' := List.mem_range.1 hi
      have h2 := e i hi'
      rw [h, GFB.bz_zero] at h2
      exact (ZMod.val_eq_zero _).1 (by exact_mod_cast h2)
  rw [Comp1.bc1_eval (comp1_orAnd (List.range D.m) D.m) hins, zval_mul, hge, S.cand_val x, S.ge_val x]
  by_cases hM0 : st.M x ⟨c, S.hc⟩ = 0
  · rw [ite_eq_left (hz.2 hM0), ite_eq_right (show ¬ Cand st ⟨c, S.hc⟩ x from fun h => h.2 hM0)]
    simp
  · rw [ite_eq_right (fun h => hM0 (hz.1 h))]
    by_cases hle : st.piv.length ≤ (x : ℕ)
    · rw [ite_eq_left hle, ite_eq_left (show Cand st ⟨c, S.hc⟩ x from ⟨hle, hM0⟩)]
      rfl
    · rw [ite_eq_right hle, ite_eq_right (show ¬ Cand st ⟨c, S.hc⟩ x from fun h => hle h.1)]
      simp

/-- `[no candidate below x]`. -/
theorem npBD_eq : EqEvD G (npBD t o) (npB t o) := by
  unfold npBD npB
  refine EqEvD.ofFn fun x => ?_
  have hx := x.2
  by_cases hx0 : (x : ℕ) = 0
  · rw [ite_eq_left hx0, ite_eq_left hx0, Comp1.bc1_eval comp1_cst1 (fun i hi => by simp at hi)]
    rfl
  · rw [ite_eq_right hx0, ite_eq_right hx0,
      Comp1.bc1_eval (comp1_andNot 0 1) (fun i hi => by simp at hi ⊢; omega), zval_andNot]
    have e1 : oNp t o + (x : ℕ) - 1 = oNp t o + ((x : ℕ) - 1) := by omega
    have e2 : oCa t o + (x : ℕ) - 1 = oCa t o + ((x : ℕ) - 1) := by omega
    rw [argW_lit0 G _ _ (by rw [e1]; exact S.np01D (by omega)),
      argW_lit1 G _ _ _ (by rw [e2]; exact S.ca01D (by omega))]
    rfl

/-- The first candidate. -/
theorem fsBD_eq : EqEvD G (fsBD t o) (fsB t o) := by
  unfold fsBD fsB
  refine EqEvD.ofFn fun x => ?_
  have hx := x.2
  rw [Comp1.bc1_eval (comp1_andG 0 1) (fun i hi => by simp at hi ⊢; omega), zval_mul,
    argW_lit0 G _ _ (S.ca01D hx), argW_lit1 G _ _ _ (S.np01D hx.le)]
  rfl

/-- Some candidate. -/
theorem fdED_eq : EqEvD G [fdED t o] [fdE t o] := by
  refine EqEvD.single ?_
  unfold fdED fdE
  rw [Comp1.bc1_eval (comp1_notG 0) (fun i hi => by simp at hi ⊢; omega), zval_one_add,
    argW_lit0 G _ _ (S.np01D le_rfl)]
  rfl

/-- The pivot row `⊕_x [fst x] M_x`. -/
theorem prBD_eq : EqEvD G (D.prBD t pM o) (D.prB t pM o) := by
  unfold prBD prB
  refine EqEvD.ofFn fun w => ?_
  obtain ⟨-, h1, h2, -⟩ := decIdxD (T := t + 1) (m := D.m) w.2
  rw [bc1_selSum_varsA G t (oFs t o + ·) (fun x => pM x ((w : ℕ) / D.m) ((w : ℕ) % D.m))
    (fun i hi => S.fs01D hi) (fun i hi => S.M01D hi h1 h2)]
  have hw : (sumF t fun x => mul (var (oFs t o + x)) (var (pM x ((w : ℕ) / D.m) ((w : ℕ) % D.m)))).eval G =
      ∑ i ∈ Finset.range t, G (oFs t o + i) * G (pM i ((w : ℕ) / D.m) ((w : ℕ) % D.m)) := by
    rw [sumF_eval]; rfl
  have hb : (sumF t fun x => mul (var (oFs t o + x)) (var (pM x ((w : ℕ) / D.m) ((w : ℕ) % D.m)))).eval G = 0 ∨
      (sumF t fun x => mul (var (oFs t o + x)) (var (pM x ((w : ℕ) / D.m) ((w : ℕ) % D.m)))).eval G = 1 := by
    rw [← S.fPR.ofFn w]; exact S.pr01D w.2
  rw [← hw, mod2_of01 hb]

/-- The row `⊕_x [x = r] M_x`. -/
theorem rrBD_eq : EqEvD G (D.rrBD t pM o) (D.rrB t pM o) := by
  unfold rrBD rrB
  refine EqEvD.ofFn fun w => ?_
  obtain ⟨-, h1, h2, -⟩ := decIdxD (T := t + 1) (m := D.m) w.2
  rw [bc1_selSum_varsA G t (o + ·) (fun x => pM x ((w : ℕ) / D.m) ((w : ℕ) % D.m))
    (fun i hi => S.isr01D hi) (fun i hi => S.M01D hi h1 h2)]
  have hw : (sumF t fun x => mul (var (o + x)) (var (pM x ((w : ℕ) / D.m) ((w : ℕ) % D.m)))).eval G =
      ∑ i ∈ Finset.range t, G (o + i) * G (pM i ((w : ℕ) / D.m) ((w : ℕ) % D.m)) := by
    rw [sumF_eval]; rfl
  have hb : (sumF t fun x => mul (var (o + x)) (var (pM x ((w : ℕ) / D.m) ((w : ℕ) % D.m)))).eval G = 0 ∨
      (sumF t fun x => mul (var (o + x)) (var (pM x ((w : ℕ) / D.m) ((w : ℕ) % D.m)))).eval G = 1 := by
    rw [← S.fRR.ofFn w]; exact S.rr01D w.2
  rw [← hw, mod2_of01 hb]

/-- **The inverse chain** (via the field-gadget interface `UFI.sq`, `UFI.mul`). -/
theorem ivBD_eq (hU : UFI D n) : EqEvD G (D.ivBD t c o) (D.ivB t c o) := by
  unfold ivBD ivB
  refine EqEvD.ofFn fun w => ?_
  have hw : (w : ℕ) < (2 * D.m) * D.m := by have := w.2; rw [Nat.mul_assoc]; exact this
  obtain ⟨hm, hlt, hh, -⟩ := decIdxD hw
  have hprev : ∀ u < D.m, G (D.oIv t o + ((w : ℕ) / D.m - 1) * D.m + u) =
      GFB.bz n (ivS S.pv ((w : ℕ) / D.m - 1)) u :=
    fun u hu => by rw [Nat.add_assoc]; exact S.iv_val _ (by omega) hu
  have hpv : ∀ v < D.m, G (oPR t o + c * D.m + v) = GFB.bz n S.pv v := fun v hv => by
    rw [Nat.add_assoc]; exact S.pr_val ⟨c, S.hc⟩ hv
  split_ifs <;> first
    | (rw [Comp1.bc1_eval comp1_cst1 (fun i hi => by simp at hi)]; rfl)
    | (rw [Comp1.bc1_eval comp1_cst0 (fun i hi => by simp at hi)]; rfl)
    | (rw [hU.sq hprev hh, mulE_val S.fok hprev hprev])
    | (rw [hU.mul hprev hpv hh, mulE_val S.fok hprev hpv])

/-- The normalised pivot row (via the field-gadget interface `UFI.mul`). -/
theorem nrBD_eq (hU : UFI D n) : EqEvD G (D.nrBD t o) (D.nrB t o) := by
  unfold nrBD nrB
  refine EqEvD.ofFn fun w => ?_
  obtain ⟨-, h1, h2, -⟩ := decIdxD (T := t + 1) (m := D.m) w.2
  have ha : ∀ v < D.m, G (oPR t o + (w : ℕ) / D.m * D.m + v) =
      GFB.bz n (PR st ⟨c, S.hc⟩ ⟨(w : ℕ) / D.m, h1⟩) v :=
    fun v hv => by rw [Nat.add_assoc]; exact S.pr_val ⟨_, h1⟩ hv
  have hb : ∀ v < D.m, G (D.oIv t o + (2 * D.m - 1) * D.m + v) = GFB.bz n (ivF n S.pv) v :=
    fun v hv => S.inv_val hv
  rw [hU.mul ha hb h2, mulE_val S.fok ha hb]

/-- The source rows `[fst x] ? RR : M_x`. -/
theorem srBD_eq : EqEvD G (D.srBD t pM o) (D.srB t pM o) := by
  unfold srBD srB
  refine EqEvD.ofFn fun w => ?_
  obtain ⟨-, h1, h2, h3, h4, -, -⟩ := idxX (D := D) w.2
  rw [Comp1.bc1_eval (comp1_muxG 0 1 2) (fun i hi => by simp at hi ⊢; omega), zval_mux,
    argW_lit0 G _ _ (S.fs01D h1), argW_lit1 G _ _ _ (S.rr01D h4), argW_lit2 G _ _ _ _ (S.M01D h1 h2 h3)]
  simp only [selX, WExp.eval]

/-- **The eliminated rows** `SRC_x + SRC_{x,c} NR` (via the field-gadget interface `UFI.addMul`). -/
theorem elBD_eq (hU : UFI D n) : EqEvD G (D.elBD t c o) (D.elB t c o) := by
  unfold elBD elB
  refine EqEvD.ofFn fun w => ?_
  obtain ⟨-, h1, h2, h3, -, hdec, -⟩ := idxX (D := D) w.2
  have hC : ∀ v < D.m, G (D.oSr t o + (w : ℕ) / D.nM t * D.nM t + (w : ℕ) / D.m % (t + 1) * D.m + v) =
      GFB.bz n (SRC st ⟨c, S.hc⟩ ⟨(w : ℕ) / D.nM t, h1⟩ ⟨(w : ℕ) / D.m % (t + 1), h2⟩) v := fun v hv => by
    rw [show D.oSr t o + (w : ℕ) / D.nM t * D.nM t + (w : ℕ) / D.m % (t + 1) * D.m + v =
      D.oSr t o + ((w : ℕ) / D.nM t * D.nM t + (w : ℕ) / D.m % (t + 1) * D.m + v) by ring]
    exact S.sr_val ⟨_, h1⟩ ⟨_, h2⟩ hv
  have hA : ∀ u < D.m, G (D.oSr t o + (w : ℕ) / D.nM t * D.nM t + c * D.m + u) =
      GFB.bz n (SRC st ⟨c, S.hc⟩ ⟨(w : ℕ) / D.nM t, h1⟩ ⟨c, S.hc⟩) u := fun u hu => by
    rw [show D.oSr t o + (w : ℕ) / D.nM t * D.nM t + c * D.m + u =
      D.oSr t o + ((w : ℕ) / D.nM t * D.nM t + c * D.m + u) by ring]
    exact S.sr_val ⟨_, h1⟩ ⟨c, S.hc⟩ hu
  have hB : ∀ v < D.m, G (D.oNR t o + (w : ℕ) / D.m % (t + 1) * D.m + v) =
      GFB.bz n (NR st ⟨c, S.hc⟩ (ivF n) ⟨(w : ℕ) / D.m % (t + 1), h2⟩) v := fun v hv => by
    rw [Nat.add_assoc]; exact S.nr_val ⟨_, h2⟩ hv
  have hself : G (D.oSr t o + (w : ℕ)) =
      GFB.bz n (SRC st ⟨c, S.hc⟩ ⟨(w : ℕ) / D.nM t, h1⟩ ⟨(w : ℕ) / D.m % (t + 1), h2⟩) ((w : ℕ) % D.m) := by
    have h := hC ((w : ℕ) % D.m) h3
    rw [show D.oSr t o + (w : ℕ) / D.nM t * D.nM t + (w : ℕ) / D.m % (t + 1) * D.m + (w : ℕ) % D.m =
      D.oSr t o + ((w : ℕ) / D.nM t * D.nM t + (w : ℕ) / D.m % (t + 1) * D.m + (w : ℕ) % D.m) by ring,
      hdec] at h
    exact h
  rw [hU.addMul hC hA hB h3, addMulE_val S.fok hself hA hB]

/-- The new matrix `fnd ? ([x = r] ? NR : E) : M`. -/
theorem nwBD_eq : EqEvD G (D.nwBD t pM o) (D.nwB t pM o) := by
  unfold nwBD nwB
  refine EqEvD.ofFn fun w => ?_
  obtain ⟨-, h1, h2, h3, h4, -, -⟩ := idxX (D := D) w.2
  rw [Comp1.bc1_eval (comp1_mux2 0 1 2 3 4) (fun i hi => by simp at hi ⊢; omega), zval_mux2,
    argW_lit0 G _ _ S.fd01, argW_lit1 G _ _ _ (S.isr01D h1), argW_lit2 G _ _ _ _ (S.nr01D h4),
    argW_lit3 G _ _ _ _ _ (S.el01D w), argW_lit4 G _ _ _ _ _ _ (S.M01D h1 h2 h3)]
  simp only [selX, WExp.eval]

/-- The new pivot count `r + fnd`. -/
theorem pcED_eq : EqEvD G [pcED t pr o] [add (var pr) (var (oFd t o))] := by
  refine EqEvD.single ?_
  unfold pcED
  have hpr : G pr = (st.piv.length : ℤ) := S.hr
  have hrt := S.hrt
  have ht : t + 1 < 2 ^ bR t := Nat.lt_size_self (t + 1)
  have ht' : ((t : ℤ) + 1) < 2 ^ bR t := by exact_mod_cast ht
  rw [bcE_incL_eq G pr (bR t) (oFd t o) (by rw [hpr]; positivity) S.fd01
    (by rw [hpr]; rcases S.fd01 with h | h <;> rw [h] <;> omega)]
  rfl

/-- **The column block with Boolean blocks has the values of `colB`**, word by word, at the inputs
`CIn` of the column block, for every interface `UFI` of the field blocks. -/
theorem colBD_eqU (hU : UFI D n) : EqEvD G (D.colBD t pM pr c o) (D.colB t pM pr c o) := by
  unfold colBD colB
  exact EqEvD.append (EqEvD.append (EqEvD.append (EqEvD.append (EqEvD.append (EqEvD.append
    (EqEvD.append (EqEvD.append (EqEvD.append (EqEvD.append (EqEvD.append (EqEvD.append
    (EqEvD.append S.isrBD_eq S.geBD_eq) S.candBD_eq) S.npBD_eq) S.fsBD_eq) S.fdED_eq) S.prBD_eq)
    S.rrBD_eq) (S.ivBD_eq hU)) (S.nrBD_eq hU)) S.srBD_eq) (S.elBD_eq hU)) S.nwBD_eq) S.pcED_eq


/-- Auxiliary specification `colBD_eq`. -/
theorem colBD_eq : EqEvD G (D.colBD t pM pr c o) (D.colB t pM pr c o) :=
  S.colBD_eqU (UFI.ofFrozen S.fok)


end CIn

end DPar

end DecC
end Refined
end LinearQuerySynthesis

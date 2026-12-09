import LinearQuerySynthesis.RandomSubcubic.ComplexFeedbackArrays

/-! A signed, reusable child buffer even on losing tapes. After checking the
entrywise cap one may narrow its magnitude without propagating the previous
Horner degree into every subsequent public width. -/
namespace LinearQuerySynthesis.RandomSubcubic.ComplexFeedbackNumerics
open ComplexWire ComplexWireChain ComplexFeedback ComplexFeedbackRoute ComplexFeedbackFull ComplexFeedbackChild ComplexFeedbackInput WiredProduct SLC Exec Matrix OracleRecords
open scoped Matrix

theorem round_fits {d k e v : ℕ} {X : Rect d k} (h : StageWidths.Fits e v X) (b : ℕ) :
    StageWidths.Fits b (v+2) (rndM b X) := by
  intro i j
  have hn := norm_sub_norm_le (QC.toC (rndC b (X i j))) (QC.toC (X i j))
  have he := rndC_err b (X i j)
  have hp : (1/2 : ℝ)^b ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hv : 1≤(2:ℝ)^v := one_le_pow₀ (by norm_num)
  refine ⟨DenC.rnd ..,?_⟩
  change ‖QC.toC (rndC b (X i j))‖ ≤ _
  rw [pow_add, show (2:ℝ)^2=4 by norm_num]
  linarith [(h i j).2]

theorem childFit {C : Config} (i : ℕ) (bank : Bank C) (A : ArrayAt C (i+1)) (pt : Grid (2^C.K) C.L)
    {ea va ez vz c : ℕ} (a : StageWidths.Fits ea va A.get)
    (q : StageWidths.Fits ez vz (phaseQ (s:=C.drop (i+1))
      (phaseBits (C.drop (i+1)) C.K (C.tolerance i+1)) C.K C.prime pt).get)
    (hs : side (dim C i) (C.drop (i+1)) ≤ 2^c) :
    StageWidths.Fits (stepBits (dim C i) (C.drop (i+1)) (C.tolerance i+1))
       (mag (max va vz) c (stepIters (C.tolerance i+1))+2) (child bank i A pt).get := by
  let V := source bank i A pt
  let f := max ea ez
  let v := max va vz
  let m := stepIters (C.tolerance i+1)
  let b := stepBits (dim C i) (C.drop (i+1)) (C.tolerance i+1)
  have fa := a.weaken (Nat.le_max_left ea ez) (Nat.le_max_left va vz)
  have fq := q.weaken (Nat.le_max_right ea ez) (Nat.le_max_right va vz)
  have vals (k : Entry (dim C i) (C.drop (i+1))) : Bd (2^f) (2^v) (value V k) := by
    cases k with
    | A i j => exact fa _ _
    | B i j => exact fa _ _
    | C i j => exact fa _ _
    | D i j => exact fa _ _
    | Z i j => exact fq _ _
    | const t => cases t
                 · exact ⟨DenC.zero _, by simp [value,QC.toC_zero]⟩
                 · exact ⟨by simp [value,DenC],by simp [value,QC.toC_one,one_le_pow₀]⟩
  have g : StageWidths.Fits f v (flatten (G V.A V.B V.C V.D)) := by
    intro y j
    change Bd _ _ (G V.A V.B V.C V.D ((coord _ _).symm y) ((coord _ _).symm j))
    rw [←g_val V]
    exact vals _
  have p : StageWidths.Fits f v (flatten (P (d:=dim C i) V.Z)) := by
    intro y j
    change Bd _ _ (P (d:=dim C i) V.Z ((coord _ _).symm y) ((coord _ _).symm j))
    rw [←p_val V]
    exact vals _
  have hpow : StageWidths.Fits (E f m) (mag v c m) (aux V m) :=
    StageWidths.fits_pow (StageWidths.fits_mul g p hs) hs (m+1)
  have ref : ComplexFeedback.result V.A V.B V.C V.D V.Z m = ComplexFeedbackFull.reference V m := by
    simpa only [QArr.get_ofMat,ComplexFeedbackFull.reference] using
      ComplexFeedback.result_ref (QArr.ofMat V.A) (QArr.ofMat V.B) (QArr.ofMat V.C) (QArr.ofMat V.D) (QArr.ofMat V.Z) m
  have fref : StageWidths.Fits (E f m) (mag v c m) (ComplexFeedbackFull.reference V m) := by
    intro x y
    rw [←ref,←corner V.A V.B V.C V.D V.Z m x y]
    apply hpow
  have r := round_fits fref b
  dsimp only [V,source] at r
  rw [ref_raw] at r
  simpa only [child,FeedbackM10b.eval,QArr.get_ofMat,m,b,v] using r

theorem signed {d W e v : ℕ} {A : QArr d d} (h : StageWidths.Fits e v A.get)
    (hw : e+v+2≤W) (i j : Fin d) (k : Fin 2) : InRange W (DyadicM10b.word e (coordQ (A.get i j) k)) := by
  have hh := encode_bound h i j
  have hp : (DyadicM10b.word e (coordQ (A.get i j) k)).natAbs ≤ 2^(e+v) := by
    unfold coordQ;split <;> first | exact hh.1 | exact hh.2
  exact WExp.inRange_of_abs (by rw [Int.abs_eq_natAbs];exact_mod_cast hp)
    (Nat.pow_lt_pow_right (by decide) (by omega))

theorem small {d base W e v : ℕ} {Y : QArr d d} {P : ArrayPins d} {x : Mem}
    (h : ArrayAtPins W base e v Y P x) (good : fits Y=true) :
    ArrayAtPins W base e 2 Y P x := by
  have g := of_decide_eq_true good
  refine ⟨h.pos,?_,h.words⟩
  intro i j
  refine ⟨(h.fits i j).1,(Complex.norm_le_abs_re_add_abs_im _).trans ?_⟩
  have hr := (g i j).1
  have hi := (g i j).2
  change |((Y.get i j).re:ℝ)|+|((Y.get i j).im:ℝ)|≤(2:ℝ)^2
  norm_num
  exact_mod_cast (show |(Y.get i j).re|+|(Y.get i j).im| ≤ (4:ℚ) by linarith)

namespace Layout
variable {C : Config} (L : ComplexFeedbackArrays.Layout C)
def pins (H : side L.d L.s+side L.d L.s ≤ L.kernel.k^L.kernel.h) (V : ℕ) : ArrayPins L.d :=
  fun i j k => L.output H V (decide (k≠0)) i j

theorem buffer {wa wz va vz c : ℕ} (A : ArrayAt C (L.i+1)) (pt : Grid (2^C.K) C.L) (x : Mem)
    (a : ArrayAtPins wa L.base L.ea va A L.ap x) (q : ArrayAtPins wz L.base L.ez vz (L.Z pt) L.zp x)
    (ct : Certified L.kernel) (H : side L.d L.s+side L.d L.s ≤ L.kernel.k^L.kernel.h)
    (hs : side L.d L.s ≤ 2^c) (hw : guard L.e (max va vz) c L.m ≤ L.kernel.w)
    (hz : L.z<L.base) (ho : L.o<L.base) (v0 : x L.z=0) (v1 : x L.o=1) (V : ℕ)
    (hv : L.b+mag (max va vz) c L.m+4≤V) :
    ArrayAtPins V (L.base+(L.gates H).length) L.b (mag (max va vz) c L.m+2)
      (child L.bank L.i A pt) (pins L H V) (run x L.base (L.gates H)) := by
  have hf := childFit L.i L.bank A pt a.fits q.fits hs
  have h := (L.child_spec A pt x a q ct H hs hw hz ho v0 v1 V).2.2
  refine ⟨by omega,hf,?_⟩
  intro i j k
  have vs := h (decide (k≠0)) i j
  have eq : sideVal (decide (k≠0)) ((child L.bank L.i A pt).get i j) = coordQ ((child L.bank L.i A pt).get i j) k := by
    fin_cases k <;> rfl
  rw [eq] at vs
  exact ⟨vs.1,vs.2,signed hf (by change L.b+(mag (max _ _) c L.m+2)+2≤V;omega) i j k⟩

end Layout
end LinearQuerySynthesis.RandomSubcubic.ComplexFeedbackNumerics

import LinearQuerySynthesis.Refined.GenDec
import LinearQuerySynthesis.Consistency.Generation.CampD10.Statements

set_option autoImplicit false

/-!
# The template of the bit-level decoder `DecC.DPar.LevB`

* `andT`, `parT`, `selBT`, `mulBT`, `addMulBT`: the gadget templates;
* `colBBX`, `colBBX_eval`: a column block at bit level; `bodyXB`, `bodyXB_eval`: a round;
* **`levBX_eval`**: `DecOK D pg o E → levBX.eval E [] = (D.LevB pg o).map XE.e`;
* the cost data of the template (`levBX_cdA`, `levBX_ob_envB`, `levBX_ob_le`, `levBX_cost_le`).
-/

namespace LinearQuerySynthesis

namespace Refined

namespace GenS

open Exec SLC SLC.WExp Gen FbC RT XC DecC

namespace DecT

/-! ### Product-free gadget templates (`DecC.andB`, `DecC.parB`, `DecC.selB`, `mulEB`, `addMulEB`) -/

/-- `andB x y = ⌊(x + y)/2⌋`. -/
def andT (x y : RE) : RE := .sar (.add x y) (.lit 1)

/-- `parB x = x - (⌊x/2⌋ + ⌊x/2⌋)`. -/
def parT (x : RE) : RE := .sub x (.add (.sar x (.lit 1)) (.sar x (.lit 1)))

/-- `selB f a b = andB f a + andB (1 - f) b`. -/
def selBT (f a b : RE) : RE := .add (andT f a) (andT (.sub (.cst (zc 1)) f) b)

/-- `mulEB pa pb h`, the loop variables of the two sums at depths `k` and `k + 1`. -/
def mulBT (k : ℕ) (pa pb : NE → NE) (h : NE) : RE :=
  parT (.sumF (.prm 3) (.sumF (.prm 3) (andT (andT (.cst (.tab 3 (rtI (.lv k) (.lv (k + 1)) h)))
    (.var (pa (.lv k)))) (.var (pb (.lv (k + 1)))))))

/-- `addMulEB pa pb pc h`. -/
def addMulBT (k : ℕ) (pa : NE) (pb pc : NE → NE) (h : NE) : RE :=
  parT (.add (.var pa) (.sumF (.prm 3) (.sumF (.prm 3) (andT (andT
    (.cst (.tab 3 (rtI (.lv k) (.lv (k + 1)) h))) (.var (pb (.lv k)))) (.var (pc (.lv (k + 1))))))))

section PureB

variable {E : Env}

theorem andT_eval (ctx : List ℕ) (x y : RE) :
    (andT x y).eval E ctx = DecC.andB (x.eval E ctx) (y.eval E ctx) := by
  simp only [andT, RE.eval, NE.eval]
  rfl

theorem parT_eval (ctx : List ℕ) (x : RE) :
    (parT x).eval E ctx = DecC.parB (x.eval E ctx) := by
  simp only [parT, RE.eval, NE.eval]
  rfl

theorem selBT_eval (ctx : List ℕ) (f a b : RE) :
    (selBT f a b).eval E ctx = DecC.selB (f.eval E ctx) (a.eval E ctx) (b.eval E ctx) := by
  simp only [selBT, andT, RE.eval, ZE.eval, NE.eval, Nat.cast_one]
  rfl

end PureB

section GadgetsB

variable {D : DPar} {pg o : ℕ} {E : Env} (hE : DecOK D pg o E)
include hE

theorem mulBT_eval (ctx : List ℕ) (k : ℕ) (hk : ctx.length = k) (pa pb : NE → NE) (h : NE)
    (fa fb : ℕ → ℕ) (hv : ℕ)
    (hpa : ∀ u v, (pa (.lv k)).eval E (ctx ++ [u] ++ [v]) = fa u)
    (hpb : ∀ u v, (pb (.lv (k + 1))).eval E (ctx ++ [u] ++ [v]) = fb v)
    (hh : ∀ u v, h.eval E (ctx ++ [u] ++ [v]) = hv) (hvm : hv < D.m) :
    (mulBT k pa pb h).eval E ctx = D.mulEB fa fb hv := by
  subst hk
  simp only [mulBT, parT_eval, andT_eval, RE.eval, NE.eval, hE.m]
  unfold DPar.mulEB
  congr 1
  refine sumF_congr fun u hu => sumF_congr fun v hv' => ?_
  obtain ⟨h1, h2⟩ := getD_len2 ctx u v
  simp only [ZE.eval, rtI, NE.eval, h1, h2, hE.m, hh u v, hpa u v, hpb u v,
    hE.rt u hu v hv' hv hvm]

theorem addMulBT_eval (ctx : List ℕ) (k : ℕ) (hk : ctx.length = k) (pa : NE) (pb pc : NE → NE)
    (h : NE) (va : ℕ) (fb fc : ℕ → ℕ) (hv : ℕ) (hpa : pa.eval E ctx = va)
    (hpb : ∀ u v, (pb (.lv k)).eval E (ctx ++ [u] ++ [v]) = fb u)
    (hpc : ∀ u v, (pc (.lv (k + 1))).eval E (ctx ++ [u] ++ [v]) = fc v)
    (hh : ∀ u v, h.eval E (ctx ++ [u] ++ [v]) = hv) (hvm : hv < D.m) :
    (addMulBT k pa pb pc h).eval E ctx = D.addMulEB va fb fc hv := by
  subst hk
  simp only [addMulBT, parT_eval, andT_eval, RE.eval, NE.eval, hE.m, hpa]
  unfold DPar.addMulEB
  congr 2
  refine sumF_congr fun u hu => sumF_congr fun v hv' => ?_
  obtain ⟨h1, h2⟩ := getD_len2 ctx u v
  simp only [ZE.eval, rtI, NE.eval, h1, h2, hE.m, hh u v, hpb u v, hpc u v,
    hE.rt u hu v hv' hv hvm]

end GadgetsB

/-! ### The column block at bit level (`DPar.colBB`): the seven changed blocks -/

def prBX : XP := .ofFn nMT (.e (.sumF T (andT (.var (.add (.add (.add OC (.mul (.lit 4) T)) (.lit 1)) (.lv 9)))
  (.var (pMT (.lv 9) (.div X8 Mm) (.mod X8 Mm))))))
def rrBX : XP := .ofFn nMT (.e (.sumF T (andT (.var (.add OC (.lv 9)))
  (.var (pMT (.lv 9) (.div X8 Mm) (.mod X8 Mm))))))
def ivBX : XP := .ofFn (.mul (.lit 2) (.mul Mm Mm)) (.e
  (.ite .eq (.div X8 Mm) (.lit 0) (.cst (.ite .eq (.mod X8 Mm) (.lit 0) (zc 1) (zc 0)))
    (.ite .eq (.mod (.div X8 Mm) (.lit 2)) (.lit 1) (mulBT 9 ivA ivA (.mod X8 Mm))
      (mulBT 9 ivA (fun v => .add (.add (oPRAt OC) (.mul C Mm)) v) (.mod X8 Mm)))))
def nrBX : XP := .ofFn nMT (.e (mulBT 9 (fun v => .add (.add (oPRAt OC) (.mul (.div X8 Mm) Mm)) v)
  (fun v => .add (.add (oIvAt OC) (.mul (.sub (.mul (.lit 2) Mm) (.lit 1)) Mm)) v) (.mod X8 Mm)))
def srBX : XP := .ofFn nXT (.e (selBT (.var (.add (.add (.add OC (.mul (.lit 4) T)) (.lit 1)) (.div X8 nMT)))
  (.var (.add (oRRAt OC) (.mod X8 nMT)))
  (.var (pMT (.div X8 nMT) (.mod (.div X8 Mm) (.add T (.lit 1))) (.mod X8 Mm)))))
def elBX : XP := .ofFn nXT (.e (addMulBT 9 (.add (oSrAt OC) X8)
  (fun u => .add (.add (.add (oSrAt OC) (.mul (.div X8 nMT) nMT)) (.mul C Mm)) u)
  (fun v => .add (.add (oNRAt OC) (.mul (.mod (.div X8 Mm) (.add T (.lit 1))) Mm)) v) (.mod X8 Mm)))
def nwBX : XP := .ofFn nXT (.e (selBT (.var (oFdAt OC))
  (selBT (.var (.add OC (.div X8 nMT))) (.var (.add (oNRAt OC) (.mod X8 nMT))) (.var (.add (oElAt OC) X8)))
  (.var (pMT (.div X8 nMT) (.mod (.div X8 Mm) (.add T (.lit 1))) (.mod X8 Mm)))))

/-- **The template of a column block at bit level.** -/
def colBBX : XP :=
  .app isrX (.app geX (.app candX (.app npX (.app fsX (.app fdX (.app prBX (.app rrBX (.app ivBX
    (.app nrBX (.app srBX (.app elBX (.app nwBX lastX))))))))))))

section ColEvalB

variable {D : DPar} {pg o : ℕ} {E : Env} (hE : DecOK D pg o E) (j t ob pd c oc pr pb : ℕ)
include hE

theorem prBX_eval :
    prBX.eval E [j, t, ob, pd, c, oc, pr, pb] = (D.prBB t (pMF D t ob c pb) oc).map XE.e := by
  simp only [prBX, XP.eval, XT.eval, andT_eval, RE.eval, NE.eval, List.getD_cons_succ,
    List.getD_cons_zero, List.cons_append, List.nil_append, DPar.prBB,
    pMT, nMT, Cmp.sel_eq, hE.m]
  exact range_map_ofFn fun x => rfl

theorem rrBX_eval :
    rrBX.eval E [j, t, ob, pd, c, oc, pr, pb] = (D.rrBB t (pMF D t ob c pb) oc).map XE.e := by
  simp only [rrBX, XP.eval, XT.eval, andT_eval, RE.eval, NE.eval, List.getD_cons_succ,
    List.getD_cons_zero, List.cons_append, List.nil_append, DPar.rrBB,
    pMT, nMT, Cmp.sel_eq, hE.m]
  exact range_map_ofFn fun x => rfl

theorem srBX_eval :
    srBX.eval E [j, t, ob, pd, c, oc, pr, pb] = (D.srBB t (pMF D t ob c pb) oc).map XE.e := by
  simp only [srBX, XP.eval, XT.eval, selBT_eval, RE.eval, NE.eval, List.getD_cons_succ,
    List.getD_cons_zero, List.cons_append, List.nil_append, DPar.srBB,
    pMT, nMT, nXT, oRRAt, oPRAt, Cmp.sel_eq, hE.m]
  exact range_map_ofFn fun x => rfl

theorem nwBX_eval :
    nwBX.eval E [j, t, ob, pd, c, oc, pr, pb] = (D.nwBB t (pMF D t ob c pb) oc).map XE.e := by
  simp only [nwBX, XP.eval, XT.eval, selBT_eval, RE.eval, NE.eval, List.getD_cons_succ,
    List.getD_cons_zero, List.cons_append, List.nil_append, DPar.nwBB,
    pMT, nMT, nXT, oFdAt, oNRAt, oIvAt, oRRAt, oPRAt, oElAt, oSrAt, Cmp.sel_eq, hE.m]
  exact range_map_ofFn fun x => rfl

theorem ivBX_eval : ivBX.eval E [j, t, ob, pd, c, oc, pr, pb] = (D.ivBB t c oc).map XE.e := by
  simp only [ivBX, XP.eval, XT.eval, RE.eval, NE.eval, ZE.eval, List.getD_cons_succ,
    List.getD_cons_zero, List.cons_append, List.nil_append, DPar.ivBB, Cmp.sel_eq, hE.m,
    Nat.cast_one, Nat.cast_zero]
  refine range_map_ofFn fun w => ?_
  have hm : 0 < D.m := by
    rcases w with ⟨w, hw⟩
    rcases Nat.eq_zero_or_pos D.m with h | h
    · simp [h] at hw
    · exact h
  have hw : (w : ℕ) % D.m < D.m := Nat.mod_lt _ hm
  have hA : ∀ u v : ℕ, (ivA (.lv 9)).eval E ([j, t, ob, pd, c, oc, pr, pb, ↑w] ++ [u] ++ [v]) =
      D.oIv t oc + (↑w / D.m - 1) * D.m + u := by
    intro u v
    simp only [ivA, oIvAt, oRRAt, oPRAt, nMT, NE.eval, List.getD_cons_succ, List.getD_cons_zero,
      List.cons_append, List.nil_append, hE.m]
  have hB : ∀ u v : ℕ, (ivA (.lv (9 + 1))).eval E ([j, t, ob, pd, c, oc, pr, pb, ↑w] ++ [u] ++ [v]) =
      D.oIv t oc + (↑w / D.m - 1) * D.m + v := by
    intro u v
    simp only [ivA, oIvAt, oRRAt, oPRAt, nMT, NE.eval, List.getD_cons_succ, List.getD_cons_zero,
      List.cons_append, List.nil_append, hE.m]
  have hH : ∀ u v : ℕ, (NE.mod X8 Mm).eval E ([j, t, ob, pd, c, oc, pr, pb, ↑w] ++ [u] ++ [v]) =
      ↑w % D.m := by
    intro u v
    simp only [NE.eval, List.getD_cons_succ, List.getD_cons_zero, List.cons_append, List.nil_append,
      hE.m]
  by_cases h0 : (w : ℕ) / D.m = 0
  · simp only [h0, ↓reduceIte]
  · by_cases h1 : (w : ℕ) / D.m % 2 = 1
    · simp only [h0, h1, ↓reduceIte]
      rw [mulBT_eval hE _ 9 rfl ivA ivA _ _ _ _ hA hB hH hw]
    · simp only [h0, h1, ↓reduceIte]
      refine congrArg XE.e (mulBT_eval hE _ 9 rfl ivA _ _ _ _ _ hA (fun u v => ?_) hH hw)
      simp only [oPRAt, NE.eval, List.getD_cons_succ, List.getD_cons_zero, List.cons_append,
        List.nil_append, hE.m]

theorem nrBX_eval : nrBX.eval E [j, t, ob, pd, c, oc, pr, pb] = (D.nrBB t oc).map XE.e := by
  simp only [nrBX, XP.eval, XT.eval, NE.eval, List.getD_cons_succ, nMT,
    List.getD_cons_zero, List.cons_append, List.nil_append, DPar.nrBB, hE.m]
  refine range_map_ofFn fun w => ?_
  have hm : 0 < D.m := by
    rcases w with ⟨w, hw⟩
    rcases Nat.eq_zero_or_pos D.m with h | h
    · simp [h] at hw
    · exact h
  refine congrArg XE.e (mulBT_eval hE _ 9 rfl _ _ _ _ _ _ (fun u v => ?_) (fun u v => ?_) (fun u v => ?_)
    (Nat.mod_lt _ hm)) <;>
  simp only [oPRAt, oIvAt, oRRAt, nMT, NE.eval, List.getD_cons_succ, List.getD_cons_zero,
    List.cons_append, List.nil_append, hE.m]

theorem elBX_eval : elBX.eval E [j, t, ob, pd, c, oc, pr, pb] = (D.elBB t c oc).map XE.e := by
  simp only [elBX, XP.eval, XT.eval, NE.eval, List.getD_cons_succ, nMT, nXT,
    List.getD_cons_zero, List.cons_append, List.nil_append, DPar.elBB, hE.m]
  refine range_map_ofFn fun w => ?_
  have hm : 0 < D.m := by
    rcases w with ⟨w, hw⟩
    rcases Nat.eq_zero_or_pos D.m with h | h
    · simp [h] at hw
    · exact h
  refine congrArg XE.e (addMulBT_eval hE _ 9 rfl _ _ _ _ _ _ _ _ ?_ (fun u v => ?_) (fun u v => ?_)
    (fun u v => ?_) (Nat.mod_lt _ hm)) <;>
  simp only [oSrAt, oNRAt, oIvAt, oRRAt, oPRAt, nMT, NE.eval, List.getD_cons_succ,
    List.getD_cons_zero, List.cons_append, List.nil_append, hE.m]

theorem colBBX_eval :
    colBBX.eval E [j, t, ob, pd, c, oc, pr, pb] = (D.colBB t (pMF D t ob c pb) pr c oc).map XE.e := by
  simp only [colBBX, XP.eval, isrX_eval hE, geX_eval (E := E), candX_eval hE, npX_eval (E := E), fsX_eval (E := E),
    fdX_eval (E := E), prBX_eval hE, rrBX_eval hE, ivBX_eval hE, nrBX_eval hE, srBX_eval hE, elBX_eval hE,
    nwBX_eval hE, lastX_eval (E := E), DPar.colBB, List.map_append, List.append_assoc, List.map_cons,
    List.map_nil, List.cons_append]

end ColEvalB

/-! ### A round and the decoder at bit level (`DPar.rdBB`, `DPar.LevB`) -/

def sBX : XP := .ofFn nST (.e (.ite .eq (.mod (.div X4 Mm) (.lit 2)) (.lit 0)
  (bitT (.sub (.var (.add (.add (.prm 6) (.mul (.div (.div X4 Mm) (.lit 2)) Mm)) (.mod X4 Mm)))
    (.sumF Sp (.mul (.cst (.tab 2 (bnI (.div (.div X4 Mm) (.lit 2)) (.mod X4 Mm) (.lv 5))))
      (.var (.add (.lv 3) (.lv 5)))))) (.lv 0))
  (mulBT 5 sA sA (.mod X4 Mm))))
def e2BX : XP := .ofFn (.mul Sp nMT) (.e (parT (.add
  (.cst (.tab 4 (caI (.div X4 nMT) (.mod (.div X4 Mm) (.add T (.lit 1))) (.mod X4 Mm))))
  (.sumF (.sub (.add T (.lit 1)) (.sub (.add T (.lit 1)) (.mod (.div X4 Mm) (.add T (.lit 1))))) (.sumF Mm (andT
    (.cst (.tab 5 (cmI (.div X4 nMT) (.lv 5) (.lv 6) (.mod X4 Mm))))
    (.var (.add (.add (.add (oNwAt (oClT T)) (.mul (.lv 5) nMT)) (.mul (.mod (.div X4 Mm) (.add T (.lit 1))) Mm))
      (.lv 6)))))))))
def colXB : XP :=
  .letN (oClT (.lv 4)) (.letN (.ite .eq (.lv 4) (.lit 0) (.add OB nST) (oRoAt (oClT (.sub (.lv 4) (.lit 1)))))
    (.letN (oNwAt (oClT (.sub (.lv 4) (.lit 1)))) colBBX))
def colsXB : XP := .loop (.add T (.lit 1)) colXB

/-- **The template of a round at bit level.** -/
def bodyXB : XP := .app sBX (.app zeroX (.app colsXB (.app apX (.app fnX (.app e2BX (.app zX (.app hX dX)))))))

/-- The round `j` at bit level (loop variable `0`). -/
def roundXB : XP := .letN (.tab 2 (.lv 0)) (.letN (.add (.prm 8) (.tab 1 (.lv 0))) (.letN (.tab 3 (.lv 0)) bodyXB))
def rdsXB : XP := .loop (.add (.prm 2) (.lit 1)) roundXB

/-- **The template of the decoder at bit level.** -/
def levBX : XP := .app wvX (.app d0X (.app rdsXB finX))

section RoundEvalB

variable {D : DPar} {pg o : ℕ} {E : Env} (hE : DecOK D pg o E) (j ob pd : ℕ)
include hE

theorem sBX_eval : sBX.eval E [j, D.tt j, ob, pd] = (D.sBB j o pd ob).map XE.e := by
  simp only [sBX, XP.eval, XT.eval, RE.eval, NE.eval, List.getD_cons_succ, List.getD_cons_zero,
    List.cons_append, List.nil_append, DPar.sBB, nST, Cmp.sel_eq, hE.m]
  refine range_map_ofFn fun w => ?_
  have hw : (w : ℕ) < 2 * D.tt j * D.m := w.2
  have hm : 0 < D.m := pos_of_lt_mul hw
  by_cases h0 : (w : ℕ) / D.m % 2 = 0
  · simp only [h0, ↓reduceIte, bitT_eval, RE.eval, NE.eval, List.getD_cons_succ, List.getD_cons_zero,
      List.cons_append, List.nil_append, hE.m, hE.eo, hE.s]
    have hu : (w : ℕ) / D.m / 2 < D.L := by
      have h1 : (w : ℕ) / D.m < 2 * D.tt j := by rw [Nat.div_lt_iff_lt_mul hm]; exact hw
      have := tt_le_L D j
      omega
    congr 1; congr 1; congr 1
    refine sumF_congr fun i hi => ?_
    simp only [ZE.eval, bnI, NE.eval, List.getD_cons_succ, List.getD_cons_zero, hE.m, hE.s,
      hE.bn _ hu _ (Nat.mod_lt _ hm) i hi]
  · simp only [h0, ↓reduceIte]
    refine congrArg XE.e (mulBT_eval hE _ 5 rfl sA sA _ _ _ _ (fun u v => ?_) (fun u v => ?_) (fun u v => ?_)
      (Nat.mod_lt _ hm)) <;>
    simp only [sA, NE.eval, List.getD_cons_succ, List.getD_cons_zero, List.cons_append, List.nil_append,
      hE.m]

theorem colXB_eval (c : ℕ) :
    colXB.eval E [j, D.tt j, ob, pd, c] =
      (D.colBB (D.tt j) (D.pMc j ob c) (D.prc j ob c) c (D.oCl j ob c)).map XE.e := by
  simp only [colXB, XP.eval, List.cons_append, List.nil_append]
  have e1 : (oClT (.lv 4)).eval E [j, D.tt j, ob, pd, c] = D.oCl j ob c := by
    simpa using oClT_eval hE j ob pd c []
  rw [e1]
  have e2 : (NE.ite .eq (.lv 4) (.lit 0) (.add OB nST) (oRoAt (oClT (.sub (.lv 4) (.lit 1))))).eval E
      [j, D.tt j, ob, pd, c, D.oCl j ob c] = D.prc j ob c := by
    simp only [NE.eval, Cmp.sel_eq, List.getD_cons_succ, List.getD_cons_zero, nST, hE.m,
      oRoAt, oNwAt, oElAt, oSrAt, oNRAt, oIvAt, oRRAt, oPRAt, nMT, nXT,
      oClT_eval' hE j ob (.sub (.lv 4) (.lit 1)) [j, D.tt j, ob, pd, c, D.oCl j ob c] rfl rfl]
    unfold DPar.prc
    rfl
  rw [e2]
  have e3 : (oNwAt (oClT (.sub (.lv 4) (.lit 1)))).eval E
      [j, D.tt j, ob, pd, c, D.oCl j ob c, D.prc j ob c] = D.oNw (D.tt j) (D.oCl j ob (c - 1)) := by
    simp only [NE.eval, List.getD_cons_succ, List.getD_cons_zero, hE.m,
      oNwAt, oElAt, oSrAt, oNRAt, oIvAt, oRRAt, oPRAt, nMT, nXT,
      oClT_eval' hE j ob (.sub (.lv 4) (.lit 1)) [j, D.tt j, ob, pd, c, D.oCl j ob c, D.prc j ob c] rfl rfl]
  rw [e3, colBBX_eval hE]
  congr 3

omit hE in
theorem colsBB_eq (o' : ℕ) : ∀ c, D.colsBB j o' c =
    ((List.range c).map fun c' => D.colBB (D.tt j) (D.pMc j o' c') (D.prc j o' c') c' (D.oCl j o' c')).flatten
  | 0 => rfl
  | c + 1 => by
    rw [DPar.colsBB, colsBB_eq o' c, List.range_succ, List.map_append, List.flatten_append]
    simp

theorem colsXB_eval : colsXB.eval E [j, D.tt j, ob, pd] = (D.colsBB j ob (D.tt j + 1)).map XE.e := by
  simp only [colsXB, XP.eval, NE.eval, List.getD_cons_succ, List.getD_cons_zero, List.cons_append,
    List.nil_append]
  rw [colsBB_eq, List.map_flatten, List.map_map]
  congr 1
  refine List.map_congr_left fun c _ => ?_
  rw [colXB_eval hE]
  rfl

theorem e2BX_eval : e2BX.eval E [j, D.tt j, ob, pd] = (D.e2BB j ob).map XE.e := by
  simp only [e2BX, XP.eval, XT.eval, NE.eval, List.getD_cons_succ, List.getD_cons_zero,
    List.cons_append, List.nil_append, DPar.e2BB, nMT, hE.m, hE.s]
  refine range_map_ofFn fun w => ?_
  have hw : (w : ℕ) < D.s * ((D.tt j + 1) * D.m) := w.2
  have hm : 0 < D.m := by
    rcases Nat.eq_zero_or_pos D.m with h' | h'
    · simp [h'] at hw
    · exact h'
  have hnm : 0 < (D.tt j + 1) * D.m := Nat.mul_pos (Nat.succ_pos _) hm
  have hi : (w : ℕ) / ((D.tt j + 1) * D.m) < D.s := by rw [Nat.div_lt_iff_lt_mul hnm]; exact hw
  have hts := tt_le_s D j
  have hk : (w : ℕ) / D.m % (D.tt j + 1) < D.s + 1 :=
    lt_of_lt_of_le (Nat.mod_lt _ (Nat.succ_pos _)) (by omega)
  have hh : (w : ℕ) % D.m < D.m := Nat.mod_lt _ hm
  have hmin : D.tt j + 1 - (D.tt j + 1 - (w : ℕ) / D.m % (D.tt j + 1)) = (w : ℕ) / D.m % (D.tt j + 1) :=
    Nat.sub_sub_self (Nat.le_of_lt (Nat.mod_lt _ (Nat.succ_pos _)))
  simp only [parT_eval, andT_eval, RE.eval, ZE.eval, NE.eval, caI, List.getD_cons_succ, List.getD_cons_zero,
    hE.m, hE.s, hE.ca _ hi _ hk _ hh, hmin]
  congr 1; congr 1; congr 1
  refine sumF_congr fun b hb => sumF_congr fun v hv => ?_
  have hb' : b < D.s + 1 := by omega
  simp only [NE.eval, cmI, List.getD_cons_succ, List.getD_cons_zero,
    List.cons_append, List.nil_append, hE.m, hE.s, hE.cm _ hi b hb' v hv _ hh, DPar.pMc,
    Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, oNwAt, oElAt, oSrAt, oNRAt, oIvAt, oRRAt,
    oPRAt, nMT, nXT, oClT_eval' hE j ob]

theorem bodyXB_eval (hj : j ≤ D.L) : bodyXB.eval E [j, D.tt j, ob, pd] = (D.rdBB j o pd ob).map XE.e := by
  simp only [bodyXB, XP.eval, sBX_eval hE, zeroX_eval, colsXB_eval hE, apX_eval hE, fnX_eval hE,
    e2BX_eval hE, zX_eval hE, hX_eval hE, dX_eval hE j ob pd hj, DPar.rdBB, List.map_append,
    List.append_assoc, List.map_cons, List.cons_append, List.nil_append]

end RoundEvalB

section LevEvalB

variable {D : DPar} {pg o : ℕ} {E : Env} (hE : DecOK D pg o E)
include hE

theorem roundXB_eval {j : ℕ} (hj : j ≤ D.L) :
    roundXB.eval E [j] = (D.rdBB j o (D.pdR o j) (D.oR0 o + D.oRd j)).map XE.e := by
  simp only [roundXB, XP.eval, NE.eval, List.getD_cons_zero, List.cons_append, List.nil_append,
    hE.tt j hj, hE.oR0, hE.oRd j (by omega), hE.pdR j (by omega)]
  exact bodyXB_eval hE j _ _ hj

omit hE in
theorem rdsBB_eq : ∀ j, D.rdsBB o j =
    ((List.range j).map fun j' => D.rdBB j' o (D.pdR o j') (D.oR0 o + D.oRd j')).flatten
  | 0 => rfl
  | j + 1 => by
    rw [DPar.rdsBB, rdsBB_eq j, List.range_succ, List.map_append, List.flatten_append]
    simp

theorem rdsXB_eval : rdsXB.eval E [] = (D.rdsBB o (D.L + 1)).map XE.e := by
  simp only [rdsXB, XP.eval, NE.eval, hE.L, List.nil_append]
  rw [rdsBB_eq, List.map_flatten, List.map_map]
  congr 1
  refine List.map_congr_left fun j hj => ?_
  rw [List.mem_range] at hj
  rw [roundXB_eval hE (by omega)]
  rfl

/-- **The template of the decoder at bit level interprets to `LevB`.** -/
theorem levBX_eval : levBX.eval E [] = (D.LevB pg o).map XE.e := by
  simp only [levBX, XP.eval, wvX_eval hE, d0X_eval hE, rdsXB_eval hE, finX_eval hE, DPar.LevB,
    List.map_append, List.append_assoc]

end LevEvalB

/-! ### The cost of the decoder at bit level

The template's operation count `ob` (the counted interpreter charges `ob · cB Z`, `XP.cost_le`), in the
form of the package (`levX_ob_envB`, `levX_ob_le`: one bound `A` for `L`, `m` and the numbers of rows)
and **sharper**, with `s`, `L`, `m` and the bound `A` of the numbers of rows `t_j` kept apart
(`levBX_ob_envB4`, `levBX_ob_le4`): linear in `L` and in `s`, cubic in `A`. -/

theorem levBX_cdA : levBX.cdA [] = (77, 6) := by decide

theorem levBX_ob_envB (E : Env) (s A : ℕ) :
    levBX.ob (envB E s A) [] = 339 + 612 * A + 688 * A ^ 2 + 993 * A ^ 3 + 1730 * A ^ 4 + 1878 * A ^ 5 +
      933 * A ^ 6 + 153 * A ^ 7 + 112 * s + 282 * A * s + 584 * A ^ 2 * s + 761 * A ^ 3 * s +
      597 * A ^ 4 * s + 198 * A ^ 5 * s := by
  simp only [levBX, wvX, d0X, rdsXB, roundXB, bodyXB, sBX, zeroX, colsXB, colXB, colBBX, isrX, geX, candX,
    npX, fsX, fdX, prBX, rrBX, ivBX, nrBX, srBX, elBX, nwBX, lastX, apX, fnX, e2BX, zX, hX, dX, finX, pdL,
    eqT, bitT, andT, parT, selBT, dvT, mulBT, addMulBT, rtI, nMT, nXT, oPRAt, oRRAt, oIvAt, oNRAt, oSrAt,
    oElAt, oNwAt, oRoAt, oFdAt, pMT, ivA, nST, nColT, oClT, oTT, oFnT, oE2T, oZT, oHT, bnI, caI, cmI, sA,
    XP.ob, XT.ob, RE.ob, NE.ob, NE.vb, ZE.ob, List.getD_cons_zero, List.getD_cons_succ, List.nil_append,
    List.cons_append, envB]
  simp only [show (2 : ℕ) = 1 ↔ False by decide, show (3 : ℕ) = 1 ↔ False by decide,
    show (7 : ℕ) = 1 ↔ False by decide, show (2 : ℕ) = 7 ↔ False by decide,
    show (3 : ℕ) = 7 ↔ False by decide, ↓reduceIte, true_or, or_true]
  ring

/-- **The operations of the decoder at bit level** (the package's form): at most `7326 (s + 1) A⁷` when
`L, m` and the numbers of rows are at most `A` and `L m ≤ A²`. -/
theorem levBX_ob_le {E : Env} {A : ℕ} (hA : 1 ≤ A) (h2 : E.en 2 ≤ A) (h3 : E.en 3 ≤ A)
    (h7 : E.en 7 ≤ A * A) (hB : E.tnB 2 ≤ A) :
    levBX.ob E [] ≤ 7326 * ((E.en 1 + 1) * A ^ 7) := by
  have hle : EnvLe E (envB E (E.en 1) A) := by
    refine ⟨fun i => ?_, fun t => ?_⟩
    · simp only [envB]
      by_cases i1 : i = 1
      · subst i1; simp
      · by_cases i7 : i = 7
        · subst i7; simpa using h7
        · by_cases i23 : i = 2 ∨ i = 3
          · rcases i23 with rfl | rfl <;> simp_all
          · simp [i1, i7, i23]
    · simp only [envB]
      by_cases t2 : t = 2
      · subst t2; simpa using hB
      · simp [t2]
  have h := XP.ob_mono hle Bnd.nil levBX
  rw [levBX_ob_envB] at h
  refine h.trans ?_
  have p1 : A ≤ A ^ 7 := by
    calc A = A ^ 1 := (pow_one A).symm
      _ ≤ A ^ 7 := Nat.pow_le_pow_right hA (by norm_num)
  have p2 : A ^ 2 ≤ A ^ 7 := Nat.pow_le_pow_right hA (by norm_num)
  have p3 : A ^ 3 ≤ A ^ 7 := Nat.pow_le_pow_right hA (by norm_num)
  have p4 : A ^ 4 ≤ A ^ 7 := Nat.pow_le_pow_right hA (by norm_num)
  have p5 : A ^ 5 ≤ A ^ 7 := Nat.pow_le_pow_right hA (by norm_num)
  have p6 : A ^ 6 ≤ A ^ 7 := Nat.pow_le_pow_right hA (by norm_num)
  have p0 : 1 ≤ A ^ 7 := Nat.one_le_pow _ _ hA
  set s := E.en 1
  have q1 : A * s ≤ A ^ 7 * s := Nat.mul_le_mul_right _ p1
  have q2 : A ^ 2 * s ≤ A ^ 7 * s := Nat.mul_le_mul_right _ p2
  have q3 : A ^ 3 * s ≤ A ^ 7 * s := Nat.mul_le_mul_right _ p3
  have q4 : A ^ 4 * s ≤ A ^ 7 * s := Nat.mul_le_mul_right _ p4
  have q5 : A ^ 5 * s ≤ A ^ 7 * s := Nat.mul_le_mul_right _ p5
  have q0 : s ≤ A ^ 7 * s := Nat.le_mul_of_pos_left _ (by omega)
  have e : 7326 * ((s + 1) * A ^ 7) = 7326 * (A ^ 7 * s) + 7326 * A ^ 7 := by ring
  rw [e]
  nlinarith [q1, q2, q3, q4, q5, q0, p0, p1, p2, p3, p4, p5, p6]

/-- The environment with the loop bounds of the decoder replaced by separate bounds: `s` at `1`, `L` at
`2`, `m` at `3`, `L m` at `7`, and `A` for the numbers of rows (table `2`). -/
def envB4 (E : Env) (s L m A : ℕ) : Env :=
  { E with
    en := fun i => if i = 1 then s else if i = 7 then L * m else if i = 2 then L else if i = 3 then m
      else E.en i
    tnB := fun t => if t = 2 then A else E.tnB t }

/-- **The exact operation count of the decoder template** at separate bounds `s, L, m, A`. -/
theorem levBX_ob_envB4 (E : Env) (s L m A : ℕ) :
    levBX.ob (envB4 E s L m A) [] =
      339 + 288 * A + 3 * m + 321 * L + 112 * s + 36 * A ^ 2 + 306 * m * A + 19 * m ^ 2
      + 288 * L * A + 39 * L * m + 61 * s * A + 121 * s * m + 100 * s * L + 3 * A ^ 3
      + 499 * m * A ^ 2 + 31 * m ^ 2 * A + 99 * m ^ 3 + 36 * L * A ^ 2 + 306 * L * m * A
      + 19 * L * m ^ 2 + 164 * s * m * A + 198 * s * m ^ 2 + 61 * s * L * A
      + 161 * s * L * m + 234 * m * A ^ 3 + 9 * m ^ 2 * A ^ 2 + 471 * m ^ 3 * A
      + 384 * m ^ 4 + 3 * L * A ^ 3 + 499 * L * m * A ^ 2 + 31 * L * m ^ 2 * A
      + 99 * L * m ^ 3 + 3 * s * m * A ^ 2 + 396 * s * m ^ 2 * A + 164 * s * L * m * A
      + 198 * s * L * m ^ 2 + 3 * m ^ 2 * A ^ 3 + 393 * m ^ 3 * A ^ 2 + 384 * m ^ 4 * A
      + 234 * L * m * A ^ 3 + 9 * L * m ^ 2 * A ^ 2 + 471 * L * m ^ 3 * A + 384 * L * m ^ 4
      + 198 * s * m ^ 2 * A ^ 2 + 3 * s * L * m * A ^ 2 + 396 * s * L * m ^ 2 * A
      + 153 * m ^ 3 * A ^ 3 + 3 * L * m ^ 2 * A ^ 3 + 393 * L * m ^ 3 * A ^ 2
      + 384 * L * m ^ 4 * A + 198 * s * L * m ^ 2 * A ^ 2 + 153 * L * m ^ 3 * A ^ 3 := by
  simp only [levBX, wvX, d0X, rdsXB, roundXB, bodyXB, sBX, zeroX, colsXB, colXB, colBBX, isrX, geX, candX,
    npX, fsX, fdX, prBX, rrBX, ivBX, nrBX, srBX, elBX, nwBX, lastX, apX, fnX, e2BX, zX, hX, dX, finX, pdL,
    eqT, bitT, andT, parT, selBT, dvT, mulBT, addMulBT, rtI, nMT, nXT, oPRAt, oRRAt, oIvAt, oNRAt, oSrAt,
    oElAt, oNwAt, oRoAt, oFdAt, pMT, ivA, nST, nColT, oClT, oTT, oFnT, oE2T, oZT, oHT, bnI, caI, cmI, sA,
    XP.ob, XT.ob, RE.ob, NE.ob, NE.vb, ZE.ob, List.getD_cons_zero, List.getD_cons_succ, List.nil_append,
    List.cons_append, envB4]
  simp only [show (2 : ℕ) = 1 ↔ False by decide, show (3 : ℕ) = 1 ↔ False by decide,
    show (7 : ℕ) = 1 ↔ False by decide, show (2 : ℕ) = 7 ↔ False by decide,
    show (3 : ℕ) = 7 ↔ False by decide, show (3 : ℕ) = 2 ↔ False by decide, ↓reduceIte]
  ring

/-- **The operations of the decoder at bit level, sharp form**: linear in the number of rounds and in the
number of labels, cubic in the bound `A` of the numbers of rows, the field products `O(m³)` (and the
inversions `O(m⁴)`) per entry, matching the decoder node count (`DecC.DPar.LevB_size_le_sharp`); against the package's form
`7326 (s+1) A⁷` (one bound for everything). -/
theorem levBX_ob_le4 {E : Env} {s L m A : ℕ} (h1 : E.en 1 ≤ s) (h2 : E.en 2 ≤ L) (h3 : E.en 3 ≤ m)
    (h7 : E.en 7 ≤ L * m) (hB : E.tnB 2 ≤ A) :
    levBX.ob E [] ≤ (L + 1) * (3000 * ((A + 1) ^ 3 * (m + 1) ^ 3) + 400 * ((A + 1) * (m + 1) ^ 4) +
      1300 * (s * (A + 1) ^ 2 * (m + 1) ^ 2)) := by
  have hle : EnvLe E (envB4 E s L m A) := by
    refine ⟨fun i => ?_, fun t => ?_⟩
    · simp only [envB4]
      by_cases i1 : i = 1
      · subst i1; simpa using h1
      · by_cases i7 : i = 7
        · subst i7; simpa using h7
        · by_cases i2 : i = 2
          · subst i2; simpa using h2
          · by_cases i3 : i = 3
            · subst i3; simpa using h3
            · simp [i1, i7, i2, i3]
    · simp only [envB4]
      by_cases t2 : t = 2
      · subst t2; simpa using hB
      · simp [t2]
  have h := XP.ob_mono hle Bnd.nil levBX
  rw [levBX_ob_envB4] at h
  refine h.trans (Nat.le.intro (k := 3061 + 9112 * A + 10597 * m + 3079 * L + 1188 * s + 8964 * A ^ 2 + 28294 * m * A
        + 11381 * m ^ 2 + 9112 * L * A + 10561 * L * m + 2539 * s * A + 2479 * s * m
        + 1200 * s * L + 2997 * A ^ 3 + 26501 * m * A ^ 2 + 29369 * m ^ 2 * A + 4501 * m ^ 3
        + 8964 * L * A ^ 2 + 28294 * L * m * A + 11381 * L * m ^ 2 + 1300 * s * A ^ 2
        + 5036 * s * m * A + 1102 * s * m ^ 2 + 2539 * s * L * A + 2439 * s * L * m
        + 8766 * m * A ^ 3 + 26991 * m ^ 2 * A ^ 2 + 10129 * m ^ 3 * A + 16 * m ^ 4
        + 2997 * L * A ^ 3 + 26501 * L * m * A ^ 2 + 29369 * L * m ^ 2 * A + 4501 * L * m ^ 3
        + 2597 * s * m * A ^ 2 + 2204 * s * m ^ 2 * A + 1300 * s * L * A ^ 2
        + 5036 * s * L * m * A + 1102 * s * L * m ^ 2 + 8997 * m ^ 2 * A ^ 3
        + 8607 * m ^ 3 * A ^ 2 + 16 * m ^ 4 * A + 8766 * L * m * A ^ 3
        + 26991 * L * m ^ 2 * A ^ 2 + 10129 * L * m ^ 3 * A + 16 * L * m ^ 4
        + 1102 * s * m ^ 2 * A ^ 2 + 2597 * s * L * m * A ^ 2 + 2204 * s * L * m ^ 2 * A
        + 2847 * m ^ 3 * A ^ 3 + 8997 * L * m ^ 2 * A ^ 3 + 8607 * L * m ^ 3 * A ^ 2
        + 16 * L * m ^ 4 * A + 1102 * s * L * m ^ 2 * A ^ 2 + 2847 * L * m ^ 3 * A ^ 3) ?_)
  ring

/-- **The cost of the counted decoder at bit level**, its numbers and tables at most `M` and `77 M⁶ < 2^Z`. -/
theorem levBX_cost_le {E : Env} {M Z : ℕ} (hM : 1 ≤ M) (hE : EnvB E M) (hT : E.TabOK) (hZ : 1 ≤ Z)
    (h : 77 * M ^ 6 < 2 ^ Z) : (levBX.evalC E 0 []).cost ≤ levBX.ob E [] * cB Z :=
  XP.cost_le_of_cdA levBX hM hE hT hZ (by positivity) (by rw [levBX_cdA]; exact h)

end DecT

end GenS

end Refined

end LinearQuerySynthesis


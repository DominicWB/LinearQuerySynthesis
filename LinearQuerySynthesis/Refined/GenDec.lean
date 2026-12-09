/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.GenColS
import LinearQuerySynthesis.Refined.DecProg

set_option autoImplicit false

/-!
# Counted generation for the refined oracle: the multiplicity-bit decoder

Templates of the decoder `DecC.DPar.Lev pg o` of the erasure stage. The environment of a decoder
(`DecOK`) holds its numbers (`W - 1`, `s`, `L`, `m`, `e_*`, `pg`, `o`, `L m`, the first round and
the final block), the integer tables (the powers of two, `2^{e_{u+1}}`, and the bits `bn`, `rt`,
`ca`, `cm` of the field constants, flattened) and the natural-number tables (`e_{u+1}`, the round
offsets, the numbers of rows `t_j` and the positions of the multiplicities).

* `GenS.DecT.colBX`, `colBX_eval`: one column block of the Hankel sweep;
* `GenS.DecT.levX`, **`levX_eval`**: the decoder.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace GenS

open Exec SLC SLC.WExp Gen FbC RT XC DecC

namespace DecT

/-! ### The environment -/

/-- The environment of a decoder: the numbers `lp`, the integer tables `tz` and the natural-number
tables `tls`. -/
def envD (lp : List ℕ) (tz : ℕ → ℕ → ℤ) (tls : List (List ℕ)) : Env :=
  { en := fun i => lp.getD i 0, tz := tz, tn := fun t i => (tls.getD t []).getD i 0,
    tnB := fun t => lmax (tls.getD t []) }

theorem envD_tabOK (lp : List ℕ) (tz : ℕ → ℕ → ℤ) (tls : List (List ℕ)) : (envD lp tz tls).TabOK :=
  fun t i => getD_le_lmax (tls.getD t []) i

/-- **The environment fits the decoder `D`** at the grid point `pg` and the position `o`. -/
structure DecOK (D : DPar) (pg o : ℕ) (E : Env) : Prop where
  w1 : E.en 0 = D.W - 1
  s : E.en 1 = D.s
  L : E.en 2 = D.L
  m : E.en 3 = D.m
  es : E.en 4 = D.es
  epg : E.en 5 = pg
  eo : E.en 6 = o
  nW : E.en 7 = D.nW
  oR0 : E.en 8 = D.oR0 o
  oFi : E.en 9 = D.oFi o
  pw : ∀ i ≤ D.L + D.es + 1, E.tz 0 i = 2 ^ i
  peu : ∀ u < D.L, E.tz 1 u = 2 ^ D.eu u
  bn : ∀ u < D.L, ∀ h < D.m, ∀ i < D.s, E.tz 2 ((u * D.m + h) * D.s + i) = D.bn u h i
  rt : ∀ u < D.m, ∀ v < D.m, ∀ h < D.m, E.tz 3 ((u * D.m + v) * D.m + h) = D.rt u v h
  ca : ∀ i < D.s, ∀ k < D.s + 1, ∀ h < D.m, E.tz 4 ((i * (D.s + 1) + k) * D.m + h) = D.ca i k h
  cm : ∀ i < D.s, ∀ b < D.s + 1, ∀ v < D.m, ∀ h < D.m,
    E.tz 5 (((i * (D.s + 1) + b) * D.m + v) * D.m + h) = D.cm i b v h
  eu : ∀ u < D.L, E.tn 0 u = D.eu u
  oRd : ∀ j ≤ D.L + 1, E.tn 1 j = D.oRd j
  tt : ∀ j ≤ D.L, E.tn 2 j = D.tt j
  pdR : ∀ j ≤ D.L + 1, E.tn 3 j = D.pdR o j

/-! ### Gadgets -/

/-- An integer literal. -/
abbrev zc (k : ℕ) : ZE := .ofN (.lit k)

/-- `eqE W x y`, with `W - 1` the number `0`. -/
def eqT (x y : RE) : RE := .add (.cst (zc 1)) (.sar (.mul (.sub x y) (.sub y x)) (.prm 0))

/-- `bitE x b`. -/
def bitT (x : RE) (b : NE) : RE := .sub (.sar x b) (.mul (.cst (zc 2)) (.sar x (.add b (.lit 1))))

/-- `selX f a b`. -/
def selT (f a b : RE) : RE := .add (.mul f a) (.mul (.sub (.cst (zc 1)) f) b)

/-- `dvE x e`, the power `2^e` given by `pe`. -/
def dvT (x : RE) (e : NE) (pe : ZE) : RE := eqT (.sub x (.mul (.cst pe) (.sar x e))) (.cst (zc 0))

/-- The index of `rt u v h`. -/
def rtI (u v h : NE) : NE := .add (.mul (.add (.mul u (.prm 3)) v) (.prm 3)) h

/-- `mulE pa pb h`, the loop variables of the two sums at depths `k` and `k + 1`. -/
def mulT (k : ℕ) (pa pb : NE → NE) (h : NE) : RE :=
  bitT (.sumF (.prm 3) (.sumF (.prm 3) (.mul (.mul (.cst (.tab 3 (rtI (.lv k) (.lv (k + 1)) h)))
    (.var (pa (.lv k)))) (.var (pb (.lv (k + 1))))))) (.lit 0)

/-- `addMulE pa pb pc h`. -/
def addMulT (k : ℕ) (pa : NE) (pb pc : NE → NE) (h : NE) : RE :=
  bitT (.add (.var pa) (.sumF (.prm 3) (.sumF (.prm 3) (.mul (.mul
    (.cst (.tab 3 (rtI (.lv k) (.lv (k + 1)) h))) (.var (pb (.lv k)))) (.var (pc (.lv (k + 1)))))))) (.lit 0)


/-- A list over a range as the image of a `List.ofFn`. -/
theorem range_map_ofFn {α β : Type} {m : ℕ} {F : ℕ → β} {G : Fin m → α} {k : α → β}
    (h : ∀ x : Fin m, F x = k (G x)) : (List.range m).map F = (List.ofFn G).map k := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    exact h ⟨i, by simpa using h1⟩

section Pure

variable {E : Env}

theorem bitT_eval (ctx : List ℕ) (x : RE) (b : NE) :
    (bitT x b).eval E ctx = bitE (x.eval E ctx) (b.eval E ctx) := by
  simp only [bitT, RE.eval, NE.eval, ZE.eval, Nat.cast_ofNat]
  rfl

theorem selT_eval (ctx : List ℕ) (f a b : RE) :
    (selT f a b).eval E ctx = DPar.selX (f.eval E ctx) (a.eval E ctx) (b.eval E ctx) := by
  simp only [selT, RE.eval, ZE.eval, NE.eval, Nat.cast_one]
  rfl

theorem getD_len2 (ctx : List ℕ) (u v : ℕ) :
    (ctx ++ [u] ++ [v]).getD ctx.length 0 = u ∧ (ctx ++ [u] ++ [v]).getD (ctx.length + 1) 0 = v := by
  constructor
  · rw [List.append_assoc, List.getD_append_right _ _ _ _ (le_refl _)]; simp
  · rw [List.getD_append_right _ _ _ _ (by simp)]; simp

end Pure

section Gadgets

variable {D : DPar} {pg o : ℕ} {E : Env} (hE : DecOK D pg o E)
include hE

theorem eqT_eval (ctx : List ℕ) (x y : RE) :
    (eqT x y).eval E ctx = eqE D.W (x.eval E ctx) (y.eval E ctx) := by
  simp only [eqT, RE.eval, NE.eval, ZE.eval, hE.w1, Nat.cast_one]
  rfl

theorem dvT_eval (ctx : List ℕ) (x : RE) (e : NE) (pe : ZE) (he : pe.eval E ctx = 2 ^ e.eval E ctx) :
    (dvT x e pe).eval E ctx = D.dvE (x.eval E ctx) (e.eval E ctx) := by
  simp only [dvT, eqT_eval hE, RE.eval, ZE.eval, NE.eval, he, Nat.cast_zero]
  rfl

theorem mulT_eval (ctx : List ℕ) (k : ℕ) (hk : ctx.length = k) (pa pb : NE → NE) (h : NE)
    (fa fb : ℕ → ℕ) (hv : ℕ)
    (hpa : ∀ u v, (pa (.lv k)).eval E (ctx ++ [u] ++ [v]) = fa u)
    (hpb : ∀ u v, (pb (.lv (k + 1))).eval E (ctx ++ [u] ++ [v]) = fb v)
    (hh : ∀ u v, h.eval E (ctx ++ [u] ++ [v]) = hv) (hvm : hv < D.m) :
    (mulT k pa pb h).eval E ctx = D.mulE fa fb hv := by
  subst hk
  simp only [mulT, bitT_eval, RE.eval, NE.eval, hE.m]
  unfold DPar.mulE
  congr 1
  refine sumF_congr fun u hu => sumF_congr fun v hv' => ?_
  obtain ⟨h1, h2⟩ := getD_len2 ctx u v
  simp only [ZE.eval, rtI, NE.eval, h1, h2, hE.m, hh u v, hpa u v, hpb u v,
    hE.rt u hu v hv' hv hvm]

theorem addMulT_eval (ctx : List ℕ) (k : ℕ) (hk : ctx.length = k) (pa : NE) (pb pc : NE → NE)
    (h : NE) (va : ℕ) (fb fc : ℕ → ℕ) (hv : ℕ) (hpa : pa.eval E ctx = va)
    (hpb : ∀ u v, (pb (.lv k)).eval E (ctx ++ [u] ++ [v]) = fb u)
    (hpc : ∀ u v, (pc (.lv (k + 1))).eval E (ctx ++ [u] ++ [v]) = fc v)
    (hh : ∀ u v, h.eval E (ctx ++ [u] ++ [v]) = hv) (hvm : hv < D.m) :
    (addMulT k pa pb pc h).eval E ctx = D.addMulE va fb fc hv := by
  subst hk
  simp only [addMulT, bitT_eval, RE.eval, NE.eval, hE.m, hpa]
  unfold DPar.addMulE
  congr 2
  refine sumF_congr fun u hu => sumF_congr fun v hv' => ?_
  obtain ⟨h1, h2⟩ := getD_len2 ctx u v
  simp only [ZE.eval, rtI, NE.eval, h1, h2, hE.m, hh u v, hpb u v, hpc u v,
    hE.rt u hu v hv' hv hvm]

end Gadgets

/-! ### One column block

At depth `8` the context is `[j, t, o', pd, c, oc, pr, pb]`: the round, its number of rows, its
base and the position of the multiplicities, the column, the base of the block, the pivot count and
the base of the new matrix of the previous column. -/

/-- `t`, `o'`, `c`, `oc`, `pr`, `pb`, the entry variable. -/
abbrev T : NE := .lv 1
abbrev OB : NE := .lv 2
abbrev C : NE := .lv 4
abbrev OC : NE := .lv 5
abbrev PR : NE := .lv 6
abbrev PB : NE := .lv 7
abbrev X8 : NE := .lv 8
abbrev Mm : NE := .prm 3

def nMT : NE := .mul (.add T (.lit 1)) Mm
def nXT : NE := .mul T nMT
def oPRAt (b : NE) : NE := .add (.add b (.mul (.lit 5) T)) (.lit 2)
def oRRAt (b : NE) : NE := .add (oPRAt b) nMT
def oIvAt (b : NE) : NE := .add (oRRAt b) nMT
def oNRAt (b : NE) : NE := .add (oIvAt b) (.mul (.lit 2) (.mul Mm Mm))
def oSrAt (b : NE) : NE := .add (oNRAt b) nMT
def oElAt (b : NE) : NE := .add (oSrAt b) nXT
def oNwAt (b : NE) : NE := .add (oElAt b) nXT
def oRoAt (b : NE) : NE := .add (oNwAt b) nXT
def oFdAt (b : NE) : NE := .add (.add b (.mul (.lit 5) T)) (.lit 1)

/-- The matrix read by the column: `pM x y h`. -/
def pMT (x y h : NE) : NE :=
  .ite .eq C (.lit 0) (.add (.add OB (.mul (.add x y) Mm)) h)
    (.add (.add (.add PB (.mul x nMT)) (.mul y Mm)) h)

def isrX : XP := .ofFn T (.e (eqT (.var PR) (.cst (.ofN X8))))
def geX : XP := .ofFn T (.e (.sumF (.add X8 (.lit 1)) (.var (.add OC (.lv 9)))))
def candX : XP := .ofFn T (.e (.mul (.sub (.cst (zc 1)) (eqT (.sumF Mm (.var (pMT X8 C (.lv 9))))
  (.cst (zc 0)))) (.var (.add (.add OC T) X8))))
def npX : XP := .ofFn (.add T (.lit 1)) (.e (.ite .eq X8 (.lit 0) (.cst (zc 1))
  (.mul (.var (.sub (.add (.add OC (.mul (.lit 3) T)) X8) (.lit 1)))
    (.sub (.cst (zc 1)) (.var (.sub (.add (.add OC (.mul (.lit 2) T)) X8) (.lit 1)))))))
def fsX : XP := .ofFn T (.e (.mul (.var (.add (.add OC (.mul (.lit 2) T)) X8))
  (.var (.add (.add OC (.mul (.lit 3) T)) X8))))
def fdX : XP := .one (.e (.sub (.cst (zc 1)) (.var (.add (.add OC (.mul (.lit 3) T)) T))))
def prX : XP := .ofFn nMT (.e (.sumF T (.mul (.var (.add (.add (.add OC (.mul (.lit 4) T)) (.lit 1)) (.lv 9)))
  (.var (pMT (.lv 9) (.div X8 Mm) (.mod X8 Mm))))))
def rrX : XP := .ofFn nMT (.e (.sumF T (.mul (.var (.add OC (.lv 9)))
  (.var (pMT (.lv 9) (.div X8 Mm) (.mod X8 Mm))))))
def ivA (v : NE) : NE := .add (.add (oIvAt OC) (.mul (.sub (.div X8 Mm) (.lit 1)) Mm)) v
def ivX : XP := .ofFn (.mul (.lit 2) (.mul Mm Mm)) (.e
  (.ite .eq (.div X8 Mm) (.lit 0) (.cst (.ite .eq (.mod X8 Mm) (.lit 0) (zc 1) (zc 0)))
    (.ite .eq (.mod (.div X8 Mm) (.lit 2)) (.lit 1) (mulT 9 ivA ivA (.mod X8 Mm))
      (mulT 9 ivA (fun v => .add (.add (oPRAt OC) (.mul C Mm)) v) (.mod X8 Mm)))))
def nrX : XP := .ofFn nMT (.e (mulT 9 (fun v => .add (.add (oPRAt OC) (.mul (.div X8 Mm) Mm)) v)
  (fun v => .add (.add (oIvAt OC) (.mul (.sub (.mul (.lit 2) Mm) (.lit 1)) Mm)) v) (.mod X8 Mm)))
def srX : XP := .ofFn nXT (.e (selT (.var (.add (.add (.add OC (.mul (.lit 4) T)) (.lit 1)) (.div X8 nMT)))
  (.var (.add (oRRAt OC) (.mod X8 nMT)))
  (.var (pMT (.div X8 nMT) (.mod (.div X8 Mm) (.add T (.lit 1))) (.mod X8 Mm)))))
def elX : XP := .ofFn nXT (.e (addMulT 9 (.add (oSrAt OC) X8)
  (fun u => .add (.add (.add (oSrAt OC) (.mul (.div X8 nMT) nMT)) (.mul C Mm)) u)
  (fun v => .add (.add (oNRAt OC) (.mul (.mod (.div X8 Mm) (.add T (.lit 1))) Mm)) v) (.mod X8 Mm)))
def nwX : XP := .ofFn nXT (.e (selT (.var (oFdAt OC))
  (selT (.var (.add OC (.div X8 nMT))) (.var (.add (oNRAt OC) (.mod X8 nMT))) (.var (.add (oElAt OC) X8)))
  (.var (pMT (.div X8 nMT) (.mod (.div X8 Mm) (.add T (.lit 1))) (.mod X8 Mm)))))
def lastX : XP := .one (.e (.add (.var PR) (.var (oFdAt OC))))

/-- **The template of a column block.** -/
def colBX : XP :=
  .app isrX (.app geX (.app candX (.app npX (.app fsX (.app fdX (.app prX (.app rrX (.app ivX
    (.app nrX (.app srX (.app elX (.app nwX lastX))))))))))))

/-- The matrix read by a column at the base `ob` of its round. -/
def pMF (D : DPar) (t ob c pb x y h : ℕ) : ℕ :=
  if c = 0 then ob + (x + y) * D.m + h else pb + x * ((t + 1) * D.m) + y * D.m + h

section ColEval

variable {D : DPar} {pg o : ℕ} {E : Env} (hE : DecOK D pg o E) (j t ob pd c oc pr pb : ℕ)
include hE

theorem isrX_eval : isrX.eval E [j, t, ob, pd, c, oc, pr, pb] = (D.isrB t pr).map XE.e := by
  simp only [isrX, XP.eval, XT.eval, eqT_eval hE, RE.eval, NE.eval, ZE.eval, List.getD_cons_succ,
    List.getD_cons_zero, List.cons_append, List.nil_append, DPar.isrB]
  exact range_map_ofFn fun x => rfl

omit hE in
theorem geX_eval : geX.eval E [j, t, ob, pd, c, oc, pr, pb] = (DPar.geB t oc).map XE.e := by
  simp only [geX, XP.eval, XT.eval, RE.eval, NE.eval, List.getD_cons_succ,
    List.getD_cons_zero, List.cons_append, List.nil_append, DPar.geB]
  exact range_map_ofFn fun x => rfl

theorem candX_eval :
    candX.eval E [j, t, ob, pd, c, oc, pr, pb] = (D.candB t (pMF D t ob c pb) c oc).map XE.e := by
  simp only [candX, XP.eval, XT.eval, eqT_eval hE, RE.eval, NE.eval, ZE.eval, List.getD_cons_succ,
    List.getD_cons_zero, List.cons_append, List.nil_append, DPar.candB,
    pMT, nMT, Cmp.sel_eq, hE.m, Nat.cast_one, Nat.cast_zero]
  exact range_map_ofFn fun x => rfl

omit hE in
theorem npX_eval : npX.eval E [j, t, ob, pd, c, oc, pr, pb] = (DPar.npB t oc).map XE.e := by
  simp only [npX, XP.eval, XT.eval, RE.eval, NE.eval, ZE.eval, List.getD_cons_succ,
    List.getD_cons_zero, List.cons_append, List.nil_append, DPar.npB, Cmp.sel_eq, Nat.cast_one]
  refine range_map_ofFn fun x => ?_
  by_cases h : (x : ℕ) = 0 <;> simp [h]

omit hE in
theorem fsX_eval : fsX.eval E [j, t, ob, pd, c, oc, pr, pb] = (DPar.fsB t oc).map XE.e := by
  simp only [fsX, XP.eval, XT.eval, RE.eval, NE.eval, List.getD_cons_succ,
    List.getD_cons_zero, List.cons_append, List.nil_append, DPar.fsB]
  exact range_map_ofFn fun x => rfl

omit hE in
theorem fdX_eval : fdX.eval E [j, t, ob, pd, c, oc, pr, pb] = [XE.e (DPar.fdE t oc)] := by
  simp only [fdX, XP.eval, XT.eval, RE.eval, NE.eval, ZE.eval, List.getD_cons_succ,
    List.getD_cons_zero, Nat.cast_one]
  rfl

theorem prX_eval :
    prX.eval E [j, t, ob, pd, c, oc, pr, pb] = (D.prB t (pMF D t ob c pb) oc).map XE.e := by
  simp only [prX, XP.eval, XT.eval, RE.eval, NE.eval, List.getD_cons_succ,
    List.getD_cons_zero, List.cons_append, List.nil_append, DPar.prB,
    pMT, nMT, Cmp.sel_eq, hE.m]
  exact range_map_ofFn fun x => rfl

theorem rrX_eval :
    rrX.eval E [j, t, ob, pd, c, oc, pr, pb] = (D.rrB t (pMF D t ob c pb) oc).map XE.e := by
  simp only [rrX, XP.eval, XT.eval, RE.eval, NE.eval, List.getD_cons_succ,
    List.getD_cons_zero, List.cons_append, List.nil_append, DPar.rrB,
    pMT, nMT, Cmp.sel_eq, hE.m]
  exact range_map_ofFn fun x => rfl

theorem srX_eval :
    srX.eval E [j, t, ob, pd, c, oc, pr, pb] = (D.srB t (pMF D t ob c pb) oc).map XE.e := by
  simp only [srX, XP.eval, XT.eval, selT_eval, RE.eval, NE.eval, List.getD_cons_succ,
    List.getD_cons_zero, List.cons_append, List.nil_append, DPar.srB,
    pMT, nMT, nXT, oRRAt, oPRAt, Cmp.sel_eq, hE.m]
  exact range_map_ofFn fun x => rfl

theorem nwX_eval :
    nwX.eval E [j, t, ob, pd, c, oc, pr, pb] = (D.nwB t (pMF D t ob c pb) oc).map XE.e := by
  simp only [nwX, XP.eval, XT.eval, selT_eval, RE.eval, NE.eval, List.getD_cons_succ,
    List.getD_cons_zero, List.cons_append, List.nil_append, DPar.nwB,
    pMT, nMT, nXT, oFdAt, oNRAt, oIvAt, oRRAt, oPRAt, oElAt, oSrAt, Cmp.sel_eq, hE.m]
  exact range_map_ofFn fun x => rfl

omit hE in
theorem lastX_eval : lastX.eval E [j, t, ob, pd, c, oc, pr, pb] =
    [XE.e (.add (.var pr) (.var (DPar.oFd t oc)))] := by
  simp only [lastX, XP.eval, XT.eval, RE.eval, NE.eval, List.getD_cons_succ, List.getD_cons_zero,
    oFdAt]

theorem ivX_eval : ivX.eval E [j, t, ob, pd, c, oc, pr, pb] = (D.ivB t c oc).map XE.e := by
  simp only [ivX, XP.eval, XT.eval, RE.eval, NE.eval, ZE.eval, List.getD_cons_succ,
    List.getD_cons_zero, List.cons_append, List.nil_append, DPar.ivB, Cmp.sel_eq, hE.m,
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
      rw [mulT_eval hE _ 9 rfl ivA ivA _ _ _ _ hA hB hH hw]
    · simp only [h0, h1, ↓reduceIte]
      refine congrArg XE.e (mulT_eval hE _ 9 rfl ivA _ _ _ _ _ hA (fun u v => ?_) hH hw)
      simp only [oPRAt, NE.eval, List.getD_cons_succ, List.getD_cons_zero, List.cons_append,
        List.nil_append, hE.m]

theorem nrX_eval : nrX.eval E [j, t, ob, pd, c, oc, pr, pb] = (D.nrB t oc).map XE.e := by
  simp only [nrX, XP.eval, XT.eval, NE.eval, List.getD_cons_succ, nMT,
    List.getD_cons_zero, List.cons_append, List.nil_append, DPar.nrB, hE.m]
  refine range_map_ofFn fun w => ?_
  have hm : 0 < D.m := by
    rcases w with ⟨w, hw⟩
    rcases Nat.eq_zero_or_pos D.m with h | h
    · simp [h] at hw
    · exact h
  refine congrArg XE.e (mulT_eval hE _ 9 rfl _ _ _ _ _ _ (fun u v => ?_) (fun u v => ?_) (fun u v => ?_)
    (Nat.mod_lt _ hm)) <;>
  simp only [oPRAt, oIvAt, oRRAt, nMT, NE.eval, List.getD_cons_succ, List.getD_cons_zero,
    List.cons_append, List.nil_append, hE.m]

theorem elX_eval : elX.eval E [j, t, ob, pd, c, oc, pr, pb] = (D.elB t c oc).map XE.e := by
  simp only [elX, XP.eval, XT.eval, NE.eval, List.getD_cons_succ, nMT, nXT,
    List.getD_cons_zero, List.cons_append, List.nil_append, DPar.elB, hE.m]
  refine range_map_ofFn fun w => ?_
  have hm : 0 < D.m := by
    rcases w with ⟨w, hw⟩
    rcases Nat.eq_zero_or_pos D.m with h | h
    · simp [h] at hw
    · exact h
  refine congrArg XE.e (addMulT_eval hE _ 9 rfl _ _ _ _ _ _ _ _ ?_ (fun u v => ?_) (fun u v => ?_)
    (fun u v => ?_) (Nat.mod_lt _ hm)) <;>
  simp only [oSrAt, oNRAt, oIvAt, oRRAt, oPRAt, nMT, NE.eval, List.getD_cons_succ,
    List.getD_cons_zero, List.cons_append, List.nil_append, hE.m]

theorem colBX_eval :
    colBX.eval E [j, t, ob, pd, c, oc, pr, pb] = (D.colB t (pMF D t ob c pb) pr c oc).map XE.e := by
  simp only [colBX, XP.eval, isrX_eval hE, geX_eval (E := E), candX_eval hE, npX_eval (E := E), fsX_eval (E := E),
    fdX_eval (E := E), prX_eval hE, rrX_eval hE, ivX_eval hE, nrX_eval hE, srX_eval hE, elX_eval hE,
    nwX_eval hE, lastX_eval (E := E), DPar.colB, List.map_append, List.append_assoc, List.map_cons,
    List.map_nil, List.cons_append]

end ColEval

/-! ### A round

At depth `4` the context is `[j, t, o', pd]`. -/

abbrev Sp : NE := .prm 1
abbrev X4 : NE := .lv 4

def nST : NE := .mul (.mul (.lit 2) T) Mm
def nColT : NE :=
  .add (.add (.add (.add (.mul (.lit 5) T) (.lit 3)) (.mul (.lit 3) nMT)) (.mul (.lit 2) (.mul Mm Mm)))
    (.mul (.lit 3) nXT)
def oClT (c : NE) : NE := .add (.add (.add OB nST) (.lit 1)) (.mul c nColT)
def oTT : NE := oClT (.add T (.lit 1))
def oFnT : NE := .add oTT (.add T (.lit 2))
def oE2T : NE := .add oFnT (.add T (.lit 1))
def oZT : NE := .add oE2T (.mul Sp nMT)
def oHT : NE := .add oZT (.mul Sp (.add T (.lit 1)))
def bnI (u h i : NE) : NE := .add (.mul (.add (.mul u Mm) h) Sp) i
def caI (i k h : NE) : NE := .add (.mul (.add (.mul i (.add Sp (.lit 1))) k) Mm) h
def cmI (i b v h : NE) : NE := .add (.mul (.add (.mul (.add (.mul i (.add Sp (.lit 1))) b) Mm) v) Mm) h

def sA (v : NE) : NE := .add (.add OB (.mul (.sub (.div (.add (.div X4 Mm) (.lit 1)) (.lit 2)) (.lit 1)) Mm)) v
def sX : XP := .ofFn nST (.e (.ite .eq (.mod (.div X4 Mm) (.lit 2)) (.lit 0)
  (bitT (.sub (.var (.add (.add (.prm 6) (.mul (.div (.div X4 Mm) (.lit 2)) Mm)) (.mod X4 Mm)))
    (.sumF Sp (.mul (.cst (.tab 2 (bnI (.div (.div X4 Mm) (.lit 2)) (.mod X4 Mm) (.lv 5))))
      (.var (.add (.lv 3) (.lv 5)))))) (.lv 0))
  (mulT 5 sA sA (.mod X4 Mm))))
def zeroX : XP := .one (.e (.cst (zc 0)))
def colX : XP :=
  .letN (oClT (.lv 4)) (.letN (.ite .eq (.lv 4) (.lit 0) (.add OB nST) (oRoAt (oClT (.sub (.lv 4) (.lit 1)))))
    (.letN (oNwAt (oClT (.sub (.lv 4) (.lit 1)))) colBX))
def colsX : XP := .loop (.add T (.lit 1)) colX
def apX : XP := .ofFn (.add T (.lit 2)) (.e (.ite .eq X4 (.lit 0) (.cst (zc 1))
  (.mul (.var (.sub (.add oTT X4) (.lit 1))) (.var (oFdAt (oClT (.sub X4 (.lit 1))))))))
def fnX : XP := .ofFn (.add T (.lit 1)) (.e (.mul (.var (.add oTT X4))
  (.sub (.cst (zc 1)) (.var (oFdAt (oClT X4))))))
def e2X : XP := .ofFn (.mul Sp nMT) (.e (bitT (.add
  (.cst (.tab 4 (caI (.div X4 nMT) (.mod (.div X4 Mm) (.add T (.lit 1))) (.mod X4 Mm))))
  (.sumF (.sub (.add T (.lit 1)) (.sub (.add T (.lit 1)) (.mod (.div X4 Mm) (.add T (.lit 1))))) (.sumF Mm (.mul
    (.cst (.tab 5 (cmI (.div X4 nMT) (.lv 5) (.lv 6) (.mod X4 Mm))))
    (.var (.add (.add (.add (oNwAt (oClT T)) (.mul (.lv 5) nMT)) (.mul (.mod (.div X4 Mm) (.add T (.lit 1))) Mm))
      (.lv 6))))))) (.lit 0)))
def zX : XP := .ofFn (.mul Sp (.add T (.lit 1)))
  (.e (eqT (.sumF Mm (.var (.add (.add oE2T (.mul X4 Mm)) (.lv 5)))) (.cst (zc 0))))
def hX : XP := .ofFn Sp (.e (.sumF (.add T (.lit 1)) (.mul (.var (.add oFnT (.lv 5)))
  (.var (.add (.add oZT (.mul X4 (.add T (.lit 1)))) (.lv 5))))))
def dX : XP := .ofFn Sp (.e (.add (.var (.add (.lv 3) X4)) (.mul (.cst (.tab 0 (.lv 0))) (.var (.add oHT X4)))))

/-- **The template of a round.** -/
def bodyX : XP := .app sX (.app zeroX (.app colsX (.app apX (.app fnX (.app e2X (.app zX (.app hX dX)))))))

/-- The round `j` (loop variable `0`): its number of rows, base and multiplicities. -/
def roundX : XP := .letN (.tab 2 (.lv 0)) (.letN (.add (.prm 8) (.tab 1 (.lv 0))) (.letN (.tab 3 (.lv 0)) bodyX))

/-! ### The decoder -/

def wvX : XP := .ofFn (.prm 7) (.e (.mul (.sub (.cst (zc 1)) (eqT (.var (.add (.add (.prm 5) (.lit 1)) (.lv 0)))
  (.cst (zc 0)))) (.sub (.cst (.tab 1 (.div (.lv 0) Mm))) (.var (.add (.add (.prm 5) (.lit 1)) (.lv 0))))))
def d0X : XP := .ofFn Sp (.e (.cst (zc 0)))
def rdsX : XP := .loop (.add (.prm 2) (.lit 1)) roundX
def pdL : NE := .tab 3 (.add (.prm 2) (.lit 1))
def finX : XP :=
  .app (.one (.e (.sumF Sp (.var (.add pdL (.lv 0))))))
  (.app (.one (.e (.sumF (.add (.prm 2) (.lit 1)) (eqT (.var (.prm 9)) (.cst (.ofN (.lv 0)))))))
  (.app (.one (.e (dvT (.add (.var (.prm 5)) (.var (.prm 9))) (.prm 4) (.tab 0 (.prm 4)))))
  (.app (.ofFn (.prm 7) (.e (dvT (.add (.var (.add (.add (.prm 5) (.lit 1)) (.lv 0)))
      (.sumF Sp (.mul (.cst (.tab 2 (bnI (.div (.lv 0) Mm) (.mod (.lv 0) Mm) (.lv 1)))) (.var (.add pdL (.lv 1))))))
      (.tab 0 (.div (.lv 0) Mm)) (.tab 1 (.div (.lv 0) Mm)))))
  (.app (.one (.e (eqT (.add (.add (.sub (.cst (zc 1)) (.var (.add (.prm 9) (.lit 1))))
      (.sub (.cst (zc 1)) (.var (.add (.prm 9) (.lit 2)))))
      (.sumF (.prm 7) (.sub (.cst (zc 1)) (.var (.add (.add (.prm 9) (.lit 3)) (.lv 0)))))) (.cst (zc 0)))))
  (.ofFn Sp (.e (.sub (.cst (zc 1)) (eqT (.var (.add pdL (.lv 0))) (.cst (zc 0))))))))))

/-- **The template of the decoder.** -/
def levX : XP := .app wvX (.app d0X (.app rdsX finX))

theorem tt_le_s (D : DPar) (j : ℕ) : D.tt j ≤ D.s := min_le_left _ _

theorem tt_le_L (D : DPar) (j : ℕ) : D.tt j ≤ D.L := (min_le_right _ _).trans (Nat.div_le_self _ _)

theorem pos_of_lt_mul {a b w : ℕ} (h : w < a * b) : 0 < b := by
  rcases Nat.eq_zero_or_pos b with hb | hb
  · simp [hb] at h
  · exact hb

section RoundEval

variable {D : DPar} {pg o : ℕ} {E : Env} (hE : DecOK D pg o E) (j ob pd : ℕ)
include hE

theorem sX_eval : sX.eval E [j, D.tt j, ob, pd] = (D.sB j o pd ob).map XE.e := by
  simp only [sX, XP.eval, XT.eval, RE.eval, NE.eval, List.getD_cons_succ, List.getD_cons_zero,
    List.cons_append, List.nil_append, DPar.sB, nST, Cmp.sel_eq, hE.m]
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
    refine congrArg XE.e (mulT_eval hE _ 5 rfl sA sA _ _ _ _ (fun u v => ?_) (fun u v => ?_) (fun u v => ?_)
      (Nat.mod_lt _ hm)) <;>
    simp only [sA, NE.eval, List.getD_cons_succ, List.getD_cons_zero, List.cons_append, List.nil_append,
      hE.m]

theorem oClT_eval (c : ℕ) (rest : List ℕ) :
    (oClT (.lv 4)).eval E ([j, D.tt j, ob, pd, c] ++ rest) = D.oCl j ob c := by
  simp only [oClT, nST, nColT, nMT, nXT, NE.eval, List.getD_cons_succ, List.getD_cons_zero,
    List.cons_append, List.nil_append, hE.m]

theorem oClT_eval' (x : NE) (ctx : List ℕ) (h1 : ctx.getD 1 0 = D.tt j) (h2 : ctx.getD 2 0 = ob) :
    (oClT x).eval E ctx = D.oCl j ob (x.eval E ctx) := by
  simp only [oClT, nST, nColT, nMT, nXT, NE.eval, h1, h2, hE.m]

theorem colX_eval (c : ℕ) :
    colX.eval E [j, D.tt j, ob, pd, c] =
      (D.colB (D.tt j) (D.pMc j ob c) (D.prc j ob c) c (D.oCl j ob c)).map XE.e := by
  simp only [colX, XP.eval, List.cons_append, List.nil_append]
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
  rw [e3, colBX_eval hE]
  congr 3

omit hE in
theorem colsB_eq (o' : ℕ) : ∀ c, D.colsB j o' c =
    ((List.range c).map fun c' => D.colB (D.tt j) (D.pMc j o' c') (D.prc j o' c') c' (D.oCl j o' c')).flatten
  | 0 => rfl
  | c + 1 => by
    rw [DPar.colsB, colsB_eq o' c, List.range_succ, List.map_append, List.flatten_append]
    simp

theorem colsX_eval : colsX.eval E [j, D.tt j, ob, pd] = (D.colsB j ob (D.tt j + 1)).map XE.e := by
  simp only [colsX, XP.eval, NE.eval, List.getD_cons_succ, List.getD_cons_zero, List.cons_append,
    List.nil_append]
  rw [colsB_eq, List.map_flatten, List.map_map]
  congr 1
  refine List.map_congr_left fun c _ => ?_
  rw [colX_eval hE]
  rfl

omit hE in
theorem zeroX_eval : zeroX.eval E [j, D.tt j, ob, pd] = [XE.e (.cst 0)] := by
  simp only [zeroX, XP.eval, XT.eval, RE.eval, ZE.eval, NE.eval, Nat.cast_zero]

theorem apX_eval : apX.eval E [j, D.tt j, ob, pd] = (D.apB j ob).map XE.e := by
  simp only [apX, XP.eval, XT.eval, RE.eval, NE.eval, ZE.eval, List.getD_cons_succ,
    List.getD_cons_zero, List.cons_append, List.nil_append, DPar.apB, Cmp.sel_eq, Nat.cast_one]
  refine range_map_ofFn fun k => ?_
  by_cases h : (k : ℕ) = 0
  · simp [h]
  · simp only [h, ↓reduceIte, oTT, oFdAt, NE.eval, List.getD_cons_succ, List.getD_cons_zero,
      oClT_eval' hE j ob _ [j, D.tt j, ob, pd, ↑k] rfl rfl]

theorem fnX_eval : fnX.eval E [j, D.tt j, ob, pd] = (D.fnB j ob).map XE.e := by
  simp only [fnX, XP.eval, XT.eval, RE.eval, NE.eval, ZE.eval, List.getD_cons_succ,
    List.getD_cons_zero, List.cons_append, List.nil_append, DPar.fnB, Nat.cast_one, oTT, oFdAt]
  refine range_map_ofFn fun k => ?_
  simp only [oClT_eval' hE j ob _ [j, D.tt j, ob, pd, ↑k] rfl rfl, NE.eval, List.getD_cons_succ,
    List.getD_cons_zero]

theorem e2X_eval : e2X.eval E [j, D.tt j, ob, pd] = (D.e2B j ob).map XE.e := by
  simp only [e2X, XP.eval, XT.eval, NE.eval, List.getD_cons_succ, List.getD_cons_zero,
    List.cons_append, List.nil_append, DPar.e2B, nMT, hE.m, hE.s]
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
  simp only [bitT_eval, RE.eval, ZE.eval, NE.eval, caI, List.getD_cons_succ, List.getD_cons_zero,
    hE.m, hE.s, hE.ca _ hi _ hk _ hh, hmin]
  congr 1; congr 1; congr 1
  refine sumF_congr fun b hb => sumF_congr fun v hv => ?_
  have hb' : b < D.s + 1 := by omega
  simp only [NE.eval, cmI, List.getD_cons_succ, List.getD_cons_zero,
    List.cons_append, List.nil_append, hE.m, hE.s, hE.cm _ hi b hb' v hv _ hh, DPar.pMc,
    Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, oNwAt, oElAt, oSrAt, oNRAt, oIvAt, oRRAt,
    oPRAt, nMT, nXT, oClT_eval' hE j ob]

theorem zX_eval : zX.eval E [j, D.tt j, ob, pd] = (D.zB j ob).map XE.e := by
  simp only [zX, XP.eval, XT.eval, eqT_eval hE, RE.eval, NE.eval, ZE.eval, List.getD_cons_succ,
    List.getD_cons_zero, List.cons_append, List.nil_append, DPar.zB, hE.m, hE.s, Nat.cast_zero,
    oE2T, oFnT, oTT, oClT_eval' hE j ob]
  exact range_map_ofFn fun w => rfl

theorem hX_eval : hX.eval E [j, D.tt j, ob, pd] = (D.hB j ob).map XE.e := by
  simp only [hX, XP.eval, XT.eval, RE.eval, NE.eval, List.getD_cons_succ,
    List.getD_cons_zero, List.cons_append, List.nil_append, DPar.hB, hE.m, hE.s,
    oZT, oE2T, oFnT, oTT, nMT, oClT_eval' hE j ob]
  exact range_map_ofFn fun i => rfl

theorem dX_eval (hj : j ≤ D.L) : dX.eval E [j, D.tt j, ob, pd] = (D.dB j pd ob).map XE.e := by
  simp only [dX, XP.eval, XT.eval, RE.eval, NE.eval, ZE.eval, List.getD_cons_succ,
    List.getD_cons_zero, List.cons_append, List.nil_append, DPar.dB, hE.m, hE.s,
    hE.pw j (by omega), oHT, oZT, oE2T, oFnT, oTT, nMT, oClT_eval' hE j ob]
  exact range_map_ofFn fun i => rfl

theorem bodyX_eval (hj : j ≤ D.L) : bodyX.eval E [j, D.tt j, ob, pd] = (D.rdB j o pd ob).map XE.e := by
  simp only [bodyX, XP.eval, sX_eval hE, zeroX_eval, colsX_eval hE, apX_eval hE, fnX_eval hE,
    e2X_eval hE, zX_eval hE, hX_eval hE, dX_eval hE j ob pd hj, DPar.rdB, List.map_append,
    List.append_assoc, List.map_cons, List.cons_append, List.nil_append]

end RoundEval

section LevEval

variable {D : DPar} {pg o : ℕ} {E : Env} (hE : DecOK D pg o E)
include hE

theorem roundX_eval {j : ℕ} (hj : j ≤ D.L) :
    roundX.eval E [j] = (D.rdB j o (D.pdR o j) (D.oR0 o + D.oRd j)).map XE.e := by
  simp only [roundX, XP.eval, NE.eval, List.getD_cons_zero, List.cons_append, List.nil_append,
    hE.tt j hj, hE.oR0, hE.oRd j (by omega), hE.pdR j (by omega)]
  exact bodyX_eval hE j _ _ hj

omit hE in
theorem rdsB_eq : ∀ j, D.rdsB o j =
    ((List.range j).map fun j' => D.rdB j' o (D.pdR o j') (D.oR0 o + D.oRd j')).flatten
  | 0 => rfl
  | j + 1 => by
    rw [DPar.rdsB, rdsB_eq j, List.range_succ, List.map_append, List.flatten_append]
    simp

theorem rdsX_eval : rdsX.eval E [] = (D.rdsB o (D.L + 1)).map XE.e := by
  simp only [rdsX, XP.eval, NE.eval, hE.L, List.nil_append]
  rw [rdsB_eq, List.map_flatten, List.map_map]
  congr 1
  refine List.map_congr_left fun j hj => ?_
  rw [List.mem_range] at hj
  rw [roundX_eval hE (by omega)]
  rfl

theorem wvX_eval : wvX.eval E [] = (D.wvB pg).map XE.e := by
  simp only [wvX, XP.eval, XT.eval, eqT_eval hE, RE.eval, NE.eval, ZE.eval, List.getD_cons_zero,
    List.nil_append, DPar.wvB, hE.nW, hE.epg, hE.m, Nat.cast_one, Nat.cast_zero]
  refine range_map_ofFn fun w => ?_
  have hw : (w : ℕ) < D.L * D.m := w.2
  have hm : 0 < D.m := pos_of_lt_mul hw
  have hu : (w : ℕ) / D.m < D.L := by rw [Nat.div_lt_iff_lt_mul hm]; exact hw
  simp only [hE.peu _ hu]

theorem d0X_eval : d0X.eval E [] = (D.d0B).map XE.e := by
  simp only [d0X, XP.eval, XT.eval, RE.eval, ZE.eval, NE.eval, DPar.d0B, hE.s,
    Nat.cast_zero]
  exact range_map_ofFn fun _ => rfl

theorem finX_eval : finX.eval E [] = (D.finB pg o).map XE.e := by
  have hL1 := hE.pdR (D.L + 1) le_rfl
  simp only [finX, XP.eval, XT.eval, RE.eval, NE.eval, List.getD_cons_zero,
    List.nil_append, DPar.finB, pdL, hE.L, hE.s, hE.nW, hL1, List.map_append, List.map_cons,
    List.cons_append, List.append_assoc]
  congr 1
  congr 1
  · congr 1
    refine sumF_congr fun v _ => ?_
    simp only [eqT_eval hE, RE.eval, NE.eval, ZE.eval, List.getD_cons_zero, hE.oFi]
  congr 1
  · rw [dvT_eval hE _ _ _ _ (by simp only [ZE.eval, NE.eval, hE.es]; exact hE.pw _ (by omega))]
    simp only [RE.eval, NE.eval, hE.epg, hE.oFi, hE.es]
  congr 1
  · unfold DPar.cuB
    refine range_map_ofFn fun w => ?_
    have hw : (w : ℕ) < D.L * D.m := w.2
    have hm : 0 < D.m := pos_of_lt_mul hw
    have hu : (w : ℕ) / D.m < D.L := by rw [Nat.div_lt_iff_lt_mul hm]; exact hw
    rw [dvT_eval hE _ _ _ _ (by simp only [ZE.eval, NE.eval, List.getD_cons_zero, hE.m, hE.peu _ hu,
      hE.eu _ hu])]
    simp only [RE.eval, NE.eval, List.getD_cons_zero, hE.epg, hE.m, hE.eu _ hu, hE.s]
    congr 3
    refine sumF_congr fun i hi => ?_
    simp only [ZE.eval, NE.eval, bnI, List.getD_cons_succ, List.getD_cons_zero,
      List.cons_append, List.nil_append, hE.m, hE.s, hE.L, hE.bn _ hu _ (Nat.mod_lt _ hm) i hi, hL1]
  congr 1
  · simp only [eqT_eval hE, RE.eval, NE.eval, ZE.eval, hE.oFi, hE.nW, Nat.cast_one, Nat.cast_zero,
      List.nil_append, List.getD_cons_zero]
  · refine range_map_ofFn fun i => ?_
    simp only [eqT_eval hE, RE.eval, NE.eval, ZE.eval, List.getD_cons_zero, hE.L,
      hL1, Nat.cast_one, Nat.cast_zero]

/-- **The template of the decoder interprets to the decoder.** -/
theorem levX_eval : levX.eval E [] = (D.Lev pg o).map XE.e := by
  simp only [levX, XP.eval, wvX_eval hE, d0X_eval hE, rdsX_eval hE, finX_eval hE, DPar.Lev,
    List.map_append, List.append_assoc]

end LevEval

/-! ### The cost of the decoder -/

/-- The environment with the loop bounds of the decoder (`s` at `1`, `L`, `m` at `2`, `3`, `L m` at
`7`, the numbers of rows at table `2`) replaced by bounds. -/
def envB (E : Env) (s A : ℕ) : Env :=
  { E with
    en := fun i => if i = 1 then s else if i = 7 then A * A else if i = 2 ∨ i = 3 then A else E.en i
    tnB := fun t => if t = 2 then A else E.tnB t }

theorem levX_cdA : levX.cdA [] = (77, 6) := by decide

theorem levX_ob_envB (E : Env) (s A : ℕ) :
    levX.ob (envB E s A) [] = 339 + 613 * A + 263 * A * s + 680 * A ^ 2 + 479 * A ^ 2 * s + 919 * A ^ 3 +
      542 * A ^ 3 * s + 1361 * A ^ 4 + 398 * A ^ 4 * s + 1314 * A ^ 5 + 132 * A ^ 5 * s + 622 * A ^ 6 +
      102 * A ^ 7 + 112 * s := by
  simp only [levX, wvX, d0X, rdsX, roundX, bodyX, sX, zeroX, colsX, colX, colBX, isrX, geX, candX, npX,
    fsX, fdX, prX, rrX, ivX, nrX, srX, elX, nwX, lastX, apX, fnX, e2X, zX, hX, dX, finX, pdL, eqT, bitT,
    selT, dvT, mulT, addMulT, rtI, nMT, nXT, oPRAt, oRRAt, oIvAt, oNRAt, oSrAt, oElAt, oNwAt, oRoAt,
    oFdAt, pMT, ivA, nST, nColT, oClT, oTT, oFnT, oE2T, oZT, oHT, bnI, caI, cmI, sA, XP.ob, XT.ob, RE.ob,
    NE.ob, NE.vb, ZE.ob, List.getD_cons_zero, List.getD_cons_succ, List.nil_append, List.cons_append,
    envB]
  simp only [show (2 : ℕ) = 1 ↔ False by decide, show (3 : ℕ) = 1 ↔ False by decide,
    show (7 : ℕ) = 1 ↔ False by decide, show (2 : ℕ) = 7 ↔ False by decide,
    show (3 : ℕ) = 7 ↔ False by decide, ↓reduceIte, true_or, or_true]
  ring

/-- **The operations of the decoder**: at most `7876 (s + 1) A⁷` when `L, m` and the numbers of rows
are at most `A` and `L m ≤ A²`. -/
theorem levX_ob_le {E : Env} {A : ℕ} (hA : 1 ≤ A) (h2 : E.en 2 ≤ A) (h3 : E.en 3 ≤ A)
    (h7 : E.en 7 ≤ A * A) (hB : E.tnB 2 ≤ A) :
    levX.ob E [] ≤ 7876 * ((E.en 1 + 1) * A ^ 7) := by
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
  have h := XP.ob_mono hle Bnd.nil levX
  rw [levX_ob_envB] at h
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
  have e : 7876 * ((s + 1) * A ^ 7) = 7876 * (A ^ 7 * s) + 7876 * A ^ 7 := by ring
  rw [e]
  nlinarith [q1, q2, q3, q4, q5, q0, p0, p1, p2, p3, p4, p5, p6]

/-- **The cost of the counted decoder**, its numbers and tables at most `M` and `77 M⁶ < 2^Z`. -/
theorem levX_cost_le {E : Env} {M Z : ℕ} (hM : 1 ≤ M) (hE : EnvB E M) (hT : E.TabOK) (hZ : 1 ≤ Z)
    (h : 77 * M ^ 6 < 2 ^ Z) : (levX.evalC E 0 []).cost ≤ levX.ob E [] * cB Z :=
  XP.cost_le_of_cdA levX hM hE hT hZ (by positivity) (by rw [levX_cdA]; exact h)

end DecT

end GenS

end Refined

end LinearQuerySynthesis

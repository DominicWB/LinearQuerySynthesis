/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.GenPhase
import LinearQuerySynthesis.Refined.CholProg

set_option autoImplicit false

/-!
# Counted generation for the refined oracle: the fixed-point Cholesky solve

The template `GenS.CholT.cholX` of the program `CholC.prog d k f W` (the factor, the forward and the
back substitution). The lengths of the dot products are written `min (⌊p / bc⌋, d)` and
`min (⌊p' / 10 / k⌋, d)`, so that the bound on the operations of every entry is linear in `d`.

* `cholX_eval`: under `CholOK` the template emits `CholC.prog d k f W`.
* `cholX_cdA`, `cholX_ob_le`, `cholX_cost_le`: the cost.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace GenS

open Exec SLC SLC.WExp Gen RT XC

theorem dotE_eq (t : ℕ → WExp) : ∀ n, CholC.dotE t n = XC.sumF n t
  | 0 => rfl
  | n + 1 => by rw [CholC.dotE, XC.sumF, dotE_eq t n]

theorem sdivE_eq (W n p t x : ℕ) : CholC.sdivE W n p t x =
    if x = 0 then .e (.sar (.var n) (W - 1)) else if x = 1 then .e (.mul (.var n) (CholC.sgnE t))
    else if x = 2 then .div (t + 1) p else .e (.mul (.var (t + 2)) (CholC.sgnE t)) := by
  rcases x with _ | _ | _ | x <;> rfl

namespace CholT

/-! ### Positions -/

abbrev dN : NE := .prm 0
abbrev kN : NE := .prm 1
abbrev nInN : NE := .prm 3
abbrev bcN : NE := .prm 4
def grIN (i j : NE) : NE := .add (.mul i dN) j
def giIN (i j : NE) : NE := .add (.mul dN dN) (.add (.mul i dN) j)
def brIN (i c : NE) : NE := .add (.mul (.lit 2) (.mul dN dN)) (.add (.mul i kN) c)
def biIN (i c : NE) : NE := .add (.add (.mul (.lit 2) (.mul dN dN)) (.mul dN kN)) (.add (.mul i kN) c)
def xIN (j : NE) : NE := .add nInN (.mul j bcN)
def pIN (j : NE) : NE := .add (.add nInN (.mul j bcN)) (.lit 1)
def cIN (i j s : NE) : NE := .add (.add nInN (.mul j bcN)) (.add (.lit 2) (.add (.mul (.lit 10) i) s))
def yIN (i c s : NE) : NE :=
  .add (.add nInN (.mul dN bcN)) (.add (.mul (.lit 10) (.add (.mul i kN) c)) s)
def zIN (i c s : NE) : NE :=
  .add (.add (.add nInN (.mul dN bcN)) (.mul (.lit 10) (.mul dN kN)))
    (.add (.mul (.lit 10) (.add (.mul (.sub (.sub dN (.lit 1)) i) kN) c)) s)
def lrVN (i m : NE) : NE := cIN i m (.lit 5)
def liVN (i m : NE) : NE := cIN i m (.lit 9)
def yrVN (i c : NE) : NE := yIN i c (.lit 5)
def yiVN (i c : NE) : NE := yIN i c (.lit 9)
def xrVN (i c : NE) : NE := zIN i c (.lit 5)
def xiVN (i c : NE) : NE := zIN i c (.lit 9)

/-! ### Entries (the position `p` at depth `0`, the dot products at depth `1`) -/

def ppT (a b : NE) : RE := .mul (.var a) (.var b)
def sgnT (t : NE) : RE := .add (.mul (.cst (SelT.zc 2)) (.var t)) (.cst (SelT.zc 1))

/-- The four slots of a signed division. -/
def sdivT (n p t x : NE) : XT :=
  .ite .eq x (.lit 0) (.e (.sar (.var n) (.prm 2))) <|
  .ite .eq x (.lit 1) (.e (.mul (.var n) (sgnT t))) <|
  .ite .eq x (.lit 2) (.div (.add t (.lit 1)) p) <|
  .e (.mul (.var (.add t (.lit 2))) (sgnT t))

/-- The argument of pivot `j` (dot products of length `jc`). -/
def xNT (j jc : NE) : XT :=
  .e (.sub (.var (grIN j j)) (.sumF jc (.add (ppT (lrVN j (.lv 1)) (lrVN j (.lv 1)))
    (ppT (liVN j (.lv 1)) (liVN j (.lv 1))))))

/-- Slot `s` of row `i` in column `j`. -/
def rowT (i j jc s : NE) : XT :=
  .ite .eq s (.lit 0) (.ite .lt j i (.e (.sub (.var (grIN i j)) (.sumF jc
      (.add (ppT (lrVN i (.lv 1)) (lrVN j (.lv 1))) (ppT (liVN i (.lv 1)) (liVN j (.lv 1)))))))
    (.e (.cst (SelT.zc 0)))) <|
  .ite .eq s (.lit 1) (.ite .lt j i (.e (.sub (.var (giIN i j)) (.sumF jc
      (.sub (ppT (liVN i (.lv 1)) (lrVN j (.lv 1))) (ppT (lrVN i (.lv 1)) (liVN j (.lv 1)))))))
    (.e (.cst (SelT.zc 0)))) <|
  .ite .lt s (.lit 6) (sdivT (cIN i j (.lit 0)) (pIN j) (cIN i j (.lit 2)) (.sub s (.lit 2))) <|
  sdivT (cIN i j (.lit 1)) (pIN j) (cIN i j (.lit 6)) (.sub s (.lit 6))

/-- Entry `q` of column `j` of the factor. -/
def cholT (j jc q : NE) : XT :=
  .ite .eq q (.lit 0) (xNT j jc) <|
  .ite .eq q (.lit 1) (.sqrt (xIN j)) <|
  rowT (.div (.sub q (.lit 2)) (.lit 10)) j jc (.mod (.sub q (.lit 2)) (.lit 10))

/-- Slot `s` of `(i, c)` in the forward substitution. -/
def fwdT (i ic c s : NE) : XT :=
  .ite .eq s (.lit 0) (.e (.sub (.var (brIN i c)) (.sumF ic
    (.sub (ppT (lrVN i (.lv 1)) (yrVN (.lv 1) c)) (ppT (liVN i (.lv 1)) (yiVN (.lv 1) c)))))) <|
  .ite .eq s (.lit 1) (.e (.sub (.var (biIN i c)) (.sumF ic
    (.add (ppT (lrVN i (.lv 1)) (yiVN (.lv 1) c)) (ppT (liVN i (.lv 1)) (yrVN (.lv 1) c)))))) <|
  .ite .lt s (.lit 6) (sdivT (yIN i c (.lit 0)) (pIN i) (yIN i c (.lit 2)) (.sub s (.lit 2))) <|
  sdivT (yIN i c (.lit 1)) (pIN i) (yIN i c (.lit 6)) (.sub s (.lit 6))

/-- Slot `s` of `(i, c)` in the back substitution. -/
def bwdT (i c s : NE) : XT :=
  let r : NE := .add (.add i (.lit 1)) (.lv 1)
  .ite .eq s (.lit 0) (.e (.sub (.mul (.var (yrVN i c)) (.cst (.prm 0)))
    (.sumF (.sub (.sub dN (.lit 1)) i) (.add (ppT (lrVN r i) (xrVN r c)) (ppT (liVN r i) (xiVN r c)))))) <|
  .ite .eq s (.lit 1) (.e (.sub (.mul (.var (yiVN i c)) (.cst (.prm 0)))
    (.sumF (.sub (.sub dN (.lit 1)) i) (.sub (ppT (lrVN r i) (xiVN r c)) (ppT (liVN r i) (xrVN r c)))))) <|
  .ite .lt s (.lit 6) (sdivT (zIN i c (.lit 0)) (pIN i) (zIN i c (.lit 2)) (.sub s (.lit 2))) <|
  sdivT (zIN i c (.lit 1)) (pIN i) (zIN i c (.lit 6)) (.sub s (.lit 6))

/-- The entry at position `p`. -/
def entryT : XT :=
  let p : NE := .lv 0
  let p1 : NE := .sub p (.mul dN bcN)
  let p2 : NE := .sub (.sub p (.mul dN bcN)) (.mul (.lit 10) (.mul dN kN))
  .ite .lt p (.mul dN bcN) (cholT (.div p bcN) (.min (.div p bcN) dN) (.mod p bcN)) <|
  .ite .lt p (.add (.mul dN bcN) (.mul (.lit 10) (.mul dN kN)))
    (fwdT (.div (.div p1 (.lit 10)) kN) (.min (.div (.div p1 (.lit 10)) kN) dN)
      (.mod (.div p1 (.lit 10)) kN) (.mod p1 (.lit 10))) <|
  bwdT (.sub (.sub dN (.lit 1)) (.div (.div p2 (.lit 10)) kN)) (.mod (.div p2 (.lit 10)) kN)
    (.mod p2 (.lit 10))

/-- **The template of the Cholesky solve.** -/
def cholX : XP := .ofFn (.add (.mul dN bcN) (.mul (.lit 20) (.mul dN kN))) entryT

/-- **The environment fits the Cholesky solve.** -/
structure CholOK (d k f W : ℕ) (E : Env) : Prop where
  hd : E.en 0 = d
  hk : E.en 1 = k
  hw1 : E.en 2 = W - 1
  hnIn : E.en 3 = CholC.nIn d k
  hbc : E.en 4 = CholC.bc d
  hz0 : E.ez 0 = 2 ^ f

section Eval

variable {d k f W : ℕ} {E : Env} (hE : CholOK d k f W E)
include hE

theorem entryT_eval {p : ℕ} (hp : p < CholC.nEnt d k) :
    entryT.eval E [p] = CholC.entryAt d k f W p := by
  have hbc : 0 < CholC.bc d := by unfold CholC.bc; omega
  simp only [CholC.entryAt]
  by_cases h1 : p < d * CholC.bc d
  · have hj : min (p / CholC.bc d) d = p / CholC.bc d :=
      Nat.min_eq_left (Nat.le_of_lt ((Nat.div_lt_iff_lt_mul hbc).2 h1))
    simp only [ite_eq_left h1, CholC.cholE, CholC.xNE, CholC.rowE, sdivE_eq, dotE_eq, CholC.lrV, CholC.liV,
      CholC.cI, CholC.pI, CholC.xI, CholC.grI, CholC.giI, CholC.pp, CholC.sgnE]
    simp only [entryT, cholT, xNT, rowT, sdivT, ppT, sgnT, lrVN, liVN, cIN, pIN, xIN, grIN, giIN,
      XT.eval, RE.eval, NE.eval, ZE.eval, Cmp.sel_lt, Cmp.sel_eq, List.getD_cons_zero,
      List.getD_cons_succ, List.cons_append, List.nil_append, hE.hd, hE.hk, hE.hw1, hE.hnIn, hE.hbc,
      ite_eq_left h1, hj, SelT.zc, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero]
  · by_cases h2 : p < d * CholC.bc d + 10 * (d * k)
    · have hi : min ((p - d * CholC.bc d) / 10 / k) d = (p - d * CholC.bc d) / 10 / k := by
        have hk : 0 < k := by
          rcases Nat.eq_zero_or_pos k with h | h
          · subst h; omega
          · exact h
        refine Nat.min_eq_left (Nat.le_of_lt ((Nat.div_lt_iff_lt_mul hk).2
          ((Nat.div_lt_iff_lt_mul (by norm_num)).2 ?_)))
        rw [show d * k * 10 = 10 * (d * k) by ring]
        omega
      simp only [ite_eq_right h1, ite_eq_left h2, CholC.fwdE, sdivE_eq, dotE_eq, CholC.lrV, CholC.liV, CholC.yrV,
        CholC.yiV, CholC.cI, CholC.yI, CholC.pI, CholC.brI, CholC.biI, CholC.pp, CholC.sgnE]
      simp only [entryT, fwdT, sdivT, ppT, sgnT, lrVN, liVN, yrVN, yiVN, cIN, yIN, pIN, brIN, biIN,
        XT.eval, RE.eval, NE.eval, ZE.eval, Cmp.sel_lt, Cmp.sel_eq, List.getD_cons_zero,
        List.getD_cons_succ, List.cons_append, List.nil_append, hE.hd, hE.hk, hE.hw1, hE.hnIn,
        hE.hbc, ite_eq_right h1, ite_eq_left h2, hi, SelT.zc, Nat.cast_ofNat, Nat.cast_one]
    · simp only [ite_eq_right h1, ite_eq_right h2, CholC.bwdE, sdivE_eq, dotE_eq, CholC.lrV, CholC.liV, CholC.xrV,
        CholC.xiV, CholC.yrV, CholC.yiV, CholC.cI, CholC.zI, CholC.yI, CholC.pI, CholC.pp, CholC.sgnE]
      simp only [entryT, bwdT, sdivT, ppT, sgnT, lrVN, liVN, xrVN, xiVN, yrVN, yiVN, cIN, zIN, yIN, pIN,
        XT.eval, RE.eval, NE.eval, ZE.eval, Cmp.sel_lt, Cmp.sel_eq, List.getD_cons_zero,
        List.getD_cons_succ, List.cons_append, List.nil_append, hE.hd, hE.hk, hE.hw1, hE.hnIn,
        hE.hbc, hE.hz0, ite_eq_right h1, ite_eq_right h2, SelT.zc, Nat.cast_ofNat, Nat.cast_one]

/-- **The template emits the Cholesky solve.** -/
theorem cholX_eval : cholX.eval E [] = CholC.prog d k f W := by
  simp only [cholX, XP.eval, NE.eval, List.nil_append, hE.hd, hE.hk, hE.hbc]
  refine range_map_eq_ofFn fun p => ?_
  exact entryT_eval hE p.2

end Eval

/-! ### The environment and the cost -/

/-- The numbers of the Cholesky solve. -/
def prmChol (d k W : ℕ) : List ℕ := [d, k, W - 1, CholC.nIn d k, CholC.bc d]

/-- The integer numbers of the Cholesky solve. -/
def zprmChol (f : ℕ) : List ℤ := [2 ^ f]

theorem cholOK_envLZ (d k f W : ℕ) (tz : ℕ → ℕ → ℤ) :
    CholOK d k f W (envLZ (prmChol d k W) (zprmChol f) tz) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **The counted Cholesky solve**, shifted by `c`. -/
theorem cholX_evalC_val (d k f W c : ℕ) (tz : ℕ → ℕ → ℤ) :
    (cholX.evalC (envLZ (prmChol d k W) (zprmChol f) tz) c []).val =
      (CholC.prog d k f W).map (XE.shift c) := by
  rw [XP.evalC_val, cholX_eval (cholOK_envLZ d k f W tz)]

theorem cholX_cdA : cholX.cdA [] = (431, 3) := by decide

theorem cholX_ob (E : Env) : cholX.ob E [] = 4 + 1052 * (E.en 0 * E.en 4) +
    201 * (E.en 0 * E.en 4 * min (E.en 0 * E.en 4 + E.en 0 * E.en 1 * 20) (E.en 0)) +
    21040 * (E.en 0 * E.en 1) +
    4020 * (E.en 0 * E.en 1 * min (E.en 0 * E.en 4 + E.en 0 * E.en 1 * 20) (E.en 0)) +
    234 * (E.en 0 ^ 2 * E.en 4) + 4680 * (E.en 0 ^ 2 * E.en 1) := by
  simp only [cholX, entryT, cholT, xNT, rowT, fwdT, bwdT, sdivT, ppT, sgnT, grIN, giIN, brIN, biIN, xIN,
    pIN, cIN, yIN, zIN, lrVN, liVN, yrVN, yiVN, xrVN, xiVN, SelT.zc, XP.ob, XT.ob, RE.ob, NE.ob, NE.vb,
    ZE.ob, List.getD_cons_zero, List.nil_append]
  ring_nf

/-- **The operations of the Cholesky solve**: at most `30000 (d + 1)² (bc + k + 1)`. -/
theorem cholX_ob_le (E : Env) : cholX.ob E [] ≤ 30000 * ((E.en 0 + 1) ^ 2 * (E.en 4 + E.en 1 + 1)) := by
  rw [cholX_ob]
  have hx := min_le_right (E.en 0 * E.en 4 + E.en 0 * E.en 1 * 20) (E.en 0)
  generalize min (E.en 0 * E.en 4 + E.en 0 * E.en 1 * 20) (E.en 0) = x at hx ⊢
  generalize E.en 0 = d at hx ⊢
  generalize E.en 1 = k
  generalize E.en 4 = b
  have h1 : d * b * x ≤ d * b * d := Nat.mul_le_mul_left _ hx
  have h2 : d * k * x ≤ d * k * d := Nat.mul_le_mul_left _ hx
  nlinarith [h1, h2, Nat.zero_le (d * b), Nat.zero_le (d * k), Nat.zero_le (d ^ 2 * b),
    Nat.zero_le (d ^ 2 * k), Nat.zero_le (d ^ 2), Nat.zero_le d, Nat.zero_le b, Nat.zero_le k]

/-- **The cost of the counted Cholesky solve**, the numbers at most `M` and `431 M³ < 2^Z`. -/
theorem cholX_cost_le {E : Env} {M Z c : ℕ} (hM : 1 ≤ M) (hE : EnvB E M) (hT : E.TabOK) (hZ : 1 ≤ Z)
    (hc : c < 2 ^ Z) (h : 431 * M ^ 3 < 2 ^ Z) :
    (cholX.evalC E c []).cost ≤ 30000 * ((E.en 0 + 1) ^ 2 * (E.en 4 + E.en 1 + 1)) * cB Z :=
  (XP.cost_le_of_cdA cholX hM hE hT hZ hc (by rw [cholX_cdA]; exact h)).trans
    (Nat.mul_le_mul_right _ (cholX_ob_le E))

end CholT

end GenS

end Refined

end LinearQuerySynthesis

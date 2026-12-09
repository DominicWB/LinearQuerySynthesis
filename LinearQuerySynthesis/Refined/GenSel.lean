/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.GenColS
import LinearQuerySynthesis.Refined.SelProg

set_option autoImplicit false

/-!
# Counted generation for the refined oracle: the one-pass selection

The template `GenS.SelT.selX` of the program `SelC.selProg k s e bs b W B` of one level: the
selection copy, the initial stored inverse, the steps of the one-pass scan (for each step its `4s`
sums, its six scalars and its `8s²` pair entries, so that a pair entry is charged only its own
operations), the counts, the indicators of the permutation and the permuted matrix.

* `selX_eval`: under `SelOK` (the numbers `k, s, e, W - 1, B`, the offsets of the blocks and the
  powers of two of the constants), the template emits `SelC.selProg k s e bs b W B`;
  `selX_evalC_val`: with the environment `envLZ (prmSel …) (zprmSel …)`, the counted evaluation
  emits that program shifted by any offset.
* `selX_cdA`, `selX_ob_le`, `selX_cost_le`: at most `11285 (k + s + 1)³ · cB Z` when the numbers of
  the environment are at most `M` and `148 M³ < 2^Z`.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace GenS

open Exec SLC SLC.WExp Gen RT XC

theorem childSumE_eq (t : ℕ → WExp) : ∀ n, ChildC.sumE t n = XC.sumF n t
  | 0 => rfl
  | n + 1 => by rw [ChildC.sumE, XC.sumF, childSumE_eq t n]

theorem ofFn_mul_flatten {α : Type} (m n : ℕ) (f : ℕ → α) :
    List.ofFn (fun p : Fin (m * n) => f p) =
      ((List.range m).map fun u => (List.range n).map fun q => f (u * n + q)).flatten := by
  rw [ofFn_eq_range]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, List.range_add, List.map_append, ih, List.range_succ, List.map_append,
      List.flatten_append, List.map_map]
    simp [Function.comp_def]

theorem map_range_add3 {α : Type} (a b c : ℕ) (g : ℕ → α) :
    (List.range (a + b + c)).map g = (List.range a).map g ++
      ((List.range b).map (fun q => g (a + q)) ++ (List.range c).map (fun q => g (a + b + q))) := by
  rw [List.range_add, List.range_add, List.map_append, List.map_append, List.map_map, List.map_map,
    List.append_assoc]
  rfl

namespace SelT

/-! ### Positions -/

abbrev kN : NE := .prm 0
abbrev sN : NE := .prm 1
def ksN : NE := .add kN sN
def vrIN (x y : NE) : NE := .add (.mul x ksN) y
def viIN (x y : NE) : NE := .add (.mul ksN ksN) (.add (.mul x ksN) y)
def yrIN (u j : NE) : NE := .add (.prm 6) (.add (.mul u sN) j)
def yiIN (u j : NE) : NE := .add (.add (.prm 6) (.mul ksN sN)) (.add (.mul u sN) j)
def r0rIN (a j : NE) : NE := .add (.prm 7) (.add (.mul a sN) j)
def r0iIN (a j : NE) : NE := .add (.add (.prm 7) (.mul sN sN)) (.add (.mul a sN) j)
def stBN (u : NE) : NE := .add (.prm 8) (.mul u (.prm 9))
def vIN (u a : NE) : NE := .add (stBN u) a
def wIN (u a : NE) : NE := .add (.add (stBN u) sN) a
def prIN (u a : NE) : NE := .add (.add (stBN u) (.mul (.lit 2) sN)) a
def piIN (u a : NE) : NE := .add (.add (stBN u) (.mul (.lit 3) sN)) a
def slN (u : NE) (c : ℕ) : NE := .add (.add (stBN u) (.mul (.lit 4) sN)) (.lit c)
def lIN (u : NE) : NE := .add (stBN u) (.mul (.lit 4) sN)
def pairIN (u a j : NE) (t : NE) : NE :=
  .add (.add (.add (stBN u) (.mul (.lit 4) sN)) (.lit 6)) (.add (.mul (.lit 8) (.add (.mul a sN) j)) t)
def rrIN (u a j : NE) : NE := .ite .eq u (.lit 0) (r0rIN a j) (pairIN (.sub u (.lit 1)) a j (.lit 6))
def riIN (u a j : NE) : NE := .ite .eq u (.lit 0) (r0iIN a j) (pairIN (.sub u (.lit 1)) a j (.lit 7))
def cIN (u : NE) (c : ℕ) : NE := .add (.add (.prm 10) (.mul (.lit 5) u)) (.lit c)
def cI0N (u : NE) : NE := .add (.prm 10) (.mul (.lit 5) u)
def indIN (p u : NE) : NE := .add (.prm 11) (.add (.mul p ksN) u)

/-! ### Entries -/

abbrev zc (k : ℕ) : ZE := .ofN (.lit k)

def yT (src : NE) : RE := .mul (.cst (zc 7)) (.sar (.mul (.var src) (.cst (.prm 0))) (.prm 2))

/-- The selection copy (loop variable `p` at depth `0`). -/
def yX : XP := .ofFn (.mul (.lit 2) (.mul ksN sN)) (.e (.ite .lt (.lv 0) (.mul ksN sN)
  (yT (vrIN (.div (.lv 0) sN) (.add kN (.mod (.lv 0) sN))))
  (yT (viIN (.div (.sub (.lv 0) (.mul ksN sN)) sN) (.add kN (.mod (.sub (.lv 0) (.mul ksN sN)) sN))))))

/-- The initial stored inverse. -/
def r0X : XP := .ofFn (.mul (.lit 2) (.mul sN sN)) (.e (.ite .lt (.lv 0) (.mul sN sN)
  (.ite .eq (.div (.lv 0) sN) (.mod (.lv 0) sN) (.cst (.prm 1)) (.cst (zc 0))) (.cst (zc 0))))

/-- The entries of pair `(a, j)` of step `u` at slot `t`. -/
def pairT (u a j t : NE) : XT :=
  let mn := NE.min a j
  let mx := NE.sub (.add a j) (.min a j)
  .ite .eq t (.lit 0)
    (.e (.add (.mul (.var (vIN u mn)) (.var (vIN u mx))) (.mul (.var (wIN u mn)) (.var (wIN u mx))))) <|
  .ite .eq t (.lit 1)
    (.e (.sub (.mul (.var (wIN u mn)) (.var (vIN u mx))) (.mul (.var (vIN u mn)) (.var (wIN u mx))))) <|
  .ite .eq t (.lit 2)
    (.e (.sub (.mul (.cst (.ofN (.prm 5))) (.var (slN u 5)))
      (.mul (.var (slN u 4)) (.var (pairIN u a j (.lit 0)))))) <|
  .ite .eq t (.lit 3) (.div (pairIN u a j (.lit 2)) (slN u 5)) <|
  .ite .eq t (.lit 4)
    (.e (.sub (.mul (.cst (.ofN (.prm 5))) (.var (slN u 5)))
      (.mul (.var (slN u 4)) (.var (pairIN u a j (.lit 1)))))) <|
  .ite .eq t (.lit 5) (.div (pairIN u a j (.lit 4)) (slN u 5)) <|
  .ite .eq t (.lit 6)
    (.ite .lt a j (.e (.sub (.add (.var (rrIN u a j)) (.var (pairIN u a j (.lit 3)))) (.cst (.ofN (.prm 5)))))
      (.ite .lt j a (.e (.sub (.add (.var (rrIN u j a)) (.var (pairIN u a j (.lit 3)))) (.cst (.ofN (.prm 5)))))
        (.e (.sub (.add (.var (rrIN u a a)) (.var (pairIN u a j (.lit 3))))
          (.cst (.ofN (.add (.prm 5) (.mul (.lit 2) sN)))))))) <|
  .ite .lt a j (.e (.sub (.add (.var (riIN u a j)) (.var (pairIN u a j (.lit 5)))) (.cst (.ofN (.prm 5)))))
    (.ite .lt j a (.e (.sub (.cst (.ofN (.prm 5))) (.add (.var (riIN u j a)) (.var (pairIN u a j (.lit 5))))))
      (.e (.cst (zc 0))))

/-- The `4s` sums of step `u` (loop variable at depth `0`), slot `q` at depth `1`, the sums at
depth `2`. -/
def sumSlotT : XT :=
  let u := NE.lv 0
  let q := NE.lv 1
  let j := NE.lv 2
  .ite .lt q sN (.e (.sumF sN (.add (.mul (.var (rrIN u q j)) (.var (yrIN u j)))
    (.mul (.var (riIN u q j)) (.var (yiIN u j)))))) <|
  .ite .lt q (.mul (.lit 2) sN) (.e (.sumF sN (.sub (.mul (.var (riIN u (.sub q sN) j)) (.var (yrIN u j)))
    (.mul (.var (rrIN u (.sub q sN) j)) (.var (yiIN u j)))))) <|
  .ite .lt q (.mul (.lit 3) sN) (.e (.sumF sN (.sub (.mul (.var (yrIN u j))
      (.var (rrIN u j (.sub q (.mul (.lit 2) sN)))))
    (.mul (.var (yiIN u j)) (.var (riIN u j (.sub q (.mul (.lit 2) sN)))))))) <|
  .e (.sumF sN (.add (.mul (.var (yrIN u j)) (.var (riIN u j (.sub q (.mul (.lit 3) sN)))))
    (.mul (.var (yiIN u j)) (.var (rrIN u j (.sub q (.mul (.lit 3) sN)))))))

/-- The six scalar slots `4s + q` of step `u`. -/
def scalSlotT : XT :=
  let u := NE.lv 0
  let q := NE.lv 1
  let a := NE.lv 2
  .ite .eq q (.lit 0) (.e (.sumF sN (.add (.mul (.var (prIN u a)) (.var (yrIN u a)))
    (.mul (.var (piIN u a)) (.var (yiIN u a)))))) <|
  .ite .eq q (.lit 1) (.e (.sumF sN (.sub (.mul (.var (prIN u a)) (.var (vIN u a)))
    (.mul (.var (piIN u a)) (.var (wIN u a)))))) <|
  .ite .eq q (.lit 2) (.e (.sub (.sub (.cst (.prm 2))
    (.mul (.cst (.prm 3)) (.var (lIN u)))) (.var (slN u 1)))) <|
  .ite .eq q (.lit 3) (.e (.add (.cst (zc 1)) (.sar (.var (slN u 2)) (.prm 4)))) <|
  .ite .eq q (.lit 4) (.e (.sub (.cst (zc 1)) (.mul (.cst (zc 16)) (.var (slN u 3))))) <|
  .e (.add (.cst (.prm 4)) (.mul (.var (slN u 4)) (.var (lIN u))))

/-- The `8s²` pair slots `4s + 6 + q` of step `u`. -/
def pairSlotT : XT :=
  pairT (.lv 0) (.div (.div (.lv 1) (.lit 8)) sN) (.mod (.div (.lv 1) (.lit 8)) sN) (.mod (.lv 1) (.lit 8))

/-- The steps of the scan: for each step its sums, its scalars and its pairs. -/
def stepX : XP := .loop ksN (.app (.ofFn (.mul (.lit 4) sN) sumSlotT)
  (.app (.ofFn (.lit 6) scalSlotT) (.ofFn (.mul (.lit 8) (.mul sN sN)) pairSlotT)))

/-- The counts (loop variable `p` at depth `0`). -/
def cntX : XP :=
  let u := NE.div (.lv 0) (.lit 5)
  let t := NE.mod (.lv 0) (.lit 5)
  .ofFn (.mul (.lit 5) ksN) (.e <|
    .ite .eq t (.lit 0) (.ite .eq u (.lit 0) (.cst (zc 0))
      (.add (.var (cI0N (.sub u (.lit 1)))) (.var (slN (.sub u (.lit 1)) 3)))) <|
    .ite .eq t (.lit 1) (.sub (.cst (zc 0)) (.sar (.sub (.var (cI0N u)) (.cst (.ofN sN))) (.prm 4))) <|
    .ite .eq t (.lit 2) (.mul (.var (slN u 3)) (.var (cIN u 1))) <|
    .ite .eq t (.lit 3) (.ite .eq u (.lit 0) (.cst (zc 0))
      (.add (.var (cIN (.sub u (.lit 1)) 3)) (.var (cIN (.sub u (.lit 1)) 2)))) <|
    .add (.mul (.var (cIN u 2)) (.add (.cst (.ofN kN)) (.var (cIN u 3))))
      (.mul (.sub (.cst (zc 1)) (.var (cIN u 2))) (.sub (.cst (.ofN u)) (.var (cIN u 3)))))

/-- The indicators of the permutation (loop variable `q` at depth `0`). -/
def indX : XP :=
  let pq := NE.div (.lv 0) ksN
  let uq := NE.mod (.lv 0) ksN
  .ofFn (.mul ksN ksN) (.e (.add (.add (.cst (zc 1)) (.sar (.sub (.var (cIN uq 4)) (.cst (.ofN pq))) (.prm 4)))
    (.sar (.sub (.cst (.ofN pq)) (.var (cIN uq 4))) (.prm 4))))

/-- The permuted matrix (loop variable `q` at depth `0`, the sums at depth `1`). -/
def outX : XP :=
  let q' := NE.sub (.lv 0) (.mul ksN ksN)
  .ofFn (.mul (.lit 2) (.mul ksN ksN)) (.e (.ite .lt (.lv 0) (.mul ksN ksN)
    (.sumF ksN (.mul (.var (indIN (.div (.lv 0) ksN) (.lv 1))) (.var (vrIN (.lv 1) (.mod (.lv 0) ksN)))))
    (.sumF ksN (.mul (.var (indIN (.div q' ksN) (.lv 1))) (.var (viIN (.lv 1) (.mod q' ksN)))))))

/-- **The template of the selection program.** -/
def selX : XP := .app yX (.app r0X (.app stepX (.app cntX (.app indX outX))))

/-- **The environment fits the selection program** `SelC.selProg k s e bs b W B`. -/
structure SelOK (k s e bs b W B : ℕ) (E : Env) : Prop where
  hk : E.en 0 = k
  hs : E.en 1 = s
  he : E.en 2 = e
  hw1 : E.en 4 = W - 1
  hB : E.en 5 = B
  hoY : E.en 6 = SelC.oY k s
  hoR0 : E.en 7 = SelC.oR0 k s
  hoS : E.en 8 = SelC.oS k s
  hSS : E.en 9 = SelC.SS s
  hoC : E.en 10 = SelC.oC k s
  hoI : E.en 11 = SelC.oI k s
  hz0 : E.ez 0 = 2 ^ bs
  hz1 : E.ez 1 = 16 * 2 ^ b
  hz2 : E.ez 2 = 2 ^ (2 * b + 2 * (bs + 3) + 7)
  hz3 : E.ez 3 = 2 ^ (b + 8)
  hz4 : E.ez 4 = 16 * 2 ^ (b + 2 * (bs + 3))

section Eval

variable {k s e bs b W B : ℕ} {E : Env} (hE : SelOK k s e bs b W B E)
include hE

theorem yX_eval : yX.eval E [] =
    List.ofFn (fun p : Fin (2 * ((k + s) * s)) => SelC.yEnt k s e bs p) := by
  simp only [yX, yT, XP.eval, XT.eval, RE.eval, NE.eval, ZE.eval, ksN, vrIN, viIN, Cmp.sel_lt,
    List.getD_cons_zero, List.nil_append, hE.hk, hE.hs, hE.he, hE.hz0, Nat.cast_ofNat]
  rw [ofFn_eq_range]
  refine List.map_congr_left fun p _ => ?_
  unfold SelC.yEnt SelC.yE ChildC.vrI ChildC.viI
  split_ifs <;> rfl

theorem r0X_eval : r0X.eval E [] = List.ofFn (fun p : Fin (2 * (s * s)) => SelC.r0Ent s b p) := by
  simp only [r0X, XP.eval, XT.eval, RE.eval, NE.eval, ZE.eval, Cmp.sel_lt, Cmp.sel_eq,
    List.getD_cons_zero, List.nil_append, hE.hs, hE.hz1, Nat.cast_zero]
  rw [ofFn_eq_range]
  refine List.map_congr_left fun p _ => ?_
  unfold SelC.r0Ent
  split_ifs <;> rfl

omit hE in
theorem stepEnt_at {u q : ℕ} (hq : q < SelC.SS s) :
    SelC.stepEnt k s bs b W B (u * SelC.SS s + q) = SelC.slotE k s bs b W B u q := by
  have hS : 0 < SelC.SS s := by unfold SelC.SS; omega
  unfold SelC.stepEnt
  rw [show (u * SelC.SS s + q) / SelC.SS s = u by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hS, Nat.div_eq_of_lt hq, Nat.zero_add],
    show (u * SelC.SS s + q) % SelC.SS s = q by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hq]]

omit hE in
theorem slotE_pair (u q : ℕ) : SelC.slotE k s bs b W B u (4 * s + 6 + q) =
    SelC.pairE k s B u (q / 8 / s) (q / 8 % s) (q % 8) := by
  unfold SelC.slotE
  split_ifs <;> first | (exfalso; omega) | simp only [Nat.add_sub_cancel_left]

theorem sumSlotT_eval {u q : ℕ} (hq : q < 4 * s) :
    sumSlotT.eval E [u, q] = SelC.slotE k s bs b W B u q := by
  simp only [SelC.slotE, childSumE_eq, SelC.rrI, SelC.riI, SelC.r0rI, SelC.r0iI, SelC.pairI, SelC.stB,
    SelC.yrI, SelC.yiI]
  simp only [sumSlotT, XT.eval, RE.eval, NE.eval, Cmp.sel_lt, Cmp.sel_eq, ksN, yrIN, yiIN, r0rIN, r0iIN,
    stBN, pairIN, rrIN, riIN, List.getD_cons_zero, List.getD_cons_succ, List.cons_append,
    List.nil_append, hE.hk, hE.hs, hE.hoY, hE.hoR0, hE.hoS, hE.hSS]
  split_ifs <;> rfl

theorem scalSlotT_eval {u q : ℕ} (hq : q < 6) :
    scalSlotT.eval E [u, q] = SelC.slotE k s bs b W B u (4 * s + q) := by
  rw [SelC.slotE, ite_eq_right (show ¬ (4 * s + q < s) by omega), ite_eq_right (show ¬ (4 * s + q < 2 * s) by omega),
    ite_eq_right (show ¬ (4 * s + q < 3 * s) by omega), ite_eq_right (show ¬ (4 * s + q < 4 * s) by omega)]
  simp only [show (4 * s + q = 4 * s) ↔ q = 0 by omega, show (4 * s + q = 4 * s + 1) ↔ q = 1 by omega,
    show (4 * s + q = 4 * s + 2) ↔ q = 2 by omega, show (4 * s + q = 4 * s + 3) ↔ q = 3 by omega,
    show (4 * s + q = 4 * s + 4) ↔ q = 4 by omega, show (4 * s + q = 4 * s + 5) ↔ q = 5 by omega]
  simp only [childSumE_eq, SelC.stB, SelC.vI, SelC.wI, SelC.prI, SelC.piI, SelC.lI, SelC.qI, SelC.xaI,
    SelC.accI, SelC.sgI, SelC.yrI, SelC.yiI]
  simp only [scalSlotT, XT.eval, RE.eval, NE.eval, ZE.eval, Cmp.sel_eq, ksN, yrIN, yiIN, stBN, vIN,
    wIN, prIN, piIN, slN, lIN, List.getD_cons_zero, List.getD_cons_succ, List.cons_append,
    List.nil_append, hE.hk, hE.hs, hE.hw1, hE.hoY, hE.hoS, hE.hSS, hE.hz2, hE.hz3, hE.hz4,
    Nat.cast_ofNat, Nat.cast_one]
  split_ifs <;> first | rfl | (exfalso; omega)

theorem pairSlotT_eval (u q : ℕ) :
    pairSlotT.eval E [u, q] = SelC.slotE k s bs b W B u (4 * s + 6 + q) := by
  have hmax : ∀ a j : ℕ, max a j = a + j - min a j := fun a j => by omega
  rw [slotE_pair]
  simp only [SelC.pairE, hmax, SelC.rrI, SelC.riI, SelC.r0rI, SelC.r0iI, SelC.pairI, SelC.stB,
    SelC.vI, SelC.wI, SelC.sgI, SelC.dI]
  simp only [pairSlotT, pairT, XT.eval, RE.eval, NE.eval, ZE.eval, Cmp.sel_lt, Cmp.sel_eq, r0rIN,
    r0iIN, stBN, vIN, wIN, slN, pairIN, rrIN, riIN, List.getD_cons_zero, List.getD_cons_succ,
    hE.hs, hE.hB, hE.hoR0, hE.hoS, hE.hSS, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_zero]

theorem stepX_eval : stepX.eval E [] =
    List.ofFn (fun p : Fin ((k + s) * SelC.SS s) => SelC.stepEnt k s bs b W B p) := by
  rw [ofFn_mul_flatten]
  simp only [stepX, XP.eval, NE.eval, ksN, hE.hk, hE.hs, List.nil_append, List.cons_append]
  congr 1
  refine List.map_congr_left fun u _ => ?_
  rw [show SelC.SS s = 4 * s + 6 + 8 * (s * s) from rfl, map_range_add3]
  congr 1
  · refine List.map_congr_left fun q hq => ?_
    rw [sumSlotT_eval hE (List.mem_range.1 hq), ← stepEnt_at (by rw [List.mem_range] at hq; unfold SelC.SS; omega)]
    rfl
  congr 1
  · refine List.map_congr_left fun q hq => ?_
    rw [scalSlotT_eval hE (List.mem_range.1 hq), ← stepEnt_at (by rw [List.mem_range] at hq; unfold SelC.SS; omega)]
    rfl
  · refine List.map_congr_left fun q hq => ?_
    rw [pairSlotT_eval hE, ← stepEnt_at (by rw [List.mem_range] at hq; unfold SelC.SS; omega)]
    rfl

theorem cntX_eval : cntX.eval E [] = List.ofFn (fun p : Fin (5 * (k + s)) => SelC.cntEnt k s W p) := by
  simp only [cntX, XP.eval, XT.eval, RE.eval, NE.eval, ZE.eval, Cmp.sel_eq, ksN, cIN, cI0N, slN, stBN,
    List.getD_cons_zero, List.nil_append, hE.hk, hE.hs, hE.hw1, hE.hoS, hE.hSS, hE.hoC, Nat.cast_zero,
    Nat.cast_one]
  rw [ofFn_eq_range]
  refine List.map_congr_left fun p _ => ?_
  simp only [SelC.cntEnt, SelC.cntE, SelC.cI, SelC.ltI, SelC.selI, SelC.sI, SelC.accI,
    SelC.stB]
  split_ifs <;> rfl

theorem indX_eval : indX.eval E [] =
    List.ofFn (fun p : Fin ((k + s) * (k + s)) => SelC.indEnt k s W p) := by
  simp only [indX, XP.eval, XT.eval, RE.eval, NE.eval, ZE.eval, ksN, cIN, List.getD_cons_zero,
    List.nil_append, hE.hk, hE.hs, hE.hw1, hE.hoC, Nat.cast_one, Int.natCast_div, Nat.cast_add]
  rw [ofFn_eq_range]
  refine List.map_congr_left fun p _ => ?_
  rfl

theorem outX_eval : outX.eval E [] =
    List.ofFn (fun p : Fin (2 * ((k + s) * (k + s))) => SelC.outEnt k s p) := by
  simp only [outX, XP.eval, XT.eval, RE.eval, NE.eval, ksN, indIN, vrIN, viIN, Cmp.sel_lt,
    List.getD_cons_zero, List.getD_cons_succ, List.cons_append, List.nil_append, hE.hk, hE.hs, hE.hoI]
  rw [ofFn_eq_range]
  refine List.map_congr_left fun p _ => ?_
  simp only [SelC.outEnt, childSumE_eq]
  split_ifs <;> rfl

/-- **The template emits the selection program.** -/
theorem selX_eval : selX.eval E [] = SelC.selProg k s e bs b W B := by
  simp only [selX, XP.eval, yX_eval hE, r0X_eval hE, stepX_eval hE, cntX_eval hE, indX_eval hE,
    outX_eval hE]
  rfl

end Eval

/-! ### The environment and the cost -/

/-- The numbers of the selection program. -/
def prmSel (k s e bs W B : ℕ) : List ℕ :=
  [k, s, e, bs, W - 1, B, SelC.oY k s, SelC.oR0 k s, SelC.oS k s, SelC.SS s, SelC.oC k s, SelC.oI k s]

/-- The integer numbers of the selection program. -/
def zprmSel (bs b : ℕ) : List ℤ :=
  [2 ^ bs, 16 * 2 ^ b, 2 ^ (2 * b + 2 * (bs + 3) + 7), 2 ^ (b + 8), 16 * 2 ^ (b + 2 * (bs + 3))]

theorem selOK_envLZ (k s e bs b W B : ℕ) (tz : ℕ → ℕ → ℤ) :
    SelOK k s e bs b W B (envLZ (prmSel k s e bs W B) (zprmSel bs b) tz) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **The counted selection program**, shifted by `c`. -/
theorem selX_evalC_val (k s e bs b W B c : ℕ) (tz : ℕ → ℕ → ℤ) :
    (selX.evalC (envLZ (prmSel k s e bs W B) (zprmSel bs b) tz) c []).val =
      (SelC.selProg k s e bs b W B).map (XE.shift c) := by
  rw [XP.evalC_val, selX_eval (selOK_envLZ k s e bs b W B tz)]

theorem selX_cdA : selX.cdA [] = (148, 3) := by decide

theorem selX_ob (E : Env) : selX.ob E [] = 15 + 619 * E.en 0 + 418 * (E.en 0 * E.en 1) +
    4512 * (E.en 0 * E.en 1 ^ 2) + 31 * E.en 0 ^ 2 + 240 * (E.en 0 ^ 2 * E.en 1) + 80 * E.en 0 ^ 3 +
    619 * E.en 1 + 399 * E.en 1 ^ 2 + 4352 * E.en 1 ^ 3 := by
  simp only [selX, yX, yT, r0X, stepX, sumSlotT, scalSlotT, pairSlotT, pairT, cntX, indX, outX, zc, ksN,
    vrIN, viIN, yrIN, yiIN, r0rIN, r0iIN, stBN, vIN, wIN, prIN, piIN, slN, lIN, pairIN, rrIN, riIN, cIN,
    cI0N, indIN, XP.ob, XT.ob, RE.ob, NE.ob, NE.vb, ZE.ob]
  ring

/-- **The operations of the selection program**: at most `11285 (k + s + 1)³`. -/
theorem selX_ob_le (E : Env) : selX.ob E [] ≤ 11285 * (E.en 0 + E.en 1 + 1) ^ 3 := by
  rw [selX_ob]
  generalize E.en 0 = k
  generalize E.en 1 = s
  nlinarith [Nat.zero_le (k * s), Nat.zero_le (k * s ^ 2), Nat.zero_le (k ^ 2 * s), Nat.zero_le (k ^ 2),
    Nat.zero_le (s ^ 2), Nat.zero_le (k ^ 3), Nat.zero_le (s ^ 3), Nat.zero_le k, Nat.zero_le s]

/-- **The cost of the counted selection program**, its numbers at most `M` and `148 M³ < 2^Z`. -/
theorem selX_cost_le {E : Env} {M Z c : ℕ} (hM : 1 ≤ M) (hE : EnvB E M) (hT : E.TabOK) (hZ : 1 ≤ Z)
    (hc : c < 2 ^ Z) (h : 148 * M ^ 3 < 2 ^ Z) :
    (selX.evalC E c []).cost ≤ 11285 * (E.en 0 + E.en 1 + 1) ^ 3 * cB Z :=
  (XP.cost_le_of_cdA selX hM hE hT hZ hc (by rw [selX_cdA]; exact h)).trans
    (Nat.mul_le_mul_right _ (selX_ob_le E))

end SelT

end GenS

end Refined

end LinearQuerySynthesis

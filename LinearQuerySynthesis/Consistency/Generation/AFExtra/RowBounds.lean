import LinearQuerySynthesis.Consistency.Generation.AFExtra.RowLayout
import LinearQuerySynthesis.Consistency.Generation.AFExtra.Counts
import LinearQuerySynthesis.Refined.LinW

/-!
Proved from stronger forms (no `1 ≤ n`, explicit constants):

* **`WireRB.xletsMul_progRB_le`**: the row-stage program has at most `74583560 N² (N + V)` products, and
 **`WireRB.xletsSize_progRB_le`** at most `1479862280 N² (N + V) V` nodes, at EVERY precision `r`, with
 `N = 2ⁿ` and `V = 16384 (n + p + 1) + r` (`WireM.V`);
* **`WireRB.circRB_le_V`**: at every precision `r`, `|circRB n p r| ≤ C_V N² (N + V) V²`;
* **`WireRB.circRB_le_ch`**: at `rCh`, for every `n` (also `n = 0`),
 `|circRB n p (rCh n p)| ≤ C_V · 16512 · 16511² · N² (N + p) (n + p + 1)²`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

namespace LinearQuerySynthesis
namespace Refined
namespace XC

open SLC

theorem progCost_append (W : ℕ) (a b : List XIns) :
    progCost W (a ++ b) = progCost W a + progCost W b := by
  simp [progCost]

theorem progCost_single (W : ℕ) (i : XIns) : progCost W [i] = insCost W i := by
  simp [progCost]

theorem progCost_nil (W : ℕ) : progCost W [] = 0 := rfl

/-- **The compiled instructions of an expression cost at most `6W²` per product and `6W` per other
node.** -/
theorem progCost_wexp (W : ℕ) (env : ℕ → ℕ) : ∀ (e : WExp) (k : ℕ),
    progCost W ((e.comp env k).1.map XIns.w) ≤ 6 * W ^ 2 * e.mulCnt + 6 * W * e.size
  | .var _, _ => by simp [WExp.comp, progCost_nil]
  | .cst _, _ => by
    simp only [WExp.comp, List.map_cons, List.map_nil, progCost_single, insCost, WExp.mulCnt,
      WExp.size]
    nlinarith
  | .add a b, k => by
    have ha := progCost_wexp W env a k
    have hb := progCost_wexp W env b (k + (a.comp env k).1.length)
    simp only [WExp.comp, List.map_append, List.map_cons, List.map_nil, progCost_append,
      progCost_single, insCost, WExp.mulCnt, WExp.size]
    nlinarith
  | .sub a b, k => by
    have ha := progCost_wexp W env a k
    have hb := progCost_wexp W env b (k + (a.comp env k).1.length)
    simp only [WExp.comp, List.map_append, List.map_cons, List.map_nil, progCost_append,
      progCost_single, insCost, WExp.mulCnt, WExp.size]
    nlinarith
  | .mul a b, k => by
    have ha := progCost_wexp W env a k
    have hb := progCost_wexp W env b (k + (a.comp env k).1.length)
    have hm := mulCostAux_le W W 0
    simp only [WExp.comp, List.map_append, List.map_cons, List.map_nil, progCost_append,
      progCost_single, insCost, WExp.mulCnt, WExp.size]
    nlinarith
  | .sar a _, k => by
    have ha := progCost_wexp W env a k
    simp only [WExp.comp, List.map_append, List.map_cons, List.map_nil, progCost_append,
      progCost_single, insCost, WExp.mulCnt, WExp.size]
    nlinarith


end XC
end Refined
end LinearQuerySynthesis

namespace LinearQuerySynthesis

/-! ## Local arithmetic size helpers -/

namespace SLC

namespace WExp

/-- A product node is a node of the size: `mulCnt e ≤ size e`. -/
theorem mulCnt_le_size : ∀ e : WExp, e.mulCnt ≤ e.size
  | var _ => le_rfl
  | cst _ => Nat.zero_le _
  | add a b => by
    simp only [mulCnt, size]; have := mulCnt_le_size a; have := mulCnt_le_size b; omega
  | sub a b => by
    simp only [mulCnt, size]; have := mulCnt_le_size a; have := mulCnt_le_size b; omega
  | mul a b => by
    simp only [mulCnt, size]; have := mulCnt_le_size a; have := mulCnt_le_size b; omega
  | sar a _ => by simp only [mulCnt, size]; have := mulCnt_le_size a; omega

/-- The products of a let-program are at most its size. -/
private theorem mulCnt_sum_le_letsSize : ∀ l : List WExp, (l.map mulCnt).sum ≤ letsSize l
  | [] => by simp [letsSize]
  | e :: l => by
    have h1 := mulCnt_sum_le_letsSize l
    have h2 := mulCnt_le_size e
    simp only [letsSize, List.map_cons, List.sum_cons] at h1 ⊢
    omega

end WExp

/-- The size of a block `List.ofFn` as a sum over `range`. -/
theorem letsSize_ofFn_range {n : ℕ} (f : ℕ → WExp) :
    letsSize (List.ofFn fun u : Fin n => f u) = ∑ u ∈ Finset.range n, (f u).size := by
  simp only [letsSize, List.map_ofFn, List.sum_ofFn, Function.comp_apply]
  exact Fin.sum_univ_eq_sum_range (fun u => (f u).size) n

/-- A sum over `range n` with one exceptional index. -/
private theorem sum_range_ite_le (n a c : ℕ) : ∑ u ∈ Finset.range n, (if u = a then c else 0) ≤ c := by
  rw [Finset.sum_ite_eq']
  split_ifs <;> omega

/-- A sum over the last `m` indices of `range (a + m)`. -/
theorem sum_range_ite_ge (a m c : ℕ) :
    ∑ u ∈ Finset.range (a + m), (if a ≤ u then c else 0) = m * c := by
  rw [Finset.sum_range_add, Finset.sum_eq_zero fun u hu => ite_eq_right (by
    rw [Finset.mem_range] at hu; omega)]
  simp

end SLC

namespace AngC

open SLC SLC.WExp

/-- Every word of the angle block has at most `12` nodes, except the index word (`3 nS + 10`). -/
theorem size_angE_lin (W prec b px py o u : ℕ) :
    (angE W prec b px py o u).size ≤ 12 + (if u = 6 + 3 * nS b then 3 * nS b else 0) := by
  have hs := SelC.Par.size_sumE_range (m := nS b) (c := 2)
    (f := fun s => mul (var (o + 3 * s + 6)) (cst (2 ^ (nS b - 1 - s)))) fun _ _ => by simp [size]
  unfold angE
  split_ifs
  all_goals simp only [size, size_geZ]
  all_goals omega

/-- **The angle block has `O(b)` nodes.** -/
theorem letsSize_Ang_lin (W prec b px py o : ℕ) :
    letsSize (Ang W prec b px py o) ≤ 12 * nA b + 3 * nS b := by
  unfold Ang
  rw [letsSize_ofFn_range (fun u => angE W prec b px py o u)]
  refine (Finset.sum_le_sum fun u _ => size_angE_lin W prec b px py o u).trans ?_
  rw [Finset.sum_add_distrib]
  have := sum_range_ite_le (nA b) (6 + 3 * nS b) (3 * nS b)
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
  omega

end AngC

namespace GtC

open SLC SLC.WExp

/-- Every first word of the gate field block has at most `7` nodes, except the two sums. -/
theorem size_g1E_lin (W q b pd o u : ℕ) :
    (g1E W q b pd o u).size ≤
      7 + (if u = nC q then nC q else 0) + (if u = nC q + 1 then 3 * nC q else 0) := by
  unfold g1E
  split_ifs
  all_goals simp only [size, size_geZ, size_sumE, List.map_map, Function.comp_def]
  all_goals try simp only [List.map_const', List.sum_replicate, List.length_range, smul_eq_mul]
  all_goals gomega

/-- **The gate field block has `O(q + b)` nodes.** -/
theorem letsSize_Gate_lin (W q b pd o : ℕ) :
    letsSize (Gate W q b pd o) ≤
      7 * n1 q + 4 * nC q + 15 * Ks q b + (12 * AngC.nA b + 3 * AngC.nS b) + 1 := by
  unfold Gate
  rw [letsSize_append, letsSize_append, letsSize_append]
  have h1 : letsSize (List.ofFn fun u : Fin (n1 q) => g1E W q b pd o u) ≤ 7 * n1 q + 4 * nC q := by
    rw [letsSize_ofFn_range (fun u => g1E W q b pd o u)]
    refine (Finset.sum_le_sum fun u _ => size_g1E_lin W q b pd o u).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have := sum_range_ite_le (n1 q) (nC q) (nC q)
    have := sum_range_ite_le (n1 q) (nC q + 1) (3 * nC q)
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
    omega
  have h2 := SqC.letsSize_Sq W (Ks q b) (o + nC q + 5) (oS q o)
  have h3 := AngC.letsSize_Ang_lin W (pF b) b (o + nC q + 3) (oS q o + (Ks q b - 1)) (oA q b o)
  have h4 : letsSize [mul (var (o + nC q + 2)) (var (oA q b o + 7 + 3 * AngC.nS b))] = 1 := rfl
  omega

end GtC

namespace RwC

namespace RPar

open SLC SLC.WExp Exec FbC

variable (R : RPar)



private theorem size_FgES (o x : ℕ) : (R.FgES o x).size = 4 := rfl

theorem size_bES (pu o v : ℕ) : (R.bES pu o v).size ≤ 18 := by
  unfold bES
  have h1 := R.size_selE pu o (v / 2 - 1)
  have h3 := R.size_FbE o (v / 2)
  split_ifs <;> simp only [size, size_FgES] <;> omega

/-- The size of a word of `aES`. -/
theorem size_aES (pq pm pu pok o u : ℕ) :
    (R.aES pq pm pu pok o u).size ≤
      20 + (if u = 11 then R.s else 0) + (if u = 15 then 14 * R.L else 0) := by
  by_cases h15 : u < 15
  · rw [R.aES_lt h15]
    have h1 := R.size_aE pq pm pu pok o u
    by_cases h11 : u = 11
    · split_ifs <;> omega
    · have h2 := R.size_aE' pq pm pu pok o u h11
      split_ifs <;> omega
  by_cases h : u = 15
  · subst h
    have hs := FqC.size_sumE_range (n := R.L) (c := 13)
      (f := fun j => mul (Prm.eqW R.W (var (o + 5)) (cst ((j + 1 : ℕ) : ℤ)))
        (cst (((2 ^ R.tD + (j + 1) - 1) / (j + 1) : ℕ) : ℤ)))
      (fun i _ => by simp [size, Prm.eqW, geZ])
    have e : R.aES pq pm pu pok o 15 = sumE ((List.range R.L).map fun j =>
        mul (Prm.eqW R.W (var (o + 5)) (cst ((j + 1 : ℕ) : ℤ)))
          (cst (((2 ^ R.tD + (j + 1) - 1) / (j + 1) : ℕ) : ℤ))) := rfl
    rw [e]
    split_ifs <;> omega
  · rw [R.aES_ge (by omega)]
    simp only [size]
    split_ifs <;> omega

/-- The size of a word of the block before the gate blocks. -/
theorem size_preES (pq pm pu pok o u : ℕ) :
    (R.preES pq pm pu pok o u).size ≤
      20 + (if u = 11 then R.s else 0) + (if u = 15 then 14 * R.L else 0) +
        (if R.oD ≤ u then 3 * R.X else 0) := by
  have h1 := R.size_aES pq pm pu pok o u
  have h2 := R.size_bES pu o (u - R.oB)
  have h3 := R.size_cE o (u - R.oC)
  have h4 := R.size_dE o (u - R.oD)
  unfold preES
  split_ifs at h1 ⊢ <;> omega

/-- The words before the gate blocks have `O(X)` nodes in all. -/
theorem letsSize_preES (pq pm pu pok o : ℕ) :
    letsSize (List.ofFn fun u : Fin R.nPre => R.preES pq pm pu pok o u) ≤
      20 * R.nPre + R.s + 14 * R.L + 9 * (3 * R.X) := by
  rw [letsSize_ofFn_range (fun u => R.preES pq pm pu pok o u)]
  refine (Finset.sum_le_sum fun u _ => R.size_preES pq pm pu pok o u).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have h1 := sum_range_ite_le R.nPre 11 R.s
  have h2 := sum_range_ite_le R.nPre 15 (14 * R.L)
  have h3 : ∑ u ∈ Finset.range R.nPre, (if R.oD ≤ u then 3 * R.X else 0) = 9 * (3 * R.X) :=
    sum_range_ite_ge R.oD 9 (3 * R.X)
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
  omega

/-- **The row-word block with one product per floor has `O(X + q_Q + b_F + K₁ + K₂ + K_h)`
nodes**, linear in `X = k + s + L`. -/
theorem letsSize_RowS_le (pq pm pu pok o : ℕ) :
    letsSize (R.RowS pq pm pu pok o) ≤ 1200 * (R.X + R.qQ + R.bF + R.K₁ + R.K₂ + R.Kh + 1) := by
  unfold RowS
  rw [letsSize_append, letsSize_append, letsSize_append]
  have h1 := R.letsSize_preES pq pm pu pok o
  have h2 := GtC.letsSize_Gate_lin R.W R.qQ R.bF (o + R.oD + 3) (R.oG1 o)
  have h3 := GtC.letsSize_Gate_lin R.W R.qQ R.bF (o + R.oD + 6) (R.oG2 o)
  have h4 := letsSize_ofFn_le (f := fun u : Fin 2 => R.parE o u) fun u => R.size_parE o u
  have k1 : 20 * R.nPre + R.s + 14 * R.L + 9 * (3 * R.X) ≤ 520 + 142 * R.X := by
    simp only [RPar.nPre, RPar.oD, RPar.oC, RPar.oB, RPar.nA, RPar.X]
    omega
  have k2 : 7 * GtC.n1 R.qQ + 4 * GtC.nC R.qQ + 15 * GtC.Ks R.qQ R.bF +
      (12 * AngC.nA R.bF + 3 * AngC.nS R.bF) + 1 ≤ 330 + 26 * R.qQ + 69 * R.bF := by
    simp only [GtC.n1, GtC.nC, GtC.Ks, GtC.sF, AngC.nA, AngC.nS]
    omega
  omega

end RPar

end RwC

namespace RwW

open SLC SLC.WExp Exec FbC RwC Refined Refined.XC

variable (R : RPar) (q r β Kh : ℕ) (wr wi : ℤ)


/-- **The size of the row-word block with binary coefficient records.** -/
theorem RowWS_size (pq pm pu pok o : ℕ) :
    xletsSize (RowWS R q r β Kh wr wi pq pm pu pok o) ≤
      letsSize (R.RowS pq pm pu pok o) + 2 * (43 * q + 49 * β + 7 * Kh + 28 * r + 232) +
        14 * (R.K₁ + KR q β) + 78 := by
  rw [RowWS_eq]
  simp only [xletsSize_append, TmW.xletsSize_map_e', xletsSize_ofFn]
  have h1 := CfB.Coef_size R.W q r β Kh wr wi (o + R.oD + 3) (oK R o) (R.K₁ + KR q β) (oC1 R o)
  have h2 := CfB.Coef_size R.W q r β Kh wr wi (o + R.oD + 6) (oK R o) (R.K₁ + KR q β)
    (oC2 R q β o)
  have h3 : xletsSize [XE.e (cst 0)] ≤ 1 := by simp [xletsSize, XE.size, WExp.size]
  have h4 : ∑ u : Fin 2, (XE.e (parE R q β o u)).size ≤ 2 * (7 * (R.K₁ + KR q β) + 37) := by
    calc _ ≤ ∑ _u : Fin 2, (7 * (R.K₁ + KR q β) + 37) :=
          Finset.sum_le_sum fun u _ => parE_size R q β o u
      _ = _ := by simp
  omega

end RwW

namespace Refined

namespace XC

open SLC

/-- A square root at word length `W` costs at most `9W² + 21W + 2` gates. -/
theorem insCost_sqrt_le (W i : ℕ) : insCost W (.sqrt i) ≤ 9 * W ^ 2 + 21 * W + 2 := by
  have hm : (W + 1) / 2 ≤ W := by omega
  have h1 : (W + 1) / 2 * (9 * ((W + 1) / 2) + 21) ≤ W * (9 * W + 21) :=
    Nat.mul_le_mul hm (by omega)
  simp only [insCost]
  nlinarith

/-- A division at word length `W` costs `8W² + 6W + 2` gates. -/
private theorem insCost_div (W i j : ℕ) : insCost W (.div i j) = 8 * W ^ 2 + 6 * W + 2 := by
  simp only [insCost]; ring

/-- **The compiled instructions of an entry.** -/
theorem progCost_xe (W : ℕ) (env : ℕ → ℕ) (x : XE) (k : ℕ) :
    progCost W (x.comp env k).1 ≤ 30 * W ^ 2 * x.mulCnt + 32 * W * x.size + 2 * x.mulCnt := by
  cases x with
  | e x =>
    have := progCost_wexp W env x k
    simp only [XE.comp, XE.mulCnt, XE.size]
    nlinarith
  | div a b =>
    have := insCost_div W (env a) (env b)
    simp only [XE.comp, progCost_single, XE.mulCnt, XE.size]
    nlinarith
  | sqrt a =>
    have := insCost_sqrt_le W (env a)
    simp only [XE.comp, progCost_single, XE.mulCnt, XE.size]
    nlinarith

/-- **The compiled let-program**, for every environment and register offset. -/
private theorem progCost_xletsComp (W : ℕ) : ∀ (xs : List XE) (env : ℕ → ℕ) (t k : ℕ),
    progCost W (xletsComp xs env t k).1 ≤
      30 * W ^ 2 * xletsMul xs + 32 * W * xletsSize xs + 2 * xletsMul xs
  | [], _, _, _ => by simp [xletsComp, progCost_nil, xletsMul, xletsSize]
  | x :: xs, env, t, k => by
    have h1 := progCost_xe W env x k
    have h2 := progCost_xletsComp W xs (Function.update env t (x.comp env k).2) (t + 1)
      (k + (x.comp env k).1.length)
    simp only [xletsMul, xletsSize] at h2
    simp only [xletsComp, progCost_append, xletsMul, xletsSize, List.map_cons, List.sum_cons]
    nlinarith

/-- Auxiliary specification `progCost_xletsProg_le_of_pos`. -/
private theorem progCost_xletsProg_le_of_pos (W nIn : ℕ) (xs : List XE) (hW : 0 < W) :
    progCost W (xletsProg nIn xs) ≤ 32 * W ^ 2 * xletsMul xs + 32 * W * xletsSize xs := by
  have h := progCost_xletsComp W xs id nIn nIn
  have hW2 : 1 ≤ W ^ 2 := Nat.one_le_pow _ _ hW
  have h2 : 2 * xletsMul xs ≤ 2 * W ^ 2 * xletsMul xs := by
    have := Nat.mul_le_mul_right (xletsMul xs) hW2
    nlinarith
  unfold xletsProg
  nlinarith

end XC

namespace WireRS

open SLC SLC.WExp XC Exec Bin

section ParamFacts

variable (n p r : ℕ)

/-- **The corrected word length, term by term** (`WireR.WWr` with `32 t_D` for `t_D (11 L + 26)`). -/
theorem WWrS_eq : WWrS n p r =
    WireR.tDw n p r * 32 + 3 * GtC.Ks (Prm.qQ n p) 1 + (GtC.pF 1 + 3) * (1 + 1) +
      2 * Prm.J n + 4 * OW.jW n +
      (4 * CfB.bP r (Prm.bB n p) + 2 * r + 3 * Prm.qQ n p + 3 * Prm.Kh n p + 62) + 64 := by
  unfold WWrS WireR.WWr
  omega

/-- **At every precision `r`: `WWrS ≤ 701 V`**, `V = 16384 (n + p + 1) + r`. -/
theorem WWrS_le_V : WWrS n p r ≤ 701 * WireM.V n p r := by
  obtain ⟨hL, hD, hlam, hJ, hm, hK₁, hqQ, hK₂, hKh, hbF, hbB, hprec, hbR, hes, heP, hbZ, hWh,
    heS⟩ := GateX.env n p
  have hjw := WireP.jW_le (n := n)
  have hV : WireM.V n p r = GateX.U n p + r := rfl
  have hVb := WireM.V_big n p r
  have hK2 := WireC.K2w_le n p r
  have hK2r : WireR.K2r n p r = WireC.K2w n p r := rfl
  have ht : WireR.tDw n p r ≤ 20 * WireM.V n p r + 6 := by
    unfold WireR.tDw WireR.Aqw; omega
  rw [WWrS_eq]
  simp only [GtC.Ks, GtC.sF, GtC.pF, CfB.bP, CoefR.phPrec]
  omega

end ParamFacts

end WireRS

/-! ## Products and nodes of let-programs -/

namespace XC

open SLC

private theorem xletsMul_append' (xs ys : List XE) :
    xletsMul (xs ++ ys) = xletsMul xs + xletsMul ys := by
  simp [xletsMul]

private theorem xletsMul_map_e' (l : List WExp) : xletsMul (l.map XE.e) = (l.map WExp.mulCnt).sum := by
  simp only [xletsMul, List.map_map]
  rfl

theorem xe_mulCnt_le_size (x : XE) : x.mulCnt ≤ x.size := by
  cases x with
  | e x => exact SLC.WExp.mulCnt_le_size x
  | div _ _ => exact le_rfl
  | sqrt _ => exact le_rfl

/-- The products of a let-program are at most its nodes. -/
theorem xletsMul_le_size : ∀ xs : List XE, xletsMul xs ≤ xletsSize xs
  | [] => by simp [xletsMul, xletsSize]
  | x :: xs => by
    have h1 := xe_mulCnt_le_size x
    have h2 := xletsMul_le_size xs
    simp only [xletsMul, xletsSize, List.map_cons, List.sum_cons] at h2 ⊢
    omega

end XC

/-! ## The row stage with the bit-level decoder: products, nodes, gates -/

namespace WireRB

open SLC SLC.WExp XC Exec FbC Bin

/-! ### Arithmetic -/

/-- `(n + 2)⁵ ≤ 7776 · 2ⁿ` for every `n`. -/
theorem pow5_le (n : ℕ) : (n + 2) ^ 5 ≤ 7776 * 2 ^ n := by
  have h1 : n / 5 < 2 ^ (n / 5) := Nat.lt_two_pow_self
  have h2 : n + 2 ≤ 6 * 2 ^ (n / 5) := by omega
  have h3 : (n + 2) ^ 5 ≤ (6 * 2 ^ (n / 5)) ^ 5 := Nat.pow_le_pow_left h2 5
  have h4 : (6 * 2 ^ (n / 5)) ^ 5 = 7776 * 2 ^ (n / 5 * 5) := by
    rw [mul_pow, ← pow_mul]; norm_num
  have h5 : 2 ^ (n / 5 * 5) ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (Nat.div_mul_le_self n 5)
  omega

/-- `J (n + 2)^k ≤ 1399680 N` for `k ≤ 4`, `J ≤ 180 n`, `(n + 2)⁵ ≤ 7776 N`. -/
theorem J_pow_le {N n J k : ℕ} (hk : k ≤ 4) (hQ : (n + 2) ^ 5 ≤ 7776 * N) (hJ : J ≤ 180 * n) :
    J * (n + 2) ^ k ≤ 1399680 * N := by
  have h1 : (n + 2) ^ (k + 1) ≤ (n + 2) ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
  calc J * (n + 2) ^ k ≤ (180 * (n + 2)) * (n + 2) ^ k := Nat.mul_le_mul_right _ (by omega)
    _ = 180 * (n + 2) ^ (k + 1) := by ring
    _ ≤ 180 * (7776 * N) := Nat.mul_le_mul_left _ (h1.trans hQ)
    _ = 1399680 * N := by ring

/-- The products of the row-stage program, in the variables `N = 2ⁿ`, `V`. -/
private theorem arithM {N V L n J K : ℕ} (hnN : n + 1 ≤ N) (hQ : (n + 2) ^ 5 ≤ 7776 * N)
    (hJ : J ≤ 180 * n) (hL : L ≤ V) (hK : K ≤ V) (hV : 16384 ≤ V) :
    3 * (3 * K + 1) + J * (26 * ((N + 1) * (L + 1) * (n + 2)) + (1200 * N + 9910 * V + 3098)) +
      (J + 2) ≤ 74583560 * (N ^ 2 * (N + V)) := by
  have hJQ : J * (n + 2) ≤ 1399680 * N := by
    have := J_pow_le (k := 1) (by norm_num) hQ hJ
    rwa [pow_one] at this
  have hNN : N ≤ N ^ 2 := Nat.le_self_pow (by norm_num) N
  have hX : N * (N + V) ≤ N ^ 2 * (N + V) := Nat.mul_le_mul_right _ hNN
  have hX1 : N + V ≤ N ^ 2 * (N + V) := Nat.le_mul_of_pos_left _ (pow_pos (by omega) 2)
  have t1 : J * (26 * ((N + 1) * (L + 1) * (n + 2))) ≤ 72783360 * (N ^ 2 * (N + V)) := by
    calc J * (26 * ((N + 1) * (L + 1) * (n + 2))) = 26 * ((N + 1) * (L + 1)) * (J * (n + 2)) := by
          ring
      _ ≤ 26 * ((2 * N) * (N + V)) * (1399680 * N) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))) hJQ
      _ = 72783360 * (N ^ 2 * (N + V)) := by ring
  have t2 : J * (1200 * N + 9910 * V + 3098) ≤ 1800000 * (N ^ 2 * (N + V)) := by
    calc J * (1200 * N + 9910 * V + 3098) ≤ (180 * N) * (10000 * (N + V)) :=
          Nat.mul_le_mul (by omega) (by omega)
      _ = 1800000 * (N * (N + V)) := by ring
      _ ≤ 1800000 * (N ^ 2 * (N + V)) := Nat.mul_le_mul_left _ hX
  have e : J * (26 * ((N + 1) * (L + 1) * (n + 2)) + (1200 * N + 9910 * V + 3098)) =
      J * (26 * ((N + 1) * (L + 1) * (n + 2))) + J * (1200 * N + 9910 * V + 3098) := by ring
  omega

/-- The nodes of the row-stage program, in the variables `N = 2ⁿ`, `V`. -/
private theorem arithS {N V L n J K : ℕ} (hnN : n + 1 ≤ N) (hQ : (n + 2) ^ 5 ≤ 7776 * N)
    (hJ : J ≤ 180 * n) (hL : L ≤ V) (hK : K ≤ V) (hV : 16384 ≤ V) :
    3 * (3 * K + 1) + J * (105 * ((N + 1) ^ 2 * (L + 1) * (n + 2) ^ 3) +
        108 * ((L + 1) * (n + 2) ^ 4) + (1200 * N + 9910 * V + 3098)) + (J + 2) ≤
      1479862280 * (N ^ 2 * (N + V) * V) := by
  have hJ3 := J_pow_le (k := 3) (by norm_num) hQ hJ
  have hJ4 := J_pow_le (k := 4) (by norm_num) hQ hJ
  have hNN : N ≤ N ^ 2 := Nat.le_self_pow (by norm_num) N
  have hV1 : 1 ≤ V := by omega
  have hY : N ^ 2 * (N + V) ≤ N ^ 2 * (N + V) * V := Nat.le_mul_of_pos_right _ (by omega)
  have hX : N * (N + V) ≤ N ^ 2 * (N + V) * V := (Nat.mul_le_mul_right _ hNN).trans hY
  have hX1 : N + V ≤ N ^ 2 * (N + V) * V :=
    (Nat.le_mul_of_pos_left _ (pow_pos (by omega) 2)).trans hY
  have t1 : J * (105 * ((N + 1) ^ 2 * (L + 1) * (n + 2) ^ 3)) ≤
      1175731200 * (N ^ 2 * (N + V) * V) := by
    calc J * (105 * ((N + 1) ^ 2 * (L + 1) * (n + 2) ^ 3)) =
          105 * ((N + 1) ^ 2 * (L + 1)) * (J * (n + 2) ^ 3) := by ring
      _ ≤ 105 * ((2 * N) ^ 2 * (2 * V)) * (1399680 * N) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 2)
            (by omega))) hJ3
      _ = 1175731200 * (N ^ 2 * N * V) := by ring
      _ ≤ 1175731200 * (N ^ 2 * (N + V) * V) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega)))
  have t2 : J * (108 * ((L + 1) * (n + 2) ^ 4)) ≤ 302330880 * (N ^ 2 * (N + V) * V) := by
    calc J * (108 * ((L + 1) * (n + 2) ^ 4)) = 108 * (L + 1) * (J * (n + 2) ^ 4) := by ring
      _ ≤ 108 * (2 * V) * (1399680 * N) := Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) hJ4
      _ = 302330880 * (N * V) := by ring
      _ ≤ 302330880 * (N ^ 2 * (N + V) * V) := by
          apply Nat.mul_le_mul_left
          calc N * V ≤ N ^ 2 * (N + V) * V :=
                Nat.mul_le_mul_right _ (hNN.trans (Nat.le_mul_of_pos_right _ (by omega)))
            _ = _ := rfl
  have t3 : J * (1200 * N + 9910 * V + 3098) ≤ 1800000 * (N ^ 2 * (N + V) * V) := by
    calc J * (1200 * N + 9910 * V + 3098) ≤ (180 * N) * (10000 * (N + V)) :=
          Nat.mul_le_mul (by omega) (by omega)
      _ = 1800000 * (N * (N + V)) := by ring
      _ ≤ 1800000 * (N ^ 2 * (N + V) * V) := Nat.mul_le_mul_left _ hX
  have e : J * (105 * ((N + 1) ^ 2 * (L + 1) * (n + 2) ^ 3) +
        108 * ((L + 1) * (n + 2) ^ 4) + (1200 * N + 9910 * V + 3098)) =
      J * (105 * ((N + 1) ^ 2 * (L + 1) * (n + 2) ^ 3)) + J * (108 * ((L + 1) * (n + 2) ^ 4)) +
        J * (1200 * N + 9910 * V + 3098) := by ring
  omega

/-- From the products and the nodes to the gates: `2 + 32 W² M + 32 W S`. -/
private theorem arithG {G W M S V X : ℕ} (hG : G ≤ 2 + 32 * W ^ 2 * M + 32 * W * S)
    (hW : W ≤ 701 * V) (hM : M ≤ 74583560 * X) (hS : S ≤ 1479862280 * (X * V))
    (hX : 1 ≤ X) (hV : 1 ≤ V) :
    G ≤ 1206010221626882 * (X * V ^ 2) := by
  have h1 : 32 * W ^ 2 * M ≤ 1172813950961920 * (X * V ^ 2) := by
    calc 32 * W ^ 2 * M ≤ 32 * (701 * V) ^ 2 * (74583560 * X) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hW 2)) hM
      _ = 1172813950961920 * (X * V ^ 2) := by ring
  have h2 : 32 * W * S ≤ 33196270664960 * (X * V ^ 2) := by
    calc 32 * W * S ≤ 32 * (701 * V) * (1479862280 * (X * V)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hW) hS
      _ = 33196270664960 * (X * V ^ 2) := by ring
  have h3 : 1 ≤ X * V ^ 2 := Nat.mul_pos (by omega) (pow_pos (by omega) 2)
  omega

/-! ### One level -/

section Level

variable (n p r : ℕ)

/--
 The row-word block of a level has at most `1200 N + 9910 V + 2970` nodes (`RowWS_size` and
`letsSize_RowS_le`; every parameter is at most `V`, `K₂ ≤ 4 V`, `k + s ≤ N`).
-/
theorem rowBS_size_le (W i : ℕ) (hi : i < Prm.J n) :
    xletsSize (WireRS.rowBS n p r W i) ≤ 1200 * 2 ^ n + 9910 * WireM.V n p r + 2970 := by
  obtain ⟨hL, hD, hlam, hJ, hm, hK₁, hqQ, hK₂, hKh, hbF, hbB, hprec, hbR, hes, heP, hbZ, hWh,
    heS⟩ := GateX.env n p
  have hV : WireM.V n p r = GateX.U n p + r := rfl
  have hK2 := WireC.K2w_le n p r
  have hks : AddrC.kL n i + AddrC.sL n i ≤ 2 ^ n := AddrR.kL_le n hi
  have h1 := RwW.RowWS_size (WireR.rP n p r W i) (Prm.qQ n p) r (Prm.bB n p) (Prm.Kh n p)
    (WireT.wrR n p r) (WireT.wiR n p r) (WireR.pq n p r i)
    ((AddrR.dP n p W i).pSd (WireR.oDe n p r i)) ((AddrR.dP n p W i).oU (WireR.oDe n p r i))
    ((AddrR.dP n p W i).pOk (WireR.oDe n p r i)) (WireR.oRw n p r i)
  have h2 := (WireR.rP n p r W i).letsSize_RowS_le (WireR.pq n p r i)
    ((AddrR.dP n p W i).pSd (WireR.oDe n p r i)) ((AddrR.dP n p W i).oU (WireR.oDe n p r i))
    ((AddrR.dP n p W i).pOk (WireR.oDe n p r i)) (WireR.oRw n p r i)
  have eX : (WireR.rP n p r W i).X = AddrC.kL n i + AddrC.sL n i + Prm.L n p := rfl
  have eq : (WireR.rP n p r W i).qQ = Prm.qQ n p := rfl
  have eb : (WireR.rP n p r W i).bF = 1 := rfl
  have e1 : (WireR.rP n p r W i).K₁ = Prm.K₁ n p := rfl
  have e2 : (WireR.rP n p r W i).K₂ = WireC.K2w n p r := rfl
  have eh : (WireR.rP n p r W i).Kh = Prm.Kh n p := rfl
  have eK : RwW.KR (Prm.qQ n p) (Prm.bB n p) = (Prm.qQ n p + 1) + ((Prm.qQ n p + 1) + Prm.bB n p) :=
    rfl
  unfold WireRS.rowBS
  omega

/-- The four target words of a level have at most `64` nodes (as in `WireR.xletsSize_blkW`). -/
theorem pre4_size (W i : ℕ) :
    xletsSize [XE.e (WireR.vrE n p r W i), XE.e (WireR.mrE n p r i), XE.e (WireR.arE n p r i),
      XE.e (WireR.qrE n p r i)] ≤ 64 := by
  simp [xletsSize, XE.size, WireR.vrE, WireR.mrE, WireR.arE, WireR.qrE, geZ, WExp.size]

/-- The selection word of a level has at most `64` nodes. -/
theorem sel_size (W i : ℕ) : xletsSize [XE.e (WireR.selE n p r W i)] ≤ 64 := by
  have := WireR.size_selR n p r W i
  simp only [xletsSize, XE.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  omega

/-- The decoder of level `i + 1` has `s ≤ N`, `m ≤ n + 1`. -/
private theorem dec_s_le (W i : ℕ) (hi : i < Prm.J n) : (AddrR.dP n p W i).s + 1 ≤ 2 ^ n + 1 := by
  have : AddrR.kL n i + AddrR.sL n i ≤ 2 ^ n := AddrR.kL_le n hi
  show AddrR.sL n i + 1 ≤ _
  omega

private theorem dec_m_le (W i : ℕ) : (AddrR.dP n p W i).m + 1 ≤ n + 2 := by
  show fieldDeg n + 1 ≤ n + 2
  unfold fieldDeg
  omega

/-- Auxiliary specification `blkWB_mul_le`. -/
theorem blkWB_mul_le (W i : ℕ) (hi : i < Prm.J n) :
    xletsMul (blkWB n p r W i) ≤
      26 * ((2 ^ n + 1) * (Prm.L n p + 1) * (n + 2)) + (1200 * 2 ^ n + 9910 * WireM.V n p r + 3098) := by
  have hrow := rowBS_size_le n p r W i hi
  have hdec := (AddrR.dP n p W i).LevB_mulCnt_le_sharp (WireR.gB n p r i) (WireR.oDe n p r i)
  have hL : (AddrR.dP n p W i).L = Prm.L n p := rfl
  have hdec' : 26 * (((AddrR.dP n p W i).s + 1) * ((AddrR.dP n p W i).L + 1) *
      ((AddrR.dP n p W i).m + 1)) ≤ 26 * ((2 ^ n + 1) * (Prm.L n p + 1) * (n + 2)) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (dec_s_le n p W i hi) (by rw [hL]))
      (dec_m_le n p W i))
  have h4 := pre4_size n p r W i
  have h5 := sel_size n p r W i
  have m4 := xletsMul_le_size [XE.e (WireR.vrE n p r W i), XE.e (WireR.mrE n p r i),
    XE.e (WireR.arE n p r i), XE.e (WireR.qrE n p r i)]
  have mrow := xletsMul_le_size (WireRS.rowBS n p r W i)
  have m5 := xletsMul_le_size [XE.e (WireR.selE n p r W i)]
  unfold blkWB
  rw [xletsMul_append', xletsMul_append', xletsMul_append', xletsMul_map_e']
  omega

/-- Auxiliary specification `blkWB_size_le`. -/
theorem blkWB_size_le (W i : ℕ) (hi : i < Prm.J n) :
    xletsSize (blkWB n p r W i) ≤
      105 * ((2 ^ n + 1) ^ 2 * (Prm.L n p + 1) * (n + 2) ^ 3) + 108 * ((Prm.L n p + 1) * (n + 2) ^ 4) +
        (1200 * 2 ^ n + 9910 * WireM.V n p r + 3098) := by
  have hrow := rowBS_size_le n p r W i hi
  have hdec := (AddrR.dP n p W i).LevB_size_le_sharp (WireR.gB n p r i) (WireR.oDe n p r i)
  have hL : (AddrR.dP n p W i).L = Prm.L n p := rfl
  have hs := dec_s_le n p W i hi
  have hm := dec_m_le n p W i
  have d1 : 105 * (((AddrR.dP n p W i).s + 1) ^ 2 * ((AddrR.dP n p W i).L + 1) *
      ((AddrR.dP n p W i).m + 1) ^ 3) ≤ 105 * ((2 ^ n + 1) ^ 2 * (Prm.L n p + 1) * (n + 2) ^ 3) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left hs 2) (by rw [hL]))
      (Nat.pow_le_pow_left hm 3))
  have d2 : 108 * (((AddrR.dP n p W i).L + 1) * ((AddrR.dP n p W i).m + 1) ^ 4) ≤
      108 * ((Prm.L n p + 1) * (n + 2) ^ 4) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul (by rw [hL]) (Nat.pow_le_pow_left hm 4))
  have h4 := pre4_size n p r W i
  have h5 := sel_size n p r W i
  unfold blkWB
  rw [xletsSize_append, xletsSize_append, xletsSize_append, xletsSize_map_e]
  omega

/-- The products of the levels below `j`. -/
theorem blksWB_mul_le (W j : ℕ) (hj : j ≤ Prm.J n) :
    xletsMul (blksWB n p r W j) ≤ j *
      (26 * ((2 ^ n + 1) * (Prm.L n p + 1) * (n + 2)) + (1200 * 2 ^ n + 9910 * WireM.V n p r + 3098)) := by
  induction j with
  | zero => simp [blksWB, xletsMul]
  | succ j ih =>
    rw [blksWB, xletsMul_append', Nat.succ_mul]
    have h1 := ih (by omega)
    have h2 := blkWB_mul_le n p r W j (by omega)
    omega

/-- The nodes of the levels below `j`. -/
theorem blksWB_size_le (W j : ℕ) (hj : j ≤ Prm.J n) :
    xletsSize (blksWB n p r W j) ≤ j *
      (105 * ((2 ^ n + 1) ^ 2 * (Prm.L n p + 1) * (n + 2) ^ 3) + 108 * ((Prm.L n p + 1) * (n + 2) ^ 4) +
        (1200 * 2 ^ n + 9910 * WireM.V n p r + 3098)) := by
  induction j with
  | zero => simp [blksWB, xletsSize]
  | succ j ih =>
    rw [blksWB, xletsSize_append, Nat.succ_mul]
    have h1 := ih (by omega)
    have h2 := blkWB_size_le n p r W j (by omega)
    omega

/-- The three label words (as in `WireR.progR_size`). -/
theorem pre3_size :
    xletsSize [XE.e (WireR.preN n p r), XE.e (WireR.preM n p r), XE.e (WireR.preA n p r)] =
      3 * (3 * Prm.K₁ n p + 1) := by
  have e1 : WireR.preN n p r = WireP.fldE (WireR.pLb n p r) (Prm.K₁ n p) := rfl
  have e2 : WireR.preM n p r = WireP.fldE (WireR.pMb n p r) (Prm.K₁ n p) := rfl
  have e3 : WireR.preA n p r = WireP.fldE (WireR.pAb n p r) (Prm.K₁ n p) := rfl
  simp only [xletsSize, XE.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, e1,
    e2, e3, WireM.fldE_size]
  omega

/-- The output word (as in `WireR.progR_size`). -/
theorem fin_size : xletsSize [XE.e (WireR.finE n p r)] = Prm.J n + 2 := by
  simp only [xletsSize, XE.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, WireR.finE,
    WExp.size]
  rw [DecC.size_sumF_const (c := 0) (fun _ => rfl)]
  ring

end Level

/-! ### The whole stage -/

/-- **The products of the row-stage program with the bit-level decoder**: at most `74583560 N² (N + V)`,
`N = 2ⁿ`, `V = 16384 (n + p + 1) + r`, at every precision `r` (no word product of two bits is left, so the
products are `O(N² V)` in the decoders and `O(N (N + V))` elsewhere). -/
theorem xletsMul_progRB_le (n p r : ℕ) :
    xletsMul (progRB n p r) ≤ 74583560 * ((2 ^ n) ^ 2 * (2 ^ n + WireM.V n p r)) := by
  obtain ⟨hL, hD, hlam, hJ, hm, hK₁, hqQ, hK₂, hKh, hbF, hbB, hprec, hbR, hes, heP, hbZ, hWh,
    heS⟩ := GateX.env n p
  have hV : WireM.V n p r = GateX.U n p + r := rfl
  have h0 := pre3_size n p r
  have h2 := fin_size n p r
  have m0 := xletsMul_le_size [XE.e (WireR.preN n p r), XE.e (WireR.preM n p r), XE.e (WireR.preA n p r)]
  have m2 := xletsMul_le_size [XE.e (WireR.finE n p r)]
  have hb := blksWB_mul_le n p r (WireRS.WWrS n p r) (Prm.J n) le_rfl
  have ha := arithM (N := 2 ^ n) (V := WireM.V n p r) (L := Prm.L n p) (n := n) (J := Prm.J n)
    (K := Prm.K₁ n p) Nat.lt_two_pow_self (pow5_le n) (Prm.J_le n) (by omega) (by omega)
    (WireM.V_big n p r)
  unfold progRB
  rw [xletsMul_append', xletsMul_append']
  omega

/-- **The nodes of the row-stage program with the bit-level decoder**: at most
`1479862280 N² (N + V) V`, at every precision `r`. -/
theorem xletsSize_progRB_le (n p r : ℕ) :
    xletsSize (progRB n p r) ≤ 1479862280 * ((2 ^ n) ^ 2 * (2 ^ n + WireM.V n p r) * WireM.V n p r) := by
  obtain ⟨hL, hD, hlam, hJ, hm, hK₁, hqQ, hK₂, hKh, hbF, hbB, hprec, hbR, hes, heP, hbZ, hWh,
    heS⟩ := GateX.env n p
  have hV : WireM.V n p r = GateX.U n p + r := rfl
  have h0 := pre3_size n p r
  have h2 := fin_size n p r
  have hb := blksWB_size_le n p r (WireRS.WWrS n p r) (Prm.J n) le_rfl
  have ha := arithS (N := 2 ^ n) (V := WireM.V n p r) (L := Prm.L n p) (n := n) (J := Prm.J n)
    (K := Prm.K₁ n p) Nat.lt_two_pow_self (pow5_le n) (Prm.J_le n) (by omega) (by omega)
    (WireM.V_big n p r)
  unfold progRB
  rw [xletsSize_append, xletsSize_append]
  omega

/-- **STRONGER FORM (every precision `r`): the row stage with the bit-level decoder has at most
`C_V N² (N + V) V²` gates**, `C_V = 1206010221626882`, `N = 2ⁿ`, `V = 16384 (n + p + 1) + r`. The count is the
word compiler's exact one (`XC.xwcirc_length`), so it holds for every input. -/
theorem circRB_le_V (n p r : ℕ) :
    (circRB n p r).length ≤
      1206010221626882 * ((2 ^ n) ^ 2 * (2 ^ n + WireM.V n p r) * WireM.V n p r ^ 2) := by
  have hW1 : 0 < WireRS.WWrS n p r := by
    have := WireRS.WWrS_eq n p r
    omega
  have hlen : (circRB n p r).length =
      2 + progCost (WireRS.WWrS n p r) (xletsProg (WireR.nIn n p r) (progRB n p r)) :=
    XC.xwcirc_length _ _ _
  have hpc := XC.progCost_xletsProg_le_of_pos (WireRS.WWrS n p r) (WireR.nIn n p r) (progRB n p r) hW1
  have hX : 1 ≤ (2 ^ n) ^ 2 * (2 ^ n + WireM.V n p r) := Nat.mul_pos (by positivity) (by positivity)
  have hV1 : 1 ≤ WireM.V n p r := le_trans (by norm_num) (WireM.V_big n p r)
  exact arithG (by omega) (WireRS.WWrS_le_V n p r) (xletsMul_progRB_le n p r)
    (xletsSize_progRB_le n p r) hX hV1

/-- **STRONGER FORM of `circRB_table` (explicit constant, every `n`, also `n = 0`):**
`|circRB n p (rCh n p)| ≤ C_V · 16512 · 16511² · N² (N + p) (n + p + 1)²`. -/
theorem circRB_le_ch (n p : ℕ) :
    (circRB n p (RS.rCh n p)).length ≤ (1206010221626882 * 16512 * 16511 ^ 2) * IBC.SA2 n p := by
  have h := circRB_le_V n p (RS.rCh n p)
  have hr := RS.rCh_le n p
  have hV : WireM.V n p (RS.rCh n p) = 16384 * (n + p + 1) + RS.rCh n p := rfl
  have hn : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
  have hV1 : WireM.V n p (RS.rCh n p) ≤ 16511 * (n + p + 1) := by omega
  have hV2 : 2 ^ n + WireM.V n p (RS.rCh n p) ≤ 16512 * (2 ^ n + p) := by omega
  have hT : (2 ^ n) ^ 2 * (2 ^ n + WireM.V n p (RS.rCh n p)) * WireM.V n p (RS.rCh n p) ^ 2 ≤
      16512 * 16511 ^ 2 * IBC.SA2 n p := by
    calc (2 ^ n) ^ 2 * (2 ^ n + WireM.V n p (RS.rCh n p)) * WireM.V n p (RS.rCh n p) ^ 2 ≤
          (2 ^ n) ^ 2 * (16512 * (2 ^ n + p)) * (16511 * (n + p + 1)) ^ 2 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hV2) (Nat.pow_le_pow_left hV1 2)
      _ = 16512 * 16511 ^ 2 * IBC.SA2 n p := by unfold IBC.SA2; ring
  calc (circRB n p (RS.rCh n p)).length ≤
        1206010221626882 * ((2 ^ n) ^ 2 * (2 ^ n + WireM.V n p (RS.rCh n p)) *
          WireM.V n p (RS.rCh n p) ^ 2) := h
    _ ≤ 1206010221626882 * (16512 * 16511 ^ 2 * IBC.SA2 n p) := Nat.mul_le_mul_left _ hT
    _ = (1206010221626882 * 16512 * 16511 ^ 2) * IBC.SA2 n p := by ring


end WireRB
end Refined
end LinearQuerySynthesis


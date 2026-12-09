import LinearQuerySynthesis.Consistency.UniformQGen.TW5.Point2
import LinearQuerySynthesis.Consistency.UniformQGen.W3i.TwinIfaceDefs
import LinearQuerySynthesis.Consistency.UniformQGen.W3g.CompN

set_option autoImplicit false

/-!
* `encP`: the padded output encoding (`encNL _ 1`): each gate `encG e ++ [0]`.
* `srcG`, `convR`: an address computation from a compressed row of `(address bit, source code)`
  pairs (`1` an `X`, `w + 2` a CNOT from `w`).
* `entryN`, `ecompN_eq`: `ecompN` is a `flatMap` over the entries.
* `lookV`, **`lookV_eq`**: the encoded output of one lookup entry, in the order the program writes
  it (exchanges, address bits, response, Hadamards, query, Hadamards, response, the address bits
  reversed, the exchanges reversed).
-/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

namespace TW5

open Exec Gen Refined.RS.GenA2 Elem NumL

/-! ### The padded output encoding (`encNL _ 1`) -/

/-- **A numbered circuit, each gate padded with one zero** (`encNL _ 1` of its entries). -/
def encP (c : ECirc ℕ) : List ℤ := c.flatMap fun e => encG e ++ [0]

theorem encNL_append {T : Type} (tg : T → ℤ) (K : ℕ) (a b : List (NOp T)) :
    encNL tg K (a ++ b) = encNL tg K a ++ encNL tg K b := List.flatMap_append

theorem encNL_cons {T : Type} (tg : T → ℤ) (K : ℕ) (x : NOp T) (l : List (NOp T)) :
    encNL tg K (x :: l) = encN tg K x ++ encNL tg K l := List.flatMap_cons

theorem encNL_nofCirc {T : Type} (tg : T → ℤ) (c : ECirc ℕ) : encNL tg 1 (nofCirc c : List (NOp T)) = encP c := by
  unfold encNL nofCirc encP
  induction c with
  | nil => rfl
  | cons e c ih => rw [List.map_cons, List.flatMap_cons, List.flatMap_cons, ih]; rfl

theorem length_encNU {T : Type} (tg : T → ℤ) (o : NOp T) :
    (encNU tg o).length = 3 + (match o with | .g _ => 0 | .look _ tgt => tgt.length) := by
  cases o with
  | g e => cases e <;> rfl
  | look t tgt => simp [encNU]; omega

/-! ### Address computations from compressed rows -/

/-- **One address bit from its source code** `s`: nothing (`0`), an `X` (`1`), a CNOT from `s - 2`. -/
def srcG (aux s : ℕ) : RCirc ℕ := if s = 0 then [] else if s = 1 then [RG.X aux] else [RG.CNOT (s - 2) aux]

/-- **The address computation of a compressed row** of `(address bit, source code)` pairs, the
address bit `a` on the wire `cWK + a`. -/
def convR (cWK : ℕ) (row : List (ℕ × ℕ)) : RCirc ℕ := row.flatMap fun q => srcG (cWK + q.1) q.2

/-- `xW w`, encoded. -/
def xE (w : ℤ) : List ℤ :=
  [0, w, 0, 0, 1, w, 0, 0, 1, w, 0, 0, 1, w, 0, 0, 1, w, 0, 0, 0, w, 0, 0]

/-- The exchange `swapRC x y`, lowered and encoded. -/
def swE (x y : ℤ) : List ℤ := [3, x, y, 0, 3, y, x, 0, 3, x, y, 0]

/-- One address bit, lowered and encoded. -/
def cvE (aux s : ℕ) : List ℤ := if s = 0 then [] else if s = 1 then xE aux else [3, ((s - 2 : ℕ) : ℤ), (aux : ℤ), 0]

theorem encP_append (a b : ECirc ℕ) : encP (a ++ b) = encP a ++ encP b := List.flatMap_append

theorem lower_append (a b : RCirc ℕ) : RCirc.lower (a ++ b) = RCirc.lower a ++ RCirc.lower b :=
  List.flatMap_append

theorem encP_lower_flatMap {α : Type} (l : List α) (f : α → RCirc ℕ) :
    encP (RCirc.lower (l.flatMap f)) = l.flatMap fun x => encP (RCirc.lower (f x)) := by
  unfold encP RCirc.lower
  simp only [List.flatMap_assoc]

theorem encP_srcG (aux s : ℕ) : encP (RCirc.lower (srcG aux s)) = cvE aux s := by
  unfold srcG cvE
  split_ifs <;> simp [RCirc.lower, RG.lower, encP, encG, xW, xE]

theorem encP_swapRC (x y : ℕ) : encP (RCirc.lower (swapRC x y)) = swE x y := by
  simp [swapRC, RCirc.lower, RG.lower, encP, encG, swE]

theorem srcG_rev (aux s : ℕ) : (srcG aux s).reverse = srcG aux s := by
  unfold srcG; split_ifs <;> rfl

theorem encP_lower_swaps (l : List (ℕ × ℕ)) :
    encP (RCirc.lower (swapsRC l)) = l.flatMap fun q => swE q.1 q.2 := by
  rw [swapsRC, encP_lower_flatMap]
  exact List.flatMap_congr fun q _ => encP_swapRC q.1 q.2

theorem encP_lower_swaps_rev (l : List (ℕ × ℕ)) :
    encP (RCirc.lower (swapsRC l).reverse) = l.reverse.flatMap fun q => swE q.1 q.2 := by
  rw [swapsRC, List.reverse_flatMap, encP_lower_flatMap]
  exact List.flatMap_congr fun q _ => by
    rw [Function.comp_apply, swapRC, ← encP_swapRC q.1 q.2, swapRC]; rfl

theorem encP_lower_conv (cWK : ℕ) (row : List (ℕ × ℕ)) :
    encP (RCirc.lower (convR cWK row)) = row.flatMap fun q => cvE (cWK + q.1) q.2 := by
  rw [convR, encP_lower_flatMap]
  exact List.flatMap_congr fun q _ => encP_srcG _ _

theorem encP_lower_conv_rev (cWK : ℕ) (row : List (ℕ × ℕ)) :
    encP (RCirc.lower (convR cWK row).reverse) = row.reverse.flatMap fun q => cvE (cWK + q.1) q.2 := by
  rw [convR, List.reverse_flatMap, encP_lower_flatMap]
  exact List.flatMap_congr fun q _ => by rw [Function.comp_apply, srcG_rev, encP_srcG]

/-! ### Lists indexed by a range -/

theorem flatMap_range_getD {α β : Type} (d : α) (f : α → List β) :
    ∀ l : List α, (List.range l.length).flatMap (fun j => f (l.getD j d)) = l.flatMap f
  | [] => rfl
  | x :: l => by
    have ih := flatMap_range_getD d f l
    rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map, List.flatMap_cons]
    simp only [List.getD_cons_zero, Nat.succ_eq_add_one, List.getD_cons_succ, ih]

theorem flatMap_range_getD_rev {α β : Type} (d : α) (f : α → List β) (l : List α) :
    (List.range l.length).flatMap (fun j => f (l.getD (l.length - 1 - j) d)) = l.reverse.flatMap f := by
  rw [← flatMap_range_getD d f l.reverse, List.length_reverse]
  refine List.flatMap_congr fun j hj => ?_
  rw [List.mem_range] at hj
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_reverse (by simpa using hj)]

theorem range_reverse (K : ℕ) : (List.range K).reverse = (List.range K).map (fun j => K - 1 - j) := by
  rw [List.range_eq_range', List.reverse_range', ← List.range_eq_range']
  simp

theorem zip_range (cW K : ℕ) (tgt : List ℕ) (h : tgt.length = K) :
    ((List.range K).map (cW + ·)).zip tgt = (List.range K).map (fun k => (cW + k, tgt.getD k 0)) := by
  apply List.ext_getElem
  · simp [h]
  · intro i h1 h2
    simp only [List.getElem_zip, List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp at h2; omega)]
    rfl

/-! ### The entries of the compilation -/

/-- **The compiled form of one entry.** -/
def entryN {T : Type} (convN : T → RCirc ℕ) (bufN : List ℕ) (respN : ℕ) : NOp T → List (NOp Unit)
  | .g e => [.g e]
  | .look t tgtN => nofCirc (siteInN (convN t) bufN tgtN respN) ++
      (.look () [respN] :: nofCirc (siteOutN (convN t) bufN tgtN respN))

theorem ecompN_eq {T : Type} (convN : T → RCirc ℕ) (bufN : List ℕ) (respN : ℕ) :
    ∀ os : List (NOp T), ecompN convN bufN respN os = os.flatMap (entryN convN bufN respN)
  | [] => rfl
  | .g e :: os => by rw [ecompN, ecompN_eq convN bufN respN os, List.flatMap_cons]; rfl
  | .look t tgt :: os => by rw [ecompN, ecompN_eq convN bufN respN os, List.flatMap_cons]; rfl

/-- **The output of one lookup entry**, in the order the program writes it. -/
def lookV (K cW cWK resp : ℕ) (row : List (ℕ × ℕ)) (tgt : List ℕ) : List ℤ :=
  (List.range K).flatMap (fun k => swE ((cW + k : ℕ) : ℤ) ((tgt.getD k 0 : ℕ) : ℤ)) ++
  ((List.range row.length).flatMap (fun j => cvE (cWK + (row.getD j (0, 0)).1) (row.getD j (0, 0)).2) ++
  ((xE (resp : ℤ) ++ [0, (resp : ℤ), 0, 0]) ++
  ((List.range K).flatMap (fun k => [0, ((cW + k : ℕ) : ℤ), 0, 0]) ++
  ([4, 0, 1, (resp : ℤ)] ++
  ((List.range K).flatMap (fun k => [0, ((cW + k : ℕ) : ℤ), 0, 0]) ++
  (([0, (resp : ℤ), 0, 0] ++ xE (resp : ℤ)) ++
  ((List.range row.length).flatMap (fun j => cvE (cWK + (row.getD (row.length - 1 - j) (0, 0)).1)
      (row.getD (row.length - 1 - j) (0, 0)).2) ++
  (List.range K).flatMap (fun j => swE ((cW + (K - 1 - j) : ℕ) : ℤ) ((tgt.getD (K - 1 - j) 0 : ℕ) : ℤ)))))))))

theorem encP_hLayer (cW K : ℕ) :
    encP (hLayer ((List.range K).map (cW + ·))) = (List.range K).flatMap fun k => [0, ((cW + k : ℕ) : ℤ), 0, 0] := by
  simp [hLayer, encP, List.flatMap_map, encG]

/-- **The output of one lookup entry** (`|tgt| = K`, the address computation of its tag the
compressed row `row`). -/
theorem lookV_eq {T : Type} (K cW resp : ℕ) (row : List (ℕ × ℕ)) (convN : T → RCirc ℕ) (t : T)
    (tgt : List ℕ) (h : tgt.length = K) (hc : convN t = convR (cW + K) row) :
    encNL (fun _ => (0 : ℤ)) 1 (entryN convN ((List.range K).map (cW + ·)) resp (.look t tgt)) =
      lookV K cW (cW + K) resp row tgt := by
  rw [entryN, encNL_append, encNL_cons, encNL_nofCirc, encNL_nofCirc, siteInN, siteOutN, hc,
    zip_range cW K tgt h, RCirc.rev, List.reverse_append]
  simp only [encP_append, lower_append, encP_lower_swaps, encP_lower_conv, encP_lower_swaps_rev,
    encP_lower_conv_rev, encP_hLayer]
  rw [← flatMap_range_getD (0, 0) _ row, ← flatMap_range_getD_rev (0, 0) _ row, ← List.map_reverse,
    range_reverse, List.map_map, List.flatMap_map, List.flatMap_map]
  simp only [lookV, List.append_assoc]
  rfl

end TW5

end LP

end IBC

end LinearQuerySynthesis


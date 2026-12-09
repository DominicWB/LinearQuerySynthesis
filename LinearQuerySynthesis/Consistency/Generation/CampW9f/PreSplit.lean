import LinearQuerySynthesis.Gen.ColT

set_option autoImplicit false

/-!
# The column-word prefix as thirteen region loops

`ColT.preP` (the package) is one loop over the `n_pre` prefix words of `ClC.CPar.Col` whose body is an `ite`
chain over the thirteen regions; its operation count pays the costliest region (sums over `s` or
`(L + 1) k`) at every word: `O((s² + sk + sK + Lk) (s + Lk))` per level (`ColCost.colOps` has the terms
`416 k s² L`, `728 k² L²`), superlinear in the prefix's own size.

`PreS.preSplit`: the same words as thirteen loops, one per region, each over its own word count, with the
package's word templates (`ColT.aET`, `dsET`, …, `sET`). Its operation count is linear in the size of the words
it emits (`Generation/CampW9a/ColSize.lean`).

* **`PreS.preSplit_eval`**: in the package's environment `ColT.env C …` it emits
 `List.ofFn (fun u: Fin C.nPre => C.preE pq pρ pκ pW pB o u)`, the prefix of `ClC.CPar.Col` and of
`ClA.ColA`.
-/

namespace LinearQuerySynthesis

namespace Gen

namespace PreS

open Exec SLC SLC.WExp FbC ClC HelpT ColT

/-- The region counts: `2 s²`, `2 s k`, `s n_Z`, `2 L s`, `2 L k`. -/
def cSS : NE := .mul (l 2) (.mul (.prm 2) (.prm 2))
def cSK : NE := .mul (l 2) (.mul (.prm 2) (.prm 1))
def cSZ : NE := .mul (.prm 2) (.prm 20)
def cLS : NE := .mul (l 2) (.mul (.prm 3) (.prm 2))
def cLK : NE := .mul (l 2) (.mul (.prm 3) (.prm 1))

/-- **The prefix as thirteen region loops.** -/
def preSplit : PE :=
  .app (.ofFn (.prm 22) (aET (.lv 0))) <|
  .app (.ofFn cSS (dsET (.lv 0))) <|
  .app (.ofFn cSK (csET (.lv 0))) <|
  .app (.ofFn cSZ (zET (.lv 0))) <|
  .app (.ofFn cSS (xET (.lv 0))) <|
  .app (.ofFn cLS (uET 1 (.lv 0))) <|
  .app (.ofFn cLK (gET 1 (.lv 0))) <|
  .app (.ofFn (.prm 18) (mET (.lv 0))) <|
  .app (.ofFn (.prm 46) (pET (.lv 0))) <|
  .app (.ofFn (.prm 46) (fET (.lv 0))) <|
  .app (.ofFn (.prm 46) (eET (.lv 0))) <|
  .app (.ofFn (.prm 46) (e2ET (.lv 0))) <|
  .ofFn (l 13) (sET 1 (.lv 0))

section Val

variable (C : CPar) (pq pρ pκ pW pB o : ℕ) (tabs : ℕ → ℕ → ℤ)

local notation "𝔼" => env C pq pρ pκ pW pB o tabs

theorem range_split {α : Type} (a b : ℕ) (f : ℕ → α) :
    (List.range (a + b)).map f = (List.range a).map f ++ (List.range b).map (fun v => f (a + v)) := by
  rw [List.range_add, List.map_append, List.map_map]
  rfl

/-- The words of one region: word `off + v` of the prefix is word `v` of the region. -/
theorem region {α : Type} (b off : ℕ) (f g : ℕ → α) (h : ∀ v < b, f (off + v) = g v) :
    (List.range b).map (fun v => f (off + v)) = (List.range b).map g :=
  List.map_congr_left fun v hv => h v (List.mem_range.mp hv)

/-- Expanding every region boundary of the prefix, then `omega`. -/
macro "off_tac" : tactic =>
  `(tactic| (simp only [CPar.nA, CPar.oDs, CPar.oCs, CPar.oZ, CPar.oX, CPar.oU, CPar.oG, CPar.oM, CPar.oP,
      CPar.oF, CPar.oE, CPar.oE2, CPar.oS, CPar.d, CPar.D, CPar.nZ] at *; omega))

theorem r0 : ∀ v < C.nA, C.preE pq pρ pκ pW pB o (0 + v) = C.aE pq pρ pκ o v := by
  intro v hv
  simp only [CPar.preE, show 0 + v < C.nA by off_tac, ↓reduceIte]
  congr 1; omega

theorem r1 : ∀ v < 2 * (C.s * C.s), C.preE pq pρ pκ pW pB o (C.oDs + v) = C.dsE pW o v := by
  intro v hv
  simp only [CPar.preE, show ¬ (C.oDs + v < C.nA) by off_tac,
      show C.oDs + v < C.oCs by off_tac, ↓reduceIte]
  congr 1; omega

theorem r2 : ∀ v < 2 * (C.s * C.k), C.preE pq pρ pκ pW pB o (C.oCs + v) = C.csE pW o v := by
  intro v hv
  simp only [CPar.preE, show ¬ (C.oCs + v < C.nA) by off_tac,
      show ¬ (C.oCs + v < C.oCs) by off_tac,
      show C.oCs + v < C.oZ by off_tac, ↓reduceIte]
  congr 1; omega

theorem r3 : ∀ v < C.s * C.nZ, C.preE pq pρ pκ pW pB o (C.oZ + v) = C.zE pB o v := by
  intro v hv
  simp only [CPar.preE, show ¬ (C.oZ + v < C.nA) by off_tac,
      show ¬ (C.oZ + v < C.oCs) by off_tac,
      show ¬ (C.oZ + v < C.oZ) by off_tac,
      show C.oZ + v < C.oX by off_tac, ↓reduceIte]
  congr 1; omega

theorem r4 : ∀ v < 2 * (C.s * C.s), C.preE pq pρ pκ pW pB o (C.oX + v) = C.xE o v := by
  intro v hv
  simp only [CPar.preE, show ¬ (C.oX + v < C.nA) by off_tac,
      show ¬ (C.oX + v < C.oCs) by off_tac,
      show ¬ (C.oX + v < C.oZ) by off_tac,
      show ¬ (C.oX + v < C.oX) by off_tac,
      show C.oX + v < C.oU by off_tac, ↓reduceIte]
  congr 1; omega

theorem r5 : ∀ v < 2 * (C.L * C.s), C.preE pq pρ pκ pW pB o (C.oU + v) = C.uE o v := by
  intro v hv
  simp only [CPar.preE, show ¬ (C.oU + v < C.nA) by off_tac,
      show ¬ (C.oU + v < C.oCs) by off_tac,
      show ¬ (C.oU + v < C.oZ) by off_tac,
      show ¬ (C.oU + v < C.oX) by off_tac,
      show ¬ (C.oU + v < C.oU) by off_tac,
      show C.oU + v < C.oG by off_tac, ↓reduceIte]
  congr 1; omega

theorem r6 : ∀ v < 2 * (C.L * C.k), C.preE pq pρ pκ pW pB o (C.oG + v) = C.gE o v := by
  intro v hv
  simp only [CPar.preE, show ¬ (C.oG + v < C.nA) by off_tac,
      show ¬ (C.oG + v < C.oCs) by off_tac,
      show ¬ (C.oG + v < C.oZ) by off_tac,
      show ¬ (C.oG + v < C.oX) by off_tac,
      show ¬ (C.oG + v < C.oU) by off_tac,
      show ¬ (C.oG + v < C.oG) by off_tac,
      show C.oG + v < C.oM by off_tac, ↓reduceIte]
  congr 1; omega

theorem r7 : ∀ v < C.D, C.preE pq pρ pκ pW pB o (C.oM + v) = C.mE o v := by
  intro v hv
  simp only [CPar.preE, show ¬ (C.oM + v < C.nA) by off_tac,
      show ¬ (C.oM + v < C.oCs) by off_tac,
      show ¬ (C.oM + v < C.oZ) by off_tac,
      show ¬ (C.oM + v < C.oX) by off_tac,
      show ¬ (C.oM + v < C.oU) by off_tac,
      show ¬ (C.oM + v < C.oG) by off_tac,
      show ¬ (C.oM + v < C.oM) by off_tac,
      show C.oM + v < C.oP by off_tac, ↓reduceIte]
  congr 1; omega

theorem r8 : ∀ v < C.D + 1, C.preE pq pρ pκ pW pB o (C.oP + v) = C.pE o v := by
  intro v hv
  simp only [CPar.preE, show ¬ (C.oP + v < C.nA) by off_tac,
      show ¬ (C.oP + v < C.oCs) by off_tac,
      show ¬ (C.oP + v < C.oZ) by off_tac,
      show ¬ (C.oP + v < C.oX) by off_tac,
      show ¬ (C.oP + v < C.oU) by off_tac,
      show ¬ (C.oP + v < C.oG) by off_tac,
      show ¬ (C.oP + v < C.oM) by off_tac,
      show ¬ (C.oP + v < C.oP) by off_tac,
      show C.oP + v < C.oF by off_tac, ↓reduceIte]
  congr 1; omega

theorem r9 : ∀ v < C.D + 1, C.preE pq pρ pκ pW pB o (C.oF + v) = C.fE o v := by
  intro v hv
  simp only [CPar.preE, show ¬ (C.oF + v < C.nA) by off_tac,
      show ¬ (C.oF + v < C.oCs) by off_tac,
      show ¬ (C.oF + v < C.oZ) by off_tac,
      show ¬ (C.oF + v < C.oX) by off_tac,
      show ¬ (C.oF + v < C.oU) by off_tac,
      show ¬ (C.oF + v < C.oG) by off_tac,
      show ¬ (C.oF + v < C.oM) by off_tac,
      show ¬ (C.oF + v < C.oP) by off_tac,
      show ¬ (C.oF + v < C.oF) by off_tac,
      show C.oF + v < C.oE by off_tac, ↓reduceIte]
  congr 1; omega

theorem r10 : ∀ v < C.D + 1, C.preE pq pρ pκ pW pB o (C.oE + v) = C.eE o v := by
  intro v hv
  simp only [CPar.preE, show ¬ (C.oE + v < C.nA) by off_tac,
      show ¬ (C.oE + v < C.oCs) by off_tac,
      show ¬ (C.oE + v < C.oZ) by off_tac,
      show ¬ (C.oE + v < C.oX) by off_tac,
      show ¬ (C.oE + v < C.oU) by off_tac,
      show ¬ (C.oE + v < C.oG) by off_tac,
      show ¬ (C.oE + v < C.oM) by off_tac,
      show ¬ (C.oE + v < C.oP) by off_tac,
      show ¬ (C.oE + v < C.oF) by off_tac,
      show ¬ (C.oE + v < C.oE) by off_tac,
      show C.oE + v < C.oE2 by off_tac, ↓reduceIte]
  congr 1; omega

theorem r11 : ∀ v < C.D + 1, C.preE pq pρ pκ pW pB o (C.oE2 + v) = C.e2E o v := by
  intro v hv
  simp only [CPar.preE, show ¬ (C.oE2 + v < C.nA) by off_tac,
      show ¬ (C.oE2 + v < C.oCs) by off_tac,
      show ¬ (C.oE2 + v < C.oZ) by off_tac,
      show ¬ (C.oE2 + v < C.oX) by off_tac,
      show ¬ (C.oE2 + v < C.oU) by off_tac,
      show ¬ (C.oE2 + v < C.oG) by off_tac,
      show ¬ (C.oE2 + v < C.oM) by off_tac,
      show ¬ (C.oE2 + v < C.oP) by off_tac,
      show ¬ (C.oE2 + v < C.oF) by off_tac,
      show ¬ (C.oE2 + v < C.oE) by off_tac,
      show ¬ (C.oE2 + v < C.oE2) by off_tac,
      show C.oE2 + v < C.oS by off_tac, ↓reduceIte]
  congr 1; omega

theorem r12 : ∀ v < 13, C.preE pq pρ pκ pW pB o (C.oS + v) = C.sE o v := by
  intro v hv
  simp only [CPar.preE, show ¬ (C.oS + v < C.nA) by off_tac,
      show ¬ (C.oS + v < C.oCs) by off_tac,
      show ¬ (C.oS + v < C.oZ) by off_tac,
      show ¬ (C.oS + v < C.oX) by off_tac,
      show ¬ (C.oS + v < C.oU) by off_tac,
      show ¬ (C.oS + v < C.oG) by off_tac,
      show ¬ (C.oS + v < C.oM) by off_tac,
      show ¬ (C.oS + v < C.oP) by off_tac,
      show ¬ (C.oS + v < C.oF) by off_tac,
      show ¬ (C.oS + v < C.oE) by off_tac,
      show ¬ (C.oS + v < C.oE2) by off_tac,
      show ¬ (C.oS + v < C.oS) by off_tac, ↓reduceIte]
  congr 1; omega

/-- **The prefix in region form.** -/
theorem preE_regions :
    (List.range C.nPre).map (C.preE pq pρ pκ pW pB o) =
      (List.range C.nA).map (C.aE pq pρ pκ o) ++ (List.range (2 * (C.s * C.s))).map (C.dsE pW o) ++
      (List.range (2 * (C.s * C.k))).map (C.csE pW o) ++ (List.range (C.s * C.nZ)).map (C.zE pB o) ++
      (List.range (2 * (C.s * C.s))).map (C.xE o) ++ (List.range (2 * (C.L * C.s))).map (C.uE o) ++
      (List.range (2 * (C.L * C.k))).map (C.gE o) ++ (List.range C.D).map (C.mE o) ++
      (List.range (C.D + 1)).map (C.pE o) ++ (List.range (C.D + 1)).map (C.fE o) ++
      (List.range (C.D + 1)).map (C.eE o) ++ (List.range (C.D + 1)).map (C.e2E o) ++
      (List.range 13).map (C.sE o) := by
  rw [show List.range C.nPre = List.range (C.oS + 13) from rfl, range_split,
    show List.range C.oS = List.range (C.oE2 + (C.D + 1)) from rfl, range_split,
    show List.range C.oE2 = List.range (C.oE + (C.D + 1)) from rfl, range_split,
    show List.range C.oE = List.range (C.oF + (C.D + 1)) from rfl, range_split,
    show List.range C.oF = List.range (C.oP + (C.D + 1)) from rfl, range_split,
    show List.range C.oP = List.range (C.oM + C.D) from rfl, range_split,
    show List.range C.oM = List.range (C.oG + 2 * (C.L * C.k)) from rfl, range_split,
    show List.range C.oG = List.range (C.oU + 2 * (C.L * C.s)) from rfl, range_split,
    show List.range C.oU = List.range (C.oX + 2 * (C.s * C.s)) from rfl, range_split,
    show List.range C.oX = List.range (C.oZ + C.s * C.nZ) from rfl, range_split,
    show List.range C.oZ = List.range (C.oCs + 2 * (C.s * C.k)) from rfl, range_split,
    show List.range C.oCs = List.range (C.oDs + 2 * (C.s * C.s)) from rfl, range_split,
    show List.range C.oDs = List.range (0 + C.nA) from by rw [Nat.zero_add], range_split,
    region _ _ _ _ (r0 C pq pρ pκ pW pB o), region _ _ _ _ (r1 C pq pρ pκ pW pB o),
    region _ _ _ _ (r2 C pq pρ pκ pW pB o), region _ _ _ _ (r3 C pq pρ pκ pW pB o),
    region _ _ _ _ (r4 C pq pρ pκ pW pB o), region _ _ _ _ (r5 C pq pρ pκ pW pB o),
    region _ _ _ _ (r6 C pq pρ pκ pW pB o), region _ _ _ _ (r7 C pq pρ pκ pW pB o),
    region _ _ _ _ (r8 C pq pρ pκ pW pB o), region _ _ _ _ (r9 C pq pρ pκ pW pB o),
    region _ _ _ _ (r10 C pq pρ pκ pW pB o), region _ _ _ _ (r11 C pq pρ pκ pW pB o),
    region _ _ _ _ (r12 C pq pρ pκ pW pB o)]
  simp only [List.range_zero, List.map_nil, List.nil_append, Nat.zero_add]

/-- **The thirteen region loops emit the prefix.** -/
theorem preSplit_eval :
    preSplit.eval 𝔼 [] = List.ofFn (fun u : Fin C.nPre => C.preE pq pρ pκ pW pB o u) := by
  rw [ofFn_eq_range (f := C.preE pq pρ pκ pW pB o), preE_regions]
  simp only [preSplit, cSS, cSK, cSZ, cLS, cLK, PE.eval, NE.eval, en1, en2, en3, en18, en20, en22, en46,
    List.nil_append, List.append_assoc]
  have hu : ∀ v, (uET 1 (.lv 0)).eval 𝔼 [v] = C.uE o v := fun v => by
    simpa [NE.eval] using uET_eval C pq pρ pκ pW pB o tabs [v] (v := .lv 0) (by simp [NE.LvLt])
  have hg : ∀ v, (gET 1 (.lv 0)).eval 𝔼 [v] = C.gE o v := fun v => by
    simpa [NE.eval] using gET_eval C pq pρ pκ pW pB o tabs [v] (v := .lv 0) (by simp [NE.LvLt])
  have hs : ∀ v, (sET 1 (.lv 0)).eval 𝔼 [v] = C.sE o v := fun v => by
    simpa [NE.eval] using sET_eval C pq pρ pκ pW pB o tabs [v] (.lv 0)
  simp only [aET_eval, dsET_eval, csET_eval, zET_eval, xET_eval, mET_eval, pET_eval, fET_eval, eET_eval,
    e2ET_eval, hu, hg, hs, NE.eval, List.getD_cons_zero]

end Val

end PreS

end Gen

end LinearQuerySynthesis


import LinearQuerySynthesis.Refined.GenFirst
import LinearQuerySynthesis.Refined.WireColV

set_option autoImplicit false

/-!
`WireC.srcC n p r q` (the first-stage variable read by input word `q` of the column stage) searches the
levels (`WireC.srcB`, a recursion over `J` levels). Here it is one constant number template `srcCN` (loop
variable `0` = `q`) over a **level table** (`levL`: entry `x` is the level of input word `iB 0 + x`, the
levels' blocks laid end to end, `iB J - iB 0` entries) and five per-level tables (`iB i`, the stage base
`sB i`, `nWL i`, `dL i²`, and `2 (k + s)² + nZ + s`). The phase-bit branch of `WireC.srcL` is linear in
`u` (`PhaseC.bI` with `(x / K) K + x % K = x`), so no division by `e_K` is needed.

* `srcCN_eval`: for every input word `q < WireC.nC n p r`, `srcCN.eval E [q] = WireC.srcC n p r q`
  (`SrcCOK n p r E`; `envSrcC n p r` satisfies it, `srcCOK_envSrcC`);
* `srcCC_cost_le`: the counted evaluation costs at most `44 cB Z`.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace GenS

namespace W1kSrcC

open Exec SLC SLC.WExp Gen RT XC Bin

/-! ### The level table -/

/-- The levels of the input words of the levels below `j`, end to end. -/
def levL (n p : ℕ) : ℕ → List ℕ
  | 0 => []
  | i + 1 => levL n p i ++ List.replicate (WireC.nB n p i) i

theorem iB_succ (n p r i : ℕ) : WireC.iB n p r (i + 1) = WireC.iB n p r i + WireC.nB n p i := rfl

theorem levL_length (n p r : ℕ) : ∀ j, (levL n p j).length + WireC.iB n p r 0 = WireC.iB n p r j
  | 0 => by simp [levL]
  | j + 1 => by
    have ih := levL_length n p r j
    simp only [levL, List.length_append, List.length_replicate, iB_succ]
    omega

theorem levL_getD (n p r : ℕ) {i u : ℕ} (hu : u < WireC.nB n p i) :
    ∀ j, i < j → (levL n p j).getD (WireC.iB n p r i + u - WireC.iB n p r 0) 0 = i
  | 0, h => absurd h (Nat.not_lt_zero _)
  | j + 1, h => by
    have hl := levL_length n p r j
    have h0 := WireC.iB_mono n p r (Nat.zero_le i)
    simp only [levL]
    rcases Nat.lt_or_ge i j with h' | h'
    · have hm := WireC.iB_mono n p r (i := i + 1) (j := j) h'
      rw [iB_succ] at hm
      rw [List.getD_append _ _ _ _ (by omega)]
      exact levL_getD n p r hu j h'
    · obtain rfl : i = j := by omega
      rw [List.getD_append_right _ _ _ _ (by omega)]
      rw [List.getD_eq_getElem _ _ (by rw [List.length_replicate]; omega), List.getElem_replicate]

/-- Every input word of the levels is in one level block. -/
theorem lev_exists (n p r : ℕ) : ∀ j q, WireC.iB n p r 0 ≤ q → q < WireC.iB n p r j →
    ∃ i < j, ∃ u < WireC.nB n p i, q = WireC.iB n p r i + u
  | 0, q, h0, h1 => absurd h1 (by omega)
  | j + 1, q, h0, h1 => by
    rw [iB_succ] at h1
    by_cases h : q < WireC.iB n p r j
    · obtain ⟨i, hi, u, hu, rfl⟩ := lev_exists n p r j q h0 h
      exact ⟨i, by omega, u, hu, rfl⟩
    · exact ⟨j, by omega, q - WireC.iB n p r j, by omega, by omega⟩

/-! ### The template -/

/-- The constant part of the phase-bit branch of level `i + 1`: `2 (k + s)² + n_Z + s`. -/
def phC (n p i : ℕ) : ℕ := StageC.nW (AddrC.kL n i) (AddrC.sL n i) + AddrC.nZL n p + AddrC.sL n i

/-- **The source of input word `q`** of the column stage; numbers: `K_M`, `n_in` of the first stage,
`iB 0 = K_M + 5 + K₁`, the label field `p_Lb`; tables: the level table and, per level, `iB`, `sB`,
`nWL`, `dL²` and `phC`. -/
def srcCN : NE :=
  let q : NE := .lv 0
  let K : NE := .prm 0
  let i : NE := .tab 0 (.sub q (.prm 2))
  let u : NE := .sub q (.tab 1 i)
  .ite .lt q K q <|
  .ite .eq q K (.add (.prm 1) (.lit 4)) <|
  .ite .eq q (.add K (.lit 1)) (.prm 1) <|
  .ite .eq q (.add K (.lit 2)) (.add (.prm 1) (.lit 1)) <|
  .ite .eq q (.add K (.lit 3)) (.add (.prm 1) (.lit 3)) <|
  .ite .eq q (.add K (.lit 4)) (.add (.prm 1) (.lit 2)) <|
  .ite .lt q (.prm 2) (.add (.prm 3) (.sub q (.add K (.lit 5)))) <|
  .ite .lt u (.tab 3 i)
    (.add (.tab 2 i) (.ite .eq (.mod u (.lit 2)) (.lit 0) (.div u (.lit 2)) (.add (.tab 4 i) (.div u (.lit 2)))))
    (.add (.tab 2 i) (.add (.tab 5 i) (.sub u (.tab 3 i))))

/-- The environment fits the source map `WireC.srcC n p r`. -/
structure SrcCOK (n p r : ℕ) (E : Env) : Prop where
  hK : E.en 0 = OW.KM n p r
  hnIn : E.en 1 = WireP.nIn n p r
  hc0 : E.en 2 = WireC.iB n p r 0
  hLb : E.en 3 = OW.pLb n p r
  hlev : ∀ x, x + WireC.iB n p r 0 < WireC.nC n p r → E.tn 0 x = (levL n p (Prm.J n)).getD x 0
  hiB : ∀ i < Prm.J n, E.tn 1 i = WireC.iB n p r i
  hsB : ∀ i < Prm.J n, E.tn 2 i = WireC.sB n p r i
  hnW : ∀ i < Prm.J n, E.tn 3 i = WireC.nWL n i
  hdd : ∀ i < Prm.J n, E.tn 4 i = AddrC.dL n i * AddrC.dL n i
  hph : ∀ i < Prm.J n, E.tn 5 i = phC n p i

/-- **The template is the source map** at every input word of the column stage. -/
theorem srcCN_eval {n p r : ℕ} {E : Env} (hE : SrcCOK n p r E) {q : ℕ} (hq : q < WireC.nC n p r) :
    srcCN.eval E [q] = WireC.srcC n p r q := by
  have hc0 : WireC.iB n p r 0 = OW.KM n p r + 5 + Prm.K₁ n p := rfl
  by_cases h0 : q < WireC.iB n p r 0
  · simp only [srcCN, NE.eval, Cmp.sel_lt, Cmp.sel_eq, List.getD_cons_zero, hE.hK, hE.hnIn, hE.hc0, hE.hLb]
    unfold WireC.srcC
    have eK : WireC.KMc n p r = OW.KM n p r := rfl
    rw [hc0] at h0
    split_ifs <;> omega
  · obtain ⟨i, hi, u, hu, rfl⟩ := lev_exists n p r (Prm.J n) q (by omega) hq
    have hlev : E.tn 0 (WireC.iB n p r i + u - WireC.iB n p r 0) = i := by
      rw [hE.hlev _ (by omega)]; exact levL_getD n p r hu _ hi
    rw [WireC.srcC_at n p r hi hu]
    have hge := WireC.iB_ge n p r i
    simp only [srcCN, NE.eval, Cmp.sel_lt, Cmp.sel_eq, List.getD_cons_zero, hE.hK, hE.hnIn, hE.hc0,
      hE.hLb, hlev, hE.hiB i hi, hE.hsB i hi, hE.hnW i hi, hE.hdd i hi, hE.hph i hi]
    have eK : WireC.KMc n p r = OW.KM n p r := rfl
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel_left]
    unfold WireC.srcL
    have hdm := Nat.div_add_mod' (u - WireC.nWL n i) (AddrC.eK n p)
    simp only [PhaseC.bI, phC]
    split_ifs <;> omega

/-! ### The environment -/

/-- The numbers of the source map. -/
def prmSrcC (n p r : ℕ) : List ℕ := [OW.KM n p r, WireP.nIn n p r, WireC.iB n p r 0, OW.pLb n p r]

/-- The tables of the source map. -/
def tabSrcC (n p r : ℕ) : List (List ℕ) :=
  [levL n p (Prm.J n), (List.range (Prm.J n)).map (WireC.iB n p r), (List.range (Prm.J n)).map (WireC.sB n p r),
    (List.range (Prm.J n)).map (WireC.nWL n), (List.range (Prm.J n)).map fun i => AddrC.dL n i * AddrC.dL n i,
    (List.range (Prm.J n)).map (phC n p)]

/-- **The environment of the source map**, computed from `(n, p, r)`. -/
def envSrcC (n p r : ℕ) : Env := envG (prmSrcC n p r) [] (tabSrcC n p r) []

theorem srcCOK_envSrcC (n p r : ℕ) : SrcCOK n p r (envSrcC n p r) :=
  ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ hi => getD_map_range _ _ hi, fun _ hi => getD_map_range _ _ hi,
    fun _ hi => getD_map_range _ _ hi, fun _ hi => getD_map_range _ _ hi, fun _ hi => getD_map_range _ _ hi⟩

/-- The level table has `iB J - iB 0` entries, the input words of the levels. -/
theorem levL_length_J (n p r : ℕ) : (levL n p (Prm.J n)).length + WireC.iB n p r 0 = WireC.nC n p r :=
  levL_length n p r (Prm.J n)

/-! ### The cost -/

/-- The counted source map. -/
def srcCC (E : Env) (q : ℕ) : Cnt ℕ := srcCN.evalC E [q]

theorem srcCC_val {n p r : ℕ} {E : Env} (hE : SrcCOK n p r E) {q : ℕ} (hq : q < WireC.nC n p r) :
    (srcCC E q).val = WireC.srcC n p r q := by
  rw [srcCC, NE.evalC_val, srcCN_eval hE hq]

theorem srcCN_ob : srcCN.ob = 44 := by decide

theorem srcCN_cdA : srcCN.cdA [(1, 1)] = (6, 1) := by decide

/-- **The cost of the counted source map**: at most `44 cB Z` at every `q ≤ M`, the numbers and table
entries of the environment at most `M` and `6 M < 2^Z`. -/
theorem srcCC_cost_le {E : Env} {M Z q : ℕ} (hM : 1 ≤ M) (hE : EnvB E M) (hq : q ≤ M)
    (hZ : 6 * M ^ 1 < 2 ^ Z) : (srcCC E q).cost ≤ 44 * cB Z := by
  have hB : BndCD M [q] [(1, 1)] := by
    have := (BndCD.nil M).snoc (r := q) (x := (1, 1))
      (by show q ≤ 1 * M ^ 1; rw [pow_one, one_mul]; exact hq)
    simpa using this
  have hL := NE.lt_of_cdA hM hE.1 hB srcCN (by rw [srcCN_cdA]; exact hZ)
  have := NE.cost_le E [q] srcCN hL
  rwa [srcCN_ob] at this

end W1kSrcC

end GenS

end Refined

end LinearQuerySynthesis


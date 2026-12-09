import LinearQuerySynthesis.Consistency.Generation.Camp.W12n.Root

set_option autoImplicit false

/-!
# The generator of the column environment `envCA` at `BdA2`

The arrays of `envCA n p (rCh n p)`'s block that are not zero are written one by one (the composition
`Step`/`genOf`, `Frame.lean`):

* array `g`: the numbers `prmG` (`en_W`); array `g + 2`: the powers (`pow_W`);
* the natural tables `4 j + 1` (`prmCB`, `j < 73`, arrays `g + 5 + 8 j`) and `4 j + 3` (`prmXA`, `j < 25`, arrays
 `g + 9 + 8 j`) and the integer tables `4 k + 1` (`zprms`, `k < 10`, arrays `g + 4 + 8 k`): level tables
 (`lvTab_W` on arithmetic expressions `caE`), except `k = 6, 7` (the root numerators, `rt_W`, two scratch arrays
 `g + 3`, `g + 7` that are zero in `envCA`);
* every other array of the block is zero in `envCA` (`blk_zero`), and every table from `292` on (`envCA_zero`).

**`genCA_o`**: the current `EnvGenZAB` (with the tape) of `envCA` at `BdA2` for every `T ≥ 292`, `g ≥ 4`;
**`genCA`**: `EnvGenZAB` (the statement `hgen` takes), the same.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W12n

open Exec Gen Refined W1jB W1ga W12m D12

/--  The environment of the column stage at `r = rCh n p`. -/
abbrev ECA (n p : ℕ) : Env := WCA9.envCA n p (RS.rCh n p)

/-! ### The contents -/

/-- The values of the level expressions (the term reflected by `caE`). -/
def caV (n p r i : ℕ) : List ℕ :=
  WCA9.prmCB n p r i ++ WCA9.prmXA n p r i ++
    [2 ^ (WireC.cP n p r (WireCA.WWA n p r) i).eSc, 2 ^ (WireC.cP n p r (WireCA.WWA n p r) i).qQ,
      (WireC.cP n p r (WireCA.WWA n p r) i).k, (WireC.cP n p r (WireCA.WWA n p r) i).d,
      2 * (WireC.cP n p r (WireCA.WWA n p r) i).D, 2 ^ (WireC.cP n p r (WireCA.WWA n p r) i).bZ, 0, 0,
      2 ^ (2 * (WireC.cP n p r (WireCA.WWA n p r) i).bR),
      2 ^ ((WireC.cP n p r (WireCA.WWA n p r) i).qQ - (WireC.cP n p r (WireCA.WWA n p r) i).eM)]

theorem caE_get (n p i j : ℕ) (hj : j < 108) :
    (ge caE j).eval (asLA n p i) = (caV n p (RS.rCh n p) i).getD j 0 := by
  rw [ge_eval _ _ (by rw [caE_length]; exact hj)]
  exact congrArg (fun l => List.getD l j 0) (caE_val n p (RS.rCh n p) i)

theorem caE_ops : caE.all (fun e => decide (e.ops ≤ 1100)) = true := by decide

theorem ge_caE_ops (j : ℕ) (hj : j < 108) : (ge caE j).ops ≤ 1100 := by
  have h := List.all_eq_true.1 caE_ops _ (ge_mem (show j < caE.length by rw [caE_length]; exact hj))
  simpa using h

theorem ge_caE_lt (j : ℕ) (hj : j < 108) : ∀ n p i, i < Prm.J n → (ge caE j).Lt (asLA n p i) (ZT n p) :=
  fun n p i hi => caE_lt n p i hi _ (ge_mem (by rw [caE_length]; exact hj))

theorem caV_cb (n p r i j : ℕ) (hj : j < 73) : (caV n p r i).getD j 0 = (WCA9.prmCB n p r i).getD j 0 := by
  unfold caV
  rw [List.append_assoc, List.getD_append _ _ _ _ (by rw [WCA9.prmCB_length]; exact hj)]

theorem caV_xa (n p r i j : ℕ) (hj : j < 25) : (caV n p r i).getD (73 + j) 0 = (WCA9.prmXA n p r i).getD j 0 := by
  unfold caV
  rw [List.append_assoc, List.getD_append_right _ _ _ _ (by rw [WCA9.prmCB_length]; omega),
    WCA9.prmCB_length, show 73 + j - 73 = j by omega,
    List.getD_append _ _ _ _ (by rw [WCA9.prmXA_length]; exact hj)]

/-- The offsets of the integer entries (`k - 1`, `d - 1`, `2 D - 1`). -/
def zOff (k : ℕ) : ℤ := if k = 2 ∨ k = 3 ∨ k = 4 then 1 else 0

theorem zOff_le (k : ℕ) : (zOff k).natAbs ≤ 1 := by unfold zOff; split_ifs <;> simp

theorem caV_z (n p r i k : ℕ) (hk : k < 10) (h6 : k ≠ 6) (h7 : k ≠ 7) :
    (((caV n p r i).getD (98 + k) 0 : ℕ) : ℤ) - zOff k =
      (ColT.zprms (WireC.cP n p r (WireCA.WWA n p r) i)).getD k 0 := by
  have e : (caV n p r i).getD (98 + k) 0 =
      [2 ^ (WireC.cP n p r (WireCA.WWA n p r) i).eSc, 2 ^ (WireC.cP n p r (WireCA.WWA n p r) i).qQ,
        (WireC.cP n p r (WireCA.WWA n p r) i).k, (WireC.cP n p r (WireCA.WWA n p r) i).d,
        2 * (WireC.cP n p r (WireCA.WWA n p r) i).D, 2 ^ (WireC.cP n p r (WireCA.WWA n p r) i).bZ, 0, 0,
        2 ^ (2 * (WireC.cP n p r (WireCA.WWA n p r) i).bR),
        2 ^ ((WireC.cP n p r (WireCA.WWA n p r) i).qQ - (WireC.cP n p r (WireCA.WWA n p r) i).eM)].getD k 0 := by
    unfold caV
    rw [List.getD_append_right _ _ _ _ (by simp [WCA9.prmCB_length, WCA9.prmXA_length]),
      List.length_append, WCA9.prmCB_length, WCA9.prmXA_length, show 98 + k - (73 + 25) = k by omega]
  rw [e]
  generalize WireC.cP n p r (WireCA.WWA n p r) i = C
  unfold ColT.zprms zOff
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 8 ∨ k = 9) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [List.getD_cons_succ, List.getD_cons_zero]
  all_goals norm_num [ClC.CPar.one]

/-- The natural tables of `envCA`. -/
theorem tn_cb (n p j x : ℕ) : (ECA n p).tn (4 * j + 1) x =
    if x < Prm.J n then (WCA9.prmCB n p (RS.rCh n p) x).getD j 0 else 0 := by
  show WCA9.tnCA n p (RS.rCh n p) (4 * j + 1) x = _
  unfold WCA9.tnCA
  rw [ite_eq_right (show ¬ (4 * j + 1) % 2 = 0 by omega)]
  by_cases hx : x < Prm.J n
  · rw [ite_eq_left hx, ite_eq_left hx, ite_eq_left (show (4 * j + 1) % 4 = 1 by omega),
      show (4 * j + 1) / 4 = j by omega]
  · rw [ite_eq_right hx, ite_eq_right hx]

theorem tn_xa (n p j x : ℕ) : (ECA n p).tn (4 * j + 3) x =
    if x < Prm.J n then (WCA9.prmXA n p (RS.rCh n p) x).getD j 0 else 0 := by
  show WCA9.tnCA n p (RS.rCh n p) (4 * j + 3) x = _
  unfold WCA9.tnCA
  rw [ite_eq_right (show ¬ (4 * j + 3) % 2 = 0 by omega)]
  by_cases hx : x < Prm.J n
  · rw [ite_eq_left hx, ite_eq_left hx, ite_eq_right (show ¬ (4 * j + 3) % 4 = 1 by omega),
      show (4 * j + 3) / 4 = j by omega]
  · rw [ite_eq_right hx, ite_eq_right hx]

theorem tz_z (n p k x : ℕ) : (ECA n p).tz (4 * k + 1) x =
    if x < Prm.J n then (ColT.zprms (WireC.cP n p (RS.rCh n p) (WireCA.WWA n p (RS.rCh n p)) x)).getD k 0 else 0 := by
  show WCA9.tzCA n p (RS.rCh n p) (4 * k + 1) x = _
  unfold WCA9.tzCA
  rw [ite_eq_right (show ¬ (4 * k + 1) % 2 = 0 by omega)]
  by_cases hx : x < Prm.J n
  · rw [ite_eq_left hx, ite_eq_left hx, ite_eq_left (show (4 * k + 1) % 4 = 1 by omega),
      show (4 * k + 1) / 4 = k by omega]
  · rw [ite_eq_right hx, ite_eq_right hx]

theorem TabW.congr {F G : ℕ → ℕ → ℕ → ℤ} (h : TabW F) (e : ∀ n p i, F n p i = G n p i) : TabW G := by
  have : F = G := funext fun n => funext fun p => funext fun i => e n p i
  subst this; exact h

theorem TabWS.congr {F G : ℕ → ℕ → ℕ → ℤ} (h : TabWS F) (e : ∀ n p i, F n p i = G n p i) : TabWS G := by
  have : F = G := funext fun n => funext fun p => funext fun i => e n p i
  subst this; exact h

/-- The writers of the level tables, array by array. -/
theorem W_cb (g j : ℕ) (hj : j < 73) : TabW (fun n p i => blk (ECA n p) g (g + 5 + 8 * j) i) := by
  refine (lvTab_W (ge caE j) 0 (by simp) (ge_caE_ops j (by omega)) (ge_caE_lt j (by omega))).congr ?_
  intro n p i
  rw [show g + 5 + 8 * j = g + 3 + 2 * (4 * j + 1) by ring, blk_tn, tn_cb]
  unfold lvF
  by_cases hi : i < Prm.J n
  · rw [ite_eq_left hi, ite_eq_left hi, caE_get n p i j (by omega), caV_cb _ _ _ _ _ hj, sub_zero]
  · rw [ite_eq_right hi, ite_eq_right hi]; rfl

theorem W_xa (g j : ℕ) (hj : j < 25) : TabW (fun n p i => blk (ECA n p) g (g + 9 + 8 * j) i) := by
  refine (lvTab_W (ge caE (73 + j)) 0 (by simp) (ge_caE_ops _ (by omega)) (ge_caE_lt _ (by omega))).congr ?_
  intro n p i
  rw [show g + 9 + 8 * j = g + 3 + 2 * (4 * j + 3) by ring, blk_tn, tn_xa]
  unfold lvF
  by_cases hi : i < Prm.J n
  · rw [ite_eq_left hi, ite_eq_left hi, caE_get n p i _ (by omega), caV_xa _ _ _ _ _ hj, sub_zero]
  · rw [ite_eq_right hi, ite_eq_right hi]; rfl

theorem W_z (g k : ℕ) (hk : k < 10) (h6 : k ≠ 6) (h7 : k ≠ 7) :
    TabW (fun n p i => blk (ECA n p) g (g + 4 + 8 * k) i) := by
  refine (lvTab_W (ge caE (98 + k)) (zOff k) (zOff_le k) (ge_caE_ops _ (by omega))
    (ge_caE_lt _ (by omega))).congr ?_
  intro n p i
  rw [show g + 4 + 8 * k = g + 2 + 2 * (4 * k + 1) by ring, blk_tz, tz_z]
  unfold lvF
  by_cases hi : i < Prm.J n
  · rw [ite_eq_left hi, ite_eq_left hi, caE_get n p i _ (by omega), caV_z _ _ _ _ _ hk h6 h7]
  · rw [ite_eq_right hi, ite_eq_right hi]

theorem W_rt (g : ℕ) (im : Bool) :
    TabWS (fun n p i => blk (ECA n p) g (g + 4 + 8 * (if im then 7 else 6)) i) := by
  refine (rt_W im).congr ?_
  intro n p i
  rw [show g + 4 + 8 * (if im then 7 else 6) = g + 2 + 2 * (4 * (if im then 7 else 6) + 1) by ring, blk_tz, tz_z]
  unfold rtF
  by_cases hi : i < Prm.J n
  · rw [ite_eq_left hi, ite_eq_left hi]
    cases im
    · rfl
    · rfl
  · rw [ite_eq_right hi, ite_eq_right hi]

/-! ### The composition -/

/-- The arrays `g + o + 8 j`, `j < m`. -/
def Fam (g o m B : ℕ) : Prop := g + o ≤ B ∧ B < g + o + 8 * m ∧ (B - (g + o)) % 8 = 0

/-- **A family of arrays `g + o + 8 j`, `j < m`, one after the other.** -/
theorem Step.fam {E : ℕ → ℕ → Env} {g o : ℕ} {D0 : ℕ → Prop} :
    ∀ m, o + 8 * m ≤ 593 → (∀ j < m, ¬ D0 (g + o + 8 * j)) →
      (∀ j < m, TabW (fun n p i => blk (E n p) g (g + o + 8 * j) i)) →
      Step g (sig E g D0) (sig E g (fun B => D0 B ∨ Fam g o m B))
  | 0, _, _, _ => Step.congrD (fun B => ⟨fun h => Or.inl h, fun h => h.elim id (fun h => by unfold Fam at h; omega)⟩)
      (Step.refl g _)
  | m + 1, hm, hD, hW => by
    refine Step.trans (Step.fam m (by omega) (fun j hj => hD j (by omega)) (fun j hj => hW j (by omega))) ?_
    refine Step.congrD (fun B => ?_) (Step.tab (A := g + o + 8 * m) (hW m (by omega)) (by omega) (by omega) ?_
      (fun n p i => rfl))
    · unfold Fam; constructor
      · rintro ((h | h) | h)
        · exact Or.inl h
        · exact Or.inr (by omega)
        · exact Or.inr (by omega)
      · rintro (h | h)
        · exact Or.inl (Or.inl h)
        · by_cases hB : B = g + o + 8 * m
          · exact Or.inr hB
          · exact Or.inl (Or.inr (by omega))
    · rintro (h | h)
      · exact hD m (by omega) h
      · unfold Fam at h; omega

/-- **The arrays written.** -/
def Dca (g B : ℕ) : Prop :=
  B = g ∨ B = g + 2 ∨ Fam g 5 73 B ∨ Fam g 9 25 B ∨ Fam g 4 6 B ∨ Fam g 68 2 B ∨ B = g + 52 ∨ B = g + 60

/-- **The block of `envCA` from the zero block.** -/
theorem step_all (g : ℕ) : Step g (fun _ _ _ _ => 0) (sig ECA g (Dca g)) := by
  rw [← sig_none ECA g]
  have s1 := Step.tab (E := ECA) (g := g) (A := g) (D := fun _ => False) en_W le_rfl (by omega) (by simp)
    (fun n p i => (blk_en _ _ _).symm)
  have s2 := Step.tab (E := ECA) (g := g) (A := g + 2) (D := fun B => False ∨ B = g) pow_W (by omega) (by omega)
    (by simp only [false_or]; omega) (fun n p i => by rw [show g + 2 = g + 2 + 2 * 0 by ring, blk_tz])
  have s3 := Step.fam (E := ECA) (g := g) (o := 5) (D0 := fun B => (False ∨ B = g) ∨ B = g + 2) 73 (by norm_num)
    (fun j _ => by simp only [false_or, not_or]; omega) (fun j hj => W_cb g j hj)
  have s4 := Step.fam (E := ECA) (g := g) (o := 9)
    (D0 := fun B => ((False ∨ B = g) ∨ B = g + 2) ∨ Fam g 5 73 B) 25 (by norm_num)
    (fun j _ => by unfold Fam; simp only [false_or, not_or]; omega) (fun j hj => W_xa g j hj)
  have s5 := Step.fam (E := ECA) (g := g) (o := 4)
    (D0 := fun B => (((False ∨ B = g) ∨ B = g + 2) ∨ Fam g 5 73 B) ∨ Fam g 9 25 B) 6 (by norm_num)
    (fun j _ => by unfold Fam; simp only [false_or, not_or]; omega) (fun j hj => W_z g j (by omega) (by omega) (by omega))
  have s6 := Step.fam (E := ECA) (g := g) (o := 68)
    (D0 := fun B => ((((False ∨ B = g) ∨ B = g + 2) ∨ Fam g 5 73 B) ∨ Fam g 9 25 B) ∨ Fam g 4 6 B) 2 (by norm_num)
    (fun j _ => by unfold Fam; simp only [false_or, not_or]; omega)
    (fun j hj => by
      have h := W_z g (8 + j) (by omega) (by omega) (by omega)
      rw [show g + 4 + 8 * (8 + j) = g + 68 + 8 * j by ring] at h
      exact h)
  have s7 := Step.tabS (E := ECA) (g := g) (A := g + 52) (A₁ := g + 3) (A₂ := g + 7)
    (D := fun B => (((((False ∨ B = g) ∨ B = g + 2) ∨ Fam g 5 73 B) ∨ Fam g 9 25 B) ∨ Fam g 4 6 B) ∨
      Fam g 68 2 B) (W_rt g false) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by unfold Fam; simp only [false_or, not_or]; omega)
    (by unfold Fam; simp only [false_or, not_or]; omega) (by unfold Fam; simp only [false_or, not_or]; omega)
    (fun n p i => rfl)
  have s8 := Step.tabS (E := ECA) (g := g) (A := g + 60) (A₁ := g + 3) (A₂ := g + 7)
    (D := fun B => ((((((False ∨ B = g) ∨ B = g + 2) ∨ Fam g 5 73 B) ∨ Fam g 9 25 B) ∨ Fam g 4 6 B) ∨
      Fam g 68 2 B) ∨ B = g + 52) (W_rt g true) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by unfold Fam; simp only [false_or, not_or]; omega)
    (by unfold Fam; simp only [false_or, not_or]; omega) (by unfold Fam; simp only [false_or, not_or]; omega)
    (fun n p i => rfl)
  refine Step.congrD (fun B => ?_) (((((((s1.trans s2).trans s3).trans s4).trans s5).trans s6).trans s7).trans s8)
  unfold Dca; simp only [false_or]; tauto

/-- **Every array of the block outside the written ones is zero in `envCA`.** -/
theorem blk_zero (n p g A i : ℕ) (hA : g ≤ A) (hA' : A < g + 586) (hD : ¬ Dca g A) :
    blk (ECA n p) g A i = 0 := by
  unfold Dca Fam at hD
  unfold blk
  rw [ite_eq_right (show ¬ A = g by omega)]
  by_cases h1 : A = g + 1
  · rw [ite_eq_left h1]; rfl
  rw [ite_eq_right h1]
  by_cases hpar : (A - g) % 2 = 0
  · rw [ite_eq_left hpar]
    show WCA9.tzCA n p (RS.rCh n p) ((A - g - 2) / 2) i = 0
    unfold WCA9.tzCA WCA9.tabCA
    split_ifs with h2 h3 h4 h5
    · omega
    · rfl
    · by_cases hk : (A - g - 2) / 2 / 4 < 10
      · omega
      · exact List.getD_eq_default _ _ (by simp only [ColT.zprms, List.length_cons, List.length_nil]; omega)
    · rfl
    · rfl
  · rw [ite_eq_right hpar]
    show ((WCA9.tnCA n p (RS.rCh n p) ((A - g - 3) / 2) i : ℕ) : ℤ) = 0
    unfold WCA9.tnCA
    split_ifs with h2 h3 h4
    · rfl
    · by_cases hk : (A - g - 3) / 2 / 4 < 73
      · omega
      · rw [List.getD_eq_default _ _ (by rw [WCA9.prmCB_length]; omega)]; rfl
    · by_cases hk : (A - g - 3) / 2 / 4 < 25
      · omega
      · rw [List.getD_eq_default _ _ (by rw [WCA9.prmXA_length]; omega)]; rfl
    · rfl

/--  **The generator of `envCA`, in the current form (with the tape).** -/
theorem genCA_o (T : ℕ) (hT : 292 ≤ T) (g : ℕ) :
    EnvGenZABo BdA2 (fun n p _ => WCA9.envCA n p (RS.rCh n p)) g T :=
  genOf (E := ECA) hT (step_all g) (fun n p A hA hA' hD i => blk_zero n p g A i hA hA' hD)
    (fun n p t ht i => WCA9.envCA_zero n p _ t (by omega) i)

/--
 **The generator of the column environment at `BdA2`** (the hypothesis `hgen` of `tmplV2_col`,
`stageInV2_col`, `tmplV_col`).
-/
theorem genCA (T : ℕ) (hT : 292 ≤ T) :
    ∀ g, 4 ≤ g → W1jB.EnvGenZAB BdA2 (fun n p _ => WCA9.envCA n p (RS.rCh n p)) g T :=
  fun g _ => (genCA_o T hT g).toZAB

/--
 **Stronger: the generator without the input promise** (`EnvGenZB`; the program reads only `n, p` in
registers `0, 1`, never the input cells of array `0`). `genOf`'s proof (`Frame.lean`) without the promise.
-/
theorem genCA_B (T : ℕ) (hT : 292 ≤ T) (g : ℕ) :
    W1jB.EnvGenZB BdA2 (fun n p _ => WCA9.envCA n p (RS.rCh n p)) g T := by
  classical
  obtain ⟨P, K, hP⟩ := step_all g
  refine ⟨P, K, fun b a Zi hb ha hg hZ n p Uin s hs => ?_⟩
  obtain ⟨h0, h1, _, h3⟩ := hs
  -- Keep the step's tape-preservation conjunct `k4`.
  obtain ⟨⟨k1, k2, k3, k4⟩, kc⟩ := hP b a Zi hb (by omega) hZ n p s
    ⟨h0, h1, fun A hA hA' i => h3 A hA (by omega) i⟩
  have hblk : ∀ A, g ≤ A → A < g + 586 → ∀ i, ((P b a).run s).val.arr A i = blk (ECA n p) g A i :=
    fun A hA hA' i => by
    rw [k1 A hA hA' i]
    by_cases hDA : Dca g A
    · simp [sig, hDA]
    · simp [sig, hDA, blk_zero n p g A i hA hA' hDA]
  have hz := fun t (ht : 292 ≤ t) i => WCA9.envCA_zero n p (RS.rCh n p) t ht i
  have hEA : EnvAt ((P b a).run s).val g T (ECA n p) := by
    refine ⟨fun i => by rw [hblk g le_rfl (by omega) i, blk_en], fun i => by
      rw [hblk (g + 1) (by omega) (by omega) i, blk_ez], fun t ht i => ?_, fun t ht i => hz t (by omega) i⟩
    by_cases ht292 : t < 292
    · rw [hblk (g + 2 + 2 * t) (by omega) (by omega) i, blk_tz,
        hblk (g + 3 + 2 * t) (by omega) (by omega) i, blk_tn]
      exact ⟨rfl, rfl⟩
    · obtain ⟨z1, z2⟩ := hz t (by omega) i
      rw [k3 (g + 2 + 2 * t) (by omega) (Or.inr (by omega)), k3 (g + 3 + 2 * t) (by omega) (Or.inr (by omega)),
        h3 (g + 2 + 2 * t) (by omega) (by omega), h3 (g + 3 + 2 * t) (by omega) (by omega), z1, z2]
      simp
  exact ⟨⟨hEA, k2, fun A hA hA' => k3 A hA (by omega), k4⟩, kc⟩


end W12n

end IBC

end LinearQuerySynthesis


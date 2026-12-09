import LinearQuerySynthesis.Consistency.UniformQGen.TwinNum.P_TW11PtT

set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
The numberings of the mixed exchange, the label exchange and the degree test of stage `i + 1`,
relabelled to TwinLX's local wires, as runs: the data wires are wires of the column/row registers
(`νc`, `νr`) or of the encoder (`num`), the ancillas a part of the stage pool.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

namespace TW11

open IBC IBC.LP IBC.LP.TW11 Elem Elem.GenQ NatW PrepGW PrepG TwinRC TwinLX LX CopyW

section F

variable (n p i : ℕ)

/-- The chain's preparation parameters. -/
abbrev ppC : PPar := ppW (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)

/-- `nuMx` at the canonical numbering of stage `i + 1`. -/
noncomputable def mxF := nuMx (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p)
  (fieldDeg n) (Prm.K₁ n p) (WRE n p i) (WPE n p) (ιSE n p) ((num : WL n p (i + 1) → ℕ) ∘ poolInl)

/-- `nuDc` at the canonical numbering of stage `i + 1`. -/
noncomputable def dcF := nuDc (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p)
  (fieldDeg n) (Prm.K₁ n p) (WRE n p i) (WPE n p) (ιSE n p) ((num : WL n p (i + 1) → ℕ) ∘ poolInl)

/-- `nuDt` at the canonical numbering of stage `i + 1`. -/
noncomputable def dtF := nuDt (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p)
  (fieldDeg n) (Prm.K₁ n p) (WRE n p i) (WPE n p) (ιSE n p) ((num : WL n p (i + 1) → ℕ) ∘ poolInl)

theorem mxF_inl (x : PW (MixW (Prm.K₁ n p) (Prm.K₁ n p)) (ppC n p)) :
    mxF n p i (Sum.inl x) = νc n p i (Sum.inl (Sum.inl x)) := rfl

theorem dcF_inl (x : PW (Fin (Prm.K₁ n p)) (ppC n p)) :
    dcF n p i (Sum.inl x) = νr n p i (Sum.inl (Sum.inl x)) := rfl

theorem mxF_inr (a : LX.LPMixA (ppC n p) (Prm.K₁ n p) (Prm.K₁ n p) (Nat.clog 2 (Prm.L n p + 1))) :
    mxF n p i (Sum.inr a) = oPrep n p i + prepN n p + num a := by
  have e1 : mxF n p i (Sum.inr a) = num (Sum.inr (Sum.inl (pxMx (ιSE n p) a)) : WL n p (i + 1)) := rfl
  rw [e1]
  simp only [num_inr, num_inl, pxMx, ιSE, Function.Embedding.coeFn_mk, oPrep, prepN]
  omega

theorem dcF_inr (a : LX.LPDecA (ppC n p)) :
    dcF n p i (Sum.inr a) = oPrep n p i + prepN n p +
      Enum.card (LX.LPMixA (ppC n p) (Prm.K₁ n p) (Prm.K₁ n p) (Nat.clog 2 (Prm.L n p + 1))) + num a := by
  have e1 : dcF n p i (Sum.inr a) = num (Sum.inr (Sum.inl (pxDc (ιSE n p) a)) : WL n p (i + 1)) := rfl
  rw [e1]
  simp only [num_inr, num_inl, pxDc, ιSE, Function.Embedding.coeFn_mk, oPrep, prepN, ppC]
  omega

theorem dtF_inr (a : LX.LDtA (estar (Prm.L n p)) (Prm.K₁ n p)) :
    dtF n p i (Sum.inr a) = Enum.card (WRE n p (i + 1)) +
      Enum.card (TPoolX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)) + num a := by
  have e1 : dtF n p i (Sum.inr a) = num (Sum.inr (Sum.inl (pxDt (ιSE n p) a)) : WL n p (i + 1)) := rfl
  rw [e1]
  simp only [num_inr, num_inl, pxDt, ιSE, Function.Embedding.coeFn_mk]
  omega

end F

/-! ### The data wires, for an opaque numbering -/

section Data

variable {K q Kh r β : ℕ}

theorem mixData {P : Type} (g : PW (MixW K K) (ppW K q Kh r β) ⊕ P → ℕ) {B E0 : ℕ}
    (hd1 : ∀ j : Fin K, g (.inl (.inl (.inl (.inl (.inl j))))) = E0 + j)
    (hd2 : ∀ j : Fin K, g (.inl (.inl (.inl (.inl (.inr j))))) = E0 + K + j)
    (hd3 : ∀ u : Fin 1, g (.inl (.inl (.inl (.inr u)))) = E0 + K + K + (u : ℕ))
    (hl : ∀ j : Fin K, g (.inl (.inl (.inr (.inl j)))) = B + j) :
    List.ofFn (fun j : Fin (1 * pMixN (ppW K q Kh r β) K K) =>
      g (pMixInF (ppW K q Kh r β) K K ⟨j, by have := j.2; simp only [one_mul] at this; exact this⟩)) =
      runsN [(E0, K), (E0 + K, K), (E0 + K + K, 1), (B, K)] := by
  refine tab_eq_runs _ _ (by
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, pMixN, ppW]; omega) (fun j => ?_)
  have hj := j.2
  have hN : pMixN (ppW K q Kh r β) K K = K + K + 1 + K := rfl
  have hv : ((⟨(j : ℕ), by omega⟩ : Fin (pMixN (ppW K q Kh r β) K K)) : ℕ) = (j : ℕ) := rfl
  rw [runsN_getD, runsN_getD, runsN_getD, runsN_getD]
  unfold pMixInF
  split_ifs <;> first
    | (refine (hd1 _).trans ?_; tw11_close)
    | (refine (hd2 _).trans ?_; tw11_close)
    | (refine (hd3 _).trans ?_; tw11_close)
    | (refine (hl _).trans ?_; tw11_close)
    | tw11_close

theorem decData {P : Type} (g : PW (Fin K) (ppW K q Kh r β) ⊕ P → ℕ) {B : ℕ}
    (hx : ∀ j : Fin K, g (.inl (.inl (.inl j))) = (j : ℕ))
    (hl : ∀ j : Fin K, g (.inl (.inl (.inr (.inl j)))) = B + j) :
    List.ofFn (fun j : Fin (2 * (ppW K q Kh r β).K₁) =>
      g (pDecInF (ppW K q Kh r β) ⟨j, by have := j.2; omega⟩)) = runsN [(0, K), (B, K)] := by
  refine tab_eq_runs _ _ (by
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ppW]; omega) (fun j => ?_)
  have hj := j.2
  have hK : (ppW K q Kh r β).K₁ = K := rfl
  have hv : ((⟨(j : ℕ), by omega⟩ : Fin ((ppW K q Kh r β).K₁ + (ppW K q Kh r β).K₁)) : ℕ) = (j : ℕ) := rfl
  rw [runsN_getD, runsN_getD]
  unfold pDecInF
  split_ifs <;> first
    | (refine (hx _).trans ?_; tw11_close)
    | (refine (hl _).trans ?_; tw11_close)
    | tw11_close

theorem dtData {L nR mb : ℕ} {P' : Type} (f : EWX K q Kh r β L nR mb ⊕ P' → ℕ) {c1 c2 c3 : ℕ}
    (hg : ∀ (u : ℕ) (hu : u < estar L), f (.inl (.inr (.inl (.inl (.inl (.inl ⟨u, hu⟩)))))) = c1 + u)
    (hd : ∀ j : Fin mb, f (.inl (.inr (.inl (.inl (.inr (.inl j)))))) = c2 + j)
    (hf : f (.inl (.inr (.inr (.inr 0)))) = c3) :
    List.ofFn (fun j : Fin (1 * (estar L + mb + 1)) =>
      f (dtInXF K q Kh r β L nR mb ⟨j, by have := j.2; omega⟩)) =
      runsN [(c1, estar L), (c2, mb), (c3, 1)] := by
  refine tab_eq_runs _ _ (by
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) (fun j => ?_)
  have hj := j.2
  have hv : ((⟨(j : ℕ), by omega⟩ : Fin (estar L + mb + 1)) : ℕ) = (j : ℕ) := rfl
  rw [runsN_getD, runsN_getD, runsN_getD]
  unfold dtInXF
  split_ifs <;> first
    | (refine (hg _ _).trans ?_; tw11_close)
    | (refine (hd _).trans ?_; tw11_close)
    | (refine hf.trans ?_; tw11_close)
    | tw11_close

end Data

/-! ### The three tables as runs -/

section Tab

variable (n p i : ℕ)

theorem dtF_grid (u : ℕ) (hu : u < estar (Prm.L n p)) :
    dtF n p i (.inl (.inr (.inl (.inl (.inl (.inl ⟨u, hu⟩)))))) = Prm.K₁ n p + u := rfl

theorem dtF_deg (j : Fin (Prm.K₁ n p)) :
    dtF n p i (.inl (.inr (.inl (.inl (.inr (.inl j)))))) = Prm.K₁ n p + gN n p + j := by
  have e : dtF n p i (.inl (.inr (.inl (.inl (.inr (.inl j)))))) = Prm.K₁ n p + (gN n p + j) := rfl
  rw [e]; omega

theorem dtF_flag : dtF n p i (.inl (.inr (.inr (.inr 0)))) = oRS n p + swxN n p := by
  have e : dtF n p i (.inl (.inr (.inr (.inr 0)))) =
      Prm.K₁ n p + (((gN n p + (Prm.K₁ n p + Prm.K₁ n p)) + (1 + swxN n p)) + (swxN n p + 0)) := rfl
  rw [e]; simp only [oRS, oCS, oE]; omega

theorem tabMx_runs :
    (Enum.labels (TwinLX.LocW (LX.lpMixWd (ppC n p) (Prm.K₁ n p) (Prm.K₁ n p))
      (pMixN (ppC n p) (Prm.K₁ n p) (Prm.K₁ n p)) 1
      (LX.lpMixG (ppC n p) (Prm.K₁ n p) (Prm.K₁ n p) (Nat.clog 2 (Prm.L n p + 1))))).map
      (mxF n p i ∘ Sum.elim (LX.lpMixIn (ppC n p) (Prm.K₁ n p) (Prm.K₁ n p)) Sum.inr) =
    runsN [(oE n p, Prm.K₁ n p), (oE n p + Prm.K₁ n p, Prm.K₁ n p), (oE n p + Prm.K₁ n p + Prm.K₁ n p, 1),
      (oCS n p, Prm.K₁ n p),
      (oPrep n p i + prepN n p,
        Enum.card (LX.LPMixA (ppC n p) (Prm.K₁ n p) (Prm.K₁ n p) (Nat.clog 2 (Prm.L n p + 1))))] := by
  rw [labels_sum (A := Fin (1 * pMixN (ppC n p) (Prm.K₁ n p) (Prm.K₁ n p)))
    (B := LX.LPMixA (ppC n p) (Prm.K₁ n p) (Prm.K₁ n p) (Nat.clog 2 (Prm.L n p + 1))), List.map_append,
    List.map_map, List.map_map, labels_fin,
    show ∀ a b c d e : ℕ × ℕ, runsN [a, b, c, d, e] = runsN [a, b, c, d] ++ runsN [e] from
      fun a b c d e => by simp [runsN]]
  refine congrArg₂ (· ++ ·) ?_ ?_
  · rw [← List.ofFn_eq_map]
    exact mixData (mxF n p i) (fun j => (mxF_inl n p i _).trans (νc_d1 n p i j))
      (fun j => (mxF_inl n p i _).trans (νc_d2 n p i j)) (fun u => (mxF_inl n p i _).trans (νc_d3 n p i u))
      (fun j => (mxF_inl n p i _).trans (νc_w1 n p i j))
  · rw [runsN_single]
    exact tab_num_of _ _ (fun a => mxF_inr n p i a)

theorem tabDc_runs :
    (Enum.labels (TwinLX.LocW ((ppC n p).K₁ + 2) (ppC n p).K₁ 2 (LX.lpDecG (ppC n p)))).map
      (dcF n p i ∘ Sum.elim (LX.lpDecIn (ppC n p)) Sum.inr) =
    runsN [(0, Prm.K₁ n p), (oRS n p, Prm.K₁ n p),
      (oPrep n p i + prepN n p +
        Enum.card (LX.LPMixA (ppC n p) (Prm.K₁ n p) (Prm.K₁ n p) (Nat.clog 2 (Prm.L n p + 1))),
        Enum.card (LX.LPDecA (ppC n p)))] := by
  rw [labels_sum (A := Fin (2 * (ppC n p).K₁)) (B := LX.LPDecA (ppC n p)), List.map_append,
    List.map_map, List.map_map, labels_fin, runsN_3]
  refine congrArg₂ (· ++ ·) ?_ ?_
  · rw [← List.ofFn_eq_map]
    exact decData (dcF n p i) (fun j => (dcF_inl n p i _).trans (νr_x n p i j))
      (fun j => (dcF_inl n p i _).trans (νr_w1 n p i j))
  · rw [runsN_single]
    exact tab_num_of _ _ (fun a => dcF_inr n p i a)

theorem tabDt_runs :
    (Enum.labels (TwinLX.LocW (estar (Prm.L n p) + Prm.K₁ n p + 4) (estar (Prm.L n p) + Prm.K₁ n p + 1) 1
      (LX.ldtG (estar (Prm.L n p)) (Prm.K₁ n p)))).map
      (dtF n p i ∘ Sum.elim (dtInX1 (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)
        (Prm.L n p) (fieldDeg n) (Prm.K₁ n p)) Sum.inr) =
    runsN [(Prm.K₁ n p, estar (Prm.L n p)), (Prm.K₁ n p + gN n p, Prm.K₁ n p), (oRS n p + swxN n p, 1),
      (Enum.card (WRE n p (i + 1)) +
        Enum.card (TPoolX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)),
        Enum.card (LX.LDtA (estar (Prm.L n p)) (Prm.K₁ n p)))] := by
  rw [labels_sum (A := Fin (1 * (estar (Prm.L n p) + Prm.K₁ n p + 1)))
    (B := LX.LDtA (estar (Prm.L n p)) (Prm.K₁ n p)), List.map_append, List.map_map, List.map_map,
    labels_fin,
    show ∀ a b c d : ℕ × ℕ, runsN [a, b, c, d] = runsN [a, b, c] ++ runsN [d] from
      fun a b c d => by simp [runsN]]
  refine congrArg₂ (· ++ ·) ?_ ?_
  · rw [← List.ofFn_eq_map]
    exact dtData (dtF n p i) (dtF_grid n p i) (dtF_deg n p i) (dtF_flag n p i)
  · rw [runsN_single]
    exact tab_num_of _ _ (fun a => dtF_inr n p i a)

end Tab

/-! ### The twins -/

local infixl:65 " +ₑ " => Ex.add
local infixl:70 " *ₑ " => Ex.mul
local notation "ℓ" k => Ex.c k

def RMx : List (Ex × Ex) :=
  [(eOE, eK), (eOE +ₑ eK, eK), (eOE +ₑ eK +ₑ eK, ℓ 1), (eOCS, eK), (eOPrep +ₑ ePr, sv 23)]
def RDc : List (Ex × Ex) := [(ℓ 0, eK), (eORS, eK), (eOPrep +ₑ ePr +ₑ sv 23, sv 24)]
def RDt : List (Ex × Ex) :=
  [(eK, eE), (eK +ₑ eG, eK), (eORS +ₑ eSWX, ℓ 1), ((eI +ₑ ℓ 1) *ₑ eEw +ₑ eW0 +ₑ eTp, eDt)]

macro "tw11_norm2" : tactic => `(tactic| (
    simp only [oCS, oE, oRS, swxN, oPrep, prepN, gN_eq, KW_eq, kwN_eq, cardWRE_succ]
    rfl))

theorem lt_of_mem_map {α : Type} (f : α → ℕ) (N : ℕ) (hf : ∀ a, f a < N) (l : List α) :
    ∀ z ∈ encL (l.map f), ∃ x : ℕ, z = (x : ℤ) ∧ x < N := by
  intro z hz
  obtain ⟨x, hx, e1⟩ := List.mem_map.1 hz
  obtain ⟨a, _, e2⟩ := List.mem_map.1 hx
  exact ⟨x, e1.symm, e2 ▸ hf a⟩

section Eq

variable (n p i : ℕ)

theorem nuMxT_eq : nuMxT n p i = encL ((Enum.labels (TwinLX.LocW (LX.lpMixWd (ppC n p) (Prm.K₁ n p) (Prm.K₁ n p))
      (pMixN (ppC n p) (Prm.K₁ n p) (Prm.K₁ n p)) 1
      (LX.lpMixG (ppC n p) (Prm.K₁ n p) (Prm.K₁ n p) (Nat.clog 2 (Prm.L n p + 1))))).map
      (mxF n p i ∘ Sum.elim (LX.lpMixIn (ppC n p) (Prm.K₁ n p) (Prm.K₁ n p)) Sum.inr)) := rfl

theorem nuDcT_eq : nuDcT n p i = encL ((Enum.labels (TwinLX.LocW ((ppC n p).K₁ + 2) (ppC n p).K₁ 2
      (LX.lpDecG (ppC n p)))).map (dcF n p i ∘ Sum.elim (LX.lpDecIn (ppC n p)) Sum.inr)) := rfl

theorem nuDtT_eq : nuDtT n p i = encL ((Enum.labels (TwinLX.LocW (estar (Prm.L n p) + Prm.K₁ n p + 4)
      (estar (Prm.L n p) + Prm.K₁ n p + 1) 1 (LX.ldtG (estar (Prm.L n p)) (Prm.K₁ n p)))).map
      (dtF n p i ∘ Sum.elim (dtInX1 (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)
        (Prm.L n p) (fieldDeg n) (Prm.K₁ n p)) Sum.inr)) := rfl

theorem mxF_lt (w) : mxF n p i w < Enum.card (WL n p (i + 1)) := by unfold mxF nuMx; exact num_lt _
theorem dcF_lt (w) : dcF n p i w < Enum.card (WL n p (i + 1)) := by unfold dcF nuDc; exact num_lt _
theorem dtF_lt (w) : dtF n p i w < Enum.card (WL n p (i + 1)) := by unfold dtF nuDt; exact num_lt _

end Eq

/-- **Iface3 `nuMxT_twin`.** -/
theorem nuMxT_twin : NPITwin fun n p i _ => nuMxT n p i :=
  tab_twin RMx _ (by decide) (by decide)
    (fun n p i _ => by
      rw [nuMxT_eq, tabMx_runs]; refine congrArg (fun L => encL (runsN L)) ?_; tw11_norm2)
    (fun n p i _ => by rw [nuMxT_eq]; exact lt_of_mem_map _ _ (fun a => mxF_lt n p i _) _)

/-- **Iface3 `nuDcT_twin`.** -/
theorem nuDcT_twin : NPITwin fun n p i _ => nuDcT n p i :=
  tab_twin RDc _ (by decide) (by decide)
    (fun n p i _ => by
      rw [nuDcT_eq, tabDc_runs]; refine congrArg (fun L => encL (runsN L)) ?_; tw11_norm2)
    (fun n p i _ => by rw [nuDcT_eq]; exact lt_of_mem_map _ _ (fun a => dcF_lt n p i _) _)

/-- **Iface3 `nuDtT_twin`.** -/
theorem nuDtT_twin : NPITwin fun n p i _ => nuDtT n p i :=
  tab_twin RDt _ (by decide) (by decide)
    (fun n p i _ => by
      rw [nuDtT_eq, tabDt_runs]; refine congrArg (fun L => encL (runsN L)) ?_; tw11_norm2)
    (fun n p i _ => by rw [nuDtT_eq]; exact lt_of_mem_map _ _ (fun a => dtF_lt n p i _) _)

end TW11

end GenA2

end RS

end Refined

end LinearQuerySynthesis


import LinearQuerySynthesis.Consistency.UniformQGen.TwinNum.Iface4D
import LinearQuerySynthesis.Consistency.UniformQGen.TwinNum.P_TW11Lab

set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
`NuSpec K q Kh r β WT ν B P`: the numbering `ν` of the preparation's wires puts the scratch (label,
record, padding word, offset, flag, workspace) at `B, B + 1, …` and the ancillas `PrepA` at `P + num`.
Under it each table family `pt* K q Kh r β WT ν` (e.g., `ptOff`, `ptTgL`, proved by `ptOff_eq`, `ptTgL_eq`) is `encL (runsN …)` of explicit runs (`pt*_eq`, e.g. `ptOff_eq`). Both
numberings of stage `i + 1` satisfy it (`νc` with `B = oCS`, `νr` with `B = oRS`, file `P_TW11PtT`).
-/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

namespace TW11

open IBC IBC.LP Elem Elem.GenQ NatW PrepGW PrepG TwinRC TwinLX LX CopyW

/-! ### Runs read pointwise -/

theorem range'_getD {a l j : ℕ} (h : j < l) : (List.range' a l).getD j 0 = a + j := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_range' h]; simp

theorem runsN_getD (a l : ℕ) (rs : List (ℕ × ℕ)) (j : ℕ) :
    (runsN ((a, l) :: rs)).getD j 0 = if j < l then a + j else (runsN rs).getD (j - l) 0 := by
  rw [runsN_cons]
  split_ifs with h
  · rw [List.getD_append _ _ _ _ (by rw [List.length_range']; exact h), range'_getD h]
  · rw [List.getD_append_right _ _ _ _ (by rw [List.length_range']; omega), List.length_range']

theorem runsN_single (a l : ℕ) : runsN [(a, l)] = List.range' a l := by simp [runsN]

theorem runsN_3 (x y z : ℕ × ℕ) : runsN [x, y, z] = runsN [x, y] ++ runsN [z] := by simp [runsN]

@[simp] theorem num_unit : num () = 0 := rfl

/-- **A table over `Fin m` given pointwise by its runs.** -/
theorem tab_eq_runs {m : ℕ} (f : Fin m → ℕ) (rs : List (ℕ × ℕ)) (hm : (rs.map Prod.snd).sum = m)
    (hf : ∀ j : Fin m, f j = (runsN rs).getD j 0) : List.ofFn f = runsN rs := by
  apply List.ext_getElem
  · rw [List.length_ofFn, length_runsN, hm]
  · intro k h1 h2
    rw [List.getElem_ofFn, hf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
    rfl

theorem tab_eq_runs' {m : ℕ} (f : Fin m → ℕ) (rs : List (ℕ × ℕ)) (hm : (rs.map Prod.snd).sum = m)
    (hf : ∀ j : Fin m, f j = (runsN rs).getD j 0) : (List.finRange m).map f = runsN rs := by
  rw [← List.ofFn_eq_map]; exact tab_eq_runs f rs hm hf

/-- **Rows of a padding**: `(i, j) ↦ c + (j + b i)` over `Fin a × Fin b`, row by row, is a run. -/
theorem tab_rows (b c : ℕ) : ∀ a : ℕ,
    (List.finRange a).flatMap (fun i : Fin a => (List.finRange b).map fun j : Fin b => c + ((j : ℕ) + b * i)) =
      List.range' c (a * b)
  | 0 => by simp
  | a + 1 => by
    rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_map]
    simp only [Function.comp_def, Fin.val_castSucc]
    rw [tab_rows b c a]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Fin.val_last]
    have e : (List.finRange b).map (fun j : Fin b => c + ((j : ℕ) + b * a)) = List.range' (c + a * b) b := by
      rw [← tab_fin b (c + a * b)]
      exact List.map_congr_left (fun j _ => by ring)
    rw [e, show c + a * b = c + 1 * (a * b) by ring, List.range'_append]
    congr 1; ring

/-! ### The numbering of the preparation's wires -/

section Spec

variable (K q Kh r β : ℕ) (WT : Type) [Fintype WT] [DecidableEq WT]
  (ν : XWg K q Kh r β WT (PrepA K q Kh r β) → ℕ) (B P : ℕ)

/-- **The scratch at `B`, the ancillas at `P`.** -/
structure NuSpec : Prop where
  lab : ∀ j : Fin K, ν (.inl (.inl (.inl (.inr (.inl j))))) = B + j
  rcd : ∀ j : Fin (CoefW.KW q Kh r β), ν (.inl (.inl (.inl (.inr (.inr (.inl j)))))) = B + K + j
  pad : ∀ j : Fin K, ν (.inl (.inl (.inl (.inr (.inr (.inr j)))))) = B + K + CoefW.KW q Kh r β + j
  off : ∀ j : Fin q, ν (.inl (.inl (.inr (.inl j)))) = B + K + CoefW.KW q Kh r β + K + j
  flag : ∀ u : Fin 1, ν (.inl (.inl (.inr (.inr u)))) =
    B + K + CoefW.KW q Kh r β + K + q + (1 + r + 1) + (u : ℕ)
  br : ∀ u : Fin 1, ν (.inr (.inl (.inl u))) = B + K + CoefW.KW q Kh r β + K + q + (u : ℕ)
  int : ∀ j : Fin r, ν (.inr (.inl (.inr j))) = B + K + CoefW.KW q Kh r β + K + q + 1 + j
  fail : ∀ u : Fin 1, ν (.inr (.inr u)) = B + K + CoefW.KW q Kh r β + K + q + (1 + r) + (u : ℕ)
  pool : ∀ a : PrepA K q Kh r β, ν (.inl (.inr a)) = P + num a

end Spec

/-! ### The tables -/


section Tab

variable {K q Kh r β : ℕ} {WT : Type} [Fintype WT] [DecidableEq WT]
  {ν : XWg K q Kh r β WT (PrepA K q Kh r β) → ℕ} {B P : ℕ} (h : NuSpec K q Kh r β WT ν B P)
include h

/-- The flag's number. -/
abbrev fpos (K q Kh r β B : ℕ) : ℕ := B + K + CoefW.KW q Kh r β + K + q + (1 + r + 1)
/-- The workspace's first number. -/
abbrev wpos (K q Kh r β B : ℕ) : ℕ := B + K + CoefW.KW q Kh r β + K + q

/-- Close an arithmetic goal about wire numbers. -/
macro "tw11_close" : tactic => `(tactic| first
  | omega
  | ((try simp only [Fin.val_mk, Fin.val_natAdd, Fin.val_castAdd, fpos, wpos, runsN_nil, List.getD_nil,
      num_inl, num_inr, num_fin, num_pair, num_unit, Enum.card_fin, Enum.card_prod, Enum.card_sum,
      Enum.card_unit, Nat.mul_one, PPar.KW, CoefW.KW, CoefR.KC, cOff, ppW]) <;> omega)
  | ((try simp only [Fin.val_mk, Fin.val_natAdd, Fin.val_castAdd, fpos, wpos, runsN_nil, List.getD_nil,
      num_inl, num_inr, num_fin, num_pair, num_unit, Enum.card_fin, Enum.card_prod, Enum.card_sum,
      Enum.card_unit, Nat.mul_one, PPar.KW, CoefW.KW, CoefR.KC, cOff, ppW] at *) <;> omega))

theorem h_flag0 : ν (.inl (.inl (.inr (.inr 0)))) = fpos K q Kh r β B := by
  rw [h.flag]; simp

theorem h_flagW : ν (flagW K q Kh r β WT) = fpos K q Kh r β B := h_flag0 h

theorem ptOff_eq : ptOff K q Kh r β WT ν = encL (runsN [(B + K + CoefW.KW q Kh r β + K, q)]) := by
  unfold ptOff
  apply congrArg encL
  refine tab_eq_runs _ _ (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | rfl | omega) (fun j => ?_)
  rw [runsN_getD, ite_eq_left (show (j : ℕ) < q from j.2)]
  exact h.off j

theorem ptTgL_eq : ptTgL K q Kh r β WT ν = encL (runsN [(B, K), (B + K, CoefW.KW q Kh r β)]) := by
  unfold ptTgL
  apply congrArg encL
  refine tab_eq_runs _ _ (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | rfl | omega) (fun j => ?_)
  have hj := j.2
  have e1 : (ppW K q Kh r β).K₁ = K := rfl
  have e2 : (ppW K q Kh r β).KW = CoefW.KW q Kh r β := rfl
  have e3 : (ppW K q Kh r β).q = q := rfl
  have e4 : (ppW K q Kh r β).Kh = Kh := rfl
  have e5 : (ppW K q Kh r β).K₂ = CoefW.KR q β := rfl
  have e6 : CoefW.KW q Kh r β = CoefW.KR q β + (Kh + CoefR.KF r) := rfl
  rw [runsN_getD, runsN_getD]
  show ν (Sum.inl (pTgtLF WT (ppW K q Kh r β) j)) = _
  unfold pTgtLF
  split_ifs <;> first
    | (refine (h.lab _).trans ?_; tw11_close)
    | (refine (h.rcd _).trans ?_; tw11_close)
    | (refine (h.pad _).trans ?_; tw11_close)
    | (refine (h.off _).trans ?_; tw11_close)
    | (refine (h.br _).trans ?_; tw11_close)
    | (refine (h.int _).trans ?_; tw11_close)
    | (refine (h.fail _).trans ?_; tw11_close)
    | (refine (h_flagW h).trans ?_; tw11_close)
    | (refine (h_flag0 h).trans ?_; tw11_close)
    | tw11_close

theorem ptTgP_eq : ptTgP K q Kh r β WT ν =
    encL (runsN [(B + K + CoefW.KW q Kh r β, K), (B + K, CoefW.KW q Kh r β)]) := by
  unfold ptTgP
  apply congrArg encL
  refine tab_eq_runs _ _ (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | rfl | omega) (fun j => ?_)
  have hj := j.2
  have e1 : (ppW K q Kh r β).K₁ = K := rfl
  have e2 : (ppW K q Kh r β).KW = CoefW.KW q Kh r β := rfl
  have e3 : (ppW K q Kh r β).q = q := rfl
  have e4 : (ppW K q Kh r β).Kh = Kh := rfl
  have e5 : (ppW K q Kh r β).K₂ = CoefW.KR q β := rfl
  have e6 : CoefW.KW q Kh r β = CoefW.KR q β + (Kh + CoefR.KF r) := rfl
  rw [runsN_getD, runsN_getD]
  show ν (Sum.inl (pTgtPF WT (ppW K q Kh r β) j)) = _
  unfold pTgtPF
  split_ifs <;> first
    | (refine (h.lab _).trans ?_; tw11_close)
    | (refine (h.rcd _).trans ?_; tw11_close)
    | (refine (h.pad _).trans ?_; tw11_close)
    | (refine (h.off _).trans ?_; tw11_close)
    | (refine (h.br _).trans ?_; tw11_close)
    | (refine (h.int _).trans ?_; tw11_close)
    | (refine (h.fail _).trans ?_; tw11_close)
    | (refine (h_flagW h).trans ?_; tw11_close)
    | (refine (h_flag0 h).trans ?_; tw11_close)
    | tw11_close

theorem ptSub_eq : ptSub K q Kh r β WT ν =
    encL (runsN [(B + K, q), (B + K + CoefW.KW q Kh r β + K, q),
      (P + (Enum.card (GPA q r) + (Enum.card (RPA q r) + Enum.card (LHh.LXorA (ppW K q Kh r β)))),
        Enum.card (PSubWA q))]) := by
  unfold ptSub
  apply congrArg encL
  rw [labels_sum (A := Fin (2 * q)) (B := PSubWA q), List.map_append, List.map_map, List.map_map,
    labels_fin, runsN_3]
  congr 1
  · refine tab_eq_runs' _ _ (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega)
      (fun j => ?_)
    have hj := j.2
    have e1 : (ppW K q Kh r β).K₁ = K := rfl
    have e2 : (ppW K q Kh r β).KW = CoefW.KW q Kh r β := rfl
    have e3 : (ppW K q Kh r β).q = q := rfl
    have e4 : (ppW K q Kh r β).Kh = Kh := rfl
    have e5 : (ppW K q Kh r β).K₂ = CoefW.KR q β := rfl
    have e6 : CoefW.KW q Kh r β = CoefW.KR q β + (Kh + CoefR.KF r) := rfl
    rw [runsN_getD, runsN_getD]
    show ν (Sum.inl (sInF K q Kh r β WT j)) = _
    unfold sInF
    split_ifs <;> first
      | (refine (h.lab _).trans ?_; tw11_close)
      | (refine (h.rcd _).trans ?_; tw11_close)
      | (refine (h.pad _).trans ?_; tw11_close)
      | (refine (h.off _).trans ?_; tw11_close)
      | (refine (h.br _).trans ?_; tw11_close)
      | (refine (h.int _).trans ?_; tw11_close)
      | (refine (h.fail _).trans ?_; tw11_close)
      | (refine (h_flagW h).trans ?_; tw11_close)
      | (refine (h_flag0 h).trans ?_; tw11_close)
      | tw11_close
  · rw [runsN_single]
    refine tab_num_of _ _ (fun a => ?_)
    show ν (.inl (.inr (.inr (.inr (.inr a))))) = _
    rw [h.pool]; simp only [num_inr]; omega

theorem ptXor_eq : ptXor K q Kh r β WT ν =
    encL (runsN [(B + K + CoefW.KR q β, Kh), (B + K + CoefW.KW q Kh r β + K, q),
      (P + (Enum.card (GPA q r) + Enum.card (RPA q r)), Enum.card (LHh.LXorA (ppW K q Kh r β)))]) := by
  unfold ptXor
  apply congrArg encL
  rw [labels_sum (A := Fin (((ppW K q Kh r β).Kh + (ppW K q Kh r β).q) * 1))
    (B := LHh.LXorA (ppW K q Kh r β)), List.map_append, List.map_map, List.map_map, labels_fin, runsN_3]
  congr 1
  · refine tab_eq_runs' _ _ (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | rfl | omega)
      (fun j => ?_)
    have hj := j.2
    have e1 : (ppW K q Kh r β).K₁ = K := rfl
    have e2 : (ppW K q Kh r β).KW = CoefW.KW q Kh r β := rfl
    have e3 : (ppW K q Kh r β).q = q := rfl
    have e4 : (ppW K q Kh r β).Kh = Kh := rfl
    have e5 : (ppW K q Kh r β).K₂ = CoefW.KR q β := rfl
    have e6 : CoefW.KW q Kh r β = CoefW.KR q β + (Kh + CoefR.KF r) := rfl
    rw [runsN_getD, runsN_getD]
    show ν (Sum.inl (pXInF (ppW K q Kh r β) WT ⟨j, _⟩)) = _
    unfold pXInF
    split_ifs <;> first
      | (refine (h.lab _).trans ?_; tw11_close)
      | (refine (h.rcd _).trans ?_; tw11_close)
      | (refine (h.pad _).trans ?_; tw11_close)
      | (refine (h.off _).trans ?_; tw11_close)
      | (refine (h.br _).trans ?_; tw11_close)
      | (refine (h.int _).trans ?_; tw11_close)
      | (refine (h.fail _).trans ?_; tw11_close)
      | (refine (h_flagW h).trans ?_; tw11_close)
      | (refine (h_flag0 h).trans ?_; tw11_close)
      | tw11_close
  · rw [runsN_single]
    refine tab_num_of _ _ (fun a => ?_)
    show ν (.inl (.inr (.inr (.inr (.inl a))))) = _
    rw [h.pool]; simp only [num_inr, num_inl]; omega

theorem ptCrD_eq : ptCrD K q Kh r β WT ν =
    encL (runsN [(B + K + (q + 1), q + 1), (B + K + CoefW.KW q Kh r β + K, q),
      (B + K + cOff q Kh β, 2 * r + 4)]) := by
  unfold ptCrD
  apply congrArg encL
  refine tab_eq_runs _ _ (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega)
    (fun j => ?_)
  have hj := j.2
  have e1 : (ppW K q Kh r β).K₁ = K := rfl
  have e2 : (ppW K q Kh r β).KW = CoefW.KW q Kh r β := rfl
  have e3 : (ppW K q Kh r β).q = q := rfl
  have e4 : (ppW K q Kh r β).Kh = Kh := rfl
  have e5 : (ppW K q Kh r β).K₂ = CoefW.KR q β := rfl
  have e6 : CoefW.KW q Kh r β = CoefW.KR q β + (Kh + CoefR.KF r) := rfl
  have e7 : cOff q Kh β = CoefW.KR q β + Kh := rfl
  rw [runsN_getD, runsN_getD, runsN_getD]
  show ν (crInF K q Kh r β WT (PrepA K q Kh r β) ⟨j, _⟩) = _
  unfold crInF
  simp only [PrepGW.recW, PrepGW.offW]
  split_ifs <;> first
    | (refine (h.lab _).trans ?_; tw11_close)
    | (refine (h.rcd _).trans ?_; tw11_close)
    | (refine (h.pad _).trans ?_; tw11_close)
    | (refine (h.off _).trans ?_; tw11_close)
    | (refine (h.br _).trans ?_; tw11_close)
    | (refine (h.int _).trans ?_; tw11_close)
    | (refine (h.fail _).trans ?_; tw11_close)
    | (refine (h_flagW h).trans ?_; tw11_close)
    | (refine (h_flag0 h).trans ?_; tw11_close)
    | tw11_close

theorem ptCrP_eq : ptCrP K q Kh r β WT ν =
    encL (runsN [(P + (9 * r + 11 + (2 * r + 4 + (2 * (r + 4 - (r + 2)) + gPh r))),
      1 * (crWd q r - (2 * q + 2 * r + 5)))]) := by
  unfold ptCrP
  apply congrArg encL
  simp only [runsN_cons, runsN_nil, List.append_nil]
  rw [← tab_rows]
  refine List.flatMap_congr (fun i _ => List.map_congr_left (fun j _ => ?_))
  show ν (.inl (.inr (.inl (.inr (.inr (.inr (.inr (.inl (i, j))))))))) = _
  rw [h.pool]; simp only [num_inr, num_inl, num_pair, num_fin, Enum.card_fin, Enum.card_prod]; omega

theorem ptCrW_eq : ptCrW K q Kh r β WT ν =
    encL (runsN [(P + (9 * r + 11 + (2 * r + 4 + (2 * (r + 4 - (r + 2)) + (gPh r +
      1 * (crWd q r - (2 * q + 2 * r + 5)))))), gCr q r)]) := by
  unfold ptCrW
  apply congrArg encL
  rw [runsN_single]
  refine ofFn_run _ _ (fun g => ?_)
  show ν (.inl (.inr (.inl (.inr (.inr (.inr (.inr (.inr g)))))))) = _
  rw [h.pool]; simp only [num_inr, num_inl, num_pair, num_fin, Enum.card_fin, Enum.card_prod]; omega

theorem ptPo_eq : ptPo K q Kh r β WT ν = encL (runsN [(P + (9 * r + 11), 2 * r + 4)]) := by
  unfold ptPo
  apply congrArg encL
  rw [runsN_single]
  refine ofFn_run _ _ (fun g => ?_)
  show ν (.inl (.inr (.inl (.inr (.inl g))))) = _
  rw [h.pool]; simp only [num_inr, num_inl, num_fin, Enum.card_fin]; omega

theorem ptPhD_eq : ptPhD K q Kh r β WT ν =
    encL (runsN [(B + K + (cOff q Kh β + 2 * (r + 2)), 2 * r + 4)]) := by
  unfold ptPhD
  apply congrArg encL
  rw [runsN_single]
  refine ofFn_run _ _ (fun d => ?_)
  show ν (.inl (.inl (.inl (.inr (.inr (.inl ⟨cOff q Kh β + 2 * (r + 2) + d, _⟩)))))) = _
  rw [h.rcd]; simp only [Fin.val_mk]; omega

theorem ptPhP_eq : ptPhP K q Kh r β WT ν =
    encL (runsN [(P + (9 * r + 11 + (2 * r + 4)), 2 * (r + 4 - (r + 2)))]) := by
  unfold ptPhP
  apply congrArg encL
  simp only [runsN_cons, runsN_nil, List.append_nil]
  rw [← tab_rows]
  refine List.flatMap_congr (fun i _ => List.map_congr_left (fun j _ => ?_))
  show ν (.inl (.inr (.inl (.inr (.inr (.inl (i, j))))))) = _
  rw [h.pool]; simp only [num_inr, num_inl, num_pair, num_fin, Enum.card_fin, Enum.card_prod]; omega

theorem ptPhW_eq : ptPhW K q Kh r β WT ν =
    encL (runsN [(P + (9 * r + 11 + (2 * r + 4 + 2 * (r + 4 - (r + 2)))), gPh r)]) := by
  unfold ptPhW
  apply congrArg encL
  rw [runsN_single]
  refine ofFn_run _ _ (fun g => ?_)
  show ν (.inl (.inr (.inl (.inr (.inr (.inr (.inl g))))))) = _
  rw [h.pool]; simp only [num_inr, num_inl, num_pair, num_fin, Enum.card_fin, Enum.card_prod]; omega

theorem ptRwC_eq : ptRwC K q Kh r β WT ν =
    encL (runsN [(P + (9 * r + 11), 2 * r + 4), (fpos K q Kh r β B, 1)]) := by
  unfold ptRwC tblC
  apply congrArg encL
  refine tab_eq_runs _ _ (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega)
    (fun j => ?_)
  have hj := j.2
  rw [runsN_getD, runsN_getD]
  show ν ((gcwA K Kh β WT (paG (Function.Embedding.refl (PrepA K q Kh r β))) j).1) = _
  have e : ((gcwA K Kh β WT (paG (Function.Embedding.refl (PrepA K q Kh r β))) j).1) =
      if hh : (j : ℕ) < 2 * r + 4 then poW K Kh β WT (paG (Function.Embedding.refl (PrepA K q Kh r β))) ⟨j, hh⟩
      else flagW K q Kh r β WT := by
    unfold gcwA gcw
    simp only [Function.Embedding.coeFn_mk, gcwF]
    split_ifs <;> rfl
  rw [e]
  split_ifs with h1 <;> first
    | tw11_close
    | (show ν (.inl (.inr (.inl (.inr (.inl ⟨j, h1⟩))))) = _
       rw [h.pool]; tw11_close)
    | (refine (h_flagW h).trans ?_; tw11_close)

/-- The workspace of the gadget, pointwise. -/
theorem gw_val (j : Fin (CoefG.nW r)) :
    ν (gwA K Kh β WT (paG (Function.Embedding.refl (PrepA K q Kh r β))) j) =
      (runsN [(wpos K q Kh r β B, 1), (wpos K q Kh r β B + 1, r), (wpos K q Kh r β B + (1 + r), 1),
        (P, 9 * r + 11)]).getD j 0 := by
  have hj := j.2
  have e : CoefG.nW r = 10 * r + 13 := rfl
  rw [runsN_getD, runsN_getD, runsN_getD, runsN_getD]
  show ν (gwF K q Kh r β WT _ j) = _
  unfold gwF
  split_ifs <;> first
    | tw11_close
    | (refine (h.br _).trans ?_; tw11_close)
    | (refine (h.int _).trans ?_; tw11_close)
    | (refine (h.fail _).trans ?_; tw11_close)
    | (show ν (.inl (.inr (.inl (.inl _)))) = _
       rw [h.pool]; tw11_close)

theorem ptRwG_eq : ptRwG K q Kh r β WT ν =
    encL (runsN [(wpos K q Kh r β B, 1), (wpos K q Kh r β B + 1, r), (wpos K q Kh r β B + (1 + r), 1),
      (P, 9 * r + 11)]) := by
  unfold ptRwG tblG
  apply congrArg encL
  refine tab_eq_runs _ _ (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, CoefG.nW]; first | rfl | omega) (fun j => ?_)
  exact gw_val h j

theorem ptNiD_eq : ptNiD K q Kh r β WT ν =
    encL (runsN [(B + K + CoefW.KW q Kh r β + K, q), (wpos K q Kh r β B, 1), (wpos K q Kh r β B + 1, r),
      (wpos K q Kh r β B + (1 + r), 1), (fpos K q Kh r β B, 1)]) := by
  unfold ptNiD
  apply congrArg encL
  refine tab_eq_runs _ _ (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega)
    (fun d => ?_)
  have hd := d.2
  show ν (rιInF K Kh β WT (paG (Function.Embedding.refl (PrepA K q Kh r β))) ⟨d, _⟩) = _
  unfold rιInF
  split_ifs with h1 h2
  · rw [runsN_getD, ite_eq_left (show (d : ℕ) < q from h1)]; exact h.off ⟨d, h1⟩
  · rw [gw_val h ⟨(d : ℕ) - q, r2_lt_nW r (by simp only [Fin.val_mk] at h1 h2; omega)⟩]
    simp only [runsN_getD]
    split_ifs <;> tw11_close
  · rw [h_flagW h]
    simp only [runsN_getD]
    split_ifs <;> tw11_close

theorem ptNiP_eq : ptNiP K q Kh r β WT ν =
    encL (runsN [(P + Enum.card (GPA q r), 1 * ((q + (r + 2) + 1) + 2 - (q + (r + 2) + 1)))]) := by
  unfold ptNiP
  apply congrArg encL
  simp only [runsN_cons, runsN_nil, List.append_nil]
  rw [← tab_rows]
  refine List.flatMap_congr (fun i _ => List.map_congr_left (fun j _ => ?_))
  show ν (.inl (.inr (.inr (.inl (.inl (.inl (i, j))))))) = _
  rw [h.pool]; simp only [num_inr, num_inl, num_pair, num_fin, Enum.card_fin, Enum.card_prod]; omega

theorem ptNiW_eq : ptNiW K q Kh r β WT ν =
    encL (runsN [(P + (Enum.card (GPA q r) + 1 * ((q + (r + 2) + 1) + 2 - (q + (r + 2) + 1))), gNι q r)]) := by
  unfold ptNiW
  apply congrArg encL
  rw [runsN_single]
  refine ofFn_run _ _ (fun g => ?_)
  show ν (.inl (.inr (.inr (.inl (.inl (.inr g)))))) = _
  rw [h.pool]; simp only [num_inr, num_inl, num_pair, num_fin, Enum.card_fin, Enum.card_prod]; omega

theorem ptRuD_eq : ptRuD K q Kh r β WT ν =
    encL (runsN [(wpos K q Kh r β B, 1), (wpos K q Kh r β B + 1, r), (wpos K q Kh r β B + (1 + r), 1),
      (fpos K q Kh r β B, 1)]) := by
  unfold ptRuD
  apply congrArg encL
  refine tab_eq_runs _ _ (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega)
    (fun d => ?_)
  have hd := d.2
  show ν (rυInF K Kh β WT (paG (Function.Embedding.refl (PrepA K q Kh r β))) ⟨d, _⟩) = _
  unfold rυInF
  split_ifs with h1
  · rw [gw_val h ⟨d, r2_lt_nW r h1⟩]
    simp only [runsN_getD]
    split_ifs <;> tw11_close
  · rw [h_flagW h]
    simp only [runsN_getD]
    split_ifs <;> tw11_close

theorem ptRuP_eq : ptRuP K q Kh r β WT ν =
    encL (runsN [(P + (Enum.card (GPA q r) + (1 * ((q + (r + 2) + 1) + 2 - (q + (r + 2) + 1)) + gNι q r)),
      1 * (((r + 2) + 1) + 2 - ((r + 2) + 1)))]) := by
  unfold ptRuP
  apply congrArg encL
  simp only [runsN_cons, runsN_nil, List.append_nil]
  rw [← tab_rows]
  refine List.flatMap_congr (fun i _ => List.map_congr_left (fun j _ => ?_))
  show ν (.inl (.inr (.inr (.inl (.inr (.inl (.inl (i, j)))))))) = _
  rw [h.pool]; simp only [num_inr, num_inl, num_pair, num_fin, Enum.card_fin, Enum.card_prod, Enum.card_sum]
  omega

theorem ptRuW_eq : ptRuW K q Kh r β WT ν =
    encL (runsN [(P + (Enum.card (GPA q r) + (1 * ((q + (r + 2) + 1) + 2 - (q + (r + 2) + 1)) + gNι q r +
      1 * (((r + 2) + 1) + 2 - ((r + 2) + 1)))), gNυ r)]) := by
  unfold ptRuW
  apply congrArg encL
  rw [runsN_single]
  refine ofFn_run _ _ (fun g => ?_)
  show ν (.inl (.inr (.inr (.inl (.inr (.inl (.inr g))))))) = _
  rw [h.pool]; simp only [num_inr, num_inl, num_pair, num_fin, Enum.card_fin, Enum.card_prod, Enum.card_sum]
  omega

theorem ptScal_eq : ptScal K q Kh r β WT ν =
    encL (runsN [(fpos K q Kh r β B, 1),
      (P + (Enum.card (GPA q r) + (1 * ((q + (r + 2) + 1) + 2 - (q + (r + 2) + 1)) + gNι q r +
        (1 * (((r + 2) + 1) + 2 - ((r + 2) + 1)) + gNυ r))), 1),
      (fpos K q Kh r β B, 1)]) := by
  unfold ptScal
  have e1 : ν dfltW = fpos K q Kh r β B := h_flag0 h
  have e2 : ν (rTgt K Kh β WT (paR (Function.Embedding.refl (PrepA K q Kh r β)))) =
      P + (Enum.card (GPA q r) + (1 * ((q + (r + 2) + 1) + 2 - (q + (r + 2) + 1)) + gNι q r +
        (1 * (((r + 2) + 1) + 2 - ((r + 2) + 1)) + gNυ r))) := by
    show ν (.inl (.inr (.inr (.inl (.inr (.inr ())))))) = _
    rw [h.pool]; simp only [num_inr, num_inl, num_unit, Enum.card_fin, Enum.card_prod, Enum.card_sum, Enum.card_unit]
    omega
  have e3 : ν (Sum.inl (pFlagW WT (ppW K q Kh r β) (P := PrepA K q Kh r β) 0)) = fpos K q Kh r β B :=
    h_flag0 h
  rw [e1, e2, e3]
  simp [runsN, encL]

end Tab

end TW11

end GenA2

end RS

end Refined

end LinearQuerySynthesis

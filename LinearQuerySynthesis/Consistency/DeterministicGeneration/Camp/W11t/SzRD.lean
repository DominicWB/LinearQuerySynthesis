import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11t.A2D
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.Statements
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.StatementsW
import LinearQuerySynthesis.Consistency.Generation.Camp.D4.Statements
import LinearQuerySynthesis.Consistency.Generation.CampD10.Statements

set_option autoImplicit false

/-!
# The size term of the Boolean-block row stage, `SRD.sz ≤ 2 · SRB.sz`

`HwGD` differs from `HwG` (D12/`HwG ≤ C S_A2`) only in the row stage's size term (`HwGD_add`).
Here that term is bounded by the bit-level row stage's (see `ysz`, `YE.comp_length`, `yletsComp_length`, `yletsProg_length`, `ysz_map_x`, `sum_ysz_le_of`, ...).
-/

namespace LinearQuerySynthesis

namespace Refined

namespace YC

open SLC XC

/-- The instructions of one entry: the nodes of a word entry, one for a Boolean block. -/
def ysz : YE → ℕ
  | .x e => e.size
  | .bc _ _ _ => 1

theorem YE.comp_length (env : ℕ → ℕ) (y : YE) (n : ℕ) : (y.comp env n).1.length = ysz y := by
  cases y with
  | x e => simp only [YE.comp, List.length_map, XC.XE.comp_length, ysz]
  | bc a g o => simp only [YE.comp, List.length_cons, List.length_nil, ysz]

/-- **The let-compile has `∑ ysz` instructions.** -/
theorem yletsComp_length : ∀ (ys : List YE) (env : ℕ → ℕ) (t n : ℕ),
    (yletsComp ys env t n).1.length = (ys.map ysz).sum
  | [], _, _, _ => rfl
  | y :: ys, env, t, n => by
    simp only [yletsComp, List.length_append, YE.comp_length, yletsComp_length ys, List.map_cons,
      List.sum_cons]

theorem yletsProg_length (nIn : ℕ) (ys : List YE) : (yletsProg nIn ys).length = (ys.map ysz).sum :=
  yletsComp_length ys id nIn nIn

theorem ysz_map_x (l : List XC.XE) : ((l.map YE.x).map ysz).sum = XC.xletsSize l := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    simp only [List.map_cons, List.sum_cons, ih, XC.xletsSize, ysz]

theorem sum_ysz_le_of {l : List YE} (h : ∀ y ∈ l, ysz y = 1) : (l.map ysz).sum ≤ l.length := by
  induction l with
  | nil => simp
  | cons y l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h1 := h y List.mem_cons_self
    have h2 := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    omega


theorem ofFn_ysz {k : ℕ} {f : Fin k → YE} (h : ∀ i, ysz (f i) = 1) : ∀ y ∈ List.ofFn f, ysz y = 1 :=
  List.forall_mem_ofFn_iff.2 h

theorem single_ysz {y : YE} (h : ysz y = 1) : ∀ z ∈ [y], ysz z = 1 := by
  intro z hz
  rw [List.mem_singleton] at hz
  subst hz
  exact h

theorem append_ysz {a b : List YE} (ha : ∀ y ∈ a, ysz y = 1) (hb : ∀ y ∈ b, ysz y = 1) :
    ∀ y ∈ a ++ b, ysz y = 1 := by
  intro y hy
  rcases List.mem_append.1 hy with h | h
  exacts [ha y h, hb y h]

end YC

namespace DecC

namespace DPar

open YC

variable (D : DPar)

theorem colBD_ysz (t : ℕ) (pM : ℕ → ℕ → ℕ → ℕ) (pr c o : ℕ) : ∀ y ∈ D.colBD t pM pr c o, ysz y = 1 := by
  unfold colBD
  repeat' apply append_ysz
  all_goals first
    | exact single_ysz rfl
    | exact ofFn_ysz fun _ => by first | rfl | (split_ifs <;> rfl)

theorem colsBD_ysz (j o : ℕ) : ∀ c, ∀ y ∈ D.colsBD j o c, ysz y = 1
  | 0 => by intro y hy; simp [colsBD] at hy
  | c + 1 => by
    unfold colsBD
    exact append_ysz (colsBD_ysz j o c) (colBD_ysz D _ _ _ _ _)

theorem rdBD_ysz (j pw pd o : ℕ) : ∀ y ∈ D.rdBD j pw pd o, ysz y = 1 := by
  unfold rdBD
  repeat' apply append_ysz
  all_goals first
    | exact colsBD_ysz D j o _
    | exact single_ysz rfl
    | exact ofFn_ysz fun _ => by first | rfl | (split_ifs <;> rfl)

theorem rdsBD_ysz (o : ℕ) : ∀ k, ∀ y ∈ D.rdsBD o k, ysz y = 1
  | 0 => by intro y hy; simp [rdsBD] at hy
  | k + 1 => by
    unfold rdsBD
    exact append_ysz (rdsBD_ysz o k) (rdBD_ysz D _ _ _ _)

/-- **Every entry of the decoder `LevD` is a Boolean block.** -/
theorem LevD_ysz (pg o : ℕ) : ∀ y ∈ D.LevD pg o, ysz y = 1 := by
  unfold LevD
  refine append_ysz (append_ysz (append_ysz (ofFn_ysz fun _ => rfl) (ofFn_ysz fun _ => rfl))
    (rdsBD_ysz D o _)) ?_
  unfold finBD
  refine append_ysz (append_ysz (append_ysz ?_ (ofFn_ysz fun _ => rfl)) (single_ysz rfl))
    (ofFn_ysz fun _ => rfl)
  intro y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl <;> rfl

end DPar

end DecC

namespace WireRD

open YC XC

/--  The word entries of a level and its decoder entries against the level. -/
theorem blkWD_ysz_le (n p r W i : ℕ) :
    ((blkWD n p r W i).map ysz).sum ≤ xletsSize (WireRB.blkWB n p r W i) + (blkWD n p r W i).length := by
  have hD := sum_ysz_le_of ((AddrR.dP n p W i).LevD_ysz (WireR.gB n p r i) (WireR.oDe n p r i))
  simp only [blkWD, WireRB.blkWB, List.map_append, List.sum_append, ysz_map_x, xletsSize_append,
    List.length_append] at hD ⊢
  omega

theorem blksWD_ysz_le (n p r W : ℕ) : ∀ i,
    ((blksWD n p r W i).map ysz).sum ≤ xletsSize (WireRB.blksWB n p r W i) + (blksWD n p r W i).length
  | 0 => by simp [blksWD, WireRB.blksWB, xletsSize]
  | i + 1 => by
    have h1 := blksWD_ysz_le n p r W i
    have h2 := blkWD_ysz_le n p r W i
    simp only [blksWD, WireRB.blksWB, List.map_append, List.sum_append, xletsSize_append,
      List.length_append]
    omega

/-- **The let-compile of the Boolean-block row program** has at most `xletsSize progRB + |progRD|`
instructions. -/
theorem progRD_ysz_le (n p r : ℕ) :
    ((progRD n p r).map ysz).sum ≤ xletsSize (WireRB.progRB n p r) + (progRD n p r).length := by
  have h := blksWD_ysz_le n p r (WireRS.WWrS n p r) (Prm.J n)
  simp only [progRD, WireRB.progRB, List.map_append, List.sum_append, xletsSize_append,
    List.length_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons,
    List.length_nil, ysz] at h ⊢
  simp only [xletsSize, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h ⊢
  omega

end WireRD

end Refined

namespace IBC

namespace D11G

namespace W11t

open Exec Gen SLC Refined Refined.XC RandomSubcubic Refined.GenS Refined.Bin F1bW1i W1k D12


end W11t

end D11G

end IBC

end LinearQuerySynthesis

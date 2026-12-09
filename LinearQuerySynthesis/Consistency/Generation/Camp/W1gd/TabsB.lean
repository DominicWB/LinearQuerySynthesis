import LinearQuerySynthesis.Consistency.Generation.Camp.W1gd.AeTab

set_option autoImplicit false

/-!
* `lL`, `lLz`: `L` and `size L + 2` over the atoms `[n, p, J n]`; `euE`, `euP`: `size (x / (i + 1))` and its
  power of two over the atoms `[x, i]`;
* `eu_eq_size`: `e_u = size (L / u)` for `1 ≤ u ≤ L`;
* **`tab_tn1`**: `TabW` of `envWRb`'s natural table `1` (`e_{u+1}`, `u < L`);
* **`tab_tz4`**: `TabW` of its integer table `4` (`2^{e_{u+1}}`, `u < L`).
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W1gd

open Exec Gen Gen.AE Gen.PrmC Refined W1jB

ae_def lL (n p : ℕ) : ([n, p, Prm.J n]) ↦ (Prm.L n p)
ae_def lLz (n p : ℕ) : ([n, p, Prm.J n]) ↦ (Nat.size (Prm.L n p) + 2)

theorem lL_wf : lL.wf 1 ca0 = true := by decide
theorem lL_mx : lL.mx ca0 ≤ 100 := by decide
theorem lL_st : lL.st ca0 = (13, 1, 6, 1) := by decide
theorem lL_scr : W1ga.scr lL ≤ 4000 := by decide
theorem lLz_wf : lLz.wf 1 ca0 = true := by decide
theorem lLz_mx : lLz.mx ca0 ≤ 100 := by decide
theorem lLz_scr : W1ga.scr lLz ≤ 4000 := by decide

/-- `size (x / (i + 1))`. -/
def euE : AE := .size (.div (.atom 0) (.add (.atom 1) (.lit 1)))

/-- `2^{size (x / (i + 1))}`. -/
def euP : AE := .pw2 euE

theorem euE_scr : W1ga.scr euE ≤ 4000 := by decide
theorem euP_scr : W1ga.scr euP ≤ 4000 := by decide

theorem euE_eval (x i : ℕ) : euE.eval [x, i] = (x / (i + 1)).size := rfl
theorem euP_eval (x i : ℕ) : euP.eval [x, i] = 2 ^ (x / (i + 1)).size := rfl

theorem euE_lt {x i : ℕ} (hi : i < x) : euE.Lt [x, i] (x.size + 2) := by
  have hx : x < 2 ^ x.size := Nat.lt_size_self x
  have h2 : 2 ^ x.size ≤ 2 ^ (x.size + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h4 : 4 ≤ 2 ^ (x.size + 2) := by
    rw [pow_add]; have := Nat.one_le_two_pow (n := x.size); omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · show x < _; omega
  · show i < _; omega
  · show 1 < _; omega
  · show i + 1 < _; omega

theorem euP_lt {x i : ℕ} (hi : i < x) : euP.Lt [x, i] (x.size + 2) := by
  refine ⟨euE_lt hi, ?_⟩
  show (x / (i + 1)).size + 1 < x.size + 2
  have := Nat.size_le_size (Nat.div_le_self x (i + 1))
  omega

theorem eu_eq_size {L u : ℕ} (hu : 1 ≤ u) (huL : u ≤ L) : eu L u = (L / u).size := by
  unfold eu
  rw [GenS.FieldC.log2_eq_size_sub_one]
  have h1 : 1 ≤ L / u := (Nat.one_le_div_iff (by omega)).2 huL
  have := Nat.size_pos.2 (show 0 < L / u by omega)
  omega

/-- **`envWRb`'s natural table `1`.** -/
theorem tab_tn1 : TabW (fun n p i => (((EWR n p).tn 1 i : ℕ) : ℤ)) := by
  have h := aeTab lL lLz lL euE (fun n p => Prm.L n p) (fun n p => Prm.L n p)
    (fun x i => (x / (i + 1)).size) (2000 * 100) (2000 * 13) (2000 * 13)
    (fun n p => lL_val n p) (fun n p => lLz_val n p) (fun n p => lL_val n p)
    (lt_of_static0 lL lL_wf lL_mx) (lt_of_static0 lLz lLz_wf lLz_mx) (lt_of_static0 lL lL_wf lL_mx)
    (fun n p => by rw [← lL_val n p]; exact le_of_static0 lL lL_st n p)
    (fun n p => by rw [← lL_val n p]; exact le_of_static0 lL lL_st n p)
    (fun n p i hi => ⟨euE_lt hi, euE_eval _ _⟩) lL_scr lLz_scr lL_scr euE_scr
  have e : (fun n p i => (((EWR n p).tn 1 i : ℕ) : ℤ)) =
      (fun n p i => if i < Prm.L n p then (((Prm.L n p / (i + 1)).size : ℕ) : ℤ) else 0) := by
    funext n p i
    show ((WRowT.tnRb n p (RS.rCh n p) 1 i : ℕ) : ℤ) = _
    unfold WRowT.tnRb WRowT.tnRng WRowT.tnR
    rw [ite_eq_right (show ¬(1 : ℕ) = 0 by norm_num), ite_eq_left rfl, ite_eq_right (show ¬(1 : ℕ) = 0 by norm_num),
      ite_eq_left rfl]
    by_cases hi : i < Prm.L n p
    · rw [ite_eq_left hi, ite_eq_left hi, eu_eq_size (by omega) (by omega)]
    · rw [ite_eq_right hi, ite_eq_right hi]; rfl
  rw [e]; exact h

/-- **`envWRb`'s integer table `4`.** -/
theorem tab_tz4 : TabW (fun n p i => (EWR n p).tz 4 i) := by
  have h := aeTab lL lLz lL euP (fun n p => Prm.L n p) (fun n p => Prm.L n p)
    (fun x i => 2 ^ (x / (i + 1)).size) (2000 * 100) (2000 * 13) (2000 * 13)
    (fun n p => lL_val n p) (fun n p => lLz_val n p) (fun n p => lL_val n p)
    (lt_of_static0 lL lL_wf lL_mx) (lt_of_static0 lLz lLz_wf lLz_mx) (lt_of_static0 lL lL_wf lL_mx)
    (fun n p => by rw [← lL_val n p]; exact le_of_static0 lL lL_st n p)
    (fun n p => by rw [← lL_val n p]; exact le_of_static0 lL lL_st n p)
    (fun n p i hi => ⟨euP_lt hi, euP_eval _ _⟩) lL_scr lLz_scr lL_scr euP_scr
  have e : (fun n p i => (EWR n p).tz 4 i) =
      (fun n p i => if i < Prm.L n p then (((2 ^ (Prm.L n p / (i + 1)).size : ℕ) : ℕ) : ℤ) else 0) := by
    funext n p i
    show WRowT.tzRb n p (RS.rCh n p) 4 i = _
    unfold WRowT.tzRb
    rw [ite_eq_right (show ¬(4 : ℕ) = 0 by norm_num), ite_eq_right (show ¬(4 : ℕ) ≤ 3 by norm_num),
      ite_eq_left rfl]
    by_cases hi : i < Prm.L n p
    · rw [ite_eq_left hi, ite_eq_left hi]
      show (2 : ℤ) ^ eu (Prm.L n p) (i + 1) = _
      rw [eu_eq_size (by omega) (by omega)]; push_cast; rfl
    · rw [ite_eq_right hi, ite_eq_right hi]
  rw [e]; exact h

end W1gd

end IBC

end LinearQuerySynthesis


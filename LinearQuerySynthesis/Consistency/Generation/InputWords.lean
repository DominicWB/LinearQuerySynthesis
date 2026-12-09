import LinearQuerySynthesis.Refined.GenCostV
import LinearQuerySynthesis.Consistency.PromiseAddrLeafW

open scoped Matrix Matrix.Norms.L2Operator
namespace LinearQuerySynthesis.Refined.AddrP
open Matrix Exec

theorem numerator_bound_of_admW {n p : ℕ}
    {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}
    (h : AdmW n p Uin) (i j : Fin (2 ^ n)) :
    |(Uin i j).re| ≤ (2 : ℤ) ^ (Prm.inExp n p + 1) ∧
    |(Uin i j).im| ≤ (2 : ℤ) ^ (Prm.inExp n p + 1) := by
  obtain ⟨U,hU⟩ := h
  have hm : ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤ Prm.tolW n p :=
    (norm_apply_le_norm (Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)) i j).trans hU
  have hu : ‖(U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤ 1 :=
    (norm_apply_le_norm _ i j).trans (norm_le_one_of_mem_unitaryGroup U.property)
  have ht : Prm.tolW n p ≤ 1/16 := Prm.sT_le_sixteenth n p (Prm.J n)
  have hx : ‖(Uin i j).toC‖ ≤ 2 := by
    have := (norm_sub_norm_le (Uin i j).toC ((U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j)).trans hm
    linarith
  have E : (0 : ℝ) < 2 ^ Prm.inExp n p := by positivity
  have rb := (Complex.abs_re_le_norm _).trans hx
  have ib := (Complex.abs_im_le_norm _).trans hx
  rw [DyC.toC_re,abs_div,abs_of_pos E,div_le_iff₀ E] at rb
  rw [DyC.toC_im,abs_div,abs_of_pos E,div_le_iff₀ E] at ib
  rw [pow_succ,mul_comm] 
  exact ⟨by exact_mod_cast rb,by exact_mod_cast ib⟩
end LinearQuerySynthesis.Refined.AddrP

namespace LinearQuerySynthesis.Gen.PrmC


open Exec Matrix Refined

theorem inEnt_natAbs_of_admW (n p : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)))
    (h : AddrP.AdmW n p Uin) (a b : ℕ) :
    (inEnt n Uin a b).re.natAbs ≤ 2 ^ (Prm.inExp n p + 1) ∧
    (inEnt n Uin a b).im.natAbs ≤ 2 ^ (Prm.inExp n p + 1) := by
  unfold inEnt
  split_ifs with hab
  · obtain ⟨hr,hi⟩ := AddrP.numerator_bound_of_admW h ⟨a,hab.1⟩ ⟨b,hab.2⟩
    rw [← Int.natCast_natAbs] at hr hi
    exact ⟨by exact_mod_cast hr, by exact_mod_cast hi⟩
  · simp


open Prm
theorem mw_le_of_operator (n p : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p))) (h : AddrP.AdmW n p Uin) :
    ∀ x ∈ (mwsC n Uin (dimR (d₀ n) (s n) (J n))).val, x.natAbs ≤ Mg n p := by
  intro x hx
  simp only [mwsC,val_bind,mulN_val,addN_val,mapC_val0,List.mem_map,List.mem_range] at hx
  obtain ⟨q, -, rfl⟩ := hx
  refine (mwC_natAbs n Uin (inEnt_natAbs_of_admW n p Uin h) _ _ q).trans (pow_le_Mg n p ?_)
  unfold inExp Tb
  omega
end LinearQuerySynthesis.Gen.PrmC

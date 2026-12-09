import LinearQuerySynthesis.Consistency.PromiseAddrLeafW
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Statements

open scoped Matrix Matrix.Norms.L2Operator
namespace LinearQuerySynthesis
open Matrix

theorem Prm.requested_grid_le (n p : ℕ) :
    (1 / 2 : ℝ) ^ inExp n p ≤ tauMs n p / (2 * 2 ^ n) := by
  let q := p + n + 15
  have hj := J_le n
  have hb : n+1 ≤ 2^n := Nat.lt_two_pow_self
  have hJ : (J n : ℝ)+1 ≤ (2:ℝ)^(n+8) := by
    rw [pow_add]; norm_num
    exact_mod_cast (show J n + 1 ≤ 2^n * 256 by omega)
  have ep := etaMs_pos n p
  have inv : 1 / etaMs n p ≤ (2:ℝ)^q := by
    calc
      1 / etaMs n p = (128*((J n:ℝ)+1))*(2:ℝ)^p := by
        rw [etaMs,one_div_div,_root_.one_div_pow,div_div_eq_mul_div,div_one]
      _ ≤ (128*(2:ℝ)^(n+8))*2^p := by gcongr
      _ = _ := by
        rw [show (128:ℝ)=2^7 by norm_num,←pow_add,←pow_add]
        congr 1
        unfold q
        omega
  have eta : 1/(2:ℝ)^q ≤ etaMs n p := by
    rw [div_le_iff₀ (by positivity)]
    have hi := (div_le_iff₀ ep).mp inv
    linarith
  have logbound : Real.logb 2 (1 / etaMs n p) ≤ q := by
    have hl := Real.logb_le_logb_of_le (b:=2) (by norm_num) (by positivity : 0 < 1 / etaMs n p) inv
    simpa only [Real.logb_pow,Real.logb_self_eq_one (by norm_num : 1 < (2:ℝ)),mul_one] using hl
  have L : LMs n p ≤ q := by
    unfold LMs
    apply max_le (by unfold q; omega)
    apply Nat.ceil_le.mpr
    linarith [show (0:ℝ) ≤ (q:ℝ) by positivity]
  have Ln : (LMs n p : ℝ)+1 ≤ (2:ℝ)^q := by
    exact_mod_cast (show LMs n p+1 ≤ 2^q from (Nat.succ_le_succ L).trans Nat.lt_two_pow_self)
  have A : max (1:ℝ) (ampLip 26) ≤ 2^85 := max_le (by norm_num) (by linarith [ampLip_26_le])
  have AP : (0:ℝ) < max 1 (ampLip 26) := lt_of_lt_of_le one_pos (le_max_left _ _)
  have den : (2:ℝ)^12 * ((LMs n p:ℝ)+1)^2 * max 1 (ampLip 26) ≤ 2^(97+2*q) := by
    calc _ ≤ (2:ℝ)^12 * ((2:ℝ)^q)^2 * 2^85 := by gcongr
         _ = _ := by rw [←pow_mul,←pow_add,←pow_add]; congr 1; omega
  have E : 1/(2:ℝ)^(3*q+97) ≤ eMat n p := by
    unfold eMat
    apply le_min
    · apply one_div_le_one_div_of_le (by norm_num)
      calc (16:ℝ) = 2^4 := by norm_num
           _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
    · calc
        _ = (1/(2:ℝ)^q)/(2:ℝ)^(97+2*q) := by rw [div_div,← pow_add,show 3*q+97 = q+(97+2*q) by omega]
        _ ≤ _ := by gcongr
  have total : 4*(J n+1)+(3*q+97)+(n+1) ≤ inExp n p := by unfold inExp q; omega
  rw [_root_.one_div_pow]
  calc
    _ ≤ 1/(2:ℝ)^(4*(J n+1)+(3*q+97)+(n+1)) :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) total)
    _ = ((1/16:ℝ)^(J n+1) * (1/(2:ℝ)^(3*q+97))) / (2*2^n) := by
      rw [pow_add _ (4*(J n+1)+(3*q+97)) (n+1),pow_add _ (4*(J n+1)) (3*q+97),
        pow_mul _ 4 (J n+1),show (2:ℝ)^4=16 by norm_num,show (2:ℝ)^(n+1)=2*2^n by ring,_root_.one_div_pow]
      field_simp
    _ ≤ _ := by unfold tauMs; gcongr

namespace Prm
open Refined

theorem coordinate_paper_operator {n p : ℕ} {U : unitaryGroup (Fin (2^n)) ℂ}
    {X : Matrix (Fin (2^n)) (Fin (2^n)) (DyC (inExp n p))}
    (h : ∀ i j, |((X i j).toC - (U : Matrix (Fin (2^n)) (Fin (2^n)) ℂ) i j).re| ≤ tauMs n p / (2*2^n) ∧
      |((X i j).toC - (U : Matrix (Fin (2^n)) (Fin (2^n)) ℂ) i j).im| ≤ tauMs n p / (2*2^n)) :
    ‖Exec.cm (inQC n p X) - (U : Matrix (Fin (2^n)) (Fin (2^n)) ℂ)‖ ≤ tauMs n p ∧ AddrP.AdmW n p X := by
  have ht : ‖Exec.cm (inQC n p X) - (U : Matrix (Fin (2^n)) (Fin (2^n)) ℂ)‖ ≤ tauMs n p := by
    apply norm_le_of_coord_le (tauMs_pos n p).le
    intro i j
    rw [Matrix.sub_apply]
    push_cast
    exact h i j
  exact ⟨ht, U, ht.trans (tauMs_le_tolW n p)⟩

theorem modulus_paper_operator {n p : ℕ} {U : unitaryGroup (Fin (2^n)) ℂ}
    {X : Matrix (Fin (2^n)) (Fin (2^n)) (DyC (inExp n p))}
    (h : ∀ i j, ‖(X i j).toC - (U : Matrix (Fin (2^n)) (Fin (2^n)) ℂ) i j‖ ≤ tauMs n p / (2*2^n)) :
    ‖Exec.cm (inQC n p X) - (U : Matrix (Fin (2^n)) (Fin (2^n)) ℂ)‖ ≤ tauMs n p/2 ∧ AddrP.AdmW n p X := by
  have hτ := (tauMs_pos n p).le
  have hb := norm_le_card_mul_of_entry_le (M := Exec.cm (inQC n p X) - (U : Matrix (Fin (2^n)) (Fin (2^n)) ℂ))
      (h := tauMs n p/(2*2^n)) (by positivity) (fun i j => by rw [Matrix.sub_apply]; exact h i j)
  have w : ‖Exec.cm (inQC n p X) - (U : Matrix (Fin (2^n)) (Fin (2^n)) ℂ)‖ ≤ tauMs n p/2 := by
    apply hb.trans
    push_cast
    rw [le_div_iff₀ (by norm_num)]
    field_simp
    exact le_rfl
  exact ⟨w,U,(w.trans (by linarith : tauMs n p/2 ≤ tauMs n p)).trans (tauMs_le_tolW n p)⟩


/-- Round each supplied component on the same dyadic grid used by the physical compiler. -/
noncomputable def roundedInput (n p : ℕ) (U : unitaryGroup (Fin (2^n)) ℂ) :
    Matrix (Fin (2^n)) (Fin (2^n)) (DyC (inExp n p)) :=
  fun i j => DyC.round ((U : Matrix (Fin (2^n)) (Fin (2^n)) ℂ) i j)

/-- The chosen format, its signed numerator widths and encoded volume, and the paper's
entry and operator tolerances for the same supplied dyadics and unitary. -/
structure CertifiedDenseInput (n p : ℕ) (U : unitaryGroup (Fin (2^n)) ℂ)
    (X : Matrix (Fin (2^n)) (Fin (2^n)) (DyC (inExp n p))) : Prop where
  exponent : inExp n p = 800 * (n+p+1)
  cell_count : (IBC.matCells X).length = 2*(2^n)^2
  index_bits : ∀ k < (IBC.matCells X).length, k.size ≤ 2*n+1
  signed_bits : ∀ z ∈ IBC.matCells X, z.natAbs.size + 1 ≤ inExp n p + 3
  row_sum_word_fits : inExp n p + n + 4 ≤ Tb n p
  total_bits : (IBC.matCells X).length * (inExp n p+3) ≤ 1606 * ((2^n)^2 * (n+p+1))
  grid_error : ∀ i j, ‖(X i j).toC - (U : Matrix (Fin (2^n)) (Fin (2^n)) ℂ) i j‖ ≤ (1/2:ℝ)^(inExp n p)
  paper_entry : ∀ i j, ‖(X i j).toC - (U : Matrix (Fin (2^n)) (Fin (2^n)) ℂ) i j‖ ≤ tauMs n p/(2*2^n)
  paper_operator : ‖Exec.cm (inQC n p X) - (U : Matrix (Fin (2^n)) (Fin (2^n)) ℂ)‖ ≤ tauMs n p

theorem certify_dense_input {n p : ℕ} {U : unitaryGroup (Fin (2^n)) ℂ}
    {X : Matrix (Fin (2^n)) (Fin (2^n)) (DyC (inExp n p))}
    (grid : ∀ i j, ‖(X i j).toC - (U : Matrix (Fin (2^n)) (Fin (2^n)) ℂ) i j‖ ≤ (1/2:ℝ)^(inExp n p)) :
    CertifiedDenseInput n p U X := by
  have entry : ∀ i j, ‖(X i j).toC - (U : Matrix (Fin (2^n)) (Fin (2^n)) ℂ) i j‖ ≤ tauMs n p/(2*2^n) :=
    fun i j => (grid i j).trans (requested_grid_le n p)
  have count : (IBC.matCells X).length = 2*(2^n)^2 := by
    simp [IBC.matCells,List.length_flatMap,List.sum_replicate,pow_two]
    ring
  refine ⟨rfl,count,?_,?_,?_,?_,grid,entry,?_⟩
  · intro k hk
    apply Nat.size_le.mpr
    rw [count] at hk
    rw [pow_succ,Nat.mul_comm 2 n,pow_mul,mul_comm]
    exact hk
  · intro z hz
    have word {v : ℤ} (hv : |v| ≤ (2:ℤ)^(inExp n p+1)) : v.natAbs.size+1 ≤ inExp n p+3 := by
      have hcZ : (v.natAbs : ℤ) ≤ (2:ℤ)^(inExp n p+1) := by simpa only [Int.natCast_natAbs] using hv
      have hb : v.natAbs ≤ (2:ℕ)^(inExp n p+1) := by exact_mod_cast hcZ
      have hc : v.natAbs < (2:ℕ)^(inExp n p+2) := by
        rw [show inExp n p+2=(inExp n p+1)+1 by omega,pow_succ]
        have : 0 < (2:ℕ)^(inExp n p+1) := by positivity
        omega
      exact Nat.succ_le_succ (Nat.size_le.mpr hc)
    simp only [IBC.matCells,List.mem_flatMap,List.mem_cons,List.not_mem_nil,or_false] at hz
    obtain ⟨i,_,j,_,h⟩ := hz
    have hu := (norm_apply_le_norm (U : Matrix (Fin (2^n)) (Fin (2^n)) ℂ) i j).trans
      (norm_le_one_of_mem_unitaryGroup U.property)
    have hbits := DyC.bounded hu (grid i j)
    rcases h with rfl|rfl
    · exact word hbits.1
    · exact word hbits.2
  · change 800*(n+p+1)+n+4 ≤ 2000*(n+p+1)
    omega
  · rw [count,inExp]
    calc
      _ ≤ 2*(2^n)^2 * (803*(n+p+1)) := by gcongr; omega
      _ = _ := by ring
  · exact (coordinate_paper_operator (U := U) (X := X) fun i j =>
      ⟨(Complex.abs_re_le_norm _).trans (entry i j), (Complex.abs_im_le_norm _).trans (entry i j)⟩).1

theorem roundedInput_certified (n p : ℕ) (U : unitaryGroup (Fin (2^n)) ℂ) :
    CertifiedDenseInput n p U (roundedInput n p U) :=
  certify_dense_input fun _ _ => DyC.norm_round_sub _

theorem CertifiedDenseInput.read_charge {n p : ℕ} {U : unitaryGroup (Fin (2^n)) ℂ}
    {X : Matrix (Fin (2^n)) (Fin (2^n)) (DyC (inExp n p))}
    (h : CertifiedDenseInput n p U X) {k : ℕ} (hk : k < (IBC.matCells X).length)
    {z : ℤ} (hz : z ∈ IBC.matCells X) : IBC.acc k z ≤ 806*(n+p+1) := by
  have a := h.index_bits k hk
  have w := h.signed_bits z hz
  unfold inExp at w
  unfold IBC.acc
  omega

theorem CertifiedDenseInput.row_sum_fits {n p : ℕ} {U : unitaryGroup (Fin (2^n)) ℂ}
    {X : Matrix (Fin (2^n)) (Fin (2^n)) (DyC (inExp n p))}
    (h : CertifiedDenseInput n p U X) (xs : List ℤ) (len : xs.length ≤ 2^n)
    (input : ∀ z ∈ xs, z ∈ IBC.matCells X) : xs.sum.natAbs.size + 1 ≤ Tb n p := by
  let E := inExp n p
  have acc (ys : List ℤ) (mem : ∀ z ∈ ys, z ∈ IBC.matCells X) :
      ys.sum.natAbs ≤ ys.length * 2^(E+2) := by
    induction ys with
    | nil => simp
    | cons z ys ih =>
      have prior := ih (fun v hv => mem v (List.mem_cons_of_mem _ hv))
      have sz : z.natAbs.size ≤ E+2 := by have := h.signed_bits z (mem z (List.mem_cons_self ..)); unfold E; omega
      have hz := (Nat.size_le.mp sz).le
      calc
        _ ≤ z.natAbs + ys.sum.natAbs := Int.natAbs_add_le _ _
        _ ≤ 2^(E+2) + ys.length * 2^(E+2) := Nat.add_le_add hz prior
        _ = _ := by simp [Nat.add_mul]; omega
  have bd : xs.sum.natAbs ≤ 2^(n+(E+2)) := by
    rw [pow_add]
    exact (acc xs input).trans (Nat.mul_le_mul_right _ len)
  have strict : xs.sum.natAbs < 2^(n+(E+2)+1) := by
    rw [pow_succ]
    have : 0 < 2^(n+(E+2)) := by positivity
    omega
  have sz := Nat.size_le.mpr strict
  have fit := h.row_sum_word_fits
  unfold E at sz
  omega

theorem CertifiedDenseInput.dense_read_cost {n p : ℕ} {U : unitaryGroup (Fin (2^n)) ℂ}
    {X : Matrix (Fin (2^n)) (Fin (2^n)) (DyC (inExp n p))}
    (h : CertifiedDenseInput n p U X) :
    (∑ k : Fin (IBC.matCells X).length, IBC.acc k.val ((IBC.matCells X).get k)) ≤
      1612*((2^n)^2*(n+p+1)) := by
  calc
    _ ≤ ∑ _k : Fin (IBC.matCells X).length, 806*(n+p+1) :=
      Finset.sum_le_sum fun k _ => h.read_charge k.isLt (List.get_mem (IBC.matCells X) k)
    _ = _ := by simp [h.cell_count]; ring

end Prm
end LinearQuerySynthesis

/- Supporting definitions and lemmas (`gEnt_size`, `pairE_size`, `slotB`, `size_ite_le`, `slotE_size`, `sum_const_on`, ...). -/
import LinearQuerySynthesis.Consistency.LargeFractionDefs

/-! ## Appendix H.2: the program of the larger-fraction scan (standalone check) -/

set_option autoImplicit false

namespace LinearQuerySynthesis

namespace Refined

namespace LFC

open SLC XC Exec Exec.OnePass Exec.LargeFraction

/-! ### Sizes -/

section Size

variable (m s c b W B : ℕ)

theorem gEnt_size (u a j t : ℕ) : (gEnt m s u a j t).size ≤ 4 := by
  unfold gEnt; split_ifs <;> simp [XE.size, WExp.size]

theorem pairE_size (u a j t : ℕ) : (pairE m s B u a j t).size ≤ 6 := by
  unfold pairE; split_ifs <;> simp [XE.size, WExp.size]

/-- The size bound of slot `q` of a step. -/
def slotB (s q : ℕ) : ℕ :=
  if q < 4 * s + 2 then 4 * s + 1 else if q < 4 * s + 2 + 2 * (s * s) then 4
  else if q < oT s + 1 then 4 * s + 1 else if q < oP s then 15 else 6

theorem size_ite_le {p : Prop} [Decidable p] {x y : XE} {n : ℕ} (hx : p → x.size ≤ n)
    (hy : ¬p → y.size ≤ n) : (if p then x else y).size ≤ n := by
  split_ifs with h
  exacts [hx h, hy h]

/-- Resolve `slotB s q` from the hypotheses on `q`. -/
macro "lf_slotb" : tactic => `(tactic| (unfold slotB oT oP; first
  | rw [ite_eq_left (by omega)]
  | rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  | rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  | rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left (by omega)]
  | rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega)]))

theorem slotE_size (u q : ℕ) : (slotE m s c b W B u q).size ≤ slotB s q := by
  unfold slotE
  simp only [oT, oP]
  repeat' (apply size_ite_le <;> intro _)
  all_goals lf_slotb
  all_goals first
    | omega
    | (simp only [XE.size]; rw [ChildC.size_sumE_three _ (fun _ => rfl)])
    | simp [XE.size, WExp.size]

theorem sum_const_on {f : ℕ → ℕ} {n : ℕ} (c : ℕ) (h : ∀ q < n, f q = c) :
    ∑ q ∈ Finset.range n, f q = n * c := by
  rw [Finset.sum_congr rfl (fun q hq => h q (Finset.mem_range.1 hq))]
  simp

theorem slotB_sum : ∑ q ∈ Finset.range (SS s), slotB s q = 80 * (s * s) + 18 * s + 93 := by
  rw [show SS s = (4 * s + 2) + (2 * (s * s) + ((2 * s + 1) + (6 + 8 * (s * s)))) by
    unfold SS; ring]
  rw [Finset.sum_range_add _ (4 * s + 2), Finset.sum_range_add _ (2 * (s * s)),
    Finset.sum_range_add _ (2 * s + 1), Finset.sum_range_add _ 6,
    sum_const_on (n := 4 * s + 2) (4 * s + 1)
      (fun q hq => by lf_slotb),
    sum_const_on (n := 2 * (s * s)) 4
      (fun q hq => by lf_slotb),
    sum_const_on (n := 2 * s + 1) (4 * s + 1)
      (fun q hq => by lf_slotb),
    sum_const_on (n := 6) 15 (fun q hq => by lf_slotb),
    sum_const_on (n := 8 * (s * s)) 6
      (fun q hq => by lf_slotb)]
  ring

/-- **The size of one step**: at most `80 s² + 18 s + 93` instructions. -/
theorem step_size (u : ℕ) :
    ∑ q ∈ Finset.range (SS s), (slotE m s c b W B u q).size ≤ 80 * (s * s) + 18 * s + 93 := by
  rw [← slotB_sum s]
  exact Finset.sum_le_sum fun q _ => slotE_size m s c b W B u q

theorem cntE_size (u t : ℕ) : (cntE m s W u t).size ≤ 5 := by
  unfold cntE; split_ifs <;> simp [XE.size, WExp.size]

theorem r0Ent_size (p : ℕ) : (r0Ent s b p).size ≤ 1 := by
  unfold r0Ent; split_ifs <;> simp [XE.size, WExp.size]

theorem g0Ent_size (p : ℕ) : (g0Ent s c p).size ≤ 1 := by
  unfold g0Ent; split_ifs <;> simp [XE.size, WExp.size]

/-- **The size of the program**: `4 s² + m (80 s² + 18 s + 93) + 15 m`. -/
theorem lfProg_size :
    xletsSize (lfProg m s c b W B) ≤
      4 * (s * s) + m * (80 * (s * s) + 18 * s + 93) + 15 * m := by
  unfold lfProg
  simp only [xletsSize_append, xletsSize_ofFn]
  have h1 : ∑ p : Fin (2 * (s * s)), (r0Ent s b p).size ≤ 2 * (s * s) := by
    calc _ ≤ ∑ _p : Fin (2 * (s * s)), 1 := Finset.sum_le_sum fun p _ => r0Ent_size s b p
      _ = _ := by simp
  have h2 : ∑ p : Fin (2 * (s * s)), (g0Ent s c p).size ≤ 2 * (s * s) := by
    calc _ ≤ ∑ _p : Fin (2 * (s * s)), 1 := Finset.sum_le_sum fun p _ => g0Ent_size s c p
      _ = _ := by simp
  have h3 : ∑ p : Fin (m * SS s), (stepEnt m s c b W B p).size ≤
      m * (80 * (s * s) + 18 * s + 93) := by
    calc _ ≤ ∑ p : Fin (m * SS s), slotB s (p % SS s) :=
          Finset.sum_le_sum fun p _ => slotE_size m s c b W B _ _
      _ = ∑ p ∈ Finset.range (m * SS s), slotB s (p % SS s) :=
          Fin.sum_univ_eq_sum_range (fun p => slotB s (p % SS s)) _
      _ = _ := by rw [SelC.sum_mod_range (slotB s) (SS s) m, slotB_sum]
  have h4 : ∑ p : Fin (3 * m), (cntEnt m s W p).size ≤ 3 * m * 5 := by
    calc _ ≤ ∑ _p : Fin (3 * m), 5 := Finset.sum_le_sum fun p _ => cntE_size m s W _ _
      _ = _ := by simp
  omega

/-- **The H.2 instance**: scanning `m₀ = 16 s ≤ d` rows, the program has at most `256 d s²`
instructions. -/
theorem lfScanProg_size {k s : ℕ} (hs1 : 1 ≤ s) (h16 : 16 * s ≤ k + s) (c b W B : ℕ) :
    xletsSize (lfProg (16 * s) s c b W B) ≤ 256 * ((k + s) * (s * s)) := by
  have h := lfProg_size (16 * s) s c b W B
  have hss : s ≤ s * s := Nat.le_mul_self s
  have e1 : 4 * (s * s) + 16 * s * (80 * (s * s) + 18 * s + 93) + 15 * (16 * s) =
      80 * (16 * s * (s * s)) + 18 * (16 * s * s) + 4 * (s * s) + 108 * (16 * s) := by ring
  have a1 : 16 * s * (s * s) ≤ (k + s) * (s * s) := Nat.mul_le_mul_right _ h16
  have a2 : 16 * s * s ≤ (k + s) * (s * s) := by
    calc 16 * s * s ≤ (k + s) * s := Nat.mul_le_mul_right _ h16
      _ ≤ (k + s) * (s * s) := Nat.mul_le_mul_left _ hss
  have a3 : 16 * s ≤ (k + s) * (s * s) := by
    calc 16 * s ≤ k + s := h16
      _ ≤ (k + s) * (s * s) := Nat.le_mul_of_pos_right _ (Nat.mul_pos hs1 hs1)
  have a4 : s * s ≤ (k + s) * (s * s) := Nat.le_mul_of_pos_left _ (by omega)
  omega

/-- **The gate arithmetic** with the target word length `lfW d = 40 ⌈log₂ d⌉ + 480`: a circuit of
at most `2 + 32 W² · size` gates with `size ≤ 256 d s²` has at most `2^32 d s² (1 + ⌈log₂ d⌉)²`. -/
theorem lf_gate_arith {d s n size : ℕ} (hs1 : 1 ≤ s) (hd1 : 1 ≤ d)
    (hn : n ≤ 2 + 32 * lfW d ^ 2 * size) (hsz : size ≤ 256 * (d * (s * s))) :
    n ≤ 2 ^ 32 * d * s ^ 2 * (1 + Nat.clog 2 d) ^ 2 := by
  have hW : lfW d ^ 2 ≤ 230400 * (1 + Nat.clog 2 d) ^ 2 := by
    have h1 : lfW d ≤ 480 * (1 + Nat.clog 2 d) := by unfold lfW; omega
    calc lfW d ^ 2 ≤ (480 * (1 + Nat.clog 2 d)) ^ 2 := Nat.pow_le_pow_left h1 2
      _ = 230400 * (1 + Nat.clog 2 d) ^ 2 := by ring
  have hZ : 1 ≤ d * (s * s) * (1 + Nat.clog 2 d) ^ 2 :=
    Nat.mul_pos (Nat.mul_pos hd1 (Nat.mul_pos hs1 hs1)) (Nat.pow_pos (by omega))
  calc n ≤ 2 + 32 * lfW d ^ 2 * size := hn
    _ ≤ 2 + 32 * (230400 * (1 + Nat.clog 2 d) ^ 2) * (256 * (d * (s * s))) := by gcongr
    _ = 2 + 1887436800 * (d * (s * s) * (1 + Nat.clog 2 d) ^ 2) := by ring
    _ ≤ 4294967296 * (d * (s * s) * (1 + Nat.clog 2 d) ^ 2) := by omega
    _ = 2 ^ 32 * d * s ^ 2 * (1 + Nat.clog 2 d) ^ 2 := by ring

end Size

/-! ### The layout and the value function agree -/

section Lookup

variable {ρ : Type*} {m s c b B : ℕ} {X : Matrix ρ (Fin s) QC} {rows : List ρ} {x : ℕ → ℤ}

theorem lfV_step {u q : ℕ} (hu : u < m) (hq : q < SS s) :
    lfV m s c b B X rows x (stB m s u + q) = stepV m s c b B X rows x u q := by
  have h1 := CholC.lt_block hu hq
  unfold lfV
  rw [ite_eq_right (by unfold stB oS oG0 oR0; omega), ite_eq_right (by unfold stB oS; omega),
    ite_eq_right (by unfold stB; omega), ite_eq_left (by unfold stB oC; omega),
    show stB m s u + q - oS m s = u * SS s + q by unfold stB; omega,
    (CholC.div_mod_block hq).1, (CholC.div_mod_block hq).2]

theorem lfV_cnt {u t : ℕ} (hu : u < m) (ht : t < 3) :
    lfV m s c b B X rows x (oC m s + (u * 3 + t)) = cntV m s c b X rows x u t := by
  have h1 := CholC.lt_block hu ht
  unfold lfV
  rw [ite_eq_right (by unfold oC oS oG0 oR0; omega), ite_eq_right (by unfold oC oS; omega),
    ite_eq_right (by unfold oC; omega), ite_eq_right (by omega), Nat.add_sub_cancel_left,
    (CholC.div_mod_block ht).1, (CholC.div_mod_block ht).2]

theorem lfV_selI {u : ℕ} (hu : u < m) :
    lfV m s c b B X rows x (selI m s u) = selT m s c b X rows x u := by
  rw [show selI m s u = oC m s + (u * 3 + 2) by unfold selI; ring, lfV_cnt hu (by norm_num)]
  simp [cntV]

end Lookup

end LFC

end Refined

end LinearQuerySynthesis

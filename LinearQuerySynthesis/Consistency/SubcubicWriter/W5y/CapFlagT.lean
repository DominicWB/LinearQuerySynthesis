import LinearQuerySynthesis.Consistency.SubcubicWriter.W5y.CapFlag

set_option autoImplicit false

/-! `ovfFlag_twin_const` (constant fit width) and `ovfFlag_twin_pf` (matching the overflow-flag interface). -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace FrontTwin

namespace PK

open IBC IBC.LP IBC.LP.TW5 SLC TwinRC
open RowsTwin (zeroCst patch)

/-- Three lists one after the other on an empty memory. -/
theorem heapAt_app3 (A B C : List ℤ) :
    HeapAt ⟨[], A ++ B ++ C⟩ 0 A ∧ HeapAt ⟨[], A ++ B ++ C⟩ A.length B ∧
      HeapAt ⟨[], A ++ B ++ C⟩ (A.length + B.length) C := by
  refine ⟨⟨by simp, fun j hj => ?_⟩, ⟨by simp, fun j hj => ?_⟩, ⟨by simp; omega, fun j hj => ?_⟩⟩
  · show (A ++ B ++ C).getD (0 + j) 0 = A.getD j 0
    rw [Nat.zero_add, List.append_assoc, List.getD_append _ _ _ _ hj]
  · show (A ++ B ++ C).getD (A.length + j) 0 = B.getD j 0
    rw [List.append_assoc, List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left,
      List.getD_append _ _ _ _ hj]
  · show (A ++ B ++ C).getD (A.length + B.length + j) 0 = C.getD j 0
    rw [List.getD_append_right _ _ _ _ (by simp), List.length_append, Nat.add_sub_cancel_left]

/-- The work arithmetic of the flag. -/
theorem flag_arith (C₂ n W l1 lR vO : ℕ) (hl1 : l1 = 48 * n + 8) (hlR : lR = n * W + 2)
    (hvO : vO ≤ C₂ * (n + l1 + 1 + 1) * (W + 1) ^ 3) :
    1 + ((99 * n + 18) + 7 * l1 + (1 + (1 + (1 + ((2 + (n * W + 2) * 4) + 7 * lR +
      (2 + 7 * 1 + ((C₂ * (n + l1 + 1 + 1) * (W + 1) ^ 3 + 2 ^ (C₂ + 1) *
        (2 * (n * W + 2 + C₂ * (n + l1 + 1 + 1) * (W + 1) ^ 3) + 1)) + 7 * vO + (1 + (2 + 2)) + 10) + 10) +
        10)))) + 10) ≤
      1000 * (2 ^ (C₂ + 1) + 1) * (C₂ + 1) * (n + 1) * (W + 1) ^ 3 := by
  subst hl1 hlR
  have hA1 : 1 ≤ (n + 1) * (W + 1) ^ 3 := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hW3 : W + 1 ≤ (W + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
  have hnW : n * W ≤ (n + 1) * (W + 1) ^ 3 :=
    calc n * W ≤ (n + 1) * (W + 1) := Nat.mul_le_mul (by omega) (by omega)
      _ ≤ (n + 1) * (W + 1) ^ 3 := Nat.mul_le_mul_left _ hW3
  have hn : n ≤ (n + 1) * (W + 1) ^ 3 := by
    have : n + 1 ≤ (n + 1) * (W + 1) ^ 3 := Nat.le_mul_of_pos_right _ (by positivity)
    omega
  have hT : C₂ * (n + (48 * n + 8) + 1 + 1) * (W + 1) ^ 3 ≤ 50 * (C₂ * ((n + 1) * (W + 1) ^ 3)) :=
    calc C₂ * (n + (48 * n + 8) + 1 + 1) * (W + 1) ^ 3 ≤ C₂ * (50 * (n + 1)) * (W + 1) ^ 3 := by
          apply Nat.mul_le_mul_right; apply Nat.mul_le_mul_left; omega
      _ = 50 * (C₂ * ((n + 1) * (W + 1) ^ 3)) := by ring
  have hY : 2 ^ (C₂ + 1) * (2 * (n * W + 2 + C₂ * (n + (48 * n + 8) + 1 + 1) * (W + 1) ^ 3) + 1) ≤
      2 * (2 ^ (C₂ + 1) * ((n + 1) * (W + 1) ^ 3)) + 5 * 2 ^ (C₂ + 1) +
        100 * (2 ^ (C₂ + 1) * (C₂ * ((n + 1) * (W + 1) ^ 3))) :=
    calc 2 ^ (C₂ + 1) * (2 * (n * W + 2 + C₂ * (n + (48 * n + 8) + 1 + 1) * (W + 1) ^ 3) + 1)
        ≤ 2 ^ (C₂ + 1) * (2 * ((n + 1) * (W + 1) ^ 3) + 4 + 100 * (C₂ * ((n + 1) * (W + 1) ^ 3)) + 1) :=
          Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  have hK : 2 ^ (C₂ + 1) ≤ 2 ^ (C₂ + 1) * ((n + 1) * (W + 1) ^ 3) := Nat.le_mul_of_pos_right _ hA1
  have hR : 1000 * (2 ^ (C₂ + 1) + 1) * (C₂ + 1) * (n + 1) * (W + 1) ^ 3 =
      1000 * (2 ^ (C₂ + 1) * (C₂ * ((n + 1) * (W + 1) ^ 3))) + 1000 * (2 ^ (C₂ + 1) * ((n + 1) * (W + 1) ^ 3)) +
        1000 * (C₂ * ((n + 1) * (W + 1) ^ 3)) + 1000 * ((n + 1) * (W + 1) ^ 3) := by ring
  rw [hR]
  generalize 2 ^ (C₂ + 1) * (2 * (n * W + 2 + C₂ * (n + (48 * n + 8) + 1 + 1) * (W + 1) ^ 3) + 1) = Y at hY ⊢
  generalize 2 ^ (C₂ + 1) * (C₂ * ((n + 1) * (W + 1) ^ 3)) = Q3 at hY ⊢
  generalize 2 ^ (C₂ + 1) * ((n + 1) * (W + 1) ^ 3) = Q2 at hY hK ⊢
  generalize C₂ * (n + (48 * n + 8) + 1 + 1) * (W + 1) ^ 3 = T at hT hvO ⊢
  generalize C₂ * ((n + 1) * (W + 1) ^ 3) = Q1 at hT ⊢
  generalize (n + 1) * (W + 1) ^ 3 = A at hA1 hnW hn ⊢
  generalize 2 ^ (C₂ + 1) = K at hY hK ⊢
  generalize n * W = P at hnW ⊢
  omega

/-- **The flag at one argument list.** -/
theorem flag_pt {T₂ : LProg} {C₂ : ℕ} (hT₂ : CompLetsOut T₂ C₂) (W e n : ℕ) :
    PT (flagP T₂) [(W : ℤ), (e : ℤ), (n : ℤ)] (fun _ => True) [((WiredOverflow.flag W (2 ^ (e + 1)) n : ℕ) : ℤ)]
      (1000 * (2 ^ (C₂ + 1) + 1) * (C₂ + 1) * (n + 1) * (W + 1) ^ 3) 12 := by
  rw [flagP_eq]
  rcases Nat.eq_zero_or_pos W with rfl | hW
  · refine pt_mono (pt_iteF (.var 0) (by simp [Atom.WS]) (by simp [Atom.ev])
      (pt_eq (pt_outs _ (by simp [Atom.WS])) ?_) (mainF_pt 1 e n hT₂ le_rfl).ws) ?_ ?_
    · rw [flag_zero]; simp [Atom.ev]
    · simp only [List.length_cons, List.length_nil]
      have h1 : 1 ≤ (2 ^ (C₂ + 1) + 1) * (C₂ + 1) * (n + 1) * (0 + 1) ^ 3 :=
        Nat.one_le_iff_ne_zero.mpr (by positivity)
      calc 1 + 2 * (0 + 1) ≤ 1000 * ((2 ^ (C₂ + 1) + 1) * (C₂ + 1) * (n + 1) * (0 + 1) ^ 3) := by omega
        _ = _ := by ring
    · simp [argsLmax, Atom.lmax]
  · have hl1 : (v1E W e n).length = 48 * n + 8 := encLEs_zs_length W _ n
    have hlR : (vRE W n).length = n * W + 2 := by simp [encL]
    obtain ⟨h1, h2, h3⟩ := heapAt_app3 (v1E W e n) (encL (GateTwin.srcTab n (inWords W) (n * W) (n * W + 1)))
      (encL [n])
    have hvO := out_len_le (hT₂ W n (n * W + 2) (n * W) (n * W + 1) (inWords W) (zsE W e n) [n] 0
      (v1E W e n).length ((v1E W e n).length + (encL (GateTwin.srcTab n (inWords W) (n * W) (n * W + 1))).length))
      rfl ⟨rfl, h1, h2, h3, letsOK_zs W _ n, hW, fun i _ => by simp [inWords],
        fun u hu => by simp at hu; subst hu; simp⟩
    refine pt_mono (pt_eq (pt_iteT (.var 0) (by simp [Atom.WS]) (by simp [Atom.ev]; omega)
      (mainF_pt W e n hT₂ hW) (by simp [TW5.outs, LProg.WS, Atom.WS])) ?_) ?_ le_rfl
    · rw [flag_eq]
    · exact flag_arith C₂ n W _ _ _ hl1 hlR hvO

end PK

open PK
open IBC IBC.LP SLC TwinRC

/-- **The flag of the overflow test, constant fit width** (stronger than `ovfFlag_twin_pf`: the fit width
is a constant, free of `W`, `e` and `n`). -/
theorem ovfFlag_twin_const : ∃ (T : LProg) (C : ℕ), ∀ (W e n : ℕ),
    IsTwin T 3 (fun xs _ => xs = [(W : ℤ), (e : ℤ), (n : ℤ)])
      (fun _ _ => [(WiredOverflow.flag W (2 ^ (e + 1)) n : ℤ)])
      (fun _ => C * (n + 1) * (W + 1) ^ 3) (fun _ => C) := by
  obtain ⟨T₂, C₂, hT₂⟩ := GateTwin.compLetsOut_twin
  refine ⟨flagP T₂, 1000 * (2 ^ (C₂ + 1) + 1) * (C₂ + 1), fun W e n => ?_⟩
  have hB : 12 ≤ 1000 * (2 ^ (C₂ + 1) + 1) * (C₂ + 1) := by
    have : 1 ≤ (2 ^ (C₂ + 1) + 1) * (C₂ + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
    calc 12 ≤ 1000 * ((2 ^ (C₂ + 1) + 1) * (C₂ + 1)) := by omega
      _ = _ := by ring
  exact (ofPT (flag_pt hT₂ W e n) rfl le_rfl hB).mono (fun xs m _ hp => ⟨hp, trivial⟩)
    (fun _ _ _ _ => rfl) (fun _ => le_rfl) (fun _ => le_rfl)

/-- **Overflow-test flag twin `ovfFlag_twin_pf`**, derived from `ovfFlag_twin_const`. -/
theorem ovfFlag_twin_pf : ∃ (T : LProg) (C : ℕ), ∀ (W e n : ℕ),
    IsTwin T 3 (fun xs _ => xs = [(W : ℤ), (e : ℤ), (n : ℤ)])
      (fun _ _ => [(WiredOverflow.flag W (2 ^ (e + 1)) n : ℤ)])
      (fun _ => C * (n + 1) * (W + 1) ^ 3) (fun _ => (W + e + n + 2).size + C) := by
  obtain ⟨T, C, h⟩ := ovfFlag_twin_const
  exact ⟨T, C, fun W e n => (h W e n).mono (fun _ _ _ hp => hp) (fun _ _ _ _ => rfl) (fun _ => le_rfl)
    (fun _ => Nat.le_add_left _ _)⟩

end FrontTwin

end RandomSubcubic

end LinearQuerySynthesis


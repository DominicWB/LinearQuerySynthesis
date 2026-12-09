import LinearQuerySynthesis.RandomSubcubic.CachedCoefficient

/-! The operand bounds of the shared rows suffice to construct both record
words on every tape. Each word uses a pass over labels and one phase search.
Z is the public maximum bit width for the final index and arithmetic. -/
namespace LinearQuerySynthesis.RandomSubcubic.CachedCoefficient
open Exec ColumnCache Matrix StageWidths
set_option maxHeartbeats 1350000
variable {L k s : ℕ}

def magnitude (s v L : ℕ) := s*rowMag s (2^(v+1)) L*2^v+2

theorem operands {K L e v : ℕ} (b bz P : ℕ) (V : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC)
    (z : Grid (2^K) L) (i : Fin s) (hz : 9≤bz) (hp : (4:ℝ)^K*(30*(1/2:ℝ)^bz)≤1/8)
    (hv : ∀ a c, Bd (2^e) ((2^v:ℕ):ℝ) (V a c)) (ma : Label L k) :
    Bd (2^b) (magnitude s v L:ℝ) (cached (data b bz P V z i).val.reverse ma.1 ma.2) := by
  let Z := phaseQ (s:=s) bz K P z
  let D := diagonalC V.toBlocks₂₂ Z
  let T := QArr.ofMat V.toBlocks₂₁
  have zz (a j : Fin s) : Bd (2^bz) 2 (Z.get a j) :=
    (phaseQ_entry_bd hz hp P z a j).mono dvd_rfl (by norm_num)
  have cc (a j) : Bd (2^e) ((2^v:ℕ):ℝ) (T.get a j) := by dsimp [T]; rw [QArr.get_ofMat]; exact hv _ _
  have dx (a j : Fin s) : Bd (2^(e+bz)) ((2^(v+1):ℕ):ℝ) (D.val.get a j) := by
    change Bd _ _ ((QArr.ofMat (Matrix.of fun x y => V.toBlocks₂₂ x y*Z.get y y)).get a j)
    rw [QArr.get_ofMat,Matrix.of_apply,pow_add]
    have m := (hv (.inr a) (.inr j)).mul (zz j j)
    push_cast at m ⊢
    rw [pow_succ]; exact m
  rw [data_val,List.reverse_reverse,←diagonal_val]
  let cache := (List.range L).map fun h => colRow b Z D.val T i (h+1)
  change Bd _ _ (cached cache ma.1 ma.2)
  by_cases h : ma.1.val-1<L
  · have lim : ma.1.val-1 < cache.length := by simpa [cache] using h
    have eq : cache.getD (ma.1.val-1) (QArr.ofMat 0) = colRow b Z D.val T i (ma.1.val-1+1) := by
      rw [List.getD_eq_getElem _ _ lim]; simp only [cache,List.getElem_map,List.getElem_range]
    rw [cached,eq,colRow,Nat.add_sub_cancel]
    apply (pathOut_bd (b:=b) zz dx cc i ma.2).mono dvd_rfl
    unfold magnitude
    exact_mod_cast Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (rowMag_mono _ _ h.le))) _
  · have lim : cache.length≤ma.1.val-1 := by simpa [cache] using Nat.le_of_not_gt h
    rw [cached,List.getD_eq_default _ _ lim,QArr.get_ofMat,Matrix.zero_apply]
    exact ⟨DenC.zero _,by simp [QC.toC_zero]⟩

theorem magnitude_bits {s n : ℕ} (hs : s≤2^n) (L v : ℕ) :
    (magnitude s v L).size≤ n+1+(n+v+2)*L+v+3 := by
  have p := Nat.one_le_two_pow (n:=v)
  have bb : s*2^(v+1)+1≤2^(n+v+2) := by
    rw [show n+v+2=(n+(v+1))+1 by omega,pow_succ 2 (n+(v+1)),pow_add 2 n (v+1)]
    have h := Nat.mul_le_mul_right (2^(v+1)) hs
    have pp : 0<2^n*2^(v+1) := by positivity
    omega
  have r : rowMag s (2^(v+1)) L≤2^(1+(n+v+2)*L) := by
    rw [rowMag,pow_add 2 1 ((n+v+2)*L),pow_mul 2 (n+v+2) L]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bb _)
  have e : s*rowMag s (2^(v+1)) L*2^v≤2^(n+(1+(n+v+2)*L)+v) := by
    rw [pow_add 2 (n+(1+(n+v+2)*L)) v,pow_add 2 n (1+(n+v+2)*L)]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hs r)
  have exp : n+1+(n+v+2)*L+v+3=(n+(1+(n+v+2)*L)+v)+3 := by omega
  apply Nat.size_le.mpr
  rw [exp,pow_add _ _ 3]
  have pp : 0<2^(n+(1+(n+v+2)*L)+v) := by positivity
  unfold magnitude; omega

variable [NeZero k]

theorem first_cost {Q prec bB bR K₁ K₂ Mo Z : ℕ} (g : Label L k → QC)
    (he : ∀ ma, Bd (2^bR) (Mo:ℝ) (g ma)) (hMo2 : 2≤Mo) (hprec : 7≤prec)
    (t : Fin Q)
    (hZ : Zof (Mo ^ 2 + L + 4) (4 * (2 ^ bR * 2 ^ bR)) ≤ Z) (hL : (L + 1).size ≤ Z)
    (h2 : 2 ≤ Z)
    (hZ1 : Zof ((Q + 1) * (2 * Enum.card (Fin (L + 1) × Fin k) * (L * Mo ^ 2 + 1) + 2))
      (4 * (2 ^ bR * 2 ^ bR)) ≤ Z)
    (hZ2 : ((Enum.card (Fin (L + 1) × Fin k) + 1) *
      (Q * (2 * Enum.card (Fin (L + 1) × Fin k) * (L * Mo ^ 2 + 1) + 2)) + Q + 2^bB +
        Enum.card (Fin (L + 1) × Fin k) + 3).size ≤ Z)
    (hcX : (Enum.card ((Fin (L + 1) × Fin k) ⊕ Unit)).size ≤ Z)
    (hcR : (Enum.card (RecT Q (2^bB))).size ≤ Z) (hcC : (Enum.card (TgC L (Fin k))).size ≤ Z) :
    (first K₁ K₂ Q prec bB g t).cost ≤
      colWordOps (Enum.card (Fin (L + 1) × Fin k)) (CEnum.dsteps ((Fin (L + 1) × Fin k) ⊕ Unit))
        (CEnum.dsteps (RecT Q (2^bB))) (CEnum.dsteps (TgC L (Fin k))) K₁ K₂ * uN Z +
        angCost prec bB (2 ^ bR) (Mo) := by
  obtain ⟨hmd,hma,hmc,hph,hphv⟩ := facts g he hMo2 hprec hL hZ
  have := ampWord₁C_cost_le K₁ K₂ Q (2^bB) (lgC 0) t (by positivity) hmd hma hmc hph hphv
    (fun g => codeColC_cost_le (K₁ := K₁) (0 : Fin k) g hcC h2) hZ1 hZ2 hcX hcR h2
  unfold first
  have e : colWordOps (Enum.card (Fin (L + 1) × Fin k))
      (CEnum.dsteps ((Fin (L + 1) × Fin k) ⊕ Unit)) (CEnum.dsteps (RecT Q (2^bB)))
      (CEnum.dsteps (TgC L (Fin k))) K₁ K₂ * uN Z =
      Enum.card (Fin (L + 1) × Fin k) * (6 * uN Z) +
        (9 * Enum.card (Fin (L + 1) × Fin k) + 18 + CEnum.dsteps ((Fin (L + 1) × Fin k) ⊕ Unit) +
          CEnum.dsteps (RecT Q (2^bB)) + 2 * K₂) * uN Z + uN Z +
        (2 * CEnum.dsteps (TgC L (Fin k)) + 5 * K₁) * uN Z + uN Z := by
    unfold colWordOps; ring
  omega

theorem second_cost {Q prec bB bR K₁ K₂ Mo Z : ℕ} (g : Label L k → QC)
    (he : ∀ ma, Bd (2^bR) (Mo:ℝ) (g ma)) (hMo2 : 2≤Mo) (hprec : 7≤prec)
    (lb : Fin K₁ → ZMod 2)
    (hZ : Zof (Mo ^ 2 + L + 4) (4 * (2 ^ bR * 2 ^ bR)) ≤ Z) (hL : (L + 1).size ≤ Z)
    (h2 : 2 ≤ Z) (hKZ : K₁ + 1 ≤ Z)
    (hZ1 : Zof ((Q + 1) * (2 * Enum.card (Fin (L + 1) × Fin k) * (L * Mo ^ 2 + 1) + 2))
      (4 * (2 ^ bR * 2 ^ bR)) ≤ Z)
    (hZ2 : ((Enum.card (Fin (L + 1) × Fin k) + 1) *
      (Q * (2 * Enum.card (Fin (L + 1) × Fin k) * (L * Mo ^ 2 + 1) + 2)) + Q + 2^bB +
        Enum.card (Fin (L + 1) × Fin k) + 3).size ≤ Z)
    (hcX : (Enum.card ((Fin (L + 1) × Fin k) ⊕ Unit)).size ≤ Z)
    (hcR : (Enum.card (RecT Q (2^bB))).size ≤ Z) (hcC : (Enum.card (TgC L (Fin k))).size ≤ Z) :
    (second K₁ K₂ Q prec bB g lb).cost ≤
      colWordOps (Enum.card (Fin (L + 1) × Fin k)) (CEnum.dsteps ((Fin (L + 1) × Fin k) ⊕ Unit))
        (CEnum.dsteps (RecT Q (2^bB))) (CEnum.dsteps (TgC L (Fin k))) K₁ K₂ * uN Z +
        angCost prec bB (2 ^ bR) (Mo) := by
  obtain ⟨hmd,hma,hmc,hph,hphv⟩ := facts g he hMo2 hprec hL hZ
  have := ampWord₂C_cost_le K₁ K₂ Q (2^bB) lb (by positivity) hmd hma hmc hph hphv
    (fun w => decColC_cost_le (L := L) (0 : Fin k) w hcC hKZ h2) hZ1 hZ2 hcX hcR h2
  dsimp only [Label] at this
  unfold second
  have e : colWordOps (Enum.card (Fin (L + 1) × Fin k))
      (CEnum.dsteps ((Fin (L + 1) × Fin k) ⊕ Unit)) (CEnum.dsteps (RecT Q (2^bB)))
      (CEnum.dsteps (TgC L (Fin k))) K₁ K₂ * uN Z =
      Enum.card (Fin (L + 1) × Fin k) * (6 * uN Z) +
        (9 * Enum.card (Fin (L + 1) × Fin k) + 18 + CEnum.dsteps ((Fin (L + 1) × Fin k) ⊕ Unit) +
          CEnum.dsteps (RecT Q (2^bB)) + 2 * K₂) * uN Z + uN Z +
        (2 * CEnum.dsteps (TgC L (Fin k)) + 5 * K₁ + 1) * uN Z := by
    unfold colWordOps; ring
  omega

end LinearQuerySynthesis.RandomSubcubic.CachedCoefficient

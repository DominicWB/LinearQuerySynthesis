import LinearQuerySynthesis.RandomSubcubic.ColumnCache
import LinearQuerySynthesis.Exec.ColWordBound

/-! All masses and phases for arbitrary internal-column row caches, including
those with excessive mass. The linear-in-label-count scan and a single
angle search suffice; each mass/angle bound is charged at its bit width. -/
namespace LinearQuerySynthesis.RandomSubcubic.CachedCoefficient
open Exec ColumnCache Matrix
set_option maxHeartbeats 1500000
variable {L k : ℕ}
abbrev Label (L k : ℕ) := Fin (L+1) × Fin k

def massEval (g : Label L k → QC) (ma : Label L k) : ℚ :=
  if ma.1.val=0 then 0 else (ma.1.val:ℚ)/4*QC.normSq (g ma)
def mc (g : Label L k → QC) (ma : Label L k) : Cnt ℚ :=
  ⟨massEval g ma,colMassCost L ma.1 (g ma)⟩
def pc (prec bB : ℕ) (g : Label L k → QC) (ma : Label L k) : Cnt ℕ :=
  if ma.1.val=0 then ⟨0,cIdx (L+1)⟩ else
    let a := angleIdxC prec bB (star (g ma))
    ⟨a.val,a.cost+cIdx (L+1)⟩

theorem facts {bR bB prec Mo Z : ℕ} (g : Label L k → QC)
    (he : ∀ ma, Bd (2^bR) (Mo:ℝ) (g ma)) (hMo2 : 2≤Mo) (hprec : 7≤prec)
    (hL : (L+1).size≤Z) (hZ : Zof (Mo^2+L+4) (4*(2^bR*2^bR))≤Z) :
    (∀ ma, ((mc g ma).val).den ∣ 4 * (2 ^ bR * 2 ^ bR)) ∧
    (∀ ma, |(mc g ma).val| ≤ ((L*Mo^2+1:ℕ):ℚ)) ∧
    (∀ ma, (mc g ma).cost≤6*uN Z) ∧
    (∀ ma, (pc prec bB g ma).cost≤angCost prec bB (2^bR) Mo+uN Z) ∧
    (∀ ma, (pc prec bB g ma).val<2^bB) := by
  have hcL : cIdx (L+1)≤uN Z := cIdx_le_uN hL
  have hD4 : 4 ∣ 4*(2^bR*2^bR) := Dvd.intro _ rfl
  have hA0 : (0:ℚ) ≤ ((L*Mo^2+1:ℕ):ℚ) := Nat.cast_nonneg _
  have hMoS : Mo ≤ Mo ^ 2 := Nat.le_self_pow (by norm_num) _
  have hDD : 2 ^ bR * 2 ^ bR ∣ 4 * (2 ^ bR * 2 ^ bR) := Dvd.intro_left _ rfl
  have hD1 : 2 ^ bR ∣ 4 * (2 ^ bR * 2 ^ bR) := (Dvd.intro _ rfl).trans hDD
  have hDm : 0 < 4 * (2 ^ bR * 2 ^ bR) := by positivity
  refine ⟨fun ma => ?_, fun ma => ?_, fun ma => ?_, fun ma => ?_, fun ma => ?_⟩
  · simp only [mc,massEval]
    split_ifs
    · simp
    · obtain ⟨-, -, h3, -⟩ := qc_facts (he ma).1 (he ma).2
      exact den_mul_dvd' (natCast_div_four_den _) h3
  · simp only [mc,massEval]
    split_ifs
    · rw [abs_zero]; exact hA0
    · obtain ⟨-, -, -, -, -, -, -, h8⟩ := qc_facts (he ma).1 (he ma).2
      have hm : ((ma.1 : ℕ) : ℚ) ≤ L := by exact_mod_cast Nat.lt_succ_iff.1 ma.1.2
      have h4 : |((ma.1 : ℕ) : ℚ) / 4| ≤ L := by
        rw [abs_of_nonneg (by positivity)]; linarith
      rw [abs_mul]
      have := mul_le_mul h4 h8 (abs_nonneg _) (Nat.cast_nonneg L)
      push_cast at this ⊢; linarith
  · simp only [mc,colMassCost]
    split_ifs with hm0
    · omega
    · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := qc_facts (he ma).1 (he ma).2
      set e := g ma
      have hm : (ma.1 : ℕ) ≤ L := Nat.lt_succ_iff.1 ma.1.2
      have zz : ∀ q : ℚ, q.den ∣ 4 * (2 ^ bR * 2 ^ bR) →
          |q| ≤ ((Mo ^ 2 + L + 4 : ℕ) : ℚ) → szQ q ≤ Z := fun q hq ha =>
        (szQ_le_of hq hDm ha).trans hZ
      have hMoq : ((Mo : ℕ) : ℚ) ≤ ((Mo ^ 2 + L + 4 : ℕ) : ℚ) := by
        exact_mod_cast (by omega : Mo ≤ Mo ^ 2 + L + 4)
      have hMoq2 : ((Mo ^ 2 : ℕ) : ℚ) ≤ ((Mo ^ 2 + L + 4 : ℕ) : ℚ) := by
        exact_mod_cast (by omega : Mo ^ 2 ≤ Mo ^ 2 + L + 4)
      have z1 := zz e.re ((he ma).1.1.trans hD1) (h4.trans hMoq)
      have z2 := zz e.im ((he ma).1.2.trans hD1) (h5.trans hMoq)
      have z3 := zz _ (h1.trans hDD) (h6.trans hMoq2)
      have z4 := zz _ (h2.trans hDD) (h7.trans hMoq2)
      have z5 : szQ ((ma.1 : ℕ) : ℚ) ≤ Z := zz _ (by simp) (by
        rw [abs_of_nonneg (Nat.cast_nonneg _)]
        exact_mod_cast (by omega : ma.1.val ≤ Mo^2+L+4))
      have z6 : szQ (4 : ℚ) ≤ Z := zz 4 (by simp) (by
        rw [abs_of_nonneg (by norm_num)]; exact_mod_cast (by omega : 4 ≤ Mo ^ 2 + L + 4))
      have z7 : szQ (((ma.1 : ℕ) : ℚ) / 4) ≤ Z := zz _ ((natCast_div_four_den _).trans hD4) (by
        rw [abs_of_nonneg (by positivity)]
        have : ((ma.1 : ℕ) : ℚ) / 4 ≤ L := by
          have : ((ma.1 : ℕ) : ℚ) ≤ L := by exact_mod_cast hm
          linarith
        exact this.trans (by exact_mod_cast (by omega : L ≤ Mo ^ 2 + L + 4)))
      have z8 := zz _ (h3.trans hDD) (h8.trans hMoq2)
      have c1 := cQ_le_uN z1 z1
      have c2 := cQ_le_uN z2 z2
      have c3 := cQ_le_uN z3 z4
      have c4 := cQ_le_uN z5 z6
      have c5 := cQ_le_uN z7 z8
      omega
  · simp only [pc]
    split_ifs
    · rw [Cnt.cost_mk]; omega
    · rw [Cnt.cost_mk]
      have := angleIdxC_cost (b := bB) hprec (by positivity) hMo2 (he ma).star
      omega
  · simp only [pc]
    split_ifs
    · rw [Cnt.val_mk]; positivity
    · rw [Cnt.val_mk, angleIdxC_val]; exact Nat.mod_lt _ (by positivity)

variable [NeZero k]
def first (K₁ K₂ Q prec bB : ℕ) (g : Label L k → QC) (t : Fin Q) :=
  ampWord₁C K₁ K₂ Q (2^bB) (mc g) (pc prec bB g)
    (codeColC (L:=L) (K₁:=K₁) (0:Fin k)) (lgC 0) t
def second (K₁ K₂ Q prec bB : ℕ) (g : Label L k → QC) (w : Fin K₁ → ZMod 2) :=
  ampWord₂C K₁ K₂ Q (2^bB) (mc g) (pc prec bB g)
    (decColC (L:=L) (K₁:=K₁) (0:Fin k)) w

theorem word_from_rows {s K L : ℕ} (Q prec bB b bz P K₁ K₂ : ℕ)
    (V : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC) (z : Grid (2^K) L) (i : Fin s)
    (t : Fin Q) (w : Fin K₁ → ZMod 2) :
    let cache := (data b bz P V z i).val.reverse
    let g (ma : Label L k) := cached cache ma.1 ma.2
    let rc := colRecsQ Q prec bB b bz K P V (.inl (.inr i)) z
    (first K₁ K₂ Q prec bB g t).val=wordR₁ K₁ K₂ Q (2^bB) (codeCol (0:Fin k)) rc (lgC 0) t ∧
    (second K₁ K₂ Q prec bB g w).val=wordR₂ K₁ K₂ Q (2^bB) (decCol (0:Fin k)) rc w := by
  let cache := (data b bz P V z i).val.reverse
  let g (ma : Label L k) := cached cache ma.1 ma.2
  have hm (ma) : (mc g ma).val=mass cache ma := rfl
  have hp (ma) : (pc prec bB g ma).val=phase prec bB cache ma := by
    simp only [pc,phase,g]; split <;> simp [angleIdxC_val]
  have rr := recs Q prec bB b bz P V z i
  change ampRecs Q (colLabels L k) (mass cache) (phase prec bB cache)=_ at rr
  rw [colLabels_eq] at rr
  dsimp only
  rw [←rr]
  exact ⟨ampWord₁C_val _ _ _ _ hm hp (fun _=>rfl) _ _,ampWord₂C_val _ _ _ _ hm hp (fun _=>rfl) _⟩

end LinearQuerySynthesis.RandomSubcubic.CachedCoefficient

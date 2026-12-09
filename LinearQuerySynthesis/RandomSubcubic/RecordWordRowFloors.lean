import LinearQuerySynthesis.FbCirc.RowRange
import LinearQuerySynthesis.RandomSubcubic.LocalRecordWords

/-! The row-mass prefix floors for the appendix's arbitrary level
parameters, not the deterministic main schedule. Duplicated roots are
counted only for their degree and use distinct-label memberships in the
mass sum; decoder failure keeps the single retained-label fallback. -/
namespace LinearQuerySynthesis.RandomSubcubic.RecordWordRowFloors
open SLC Exec RwC
theorem sum_mem_card {s : ℕ} (μ : Multiset (Fin s)) {u : ℕ → ℕ}
    (hu : ∀ j (hj : j < s), u j = if (⟨j, hj⟩ : Fin s) ∈ μ then 1 else 0) :
    ∑ j ∈ Finset.range s, u j = μ.toFinset.card := by
  rw [Finset.sum_range (fun j => u j)]
  have e : ∀ j : Fin s, u j = if j ∈ μ then 1 else 0 := fun j => by rw [hu j j.2]
  simp only [e, Finset.sum_boole, Nat.cast_id]
  congr 1
  ext j; simp

theorem correct {M : ℕ} [NeZero M] (R : RPar) (P q m₀ okN : ℕ) (uN : ℕ → ℕ)
    (t : Grid M R.L × (Fin (R.L+1) × Fin R.k)) (hL : R.L<M)
    (em : t.2.1.val = R.mN q) (ea : t.2.2.val = R.aN q)
    (hm0 : m₀=((-t.1).1).val)
    (hok : okN=if (decodeQ (s:=R.s) P (-t.1)).isSome then 1 else 0)
    (hu : ∀ μ, decodeQ (s:=R.s) P (-t.1)=some μ → ∀ j (hj:j<R.s), uN j=if (⟨j,hj⟩ : Fin R.s) ∈ μ then 1 else 0)
    (x : ℕ) : R.FN q m₀ okN uN x=RowS.Fl (s:=R.s) P R.Q t x := by
  have hmL : RwC.RPar.mN R q ≤ R.L := by rw [← em]; have := (t.2.1).2; omega
  show RwC.RPar.FN R q m₀ okN uN x =
    RowS.flI (R.Q) (rowMassQ (s := R.s) (P) t) x
  -- the fallback
  have hbadv : RowS.Bad (s := R.s) (P) t → RwC.RPar.gdN R q m₀ okN = 0 →
      RwC.RPar.FN R q m₀ okN uN x =
        RowS.flI (R.Q) (rowMassQ (s := R.s) (P) t) x := by
    intro hbad hg
    unfold RwC.RPar.FN
    rw [ite_eq_right (by omega), RowS.flI_bad (P) hbad, ← ea]
    by_cases hx : ((t.2.2 : Fin (R.k)) : ℕ) < x
    · rw [ite_eq_left (by omega), ite_eq_left hx]
    · rw [ite_eq_right (by omega), ite_eq_right hx]
  rcases hdec : decodeQ (s := R.s) (P) (-t.1) with _ | μ
  · have hok0 : okN = 0 := by simp [hok, hdec]
    refine hbadv (fun μ h => ?_) (by unfold RwC.RPar.gdN; rw [ite_eq_right (by omega)])
    have := h.1
    rw [hdec] at this
    cases this
  · have hok1 : okN = 1 := by simp [hok, hdec]
    have hcard : Multiset.card μ = ((-t.1).1).val := card_of_decodeQ (P) (hL) hdec
    by_cases hgd : 1 ≤ RwC.RPar.mN R q ∧ m₀ = RwC.RPar.mN R q
    · have hg : RwC.RPar.gdN R q m₀ okN = 1 := by
        unfold RwC.RPar.gdN; rw [ite_eq_left ⟨hok1, hgd⟩]
      have hgood : RowS.Good (s := R.s) (P) t μ :=
        ⟨hdec, by rw [em]; omega, by rw [hcard, ← hm0, em]; exact hgd.2⟩
      unfold RwC.RPar.FN
      rw [ite_eq_left hg, RowS.flI_good (P) hgood, em]
      congr 2
      -- the prefix counts are the counts of the selected labels
      have hc : RwC.RPar.cN R uN = μ.toFinset.card := sum_mem_card μ (hu μ hdec)
      have hcm : μ.toFinset.card ≤ RwC.RPar.mN R q := by
        have := Multiset.toFinset_card_le μ
        rw [hcard, ← hm0, hgd.2] at this; exact this
      unfold RwC.RPar.CN RowS.CI
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold RwC.RPar.selN RowS.gI
      rw [hc]
      generalize RwC.RPar.mN R q = mv at hcm hmL ⊢
      by_cases c1 : j < R.k
      · rw [ite_eq_left c1, dite_eq_left c1]
      rw [ite_eq_right c1, dite_eq_right c1]
      by_cases c2 : j < R.k + R.s
      · rw [ite_eq_left c2, dite_eq_left c2, hu μ hdec (j - R.k) (by omega)]
      rw [ite_eq_right c2, dite_eq_right c2]
      by_cases c3 : j < R.k + R.s + R.L
      · rw [ite_eq_left c3]
        by_cases c4 : j - (R.k + R.s) < mv - μ.toFinset.card
        · rw [ite_eq_left c4, ite_eq_left (by push_cast; omega)]
        · rw [ite_eq_right c4, ite_eq_right (by push_cast; omega)]
      · rw [ite_eq_right c3, ite_eq_right (by push_cast; omega)]
    · have hg0 : RwC.RPar.gdN R q m₀ okN = 0 := by
        unfold RwC.RPar.gdN
        rw [ite_eq_right]
        intro h
        exact hgd h.2
      refine hbadv (fun μ' h => ?_) hg0
      obtain ⟨h1, h2, h3⟩ := h
      rw [hdec] at h1
      cases h1
      apply hgd
      have e3 : m₀ = Multiset.card μ := by rw [hm0, hcard]
      rw [e3, h3, em]
      exact ⟨by rw [← em]; omega, rfl⟩

end LinearQuerySynthesis.RandomSubcubic.RecordWordRowFloors

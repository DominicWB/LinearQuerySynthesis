import LinearQuerySynthesis.Consistency.Generation.Camp.W12m.Kit

set_option autoImplicit false

/-! Supporting definitions and lemmas (`loopS_spec2`). -/

namespace LinearQuerySynthesis

namespace IBC

namespace W12m

open Exec Gen W1jB

theorem loopS_spec2 (n x c t q B Zi D Bv : ℕ) (hxc : x ≠ c) (hxt : x ≠ t) (hxq : x ≠ q) (hct : c ≠ t)
    (hcq : c ≠ q) (htq : t ≠ q) (hx : x < 2 ^ Zi) (hc : c < 2 ^ Zi) (ht : t < 2 ^ Zi) (hq : q < 2 ^ Zi)
    (hB : B < 2 ^ Zi) (hnD : 2 ^ n < 2 ^ D) (hBD : Bv + 1 < 2 ^ D) (h256 : 256 < 2 ^ D)
    (s : St) (hX : s.reg x = ((2 ^ n : ℕ) : ℤ)) (hC : s.reg c = 0) (hBv : s.reg B = Bv) :
    ((loopS x c t q B).run s).val.reg x = (itS n Bv : ℤ) ∧
    ((loopS x c t q B).run s).val.reg c = (min Bv (Prm.J n) : ℕ) ∧
    (∀ r, r ≠ x → r ≠ c → r ≠ t → r ≠ q → ((loopS x c t q B).run s).val.reg r = s.reg r) ∧
    ((loopS x c t q B).run s).val.arr = s.arr ∧ ((loopS x c t q B).run s).val.out = s.out ∧
    ((loopS x c t q B).run s).cost ≤ (Zi + D + 2) + Bv * (6 * cB D + 15 * (Zi + D + 1)) := by
  let I : ℕ → St → Prop := fun m u => m ≤ Bv ∧ u.reg x = (itS n (Bv - m) : ℤ) ∧
    u.reg c = (min (Bv - m) (Prm.J n) : ℕ) ∧ (∀ r, r ≠ x → r ≠ c → r ≠ t → r ≠ q → u.reg r = s.reg r) ∧
    u.arr = s.arr ∧ u.out = s.out
  have hstep : ∀ m u, I (m + 1) u → I m ((bodyS x c t q).run u).val ∧
      ((bodyS x c t q).run u).cost ≤ 5 * (3 * (Zi + D + 1) + cB D) := by
    intro m u ⟨hm, hux, huc, hur, hua, huo⟩
    have hXD : itS n (Bv - (m + 1)) < 2 ^ D := lt_of_le_of_lt (itS_le n _) hnD
    have hCD : min (Bv - (m + 1)) (Prm.J n) + 1 < 2 ^ D := by omega
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := body_spec x c t q Zi D hxc hxt hxq hct hcq htq hx hc ht hq u _ _ hux huc
      hXD hCD h256
    refine ⟨⟨by omega, ?_, ?_, fun r h1 h2 h3 h4 => (b3 r h1 h2 h3 h4).trans (hur r h1 h2 h3 h4),
      b4.trans hua, b5.trans huo⟩, b6⟩
    · rw [b1]
      congr 1
      rw [show Bv - m = Bv - (m + 1) + 1 by omega]
      show _ = scheduleNext^[Bv - (m + 1) + 1] (2 ^ n)
      rw [Function.iterate_succ_apply']
    · rw [b2]
      congr 1
      have := ge256_iff n (Bv - (m + 1))
      split_ifs with h <;> omega
  have hI : I Bv s := ⟨le_rfl, by rw [hX, Nat.sub_self]; rfl, by rw [hC, Nat.sub_self]; simp,
    fun _ _ _ _ _ => rfl, rfl, rfl⟩
  have hit := iter_rule (bodyS x c t q).run (cN Bv 1) (5 * (3 * (Zi + D + 1) + cB D)) I hstep Bv s hI
  have hcnt : (Arg.val s (.reg B)).toNat = Bv := by show (s.reg B).toNat = Bv; rw [hBv]; simp
  have hval : ((loopS x c t q B).run s).val = (iter (bodyS x c t q).run (cN Bv 1) Bv s).val := by
    show ((Prog.rep (.reg B) (bodyS x c t q)).run s).val = _
    rw [run_rep_val, hcnt]
  have hcost : ((loopS x c t q B).run s).cost =
      acc B (s.reg B) + 1 + (iter (bodyS x c t q).run (cN Bv 1) Bv s).cost := by
    show ((Prog.rep (.reg B) (bodyS x c t q)).run s).cost = _
    rw [run_rep_cost, hcnt]
    rfl
  obtain ⟨⟨_, hfx, hfc, hfr, hfa, hfo⟩, hfcost⟩ := hit
  rw [Nat.sub_zero] at hfx hfc
  refine ⟨by rw [hval]; exact hfx, by rw [hval, hfc], fun r h1 h2 h3 h4 => by
    rw [hval]; exact hfr r h1 h2 h3 h4, by rw [hval]; exact hfa, by rw [hval]; exact hfo, ?_⟩
  rw [hcost, hBv]
  have e1 : acc B (Bv : ℤ) ≤ Zi + D + 1 := acc_le hB (by simpa using (show Bv < 2 ^ D by omega))
  have e2 : cN Bv 1 ≤ cB D := cN_le_cB (by omega) (by omega)
  have e3 : Bv * (cN Bv 1 + 5 * (3 * (Zi + D + 1) + cB D)) ≤ Bv * (6 * cB D + 15 * (Zi + D + 1)) :=
    Nat.mul_le_mul le_rfl (by omega)
  generalize Bv * (cN Bv 1 + 5 * (3 * (Zi + D + 1) + cB D)) = Q at hfcost e3
  generalize Bv * (6 * cB D + 15 * (Zi + D + 1)) = R at e3 ⊢
  omega

end W12m

end IBC

end LinearQuerySynthesis


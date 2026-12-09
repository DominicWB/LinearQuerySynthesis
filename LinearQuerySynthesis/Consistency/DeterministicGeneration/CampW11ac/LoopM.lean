import LinearQuerySynthesis.Consistency.Generation.Camp.W1l.ToolB
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GStore
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Machine

/-! # Counted loops of the GL interpreter -/

set_option autoImplicit false

namespace LinearQuerySynthesis

namespace IBC

namespace D11G

namespace GLM

open Exec Gen SLC Refined RandomSubcubic

export _root_.LinearQuerySynthesis.IBC.F1bW1l (iter_up)

export _root_.LinearQuerySynthesis.IBC.F1bW1l (rep_spec)

/-- **The counted loop** `ru := 0; repeat (reg rc) times (body; ru := ru + 1)`. -/
def forM (rc ru : ℕ) (body : Prog) : Prog :=
  .seq (mvi ru 0) (.rep (.reg rc) (.seq body (opi .add ru ru 1)))

/-- **The counted loop rule**: the loop variable `ru` holds `u` at the start of iteration `u` (the body keeps
`ru`; `rc`'s value is read once at entry), the invariant `I` (stated on the state after the increment), a
body charge `C u`; at one index width `Z` every iteration costs `C u + 5 cB Z` more and the loop `6 cB Z`
more. -/
theorem forM_spec {Z rc ru : ℕ} {body : Prog} (I : ℕ → St → Prop) (C : ℕ → ℕ) {s : St} {m : ℕ}
    (hrc : rc < 2 ^ Z) (hru : ru < 2 ^ Z) (hcr : rc ≠ ru) (hm : s.reg rc = m) (hmZ : m < 2 ^ Z)
    (h0 : I 0 (s.setReg ru 0))
    (hbody : ∀ u < m, ∀ t, I u t → t.reg ru = u →
      I (u + 1) ((body.run t).val.setReg ru ((u + 1 : ℕ) : ℤ)) ∧ (body.run t).val.reg ru = u ∧
        (body.run t).cost ≤ C u) :
    I m ((forM rc ru body).run s).val ∧ ((forM rc ru body).run s).val.reg ru = m ∧
      ((forM rc ru body).run s).cost ≤ 6 * cB Z + ∑ u ∈ Finset.range m, (C u + 5 * cB Z) := by
  have hP2 : (2 : ℕ) ≤ 2 ^ Z := by
    rcases Nat.eq_zero_or_pos Z with h | h
    · subst h; simp at hrc hru; omega
    · calc (2 : ℕ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ Z := Nat.pow_le_pow_right (by norm_num) h
  set s0 := s.setReg ru 0 with hs0
  have e0 : ((mvi ru 0).run s).val = s0 := rfl
  have c0 : ((mvi ru 0).run s).cost ≤ 4 * cB Z := mvi_cost_le hru (by simp only [Int.natAbs_zero]; omega)
  have hm0 : s0.reg rc = m := by rw [hs0, sR_ne _ _ hcr]; exact hm
  let J : ℕ → St → Prop := fun u t => I u t ∧ t.reg ru = u
  have hstep : ∀ u < m, ∀ t, J u t → J (u + 1) ((Prog.seq body (opi .add ru ru 1)).run t).val ∧
      ((Prog.seq body (opi .add ru ru 1)).run t).cost ≤ C u + 4 * cB Z := by
    intro u hu t ⟨hI, hr⟩
    obtain ⟨b1, b2, b3⟩ := hbody u hu t hI hr
    have hv : (((opi .add ru ru 1).run (body.run t).val).val) =
        (body.run t).val.setReg ru ((u + 1 : ℕ) : ℤ) := by
      rw [opi_run]; simp only [b2, Op.app]; congr 1
    have hc : ((opi .add ru ru 1).run (body.run t).val).cost ≤ 4 * cB Z :=
      opi_cost_le hru hru (by simp only [Int.natAbs_one]; omega) (by rw [b2, Int.natAbs_natCast]; omega)
        (by rw [b2]; simp only [Op.app]
            rw [show ((u : ℤ) + 1) = ((u + 1 : ℕ) : ℤ) by push_cast; ring, Int.natAbs_natCast]; omega)
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [run_seq_val, hv]; exact b1
    · rw [run_seq_val, hv, sR_self]
    · have := run_seq_cost body (opi .add ru ru 1) t; omega
  obtain ⟨r1, r2⟩ := rep_spec rc (.seq body (opi .add ru ru 1)) J (fun u => C u + 4 * cB Z) s0 m hm0 hstep
    ⟨h0, by rw [hs0, sR_self]; rfl⟩
  have hval : ((forM rc ru body).run s).val = ((Prog.rep (.reg rc) (.seq body (opi .add ru ru 1))).run s0).val := by
    simp only [forM, run_seq_val, e0]
  have hcost : ((forM rc ru body).run s).cost = ((mvi ru 0).run s).cost +
      ((Prog.rep (.reg rc) (.seq body (opi .add ru ru 1))).run s0).cost := by
    simp only [forM, run_seq_cost, e0]
  refine ⟨by rw [hval]; exact r1.1, by rw [hval]; exact r1.2, ?_⟩
  rw [hcost]
  have ha : acc rc (m : ℤ) ≤ cB Z := acc_le hrc (by simpa using hmZ)
  have hcN : cN m 1 ≤ cB Z := cN_le_cB hmZ (by omega)
  have hsum : ∑ u ∈ Finset.range m, (cN m 1 + (C u + 4 * cB Z)) ≤ ∑ u ∈ Finset.range m, (C u + 5 * cB Z) :=
    Finset.sum_le_sum fun u _ => by omega
  have := one_le_cB Z
  omega

end GLM

end D11G

end IBC

end LinearQuerySynthesis

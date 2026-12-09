import LinearQuerySynthesis.Consistency.Generation.Camp.W1z.AEMz
import LinearQuerySynthesis.Consistency.Generation.Camp.W1y.Kit

set_option autoImplicit false

/-!
* `pw2P k r`: `r:= 2^K` (`K` in register `k`), by doubling; `pw2P_spec`.
* `sizeP x c B`: `c:= size X` (`X < 2^{Bv}`, `Bv` in register `B`), scratch `c + 1`; `sizeP_spec`.
* `xorP x y c B`: `c:= X ^^^ Y` (`X, Y < 2^{Bv}`), bit by bit, scratch `c + 1 … c + 5`; `xorP_spec`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W1y

open Exec Gen W1jB

macro "regs" : tactic => `(tactic| simp -failIfUnchanged (disch := omega) only
  [reg_set_eq, reg_set_ne, Arg.val, Op.app])

theorem Ev.seq_val {s s1 : St} {P Q : Prog} {c1 : ℕ} (h : Ev s P s1 c1) :
    ((Prog.seq P Q).run s).val = (Q.run s1).val := by rw [run_seq_val, h.1]

theorem Ev.seq_cost {s s1 : St} {P Q : Prog} {c1 : ℕ} (h : Ev s P s1 c1) :
    ((Prog.seq P Q).run s).cost ≤ c1 + (Q.run s1).cost := by
  rw [run_seq_cost, h.1]; have := h.2; omega

theorem two_pow_le {a b : ℕ} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) h
theorem two_pow_lt {a b : ℕ} (h : a < b) : 2 ^ a < 2 ^ b := Nat.pow_lt_pow_right (by norm_num) h

theorem lt_two_pow_self' (a : ℕ) : a < 2 ^ a  := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.IBC.AEMz.lt_two_pow_self', *]

/-! ### Powers of two -/

/-- `r := 2^K`. -/
def pw2P (k r : ℕ) : Prog :=
  .seq (.ins (.mov (.reg r) (.imm 1))) (.rep (.reg k) (.ins (.op .add (.reg r) (.reg r) (.reg r))))

theorem pw2P_spec {Z k r K : ℕ} (s : St) (hkr : k ≠ r) (hZ : 1 ≤ Z) (hk : k < 2 ^ Z) (hr : r < 2 ^ Z)
    (hK : s.reg k = (K : ℤ)) (hKZ : K + 1 ≤ Z) :
    ((pw2P k r).run s).val.reg r = ((2 ^ K : ℕ) : ℤ) ∧ Frm r (r + 1) s ((pw2P k r).run s).val ∧
      ((pw2P k r).run s).cost ≤ (2 * K + 2) * uC Z := by
  have hKz : 2 ^ K < 2 ^ Z := two_pow_lt (by omega)
  have hK2 : K < 2 ^ Z := lt_of_lt_of_le (lt_two_pow_self' K) hKz.le
  have h1 : Ev s (.ins (.mov (.reg r) (.imm 1))) (s.setReg r 1) (uC Z) :=
    Ev.mov rfl hr (show (1 : ℤ).natAbs < 2 ^ Z by simpa using Nat.one_lt_two_pow_iff.2 (by omega))
  set s1 := s.setReg r 1
  have hk1 : s1.reg k = K := by rw [reg_set_ne hkr, hK]
  let I : ℕ → St → Prop := fun m t => Frm r (r + 1) s t ∧ t.reg r = ((2 ^ (K - m) : ℕ) : ℤ)
  have hst : ∀ m t, m < K → I (m + 1) t →
      I m ((Prog.ins (.op .add (.reg r) (.reg r) (.reg r))).run t).val ∧
        ((Prog.ins (.op .add (.reg r) (.reg r) (.reg r))).run t).cost ≤ uC Z := by
    intro m t hm ⟨hf, ht⟩
    have hp : 2 ^ (K - m) ≤ 2 ^ K := two_pow_le (by omega)
    have e : Ev t (.ins (.op .add (.reg r) (.reg r) (.reg r))) (t.setReg r ((2 ^ (K - m) : ℕ) : ℤ)) (uC Z) := by
      refine Ev.op ?_ hr (aok_reg hr ht (lt_of_le_of_lt (two_pow_le (by omega)) hKz))
        (aok_reg hr ht (lt_of_le_of_lt (two_pow_le (by omega)) hKz)) (natAbs_cast_lt (by omega))
      regs
      rw [ht, show K - m = K - (m + 1) + 1 by omega, pow_succ]; push_cast; ring
    rw [e.1]
    exact ⟨⟨hf.set' (le_refl r) (by omega), reg_set_eq rfl⟩, e.2⟩
  have hI : I K s1 := ⟨Frm.set (le_refl r) (by omega), by rw [Nat.sub_self, reg_set_eq rfl]; rfl⟩
  obtain ⟨⟨hf, hv⟩, hc⟩ := rep_spec I s1 hZ hk hk1 hK2 hst hI
  refine ⟨?_, ?_, ?_⟩
  · rw [pw2P, h1.seq_val, hv, Nat.sub_zero]
  · rw [pw2P, h1.seq_val]; exact hf
  · have := h1.seq_cost (Q := .rep (.reg k) (.ins (.op .add (.reg r) (.reg r) (.reg r))))
    rw [pw2P]
    calc _ ≤ uC Z + (uC Z + K * (uC Z + uC Z)) := this.trans (by omega)
      _ = (2 * K + 2) * uC Z := by ring

/-! ### Sizes -/

/-- `c := size X`, scratch `c + 1`, `Bv` rounds. -/
def sizeP (x c B : ℕ) : Prog :=
  Prog.seqs [.ins (.mov (.reg (c + 1)) (.reg x)), .ins (.mov (.reg c) (.imm 0)),
    .rep (.reg B) (.ite (.reg (c + 1))
      (.seq (.ins (.op .add (.reg c) (.reg c) (.imm 1))) (.ins (.op .div (.reg (c + 1)) (.reg (c + 1)) (.imm 2))))
      .skip)]

theorem size_div_pow (X i : ℕ) : X / 2 ^ (i + 1) = X / 2 ^ i / 2 := by
  rw [pow_succ, Nat.div_div_eq_div_mul]

theorem sizeP_spec {Z x c B X Bv : ℕ} (s : St) (hZ : 1 ≤ Z) (hx : x < 2 ^ Z) (hc : c + 2 < 2 ^ Z)
    (hB : B < 2 ^ Z) (_hxw : x < c ∨ c + 2 ≤ x) (hBw : B < c ∨ c + 2 ≤ B) (hX : s.reg x = (X : ℤ))
    (hBv : s.reg B = (Bv : ℤ)) (hXB : X < 2 ^ Bv) (hBZ : Bv + 1 ≤ Z) :
    ((sizeP x c B).run s).val.reg c = (X.size : ℤ) ∧ Frm c (c + 2) s ((sizeP x c B).run s).val ∧
      ((sizeP x c B).run s).cost ≤ (4 * Bv + 3) * uC Z := by
  have hBz : 2 ^ Bv < 2 ^ Z := two_pow_lt (by omega)
  have hBv2 : Bv < 2 ^ Z := lt_of_lt_of_le (lt_two_pow_self' Bv) hBz.le
  have hXs : X.size ≤ Bv := Nat.size_le.2 hXB
  have hsX : X.size < 2 ^ Z := by omega
  have h1 : Ev s (.ins (.mov (.reg (c + 1)) (.reg x))) (s.setReg (c + 1) X) (uC Z) :=
    Ev.mov (by regs; exact hX) (by omega) (aok_reg hx hX (by omega))
  have h2 : Ev (s.setReg (c + 1) X) (.ins (.mov (.reg c) (.imm 0))) ((s.setReg (c + 1) X).setReg c 0) (uC Z) :=
    Ev.mov rfl (by omega) (show (0 : ℤ).natAbs < 2 ^ Z by simp)
  have hB2 : ((s.setReg (c + 1) X).setReg c 0).reg B = Bv := by regs; exact hBv
  let body : Prog := .ite (.reg (c + 1))
      (.seq (.ins (.op .add (.reg c) (.reg c) (.imm 1))) (.ins (.op .div (.reg (c + 1)) (.reg (c + 1)) (.imm 2))))
      .skip
  let I : ℕ → St → Prop := fun m t => Frm c (c + 2) s t ∧ t.reg (c + 1) = ((X / 2 ^ (Bv - m) : ℕ) : ℤ) ∧
    t.reg c = ((X.size - (X / 2 ^ (Bv - m)).size : ℕ) : ℤ)
  have hst : ∀ m t, m < Bv → I (m + 1) t → I m (body.run t).val ∧ (body.run t).cost ≤ 3 * uC Z := by
    intro m t hm ⟨hf, h1t, hct⟩
    obtain ⟨A, hA⟩ : ∃ A, A = X / 2 ^ (Bv - (m + 1)) := ⟨_, rfl⟩
    rw [← hA] at h1t hct
    have hAX : A ≤ X := hA ▸ Nat.div_le_self _ _
    have hAs : A.size ≤ X.size := Nat.size_le_size hAX
    have hnext : X / 2 ^ (Bv - m) = A / 2 := by
      rw [hA, ← size_div_pow, show Bv - (m + 1) + 1 = Bv - m by omega]
    by_cases hA0 : A = 0
    · subst hA0
      have e : Ev t body t (uC Z + 0) :=
        Ev.iteF (by omega) (by rw [h1t]; rfl) (Ev.skip t)
      rw [e.1]
      refine ⟨⟨hf, ?_, ?_⟩, e.2.trans (by omega)⟩
      · simp [hnext, h1t]
      · simp [hnext, hct]
    · have hsz := Gen.size_eq_div_two hA0
      have e : Ev t body ((t.setReg c ((X.size - (A / 2).size : ℕ) : ℤ)).setReg (c + 1) ((A / 2 : ℕ) : ℤ))
          (uC Z + (uC Z + (uC Z))) := by
        refine Ev.iteT (by omega) (by rw [h1t]; exact natAbs_cast_lt (by omega))
          (by rw [h1t]; exact_mod_cast hA0) (Ev.seq (Ev.op ?_ (by omega) (aok_reg (by omega) hct (by omega))
            (show (1 : ℤ).natAbs < 2 ^ Z by simpa using Nat.one_lt_two_pow_iff.2 (by omega))
            (natAbs_cast_lt (by omega))) (Ev.op ?_ (by omega) (aok_reg (by omega) (by regs; exact h1t) (by omega))
            (show (2 : ℤ).natAbs < 2 ^ Z by
              have := two_pow_le (show 1 ≤ Z by omega); simp at this ⊢; omega)
            (natAbs_cast_lt (by have := Nat.div_le_self A 2; omega))))
        · regs; rw [hct]; omega
        · regs; rw [h1t]; push_cast; omega
      rw [e.1]
      refine ⟨⟨(hf.set' (le_refl c) (by omega)).set' (by omega) (by omega), ?_, ?_⟩, e.2.trans (by omega)⟩
      · rw [hnext]; regs
      · rw [hnext]; regs
  have hI : I Bv ((s.setReg (c + 1) X).setReg c 0) := by
    refine ⟨(Frm.set (by omega) (by omega)).set' (le_refl c) (by omega), ?_, ?_⟩
    · rw [Nat.sub_self, pow_zero, Nat.div_one]; regs
    · rw [Nat.sub_self, pow_zero, Nat.div_one, Nat.sub_self]; regs; simp
  obtain ⟨⟨hf, -, hv⟩, hcost⟩ := rep_spec I _ hZ hB hB2 hBv2 hst hI
  have hz : X / 2 ^ (Bv - 0) = 0 := by rw [Nat.sub_zero]; exact Nat.div_eq_of_lt hXB
  rw [hz, Nat.size_zero, Nat.sub_zero] at hv
  have E : Ev s (sizeP x c B) ((Prog.rep (.reg B) body).run ((s.setReg (c + 1) X).setReg c 0)).val
      (uC Z + (uC Z + ((uC Z + Bv * (uC Z + 3 * uC Z)) + 0))) :=
    h1.seq (h2.seq ((Ev.of hcost).seq (Ev.skip _)))
  rw [E.1]
  exact ⟨hv, hf, E.2.trans (le_of_eq (by ring))⟩

end W1y

end IBC

end LinearQuerySynthesis

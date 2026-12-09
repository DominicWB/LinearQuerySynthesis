import LinearQuerySynthesis.Consistency.Generation.Camp.W12p.GenA2b

set_option autoImplicit false

/-!
# The decoder rounds of a level of the row stage

`oRd (L + 1) = Σ_{j ≤ L} nRd j` of the decoder `AddrR.dP n p 0 i`, with `nRd j = nRdF s m (min s (L / 2^j))`
(`nRd_eq`, by definition), `s = s_{i+1}`, `m = fieldDeg n`. The round loop `rdL b`: `h:= L`, then `L + 1` times
`S₂ += nRdF s m (min s h)` (the evaluator over the atoms `[s, m, h]` at the small width
`Zr = 16 (size L + size m + n + 4) + 2`) and `h:= h / 2` (step lemma `rdB_step` here; full loop
theorem `rdL_ht` downstream in `W12p/RowB.lean`).
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W12p

open Exec Gen Gen.AE SLC Refined Refined.XC RandomSubcubic Refined.GenS Refined.Bin W1jB W1ga

/-- The words of a decoder round with `t` Hankel rows. -/
def nRdF (s m t : ℕ) : ℕ :=
  2 * t * m + 1 + (t + 1) * (5 * t + 3 + 3 * ((t + 1) * m) + 2 * (m * m) + 3 * (t * ((t + 1) * m))) +
    (t + 2) + (t + 1) + s * ((t + 1) * m) + s * (t + 1) + 2 * s

theorem nRd_eq (n p i j : ℕ) :
    (AddrR.dP n p 0 i).nRd j = nRdF (AddrC.sL n i) (fieldDeg n) (min (AddrC.sL n i) (Prm.L n p / 2 ^ j)) := rfl

ae_def eRdF (s m h : ℕ) : ([s, m, h]) ↦ (nRdF s m (min s h))

def caR3 : List SB := [(0, dInf, 1, 1), (0, dInf, 1, 1), (0, dInf, 1, 1)]

theorem eRdF_ok : eRdF.wf 1 caR3 = true ∧ eRdF.mx caR3 ≤ 16 ∧ eRdF.ops ≤ 43 := by decide

/-- The numbers of the round loop over `aG`: `L`, `m`, `L + 1`, the small width. -/
aeL_def rowE (n p : ℕ) : (aG n p) ↦
  [Prm.L n p, fieldDeg n, Prm.L n p + 1, 16 * ((Prm.L n p).size + (fieldDeg n).size + n + 4) + 2]

theorem rowE_ok : wfL 1 caG rowE = true ∧ mxL caG rowE ≤ 50000 ∧ opsL rowE ≤ 1000 := by decide

/-- The small parameter and width. -/
def Tr (n p : ℕ) : ℕ := (Prm.L n p).size + (fieldDeg n).size + n + 4
def Zr (n p : ℕ) : ℕ := 16 * Tr n p + 2

theorem atomsR (n p s h : ℕ) (hs : s ≤ 2 ^ n) (hh : h ≤ Prm.L n p) :
    AtomsOK (Tr n p) [s, fieldDeg n, h] caR3 := by
  have hL : Prm.L n p < 2 ^ (Prm.L n p).size := Nat.lt_size_self _
  have hm : fieldDeg n < 2 ^ (fieldDeg n).size := Nat.lt_size_self _
  have p1 : 2 ^ n ≤ 2 ^ (1 * Tr n p ^ 1) := Nat.pow_le_pow_right (by norm_num) (by unfold Tr; simp; omega)
  have p2 : 2 ^ (fieldDeg n).size ≤ 2 ^ (1 * Tr n p ^ 1) := Nat.pow_le_pow_right (by norm_num) (by unfold Tr; simp; omega)
  have p3 : 2 ^ (Prm.L n p).size ≤ 2 ^ (1 * Tr n p ^ 1) := Nat.pow_le_pow_right (by norm_num) (by unfold Tr; simp; omega)
  exact PrmC.atomsOK_cons (PrmC.meets_exp (by omega)) (PrmC.atomsOK_cons (PrmC.meets_exp (by omega))
    (PrmC.atomsOK_cons (PrmC.meets_exp (by omega)) PrmC.atomsOK_nil))

theorem eRdF_lt (n p s h : ℕ) (hs : s ≤ 2 ^ n) (hh : h ≤ Prm.L n p) : eRdF.Lt [s, fieldDeg n, h] (Zr n p) := by
  have := lt_of_static (by unfold Tr; omega) (atomsR n p s h hs hh) (by decide) eRdF eRdF_ok.1 eRdF_ok.2.1
  rwa [pow_one] at this

/-! ### The round loop -/

/-- One round: `t := nRdF s m (min s h)`, `S₂ += t`, `h := h / 2`. -/
def rdB (b : ℕ) : Prog :=
  .seq (evP (b + 170) 3 (b + 163) (b + 300) (b + 176) eRdF)
    (.seq (.ins (.op .add (.reg (b + 141)) (.reg (b + 141)) (.reg (b + 176))))
      (.ins (.op .div (.reg (b + 172)) (.reg (b + 172)) (.imm 2))))

/-- The rounds of a level: the atoms `s, m, h = L` into `b + 170 … b + 172`, then `L + 1` rounds. -/
def rdL (b : ℕ) : Prog :=
  .seq (.ins (.mov (.reg (b + 170)) (.reg (b + 107))))
    (.seq (.ins (.mov (.reg (b + 171)) (.reg (b + 161))))
      (.seq (.ins (.mov (.reg (b + 172)) (.reg (b + 160)))) (.rep (.reg (b + 162)) (rdB b))))

/-- The rounds done so far. -/
def rsum (n p i m : ℕ) : ℕ := ∑ j ∈ Finset.range m, (AddrR.dP n p 0 i).nRd j

theorem oRd_eq (n p i : ℕ) : ∀ m, (AddrR.dP n p 0 i).oRd m = rsum n p i m
  | 0 => by simp [rsum, DecC.DPar.oRd]
  | m + 1 => by
    show (AddrR.dP n p 0 i).oRd m + (AddrR.dP n p 0 i).nRd m = _
    rw [oRd_eq n p i m, rsum, rsum, Finset.sum_range_succ]

theorem rsum_mono (n p i a : ℕ) : ∀ c, rsum n p i a ≤ rsum n p i (a + c)
  | 0 => le_rfl
  | c + 1 => by
    have := rsum_mono n p i a c
    have e : rsum n p i (a + (c + 1)) = rsum n p i (a + c) + (AddrR.dP n p 0 i).nRd (a + c) := by
      rw [← add_assoc]; unfold rsum; rw [Finset.sum_range_succ]
    omega

def rdCost (n p Zj D : ℕ) : ℕ :=
  8 * (43 + 1) * AE.opC (Zr n p) * cB Zj + (3 * (Zj + D + 1) + cB D) + (3 * (Zj + D + 1) + cB D)

/-- The state of the round loop after `m` rounds. -/
def RdInv (b n p i : ℕ) (S0 : ℕ) (t0 : St) (m : ℕ) (t : St) : Prop :=
  (∀ r, r ≠ b + 141 → r ≠ b + 172 → r ≠ b + 176 → r < b + 300 → t.reg r = t0.reg r) ∧ t.arr = t0.arr ∧
    t.out = t0.out ∧ t.reg (b + 172) = ((Prm.L n p / 2 ^ m : ℕ) : ℤ) ∧ t.reg (b + 141) = ((S0 + rsum n p i m : ℕ) : ℤ)

set_option maxHeartbeats 1000000 in
theorem rdB_step (b Zj D n p i S0 : ℕ) (hbZ : b + 20000 < 2 ^ Zj) (t0 : St)
    (hS : S0 + rsum n p i (Prm.L n p + 1) < 2 ^ D) (hLD : Prm.L n p < 2 ^ D) (hD2 : 2 ≤ D)
    (h170 : t0.reg (b + 170) = (AddrC.sL n i : ℤ)) (h171 : t0.reg (b + 171) = (fieldDeg n : ℤ))
    (h163 : t0.reg (b + 163) = (Zr n p : ℤ)) (hsN : AddrC.sL n i ≤ 2 ^ n) (hZr : b + 300 + scr eRdF < 2 ^ Zj) :
    ∀ m < Prm.L n p + 1, ∀ t, RdInv b n p i S0 t0 m t → RdInv b n p i S0 t0 (m + 1) ((rdB b).run t).val ∧
      ((rdB b).run t).cost ≤ rdCost n p Zj D := by
  intro m hm t ⟨kr, ka, ko, rh, rS⟩
  have hZ2 : 2 ≤ Zr n p := by unfold Zr; omega
  have hh : Prm.L n p / 2 ^ m ≤ Prm.L n p := Nat.div_le_self _ _
  have hAt : AtomsAt t (b + 170) [AddrC.sL n i, fieldDeg n, Prm.L n p / 2 ^ m] (b + 163) (Zr n p) := by
    refine ⟨fun k hk => ?_, by rw [kr _ (by omega) (by omega) (by omega) (by omega), h163]⟩
    rcases k with _ | _ | _ | k
    · rw [kr _ (by omega) (by omega) (by omega) (by omega)]; simpa using h170
    · rw [kr _ (by omega) (by omega) (by omega) (by omega)]; simpa using h171
    · simpa using rh
    · exact absurd hk (by simp)
  obtain ⟨⟨p1, p2, p3, p4⟩, pc⟩ := evP_spec (b + 170) 3 (b + 163) (b + 300) (b + 176) eRdF
    [AddrC.sL n i, fieldDeg n, Prm.L n p / 2 ^ m] (Zr n p) Zj rfl (by omega) (by omega) hZ2
    (eRdF_lt n p _ _ hsN hh) (by omega) hZr t hAt
  set t1 := ((evP (b + 170) 3 (b + 163) (b + 300) (b + 176) eRdF).run t).val with ht1
  have hv : eRdF.eval [AddrC.sL n i, fieldDeg n, Prm.L n p / 2 ^ m] = (AddrR.dP n p 0 i).nRd m := by
    rw [eRdF_val, nRd_eq]
  rw [hv] at p1
  have q1 (r : ℕ) (h : r ≠ b + 176) (h' : r < b + 300) : t1.reg r = t.reg r := p2 r h (Or.inl h')
  have hsum : rsum n p i (m + 1) = rsum n p i m + (AddrR.dP n p 0 i).nRd m := by
    unfold rsum; rw [Finset.sum_range_succ]
  have hmono : S0 + rsum n p i (m + 1) ≤ S0 + rsum n p i (Prm.L n p + 1) := by
    have := rsum_mono n p i (m + 1) (Prm.L n p + 1 - (m + 1))
    rw [show m + 1 + (Prm.L n p + 1 - (m + 1)) = Prm.L n p + 1 by omega] at this
    omega
  have hA3 : S0 + rsum n p i (m + 1) < 2 ^ D := lt_of_le_of_lt hmono hS
  have hA1 : S0 + rsum n p i m < 2 ^ D := by rw [hsum] at hA3; omega
  have hA2 : (AddrR.dP n p 0 i).nRd m < 2 ^ D := by rw [hsum] at hA3; omega
  obtain ⟨f2, c2⟩ := opReg (o := .add) (d := b + 141) (x := b + 141) (a := .reg (b + 176)) (s := t1) (Zj := Zj)
    (D := D) (vx := S0 + rsum n p i m) (va := (AddrR.dP n p 0 i).nRd m) (r := S0 + rsum n p i (m + 1))
    (by omega) (by omega) (by rw [q1 _ (by omega) (by omega), rS]) p1
    ⟨by omega, by rw [p1]; exact W1gc.natAbs_cast_lt hA2⟩ (by simp only [Op.app]; rw [hsum]; push_cast; ring)
    hA1 hA3
  set t2 := t1.setReg (b + 141) ((S0 + rsum n p i (m + 1) : ℕ) : ℤ) with ht2
  have hdiv : Prm.L n p / 2 ^ m / 2 = Prm.L n p / 2 ^ (m + 1) := by rw [Nat.div_div_eq_div_mul, pow_succ]
  obtain ⟨f3, c3⟩ := opReg (o := .div) (d := b + 172) (x := b + 172) (a := .imm 2) (s := t2) (Zj := Zj) (D := D)
    (vx := Prm.L n p / 2 ^ m) (va := 2) (r := Prm.L n p / 2 ^ (m + 1)) (by omega) (by omega)
    (by rw [ht2, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), q1 _ (by omega) (by omega), rh]) rfl
    (show ((2 : ℕ) : ℤ).natAbs < 2 ^ D by simpa using (show 2 < 2 ^ D from lt_of_lt_of_le (by norm_num)
      (Nat.pow_le_pow_right (by norm_num) hD2 : 2 ^ 2 ≤ 2 ^ D)))
    (by simp only [Op.app]; rw [← hdiv]; push_cast; rfl) (by omega)
    (lt_of_le_of_lt (Nat.div_le_self _ _) hLD)
  have hval : ((rdB b).run t).val = t2.setReg (b + 172) ((Prm.L n p / 2 ^ (m + 1) : ℕ) : ℤ) := by
    rw [rdB, run_seq_val, ← ht1, run_seq_val, f2, f3]
  have hcost : ((rdB b).run t).cost = ((evP (b + 170) 3 (b + 163) (b + 300) (b + 176) eRdF).run t).cost +
      (((Prog.ins (.op .add (.reg (b + 141)) (.reg (b + 141)) (.reg (b + 176)))).run t1).cost +
        ((Prog.ins (.op .div (.reg (b + 172)) (.reg (b + 172)) (.imm 2))).run t2).cost) := by
    rw [rdB, run_seq_cost, ← ht1, run_seq_cost, f2]
  rw [hval]
  refine ⟨⟨fun r h1 h2 h3 h4 => by rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ h2, ht2, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ h1,
      q1 r h3 h4, kr r h1 h2 h3 h4], by rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, ht2, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, p3, ka],
    by rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_out, ht2, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_out, p4, ko], _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same _ _ _,
    by rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), ht2, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same]⟩, ?_⟩
  rw [hcost]; unfold rdCost; have : eRdF.ops ≤ 43 := eRdF_ok.2.2
  have : 8 * (eRdF.ops + 1) * AE.opC (Zr n p) * cB Zj ≤ 8 * (43 + 1) * AE.opC (Zr n p) * cB Zj :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega)))
  omega

end W12p

end IBC

end LinearQuerySynthesis


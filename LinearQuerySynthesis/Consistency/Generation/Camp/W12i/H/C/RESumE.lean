import LinearQuerySynthesis.Consistency.Generation.Camp.W12a.Tool
import LinearQuerySynthesis.Consistency.Generation.Camp.W12g.A.B1aStep
import LinearQuerySynthesis.Consistency.Generation.Camp.W12i.H.BgV

set_option autoImplicit false

/-!
 # Case RESumE of the template compiler

The right-nested sum `f 0 + (f 1 + (⋯ + (f (M-1) + 0)))`, compiled as `ins_sumE` lists it: the terms in
order (the forward loop; the result register of term `u` is pushed on the stack array `a + d` at index `u`),
the constant `0` (one B2 call), then the additions from the last term back (the backward loop; one B2 call
each, reading the term register back from the stack). Both loops are accounted by a potential (`rep_pot`).
-/

/-! ## Section definitions (`bwL`, `bS`, `bwL_succ`, `bwL_length`, `bwL_full`, ...) -/

namespace LinearQuerySynthesis

namespace IBC

open Exec Gen SLC Refined Refined.XC RandomSubcubic

namespace F1bW1l

open F1bW1i

namespace TwoW

namespace HV

namespace SumE

section Helpers

variable (F : Fx)

/-- The first `j` additions of the right-nested sum (from the last term back). -/
def bwL (cs : CS) (g : ℕ → WExp) (M j : ℕ) : List XIns :=
  (List.range j).map fun i => .w (.add ((fS F cs g (M - 1 - i)).res (g (M - 1 - i))) ((fS F cs g M).nv + i))

/-- The compile state after the terms, the constant `0` and `j` additions. -/
def bS (cs : CS) (g : ℕ → WExp) (M j : ℕ) : CS :=
  ((fS F cs g M).adv F [.w (.cst 0)]).adv F (bwL F cs g M j)

theorem bwL_succ (cs : CS) (g : ℕ → WExp) (M j : ℕ) : bwL F cs g M (j + 1) = bwL F cs g M j ++
    [.w (.add ((fS F cs g (M - 1 - j)).res (g (M - 1 - j))) ((fS F cs g M).nv + j))] := by
  simp only [bwL, List.range_succ, List.map_append, List.map_cons, List.map_nil]

theorem bwL_length (cs : CS) (g : ℕ → WExp) (M j : ℕ) : (bwL F cs g M j).length = j := by
  simp only [bwL, List.length_map, List.length_range]

theorem bwL_full (cs : CS) (g : ℕ → WExp) (M : ℕ) : bwL F cs g M M = bwdI F cs g M := rfl

theorem bS_nv (cs : CS) (g : ℕ → WExp) (M j : ℕ) : (bS F cs g M j).nv = (fS F cs g M).nv + 1 + j := by
  simp only [bS, adv_nv, List.length_singleton, bwL_length]

theorem fS_tE (cs : CS) (g : ℕ → WExp) : ∀ u, (fS F cs g u).t = cs.t
  | 0 => rfl
  | u + 1 => by rw [fS, nextE_t, fS_tE cs g u]

theorem bS_t (cs : CS) (g : ℕ → WExp) (M j : ℕ) : (bS F cs g M j).t = cs.t := by
  simp only [bS, adv_t, fS_tE]

theorem bS_zero (cs : CS) (g : ℕ → WExp) (M : ℕ) : bS F cs g M 0 = (fS F cs g M).adv F [.w (.cst 0)] :=
  adv_nil F _

theorem bS_succ (cs : CS) (g : ℕ → WExp) (M j : ℕ) : bS F cs g M (j + 1) = (bS F cs g M j).adv F
    [.w (.add ((fS F cs g (M - 1 - j)).res (g (M - 1 - j))) ((fS F cs g M).nv + j))] := by
  simp only [bS, bwL_succ, adv_append]

theorem bS_mono (cs : CS) (g : ℕ → WExp) (M : ℕ) : ∀ (j M' : ℕ), j ≤ M' →
    (bS F cs g M j).k ≤ (bS F cs g M M').k ∧ (bS F cs g M j).nv ≤ (bS F cs g M M').nv
  | j, 0, h => by rw [show j = 0 by omega]; exact ⟨le_rfl, le_rfl⟩
  | j, M' + 1, h => by
    rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le h) with h' | h'
    · obtain ⟨a, b⟩ := bS_mono cs g M j M' (by omega)
      obtain ⟨c, e⟩ := adv_mono (F := F) (bS F cs g M M')
        [.w (.add ((fS F cs g (M - 1 - M')).res (g (M - 1 - M'))) ((fS F cs g M).nv + M'))]
      rw [bS_succ]
      exact ⟨a.trans c, b.trans e⟩
    · rw [h']; exact ⟨le_rfl, le_rfl⟩

theorem fS_monoE (cs : CS) (g : ℕ → WExp) : ∀ (u M : ℕ), u ≤ M →
    (fS F cs g u).k ≤ (fS F cs g M).k ∧ (fS F cs g u).nv ≤ (fS F cs g M).nv
  | u, 0, h => by rw [show u = 0 by omega]; exact ⟨le_rfl, le_rfl⟩
  | u, M + 1, h => by
    rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le h) with h' | h'
    · obtain ⟨a, b⟩ := fS_monoE cs g u M (by omega)
      obtain ⟨c, e⟩ := adv_mono (F := F) (fS F cs g M) ((fS F cs g M).ins (g M))
      exact ⟨a.trans c, b.trans e⟩
    · rw [h']; exact ⟨le_rfl, le_rfl⟩

theorem wc_fI_succE (cs : CS) (g : ℕ → WExp) (u : ℕ) :
    (cs.wc F (fI F cs g (u + 1))).val.1 = (cs.wc F (fI F cs g u)).val.1 ++
      ((fS F cs g u).wc F ((fS F cs g u).ins (g u))).val.1 ∧
    (cs.wc F (fI F cs g (u + 1))).cost = (cs.wc F (fI F cs g u)).cost +
      ((fS F cs g u).wc F ((fS F cs g u).ins (g u))).cost ∧
    (fI F cs g (u + 1)).length = (fI F cs g u).length + ((fS F cs g u).ins (g u)).length := by
  obtain ⟨a1, -, a3⟩ := wc_append F cs (fI F cs g u) ((fS F cs g u).ins (g u))
  rw [adv_fI] at a1 a3
  exact ⟨a1, a3, by rw [fI, List.length_append]⟩

theorem varsLt_sumE {t : ℕ} : ∀ l : List WExp, (WExp.sumE l).VarsLt t → ∀ e ∈ l, e.VarsLt t
  | [], _, e, he => by simp at he
  | x :: xs, h, e, he => by
    obtain ⟨h1, h2⟩ := h
    rcases List.mem_cons.1 he with rfl | he
    · exact h1
    · exact varsLt_sumE xs h2 e he

theorem bS_full (cs : CS) (g : ℕ → WExp) (M : ℕ) :
    bS F cs g M M = cs.nextE F (WExp.sumE ((List.range M).map g)) := by
  rw [CS.nextE, (ins_sumE F g M cs).1, adv_append, adv_append, adv_fI, bS, bwL_full]

theorem wc_sumE_split (cs : CS) (g : ℕ → WExp) (M : ℕ) :
    (cs.wc F (cs.ins (WExp.sumE ((List.range M).map g)))).val.1 = (cs.wc F (fI F cs g M)).val.1 ++
      ((fS F cs g M).wc F [.w (.cst 0)]).val.1 ++
      (((fS F cs g M).adv F [.w (.cst 0)]).wc F (bwL F cs g M M)).val.1 ∧
    (cs.wc F (cs.ins (WExp.sumE ((List.range M).map g)))).cost = (cs.wc F (fI F cs g M)).cost +
      ((fS F cs g M).wc F [.w (.cst 0)]).cost + (((fS F cs g M).adv F [.w (.cst 0)]).wc F (bwL F cs g M M)).cost ∧
    (cs.ins (WExp.sumE ((List.range M).map g))).length = (fI F cs g M).length + 1 + M := by
  obtain ⟨a1, -, a3⟩ := wc_append F cs (fI F cs g M ++ [.w (.cst 0)]) (bwdI F cs g M)
  obtain ⟨b1, -, b3⟩ := wc_append F cs (fI F cs g M) [.w (.cst 0)]
  have e : cs.adv F (fI F cs g M ++ [.w (.cst 0)]) = (fS F cs g M).adv F [.w (.cst 0)] := by
    rw [adv_append, adv_fI]
  rw [adv_fI] at b1 b3
  rw [e] at a1 a3
  rw [(ins_sumE F g M cs).1, bwL_full]
  refine ⟨by rw [a1, b1], by rw [a3, b3], ?_⟩
  simp only [List.length_append, List.length_singleton, bwdI, List.length_map, List.length_range]

end Helpers

/-- The node share of a loop node, for any fixed overhead `c0 ≤ K - 2 KN` and per-iteration `c1 ≤ K`. -/
theorem loop_arithG {K KN A Q M V mob o G I W P c c0 c1 : ℕ} (hK1 : c1 ≤ K) (hK2 : 2 * KN + c0 ≤ K)
    (hMV : M ≤ V) (hcP : c ≤ P) :
    K * (M * (Q * (o + 1)) + G + I * (W + 1)) * P + (2 * KN * A + c0 + c1 * M) * c ≤
      K * ((A + Q + 1) * (mob + V * (o + 1) + 1) + G + I * (W + 1)) * P := by
  have e1 : (A + Q + 1) * (mob + V * (o + 1) + 1) = Q * V * (o + 1) + V * (o + 1) + (A + 1) +
      (A * mob + A * V * (o + 1) + Q * mob + Q + mob) := by ring
  have h1 : M * (Q * (o + 1)) ≤ Q * V * (o + 1) := by
    calc M * (Q * (o + 1)) ≤ V * (Q * (o + 1)) := Nat.mul_le_mul_right _ hMV
      _ = Q * V * (o + 1) := by ring
  have h2 : c1 * M ≤ K * (V * (o + 1)) := by
    have a := Nat.mul_le_mul hK1 hMV
    have b : V ≤ V * (o + 1) := Nat.le_mul_of_pos_right _ (by omega)
    have := Nat.mul_le_mul_left K b
    omega
  have h3 : 2 * KN * A + c0 ≤ K * (A + 1) := by
    have a := Nat.mul_le_mul_right (A + 1) hK2
    have b : (2 * KN + c0) * (A + 1) = 2 * KN * A + 2 * KN + c0 * A + c0 := by ring
    omega
  have h4 := Nat.mul_le_mul_left K h1
  have id4 : K * (Q * V * (o + 1) + V * (o + 1) + (A + 1) + (A * mob + A * V * (o + 1) + Q * mob + Q + mob)) =
      K * (Q * V * (o + 1)) + K * (V * (o + 1)) + K * (A + 1) +
        K * (A * mob + A * V * (o + 1) + Q * mob + Q + mob) := by ring
  have hX : K * (M * (Q * (o + 1))) + (2 * KN * A + c0 + c1 * M) ≤
      K * ((A + Q + 1) * (mob + V * (o + 1) + 1)) := by
    rw [e1, id4]; omega
  have step := Nat.mul_le_mul_right P hX
  have hc := Nat.mul_le_mul_left (2 * KN * A + c0 + c1 * M) hcP
  have id1 : K * (M * (Q * (o + 1)) + G + I * (W + 1)) * P =
      K * (M * (Q * (o + 1))) * P + K * (G + I * (W + 1)) * P := by ring
  have id2 : K * ((A + Q + 1) * (mob + V * (o + 1) + 1) + G + I * (W + 1)) * P =
      K * ((A + Q + 1) * (mob + V * (o + 1) + 1)) * P + K * (G + I * (W + 1)) * P := by ring
  have id3 : (K * (M * (Q * (o + 1))) + (2 * KN * A + c0 + c1 * M)) * P =
      K * (M * (Q * (o + 1))) * P + (2 * KN * A + c0 + c1 * M) * P := by ring
  omega

/-- One iteration of the forward loop: the term, its register pushed, the loop variable. -/
def fstep (Y : Lay) (t : RT.RE) (L d : ℕ) : Prog :=
  .seq (codeRE Y t (L + 1) (d + 1)) (.seq (wrA (Y.a + d) (Y.CB + L) (Y.SR (d + 1))) (opi .add (Y.CB + L) (Y.CB + L) 1))

/-- One iteration of the backward loop: the index `M - 1 - j`, the term register, the addition, `j + 1`. -/
def bstep (Y : Lay) (d : ℕ) : Prog :=
  .seq (opr .monus (Y.SR d) (Y.SC d) (Y.ST d)) (.seq (opi .monus (Y.SR d) (Y.SR d) 1)
    (.seq (rdA (Y.SR d) (Y.a + d) (Y.SR d)) (.seq (Y.callB .add (Y.SR d) (Y.SL d) (Y.SL d) (Y.SL d))
      (opi .add (Y.ST d) (Y.ST d) 1))))

/-- The invariant of the forward loop after `u` terms. -/
def FInv (Y : Lay) (F : Fx) (Zb : ℕ) (L d : ℕ) (cs : CS) (g : ℕ → WExp) (M : ℕ) (s : St) (ctx : List ℕ) (u : ℕ)
    (s' : St) : Prop :=
  RelV Y F Zb (fS F cs g u) s' ∧ Good F (fS F cs g u) ∧ s'.out = s.out ++ tp F (cs.wc F (fI F cs g u)).val.1 ∧
    Fr Y L d s s' ∧ Win F.W cs.nv (fS F cs g u).nv s s' ∧ s'.reg (Y.CB + L) = (u : ℤ) ∧
    s'.reg (Y.SC d) = (M : ℤ) ∧ CtxAt s' Y.CB ctx ∧ ∀ r < u, s'.arr (Y.a + d) r = ((fS F cs g r).res (g r) : ℤ)

/-- The potential of the forward loop after `u` terms. -/
def fPot (F : Fx) (cs : CS) (g : ℕ → WExp) (Cb Bs : ℕ → ℕ) (K Q u : ℕ) : ℕ :=
  ∑ r ∈ Finset.range u, Cb r + Bs u +
    K * (u * Q + (cs.wc F (fI F cs g u)).val.1.length + (fI F cs g u).length * (F.W + 1)) * (F.v + cB F.Z) +
    u * (16 * cB F.Z)

/-- The invariant of the backward loop after `j` additions. -/
def BInv (Y : Lay) (F : Fx) (Zb : ℕ) (L d : ℕ) (cs : CS) (g : ℕ → WExp) (M : ℕ) (s : St) (j : ℕ) (s' : St) : Prop :=
  RelV Y F Zb (bS F cs g M j) s' ∧ Good F (bS F cs g M j) ∧ s'.reg (Y.SL d) = (((fS F cs g M).nv + j : ℕ) : ℤ) ∧
    s'.out = s.out ++ tp F (cs.wc F (fI F cs g M)).val.1 ++ tp F ((fS F cs g M).wc F [.w (.cst 0)]).val.1 ++
      tp F (((fS F cs g M).adv F [.w (.cst 0)]).wc F (bwL F cs g M j)).val.1 ∧
    Fr Y L d s s' ∧ Win F.W cs.nv (bS F cs g M j).nv s s' ∧ s'.reg (Y.ST d) = (j : ℤ) ∧
    s'.reg (Y.SC d) = (M : ℤ) ∧ ∀ r < M, s'.arr (Y.a + d) r = ((fS F cs g r).res (g r) : ℤ)

/-- The potential of the backward loop after `j` additions. -/
def bPot (F : Fx) (cs : CS) (g : ℕ → WExp) (M K j : ℕ) : ℕ :=
  K * ((((fS F cs g M).adv F [.w (.cst 0)]).wc F (bwL F cs g M j)).val.1.length + j * (F.W + 1)) *
      (F.v + cB F.Z) + j * (32 * cB F.Z)

variable {Y : Lay} {F : Fx} {Zb KN KZ KB : ℕ}

set_option maxHeartbeats 2000000 in
/-- **One iteration of the backward loop.** -/
theorem bwd_step (H : HypV Y F Zb KN KZ KB) {L d M : ℕ} (cs : CS) (g : ℕ → WExp) (s : St) (hL : L ≤ Y.D)
    (hd : d < Y.D) (hMZ : M < 2 ^ F.Z) (hfit : Fit F (bS F cs g M M)) (hcs : cs.nv ≤ (fS F cs g M).nv)
    (hres : ∀ r < M, (fS F cs g r).res (g r) < (fS F cs g M).nv) :
    ∀ j < M, ∀ s', BInv Y F Zb L d cs g M s j s' → BInv Y F Zb L d cs g M s (j + 1) ((bstep Y d).run s').val ∧
      bPot F cs g M (KX KN KZ KB) j + ((bstep Y d).run s').cost ≤ bPot F cs g M (KX KN KZ KB) (j + 1) := by
  intro j hj s' hI
  obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9⟩ := hI
  have hfr := H.fr
  have hb8 := H.b8
  have hWZ : 1 ≤ F.Z := H.Z1
  have hW1 := H.W1
  have hga := H.ga
  have hg3 := H.g3
  have hBBd : Y.BB = Y.b + 8 + 5 * Y.D := rfl
  have hAAd : Y.AA = Y.a + Y.D := rfl
  have hCBd : Y.CB = Y.b + 8 := rfl
  have hSBd : Y.SB = Y.b + 8 + Y.D := rfl
  have hSRd : Y.SR d = Y.b + 8 + Y.D + 4 * d := rfl
  have hSLd : Y.SL d = Y.b + 8 + Y.D + 4 * d + 1 := rfl
  have hSCd : Y.SC d = Y.b + 8 + Y.D + 4 * d + 2 := rfl
  have hSTd : Y.ST d = Y.b + 8 + Y.D + 4 * d + 3 := rfl
  have h2Z : 2 ^ (F.Z + 1) = 2 * 2 ^ F.Z := by rw [pow_succ]; ring
  have hZ1 : 1 ≤ F.Z := by omega
  have hKB : KB + 96 ≤ KX KN KZ KB := by simp only [KX]; omega
  have fST : Free Y L d (Y.ST d) := free_ST Y hL
  have fSL : Free Y L d (Y.SL d) := free_SL Y hL
  have fSR : Free Y L d (Y.SR d) := free_SR Y hL
  have fb : Free Y L d Y.b := ⟨le_rfl, fun j _ => by omega, fun j _ => by omega⟩
  have fb6 : Free Y L d (Y.b + 6) := ⟨by omega, fun j _ => by omega, fun j _ => by omega⟩
  have hbM := bS_nv F cs g M M
  have hbj := bS_nv F cs g M j
  have hnvM : (bS F cs g M M).nv < 2 ^ F.Z := by
    obtain ⟨f1, -⟩ := hfit
    have : (bS F cs g M M).nv + 2 ≤ ((bS F cs g M M).nv + 2) * (F.W + 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hr := hres (M - 1 - j) (by omega)
  have hfit1 : Fit F (bS F cs g M (j + 1)) := by
    obtain ⟨a, b⟩ := bS_mono F cs g M (j + 1) M (by omega)
    exact Fit.mono F hfit a b (le_of_eq (by simp only [bS_t]))
  -- the index `M - 1 - j`
  set s1 := ((opr .monus (Y.SR d) (Y.SC d) (Y.ST d)).run s').val with hs1
  have e1 : s1 = s'.setReg (Y.SR d) (Op.app .monus (s'.reg (Y.SC d)) (s'.reg (Y.ST d))) := rfl
  have v1 : Op.app .monus (s'.reg (Y.SC d)) (s'.reg (Y.ST d)) = ((M - j : ℕ) : ℤ) := by
    rw [i8, i7]; show max ((M : ℤ) - (j : ℤ)) 0 = _; rw [max_eq_left (by omega)]; omega
  have r1 : s1.reg (Y.SR d) = ((M - j : ℕ) : ℤ) := by rw [e1, sR_self, v1]
  set s2 := ((opi .monus (Y.SR d) (Y.SR d) 1).run s1).val with hs2
  have e2 : s2 = s1.setReg (Y.SR d) (Op.app .monus (s1.reg (Y.SR d)) 1) := rfl
  have v2 : Op.app .monus (s1.reg (Y.SR d)) 1 = ((M - 1 - j : ℕ) : ℤ) := by
    rw [r1]; show max (((M - j : ℕ) : ℤ) - 1) 0 = _; rw [max_eq_left (by omega)]; omega
  have r2 : s2.reg (Y.SR d) = ((M - 1 - j : ℕ) : ℤ) := by rw [e2, sR_self, v2]
  -- the term register
  set s3 := ((rdA (Y.SR d) (Y.a + d) (Y.SR d)).run s2).val with hs3
  have e3 : s3 = s2.setReg (Y.SR d) (s2.arr (Y.a + d) (s2.reg (Y.SR d)).toNat) := rfl
  have arr3 : s3.arr = s'.arr := by rw [e3, sR_arr, e2, sR_arr, e1, sR_arr]
  have out3 : s3.out = s'.out := by rw [e3, sR_out, e2, sR_out, e1, sR_out]
  have k3r : ∀ x, x ≠ Y.SR d → s3.reg x = s'.reg x := fun x hx => by
    rw [e3, sR_ne _ _ hx, e2, sR_ne _ _ hx, e1, sR_ne _ _ hx]
  have v3 : s2.arr (Y.a + d) (s2.reg (Y.SR d)).toNat = ((fS F cs g (M - 1 - j)).res (g (M - 1 - j)) : ℤ) := by
    rw [r2, Int.toNat_natCast, e2, sR_arr, e1, sR_arr]; exact i9 _ (by omega)
  have r3 : s3.reg (Y.SR d) = ((fS F cs g (M - 1 - j)).res (g (M - 1 - j)) : ℤ) := by rw [e3, sR_self, v3]
  have k3 : KeepR Y (· = Y.SR d) s' s3 := ⟨fun x _ hx => k3r x hx, arr3, out3⟩
  have r3L : s3.reg (Y.SL d) = (((fS F cs g M).nv + j : ℕ) : ℤ) := by rw [k3r _ (by omega)]; exact i3
  have rel3 : RelV Y F Zb (bS F cs g M j) s3 :=
    RelV.keep H i1 k3.1 (fun A _ => by rw [arr3]) (fun x hx => by subst hx; omega)
  -- the addition
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩ := callB_specV H .add (ri := Y.SR d) (rj := Y.SL d) (rc := Y.SL d)
    (rd := Y.SL d) (cs := bS F cs g M j) (s := s3) (i := (fS F cs g (M - 1 - j)).res (g (M - 1 - j)))
    (j := (fS F cs g M).nv + j) (c := (((fS F cs g M).nv + j : ℕ) : ℤ)) rel3 i2
    (by rw [bS_succ] at hfit1; exact hfit1) r3 r3L r3L ⟨by omega, by omega⟩ (by omega) (by omega)
    (by simp only [Int.natAbs_natCast]; omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  set s4 := ((Y.callB .add (Y.SR d) (Y.SL d) (Y.SL d) (Y.SL d)).run s3).val with hs4
  have f7' : s4.out = s3.out ++ tp F ((((fS F cs g M).adv F [.w (.cst 0)]).adv F (bwL F cs g M j)).wc F
      [.w (.add ((fS F cs g (M - 1 - j)).res (g (M - 1 - j))) ((fS F cs g M).nv + j))]).val.1 := f7
  have f8' : ((Y.callB .add (Y.SR d) (Y.SL d) (Y.SL d) (Y.SL d)).run s3).cost ≤ KB * 0 +
      (KB + 96) * (((((fS F cs g M).adv F [.w (.cst 0)]).adv F (bwL F cs g M j)).wc F
        [.w (.add ((fS F cs g (M - 1 - j)).res (g (M - 1 - j))) ((fS F cs g M).nv + j))]).val.1.length +
        F.W + 1) * (F.v + cB F.Z) := f8
  -- the step counter
  set s5 := ((opi .add (Y.ST d) (Y.ST d) 1).run s4).val with hs5
  have e5 : s5 = s4.setReg (Y.ST d) (s4.reg (Y.ST d) + 1) := rfl
  have k5 : KeepR Y (· = Y.ST d) s4 s5 := by rw [e5]; exact keepR_setReg s4 _ _
  have r4T : s4.reg (Y.ST d) = (j : ℤ) := by
    rw [f4 _ (by omega) (by omega) (by omega) (by omega), k3r _ (by omega)]; exact i7
  have r4C : s4.reg (Y.SC d) = (M : ℤ) := by
    rw [f4 _ (by omega) (by omega) (by omega) (by omega), k3r _ (by omega)]; exact i8
  have fr3 : Fr Y L d s' s3 := fr_of_keepR (Ch := (· = Y.SR d)) hL hd.le k3 (fun x hx => by rw [hx]; exact fSR)
  have fr4 : Fr Y L d s3 s4 := fr_of (Ch := fun x => x = Y.b ∨ x = Y.b + 6 ∨ x = Y.SL d) hL hd.le
    (fun x hx hn => f4 x hx (fun h => hn (Or.inl h)) (fun h => hn (Or.inr (Or.inl h)))
      (fun h => hn (Or.inr (Or.inr h))))
    (fun x hx => by rcases hx with h | h | h <;> rw [h] <;> first | exact fb | exact fb6 | exact fSL)
    (fun A hA h1 _ => f5 A (by omega) h1)
  have fr5 : Fr Y L d s4 s5 := fr_of_keepR (Ch := (· = Y.ST d)) hL hd.le k5 (fun x hx => by rw [hx]; exact fST)
  have hsucc := bS_succ F cs g M j
  have hn1 : (bS F cs g M (j + 1)).nv = (bS F cs g M j).nv + 1 := by simp only [bS_nv]; omega
  have eqv : ((bstep Y d).run s').val = s5 := rfl
  rw [eqv]
  refine ⟨⟨?_, ?_, ?_, ?_, Fr.trans i5 (Fr.trans fr3 (Fr.trans fr4 fr5)), ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [hsucc]; exact RelV.keep H f1 k5.1 (fun A _ => by rw [k5.2.1]) (fun x hx => by subst hx; omega)
  · rw [hsucc]; exact f2
  · rw [e5, sR_ne _ _ (by omega), f3, hbj]; push_cast; ring
  · rw [k5.2.2, f7', out3, i4, bwL_succ,
      (wc_append F ((fS F cs g M).adv F [.w (.cst 0)]) (bwL F cs g M j) _).1, tp_append]
    simp only [List.append_assoc]
  · rw [hn1]
    exact Win.trans (Win.trans (Win.trans i6 (Win.of_arr (by rw [arr3])) (by omega) le_rfl) f6 (by omega) (by omega))
      (Win.of_arr (by rw [k5.2.1])) (by omega) le_rfl
  · show s5.reg (Y.ST d) = ((j + 1 : ℕ) : ℤ)
    rw [e5, sR_self, r4T]; push_cast; ring
  · show s5.reg (Y.SC d) = (M : ℤ)
    rw [e5, sR_ne _ _ (by omega), r4C]
  · intro r hr
    rw [k5.2.1, f5 _ (by omega) (by omega), arr3]; exact i9 r hr
  · -- the potential grows by the cost of the iteration
    have c1 := opr_cost_le (Z := F.Z) (s := s') (o := .monus) (d := Y.SR d) (x := Y.SC d) (y := Y.ST d) hZ1
      (by omega) (by omega) (by omega) (by rw [i8]; simp only [Int.natAbs_natCast]; omega)
      (by rw [i7]; simp only [Int.natAbs_natCast]; omega) (by rw [v1]; simp only [Int.natAbs_natCast]; omega)
    have c2 := opi_cost_le (Z := F.Z) (s := s1) (o := .monus) (d := Y.SR d) (x := Y.SR d) (k := 1) hZ1
      (by omega) (by omega) (by norm_num) (by rw [r1]; simp only [Int.natAbs_natCast]; omega)
      (by rw [v2]; simp only [Int.natAbs_natCast]; omega)
    have c3 := rdA_cost_le (Z := F.Z) (s := s2) (d := Y.SR d) (A := Y.a + d) (r := Y.SR d) (by omega) (by omega)
      (by omega) (by rw [r2]; simp only [Int.natAbs_natCast]; omega)
      (by rw [v3]; simp only [Int.natAbs_natCast]; omega)
    have c5 := opi_cost_le (Z := F.Z) (s := s4) (o := .add) (d := Y.ST d) (x := Y.ST d) (k := 1) hZ1
      (by omega) (by omega) (by norm_num) (by rw [r4T]; simp only [Int.natAbs_natCast]; omega)
      (by rw [r4T]; show ((j : ℤ) + 1).natAbs < _; omega)
    have ec : ((bstep Y d).run s').cost = ((opr .monus (Y.SR d) (Y.SC d) (Y.ST d)).run s').cost +
        (((opi .monus (Y.SR d) (Y.SR d) 1).run s1).cost + (((rdA (Y.SR d) (Y.a + d) (Y.SR d)).run s2).cost +
          (((Y.callB .add (Y.SR d) (Y.SL d) (Y.SL d) (Y.SL d)).run s3).cost +
            ((opi .add (Y.ST d) (Y.ST d) 1).run s4).cost))) := rfl
    have sh := callB_share (K := KX KN KZ KB) (P := F.v + cB F.Z) (W := F.W)
      (g := ((((fS F cs g M).adv F [.w (.cst 0)]).adv F (bwL F cs g M j)).wc F
        [.w (.add ((fS F cs g (M - 1 - j)).res (g (M - 1 - j))) ((fS F cs g M).nv + j))]).val.1.length) hKB
    obtain ⟨w1, -, -⟩ := wc_append F ((fS F cs g M).adv F [.w (.cst 0)]) (bwL F cs g M j)
      [.w (.add ((fS F cs g (M - 1 - j)).res (g (M - 1 - j))) ((fS F cs g M).nv + j))]
    simp only [bPot]
    rw [bwL_succ, w1, List.length_append]
    have id : KX KN KZ KB * ((((fS F cs g M).adv F [.w (.cst 0)]).wc F (bwL F cs g M j)).val.1.length +
        ((((fS F cs g M).adv F [.w (.cst 0)]).adv F (bwL F cs g M j)).wc F
          [.w (.add ((fS F cs g (M - 1 - j)).res (g (M - 1 - j))) ((fS F cs g M).nv + j))]).val.1.length +
        (j + 1) * (F.W + 1)) * (F.v + cB F.Z) =
        KX KN KZ KB * ((((fS F cs g M).adv F [.w (.cst 0)]).wc F (bwL F cs g M j)).val.1.length +
          j * (F.W + 1)) * (F.v + cB F.Z) +
        KX KN KZ KB * (((((fS F cs g M).adv F [.w (.cst 0)]).adv F (bwL F cs g M j)).wc F
          [.w (.add ((fS F cs g (M - 1 - j)).res (g (M - 1 - j))) ((fS F cs g M).nv + j))]).val.1.length +
          1 * (F.W + 1)) * (F.v + cB F.Z) := by ring
    rw [id]
    have hm : (j + 1) * (32 * cB F.Z) = j * (32 * cB F.Z) + 32 * cB F.Z := by ring
    rw [hm]
    omega

end SumE

open SumE

variable {Y : Lay} {F : Fx} {Zb KN KZ KB : ℕ}

set_option maxHeartbeats 2000000 in
theorem re_sumEV (H : HypV Y F Zb KN KZ KB) (m : NE) (t : RT.RE) (ht : ∀ L d, RESpecV Y F Zb (KX KN KZ KB) t L d (codeRE Y t L d)) (L d : ℕ) :
    RESpecV Y F Zb (KX KN KZ KB) (.sumE m t) L d (codeRE Y (.sumE m t) L d) := by
  intro hD ctx bctx cs s hctx hB hLt hvars hg hfit hrel hc
  have hsz : szRE (.sumE m t) = szNE m + szRE t + 1 := rfl
  have h1m := one_le_szNE m
  have h1t := one_le_szRE t
  have hLm : m.Lt F.E ctx F.Z := hLt.1
  have hLt' : ∀ r < m.eval F.E ctx, D12.reLtV F.E F.Z Zb (ctx ++ [r]) t := hLt.2
  have hMV : m.eval F.E ctx ≤ m.vb F.E bctx := NE.eval_le_vb H.tabOK hB m
  have hMZ : m.eval F.E ctx < 2 ^ F.Z := NE.lt_root hLm
  set g : ℕ → WExp := fun r => wex F t (ctx ++ [r]) with hgdef
  have hw : wex F (.sumE m t) ctx = WExp.sumE ((List.range (m.eval F.E ctx)).map g) := by
    simp only [wex, RT.RE.eval, shift_sumE, List.map_map]; rfl
  have hev : ((RT.RE.sumE m t).evalC F.E F.sh ctx).cost = (m.evalC F.E ctx).cost +
      ∑ r ∈ Finset.range (m.eval F.E ctx), ((t.evalC F.E F.sh (ctx ++ [r])).cost + cN r 1) := by
    simp only [RT.RE.evalC, cost_bind, cost_pure, NE.evalC_val, _root_.LinearQuerySynthesis.IBC.mapRC_cost_sum, zero_add, add_zero]
  have hob : (RT.RE.sumE m t).ob F.E bctx =
      m.ob + m.vb F.E bctx * (t.ob F.E (bctx ++ [m.vb F.E bctx]) + 1) := rfl
  have hbgE : D12.reBg F.E F.Z ctx (.sumE m t) =
      ((List.range (m.eval F.E ctx)).map fun r => D12.reBg F.E F.Z (ctx ++ [r]) t).sum := rfl
  rw [hw, hev, hob, hsz, hbgE]
  rw [hw] at hvars hfit
  have hcode : codeRE Y (.sumE m t) L d = Y.sumEP L d m (codeRE Y t (L + 1) (d + 1)) := rfl
  rw [hcode]
  -- the numbers
  have hfr := H.fr
  have hb8 := H.b8
  have hWZ : 1 ≤ F.Z := H.Z1
  have hW1 := H.W1
  have hga := H.ga
  have hg3 := H.g3
  have hBBd : Y.BB = Y.b + 8 + 5 * Y.D := rfl
  have hAAd : Y.AA = Y.a + Y.D := rfl
  have hCBd : Y.CB = Y.b + 8 := rfl
  have hSBd : Y.SB = Y.b + 8 + Y.D := rfl
  have hSRd : Y.SR d = Y.b + 8 + Y.D + 4 * d := rfl
  have hSLd : Y.SL d = Y.b + 8 + Y.D + 4 * d + 1 := rfl
  have hSCd : Y.SC d = Y.b + 8 + Y.D + 4 * d + 2 := rfl
  have hSTd : Y.ST d = Y.b + 8 + Y.D + 4 * d + 3 := rfl
  have hSR1 : Y.SR (d + 1) = Y.b + 8 + Y.D + 4 * (d + 1) := rfl
  have h2Z : 2 ^ (F.Z + 1) = 2 * 2 ^ F.Z := by rw [pow_succ]; ring
  have hZ1 : 1 ≤ F.Z := by omega
  have hP : cB F.Z ≤ F.v + cB F.Z := Nat.le_add_left _ _
  have hone := one_le_cB F.Z
  have hKN : 2 * KN + 36 ≤ KX KN KZ KB := by simp only [KX]; omega
  have hKB : KB + 96 ≤ KX KN KZ KB := by simp only [KX]; omega
  have hK50 : 50 ≤ KX KN KZ KB := by simp only [KX]; omega
  have fSC : Free Y L d (Y.SC d) := free_SC Y (by omega)
  have fST : Free Y L d (Y.ST d) := free_ST Y (by omega)
  have fSL : Free Y L d (Y.SL d) := free_SL Y (by omega)
  have fSR : Free Y L d (Y.SR d) := free_SR Y (by omega)
  have fCL : Free Y L d (Y.CB + L) := free_CB Y (by omega)
  have fb : Free Y L d Y.b := ⟨le_rfl, fun j _ => by omega, fun j _ => by omega⟩
  have fb6 : Free Y L d (Y.b + 6) := ⟨by omega, fun j _ => by omega, fun j _ => by omega⟩
  -- the compile states
  have hvg : ∀ u < m.eval F.E ctx, (g u).VarsLt cs.t := fun u hu =>
    varsLt_sumE _ hvars (g u) (List.mem_map.2 ⟨u, List.mem_range.2 hu, rfl⟩)
  have hfull := bS_full F cs g (m.eval F.E ctx)
  have hfitM : Fit F (bS F cs g (m.eval F.E ctx) (m.eval F.E ctx)) := by rw [hfull]; exact hfit
  have hbM := bS_nv F cs g (m.eval F.E ctx) (m.eval F.E ctx)
  have hnvB : (bS F cs g (m.eval F.E ctx) (m.eval F.E ctx)).nv < 2 ^ F.Z := by
    obtain ⟨f1, -⟩ := hfitM
    have : (bS F cs g (m.eval F.E ctx) (m.eval F.E ctx)).nv + 2 ≤
        ((bS F cs g (m.eval F.E ctx) (m.eval F.E ctx)).nv + 2) * (F.W + 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hfS : ∀ u ≤ m.eval F.E ctx, Fit F (fS F cs g u) := fun u hu => by
    obtain ⟨a, b⟩ := fS_monoE F cs g u _ hu
    have c : (fS F cs g (m.eval F.E ctx)).k ≤ (bS F cs g (m.eval F.E ctx) (m.eval F.E ctx)).k ∧
        (fS F cs g (m.eval F.E ctx)).nv ≤ (bS F cs g (m.eval F.E ctx) (m.eval F.E ctx)).nv := by
      simp only [bS, adv_k, adv_nv]; omega
    exact Fit.mono F hfitM (a.trans c.1) (b.trans c.2) (le_of_eq (by rw [fS_tE, bS_t]))
  have hcs0 : cs.nv ≤ (fS F cs g (m.eval F.E ctx)).nv := (fS_monoE F cs g 0 _ (Nat.zero_le _)).2
  have hres : ∀ r < m.eval F.E ctx, (fS F cs g r).res (g r) < (fS F cs g (m.eval F.E ctx)).nv := fun r hr => by
    have h1 := res_lt (F := F) (g r) (fS F cs g r)
      (by rw [fS_tE, fS_vm]; intro v hv; exact lt_of_lt_of_le (hg.vm v hv) (fS_monoE F cs g 0 r (Nat.zero_le r)).2)
      (by rw [fS_tE]; exact hvg r hr)
    exact lt_of_lt_of_le h1 (fS_monoE F cs g (r + 1) _ hr).2
  -- the count
  obtain ⟨k1, v1, c1⟩ := callN_specV H m (r := Y.SC d) (by omega) hctx hLm (by omega) hrel.env hc (by omega)
  set s1 := ((Y.callN L m (Y.SC d)).run s).val with hs1
  -- the loop variable
  set s2 := ((mvi (Y.CB + L) 0).run s1).val with hs2
  have e2 : s2 = s1.setReg (Y.CB + L) 0 := rfl
  have c2 := mvi_cost_le (Z := F.Z) (s := s1) (d := Y.CB + L) (k := 0) (by omega) (by simp)
  have k2 : KeepR Y (fun j => j = Y.SC d ∨ j = Y.CB + L) s s2 := by
    rw [e2]; exact KeepR.trans k1 (keepR_setReg s1 _ _)
  have fr2 : Fr Y L d s s2 := fr_of_keepR (Ch := fun j => j = Y.SC d ∨ j = Y.CB + L) (by omega) (by omega) k2
    (fun j hj => by rcases hj with h | h <;> rw [h] <;> first | exact fSC | exact fCL)
  have r2C : s2.reg (Y.SC d) = (m.eval F.E ctx : ℤ) := by rw [e2, sR_ne _ _ (by omega), v1]
  -- the terms (forward loop)
  have h0F : FInv Y F Zb L d cs g (m.eval F.E ctx) s ctx 0 s2 := by
    refine ⟨RelV.keep H hrel k2.1 (fun A _ => by rw [k2.2.1])
      (fun j hj => by rcases hj with h | h <;> (subst h; omega)), hg, ?_, fr2, Win.of_arr (by rw [k2.2.1]),
      by rw [e2, sR_self]; rfl, r2C, CtxAt.of_fr hc hctx fr2, fun r hr => absurd hr (Nat.not_lt_zero r)⟩
    rw [k2.2.2, show (cs.wc F (fI F cs g 0)).val.1 = [] from congrArg Prod.fst (wc_nil F cs).1, tp_nil,
      List.append_nil]
  have hstepF : ∀ u < m.eval F.E ctx, ∀ s', FInv Y F Zb L d cs g (m.eval F.E ctx) s ctx u s' →
      FInv Y F Zb L d cs g (m.eval F.E ctx) s ctx (u + 1) ((fstep Y t L d).run s').val ∧
      fPot F cs g (fun r => (t.evalC F.E F.sh (ctx ++ [r])).cost)
          (fun u => KX KN KZ KB * szRE t * ((List.range u).map fun r => D12.reBg F.E F.Z (ctx ++ [r]) t).sum *
            cB Zb) (KX KN KZ KB)
          (szRE t * (t.ob F.E (bctx ++ [m.vb F.E bctx]) + 1)) u + ((fstep Y t L d).run s').cost ≤
        fPot F cs g (fun r => (t.evalC F.E F.sh (ctx ++ [r])).cost)
          (fun u => KX KN KZ KB * szRE t * ((List.range u).map fun r => D12.reBg F.E F.Z (ctx ++ [r]) t).sum *
            cB Zb) (KX KN KZ KB)
          (szRE t * (t.ob F.E (bctx ++ [m.vb F.E bctx]) + 1)) (u + 1) := by
    intro u hu s' hI
    obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9⟩ := hI
    obtain ⟨w1, -, w3⟩ := wc_fI_succE F cs g u
    have hfit1 : Fit F (fS F cs g (u + 1)) := hfS (u + 1) (by omega)
    have hVt : (wex F t (ctx ++ [u])).VarsLt (fS F cs g u).t := by rw [fS_tE]; exact hvg u hu
    have m1 : cs.nv ≤ (fS F cs g u).nv := (fS_monoE F cs g 0 u (Nat.zero_le u)).2
    have m2 : (fS F cs g u).nv ≤ (fS F cs g (u + 1)).nv := (fS_monoE F cs g u (u + 1) (by omega)).2
    have hnvM : (fS F cs g (m.eval F.E ctx)).nv < 2 ^ F.Z := by
      obtain ⟨f1, -⟩ := hfS _ le_rfl
      have : (fS F cs g (m.eval F.E ctx)).nv + 2 ≤ ((fS F cs g (m.eval F.E ctx)).nv + 2) * (F.W + 1) :=
        Nat.le_mul_of_pos_right _ (by omega)
      omega
    have hresu := hres u hu
    -- the term
    obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := ht (L + 1) (d + 1) (by omega) (ctx ++ [u]) (bctx ++ [m.vb F.E bctx])
      (fS F cs g u) s' (by simp [hctx]) (hB.snoc (by omega)) (hLt' u hu) hVt i2 hfit1 i1
      (ctxAt_snoc i8 (by rw [hctx]; exact i6))
    set s'' := ((codeRE Y t (L + 1) (d + 1)).run s').val with hs''
    have b3' : s''.reg (Y.SR (d + 1)) = ((fS F cs g u).res (g u) : ℤ) := b3
    have b4' : s''.out = s'.out ++ tp F ((fS F cs g u).wc F ((fS F cs g u).ins (g u))).val.1 := b4
    have b6' : Win F.W (fS F cs g u).nv (fS F cs g (u + 1)).nv s' s'' := b6
    have b7' : ((codeRE Y t (L + 1) (d + 1)).run s').cost ≤ (t.evalC F.E F.sh (ctx ++ [u])).cost +
        KX KN KZ KB * szRE t * D12.reBg F.E F.Z (ctx ++ [u]) t * cB Zb +
        KX KN KZ KB * (szRE t * (t.ob F.E (bctx ++ [m.vb F.E bctx]) + 1) +
          ((fS F cs g u).wc F ((fS F cs g u).ins (g u))).val.1.length +
          ((fS F cs g u).ins (g u)).length * (F.W + 1)) * (F.v + cB F.Z) := b7
    have r''CL : s''.reg (Y.CB + L) = (u : ℤ) := by rw [b5.2.1 L (by omega)]; exact i6
    have r''C : s''.reg (Y.SC d) = (m.eval F.E ctx : ℤ) := by
      rw [show Y.SC d = Y.SB + (4 * d + 2) from rfl, b5.2.2.1 _ (by omega)]; exact i7
    have arr'' : s''.arr (Y.a + d) = s'.arr (Y.a + d) := b5.2.2.2 _ (by omega) (by omega) (by omega)
    -- the push
    set s3' := ((wrA (Y.a + d) (Y.CB + L) (Y.SR (d + 1))).run s'').val with hs3'
    have e3' : s3' = s''.setArr (Y.a + d) (s''.reg (Y.CB + L)).toNat (s''.reg (Y.SR (d + 1))) := rfl
    -- the loop variable
    set s4' := ((opi .add (Y.CB + L) (Y.CB + L) 1).run s3').val with hs4'
    have e4' : s4' = s3'.setReg (Y.CB + L) (s3'.reg (Y.CB + L) + 1) := rfl
    have r3CL : s3'.reg (Y.CB + L) = (u : ℤ) := by rw [e3', _root_.LinearQuerySynthesis.IBC.B1a.reg_setArr, r''CL]
    have hr4 : ∀ x, x ≠ Y.CB + L → s4'.reg x = s''.reg x := fun x hx => by rw [e4', sR_ne _ _ hx, e3', _root_.LinearQuerySynthesis.IBC.B1a.reg_setArr]
    have ha4 : ∀ A, A ≠ Y.a + d → s4'.arr A = s''.arr A := fun A hA => by rw [e4', sR_arr, e3', _root_.LinearQuerySynthesis.IBC.B1a.arr_setArr_other _ _ _ hA]
    have out4 : s4'.out = s''.out := by rw [e4', sR_out, e3', _root_.LinearQuerySynthesis.IBC.B1a.out_setArr]
    have fr34 : Fr Y L d s'' s4' := fr_of (Ch := (· = Y.CB + L)) (by omega) (by omega) (fun x _ hx => hr4 x hx)
      (fun x hx => by rw [hx]; exact fCL) (fun A hA _ _ => ha4 A (by omega))
    have fr' : Fr Y L d s s4' := Fr.trans (Fr.trans i4 (Fr.mono b5 (by omega) (by omega))) fr34
    have eqv : ((fstep Y t L d).run s').val = s4' := rfl
    rw [eqv]
    refine ⟨⟨?_, b2, ?_, fr', ?_, ?_, ?_, CtxAt.of_fr hc hctx fr', ?_⟩, ?_⟩
    · exact RelV.keep (Ch := (· = Y.CB + L)) H b1 (fun x _ hx => hr4 x hx) (fun A hA => ha4 A (by omega))
        (fun x hx => by subst hx; omega)
    · rw [out4, b4', i3, w1, tp_append]; simp only [List.append_assoc]
    · exact Win.trans (Win.trans i5 b6' m1 m2) (Win.of_arr (by rw [ha4 1 (by omega)])) (by omega) le_rfl
    · show s4'.reg (Y.CB + L) = ((u + 1 : ℕ) : ℤ)
      rw [e4', sR_self, r3CL]; push_cast; ring
    · show s4'.reg (Y.SC d) = (m.eval F.E ctx : ℤ)
      rw [hr4 _ (by omega), r''C]
    · intro r hr
      rw [e4', sR_arr, e3', r''CL, Int.toNat_natCast]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hr with hr | hr
      · rw [_root_.LinearQuerySynthesis.IBC.CstW12a.sA_self_ne _ _ _ (show r ≠ u by omega), arr'']; exact i9 r hr
      · rw [hr, _root_.LinearQuerySynthesis.IBC.B1a.arr_setArr_self, b3']
    · -- the potential grows by the cost of the iteration
      have c3' := wrA_cost_le (Z := F.Z) (s := s'') (A := Y.a + d) (r := Y.CB + L) (x := Y.SR (d + 1)) (by omega)
        (by omega) (by omega) (by rw [r''CL]; simp only [Int.natAbs_natCast]; omega)
        (by rw [b3']; simp only [Int.natAbs_natCast]; omega)
      have c4' := opi_cost_le (Z := F.Z) (s := s3') (o := .add) (d := Y.CB + L) (x := Y.CB + L) (k := 1) hZ1
        (by omega) (by omega) (by norm_num) (by rw [r3CL]; simp only [Int.natAbs_natCast]; omega)
        (by rw [r3CL]; show ((u : ℤ) + 1).natAbs < _; omega)
      have ec : ((fstep Y t L d).run s').cost = ((codeRE Y t (L + 1) (d + 1)).run s').cost +
          (((wrA (Y.a + d) (Y.CB + L) (Y.SR (d + 1))).run s'').cost +
            ((opi .add (Y.CB + L) (Y.CB + L) 1).run s3').cost) := rfl
      have hbs : ((List.range (u + 1)).map fun r => D12.reBg F.E F.Z (ctx ++ [r]) t).sum =
          ((List.range u).map fun r => D12.reBg F.E F.Z (ctx ++ [r]) t).sum + D12.reBg F.E F.Z (ctx ++ [u]) t :=
        lsum_succ _ u
      have idb : KX KN KZ KB * szRE t * (((List.range u).map fun r => D12.reBg F.E F.Z (ctx ++ [r]) t).sum +
          D12.reBg F.E F.Z (ctx ++ [u]) t) * cB Zb =
          KX KN KZ KB * szRE t * ((List.range u).map fun r => D12.reBg F.E F.Z (ctx ++ [r]) t).sum * cB Zb +
          KX KN KZ KB * szRE t * D12.reBg F.E F.Z (ctx ++ [u]) t * cB Zb := by ring
      simp only [fPot]
      rw [Finset.sum_range_succ, hbs, idb, w1, w3, List.length_append]
      have id : KX KN KZ KB * ((u + 1) * (szRE t * (t.ob F.E (bctx ++ [m.vb F.E bctx]) + 1)) +
          ((cs.wc F (fI F cs g u)).val.1.length + ((fS F cs g u).wc F ((fS F cs g u).ins (g u))).val.1.length) +
          ((fI F cs g u).length + ((fS F cs g u).ins (g u)).length) * (F.W + 1)) * (F.v + cB F.Z) =
          KX KN KZ KB * (u * (szRE t * (t.ob F.E (bctx ++ [m.vb F.E bctx]) + 1)) +
            (cs.wc F (fI F cs g u)).val.1.length + (fI F cs g u).length * (F.W + 1)) * (F.v + cB F.Z) +
          KX KN KZ KB * (szRE t * (t.ob F.E (bctx ++ [m.vb F.E bctx]) + 1) +
            ((fS F cs g u).wc F ((fS F cs g u).ins (g u))).val.1.length +
            ((fS F cs g u).ins (g u)).length * (F.W + 1)) * (F.v + cB F.Z) := by ring
      rw [id]
      have hm : (u + 1) * (16 * cB F.Z) = u * (16 * cB F.Z) + 16 * cB F.Z := by ring
      rw [hm]
      omega
  obtain ⟨iF, icF⟩ := rep_pot (Y.SC d) (fstep Y t L d) (FInv Y F Zb L d cs g (m.eval F.E ctx) s ctx)
    (fPot F cs g (fun r => (t.evalC F.E F.sh (ctx ++ [r])).cost)
      (fun u => KX KN KZ KB * szRE t * ((List.range u).map fun r => D12.reBg F.E F.Z (ctx ++ [r]) t).sum *
        cB Zb) (KX KN KZ KB)
      (szRE t * (t.ob F.E (bctx ++ [m.vb F.E bctx]) + 1))) s2 (m.eval F.E ctx) r2C hstepF h0F
  obtain ⟨g1, g2, g3, g4, g5, -, g7, -, g9⟩ := iF
  set s3 := ((Prog.rep (.reg (Y.SC d)) (fstep Y t L d)).run s2).val with hs3
  -- the zero register
  set s4 := ((mvi (Y.ST d) 0).run s3).val with hs4
  have e4 : s4 = s3.setReg (Y.ST d) 0 := rfl
  have c4 := mvi_cost_le (Z := F.Z) (s := s3) (d := Y.ST d) (k := 0) (by omega) (by simp)
  have k4 : KeepR Y (· = Y.ST d) s3 s4 := by rw [e4]; exact keepR_setReg s3 _ _
  have r4T : s4.reg (Y.ST d) = ((0 : ℕ) : ℤ) := by rw [e4, sR_self]; simp
  have r4C : s4.reg (Y.SC d) = (m.eval F.E ctx : ℤ) := by rw [e4, sR_ne _ _ (by omega), g7]
  have rel4 : RelV Y F Zb (fS F cs g (m.eval F.E ctx)) s4 :=
    RelV.keep H g1 k4.1 (fun A _ => by rw [k4.2.1]) (fun j hj => by subst hj; omega)
  -- the constant `0`
  have hfit0 : Fit F ((fS F cs g (m.eval F.E ctx)).adv F [XK.ins .cst 0 0 ((0 : ℕ) : ℤ)]) := by
    obtain ⟨a, b⟩ := bS_mono F cs g (m.eval F.E ctx) 0 (m.eval F.E ctx) (Nat.zero_le _)
    have h := Fit.mono F hfitM a b (le_of_eq (by simp only [bS_t]))
    rw [bS_zero] at h; exact h
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8⟩ := callB_specV H .cst (ri := Y.ST d) (rj := Y.ST d) (rc := Y.ST d)
    (rd := Y.SL d) (cs := fS F cs g (m.eval F.E ctx)) (s := s4) (i := 0) (j := 0) (c := ((0 : ℕ) : ℤ)) rel4 g2
    hfit0 r4T r4T r4T trivial (by positivity) (by positivity) (by simp) (by omega) (by omega) (by omega)
    (by omega) (by omega)
  set s5 := ((Y.callB .cst (Y.ST d) (Y.ST d) (Y.ST d) (Y.SL d)).run s4).val with hs5
  have d7' : s5.out = s4.out ++ tp F ((fS F cs g (m.eval F.E ctx)).wc F [.w (.cst 0)]).val.1 := d7
  have hc0 : D12.cstWH .cst ((0 : ℕ) : ℤ) F.Z Zb = (F.Z + 1) ^ 2 := cstWH_zero F.Z Zb
  have d8' : ((Y.callB .cst (Y.ST d) (Y.ST d) (Y.ST d) (Y.SL d)).run s4).cost ≤ KB * (F.Z + 1) ^ 2 +
      (KB + 96) * (((fS F cs g (m.eval F.E ctx)).wc F [.w (.cst 0)]).val.1.length + F.W + 1) *
        (F.v + cB F.Z) := by
    have h := d8; rw [hc0] at h; exact h
  have fr34 : Fr Y L d s3 s4 := fr_of_keepR (Ch := (· = Y.ST d)) (by omega) (by omega) k4
    (fun x hx => by rw [hx]; exact fST)
  have fr45 : Fr Y L d s4 s5 := fr_of (Ch := fun x => x = Y.b ∨ x = Y.b + 6 ∨ x = Y.SL d) (by omega) (by omega)
    (fun x hx hn => d4 x hx (fun h => hn (Or.inl h)) (fun h => hn (Or.inr (Or.inl h)))
      (fun h => hn (Or.inr (Or.inr h))))
    (fun x hx => by rcases hx with h | h | h <;> rw [h] <;> first | exact fb | exact fb6 | exact fSL)
    (fun A hA h1 _ => d5 A (by omega) h1)
  have r5C : s5.reg (Y.SC d) = (m.eval F.E ctx : ℤ) := by
    rw [d4 _ (by omega) (by omega) (by omega) (by omega), r4C]
  have h0B : BInv Y F Zb L d cs g (m.eval F.E ctx) s 0 s5 := by
    refine ⟨by rw [bS_zero]; exact d1, by rw [bS_zero]; exact d2, by rw [d3, Nat.add_zero], ?_,
      Fr.trans g4 (Fr.trans fr34 fr45), ?_, ?_, r5C, ?_⟩
    · rw [d7', k4.2.2, g3,
        show (((fS F cs g (m.eval F.E ctx)).adv F [.w (.cst 0)]).wc F (bwL F cs g (m.eval F.E ctx) 0)).val.1 = []
          from congrArg Prod.fst (wc_nil F _).1, tp_nil, List.append_nil]
    · rw [bS_nv]
      exact Win.trans (Win.trans g5 (Win.of_arr (by rw [k4.2.1])) hcs0 le_rfl) d6 hcs0 (by omega)
    · show s5.reg (Y.ST d) = ((0 : ℕ) : ℤ)
      rw [d4 _ (by omega) (by omega) (by omega) (by omega), r4T]
    · intro r hr
      rw [d5 _ (by omega) (by omega), k4.2.1]; exact g9 r hr
  -- the additions (backward loop)
  obtain ⟨iB, icB⟩ := rep_pot (Y.SC d) (bstep Y d) (BInv Y F Zb L d cs g (m.eval F.E ctx) s)
    (bPot F cs g (m.eval F.E ctx) (KX KN KZ KB)) s5 (m.eval F.E ctx) r5C
    (bwd_step H cs g s (by omega) (by omega) hMZ hfitM hcs0 hres) h0B
  obtain ⟨j1, j2, j3, j4, j5, j6, -, -, -⟩ := iB
  set s6 := ((Prog.rep (.reg (Y.SC d)) (bstep Y d)).run s5).val with hs6
  -- the result register
  have e7 : ((Y.sumEP L d m (codeRE Y t (L + 1) (d + 1))).run s).val = s6.setReg (Y.SR d) (s6.reg (Y.SL d)) :=
    rfl
  have k7 : KeepR Y (· = Y.SR d) s6 (s6.setReg (Y.SR d) (s6.reg (Y.SL d))) := keepR_setReg s6 _ _
  have fr7 : Fr Y L d s (s6.setReg (Y.SR d) (s6.reg (Y.SL d))) :=
    Fr.trans j5 (fr_of_keepR (Ch := (· = Y.SR d)) (by omega) (by omega) k7 (fun j hj => by rw [hj]; exact fSR))
  rw [e7]
  refine ⟨?_, ?_, ?_, ?_, fr7, ?_, ?_⟩
  · rw [← hfull]; exact RelV.keep H j1 k7.1 (fun A _ => by rw [k7.2.1]) (fun j hj => by subst hj; omega)
  · rw [← hfull]; exact j2
  · rw [sR_self, j3, (ins_sumE F g _ cs).2]
  · rw [k7.2.2, j4, (wc_sumE_split F cs g _).1]; simp only [tp_append, List.append_assoc]
  · rw [← hfull]
    exact Win.trans j6 (Win.of_arr (by rw [k7.2.1])) (by rw [hbM]; omega) le_rfl
  -- the cost
  have c7 := mv_cost_le (Z := F.Z) (s := s6) (d := Y.SR d) (x := Y.SL d) (by omega) (by omega)
    (by rw [j3]; simp only [Int.natAbs_natCast]; omega)
  have ec : ((Y.sumEP L d m (codeRE Y t (L + 1) (d + 1))).run s).cost =
      ((Y.callN L m (Y.SC d)).run s).cost + (((mvi (Y.CB + L) 0).run s1).cost +
        (((Prog.rep (.reg (Y.SC d)) (fstep Y t L d)).run s2).cost + (((mvi (Y.ST d) 0).run s3).cost +
          (((Y.callB .cst (Y.ST d) (Y.ST d) (Y.ST d) (Y.SL d)).run s4).cost +
            (((Prog.rep (.reg (Y.SC d)) (bstep Y d)).run s5).cost + ((mv (Y.SR d) (Y.SL d)).run s6).cost))))) := rfl
  rw [ec]
  simp only [fPot] at icF
  simp only [bPot] at icB
  obtain ⟨p1, -, p3⟩ := wc_sumE_split F cs g (m.eval F.E ctx)
  rw [p1, p3, List.length_append, List.length_append]
  have hacc : acc (Y.SC d) (m.eval F.E ctx) ≤ cB F.Z := acc_le (by omega) (by simp only [Int.natAbs_natCast]; omega)
  have hcN : cN (m.eval F.E ctx) 1 ≤ cB F.Z := cN_le_cB hMZ (one_lt_two_pow hZ1)
  have hM1 : m.eval F.E ctx * cN (m.eval F.E ctx) 1 ≤ m.eval F.E ctx * cB F.Z := Nat.mul_le_mul_left _ hcN
  -- the constant `0`: one charge `KB · cstW cst 0 = KB`, paid by the share `2 KB + 96 ≤ KX`
  have sh0 := callB_share (K := KX KN KZ KB) (KB := KB + KB) (P := F.v + cB F.Z) (W := F.W)
    (g := ((fS F cs g (m.eval F.E ctx)).wc F [.w (.cst 0)]).val.1.length) (by simp only [KX]; omega)
  have hXP : 0 < (((fS F cs g (m.eval F.E ctx)).wc F [.w (.cst 0)]).val.1.length + F.W + 1) * (F.v + cB F.Z) :=
    Nat.mul_pos (by omega) (by omega)
  have e0 : (KB + KB + 96) * (((fS F cs g (m.eval F.E ctx)).wc F [.w (.cst 0)]).val.1.length + F.W + 1) *
      (F.v + cB F.Z) = (KB + 96) * (((fS F cs g (m.eval F.E ctx)).wc F [.w (.cst 0)]).val.1.length + F.W + 1) *
      (F.v + cB F.Z) + KB * ((((fS F cs g (m.eval F.E ctx)).wc F [.w (.cst 0)]).val.1.length + F.W + 1) *
      (F.v + cB F.Z)) := by ring
  have hK0 : KB * (F.Z + 1) ^ 2 ≤ KB * ((((fS F cs g (m.eval F.E ctx)).wc F [.w (.cst 0)]).val.1.length + F.W + 1) *
      (F.v + cB F.Z)) := Nat.mul_le_mul_left _ sq_le_trafficH
  have hbm : KX KN KZ KB * szRE t *
      ((List.range (m.eval F.E ctx)).map fun r => D12.reBg F.E F.Z (ctx ++ [r]) t).sum * cB Zb ≤
      KX KN KZ KB * (szNE m + szRE t + 1) *
      ((List.range (m.eval F.E ctx)).map fun r => D12.reBg F.E F.Z (ctx ++ [r]) t).sum * cB Zb :=
    bg_mono (by omega) le_rfl
  have hCb : ∑ r ∈ Finset.range (m.eval F.E ctx), (t.evalC F.E F.sh (ctx ++ [r])).cost ≤
      ∑ r ∈ Finset.range (m.eval F.E ctx), ((t.evalC F.E F.sh (ctx ++ [r])).cost + cN r 1) :=
    Finset.sum_le_sum fun r _ => Nat.le_add_right _ _
  have ha := loop_arithG (K := KX KN KZ KB) (KN := KN) (A := szNE m) (Q := szRE t) (M := m.eval F.E ctx)
    (V := m.vb F.E bctx) (mob := m.ob) (o := t.ob F.E (bctx ++ [m.vb F.E bctx]))
    (G := (cs.wc F (fI F cs g (m.eval F.E ctx))).val.1.length +
      ((fS F cs g (m.eval F.E ctx)).wc F [.w (.cst 0)]).val.1.length +
      (((fS F cs g (m.eval F.E ctx)).adv F [.w (.cst 0)]).wc F
        (bwL F cs g (m.eval F.E ctx) (m.eval F.E ctx))).val.1.length)
    (I := (fI F cs g (m.eval F.E ctx)).length + 1 + m.eval F.E ctx) (W := F.W) (P := F.v + cB F.Z)
    (c := cB F.Z) (c0 := 36) (c1 := 50) hK50 hKN hMV hP
  have idK : KX KN KZ KB * (m.eval F.E ctx * (szRE t * (t.ob F.E (bctx ++ [m.vb F.E bctx]) + 1)) +
      ((cs.wc F (fI F cs g (m.eval F.E ctx))).val.1.length +
        ((fS F cs g (m.eval F.E ctx)).wc F [.w (.cst 0)]).val.1.length +
        (((fS F cs g (m.eval F.E ctx)).adv F [.w (.cst 0)]).wc F
          (bwL F cs g (m.eval F.E ctx) (m.eval F.E ctx))).val.1.length) +
      ((fI F cs g (m.eval F.E ctx)).length + 1 + m.eval F.E ctx) * (F.W + 1)) * (F.v + cB F.Z) =
      KX KN KZ KB * (m.eval F.E ctx * (szRE t * (t.ob F.E (bctx ++ [m.vb F.E bctx]) + 1)) +
        (cs.wc F (fI F cs g (m.eval F.E ctx))).val.1.length +
        (fI F cs g (m.eval F.E ctx)).length * (F.W + 1)) * (F.v + cB F.Z) +
      KX KN KZ KB * ((((fS F cs g (m.eval F.E ctx)).adv F [.w (.cst 0)]).wc F
          (bwL F cs g (m.eval F.E ctx) (m.eval F.E ctx))).val.1.length +
        m.eval F.E ctx * (F.W + 1)) * (F.v + cB F.Z) +
      KX KN KZ KB * (((fS F cs g (m.eval F.E ctx)).wc F [.w (.cst 0)]).val.1.length + 1 * (F.W + 1)) *
        (F.v + cB F.Z) := by ring
  have e9 : (2 * KN * szNE m + 36 + 50 * m.eval F.E ctx) * cB F.Z = (2 * KN * szNE m + 8) * cB F.Z +
      8 * cB F.Z + 8 * cB F.Z + 8 * cB F.Z + 4 * cB F.Z + m.eval F.E ctx * cB F.Z + m.eval F.E ctx * cB F.Z +
      m.eval F.E ctx * (16 * cB F.Z) + m.eval F.E ctx * (32 * cB F.Z) := by ring
  omega

end HV

end TwoW

end F1bW1l

end IBC

end LinearQuerySynthesis


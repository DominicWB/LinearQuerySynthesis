import LinearQuerySynthesis.Consistency.Generation.Camp.W12a.Phase

set_option autoImplicit false

/-!
# The constant twin, assembled

`cstVLog_holds`: one program family `cstProg b a` writes the `W` constant gates of `cst c` (the value of the
package's `xcompInsC`), stores the wires at row `m`, advances the counter by `W` and keeps the frame, at index
width `Zs`, within `K ((W + 1)(v + cB Zs) + (size |c| + 1)² (min (size (size |c|)) (size W) + 1))`, with
`K = 100000`. No register holds `2^W`.

`cstVNarrow_holds`: for `|c| < 2^Zs` the same program meets the target budget
`K ((W + 1)(v + cB Zs) + (size |c| + 1)²)`.

    def CstV (P: ℕ → ℕ → Prog) (K: ℕ): Prop:=
      ∀ b a, 2 ≤ a → ∀ (Zs v W z0 z1 k m: ℕ) (c: ℤ) (R: ℕ → List ℕ),
        b + a < 2 ^ Zs → (m + 2) * (W + 1) < 2 ^ Zs → k + W < 2 ^ Zs →
        Twin Zs b a v (fun s => s.reg b = k ∧ s.reg (b + 1) = W ∧ s.reg (b + 5) = m ∧ s.reg (b + 8) = c)
          (P b a) (pure (GenX.xcompInsC W z0 z1 (2 ^ W) k R (XK.ins.cst 0 0 c)).val) Prod.fst (m * W) Prod.snd
          (K * ((W + 1) * (v + cB Zs) + (c.natAbs.size + 1) ^ 2))
    theorem cstV_exists: ∃ (P: ℕ → ℕ → Prog) (K: ℕ), CstV P K
-/

namespace LinearQuerySynthesis

namespace IBC

namespace CstW12a

open Exec Gen SLC Refined

/-- Footprint goals (`kR`, `kA`, `kO`) of the first four phases. -/
macro "w12a_ktac" : tactic => `(tactic| (
  simp only [kR, kA, kO, setup, ladder, ladBody, ladAct, ladSq, modPh, split, outer, inner, Prog.seqs, mvR,
    mvI, opR, opI, opIR, rdA, wrA, ne_eq, and_true, true_and, and_self, not_false_eq_true]
  repeat' apply And.intro
  all_goals omega))

theorem xval (W z0 z1 k : ℕ) (R : ℕ → List ℕ) (c : ℤ) :
    (GenX.xcompInsC W z0 z1 (2 ^ W) k R (XK.ins .cst 0 0 c)).val =
      (natG W (c % ((2 ^ W : ℕ) : ℤ)).toNat, List.range' k W) := by
  simp only [XK.ins, GenX.xcompInsC, compInsC, val_bind, emodI_val, natGC_val, rangeC_val, val_pure]

/-- The bits written: `bt j = bit j of c mod 2^W` is the chunk bit below `2^T`, the sign above. -/
theorem bits_ok (c : ℤ) (W : ℕ) {j : ℕ} (hj : j < W) :
    (c % ((2 ^ W : ℕ) : ℤ)).toNat / 2 ^ j % 2 =
      if j < 2 ^ Tst c.natAbs W then chunk (c % (2 : ℤ) ^ 2 ^ Tst c.natAbs W).toNat 1 j
      else (if c < 0 then 1 else 0) := by
  have hcast : ((2 ^ W : ℕ) : ℤ) = (2 : ℤ) ^ W := by push_cast; ring
  rw [hcast]
  have h1 := bit_emod c hj
  split
  · next hjE =>
    rw [chunk_one]
    have h2 := bit_emod c hjE
    exact_mod_cast h1.trans h2.symm
  · next hjE =>
    rcases tst_spec c.natAbs W with h | h
    · have h3 := bit_high c (j := j) h (by omega)
      rw [h3] at h1
      split
      · next hc => rw [ite_eq_left_of_eq_true _ _ (eq_true hc)] at h1; exact_mod_cast h1
      · next hc => rw [ite_eq_right_of_eq_false _ _ (eq_false hc)] at h1; exact_mod_cast h1
    · omega

end CstW12a

namespace D12

open Exec Gen SLC Refined CstW12a

/-- **The constant twin with the probe charge** (corrected `CstV`): the target `CstV` with the cost
`(size |c| + 1)²` multiplied by `min (size (size |c|)) (size W) + 1`, the number of ladder probes. -/
def CstVLog (P : ℕ → ℕ → Prog) (K : ℕ) : Prop :=
  ∀ b a, 2 ≤ a → ∀ (Zs v W z0 z1 k m : ℕ) (c : ℤ) (R : ℕ → List ℕ),
    b + a < 2 ^ Zs → (m + 2) * (W + 1) < 2 ^ Zs → k + W < 2 ^ Zs →
    Twin Zs b a v (fun s => s.reg b = k ∧ s.reg (b + 1) = W ∧ s.reg (b + 5) = m ∧ s.reg (b + 8) = c)
      (P b a) (pure (GenX.xcompInsC W z0 z1 (2 ^ W) k R (XK.ins .cst 0 0 c)).val) Prod.fst (m * W) Prod.snd
      (K * ((W + 1) * (v + cB Zs) + (c.natAbs.size + 1) ^ 2 * (min c.natAbs.size.size W.size + 1)))

/-- **The constant twin for constants below `2^Zs`** (target `CstV` plus `|c| < 2^Zs`). -/
def CstVNarrow (P : ℕ → ℕ → Prog) (K : ℕ) : Prop :=
  ∀ b a, 2 ≤ a → ∀ (Zs v W z0 z1 k m : ℕ) (c : ℤ) (R : ℕ → List ℕ),
    b + a < 2 ^ Zs → (m + 2) * (W + 1) < 2 ^ Zs → k + W < 2 ^ Zs → c.natAbs < 2 ^ Zs →
    Twin Zs b a v (fun s => s.reg b = k ∧ s.reg (b + 1) = W ∧ s.reg (b + 5) = m ∧ s.reg (b + 8) = c)
      (P b a) (pure (GenX.xcompInsC W z0 z1 (2 ^ W) k R (XK.ins .cst 0 0 c)).val) Prod.fst (m * W) Prod.snd
      (K * ((W + 1) * (v + cB Zs) + (c.natAbs.size + 1) ^ 2))

end D12

namespace CstW12a

open Exec Gen SLC Refined

/-- The arithmetic of the total charge. -/
theorem total_le (W T v M Bs Us URR UV cBZ c0 c1 c2 c3 c4 P2 P4 : ℕ) (hT : T ≤ W) (hTM : T ≤ M)
    (h2T : P2 ≤ 2 * W + 1) (h4T : P4 ≤ 4 * (Bs + 1) ^ 2) (hUV : UV ≤ 2 * Us + 128 * Bs ^ 2)
    (hUs : Us ≤ 676 * cBZ) (hURR : URR ≤ Us) (h0 : c0 ≤ 10 * UV)
    (h1 : c1 ≤ URR + (W + 1) * (URR + 9 * URR) + (T + 1) * (9 * UV)) (h2 : c2 ≤ 5 * UV)
    (h3 : c3 ≤ Us + ((5 * T + 19 * P2) * Us + 1152 * T * P4))
    (h4 : c4 ≤ 5 * URR + W * (URR + 11 * (URR + v))) :
    c0 + (c1 + (c2 + (c3 + (c4 + 0)))) ≤ 100000 * ((W + 1) * (v + cBZ) + (Bs + 1) ^ 2 * (M + 1)) := by
  have a2 : UV ≤ 2 * Us + 128 * (Bs + 1) ^ 2 := by
    have : Bs ^ 2 ≤ (Bs + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  have a3 : (T + 1) * UV ≤ (W + 1) * (2 * Us) + 128 * ((M + 1) * (Bs + 1) ^ 2) := by
    calc (T + 1) * UV ≤ (T + 1) * (2 * Us + 128 * (Bs + 1) ^ 2) := Nat.mul_le_mul_left _ a2
      _ = (T + 1) * (2 * Us) + 128 * ((T + 1) * (Bs + 1) ^ 2) := by ring
      _ ≤ (W + 1) * (2 * Us) + 128 * ((M + 1) * (Bs + 1) ^ 2) := by gcongr
  have a4 : UV ≤ (T + 1) * UV := Nat.le_mul_of_pos_left _ (by omega)
  have a5 : (5 * T + 19 * P2) * Us ≤ (43 * W + 19) * Us := Nat.mul_le_mul_right _ (by omega)
  have a6 : T * P4 ≤ 4 * ((M + 1) * (Bs + 1) ^ 2) := by
    calc T * P4 ≤ (M + 1) * (4 * (Bs + 1) ^ 2) := Nat.mul_le_mul (by omega) h4T
      _ = 4 * ((M + 1) * (Bs + 1) ^ 2) := by ring
  have a7 : (W + 1) * (URR + 9 * URR) ≤ (W + 1) * (10 * Us) := Nat.mul_le_mul_left _ (by omega)
  have a8 : W * (URR + 11 * (URR + v)) ≤ W * (12 * Us) + 11 * ((W + 1) * v) := by nlinarith
  have a9 : (W + 1) * Us ≤ (W + 1) * (676 * cBZ) := Nat.mul_le_mul_left _ hUs
  have a10 : (43 * W + 19) * Us ≤ 43 * ((W + 1) * Us) := by nlinarith
  have a11 : W * (12 * Us) ≤ 12 * ((W + 1) * Us) := by nlinarith
  have a12 : Us ≤ (W + 1) * Us := Nat.le_mul_of_pos_left _ (by omega)
  have a13 : (T + 1) * (9 * UV) = 9 * ((T + 1) * UV) := by ring
  have a14 : 1152 * T * P4 = 1152 * (T * P4) := by ring
  have a15 : (W + 1) * (2 * Us) = 2 * ((W + 1) * Us) := by ring
  have a16 : (W + 1) * (10 * Us) = 10 * ((W + 1) * Us) := by ring
  have a17 : (W + 1) * (676 * cBZ) = 676 * ((W + 1) * cBZ) := by ring
  have goal : 100000 * ((W + 1) * (v + cBZ) + (Bs + 1) ^ 2 * (M + 1)) =
      100000 * ((W + 1) * v) + 100000 * ((W + 1) * cBZ) + 100000 * ((M + 1) * (Bs + 1) ^ 2) := by ring
  rw [goal]
  omega

theorem sq_bound (n : ℕ) : (2 * n + 1) ^ 2 ≤ 4 * (n + 1) ^ 2 :=
  calc (2 * n + 1) ^ 2 ≤ (2 * n + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    _ = 4 * (n + 1) ^ 2 := by ring

theorem four_pow (T : ℕ) : 4 ^ T = (2 ^ T) ^ 2 := by
  rw [← pow_mul, mul_comm, pow_mul]; norm_num

theorem Us_le (Zs : ℕ) : U (Zs + 5) (Zs + 5 + 2) ≤ 676 * cB Zs := by
  unfold U cB
  have h : Zs + 5 + (Zs + 5 + 2) + 1 ≤ 13 * (2 * Zs + 1) := by omega
  calc 16 * (Zs + 5 + (Zs + 5 + 2) + 1) ^ 2 ≤ 16 * (13 * (2 * Zs + 1)) ^ 2 := by gcongr
    _ = 676 * (4 * (2 * Zs + 1) ^ 2) := by ring

/-- **`cstVLog_holds` (`D12.CstVLog cstProg 100000`)**: the constant program meets the logarithmic-probe budget. -/
theorem cstVLog_holds : D12.CstVLog cstProg 100000 := by
  intro b a ha2 Zs v W z0 z1 k m c R hbZ hmW hkW
  unfold Twin Sim
  intro e kr B tab s hs
  obtain ⟨hE, hk, hW, hm, hc⟩ := hs
  obtain ⟨hE0, hE1, hE2, hE3, hEt, hEv, hEk, hEB⟩ := hE
  have h32 : 2 ^ (Zs + 5) = 32 * 2 ^ Zs := by rw [pow_add]; ring
  have e1 : (m + 2) * (W + 1) = m * W + m + 2 * W + 2 := by ring
  have hb : b + 30 < 2 ^ (Zs + 5) := by omega
  have ha : a + 2 < 2 ^ (Zs + 5) := by omega
  have hWR : W + 1 < 2 ^ (Zs + 5) := by omega
  have hmWR : m * W + W < 2 ^ (Zs + 5) := by omega
  have hkWR : k + W < 2 ^ (Zs + 5) := by omega
  have hmR : m < 2 ^ (Zs + 5) := by omega
  have hvR : v < 2 ^ (Zs + 5) := by omega
  set A := c.natAbs with hA
  set T := Tst A W with hT
  have F : LF b a (Zs + 5) (Zs + 5 + 2 * A.size + 2) A W := ⟨hb, ha, hWR, le_rfl⟩
  -- phase (0)
  obtain ⟨p9, p10, p11, p12, p13, p14, p16, pL, pc0⟩ := setup_spec (a := a) hb ha hc hW hWR
  set s1 := ((setup b a).run s).val with hs1
  have q1 : s1.reg (b + 1) = (W : ℤ) := (run_kR (b + 1) (setup b a) (by w12a_ktac) s).trans hW
  have hLI0 : LI b a A W T 0 s1 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, p10, q1⟩
    · rw [p13]; simp
    · rw [p11]; simp
    · rw [p12]; simp
    · rw [p14]; simp
    · intro t ht
      have : t = 0 := by omega
      subst this; rw [pL]; norm_num
  -- phase (1)
  obtain ⟨hLI, pc1⟩ := ladder_spec F hLI0 p16
  set s2 := ((ladder b a).run s1).val with hs2
  obtain ⟨l13, l11, l12, l14, lL, l10, l1⟩ := hLI
  have hTW := tst_le_W A W
  have hmT : min (W + 1) T = T := by omega
  rw [hmT] at l13 l11 l12 lL
  have q8 : s2.reg (b + 8) = c := by
    rw [hs2, run_kR (b + 8) (ladder b a) (by w12a_ktac), hs1, run_kR (b + 8) (setup b a) (by w12a_ktac)]; exact hc
  -- phase (2)
  obtain ⟨hO0, pc2⟩ := mod_spec F (c := c) rfl q8 l11 l13 lL
  set x := (c % (2 : ℤ) ^ 2 ^ T).toNat with hx
  set s3 := ((modPh b a).run s2).val with hs3
  have q13 : s3.reg (b + 13) = (T : ℤ) := (run_kR (b + 13) (modPh b a) (by w12a_ktac) s2).trans l13
  -- phase (3)
  have h2T : 2 ^ T ≤ 2 * W + 1 := pow_tst_le_W A W
  have h2B : 2 ^ T ≤ 2 * A.size + 1 := pow_tst_le_B A W
  have hTR : 2 ^ T < 2 ^ (Zs + 5 + 1) := by rw [pow_succ]; omega
  obtain ⟨hOT, pc3⟩ := split_run hb ha hTR hO0 q13
  set s4 := ((split b a).run s3).val with hs4
  obtain ⟨o21, o24, oD, oL⟩ := hOT
  have k4 : ∀ r, r < b + 9 → s4.reg r = s.reg r := by
    intro r hr
    rw [hs4, run_kR r (split b a) (by w12a_ktac), hs3, run_kR r (modPh b a) (by w12a_ktac), hs2,
      run_kR r (ladder b a) (by w12a_ktac), hs1, run_kR r (setup b a) (by w12a_ktac)]
  have q12 : s4.reg (b + 12) = ((2 ^ T : ℕ) : ℤ) := by
    rw [hs4, run_kR (b + 12) (split b a) (by w12a_ktac), hs3, run_kR (b + 12) (modPh b a) (by w12a_ktac), l12]
    push_cast; ring
  have q9 : s4.reg (b + 9) = ((if c < 0 then 1 else 0 : ℕ) : ℤ) := by
    rw [hs4, run_kR (b + 9) (split b a) (by w12a_ktac), hs3, run_kR (b + 9) (modPh b a) (by w12a_ktac), hs2,
      run_kR (b + 9) (ladder b a) (by w12a_ktac), p9]
    split <;> simp
  have qD : ∀ u < 2 ^ T, s4.arr (a + 1) u = ((chunk x 1 u : ℕ) : ℤ) := by
    intro u hu; rw [oD u hu, Nat.sub_self, pow_zero]
  have kA4 : ∀ A', A' ≠ a → A' ≠ a + 1 → s4.arr A' = s.arr A' := by
    intro A' h1 h2
    rw [hs4, run_kA A' (split b a) (by w12a_ktac), hs3, run_kA A' (modPh b a) (by w12a_ktac), hs2,
      run_kA A' (ladder b a) (by w12a_ktac), hs1, run_kA A' (setup b a) (by w12a_ktac)]
  have kO4 : s4.out = s.out := by
    rw [hs4, run_kO (split b a) (by w12a_ktac), hs3, run_kO (modPh b a) (by w12a_ktac), hs2,
      run_kO (ladder b a) (by w12a_ktac), hs1, run_kO (setup b a) (by w12a_ktac)]
  -- phase (4)
  have hbt : ∀ j < W, (fun j => (c % ((2 ^ W : ℕ) : ℤ)).toNat / 2 ^ j % 2) j =
      if j < 2 ^ T then chunk x 1 j else (if c < 0 then 1 else 0) := fun j hj => bits_ok c W hj
  have hER : 2 ^ T < 2 ^ (Zs + 5) := by omega
  have hg : (if c < 0 then 1 else 0) ≤ 1 := by split <;> omega
  have hf : ∀ u < 2 ^ T, chunk x 1 u ≤ 1 := fun u _ => by have := chunk_lt x 1 u; omega
  obtain ⟨f1, f2, f3, f4, f5, f6, pc4⟩ := emPh_spec (e := e) (kr := kr) (B := B) (tab := tab) hb ha hmWR hkWR
    hER hvR hg hf ha2 hbt hmR (by rw [k4 _ (by omega)]; exact hW) (by rw [k4 _ (by omega)]; exact hm)
    (by rw [k4 _ (by omega)]; exact hk) (by rw [k4 _ (by omega)]; exact hE0)
    (by rw [k4 _ (by omega)]; exact hE3) q12 q9 qD
  have hrun : (cstProg b a).run s = ⟨((emPh b a).run s4).val, ((setup b a).run s).cost +
      (((ladder b a).run s1).cost + (((modPh b a).run s2).cost + (((split b a).run s3).cost +
        (((emPh b a).run s4).cost + 0))))⟩ := by
    simp only [cstProg, Prog.seqs, Prog.run, ← hs1, ← hs2, ← hs3, ← hs4]
    rfl
  rw [hrun, xval]
  simp only [val_pure, cost_pure, zero_add]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [f1, kO4, natG_eq]; rfl
  · intro j hj
    simp only [List.length_range'] at hj
    rw [f2 j hj]
    simp [List.getD_eq_getElem?_getD, hj]
  · rw [f4, hk, natG_length]; push_cast; ring
  · intro j hj; rw [f6 j hj, k4 j (by omega)]
  · intro A' hA1 hA2; rw [f5 A' hA2, kA4 A' (by omega) (by omega)]
  · intro t ht
    simp only [List.length_range'] at ht
    rw [f3 t ht, kA4 1 (by omega) (by omega)]
  · have u1 := U_split (Zs + 5) A.size
    have u2 := Us_le Zs
    have u3 : U (Zs + 5) (Zs + 5) ≤ U (Zs + 5) (Zs + 5 + 2) := U_mono le_rfl (by omega)
    rw [← hA] at pc0
    have pc0' : ((setup b a).run s).cost ≤ 10 * U (Zs + 5) (Zs + 5 + 2 * A.size + 2) :=
      pc0.trans (Nat.mul_le_mul_left _ (U_mono le_rfl (by omega)))
    have hTR' : T < 2 ^ (Zs + 5 + 1) := lt_of_lt_of_le Nat.lt_two_pow_self hTR.le
    have pc3' : ((split b a).run s3).cost ≤ U (Zs + 5) (Zs + 5 + 2) +
        ((5 * T + 19 * 2 ^ T) * U (Zs + 5) (Zs + 5 + 2) + 1152 * T * 4 ^ T) := by
      have := split_sum_le (Zs + 5) T hTR'
      omega
    have h4T : 4 ^ T ≤ 4 * (A.size + 1) ^ 2 := by
      rw [four_pow]
      exact (Nat.pow_le_pow_left h2B 2).trans (sq_bound A.size)
    have hTM : T ≤ min A.size.size W.size := le_min (tst_le_sizeB A W) (tst_le_sizeW A W)
    have key := total_le W T v (min A.size.size W.size) A.size (U (Zs + 5) (Zs + 5 + 2)) (U (Zs + 5) (Zs + 5))
      (U (Zs + 5) (Zs + 5 + 2 * A.size + 2)) (cB Zs) ((setup b a).run s).cost ((ladder b a).run s1).cost
      ((modPh b a).run s2).cost ((split b a).run s3).cost ((emPh b a).run s4).cost (2 ^ T) (4 ^ T)
      hTW hTM h2T h4T u1 u2 u3 pc0' pc1 pc2 pc3' pc4
    exact key

/-- **`cstVNarrow_holds` (`D12.CstVNarrow cstProg 200000`)**: narrow-constant budget for constants below `2^Zs`. -/
theorem cstVNarrow_holds : D12.CstVNarrow cstProg 200000 := by
  intro b a ha2 Zs v W z0 z1 k m c R hbZ hmW hkW hcZ e kr B tab
  refine Sim.mono (cstVLog_holds b a ha2 Zs v W z0 z1 k m c R hbZ hmW hkW e kr B tab) (fun s _ => ?_)
  have hB : c.natAbs.size ≤ Zs := Nat.size_le.2 hcZ
  have hM : min c.natAbs.size.size W.size + 1 ≤ W + 1 := by
    have := size_le_self W; have := min_le_right c.natAbs.size.size W.size; omega
  have hq : (c.natAbs.size + 1) ^ 2 ≤ cB Zs := by unfold cB; nlinarith
  have h1 : (c.natAbs.size + 1) ^ 2 * (min c.natAbs.size.size W.size + 1) ≤ (W + 1) * (v + cB Zs) := by
    calc (c.natAbs.size + 1) ^ 2 * (min c.natAbs.size.size W.size + 1) ≤ cB Zs * (W + 1) := Nat.mul_le_mul hq hM
      _ ≤ (W + 1) * (v + cB Zs) := by nlinarith
  nlinarith

end CstW12a

end IBC

end LinearQuerySynthesis


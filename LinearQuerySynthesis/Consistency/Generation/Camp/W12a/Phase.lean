import LinearQuerySynthesis.Consistency.Generation.Camp.W12g.A.B1aStep
import LinearQuerySynthesis.Consistency.Generation.Camp.W12a.Emit

set_option autoImplicit false

/-!  # Phase (2) `x = c mod P_T`, and phase (4) as a whole -/

namespace LinearQuerySynthesis

namespace IBC

namespace CstW12a

open Exec Gen SLC

/-- **Phase (2)**: `x = c mod P_T` in chunk `0`, `i = T`, `N = 1`. -/
theorem mod_spec {b a R V A W : ℕ} (F : LF b a R V A W) {c : ℤ} (hcA : c.natAbs = A) {s : St}
    (h8 : s.reg (b + 8) = c) (h11 : s.reg (b + 11) = (2 : ℤ) ^ 2 ^ Tst A W)
    (h13 : s.reg (b + 13) = (Tst A W : ℤ)) (hLad : ∀ t ≤ Tst A W, s.arr a t = (2 : ℤ) ^ 2 ^ t) :
    OI b a (c % (2 : ℤ) ^ 2 ^ Tst A W).toNat (Tst A W) 0 ((modPh b a).run s).val ∧
      ((modPh b a).run s).cost ≤ 5 * U R V := by
  have hb := F.hb; have ha := F.ha; have hTR := F.T_le
  have hP : (0 : ℤ) < (2 : ℤ) ^ 2 ^ Tst A W := by positivity
  have hx0 := Int.emod_nonneg c hP.ne'
  have hx1 := Int.emod_lt_of_pos c hP
  have hxc : (((c % (2 : ℤ) ^ 2 ^ Tst A W).toNat : ℕ) : ℤ) = c % (2 : ℤ) ^ 2 ^ Tst A W := Int.toNat_of_nonneg hx0
  have hxlt : (c % (2 : ℤ) ^ 2 ^ Tst A W).toNat < 2 ^ 2 ^ Tst A W := by
    have : (((c % (2 : ℤ) ^ 2 ^ Tst A W).toNat : ℕ) : ℤ) < ((2 ^ 2 ^ Tst A W : ℕ) : ℤ) := by
      rw [hxc]; push_cast; exact hx1
    exact_mod_cast this
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · simp (disch := omega) only [modPh, Prog.seqs, run_seq_val, skip_val, opR_run, mvI_run, wrA_run, mvR_run,
      sR_self, sR_ne, _root_.LinearQuerySynthesis.IBC.B1a.reg_setArr, h13, Nat.sub_zero]
  · simp (disch := omega) only [modPh, Prog.seqs, run_seq_val, skip_val, opR_run, mvI_run, wrA_run, mvR_run,
      sR_self, sR_ne, _root_.LinearQuerySynthesis.IBC.B1a.reg_setArr]
    simp
  · intro u hu
    have hu0 : u = 0 := by simpa using hu
    subst hu0
    simp (disch := omega) only [modPh, Prog.seqs, run_seq_val, skip_val, opR_run, mvI_run, wrA_run, mvR_run,
      sR_self, sR_ne, _root_.LinearQuerySynthesis.IBC.B1a.reg_setArr, sR_arr, Op.app, h8, h11, Nat.sub_zero, chunk_top _ _ hxlt]
    simp only [Int.toNat_zero, _root_.LinearQuerySynthesis.IBC.B1a.arr_setArr_self, hxc]
  · intro t ht
    simp (disch := omega) only [modPh, Prog.seqs, run_seq_val, skip_val, opR_run, mvI_run, wrA_run, mvR_run,
      sR_self, sR_ne, sA_reg, sR_arr, _root_.LinearQuerySynthesis.IBC.B1a.arr_setArr_other]
    exact hLad t ht
  · have fc : (c).natAbs.size ≤ V := by rw [hcA]; have := F.hV; omega
    have fP := F.pw (le_refl (Tst A W))
    have fx : (c % (2 : ℤ) ^ 2 ^ Tst A W).natAbs.size ≤ V := by
      rw [← hxc, sz_nat]
      have := Nat.size_le.2 hxlt
      have := F.pT; omega
    have fT : ((Tst A W : ℕ) : ℤ).natAbs.size ≤ V := F.small hTR
    have f0 := F.f0; have f1 := F.f1
    have hok : Ok R V (modPh b a) s := by
      simp (disch := omega) only [Ok, modPh, Prog.seqs, opR_run, mvI_run, wrA_run, mvR_run, sR_self, sR_ne, _root_.LinearQuerySynthesis.IBC.B1a.reg_setArr,
          h8, h11, h13, Op.app, and_true]
      repeat' apply And.intro
      all_goals first
        | (apply ok_opR <;> first | exact nsz (by omega) |
            (simp (disch := omega) only [h8, h11]; assumption))
        | (apply ok_mvI <;> first | exact nsz (by omega) | assumption)
        | (apply ok_mvR <;> first | exact nsz (by omega) |
            (simp (disch := omega) only [sR_ne, _root_.LinearQuerySynthesis.IBC.B1a.reg_setArr, h13]; assumption))
        | (apply ok_wrA <;> first | exact nsz (by omega) |
            (simp (disch := omega) only [sR_self, sR_ne]; assumption))
    have hsz : sz (modPh b a) = 5 := rfl
    exact (ok_cost _ s hok).trans (by rw [hsz])

/-- **Phase (4)**: the emission loop and the new gate counter. -/
theorem emPh_spec {b a R k W m v E g : ℕ} {e : Bool} {f bt : ℕ → ℕ} {kr B : ℕ} {tab : ℕ → ℕ}
    (hb : b + 30 < 2 ^ R) (ha : a + 2 < 2 ^ R) (hmW : m * W + W < 2 ^ R) (hkW : k + W < 2 ^ R)
    (hE : E < 2 ^ R) (hvR : v < 2 ^ R) (hg : g ≤ 1) (hf : ∀ u < E, f u ≤ 1) (ha2 : 2 ≤ a)
    (hbt : ∀ j < W, bt j = if j < E then f j else g) (hm : m < 2 ^ R) {s : St}
    (h1 : s.reg (b + 1) = (W : ℤ)) (h5 : s.reg (b + 5) = (m : ℤ)) (hk : s.reg b = (k : ℤ))
    (h0 : s.reg 0 = (v : ℤ)) (h3 : s.reg 3 = (if e then 1 else 0)) (h12 : s.reg (b + 12) = (E : ℤ))
    (h9 : s.reg (b + 9) = (g : ℤ)) (hD : ∀ u < E, s.arr (a + 1) u = (f u : ℤ)) :
    ((emPh b a).run s).val.out = s.out ++ tapeOf e v kr B tab ((List.range W).map (gc bt)) ∧
      (∀ j < W, ((emPh b a).run s).val.arr 1 (m * W + j) = ((k + j : ℕ) : ℤ)) ∧
      (∀ y, (y < m * W ∨ m * W + W ≤ y) → ((emPh b a).run s).val.arr 1 y = s.arr 1 y) ∧
      ((emPh b a).run s).val.reg b = ((k + W : ℕ) : ℤ) ∧
      (∀ A, A ≠ 1 → ((emPh b a).run s).val.arr A = s.arr A) ∧
      (∀ r < b, ((emPh b a).run s).val.reg r = s.reg r) ∧
      ((emPh b a).run s).cost ≤ 5 * U R R + W * (U R R + 11 * (U R R + v)) := by
  set t0 := ((mvR (b + 27) b).run ((opR .mul (b + 26) (b + 5) (b + 1)).run
    ((mvI (b + 25) 0).run s).val).val).val with ht0
  have hI0 : EI b a k W m v E g e f bt kr B tab t0 0 t0 := by
    refine ⟨?_, ?_, ?_, ?_, fun j' hj' => by omega, fun y _ => rfl, ?_, ?_, ?_, ?_, fun u hu => ?_, fun A _ => rfl,
      fun r _ => rfl⟩
    all_goals simp (disch := omega) only [ht0, mvR_run, opR_run, mvI_run, sR_self, sR_ne, sR_arr, h1, h5, hk, h0,
      h3, h12, h9, Op.app]
    all_goals first
      | rfl
      | exact hD u hu
      | (cases e <;> simp [tapeOf])
  have hcnt : (t0.reg (b + 1)).toNat = W := by
    simp (disch := omega) only [ht0, mvR_run, opR_run, mvI_run, sR_ne, h1, Int.toNat_natCast]
  obtain ⟨i1, i2⟩ := iter_idx (emBody b a).run (cN W 1) (EI b a k W m v E g e f bt kr B tab t0)
    (fun _ => 11 * (U R R + v)) W 0 t0 hI0
    (fun j t _ hj ht => em_step hb ha hmW hkW hE hvR hg hf ha2 hbt (by omega) ht)
  rw [zero_add] at i1
  set t4 := (iter (emBody b a).run (cN W 1) W t0).val with ht4
  obtain ⟨g25, g26, g27, gout, gW1, gW2, g0, g3, g12, g9, gD, gA, glow⟩ := i1
  have hrun : (emPh b a).run s = ⟨((mvR b (b + 27)).run t4).val,
      ((mvI (b + 25) 0).run s).cost + (((opR .mul (b + 26) (b + 5) (b + 1)).run ((mvI (b + 25) 0).run s).val).cost +
      (((mvR (b + 27) b).run ((opR .mul (b + 26) (b + 5) (b + 1)).run ((mvI (b + 25) 0).run s).val).val).cost +
      ((acc (b + 1) (t0.reg (b + 1)) + 1 + (iter (emBody b a).run (cN W 1) W t0).cost) +
        (((mvR b (b + 27)).run t4).cost + 0))))⟩ := by
    simp only [emPh, Prog.seqs, Prog.run, ← ht0, Arg.val, Arg.cost, hcnt, ← ht4]
    rfl
  have t0out : t0.out = s.out := by simp only [ht0, mvR_run, opR_run, mvI_run, sR_out]
  have t0arr : t0.arr = s.arr := by simp only [ht0, mvR_run, opR_run, mvI_run, sR_arr]
  have t0low : ∀ r < b, t0.reg r = s.reg r := by
    intro r hr; simp (disch := omega) only [ht0, mvR_run, opR_run, mvI_run, sR_ne]
  rw [hrun]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [mvR_run, sR_out]; rw [gout, t0out]
  · intro j hj; simp only [mvR_run, sR_arr]; exact gW1 j hj
  · intro y hy; simp only [mvR_run, sR_arr]; rw [gW2 y hy, t0arr]
  · simp only [mvR_run, sR_self]; exact g27
  · intro A hA; simp only [mvR_run, sR_arr]; rw [gA A hA, t0arr]
  · intro r hr; simp (disch := omega) only [mvR_run, sR_ne]; rw [glow r hr, t0low r hr]
  · have hR1 : 1 ≤ R := by
      rcases Nat.eq_zero_or_pos R with h | h
      · subst h; simp at hb
      · exact h
    have k1 : ((mvI (b + 25) 0).run s).cost ≤ U R R := mvI_cost (nsz (by omega)) (by simp)
    have k2 : ((opR .mul (b + 26) (b + 5) (b + 1)).run ((mvI (b + 25) 0).run s).val).cost ≤ U R R := by
      apply opR_cost (nsz (by omega)) (nsz (by omega)) (nsz (by omega))
      · simp (disch := omega) only [mvI_run, sR_ne, h5]; exact szN (by omega) le_rfl
      · simp (disch := omega) only [mvI_run, sR_ne, h1]; exact szN (by omega) le_rfl
    have k3 : ((mvR (b + 27) b).run ((opR .mul (b + 26) (b + 5) (b + 1)).run
        ((mvI (b + 25) 0).run s).val).val).cost ≤ U R R := by
      apply mvR_cost (nsz (by omega)) (nsz (by omega))
      simp (disch := omega) only [mvI_run, opR_run, sR_ne, hk]; exact szN (by omega) le_rfl
    have k4 : acc (b + 1) (t0.reg (b + 1)) + 1 ≤ U R R := by
      apply acc1_le (nsz (by omega))
      simp (disch := omega) only [ht0, mvR_run, opR_run, mvI_run, sR_ne, h1]; exact szN (by omega) le_rfl
    have k5 : ((mvR b (b + 27)).run t4).cost ≤ U R R := by
      apply mvR_cost (nsz (by omega)) (nsz (by omega))
      rw [g27]; exact szN (by omega) le_rfl
    have k6 : (iter (emBody b a).run (cN W 1) W t0).cost ≤ W * (U R R + 11 * (U R R + v)) := by
      refine i2.trans ?_
      rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      have : cN W 1 ≤ U R R := cN_le_U (Nat.size_le.2 (by omega))
      gcongr
    simp only []
    omega

end CstW12a

end IBC

end LinearQuerySynthesis

import LinearQuerySynthesis.Consistency.Generation.Camp.W12g.A.B1aStep
import LinearQuerySynthesis.Consistency.Generation.Camp.W12m.Kit
import LinearQuerySynthesis.Consistency.Generation.Camp.W1ga.GenSrcQ
import LinearQuerySynthesis.Consistency.Generation.Camp.W12p.LvLoop
import LinearQuerySynthesis.Consistency.Generation.Camp.W12p.StepsC

set_option autoImplicit false

/-!
# A whole level program, its time, and the per-level tables

* `lvRunP b Pre es U = atP b; Pre; lvInit b; (J levels of lvG (b + 100) (b + 4) es U)`; **`lvRunP_ht`**;
* **`base_le`**: everything but the work `U` costs at most `(KN + 10^45) · BdG · cB Zi` at `Zj = Zi + 12`;
* **`lvTab`**: for a checked expression `e` over the level atoms, the table `i ↦ e(aMr n p i)` (`i < J`, zero
 beyond) has a writer of one array (`TabW`, at `BdG`).
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W12p

open Exec Gen Gen.AE SLC Refined Refined.XC RandomSubcubic Refined.GenS Refined.Bin W1jB W1ga

/-- The six atoms of `atP` in place. -/
def At6 (b n p : ℕ) (s : St) : Prop :=
  s.reg b = n ∧ s.reg (b + 1) = p ∧ s.reg (b + 2) = Prm.J n ∧ s.reg (b + 3) = gS n p ∧
    s.reg (b + 4) = ZG n p ∧ s.reg (b + 5) = Prm.d₀ n

/-- **A level program.** -/
def lvRunP (b : ℕ) (Pre : Prog) (es : List AE) (U : Prog) : Prog :=
  .seq (atP b) (.seq Pre (.seq (lvInit b) (.rep (.reg (b + 102)) (lvG (b + 100) (b + 4) es U))))

/-- The time of the loop. -/
def loopCost (n p Zj : ℕ) (es : List AE) (cU : ℕ) : ℕ :=
  2 * (Zj + DL n p) + 2 + Prm.J n * (cB (Zj + DL n p) + (lvGCost n p Zj es + cU))

theorem loopCost_eq (n p Zj : ℕ) (es : List AE) (cU : ℕ) :
    loopCost n p Zj es cU = loopCost n p Zj es 0 + Prm.J n * cU := by unfold loopCost; ring

/-- **A level program.** -/
theorem lvRunP_ht (b Zj n p : ℕ) (Pre : Prog) (cPre : ℕ) (es : List AE) (U : Prog) (cU : ℕ)
    (R : St → Prop) (Q : ℕ → St → Prop) (s0 : St)
    (hb : 2 ≤ b) (hbZ : b + 20000 < 2 ^ Zj) (hlen : es.length ≤ 60) (hw : wfL 1 PrmC.caM es = true)
    (hm : mxL PrmC.caM es ≤ 50000) (hops : opsL es ≤ 1000)
    (h0 : s0.reg 0 = n) (h1 : s0.reg 1 = p)
    (hPre : W1gc.HT (AtOK b n p s0) Pre (fun s => At6 b n p s ∧ R s) cPre)
    (hR : ∀ s s', R s → (∀ i, (i < b + 100 ∨ (b + 115 ≤ i ∧ i < b + 200)) → s'.reg i = s.reg i) →
      s'.arr = s.arr → s'.out = s.out → Q 0 s')
    (hQ : ∀ k s s', Q k s → (∀ i, (i < b + 105 ∨ (b + 120 + es.length ≤ i ∧ i < b + 200)) → s'.reg i = s.reg i) →
      s'.arr = s.arr → s'.out = s.out → Q k s')
    (hU : ∀ k < Prm.J n, ∀ s, Q k s → s.reg (b + 105) = ((Prm.J n - 1 - k : ℕ) : ℤ) →
      AtomsAt s (b + 100) (PrmC.aMr n p (Prm.J n - 1 - k)) (b + 4) (ZG n p) →
      ValsAt (b + 100) es (PrmC.aMr n p (Prm.J n - 1 - k)) s →
      Q (k + 1) (U.run s).val ∧ (∀ i < b + 120, (U.run s).val.reg i = s.reg i) ∧ (U.run s).cost ≤ cU) :
    W1gc.HT (fun s => s = s0) (lvRunP b Pre es U) (Q (Prm.J n))
      (atCost n p Zj + (cPre + (initCost n p Zj + loopCost n p Zj es cU))) := by
  have hA := atP_ht b Zj hb (by omega) n p s0 h0 h1
  have hI : W1gc.HT (fun s => At6 b n p s ∧ R s) (lvInit b) (fun s => LI (b + 100) (b + 4) n p 0 s ∧ Q 0 s)
      (initCost n p Zj) := by
    intro s ⟨h6, hRs⟩
    obtain ⟨l1, l2, l3, l4, l5⟩ := lvInit_ht b Zj n p hbZ s h6
    exact ⟨⟨l1, hR s _ hRs l2 l3 l4⟩, l5⟩
  have hscr : b + 100 + 100 + scrL es < 2 ^ Zj := by unfold scrL; omega
  have hL := lvLoop_ht (b + 100) (b + 4) Zj n p es U cU Q (by omega) (by omega) hlen hw hm hscr
    (fun k s s' hs h => hQ k s s' hs (fun i hi => h i (by omega)))
    (fun k hk s hs h5 hat hv => by
      obtain ⟨u1, u2, u3⟩ := hU k hk s hs h5 hat hv
      exact ⟨u1, fun i hi => u2 i (by omega), u3⟩)
  exact hA.seq (hPre.seq (hI.seq hL))

/-! ### The time -/


set_option maxHeartbeats 2000000 in
/-- **The loop without its work.** -/
theorem loop0_le (n p Zi : ℕ) (es : List AE) (hops : opsL es + es.length ≤ 2000) :
    initCost n p (Zi + 12) + loopCost n p (Zi + 12) es 0 ≤ 10 ^ 45 * ((n + 1) * (n + p + 1) ^ 3 * cB Zi) := by
  have hJ := Prm.J_le n
  set X := cB Zi with hX
  set N := n + p + 1 with hN
  have hX4 : 4 ≤ X := by rw [hX]; exact cB_ge Zi
  have hN1 : 1 ≤ N := by omega
  have hZj : Zi + 12 ≤ 4 * X := by rw [hX]; unfold cB; nlinarith
  have hcBZj : cB (Zi + 12) ≤ 625 * X := by rw [hX]; unfold cB; nlinarith
  have hZG : ZG n p ≤ 100000002 * N := by rw [ZG_eq]; omega
  have hDL : DL n p ≤ 100000012 * N := by show ZG n p + n + 10 ≤ _; omega
  have hcBDL : cB (DL n p) ≤ 4 * 300000000 ^ 2 * N ^ 2 := cB_le_sq _ (by omega)
  have hopZG : AE.opC (ZG n p) ≤ 16 * 300000000 ^ 3 * N ^ 3 := opC_le_cube _ (by omega)
  have hopsS : opsL setE + setE.length ≤ 200 := by have := setE_ops; have : setE.length = 15 := rfl; omega
  have hN2 : N ^ 2 ≤ N ^ 3 := Nat.pow_le_pow_right hN1 (by norm_num)
  have hNN : N ≤ N ^ 2 := Nat.le_self_pow (by norm_num) _
  have Q2 : N ^ 2 * X ≤ N ^ 3 * X := Nat.mul_le_mul_right _ hN2
  have Q1 : N * X ≤ N ^ 2 * X := Nat.mul_le_mul_right _ hNN
  have Q0 : 1 * X ≤ N * X := Nat.mul_le_mul_right _ hN1
  have Qc : N ^ 2 * 1 ≤ N ^ 2 * X := Nat.mul_le_mul_left _ (by omega)
  have Qn : N * 1 ≤ N * X := Nat.mul_le_mul_left _ (by omega)
  have e1 : Zi + 12 + DL n p + 1 ≤ 200000000 * (N * X) := by omega
  have e2 : 3 * (Zi + 12 + DL n p + 1) + cB (DL n p) ≤ 10 ^ 18 * (N ^ 2 * X) := by
    have : cB (DL n p) * 1 ≤ (4 * 300000000 ^ 2 * N ^ 2) * X := Nat.mul_le_mul hcBDL (by omega)
    have : (4 * 300000000 ^ 2 * N ^ 2) * X = 4 * 300000000 ^ 2 * (N ^ 2 * X) := by ring
    omega
  have e3 : 8 * (AE.opsL es + es.length) * AE.opC (ZG n p) * cB (Zi + 12) ≤ 10 ^ 36 * (N ^ 3 * X) := by
    calc 8 * (AE.opsL es + es.length) * AE.opC (ZG n p) * cB (Zi + 12) ≤
          8 * 2000 * (16 * 300000000 ^ 3 * N ^ 3) * (625 * X) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hops) hopZG) hcBZj
      _ = 8 * 2000 * (16 * 300000000 ^ 3) * 625 * (N ^ 3 * X) := by ring
      _ ≤ 10 ^ 36 * (N ^ 3 * X) := Nat.mul_le_mul_right _ (by norm_num)
  have s1 : lvGCost n p (Zi + 12) es ≤ 2 * 10 ^ 36 * (N ^ 3 * X) := by
    unfold lvGCost atCostU; omega
  have s2 : cB (Zi + 12 + DL n p) ≤ 10 ^ 21 * (N ^ 2 * X) := by
    have h1 := cB_add_le (Zi + 12) (DL n p)
    have h2 : cB (Zi + 12) * cB (DL n p) ≤ (625 * X) * (4 * 300000000 ^ 2 * N ^ 2) := Nat.mul_le_mul hcBZj hcBDL
    have h3 : (625 * X) * (4 * 300000000 ^ 2 * N ^ 2) = 625 * (4 * 300000000 ^ 2) * (N ^ 2 * X) := by ring
    have h4 : 625 * (4 * 300000000 ^ 2) * (N ^ 2 * X) ≤ 10 ^ 21 * (N ^ 2 * X) := Nat.mul_le_mul_right _ (by norm_num)
    omega
  have s3 : Prm.J n * (cB (Zi + 12 + DL n p) + (lvGCost n p (Zi + 12) es + 0)) ≤
      10 ^ 39 * ((n + 1) * N ^ 3 * X) := by
    calc Prm.J n * (cB (Zi + 12 + DL n p) + (lvGCost n p (Zi + 12) es + 0)) ≤
          (180 * (n + 1)) * (3 * 10 ^ 36 * (N ^ 3 * X)) := Nat.mul_le_mul (by omega) (by omega)
      _ = 540 * 10 ^ 36 * ((n + 1) * N ^ 3 * X) := by ring
      _ ≤ 10 ^ 39 * ((n + 1) * N ^ 3 * X) := Nat.mul_le_mul_right _ (by norm_num)
  have s4 : initCost n p (Zi + 12) ≤ 10 ^ 36 * (N ^ 3 * X) := by
    unfold initCost
    calc 8 * (opsL setE + setE.length) * AE.opC (ZG n p) * cB (Zi + 12) ≤
          8 * 2000 * (16 * 300000000 ^ 3 * N ^ 3) * (625 * X) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) hopZG) hcBZj
      _ = 8 * 2000 * (16 * 300000000 ^ 3) * 625 * (N ^ 3 * X) := by ring
      _ ≤ 10 ^ 36 * (N ^ 3 * X) := Nat.mul_le_mul_right _ (by norm_num)
  have s5 : N ^ 3 * X ≤ (n + 1) * N ^ 3 * X := by
    calc N ^ 3 * X = 1 * N ^ 3 * X := by ring
      _ ≤ (n + 1) * N ^ 3 * X := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  have s6 : N * X ≤ N ^ 3 * X := Q1.trans Q2
  unfold loopCost
  omega

/-- **Everything but the work of the levels**, within the generator budget. -/
theorem base_le (n p Zi : ℕ) (es : List AE) (hops : opsL es + es.length ≤ 2000) :
    atCost n p (Zi + 12) + (initCost n p (Zi + 12) + loopCost n p (Zi + 12) es 0) ≤
      (KN + 10 ^ 45) * BdG n p * cB Zi := by
  have h1 := nsP_budget n p Zi [] (by decide) (by decide)
  have h2 := loop0_le n p Zi es hops
  have h3 : (n + 1) * (n + p + 1) ^ 3 * cB Zi ≤ BdG n p * cB Zi := Nat.mul_le_mul_right _ (_root_.LinearQuerySynthesis.IBC.W1ga.BdG_ge2 n p)
  have e : (KN + 10 ^ 45) * BdG n p * cB Zi = KN * BdG n p * cB Zi + 10 ^ 45 * (BdG n p * cB Zi) := by ring
  have h4 : nsQCost n p (Zi + 12) [] = 0 := by simp [nsQCost, AE.opsL]
  rw [h4] at h1
  have : 10 ^ 45 * ((n + 1) * (n + p + 1) ^ 3 * cB Zi) ≤ 10 ^ 45 * (BdG n p * cB Zi) := Nat.mul_le_mul_left _ h3
  omega

/-- A linear charge per level within the budget. -/
theorem lin_le (n p Zi c : ℕ) :
    Prm.J n * (c * (Zi + 12 + DL n p + DL n p + 1)) ≤ (c * 10 ^ 12) * BdG n p * cB Zi := by
  have hJ := Prm.J_le n
  set X := cB Zi with hX
  have hX4 : 4 ≤ X := by rw [hX]; exact cB_ge Zi
  have hZj : Zi + 12 ≤ 4 * X := by rw [hX]; unfold cB; nlinarith
  have hDL : DL n p ≤ 100000012 * (n + p + 1) := by show ZG n p + n + 10 ≤ _; rw [ZG_eq]; omega
  have hB := _root_.LinearQuerySynthesis.IBC.W1ga.BdG_ge2 n p
  have h1 : Zi + 12 + DL n p + DL n p + 1 ≤ 300000000 * ((n + p + 1) * X) := by
    have : (n + p + 1) * 1 ≤ (n + p + 1) * X := Nat.mul_le_mul_left _ (by omega)
    have : 1 * X ≤ (n + p + 1) * X := Nat.mul_le_mul_right _ (by omega)
    omega
  have h2 : (n + 1) * (n + p + 1) ≤ BdG n p := by
    have : (n + p + 1) ≤ (n + p + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
    exact le_trans (Nat.mul_le_mul_left _ this) hB
  calc Prm.J n * (c * (Zi + 12 + DL n p + DL n p + 1)) ≤ (180 * (n + 1)) * (c * (300000000 * ((n + p + 1) * X))) :=
        Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ h1)
    _ = (c * 54000000000) * ((n + 1) * (n + p + 1) * X) := by ring
    _ ≤ (c * 10 ^ 12) * (BdG n p * X) := Nat.mul_le_mul (Nat.mul_le_mul_left _ (by norm_num))
        (Nat.mul_le_mul_right _ h2)
    _ = (c * 10 ^ 12) * BdG n p * X := by ring

/-! ### The per-level tables -/

/-- **The writer of a per-level table** into array `A`. -/
def tabP (e : AE) (A b : ℕ) : Prog := lvRunP b .skip [e] (.ins (.mov (.idx A (b + 105)) (.reg (b + 120))))

/-- The table after `k` levels (top down). -/
def TabInv (e : AE) (A b n p : ℕ) (s0 : St) (k : ℕ) (s : St) : Prop :=
  (∀ j < b, s.reg j = s0.reg j) ∧ s.out = s0.out ∧ (∀ B, B ≠ A → s.arr B = s0.arr B) ∧
    ∀ i, s.arr A i = if Prm.J n - k ≤ i ∧ i < Prm.J n then ((e.eval (PrmC.aMr n p i) : ℕ) : ℤ) else 0

set_option maxHeartbeats 1000000 in
/-- **A per-level table has a writer.** -/
theorem lvTab (e : AE) (hw : e.wf 1 PrmC.caM = true) (hm : e.mx PrmC.caM ≤ 50000) (hops : e.ops ≤ 1000) :
    TabW (fun n p i => if i < Prm.J n then ((e.eval (PrmC.aMr n p i) : ℕ) : ℤ) else 0) := by
  refine ⟨fun A b _ => tabP e A b, KN + 10 ^ 45 + 5 * 10 ^ 12, fun A b a Zi hb hA hZ n p s hs => ?_⟩
  obtain ⟨h0, h1, hz⟩ := hs
  have e4 : 2 ^ (Zi + 12) = 2 ^ Zi * 4096 := by rw [pow_add]; norm_num
  have hbZ : b + 20000 < 2 ^ (Zi + 12) := by rw [e4]; omega
  obtain ⟨D1, D2, D3, D4, D5, D6⟩ := DL_facts n p
  have hDw : 2 ^ DL n p ≤ 2 ^ (Zi + 12 + DL n p) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hZw : 2 ^ (Zi + 12) ≤ 2 ^ (Zi + 12 + DL n p) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hZ2 : 2 ≤ ZG n p := by have := ZG_ge n p; omega
  have hlen1 : [e].length ≤ 60 := by simp
  have hw1 : wfL 1 PrmC.caM [e] = true := by simp [wfL, hw]
  have hm1 : mxL PrmC.caM [e] ≤ 50000 := by simp [mxL]; omega
  have hops1 : opsL [e] ≤ 1000 := by simp [AE.opsL]; omega
  have H := lvRunP_ht b (Zi + 12) n p .skip 0 [e] (.ins (.mov (.idx A (b + 105)) (.reg (b + 120))))
    (5 * (Zi + 12 + DL n p + DL n p + 1))
    (fun t => (∀ j < b, t.reg j = s.reg j) ∧ t.arr = s.arr ∧ t.out = s.out) (TabInv e A b n p s) s
    (by omega) hbZ hlen1 hw1 hm1 hops1 h0 h1
    (W1gc.HT.mono W1gc.HT.skip (fun t ht => ht) (fun t ⟨⟨k1, k2, k3⟩, a0, a1, a2, a3, a4, a5⟩ =>
      ⟨⟨a0, a1, a2, a3, a4, a5⟩, k1, k2, k3⟩) le_rfl)
    (fun t t' ⟨k1, k2, k3⟩ hr ha ho => ⟨fun j hj => by rw [hr j (Or.inl (by omega)), k1 j hj],
      by rw [ho, k3], fun B _ => by rw [ha, k2], fun i => by
        rw [ha, k2, hz i, ite_eq_right (by omega)]⟩)
    (fun k t t' ⟨k1, k2, k3, k4⟩ hr ha ho => ⟨fun j hj => by rw [hr j (Or.inl (by omega)), k1 j hj],
      by rw [ho, k2], fun B hB => by rw [ha, k3 B hB], fun i => by rw [ha, k4 i]⟩)
    (fun k hk t ⟨k1, k2, k3, k4⟩ h5 _ hv => by
      have hj : Prm.J n - 1 - k < Prm.J n := by omega
      have hval : t.reg (b + 120) = ((e.eval (PrmC.aMr n p (Prm.J n - 1 - k)) : ℕ) : ℤ) := by
        have := hv 0 (by simp); simpa using this
      have hlt : e.eval (PrmC.aMr n p (Prm.J n - 1 - k)) < 2 ^ DL n p :=
        lt_of_lt_of_le (lt_of_Lt hZ2 e (ltLv hw hm n p _ hj.le)) D5
      obtain ⟨w1, wc⟩ := _root_.LinearQuerySynthesis.IBC.W12m.wrA_spec A (b + 105) (b + 120) (Zi + 12 + DL n p) (DL n p) (by omega) (by omega)
        (by omega) t (Prm.J n - 1 - k) h5 (by omega) (by rw [hval]; simpa using hlt)
      rw [w1]
      refine ⟨⟨fun j hj => by rw [_root_.LinearQuerySynthesis.IBC.B1a.reg_setArr, k1 j hj], by rw [_root_.LinearQuerySynthesis.IBC.B1a.out_setArr, k2],
        fun B hB => by rw [_root_.LinearQuerySynthesis.IBC.B1a.arr_setArr_other _ _ _ hB, k3 B hB], fun i => ?_⟩, fun i _ => by rw [W1gc.setArr_reg],
        by omega⟩
      rw [_root_.LinearQuerySynthesis.IBC.W12m.setArr_arr_self, k4 i]
      by_cases hik : i = Prm.J n - 1 - k
      · rw [ite_eq_left hik, ite_eq_left (by omega), hval, hik]
      · rw [ite_eq_right hik]
        by_cases hin : Prm.J n - k ≤ i ∧ i < Prm.J n
        · rw [ite_eq_left hin, ite_eq_left (by omega)]
        · rw [ite_eq_right hin, ite_eq_right (by omega)])
  obtain ⟨⟨k1, k2, k3, k4⟩, hc⟩ := H s rfl
  beta_reduce
  rw [show tabP e A b = lvRunP b .skip [e] (.ins (.mov (.idx A (b + 105)) (.reg (b + 120)))) from rfl]
  refine ⟨⟨fun i => ?_, k1, fun B _ hB => k3 B hB, k2⟩, ?_⟩
  · rw [k4 i]
    by_cases hi : i < Prm.J n
    · rw [ite_eq_left ⟨by omega, hi⟩, ite_eq_left hi]
    · rw [ite_eq_right (by omega), ite_eq_right hi]
  · have b1 := base_le n p Zi [e] (by simp [AE.opsL]; omega)
    have b2 := lin_le n p Zi 5
    rw [loopCost_eq] at hc
    have e5 : (KN + 10 ^ 45 + 5 * 10 ^ 12) * BdG n p * cB Zi =
        (KN + 10 ^ 45) * BdG n p * cB Zi + (5 * 10 ^ 12) * BdG n p * cB Zi := by ring
    omega

end W12p

end IBC

end LinearQuerySynthesis

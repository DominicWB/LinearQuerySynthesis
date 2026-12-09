import LinearQuerySynthesis.Consistency.Generation.Camp.W12m.GenTA
import LinearQuerySynthesis.Consistency.Generation.Camp.W12m.Kit
import LinearQuerySynthesis.Consistency.Generation.Camp.W12m.TA2
import LinearQuerySynthesis.Consistency.Generation.Camp.W1gc.Cb12
import LinearQuerySynthesis.Consistency.Generation.Camp.W1gc.WTb4

set_option autoImplicit false

/-! Supporting definitions and lemmas (`triple_seq6_of`, `Pc`, `ScC_eq`, `genCb_of`). -/

namespace LinearQuerySynthesis

namespace IBC

namespace W1gc

open Exec Gen Refined W1jB W1ga

/-- Six programs in sequence meet a triple when their composed runs do (no unfolding of the programs). -/
theorem triple_seq6_of {pre : St → Prop} {P1 P2 P3 P4 P5 P6 : Prog} {post : St → St → Prop} {T : ℕ}
    (h : ∀ s, pre s →
      post s (P6.run (P5.run (P4.run (P3.run (P2.run (P1.run s).val).val).val).val).val).val ∧
        (P1.run s).cost + ((P2.run (P1.run s).val).cost + ((P3.run (P2.run (P1.run s).val).val).cost +
          ((P4.run (P3.run (P2.run (P1.run s).val).val).val).cost +
            ((P5.run (P4.run (P3.run (P2.run (P1.run s).val).val).val).val).cost +
              (P6.run (P5.run (P4.run (P3.run (P2.run (P1.run s).val).val).val).val).val).cost)))) ≤ T) :
    Triple pre (.seq P1 (.seq P2 (.seq P3 (.seq P4 (.seq P5 P6))))) post T := fun s hs => h s hs

/-- **The column generator.** -/
def Pc (PR : ℕ → ℕ → ℕ → Prog) (g b a : ℕ) : Prog :=
  .seq (wt1 b) (.seq (dimsP b a) (.seq (pass1 b a) (.seq (cgP PR g b)
    (.seq (.ins (.mov (.reg (b + 14)) (.reg (b + 3)))) (tabsW b a (itemsCb g))))))

theorem ScC_eq : ScC = 36552 := by decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
/-- **`GenCb` from the root-table writer.** -/
theorem genCb_of (hRT : RootTabW) : GenCb := by
  intro T hT g hg
  obtain ⟨PR, KR, hPR⟩ := rootTabW_body hRT
  refine ⟨fun b a => Pc PR g b a, KW 0 + KC KR, ?_⟩
  intro b a Zi hb ha _ hZ n p Uin _
  apply triple_seq6_of
  intro s ⟨h0, h1, _, hz⟩
  have hp := _root_.LinearQuerySynthesis.IBC.W12m.pow20 Zi
  set Y := Zi + 20 with hYdef
  set Z := ZT n p with hZdef
  have hZe : Z = 1048576 * (n + p + 1) + 2 := by rw [hZdef]; unfold ZT; simp only [pow_one]
  have hJn := Prm.J_le n
  have hY1 : b + 128 + scr rE < 2 ^ Y := by rw [scr_rE, hp]; omega
  have hYC : b + 128 + ScC < 2 ^ Y := by rw [ScC_eq, hp]; omega
  have hYC2 : b + 2 * g + 128 + ScC < 2 ^ Y := by rw [ScC_eq, hp]; omega
  have haY : a + 8 < 2 ^ Y := by rw [hp]; omega
  have hYwle : ∀ x, x < 2 ^ Y → x < 2 ^ (Y + Z) := fun x hx =>
    lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hZpow : Z < 2 ^ Z := Nat.lt_two_pow_self
  have hJY : Prm.J n + 2 < 2 ^ (Y + Z) :=
    lt_of_lt_of_le (lt_of_le_of_lt (show Prm.J n + 2 ≤ Z by omega) hZpow) (Nat.pow_le_pow_right (by norm_num) (by omega))
  -- phase 1: the atoms
  obtain ⟨⟨A1, lo1, ar1, ou1⟩, c1⟩ := wt1_spec b Y n p hb hY1 s h0 h1
  generalize hs1 : ((wt1 b).run s).val = s1 at A1 lo1 ar1 ou1
  have hA1 := A1.1
  have s1J : s1.reg (b + 3) = Prm.J n := by simpa [asT] using hA1 3 (by simp [asT])
  -- phase 2: the dimensions
  obtain ⟨d1, d2, d3, d4, c2⟩ := dims_spec b a (Y + Z) n (hYwle _ (by omega)) (hYwle _ (by omega)) hJY (by omega) s1
    (by rw [lo1 0 (by omega), h0]) s1J
  generalize hs2 : ((dimsP b a).run s1).val = s2 at d1 d2 d3 d4
  have A2 : AtomsAt s2 b (asT n p) (b + 6) Z := _root_.LinearQuerySynthesis.IBC.W12m.atoms_keep (asT_length n p) A1 (fun j hj => d3 j (Or.inl hj))
  -- phase 3: the level atoms
  obtain ⟨⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩, c3⟩ := pass1_spec b a Y n p hYC haY s2 A2 d1
  generalize hs3 : ((pass1 b a).run s2).val = s3 at p1 p2 p3 p4 p5 p6 p7 p8 p9 p10
  have A3 : AtomsAt s3 b (asT n p) (b + 6) Z := _root_.LinearQuerySynthesis.IBC.W12m.atoms_keep (asT_length n p) A2 (fun j hj => p9 j (by omega))
  -- the block arrays before the global phase
  have arr3 : ∀ A, A < a → s3.arr A = s.arr A := fun A hA => by
    rw [p8 A (Or.inl (by omega)), d2 A (by omega), ar1]
  -- phase 4: the global phase
  obtain ⟨⟨g1, g2, g3, g7, g6, g10, gk, g73, g32, g91, g92, g93, g94, gr, go⟩, c4⟩ :=
    cg_spec PR KR hPR g b Y n p hYC2 s3 A3 p2
      (fun A hA i => by
        rw [arr3 A (by omega)]
        exact hz A (by omega) (by omega) i)
  generalize hs4 : ((cgP PR g b).run s3).val = s4 at g1 g2 g3 g7 g6 g10 gk g73 g32 g91 g92 g93 g94 gr go
  -- phase 5: the level count
  have s4J : s4.reg (b + 3) = Prm.J n := by
    rw [gr _ (by omega) (by simp only [Wcg]; omega), p9 _ (by omega), d3 _ (Or.inl (by omega)), s1J]
  obtain ⟨e5, c5⟩ := _root_.LinearQuerySynthesis.IBC.W12m.movR_spec (b + 14) (b + 3) (Y + Z) Z (hYwle _ (by omega)) (hYwle _ (by omega)) s4
    (by rw [s4J]; exact natAbs_cast_lt (lt_of_le_of_lt (by omega) hZpow))
  set s5 := s4.setReg (b + 14) (s4.reg (b + 3)) with hs5
  -- phase 6: the tables
  have hkeep4 : ∀ j, j < b + 128 → ¬ Wcg b j → j ≠ b + 14 → s5.reg j = s3.reg j := fun j hj hW h14 => by
    rw [hs5, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ h14, gr j hj hW]
  have hLv : LvBase b a n p s5 := by
    refine ⟨fun i hi m hm1 hm7 => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun m hm1 hm2 => ?_⟩
    · rw [hs5, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, gk _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
      exact p1 i hi m hm1 hm7
    · rw [hkeep4 _ (by omega) (by simp only [Wcg]; omega) (by omega), p3]
    · rw [hkeep4 _ (by omega) (by simp only [Wcg]; omega) (by omega), p4]
    · rw [hkeep4 _ (by omega) (by simp only [Wcg]; omega) (by omega), p5]
    · rw [hkeep4 _ (by omega) (by simp only [Wcg]; omega) (by omega), p6]
    · rw [hs5, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), g32]
    · rw [hkeep4 _ (by omega) (by simp only [Wcg]; omega) (by omega), p7]
    · rw [hs5, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), g73]
    · rw [hs5, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega)]
      rcases (show m = 91 ∨ m = 92 ∨ m = 93 ∨ m = 94 by omega) with rfl | rfl | rfl | rfl
      · rw [g91]; rfl
      · rw [g92]; rfl
      · rw [g93]; rfl
      · rw [g94]; rfl
  have harr5 : ∀ A, A ≠ g → A ≠ g + 2 → A ≠ g + 3 → A ≠ g + 6 → A ≠ g + 7 → A ≠ g + 10 → A < a →
      s5.arr A = s.arr A := fun A a0 a2 a3 a6 a7 a10 hA => by
    rw [hs5, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, gk A a0 a2 a3 a6 a7 a10, arr3 A hA]
  have hok : ∀ it ∈ itemsCb g, TKok it.2 ∧ it.1 < 2 ^ Y ∧ (it.1 < a + 1 ∨ a + 7 < it.1) := fun it hit => by
    obtain ⟨idx, hidx, rfl⟩ := mem_items hit
    have hb := arrOf_bd g idx hidx
    exact ⟨kindOf_ok idx hidx, by omega, Or.inl (by omega)⟩
  have h0it : ∀ it ∈ itemsCb g, ∀ i, s5.arr it.1 i = 0 := fun it hit i => by
    obtain ⟨idx, hidx, rfl⟩ := mem_items hit
    have hb := arrOf_bd g idx hidx
    have hres : arrOf g idx ≠ g ∧ arrOf g idx ≠ g + 2 ∧ arrOf g idx ≠ g + 3 ∧ arrOf g idx ≠ g + 6 ∧
        arrOf g idx ≠ g + 7 ∧ arrOf g idx ≠ g + 10 := by
      unfold arrOf; split_ifs <;> omega
    rw [harr5 _ hres.1 hres.2.1 hres.2.2.1 hres.2.2.2.1 hres.2.2.2.2.1 hres.2.2.2.2.2 (by omega)]
    exact hz _ (by omega) (by omega) i
  obtain ⟨⟨t1, t2, t3, t4, t5⟩, c6⟩ := tabsW_spec b a Y n p hYC haY (itemsCb g) s5 hok (items_nodup g) h0it hLv
    (by rw [hs5, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same, s4J])
  generalize hs6 : ((tabsW b a (itemsCb g)).run s5).val = s6 at t1 t2 t3 t4 t5
  -- the arrays of the result
  have notIt : ∀ A, (∀ idx < 116, arrOf g idx ≠ A) → A ∉ (itemsCb g).map Prod.fst := fun A h hm => by
    obtain ⟨it, hit, he⟩ := List.mem_map.1 hm
    obtain ⟨idx, hidx, rfl⟩ := mem_items hit
    exact h idx hidx he
  have it_g : ∀ (d : ℕ), (d = 0 ∨ d = 2 ∨ d = 6 ∨ d = 10) → ∀ idx < 116, arrOf g idx ≠ g + d := fun d hd idx hi => by
    unfold arrOf; split_ifs <;> omega
  have hEnv : EnvAt s6 g T (WCT.envCb n p (RS.rCh n p)) := by
    refine envAt_cb n p g T hT s6 (fun i => ?_) (fun i => ?_) (fun i => ?_) (fun i => ?_) (fun A l u a0 a2 a6 a10 hA i => ?_)
      (fun idx hidx i => ?_)
    · rw [t3 g (notIt g (by simpa using it_g 0 (by omega))), hs5, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, g1]
    · rw [t3 _ (notIt _ (it_g 2 (by omega))), hs5, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, g2]
    · rw [t3 _ (notIt _ (it_g 6 (by omega))), hs5, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, g6]
    · rw [t3 _ (notIt _ (it_g 10 (by omega))), hs5, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, g10]
    · rw [t3 A (notIt A hA)]
      by_cases h3 : A = g + 3
      · subst h3; rw [hs5, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, g3]
      · by_cases h7 : A = g + 7
        · subst h7; rw [hs5, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, g7]
        · rw [harr5 A a0 a2 h3 a6 h7 a10 (by omega)]; exact hz A l (by omega) i
    · exact t2 _ (items_mem g idx hidx) i
  rw [e5, hs6]
  refine ⟨⟨hEnv, fun j hj => ?_, fun A hA hor => ?_, ?_⟩, ?_⟩
  · rw [t4 j (by unfold KeptB; omega), hs5, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), gr j (by omega) (by simp only [Wcg]; omega),
      p9 j (by omega), d3 j (Or.inl (by omega)), lo1 j hj]
  · have hni : ∀ idx < 116, arrOf g idx ≠ A := fun idx hi => by
      have := arrOf_bd g idx hi; omega
    rw [t3 A (notIt A hni), harr5 A (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
  · rw [t5, hs5, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_out, go, p10, d4, ou1]
  · -- the time
    have hc := cost_cb KR n p Zi
    have hw := cost_wt 0 n p Zi
    rw [← hYdef, ← hZdef] at hc
    rw [← hYdef] at hw
    have c6' : ((tabsW b a (itemsCb g)).run s5).cost ≤ 116 * cTab n p Y := c6
    rw [← hZdef] at c3
    rw [Nat.add_mul, Nat.add_mul]
    clear * - c1 c2 c3 c4 c5 c6' hc hw
    omega

end W1gc

end IBC

end LinearQuerySynthesis


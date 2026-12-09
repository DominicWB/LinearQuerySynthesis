import LinearQuerySynthesis.Consistency.SubcubicWriter.W5aa.RBTop

set_option autoImplicit false

/-! Supporting definitions and lemmas (`itF_hQ`, `chain_step`, `chain_run`, `chain_work`, `chain_fits`). -/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

namespace W5aa

open Exec Gen W5q RandomSubcubic.FrontTwin

theorem itF_hQ (b : ℕ) : ∀ k, itF (fun (_ : ℕ) x => hStepQ b x) 0 k (0, 2 ^ b) = hQ b k
  | 0 => rfl
  | k + 1 => by rw [itF_succ, itF_hQ b k]; rfl

section Chain

variable {b L K W : ℕ} {c : ℤ}

theorem chain_step (hL : L = b + 4) (k : ℕ) :
    ∀ i < k, ∀ (x : ℕ × ℕ) (m : Mem) (G : List ℤ), m.heap = G ++ (bitsOf L x.1 ++ bitsOf L x.2) → True →
      (fun (_ : ℕ) (x : ℕ × ℕ) => x.1 < 2 ^ b ∧ x.2 ≤ 2 ^ b) i x →
      ((hstepP.call 2 7 [.var 0, .var 3]).run ([(b : ℤ), (K : ℤ), (W : ℤ), (L : ℤ), c, (k : ℤ)] ++ [(i : ℤ)])
          m).buf = m.buf ∧
      (∃ G', ((hstepP.call 2 7 [.var 0, .var 3]).run
          ([(b : ℤ), (K : ℤ), (W : ℤ), (L : ℤ), c, (k : ℤ)] ++ [(i : ℤ)]) m).heap =
        G' ++ (bitsOf L (hStepQ b x).1 ++ bitsOf L (hStepQ b x).2)) ∧
      (hstepP.call 2 7 [.var 0, .var 3]).work ([(b : ℤ), (K : ℤ), (W : ℤ), (L : ℤ), c, (k : ℤ)] ++ [(i : ℤ)]) m ≤
        300 * (b + 3) * (b + 3) ∧
      (fun (_ : ℕ) (x : ℕ × ℕ) => x.1 < 2 ^ b ∧ x.2 ≤ 2 ^ b) (i + 1) (hStepQ b x) := by
  intro i _ x m G hm _ hx
  obtain ⟨C, S⟩ := x
  have hm' : m.heap = G ++ bitsOf L C ++ bitsOf L S := by rw [hm, List.append_assoc]
  simp only [List.cons_append, List.nil_append]
  rw [callR (d := 7) hstepP]; on_goal 2 => ws_tac
  rw [callW (d := 7) hstepP]; on_goal 2 => ws_tac
  args_tac
  obtain ⟨r1, ⟨G', r2⟩⟩ := hstep_run hL hx.1 hx.2 hm'
  refine ⟨r1, ⟨G', by rw [r2, List.append_assoc]⟩, hstep_work hL hx.1 hx.2 hm', hStepQ_fst_lt hx.1, ?_⟩
  exact (hStepQ_bd (b := b) hx.1.le hx.2).2.trans hx.2

theorem chain_run (hK : 2 ≤ K) (m : Mem) :
    (chainP.run [(b : ℤ), (K : ℤ), (W : ℤ), ((b + 4 : ℕ) : ℤ), c] m).buf =
      m.buf ++ encL (cbits W (Refined.PhaseC.rootRe b K) ++ cbits W (Refined.PhaseC.rootIm b K)) := by
  obtain ⟨L, hL⟩ : ∃ L, L = b + 4 := ⟨_, rfl⟩
  rw [← hL]
  have hbL : 2 ^ b < 2 ^ L := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have eK : (K : ℤ) - 2 = ((K - 2 : ℕ) : ℤ) := by omega
  simp only [chainP, LProg.run, ev_var, ev_lit, Op.app, List.getD_cons_succ, List.getD_cons_zero,
    List.cons_append, List.nil_append, eK]
  rw [callR (d := 5) tabP]; on_goal 2 => ws_tac
  rw [callR (d := 5) tabP]; on_goal 2 => ws_tac
  args_tac
  rw [(tab_zero_run L m).1]
  rw [(tab_runZ (a := 0) (s := L) (len := L) (l := []) (v0 := 0) (v1 := 0) (e := (b : ℤ)) Nat.cast_zero.symm rfl rfl
    (by simp) (heapAt_nil _)).1, tabL_pow le_rfl]
  try dsimp only
  obtain ⟨c1, ⟨G', c2⟩, -, -, c5⟩ := top_loop (env := [(b : ℤ), (K : ℤ), (W : ℤ), (L : ℤ), c, ((K - 2 : ℕ) : ℤ)])
    (body := hstepP.call 2 7 [.var 0, .var 3]) (K := K - 2) (w := 300 * (b + 3) * (b + 3)) (Q := fun _ => True)
    (enc := fun x => bitsOf L x.1 ++ bitsOf L x.2) (F := fun _ x => hStepQ b x)
    (P := fun _ x => x.1 < 2 ^ b ∧ x.2 ≤ 2 ^ b) (c := .var 5) (by simp) hmono_true
    (chain_step (K := K) (W := W) (c := c) hL (K - 2)) (m := ⟨m.buf, m.heap ++ bitsOf L 0 ++ bitsOf L (2 ^ b)⟩)
    (G := m.heap) (x := (0, 2 ^ b)) (by simp) trivial (by simp)
  rw [itF_hQ] at c2 c5
  simp only [LProg.run, ev_var, List.getD_cons_succ, List.getD_cons_zero, List.cons_append, List.nil_append] at c1 c2
  generalize iterM (fun i m' => (hstepP.call 2 7 [Atom.var 0, Atom.var 3]).run
    [(b : ℤ), (K : ℤ), (W : ℤ), (L : ℤ), c, ((K - 2 : ℕ) : ℤ), (i : ℤ)] m') 0 ((K - 2 : ℕ) : ℤ).toNat
    ⟨m.buf, m.heap ++ bitsOf L 0 ++ bitsOf L (2 ^ b)⟩ = mc at c1 c2 ⊢
  have hlc : mc.heap.length = G'.length + L + L := by rw [c2]; simp; omega
  have eC : ((mc.heap.length : ℕ) : ℤ) - ((L : ℤ) + (L : ℤ)) = ((G'.length : ℕ) : ℤ) := by omega
  have eS : ((mc.heap.length : ℕ) : ℤ) - (L : ℤ) = ((G'.length + L : ℕ) : ℤ) := by omega
  simp only [eC, eS]
  have hAC : HeapAt mc G'.length (bitsOf L (hQ b (K - 2)).1) := by
    have h := heapAt_mid (b := mc.buf) (H := G') (l := bitsOf L (hQ b (K - 2)).1) (t := bitsOf L (hQ b (K - 2)).2) rfl
    rw [List.append_assoc, ← c2] at h; exact h
  have hAS : HeapAt mc (G'.length + L) (bitsOf L (hQ b (K - 2)).2) := by
    have h := heapAt_top (b := mc.buf) (H := G' ++ bitsOf L (hQ b (K - 2)).1) (l := bitsOf L (hQ b (K - 2)).2)
      (a := G'.length + L) (by simp)
    rw [List.append_assoc, ← c2] at h; exact h
  rw [callR (d := 10) outbP]; on_goal 2 => ws_tac
  rw [callR (d := 10) outbP]; on_goal 2 => ws_tac
  args_tac
  have hxC : (hQ b (K - 2)).1 < 2 ^ L := by omega
  have hxS : (hQ b (K - 2)).2 < 2 ^ L := by omega
  rw [(outb_run hxS (TW5.heapAt_run hAS outbP _)).1, (outb_run hxC hAC).1, c1, rootRe_eq, rootIm_eq]
  have e1 : rreZ b K = ((hQ b (K - 2)).1 : ℤ) := by simp [rreZ, show K ≠ 0 by omega, show K ≠ 1 by omega]
  have e2 : rimZ b K = ((hQ b (K - 2)).2 : ℤ) := by simp [rimZ, show ¬ K < 2 by omega]
  rw [e1, e2]
  simp only [encL, List.map_append, List.append_assoc]

theorem chain_work (hK : 2 ≤ K) (m : Mem) :
    chainP.work [(b : ℤ), (K : ℤ), (W : ℤ), ((b + 4 : ℕ) : ℤ), c] m ≤
      119 + 26 * b + 18 * W + (K - 2) * (300 * (b + 3) * (b + 3) + 2) := by
  obtain ⟨L, hL⟩ : ∃ L, L = b + 4 := ⟨_, rfl⟩
  rw [← hL]
  have hbL : 2 ^ b < 2 ^ L := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have eK : (K : ℤ) - 2 = ((K - 2 : ℕ) : ℤ) := by omega
  simp only [chainP, LProg.work, ev_var, ev_lit, Op.app, List.getD_cons_succ, List.getD_cons_zero,
    List.cons_append, List.nil_append, eK]
  rw [callW (d := 5) tabP]; on_goal 2 => ws_tac
  rw [callW (d := 5) tabP]; on_goal 2 => ws_tac
  rw [callR (d := 5) tabP]; on_goal 2 => ws_tac
  rw [callR (d := 5) tabP]; on_goal 2 => ws_tac
  args_tac
  obtain ⟨W1, f1, w1⟩ := gen_le _ _ (tab_zero_run L m).2
  rw [f1, (tab_zero_run L m).1]
  obtain ⟨W2, f2, w2⟩ := gen_le _ _ (tab_runZ (a := 0) (s := L) (len := L) (l := []) (v0 := 0) (v1 := 0)
    (e := (b : ℤ)) (m := ⟨m.buf, m.heap ++ bitsOf L 0⟩) Nat.cast_zero.symm rfl rfl (by simp) (heapAt_nil _)).2
  rw [f2, (tab_runZ (a := 0) (s := L) (len := L) (l := []) (v0 := 0) (v1 := 0) (e := (b : ℤ)) Nat.cast_zero.symm rfl
    rfl (by simp) (heapAt_nil _)).1, tabL_pow le_rfl]
  try dsimp only
  obtain ⟨c1, ⟨G', c2⟩, -, c4, -⟩ := top_loop (env := [(b : ℤ), (K : ℤ), (W : ℤ), (L : ℤ), c, ((K - 2 : ℕ) : ℤ)])
    (body := hstepP.call 2 7 [.var 0, .var 3]) (K := K - 2) (w := 300 * (b + 3) * (b + 3)) (Q := fun _ => True)
    (enc := fun x => bitsOf L x.1 ++ bitsOf L x.2) (F := fun _ x => hStepQ b x)
    (P := fun _ x => x.1 < 2 ^ b ∧ x.2 ≤ 2 ^ b) (c := .var 5) (by simp) hmono_true
    (chain_step (K := K) (W := W) (c := c) hL (K - 2)) (m := ⟨m.buf, m.heap ++ bitsOf L 0 ++ bitsOf L (2 ^ b)⟩)
    (G := m.heap) (x := (0, 2 ^ b)) (by simp) trivial (by simp)
  rw [itF_hQ] at c2
  simp only [LProg.work, ev_var, List.getD_cons_succ, List.getD_cons_zero, List.cons_append,
    List.nil_append] at c4
  obtain ⟨W3, f3, w3⟩ := gen_le _ _ c4
  rw [f3]
  generalize (LProg.loop (.var 5) (hstepP.call 2 7 [.var 0, .var 3])).run
    [(b : ℤ), (K : ℤ), (W : ℤ), (L : ℤ), c, ((K - 2 : ℕ) : ℤ)]
    ⟨m.buf, m.heap ++ bitsOf L 0 ++ bitsOf L (2 ^ b)⟩ = mc at c1 c2 ⊢
  have hlc : mc.heap.length = G'.length + L + L := by rw [c2]; simp; omega
  have eC : ((mc.heap.length : ℕ) : ℤ) - ((L : ℤ) + (L : ℤ)) = ((G'.length : ℕ) : ℤ) := by omega
  have eS : ((mc.heap.length : ℕ) : ℤ) - (L : ℤ) = ((G'.length + L : ℕ) : ℤ) := by omega
  simp only [eC, eS]
  have hQl := hQ_lt b (K - 2)
  have hAC : HeapAt mc G'.length (bitsOf L (hQ b (K - 2)).1) := by
    have h := heapAt_mid (b := mc.buf) (H := G') (l := bitsOf L (hQ b (K - 2)).1) (t := bitsOf L (hQ b (K - 2)).2) rfl
    rw [List.append_assoc, ← c2] at h; exact h
  have hAS : HeapAt mc (G'.length + L) (bitsOf L (hQ b (K - 2)).2) := by
    have h := heapAt_top (b := mc.buf) (H := G' ++ bitsOf L (hQ b (K - 2)).1) (l := bitsOf L (hQ b (K - 2)).2)
      (a := G'.length + L) (by simp)
    rw [List.append_assoc, ← c2] at h; exact h
  have hxC : (hQ b (K - 2)).1 < 2 ^ L := by omega
  have hxS : (hQ b (K - 2)).2 < 2 ^ L := by omega
  rw [callW (d := 10) outbP]; on_goal 2 => ws_tac
  rw [callW (d := 10) outbP]; on_goal 2 => ws_tac
  rw [callR (d := 10) outbP]; on_goal 2 => ws_tac
  args_tac
  obtain ⟨W4, f4, w4⟩ := gen_le _ _ (outb_run (W := W) hxC hAC).2
  obtain ⟨W5, f5, w5⟩ := gen_le _ _ (outb_run (W := W) hxS (TW5.heapAt_run hAS outbP
    [((G'.length : ℕ) : ℤ), (L : ℤ), (W : ℤ)])).2
  rw [f5, f4]
  clear * - w1 w2 w3 w4 w5 hL
  subst hL
  simp only [← Nat.add_assoc, Nat.reduceAdd]
  omega

theorem chain_fits {Z : ℕ} (hK : 2 ≤ K) {m : Mem} (hZ4 : 4 ≤ 2 ^ Z)
    (hroom : m.heap.length + (119 + 26 * b + 18 * W + (K - 2) * (300 * (b + 3) * (b + 3) + 2)) < 2 ^ Z)
    (hbuf : m.buf.length + (119 + 26 * b + 18 * W + (K - 2) * (300 * (b + 3) * (b + 3) + 2)) < 2 ^ Z) :
    chainP.Fits Z [(b : ℤ), (K : ℤ), (W : ℤ), ((b + 4 : ℕ) : ℤ), c] m := by
  obtain ⟨L, hL⟩ : ∃ L, L = b + 4 := ⟨_, rfl⟩
  rw [← hL]
  have hbL : 2 ^ b < 2 ^ L := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have eK : (K : ℤ) - 2 = ((K - 2 : ℕ) : ℤ) := by omega
  simp only [chainP, LProg.Fits, ev_var, ev_lit, Op.app, List.getD_cons_succ, List.getD_cons_zero,
    List.cons_append, List.nil_append, eK]
  rw [callF (d := 5) tabP]; on_goal 2 => ws_tac
  rw [callF (d := 5) tabP]; on_goal 2 => ws_tac
  rw [callR (d := 5) tabP]; on_goal 2 => ws_tac
  rw [callR (d := 5) tabP]; on_goal 2 => ws_tac
  args_tac
  rw [(tab_zero_run L m).1]
  rw [(tab_runZ (a := 0) (s := L) (len := L) (l := []) (v0 := 0) (v1 := 0) (e := (b : ℤ)) Nat.cast_zero.symm rfl
    rfl (by simp) (heapAt_nil _)).1, tabL_pow le_rfl]
  try dsimp only
  have hstep := chain_step (K := K) (W := W) (c := c) hL (K - 2)
  obtain ⟨c1, ⟨G', c2⟩, -, c4, -⟩ := top_loop (env := [(b : ℤ), (K : ℤ), (W : ℤ), (L : ℤ), c, ((K - 2 : ℕ) : ℤ)])
    (body := hstepP.call 2 7 [.var 0, .var 3]) (K := K - 2) (w := 300 * (b + 3) * (b + 3)) (Q := fun _ => True)
    (enc := fun x => bitsOf L x.1 ++ bitsOf L x.2) (F := fun _ x => hStepQ b x)
    (P := fun _ x => x.1 < 2 ^ b ∧ x.2 ≤ 2 ^ b) (c := .var 5) (by simp) hmono_true hstep
    (m := ⟨m.buf, m.heap ++ bitsOf L 0 ++ bitsOf L (2 ^ b)⟩) (G := m.heap) (x := (0, 2 ^ b)) (by simp) trivial
    (by simp)
  have hf := top_loop_fits (env := [(b : ℤ), (K : ℤ), (W : ℤ), (L : ℤ), c, ((K - 2 : ℕ) : ℤ)]) (Z := Z)
    (body := hstepP.call 2 7 [.var 0, .var 3]) (K := K - 2) (w := 300 * (b + 3) * (b + 3)) (Q := fun _ => True)
    (enc := fun x => bitsOf L x.1 ++ bitsOf L x.2) (F := fun _ x => hStepQ b x)
    (P := fun _ x => x.1 < 2 ^ b ∧ x.2 ≤ 2 ^ b) (c := .var 5) (by simp) hmono_true hstep
    (fun i _ x m' G hm _ hx h1 h2 => by
      obtain ⟨C, S⟩ := x
      have hm' : m'.heap = G ++ bitsOf L C ++ bitsOf L S := by rw [hm, List.append_assoc]
      simp only [List.cons_append, List.nil_append]
      rw [callF (d := 7) hstepP]; on_goal 2 => ws_tac
      args_tac
      exact hstep_fits hL hx.1 hx.2 hm' hZ4 h1 h2)
    (m := ⟨m.buf, m.heap ++ bitsOf L 0 ++ bitsOf L (2 ^ b)⟩) (G := m.heap) (x := (0, 2 ^ b)) (by simp) trivial
    (by simp) (by simp; subst hL; omega) (by simp; subst hL; omega)
  have hlw := run_hlen_work (LProg.loop (.var 5) (hstepP.call 2 7 [.var 0, .var 3]))
    [(b : ℤ), (K : ℤ), (W : ℤ), (L : ℤ), c, ((K - 2 : ℕ) : ℤ)] ⟨m.buf, m.heap ++ bitsOf L 0 ++ bitsOf L (2 ^ b)⟩
  rw [itF_hQ] at c2
  simp only [LProg.Fits, ev_var, List.getD_cons_succ, List.getD_cons_zero, List.cons_append,
    List.nil_append] at hf
  have hlw' : ((LProg.loop (.var 5) (hstepP.call 2 7 [.var 0, .var 3])).run
      [(b : ℤ), (K : ℤ), (W : ℤ), (L : ℤ), c, ((K - 2 : ℕ) : ℤ)]
      ⟨m.buf, m.heap ++ bitsOf L 0 ++ bitsOf L (2 ^ b)⟩).heap.length ≤
      (m.heap ++ bitsOf L 0 ++ bitsOf L (2 ^ b)).length + (2 + (K - 2) * (300 * (b + 3) * (b + 3) + 2)) :=
    hlw.trans (Nat.add_le_add_left c4 _)
  clear hlw c4
  generalize (LProg.loop (.var 5) (hstepP.call 2 7 [.var 0, .var 3])).run
    [(b : ℤ), (K : ℤ), (W : ℤ), (L : ℤ), c, ((K - 2 : ℕ) : ℤ)]
    ⟨m.buf, m.heap ++ bitsOf L 0 ++ bitsOf L (2 ^ b)⟩ = mc at c1 c2 hlw' ⊢
  have hlc : mc.heap.length = G'.length + L + L := by rw [c2]; simp; omega
  have eC : ((mc.heap.length : ℕ) : ℤ) - ((L : ℤ) + (L : ℤ)) = ((G'.length : ℕ) : ℤ) := by omega
  have eS : ((mc.heap.length : ℕ) : ℤ) - (L : ℤ) = ((G'.length + L : ℕ) : ℤ) := by omega
  simp only [eC, eS]
  have hQl := hQ_lt b (K - 2)
  have hAC : HeapAt mc G'.length (bitsOf L (hQ b (K - 2)).1) := by
    have h := heapAt_mid (b := mc.buf) (H := G') (l := bitsOf L (hQ b (K - 2)).1) (t := bitsOf L (hQ b (K - 2)).2) rfl
    rw [List.append_assoc, ← c2] at h; exact h
  have hAS : HeapAt mc (G'.length + L) (bitsOf L (hQ b (K - 2)).2) := by
    have h := heapAt_top (b := mc.buf) (H := G' ++ bitsOf L (hQ b (K - 2)).1) (l := bitsOf L (hQ b (K - 2)).2)
      (a := G'.length + L) (by simp)
    rw [List.append_assoc, ← c2] at h; exact h
  have hxC : (hQ b (K - 2)).1 < 2 ^ L := by omega
  have hxS : (hQ b (K - 2)).2 < 2 ^ L := by omega
  rw [callF (d := 10) outbP]; on_goal 2 => ws_tac
  rw [callF (d := 10) outbP]; on_goal 2 => ws_tac
  rw [callR (d := 10) outbP]; on_goal 2 => ws_tac
  args_tac
  have o1 := outb_run (W := W) hxC hAC
  have hb1 := run_hlen_work outbP [((G'.length : ℕ) : ℤ), (L : ℤ), (W : ℤ)] mc
  have q1 : mc.buf = m.buf := c1
  have hl0 : (m.heap ++ bitsOf L 0 ++ bitsOf L (2 ^ b)).length = m.heap.length + L + L := by simp; omega
  rw [hl0] at hlw'
  have hKf : K - 2 ≤ (K - 2) * (300 * (b + 3) * (b + 3) + 2) := Nat.le_mul_of_pos_right _ (by positivity)
  subst hL
  refine ⟨tab_zero_fits _ m hZ4 (by omega), tab_fitsZ (a := 0) (s := b + 4) (len := b + 4) (l := []) (v0 := 0) (v1 := 0)
    (e := (b : ℤ)) Nat.cast_zero.symm rfl rfl (by simp) (heapAt_nil _) bits_nil (by norm_num) (by norm_num) hZ4
    (by simp; omega), by omega, hf, by omega, by omega, by omega,
    outb_fits hxC hAC hZ4 (by rw [q1]; omega) (by omega), outb_fits hxS (TW5.heapAt_run hAS outbP _) hZ4
      (by rw [o1.1, q1]; simp [encL, cbits]; omega) (by omega)⟩

end Chain

end W5aa

end LP

end IBC

end LinearQuerySynthesis

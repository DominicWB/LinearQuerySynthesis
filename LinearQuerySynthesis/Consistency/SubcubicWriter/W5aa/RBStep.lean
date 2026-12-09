import LinearQuerySynthesis.Consistency.SubcubicWriter.W5aa.RBRest

set_option autoImplicit false

/-!
On the state `C ++ S` (`L = b + 4` bits each, `C < 2^b`, `S ≤ 2^b`) at the top of the heap, `hstepP`
leaves `hStepQ b (C, S)` at the top (`hstep_run`), with work `300 (b + 3)^2` (`hstep_work`).
-/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

namespace W5aa

open Exec Gen W5q

theorem tabL_copy {L' x len : ℕ} (hx : x < 2 ^ L') : tabL (bitsOf L' x) 0 0 0 (-1) len = bitsOf len x := by
  rw [tabL_shift (low := 0) hx (by simp) (fun j hj => by omega)]; simp

theorem tabL_zero_shift {L' x s len : ℕ} (hx : x < 2 ^ L') :
    tabL (bitsOf L' x) s 0 0 (-1) len = bitsOf len (2 ^ s * x) := by
  rw [tabL_shift (low := 0) hx (by positivity) (fun j hj => by split_ifs <;> simp)]; simp

theorem restore_specZ {L s aSrc M f aDv n V dv : ℕ} {S F A0 : ℤ} (hS : S = (s : ℤ)) (hF : F = (f : ℤ))
    (hA0 : A0 = (aDv : ℤ)) (hs : s = 1 ∨ s = 2) (hf : f = 0 ∨ f = 1) (hn : s * M ≤ n) (hV : V < 2 ^ n)
    (hdv : dv < 2 ^ L) {m : Mem} (hSrc : HeapAt m aSrc (bitsOf n V)) (hDv : f = 0 → HeapAt m aDv (bitsOf L dv)) :
    (restoreP.run [(L : ℤ), S, (aSrc : ℤ), (M : ℤ), F, A0] m).buf = m.buf ∧
    (∃ G', (restoreP.run [(L : ℤ), S, (aSrc : ℤ), (M : ℤ), F, A0] m).heap =
      G' ++ encRY L (itF (rstep L s M V f dv) 0 M (0, 0))) ∧
    restoreP.work [(L : ℤ), S, (aSrc : ℤ), (M : ℤ), F, A0] m ≤ 6 + 26 * L + M * (72 * L + 42) := by
  subst hS hF hA0; exact restore_spec hs hf hn hV hdv hSrc hDv

theorem restore_fitsZ {Z L s aSrc M f aDv n V dv : ℕ} {S F A0 : ℤ} (hS : S = (s : ℤ)) (hF : F = (f : ℤ))
    (hA0 : A0 = (aDv : ℤ)) (hs : s = 1 ∨ s = 2) (hf : f = 0 ∨ f = 1) (hn : s * M ≤ n) (hV : V < 2 ^ n)
    (hdv : dv < 2 ^ L) {m : Mem} (hSrc : HeapAt m aSrc (bitsOf n V)) (hDv : f = 0 → HeapAt m aDv (bitsOf L dv))
    (hZ4 : 4 ≤ 2 ^ Z) (hMZ : M < 2 ^ Z) (hroom : m.heap.length + (6 + 26 * L + M * (72 * L + 42)) < 2 ^ Z)
    (hbuf : m.buf.length + M * (72 * L + 42) < 2 ^ Z) :
    restoreP.Fits Z [(L : ℤ), S, (aSrc : ℤ), (M : ℤ), F, A0] m := by
  subst hS hF hA0; exact restore_fits hs hf hn hV hdv hSrc hDv hZ4 hMZ hroom hbuf

/-! ### The numbers of one step -/

theorem sqrt_res {b C : ℕ} (hC : C < 2 ^ b) :
    (itF (rstep (b + 4) 2 (b + 1) (radN b C) 1 0) 0 (b + 1) (0, 0)).2 = Nat.sqrt (radN b C) := by
  have hR := radN_lt hC
  have hsq := sqrt_radN_lt hC
  have h1 : radN b C < 2 ^ (2 * (b + 1)) := by
    have : 2 ^ b * 2 ^ b ≤ 2 ^ (2 * (b + 1)) := by
      rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have h2 : 8 * Nat.sqrt (radN b C) + 3 < 2 ^ (b + 4) := by
    have : 2 ^ (b + 4) = 16 * 2 ^ b := by rw [pow_add]; norm_num; ring
    omega
  rw [sqrt_chain h1 h2 0 (b + 1) le_rfl]
  simp

theorem div_res {b C S : ℕ} (hb : 1 ≤ b) (hC : C < 2 ^ b) (hS : S ≤ 2 ^ b) :
    (itF (rstep (b + 4) 1 (b + (b + 4)) (2 ^ b * S) 0 (2 * Nat.sqrt (radN b C))) 0 (b + (b + 4)) (0, 0)).2 =
      S * 2 ^ b / (Nat.sqrt (radN b C) * 2) := by
  have hsq := sqrt_radN_lt hC
  have hlo := two_pow_le_sqrt (C := C) hb
  have hP := Nat.two_pow_pos b
  have hA : 2 ^ b * S < 2 ^ (b + (b + 4)) := by
    have : 2 ^ (b + (b + 4)) = 2 ^ b * (16 * 2 ^ b) := by rw [pow_add, pow_add]; norm_num; ring
    rw [this]; exact Nat.mul_lt_mul_of_pos_left (by omega) hP
  have hDL : 2 * (2 * Nat.sqrt (radN b C)) ≤ 2 ^ (b + 4) := by
    have : 2 ^ (b + 4) = 16 * 2 ^ b := by rw [pow_add]; norm_num; ring
    omega
  have hq : 2 ^ b * S / (2 * Nat.sqrt (radN b C)) < 2 ^ (b + 4) := by
    have h1 : 2 ^ b * S / (2 * Nat.sqrt (radN b C)) ≤ 2 ^ b * S / 2 ^ b := Nat.div_le_div_left hlo hP
    rw [Nat.mul_div_cancel_left _ hP] at h1
    have : 2 ^ (b + 4) = 16 * 2 ^ b := by rw [pow_add]; norm_num; ring
    omega
  rw [div_chain hA (by omega) hDL hq (b + (b + 4)) le_rfl]
  simp only [Nat.sub_self, pow_zero, Nat.div_one]
  rw [Nat.mul_comm (2 ^ b) S, Nat.mul_comm 2]

theorem hStepQ_zero_snd {C S : ℕ} (hC : C < 2 ^ 0) : (hStepQ 0 (C, S)).2 = 0 := by
  have : C = 0 := by simpa using hC
  subst this
  simp [hStepQ]

theorem itF_rstep_lt (L s M V f dv : ℕ) : ∀ (k i : ℕ) (x : ℕ × ℕ), x.1 < 2 ^ L → x.2 < 2 ^ L →
    (itF (rstep L s M V f dv) i k x).1 < 2 ^ L ∧ (itF (rstep L s M V f dv) i k x).2 < 2 ^ L
  | 0, _, _, h1, h2 => ⟨h1, h2⟩
  | k + 1, i, x, _, _ => by
    have := rstep_lt L s M V f dv i x
    exact itF_rstep_lt L s M V f dv k (i + 1) _ this.1 this.2

/-! ### The run of one step -/

section HStep

variable {b L C S : ℕ} {G : List ℤ} {m : Mem}

theorem hstep_run (hL : L = b + 4) (hC : C < 2 ^ b) (hS : S ≤ 2 ^ b)
    (hm : m.heap = G ++ bitsOf L C ++ bitsOf L S) :
    (hstepP.run [(b : ℤ), (L : ℤ)] m).buf = m.buf ∧
    ∃ G', (hstepP.run [(b : ℤ), (L : ℤ)] m).heap =
      G' ++ bitsOf L (hStepQ b (C, S)).1 ++ bitsOf L (hStepQ b (C, S)).2 := by
  have hlen : m.heap.length = G.length + L + L := by rw [hm]; simp; omega
  have hbL : 2 ^ b < 2 ^ L := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hCL : C < 2 ^ L := by omega
  have hSL : S < 2 ^ L := by omega
  have hEL : 2 ^ b + C < 2 ^ L := by
    have : 2 ^ (b + 1) ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [pow_succ] at this; omega
  have hC0 : HeapAt m G.length (bitsOf L C) := by
    have h := heapAt_mid (b := m.buf) (H := G) (l := bitsOf L C) (t := bitsOf L S) rfl
    rw [← hm] at h; exact h
  have hS0 : HeapAt m (G.length + L) (bitsOf L S) := by
    have h := heapAt_top (b := m.buf) (H := G ++ bitsOf L C) (l := bitsOf L S) (a := G.length + L) (by simp)
    rw [← hm] at h; exact h
  have e3 : ((m.heap.length : ℕ) : ℤ) - ((L : ℤ) + (L : ℤ)) = ((G.length : ℕ) : ℤ) := by omega
  have e4 : ((m.heap.length : ℕ) : ℤ) - (L : ℤ) = ((G.length + L : ℕ) : ℤ) := by omega
  have e6 : (b : ℤ) + (L : ℤ) = ((b + L : ℕ) : ℤ) := by push_cast; ring
  have e7 : ((m.heap.length : ℕ) : ℤ) + (L : ℤ) = ((m.heap.length + L : ℕ) : ℤ) := by push_cast; ring
  have e8 : ((m.heap.length + L : ℕ) : ℤ) + 1 = ((m.heap.length + L + 1 : ℕ) : ℤ) := by push_cast; ring
  have e9 : (b : ℤ) + 1 = ((b + 1 : ℕ) : ℤ) := by push_cast; ring
  have e16 : (if (b : ℤ) = 0 then (1 : ℤ) else 0) * (L : ℤ) = ((if b = 0 then L else 0 : ℕ) : ℤ) := by
    by_cases hb : b = 0
    · subst hb; simp
    · simp [hb]
  simp only [hstepP, LProg.run, ev_var, ev_lit, Op.app, List.getD_cons_succ, List.getD_cons_zero,
    List.cons_append, List.nil_append, e3, e4, e6, e7, e8, e9, e16]
  -- E = 2^b + C
  rw [callR (d := 6) tabP]; on_goal 2 => ws_tac
  args_tac
  rw [(tab_runZ (a := G.length) (s := 0) (len := L) rfl Nat.cast_zero.symm rfl (by simp) hC0).1,
    tabL_setb hC hCL]
  -- N2 = 2^b (2^b + C)
  rw [callR (d := 7) tabP]; on_goal 2 => ws_tac
  args_tac
  rw [(tab_run (a := m.heap.length) (s := b) (len := b + L) (l := bitsOf L (2 ^ b + C)) (by simp)
    (heapAt_top rfl)).1, tabL_zero_shift hEL]
  try dsimp only
  -- the square root
  have hN : HeapAt ⟨m.buf, m.heap ++ bitsOf L (2 ^ b + C) ++ bitsOf (b + L) (2 ^ b * (2 ^ b + C))⟩
      (m.heap.length + L + 1) (bitsOf (b + L - 1) (radN b C)) := by
    have e := bitsOf_succ (b + L - 1) (2 ^ b * (2 ^ b + C))
    rw [show b + L - 1 + 1 = b + L by omega] at e
    have hr : 2 ^ b * (2 ^ b + C) / 2 = radN b C := by rw [radN, Nat.mul_comm]
    rw [hr] at e
    have h : HeapAt ⟨m.buf, m.heap ++ bitsOf L (2 ^ b + C) ++
        ([(((2 ^ b * (2 ^ b + C)).testBit 0).toNat : ℤ)] ++ bitsOf (b + L - 1) (radN b C))⟩
        (m.heap.length + L) ([(((2 ^ b * (2 ^ b + C)).testBit 0).toNat : ℤ)] ++ bitsOf (b + L - 1) (radN b C)) :=
      heapAt_top (by simp)
    have h2 := TW5.heapAt_drop h
    rw [List.singleton_append, ← e] at h2
    simpa using h2
  have hVn : radN b C < 2 ^ (b + L - 1) := by
    have h1 := radN_lt hC
    have : 2 ^ b * 2 ^ b ≤ 2 ^ (b + L - 1) := by
      rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  rw [callR (d := 10) restoreP]; on_goal 2 => ws_tac
  args_tac
  obtain ⟨q1, ⟨G1, q2⟩, -⟩ := restore_specZ (L := L) (s := 2) (f := 1) (aDv := 0) (aSrc := m.heap.length + L + 1)
    (M := b + 1) (n := b + L - 1) (V := radN b C) (dv := 0) (S := 2) (F := 1) (A0 := 0)
    (m := ⟨m.buf, m.heap ++ bitsOf L (2 ^ b + C) ++ bitsOf (b + L) (2 ^ b * (2 ^ b + C))⟩)
    (by norm_num) (by norm_num) (by norm_num) (Or.inr rfl) (Or.inr rfl) (by omega) hVn (Nat.two_pow_pos L) hN
    (fun h => absurd h (by norm_num))
  have hS1 := TW5.heapAt_run (heapAt_ext (b' := m.buf) (t := bitsOf (b + L) (2 ^ b * (2 ^ b + C)))
    (heapAt_ext (b' := m.buf) (t := bitsOf L (2 ^ b + C)) hS0)) restoreP
    [(L : ℤ), 2, ((m.heap.length + L + 1 : ℕ) : ℤ), ((b + 1 : ℕ) : ℤ), 1, 0]
  generalize restoreP.run [(L : ℤ), 2, ((m.heap.length + L + 1 : ℕ) : ℤ), ((b + 1 : ℕ) : ℤ), 1, 0]
    ⟨m.buf, m.heap ++ bitsOf L (2 ^ b + C) ++ bitsOf (b + L) (2 ^ b * (2 ^ b + C))⟩ = m1 at q1 q2 hS1 ⊢
  have hsq : (itF (rstep L 2 (b + 1) (radN b C) 1 0) 0 (b + 1) (0, 0)).2 = Nat.sqrt (radN b C) := by
    subst hL; exact sqrt_res hC
  rw [encRY, hsq] at q2
  have hCs := sqrt_radN_lt hC
  have hCsL : Nat.sqrt (radN b C) < 2 ^ L := by omega
  have hm1 : m1.heap.length = G1.length + L + L := by rw [q2]; simp; omega
  have hC1 : HeapAt m1 (m1.heap.length - L) (bitsOf L (Nat.sqrt (radN b C))) := by
    have h := heapAt_top (b := m1.buf) (H := G1 ++ bitsOf L (itF (rstep L 2 (b + 1) (radN b C) 1 0) 0 (b + 1) (0, 0)).1)
      (l := bitsOf L (Nat.sqrt (radN b C))) (a := m1.heap.length - L) (by simp; omega)
    rw [List.append_assoc, ← q2] at h; exact h
  have e11 : ((m1.heap.length : ℕ) : ℤ) - (L : ℤ) = ((m1.heap.length - L : ℕ) : ℤ) := by omega
  have e12 : ((m1.heap.length : ℕ) : ℤ) + (L : ℤ) = ((m1.heap.length + L : ℕ) : ℤ) := by push_cast; ring
  simp only [e11, e12]
  -- the divisor 2 C' and the dividend 2^b S
  rw [callR (d := 12) tabP]; on_goal 2 => ws_tac
  rw [callR (d := 12) tabP]; on_goal 2 => ws_tac
  args_tac
  rw [(tab_runZ (a := m1.heap.length - L) (s := 1) (len := L) rfl Nat.cast_one.symm rfl (by simp) hC1).1,
    tabL_zero_shift hCsL]
  rw [(tab_run (a := G.length + L) (s := b) (len := b + L) (l := bitsOf L S) (by simp) (heapAt_ext hS1)).1,
    tabL_zero_shift hSL]
  try dsimp only
  have hdvL : 2 ^ 1 * Nat.sqrt (radN b C) < 2 ^ L := by
    have : 2 ^ (b + 1) ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [pow_succ] at this; omega
  have hAn : 2 ^ b * S < 2 ^ (b + L) := by
    rw [pow_add]; exact Nat.mul_lt_mul_of_pos_left hSL (Nat.two_pow_pos b)
  rw [callR (d := 13) restoreP]; on_goal 2 => ws_tac
  args_tac
  obtain ⟨q3, ⟨G2, q4⟩, -⟩ := restore_specZ (L := L) (s := 1) (f := 0) (aDv := m1.heap.length)
    (aSrc := m1.heap.length + L) (M := b + L) (n := b + L) (V := 2 ^ b * S) (dv := 2 ^ 1 * Nat.sqrt (radN b C))
    (S := 1) (F := 0) (A0 := (m1.heap.length : ℤ))
    (m := ⟨m1.buf, m1.heap ++ bitsOf L (2 ^ 1 * Nat.sqrt (radN b C)) ++ bitsOf (b + L) (2 ^ b * S)⟩)
    Nat.cast_one.symm Nat.cast_zero.symm rfl (Or.inl rfl) (Or.inl rfl) (by omega) hAn hdvL
    (heapAt_top (by simp)) (fun _ => heapAt_mid rfl)
  have hC2 := TW5.heapAt_run (heapAt_ext (b' := m1.buf) (t := bitsOf (b + L) (2 ^ b * S))
    (heapAt_ext (b' := m1.buf) (t := bitsOf L (2 ^ 1 * Nat.sqrt (radN b C))) hC1)) restoreP
    [(L : ℤ), 1, ((m1.heap.length + L : ℕ) : ℤ), ((b + L : ℕ) : ℤ), 0, (m1.heap.length : ℤ)]
  generalize restoreP.run [(L : ℤ), 1, ((m1.heap.length + L : ℕ) : ℤ), ((b + L : ℕ) : ℤ), 0, (m1.heap.length : ℤ)]
    ⟨m1.buf, m1.heap ++ bitsOf L (2 ^ 1 * Nat.sqrt (radN b C)) ++ bitsOf (b + L) (2 ^ b * S)⟩ = m2 at q3 q4 hC2 ⊢
  rw [encRY] at q4
  set yr := (itF (rstep L 1 (b + L) (2 ^ b * S) 0 (2 ^ 1 * Nat.sqrt (radN b C))) 0 (b + L) (0, 0)) with hyr
  have hyrL := itF_rstep_lt L 1 (b + L) (2 ^ b * S) 0 (2 ^ 1 * Nat.sqrt (radN b C)) (b + L) 0 (0, 0)
    (Nat.two_pow_pos L) (Nat.two_pow_pos L)
  rw [← hyr] at hyrL
  have hm2 : m2.heap.length = G2.length + L + L := by rw [q4]; simp; omega
  have hY2 : HeapAt m2 (m2.heap.length - L) (bitsOf L yr.2) := by
    have h := heapAt_top (b := m2.buf) (H := G2 ++ bitsOf L yr.1) (l := bitsOf L yr.2) (a := m2.heap.length - L)
      (by simp; omega)
    rw [List.append_assoc, ← q4] at h; exact h
  have e14 : ((m2.heap.length : ℕ) : ℤ) - (L : ℤ) = ((m2.heap.length - L : ℕ) : ℤ) := by omega
  simp only [e14]
  -- the copies
  rw [callR (d := 17) tabP]; on_goal 2 => ws_tac
  rw [callR (d := 17) tabP]; on_goal 2 => ws_tac
  args_tac
  rw [(tab_runZ (a := m1.heap.length - L) (s := 0) (len := L) rfl Nat.cast_zero.symm rfl (by simp) hC2).1,
    tabL_copy hCsL]
  rw [(tab_run (a := m2.heap.length - L) (s := if b = 0 then L else 0) (len := L) (l := bitsOf L yr.2)
    (by split_ifs <;> simp) (heapAt_ext hY2)).1]
  try dsimp only
  refine ⟨by rw [q3, q1], m2.heap, ?_⟩
  rw [hStepQ_eq]
  congr 1
  by_cases hb : b = 0
  · subst hb
    rw [ite_eq_left rfl, tabL_zeros le_rfl, ← hStepQ_eq, hStepQ_zero_snd hC]
  · rw [ite_eq_right hb, tabL_copy hyrL.2, hyr]
    have hd := div_res (C := C) (S := S) (by omega) hC hS
    subst hL
    rw [pow_one]
    exact congrArg (bitsOf (b + 4)) hd

theorem hstep_fits {Z : ℕ} (hL : L = b + 4) (hC : C < 2 ^ b) (hS : S ≤ 2 ^ b)
    (hm : m.heap = G ++ bitsOf L C ++ bitsOf L S) (hZ4 : 4 ≤ 2 ^ Z)
    (hroom : m.heap.length + 300 * (b + 3) * (b + 3) < 2 ^ Z) (hbuf : m.buf.length + 300 * (b + 3) * (b + 3) < 2 ^ Z) :
    hstepP.Fits Z [(b : ℤ), (L : ℤ)] m := by
  have p1 : (b + 1) * (72 * L + 42) = 72 * (b * L) + 42 * b + 72 * L + 42 := by ring
  have p2 : (b + L) * (72 * L + 42) = 72 * (b * L) + 42 * b + 72 * (L * L) + 42 * L := by ring
  have p3 : 300 * (b + 3) * (b + 3) = 300 * (b * b) + 1800 * b + 2700 := by ring
  have p4 : b * L = b * b + 4 * b := by subst hL; ring
  have p5 : L * L = b * b + 8 * b + 16 := by subst hL; ring
  have hlen : m.heap.length = G.length + L + L := by rw [hm]; simp; omega
  have hbL : 2 ^ b < 2 ^ L := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hCL : C < 2 ^ L := by omega
  have hSL : S < 2 ^ L := by omega
  have hEL : 2 ^ b + C < 2 ^ L := by
    have : 2 ^ (b + 1) ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [pow_succ] at this; omega
  have hC0 : HeapAt m G.length (bitsOf L C) := by
    have h := heapAt_mid (b := m.buf) (H := G) (l := bitsOf L C) (t := bitsOf L S) rfl
    rw [← hm] at h; exact h
  have hS0 : HeapAt m (G.length + L) (bitsOf L S) := by
    have h := heapAt_top (b := m.buf) (H := G ++ bitsOf L C) (l := bitsOf L S) (a := G.length + L) (by simp)
    rw [← hm] at h; exact h
  have e3 : ((m.heap.length : ℕ) : ℤ) - ((L : ℤ) + (L : ℤ)) = ((G.length : ℕ) : ℤ) := by omega
  have e4 : ((m.heap.length : ℕ) : ℤ) - (L : ℤ) = ((G.length + L : ℕ) : ℤ) := by omega
  have e6 : (b : ℤ) + (L : ℤ) = ((b + L : ℕ) : ℤ) := by push_cast; ring
  have e7 : ((m.heap.length : ℕ) : ℤ) + (L : ℤ) = ((m.heap.length + L : ℕ) : ℤ) := by push_cast; ring
  have e8 : ((m.heap.length + L : ℕ) : ℤ) + 1 = ((m.heap.length + L + 1 : ℕ) : ℤ) := by push_cast; ring
  have e9 : (b : ℤ) + 1 = ((b + 1 : ℕ) : ℤ) := by push_cast; ring
  have e16 : (if (b : ℤ) = 0 then (1 : ℤ) else 0) * (L : ℤ) = ((if b = 0 then L else 0 : ℕ) : ℤ) := by
    by_cases hb : b = 0
    · subst hb; simp
    · simp [hb]
  simp only [hstepP, LProg.Fits, ev_var, ev_lit, Op.app, List.getD_cons_succ, List.getD_cons_zero,
    List.cons_append, List.nil_append, e3, e4, e6, e7, e8, e9, e16]
  -- E = 2^b + C
  rw [callF (d := 6) tabP]; on_goal 2 => ws_tac
  rw [callR (d := 6) tabP]; on_goal 2 => ws_tac
  args_tac
  rw [(tab_runZ (a := G.length) (s := 0) (len := L) rfl Nat.cast_zero.symm rfl (by simp) hC0).1,
    tabL_setb hC hCL]
  -- N2 = 2^b (2^b + C)
  rw [callF (d := 7) tabP]; on_goal 2 => ws_tac
  rw [callR (d := 7) tabP]; on_goal 2 => ws_tac
  args_tac
  rw [(tab_run (a := m.heap.length) (s := b) (len := b + L) (l := bitsOf L (2 ^ b + C)) (by simp)
    (heapAt_top rfl)).1, tabL_zero_shift hEL]
  try dsimp only
  -- the square root
  have hN : HeapAt ⟨m.buf, m.heap ++ bitsOf L (2 ^ b + C) ++ bitsOf (b + L) (2 ^ b * (2 ^ b + C))⟩
      (m.heap.length + L + 1) (bitsOf (b + L - 1) (radN b C)) := by
    have e := bitsOf_succ (b + L - 1) (2 ^ b * (2 ^ b + C))
    rw [show b + L - 1 + 1 = b + L by omega] at e
    have hr : 2 ^ b * (2 ^ b + C) / 2 = radN b C := by rw [radN, Nat.mul_comm]
    rw [hr] at e
    have h : HeapAt ⟨m.buf, m.heap ++ bitsOf L (2 ^ b + C) ++
        ([(((2 ^ b * (2 ^ b + C)).testBit 0).toNat : ℤ)] ++ bitsOf (b + L - 1) (radN b C))⟩
        (m.heap.length + L) ([(((2 ^ b * (2 ^ b + C)).testBit 0).toNat : ℤ)] ++ bitsOf (b + L - 1) (radN b C)) :=
      heapAt_top (by simp)
    have h2 := TW5.heapAt_drop h
    rw [List.singleton_append, ← e] at h2
    simpa using h2
  have hVn : radN b C < 2 ^ (b + L - 1) := by
    have h1 := radN_lt hC
    have : 2 ^ b * 2 ^ b ≤ 2 ^ (b + L - 1) := by
      rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  rw [callF (d := 10) restoreP]; on_goal 2 => ws_tac
  rw [callR (d := 10) restoreP]; on_goal 2 => ws_tac
  args_tac
  obtain ⟨q1, ⟨G1, q2⟩, w3⟩ := restore_specZ (L := L) (s := 2) (f := 1) (aDv := 0) (aSrc := m.heap.length + L + 1)
    (M := b + 1) (n := b + L - 1) (V := radN b C) (dv := 0) (S := 2) (F := 1) (A0 := 0)
    (m := ⟨m.buf, m.heap ++ bitsOf L (2 ^ b + C) ++ bitsOf (b + L) (2 ^ b * (2 ^ b + C))⟩)
    (by norm_num) (by norm_num) (by norm_num) (Or.inr rfl) (Or.inr rfl) (by omega) hVn (Nat.two_pow_pos L) hN
    (fun h => absurd h (by norm_num))
  have hS1 := TW5.heapAt_run (heapAt_ext (b' := m.buf) (t := bitsOf (b + L) (2 ^ b * (2 ^ b + C)))
    (heapAt_ext (b' := m.buf) (t := bitsOf L (2 ^ b + C)) hS0)) restoreP
    [(L : ℤ), 2, ((m.heap.length + L + 1 : ℕ) : ℤ), ((b + 1 : ℕ) : ℤ), 1, 0]
  have hl1 := run_hlen_work restoreP [(L : ℤ), 2, ((m.heap.length + L + 1 : ℕ) : ℤ), ((b + 1 : ℕ) : ℤ), 1, 0]
    ⟨m.buf, m.heap ++ bitsOf L (2 ^ b + C) ++ bitsOf (b + L) (2 ^ b * (2 ^ b + C))⟩
  have f1 := restore_fitsZ (Z := Z) (L := L) (s := 2) (f := 1) (aDv := 0) (aSrc := m.heap.length + L + 1)
    (M := b + 1) (n := b + L - 1) (V := radN b C) (dv := 0) (S := 2) (F := 1) (A0 := 0)
    (m := ⟨m.buf, m.heap ++ bitsOf L (2 ^ b + C) ++ bitsOf (b + L) (2 ^ b * (2 ^ b + C))⟩)
    (by norm_num) (by norm_num) (by norm_num) (Or.inr rfl) (Or.inr rfl) (by omega) hVn (Nat.two_pow_pos L) hN
    (fun h => absurd h (by norm_num)) hZ4 (by omega) (by simp; omega) (by simp; omega)
  generalize restoreP.run [(L : ℤ), 2, ((m.heap.length + L + 1 : ℕ) : ℤ), ((b + 1 : ℕ) : ℤ), 1, 0]
    ⟨m.buf, m.heap ++ bitsOf L (2 ^ b + C) ++ bitsOf (b + L) (2 ^ b * (2 ^ b + C))⟩ = m1 at q1 q2 hS1 hl1 ⊢
  simp only [List.length_append, length_bitsOf] at hl1
  have hsq : (itF (rstep L 2 (b + 1) (radN b C) 1 0) 0 (b + 1) (0, 0)).2 = Nat.sqrt (radN b C) := by
    subst hL; exact sqrt_res hC
  rw [encRY, hsq] at q2
  have hCs := sqrt_radN_lt hC
  have hCsL : Nat.sqrt (radN b C) < 2 ^ L := by omega
  have hm1 : m1.heap.length = G1.length + L + L := by rw [q2]; simp; omega
  have hC1 : HeapAt m1 (m1.heap.length - L) (bitsOf L (Nat.sqrt (radN b C))) := by
    have h := heapAt_top (b := m1.buf) (H := G1 ++ bitsOf L (itF (rstep L 2 (b + 1) (radN b C) 1 0) 0 (b + 1) (0, 0)).1)
      (l := bitsOf L (Nat.sqrt (radN b C))) (a := m1.heap.length - L) (by simp; omega)
    rw [List.append_assoc, ← q2] at h; exact h
  have e11 : ((m1.heap.length : ℕ) : ℤ) - (L : ℤ) = ((m1.heap.length - L : ℕ) : ℤ) := by omega
  have e12 : ((m1.heap.length : ℕ) : ℤ) + (L : ℤ) = ((m1.heap.length + L : ℕ) : ℤ) := by push_cast; ring
  simp only [e11, e12]
  -- the divisor 2 C' and the dividend 2^b S
  rw [callF (d := 12) tabP]; on_goal 2 => ws_tac
  rw [callF (d := 12) tabP]; on_goal 2 => ws_tac
  rw [callR (d := 12) tabP]; on_goal 2 => ws_tac
  rw [callR (d := 12) tabP]; on_goal 2 => ws_tac
  args_tac
  rw [(tab_runZ (a := m1.heap.length - L) (s := 1) (len := L) rfl Nat.cast_one.symm rfl (by simp) hC1).1,
    tabL_zero_shift hCsL]
  rw [(tab_run (a := G.length + L) (s := b) (len := b + L) (l := bitsOf L S) (by simp) (heapAt_ext hS1)).1,
    tabL_zero_shift hSL]
  try dsimp only
  have hdvL : 2 ^ 1 * Nat.sqrt (radN b C) < 2 ^ L := by
    have : 2 ^ (b + 1) ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [pow_succ] at this; omega
  have hAn : 2 ^ b * S < 2 ^ (b + L) := by
    rw [pow_add]; exact Nat.mul_lt_mul_of_pos_left hSL (Nat.two_pow_pos b)
  rw [callF (d := 13) restoreP]; on_goal 2 => ws_tac
  rw [callR (d := 13) restoreP]; on_goal 2 => ws_tac
  args_tac
  obtain ⟨q3, ⟨G2, q4⟩, w6⟩ := restore_specZ (L := L) (s := 1) (f := 0) (aDv := m1.heap.length)
    (aSrc := m1.heap.length + L) (M := b + L) (n := b + L) (V := 2 ^ b * S) (dv := 2 ^ 1 * Nat.sqrt (radN b C))
    (S := 1) (F := 0) (A0 := (m1.heap.length : ℤ))
    (m := ⟨m1.buf, m1.heap ++ bitsOf L (2 ^ 1 * Nat.sqrt (radN b C)) ++ bitsOf (b + L) (2 ^ b * S)⟩)
    Nat.cast_one.symm Nat.cast_zero.symm rfl (Or.inl rfl) (Or.inl rfl) (by omega) hAn hdvL
    (heapAt_top (by simp)) (fun _ => heapAt_mid rfl)
  have hC2 := TW5.heapAt_run (heapAt_ext (b' := m1.buf) (t := bitsOf (b + L) (2 ^ b * S))
    (heapAt_ext (b' := m1.buf) (t := bitsOf L (2 ^ 1 * Nat.sqrt (radN b C))) hC1)) restoreP
    [(L : ℤ), 1, ((m1.heap.length + L : ℕ) : ℤ), ((b + L : ℕ) : ℤ), 0, (m1.heap.length : ℤ)]
  have hl2 := run_hlen_work restoreP
    [(L : ℤ), 1, ((m1.heap.length + L : ℕ) : ℤ), ((b + L : ℕ) : ℤ), 0, (m1.heap.length : ℤ)]
    ⟨m1.buf, m1.heap ++ bitsOf L (2 ^ 1 * Nat.sqrt (radN b C)) ++ bitsOf (b + L) (2 ^ b * S)⟩
  have f2 := restore_fitsZ (Z := Z) (L := L) (s := 1) (f := 0) (aDv := m1.heap.length)
    (aSrc := m1.heap.length + L) (M := b + L) (n := b + L) (V := 2 ^ b * S) (dv := 2 ^ 1 * Nat.sqrt (radN b C))
    (S := 1) (F := 0) (A0 := (m1.heap.length : ℤ))
    (m := ⟨m1.buf, m1.heap ++ bitsOf L (2 ^ 1 * Nat.sqrt (radN b C)) ++ bitsOf (b + L) (2 ^ b * S)⟩)
    Nat.cast_one.symm Nat.cast_zero.symm rfl (Or.inl rfl) (Or.inl rfl) (by omega) hAn hdvL
    (heapAt_top (by simp)) (fun _ => heapAt_mid rfl) hZ4 (by omega) (by simp; omega)
    (by have q1' : m1.buf = m.buf := q1
        simp only [q1']; omega)
  generalize restoreP.run [(L : ℤ), 1, ((m1.heap.length + L : ℕ) : ℤ), ((b + L : ℕ) : ℤ), 0, (m1.heap.length : ℤ)]
    ⟨m1.buf, m1.heap ++ bitsOf L (2 ^ 1 * Nat.sqrt (radN b C)) ++ bitsOf (b + L) (2 ^ b * S)⟩ = m2 at q3 q4 hC2 hl2 ⊢
  simp only [List.length_append, length_bitsOf] at hl2
  rw [encRY] at q4
  set yr := (itF (rstep L 1 (b + L) (2 ^ b * S) 0 (2 ^ 1 * Nat.sqrt (radN b C))) 0 (b + L) (0, 0)) with hyr
  have hyrL := itF_rstep_lt L 1 (b + L) (2 ^ b * S) 0 (2 ^ 1 * Nat.sqrt (radN b C)) (b + L) 0 (0, 0)
    (Nat.two_pow_pos L) (Nat.two_pow_pos L)
  rw [← hyr] at hyrL
  have hm2 : m2.heap.length = G2.length + L + L := by rw [q4]; simp; omega
  have hY2 : HeapAt m2 (m2.heap.length - L) (bitsOf L yr.2) := by
    have h := heapAt_top (b := m2.buf) (H := G2 ++ bitsOf L yr.1) (l := bitsOf L yr.2) (a := m2.heap.length - L)
      (by simp; omega)
    rw [List.append_assoc, ← q4] at h; exact h
  have e14 : ((m2.heap.length : ℕ) : ℤ) - (L : ℤ) = ((m2.heap.length - L : ℕ) : ℤ) := by omega
  simp only [e14]
  -- the copies
  rw [callF (d := 17) tabP]; on_goal 2 => ws_tac
  rw [callF (d := 17) tabP]; on_goal 2 => ws_tac
  rw [callR (d := 17) tabP]; on_goal 2 => ws_tac
  args_tac
  rw [(tab_runZ (a := m1.heap.length - L) (s := 0) (len := L) rfl Nat.cast_zero.symm rfl (by simp) hC2).1,
    tabL_copy hCsL]
  refine ⟨by omega, by omega, by omega, ?_, by omega, ?_, by omega, by omega, by omega, f1, by omega, ?_, ?_,
    by omega, f2, by omega, by split_ifs <;> omega, by split_ifs <;> omega, ?_, ?_⟩
  · exact tab_fitsZ (a := G.length) (s := 0) (len := L) rfl Nat.cast_zero.symm rfl (by simp) hC0
      (bits_bitsOf _ _) (by norm_num) (by norm_num) hZ4 (by omega)
  · exact tab_fits (a := m.heap.length) (s := b) (len := b + L) (l := bitsOf L (2 ^ b + C)) (by simp)
      (heapAt_top rfl) (bits_bitsOf _ _) (by norm_num) (by norm_num) hZ4 (by simp; omega)
  · exact tab_fitsZ (a := m1.heap.length - L) (s := 1) (len := L) rfl Nat.cast_one.symm rfl (by simp) hC1
      (bits_bitsOf _ _) (by norm_num) (by norm_num) hZ4 (by omega)
  · exact tab_fits (a := G.length + L) (s := b) (len := b + L) (l := bitsOf L S) (by simp) (heapAt_ext hS1)
      (bits_bitsOf _ _) (by norm_num) (by norm_num) hZ4 (by simp; omega)
  · exact tab_fitsZ (a := m1.heap.length - L) (s := 0) (len := L) rfl Nat.cast_zero.symm rfl (by simp) hC2
      (bits_bitsOf _ _) (by norm_num) (by norm_num) hZ4 (by omega)
  · exact tab_fits (a := m2.heap.length - L) (s := if b = 0 then L else 0) (len := L) (l := bitsOf L yr.2)
      (by split_ifs <;> simp) (heapAt_ext hY2) (bits_bitsOf _ _) (by norm_num) (by norm_num) hZ4 (by simp; omega)

theorem hstep_work (hL : L = b + 4) (hC : C < 2 ^ b) (hS : S ≤ 2 ^ b)
    (hm : m.heap = G ++ bitsOf L C ++ bitsOf L S) :
    hstepP.work [(b : ℤ), (L : ℤ)] m ≤ 300 * (b + 3) * (b + 3) := by
  have hlen : m.heap.length = G.length + L + L := by rw [hm]; simp; omega
  have hbL : 2 ^ b < 2 ^ L := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hCL : C < 2 ^ L := by omega
  have hSL : S < 2 ^ L := by omega
  have hEL : 2 ^ b + C < 2 ^ L := by
    have : 2 ^ (b + 1) ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [pow_succ] at this; omega
  have hC0 : HeapAt m G.length (bitsOf L C) := by
    have h := heapAt_mid (b := m.buf) (H := G) (l := bitsOf L C) (t := bitsOf L S) rfl
    rw [← hm] at h; exact h
  have hS0 : HeapAt m (G.length + L) (bitsOf L S) := by
    have h := heapAt_top (b := m.buf) (H := G ++ bitsOf L C) (l := bitsOf L S) (a := G.length + L) (by simp)
    rw [← hm] at h; exact h
  have e3 : ((m.heap.length : ℕ) : ℤ) - ((L : ℤ) + (L : ℤ)) = ((G.length : ℕ) : ℤ) := by omega
  have e4 : ((m.heap.length : ℕ) : ℤ) - (L : ℤ) = ((G.length + L : ℕ) : ℤ) := by omega
  have e6 : (b : ℤ) + (L : ℤ) = ((b + L : ℕ) : ℤ) := by push_cast; ring
  have e7 : ((m.heap.length : ℕ) : ℤ) + (L : ℤ) = ((m.heap.length + L : ℕ) : ℤ) := by push_cast; ring
  have e8 : ((m.heap.length + L : ℕ) : ℤ) + 1 = ((m.heap.length + L + 1 : ℕ) : ℤ) := by push_cast; ring
  have e9 : (b : ℤ) + 1 = ((b + 1 : ℕ) : ℤ) := by push_cast; ring
  have e16 : (if (b : ℤ) = 0 then (1 : ℤ) else 0) * (L : ℤ) = ((if b = 0 then L else 0 : ℕ) : ℤ) := by
    by_cases hb : b = 0
    · subst hb; simp
    · simp [hb]
  simp only [hstepP, LProg.work, ev_var, ev_lit, Op.app, List.getD_cons_succ, List.getD_cons_zero,
    List.cons_append, List.nil_append, e3, e4, e6, e7, e8, e9, e16]
  -- E = 2^b + C
  rw [callW (d := 6) tabP]; on_goal 2 => ws_tac
  rw [callR (d := 6) tabP]; on_goal 2 => ws_tac
  args_tac
  obtain ⟨W1, ew1, w1⟩ := gen_le _ _
    (tab_runZ (v0 := 0) (v1 := 0) (e := (b : ℤ)) (a := G.length) (s := 0) (len := L) rfl Nat.cast_zero.symm rfl
      (by simp) hC0).2
  rw [ew1, (tab_runZ (a := G.length) (s := 0) (len := L) rfl Nat.cast_zero.symm rfl (by simp) hC0).1,
    tabL_setb hC hCL]
  -- N2 = 2^b (2^b + C)
  rw [callW (d := 7) tabP]; on_goal 2 => ws_tac
  rw [callR (d := 7) tabP]; on_goal 2 => ws_tac
  args_tac
  obtain ⟨W2, ew2, w2⟩ := gen_le _ _ (tab_run (v0 := 0) (v1 := 0) (e := -1) (a := m.heap.length) (s := b)
    (len := b + L) (l := bitsOf L (2 ^ b + C)) (m := ⟨m.buf, m.heap ++ bitsOf L (2 ^ b + C)⟩) (by simp)
    (heapAt_top rfl)).2
  rw [ew2, (tab_run (a := m.heap.length) (s := b) (len := b + L) (l := bitsOf L (2 ^ b + C)) (by simp)
    (heapAt_top rfl)).1, tabL_zero_shift hEL]
  try dsimp only
  -- the square root
  have hN : HeapAt ⟨m.buf, m.heap ++ bitsOf L (2 ^ b + C) ++ bitsOf (b + L) (2 ^ b * (2 ^ b + C))⟩
      (m.heap.length + L + 1) (bitsOf (b + L - 1) (radN b C)) := by
    have e := bitsOf_succ (b + L - 1) (2 ^ b * (2 ^ b + C))
    rw [show b + L - 1 + 1 = b + L by omega] at e
    have hr : 2 ^ b * (2 ^ b + C) / 2 = radN b C := by rw [radN, Nat.mul_comm]
    rw [hr] at e
    have h : HeapAt ⟨m.buf, m.heap ++ bitsOf L (2 ^ b + C) ++
        ([(((2 ^ b * (2 ^ b + C)).testBit 0).toNat : ℤ)] ++ bitsOf (b + L - 1) (radN b C))⟩
        (m.heap.length + L) ([(((2 ^ b * (2 ^ b + C)).testBit 0).toNat : ℤ)] ++ bitsOf (b + L - 1) (radN b C)) :=
      heapAt_top (by simp)
    have h2 := TW5.heapAt_drop h
    rw [List.singleton_append, ← e] at h2
    simpa using h2
  have hVn : radN b C < 2 ^ (b + L - 1) := by
    have h1 := radN_lt hC
    have : 2 ^ b * 2 ^ b ≤ 2 ^ (b + L - 1) := by
      rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  rw [callW (d := 10) restoreP]; on_goal 2 => ws_tac
  rw [callR (d := 10) restoreP]; on_goal 2 => ws_tac
  args_tac
  obtain ⟨q1, ⟨G1, q2⟩, w3⟩ := restore_specZ (L := L) (s := 2) (f := 1) (aDv := 0) (aSrc := m.heap.length + L + 1)
    (M := b + 1) (n := b + L - 1) (V := radN b C) (dv := 0) (S := 2) (F := 1) (A0 := 0)
    (m := ⟨m.buf, m.heap ++ bitsOf L (2 ^ b + C) ++ bitsOf (b + L) (2 ^ b * (2 ^ b + C))⟩)
    (by norm_num) (by norm_num) (by norm_num) (Or.inr rfl) (Or.inr rfl) (by omega) hVn (Nat.two_pow_pos L) hN
    (fun h => absurd h (by norm_num))
  obtain ⟨W3, ew3, w3⟩ := gen_le _ _ w3
  rw [ew3]
  have hS1 := TW5.heapAt_run (heapAt_ext (b' := m.buf) (t := bitsOf (b + L) (2 ^ b * (2 ^ b + C)))
    (heapAt_ext (b' := m.buf) (t := bitsOf L (2 ^ b + C)) hS0)) restoreP
    [(L : ℤ), 2, ((m.heap.length + L + 1 : ℕ) : ℤ), ((b + 1 : ℕ) : ℤ), 1, 0]
  generalize restoreP.run [(L : ℤ), 2, ((m.heap.length + L + 1 : ℕ) : ℤ), ((b + 1 : ℕ) : ℤ), 1, 0]
    ⟨m.buf, m.heap ++ bitsOf L (2 ^ b + C) ++ bitsOf (b + L) (2 ^ b * (2 ^ b + C))⟩ = m1 at q1 q2 hS1 ⊢
  have hsq : (itF (rstep L 2 (b + 1) (radN b C) 1 0) 0 (b + 1) (0, 0)).2 = Nat.sqrt (radN b C) := by
    subst hL; exact sqrt_res hC
  rw [encRY, hsq] at q2
  have hCs := sqrt_radN_lt hC
  have hCsL : Nat.sqrt (radN b C) < 2 ^ L := by omega
  have hm1 : m1.heap.length = G1.length + L + L := by rw [q2]; simp; omega
  have hC1 : HeapAt m1 (m1.heap.length - L) (bitsOf L (Nat.sqrt (radN b C))) := by
    have h := heapAt_top (b := m1.buf) (H := G1 ++ bitsOf L (itF (rstep L 2 (b + 1) (radN b C) 1 0) 0 (b + 1) (0, 0)).1)
      (l := bitsOf L (Nat.sqrt (radN b C))) (a := m1.heap.length - L) (by simp; omega)
    rw [List.append_assoc, ← q2] at h; exact h
  have e11 : ((m1.heap.length : ℕ) : ℤ) - (L : ℤ) = ((m1.heap.length - L : ℕ) : ℤ) := by omega
  have e12 : ((m1.heap.length : ℕ) : ℤ) + (L : ℤ) = ((m1.heap.length + L : ℕ) : ℤ) := by push_cast; ring
  simp only [e11, e12]
  -- the divisor 2 C' and the dividend 2^b S
  rw [callW (d := 12) tabP]; on_goal 2 => ws_tac
  rw [callW (d := 12) tabP]; on_goal 2 => ws_tac
  rw [callR (d := 12) tabP]; on_goal 2 => ws_tac
  rw [callR (d := 12) tabP]; on_goal 2 => ws_tac
  args_tac
  obtain ⟨W4, ew4, w4⟩ := gen_le _ _ (tab_runZ (v0 := 0) (v1 := 0) (e := -1) (a := m1.heap.length - L) (s := 1)
    (len := L) rfl Nat.cast_one.symm rfl (by simp) hC1).2
  rw [ew4, (tab_runZ (a := m1.heap.length - L) (s := 1) (len := L) rfl Nat.cast_one.symm rfl (by simp) hC1).1,
    tabL_zero_shift hCsL]
  obtain ⟨W5, ew5, w5⟩ := gen_le _ _ (tab_run (v0 := 0) (v1 := 0) (e := -1) (a := G.length + L) (s := b)
    (len := b + L) (l := bitsOf L S) (m := ⟨m1.buf, m1.heap ++ bitsOf L (2 ^ 1 * Nat.sqrt (radN b C))⟩) (by simp)
    (heapAt_ext hS1)).2
  rw [ew5, (tab_run (a := G.length + L) (s := b) (len := b + L) (l := bitsOf L S) (by simp) (heapAt_ext hS1)).1,
    tabL_zero_shift hSL]
  try dsimp only
  have hdvL : 2 ^ 1 * Nat.sqrt (radN b C) < 2 ^ L := by
    have : 2 ^ (b + 1) ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [pow_succ] at this; omega
  have hAn : 2 ^ b * S < 2 ^ (b + L) := by
    rw [pow_add]; exact Nat.mul_lt_mul_of_pos_left hSL (Nat.two_pow_pos b)
  rw [callW (d := 13) restoreP]; on_goal 2 => ws_tac
  rw [callR (d := 13) restoreP]; on_goal 2 => ws_tac
  args_tac
  obtain ⟨q3, ⟨G2, q4⟩, w6⟩ := restore_specZ (L := L) (s := 1) (f := 0) (aDv := m1.heap.length)
    (aSrc := m1.heap.length + L) (M := b + L) (n := b + L) (V := 2 ^ b * S) (dv := 2 ^ 1 * Nat.sqrt (radN b C))
    (S := 1) (F := 0) (A0 := (m1.heap.length : ℤ))
    (m := ⟨m1.buf, m1.heap ++ bitsOf L (2 ^ 1 * Nat.sqrt (radN b C)) ++ bitsOf (b + L) (2 ^ b * S)⟩)
    Nat.cast_one.symm Nat.cast_zero.symm rfl (Or.inl rfl) (Or.inl rfl) (by omega) hAn hdvL
    (heapAt_top (by simp)) (fun _ => heapAt_mid rfl)
  obtain ⟨W6, ew6, w6⟩ := gen_le _ _ w6
  rw [ew6]
  have hC2 := TW5.heapAt_run (heapAt_ext (b' := m1.buf) (t := bitsOf (b + L) (2 ^ b * S))
    (heapAt_ext (b' := m1.buf) (t := bitsOf L (2 ^ 1 * Nat.sqrt (radN b C))) hC1)) restoreP
    [(L : ℤ), 1, ((m1.heap.length + L : ℕ) : ℤ), ((b + L : ℕ) : ℤ), 0, (m1.heap.length : ℤ)]
  generalize restoreP.run [(L : ℤ), 1, ((m1.heap.length + L : ℕ) : ℤ), ((b + L : ℕ) : ℤ), 0, (m1.heap.length : ℤ)]
    ⟨m1.buf, m1.heap ++ bitsOf L (2 ^ 1 * Nat.sqrt (radN b C)) ++ bitsOf (b + L) (2 ^ b * S)⟩ = m2 at q3 q4 hC2 ⊢
  rw [encRY] at q4
  set yr := (itF (rstep L 1 (b + L) (2 ^ b * S) 0 (2 ^ 1 * Nat.sqrt (radN b C))) 0 (b + L) (0, 0)) with hyr
  have hyrL := itF_rstep_lt L 1 (b + L) (2 ^ b * S) 0 (2 ^ 1 * Nat.sqrt (radN b C)) (b + L) 0 (0, 0)
    (Nat.two_pow_pos L) (Nat.two_pow_pos L)
  rw [← hyr] at hyrL
  have hm2 : m2.heap.length = G2.length + L + L := by rw [q4]; simp; omega
  have hY2 : HeapAt m2 (m2.heap.length - L) (bitsOf L yr.2) := by
    have h := heapAt_top (b := m2.buf) (H := G2 ++ bitsOf L yr.1) (l := bitsOf L yr.2) (a := m2.heap.length - L)
      (by simp; omega)
    rw [List.append_assoc, ← q4] at h; exact h
  have e14 : ((m2.heap.length : ℕ) : ℤ) - (L : ℤ) = ((m2.heap.length - L : ℕ) : ℤ) := by omega
  simp only [e14]
  -- the copies
  rw [callW (d := 17) tabP]; on_goal 2 => ws_tac
  rw [callW (d := 17) tabP]; on_goal 2 => ws_tac
  rw [callR (d := 17) tabP]; on_goal 2 => ws_tac
  args_tac
  obtain ⟨W7, ew7, w7⟩ := gen_le _ _ (tab_runZ (v0 := 0) (v1 := 0) (e := -1) (a := m1.heap.length - L) (s := 0)
    (len := L) rfl Nat.cast_zero.symm rfl (by simp) hC2).2
  rw [ew7, (tab_runZ (a := m1.heap.length - L) (s := 0) (len := L) rfl Nat.cast_zero.symm rfl (by simp) hC2).1,
    tabL_copy hCsL]
  obtain ⟨W8, ew8, w8⟩ := gen_le _ _ (tab_run (v0 := 0) (v1 := 0) (e := -1) (a := m2.heap.length - L)
    (s := if b = 0 then L else 0) (len := L) (l := bitsOf L yr.2)
    (m := ⟨m2.buf, m2.heap ++ bitsOf L (Nat.sqrt (radN b C))⟩) (by split_ifs <;> simp) (heapAt_ext hY2)).2
  rw [ew8]
  have p1 : (b + 1) * (72 * L + 42) = 72 * (b * L) + 42 * b + 72 * L + 42 := by ring
  have p2 : (b + L) * (72 * L + 42) = 72 * (b * L) + 42 * b + 72 * (L * L) + 42 * L := by ring
  have p3 : 300 * (b + 3) * (b + 3) = 300 * (b * b) + 1800 * b + 2700 := by ring
  have p4 : b * L = b * b + 4 * b := by subst hL; ring
  have p5 : L * L = b * b + 8 * b + 16 := by subst hL; ring
  clear * - w1 w2 w3 w4 w5 w6 w7 w8 p1 p2 p3 p4 p5 hL
  simp only [← Nat.add_assoc, Nat.reduceAdd]
  omega

end HStep

end W5aa

end LP

end IBC

end LinearQuerySynthesis

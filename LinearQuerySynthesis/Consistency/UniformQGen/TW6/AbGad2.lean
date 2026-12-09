import LinearQuerySynthesis.Consistency.UniformQGen.TW6.AbGad1

set_option autoImplicit false

/-! Supporting definitions and lemmas (`schIn`, `schedP_eq`, `schZ_bd`, `tabG`, `tabI`, `schG`, ...). -/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

namespace TW6

open Exec Gen

/-- The part of `schedP` after its four binders. -/
def schIn (d : ℕ) : LProg :=
  .seq (.push (.var (d + 1))) <| .seq (iterP (d + 4) (.var (d + 2)) (schStepP (d + 7))) <|
    .seq (.push (.lit 0)) <| iterP (d + 4) (.var (d + 2)) (schCntP d)

theorem schedP_eq (d : ℕ) (an aT : Atom) :
    schedP d an aT = .bind .add aT an (.hget (.var d) (.bind .mul an (.lit 180) (.hlen (schIn d)))) := rfl

theorem schZ_bd {x : ℤ} (h0 : 0 ≤ x) : 0 ≤ schZ x ∧ schZ x ≤ x := by
  unfold schZ
  split_ifs <;> omega

/-- The table step and its invariant. -/
def tabG (_ : ℕ) (y : ℤ) : ℤ := schZ y

def tabI (x : ℤ) (_ : ℕ) (y : ℤ) : Prop := 0 ≤ y ∧ y ≤ x

/-- The count step and its invariant. -/
def schG (x : ℤ) (i : ℕ) (s : ℤ) : ℤ := s + if (256 : ℤ) ≤ schZ^[i] x then 1 else 0

def cntI (i : ℕ) (s : ℤ) : Prop := 0 ≤ s ∧ s ≤ i

/-- The schedule table at the heap address `h0`. -/
def SchQ (h0 K : ℕ) (x : ℤ) (hp : List ℤ) : Prop :=
  h0 + K < hp.length ∧ ∀ j ≤ K, hp.getD (h0 + j) 0 = schZ^[j] x

theorem schQ_mono (h0 K : ℕ) (x : ℤ) : HMono (SchQ h0 K x) := by
  intro h t ⟨h1, h2⟩
  refine ⟨by simp only [List.length_append]; omega, fun k hk => ?_⟩
  rw [getD_append_lt (by omega)]
  exact h2 k hk

/-! ### The step bodies -/

theorem schStep_run {E : List ℤ} {e : ℕ} (he : e = E.length + 3) (i : ℕ) (x a1 a2 : ℤ) (m : Mem) :
    (schStepP e).run (E ++ [(i : ℤ), a1, a2, x]) m = ⟨m.buf, m.heap ++ [schZ x]⟩ := by
  subst he
  simp only [schStepP, LProg.run, ev_var, ev_lit, Op.app, List.append_assoc, List.cons_append, List.nil_append,
    Nat.add_assoc, Nat.reduceAdd, getD_append_len, List.getD_cons_succ, List.getD_cons_zero, schZ]

theorem schStep_work (e : ℕ) (E : List ℤ) (m : Mem) : (schStepP e).work E m = 6 := by
  simp [schStepP, LProg.work]

theorem schStep_fits {E : List ℤ} {e Z : ℕ} (he : e = E.length + 3) (i : ℕ) (x a1 a2 : ℤ) (m : Mem)
    (h0 : 0 ≤ x) (hx : x < 2 ^ Z) (hZ : m.heap.length + 1 < 2 ^ Z) :
    (schStepP e).Fits Z (E ++ [(i : ℤ), a1, a2, x]) m := by
  subst he
  simp only [schStepP, LProg.Fits, ev_var, ev_lit, Op.app, List.append_assoc, List.cons_append, List.nil_append,
    Nat.add_assoc, Nat.reduceAdd, getD_append_len, List.getD_cons_succ, List.getD_cons_zero]
  refine ⟨ite01_nab (by omega), nab (by omega) (by omega), ?_, ?_, hZ⟩
  · split_ifs <;> exact nab (by omega) (by omega)
  · split_ifs <;> exact nab (by omega) (by omega)

theorem schStep_ok {E : List ℤ} {e : ℕ} (he : e = E.length + 3) (K : ℕ) (x : ℤ) :
    BodyOK E (schStepP e) K tabG (tabI x) (fun _ => True) 6 := by
  intro i _ y a1 a2 m h _ _ hy
  rw [schStep_run he, schStep_work]
  refine ⟨rfl, ⟨m.heap, rfl⟩, le_rfl, ?_⟩
  have := schZ_bd hy.1
  exact ⟨this.1, this.2.trans hy.2⟩

theorem schStep_fitsB {E : List ℤ} {e Z : ℕ} (he : e = E.length + 3) (K : ℕ) {x : ℤ} (hx : x < 2 ^ Z) :
    BodyFits Z E (schStepP e) K (tabI x) (fun _ => True) 6 := by
  intro i _ y a1 a2 m h _ _ hy hZ
  exact schStep_fits he i y a1 a2 m hy.1 (by linarith [hy.2]) (by omega)

section Count

variable {env : List ℤ}

theorem schCnt_run (w0 w1 w2 : ℤ) (h0 i : ℕ) (s a1 a2 : ℤ) (m : Mem) :
    (schCntP env.length).run (env ++ [w0, w1, w2, (h0 : ℤ), (i : ℤ), a1, a2, s]) m =
      ⟨m.buf, m.heap ++ [s + if (256 : ℤ) ≤ m.heap.getD (h0 + i) 0 then 1 else 0]⟩ := by
  have e1 : ((h0 : ℤ) + (i : ℤ)).toNat = h0 + i := by omega
  simp only [schCntP, LProg.run, ev_var, ev_lit, Op.app, List.append_assoc, List.cons_append, List.nil_append,
    getD_append_len, List.getD_cons_succ, List.getD_cons_zero, e1]

theorem schCnt_work (E : List ℤ) (m : Mem) : (schCntP env.length).work E m = 7 := by
  simp [schCntP, LProg.work]

theorem schCnt_ok (w0 w1 w2 x : ℤ) (h0 K : ℕ) :
    BodyOK (env ++ [w0, w1, w2, (h0 : ℤ)]) (schCntP env.length) K (schG x) cntI (SchQ h0 K x) 7 := by
  intro i hi s a1 a2 m h _ hq hs
  have e : env ++ [w0, w1, w2, (h0 : ℤ)] ++ [(i : ℤ), a1, a2, s] =
      env ++ [w0, w1, w2, (h0 : ℤ), (i : ℤ), a1, a2, s] := by simp
  rw [e, schCnt_run, schCnt_work, hq.2 i hi.le]
  refine ⟨rfl, ⟨m.heap, rfl⟩, le_rfl, ?_⟩
  unfold cntI at hs ⊢
  unfold schG
  split_ifs <;> push_cast <;> omega

theorem schCnt_fitsB {Z : ℕ} (w0 w1 w2 x : ℤ) (h0 K : ℕ) :
    BodyFits Z (env ++ [w0, w1, w2, (h0 : ℤ)]) (schCntP env.length) K cntI (SchQ h0 K x) 7 := by
  intro i hi s a1 a2 m h _ hq hs hZ
  have e : env ++ [w0, w1, w2, (h0 : ℤ)] ++ [(i : ℤ), a1, a2, s] =
      env ++ [w0, w1, w2, (h0 : ℤ), (i : ℤ), a1, a2, s] := by simp
  have e1 : ((h0 : ℤ) + (i : ℤ)).toNat = h0 + i := by omega
  have hlen := hq.1
  have hY := cast_lt_two_pow (show m.heap.length + 7 < 2 ^ Z by omega)
  unfold cntI at hs
  rw [e]
  simp only [schCntP, LProg.Fits, ev_var, ev_lit, Op.app, List.append_assoc, List.cons_append, List.nil_append,
    getD_append_len, List.getD_cons_succ, List.getD_cons_zero, e1]
  refine ⟨nab (by positivity) (by push_cast at hY ⊢; omega), by omega, ite01_nab (by omega), ?_, by omega⟩
  split_ifs <;> exact nab (by omega) (by push_cast at hY; omega)

/-! ### The inner part -/

theorem schIn_run (w0 x w2 : ℤ) {K : ℕ} (hK : w2.toNat = K) (m : Mem) :
    (schIn env.length).run (env ++ [w0, x, w2, (m.heap.length : ℤ)]) m =
      (iterP (env.length + 4) (.var (env.length + 2)) (schCntP env.length)).run
        (env ++ [w0, x, w2, (m.heap.length : ℤ)])
        ⟨m.buf, m.heap ++ (List.range (K + 1)).map (fun j => schZ^[j] x) ++ [0]⟩ := by
  have hE : (env ++ [w0, x, w2, (m.heap.length : ℤ)]).length = env.length + 4 := by simp
  have hc : ((Atom.var (env.length + 2)).ev (env ++ [w0, x, w2, (m.heap.length : ℤ)])).toNat = K := by
    simp only [ev_var, getD_append_len, List.getD_cons_succ, List.getD_cons_zero]; exact hK
  have t1 := iterP_tab (env := env ++ [w0, x, w2, (m.heap.length : ℤ)]) (body := schStepP (env.length + 7))
    (K := K) (c := .var (env.length + 2)) hc schZ
    (fun i _ y a1 a2 m' => schStep_run (by rw [hE]) i y a1 a2 m') (m := ⟨m.buf, m.heap ++ [x]⟩) (h := m.heap)
    (x := x) rfl
  rw [hE] at t1
  simp only [schIn, LProg.run, ev_var, ev_lit, getD_append_len, List.getD_cons_succ, List.getD_cons_zero, t1]

theorem schIn_q0 (x : ℤ) (K : ℕ) (m : Mem) :
    SchQ m.heap.length K x (m.heap ++ (List.range (K + 1)).map (fun j => schZ^[j] x) ++ [0]) := by
  refine ⟨?_, fun j hj => tab_getD m.heap schZ x K j hj [0]⟩
  simp only [List.length_append, List.length_map, List.length_range, List.length_singleton]
  omega

theorem schIn_work (w0 x w2 : ℤ) {K : ℕ} (hK : w2.toNat = K) (hx0 : 0 ≤ x) (m : Mem) :
    (schIn env.length).work (env ++ [w0, x, w2, (m.heap.length : ℤ)]) m ≤ 8 + K * 25 := by
  have hE : (env ++ [w0, x, w2, (m.heap.length : ℤ)]).length = env.length + 4 := by simp
  have hc : ((Atom.var (env.length + 2)).ev (env ++ [w0, x, w2, (m.heap.length : ℤ)])).toNat = K := by
    simp only [ev_var, getD_append_len, List.getD_cons_succ, List.getD_cons_zero]; exact hK
  have t1 := iterP_tab (env := env ++ [w0, x, w2, (m.heap.length : ℤ)]) (body := schStepP (env.length + 7))
    (K := K) (c := .var (env.length + 2)) hc schZ
    (fun i _ y a1 a2 m' => schStep_run (by rw [hE]) i y a1 a2 m') (m := ⟨m.buf, m.heap ++ [x]⟩) (h := m.heap)
    (x := x) rfl
  obtain ⟨-, -, -, -, w1⟩ := iterP_spec (env := env ++ [w0, x, w2, (m.heap.length : ℤ)])
    (body := schStepP (env.length + 7)) (K := K) (c := .var (env.length + 2)) (G := tabG) (I := tabI x)
    (Q := fun _ => True) (Wb := 6) hc (fun _ _ _ => trivial) (schStep_ok (by rw [hE]) K x)
    (m := ⟨m.buf, m.heap ++ [x]⟩) (h := m.heap) (x := x) rfl trivial ⟨hx0, le_refl x⟩
  obtain ⟨-, -, -, -, w3⟩ := iterP_spec (env := env ++ [w0, x, w2, (m.heap.length : ℤ)])
    (body := schCntP env.length) (K := K) (c := .var (env.length + 2)) (G := schG x) (I := cntI)
    (Q := SchQ m.heap.length K x) (Wb := 7) hc (schQ_mono _ _ _) (schCnt_ok w0 x w2 x m.heap.length K)
    (m := ⟨m.buf, m.heap ++ (List.range (K + 1)).map (fun j => schZ^[j] x) ++ [0]⟩)
    (h := m.heap ++ (List.range (K + 1)).map (fun j => schZ^[j] x)) (x := 0) rfl (schIn_q0 x K m)
    ⟨le_rfl, by simp⟩
  rw [hE] at t1 w1 w3
  simp only [schIn, LProg.work, LProg.run, ev_var, ev_lit, getD_append_len, List.getD_cons_succ,
    List.getD_cons_zero, t1]
  omega

theorem schIn_spec (w0 x w2 : ℤ) {K : ℕ} (hK : w2.toNat = K) (m : Mem) :
    ((schIn env.length).run (env ++ [w0, x, w2, (m.heap.length : ℤ)]) m).buf = m.buf ∧
    ∃ h', ((schIn env.length).run (env ++ [w0, x, w2, (m.heap.length : ℤ)]) m).heap =
      h' ++ [cntL (fun i => if (256 : ℤ) ≤ schZ^[i] x then 1 else 0) K] := by
  have hE : (env ++ [w0, x, w2, (m.heap.length : ℤ)]).length = env.length + 4 := by simp
  have hc : ((Atom.var (env.length + 2)).ev (env ++ [w0, x, w2, (m.heap.length : ℤ)])).toNat = K := by
    simp only [ev_var, getD_append_len, List.getD_cons_succ, List.getD_cons_zero]; exact hK
  obtain ⟨c1, c2, -, -, -⟩ := iterP_spec (env := env ++ [w0, x, w2, (m.heap.length : ℤ)])
    (body := schCntP env.length) (K := K) (c := .var (env.length + 2)) (G := schG x) (I := cntI)
    (Q := SchQ m.heap.length K x) (Wb := 7) hc (schQ_mono _ _ _) (schCnt_ok w0 x w2 x m.heap.length K)
    (m := ⟨m.buf, m.heap ++ (List.range (K + 1)).map (fun j => schZ^[j] x) ++ [0]⟩)
    (h := m.heap ++ (List.range (K + 1)).map (fun j => schZ^[j] x)) (x := 0) rfl (schIn_q0 x K m)
    ⟨le_rfl, by simp⟩
  rw [hE] at c1 c2
  have e : itS (schG x) 0 K 0 = cntL (fun i => if (256 : ℤ) ≤ schZ^[i] x then 1 else 0) K := itS_cnt _ K
  rw [e] at c2
  rw [schIn_run w0 x w2 hK m]
  exact ⟨c1, c2⟩

theorem schIn_fits {Z : ℕ} (w0 x w2 : ℤ) {K : ℕ} (hK : w2.toNat = K) (hx0 : 0 ≤ x) (hxZ : x < 2 ^ Z) (m : Mem)
    (hZ : m.heap.length + (8 + K * 25) < 2 ^ Z) :
    (schIn env.length).Fits Z (env ++ [w0, x, w2, (m.heap.length : ℤ)]) m := by
  have hE : (env ++ [w0, x, w2, (m.heap.length : ℤ)]).length = env.length + 4 := by simp
  have hc : ((Atom.var (env.length + 2)).ev (env ++ [w0, x, w2, (m.heap.length : ℤ)])).toNat = K := by
    simp only [ev_var, getD_append_len, List.getD_cons_succ, List.getD_cons_zero]; exact hK
  have t1 := iterP_tab (env := env ++ [w0, x, w2, (m.heap.length : ℤ)]) (body := schStepP (env.length + 7))
    (K := K) (c := .var (env.length + 2)) hc schZ
    (fun i _ y a1 a2 m' => schStep_run (by rw [hE]) i y a1 a2 m') (m := ⟨m.buf, m.heap ++ [x]⟩) (h := m.heap)
    (x := x) rfl
  have f1 := iterP_fits (env := env ++ [w0, x, w2, (m.heap.length : ℤ)])
    (body := schStepP (env.length + 7)) (K := K) (c := .var (env.length + 2)) (G := tabG) (I := tabI x)
    (Q := fun _ => True) (Wb := 6) (Z := Z) hc (fun _ _ _ => trivial) (schStep_ok (by rw [hE]) K x)
    (schStep_fitsB (by rw [hE]) K hxZ)
    (m := ⟨m.buf, m.heap ++ [x]⟩) (h := m.heap) (x := x) rfl trivial ⟨hx0, le_refl x⟩
    (by simp only [List.length_append, List.length_singleton]; omega)
  have f2 := iterP_fits (env := env ++ [w0, x, w2, (m.heap.length : ℤ)])
    (body := schCntP env.length) (K := K) (c := .var (env.length + 2)) (G := schG x) (I := cntI)
    (Q := SchQ m.heap.length K x) (Wb := 7) (Z := Z) hc (schQ_mono _ _ _) (schCnt_ok w0 x w2 x m.heap.length K)
    (schCnt_fitsB w0 x w2 x m.heap.length K)
    (m := ⟨m.buf, m.heap ++ (List.range (K + 1)).map (fun j => schZ^[j] x) ++ [0]⟩)
    (h := m.heap ++ (List.range (K + 1)).map (fun j => schZ^[j] x)) (x := 0) rfl (schIn_q0 x K m)
    ⟨le_rfl, by simp⟩
    (by simp only [List.length_append, List.length_map, List.length_range, List.length_singleton]; omega)
  rw [hE] at t1 f1 f2
  simp only [schIn, LProg.Fits, LProg.run, ev_var, ev_lit, getD_append_len, List.getD_cons_succ,
    List.getD_cons_zero, t1]
  refine ⟨by omega, f1, ?_, f2⟩
  simp only [List.length_append, List.length_map, List.length_range]
  omega

/-! ### `schedP` -/

variable {an aT : Atom} {n a T : ℕ}

theorem schedP_run (han : an.WS env.length) (hn : an.ev env = (n : ℤ))
    (hT : aT.ev env = (a : ℤ)) (hnT : n ≤ T) {m : Mem} (hq : PowTab a T m.heap) :
    (schedP env.length an aT).run env m =
      (schIn env.length).run (env ++ [(a : ℤ) + n, 2 ^ n, (n : ℤ) * 180, (m.heap.length : ℤ)]) m := by
  have e1 : ((a : ℤ) + (n : ℤ)).toNat = a + n := by omega
  have e2 := hq.2 n hnT
  simp only [schedP_eq, LProg.run, ev_var, ev_lit, Op.app, List.append_assoc, List.cons_append, List.nil_append,
    getD_append_len0, List.getD_cons_zero, atom_ev_app han, hn, hT, e1, e2]

theorem schedP_work (han : an.WS env.length) (hn : an.ev env = (n : ℤ))
    (hT : aT.ev env = (a : ℤ)) (hnT : n ≤ T) {m : Mem} (hq : PowTab a T m.heap) :
    (schedP env.length an aT).work env m =
      5 + (schIn env.length).work (env ++ [(a : ℤ) + n, 2 ^ n, (n : ℤ) * 180, (m.heap.length : ℤ)]) m := by
  have e1 : ((a : ℤ) + (n : ℤ)).toNat = a + n := by omega
  have e2 := hq.2 n hnT
  simp only [schedP_eq, LProg.work, ev_var, ev_lit, Op.app, List.append_assoc, List.cons_append, List.nil_append,
    getD_append_len0, List.getD_cons_zero, atom_ev_app han, hn, hT, e1, e2]
  omega

theorem J_tab (n : ℕ) :
    cntL (fun i => if (256 : ℤ) ≤ schZ^[i] ((2 : ℤ) ^ n) then 1 else 0) (180 * n) = (Prm.J n : ℤ) := by
  rw [← cnt_J n]
  congr 1
  funext k
  rw [show (2 : ℤ) ^ n = ((2 ^ n : ℕ) : ℤ) by push_cast; rfl, schZ_iter]

theorem sched_spec (han : an.WS env.length) (hn : an.ev env = (n : ℤ))
    (hT : aT.ev env = (a : ℤ)) (hnT : n ≤ T) {m : Mem} (hq : PowTab a T m.heap) :
    ((schedP env.length an aT).run env m).buf = m.buf ∧
    (∃ h', ((schedP env.length an aT).run env m).heap = h' ++ [(Prm.J n : ℤ)]) ∧
    (schedP env.length an aT).work env m ≤ 13 + n * 4500 := by
  have hK : ((n : ℤ) * 180).toNat = 180 * n := by omega
  obtain ⟨c1, c2⟩ := schIn_spec (env := env) ((a : ℤ) + n) (2 ^ n) ((n : ℤ) * 180) hK m
  rw [J_tab] at c2
  have w := schIn_work (env := env) ((a : ℤ) + n) (2 ^ n) ((n : ℤ) * 180) hK (by positivity) m
  rw [schedP_run han hn hT hnT hq, schedP_work han hn hT hnT hq]
  exact ⟨c1, c2, by omega⟩

theorem sched_fits {Z : ℕ} (han : an.WS env.length) (hn : an.ev env = (n : ℤ))
    (hT : aT.ev env = (a : ℤ)) (hnT : n ≤ T) (hnZ : n < Z) {m : Mem} (hq : PowTab a T m.heap)
    (hZ : m.heap.length + (13 + n * 4500) < 2 ^ Z) :
    (schedP env.length an aT).Fits Z env m := by
  have hK : ((n : ℤ) * 180).toNat = 180 * n := by omega
  have e1 : ((a : ℤ) + (n : ℤ)).toNat = a + n := by omega
  have e2 := hq.2 n hnT
  have hlen := hq.1
  have hY := cast_lt_two_pow (show m.heap.length + (13 + n * 4500) < 2 ^ Z from hZ)
  push_cast at hY
  have f := schIn_fits (env := env) ((a : ℤ) + n) (2 ^ n) ((n : ℤ) * 180) hK (by positivity)
    (two_pow_lt hnZ) m (by omega)
  simp only [schedP_eq, LProg.Fits, ev_var, ev_lit, Op.app, List.append_assoc, List.cons_append, List.nil_append,
    getD_append_len0, List.getD_cons_zero, atom_ev_app han, hn, hT, e1, e2]
  exact ⟨nab (by positivity) (by omega), by omega, nab (by positivity) (by omega), f⟩

end Count

end TW6

end LP

end IBC

end LinearQuerySynthesis

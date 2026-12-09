import LinearQuerySynthesis.Consistency.TerminalRows.W5q.AngGen
import LinearQuerySynthesis.FbCirc.Output
import LinearQuerySynthesis.Consistency.TerminalRows.TwinLX.P_TW19Prog
set_option autoImplicit false

/-!
* `sloopT`, `loopT`: loops of a body over fixed parameters (`sloopTwin`, `loopTwin`, copied:
 a body that reads back what the loop wrote, a body whose output depends only on the counter).
* `getD_app_lt`, `getD_app_at`: cells of an environment extended by a list.
* `rvAt_run`, `rvAt_work`, `rvAt_fits`: the operand sub-program writes `rvF`.
-/

namespace LinearQuerySynthesis

namespace TwinLX

namespace TW19

open IBC IBC.LP Elem SLC Refined Refined.LX
open TW9 (V isTwin_of natAbs_lt')

/-!  ### Loops (`sloopTwin` and `loopTwin`) -/

/--  **A loop whose steps read back what it wrote** (`sloopTwin`). -/
theorem sloopT {body : LProg} {k : ℕ} (ps : List ℤ) (hps : ps.length = k) (Pre : Mem → Prop) (K : ℕ)
    (g : ℕ → List ℤ) (Inv : Mem → ℕ → Mem → Prop) (Wb Bb : ℕ) (hws : body.WS (k + 1))
    (hlit : body.lmax ≤ Bb) (h0 : ∀ m, Pre m → Inv m 0 m)
    (hrun : ∀ m0 m i, i < K → Inv m0 i m →
      (body.run (ps ++ [(i : ℤ)]) m).buf = m.buf ++ g i ∧ Inv m0 (i + 1) (body.run (ps ++ [(i : ℤ)]) m))
    (hwork : ∀ m0 m i, i < K → Inv m0 i m → body.work (ps ++ [(i : ℤ)]) m ≤ Wb)
    (hfits : ∀ Z m0 m i, i < K → Inv m0 i m → Bb ≤ Z → EnvB Z (ps ++ [(i : ℤ)]) → MemB Z m →
      m.buf.length + Wb < 2 ^ Z → m.heap.length + Wb < 2 ^ Z → body.Fits Z (ps ++ [(i : ℤ)]) m)
    (c : Atom) (hc : c.WS k) (hcK : (c.ev ps).toNat = K) (hcB : c.lmax = 0) :
    IsTwin (.loop c body) k (fun ys m => ys = ps ∧ Pre m) (fun _ _ => (List.range K).flatMap g)
      (fun _ => 2 + K * (Wb + 2)) (fun _ => Bb) := by
  have hidx : ∀ i : ℕ, ((ps ++ [(i : ℤ)]).getD k 0).toNat = i := fun i => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hps]; simp
  have hb : IsTwin body (k + 1) (fun ys m => ∃ m0 i, i < K ∧ ys = ps ++ [(i : ℤ)] ∧ Inv m0 i m)
      (fun ys _ => g (ys.getD k 0).toNat) (fun _ => Wb) (fun _ => Bb) := by
    refine isTwin_of hws ?_ ?_ ?_ (fun _ => hlit)
    · rintro ys m - ⟨m0, i, hi, rfl, hI⟩
      rw [(hrun m0 m i hi hI).1, hidx]
    · rintro ys m - ⟨m0, i, hi, rfl, hI⟩
      exact hwork m0 m i hi hI
    · rintro Z ys m - ⟨m0, i, hi, rfl, hI⟩ hZ hE hM h1 h2
      exact hfits Z m0 m i hi hI hZ hE hM h1 h2
  refine TW5.loop c hc hb (fun _ m i m' => Inv m i m') (fun _ i => g i)
    (by rintro xs m - ⟨rfl, hm⟩; exact h0 m hm)
    (by
      rintro xs m i m' - ⟨rfl, -⟩ hi hI
      rw [hcK] at hi
      exact ⟨⟨m, i, hi, rfl, hI⟩, by rw [hidx], (hrun m m' i hi hI).2⟩)
    (by rintro xs m - ⟨rfl, -⟩; rw [hcK])
    (by rintro xs m - ⟨rfl, -⟩; rw [hcK]; simp)
    (fun _ _ _ _ _ _ => le_refl _) hcB

/--  **A loop of a body with fixed parameters**, keeping the heap invariant `P` (`loopTwin`). -/
theorem loopT {body : LProg} {k : ℕ} (ps : List ℤ) (hps : ps.length = k) (P : Mem → Prop) (K : ℕ)
    (g : ℕ → List ℤ) (Wb Bb : ℕ) (hws : body.WS (k + 1)) (hlit : body.lmax ≤ Bb)
    (hP : ∀ m i, i < K → P m → P (body.run (ps ++ [(i : ℤ)]) m))
    (hrun : ∀ m i, i < K → P m → (body.run (ps ++ [(i : ℤ)]) m).buf = m.buf ++ g i)
    (hwork : ∀ m i, i < K → P m → body.work (ps ++ [(i : ℤ)]) m ≤ Wb)
    (hfits : ∀ Z m i, i < K → P m → Bb ≤ Z → EnvB Z (ps ++ [(i : ℤ)]) → MemB Z m →
      m.buf.length + Wb < 2 ^ Z → m.heap.length + Wb < 2 ^ Z → body.Fits Z (ps ++ [(i : ℤ)]) m)
    (c : Atom) (hc : c.WS k) (hcK : (c.ev ps).toNat = K) :
    IsTwin (.loop c body) k (fun ys m => ys = ps ∧ P m) (fun _ _ => (List.range K).flatMap g)
      (fun _ => 2 + K * (Wb + 2)) (fun _ => Bb) := by
  have hb : IsTwin body (k + 1) (fun ys m => (∃ i, i < K ∧ ys = ps ++ [(i : ℤ)]) ∧ P m)
      (fun ys _ => g (ys.getD k 0).toNat) (fun _ => Wb) (fun _ => Bb) := by
    refine isTwin_of hws ?_ ?_ ?_ (fun _ => hlit)
    · rintro ys m - ⟨⟨i, hi, rfl⟩, hm⟩
      rw [hrun m i hi hm, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hps]
      simp
    · rintro ys m - ⟨⟨i, hi, rfl⟩, hm⟩
      exact hwork m i hi hm
    · rintro Z ys m - ⟨⟨i, hi, rfl⟩, hm⟩ hZ hE hM h1 h2
      exact hfits Z m i hi hm hZ hE hM h1 h2
  have h := IsTwin.loop hb c hc (fun _ => K) (fun _ => Wb) (pre := fun ys m => ys = ps ∧ P m)
    (by rintro xs m - ⟨rfl, -⟩; exact hcK)
    (by rintro xs m i - ⟨rfl, hm⟩ hi; exact ⟨⟨i, hi, rfl⟩, hm⟩)
    (by rintro xs m i - ⟨rfl, hm⟩ hi; exact ⟨rfl, hP m i hi hm⟩)
    (fun _ _ _ _ _ _ => le_refl _) (fun _ => Bb) (fun _ _ _ _ _ _ => le_refl _)
  refine h.mono (fun _ _ _ hp => hp) ?_ (fun _ => le_refl _) (fun _ => le_refl _)
  rintro xs m - ⟨rfl, -⟩
  refine List.flatMap_congr fun i _ => ?_
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hps]
  simp

/-! ### Environments -/

theorem getD_app_lt {env : List ℤ} {d i : ℕ} (hd : env.length = d) (h : i < d) (l : List ℤ) :
    (env ++ l).getD i 0 = env.getD i 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (show i < env.length by omega)]

theorem getD_app_at {env : List ℤ} {d : ℕ} (hd : env.length = d) (k : ℕ) (l : List ℤ) :
    (env ++ l).getD (d + k) 0 = l.getD k 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right (show env.length ≤ d + k by omega), hd]

theorem getD_app_at0 {env : List ℤ} {d : ℕ} (hd : env.length = d) (l : List ℤ) :
    (env ++ l).getD d 0 = l.getD 0 0 := by
  simpa using getD_app_at hd 0 l

theorem natAbs_lt2 {x : ℤ} {Z : ℕ} (h1 : -((2 : ℤ) ^ Z) < x) (h2 : x < (2 : ℤ) ^ Z) : x.natAbs < 2 ^ Z := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.IBC.LP.W5q.nab', *]


theorem natAbs01_lt {Z : ℕ} (hZ : 1 ≤ Z) {x : ℤ} (hx : x = 0 ∨ x = 1) : x.natAbs < 2 ^ Z := by
  have : 2 ≤ 2 ^ Z := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ Z := Nat.pow_le_pow_right (by norm_num) hZ
  rcases hx with rfl | rfl
  · simp
  · simp; omega

theorem pow_cast (Z : ℕ) : ((2 ^ Z : ℕ) : ℤ) = (2 : ℤ) ^ Z := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.Prm.cast_two_pow, *]

/-! ### The operand -/

/-- **The value of an operand**: `cur + o` for `o < 0`, `o` for `o < nIn`, else the table cell. -/
def rvF (b : Bool) (o c nn ba : ℤ) (m : Mem) : ℤ :=
  if o < 0 then c + o else if o < nn then o else (if b then m.buf else m.heap).getD (ba + (o - nn)).toNat 0

/-- The operand sub-program costs at most `10`, on any environment. -/
theorem rvAt_work' (b : Bool) (d io ic inn ib : ℕ) (env : List ℤ) (m : Mem) :
    (rvAt b d io ic inn ib).work env m ≤ 10 := by
  cases b <;> simp only [rvAt, LProg.work, ↓reduceIte, Bool.false_eq_true] <;> split_ifs <;> omega

section Rv

variable (b : Bool) {d io ic inn ib : ℕ} {env : List ℤ} (hd : env.length = d) (h1 : io < d) (h2 : ic < d)
  (h3 : inn < d) (h4 : ib < d) (m : Mem)
include hd h1 h2 h3 h4

set_option linter.unusedSimpArgs false in
theorem rvAt_run :
    (rvAt b d io ic inn ib).run env m =
      ⟨m.buf ++ [rvF b (env.getD io 0) (env.getD ic 0) (env.getD inn 0) (env.getD ib 0) m], m.heap⟩ := by
  obtain ⟨o, eo⟩ : ∃ o, env.getD io 0 = o := ⟨_, rfl⟩
  obtain ⟨c, ec⟩ : ∃ c, env.getD ic 0 = c := ⟨_, rfl⟩
  obtain ⟨nn, en⟩ : ∃ nn, env.getD inn 0 = nn := ⟨_, rfl⟩
  obtain ⟨ba, eb⟩ : ∃ ba, env.getD ib 0 = ba := ⟨_, rfl⟩
  by_cases ho : o < 0
  · cases b <;> simp only [rvAt, rvF, LProg.run, Atom.ev, Op.app, List.append_assoc, List.cons_append, List.nil_append, getD_app_lt hd h1, getD_app_lt hd h2, getD_app_lt hd h3, getD_app_lt hd h4, getD_app_at0 hd, getD_app_at hd, List.getD_cons_zero, List.getD_cons_succ, ite_true, ite_false, ne_eq, one_ne_zero, not_false_eq_true, not_true_eq_false, eq_self_iff_true, Bool.false_eq_true, ↓reduceIte, eo, ec, en, eb, ho]
  · by_cases hn : o < nn
    · cases b <;> simp only [rvAt, rvF, LProg.run, Atom.ev, Op.app, List.append_assoc, List.cons_append, List.nil_append, getD_app_lt hd h1, getD_app_lt hd h2, getD_app_lt hd h3, getD_app_lt hd h4, getD_app_at0 hd, getD_app_at hd, List.getD_cons_zero, List.getD_cons_succ, ite_true, ite_false, ne_eq, one_ne_zero, not_false_eq_true, not_true_eq_false, eq_self_iff_true, Bool.false_eq_true, ↓reduceIte, eo, ec, en, eb, ho, hn]
    · cases b <;> simp only [rvAt, rvF, LProg.run, Atom.ev, Op.app, List.append_assoc, List.cons_append, List.nil_append, getD_app_lt hd h1, getD_app_lt hd h2, getD_app_lt hd h3, getD_app_lt hd h4, getD_app_at0 hd, getD_app_at hd, List.getD_cons_zero, List.getD_cons_succ, ite_true, ite_false, ne_eq, one_ne_zero, not_false_eq_true, not_true_eq_false, eq_self_iff_true, Bool.false_eq_true, ↓reduceIte, eo, ec, en, eb, ho, hn]


set_option linter.unusedSimpArgs false in
theorem rvAt_fits (Z : ℕ) (hZ : 1 ≤ Z) (hB : m.buf.length + 1 < 2 ^ Z)
    (hL : (if b then m.buf else m.heap).length < 2 ^ Z)
    (ho : (env.getD io 0).natAbs < 2 ^ Z) (hc0 : 0 ≤ env.getD ic 0) (hc : (env.getD ic 0).natAbs < 2 ^ Z)
    (hb0 : 0 ≤ env.getD ib 0)
    (hr : 0 ≤ env.getD io 0 → env.getD inn 0 ≤ env.getD io 0 →
      env.getD ib 0 + (env.getD io 0 - env.getD inn 0) < ((if b then m.buf else m.heap).length : ℤ)) :
    (rvAt b d io ic inn ib).Fits Z env m := by
  obtain ⟨o, eo⟩ : ∃ o, env.getD io 0 = o := ⟨_, rfl⟩
  obtain ⟨c, ec⟩ : ∃ c, env.getD ic 0 = c := ⟨_, rfl⟩
  obtain ⟨nn, en⟩ : ∃ nn, env.getD inn 0 = nn := ⟨_, rfl⟩
  obtain ⟨ba, eb⟩ : ∃ ba, env.getD ib 0 = ba := ⟨_, rfl⟩
  rw [eo] at ho hr
  rw [ec] at hc0 hc
  rw [en] at hr
  rw [eb] at hb0 hr
  have ho' : -((2 : ℤ) ^ Z) < o ∧ o < (2 : ℤ) ^ Z := by
    rw [← pow_cast]; constructor <;> omega
  have hc' : c < (2 : ℤ) ^ Z := by rw [← pow_cast]; omega
  have hL' : (((if b then m.buf else m.heap).length : ℕ) : ℤ) < (2 : ℤ) ^ Z := by
    rw [← pow_cast]; exact_mod_cast hL
  have hB1 : m.buf.length + 1 < 2 ^ Z := hB
  by_cases hoz : o < 0
  · cases b <;> simp only [rvAt, LProg.Fits, LProg.run, Atom.ev, Op.app, List.append_assoc, List.cons_append, List.nil_append, getD_app_lt hd h1, getD_app_lt hd h2, getD_app_lt hd h3, getD_app_lt hd h4, getD_app_at0 hd, getD_app_at hd, List.getD_cons_zero, List.getD_cons_succ, ite_true, ite_false, ne_eq, one_ne_zero, not_false_eq_true, not_true_eq_false, eq_self_iff_true, Bool.false_eq_true, ↓reduceIte, eo, ec, en, eb, hoz] <;>
      exact ⟨natAbs01_lt hZ (by simp), natAbs_lt2 (by omega) (by omega), hB1⟩
  · by_cases hn : o < nn
    · cases b <;> simp only [rvAt, LProg.Fits, LProg.run, Atom.ev, Op.app, List.append_assoc, List.cons_append, List.nil_append, getD_app_lt hd h1, getD_app_lt hd h2, getD_app_lt hd h3, getD_app_lt hd h4, getD_app_at0 hd, getD_app_at hd, List.getD_cons_zero, List.getD_cons_succ, ite_true, ite_false, ne_eq, one_ne_zero, not_false_eq_true, not_true_eq_false, eq_self_iff_true, Bool.false_eq_true, ↓reduceIte, eo, ec, en, eb, hoz, hn] <;>
        exact ⟨natAbs01_lt hZ (by simp), natAbs01_lt hZ (by simp), hB1⟩
    · have hr' := hr (by omega) (by omega)
      cases b
      · simp only [Bool.false_eq_true, ite_false] at hr' hL'
        simp only [rvAt, LProg.Fits, LProg.run, Atom.ev, Op.app, List.append_assoc, List.cons_append, List.nil_append, getD_app_lt hd h1, getD_app_lt hd h2, getD_app_lt hd h3, getD_app_lt hd h4, getD_app_at0 hd, getD_app_at hd, List.getD_cons_zero, List.getD_cons_succ, ite_true, ite_false, ne_eq, one_ne_zero, not_false_eq_true, not_true_eq_false, eq_self_iff_true, Bool.false_eq_true, ↓reduceIte, eo, ec, en, eb, hoz, hn]
        exact ⟨natAbs01_lt hZ (by simp), natAbs01_lt hZ (by simp), natAbs_lt2 (by omega) (by omega),
          natAbs_lt2 (by omega) (by omega), by omega, hB1⟩
      · simp only [ite_true] at hr' hL'
        simp only [rvAt, LProg.Fits, LProg.run, Atom.ev, Op.app, List.append_assoc, List.cons_append, List.nil_append, getD_app_lt hd h1, getD_app_lt hd h2, getD_app_lt hd h3, getD_app_lt hd h4, getD_app_at0 hd, getD_app_at hd, List.getD_cons_zero, List.getD_cons_succ, ite_true, ite_false, ne_eq, one_ne_zero, not_false_eq_true, not_true_eq_false, eq_self_iff_true, Bool.false_eq_true, ↓reduceIte, eo, ec, en, eb, hoz, hn]
        exact ⟨natAbs01_lt hZ (by simp), natAbs01_lt hZ (by simp), natAbs_lt2 (by omega) (by omega),
          natAbs_lt2 (by omega) (by omega), by omega, hB1⟩

end Rv

end TW19

end TwinLX

end LinearQuerySynthesis

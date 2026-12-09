import LinearQuerySynthesis.Consistency.SubcubicWriter.W5m.G1cChain

set_option autoImplicit false

/-! Supporting definitions and lemmas (`Step`, `stepsP`, `Step.val`, `sched`, `StepsWS`, `StepsAdr`, ...). -/

namespace LinearQuerySynthesis.RandomSubcubic.HornerTwin

open IBC IBC.LP IBC.LP.TW5

/-- One straight-line step: bind an operation, or bind a heap cell. -/
inductive Step where
  | b (o : Op) (a c : Atom)
  | h (a : Atom)

/-- Steps, then a body. -/
def stepsP : List Step → LProg → LProg
  | [], body => body
  | .b o a c :: st, body => .bind o a c (stepsP st body)
  | .h a :: st, body => .hget a (stepsP st body)

/-- The value bound by one step. -/
def Step.val (m : Mem) (xs : List ℤ) : Step → ℤ
  | .b o a c => o.app (a.ev xs) (c.ev xs)
  | .h a => m.heap.getD (a.ev xs).toNat 0

/-- The parameters after the steps. -/
def sched (m : Mem) : List ℤ → List Step → List ℤ
  | xs, [] => xs
  | xs, st :: sts => sched m (xs ++ [st.val m xs]) sts

/-- Every operand is bound. -/
def StepsWS : ℕ → List Step → Prop
  | _, [] => True
  | k, .b _ a c :: st => a.WS k ∧ c.WS k ∧ StepsWS (k + 1) st
  | k, .h a :: st => a.WS k ∧ StepsWS (k + 1) st

/-- Every heap read is inside the heap. -/
def StepsAdr (m : Mem) : List ℤ → List Step → Prop
  | _, [] => True
  | xs, .b o a c :: st => StepsAdr m (xs ++ [Step.val m xs (.b o a c)]) st
  | xs, .h a :: st => (a.ev xs).toNat < m.heap.length ∧ StepsAdr m (xs ++ [Step.val m xs (.h a)]) st

/-- The work of the steps. -/
def stepsW : List Step → ℕ
  | [] => 0
  | .b _ _ _ :: st => 1 + stepsW st
  | .h _ :: st => 2 + stepsW st

theorem sched_prefix (m : Mem) : ∀ (xs : List ℤ) (st : List Step), ∃ t, sched m xs st = xs ++ t
  | xs, [] => ⟨[], by simp [sched]⟩
  | xs, s :: st => by
    obtain ⟨t, ht⟩ := sched_prefix m (xs ++ [s.val m xs]) st
    exact ⟨s.val m xs :: t, by simp [sched, ht]⟩

/-- **Straight-line steps are a twin** when the body is one on the extended parameters. -/
theorem steps_twin : ∀ (st : List Step) {k : ℕ} {body : LProg} {preB pre : List ℤ → Mem → Prop}
    {outB out : List ℤ → Mem → List ℤ} {WB BB W B : List ℤ → ℕ},
    StepsWS k st → IsTwin body (k + st.length) preB outB WB BB →
    (∀ xs m, xs.length = k → pre xs m → preB (sched m xs st) m ∧ out xs m = outB (sched m xs st) m ∧
      stepsW st + WB (sched m xs st) ≤ W xs ∧ BB (sched m xs st) ≤ B xs ∧ StepsAdr m xs st) →
    (∀ Z xs m, xs.length = k → pre xs m → B xs ≤ Z → EnvB Z xs → MemB Z m → EnvB Z (sched m xs st)) →
    IsTwin (stepsP st body) k pre out W B
  | [], k, body, preB, pre, outB, out, WB, BB, W, B, _, hT, hs, _ =>
    weaken hT (fun xs m hk hp => (hs xs m hk hp).1) (fun xs m hk hp => ((hs xs m hk hp).2.1).symm)
      (fun xs m hk hp => by have := (hs xs m hk hp).2.2.1; simpa [sched, stepsW] using this)
      (fun xs m hk hp => (hs xs m hk hp).2.2.2.1)
  | s :: st, k, body, preB, pre, outB, out, WB, BB, W, B, hws, hT, hs, hE => by
    have hT' : IsTwin body (k + 1 + st.length) preB outB WB BB := by
      have e : k + (s :: st).length = k + 1 + st.length := by simp; omega
      rw [e] at hT; exact hT
    have IH := steps_twin st (k := k + 1) (body := body) (preB := preB)
      (pre := fun ys m => ys.length = k + 1 ∧ ys = ys.take k ++ [s.val m (ys.take k)] ∧ pre (ys.take k) m)
      (out := fun ys m => out (ys.take k) m) (W := fun ys => W (ys.take k) - (stepsW [s]))
      (B := fun ys => B (ys.take k))
      (by cases s <;> simp only [StepsWS] at hws <;> [exact hws.2.2; exact hws.2]) hT' ?_ ?_
    · cases s with
      | b o a c =>
        obtain ⟨ha, hc, -⟩ := hws
        refine bind o a c ha hc IH ?_ ?_ ?_ ?_ ?_
        · intro xs m hk hp
          have e : (xs ++ [o.app (a.ev xs) (c.ev xs)]).take k = xs := by simp [hk]
          refine ⟨by simp [hk], ?_, ?_⟩ <;> rw [e]
          · rfl
          · exact hp
        · intro xs m hk _
          show out xs m = out ((xs ++ [o.app (a.ev xs) (c.ev xs)]).take k) m
          simp [hk]
        · intro xs m hk hp
          have := (hs xs m hk hp).2.2.1
          show 1 + (W ((xs ++ [o.app (a.ev xs) (c.ev xs)]).take k) - stepsW [Step.b o a c]) ≤ W xs
          simp only [List.take_left' hk, stepsW] at this ⊢
          omega
        · intro xs m hk _
          show B ((xs ++ [o.app (a.ev xs) (c.ev xs)]).take k) ≤ B xs
          simp [hk]
        · intro Z xs m hk hp hB hEx hM _ _
          have hc' := hE Z xs m hk hp hB hEx hM
          obtain ⟨t, ht⟩ := sched_prefix m (xs ++ [Step.val m xs (.b o a c)]) st
          have hc2 : EnvB Z (sched m (xs ++ [Step.val m xs (.b o a c)]) st) := hc'
          rw [ht] at hc2
          exact hc2 _ (by simp [Step.val])
      | h a =>
        obtain ⟨ha, -⟩ := hws
        refine hget a ha IH ?_ ?_ ?_ ?_ ?_
        · intro xs m hk hp
          have e : (xs ++ [m.heap.getD (a.ev xs).toNat 0]).take k = xs := by simp [hk]
          refine ⟨by simp [hk], ?_, ?_⟩ <;> rw [e]
          · rfl
          · exact hp
        · intro xs m hk _
          show out xs m = out ((xs ++ [m.heap.getD (a.ev xs).toNat 0]).take k) m
          simp [hk]
        · intro xs m hk hp
          have := (hs xs m hk hp).2.2.1
          show 2 + (W ((xs ++ [m.heap.getD (a.ev xs).toNat 0]).take k) - stepsW [Step.h a]) ≤ W xs
          simp only [List.take_left' hk, stepsW] at this ⊢
          omega
        · intro xs m hk _
          show B ((xs ++ [m.heap.getD (a.ev xs).toNat 0]).take k) ≤ B xs
          simp [hk]
        · intro xs m hk hp
          exact ((hs xs m hk hp).2.2.2.2).1
    · intro ys m hk hp
      obtain ⟨_, hy, hp⟩ := hp
      have := hs (ys.take k) m (by simp [hk]) hp
      have hc : sched m (ys.take k) (s :: st) = sched m ys st := by
        show sched m (ys.take k ++ [s.val m (ys.take k)]) st = sched m ys st
        rw [← hy]
      rw [hc] at this
      refine ⟨this.1, this.2.1, ?_, this.2.2.2.1, ?_⟩
      · have := this.2.2.1
        cases s <;> simp only [stepsW] at this ⊢ <;> omega
      · have h5 := this.2.2.2.2
        cases s with
        | b o a c =>
          simp only [StepsAdr] at h5
          rwa [← hy] at h5
        | h a =>
          simp only [StepsAdr] at h5
          rw [← hy] at h5
          exact h5.2
    · intro Z ys m hk hp hB hEy hM
      obtain ⟨_, hy, hp⟩ := hp
      have hEx : EnvB Z (ys.take k) := by
        rw [hy] at hEy; exact envB_of_prefix hEy
      have := hE Z (ys.take k) m (by simp [hk]) hp hB hEx hM
      have hc : sched m (ys.take k) (s :: st) = sched m ys st := by
        show sched m (ys.take k ++ [s.val m (ys.take k)]) st = sched m ys st
        rw [← hy]
      rwa [hc] at this

end LinearQuerySynthesis.RandomSubcubic.HornerTwin

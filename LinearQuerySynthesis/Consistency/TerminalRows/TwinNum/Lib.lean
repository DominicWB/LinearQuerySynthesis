import LinearQuerySynthesis.Consistency.TerminalRows.TW5.Glue
import LinearQuerySynthesis.Consistency.TerminalRows.W3i.TwinComb
set_option autoImplicit false

/-!
Built only from proved combinators (`Glue`: `seq`, `bind`, `hget`, `hlen`, `push`, `loop`,
`weaken`; `TwinGlue`).

* `letsP L body`: the binders `L` (one machine operation each), then `body`; `letsEnv L xs` the
  environment they leave; **`lets_twin`**.
* `stLoopP`: a loop whose state is the last two heap cells: push `x₀, y₀`; `c` times read the last
  two cells `x, y`, run binders and push the two new cells; read the last two cells and run `body`.
  **`stLoop_twin`**: the body sees `x, y` of the `c`-th iterate of the step map.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

namespace TN

open Exec Gen

/-! ### Straight-line programs -/

/-- One binder: an operation and its two operands. -/
abbrev Stp : Type := Op × Atom × Atom

/-- The binders `L`, then `body`. -/
def letsP : List Stp → LProg → LProg
  | [], body => body
  | (o, a, b) :: L, body => .bind o a b (letsP L body)

/-- The environment after the binders. -/
def letsEnv : List Stp → List ℤ → List ℤ
  | [], xs => xs
  | (o, a, b) :: L, xs => letsEnv L (xs ++ [o.app (a.ev xs) (b.ev xs)])

/-- The binders are well scoped from depth `k`. -/
def LetsWS : ℕ → List Stp → Prop
  | _, [] => True
  | k, (_, a, b) :: L => a.WS k ∧ b.WS k ∧ LetsWS (k + 1) L

theorem letsEnv_prefix : ∀ (L : List Stp) (xs : List ℤ), ∃ t, letsEnv L xs = xs ++ t
  | [], xs => ⟨[], by simp [letsEnv]⟩
  | (o, a, b) :: L, xs => by
    obtain ⟨t, ht⟩ := letsEnv_prefix L (xs ++ [o.app (a.ev xs) (b.ev xs)])
    exact ⟨o.app (a.ev xs) (b.ev xs) :: t, by simp [letsEnv, ht]⟩


theorem run_letsP : ∀ (L : List Stp) (body : LProg) (xs : List ℤ) (m : Mem),
    (letsP L body).run xs m = body.run (letsEnv L xs) m
  | [], _, _, _ => rfl
  | (_, _, _) :: L, body, _, m => run_letsP L body _ m

theorem take_snoc {k : ℕ} {xs : List ℤ} (hk : xs.length = k) (v : ℤ) : (xs ++ [v]).take k = xs := by
  subst hk; simp

/-- **A straight-line program.** -/
theorem lets_twin : ∀ (L : List Stp) {k : ℕ} {body : LProg} {pre preB : List ℤ → Prop}
    {outB : List ℤ → Mem → List ℤ} {WB BB : List ℤ → ℕ} (W B : List ℤ → ℕ),
    IsTwin body (k + L.length) (fun ys _ => preB ys) outB WB BB → LetsWS k L →
    (∀ xs, xs.length = k → pre xs → preB (letsEnv L xs)) →
    (∀ xs, xs.length = k → pre xs → L.length + WB (letsEnv L xs) ≤ W xs) →
    (∀ xs, xs.length = k → pre xs →
      BB (letsEnv L xs) ≤ B xs ∧ ∀ v ∈ (letsEnv L xs).drop k, v.natAbs < 2 ^ B xs) →
    IsTwin (letsP L body) k (fun xs _ => pre xs) (fun xs m => outB (letsEnv L xs) m) W B
  | [], k, body, pre, preB, outB, WB, BB, W, B, hb, _, hpre, hW, hB => by
    refine TW5.weaken (hb : IsTwin body k _ outB WB BB) (fun xs _ hk hp => hpre xs hk hp)
      (fun _ _ _ _ => rfl) (fun xs _ hk hp => ?_) (fun xs _ hk hp => (hB xs hk hp).1)
    have := hW xs hk hp
    simp only [List.length_nil, letsEnv] at this
    omega
  | (o, a, b) :: L, k, body, pre, preB, outB, WB, BB, W, B, hb, hws, hpre, hW, hB => by
    obtain ⟨ha, hb', hws'⟩ := hws
    have hb1 : IsTwin body (k + 1 + L.length) (fun ys _ => preB ys) outB WB BB := by
      have e : k + 1 + L.length = k + ((o, a, b) :: L).length := by simp; omega
      rw [e]; exact hb
    have ih := lets_twin L (k := k + 1) (pre := fun ys => ∃ xs, xs.length = k ∧ pre xs ∧
        ys = xs ++ [o.app (a.ev xs) (b.ev xs)])
      (fun ys => W (ys.take k) - 1) (fun ys => B (ys.take k)) hb1 hws'
      (fun ys _ ⟨xs, hk, hp, e⟩ => by subst e; exact hpre xs hk hp)
      (fun ys _ ⟨xs, hk, hp, e⟩ => by
        subst e
        have := hW xs hk hp
        simp only [List.length_cons, letsEnv] at this
        rw [take_snoc hk]
        omega)
      (fun ys _ ⟨xs, hk, hp, e⟩ => by
        subst e
        obtain ⟨h1, h2⟩ := hB xs hk hp
        refine ⟨by rw [take_snoc hk]; exact h1, fun v hv => ?_⟩
        rw [take_snoc hk]
        apply h2
        show v ∈ (letsEnv L (xs ++ [o.app (a.ev xs) (b.ev xs)])).drop k
        obtain ⟨t, ht⟩ := letsEnv_prefix L (xs ++ [o.app (a.ev xs) (b.ev xs)])
        rw [ht] at hv ⊢
        simp only [List.append_assoc, List.drop_append_of_le_length (by simp [hk] : k ≤ xs.length)] at hv ⊢
        have e2 : (xs ++ [o.app (a.ev xs) (b.ev xs)] ++ t).drop (k + 1) = t := by
          rw [List.drop_append_of_le_length (by simp [hk])]; simp [hk]
        rw [List.append_assoc] at e2
        rw [e2] at hv
        simp [hv])
    refine TW5.bind o a b ha hb' ih (fun xs _ hk hp => ⟨xs, hk, hp, rfl⟩) (fun _ _ _ _ => rfl)
      (fun xs _ hk hp => ?_) (fun xs _ hk hp => by simp only [take_snoc hk]; exact le_refl _)
      (fun Z xs _ hk hp hBZ _ _ _ _ => ?_)
    · have := hW xs hk hp
      simp only [take_snoc hk]
      simp only [List.length_cons] at this
      omega
    · obtain ⟨-, h2⟩ := hB xs hk hp
      have hv : o.app (a.ev xs) (b.ev xs) ∈ (letsEnv ((o, a, b) :: L) xs).drop k := by
        obtain ⟨t, ht⟩ := letsEnv_prefix L (xs ++ [o.app (a.ev xs) (b.ev xs)])
        show _ ∈ (letsEnv L _).drop k
        rw [ht, List.append_assoc, List.drop_append_of_le_length (by simp [hk])]
        simp
      exact lt_of_lt_of_le (h2 _ hv) (Nat.pow_le_pow_right (by norm_num) hBZ)

theorem work_letsP : ∀ (L : List Stp) (body : LProg) (xs : List ℤ) (m : Mem),
    (letsP L body).work xs m = L.length + body.work (letsEnv L xs) m
  | [], _, _, _ => by simp [letsP, letsEnv]
  | (_, _, _) :: L, body, _, m => by
    simp only [letsP, LProg.work, work_letsP L body _ m, letsEnv, List.length_cons]
    omega

theorem fits_letsP {Z : ℕ} : ∀ (L : List Stp) (body : LProg) (xs : List ℤ) (m : Mem),
    (∀ w ∈ (letsEnv L xs).drop xs.length, w.natAbs < 2 ^ Z) → body.Fits Z (letsEnv L xs) m →
    (letsP L body).Fits Z xs m
  | [], _, _, _, _, hb => hb
  | (o, a, b) :: L, body, xs, m, hv, hb => by
    refine ⟨?_, fits_letsP L body _ m (fun w hw => hv w ?_) hb⟩
    · apply hv
      obtain ⟨t, ht⟩ := letsEnv_prefix L (xs ++ [o.app (a.ev xs) (b.ev xs)])
      show _ ∈ (letsEnv L _).drop xs.length
      rw [ht, List.append_assoc, List.drop_left]
      simp
    · obtain ⟨t, ht⟩ := letsEnv_prefix L (xs ++ [o.app (a.ev xs) (b.ev xs)])
      show _ ∈ (letsEnv L _).drop xs.length
      rw [ht] at hw ⊢
      rw [List.append_assoc, List.drop_left]
      simp only [List.length_append, List.length_cons, List.length_nil] at hw
      rw [List.drop_left' (by simp)] at hw
      simp [hw]


theorem getD_app {xs l : List ℤ} {k : ℕ} (hk : xs.length = k) (j : ℕ) :
    (xs ++ l).getD (k + j) 0 = l.getD j 0 := by
  subst hk; simp [List.getD_eq_getElem?_getD, List.getElem?_append_right]

/-! ### Loops with the state on the heap top -/

/-- **The last two heap cells are `u, v`.** -/
def Last2 (m : Mem) (u v : ℤ) : Prop :=
  2 ≤ m.heap.length ∧ m.heap.getD (m.heap.length - 2) 0 = u ∧ m.heap.getD (m.heap.length - 1) 0 = v

theorem last2_push2 (m : Mem) (b : List ℤ) (u v : ℤ) : Last2 ⟨b, m.heap ++ [u, v]⟩ u v := by
  refine ⟨by simp, ?_, ?_⟩
  · simp [List.getD_eq_getElem?_getD]
  · simp [List.getD_eq_getElem?_getD]

/-- One step (counter at level `k`): read the last two heap cells (levels `k + 3`, `k + 5`), run the
binders `L`, push `fA` and `gA`. -/
def stepP (k : ℕ) (L : List Stp) (fA gA : Atom) : LProg :=
  .hlen (.bind .sub (.var (k + 1)) (.lit 2) (.hget (.var (k + 2))
    (.bind .add (.var (k + 2)) (.lit 1) (.hget (.var (k + 4))
      (letsP L (.seq (.push fA) (.push gA)))))))

/-- Read the last two heap cells (levels `k + 2`, `k + 4`), then `body`. -/
def read2P (k : ℕ) (body : LProg) : LProg :=
  .hlen (.bind .sub (.var k) (.lit 2) (.hget (.var (k + 1))
    (.bind .add (.var (k + 1)) (.lit 1) (.hget (.var (k + 3)) body))))

/-- **A loop with the state `x, y` on the heap top**: push `x₀, y₀`, `c` steps, read, `body`. -/
def stLoopP (k : ℕ) (x0 y0 c : Atom) (L : List Stp) (fA gA : Atom) (body : LProg) : LProg :=
  .seq (.push x0) (.seq (.push y0) (.seq (.loop c (stepP k L fA gA)) (read2P k body)))

/-- The environment of the binders of a step. -/
def stepEnv (xs : List ℤ) (i : ℕ) (h u v : ℤ) : List ℤ := xs ++ [(i : ℤ), h, h - 2, u, h - 2 + 1, v]

/-- The environment of the body after `read2P`. -/
def readEnv (xs : List ℤ) (h u v : ℤ) : List ℤ := xs ++ [h, h - 2, u, h - 2 + 1, v]

theorem run_stepP {k : ℕ} (L : List Stp) (fA gA : Atom) {xs : List ℤ} (hk : xs.length = k) (i : ℕ)
    {m : Mem} {u v : ℤ} (h2 : Last2 m u v) :
    (stepP k L fA gA).run (xs ++ [(i : ℤ)]) m =
      ⟨m.buf, m.heap ++ [fA.ev (letsEnv L (stepEnv xs i m.heap.length u v)),
        gA.ev (letsEnv L (stepEnv xs i m.heap.length u v))]⟩ := by
  obtain ⟨hl, hu, hv⟩ := h2
  have e1 : ((m.heap.length : ℤ) - 2).toNat = m.heap.length - 2 := by omega
  have e2 : ((m.heap.length : ℤ) - 2 + 1).toNat = m.heap.length - 1 := by omega
  simp only [stepP, LProg.run, Atom.ev, Op.app, List.append_assoc, List.cons_append, List.nil_append,
    getD_app hk, List.getD_cons_succ, List.getD_cons_zero, e1, e2, hu, hv, run_letsP, stepEnv]

theorem work_stepP {k : ℕ} (L : List Stp) (fA gA : Atom) (xs : List ℤ) (m : Mem) :
    (stepP k L fA gA).work xs m = 11 + L.length := by
  simp only [stepP, LProg.work, work_letsP]
  omega

theorem fits_stepP {k : ℕ} (L : List Stp) (fA gA : Atom) {xs : List ℤ} (hk : xs.length = k) (i : ℕ)
    {m : Mem} {u v : ℤ} (h2 : Last2 m u v) {Z : ℕ} (hZ : m.heap.length + 2 < 2 ^ Z)
    (hv : ∀ w ∈ (letsEnv L (stepEnv xs i m.heap.length u v)).drop (k + 6), w.natAbs < 2 ^ Z) :
    (stepP k L fA gA).Fits Z (xs ++ [(i : ℤ)]) m := by
  obtain ⟨hl, hu, hv'⟩ := h2
  have e1 : ((m.heap.length : ℤ) - 2).toNat = m.heap.length - 2 := by omega
  have e2 : ((m.heap.length : ℤ) - 2 + 1).toNat = m.heap.length - 1 := by omega
  simp only [stepP, LProg.Fits, Atom.ev, Op.app, List.append_assoc, List.cons_append, List.nil_append,
    getD_app hk, List.getD_cons_succ, List.getD_cons_zero, e1, e2, hu, hv']
  refine ⟨by omega, by omega, by omega, by omega, ?_⟩
  apply fits_letsP
  · intro w hw
    apply hv
    have e : (xs ++ [(i : ℤ), (m.heap.length : ℤ), (m.heap.length : ℤ) - 2, u,
        (m.heap.length : ℤ) - 2 + 1, v]).length = k + 6 := by simp [hk]
    simpa [stepEnv, e] using hw
  · simp only [LProg.Fits, LProg.run]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

/-- **One step is a twin** with no output; its precondition is the loop invariant. -/
theorem step_twin {k : ℕ} {L : List Stp} {fA gA : Atom} (hws : LetsWS (k + 6) L)
    (hf : fA.WS (k + 6 + L.length)) (hg : gA.WS (k + 6 + L.length))
    (P : List ℤ → Prop) (K : List ℤ → ℕ) (st : List ℤ → ℕ → ℤ × ℤ) (Bc : List ℤ → ℕ)
    (hBv : ∀ xs, xs.length = k → P xs → ∀ i < K xs, ∀ h : ℤ,
      ∀ w ∈ (letsEnv L (stepEnv xs i h (st xs i).1 (st xs i).2)).drop (k + 6), w.natAbs < 2 ^ Bc xs)
    (hlit : ∀ xs, P xs → (stepP k L fA gA).lmax < 2 ^ Bc xs) :
    IsTwin (stepP k L fA gA) (k + 1)
      (fun ys m => ∃ (xs : List ℤ) (i : ℕ), ys = xs ++ [(i : ℤ)] ∧ xs.length = k ∧ P xs ∧ i < K xs ∧
        Last2 m (st xs i).1 (st xs i).2)
      (fun _ _ => []) (fun _ => 11 + L.length) (fun ys => Bc (ys.take k)) where
  ws := by
    refine ⟨show k + 1 < k + 1 + 1 by omega, trivial, show k + 2 < k + 1 + 1 + 1 by omega,
      show k + 2 < k + 1 + 1 + 1 + 1 by omega, trivial, show k + 4 < k + 1 + 1 + 1 + 1 + 1 by omega, ?_⟩
    clear hlit hBv
    suffices h : ∀ (L : List Stp) (d : ℕ), LetsWS d L → fA.WS (d + L.length) → gA.WS (d + L.length) →
        (letsP L (.seq (.push fA) (.push gA))).WS d from h L (k + 1 + 1 + 1 + 1 + 1 + 1) (by simpa using hws)
          (by simpa using hf) (by simpa using hg)
    intro L
    induction L with
    | nil =>
      intro d _ h1 h2
      simp only [List.length_nil, Nat.add_zero] at h1 h2
      exact ⟨h1, h2⟩
    | cons s L ih =>
      intro d hw h1 h2
      obtain ⟨o, a, b⟩ := s
      have e : d + ((o, a, b) :: L).length = d + 1 + L.length := by simp; omega
      rw [e] at h1 h2
      exact ⟨hw.1, hw.2.1, ih (d + 1) hw.2.2 h1 h2⟩
  run ys m _ hp := by
    obtain ⟨xs, i, rfl, hk, -, -, h2⟩ := hp
    rw [run_stepP L fA gA hk i h2]
    simp
  work ys m _ _ := (work_stepP L fA gA ys m).le
  fits Z ys m _ hp hBZ hE hM _ h2' := by
    obtain ⟨xs, i, rfl, hk, hP, hi, h2⟩ := hp
    rw [take_snoc hk] at hBZ
    have F : (stepP k L fA gA).Fits Z (xs ++ [(i : ℤ)]) m :=
      fits_stepP L fA gA hk i h2 (by omega) (fun w hw =>
        lt_of_lt_of_le (hBv xs hk hP i hi _ w hw) (Nat.pow_le_pow_right (by norm_num) hBZ))
    refine ⟨F, memB_run _ _ m (lit_of_lmax _ ?_) hE hM F⟩
    exact lt_of_lt_of_le (hlit xs hP) (Nat.pow_le_pow_right (by norm_num) hBZ)

theorem run_read2P {k : ℕ} (body : LProg) {xs : List ℤ} (hk : xs.length = k) {m : Mem} {u v : ℤ}
    (h2 : Last2 m u v) : (read2P k body).run xs m = body.run (readEnv xs m.heap.length u v) m := by
  obtain ⟨hl, hu, hv⟩ := h2
  have e1 : ((m.heap.length : ℤ) - 2).toNat = m.heap.length - 2 := by omega
  have e2 : ((m.heap.length : ℤ) - 2 + 1).toNat = m.heap.length - 1 := by omega
  have g0 : (xs ++ [(m.heap.length : ℤ)]).getD k 0 = m.heap.length := by
    simpa using getD_app (l := [(m.heap.length : ℤ)]) hk 0
  simp only [read2P, LProg.run, Atom.ev, Op.app, List.append_assoc, List.cons_append, List.nil_append,
    getD_app hk, List.getD_cons_succ, List.getD_cons_zero, e1, e2, hu, hv, readEnv, g0]

theorem work_read2P {k : ℕ} (body : LProg) {xs : List ℤ} (hk : xs.length = k) {m : Mem} {u v : ℤ}
    (h2 : Last2 m u v) : (read2P k body).work xs m = 7 + body.work (readEnv xs m.heap.length u v) m := by
  obtain ⟨hl, hu, hv⟩ := h2
  have e1 : ((m.heap.length : ℤ) - 2).toNat = m.heap.length - 2 := by omega
  have e2 : ((m.heap.length : ℤ) - 2 + 1).toNat = m.heap.length - 1 := by omega
  have g0 : (xs ++ [(m.heap.length : ℤ)]).getD k 0 = m.heap.length := by
    simpa using getD_app (l := [(m.heap.length : ℤ)]) hk 0
  simp only [read2P, LProg.work, Atom.ev, Op.app, List.append_assoc, List.cons_append, List.nil_append,
    getD_app hk, List.getD_cons_succ, List.getD_cons_zero, e1, e2, hu, hv, readEnv, g0]
  omega

theorem fits_read2P {k : ℕ} (body : LProg) {xs : List ℤ} (hk : xs.length = k) {m : Mem} {u v : ℤ}
    (h2 : Last2 m u v) {Z : ℕ} (hZ : m.heap.length < 2 ^ Z)
    (hb : body.Fits Z (readEnv xs m.heap.length u v) m) : (read2P k body).Fits Z xs m := by
  obtain ⟨hl, hu, hv⟩ := h2
  have e1 : ((m.heap.length : ℤ) - 2).toNat = m.heap.length - 2 := by omega
  have e2 : ((m.heap.length : ℤ) - 2 + 1).toNat = m.heap.length - 1 := by omega
  have g0 : (xs ++ [(m.heap.length : ℤ)]).getD k 0 = m.heap.length := by
    simpa using getD_app (l := [(m.heap.length : ℤ)]) hk 0
  simp only [read2P, LProg.Fits, Atom.ev, Op.app, List.append_assoc, List.cons_append, List.nil_append,
    getD_app hk, List.getD_cons_succ, List.getD_cons_zero, e1, e2, hu, hv, g0]
  refine ⟨by omega, by omega, by omega, by omega, ?_⟩
  simpa [readEnv] using hb

theorem envB_append {Z : ℕ} {xs l : List ℤ} (hE : EnvB Z xs) (hl : ∀ x ∈ l, x.natAbs < 2 ^ Z) :
    EnvB Z (xs ++ l) := by
  intro x hx
  rcases List.mem_append.1 hx with h | h
  · exact hE x h
  · exact hl x h

/-- **Reading the last two heap cells** into the environment. -/
theorem read2_twin {k : ℕ} {body : LProg} {preB : List ℤ → Prop} {outB : List ℤ → Mem → List ℤ}
    {WB BB : List ℤ → ℕ} (hb : IsTwin body (k + 5) (fun ys _ => preB ys) outB WB BB)
    (P : List ℤ → Prop) (U V : List ℤ → ℤ)
    (hpre : ∀ xs h, xs.length = k → P xs → preB (readEnv xs h (U xs) (V xs)))
    (O : List ℤ → List ℤ) (hO : ∀ xs h m, xs.length = k → P xs → outB (readEnv xs h (U xs) (V xs)) m = O xs)
    (W B : List ℤ → ℕ) (hW : ∀ xs h, xs.length = k → P xs → 7 + WB (readEnv xs h (U xs) (V xs)) ≤ W xs)
    (hB : ∀ xs h, xs.length = k → P xs → BB (readEnv xs h (U xs) (V xs)) ≤ B xs) :
    IsTwin (read2P k body) k (fun xs m => P xs ∧ Last2 m (U xs) (V xs)) (fun xs _ => O xs) W B where
  ws := ⟨show k < k + 1 by omega, trivial, show k + 1 < k + 1 + 1 by omega,
    show k + 1 < k + 1 + 1 + 1 by omega, trivial, show k + 3 < k + 1 + 1 + 1 + 1 by omega, hb.ws⟩
  run xs m hk hp := by
    rw [run_read2P body hk hp.2, hb.run _ m (by simp [readEnv, hk]) (hpre xs _ hk hp.1), hO xs _ m hk hp.1]
  work xs m hk hp := by
    rw [work_read2P body hk hp.2]
    have := hb.work (readEnv xs (m.heap.length : ℤ) (U xs) (V xs)) m (by simp [readEnv, hk])
      (hpre xs _ hk hp.1)
    have := hW xs (m.heap.length : ℤ) hk hp.1
    omega
  fits Z xs m hk hp hBZ hE hM h1 h2 := by
    have hw := hW xs (m.heap.length : ℤ) hk hp.1
    obtain ⟨hl, hu, hv⟩ := hp.2
    have hlen : m.heap.length < 2 ^ Z := hM.2.2.2
    have hE' : EnvB Z (readEnv xs m.heap.length (U xs) (V xs)) := by
      apply envB_append hE
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · simp; omega
      · omega
      · rw [← hu]; exact getD_lt_of hM.2.1 _
      · omega
      · rw [← hv]; exact getD_lt_of hM.2.1 _
    obtain ⟨F, M⟩ := hb.fits Z _ m (by simp [readEnv, hk]) (hpre xs _ hk hp.1)
      ((hB xs _ hk hp.1).trans hBZ) hE' hM (by omega) (by omega)
    refine ⟨fits_read2P body hk ⟨hl, hu, hv⟩ hlen F, ?_⟩
    rw [run_read2P body hk ⟨hl, hu, hv⟩]
    exact M

/-- The last heap cell is `u`. -/
def Last1 (m : Mem) (u : ℤ) : Prop := 1 ≤ m.heap.length ∧ m.heap.getD (m.heap.length - 1) 0 = u

theorem iter_last2 {k : ℕ} (L : List Stp) (fA gA : Atom) {xs : List ℤ} (hk : xs.length = k)
    (K : ℕ) (st : ℕ → ℤ × ℤ)
    (hst : ∀ i < K, ∀ h : ℤ, (fA.ev (letsEnv L (stepEnv xs i h (st i).1 (st i).2)),
      gA.ev (letsEnv L (stepEnv xs i h (st i).1 (st i).2))) = st (i + 1)) :
    ∀ r i m, i + r = K → Last2 m (st i).1 (st i).2 →
      Last2 (iterM (fun i m' => (stepP k L fA gA).run (xs ++ [(i : ℤ)]) m') i r m) (st K).1 (st K).2
  | 0, i, m, h, h2 => by simp only [Nat.add_zero] at h; subst h; exact h2
  | r + 1, i, m, h, h2 => by
    simp only [iterM]
    apply iter_last2 L fA gA hk K st hst r (i + 1) _ (by omega)
    rw [run_stepP L fA gA hk i h2, ← hst i (by omega) (m.heap.length : ℤ)]
    exact last2_push2 m m.buf _ _

/-- **A loop with the state on the heap top is a twin**: the body sees the state `st xs K` after
`K` steps. -/
theorem stLoop_twin {k : ℕ} {x0 y0 c fA gA : Atom} {L : List Stp} {body : LProg}
    {P preB : List ℤ → Prop} {outB : List ℤ → Mem → List ℤ} {WB BB : List ℤ → ℕ}
    (hb : IsTwin body (k + 5) (fun ys _ => preB ys) outB WB BB)
    (hx0 : x0.WS k) (hy0 : y0.WS k) (hc : c.WS k) (hcl : c.lmax = 0)
    (hws : LetsWS (k + 6) L) (hf : fA.WS (k + 6 + L.length)) (hg : gA.WS (k + 6 + L.length))
    (K : List ℤ → ℕ) (st : List ℤ → ℕ → ℤ × ℤ) (Bc : List ℤ → ℕ)
    (hK : ∀ xs, xs.length = k → P xs → (c.ev xs).toNat = K xs)
    (h0 : ∀ xs, xs.length = k → P xs → st xs 0 = (x0.ev xs, y0.ev xs))
    (hst : ∀ xs, xs.length = k → P xs → ∀ i < K xs, ∀ h : ℤ,
      (fA.ev (letsEnv L (stepEnv xs i h (st xs i).1 (st xs i).2)),
        gA.ev (letsEnv L (stepEnv xs i h (st xs i).1 (st xs i).2))) = st xs (i + 1))
    (hBv : ∀ xs, xs.length = k → P xs → ∀ i < K xs, ∀ h : ℤ,
      ∀ w ∈ (letsEnv L (stepEnv xs i h (st xs i).1 (st xs i).2)).drop (k + 6), w.natAbs < 2 ^ Bc xs)
    (hlit : ∀ xs, P xs → x0.lmax ≤ Bc xs ∧ y0.lmax ≤ Bc xs ∧ (stepP k L fA gA).lmax < 2 ^ Bc xs)
    (hpre : ∀ xs h, xs.length = k → P xs → preB (readEnv xs h (st xs (K xs)).1 (st xs (K xs)).2))
    (O : List ℤ → List ℤ)
    (hO : ∀ xs h m, xs.length = k → P xs → outB (readEnv xs h (st xs (K xs)).1 (st xs (K xs)).2) m = O xs)
    (W B : List ℤ → ℕ)
    (hW : ∀ xs h, xs.length = k → P xs →
      6 + K xs * (13 + L.length) + (7 + WB (readEnv xs h (st xs (K xs)).1 (st xs (K xs)).2)) ≤ W xs)
    (hB : ∀ xs h, xs.length = k → P xs →
      Bc xs ≤ B xs ∧ BB (readEnv xs h (st xs (K xs)).1 (st xs (K xs)).2) ≤ B xs) :
    IsTwin (stLoopP k x0 y0 c L fA gA body) k (fun xs _ => P xs) (fun xs _ => O xs) W B := by
  have hS := step_twin hws hf hg P K st Bc hBv (fun xs hp => (hlit xs hp).2.2)
  have hL : IsTwin (.loop c (stepP k L fA gA)) k
      (fun xs m => P xs ∧ Last2 m (st xs 0).1 (st xs 0).2) (fun _ _ => [])
      (fun xs => 2 + K xs * (13 + L.length)) Bc := by
    refine TW5.loop c hc hS (fun xs _ i m' => Last2 m' (st xs i).1 (st xs i).2) (fun _ _ => [])
      (fun xs m _ hp => hp.2) (fun xs m i m' hk hp hi hI => ?_) (fun _ _ _ _ => by simp)
      (fun xs m hk hp => ?_) (fun xs m i hk _ _ => by rw [take_snoc hk]) hcl
    · rw [hK xs hk hp.1] at hi
      refine ⟨⟨xs, i, rfl, hk, hp.1, hi, hI⟩, rfl, ?_⟩
      rw [run_stepP L fA gA hk i hI, ← hst xs hk hp.1 i hi (m'.heap.length : ℤ)]
      exact last2_push2 m' m'.buf _ _
    · rw [hK xs hk hp.1]
      simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
      have : K xs * (11 + L.length + 2) = K xs * (13 + L.length) := by ring_nf
      omega
  have hR := read2_twin hb P (fun xs => (st xs (K xs)).1) (fun xs => (st xs (K xs)).2) hpre O hO
    (fun xs => W xs - (6 + K xs * (13 + L.length))) B
    (fun xs h hk hp => by have := hW xs h hk hp; omega) (fun xs h hk hp => (hB xs h hk hp).2)
  have hLR := TW5.seq (pre := fun xs m => P xs ∧ Last2 m (st xs 0).1 (st xs 0).2) (out := fun xs _ => O xs)
    hL hR (fun xs m hk hp => ⟨hp, hp.1, ?_⟩) (fun xs m hk hp => by simp)
  · have hY := TW5.seq (pre := fun xs m => P xs ∧ Last1 m (x0.ev xs)) (out := fun xs _ => O xs)
      (TW5.push y0 hy0 (fun _ _ => True)) hLR (fun xs m hk hp => ⟨trivial, hp.1, ?_⟩) (fun xs m hk hp => by simp)
    · have hX := TW5.seq (pre := fun xs _ => P xs) (out := fun xs _ => O xs)
        (TW5.push x0 hx0 (fun _ _ => True)) hY (fun xs m hk hp => ⟨trivial, hp, ?_⟩) (fun xs m hk hp => by simp)
      · refine TW5.weaken hX (fun _ _ _ hp => hp) (fun _ _ _ _ => rfl) (fun xs m hk hp => ?_)
          (fun xs m hk hp => ?_)
        · have := hW xs 0 hk hp
          show 2 + (2 + ((2 + K xs * (13 + L.length)) + (W xs - (6 + K xs * (13 + L.length))))) ≤ W xs
          omega
        · obtain ⟨b1, -⟩ := hB xs 0 hk hp
          obtain ⟨l1, l2, -⟩ := hlit xs hp
          simp only [max_le_iff]
          omega
      · refine ⟨by simp [LProg.run], ?_⟩
        simp [LProg.run, List.getD_eq_getElem?_getD]
    · rw [h0 xs hk hp.1]
      obtain ⟨l1, l2⟩ := hp.2
      refine ⟨by simp [LProg.run]; omega, ?_, ?_⟩
      · simp only [LProg.run, List.length_append, List.length_cons, List.length_nil]
        rw [← l2, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by omega)]
        congr 2
      · simp [LProg.run, List.getD_eq_getElem?_getD]
  · show Last2 (iterM _ 0 (c.ev xs).toNat m) _ _
    rw [hK xs hk hp.1]
    exact iter_last2 L fA gA hk (K xs) (st xs) (hst xs hk hp.1) (K xs) 0 m (by omega) hp.2

end TN

end LP

end IBC

end LinearQuerySynthesis


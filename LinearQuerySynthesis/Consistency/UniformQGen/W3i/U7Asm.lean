import LinearQuerySynthesis.Consistency.UniformQGen.W3d.TopPf
import LinearQuerySynthesis.Consistency.UniformQGen.W3i.U7Gen

/-! Supporting definitions and lemmas (`letP`, `gateP`, `lookLoopP`, `lookP`, `entryP`, `shStepP`, ...). -/

-- ===== Asm0 =====

set_option autoImplicit false

/-!
* `letP d X body`: run `X` (a twin over `d` parameters), copy its output to the heap, continue with
  its length, the heap length and its address (`IsTwin.mat`).
* `shStepP`, `shNP`: the shift of a heap-held `encNLU` list by `sh` (a fold, `IsTwin.foldS`, whose
  state is the shifted prefix; its length is the offset of the next entry).
* `convP`: an `encNL _ 1` list of entries with one-target lookups to `flatMap NOp.code`.
* `powP`, `jP`: `2 ^ n` and `[d, J]` (the schedule from `2 ^ n`, `J = Prm.J n`), by folds.
* `stageP`, `levelP`: one stage of the chain and the level fold.
* `catP`, `codeLP`, `finP`, `topP`: the top level and the serialization of `QOut.code`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

open Exec Gen

/-- **Let**: run the twin `X` (over `d` parameters), copy its output to the heap and run `body` with its
length, the heap length and its address at levels `d, d + 1, d + 2`. -/
def letP (d : ℕ) (X body : LProg) : LProg := matP d (shiftP X d 1) body

/-! ### The shift of a heap-held entry list -/

/-- A gate at depth 6 (`0 a, 1 sh, 2 L, 3 base, 4 t, 5 isL`): `[t, x₁ + sh, x₂ + [t = 3] sh]`. -/
def gateP : LProg :=
  .bind .add (.var 3) (.lit 1) (.hget (.var 6)
   (.bind .add (.var 3) (.lit 2) (.hget (.var 8)
    (.bind .eq (.var 4) (.lit 3) (.bind .mul (.var 10) (.var 1)
     (.bind .add (.var 7) (.var 1) (.bind .add (.var 9) (.var 11)
      (outsP [.var 4, .var 12, .var 13]))))))))

/-- The inner loop of a lookup: target `j` (level 11) plus `sh`. -/
def lookLoopP : LProg :=
  .bind .add (.var 10) (.var 11) (.hget (.var 12) (.bind .add (.var 13) (.var 1) (.out (.var 14))))

/-- A lookup at depth 6: `[4, tag, len]` then the targets plus `sh`. -/
def lookP : LProg :=
  .bind .add (.var 3) (.lit 1) (.hget (.var 6)
   (.bind .add (.var 3) (.lit 2) (.hget (.var 8)
    (.bind .add (.var 3) (.lit 3)
     (.seq (outsP [.var 4, .var 7, .var 9]) (.loop (.var 9) lookLoopP))))))

/-- Parameters `[a, sh, L]`: the entry at heap address `a + L`, shifted by `sh`. -/
def entryP : LProg :=
  .bind .add (.var 0) (.var 2) (.hget (.var 3) (.bind .eq (.var 4) (.lit 4) (.ite (.var 5) lookP gateP)))

/-- The fold step, parameters `[a, len, sh, i, b, L]`: the state (at `b`, length `L`), then the entry at
offset `L` if `L < len`. -/
def shStepP : LProg :=
  .seq (outHP.call 2 6 [.var 4, .var 5])
    (.bind .lt (.var 5) (.var 1) (.ite (.var 6) (entryP.call 3 7 [.var 0, .var 2, .var 5]) .skip))

/-- **The shift**, parameters `[a, len, sh]`: `encNLU tg (shiftN sh os)` from `encNLU tg os` at `a`. -/
def shNP : LProg := foldSP 3 (.var 1) .skip shStepP

/-! ### `encNL _ 1` to `flatMap NOp.code` -/

/-- Parameters `[a, nr, k]`: row `k` (stride 4) as `NOp.code`. -/
def convRowP : LProg :=
  .bind .mul (.var 2) (.lit 4) (.bind .add (.var 0) (.var 3) (.hget (.var 4)
   (.bind .eq (.var 5) (.lit 4) (.ite (.var 6)
     (.bind .add (.var 4) (.lit 2) (.hget (.var 7) (.bind .add (.var 4) (.lit 3) (.hget (.var 9)
       (outsP [.var 5, .var 8, .var 10])))))
     (.bind .add (.var 4) (.lit 1) (.hget (.var 7) (.bind .eq (.var 5) (.lit 3) (.ite (.var 9)
       (.bind .add (.var 4) (.lit 2) (.hget (.var 10) (outsP [.var 5, .var 8, .var 11])))
       (outsP [.var 5, .var 8])))))))))

/-- Parameters `[a, nr]`: the `nr` rows at `a` as `NOp.code`. -/
def convP : LProg := .loop (.var 1) convRowP

/-- Parameters `[a, nr]`: `codeL` of the code of the rows. -/
def codeLP : LProg := .count (convP.call 2 3 [.var 0, .var 1]) (.seq (.out (.var 2)) (convP.call 2 3 [.var 0, .var 1]))

/-! ### `2 ^ n` and `J` -/

/-- The doubling step, parameters `[n, i, b, L]`. -/
def powStepP : LProg := .hget (.var 2) (.bind .add (.var 4) (.var 4) (.out (.var 5)))

/-- Parameters `[n]`: `[2 ^ n]`. -/
def powP : LProg := foldSP 1 (.var 0) (.out (.lit 1)) powStepP

/-- The schedule step, parameters `[n, X, K, i, b, L]`: `[next d, c + [256 ≤ d]]`. -/
def jStepP : LProg :=
  .hget (.var 4) (.bind .add (.var 4) (.lit 1) (.hget (.var 7)
   (.bind .le (.lit 256) (.var 6) (.bind .div (.var 6) (.lit 128) (.bind .mul (.var 9) (.var 10)
    (.bind .sub (.var 6) (.var 11) (.bind .add (.var 8) (.var 9) (outsP [.var 12, .var 13]))))))))

/-- Parameters `[n, X]` (`X = 2 ^ n`): `[d, J]` after `180 n` schedule steps. -/
def jP : LProg := .bind .mul (.var 0) (.lit 180) (foldSP 3 (.var 2) (outsP [.var 1, .lit 0]) jStepP)

/-! ### The stage and the level fold -/

/-- **Stage `i + 1`**, parameters `[n, p, aN, aC, J, i, a, len]` (the child at `a`). -/
def stageP (T5 T2 T6 Tui Tuo Ta Tch Tpm PA : LProg) : LProg :=
  letP 8 (T5.call 3 8 [.var 0, .var 1, .var 5])
   (letP 11 (T2.call 3 11 [.var 0, .var 1, .var 5])
    (letP 14 (T6.call 3 14 [.var 0, .var 1, .var 5])
     (.bind .div (.var 8) (.lit 3) (.bind .div (.var 11) (.lit 3) (.bind .div (.var 14) (.lit 3)
      (letP 20 (Tui.call 7 20 [.var 0, .var 1, .var 5, .var 10, .var 17, .var 13, .var 18])
       (letP 23 (Tuo.call 9 23 [.var 0, .var 1, .var 5, .var 10, .var 17, .var 13, .var 18, .var 16, .var 19])
        (letP 26 (Ta.call 5 26 [.var 0, .var 1, .var 5, .var 25, .var 23])
         (.hget (.var 2)
          (letP 30 (shNP.call 3 30 [.var 6, .var 7, .var 29])
           (.seq (Ta.call 5 33 [.var 0, .var 1, .var 5, .var 22, .var 20])
            (.seq (Tch.call 5 33 [.var 0, .var 1, .var 5, .var 32, .var 30])
             (.seq (PA.call 2 33 [.var 28, .var 26]) (Tpm.call 3 33 [.var 0, .var 1, .var 5]))))))))))))))

/-- **The levels**, parameters `[n, p, aN, aC, J]`: the terminal, then `J` stages. -/
def levelP (Ttrm T5 T2 T6 Tui Tuo Ta Tch Tpm PA : LProg) : LProg :=
  foldSP 5 (.var 4) (Ttrm.call 3 5 [.var 0, .var 1, .var 3]) (stageP T5 T2 T6 Tui Tuo Ta Tch Tpm PA)

/-! ### Top-level program construction -/

/-- Parameters `[aP, lP, aE, lE, nP]`: the preparation, the levels, the unpreparation. -/
def catP : LProg :=
  .seq (outHP.call 2 5 [.var 0, .var 1]) (.seq (outHP.call 2 5 [.var 2, .var 3]) (adjCP.call 2 5 [.var 0, .var 4]))

/-- Parameters `[aN, lN, aO, nO, a3, n3]`: `QOut.code` from the numbers and the two lists. -/
def finP : LProg :=
  .bind .add (.var 0) (.lit 1) (.bind .add (.var 0) (.lit 9) (.bind .sub (.var 1) (.lit 9)
   (.seq (outHP.call 2 9 [.var 6, .lit 3])
    (.seq (outHP.call 2 9 [.var 7, .var 8])
     (.seq (codeLP.call 2 9 [.var 2, .var 3]) (codeLP.call 2 9 [.var 4, .var 5]))))))

/-- **The composed program**, parameters `[n, p]`. -/
def topP (Tn Tcf Tab Tpr Tec Ta3 Ttrm T5 T2 T6 Tui Tuo Ta Tch Tpm PA : LProg) : LProg :=
  letP 2 (Tn.call 2 2 [.var 0, .var 1])
   (letP 5 (Tcf.call 2 5 [.var 0, .var 1])
    (letP 8 (powP.call 1 8 [.var 0])
     (.hget (.var 10)
      (letP 12 (jP.call 2 12 [.var 0, .var 11])
       (.bind .add (.var 14) (.lit 1) (.hget (.var 15)
        (letP 17 ((levelP Ttrm T5 T2 T6 Tui Tuo Ta Tch Tpm PA).call 5 17 [.var 0, .var 1, .var 4, .var 7, .var 16])
         (letP 20 (Tab.call 2 20 [.var 0, .var 1])
          (.hget (.var 4) (.bind .add (.var 4) (.lit 8) (.hget (.var 24)
           (.bind .mul (.var 16) (.var 23) (.bind .add (.var 25) (.var 26)
            (letP 28 (Tpr.call 4 28 [.var 0, .var 1, .var 27, .var 22])
             (.bind .div (.var 28) (.lit 3)
              (letP 32 (catP.call 5 32 [.var 30, .var 28, .var 19, .var 17, .var 31])
               (letP 35 (Tec.call 4 35 [.var 0, .var 1, .var 34, .var 32])
                (.bind .div (.var 35) (.lit 4)
                 (letP 39 (Ta3.call 4 39 [.var 0, .var 1, .var 37, .var 38])
                  (.bind .div (.var 39) (.lit 4)
                   (finP.call 6 43 [.var 4, .var 2, .var 37, .var 38, .var 41, .var 42])))))))))))))))))))))

end LP

end IBC

end LinearQuerySynthesis

-- ===== Asm1 =====

set_option autoImplicit false

/-!
`PT T k env F O W B`: the twin `T` started with the parameters `env` (exactly) and a memory with `F`
(a heap-stable property: it survives any change of the output and any growth of the heap) writes `O`,
works at most `W` and fits from width `B`. Every combinator of `TwinComb`, `TW5.Glue` and `TwinIface`
used by the assembly has a pinned form here; where a program must work for varying parameters (the body
of a `letP`, of a loop, the step of a fold), the pinned twins are glued (`IsTwin.glue`).
-/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

open Exec Gen

/-! ### Generic facts -/

/-- **Gluing a family of twins** whose preconditions determine the member. -/
theorem IsTwin.glue {ι : Type*} [Nonempty ι] {T : LProg} {k : ℕ} {preF : ι → List ℤ → Mem → Prop}
    {outF : ι → List ℤ → Mem → List ℤ} {WF BF : ι → List ℤ → ℕ}
    (h : ∀ i, IsTwin T k (preF i) (outF i) (WF i) (BF i)) (out : List ℤ → Mem → List ℤ) (W B : List ℤ → ℕ)
    (hout : ∀ i xs m, xs.length = k → preF i xs m → outF i xs m = out xs m)
    (hW : ∀ i xs m, xs.length = k → preF i xs m → WF i xs ≤ W xs)
    (hB : ∀ i xs m, xs.length = k → preF i xs m → BF i xs ≤ B xs) :
    IsTwin T k (fun xs m => ∃ i, preF i xs m) out W B where
  ws := (h (Classical.arbitrary ι)).ws
  run xs m hl := fun ⟨i, hp⟩ => by rw [← hout i xs m hl hp]; exact (h i).run xs m hl hp
  work xs m hl := fun ⟨i, hp⟩ => ((h i).work xs m hl hp).trans (hW i xs m hl hp)
  fits Z xs m hl := fun ⟨i, hp⟩ hBZ hE hM h1 h2 => by
    have := hW i xs m hl hp
    exact (h i).fits Z xs m hl hp ((hB i xs m hl hp).trans hBZ) hE hM (by omega) (by omega)

/-- **A twin writes at most its work.** -/
theorem IsTwin.out_le {T : LProg} {k : ℕ} {pre : List ℤ → Mem → Prop} {out : List ℤ → Mem → List ℤ}
    {W B : List ℤ → ℕ} (h : IsTwin T k pre out W B) {xs : List ℤ} {m : Mem} (hl : xs.length = k)
    (hp : pre xs m) : (out xs m).length ≤ W xs := by
  have h1 := run_len_work T xs m
  have h2 := h.work xs m hl hp
  rw [h.run xs m hl hp, List.length_append] at h1
  omega

/-- A program with an impossible precondition is a twin. -/
theorem isTwin_false {q : LProg} {k : ℕ} (hws : q.WS k) {out : List ℤ → Mem → List ℤ} {W B : List ℤ → ℕ} :
    IsTwin q k (fun _ _ => False) out W B where
  ws := hws
  run _ _ _ h := h.elim
  work _ _ _ h := h.elim
  fits _ _ _ _ h := h.elim

/-- **Heap-stable** memory properties: kept by any output and any heap growth. -/
def Stable (F : Mem → Prop) : Prop := ∀ (m : Mem) (b H : List ℤ), F m → F ⟨b, m.heap ++ H⟩

theorem Stable.run {F : Mem → Prop} (hF : Stable F) {m : Mem} (h : F m) (P : LProg) (env : List ℤ) :
    F (P.run env m) := by
  obtain ⟨t, ht⟩ := run_hprefix P env m
  have := hF m (P.run env m).buf t h
  rw [← ht] at this
  exact this

theorem stable_true : Stable (fun _ => True) := fun _ _ _ _ => trivial

theorem heapAt_ext {m : Mem} {a : ℕ} {l : List ℤ} (h : HeapAt m a l) (b H : List ℤ) :
    HeapAt ⟨b, m.heap ++ H⟩ a l := by
  refine ⟨?_, fun j hj => ?_⟩
  · show a + l.length ≤ (m.heap ++ H).length
    rw [List.length_append]; have := h.1; omega
  · show (m.heap ++ H).getD (a + j) 0 = l.getD j 0
    rw [getD_append_lt (by have := h.1; omega)]; exact h.2 j hj

theorem Stable.heapAt {F : Mem → Prop} (hF : Stable F) (a : ℕ) (l : List ℤ) :
    Stable (fun m => F m ∧ HeapAt m a l) :=
  fun m b H h => ⟨hF m b H h.1, heapAt_ext h.2 b H⟩

theorem heapAt_top (b h v : List ℤ) : HeapAt ⟨b, h ++ v⟩ h.length v := by
  refine ⟨by simp, fun j hj => ?_⟩
  show (h ++ v).getD (h.length + j) 0 = v.getD j 0
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right]

/-- Reading a cell of a heap-held list. -/
theorem heapAt_get {m : Mem} {a : ℕ} {l : List ℤ} (h : HeapAt m a l) {j : ℕ} (hj : j < l.length) {z : ℤ}
    (hz : z = ((a + j : ℕ) : ℤ)) : z.toNat < m.heap.length ∧ m.heap.getD z.toNat 0 = l.getD j 0 := by
  subst hz
  rw [Int.toNat_natCast]
  exact ⟨by have := h.1; omega, h.2 j hj⟩

theorem heapAt_sub {m : Mem} {a : ℕ} {l₁ l₂ l₃ : List ℤ} (h : HeapAt m a (l₁ ++ l₂ ++ l₃)) :
    HeapAt m (a + l₁.length) l₂ :=
  TW5.heapAt_take (TW5.heapAt_drop (l₁ := l₁) (by simpa [List.append_assoc] using h))

/-! ### Pinned twins -/

/-- **A twin with a pinned environment.** -/
def PT (T : LProg) (k : ℕ) (env : List ℤ) (F : Mem → Prop) (O : List ℤ) (W B : ℕ) : Prop :=
  IsTwin T k (fun xs m => xs = env ∧ F m) (fun _ _ => O) (fun _ => W) (fun _ => B)

section PT

variable {k : ℕ} {env : List ℤ} {F : Mem → Prop} {O : List ℤ} {W B : ℕ}

theorem PT.mono {T : LProg} {F' : Mem → Prop} {W' B' : ℕ} (h : PT T k env F O W B) (hF : ∀ m, F' m → F m)
    (hW : W ≤ W') (hB : B ≤ B') : PT T k env F' O W' B' :=
  TW5.weaken h (fun _ m _ hp => ⟨hp.1, hF m hp.2⟩) (fun _ _ _ _ => rfl) (fun _ _ _ _ => hW)
    (fun _ _ _ _ => hB)

theorem PT.congr {T : LProg} {env' : List ℤ} {O' : List ℤ} (h : PT T k env F O W B) (he : env' = env)
    (hO : O = O') : PT T k env' F O' W B := by subst he; subst hO; exact h

theorem PT.skip : PT .skip k env F [] 0 B :=
  TW5.weaken (TW5.skip (k := k) (fun xs m => xs = env ∧ F m)) (fun _ _ _ h => h) (fun _ _ _ _ => rfl)
    (fun _ _ _ _ => le_refl _) (fun _ _ _ _ => Nat.zero_le _)

theorem PT.outs (as : List Atom) (hws : ∀ a ∈ as, a.WS k) (hlit : ∀ a ∈ as, a.lmax ≤ B)
    (hO : as.map (Atom.ev env) = O) : PT (outsP as) k env F O (2 * as.length) B :=
  TW5.weaken (isTwin_outs (pre := fun xs m => xs = env ∧ F m) (B := fun _ => B) as hws
      (fun _ Z hZ a ha => TW5.lit_lt_of_le ((hlit a ha).trans hZ)))
    (fun _ _ _ h => h) (fun xs m _ hp => by rw [hp.1, hO]) (fun _ _ _ _ => le_refl _) (fun _ _ _ _ => le_refl _)

theorem PT.out (a : Atom) (hws : a.WS k) (hlit : a.lmax ≤ B) (hO : [a.ev env] = O) :
    PT (.out a) k env F O 2 B :=
  TW5.weaken (TW5.out (k := k) a hws (fun xs m => xs = env ∧ F m)) (fun _ _ _ h => h)
    (fun xs m _ hp => by rw [hp.1, hO]) (fun _ _ _ _ => le_refl _) (fun _ _ _ _ => hlit)

theorem PT.bind {body : LProg} (o : Op) (a b : Atom) (ha : a.WS k) (hb : b.WS k)
    {v : ℤ} (hv : o.app (a.ev env) (b.ev env) = v)
    (hfit : ∀ (Z : ℕ) (m : Mem), F m → B ≤ Z → MemB Z m → EnvB Z env → v.natAbs < 2 ^ Z)
    (h : PT body (k + 1) (env ++ [v]) F O W B) : PT (.bind o a b body) k env F O (W + 1) B :=
  TW5.bind o a b ha hb h (fun xs m _ hp => by rw [hp.1, hv]; exact ⟨rfl, hp.2⟩) (fun _ _ _ _ => rfl)
    (fun _ _ _ _ => by omega) (fun _ _ _ _ => le_refl _)
    (fun Z xs m _ hp hBZ hE hM _ _ => by rw [hp.1, hv]; rw [hp.1] at hE; exact hfit Z m hp.2 hBZ hM hE)

theorem PT.hget {body : LProg} (a : Atom) (ha : a.WS k) {v : ℤ}
    (hrd : ∀ m, F m → (a.ev env).toNat < m.heap.length ∧ m.heap.getD (a.ev env).toNat 0 = v)
    (h : PT body (k + 1) (env ++ [v]) F O W B) : PT (.hget a body) k env F O (W + 2) B :=
  TW5.hget a ha h (fun xs m _ hp => by rw [hp.1, (hrd m hp.2).2]; exact ⟨rfl, hp.2⟩)
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => by omega) (fun _ _ _ _ => le_refl _)
    (fun xs m _ hp => by rw [hp.1]; exact (hrd m hp.2).1)

theorem PT.seq {P Q : LProg} {O₁ O₂ : List ℤ} {W₁ W₂ : ℕ} (hF : Stable F) (h₁ : PT P k env F O₁ W₁ B)
    (h₂ : PT Q k env F O₂ W₂ B) : PT (.seq P Q) k env F (O₁ ++ O₂) (W₁ + W₂) B :=
  TW5.weaken (TW5.seq (out := fun _ _ => O₁ ++ O₂) h₁ h₂ (fun xs m _ hp => ⟨hp, hp.1, hF.run hp.2 P xs⟩)
      (fun _ _ _ _ => rfl))
    (fun _ _ _ h => h) (fun _ _ _ _ => rfl) (fun _ _ _ _ => le_refl _) (fun _ _ _ _ => by simp)

theorem PT.ite_t {p q : LProg} (c : Atom) (hc : c.WS k) (hne : c.ev env ≠ 0) (hq : q.WS k)
    (hp : PT p k env F O W B) : PT (.ite c p q) k env F O (W + 1) B :=
  TW5.ite c hc hp (isTwin_false (out := fun _ _ => O) (W := fun _ => W) (B := fun _ => B) hq)
    (fun xs m _ h _ => ⟨h, rfl, by omega, le_refl _⟩)
    (fun xs m _ h he => absurd (by rw [← h.1]; exact he) hne)

theorem PT.ite_f {p q : LProg} (c : Atom) (hc : c.WS k) (heq : c.ev env = 0) (hp : p.WS k)
    (hq : PT q k env F O W B) : PT (.ite c p q) k env F O (W + 1) B :=
  TW5.ite c hc (isTwin_false (out := fun _ _ => O) (W := fun _ => W) (B := fun _ => B) hp) hq
    (fun xs m _ h he => absurd (by rw [h.1]; exact heq) he)
    (fun xs m _ h _ => ⟨h, rfl, by omega, le_refl _⟩)

/-- **A call of any twin** whose precondition holds at the argument values. -/
theorem PT.call {T : LProg} {k' : ℕ} {preT : List ℤ → Mem → Prop} {outT : List ℤ → Mem → List ℤ}
    {WT BT : List ℤ → ℕ} (h : IsTwin T k' preT outT WT BT) (args : List Atom) (hk : args.length = k')
    (hargs : ∀ a ∈ args, a.WS k) (hlit : ∀ a ∈ args, a.lmax ≤ B)
    (hpre : ∀ m, F m → preT (argVals env args) m) (hO : ∀ m, F m → outT (argVals env args) m = O)
    (hW : WT (argVals env args) ≤ W) (hB : BT (argVals env args) ≤ B) :
    PT (T.call k' k args) k env F O W B :=
  TW5.weaken (TW5.call (k := k) h args hk hargs (fun xs m => xs = env ∧ F m)
      (fun xs m _ hp => by rw [hp.1]; exact hpre m hp.2))
    (fun _ _ _ h => h) (fun xs m _ hp => by rw [hp.1]; exact hO m hp.2)
    (fun xs m _ hp => by rw [hp.1]; exact hW)
    (fun xs m _ hp => by
      rw [hp.1]
      exact max_le hB (by
        unfold TW5.argsLmax
        clear h hpre hO hW hB hk hargs
        induction args with
        | nil => exact Nat.zero_le _
        | cons a l ih =>
          simp only [List.map_cons, List.foldr_cons]
          exact max_le (hlit a (by simp)) (ih (fun b hb => hlit b (by simp [hb])))))

/-- **Let** (`letP`): the body is pinned for every address `h₀` of the copy. -/
theorem PT.letT {X body : LProg} {v : List ℤ} {WX wb : ℕ} (hk : env.length = k) (hF : Stable F)
    (hX : PT X k env F v WX B)
    (hb : ∀ h₀ : ℕ, PT body (k + 3) (env ++ [(v.length : ℤ), ((h₀ + v.length : ℕ) : ℤ), (h₀ : ℤ)])
      (fun m => F m ∧ HeapAt m h₀ v) O wb B)
    (hW : WX + 7 * v.length + wb + 10 ≤ W) : PT (letP k X body) k env F O W B := by
  have hb' := IsTwin.glue hb (fun _ _ => O) (fun _ => wb) (fun _ => B) (fun _ _ _ _ _ => rfl)
    (fun _ _ _ _ _ => le_refl _) (fun _ _ _ _ _ => le_refl _)
  have := IsTwin.mat hX hb'
    (fun xs m hl hp => by
      obtain ⟨rfl, hFm⟩ := hp
      obtain ⟨H, hH⟩ := run_hprefix X xs m
      refine ⟨m.heap.length + H.length, ?_, ?_, ?_⟩
      · simp only [matEnv, hH, List.length_append]
      · show F ⟨m.buf, (X.run xs m).heap ++ v⟩
        rw [hH, List.append_assoc]; exact hF m m.buf (H ++ v) hFm
      · show HeapAt ⟨m.buf, (X.run xs m).heap ++ v⟩ (m.heap.length + H.length) v
        rw [hH, show m.heap.length + H.length = (m.heap ++ H).length by simp]
        exact heapAt_top _ _ _)
    (fun _ => W) (fun _ => B) (fun xs m hl hp => by simpa using hW) (fun _ _ _ _ => ⟨le_refl _, le_refl _⟩)
  exact this

/-- **A loop** whose body writes `f i` at index `i`. -/
theorem PT.loop {body : LProg} (c : Atom) {K : ℕ} {f : ℕ → List ℤ} {Wu : ℕ} (hk : env.length = k)
    (hc : c.WS k) (hcv : c.ev env = K) (hF : Stable F) (hws : body.WS (k + 1))
    (hb : ∀ i < K, PT body (k + 1) (env ++ [(i : ℤ)]) F (f i) Wu B) :
    PT (.loop c body) k env F ((List.range K).flatMap f) (2 + K * (Wu + 2)) B := by
  have hb' : IsTwin body (k + 1) (fun ys m => ∃ i : ℕ, i < K ∧ ys = env ++ [(i : ℤ)] ∧ F m)
      (fun ys _ => f (ys.getD k 0).toNat) (fun _ => Wu) (fun _ => B) := by
    have := IsTwin.glue (ι := ℕ) (preF := fun i ys m => i < K ∧ ys = env ++ [(i : ℤ)] ∧ F m)
      (outF := fun i _ _ => f i) (WF := fun _ _ => Wu) (BF := fun _ _ => B)
      (fun i => by
        by_cases hi : i < K
        · exact TW5.weaken (hb i hi) (fun _ _ _ h => h.2) (fun _ _ _ _ => rfl) (fun _ _ _ _ => le_refl _)
            (fun _ _ _ _ => le_refl _)
        · exact TW5.weaken (isTwin_false hws) (fun _ _ _ h => absurd h.1 hi)
            (fun _ _ _ _ => rfl) (fun _ _ _ _ => le_refl _) (fun _ _ _ _ => le_refl _))
      (fun ys _ => f (ys.getD k 0).toNat) (fun _ => Wu) (fun _ => B)
      (fun i ys m _ hp => by rw [hp.2.1, getD_snoc_len (by simp [hk])]; simp)
      (fun _ _ _ _ _ => le_refl _) (fun _ _ _ _ _ => le_refl _)
    exact this
  have := IsTwin.loop (pre := fun xs m => xs = env ∧ F m) hb' c hc (fun _ => K) (fun _ => Wu)
    (fun xs m _ hp => by rw [hp.1, hcv]; simp)
    (fun xs m i _ hp hi => ⟨i, hi, by rw [hp.1], hp.2⟩)
    (fun xs m i _ hp _ => ⟨hp.1, hF.run hp.2 _ _⟩)
    (fun _ _ _ _ _ _ => le_refl _) (fun _ => B) (fun _ _ _ _ _ _ => le_refl _)
  refine TW5.weaken this (fun _ _ _ h => h) (fun xs m _ hp => ?_) (fun _ _ _ _ => le_refl _)
    (fun _ _ _ _ => le_refl _)
  rw [hp.1]
  refine List.flatMap_congr (fun i _ => ?_)
  rw [getD_snoc_len (by simp [hk])]
  simp

/-- **Count an output, then continue** (`count`). -/
theorem PT.count {p body : LProg} {Op Ob : List ℤ} {Wp Wb : ℕ} (hF : Stable F)
    (hp : ∀ bl : ℕ, PT p (k + 1) (env ++ [(bl : ℤ)]) F Op Wp B)
    (hb : PT body (k + 1) (env ++ [(Op.length : ℤ)]) F Ob Wb B) :
    PT (.count p body) k env F Ob (4 + Wp + Wb) B := by
  have hp' := IsTwin.glue (ι := ℕ) hp (fun _ _ => Op) (fun _ => Wp) (fun _ => B) (fun _ _ _ _ _ => rfl)
    (fun _ _ _ _ _ => le_refl _) (fun _ _ _ _ _ => le_refl _)
  exact IsTwin.count (pre := fun xs m => xs = env ∧ F m) hp' hb
    (fun xs m _ hpr => ⟨m.buf.length, by rw [hpr.1], hpr.2⟩)
    (fun xs m _ hpr => ⟨by rw [hpr.1], by
      have h1 := hF.run hpr.2 p (xs ++ [(m.buf.length : ℤ)])
      have h2 := hF _ m.buf [] h1
      simpa using h2⟩)
    (fun _ => 4 + Wp + Wb) (fun _ => B) (fun _ _ _ _ => le_refl _) (fun _ _ _ _ => ⟨le_refl _, le_refl _⟩)

/-- **A fold with the state on the heap** (`foldSP`, `IsTwin.foldS`). -/
theorem PT.fold {init step : LProg} (c : Atom) {K : ℕ} {s : ℕ → List ℤ} {WI Wu Ls : ℕ}
    (hk : env.length = k) (hc : c.WS k) (hcv : c.ev env = K) (hcl : c.lmax ≤ B) (hB2 : 2 ≤ B)
    (hF : Stable F) (hws : step.WS (k + 3)) (hI : PT init k env F (s 0) WI B)
    (hS : ∀ i b : ℕ, i < K → PT step (k + 3) (env ++ [(i : ℤ), (b : ℤ), ((s i).length : ℤ)])
      (fun m => F m ∧ HeapAt m b (s i)) (s (i + 1)) Wu B)
    (hLs : ∀ i ≤ K, (s i).length ≤ Ls) :
    PT (foldSP k c init step) k env F (s K) (WI + K * (Wu + 7 * Ls + 32) + 14 * Ls + 32) B := by
  have hS' : IsTwin step (k + 3)
      (fun ys m => ∃ ib : ℕ × ℕ, ib.1 < K ∧ ys = env ++ [(ib.1 : ℤ), (ib.2 : ℤ), ((s ib.1).length : ℤ)] ∧
        F m ∧ HeapAt m ib.2 (s ib.1))
      (fun ys _ => s ((ys.getD k 0).toNat + 1)) (fun _ => Wu) (fun _ => B) := by
    refine IsTwin.glue (ι := ℕ × ℕ) (preF := fun ib ys m => ib.1 < K ∧
        ys = env ++ [(ib.1 : ℤ), (ib.2 : ℤ), ((s ib.1).length : ℤ)] ∧ F m ∧ HeapAt m ib.2 (s ib.1))
      (outF := fun ib _ _ => s (ib.1 + 1)) (WF := fun _ _ => Wu) (BF := fun _ _ => B)
      (fun ib => ?_) _ _ _ (fun ib ys m _ hp => ?_) (fun _ _ _ _ _ => le_refl _) (fun _ _ _ _ _ => le_refl _)
    · by_cases hi : ib.1 < K
      · exact TW5.weaken (hS ib.1 ib.2 hi) (fun _ _ _ h => ⟨h.2.1, h.2.2⟩) (fun _ _ _ _ => rfl)
          (fun _ _ _ _ => le_refl _) (fun _ _ _ _ => le_refl _)
      · exact TW5.weaken (isTwin_false hws) (fun _ _ _ h => absurd h.1 hi)
          (fun _ _ _ _ => rfl) (fun _ _ _ _ => le_refl _) (fun _ _ _ _ => le_refl _)
    · show s (ib.1 + 1) = s ((ys.getD k 0).toNat + 1)
      rw [hp.2.1]
      have : (env ++ [(ib.1 : ℤ), (ib.2 : ℤ), ((s ib.1).length : ℤ)]).getD k 0 = (ib.1 : ℤ) := by
        simp [List.getD_eq_getElem?_getD, hk]
      rw [this]; simp
  have := IsTwin.foldS (pre := fun xs m => xs = env ∧ F m) hI hS' hc (fun _ => K) (fun _ => s)
    (fun _ => Wu) (fun _ => Ls) (fun _ => B)
    (fun xs m _ hp => by rw [hp.1, hcv]; simp)
    (fun _ i _ hi => hLs i hi)
    (fun xs m t _ hp => ⟨hp.1, hF m m.buf t hp.2⟩)
    (fun xs m _ hp => ⟨hp, rfl⟩)
    (fun xs m i a _ hp hi ha => ⟨⟨(i, a), hi, by rw [hp.1], hp.2, ha⟩, by
        show s (((xs ++ [(i : ℤ), (a : ℤ), ((s i).length : ℤ)]).getD k 0).toNat + 1) = s (i + 1)
        rw [hp.1]
        have : (env ++ [(i : ℤ), (a : ℤ), ((s i).length : ℤ)]).getD k 0 = (i : ℤ) := by
          simp [List.getD_eq_getElem?_getD, hk]
        rw [this]; simp, le_refl _, le_refl _⟩)
    (fun _ => ⟨hB2, le_refl _, hcl⟩)
  exact this

end PT

end LP

end IBC

end LinearQuerySynthesis

-- ===== Asm2 =====

set_option autoImplicit false

/-!
`shN_pt`: `shNP` writes `encNLU tg (shiftN sh os)` from `encNLU tg os` on the heap (a fold whose state
is the shifted prefix; the entry gadget `entryP` shifts one entry).
-/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

open Exec Gen Refined.RS.GenA2 Elem

/-! ### Small value bounds -/

/-- Scoping of an atom is decidable (so `decide` checks the scoping of concrete atoms). -/
instance instDecAtomWS (d : ℕ) : (a : Atom) → Decidable (a.WS d)
  | .lit _ => isTrue trivial
  | .var i => inferInstanceAs (Decidable (i < d))

theorem natAbs_le_heap {Z : ℕ} {m : Mem} (hM : MemB Z m) {x : ℕ} (hx : x ≤ m.heap.length) {z : ℤ}
    (hz : z = (x : ℤ)) : z.natAbs < 2 ^ Z := by
  subst hz; rw [Int.natAbs_natCast]; have := hM.2.2.2; omega

theorem natAbs_lift {Z B : ℕ} (hBZ : B ≤ Z) {z : ℤ} (hz : z.natAbs < 2 ^ B) : z.natAbs < 2 ^ Z :=
  lt_of_lt_of_le hz (Nat.pow_le_pow_right (by norm_num) hBZ)

theorem natAbs_ite01 {Z : ℕ} (hZ : 1 ≤ Z) (c : Prop) [Decidable c] :
    (if c then (1 : ℤ) else 0).natAbs < 2 ^ Z := by
  have : 2 ≤ 2 ^ Z := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ Z := Nat.pow_le_pow_right (by norm_num) hZ
  split_ifs
  · simp; omega
  · simp

theorem natAbs_ite_mul {Z : ℕ} (c : Prop) [Decidable c] {x : ℤ} (hx : x.natAbs < 2 ^ Z) :
    ((if c then (1 : ℤ) else 0) * x).natAbs < 2 ^ Z := by
  split_ifs <;> simp [hx]

theorem envB_mem {Z : ℕ} {env : List ℤ} (hE : EnvB Z env) {x : ℤ} (hx : x ∈ env) : x.natAbs < 2 ^ Z :=
  hE x hx

/-! ### The entry gadget -/

section Entry

variable {F : Mem → Prop}

/-- A gate `[t, x₁, x₂]` at `a + L`. -/
theorem gate_pt (a sh L : ℕ) (t x₁ x₂ isL : ℤ) {Bv : ℕ} (hB : 4 ≤ Bv)
    (hH : ∀ m, F m → HeapAt m (a + L) [t, x₁, x₂])
    (h₁ : (x₁ + sh).natAbs < 2 ^ Bv) (h₂ : (x₂ + (if t = 3 then 1 else 0) * (sh : ℤ)).natAbs < 2 ^ Bv) :
    PT gateP 6 [(a : ℤ), (sh : ℤ), (L : ℤ), (a : ℤ) + (L : ℤ), t, isL] F
      [t, x₁ + sh, x₂ + (if t = 3 then 1 else 0) * (sh : ℤ)] 16 Bv := by
  have hZ1 : ∀ Z, Bv ≤ Z → 1 ≤ Z := fun Z h => by omega
  refine PT.bind .add (.var 3) (.lit 1) (by decide) (by decide) (v := (a : ℤ) + (L : ℤ) + 1) rfl
    (fun Z m hm _ hM _ => natAbs_le_heap hM (x := a + L + 1) (by have := (hH m hm).1; simp at this; omega)
      (by push_cast; ring)) ?_
  refine PT.hget (.var 6) (by decide) (v := x₁) (fun m hm => ?_) ?_
  · exact heapAt_get (hH m hm) (j := 1) (by simp) (by show (a : ℤ) + (L : ℤ) + 1 = _; push_cast; ring)
  refine PT.bind .add (.var 3) (.lit 2) (by decide) (by decide) (v := (a : ℤ) + (L : ℤ) + 2) rfl
    (fun Z m hm _ hM _ => natAbs_le_heap hM (x := a + L + 2) (by have := (hH m hm).1; simp at this; omega)
      (by push_cast; ring)) ?_
  refine PT.hget (.var 8) (by decide) (v := x₂) (fun m hm => ?_) ?_
  · exact heapAt_get (hH m hm) (j := 2) (by simp) (by show (a : ℤ) + (L : ℤ) + 2 = _; push_cast; ring)
  refine PT.bind .eq (.var 4) (.lit 3) (by decide) (by decide) (v := if t = 3 then 1 else 0) rfl
    (fun Z m _ hBZ _ _ => natAbs_ite01 (hZ1 Z hBZ) _) ?_
  refine PT.bind .mul (.var 10) (.var 1) (by decide) (by decide)
    (v := (if t = 3 then 1 else 0) * (sh : ℤ)) rfl
    (fun Z m _ _ _ hE => natAbs_ite_mul _ (envB_mem hE (by simp))) ?_
  refine PT.bind .add (.var 7) (.var 1) (by decide) (by decide) (v := x₁ + sh) rfl
    (fun Z m _ hBZ _ _ => natAbs_lift hBZ h₁) ?_
  refine PT.bind .add (.var 9) (.var 11) (by decide) (by decide)
    (v := x₂ + (if t = 3 then 1 else 0) * (sh : ℤ)) rfl (fun Z m _ hBZ _ _ => natAbs_lift hBZ h₂) ?_
  exact PT.outs [.var 4, .var 12, .var 13] (by decide) (by simp [Atom.lmax]) rfl

/-- The loop body of a lookup: target `j` plus `sh`. -/
theorem lookLoop_pt (a sh L : ℕ) (g ℓ isL : ℤ) (tgt : List ℕ) {Bv : ℕ}
    (hH : ∀ m, F m → HeapAt m (a + L + 3) (tgt.map (fun x : ℕ => (x : ℤ))))
    (hv : ∀ x ∈ tgt, ((x : ℤ) + sh).natAbs < 2 ^ Bv) (j : ℕ) (hj : j < tgt.length) :
    PT lookLoopP 12 ([(a : ℤ), (sh : ℤ), (L : ℤ), (a : ℤ) + (L : ℤ), 4, isL, (a : ℤ) + (L : ℤ) + 1, g,
        (a : ℤ) + (L : ℤ) + 2, ℓ, (a : ℤ) + (L : ℤ) + 3] ++ [(j : ℤ)]) F
      [((tgt.getD j 0 : ℕ) : ℤ) + sh] 6 Bv := by
  have hl : (tgt.map (fun x : ℕ => (x : ℤ))).length = tgt.length := by simp
  refine PT.bind .add (.var 10) (.var 11) (by decide) (by decide) (v := (a : ℤ) + (L : ℤ) + 3 + j) rfl
    (fun Z m hm _ hM _ => natAbs_le_heap hM (x := a + L + 3 + j)
      (by have := (hH m hm).1; rw [hl] at this; omega) (by push_cast; ring)) ?_
  refine PT.hget (.var 12) (by decide) (v := ((tgt.getD j 0 : ℕ) : ℤ)) (fun m hm => ?_) ?_
  · have := heapAt_get (hH m hm) (j := j) (by rw [hl]; exact hj)
      (z := (a : ℤ) + (L : ℤ) + 3 + j) (by push_cast; ring)
    refine ⟨this.1, this.2.trans ?_⟩
    simp [List.getD_eq_getElem?_getD, hj]
  refine PT.bind .add (.var 13) (.var 1) (by decide) (by decide) (v := ((tgt.getD j 0 : ℕ) : ℤ) + sh) rfl
    (fun Z m _ hBZ _ _ => natAbs_lift hBZ (hv _ (by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]))) ?_
  exact PT.out (.var 14) (by decide) (by simp [Atom.lmax]) rfl

theorem flatMap_single {α β : Type*} (l : List α) (f : α → β) : l.flatMap (fun x => [f x]) = l.map f := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, ih]

theorem range_flatMap_getD (tgt : List ℕ) (sh : ℕ) :
    (List.range tgt.length).flatMap (fun j => [((tgt.getD j 0 : ℕ) : ℤ) + sh]) =
      (tgt.map (sh + ·)).map (fun x : ℕ => (x : ℤ)) := by
  rw [flatMap_single]
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.length_map] at h2
    simp only [List.getElem_map, List.getElem_range]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
    ring

/-- A lookup `[4, g, |tgt|] ++ tgt` at `a + L`. -/
theorem look_pt (hF : Stable F) (a sh L : ℕ) (g : ℤ) (tgt : List ℕ) (isL : ℤ) {Bv : ℕ}
    (hH : ∀ m, F m → HeapAt m (a + L) ([4, g, (tgt.length : ℤ)] ++ tgt.map (fun x : ℕ => (x : ℤ))))
    (hv : ∀ x ∈ tgt, ((x : ℤ) + sh).natAbs < 2 ^ Bv) :
    PT lookP 6 [(a : ℤ), (sh : ℤ), (L : ℤ), (a : ℤ) + (L : ℤ), 4, isL] F
      ([4, g, (tgt.length : ℤ)] ++ (tgt.map (sh + ·)).map (fun x : ℕ => (x : ℤ)))
      (tgt.length * 8 + 15) Bv := by
  have hl : ([4, g, (tgt.length : ℤ)] ++ tgt.map (fun x : ℕ => (x : ℤ))).length = tgt.length + 3 := by
    simp
  have hlen : ∀ m, F m → a + L + tgt.length + 3 ≤ m.heap.length := fun m hm => by
    have := (hH m hm).1; rw [hl] at this; omega
  have hT : ∀ m, F m → HeapAt m (a + L + 3) (tgt.map (fun x : ℕ => (x : ℤ))) := fun m hm => by
    have := TW5.heapAt_drop (l₁ := [4, g, (tgt.length : ℤ)]) (hH m hm)
    simpa using this
  refine PT.bind .add (.var 3) (.lit 1) (by decide) (by decide) (v := (a : ℤ) + (L : ℤ) + 1) rfl
    (fun Z m hm _ hM _ => natAbs_le_heap hM (x := a + L + 1) (by have := hlen m hm; omega)
      (by push_cast; ring)) ?_
  refine PT.hget (.var 6) (by decide) (v := g) (fun m hm => ?_) ?_
  · exact heapAt_get (hH m hm) (j := 1) (by simp) (by show (a : ℤ) + (L : ℤ) + 1 = _; push_cast; ring)
  refine PT.bind .add (.var 3) (.lit 2) (by decide) (by decide) (v := (a : ℤ) + (L : ℤ) + 2) rfl
    (fun Z m hm _ hM _ => natAbs_le_heap hM (x := a + L + 2) (by have := hlen m hm; omega)
      (by push_cast; ring)) ?_
  refine PT.hget (.var 8) (by decide) (v := (tgt.length : ℤ)) (fun m hm => ?_) ?_
  · exact heapAt_get (hH m hm) (j := 2) (by simp) (by show (a : ℤ) + (L : ℤ) + 2 = _; push_cast; ring)
  refine PT.bind .add (.var 3) (.lit 3) (by decide) (by decide) (v := (a : ℤ) + (L : ℤ) + 3) rfl
    (fun Z m hm _ hM _ => natAbs_le_heap hM (x := a + L + 3) (by have := hlen m hm; omega)
      (by push_cast; ring)) ?_
  have hS := PT.seq hF (PT.outs (k := 11) (B := Bv) (F := F)
      (env := [(a : ℤ), (sh : ℤ), (L : ℤ), (a : ℤ) + (L : ℤ), 4, isL, (a : ℤ) + (L : ℤ) + 1, g,
        (a : ℤ) + (L : ℤ) + 2, (tgt.length : ℤ), (a : ℤ) + (L : ℤ) + 3])
      [.var 4, .var 7, .var 9] (by decide) (by simp [Atom.lmax]) rfl)
    (PT.loop (.var 9) (K := tgt.length) rfl (by decide) rfl hF (by simp [lookLoopP, LProg.WS, Atom.WS])
      (fun j hj => lookLoop_pt a sh L g (tgt.length : ℤ) isL tgt hT hv j hj))
  rw [range_flatMap_getD] at hS
  exact PT.mono hS (fun _ h => h) (by simp; omega) le_rfl

theorem encG_shift (e : EG ℕ) (sh : ℕ) :
    encG (e.map (sh + ·)) = [(encG e).getD 0 0, (encG e).getD 1 0 + sh,
      (encG e).getD 2 0 + (if (encG e).getD 0 0 = 3 then 1 else 0) * (sh : ℤ)] := by
  cases e <;> simp [encG, EG.map, add_comm]

theorem encG_eq3 (e : EG ℕ) : encG e = [(encG e).getD 0 0, (encG e).getD 1 0, (encG e).getD 2 0] := by
  cases e <;> rfl

theorem encG_tag_ne (e : EG ℕ) : (encG e).getD 0 0 ≠ 4 := by
  cases e <;> simp [encG]

/-- **One entry, shifted**, at heap address `a + L`. -/
theorem entry_pt {T : Type} (tg : T → ℤ) (o : NOp T) (hF : Stable F) (a sh L : ℕ) {Bv : ℕ} (hB : 4 ≤ Bv)
    (hH : ∀ m, F m → HeapAt m (a + L) (encNU tg o))
    (hv : ∀ y ∈ encNU tg (NOp.shift sh o), y.natAbs < 2 ^ Bv) :
    PT entryP 3 [(a : ℤ), (sh : ℤ), (L : ℤ)] F (encNU tg (NOp.shift sh o)) (nopSz o * 8 + 30) Bv := by
  have hne : (encNU tg o).length ≠ 0 := by
    cases o with
    | g e => cases e <;> simp [encNU, encG]
    | look t tgt => simp [encNU]
  refine PT.bind .add (.var 0) (.var 2) (by decide) (by decide) (v := (a : ℤ) + (L : ℤ)) rfl
    (fun Z m hm _ hM _ => natAbs_le_heap hM (x := a + L) (by have := (hH m hm).1; omega)
      (by push_cast; ring)) ?_
  refine PT.hget (.var 3) (by decide) (v := (encNU tg o).getD 0 0) (fun m hm => ?_) ?_
  · exact heapAt_get (hH m hm) (j := 0) (by omega) (by show (a : ℤ) + (L : ℤ) = _; push_cast; ring)
  refine PT.bind .eq (.var 4) (.lit 4) (by decide) (by decide)
    (v := if (encNU tg o).getD 0 0 = 4 then 1 else 0) rfl
    (fun Z m _ hBZ _ _ => natAbs_ite01 (by omega) _) ?_
  cases o with
  | look t tgt =>
    have h4 : (encNU tg (NOp.look t tgt)).getD 0 0 = 4 := rfl
    simp only [h4, ite_true]
    refine PT.ite_t (.var 5) (by decide) (by show (1 : ℤ) ≠ 0; decide)
      (by simp [gateP, LProg.WS, Atom.WS, outsP]) ?_
    have := look_pt (F := F) hF a sh L (tg t) tgt 1 (fun m hm => hH m hm) (fun x hx => hv _ (by
      show ((x : ℤ) + sh) ∈ [4, tg t, ((tgt.map (sh + ·)).length : ℤ)] ++
        (tgt.map (sh + ·)).map (fun x : ℕ => (x : ℤ))
      exact List.mem_append_right _ (List.mem_map.2 ⟨sh + x, List.mem_map.2 ⟨x, hx, rfl⟩, by push_cast; ring⟩)))
    refine PT.mono (PT.congr this rfl ?_) (fun _ h => h) ?_ le_rfl
    · simp [encNU, NOp.shift]
    · simp [nopSz]; omega
  | g e =>
    have hne4 := encG_tag_ne e
    have h0 : (encNU tg (NOp.g e)).getD 0 0 = (encG e).getD 0 0 := rfl
    simp only [h0, hne4, ite_false]
    refine PT.ite_f (.var 5) (by decide) rfl (by simp [lookP, lookLoopP, LProg.WS, Atom.WS, outsP]) ?_
    have hv' : ∀ j, j < 3 → ((encG (e.map (sh + ·))).getD j 0).natAbs < 2 ^ Bv := fun j hj =>
      hv _ (by
        show (encG (e.map (sh + ·))).getD j 0 ∈ encG (e.map (sh + ·))
        exact getD_mem (by cases e <;> simp [encG, EG.map] <;> omega))
    rw [encG_shift] at hv'
    have := gate_pt a sh L ((encG e).getD 0 0) ((encG e).getD 1 0) ((encG e).getD 2 0) 0 (F := F) hB
      (fun m hm => by have := hH m hm; rw [show encNU tg (NOp.g e) = encG e from rfl, encG_eq3] at this;
                      exact this)
      (by simpa using hv' 1 (by omega)) (by simpa using hv' 2 (by omega))
    refine PT.mono (PT.congr this rfl ?_) (fun _ h => h) (by simp [nopSz]) le_rfl
    show _ = encG (e.map (sh + ·))
    rw [encG_shift]

end Entry

end LP

end IBC

end LinearQuerySynthesis

-- ===== Asm3 =====

set_option autoImplicit false

/-! `shN_pt`: `shNP` writes `encNLU tg (shiftN sh os)` from `encNLU tg os` on the heap. -/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

open Exec Gen Refined.RS.GenA2 Elem

section Shift

variable {T : Type} (tg : T → ℤ)

theorem length_encNU_shift (sh : ℕ) (o : NOp T) : (encNU tg (NOp.shift sh o)).length = (encNU tg o).length := by
  cases o with
  | g e => cases e <;> rfl
  | look t tgt => simp [encNU, NOp.shift]

theorem length_encNLU_shift (sh : ℕ) (l : List (NOp T)) :
    (encNLU tg (shiftN sh l)).length = (encNLU tg l).length := by
  induction l with
  | nil => rfl
  | cons o l ih =>
    simp only [encNLU, shiftN, List.map_cons, List.flatMap_cons, List.length_append] at ih ⊢
    rw [ih, length_encNU_shift]

theorem three_le_encNUK (o : NOp T) : 3 ≤ (encNU tg o).length := by
  cases o with
  | g e => cases e <;> simp [encNU, encG]
  | look t tgt => simp [encNU]

theorem length_le_encNLU (l : List (NOp T)) : l.length ≤ (encNLU tg l).length := by
  induction l with
  | nil => simp [encNLU]
  | cons o l ih =>
    have := three_le_encNUK tg o
    simp only [encNLU, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
    omega

theorem nopSz_le_encNU (o : NOp T) : nopSz o ≤ (encNU tg o).length := by
  cases o with
  | g e => cases e <;> simp [encNU, encG, nopSz]
  | look t tgt => simp [encNU, nopSz]

theorem encNLU_appK (l₁ l₂ : List (NOp T)) : encNLU tg (l₁ ++ l₂) = encNLU tg l₁ ++ encNLU tg l₂ := by
  simp [encNLU, List.flatMap_append]

/-- The state of the shift fold: the shifted prefix of `i` entries. -/
def shS (sh : ℕ) (os : List (NOp T)) (i : ℕ) : List ℤ := encNLU tg (shiftN sh (os.take i))

theorem shS_len (sh : ℕ) (os : List (NOp T)) (i : ℕ) :
    (shS tg sh os i).length = (encNLU tg (os.take i)).length := length_encNLU_shift tg sh _

theorem shS_succ_lt (sh : ℕ) (os : List (NOp T)) (i : ℕ) (hi : i < os.length) :
    shS tg sh os (i + 1) = shS tg sh os i ++ encNU tg (NOp.shift sh os[i]) := by
  simp only [shS, List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, shiftN, List.map_append,
    List.map_cons, List.map_nil, encNLU_appK]
  simp [encNLU]

theorem shS_succ_ge (sh : ℕ) (os : List (NOp T)) (i : ℕ) (hi : os.length ≤ i) :
    shS tg sh os (i + 1) = shS tg sh os i := by
  simp only [shS, List.take_of_length_le hi, List.take_of_length_le (show os.length ≤ i + 1 by omega)]

theorem encNLU_splitK (os : List (NOp T)) (i : ℕ) (hi : i < os.length) :
    encNLU tg os = encNLU tg (os.take i) ++ encNU tg os[i] ++ encNLU tg (os.drop (i + 1)) := by
  have e : os = os.take i ++ os[i] :: os.drop (i + 1) := by
    conv_lhs => rw [← List.take_append_drop i os, List.drop_eq_getElem_cons hi]
  calc encNLU tg os = encNLU tg (os.take i ++ os[i] :: os.drop (i + 1)) := congrArg _ e
    _ = _ := by simp only [encNLU, List.flatMap_append, List.flatMap_cons, List.append_assoc]

theorem encNU_mem_shift (sh : ℕ) (os : List (NOp T)) (i : ℕ) (hi : i < os.length) {y : ℤ}
    (hy : y ∈ encNU tg (NOp.shift sh os[i])) : y ∈ encNLU tg (shiftN sh os) := by
  simp only [encNLU, shiftN, List.mem_flatMap, List.mem_map]
  exact ⟨_, ⟨os[i], List.getElem_mem hi, rfl⟩, hy⟩

/-- **One step of the shift fold.** -/
theorem shStep_pt (os : List (NOp T)) {F : Mem → Prop} (hF : Stable F) (a sh i b : ℕ) {Bv : ℕ} (hB : 4 ≤ Bv)
    (hH : ∀ m, F m → HeapAt m a (encNLU tg os))
    (hv : ∀ y ∈ encNLU tg (shiftN sh os), y.natAbs < 2 ^ Bv) :
    PT shStepP 6 [(a : ℤ), ((encNLU tg os).length : ℤ), (sh : ℤ), (i : ℤ), (b : ℤ),
        ((shS tg sh os i).length : ℤ)]
      (fun m => F m ∧ HeapAt m b (shS tg sh os i)) (shS tg sh os (i + 1))
      (15 * (encNLU tg os).length + 40) Bv := by
  have hFb := hF.heapAt b (shS tg sh os i)
  have hlS : (shS tg sh os i).length ≤ (encNLU tg os).length := by
    rw [shS_len]
    conv_rhs => rw [← List.take_append_drop i os]
    rw [encNLU_appK, List.length_append]; omega
  have h1 : PT (outHP.call 2 6 [.var 4, .var 5]) 6
      [(a : ℤ), ((encNLU tg os).length : ℤ), (sh : ℤ), (i : ℤ), (b : ℤ), ((shS tg sh os i).length : ℤ)]
      (fun m => F m ∧ HeapAt m b (shS tg sh os i)) (shS tg sh os i) (7 * (shS tg sh os i).length + 2) Bv :=
    PT.call (outH_twin (shS tg sh os i) b) [.var 4, .var 5] rfl (by decide) (by simp [Atom.lmax])
      (fun m hm => ⟨rfl, hm.2⟩) (fun _ _ => rfl) le_rfl (Nat.zero_le _)
  by_cases hi : i < os.length
  · have hL : (shS tg sh os i).length < (encNLU tg os).length := by
      rw [shS_len, encNLU_splitK tg os i hi]
      have := three_le_encNUK tg os[i]
      simp only [List.length_append]; omega
    have hE := entry_pt tg os[i] hF a sh (shS tg sh os i).length hB
      (fun m hm => by
        have h := hH m hm
        rw [encNLU_splitK tg os i hi] at h
        rw [shS_len]
        exact heapAt_sub h)
      (fun y hy => hv y (encNU_mem_shift tg sh os i hi hy))
    have h2 : PT (.bind .lt (.var 5) (.var 1) (.ite (.var 6) (entryP.call 3 7 [.var 0, .var 2, .var 5]) .skip)) 6
        [(a : ℤ), ((encNLU tg os).length : ℤ), (sh : ℤ), (i : ℤ), (b : ℤ), ((shS tg sh os i).length : ℤ)]
        (fun m => F m ∧ HeapAt m b (shS tg sh os i)) (encNU tg (NOp.shift sh os[i]))
        (nopSz os[i] * 8 + 30 + 1 + 1) Bv :=
      PT.bind .lt (.var 5) (.var 1) (by decide) (by decide) (v := 1)
        (by show (if ((shS tg sh os i).length : ℤ) < ((encNLU tg os).length : ℤ) then (1 : ℤ) else 0) = 1
            rw [ite_eq_left_iff.2 (fun h => absurd (by exact_mod_cast hL) h)])
        (fun Z m _ hBZ _ _ => by
          have : 2 ^ 1 ≤ 2 ^ Z := Nat.pow_le_pow_right (by norm_num) (by omega)
          simp; omega)
        (PT.ite_t (.var 6) (by decide) (by show (1 : ℤ) ≠ 0; decide) (by simp [LProg.WS])
          (PT.call (k := 7) hE [.var 0, .var 2, .var 5] rfl (by decide) (by simp [Atom.lmax])
            (fun m hm => ⟨rfl, hm.1⟩) (fun _ _ => rfl) le_rfl le_rfl))
    have := PT.seq hFb h1 h2
    rw [← shS_succ_lt tg sh os i hi] at this
    refine PT.mono this (fun _ h => h) ?_ le_rfl
    have := nopSz_le_encNU tg os[i]
    have h3 : (encNU tg os[i]).length ≤ (encNLU tg os).length := by
      rw [encNLU_splitK tg os i hi]; simp only [List.length_append]; omega
    omega
  · have hL : (shS tg sh os i).length = (encNLU tg os).length := by
      rw [shS_len, List.take_of_length_le (by omega)]
    have hws0 : (entryP.call 3 7 [.var 0, .var 2, .var 5]).WS 7 :=
      ws_call (k := 3) (d := 7) rfl (by decide) entryP 0
        (by simp [entryP, lookP, gateP, lookLoopP, outsP, LProg.WS, Atom.WS])
    have h2 : PT (.bind .lt (.var 5) (.var 1) (.ite (.var 6) (entryP.call 3 7 [.var 0, .var 2, .var 5]) .skip)) 6
        [(a : ℤ), ((encNLU tg os).length : ℤ), (sh : ℤ), (i : ℤ), (b : ℤ), ((shS tg sh os i).length : ℤ)]
        (fun m => F m ∧ HeapAt m b (shS tg sh os i)) [] (0 + 1 + 1) Bv :=
      PT.bind .lt (.var 5) (.var 1) (by decide) (by decide) (v := 0)
        (by show (if ((shS tg sh os i).length : ℤ) < ((encNLU tg os).length : ℤ) then (1 : ℤ) else 0) = 0
            rw [ite_eq_right_iff.2 (fun h => absurd h (by rw [hL]; exact lt_irrefl _))])
        (fun Z m _ hBZ _ _ => by simp)
        (PT.ite_f (.var 6) (by decide) rfl hws0 PT.skip)
    have := PT.seq hFb h1 h2
    have heq := shS_succ_ge tg sh os i (by omega)
    exact PT.mono (PT.congr this rfl (by rw [List.append_nil, heq])) (fun _ h => h) (by omega) le_rfl

/-- **The shift** of a heap-held entry list. -/
theorem shN_pt (os : List (NOp T)) {F : Mem → Prop} (hF : Stable F) (a sh : ℕ) {Bv : ℕ} (hB : 4 ≤ Bv)
    (hH : ∀ m, F m → HeapAt m a (encNLU tg os))
    (hv : ∀ y ∈ encNLU tg (shiftN sh os), y.natAbs < 2 ^ Bv) :
    PT shNP 3 [(a : ℤ), ((encNLU tg os).length : ℤ), (sh : ℤ)] F (encNLU tg (shiftN sh os))
      (50 * ((encNLU tg os).length + 1) ^ 2) Bv := by
  have hfold := PT.fold (k := 3) (env := [(a : ℤ), ((encNLU tg os).length : ℤ), (sh : ℤ)]) (F := F) (B := Bv)
    (init := .skip) (step := shStepP) (.var 1) (K := (encNLU tg os).length) (s := shS tg sh os) (WI := 0)
    (Wu := 15 * (encNLU tg os).length + 40) (Ls := (encNLU tg os).length) rfl (by decide) rfl
    (by simp [Atom.lmax]) (by omega) hF
    (shStep_pt tg os hF a sh 0 0 hB hH hv).ws
    (PT.congr PT.skip rfl (by simp [shS, shiftN, encNLU]))
    (fun i b _ => PT.congr (shStep_pt tg os hF a sh i b hB hH hv) rfl rfl)
    (fun i _ => by
      rw [shS_len]
      conv_rhs => rw [← List.take_append_drop i os]
      rw [encNLU_appK, List.length_append]; omega)
  have hK : shS tg sh os (encNLU tg os).length = encNLU tg (shiftN sh os) := by
    simp only [shS, List.take_of_length_le (length_le_encNLU tg os)]
  rw [hK] at hfold
  refine PT.mono hfold (fun _ h => h) ?_ le_rfl
  nlinarith

end Shift

end LP

end IBC

end LinearQuerySynthesis

-- ===== Asm4 =====

set_option autoImplicit false

/-!
* `codeL_pt`: `codeLP` writes `codeL (l.flatMap NOp.code)` from `encNL _ 1 l` on the heap (every lookup
  of `l` into one wire, as for `EOp Unit 1`).
* `pow_pt`: `powP` writes `[2 ^ n]`.
* `j_pt`: `jP` writes `[d, Prm.J n]` (the schedule from `2 ^ n` after `180 n` steps, and the number
  of its steps from at least `256`).
-/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

open Exec Gen Refined.RS.GenA2 Elem

/-! ### Address and comparison steps -/

section Steps

variable {k : ℕ} {env : List ℤ} {F : Mem → Prop} {O : List ℤ} {W B : ℕ}

/-- A bind whose value is a natural number at most the heap length. -/
theorem PT.bindA {body : LProg} (o : Op) (a b : Atom) (ha : a.WS k) (hb : b.WS k) {x : ℕ}
    (hv : o.app (a.ev env) (b.ev env) = (x : ℤ)) (hx : ∀ m, F m → x ≤ m.heap.length)
    (h : PT body (k + 1) (env ++ [(x : ℤ)]) F O W B) : PT (.bind o a b body) k env F O (W + 1) B :=
  PT.bind o a b ha hb hv (fun _ m hm _ hM _ => natAbs_le_heap hM (hx m hm) rfl) h

/-- A bind whose value is `0` or `1`. -/
theorem PT.bind01 {body : LProg} (o : Op) (a b : Atom) (ha : a.WS k) (hb : b.WS k) {v : ℤ}
    (hv : o.app (a.ev env) (b.ev env) = v) (h01 : v = 0 ∨ v = 1) (hB : 1 ≤ B)
    (h : PT body (k + 1) (env ++ [v]) F O W B) : PT (.bind o a b body) k env F O (W + 1) B :=
  PT.bind o a b ha hb hv (fun Z _ _ hBZ _ _ => by
    have : 2 ≤ 2 ^ Z := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ Z := Nat.pow_le_pow_right (by norm_num) (by omega)
    rcases h01 with rfl | rfl <;> simp only [Int.natAbs_zero, Int.natAbs_one] <;> omega) h

/-- A bind whose value is below `2 ^ B`. -/
theorem PT.bindV {body : LProg} (o : Op) (a b : Atom) (ha : a.WS k) (hb : b.WS k) {v : ℤ}
    (hv : o.app (a.ev env) (b.ev env) = v) (hvB : v.natAbs < 2 ^ B)
    (h : PT body (k + 1) (env ++ [v]) F O W B) : PT (.bind o a b body) k env F O (W + 1) B :=
  PT.bind o a b ha hb hv (fun _ _ _ hBZ _ _ => natAbs_lift hBZ hvB) h

/-- A read of cell `j` of a heap-held list. -/
theorem PT.hgetH {body : LProg} (a : Atom) (ha : a.WS k) {base j : ℕ} {l : List ℤ}
    (hx : a.ev env = ((base + j : ℕ) : ℤ)) (hj : j < l.length) (hH : ∀ m, F m → HeapAt m base l)
    (h : PT body (k + 1) (env ++ [l.getD j 0]) F O W B) : PT (.hget a body) k env F O (W + 2) B :=
  PT.hget a ha (fun m hm => heapAt_get (hH m hm) hj hx) h

end Steps

/-! ### Rows of `encNL _ 1` to `NOp.code` -/

/-- Every lookup into one wire. -/
def K1 : NOp Unit → Prop
  | .g _ => True
  | .look _ tgt => tgt.length = 1

theorem length_encN1 (o : NOp Unit) (h : K1 o) : (encN (fun _ => (0 : ℤ)) 1 o).length = 4 := by
  cases o with
  | g e => cases e <;> rfl
  | look t tgt => simp only [K1] at h; simp [encN, h]

theorem length_encNL1 (l : List (NOp Unit)) (hl : ∀ o ∈ l, K1 o) :
    (encNL (fun _ => (0 : ℤ)) 1 l).length = 4 * l.length := by
  induction l with
  | nil => rfl
  | cons o l ih =>
    simp only [encNL, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
    rw [ih (fun o' h' => hl o' (by simp [h'])), length_encN1 o (hl o (by simp))]; ring

theorem encNL_append {T : Type} (tg : T → ℤ) (K : ℕ) (l₁ l₂ : List (NOp T)) :
    encNL tg K (l₁ ++ l₂) = encNL tg K l₁ ++ encNL tg K l₂ := by
  simp [encNL, List.flatMap_append]

theorem heapAt_rowK {m : Mem} {a : ℕ} {l : List (NOp Unit)} (hl : ∀ o ∈ l, K1 o)
    (h : HeapAt m a (encNL (fun _ => (0 : ℤ)) 1 l)) {k : ℕ} (hk : k < l.length) :
    HeapAt m (a + 4 * k) (encN (fun _ => (0 : ℤ)) 1 l[k]) := by
  have e0 : l = l.take k ++ l[k] :: l.drop (k + 1) := by
    conv_lhs => rw [← List.take_append_drop k l, List.drop_eq_getElem_cons hk]
  have e : encNL (fun _ => (0 : ℤ)) 1 l = encNL (fun _ => (0 : ℤ)) 1 (l.take k) ++
      encN (fun _ => (0 : ℤ)) 1 l[k] ++ encNL (fun _ => (0 : ℤ)) 1 (l.drop (k + 1)) := by
    calc encNL (fun _ => (0 : ℤ)) 1 l = encNL (fun _ => (0 : ℤ)) 1 (l.take k ++ l[k] :: l.drop (k + 1)) :=
          congrArg _ e0
      _ = _ := by simp only [encNL, List.flatMap_append, List.flatMap_cons, List.append_assoc]
  rw [e] at h
  have := heapAt_sub h
  rwa [length_encNL1 _ (fun o ho => hl o (List.mem_of_mem_take ho)), List.length_take,
    Nat.min_eq_left hk.le] at this

section Row

variable {F : Mem → Prop} {B : ℕ}

theorem row_gate2_pt (x : ℕ) (hx3 : x < 3) (i a nr k : ℕ) (hB : 4 ≤ B)
    (hH : ∀ m, F m → HeapAt m (a + 4 * k) [(x : ℤ), (i : ℤ), 0, 0]) :
    PT convRowP 3 [(a : ℤ), (nr : ℤ), (k : ℤ)] F [(x : ℤ), (i : ℤ)] 15 B := by
  have hl : ∀ m, F m → a + 4 * k + 4 ≤ m.heap.length := fun m hm => by have := (hH m hm).1; simpa using this
  refine PT.bindA .mul (.var 2) (.lit 4) (by decide) (by decide) (x := 4 * k) (by simp [Op.app, Atom.ev]; ring)
    (fun m hm => by have := hl m hm; omega) ?_
  refine PT.bindA .add (.var 0) (.var 3) (by decide) (by decide) (x := a + 4 * k) (by simp [Op.app, Atom.ev])
    (fun m hm => by have := hl m hm; omega) ?_
  refine PT.hgetH (.var 4) (by decide) (j := 0) (by simp [Atom.ev]) (by simp) hH ?_
  refine PT.bind01 .eq (.var 5) (.lit 4) (by decide) (by decide) (v := 0)
    (by simp [Op.app, Atom.ev]; omega) (Or.inl rfl) (by omega) ?_
  refine PT.ite_f (.var 6) (by decide) rfl (by simp [LProg.WS, Atom.WS, outsP]) ?_
  refine PT.bindA .add (.var 4) (.lit 1) (by decide) (by decide) (x := a + 4 * k + 1) (by simp [Op.app, Atom.ev])
    (fun m hm => by have := hl m hm; omega) ?_
  refine PT.hgetH (.var 7) (by decide) (j := 1) (by simp [Atom.ev]) (by simp) hH ?_
  refine PT.bind01 .eq (.var 5) (.lit 3) (by decide) (by decide) (v := 0)
    (by simp [Op.app, Atom.ev]; omega) (Or.inl rfl) (by omega) ?_
  refine PT.ite_f (.var 9) (by decide) rfl (by simp [LProg.WS, Atom.WS, outsP]) ?_
  exact PT.outs [.var 5, .var 8] (by decide) (by simp [Atom.lmax]) (by simp [Atom.ev])

theorem row_cnot_pt (c t a nr k : ℕ) (hB : 4 ≤ B)
    (hH : ∀ m, F m → HeapAt m (a + 4 * k) [3, (c : ℤ), (t : ℤ), 0]) :
    PT convRowP 3 [(a : ℤ), (nr : ℤ), (k : ℤ)] F [3, (c : ℤ), (t : ℤ)] 20 B := by
  have hl : ∀ m, F m → a + 4 * k + 4 ≤ m.heap.length := fun m hm => by have := (hH m hm).1; simpa using this
  refine PT.bindA .mul (.var 2) (.lit 4) (by decide) (by decide) (x := 4 * k) (by simp [Op.app, Atom.ev]; ring)
    (fun m hm => by have := hl m hm; omega) ?_
  refine PT.bindA .add (.var 0) (.var 3) (by decide) (by decide) (x := a + 4 * k) (by simp [Op.app, Atom.ev])
    (fun m hm => by have := hl m hm; omega) ?_
  refine PT.hgetH (.var 4) (by decide) (j := 0) (by simp [Atom.ev]) (by simp) hH ?_
  refine PT.bind01 .eq (.var 5) (.lit 4) (by decide) (by decide) (v := 0)
    (by simp [Op.app, Atom.ev]) (Or.inl rfl) (by omega) ?_
  refine PT.ite_f (.var 6) (by decide) rfl (by simp [LProg.WS, Atom.WS, outsP]) ?_
  refine PT.bindA .add (.var 4) (.lit 1) (by decide) (by decide) (x := a + 4 * k + 1) (by simp [Op.app, Atom.ev])
    (fun m hm => by have := hl m hm; omega) ?_
  refine PT.hgetH (.var 7) (by decide) (j := 1) (by simp [Atom.ev]) (by simp) hH ?_
  refine PT.bind01 .eq (.var 5) (.lit 3) (by decide) (by decide) (v := 1)
    (by simp [Op.app, Atom.ev]) (Or.inr rfl) (by omega) ?_
  refine PT.ite_t (.var 9) (by decide) (by simp [Atom.ev]) (by simp [LProg.WS, Atom.WS, outsP]) ?_
  refine PT.bindA .add (.var 4) (.lit 2) (by decide) (by decide) (x := a + 4 * k + 2) (by simp [Op.app, Atom.ev])
    (fun m hm => by have := hl m hm; omega) ?_
  refine PT.hgetH (.var 10) (by decide) (j := 2) (by simp [Atom.ev]) (by simp) hH ?_
  exact PT.outs [.var 5, .var 8, .var 11] (by decide) (by simp [Atom.lmax]) (by simp [Atom.ev])

theorem row_look_pt (w a nr k : ℕ) (hB : 4 ≤ B)
    (hH : ∀ m, F m → HeapAt m (a + 4 * k) [4, 0, 1, (w : ℤ)]) :
    PT convRowP 3 [(a : ℤ), (nr : ℤ), (k : ℤ)] F [4, 1, (w : ℤ)] 18 B := by
  have hl : ∀ m, F m → a + 4 * k + 4 ≤ m.heap.length := fun m hm => by have := (hH m hm).1; simpa using this
  refine PT.bindA .mul (.var 2) (.lit 4) (by decide) (by decide) (x := 4 * k) (by simp [Op.app, Atom.ev]; ring)
    (fun m hm => by have := hl m hm; omega) ?_
  refine PT.bindA .add (.var 0) (.var 3) (by decide) (by decide) (x := a + 4 * k) (by simp [Op.app, Atom.ev])
    (fun m hm => by have := hl m hm; omega) ?_
  refine PT.hgetH (.var 4) (by decide) (j := 0) (by simp [Atom.ev]) (by simp) hH ?_
  refine PT.bind01 .eq (.var 5) (.lit 4) (by decide) (by decide) (v := 1)
    (by simp [Op.app, Atom.ev]) (Or.inr rfl) (by omega) ?_
  refine PT.ite_t (.var 6) (by decide) (by simp [Atom.ev]) (by simp [LProg.WS, Atom.WS, outsP]) ?_
  refine PT.bindA .add (.var 4) (.lit 2) (by decide) (by decide) (x := a + 4 * k + 2) (by simp [Op.app, Atom.ev])
    (fun m hm => by have := hl m hm; omega) ?_
  refine PT.hgetH (.var 7) (by decide) (j := 2) (by simp [Atom.ev]) (by simp) hH ?_
  refine PT.bindA .add (.var 4) (.lit 3) (by decide) (by decide) (x := a + 4 * k + 3) (by simp [Op.app, Atom.ev])
    (fun m hm => by have := hl m hm; omega) ?_
  refine PT.hgetH (.var 9) (by decide) (j := 3) (by simp [Atom.ev]) (by simp) hH ?_
  exact PT.outs [.var 5, .var 8, .var 10] (by decide) (by simp [Atom.lmax]) (by simp [Atom.ev])

/-- **One row** `encN _ 1 o` to `NOp.code o`. -/
theorem row_pt (o : NOp Unit) (ho : K1 o) (a nr k : ℕ) (hB : 4 ≤ B)
    (hH : ∀ m, F m → HeapAt m (a + 4 * k) (encN (fun _ => (0 : ℤ)) 1 o)) :
    PT convRowP 3 [(a : ℤ), (nr : ℤ), (k : ℤ)] F (o.code.map (fun x : ℕ => (x : ℤ))) 26 B := by
  cases o with
  | g e =>
    cases e with
    | H i =>
      refine PT.mono ?_ (fun _ h => h) (show 15 ≤ 26 by omega) le_rfl
      exact row_gate2_pt 0 (by omega) i a nr k hB (fun m hm => hH m hm)
    | T i =>
      refine PT.mono ?_ (fun _ h => h) (show 15 ≤ 26 by omega) le_rfl
      exact row_gate2_pt 1 (by omega) i a nr k hB (fun m hm => hH m hm)
    | Tdg i =>
      refine PT.mono ?_ (fun _ h => h) (show 15 ≤ 26 by omega) le_rfl
      exact row_gate2_pt 2 (by omega) i a nr k hB (fun m hm => hH m hm)
    | CNOT c t =>
      refine PT.mono ?_ (fun _ h => h) (show 20 ≤ 26 by omega) le_rfl
      exact row_cnot_pt c t a nr k hB (fun m hm => hH m hm)
  | look t tgt =>
    simp only [K1] at ho
    obtain ⟨w, rfl⟩ : ∃ w, tgt = [w] := by
      match tgt, ho with
      | [w], _ => exact ⟨w, rfl⟩
    refine PT.mono ?_ (fun _ h => h) (show 18 ≤ 26 by omega) le_rfl
    exact row_look_pt w a nr k hB (fun m hm => by simpa [encN] using hH m hm)

theorem range_flatMap_get {α β : Type*} (l : List α) (g : α → List β) :
    (List.range l.length).flatMap (fun k => (l[k]?.map g).getD []) = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map, List.flatMap_cons]
    simp only [List.getElem?_cons_zero, Option.map_some, Option.getD_some, List.getElem?_cons_succ]
    rw [ih]

/-- **The rows** of `encNL _ 1 l` to `l.flatMap NOp.code`. -/
theorem conv_pt (l : List (NOp Unit)) (hl : ∀ o ∈ l, K1 o) (hF : Stable F) (a : ℕ) (hB : 4 ≤ B)
    (hH : ∀ m, F m → HeapAt m a (encNL (fun _ => (0 : ℤ)) 1 l)) :
    PT convP 2 [(a : ℤ), (l.length : ℤ)] F ((l.flatMap NOp.code).map (fun x : ℕ => (x : ℤ)))
      (2 + l.length * 28) B := by
  have := PT.loop (k := 2) (env := [(a : ℤ), (l.length : ℤ)]) (F := F) (B := B) (body := convRowP) (.var 1)
    (K := l.length)
    (f := fun k => (l[k]?.map (fun o => o.code.map (fun x : ℕ => (x : ℤ)))).getD []) (Wu := 26) rfl (by decide)
    rfl hF (by simp [convRowP, LProg.WS, Atom.WS, outsP])
    (fun k hk => by
      rw [List.getElem?_eq_getElem hk]
      exact row_pt l[k] (hl _ (List.getElem_mem hk)) a l.length k hB (fun m hm => heapAt_rowK hl (hH m hm) hk))
  rw [range_flatMap_get, ← List.map_flatMap] at this
  exact this

theorem codeL_cast (l : List ℕ) :
    (codeL l).map (fun x : ℕ => (x : ℤ)) = [((l.map (fun x : ℕ => (x : ℤ))).length : ℤ)] ++
      l.map (fun x : ℕ => (x : ℤ)) := by
  simp [codeL]

/-- **`codeL` of the rows.** -/
theorem codeL_pt (l : List (NOp Unit)) (hl : ∀ o ∈ l, K1 o) (hF : Stable F) (a : ℕ) (hB : 4 ≤ B)
    (hH : ∀ m, F m → HeapAt m a (encNL (fun _ => (0 : ℤ)) 1 l)) :
    PT codeLP 2 [(a : ℤ), (l.length : ℤ)] F ((codeL (l.flatMap NOp.code)).map (fun x : ℕ => (x : ℤ)))
      (10 + 2 * l.length * 28) B := by
  have hc := conv_pt l hl hF a hB hH
  have hcall : ∀ x : ℤ,
      PT (convP.call 2 3 [.var 0, .var 1]) 3 [(a : ℤ), (l.length : ℤ), x] F
        ((l.flatMap NOp.code).map (fun x : ℕ => (x : ℤ))) (2 + l.length * 28) B := fun x =>
    PT.call hc [.var 0, .var 1] rfl (by decide) (by simp [Atom.lmax])
      (fun m hm => ⟨rfl, hm⟩) (fun _ _ => rfl) le_rfl le_rfl
  have := PT.count (k := 2) (env := [(a : ℤ), (l.length : ℤ)]) hF
    (fun bl => hcall (bl : ℤ))
    (PT.seq hF (PT.out (.var 2) (by decide) (by simp [Atom.lmax]) rfl) (hcall _))
  rw [codeL_cast]
  refine PT.mono this (fun _ h => h) ?_ le_rfl
  ring_nf; omega

end Row

/-! ### `2 ^ n` -/

section Pow

variable {F : Mem → Prop} {B : ℕ}

theorem powStep_pt (n i b : ℕ) (hi : i < n) (hn : n < B)
    (hH : ∀ m, F m → HeapAt m b [((2 ^ i : ℕ) : ℤ)]) :
    PT powStepP 4 [(n : ℤ), (i : ℤ), (b : ℤ), 1] F [((2 ^ (i + 1) : ℕ) : ℤ)] 5 B := by
  refine PT.hgetH (.var 2) (by decide) (j := 0) (by simp [Atom.ev]) (by simp) hH ?_
  refine PT.bindV .add (.var 4) (.var 4) (by decide) (by decide) (v := ((2 ^ (i + 1) : ℕ) : ℤ))
    (by simp [Op.app, Atom.ev, pow_succ]; ring) ?_ ?_
  · rw [Int.natAbs_natCast]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  exact PT.out (.var 5) (by decide) (by simp [Atom.lmax]) (by simp [Atom.ev])

/-- **`2 ^ n`.** -/
theorem pow_pt (hF : Stable F) (n : ℕ) (hn : n < B) (hB2 : 2 ≤ B) :
    PT powP 1 [(n : ℤ)] F [((2 ^ n : ℕ) : ℤ)] (2 + n * 44 + 46) B := by
  have := PT.fold (k := 1) (env := [(n : ℤ)]) (F := F) (B := B) (init := .out (.lit 1)) (step := powStepP)
    (.var 0) (K := n) (s := fun i => [((2 ^ i : ℕ) : ℤ)]) (WI := 2) (Wu := 5) (Ls := 1) rfl (by decide) rfl
    (by simp [Atom.lmax]) hB2 hF (by simp [powStepP, LProg.WS, Atom.WS])
    (PT.out (.lit 1) (by decide) (by simp [Atom.lmax]; omega) (by simp [Atom.ev]))
    (fun i b hi => PT.congr (powStep_pt n i b hi hn (fun m hm => hm.2)) (by simp) rfl)
    (fun _ _ => by simp)
  exact PT.mono this (fun _ h => h) (by omega) le_rfl

end Pow

/-! ### `J` -/

section J

theorem sched_le (d : ℕ) : scheduleNext d ≤ d := by
  unfold scheduleNext; split_ifs <;> omega

theorem sched_iter_le (t d : ℕ) : scheduleNext^[t] d ≤ d := by
  induction t with
  | zero => exact le_rfl
  | succ t ih => rw [Function.iterate_succ_apply']; exact (sched_le _).trans ih

theorem sched_fix {d : ℕ} (hd : d < 256) : scheduleNext d = d := by
  unfold scheduleNext; rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]

theorem sched_after_J (n : ℕ) : ∀ i, Prm.J n ≤ i → scheduleNext^[i] (2 ^ n) < 256
  | i, h => by
    induction i with
    | zero =>
      have h0 : Prm.J n = 0 := by omega
      have := Prm.J_spec n
      rw [h0] at this; exact this
    | succ i ih =>
      rcases Nat.eq_or_lt_of_le h with h' | h'
      · rw [← h']; exact Prm.J_spec n
      · have := ih (by omega)
        rw [Function.iterate_succ_apply', sched_fix this]; exact this

/-- The state of the `J` fold. -/
def jS (n i : ℕ) : List ℤ := [((scheduleNext^[i] (2 ^ n) : ℕ) : ℤ), ((min i (Prm.J n) : ℕ) : ℤ)]

theorem jS_succ (n i : ℕ) :
    jS n (i + 1) = [(((scheduleNext^[i] (2 ^ n) : ℕ) : ℤ) -
        (if (256 : ℤ) ≤ ((scheduleNext^[i] (2 ^ n) : ℕ) : ℤ) then 1 else 0) *
          (((scheduleNext^[i] (2 ^ n) : ℕ) : ℤ) / 128)),
      ((min i (Prm.J n) : ℕ) : ℤ) + (if (256 : ℤ) ≤ ((scheduleNext^[i] (2 ^ n) : ℕ) : ℤ) then 1 else 0)] := by
  obtain ⟨d, hd⟩ : ∃ d, scheduleNext^[i] (2 ^ n) = d := ⟨_, rfl⟩
  simp only [jS, Function.iterate_succ_apply', hd]
  by_cases h : 256 ≤ d
  · have hi : i < Prm.J n := by
      by_contra hc; have := sched_after_J n i (by omega); omega
    have e1 : scheduleNext d = d - d / 128 := by unfold scheduleNext; rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
    have e2 : ((d : ℤ) / 128) = ((d / 128 : ℕ) : ℤ) := by push_cast; rfl
    rw [e1, ite_eq_left_of_eq_true _ _ (eq_true (by exact_mod_cast h)), e2, min_eq_left (show i + 1 ≤ Prm.J n by omega),
      min_eq_left (show i ≤ Prm.J n by omega)]
    have : d / 128 ≤ d := Nat.div_le_self _ _
    push_cast [this]; ring_nf
  · have hJ : Prm.J n ≤ i := by
      by_contra hc; have := Prm.J_min n (m := i) (by omega); omega
    rw [sched_fix (by omega), ite_eq_right_of_eq_false _ _ (eq_false (by exact_mod_cast h)), min_eq_right (show Prm.J n ≤ i + 1 by omega),
      min_eq_right hJ]
    simp

variable {F : Mem → Prop} {B : ℕ}

theorem jStep_pt (n X K i b : ℕ) (hn : 2 ^ n < 2 ^ B) (hK : K < 2 ^ B) (hiK : i < K) (hB : 256 ≤ B)
    (hH : ∀ m, F m → HeapAt m b (jS n i)) :
    PT jStepP 6 [(n : ℤ), (X : ℤ), (K : ℤ), (i : ℤ), (b : ℤ), 2] F (jS n (i + 1)) 14 B := by
  obtain ⟨d, hd⟩ : ∃ d, scheduleNext^[i] (2 ^ n) = d := ⟨_, rfl⟩
  have hdn : d ≤ 2 ^ n := hd ▸ sched_iter_le i _
  have hH' : ∀ m, F m → HeapAt m b [(d : ℤ), ((min i (Prm.J n) : ℕ) : ℤ)] := fun m hm => by
    have := hH m hm; simp only [jS, hd] at this; exact this
  have hl : ∀ m, F m → b + 2 ≤ m.heap.length := fun m hm => by have := (hH' m hm).1; simpa using this
  rw [jS_succ, hd]
  refine PT.hgetH (.var 4) (by decide) (j := 0) (by simp [Atom.ev]) (by simp) hH' ?_
  refine PT.bindA .add (.var 4) (.lit 1) (by decide) (by decide) (x := b + 1) (by simp [Op.app, Atom.ev])
    (fun m hm => by have := hl m hm; omega) ?_
  refine PT.hgetH (.var 7) (by decide) (j := 1) (by simp [Atom.ev]) (by simp) hH' ?_
  refine PT.bind01 .le (.lit 256) (.var 6) (by decide) (by decide)
    (v := if (256 : ℤ) ≤ (d : ℤ) then 1 else 0) (by simp [Op.app, Atom.ev]) (by split_ifs <;> simp) (by omega) ?_
  have hdB : (d : ℤ).natAbs < 2 ^ B := by rw [Int.natAbs_natCast]; omega
  refine PT.bindV .div (.var 6) (.lit 128) (by decide) (by decide) (v := (d : ℤ) / 128)
    (by simp [Op.app, Atom.ev]) ?_ ?_
  · have : ((d : ℤ) / 128) = ((d / 128 : ℕ) : ℤ) := by push_cast; rfl
    rw [this, Int.natAbs_natCast]; have := Nat.div_le_self d 128; omega
  refine PT.bindV .mul (.var 9) (.var 10) (by decide) (by decide)
    (v := (if (256 : ℤ) ≤ (d : ℤ) then 1 else 0) * ((d : ℤ) / 128)) (by simp [Op.app, Atom.ev]) ?_ ?_
  · have : ((d : ℤ) / 128) = ((d / 128 : ℕ) : ℤ) := by push_cast; rfl
    rw [this]; have := Nat.div_le_self d 128
    split_ifs
    · rw [one_mul, Int.natAbs_natCast]; omega
    · simp
  refine PT.bindV .sub (.var 6) (.var 11) (by decide) (by decide)
    (v := (d : ℤ) - (if (256 : ℤ) ≤ (d : ℤ) then 1 else 0) * ((d : ℤ) / 128)) (by simp [Op.app, Atom.ev]) ?_ ?_
  · have : ((d : ℤ) / 128) = ((d / 128 : ℕ) : ℤ) := by push_cast; rfl
    rw [this]; have := Nat.div_le_self d 128
    split_ifs <;> omega
  refine PT.bindV .add (.var 8) (.var 9) (by decide) (by decide)
    (v := ((min i (Prm.J n) : ℕ) : ℤ) + (if (256 : ℤ) ≤ (d : ℤ) then 1 else 0)) (by simp [Op.app, Atom.ev]) ?_ ?_
  · have : min i (Prm.J n) ≤ i := min_le_left _ _
    split_ifs <;> omega
  exact PT.outs [.var 12, .var 13] (by decide) (by simp [Atom.lmax]) (by simp [Atom.ev])

/-- **`J`**: the schedule from `X = 2 ^ n` for `180 n` steps, and its count of steps from `≥ 256`. -/
theorem j_pt (hF : Stable F) (n : ℕ) (hn : 2 ^ n < 2 ^ B) (hK : 180 * n < 2 ^ B) (hB : 256 ≤ B) :
    PT jP 2 [(n : ℤ), ((2 ^ n : ℕ) : ℤ)] F [((scheduleNext^[180 * n] (2 ^ n) : ℕ) : ℤ), (Prm.J n : ℤ)]
      (4 + 180 * n * 60 + 61) B := by
  refine PT.bindV .mul (.var 0) (.lit 180) (by decide) (by decide) (v := ((180 * n : ℕ) : ℤ))
    (by simp [Op.app, Atom.ev]; ring) (by rw [Int.natAbs_natCast]; exact hK) ?_
  have := PT.fold (k := 3) (env := [(n : ℤ), ((2 ^ n : ℕ) : ℤ), ((180 * n : ℕ) : ℤ)]) (F := F) (B := B)
    (init := outsP [.var 1, .lit 0]) (step := jStepP) (.var 2) (K := 180 * n) (s := jS n) (WI := 4) (Wu := 14)
    (Ls := 2) rfl (by decide) rfl (by simp [Atom.lmax]) (by omega) hF
    (by simp [jStepP, LProg.WS, Atom.WS, outsP])
    (PT.outs [.var 1, .lit 0] (by decide) (by simp [Atom.lmax]) (by simp [jS, Atom.ev]))
    (fun i b hi => PT.congr (jStep_pt n (2 ^ n) (180 * n) i b hn hK hi hB (fun m hm => hm.2)) (by simp [jS]) rfl)
    (fun _ _ => by simp [jS])
  have hJ : min (180 * n) (Prm.J n) = Prm.J n := min_eq_right (Prm.J_le n)
  simp only [jS, hJ] at this
  exact PT.mono this (fun _ h => h) (by omega) le_rfl

end J

end LP

end IBC

end LinearQuerySynthesis

-- ===== Asm5 =====

set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 400000

open scoped Matrix Matrix.Norms.L2Operator Kronecker

/-!
`Prs`: the 15 row programs used by the assembly and the adjoint program `PA` (`adjNLU_twin`). `Good P C j`:
the rows of `TwinRows` (all but `eus`, which the assembly does not use) for these programs with one
constant `C` and one exponent `j`, and the target `adjNLU_twin` for `PA`. `good_of_rows`: `TwinRows`
gives such `P`, `C`, `j`.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

open Matrix SLC Elem PrepX PrepG PrepGW CoefG Bin WireA Elem.GenQ Gen Exec IBC IBC.LP

/-- The programs of the assembly. -/
structure Prs where
  Tn : LProg
  Tcf : LProg
  Tab : LProg
  Tpr : LProg
  Tec : LProg
  Ta3 : LProg
  Ttrm : LProg
  T5 : LProg
  T2 : LProg
  T6 : LProg
  Tui : LProg
  Tuo : LProg
  Ta : LProg
  Tch : LProg
  Tpm : LProg
  PA : LProg

/-- **The component twins with one constant and one exponent.** -/
structure Good (P : Prs) (C j : ℕ) : Prop where
  nums : ∀ (n p : ℕ),
    IsTwin P.Tn 2 (fun xs (_ : Mem) => xs = [(n : ℤ), (p : ℤ)])
      (fun _ _ => [((numsE n p).sE : ℤ), (numsE n p).width, (numsE n p).width3, (numsE n p).resp, (numsE n p).k1, (numsE n p).eL, (numsE n p).eE, (numsE n p).nR, (numsE n p).rq0, (numsE n p).data.length] ++ encL (numsE n p).data ++ [((numsE n p).addrIn.length : ℤ)] ++ encL (numsE n p).addrIn)
      (fun _ => C * (n + p + 1) ^ j) (fun _ => C * (n + p + 1))
  trm : ∀ (n p : ℕ) (a : ℕ),
    IsTwin P.Ttrm 3 (fun xs (m : Mem) => xs = [(n : ℤ), (p : ℤ), (a : ℤ)] ∧ (HeapAt m a (encCF (cfE n p))))
      (fun _ _ => encNLU tgP ((e0E n p).map (EOp.num num)))
      (fun _ => 64 * wszT ((e0E n p).map (EOp.num num)) + C * (n + p + 1) ^ j) (fun _ => C * (n + p + 1))
  core5 : ∀ (n p : ℕ) (i : ℕ),
    IsTwin P.T5 3 (fun xs (_ : Mem) => xs = [(n : ℤ), (p : ℤ), (i : ℤ)] ∧ (i + 1 ≤ Prm.J n))
      (fun _ _ => encC (ECirc.map num (c5E n p i)))
      (fun _ => 64 * 3 * (ECirc.map num (c5E n p i)).length + C * (n + p + 1) ^ j) (fun _ => C * (n + p + 1))
  core2 : ∀ (n p : ℕ) (i : ℕ),
    IsTwin P.T2 3 (fun xs (_ : Mem) => xs = [(n : ℤ), (p : ℤ), (i : ℤ)] ∧ (i + 1 ≤ Prm.J n))
      (fun _ _ => encC (ECirc.map num (c2E n p i)))
      (fun _ => 64 * 3 * (ECirc.map num (c2E n p i)).length + C * (n + p + 1) ^ j) (fun _ => C * (n + p + 1))
  core6 : ∀ (n p : ℕ) (i : ℕ),
    IsTwin P.T6 3 (fun xs (_ : Mem) => xs = [(n : ℤ), (p : ℤ), (i : ℤ)] ∧ (i + 1 ≤ Prm.J n))
      (fun _ _ => encC (ECirc.map num (c6E n p i)))
      (fun _ => 64 * 3 * (ECirc.map num (c6E n p i)).length + C * (n + p + 1) ^ j) (fun _ => C * (n + p + 1))
  unIn : ∀ (n p : ℕ) (i : ℕ) (c₅ c₂ : ECirc (WL n p (i + 1))) (a₅ a₂ : ℕ),
    IsTwin P.Tui 7 (fun xs (m : Mem) => xs = [(n : ℤ), (p : ℤ), (i : ℤ), (a₅ : ℤ), (c₅.length : ℤ), (a₂ : ℤ), (c₂.length : ℤ)] ∧ (i + 1 ≤ Prm.J n) ∧ (HeapAt m a₅ (encC (ECirc.map num c₅))) ∧ (HeapAt m a₂ (encC (ECirc.map num c₂))))
      (fun _ _ => encNLU tgP ((unInE n p i c₅ c₂).map (EOp.num num)))
      (fun _ => 64 * wszT ((unInE n p i c₅ c₂).map (EOp.num num)) + C * (n + p + c₅.length + c₂.length + 1) ^ j) (fun _ => C * (n + p + 1))
  unOut : ∀ (n p : ℕ) (i : ℕ) (c₅ c₂ c₆ : ECirc (WL n p (i + 1))) (a₅ a₂ a₆ : ℕ),
    IsTwin P.Tuo 9 (fun xs (m : Mem) => xs = [(n : ℤ), (p : ℤ), (i : ℤ), (a₅ : ℤ), (c₅.length : ℤ), (a₂ : ℤ), (c₂.length : ℤ), (a₆ : ℤ), (c₆.length : ℤ)] ∧ (i + 1 ≤ Prm.J n) ∧ (HeapAt m a₅ (encC (ECirc.map num c₅))) ∧ (HeapAt m a₂ (encC (ECirc.map num c₂))) ∧ (HeapAt m a₆ (encC (ECirc.map num c₆))))
      (fun _ _ => encNLU tgP ((unOutE n p i c₅ c₂ c₆).map (EOp.num num)))
      (fun _ => 64 * wszT ((unOutE n p i c₅ c₂ c₆).map (EOp.num num)) + C * (n + p + c₅.length + c₂.length + c₆.length + 1) ^ j) (fun _ => C * (n + p + 1))
  amp : ∀ (n p : ℕ) (i : ℕ) (u : List (EOp (TgE n) (KE n p) (WL n p (i + 1)))) (a : ℕ),
    IsTwin P.Ta 5 (fun xs (m : Mem) => xs = [(n : ℤ), (p : ℤ), (i : ℤ), (a : ℤ), ((encNLU tgP (u.map (EOp.num num))).length : ℤ)] ∧ (i + 1 ≤ Prm.J n) ∧ (HeapAt m a (encNLU tgP (u.map (EOp.num num)))))
      (fun _ _ => encNLU tgP ((ampE n p i u).map (EOp.num num)))
      (fun _ => 64 * wszT ((ampE n p i u).map (EOp.num num)) + C * (n + p + (encNLU tgP (u.map (EOp.num num))).length + 1) ^ j) (fun _ => C * (n + p + 1))
  ch : ∀ (n p : ℕ) (i : ℕ) (hi : i ≤ Prm.J n) (eo : List (EOp (TgE n) (KE n p) (WL n p i))) (a : ℕ),
    IsTwin P.Tch 5 (fun xs (m : Mem) => xs = [(n : ℤ), (p : ℤ), (i : ℤ), (a : ℤ), ((encNLU tgP (eo.map (EOp.num fun w => num (ιChL n p i w)))).length : ℤ)] ∧ (HeapAt m a (encNLU tgP (eo.map (EOp.num fun w => num (ιChL n p i w))))))
      (fun _ _ => encNLU tgP ((chE n p i hi eo).map (EOp.num num)))
      (fun _ => 64 * wszT ((chE n p i hi eo).map (EOp.num num)) + C * (n + p + (encNLU tgP (eo.map (EOp.num fun w => num (ιChL n p i w)))).length + 1) ^ j) (fun _ => C * (n + p + 1))
  perm : ∀ (n p : ℕ) (i : ℕ),
    IsTwin P.Tpm 3 (fun xs (_ : Mem) => xs = [(n : ℤ), (p : ℤ), (i : ℤ)] ∧ (i + 1 ≤ Prm.J n))
      (fun _ _ => encNLU tgP ((permE n p i).map (EOp.num num)))
      (fun _ => 64 * wszT ((permE n p i).map (EOp.num num)) + C * (n + p + 1) ^ j) (fun _ => C * (n + p + 1))
  ab : ∀ (n p : ℕ),
    IsTwin P.Tab 2 (fun xs (_ : Mem) => xs = [(n : ℤ), (p : ℤ)])
      (fun _ _ => encAB (abE (rCh n p) (estar (Prm.L n p))))
      (fun _ => C * (n + p + 1) ^ j) (fun _ => C * (n + p + 1))
  cf : ∀ (n p : ℕ),
    IsTwin P.Tcf 2 (fun xs (_ : Mem) => xs = [(n : ℤ), (p : ℤ)])
      (fun _ _ => encCF (cfE n p))
      (fun _ => C * (n + p + 1) ^ j) (fun _ => C * (n + p + 1))
  pref : ∀ (n p : ℕ) (o a : ℕ),
    IsTwin P.Tpr 4 (fun xs (m : Mem) => xs = [(n : ℤ), (p : ℤ), (o : ℤ), (a : ℤ)] ∧ (HeapAt m a (encAB (abE (rCh n p) (estar (Prm.L n p))))))
      (fun _ _ => encC (prefN (rCh n p) (Prm.L n p) (abE (rCh n p) (estar (Prm.L n p))) (fun q => o + num q)))
      (fun _ => 64 * 3 * (prefN (rCh n p) (Prm.L n p) (abE (rCh n p) (estar (Prm.L n p))) (fun q => o + num q)).length + C * (n + p + o + 1) ^ j) (fun _ => C * (n + p + 1))
  ec : ∀ (n p : ℕ) (os : List (EOp (TgE n) (KE n p) (WL n p (Prm.J n)))) (a : ℕ),
    IsTwin P.Tec 4 (fun xs (m : Mem) => xs = [(n : ℤ), (p : ℤ), (a : ℤ), ((encNLU tgP (os.map (EOp.num num))).length : ℤ)] ∧ (HeapAt m a (encNLU tgP (os.map (EOp.num num)))))
      (fun _ _ => encNL (fun _ => 0) 1 ((ecompile (convE n p) os).map (EOp.num num)))
      (fun _ => 64 * wszT ((ecompile (convE n p) os).map (EOp.num num)) + C * (n + p + (encNLU tgP (os.map (EOp.num num))).length + 1) ^ j) (fun _ => C * (n + p + 1))
  amp3 : ∀ (n p : ℕ) (os : List (EOp Unit 1 (CTop n p))) (a : ℕ),
    IsTwin P.Ta3 4 (fun xs (m : Mem) => xs = [(n : ℤ), (p : ℤ), (a : ℤ), (os.length : ℤ)] ∧ (HeapAt m a (encNL (fun _ => 0) 1 (os.map (EOp.num num)))))
      (fun _ _ => encNL (fun _ => 0) 1 ((amp3OpsP (dWE n p) (eRE n p) os).map (EOp.num (num : XTop n p → ℕ))))
      (fun _ => 64 * wszT ((amp3OpsP (dWE n p) (eRE n p) os).map (EOp.num (num : XTop n p → ℕ))) + C * (n + p + os.length + 1) ^ j) (fun _ => C * (n + p + 1))
  pa : ∀ {T : Type} (tg : T → ℤ) (os : List (NOp T)) (a : ℕ),
    IsTwin P.PA 2 (fun xs m => xs = [(a : ℤ), ((encNLU tg os).length : ℤ)] ∧ HeapAt m a (encNLU tg os))
      (fun _ _ => encNLU tg (nopAdjL os)) (fun _ => 12 * (encNLU tg os).length + 48 * os.length + 24)
      (fun _ => 3)

/-! ### One constant and one exponent -/

theorem IsTwin.uni {T : LProg} {k : ℕ} {pre : List ℤ → Mem → Prop} {out : List ℤ → Mem → List ℤ}
    {A Y Z : List ℤ → ℕ} {C j C' j' : ℕ}
    (h : IsTwin T k pre out (fun xs => A xs + C * Y xs ^ j) (fun xs => C * Z xs)) (hC : C ≤ C') (hj : j ≤ j')
    (hY : ∀ xs, 1 ≤ Y xs) :
    IsTwin T k pre out (fun xs => A xs + C' * Y xs ^ j') (fun xs => C' * Z xs) :=
  TW5.weaken h (fun _ _ _ hp => hp) (fun _ _ _ _ => rfl)
    (fun xs _ _ _ => Nat.add_le_add_left (Nat.mul_le_mul hC (Nat.pow_le_pow_right (hY xs) hj)) _)
    (fun _ _ _ _ => Nat.mul_le_mul_right _ hC)

theorem IsTwin.uni0 {T : LProg} {k : ℕ} {pre : List ℤ → Mem → Prop} {out : List ℤ → Mem → List ℤ}
    {Y Z : List ℤ → ℕ} {C j C' j' : ℕ}
    (h : IsTwin T k pre out (fun xs => C * Y xs ^ j) (fun xs => C * Z xs)) (hC : C ≤ C') (hj : j ≤ j')
    (hY : ∀ xs, 1 ≤ Y xs) :
    IsTwin T k pre out (fun xs => C' * Y xs ^ j') (fun xs => C' * Z xs) :=
  TW5.weaken h (fun _ _ _ hp => hp) (fun _ _ _ _ => rfl)
    (fun xs _ _ _ => Nat.mul_le_mul hC (Nat.pow_le_pow_right (hY xs) hj))
    (fun _ _ _ _ => Nat.mul_le_mul_right _ hC)

/-- **`TwinRows` gives the programs with one constant and one exponent** (`Row_eus` is not used). -/
theorem good_of_rows (h : TwinRows) : ∃ (P : Prs) (C j : ℕ), Good P C j := by
  obtain ⟨Tn, Cn, jn, hn⟩ := h.nums
  obtain ⟨Ttrm, Ctrm, jtrm, htrm⟩ := h.trm
  obtain ⟨T5, C5, j5, h5⟩ := h.core5
  obtain ⟨T2, C2, j2, h2⟩ := h.core2
  obtain ⟨T6, C6, j6, h6⟩ := h.core6
  obtain ⟨Tui, Cui, jui, hui⟩ := h.unIn
  obtain ⟨Tuo, Cuo, juo, huo⟩ := h.unOut
  obtain ⟨Ta, Ca, ja, ha⟩ := h.amp
  obtain ⟨Tch, Cch, jch, hch⟩ := h.ch
  obtain ⟨Tpm, Cpm, jpm, hpm⟩ := h.perm
  obtain ⟨Tab, Cab, jab, hab⟩ := h.ab
  obtain ⟨Tcf, Ccf, jcf, hcf⟩ := h.cf
  obtain ⟨Tpr, Cpr, jpr, hpr⟩ := h.pref
  obtain ⟨Tec, Cec, jec, hec⟩ := h.ec
  obtain ⟨Ta3, Ca3, ja3, ha3⟩ := h.amp3
  obtain ⟨PA, hPA⟩ := adjNLU_twin
  refine ⟨⟨Tn, Tcf, Tab, Tpr, Tec, Ta3, Ttrm, T5, T2, T6, Tui, Tuo, Ta, Tch, Tpm, PA⟩,
    Cn + Ctrm + C5 + C2 + C6 + Cui + Cuo + Ca + Cch + Cpm + Cab + Ccf + Cpr + Cec + Ca3,
    jn + jtrm + j5 + j2 + j6 + jui + juo + ja + jch + jpm + jab + jcf + jpr + jec + ja3, ?_⟩
  exact {
    nums := fun n p => IsTwin.uni0 (hn n p) (by omega) (by omega) (fun _ => by omega)
    trm := fun n p a => IsTwin.uni (htrm n p a) (by omega) (by omega) (fun _ => by omega)
    core5 := fun n p i => IsTwin.uni (h5 n p i) (by omega) (by omega) (fun _ => by omega)
    core2 := fun n p i => IsTwin.uni (h2 n p i) (by omega) (by omega) (fun _ => by omega)
    core6 := fun n p i => IsTwin.uni (h6 n p i) (by omega) (by omega) (fun _ => by omega)
    unIn := fun n p i c₅ c₂ a₅ a₂ => IsTwin.uni (hui n p i c₅ c₂ a₅ a₂) (by omega) (by omega) (fun _ => by omega)
    unOut := fun n p i c₅ c₂ c₆ a₅ a₂ a₆ => IsTwin.uni (huo n p i c₅ c₂ c₆ a₅ a₂ a₆) (by omega) (by omega)
      (fun _ => by omega)
    amp := fun n p i u a => IsTwin.uni (ha n p i u a) (by omega) (by omega) (fun _ => by omega)
    ch := fun n p i hi eo a => IsTwin.uni (hch n p i hi eo a) (by omega) (by omega) (fun _ => by omega)
    perm := fun n p i => IsTwin.uni (hpm n p i) (by omega) (by omega) (fun _ => by omega)
    ab := fun n p => IsTwin.uni0 (hab n p) (by omega) (by omega) (fun _ => by omega)
    cf := fun n p => IsTwin.uni0 (hcf n p) (by omega) (by omega) (fun _ => by omega)
    pref := fun n p o a => IsTwin.uni (hpr n p o a) (by omega) (by omega) (fun _ => by omega)
    ec := fun n p os a => IsTwin.uni (hec n p os a) (by omega) (by omega) (fun _ => by omega)
    amp3 := fun n p os a => IsTwin.uni (ha3 n p os a) (by omega) (by omega) (fun _ => by omega)
    pa := fun tg os a => hPA tg os a }

end GenA2

end RS

end Refined

end LinearQuerySynthesis

-- ===== Asm6 =====

set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 400000

open scoped Matrix Matrix.Norms.L2Operator Kronecker

/-!
* `PT.letU`, `PT.bindAU`, `PT.bindVU`, `PT.hgetU`, `PT.seqU`, `PT.callU`: the pinned steps with the work
  counted in units `U` (`c * U`, the count found by unification).
* `Sz n p = 2^120 (n + p + 1)^6` bounds every written list of the chain; `Ru C j n p` bounds the work of
  every component twin; `Bq C n p` is the width of the assembly.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

section Unit

variable {k : ℕ} {env : List ℤ} {F : Mem → Prop} {O : List ℤ} {B U : ℕ}

theorem PT.letU {X body : LProg} {v : List ℤ} {c : ℕ} (hk : env.length = k) (hF : Stable F)
    (hX : PT X k env F v U B) (hv : 7 * v.length + 10 ≤ 2 * U)
    (hb : ∀ h₀ : ℕ, PT body (k + 3) (env ++ [(v.length : ℤ), ((h₀ + v.length : ℕ) : ℤ), (h₀ : ℤ)])
      (fun m => F m ∧ HeapAt m h₀ v) O (c * U) B) : PT (letP k X body) k env F O ((c + 3) * U) B :=
  PT.letT hk hF hX hb (by rw [add_mul]; omega)

theorem PT.bindAU {body : LProg} {c : ℕ} (o : Op) (a b : Atom) (ha : a.WS k) (hb : b.WS k) {x : ℕ}
    (hv : o.app (a.ev env) (b.ev env) = (x : ℤ)) (hx : ∀ m, F m → x ≤ m.heap.length) (hU : 1 ≤ U)
    (h : PT body (k + 1) (env ++ [(x : ℤ)]) F O (c * U) B) : PT (.bind o a b body) k env F O ((c + 1) * U) B :=
  PT.mono (PT.bindA o a b ha hb hv hx h) (fun _ h => h) (by rw [add_mul]; omega) le_rfl

theorem PT.bindVU {body : LProg} {c : ℕ} (o : Op) (a b : Atom) (ha : a.WS k) (hb : b.WS k) {v : ℤ}
    (hv : o.app (a.ev env) (b.ev env) = v) (hvB : v.natAbs < 2 ^ B) (hU : 1 ≤ U)
    (h : PT body (k + 1) (env ++ [v]) F O (c * U) B) : PT (.bind o a b body) k env F O ((c + 1) * U) B :=
  PT.mono (PT.bindV o a b ha hb hv hvB h) (fun _ h => h) (by rw [add_mul]; omega) le_rfl

theorem PT.hgetU {body : LProg} {c : ℕ} (a : Atom) (ha : a.WS k) {base j : ℕ} {l : List ℤ}
    (hx : a.ev env = ((base + j : ℕ) : ℤ)) (hj : j < l.length) (hH : ∀ m, F m → HeapAt m base l) (hU : 2 ≤ U)
    (h : PT body (k + 1) (env ++ [l.getD j 0]) F O (c * U) B) : PT (.hget a body) k env F O ((c + 1) * U) B :=
  PT.mono (PT.hgetH a ha hx hj hH h) (fun _ h => h) (by rw [add_mul]; omega) le_rfl

theorem PT.seqU {P Q : LProg} {O₁ O₂ : List ℤ} {c : ℕ} (hF : Stable F) (h₁ : PT P k env F O₁ U B)
    (h₂ : PT Q k env F O₂ (c * U) B) : PT (.seq P Q) k env F (O₁ ++ O₂) ((c + 1) * U) B :=
  PT.mono (PT.seq hF h₁ h₂) (fun _ h => h) (by rw [add_mul]; omega) le_rfl

theorem PT.callU {T : LProg} {k' c : ℕ} {preT : List ℤ → Mem → Prop} {outT : List ℤ → Mem → List ℤ}
    {WT BT : List ℤ → ℕ} (h : IsTwin T k' preT outT WT BT) (args : List Atom) (hk : args.length = k')
    (hargs : ∀ a ∈ args, a.WS k) (hlit : ∀ a ∈ args, a.lmax ≤ B)
    (hpre : ∀ m, F m → preT (argVals env args) m) (hO : ∀ m, F m → outT (argVals env args) m = O)
    (hW : WT (argVals env args) ≤ U) (hB : BT (argVals env args) ≤ B) :
    PT (T.call k' k args) k env F O ((c + 1) * U) B :=
  PT.call h args hk hargs hlit hpre hO (hW.trans (by rw [add_mul]; omega)) hB

end Unit

end LP

end IBC

namespace Refined

namespace RS

namespace GenA2

open Matrix SLC Elem PrepX PrepG PrepGW CoefG Bin WireA Elem.GenQ Gen Exec IBC IBC.LP

/-! ### The scale -/

/-- **The size bound**: every written list of the chain has at most `Sz n p` numbers. -/
def Sz (n p : ℕ) : ℕ := 2 ^ 120 * (n + p + 1) ^ 6

/-- The argument bound of the component twins. -/
def Xz (n p : ℕ) : ℕ := 4 * Sz n p + 4

/-- **The unit of work**: every component twin works at most `Ru C j n p`. -/
def Ru (C j n p : ℕ) : ℕ := (C + 100) * Xz n p ^ (j + 2)

/-- **The width** of the assembly. -/
def Bq (C n p : ℕ) : ℕ := (C + 300) * (n + p + 1)

variable (n p : ℕ)

theorem one_le_Sz : n + p + 1 ≤ Sz n p := by
  unfold Sz
  have h1 : n + p + 1 ≤ (n + p + 1) ^ 6 := Nat.le_self_pow (by norm_num) _
  have h2 : 1 ≤ 2 ^ 120 := Nat.one_le_two_pow
  nlinarith

theorem Sz_le_X : 4 * Sz n p + 4 ≤ Xz n p := le_rfl

theorem X_le_Ru (C j : ℕ) : 100 * Xz n p ^ 2 ≤ Ru C j n p := by
  unfold Ru
  have h1 : 1 ≤ Xz n p := by unfold Xz; omega
  have : Xz n p ^ 2 ≤ Xz n p ^ (j + 2) := Nat.pow_le_pow_right h1 (by omega)
  nlinarith

/-- **The work of a component twin is at most a unit.** -/
theorem row_le_Ru (C j w Y : ℕ) (hw : w ≤ Xz n p) (hY : Y ≤ Xz n p) :
    64 * w + C * Y ^ j ≤ Ru C j n p := by
  unfold Ru
  have h1 : 1 ≤ Xz n p := by unfold Xz; omega
  have a1 : Y ^ j ≤ Xz n p ^ j := Nat.pow_le_pow_left hY j
  have a2 : Xz n p ^ j ≤ Xz n p ^ (j + 2) := Nat.pow_le_pow_right h1 (by omega)
  have a3 : Xz n p ≤ Xz n p ^ (j + 2) := by
    calc Xz n p = Xz n p ^ 1 := (pow_one _).symm
      _ ≤ Xz n p ^ (j + 2) := Nat.pow_le_pow_right h1 (by omega)
  nlinarith

theorem row0_le_Ru (C j Y : ℕ) (hY : Y ≤ Xz n p) : C * Y ^ j ≤ Ru C j n p := by
  have := row_le_Ru n p C j 0 Y (Nat.zero_le _) hY; omega

/-! ### Sizes -/

theorem nopSz_num {T : Type} {K : ℕ} {W : Type*} (f g : W → ℕ) (o : EOp T K W) :
    nopSz (EOp.num f o) = nopSz (EOp.num g o) := by
  cases o with
  | g e => rfl
  | look t tgt => simp [EOp.num, nopSz]

theorem wszT_num {T : Type} {K : ℕ} {W : Type*} (f g : W → ℕ) (l : List (EOp T K W)) :
    wszT (l.map (EOp.num f)) = wszT (l.map (EOp.num g)) := by
  simp only [wszT, List.map_map]
  congr 1
  exact List.map_congr_left (fun o _ => nopSz_num f g o)

theorem wszT_eq_wsz {T : Type} (l : List (NOp T)) : wszT l = wsz l := by
  simp only [wszT, wsz]
  congr 1

theorem encNLU_len_le {T : Type} (tg : T → ℤ) (l : List (NOp T)) : (encNLU tg l).length ≤ 2 * wszT l := by
  have := two_length_encNLU_le tg l; omega

/-- The bounds of Theorem A.2's sizes at the canonical chain. -/
theorem sizes (n p : ℕ) :
    Fintype.card (CTop n p) ≤ 2 ^ 44 * (n + p + 1) ^ 3 ∧ Fintype.card (XTop n p) ≤ 2 ^ 46 * (n + p + 1) ^ 3 ∧
      Lo n p ≤ 2 ^ 62 * (n + p + 1) ^ 3 ∧
      (amp3OpsP (dWE n p) (eRE n p) (osE n p)).length ≤ 2 ^ 64 * (n + p + 1) ^ 3 :=
  sizes_le_of (osE_clauses_pf n p)

theorem VLo_le : Vt n p * Lo n p ≤ Sz n p := by
  obtain ⟨hq, -, hLo, -⟩ := sizes n p
  unfold Vt Sz
  obtain ⟨m, hm⟩ : ∃ m, n + p + 1 = m := ⟨_, rfl⟩
  rw [hm] at hq hLo ⊢
  have hm1 : 1 ≤ m ^ 3 := Nat.one_le_pow _ _ (by omega)
  have hV : Fintype.card (CTop n p) + 3 ≤ 2 ^ 45 * m ^ 3 := by
    have : (2 : ℕ) ^ 45 = 2 * 2 ^ 44 := by norm_num
    rw [this]; nlinarith
  have := Nat.mul_le_mul hV hLo
  calc (Fintype.card (CTop n p) + 3) * Lo n p ≤ 2 ^ 45 * m ^ 3 * (2 ^ 62 * m ^ 3) := this
    _ = 2 ^ 107 * m ^ 6 := by ring
    _ ≤ 2 ^ 120 * m ^ 6 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by norm_num))

/-- **A numbered list of a level, at most `|osE|` long, has at most `Sz` numbers.** -/
theorem wszT_le (i : ℕ) (hi : i ≤ Prm.J n) (l : List (EOp (TgE n) (KE n p) (WL n p i))) (hl : l.length ≤ Lo n p)
    (f : WL n p i → ℕ) : wszT (l.map (EOp.num f)) ≤ Sz n p := by
  rw [wszT_num f num, wszT_eq_wsz]
  exact (wsz_le_VL n p i hi l hl).trans (VLo_le n p)

theorem Lo_le : Lo n p ≤ Sz n p := by
  obtain ⟨-, -, hLo, -⟩ := sizes n p
  unfold Sz
  have : (n + p + 1) ^ 3 ≤ (n + p + 1) ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
  calc Lo n p ≤ 2 ^ 62 * (n + p + 1) ^ 3 := hLo
    _ ≤ 2 ^ 120 * (n + p + 1) ^ 6 :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (by norm_num)) this

theorem amp3_le : 4 * (amp3OpsP (dWE n p) (eRE n p) (osE n p)).length ≤ Sz n p := by
  obtain ⟨-, -, -, h3⟩ := sizes n p
  unfold Sz
  have : (n + p + 1) ^ 3 ≤ (n + p + 1) ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have e : 4 * (2 ^ 64 * (n + p + 1) ^ 3) ≤ 2 ^ 120 * (n + p + 1) ^ 6 := by
    have : (4 : ℕ) * 2 ^ 64 ≤ 2 ^ 120 := by norm_num
    nlinarith
  omega

theorem fourLo_le : 4 * Lo n p ≤ Sz n p := by
  obtain ⟨-, -, hLo, -⟩ := sizes n p
  unfold Sz
  have : (n + p + 1) ^ 3 ≤ (n + p + 1) ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have e : 4 * (2 ^ 62 * (n + p + 1) ^ 3) ≤ 2 ^ 120 * (n + p + 1) ^ 6 := by
    have : (4 : ℕ) * 2 ^ 62 ≤ 2 ^ 120 := by norm_num
    nlinarith
  omega

/-- **The cores of a stage** (`length_c5X_le`, …, at `Qg ≤ 350565 m²`). -/
theorem cores_le (i : ℕ) :
    3 * (c5E n p i).length ≤ Sz n p ∧ 3 * (c2E n p i).length ≤ Sz n p ∧ 3 * (c6E n p i).length ≤ Sz n p := by
  obtain ⟨-, hL, -, -, -⟩ := params_le n p
  have hL1 : 1 ≤ Prm.L n p := by unfold Prm.L; omega
  have h5 := length_c5X_le (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p)
    (fieldDeg n) (Prm.K₁ n p) (Wch := WRE n p i) (WP := WPE n p) hL1
  have h2 := length_c2X_le (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p)
    (fieldDeg n) (Prm.K₁ n p) (Wch := WRE n p i) (WP := WPE n p) hL1
  have h6 := length_c6X_le (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p)
    (fieldDeg n) (Prm.K₁ n p) (Wch := WRE n p i) (WP := WPE n p) hL1
  have hE := LinearQuerySynthesis.Refined.estar_le (Prm.L n p)
  have hf : fieldDeg n ≤ n + p + 1 := by unfold fieldDeg; omega
  obtain ⟨m, hm⟩ : ∃ m, n + p + 1 = m := ⟨_, rfl⟩
  rw [hm] at hL hf
  have hm1 : 1 ≤ m := by omega
  have hfL : fieldDeg n * Prm.L n p ≤ 18 * m ^ 2 := (Nat.mul_le_mul hf hL).trans_eq (by ring)
  have hE2 : estar (Prm.L n p) ^ 2 ≤ 361 * m ^ 2 :=
    (Nat.pow_le_pow_left (show estar (Prm.L n p) ≤ 19 * m by omega) 2).trans_eq (by ring)
  have p12 : m ≤ m ^ 2 := Nat.le_self_pow (by norm_num) m
  have hQ : qXC (Prm.L n p) (fieldDeg n) ≤ 350565 * m ^ 2 := by
    show 675 * (estar (Prm.L n p) ^ 2 + 6 * fieldDeg n * Prm.L n p) +
      618 * (estar (Prm.L n p) + 2 * fieldDeg n * Prm.L n p) ≤ 350565 * m ^ 2
    have a1 : 6 * fieldDeg n * Prm.L n p = 6 * (fieldDeg n * Prm.L n p) := by ring
    have a2 : 2 * fieldDeg n * Prm.L n p = 2 * (fieldDeg n * Prm.L n p) := by ring
    rw [a1, a2]
    omega
  have hS : 6 * (350565 * m ^ 2) ≤ Sz n p := by
    unfold Sz
    rw [hm]
    have : m ^ 2 ≤ m ^ 6 := Nat.pow_le_pow_right hm1 (by norm_num)
    have e : (6 : ℕ) * 350565 ≤ 2 ^ 120 := by norm_num
    nlinarith
  refine ⟨?_, ?_, ?_⟩
  · show 3 * (c5X _ _ _ _ _ _ _ _ _ _).length ≤ _; omega
  · show 3 * (c2X _ _ _ _ _ _ _ _ _ _).length ≤ _; omega
  · show 3 * (c6X _ _ _ _ _ _ _ _ _ _).length ≤ _; omega

/-! ### Values -/

theorem two_pow_big (m : ℕ) (hm : 1 ≤ m) : 2 ^ 46 * m ^ 3 < 2 ^ (50 * m) := by
  have h1 : m < 2 ^ m := Nat.lt_two_pow_self
  have h3 : m ^ 3 < (2 ^ m) ^ 3 := Nat.pow_lt_pow_left h1 (by norm_num)
  have e : (2 ^ m) ^ 3 = 2 ^ (3 * m) := by rw [← pow_mul, mul_comm]
  have h4 : 2 ^ 46 * m ^ 3 < 2 ^ 46 * 2 ^ (3 * m) := by rw [e] at h3; exact Nat.mul_lt_mul_of_pos_left h3 (by positivity)
  calc 2 ^ 46 * m ^ 3 < 2 ^ 46 * 2 ^ (3 * m) := h4
    _ = 2 ^ (46 + 3 * m) := by rw [pow_add]
    _ ≤ 2 ^ (50 * m) := Nat.pow_le_pow_right (by norm_num) (by omega)

/-- **The values of a numbered entry list**: below `8 (J + 1) + V + 5` for a numbering below `V ≥ card W`. -/
theorem encNLU_val_lt {K : ℕ} {W : Type*} [Fintype W] (f : W → ℕ) {V : ℕ} (hf : ∀ w, f w < V)
    (hV : Fintype.card W ≤ V) (l : List (EOp (TgE n) K W)) :
    ∀ y ∈ encNLU tgP (l.map (EOp.num f)), y.natAbs < 8 * (Prm.J n + 1) + V + 5 := by
  intro y hy
  simp only [encNLU, List.mem_flatMap, List.mem_map] at hy
  obtain ⟨_, ⟨o, _, rfl⟩, hy⟩ := hy
  cases o with
  | g e =>
    cases e with
    | H w =>
      have := hf w
      simp only [EOp.num, encNU, IBC.LP.encG, EG.map, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl <;> omega
    | T w =>
      have := hf w
      simp only [EOp.num, encNU, IBC.LP.encG, EG.map, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl <;> omega
    | Tdg w =>
      have := hf w
      simp only [EOp.num, encNU, IBC.LP.encG, EG.map, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl <;> omega
    | CNOT c t =>
      have := hf c
      have := hf t
      simp only [EOp.num, encNU, IBC.LP.encG, EG.map, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl <;> omega
  | look t tgt =>
    have hK := Fintype.card_le_of_embedding tgt
    simp only [Fintype.card_fin] at hK
    simp only [EOp.num, encNU, List.length_ofFn, List.cons_append, List.nil_append, List.mem_cons,
      List.mem_map, List.mem_ofFn] at hy
    have ht : tgP t < 8 * ((Prm.J n + 1 : ℕ) : ℤ) := by
      unfold tgP; have := t.1.2; have := t.2.2; push_cast; omega
    have ht0 : 0 ≤ tgP t := by unfold tgP; positivity
    rcases hy with rfl | rfl | rfl | ⟨_, ⟨q, rfl⟩, rfl⟩
    · omega
    · omega
    · simp; omega
    · simp; have := hf (tgt q); omega

end GenA2

end RS

end Refined

end LinearQuerySynthesis

-- ===== Asm7 =====

set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 400000

open scoped Matrix Matrix.Norms.L2Operator Kronecker

/-!
`stage_pt`: from level `i` on the heap, `stageP` writes level `i + 1` (`eoE_succ`: the amplified input
encoder, the child with its wires shifted, the adjoint of the amplified output encoder, the
permutation). `level_pt`: `levelP` writes level `J` (`lvS n p (Prm.J n)`).
-/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

open Matrix SLC Elem PrepX PrepG PrepGW CoefG Bin WireA Elem.GenQ Gen Exec IBC IBC.LP

/-! ### Scoping of the composite programs -/

theorem ws_letP {k : ℕ} {X body : LProg} (hX : X.WS k) (hb : body.WS (k + 3)) : (letP k X body).WS k :=
  (IsTwin.mat (pre := fun _ _ => False)
    (isTwin_false (out := fun _ _ => ([] : List ℤ)) (W := fun _ => 0) (B := fun _ => 0) hX)
    (isTwin_false (out := fun _ _ => ([] : List ℤ)) (W := fun _ => 0) (B := fun _ => 0) hb)
    (fun _ _ _ h => h.elim) (fun _ => 0) (fun _ => 0) (fun _ _ _ h => h.elim) (fun _ _ _ h => h.elim)).ws

theorem ws_foldS {k : ℕ} {c : Atom} {init step : LProg} (hc : c.WS k) (hI : init.WS k)
    (hS : step.WS (k + 3)) : (foldSP k c init step).WS k :=
  (IsTwin.foldS (pre := fun _ _ => False)
    (isTwin_false (out := fun _ _ => ([] : List ℤ)) (W := fun _ => 0) (B := fun _ => 0) hI)
    (isTwin_false (out := fun _ _ => ([] : List ℤ)) (W := fun _ => 0) (B := fun _ => 0) hS) hc
    (fun _ => 0) (fun _ _ => []) (fun _ => 0) (fun _ => 0) (fun _ => 2 + c.lmax)
    (fun _ _ _ h => h.elim) (fun _ _ _ _ => le_rfl) (fun _ _ _ _ h => h) (fun _ _ _ h => h.elim)
    (fun _ _ _ _ _ h _ _ => h.elim) (fun _ => ⟨by omega, by omega, by omega⟩)).ws

theorem ws_callA {T : LProg} {k d : ℕ} (args : List Atom) (hk : args.length = k) (hargs : ∀ a ∈ args, a.WS d)
    (hT : T.WS k) : (T.call k d args).WS d :=
  ws_call hk hargs T 0 hT

theorem ws_shN : shNP.WS 3 :=
  (shN_pt (T := Unit) (fun _ => 0) [] (F := fun _ => False) (fun _ _ _ h => h) 0 0 (le_refl 4)
    (fun _ h => h.elim) (by simp [shiftN, encNLU])).ws

/-! ### The levels -/

/-- **Level `i` of the chain, written** (`[]` above `J`). -/
noncomputable def lvS (n p i : ℕ) : List ℤ :=
  if h : i ≤ Prm.J n then encNLU tgP ((eoE n p i h).map (EOp.num num)) else []

/-- The output of the numbers twin. -/
noncomputable def numsL (n p : ℕ) : List ℤ :=
  [((numsE n p).sE : ℤ), (numsE n p).width, (numsE n p).width3, (numsE n p).resp, (numsE n p).k1,
    (numsE n p).eL, (numsE n p).eE, (numsE n p).nR, (numsE n p).rq0, (numsE n p).data.length] ++
    encL (numsE n p).data ++ [((numsE n p).addrIn.length : ℤ)] ++ encL (numsE n p).addrIn

theorem encC_len (c : List (EG ℕ)) : (encC c).length = 3 * c.length := by
  induction c with
  | nil => rfl
  | cons e c ih =>
    simp only [encC, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
    rw [ih]; cases e <;> simp [IBC.LP.encG] <;> ring

theorem num_lt' {W : Type} [Fintype W] [Enum W] (w : W) : num w < Fintype.card W := by
  rw [Enum.card_eq]; exact (Enum.equiv w).2

variable (n p : ℕ)

theorem lvS_len_le (i : ℕ) : (lvS n p i).length ≤ 2 * Sz n p := by
  unfold lvS
  split_ifs with h
  · exact (encNLU_len_le tgP _).trans (Nat.mul_le_mul_left 2
      (wszT_le n p i h _ (len_le_Lo n p i h) num))
  · simp

/-- **The values of the shifted child** are below `2^(50 m)`. -/
theorem child_val (i : ℕ) (hi : i + 1 ≤ Prm.J n) :
    ∀ y ∈ encNLU tgP ((eoE n p i (by omega)).map (EOp.num fun w => num (ιChL n p i w))),
      y.natAbs < 2 ^ (50 * (n + p + 1)) := by
  intro y hy
  have hV := card_WL_le_top n p (i + 1) hi
  have h1 := encNLU_val_lt n (fun w => num (ιChL n p i w)) (V := Fintype.card (WL n p (i + 1)))
    (fun w => num_lt' _) (Fintype.card_le_of_embedding (ιChL n p i)) _ y hy
  obtain ⟨hq, -, -, -⟩ := sizes n p
  obtain ⟨hJ, -, -, -, -⟩ := params_le n p
  have hb := two_pow_big (n + p + 1) (by omega)
  have hm3 : n + p + 1 ≤ (n + p + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
  have e44 : (2 : ℕ) ^ 44 = 17592186044416 := by norm_num
  have e46 : (2 : ℕ) ^ 46 = 70368744177664 := by norm_num
  rw [e44] at hq
  rw [e46] at hb
  omega

theorem two_pow_le_Bq (C : ℕ) : 2 ^ (50 * (n + p + 1)) ≤ 2 ^ Bq C n p :=
  Nat.pow_le_pow_right (by norm_num) (by unfold Bq; nlinarith)

theorem le_Bq (C : ℕ) : C * (n + p + 1) ≤ Bq C n p ∧ 300 ≤ Bq C n p ∧ 50 * (n + p + 1) ≤ Bq C n p := by
  unfold Bq; refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

theorem Sz_le_Ru (C j : ℕ) : 100 * (4 * Sz n p + 4) ≤ Ru C j n p := by
  have h := X_le_Ru n p C j
  have h1 : Xz n p ≤ Xz n p ^ 2 := Nat.le_self_pow (by norm_num) _
  unfold Xz at h h1; omega

/-- **Stage `i + 1`.** -/
theorem stage_pt {P : Prs} {C j : ℕ} (hG : Good P C j) (i a aN aC : ℕ) (hi : i < Prm.J n) {F : Mem → Prop}
    (hF : Stable F) (hN : ∀ m, F m → HeapAt m aN (numsL n p)) :
    PT (stageP P.T5 P.T2 P.T6 P.Tui P.Tuo P.Ta P.Tch P.Tpm P.PA) 8
      [(n : ℤ), (p : ℤ), (aN : ℤ), (aC : ℤ), (Prm.J n : ℤ), (i : ℤ), (a : ℤ), ((lvS n p i).length : ℤ)]
      (fun m => F m ∧ HeapAt m a (lvS n p i)) (lvS n p (i + 1)) (30 * Ru C j n p) (Bq C n p) := by
  have hi1 : i + 1 ≤ Prm.J n := hi
  have hS : lvS n p i = encNLU tgP ((eoE n p i hi.le).map (EOp.num num)) := dite_eq_left hi.le
  have hS1 : lvS n p (i + 1) =
      encNLU tgP ((ampE n p i (unInE n p i (c5E n p i) (c2E n p i))).map (EOp.num num)) ++
        (encNLU tgP ((chE n p i hi.le (eoE n p i hi.le)).map (EOp.num num)) ++
          (encNLU tgP (nopAdjL ((ampE n p i (unOutE n p i (c5E n p i) (c2E n p i) (c6E n p i))).map
              (EOp.num num))) ++
            encNLU tgP ((permE n p i).map (EOp.num num)))) := by
    rw [lvS, dite_eq_left hi1, eoE_succ n p i hi1]
    simp only [List.map_append, encNLU_appK, IBC.LP.num_adj]
  rw [hS, hS1]
  -- sizes and bounds
  obtain ⟨k5, k2, k6⟩ := cores_le n p i
  obtain ⟨l1, l2, l3, l4, l5, l6, l7⟩ := stage_lens n p i hi1
  have hLo := len_le_Lo n p (i + 1) hi1
  have hSz := one_le_Sz n p
  have hRu := Sz_le_Ru n p C j
  obtain ⟨hB1, hB2, hB3⟩ := le_Bq n p C
  have wS : ∀ (l : List (EOp (TgE n) (KE n p) (WL n p (i + 1)))), l.length ≤ (eoE n p (i + 1) hi1).length →
      wszT (l.map (EOp.num num)) ≤ Sz n p := fun l hl => wszT_le n p (i + 1) hi1 l (hl.trans hLo) num
  have eS : ∀ (l : List (EOp (TgE n) (KE n p) (WL n p (i + 1)))), l.length ≤ (eoE n p (i + 1) hi1).length →
      (encNLU tgP (l.map (EOp.num num))).length ≤ 2 * Sz n p :=
    fun l hl => (encNLU_len_le tgP _).trans (Nat.mul_le_mul_left 2 (wS l hl))
  have vS : ∀ x, x ≤ 2 * Sz n p → 7 * x + 10 ≤ 2 * Ru C j n p := fun x hx => by omega
  have rS : ∀ w Y, w ≤ Sz n p → Y ≤ 3 * Sz n p + 1 → 64 * w + C * Y ^ j ≤ Ru C j n p :=
    fun w Y hw hY => row_le_Ru n p C j w Y (by unfold Xz; omega) (by unfold Xz; omega)
  have hU1 : 1 ≤ Ru C j n p := by omega
  have hU2 : 2 ≤ Ru C j n p := by omega
  have hF0 := hF.heapAt a (encNLU tgP ((eoE n p i hi.le).map (EOp.num num)))
  -- the cores
  refine PT.letU rfl hF0
    (PT.call (hG.core5 n p i) [.var 0, .var 1, .var 5] rfl (by decide) (by simp [Atom.lmax])
      (fun _ _ => ⟨rfl, hi1⟩) (fun _ _ => rfl)
      (by have := rS (3 * (ECirc.map num (c5E n p i)).length) (n + p + 1) (by simp [ECirc.map]; omega) (by omega)
          rw [mul_assoc]; exact this) hB1)
    (by rw [encC_len]; apply vS; simp [ECirc.map]; omega) (fun a5 => ?_)
  refine PT.letU rfl (hF0.heapAt _ _)
    (PT.call (hG.core2 n p i) [.var 0, .var 1, .var 5] rfl (by decide) (by simp [Atom.lmax])
      (fun _ _ => ⟨rfl, hi1⟩) (fun _ _ => rfl)
      (by have := rS (3 * (ECirc.map num (c2E n p i)).length) (n + p + 1) (by simp [ECirc.map]; omega) (by omega)
          rw [mul_assoc]; exact this) hB1)
    (by rw [encC_len]; apply vS; simp [ECirc.map]; omega) (fun a2 => ?_)
  refine PT.letU rfl ((hF0.heapAt _ _).heapAt _ _)
    (PT.call (hG.core6 n p i) [.var 0, .var 1, .var 5] rfl (by decide) (by simp [Atom.lmax])
      (fun _ _ => ⟨rfl, hi1⟩) (fun _ _ => rfl)
      (by have := rS (3 * (ECirc.map num (c6E n p i)).length) (n + p + 1) (by simp [ECirc.map]; omega) (by omega)
          rw [mul_assoc]; exact this) hB1)
    (by rw [encC_len]; apply vS; simp [ECirc.map]; omega) (fun a6 => ?_)
  -- the core lengths
  refine PT.bindAU .div (.var 8) (.lit 3) (by decide) (by decide) (x := (c5E n p i).length)
    (by show (((encC (ECirc.map num (c5E n p i))).length : ℕ) : ℤ) / 3 = _
        simp only [encC_len, ECirc.map, List.length_map]; push_cast; omega) (fun m hm => by
      have := hm.1.1.2.1; rw [encC_len] at this; simp [ECirc.map] at this; omega) hU1 ?_
  refine PT.bindAU .div (.var 11) (.lit 3) (by decide) (by decide) (x := (c2E n p i).length)
    (by show (((encC (ECirc.map num (c2E n p i))).length : ℕ) : ℤ) / 3 = _
        simp only [encC_len, ECirc.map, List.length_map]; push_cast; omega) (fun m hm => by
      have := hm.1.2.1; rw [encC_len] at this; simp [ECirc.map] at this; omega) hU1 ?_
  refine PT.bindAU .div (.var 14) (.lit 3) (by decide) (by decide) (x := (c6E n p i).length)
    (by show (((encC (ECirc.map num (c6E n p i))).length : ℕ) : ℤ) / 3 = _
        simp only [encC_len, ECirc.map, List.length_map]; push_cast; omega) (fun m hm => by
      have := hm.2.1; rw [encC_len] at this; simp [ECirc.map] at this; omega) hU1 ?_
  -- the encoders
  refine PT.letU rfl (((hF0.heapAt _ _).heapAt _ _).heapAt _ _)
    (PT.call (hG.unIn n p i (c5E n p i) (c2E n p i) a5 a2) [.var 0, .var 1, .var 5, .var 10, .var 17, .var 13, .var 18]
      rfl (by decide) (by simp [Atom.lmax])
      (fun m hm => ⟨rfl, hi1, hm.1.1.2, hm.1.2⟩) (fun _ _ => rfl)
      (rS _ _ (wS _ l1) (by omega)) hB1)
    (vS _ (eS _ l1)) (fun aui => ?_)
  refine PT.letU rfl ((((hF0.heapAt _ _).heapAt _ _).heapAt _ _).heapAt _ _)
    (PT.call (hG.unOut n p i (c5E n p i) (c2E n p i) (c6E n p i) a5 a2 a6)
      [.var 0, .var 1, .var 5, .var 10, .var 17, .var 13, .var 18, .var 16, .var 19]
      rfl (by decide) (by simp [Atom.lmax])
      (fun m hm => ⟨rfl, hi1, hm.1.1.1.2, hm.1.1.2, hm.1.2⟩) (fun _ _ => rfl)
      (rS _ _ (wS _ l3) (by omega)) hB1)
    (vS _ (eS _ l3)) (fun auo => ?_)
  refine PT.letU rfl (((((hF0.heapAt _ _).heapAt _ _).heapAt _ _).heapAt _ _).heapAt _ _)
    (PT.call (hG.amp n p i (unOutE n p i (c5E n p i) (c2E n p i) (c6E n p i)) auo)
      [.var 0, .var 1, .var 5, .var 25, .var 23] rfl (by decide) (by simp [Atom.lmax])
      (fun m hm => ⟨rfl, hi1, hm.2⟩) (fun _ _ => rfl)
      (rS _ _ (wS _ l4) (by have := eS _ l3; omega)) hB1)
    (vS _ (eS _ l4)) (fun aA => ?_)
  -- the shift of the child
  refine PT.hgetU (.var 2) (by decide) (base := aN) (j := 0) rfl (by simp [numsL])
    (fun m hm => hN m hm.1.1.1.1.1.1.1) hU2 ?_
  have hsh := shN_pt tgP ((eoE n p i hi.le).map (EOp.num num)) (Bv := Bq C n p)
    (F := fun m => (((((((F m ∧ HeapAt m a (encNLU tgP ((eoE n p i hi.le).map (EOp.num num)))) ∧
        HeapAt m a5 (encC (ECirc.map num (c5E n p i)))) ∧ HeapAt m a2 (encC (ECirc.map num (c2E n p i)))) ∧
        HeapAt m a6 (encC (ECirc.map num (c6E n p i)))) ∧
        HeapAt m aui (encNLU tgP ((unInE n p i (c5E n p i) (c2E n p i)).map (EOp.num num)))) ∧
        HeapAt m auo (encNLU tgP ((unOutE n p i (c5E n p i) (c2E n p i) (c6E n p i)).map (EOp.num num)))) ∧
        HeapAt m aA (encNLU tgP ((ampE n p i (unOutE n p i (c5E n p i) (c2E n p i) (c6E n p i))).map
          (EOp.num num)))))
    (Stable.heapAt (Stable.heapAt (Stable.heapAt (Stable.heapAt (Stable.heapAt (Stable.heapAt hF0 _ _) _ _) _ _)
      _ _) _ _) _ _)
    a (Enum.card (EWXE n p)) (by omega) (fun m hm => hm.1.1.1.1.1.1.2)
    (by
      rw [← shift_child]
      intro y hy
      exact lt_of_lt_of_le (child_val n p i hi1 y hy) (two_pow_le_Bq n p C))
  rw [← shift_child] at hsh
  have hlen0 := lvS_len_le n p i
  rw [hS] at hlen0
  have hchl : (encNLU tgP ((eoE n p i hi.le).map (EOp.num fun w => num (ιChL n p i w)))).length ≤ 2 * Sz n p := by
    rw [shift_child, length_encNLU_shift]; exact hlen0
  refine PT.letU rfl ((((((hF0.heapAt _ _).heapAt _ _).heapAt _ _).heapAt _ _).heapAt _ _).heapAt _ _)
    (PT.call hsh [.var 6, .var 7, .var 29] rfl (by decide) (by simp [Atom.lmax])
      (fun m hm => ⟨rfl, hm⟩) (fun _ _ => rfl)
      (by
        have : 50 * ((encNLU tgP ((eoE n p i hi.le).map (EOp.num num))).length + 1) ^ 2 ≤
            100 * Xz n p ^ 2 := by
          have h1 : (encNLU tgP ((eoE n p i hi.le).map (EOp.num num))).length + 1 ≤ Xz n p := by
            unfold Xz; omega
          have := Nat.pow_le_pow_left h1 2
          omega
        exact this.trans (X_le_Ru n p C j))
      (by omega))
    (vS _ hchl) (fun ach => ?_)
  -- the four parts of the stage
  refine PT.seqU (Stable.heapAt (Stable.heapAt (Stable.heapAt (Stable.heapAt (Stable.heapAt (Stable.heapAt (Stable.heapAt hF0
      _ _) _ _) _ _) _ _) _ _) _ _) _ _)
    (PT.call (hG.amp n p i (unInE n p i (c5E n p i) (c2E n p i)) aui)
      [.var 0, .var 1, .var 5, .var 22, .var 20] rfl (by decide) (by simp [Atom.lmax])
      (fun m hm => ⟨rfl, hi1, hm.1.1.1.2⟩) (fun _ _ => rfl)
      (rS _ _ (wS _ l2) (by have := eS _ l1; omega)) hB1) ?_
  refine PT.seqU (Stable.heapAt (Stable.heapAt (Stable.heapAt (Stable.heapAt (Stable.heapAt (Stable.heapAt (Stable.heapAt hF0
      _ _) _ _) _ _) _ _) _ _) _ _) _ _)
    (PT.call (hG.ch n p i hi.le (eoE n p i hi.le) ach)
      [.var 0, .var 1, .var 5, .var 32, .var 30] rfl (by decide) (by simp [Atom.lmax])
      (fun m hm => ⟨rfl, hm.2⟩) (fun _ _ => rfl)
      (rS _ _ (wS _ l5) (by omega)) hB1) ?_
  refine PT.seqU (Stable.heapAt (Stable.heapAt (Stable.heapAt (Stable.heapAt (Stable.heapAt (Stable.heapAt (Stable.heapAt hF0
      _ _) _ _) _ _) _ _) _ _) _ _) _ _)
    (PT.call (hG.pa tgP ((ampE n p i (unOutE n p i (c5E n p i) (c2E n p i) (c6E n p i))).map (EOp.num num)) aA)
      [.var 28, .var 26] rfl (by decide) (by simp [Atom.lmax])
      (fun m hm => ⟨rfl, hm.1.2⟩) (fun _ _ => rfl)
      (by
        have h1 := eS _ l4
        have h2 := length_le_encNLU tgP ((ampE n p i (unOutE n p i (c5E n p i) (c2E n p i) (c6E n p i))).map
          (EOp.num num))
        have := X_le_Ru n p C j
        have h3 : Xz n p ≤ Xz n p ^ 2 := Nat.le_self_pow (by norm_num) _
        unfold Xz at h3 this
        omega)
      (by omega)) ?_
  exact PT.callU (hG.perm n p i) [.var 0, .var 1, .var 5] rfl (by decide) (by simp [Atom.lmax])
    (fun _ _ => ⟨rfl, hi1⟩) (fun _ _ => rfl) (rS _ _ (wS _ l7) (by omega)) hB1

theorem ws_stage {P : Prs} {C j : ℕ} (hG : Good P C j) :
    (stageP P.T5 P.T2 P.T6 P.Tui P.Tuo P.Ta P.Tch P.Tpm P.PA).WS 8 := by
  have w5 := (hG.core5 0 0 0).ws
  have w2 := (hG.core2 0 0 0).ws
  have w6 := (hG.core6 0 0 0).ws
  have wui := (hG.unIn 0 0 0 [] [] 0 0).ws
  have wuo := (hG.unOut 0 0 0 [] [] [] 0 0 0).ws
  have wa := (hG.amp 0 0 0 [] 0).ws
  have wch := (hG.ch 0 0 0 (Nat.zero_le _) [] 0).ws
  have wpm := (hG.perm 0 0 0).ws
  have wpa := (hG.pa (T := Unit) (fun _ => 0) [] 0).ws
  unfold stageP
  refine ws_letP (ws_callA [.var 0, .var 1, .var 5] rfl (by decide) w5) ?_
  refine ws_letP (ws_callA [.var 0, .var 1, .var 5] rfl (by decide) w2) ?_
  refine ws_letP (ws_callA [.var 0, .var 1, .var 5] rfl (by decide) w6) ?_
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  refine ws_letP (ws_callA [.var 0, .var 1, .var 5, .var 10, .var 17, .var 13, .var 18] rfl (by decide) wui) ?_
  refine ws_letP (ws_callA [.var 0, .var 1, .var 5, .var 10, .var 17, .var 13, .var 18, .var 16, .var 19] rfl
    (by decide) wuo) ?_
  refine ws_letP (ws_callA [.var 0, .var 1, .var 5, .var 25, .var 23] rfl (by decide) wa) ?_
  refine ⟨by decide, ?_⟩
  refine ws_letP (ws_callA [.var 6, .var 7, .var 29] rfl (by decide) ws_shN) ?_
  exact ⟨ws_callA [.var 0, .var 1, .var 5, .var 22, .var 20] rfl (by decide) wa,
    ws_callA [.var 0, .var 1, .var 5, .var 32, .var 30] rfl (by decide) wch,
    ws_callA [.var 28, .var 26] rfl (by decide) wpa, ws_callA [.var 0, .var 1, .var 5] rfl (by decide) wpm⟩

/-- The level work. -/
noncomputable def LW (C j n p : ℕ) : ℕ :=
  Ru C j n p + Prm.J n * (30 * Ru C j n p + 7 * (2 * Sz n p) + 32) + 14 * (2 * Sz n p) + 32

/-- **The levels**: `levelP` writes level `J`. -/
theorem level_pt {P : Prs} {C j : ℕ} (hG : Good P C j) (aN aC : ℕ) {F : Mem → Prop} (hF : Stable F)
    (hN : ∀ m, F m → HeapAt m aN (numsL n p)) (hC : ∀ m, F m → HeapAt m aC (encCF (cfE n p))) :
    PT (levelP P.Ttrm P.T5 P.T2 P.T6 P.Tui P.Tuo P.Ta P.Tch P.Tpm P.PA) 5
      [(n : ℤ), (p : ℤ), (aN : ℤ), (aC : ℤ), (Prm.J n : ℤ)] F (lvS n p (Prm.J n)) (LW C j n p) (Bq C n p) := by
  have hSz := one_le_Sz n p
  have hRu := Sz_le_Ru n p C j
  obtain ⟨hB1, hB2, hB3⟩ := le_Bq n p C
  have h0 : lvS n p 0 = encNLU tgP ((e0E n p).map (EOp.num num)) := dite_eq_left (Nat.zero_le _)
  exact PT.fold (.var 4) (K := Prm.J n) (s := lvS n p) (WI := Ru C j n p) (Wu := 30 * Ru C j n p)
    (Ls := 2 * Sz n p) rfl (by decide) rfl (by simp [Atom.lmax]) (by omega) hF (ws_stage hG)
    (PT.call (hG.trm n p aC) [.var 0, .var 1, .var 3] rfl (by decide) (by simp [Atom.lmax])
      (fun m hm => ⟨rfl, hC m hm⟩) (fun _ _ => h0.symm)
      (row_le_Ru n p C j _ _
        (by have := wszT_le n p 0 (Nat.zero_le _) (e0E n p) (len_le_Lo n p 0 (Nat.zero_le _)) num
            unfold Xz; omega)
        (by unfold Xz; omega)) hB1)
    (fun i b hi => PT.congr (stage_pt n p hG i b aN aC hi hF hN) rfl rfl)
    (fun i _ => lvS_len_le n p i)

end GenA2

end RS

end Refined

end LinearQuerySynthesis

-- ===== Asm8 =====

set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 400000

open scoped Matrix Matrix.Norms.L2Operator Kronecker

/-!
`top_pt`: the composed program `topP` writes `(oE n p).code` (the numbers, the terminal coefficients,
`2 ^ n`, `J`, the level fold, the coefficients of the reference, `rOff J = rq0 + J sE`, the reference,
the top circuit `topE` (reference, level `J`, adjoint reference), its compilation `osE`, the three-call
circuit, and the serialization `QOut.code`). `oE_twin_pf`: `TwinRows → LPTwin (fun n p => (oE n p).code)`.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

open Matrix SLC Elem PrepX PrepG PrepGW CoefG Bin WireA Elem.GenQ Gen Exec IBC IBC.LP

/-! ### Small facts -/

theorem K1_num {W : Type*} (f : W → ℕ) (o : EOp Unit 1 W) : K1 (EOp.num f o) := by
  cases o with
  | g e => trivial
  | look t tgt => simp [EOp.num, K1]

theorem K1_map {W : Type*} (f : W → ℕ) (l : List (EOp Unit 1 W)) : ∀ o ∈ l.map (EOp.num f), K1 o := by
  intro o ho
  obtain ⟨o', _, rfl⟩ := List.mem_map.1 ho
  exact K1_num f o'

theorem wszT_U1 {W : Type*} (f : W → ℕ) (l : List (EOp Unit 1 W)) :
    wszT (l.map (EOp.num f)) ≤ 3 * l.length := by
  induction l with
  | nil => simp [wszT]
  | cons o l ih =>
    have h3 : nopSz (EOp.num f o) ≤ 3 := by
      cases o with
      | g e => simp [EOp.num, nopSz]
      | look t tgt => simp [EOp.num, nopSz]
    simp only [wszT, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    omega

theorem encNLU_ofCircN {T : Type} (tg : T → ℤ) (c : ECirc ℕ) : encNLU tg (ofCircN c) = encC c := by
  induction c with
  | nil => rfl
  | cons e c ih =>
    simp only [ofCircN, List.map_cons, encNLU, List.flatMap_cons, encC] at ih ⊢
    rw [ih]; rfl

theorem rOff_eq (n p : ℕ) : ∀ i, rOff n p i = rOff n p 0 + i * Enum.card (EWXE n p)
  | 0 => by simp
  | i + 1 => by rw [rOff_succ, rOff_eq n p i]; ring

/-! ### The concatenation and the serialization -/

theorem cat_pt {F : Mem → Prop} (hF : Stable F) (c : List (EG ℕ)) (LV : List ℤ) (aP aE : ℕ) {B : ℕ}
    (hB : 2 ≤ B) (hP : ∀ m, F m → HeapAt m aP (encC c)) (hE : ∀ m, F m → HeapAt m aE LV) :
    PT catP 5 [(aP : ℤ), ((encC c).length : ℤ), (aE : ℤ), (LV.length : ℤ), (c.length : ℤ)] F
      (encC c ++ (LV ++ encC (ECirc.adj c)))
      (7 * (encC c).length + 2 + (7 * LV.length + 2 + (36 * c.length + 4))) B :=
  PT.seq hF (PT.call (outH_twin (encC c) aP) [.var 0, .var 1] rfl (by decide) (by simp [Atom.lmax])
      (fun m hm => ⟨rfl, hP m hm⟩) (fun _ _ => rfl) le_rfl (Nat.zero_le _))
    (PT.seq hF (PT.call (outH_twin LV aE) [.var 2, .var 3] rfl (by decide) (by simp [Atom.lmax])
        (fun m hm => ⟨rfl, hE m hm⟩) (fun _ _ => rfl) le_rfl (Nat.zero_le _))
      (PT.call (adjC_twin c aP) [.var 0, .var 4] rfl (by decide) (by simp [Atom.lmax])
        (fun m hm => ⟨rfl, hP m hm⟩) (fun _ _ => rfl) le_rfl hB))

theorem fin_pt {F : Mem → Prop} (hF : Stable F) (aN lN aO nO a3 n3 : ℕ) (W3 D : List ℤ)
    (ops ops3 : List (NOp Unit)) (h1 : ∀ o ∈ ops, K1 o) (h3 : ∀ o ∈ ops3, K1 o) {B : ℕ} (hB : 4 ≤ B)
    (hW3l : W3.length = 3) (hlN : D.length + 9 = lN) (hnO : ops.length = nO) (hn3 : ops3.length = n3)
    (hW3 : ∀ m, F m → HeapAt m (aN + 1) W3) (hD : ∀ m, F m → HeapAt m (aN + 9) D)
    (hO : ∀ m, F m → HeapAt m aO (encNL (fun _ => (0 : ℤ)) 1 ops))
    (hO3 : ∀ m, F m → HeapAt m a3 (encNL (fun _ => (0 : ℤ)) 1 ops3)) :
    PT finP 6 [(aN : ℤ), (lN : ℤ), (aO : ℤ), (nO : ℤ), (a3 : ℤ), (n3 : ℤ)] F
      (W3 ++ (D ++ ((codeL (ops.flatMap NOp.code)).map (fun x : ℕ => (x : ℤ)) ++
        (codeL (ops3.flatMap NOp.code)).map (fun x : ℕ => (x : ℤ)))))
      (23 + (7 * D.length + 2 + ((10 + 2 * ops.length * 28) + (10 + 2 * ops3.length * 28))) + 1 + 1 + 1) B := by
  subst hlN hnO hn3
  have hl : ∀ m, F m → aN + 9 ≤ m.heap.length := fun m hm => by have := (hD m hm).1; omega
  refine PT.bindA .add (.var 0) (.lit 1) (by decide) (by decide) (x := aN + 1) (by simp [Op.app, Atom.ev])
    (fun m hm => by have := hl m hm; omega) ?_
  refine PT.bindA .add (.var 0) (.lit 9) (by decide) (by decide) (x := aN + 9) (by simp [Op.app, Atom.ev])
    (fun m hm => by have := hl m hm; omega) ?_
  refine PT.bindA .sub (.var 1) (.lit 9) (by decide) (by decide) (x := D.length) (by simp [Op.app, Atom.ev])
    (fun m hm => by have := (hD m hm).1; omega) ?_
  refine PT.seq hF (PT.call (outH_twin W3 (aN + 1)) [.var 6, .lit 3] rfl (by decide)
    (by simp [Atom.lmax]; omega) (fun m hm => ⟨by rw [hW3l]; rfl, hW3 m hm⟩) (fun _ _ => rfl)
    (by rw [hW3l]) (Nat.zero_le _)) ?_
  refine PT.seq hF (PT.call (outH_twin D (aN + 9)) [.var 7, .var 8] rfl (by decide) (by simp [Atom.lmax])
    (fun m hm => ⟨rfl, hD m hm⟩) (fun _ _ => rfl) le_rfl (Nat.zero_le _)) ?_
  exact PT.seq hF (PT.call (codeL_pt ops h1 hF aO hB hO) [.var 2, .var 3] rfl (by decide) (by simp [Atom.lmax])
      (fun m hm => ⟨rfl, hm⟩) (fun _ _ => rfl) le_rfl le_rfl)
    (PT.call (codeL_pt ops3 h3 hF a3 hB hO3) [.var 4, .var 5] rfl (by decide) (by simp [Atom.lmax])
      (fun m hm => ⟨rfl, hm⟩) (fun _ _ => rfl) le_rfl le_rfl)

/-- The code of the output, in the pieces `finP` writes. -/
theorem code_eq (n p : ℕ) :
    (oE n p).code.map (fun x : ℕ => (x : ℤ)) =
      [((numsE n p).width : ℤ), (numsE n p).width3, (numsE n p).resp] ++
        (([((numsE n p).data.length : ℤ)] ++ encL (numsE n p).data ++ [((numsE n p).addrIn.length : ℤ)] ++
            encL (numsE n p).addrIn) ++
          ((codeL ((oE n p).ops.flatMap NOp.code)).map (fun x : ℕ => (x : ℤ)) ++
            (codeL ((oE n p).ops3.flatMap NOp.code)).map (fun x : ℕ => (x : ℤ)))) := by
  simp [QOut.code, codeL, encL, oE, List.map_append, List.append_assoc]

/-- The reference written by the row `pref` is `PcE` in the canonical numbering. -/
theorem pref_eq (n p : ℕ) :
    prefN (rCh n p) (Prm.L n p) (abE (rCh n p) (estar (Prm.L n p))) (fun q => rOff n p (Prm.J n) + num q) =
      ECirc.map num (PcE n p) :=
  (prefX_num_off (abE (rCh n p) (estar (Prm.L n p))) (qaE_num n p)).symm

/-- The top circuit, written. -/
theorem top_eq (n p : ℕ) :
    encC (ECirc.map num (PcE n p)) ++ (lvS n p (Prm.J n) ++ encC (ECirc.adj (ECirc.map num (PcE n p)))) =
      encNLU tgP ((topE n p).map (EOp.num num)) := by
  rw [topE_num, encNLU_appK, encNLU_appK, encNLU_ofCircN, encNLU_ofCircN, lvS, dite_eq_left le_rfl]

/-! ### Top-level size and offset bounds -/

theorem Sz_ge (n p : ℕ) : 10865 * (n + p + 1) ≤ Sz n p := by
  unfold Sz
  have h1 : n + p + 1 ≤ (n + p + 1) ^ 6 := Nat.le_self_pow (by norm_num) _
  have h2 : (10865 : ℕ) ≤ 2 ^ 120 := by norm_num
  nlinarith

theorem rOffJ_lt (n p : ℕ) : rOff n p (Prm.J n) < 2 ^ (50 * (n + p + 1)) := by
  have h1 := rOff_le n p (Prm.J n)
  have h2 := card_WL_le_top n p (Prm.J n) le_rfl
  obtain ⟨hq, -, -, -⟩ := sizes n p
  have hb := two_pow_big (n + p + 1) (by omega)
  have : 2 ^ 44 * (n + p + 1) ^ 3 ≤ 2 ^ 46 * (n + p + 1) ^ 3 :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by norm_num))
  omega

theorem rOffJ_le_Sz (n p : ℕ) : rOff n p (Prm.J n) ≤ Sz n p := by
  have h1 := rOff_le n p (Prm.J n)
  have h2 := card_WL_le_top n p (Prm.J n) le_rfl
  obtain ⟨hq, -, -, -⟩ := sizes n p
  unfold Sz
  have : (n + p + 1) ^ 3 ≤ (n + p + 1) ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h3 : 2 ^ 44 * (n + p + 1) ^ 3 ≤ 2 ^ 120 * (n + p + 1) ^ 6 :=
    Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (by norm_num)) this
  omega

theorem numsL_len (n p : ℕ) :
    (numsL n p).length = 11 + (numsE n p).data.length + (numsE n p).addrIn.length := by
  simp only [numsL, encL, List.length_append, List.length_cons, List.length_map, List.length_nil]
  omega

theorem topE_len_le (n p : ℕ) : 2 * (encNLU tgP ((topE n p).map (EOp.num num))).length ≤ 7 * Sz n p := by
  rw [← top_eq]
  have h1 := (len_top n p).2
  have h2 := fourLo_le n p
  have h3 := lvS_len_le n p (Prm.J n)
  unfold Lo at h2
  simp only [List.length_append, encC_len, ECirc.map, ECirc.adj, List.length_map, List.length_reverse]
  unfold Lo at h1
  omega

/-- The program `topP` after the reference (the top circuit, its compilation, the three-call circuit,
the serialization). -/
def tail2P (P : Prs) : LProg :=
  letP 32 (catP.call 5 32 [.var 30, .var 28, .var 19, .var 17, .var 31])
   (letP 35 (P.Tec.call 4 35 [.var 0, .var 1, .var 34, .var 32])
    (.bind .div (.var 35) (.lit 4)
     (letP 39 (P.Ta3.call 4 39 [.var 0, .var 1, .var 37, .var 38])
      (.bind .div (.var 39) (.lit 4)
       (finP.call 6 43 [.var 4, .var 2, .var 37, .var 38, .var 41, .var 42])))))

/-- The program `topP` after the level fold. -/
def tailP (P : Prs) : LProg :=
  letP 20 (P.Tab.call 2 20 [.var 0, .var 1])
   (.hget (.var 4) (.bind .add (.var 4) (.lit 8) (.hget (.var 24)
    (.bind .mul (.var 16) (.var 23) (.bind .add (.var 25) (.var 26)
     (letP 28 (P.Tpr.call 4 28 [.var 0, .var 1, .var 27, .var 22])
      (.bind .div (.var 28) (.lit 3) (tail2P P))))))))

/-- The bounds of the top level. -/
theorem top_bounds {C j : ℕ} (n p : ℕ) :
    (∀ Y, Y ≤ Xz n p → C * Y ^ j ≤ 10 * LW C j n p) ∧
    (∀ w Y, w ≤ Sz n p → Y ≤ 4 * Sz n p + 4 → 64 * w + C * Y ^ j ≤ 10 * LW C j n p) ∧
    (∀ x, x ≤ Ru C j n p → 7 * x + 10 ≤ 2 * (10 * LW C j n p)) ∧ Ru C j n p ≤ LW C j n p := by
  have hRu := Sz_le_Ru n p C j
  have hRL : Ru C j n p ≤ LW C j n p := by unfold LW; omega
  refine ⟨fun Y hY => ?_, fun w Y hw hY => ?_, fun x hx => by omega, hRL⟩
  · have := row0_le_Ru n p C j Y hY; omega
  · have := row_le_Ru n p C j w Y (by unfold Xz; omega) (by unfold Xz; omega); omega

/-- **The last part of the composed program**: from the numbers, level `J` and the reference on the heap,
the output code. -/
theorem tail2_pt {P : Prs} {C j : ℕ} (hG : Good P C j) (n p aN aE aP : ℕ)
    {x3 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x18 x20 x21 x22 x23 x24 x25 x26 x27 x29 : ℤ}
    {F : Mem → Prop} (hF : Stable F)
    (hN : ∀ m, F m → HeapAt m aN (numsL n p)) (hE : ∀ m, F m → HeapAt m aE (lvS n p (Prm.J n)))
    (hP : ∀ m, F m → HeapAt m aP (encC (ECirc.map num (PcE n p)))) :
    PT (tail2P P) 32 [(n : ℤ), (p : ℤ), ((numsL n p).length : ℤ), x3, (aN : ℤ), x5, x6, x7, x8, x9, x10, x11, x12,
        x13, x14, x15, x16, ((lvS n p (Prm.J n)).length : ℤ), x18, (aE : ℤ), x20, x21, x22, x23, x24, x25, x26, x27,
        ((encC (ECirc.map num (PcE n p))).length : ℤ), x29, (aP : ℤ), ((ECirc.map num (PcE n p)).length : ℤ)] F
      ((oE n p).code.map (fun x : ℕ => (x : ℤ))) (15 * (10 * LW C j n p)) (Bq C n p) := by
  have hSz := one_le_Sz n p
  have hSg := Sz_ge n p
  have hRu := Sz_le_Ru n p C j
  obtain ⟨hB1, hB2, hB3⟩ := le_Bq n p C
  obtain ⟨-, rS, -, hRL⟩ := top_bounds (C := C) (j := j) n p
  have hU1 : 1 ≤ 10 * LW C j n p := by omega
  have hX : n + p + 1 ≤ Xz n p := by unfold Xz; omega
  have hNlen := numsL_len n p
  have hPc := (len_top n p).2
  have hLo4 := fourLo_le n p
  unfold Lo at hPc hLo4
  unfold tail2P
  -- the top circuit
  have hTl := topE_len_le n p
  refine PT.letU rfl hF
    (PT.congr (PT.call (cat_pt hF (ECirc.map num (PcE n p)) (lvS n p (Prm.J n)) aP aE (by omega)
        (fun m hm => hP m hm) (fun m hm => hE m hm))
      [.var 30, .var 28, .var 19, .var 17, .var 31] rfl (by decide) (by simp [Atom.lmax])
      (fun m hm => ⟨rfl, hm⟩) (fun _ _ => rfl)
      (by
        have := lvS_len_le n p (Prm.J n)
        simp only [encC_len, ECirc.map, List.length_map]
        omega) le_rfl) rfl (top_eq n p))
    (by omega) (fun aT => ?_)
  -- the compilation
  have hF3 := hF.heapAt aT (encNLU tgP ((topE n p).map (EOp.num num)))
  have hw3 := wszT_U1 (num : CTop n p → ℕ) (osE n p)
  have hL3 := length_encNL1 ((osE n p).map (EOp.num (num : CTop n p → ℕ))) (K1_map _ _)
  refine PT.letU rfl hF3
    (PT.call (hG.ec n p (topE n p) aT) [.var 0, .var 1, .var 34, .var 32] rfl (by decide) (by simp [Atom.lmax])
      (fun m hm => ⟨rfl, hm.2⟩) (fun _ _ => rfl)
      (rS _ _ (by show wszT ((osE n p).map (EOp.num num)) ≤ _; omega) (by omega)) hB1)
    (by
      show 7 * (encNL (fun _ => (0 : ℤ)) 1 ((osE n p).map (EOp.num num))).length + 10 ≤ _
      rw [hL3, List.length_map]; omega) (fun aO => ?_)
  refine PT.bindAU .div (.var 35) (.lit 4) (by decide) (by decide) (x := (osE n p).length)
    (by show (((encNL (fun _ => (0 : ℤ)) 1 ((osE n p).map (EOp.num num))).length : ℕ) : ℤ) / 4 = _
        rw [hL3, List.length_map]; push_cast; omega)
    (fun m hm => by
      have := hm.2.1
      change aO + (encNL (fun _ => (0 : ℤ)) 1 ((osE n p).map (EOp.num num))).length ≤ _ at this
      rw [hL3, List.length_map] at this; omega) hU1 ?_
  -- the three-call circuit
  have hF4 := hF3.heapAt aO (encNL (fun _ => (0 : ℤ)) 1 ((osE n p).map (EOp.num (num : CTop n p → ℕ))))
  have ha3 := amp3_le n p
  have hw33 := wszT_U1 (num : XTop n p → ℕ) (amp3OpsP (dWE n p) (eRE n p) (osE n p))
  have hL33 := length_encNL1 ((amp3OpsP (dWE n p) (eRE n p) (osE n p)).map (EOp.num (num : XTop n p → ℕ)))
    (K1_map _ _)
  refine PT.letU rfl hF4
    (PT.call (hG.amp3 n p (osE n p) aO) [.var 0, .var 1, .var 37, .var 38] rfl (by decide) (by simp [Atom.lmax])
      (fun m hm => ⟨rfl, hm.2⟩) (fun _ _ => rfl)
      (rS _ _ (by omega) (by omega)) hB1)
    (by rw [hL33, List.length_map]; omega) (fun a3 => ?_)
  refine PT.bindAU .div (.var 39) (.lit 4) (by decide) (by decide)
    (x := (amp3OpsP (dWE n p) (eRE n p) (osE n p)).length)
    (by show (((encNL (fun _ => (0 : ℤ)) 1 ((amp3OpsP (dWE n p) (eRE n p) (osE n p)).map
          (EOp.num (num : XTop n p → ℕ)))).length : ℕ) : ℤ) / 4 = _
        rw [hL33, List.length_map]; push_cast; omega)
    (fun m hm => by have := hm.2.1; rw [hL33, List.length_map] at this; omega) hU1 ?_
  -- the serialization
  have hF5 := hF4.heapAt a3 (encNL (fun _ => (0 : ℤ)) 1
    ((amp3OpsP (dWE n p) (eRE n p) (osE n p)).map (EOp.num (num : XTop n p → ℕ))))
  have hD : ([((numsE n p).data.length : ℤ)] ++ encL (numsE n p).data ++ [((numsE n p).addrIn.length : ℤ)] ++
      encL (numsE n p).addrIn).length + 9 = (numsL n p).length := by
    rw [hNlen]; simp only [encL, List.length_append, List.length_cons, List.length_map, List.length_nil]; omega
  have hNlen' : (numsL n p).length ≤ Ru C j n p := by
    have hNl := IsTwin.out_le (hG.nums n p) (xs := [(n : ℤ), (p : ℤ)]) (m := ⟨[], []⟩) rfl rfl
    exact hNl.trans (row0_le_Ru n p C j _ hX)
  rw [code_eq]
  refine PT.callU (fin_pt hF5 aN (numsL n p).length aO (osE n p).length a3
      (amp3OpsP (dWE n p) (eRE n p) (osE n p)).length
      [((numsE n p).width : ℤ), (numsE n p).width3, (numsE n p).resp]
      ([((numsE n p).data.length : ℤ)] ++ encL (numsE n p).data ++ [((numsE n p).addrIn.length : ℤ)] ++
        encL (numsE n p).addrIn)
      (oE n p).ops (oE n p).ops3 (K1_map _ _) (K1_map _ _) (by omega) rfl hD
      (List.length_map _) (List.length_map _)
      (fun m hm => heapAt_sub (l₁ := [((numsE n p).sE : ℤ)]) (l₂ := [((numsE n p).width : ℤ), (numsE n p).width3,
          (numsE n p).resp]) (hN m hm.1.1.1))
      (fun m hm => TW5.heapAt_drop (l₁ := [((numsE n p).sE : ℤ), (numsE n p).width, (numsE n p).width3,
          (numsE n p).resp, (numsE n p).k1, (numsE n p).eL, (numsE n p).eE, (numsE n p).nR, (numsE n p).rq0])
          (hN m hm.1.1.1))
      (fun m hm => hm.1.2) (fun m hm => hm.2))
    [.var 4, .var 2, .var 37, .var 38, .var 41, .var 42] rfl (by decide) (by simp [Atom.lmax])
    (fun m hm => ⟨rfl, hm⟩) (fun _ _ => rfl)
    (by
      have h1 : (oE n p).ops.length = (osE n p).length := List.length_map _
      have h2 : (oE n p).ops3.length = (amp3OpsP (dWE n p) (eRE n p) (osE n p)).length := List.length_map _
      rw [h1, h2]; omega)
    le_rfl

/-- **The tail of the composed program**: from the numbers and level `J` on the heap, the output code. -/
theorem tail_pt {P : Prs} {C j : ℕ} (hG : Good P C j) (n p aN aE : ℕ)
    {x3 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x18 : ℤ} {F : Mem → Prop} (hF : Stable F)
    (hN : ∀ m, F m → HeapAt m aN (numsL n p)) (hE : ∀ m, F m → HeapAt m aE (lvS n p (Prm.J n))) :
    PT (tailP P) 20 [(n : ℤ), (p : ℤ), ((numsL n p).length : ℤ), x3, (aN : ℤ), x5, x6, x7, x8, x9, x10, x11, x12,
        x13, x14, x15, (Prm.J n : ℤ), ((lvS n p (Prm.J n)).length : ℤ), x18, (aE : ℤ)] F
      ((oE n p).code.map (fun x : ℕ => (x : ℤ))) (27 * (10 * LW C j n p)) (Bq C n p) := by
  have hSz := one_le_Sz n p
  have hSg := Sz_ge n p
  have hRu := Sz_le_Ru n p C j
  obtain ⟨hB1, hB2, hB3⟩ := le_Bq n p C
  obtain ⟨r0, rS, vS, hRL⟩ := top_bounds (C := C) (j := j) n p
  have hU1 : 1 ≤ 10 * LW C j n p := by omega
  have hU2 : 2 ≤ 10 * LW C j n p := by omega
  have hX : n + p + 1 ≤ Xz n p := by unfold Xz; omega
  have hbig := two_pow_le_Bq n p C
  have hNlen := numsL_len n p
  unfold tailP
  -- the coefficients of the reference
  have hAl := IsTwin.out_le (hG.ab n p) (xs := [(n : ℤ), (p : ℤ)]) (m := ⟨[], []⟩) rfl rfl
  refine PT.letU rfl hF
    (PT.call (hG.ab n p) [.var 0, .var 1] rfl (by decide) (by simp [Atom.lmax])
      (fun _ _ => rfl) (fun _ _ => rfl) (r0 _ hX) hB1)
    (vS _ (hAl.trans (row0_le_Ru n p C j _ hX))) (fun aB => ?_)
  -- rOff J = rq0 + J sE
  have hF1 := hF.heapAt aB (encAB (abE (rCh n p) (estar (Prm.L n p))))
  refine PT.hgetU (.var 4) (by decide) (base := aN) (j := 0) rfl (by omega) (fun m hm => hN m hm.1) hU2 ?_
  refine PT.bindAU .add (.var 4) (.lit 8) (by decide) (by decide) (x := aN + 8) (by simp [Op.app, Atom.ev])
    (fun m hm => by have := (hN m hm.1).1; omega) hU1 ?_
  refine PT.hgetU (.var 24) (by decide) (base := aN) (j := 8) rfl (by omega) (fun m hm => hN m hm.1) hU2 ?_
  have hJs : Prm.J n * Enum.card (EWXE n p) ≤ rOff n p (Prm.J n) := by rw [rOff_eq n p (Prm.J n)]; omega
  have hrO := rOffJ_lt n p
  have hrS := rOffJ_le_Sz n p
  refine PT.bindVU .mul (.var 16) (.var 23) (by decide) (by decide)
    (v := ((Prm.J n * Enum.card (EWXE n p) : ℕ) : ℤ))
    (by show ((Prm.J n : ℕ) : ℤ) * ((Enum.card (EWXE n p) : ℕ) : ℤ) = _; push_cast; ring)
    (by rw [Int.natAbs_natCast]; omega) hU1 ?_
  refine PT.bindVU .add (.var 25) (.var 26) (by decide) (by decide) (v := ((rOff n p (Prm.J n) : ℕ) : ℤ))
    (by show ((rOff n p 0 : ℕ) : ℤ) + ((Prm.J n * Enum.card (EWXE n p) : ℕ) : ℤ) = _
        rw [rOff_eq n p (Prm.J n)]; push_cast; ring)
    (by rw [Int.natAbs_natCast]; omega) hU1 ?_
  -- the reference
  have hPc := (len_top n p).2
  have hLo4 := fourLo_le n p
  unfold Lo at hPc hLo4
  refine PT.letU rfl hF1
    (PT.congr (PT.call (hG.pref n p (rOff n p (Prm.J n)) aB) [.var 0, .var 1, .var 27, .var 22] rfl (by decide)
      (by simp [Atom.lmax]) (fun m hm => ⟨rfl, hm.2⟩) (fun _ _ => rfl)
      (by
        rw [pref_eq]
        have := rS (3 * (ECirc.map num (PcE n p)).length) (n + p + rOff n p (Prm.J n) + 1)
          (by simp [ECirc.map]; omega) (by omega)
        rw [mul_assoc]; exact this) hB1) rfl (by rw [pref_eq]))
    (by rw [encC_len]; simp [ECirc.map]; omega) (fun aP => ?_)
  refine PT.bindAU .div (.var 28) (.lit 3) (by decide) (by decide) (x := (ECirc.map num (PcE n p)).length)
    (by show (((encC (ECirc.map num (PcE n p))).length : ℕ) : ℤ) / 3 = _
        rw [encC_len]; push_cast; omega)
    (fun m hm => by have := hm.2.1; rw [encC_len] at this; omega) hU1 ?_
  exact tail2_pt hG n p aN aE aP (hF1.heapAt aP (encC (ECirc.map num (PcE n p)))) (fun m hm => hN m hm.1.1)
    (fun m hm => hE m hm.1.1) (fun m hm => hm.2)

/-- **The composed program writes `(oE n p).code`.** -/
theorem top_pt {P : Prs} {C j : ℕ} (hG : Good P C j) (n p : ℕ) :
    PT (topP P.Tn P.Tcf P.Tab P.Tpr P.Tec P.Ta3 P.Ttrm P.T5 P.T2 P.T6 P.Tui P.Tuo P.Ta P.Tch P.Tpm P.PA) 2
      [(n : ℤ), (p : ℤ)] (fun _ => True) ((oE n p).code.map (fun x : ℕ => (x : ℤ)))
      (45 * (10 * LW C j n p)) (Bq C n p) := by
  have hSz := one_le_Sz n p
  have hSg := Sz_ge n p
  have hRu := Sz_le_Ru n p C j
  obtain ⟨hB1, hB2, hB3⟩ := le_Bq n p C
  obtain ⟨r0, -, vS, hRL⟩ := top_bounds (C := C) (j := j) n p
  have hU1 : 1 ≤ 10 * LW C j n p := by omega
  have hU2 : 2 ≤ 10 * LW C j n p := by omega
  have hX : n + p + 1 ≤ Xz n p := by unfold Xz; omega
  have hbig := two_pow_le_Bq n p C
  have hb46 := two_pow_big (n + p + 1) (by omega)
  have hnB : n < Bq C n p := by omega
  have hpow : 2 ^ n < 2 ^ Bq C n p := Nat.pow_lt_pow_right (by norm_num) hnB
  have hm3 : n + p + 1 ≤ (n + p + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
  have h180 : 180 * n < 2 ^ Bq C n p := by
    have : 180 * n ≤ 2 ^ 46 * (n + p + 1) ^ 3 := by
      have : (180 : ℕ) ≤ 2 ^ 46 := by norm_num
      nlinarith
    omega
  have hJ := (params_le n p).1
  -- the numbers
  have hNl := IsTwin.out_le (hG.nums n p) (xs := [(n : ℤ), (p : ℤ)]) (m := ⟨[], []⟩) rfl rfl
  refine PT.letU rfl stable_true
    (PT.call (hG.nums n p) [.var 0, .var 1] rfl (by decide) (by simp [Atom.lmax])
      (fun _ _ => rfl) (fun _ _ => rfl) (r0 _ hX) hB1)
    (vS _ (hNl.trans (row0_le_Ru n p C j _ hX))) (fun aN => ?_)
  -- the terminal coefficients
  have hCl := IsTwin.out_le (hG.cf n p) (xs := [(n : ℤ), (p : ℤ)]) (m := ⟨[], []⟩) rfl rfl
  refine PT.letU rfl (stable_true.heapAt _ _)
    (PT.call (hG.cf n p) [.var 0, .var 1] rfl (by decide) (by simp [Atom.lmax])
      (fun _ _ => rfl) (fun _ _ => rfl) (r0 _ hX) hB1)
    (vS _ (hCl.trans (row0_le_Ru n p C j _ hX))) (fun aC => ?_)
  -- 2 ^ n
  have hF2 := (stable_true.heapAt aN (numsL n p)).heapAt aC (encCF (cfE n p))
  refine PT.letU rfl hF2
    (PT.call (pow_pt hF2 n hnB (by omega)) [.var 0] rfl (by decide) (by simp [Atom.lmax])
      (fun m hm => ⟨rfl, hm⟩) (fun _ _ => rfl) (by omega) le_rfl)
    (by simp; omega) (fun aw => ?_)
  refine PT.hgetU (.var 10) (by decide) (base := aw) (j := 0) rfl (by simp) (fun m hm => hm.2) hU2 ?_
  -- J
  have hF3 := hF2.heapAt aw [((2 ^ n : ℕ) : ℤ)]
  refine PT.letU rfl hF3
    (PT.call (j_pt hF3 n hpow h180 (by omega)) [.var 0, .var 11] rfl (by decide) (by simp [Atom.lmax])
      (fun m hm => ⟨rfl, hm⟩) (fun _ _ => rfl) (by omega) le_rfl)
    (by simp; omega) (fun aJ => ?_)
  refine PT.bindAU .add (.var 14) (.lit 1) (by decide) (by decide) (x := aJ + 1) (by simp [Op.app, Atom.ev])
    (fun m hm => by have := hm.2.1; simp at this; omega) hU1 ?_
  refine PT.hgetU (.var 15) (by decide) (base := aJ) (j := 1) rfl (by simp) (fun m hm => hm.2) hU2 ?_
  -- the levels
  have hF4 := hF3.heapAt aJ [((scheduleNext^[180 * n] (2 ^ n) : ℕ) : ℤ), (Prm.J n : ℤ)]
  refine PT.letU rfl hF4
    (PT.call (level_pt n p hG aN aC hF4 (fun m hm => hm.1.1.1.2) (fun m hm => hm.1.1.2))
      [.var 0, .var 1, .var 4, .var 7, .var 16] rfl (by decide) (by simp [Atom.lmax])
      (fun m hm => ⟨rfl, hm⟩) (fun _ _ => rfl) (by omega) le_rfl)
    (by have := lvS_len_le n p (Prm.J n); omega) (fun aE => ?_)
  exact tail_pt hG n p aN aE (hF4.heapAt aE (lvS n p (Prm.J n))) (fun m hm => hm.1.1.1.1.2) (fun m hm => hm.2)

/-! ### The bound -/

/-- The constant of the work bound. -/
def Dk (C j : ℕ) : ℕ := 2700000 * (C + 100) * 2 ^ (123 * (j + 2))

theorem top_W_le (C j n p : ℕ) : 45 * (10 * LW C j n p) ≤ Dk C j * (n + p + 1) ^ (6 * j + 13) := by
  have hRu := Sz_le_Ru n p C j
  have hJ := (params_le n p).1
  obtain ⟨m, hm⟩ : ∃ m, n + p + 1 = m := ⟨_, rfl⟩
  have hm1 : 1 ≤ m := by omega
  have hLW : LW C j n p ≤ 5582 * (m * Ru C j n p) := by
    unfold LW
    have a1 : Prm.J n * (30 * Ru C j n p + 7 * (2 * Sz n p) + 32) ≤ (180 * m) * (31 * Ru C j n p) :=
      Nat.mul_le_mul (by omega) (by omega)
    have a2 : (180 * m) * (31 * Ru C j n p) = 5580 * (m * Ru C j n p) := by ring
    have a3 : Ru C j n p ≤ m * Ru C j n p := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hX : Xz n p ≤ 2 ^ 123 * m ^ 6 := by
    unfold Xz Sz
    rw [hm]
    have : 1 ≤ m ^ 6 := Nat.one_le_pow _ _ (by omega)
    have e : (2 : ℕ) ^ 123 = 8 * 2 ^ 120 := by norm_num
    rw [e]; nlinarith
  have hXp : Xz n p ^ (j + 2) ≤ 2 ^ (123 * (j + 2)) * m ^ (6 * (j + 2)) := by
    calc Xz n p ^ (j + 2) ≤ (2 ^ 123 * m ^ 6) ^ (j + 2) := Nat.pow_le_pow_left hX _
      _ = 2 ^ (123 * (j + 2)) * m ^ (6 * (j + 2)) := by rw [mul_pow, ← pow_mul, ← pow_mul]
  have hR : Ru C j n p ≤ (C + 100) * (2 ^ (123 * (j + 2)) * m ^ (6 * (j + 2))) := by
    unfold Ru; exact Nat.mul_le_mul_left _ hXp
  have e1 : m * m ^ (6 * (j + 2)) = m ^ (6 * j + 13) := by
    rw [show 6 * j + 13 = 6 * (j + 2) + 1 by ring, pow_succ]; ring
  have hmR : m * Ru C j n p ≤ (C + 100) * 2 ^ (123 * (j + 2)) * m ^ (6 * j + 13) := by
    calc m * Ru C j n p ≤ m * ((C + 100) * (2 ^ (123 * (j + 2)) * m ^ (6 * (j + 2)))) :=
          Nat.mul_le_mul_left _ hR
      _ = (C + 100) * 2 ^ (123 * (j + 2)) * (m * m ^ (6 * (j + 2))) := by ring
      _ = (C + 100) * 2 ^ (123 * (j + 2)) * m ^ (6 * j + 13) := by rw [e1]
  unfold Dk
  rw [hm]
  have : 45 * (10 * LW C j n p) ≤ 2700000 * (m * Ru C j n p) := by omega
  calc 45 * (10 * LW C j n p) ≤ 2700000 * (m * Ru C j n p) := this
    _ ≤ 2700000 * ((C + 100) * 2 ^ (123 * (j + 2)) * m ^ (6 * j + 13)) := Nat.mul_le_mul_left _ hmR
    _ = 2700000 * (C + 100) * 2 ^ (123 * (j + 2)) * m ^ (6 * j + 13) := by ring

theorem big_pow_lt (D e m : ℕ) (hm : 1 ≤ m) : D * m ^ e < 2 ^ ((D + e) * m) := by
  have h1 : D < 2 ^ D := Nat.lt_two_pow_self
  have h2 : m ^ e ≤ 2 ^ (m * e) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left (Nat.lt_two_pow_self).le e
  have h3 : 1 ≤ m ^ e := Nat.one_le_pow _ _ (by omega)
  calc D * m ^ e < 2 ^ D * m ^ e := Nat.mul_lt_mul_of_pos_right h1 (by omega)
    _ ≤ 2 ^ D * 2 ^ (m * e) := Nat.mul_le_mul_left _ h2
    _ = 2 ^ (D + m * e) := by rw [pow_add]
    _ ≤ 2 ^ ((D + e) * m) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)

/-- **The composed twin of the generator's output code**, from the component twins with one constant
and one exponent (`Good`: 15 rows of `TwinRows`, not `eus`, and the target `adjNLU_twin`). -/
theorem oE_twin_of_good {P : Prs} {C j : ℕ} (hG : Good P C j) : LPTwin (fun n p => (oE n p).code) := by
  refine ⟨topP P.Tn P.Tcf P.Tab P.Tpr P.Tec P.Ta3 P.Ttrm P.T5 P.T2 P.T6 P.Tui P.Tuo P.Ta P.Tch P.Tpm P.PA,
    Dk C j + (6 * j + 13) + C + 300, 6 * j + 13, (top_pt hG 0 0).ws, fun n p => ?_, fun n p => ?_, fun n p => ?_⟩
  · have := (top_pt hG n p).run [(n : ℤ), (p : ℤ)] ⟨[], []⟩ rfl ⟨rfl, trivial⟩
    simpa using this
  · have hW := top_W_le C j n p
    have hbig := big_pow_lt (Dk C j) (6 * j + 13) (n + p + 1) (by omega)
    have hZ : 2 ^ ((Dk C j + (6 * j + 13)) * (n + p + 1)) ≤ 2 ^ ((Dk C j + (6 * j + 13) + C + 300) * (n + p + 1)) :=
      Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ (by omega))
    have hn : n < 2 ^ ((Dk C j + (6 * j + 13) + C + 300) * (n + p + 1)) :=
      lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) (by nlinarith))
    have hp : p < 2 ^ ((Dk C j + (6 * j + 13) + C + 300) * (n + p + 1)) :=
      lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) (by nlinarith))
    have h0 : 0 < 2 ^ ((Dk C j + (6 * j + 13) + C + 300) * (n + p + 1)) := Nat.two_pow_pos _
    refine ((top_pt hG n p).fits _ [(n : ℤ), (p : ℤ)] ⟨[], []⟩ rfl ⟨rfl, trivial⟩ ?_ ?_ ?_ ?_ ?_).1
    · show (C + 300) * (n + p + 1) ≤ _; exact Nat.mul_le_mul_right _ (by omega)
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · simpa using hn
      · simpa using hp
    · exact ⟨by simp, by simp, by simp, by simp⟩
    · show 0 + 45 * (10 * LW C j n p) < _; omega
    · show 0 + 45 * (10 * LW C j n p) < _; omega
  · have hW := top_W_le C j n p
    have := (top_pt hG n p).work [(n : ℤ), (p : ℤ)] ⟨[], []⟩ rfl ⟨rfl, trivial⟩
    refine this.trans (hW.trans (Nat.mul_le_mul_right _ (by omega)))


/--
**Conditional composed twin of the generator's output code (`oE_twin_pf`)**: given `h : TwinRows`,
proves `LPTwin (fun n p => (oE n p).code)`. `Row_eus` is not used.
-/
theorem oE_twin_pf (h : TwinRows) : LPTwin (fun n p => (oE n p).code) := by
  obtain ⟨P, C, j, hG⟩ := good_of_rows h
  exact oE_twin_of_good hG

/-- **Machine-level uniform polynomial-time writer (`genA2_machine_u5_pf`)**, conditional on `TwinRows`, via `oE_twin_pf`. -/
theorem genA2_machine_u5_pf (h : TwinRows) : ∃ (P : IBC.Prog) (C k : ℕ), ∀ n p : ℕ,
    IBC.Writes P (IBC.Input.ofLists [(n : ℤ), (p : ℤ)] []) (IBC.serN (wQ n p) (genA2 cmD1 n p).val.code)
      (C * (n + p + 1) ^ k) := by
  have hv : ∀ n p : ℕ, (genA2 cmD1 n p).val = oE n p := fun n p => genA2G_val u5 cmD1 n p
  obtain ⟨P, C, k, hP⟩ := machine_of_twin (oE_twin_pf h)
  exact ⟨P, C, k, fun n p => by rw [hv n p]; exact hP n p⟩

end GenA2

end RS

end Refined

end LinearQuerySynthesis


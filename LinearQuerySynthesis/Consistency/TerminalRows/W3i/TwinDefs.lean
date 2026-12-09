import LinearQuerySynthesis.Consistency.TerminalRows.W3i.LPMem
import LinearQuerySynthesis.Consistency.GenA2Statements
set_option autoImplicit false

/-!
* `LProg.subst σ`: every variable `i` replaced by the atom `σ i`. `LProg.call P k d args`: `P`, written
  over `k` parameters (levels `0, …, k - 1`), placed at depth `d` of a caller with the parameters
  `args` (its own level `k + j` becomes the caller's level `d + j`). `run_call`, `work_call`,
  `fits_call`: the call runs, works and fits as `P` on the values of `args`.
* `IsTwin T k pre out W B`: started with `k` parameters `xs` and a memory `m` with `pre xs m`, `T` appends
  `out xs m` to the output, works at most `W xs`, and fits at every width `Z ≥ B xs` at which the
  parameters and the memory fit with room for `W xs` more entries.
* `HeapAt m a l`: the list `l` sits in the heap at address `a` (inputs of a twin).
* `encG`, `encC`, `encN`: the fixed-width encodings of gates, circuits and entries.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

open Exec Gen

/-! ### Substitution and calls -/

/-- An atom with every variable `i` replaced by `σ i`. -/
def Atom.subst (σ : ℕ → Atom) : Atom → Atom
  | .lit k => .lit k
  | .var i => σ i

/-- **A list program with every variable `i` replaced by `σ i`.** -/
def LProg.subst (σ : ℕ → Atom) : LProg → LProg
  | .skip => .skip
  | .seq p q => .seq (p.subst σ) (q.subst σ)
  | .out a => .out (a.subst σ)
  | .push a => .push (a.subst σ)
  | .bind o a b body => .bind o (a.subst σ) (b.subst σ) (body.subst σ)
  | .loop c body => .loop (c.subst σ) (body.subst σ)
  | .ite c p q => .ite (c.subst σ) (p.subst σ) (q.subst σ)
  | .hget a body => .hget (a.subst σ) (body.subst σ)
  | .count p body => .count (p.subst σ) (body.subst σ)
  | .hlen body => .hlen (body.subst σ)
  | .blen body => .blen (body.subst σ)
  | .bget a body => .bget (a.subst σ) (body.subst σ)

section Subst

variable {σ : ℕ → Atom} {env vals : List ℤ}

theorem run_subst (hσ : ∀ (news : List ℤ) (a : Atom), (a.subst σ).ev (env ++ news) = a.ev (vals ++ news)) :
    ∀ (P : LProg) (news : List ℤ) (m : Mem), (P.subst σ).run (env ++ news) m = P.run (vals ++ news) m
  | .skip, _, _ => rfl
  | .seq p q, news, m => by
    simp only [LProg.subst, LProg.run]
    rw [run_subst hσ p news m, run_subst hσ q news]
  | .out a, news, m => by simp only [LProg.subst, LProg.run, hσ]
  | .push a, news, m => by simp only [LProg.subst, LProg.run, hσ]
  | .bind o a b body, news, m => by
    simp only [LProg.subst, LProg.run, hσ, List.append_assoc]
    exact run_subst hσ body _ m
  | .loop c body, news, m => by
    simp only [LProg.subst, LProg.run, hσ]
    congr 1
    funext i m'
    simp only [List.append_assoc]
    exact run_subst hσ body _ m'
  | .ite c p q, news, m => by
    simp only [LProg.subst, LProg.run, hσ]
    split
    · exact run_subst hσ p news m
    · exact run_subst hσ q news m
  | .hget a body, news, m => by
    simp only [LProg.subst, LProg.run, hσ, List.append_assoc]
    exact run_subst hσ body _ m
  | .count p body, news, m => by
    simp only [LProg.subst, LProg.run, List.append_assoc]
    rw [run_subst hσ p _ m, run_subst hσ body]
  | .hlen body, news, m => by
    simp only [LProg.subst, LProg.run, List.append_assoc]
    exact run_subst hσ body _ m
  | .blen body, news, m => by
    simp only [LProg.subst, LProg.run, List.append_assoc]
    exact run_subst hσ body _ m
  | .bget a body, news, m => by
    simp only [LProg.subst, LProg.run, hσ, List.append_assoc]
    exact run_subst hσ body _ m

theorem iterW_congr {f f' : ℕ → Mem → Mem} {g g' : ℕ → Mem → ℕ} (hf : f = f') (hg : g = g') (i k : ℕ)
    (m : Mem) : iterW f g i k m = iterW f' g' i k m := by
  subst hf; subst hg; rfl

theorem work_subst (hσ : ∀ (news : List ℤ) (a : Atom), (a.subst σ).ev (env ++ news) = a.ev (vals ++ news)) :
    ∀ (P : LProg) (news : List ℤ) (m : Mem), (P.subst σ).work (env ++ news) m = P.work (vals ++ news) m
  | .skip, _, _ => rfl
  | .seq p q, news, m => by
    simp only [LProg.subst, LProg.work]
    rw [work_subst hσ p news m, run_subst hσ p news m, work_subst hσ q news]
  | .out a, news, m => rfl
  | .push a, news, m => rfl
  | .bind o a b body, news, m => by
    simp only [LProg.subst, LProg.work, hσ, List.append_assoc]
    rw [work_subst hσ body _ m]
  | .loop c body, news, m => by
    simp only [LProg.subst, LProg.work, hσ]
    congr 1
    apply iterW_congr
    · funext i m'
      simp only [List.append_assoc]
      exact run_subst hσ body _ m'
    · funext i m'
      simp only [List.append_assoc]
      exact work_subst hσ body _ m'
  | .ite c p q, news, m => by
    simp only [LProg.subst, LProg.work, hσ]
    split
    · rw [work_subst hσ p news m]
    · rw [work_subst hσ q news m]
  | .hget a body, news, m => by
    simp only [LProg.subst, LProg.work, hσ, List.append_assoc]
    rw [work_subst hσ body _ m]
  | .count p body, news, m => by
    simp only [LProg.subst, LProg.work, List.append_assoc]
    rw [work_subst hσ p _ m, run_subst hσ p _ m, work_subst hσ body]
  | .hlen body, news, m => by
    simp only [LProg.subst, LProg.work, List.append_assoc]
    rw [work_subst hσ body _ m]
  | .blen body, news, m => by
    simp only [LProg.subst, LProg.work, List.append_assoc]
    rw [work_subst hσ body _ m]
  | .bget a body, news, m => by
    simp only [LProg.subst, LProg.work, hσ, List.append_assoc]
    rw [work_subst hσ body _ m]

theorem iterF_congr {f f' : ℕ → Mem → Mem} {F F' : ℕ → Mem → Prop} (hf : f = f') (hF : F = F') (i k : ℕ)
    (m : Mem) : iterF f F i k m = iterF f' F' i k m := by
  subst hf; subst hF; rfl

theorem fits_subst (hσ : ∀ (news : List ℤ) (a : Atom), (a.subst σ).ev (env ++ news) = a.ev (vals ++ news))
    (Z : ℕ) : ∀ (P : LProg) (news : List ℤ) (m : Mem),
      (P.subst σ).Fits Z (env ++ news) m = P.Fits Z (vals ++ news) m
  | .skip, _, _ => rfl
  | .seq p q, news, m => by
    simp only [LProg.subst, LProg.Fits]
    rw [fits_subst hσ Z p news m, run_subst hσ p news m, fits_subst hσ Z q news]
  | .out a, news, m => rfl
  | .push a, news, m => rfl
  | .bind o a b body, news, m => by
    simp only [LProg.subst, LProg.Fits, hσ, List.append_assoc]
    rw [fits_subst hσ Z body _ m]
  | .loop c body, news, m => by
    simp only [LProg.subst, LProg.Fits, hσ]
    apply iterF_congr
    · funext i m'
      simp only [List.append_assoc]
      exact run_subst hσ body _ m'
    · funext i m'
      simp only [List.append_assoc]
      exact fits_subst hσ Z body _ m'
  | .ite c p q, news, m => by
    simp only [LProg.subst, LProg.Fits, hσ]
    split
    · rw [fits_subst hσ Z p news m]
    · rw [fits_subst hσ Z q news m]
  | .hget a body, news, m => by
    simp only [LProg.subst, LProg.Fits, hσ, List.append_assoc]
    rw [fits_subst hσ Z body _ m]
  | .count p body, news, m => by
    simp only [LProg.subst, LProg.Fits, List.append_assoc]
    rw [fits_subst hσ Z p _ m, run_subst hσ p _ m, fits_subst hσ Z body]
  | .hlen body, news, m => by
    simp only [LProg.subst, LProg.Fits, List.append_assoc]
    rw [fits_subst hσ Z body _ m]
  | .blen body, news, m => by
    simp only [LProg.subst, LProg.Fits, List.append_assoc]
    rw [fits_subst hσ Z body _ m]
  | .bget a body, news, m => by
    simp only [LProg.subst, LProg.Fits, hσ, List.append_assoc]
    rw [fits_subst hσ Z body _ m]

end Subst

/-- The call substitution: parameter `i < k` to `args[i]`, level `k + j` to level `d + j`. -/
def callσ (k d : ℕ) (args : List Atom) (i : ℕ) : Atom :=
  if i < k then args.getD i (.lit 0) else .var (d + (i - k))

/-- **`P` called at depth `d` with the parameters `args`.** -/
def LProg.call (P : LProg) (k d : ℕ) (args : List Atom) : LProg := P.subst (callσ k d args)

/-- The values of the parameters. -/
def argVals (env : List ℤ) (args : List Atom) : List ℤ := args.map (Atom.ev env)

theorem atom_ev_append {d : ℕ} {env : List ℤ} (hd : env.length = d) {a : Atom} (ha : a.WS d)
    (news : List ℤ) : a.ev (env ++ news) = a.ev env := by
  cases a with
  | lit k => rfl
  | var i =>
    have hi : i < env.length := by rw [hd]; exact ha
    exact getD_append_lt hi

theorem callσ_ev {k d : ℕ} {args : List Atom} {env : List ℤ} (hd : env.length = d) (hk : args.length = k)
    (hargs : ∀ a ∈ args, a.WS d) (news : List ℤ) (a : Atom) :
    (a.subst (callσ k d args)).ev (env ++ news) = a.ev (argVals env args ++ news) := by
  cases a with
  | lit k => rfl
  | var i =>
    show (callσ k d args i).ev (env ++ news) = (argVals env args ++ news).getD i 0
    have hvl : (argVals env args).length = k := by simp [argVals, hk]
    by_cases hi : i < k
    · have hi' : i < args.length := by omega
      have hv : i < (argVals env args).length := by omega
      have e1 : callσ k d args i = args[i] := by
        simp [callσ, hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
      rw [e1, atom_ev_append hd (hargs _ (List.getElem_mem hi')) news, getD_append_lt hv]
      simp [argVals, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
    · have e1 : callσ k d args i = .var (d + (i - k)) := by simp [callσ, hi]
      rw [e1]
      show (env ++ news).getD (d + (i - k)) 0 = (argVals env args ++ news).getD i 0
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), hd, hvl]
      congr 2
      omega

section Call

variable {k d : ℕ} {args : List Atom} {env : List ℤ}

theorem run_call (hd : env.length = d) (hk : args.length = k) (hargs : ∀ a ∈ args, a.WS d) (P : LProg)
    (m : Mem) : (P.call k d args).run env m = P.run (argVals env args) m := by
  have := run_subst (callσ_ev hd hk hargs) P [] m
  simpa [LProg.call] using this

theorem work_call (hd : env.length = d) (hk : args.length = k) (hargs : ∀ a ∈ args, a.WS d) (P : LProg)
    (m : Mem) : (P.call k d args).work env m = P.work (argVals env args) m := by
  have := work_subst (callσ_ev hd hk hargs) P [] m
  simpa [LProg.call] using this

theorem fits_call (hd : env.length = d) (hk : args.length = k) (hargs : ∀ a ∈ args, a.WS d) (Z : ℕ)
    (P : LProg) (m : Mem) : (P.call k d args).Fits Z env m = P.Fits Z (argVals env args) m := by
  have := fits_subst (callσ_ev hd hk hargs) Z P [] m
  simpa [LProg.call] using this

end Call

theorem atom_ws_mono {d d' : ℕ} (h : d ≤ d') {a : Atom} (ha : a.WS d) : a.WS d' := by
  cases a with
  | lit _ => trivial
  | var i => exact lt_of_lt_of_le ha h

theorem ws_call {k d : ℕ} {args : List Atom} (hk : args.length = k) (hargs : ∀ a ∈ args, a.WS d) :
    ∀ (P : LProg) (j : ℕ), P.WS (k + j) → (P.call k d args).WS (d + j)
  | .skip, _, _ => trivial
  | .seq p q, j, h => ⟨ws_call hk hargs p j h.1, ws_call hk hargs q j h.2⟩
  | .out a, j, h => atomWS a j h
  | .push a, j, h => atomWS a j h
  | .bind _ a b body, j, h => ⟨atomWS a j h.1, atomWS b j h.2.1, ws_call hk hargs body (j + 1) h.2.2⟩
  | .loop c body, j, h => ⟨atomWS c j h.1, ws_call hk hargs body (j + 1) h.2⟩
  | .ite c p q, j, h => ⟨atomWS c j h.1, ws_call hk hargs p j h.2.1, ws_call hk hargs q j h.2.2⟩
  | .hget a body, j, h => ⟨atomWS a j h.1, ws_call hk hargs body (j + 1) h.2⟩
  | .count p body, j, h => ⟨ws_call hk hargs p (j + 1) h.1, ws_call hk hargs body (j + 1) h.2⟩
  | .hlen body, j, h => ws_call hk hargs body (j + 1) h
  | .blen body, j, h => ws_call hk hargs body (j + 1) h
  | .bget a body, j, h => ⟨atomWS a j h.1, ws_call hk hargs body (j + 1) h.2⟩
where
  atomWS (a : Atom) (j : ℕ) (h : a.WS (k + j)) : (a.subst (callσ k d args)).WS (d + j) := by
    cases a with
    | lit _ => trivial
    | var i =>
      simp only [Atom.subst, callσ]
      split_ifs with hi
      · have hi' : i < args.length := by omega
        have e1 : args.getD i (.lit 0) = args[i] := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
        rw [e1]
        exact atom_ws_mono (Nat.le_add_right d j) (hargs _ (List.getElem_mem hi'))
      · show d + (i - k) < d + j
        have : i < k + j := h
        omega


/-! ### Twins -/

/-- **The list `l` sits in the heap at address `a`.** -/
def HeapAt (m : Mem) (a : ℕ) (l : List ℤ) : Prop :=
  a + l.length ≤ m.heap.length ∧ ∀ j < l.length, m.heap.getD (a + j) 0 = l.getD j 0

/-- **`T` is a twin** (over `k` parameters): started with parameters `xs` and a memory `m` with
`pre xs m`, it appends `out xs m` to the output (the heap only grows: `run_hprefix`), its work is at
most `W xs`, and it fits at every width `Z ≥ B xs` at which the parameters and the memory fit with room
for `W xs` more output and heap entries, and then leaves a memory below `2^Z` (`memB_run` gives this
from `Fits` when the literals of `T` are below `2^Z`). -/
structure IsTwin (T : LProg) (k : ℕ) (pre : List ℤ → Mem → Prop) (out : List ℤ → Mem → List ℤ)
    (W B : List ℤ → ℕ) : Prop where
  ws : T.WS k
  run : ∀ xs m, xs.length = k → pre xs m → (T.run xs m).buf = m.buf ++ out xs m
  work : ∀ xs m, xs.length = k → pre xs m → T.work xs m ≤ W xs
  fits : ∀ Z xs m, xs.length = k → pre xs m → B xs ≤ Z → EnvB Z xs → MemB Z m →
    m.buf.length + W xs < 2 ^ Z → m.heap.length + W xs < 2 ^ Z → T.Fits Z xs m ∧ MemB Z (T.run xs m)

/-- **A call of a twin**: it writes, works and fits as the twin on the values of the arguments. -/
theorem IsTwin.call {T : LProg} {k : ℕ} {pre : List ℤ → Mem → Prop} {out : List ℤ → Mem → List ℤ}
    {W B : List ℤ → ℕ} (h : IsTwin T k pre out W B) {d : ℕ} {args : List Atom} {env : List ℤ}
    (hd : env.length = d) (hk : args.length = k) (hargs : ∀ a ∈ args, a.WS d) (m : Mem)
    (hpre : pre (argVals env args) m) :
    ((T.call k d args).run env m).buf = m.buf ++ out (argVals env args) m ∧
      (T.call k d args).work env m ≤ W (argVals env args) ∧
      (T.call k d args).WS d ∧
      (∀ Z, B (argVals env args) ≤ Z → EnvB Z (argVals env args) → MemB Z m →
        m.buf.length + W (argVals env args) < 2 ^ Z → m.heap.length + W (argVals env args) < 2 ^ Z →
        (T.call k d args).Fits Z env m ∧ MemB Z ((T.call k d args).run env m)) := by
  have hvl : (argVals env args).length = k := by simp [argVals, hk]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [run_call hd hk hargs]; exact h.run _ m hvl hpre
  · rw [work_call hd hk hargs]; exact h.work _ m hvl hpre
  · simpa using ws_call hk hargs T 0 (by simpa using h.ws)
  · intro Z hB hE hM h1 h2
    rw [fits_call hd hk hargs, run_call hd hk hargs]
    exact h.fits Z _ m hvl hpre hB hE hM h1 h2

/-! ### Encodings -/

open Refined.RS.GenA2 Elem


/-- **A list of natural numbers**. -/
def encL (l : List ℕ) : List ℤ := l.map (fun x : ℕ => (x : ℤ))


end LP

end IBC

end LinearQuerySynthesis


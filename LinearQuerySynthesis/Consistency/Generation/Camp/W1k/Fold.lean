import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Interfaces

set_option autoImplicit false

/-!
* `cmpX W z0 z1 xs k R vm t nv`: the value of one step on the entries `xs` (`stepC_val`);
* `xletsComp_append`, `xcomp_append`, **`cmpX_append`**: compiling `xs ++ ys` is compiling `xs`, then `ys`
 from the state it leaves (gates and instructions concatenated, counters advanced);
* `foldS`, **`foldS_eq`**: a list of steps `(q, E, sh)` compiles to the compilation of the concatenation of
 their shifted entries (`runSteps`), with the final state;
* **`xwcirc_cmpX`**, `xwout_cmpX`: a stage's word circuit `xwcirc W nIn (xletsProg nIn xs)` and its output
 words are the compilation from the initial state `(nIn W + 2, inWords W, id, nIn, nIn)` behind the two
 constant gates;
* the added hypotheses of `F1bStmtT'`, for every step of a stage: `XLetsOK` of a step from the
 stage's (`XLetsOK_split`, `XLetsOK_infix`), and the variable bound `∀ u < t, vm u < nv` from the
 compile state (`xletsComp_reg_lt`, `vm_lt_of_prefix`); `TabOK` is supplied by the stage environment bounds.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W1k

open Exec Gen SLC Refined Refined.XC RandomSubcubic

/-! ### One step -/

/-- **The value of one compile step** on the entries `xs`: compiled gates and word table, instructions
and variable map. -/
def cmpX (W z0 z1 : ℕ) (xs : List XE) (k : ℕ) (R : ℕ → List ℕ) (vm : ℕ → ℕ) (t nv : ℕ) :
    (List Gt × (ℕ → List ℕ)) × (List XIns × (ℕ → ℕ)) :=
  (xcomp W z0 z1 k R nv (xletsComp xs vm t nv).1, xletsComp xs vm t nv)

theorem stepC_val (E : Env) (sh : ℕ) (q : RT.XP) (W z0 z1 k : ℕ) (R : ℕ → List ℕ) (vm : ℕ → ℕ)
    (t nv : ℕ) :
    (stepC E sh q W z0 z1 (2 ^ W) k R vm t nv).val =
      cmpX W z0 z1 ((q.eval E []).map (XE.shift sh)) k R vm t nv := by
  simp only [stepC, val_bind, val_pure, RT.XP.evalC_val, GenX.xletsCompC_val, GenX.xcompWC_val, cmpX]

/-! ### Appending -/

theorem xletsComp_append : ∀ (xs ys : List XE) (env : ℕ → ℕ) (t n : ℕ),
    xletsComp (xs ++ ys) env t n =
      ((xletsComp xs env t n).1 ++ (xletsComp ys (xletsComp xs env t n).2 (t + xs.length)
          (n + (xletsComp xs env t n).1.length)).1,
        (xletsComp ys (xletsComp xs env t n).2 (t + xs.length) (n + (xletsComp xs env t n).1.length)).2)
  | [], ys, env, t, n => by simp [xletsComp]
  | x :: xs, ys, env, t, n => by
    have ih := xletsComp_append xs ys (Function.update env t (x.comp env n).2) (t + 1)
      (n + (x.comp env n).1.length)
    have e1 : t + 1 + xs.length = t + (x :: xs).length := by simp; omega
    simp only [List.cons_append, xletsComp, ih, List.append_assoc, List.length_append, e1,
      Nat.add_assoc]

theorem xcomp_append (W z0 z1 : ℕ) : ∀ (p q : List XIns) (k : ℕ) (R : ℕ → List ℕ) (n : ℕ),
    xcomp W z0 z1 k R n (p ++ q) =
      ((xcomp W z0 z1 k R n p).1 ++ (xcomp W z0 z1 (k + (xcomp W z0 z1 k R n p).1.length)
          (xcomp W z0 z1 k R n p).2 (n + p.length) q).1,
        (xcomp W z0 z1 (k + (xcomp W z0 z1 k R n p).1.length) (xcomp W z0 z1 k R n p).2
          (n + p.length) q).2)
  | [], q, k, R, n => by simp [xcomp]
  | i :: p, q, k, R, n => by
    have ih := xcomp_append W z0 z1 p q (k + (xcompIns W z0 z1 k R i).1.length)
      (Function.update R n (xcompIns W z0 z1 k R i).2) (n + 1)
    have e1 : n + 1 + p.length = n + (i :: p).length := by simp; omega
    simp only [List.cons_append, xcomp, ih, List.append_assoc, List.length_append, e1, Nat.add_assoc]

/-- **Compiling `xs ++ ys` is compiling `xs`, then `ys` from the state it leaves.** -/
theorem cmpX_append (W z0 z1 : ℕ) (xs ys : List XE) (k : ℕ) (R : ℕ → List ℕ) (vm : ℕ → ℕ) (t nv : ℕ) :
    cmpX W z0 z1 (xs ++ ys) k R vm t nv =
      (((cmpX W z0 z1 xs k R vm t nv).1.1 ++
          (cmpX W z0 z1 ys (k + (cmpX W z0 z1 xs k R vm t nv).1.1.length) (cmpX W z0 z1 xs k R vm t nv).1.2
            (cmpX W z0 z1 xs k R vm t nv).2.2 (t + xs.length)
            (nv + (cmpX W z0 z1 xs k R vm t nv).2.1.length)).1.1,
        (cmpX W z0 z1 ys (k + (cmpX W z0 z1 xs k R vm t nv).1.1.length) (cmpX W z0 z1 xs k R vm t nv).1.2
            (cmpX W z0 z1 xs k R vm t nv).2.2 (t + xs.length)
            (nv + (cmpX W z0 z1 xs k R vm t nv).2.1.length)).1.2),
       ((cmpX W z0 z1 xs k R vm t nv).2.1 ++
          (cmpX W z0 z1 ys (k + (cmpX W z0 z1 xs k R vm t nv).1.1.length) (cmpX W z0 z1 xs k R vm t nv).1.2
            (cmpX W z0 z1 xs k R vm t nv).2.2 (t + xs.length)
            (nv + (cmpX W z0 z1 xs k R vm t nv).2.1.length)).2.1,
        (cmpX W z0 z1 ys (k + (cmpX W z0 z1 xs k R vm t nv).1.1.length) (cmpX W z0 z1 xs k R vm t nv).1.2
            (cmpX W z0 z1 xs k R vm t nv).2.2 (t + xs.length)
            (nv + (cmpX W z0 z1 xs k R vm t nv).2.1.length)).2.2)) := by
  simp only [cmpX, xletsComp_append, xcomp_append]

/-! ### A list of steps -/

/-- **A compile step**: a template, its environment, its shift. -/
abbrev Step : Type := RT.XP × Env × ℕ

/-- The shifted entries of a step. -/
def Step.xs (s : Step) : List XE := (s.1.eval s.2.1 []).map (XE.shift s.2.2)

/-- The entries of a list of steps, in order. -/
def runSteps (l : List Step) : List XE := l.flatMap Step.xs

/-- The compile state: gate counter, word table, variable map, next variable, next register. -/
abbrev CSt : Type := ℕ × (ℕ → List ℕ) × (ℕ → ℕ) × ℕ × ℕ

/-- **A list of steps, one after the other**: the gates written, and the final state. -/
def foldS (W z0 z1 : ℕ) : List Step → CSt → List Gt × CSt
  | [], σ => ([], σ)
  | s :: l, (k, R, vm, t, nv) =>
    let c := cmpX W z0 z1 s.xs k R vm t nv
    let r := foldS W z0 z1 l (k + c.1.1.length, c.1.2, c.2.2, t + s.xs.length, nv + c.2.1.length)
    (c.1.1 ++ r.1, r.2)

/-- **The steps compile the concatenation of their entries.** -/
theorem foldS_eq (W z0 z1 : ℕ) : ∀ (l : List Step) (k : ℕ) (R : ℕ → List ℕ) (vm : ℕ → ℕ) (t nv : ℕ),
    foldS W z0 z1 l (k, R, vm, t, nv) =
      ((cmpX W z0 z1 (runSteps l) k R vm t nv).1.1,
        (k + (cmpX W z0 z1 (runSteps l) k R vm t nv).1.1.length, (cmpX W z0 z1 (runSteps l) k R vm t nv).1.2,
          (cmpX W z0 z1 (runSteps l) k R vm t nv).2.2, t + (runSteps l).length,
          nv + (cmpX W z0 z1 (runSteps l) k R vm t nv).2.1.length))
  | [], k, R, vm, t, nv => by simp [foldS, runSteps, cmpX, xletsComp, xcomp]
  | s :: l, k, R, vm, t, nv => by
    have hr : runSteps (s :: l) = s.xs ++ runSteps l := by simp [runSteps]
    rw [foldS, foldS_eq W z0 z1 l, hr, cmpX_append]
    simp only [List.length_append, Nat.add_assoc]

/-! ### A stage -/

/-- **A stage's word circuit is the compilation from the initial state behind the two constants.** -/
theorem xwcirc_cmpX (W nIn : ℕ) (xs : List XE) :
    xwcirc W nIn (xletsProg nIn xs) =
      Gt.const 0 :: Gt.const 1 :: (cmpX W (nIn * W) (nIn * W + 1) xs (nIn * W + 2) (inWords W) id nIn nIn).1.1 :=
  rfl

/-- The output word of variable `u` of a stage, from the final state. -/
theorem xwout_cmpX (W nIn : ℕ) (xs : List XE) (u : ℕ) :
    xwout W nIn (xletsProg nIn xs) (xletsReg nIn xs u) =
      (cmpX W (nIn * W) (nIn * W + 1) xs (nIn * W + 2) (inWords W) id nIn nIn).1.2
        ((cmpX W (nIn * W) (nIn * W + 1) xs (nIn * W + 2) (inWords W) id nIn nIn).2.2 u) :=
  rfl

/-- **The steps of a stage write its word circuit** (after the two constants). -/
theorem foldS_stage (W nIn : ℕ) (l : List Step) :
    Gt.const 0 :: Gt.const 1 :: (foldS W (nIn * W) (nIn * W + 1) l (nIn * W + 2, inWords W, id, nIn, nIn)).1 =
      xwcirc W nIn (xletsProg nIn (runSteps l)) := by
  rw [foldS_eq, xwcirc_cmpX]

/-! ### The added hypotheses of `F1bStmtT'` -/

theorem XLetsOK_split {xs ys : List XE} {t : ℕ} (h : XLetsOK (xs ++ ys) t) :
    XLetsOK xs t ∧ XLetsOK ys (t + xs.length) := by
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · have := h j (by simp; omega)
    rwa [List.getElem_append_left hj] at this
  · have := h (xs.length + j) (by simp; omega)
    rw [List.getElem_append_right (by omega)] at this
    simp only [Nat.add_sub_cancel_left] at this
    rwa [← Nat.add_assoc] at this

/-- A step inside a stage satisfies `XLetsOK` at its own start. -/
theorem XLetsOK_infix {pre xs post : List XE} {t : ℕ} (h : XLetsOK (pre ++ xs ++ post) t) :
    XLetsOK xs (t + pre.length) :=
  (XLetsOK_split (XLetsOK_split h).1).2

/-- **The variable map stays in the compiled registers** (syntactic; no values). -/
theorem xletsComp_reg_lt : ∀ (xs : List XE) (env : ℕ → ℕ) (t n : ℕ), XLetsOK xs t →
    (∀ u < t, env u < n) →
    ∀ u < t + xs.length, (xletsComp xs env t n).2 u < n + (xletsComp xs env t n).1.length
  | [], env, t, n, _, henv, u, hu => by simpa [xletsComp] using henv u (by simpa using hu)
  | x :: xs, env, t, n, hok, henv, u, hu => by
    obtain ⟨hx, hxs⟩ := hok.cons
    have hreg : (x.comp env n).2 < n + (x.comp env n).1.length := by
      rw [XE.comp_length]
      cases x with
      | e w =>
        have := (WExp.comp_spec env w n (fun _ => 0) (fun _ => 0) hx
          (fun v hv => ⟨henv v hv, rfl⟩)).2.1
        simpa [XE.comp, XE.size] using this
      | div a b => simp [XE.comp, XE.size]
      | sqrt a => simp [XE.comp, XE.size]
    have henv' : ∀ v < t + 1, Function.update env t (x.comp env n).2 v < n + (x.comp env n).1.length := by
      intro v hv
      rcases Nat.lt_or_ge v t with h | h
      · rw [Function.update_of_ne (by omega)]; have := henv v h; omega
      · obtain rfl : v = t := by omega
        rw [Function.update_self]; exact hreg
    have ih := xletsComp_reg_lt xs _ (t + 1) _ hxs henv' u (by simp at hu; omega)
    simp only [xletsComp, List.length_append]
    omega

/-- **The variable bound of a step**: after compiling a prefix of a stage from the initial state, every
variable below the next one lives in a compiled register. -/
theorem vm_lt_of_prefix {pre : List XE} {nIn : ℕ} (h : XLetsOK pre nIn) :
    ∀ u < nIn + pre.length, (xletsComp pre id nIn nIn).2 u < nIn + (xletsComp pre id nIn nIn).1.length :=
  xletsComp_reg_lt pre id nIn nIn h (fun _ hu => hu)

end W1k

end IBC

end LinearQuerySynthesis


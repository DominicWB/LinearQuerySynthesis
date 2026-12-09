/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.SLWord

/-!
# Let-programs of integer expressions

A stage of the classical oracle is written as a **let-program**: a list of integer expressions
(`WExp`: variables, constants, `+`, `-`, `×` and the arithmetic shift), expression `t` naming
the new variable `nIn + t` and using the inputs and the earlier variables. Its semantics is
plain evaluation (`letsEval`). The compiler `letsComp` emits a word program
(`SLWord.lean`); sharing is through the variables, so the size is the total size of the
expressions.

* `WExp.eval`, `WExp.comp` (post-order emission), `WExp.comp_spec`: the register of the result
  holds the value of the expression, earlier registers are unchanged, and every new register holds
  the value of a subexpression (`WExp.AllIn`).
* `letsEval`, `letsComp`, **`letsComp_spec`**: every variable's register holds its value.
* **`letCirc_spec`**: the circuit of a let-program (`wcirc` of the compiled program) holds the
  value of every variable on its output word, provided every subexpression value lies in the
  range of `W`-bit two's complement; at most `2 + 6W² × (total expression size)` gates.
-/

namespace LinearQuerySynthesis

namespace SLC

/-- An integer expression over variables. -/
inductive WExp where
  | var : ℕ → WExp
  | cst : ℤ → WExp
  | add : WExp → WExp → WExp
  | sub : WExp → WExp → WExp
  | mul : WExp → WExp → WExp
  | sar : WExp → ℕ → WExp

namespace WExp

/-- The value of an expression. -/
def eval (v : ℕ → ℤ) : WExp → ℤ
  | var t => v t
  | cst c => c
  | add a b => a.eval v + b.eval v
  | sub a b => a.eval v - b.eval v
  | mul a b => a.eval v * b.eval v
  | sar a c => a.eval v / 2 ^ c

/-- The number of instructions of an expression (its non-variable nodes). -/
def size : WExp → ℕ
  | var _ => 0
  | cst _ => 1
  | add a b => a.size + b.size + 1
  | sub a b => a.size + b.size + 1
  | mul a b => a.size + b.size + 1
  | sar a _ => a.size + 1

/-- The variables used are below `t`. -/
def VarsLt (t : ℕ) : WExp → Prop
  | var u => u < t
  | cst _ => True
  | add a b => a.VarsLt t ∧ b.VarsLt t
  | sub a b => a.VarsLt t ∧ b.VarsLt t
  | mul a b => a.VarsLt t ∧ b.VarsLt t
  | sar a _ => a.VarsLt t

/-- Every subexpression value lies in the range of `W`-bit two's complement. -/
def AllIn (W : ℕ) (v : ℕ → ℤ) : WExp → Prop
  | var t => InRange W (v t)
  | cst c => InRange W c
  | add a b => a.AllIn W v ∧ b.AllIn W v ∧ InRange W (a.eval v + b.eval v)
  | sub a b => a.AllIn W v ∧ b.AllIn W v ∧ InRange W (a.eval v - b.eval v)
  | mul a b => a.AllIn W v ∧ b.AllIn W v ∧ InRange W (a.eval v * b.eval v)
  | sar a c => a.AllIn W v ∧ InRange W (a.eval v / 2 ^ c)

theorem eval_congr {t : ℕ} : ∀ {e : WExp}, e.VarsLt t → ∀ {v v' : ℕ → ℤ},
    (∀ u < t, v u = v' u) → e.eval v = e.eval v'
  | var u, h, _, _, hv => hv u h
  | cst _, _, _, _, _ => rfl
  | add a b, h, _, _, hv => by simp only [eval]; rw [eval_congr h.1 hv, eval_congr h.2 hv]
  | sub a b, h, _, _, hv => by simp only [eval]; rw [eval_congr h.1 hv, eval_congr h.2 hv]
  | mul a b, h, _, _, hv => by simp only [eval]; rw [eval_congr h.1 hv, eval_congr h.2 hv]
  | sar a c, h, _, _, hv => by simp only [eval]; rw [eval_congr (e := a) h hv]

theorem allIn_congr {W t : ℕ} : ∀ {e : WExp}, e.VarsLt t → ∀ {v v' : ℕ → ℤ},
    (∀ u < t, v u = v' u) → e.AllIn W v → e.AllIn W v'
  | var u, h, _, _, hv, ha => by simp only [AllIn] at ha ⊢; rw [← hv u h]; exact ha
  | cst _, _, _, _, _, ha => ha
  | add a b, h, _, _, hv, ha => by
    simp only [AllIn] at ha ⊢
    rw [← eval_congr h.1 hv, ← eval_congr h.2 hv]
    exact ⟨allIn_congr h.1 hv ha.1, allIn_congr h.2 hv ha.2.1, ha.2.2⟩
  | sub a b, h, _, _, hv, ha => by
    simp only [AllIn] at ha ⊢
    rw [← eval_congr h.1 hv, ← eval_congr h.2 hv]
    exact ⟨allIn_congr h.1 hv ha.1, allIn_congr h.2 hv ha.2.1, ha.2.2⟩
  | mul a b, h, _, _, hv, ha => by
    simp only [AllIn] at ha ⊢
    rw [← eval_congr h.1 hv, ← eval_congr h.2 hv]
    exact ⟨allIn_congr h.1 hv ha.1, allIn_congr h.2 hv ha.2.1, ha.2.2⟩
  | sar a c, h, _, _, hv, ha => by
    simp only [AllIn] at ha ⊢
    rw [← eval_congr (e := a) h hv]
    exact ⟨allIn_congr (e := a) h hv ha.1, ha.2⟩

/-- **Post-order emission** with the register `env u` of each variable `u`, from the first free
register `n`: the instructions and the register of the result. -/
def comp (env : ℕ → ℕ) : WExp → ℕ → List WIns × ℕ
  | var t, _ => ([], env t)
  | cst c, n => ([.cst c], n)
  | add a b, n =>
    ((a.comp env n).1 ++ (b.comp env (n + (a.comp env n).1.length)).1 ++
        [.add (a.comp env n).2 (b.comp env (n + (a.comp env n).1.length)).2],
      n + (a.comp env n).1.length + (b.comp env (n + (a.comp env n).1.length)).1.length)
  | sub a b, n =>
    ((a.comp env n).1 ++ (b.comp env (n + (a.comp env n).1.length)).1 ++
        [.sub (a.comp env n).2 (b.comp env (n + (a.comp env n).1.length)).2],
      n + (a.comp env n).1.length + (b.comp env (n + (a.comp env n).1.length)).1.length)
  | mul a b, n =>
    ((a.comp env n).1 ++ (b.comp env (n + (a.comp env n).1.length)).1 ++
        [.mul (a.comp env n).2 (b.comp env (n + (a.comp env n).1.length)).2],
      n + (a.comp env n).1.length + (b.comp env (n + (a.comp env n).1.length)).1.length)
  | sar a c, n => ((a.comp env n).1 ++ [.sar (a.comp env n).2 c], n + (a.comp env n).1.length)

theorem comp_length (env : ℕ → ℕ) : ∀ (e : WExp) (n : ℕ), (e.comp env n).1.length = e.size
  | var _, _ => rfl
  | cst _, _ => rfl
  | add a b, n => by simp [comp, size, comp_length env a, comp_length env b]; omega
  | sub a b, n => by simp [comp, size, comp_length env a, comp_length env b]; omega
  | mul a b, n => by simp [comp, size, comp_length env a, comp_length env b]; omega
  | sar a c, n => by simp [comp, size, comp_length env a]

/-- The hypotheses on the environment: the variables used are below `t`, their registers below
`n`, holding their values. -/
def EnvOK (env : ℕ → ℕ) (t n : ℕ) (r : ℕ → ℤ) (v : ℕ → ℤ) : Prop :=
  ∀ u < t, env u < n ∧ r (env u) = v u

theorem EnvOK.mono {env : ℕ → ℕ} {t n n' : ℕ} {r r' : ℕ → ℤ} {v : ℕ → ℤ}
    (h : EnvOK env t n r v) (hn : n ≤ n') (hr : ∀ i < n, r' i = r i) : EnvOK env t n' r' v :=
  fun u hu => ⟨lt_of_lt_of_le (h u hu).1 hn, by rw [hr _ (h u hu).1]; exact (h u hu).2⟩

theorem wexec_single (r : ℕ → ℤ) (m : ℕ) (ins : WIns) :
    wexec r m [ins] = Function.update r m (ins.val r) := rfl

/-- The emission of a binary node: the programs of the two operands, then the instruction. -/
theorem bin_spec (mk : ℕ → ℕ → WIns) (op : ℤ → ℤ → ℤ)
    (hmk : ∀ (r : ℕ → ℤ) (i j : ℕ), (mk i j).val r = op (r i) (r j))
    (hrd : ∀ i j m : ℕ, i < m → j < m → (mk i j).Reads m)
    {Pa Pb : List WIns} {ra rb n : ℕ} {r : ℕ → ℤ} {va vb : ℤ}
    (ha1 : WWF n Pa) (ha2 : ra < n + Pa.length) (ha3 : wexec r n Pa ra = va)
    (hb1 : WWF (n + Pa.length) Pb) (hb2 : rb < n + Pa.length + Pb.length)
    (hb3 : wexec (wexec r n Pa) (n + Pa.length) Pb rb = vb) :
    WWF n (Pa ++ Pb ++ [mk ra rb]) ∧
      wexec r n (Pa ++ Pb ++ [mk ra rb]) (n + Pa.length + Pb.length) = op va vb ∧
      (∀ m < n + Pa.length + Pb.length,
        wexec r n (Pa ++ Pb ++ [mk ra rb]) m = wexec (wexec r n Pa) (n + Pa.length) Pb m) ∧
      (∀ m < n + Pa.length, wexec r n (Pa ++ Pb ++ [mk ra rb]) m = wexec r n Pa m) := by
  have happ : wexec r n (Pa ++ Pb ++ [mk ra rb]) =
      Function.update (wexec (wexec r n Pa) (n + Pa.length) Pb) (n + Pa.length + Pb.length)
        ((mk ra rb).val (wexec (wexec r n Pa) (n + Pa.length) Pb)) := by
    rw [wexec_append, wexec_append, wexec_single, List.length_append, Nat.add_assoc]
  refine ⟨WWF_append (WWF_append ha1 hb1) ?_, ?_, ?_, ?_⟩
  · intro j hj
    simp only [List.length_singleton, Nat.lt_one_iff] at hj
    subst hj
    simp only [List.getElem_singleton, List.length_append, add_zero]
    exact hrd _ _ _ (by omega) (by omega)
  · rw [happ, Function.update_self, hmk, wexec_lt _ _ _ ha2, ha3, hb3]
  · intro m hm
    rw [happ, Function.update_of_ne (by omega)]
  · intro m hm
    rw [happ, Function.update_of_ne (by omega), wexec_lt _ _ _ hm]

/-- **Correctness of the emission.** The program reads only earlier registers; the result
register is below `n + size` and holds the value; every new register holds a subexpression
value, so lies in range if all subexpression values do. -/
theorem comp_spec (env : ℕ → ℕ) {t : ℕ} : ∀ (e : WExp) (n : ℕ) (r v : ℕ → ℤ), e.VarsLt t →
    EnvOK env t n r v →
    WWF n (e.comp env n).1 ∧ (e.comp env n).2 < n + e.size ∧
      wexec r n (e.comp env n).1 (e.comp env n).2 = e.eval v ∧
      (∀ W, e.AllIn W v → ∀ m, n ≤ m → m < n + e.size →
        InRange W (wexec r n (e.comp env n).1 m))
  | var u, n, r, v, hu, henv => by
    refine ⟨fun j hj => by simp [comp] at hj, ?_, ?_, fun W _ m hm hm' => by
      simp [size] at hm'; omega⟩
    · simp only [comp, size]; have := (henv u hu).1; omega
    · simp only [comp, wexec, eval]; exact (henv u hu).2
  | cst c, n, r, v, _, _ => by
    refine ⟨fun j hj => by simp [comp] at hj; subst hj; trivial, by simp [comp, size], ?_, ?_⟩
    · simp only [comp, wexec, eval]; rw [Function.update_self]; rfl
    · intro W ha m hm hm'
      simp only [size] at hm'
      have : m = n := by omega
      subst this
      simp only [comp, wexec, Function.update_self]
      exact ha
  | add a b, n, r, v, hab, henv => by
    obtain ⟨ha1, ha2, ha3, ha4⟩ := comp_spec env a n r v hab.1 henv
    have hla := comp_length env a n
    obtain ⟨hb1, hb2, hb3, hb4⟩ := comp_spec env b (n + (a.comp env n).1.length)
      (wexec r n (a.comp env n).1) v hab.2 (henv.mono (by omega) fun i hi => wexec_lt _ _ _ hi)
    have hlb := comp_length env b (n + (a.comp env n).1.length)
    obtain ⟨h1, h2, h3, h4⟩ := bin_spec WIns.add (· + ·) (fun _ _ _ => rfl)
      (fun _ _ _ hi hj => ⟨hi, hj⟩) ha1 (by omega) ha3 hb1 (by omega) hb3
    refine ⟨h1, by simp only [comp, size]; omega, by simpa [comp, eval] using h2, ?_⟩
    intro W hall m hm hm'
    simp only [comp]
    obtain ⟨hA, hB, hAB⟩ := hall
    simp only [size] at hm'
    by_cases h1m : m < n + (a.comp env n).1.length
    · rw [h4 m h1m]; exact ha4 W hA m hm (by omega)
    · by_cases h2m : m < n + (a.comp env n).1.length + (b.comp env (n + (a.comp env n).1.length)).1.length
      · rw [h3 m h2m]; exact hb4 W hB m (by omega) (by omega)
      · have : m = n + (a.comp env n).1.length +
            (b.comp env (n + (a.comp env n).1.length)).1.length := by omega
        rw [this, h2]; exact hAB
  | sub a b, n, r, v, hab, henv => by
    obtain ⟨ha1, ha2, ha3, ha4⟩ := comp_spec env a n r v hab.1 henv
    have hla := comp_length env a n
    obtain ⟨hb1, hb2, hb3, hb4⟩ := comp_spec env b (n + (a.comp env n).1.length)
      (wexec r n (a.comp env n).1) v hab.2 (henv.mono (by omega) fun i hi => wexec_lt _ _ _ hi)
    have hlb := comp_length env b (n + (a.comp env n).1.length)
    obtain ⟨h1, h2, h3, h4⟩ := bin_spec WIns.sub (· - ·) (fun _ _ _ => rfl)
      (fun _ _ _ hi hj => ⟨hi, hj⟩) ha1 (by omega) ha3 hb1 (by omega) hb3
    refine ⟨h1, by simp only [comp, size]; omega, by simpa [comp, eval] using h2, ?_⟩
    intro W hall m hm hm'
    simp only [comp]
    obtain ⟨hA, hB, hAB⟩ := hall
    simp only [size] at hm'
    by_cases h1m : m < n + (a.comp env n).1.length
    · rw [h4 m h1m]; exact ha4 W hA m hm (by omega)
    · by_cases h2m : m < n + (a.comp env n).1.length + (b.comp env (n + (a.comp env n).1.length)).1.length
      · rw [h3 m h2m]; exact hb4 W hB m (by omega) (by omega)
      · have : m = n + (a.comp env n).1.length +
            (b.comp env (n + (a.comp env n).1.length)).1.length := by omega
        rw [this, h2]; exact hAB
  | mul a b, n, r, v, hab, henv => by
    obtain ⟨ha1, ha2, ha3, ha4⟩ := comp_spec env a n r v hab.1 henv
    have hla := comp_length env a n
    obtain ⟨hb1, hb2, hb3, hb4⟩ := comp_spec env b (n + (a.comp env n).1.length)
      (wexec r n (a.comp env n).1) v hab.2 (henv.mono (by omega) fun i hi => wexec_lt _ _ _ hi)
    have hlb := comp_length env b (n + (a.comp env n).1.length)
    obtain ⟨h1, h2, h3, h4⟩ := bin_spec WIns.mul (· * ·) (fun _ _ _ => rfl)
      (fun _ _ _ hi hj => ⟨hi, hj⟩) ha1 (by omega) ha3 hb1 (by omega) hb3
    refine ⟨h1, by simp only [comp, size]; omega, by simpa [comp, eval] using h2, ?_⟩
    intro W hall m hm hm'
    simp only [comp]
    obtain ⟨hA, hB, hAB⟩ := hall
    simp only [size] at hm'
    by_cases h1m : m < n + (a.comp env n).1.length
    · rw [h4 m h1m]; exact ha4 W hA m hm (by omega)
    · by_cases h2m : m < n + (a.comp env n).1.length + (b.comp env (n + (a.comp env n).1.length)).1.length
      · rw [h3 m h2m]; exact hb4 W hB m (by omega) (by omega)
      · have : m = n + (a.comp env n).1.length +
            (b.comp env (n + (a.comp env n).1.length)).1.length := by omega
        rw [this, h2]; exact hAB
  | sar a c, n, r, v, ha, henv => by
    obtain ⟨ha1, ha2, ha3, ha4⟩ := comp_spec env a n r v ha henv
    have hla := comp_length env a n
    have happ : wexec r n ((a.comp env n).1 ++ [.sar (a.comp env n).2 c]) =
        Function.update (wexec r n (a.comp env n).1) (n + (a.comp env n).1.length)
          ((WIns.sar (a.comp env n).2 c).val (wexec r n (a.comp env n).1)) := by
      rw [wexec_append, wexec_single]
    refine ⟨WWF_append ha1 ?_, by simp only [comp, size]; omega, ?_, ?_⟩
    · intro j hj
      simp only [List.length_singleton, Nat.lt_one_iff] at hj
      subst hj
      simp only [List.getElem_singleton, add_zero]
      show (a.comp env n).2 < n + (a.comp env n).1.length
      omega
    · simp only [comp, eval]
      rw [happ, Function.update_self]
      simp only [WIns.val]
      rw [ha3]
    · intro W hall m hm hm'
      simp only [comp]
      obtain ⟨hA, hAc⟩ := hall
      simp only [size] at hm'
      by_cases h1m : m < n + (a.comp env n).1.length
      · rw [happ, Function.update_of_ne (by omega)]; exact ha4 W hA m hm (by omega)
      · have : m = n + (a.comp env n).1.length := by omega
        rw [this, happ, Function.update_self]
        simp only [WIns.val]
        rw [ha3]; exact hAc

end WExp

/-! ### Let-programs -/

/-- **The semantics of a let-program**: expression `j` defines variable `t + j`. -/
def letsEval : List WExp → (ℕ → ℤ) → ℕ → ℕ → ℤ
  | [], v, _ => v
  | e :: es, v, t => letsEval es (Function.update v t (e.eval v)) (t + 1)

/-- The compiled let-program and the final register of each variable. -/
def letsComp : List WExp → (ℕ → ℕ) → ℕ → ℕ → List WIns × (ℕ → ℕ)
  | [], env, _, _ => ([], env)
  | e :: es, env, t, n =>
    ((e.comp env n).1 ++ (letsComp es (Function.update env t (e.comp env n).2) (t + 1)
        (n + (e.comp env n).1.length)).1,
      (letsComp es (Function.update env t (e.comp env n).2) (t + 1)
        (n + (e.comp env n).1.length)).2)

/-- Expression `j` uses only the variables below `t + j`. -/
def LetsOK (es : List WExp) (t : ℕ) : Prop :=
  ∀ (j : ℕ) (hj : j < es.length), (es[j]).VarsLt (t + j)

/-- The total size of a let-program. -/
def letsSize (es : List WExp) : ℕ := (es.map WExp.size).sum

/-- Every subexpression value of a let-program lies in the range of `W`-bit two's complement. -/
def LetsIn (W : ℕ) : List WExp → (ℕ → ℤ) → ℕ → Prop
  | [], _, _ => True
  | e :: es, v, t => e.AllIn W v ∧ LetsIn W es (Function.update v t (e.eval v)) (t + 1)

theorem letsEval_lt : ∀ (es : List WExp) (v : ℕ → ℤ) (t : ℕ) {u : ℕ}, u < t →
    letsEval es v t u = v u
  | [], _, _, _, _ => rfl
  | e :: es, v, t, u, hu => by
    rw [letsEval, letsEval_lt es _ _ (by omega), Function.update_of_ne (by omega)]

theorem letsEval_cons (e : WExp) (es : List WExp) (v : ℕ → ℤ) (t : ℕ) :
    letsEval (e :: es) v t t = e.eval v := by
  rw [letsEval, letsEval_lt _ _ _ (by omega), Function.update_self]

theorem LetsOK.cons {e : WExp} {es : List WExp} {t : ℕ} (h : LetsOK (e :: es) t) :
    e.VarsLt t ∧ LetsOK es (t + 1) := by
  refine ⟨?_, fun j hj => ?_⟩
  · have := h 0 (by simp)
    simp only [List.getElem_cons_zero, add_zero] at this
    exact this
  have := h (j + 1) (by simp; omega)
  simpa [Nat.add_assoc, Nat.add_comm 1 j] using this

/-- **The compiled let-program is correct.** -/
theorem letsComp_spec : ∀ (es : List WExp) (env : ℕ → ℕ) (t n : ℕ) (r v : ℕ → ℤ),
    LetsOK es t → WExp.EnvOK env t n r v →
    WWF n (letsComp es env t n).1 ∧ (letsComp es env t n).1.length = letsSize es ∧
      (∀ u < t + es.length, (letsComp es env t n).2 u < n + (letsComp es env t n).1.length ∧
        wexec r n (letsComp es env t n).1 ((letsComp es env t n).2 u) = letsEval es v t u) ∧
      (∀ W, LetsIn W es v t → ∀ m, n ≤ m → m < n + (letsComp es env t n).1.length →
        InRange W (wexec r n (letsComp es env t n).1 m))
  | [], env, t, n, r, v, _, henv => by
    refine ⟨fun j hj => by simp [letsComp] at hj, by simp [letsComp, letsSize], fun u hu => ?_,
      fun W _ m hm hm' => by simp [letsComp] at hm'; omega⟩
    simp only [List.length_nil, add_zero] at hu
    simp only [letsComp, List.length_nil, add_zero, wexec, letsEval]
    exact henv u hu
  | e :: es, env, t, n, r, v, hok, henv => by
    obtain ⟨he, hes⟩ := hok.cons
    obtain ⟨h1, h2, h3, h4⟩ := WExp.comp_spec env e n r v he henv
    have hl := WExp.comp_length env e n
    set P := (e.comp env n).1 with hP
    set re := (e.comp env n).2 with hre
    have henv' : WExp.EnvOK (Function.update env t re) (t + 1) (n + P.length) (wexec r n P)
        (Function.update v t (e.eval v)) := by
      intro u hu
      by_cases hut : u = t
      · subst hut
        simp only [Function.update_self]
        exact ⟨by omega, h3⟩
      · rw [Function.update_of_ne hut, Function.update_of_ne hut]
        have hu' : u < t := by omega
        have hlt := (henv u hu').1
        refine ⟨by omega, ?_⟩
        rw [wexec_lt _ _ _ hlt]
        exact (henv u hu').2
    obtain ⟨g1, g2, g3, g4⟩ := letsComp_spec es (Function.update env t re) (t + 1) (n + P.length)
      (wexec r n P) (Function.update v t (e.eval v)) hes henv'
    set Q := (letsComp es (Function.update env t re) (t + 1) (n + P.length)).1 with hQ
    have hwx : wexec r n (P ++ Q) = wexec (wexec r n P) (n + P.length) Q := wexec_append _ _ _ _
    refine ⟨?_, ?_, fun u hu => ?_, ?_⟩
    · simp only [letsComp, ← hP, ← hre, ← hQ]; exact WWF_append h1 g1
    · simp only [letsComp, ← hP, ← hre, ← hQ, List.length_append]
      rw [g2, hl]
      simp [letsSize]
    · simp only [letsComp, ← hP, ← hre, ← hQ, List.length_append]
      obtain ⟨g3a, g3b⟩ := g3 u (by simp at hu; omega)
      refine ⟨by omega, ?_⟩
      rw [hwx, g3b]
      rfl
    · intro W hall m hm hm'
      obtain ⟨hA, hrest⟩ := hall
      simp only [letsComp, ← hP, ← hre, ← hQ, List.length_append] at hm' ⊢
      rw [hwx]
      by_cases hmP : m < n + P.length
      · rw [wexec_lt _ _ _ hmP]; exact h4 W hA m hm (by omega)
      · exact g4 W hrest m (by omega) (by omega)

/-! ### The circuit of a let-program -/

/-- The compiled program of a let-program with `nIn` inputs (variable `u < nIn` is input `u`). -/
def letsProg (nIn : ℕ) (es : List WExp) : List WIns := (letsComp es id nIn nIn).1

/-- The register of each variable. -/
def letsReg (nIn : ℕ) (es : List WExp) (u : ℕ) : ℕ := (letsComp es id nIn nIn).2 u

/-- **The circuit of a let-program is correct.** For inputs `x` in range and a let-program whose
subexpression values all lie in the range of `W`-bit two's complement, after running the circuit
every variable's word holds its value. At most `2 + 6W² × size` gates. -/
theorem letCirc_spec {W nIn : ℕ} (hW : 1 ≤ W) {es : List WExp} (hok : LetsOK es nIn)
    (x : ℕ → ℤ) (hin : ∀ i < nIn, InRange W (x i)) (hlets : LetsIn W es x nIn) :
    WF (nIn * W) (wcirc W nIn (letsProg nIn es)) ∧
      (∀ u < nIn + es.length,
        Holds (run (inBits W nIn x) (nIn * W) (wcirc W nIn (letsProg nIn es)))
          (wout W nIn (letsProg nIn es) (letsReg nIn es u)) W (letsEval es x nIn u)) ∧
      (wcirc W nIn (letsProg nIn es)).length ≤ 2 + 6 * W ^ 2 * letsSize es := by
  have henv : WExp.EnvOK id nIn nIn x x := fun u hu => ⟨hu, rfl⟩
  obtain ⟨h1, h2, h3, h4⟩ := letsComp_spec es id nIn nIn x x hok henv
  have hrange : ∀ m < nIn + (letsProg nIn es).length,
      InRange W (wexec x nIn (letsProg nIn es) m) := by
    intro m hm
    by_cases hmn : m < nIn
    · rw [wexec_lt _ _ _ hmn]; exact hin m hmn
    · exact h4 W hlets m (by omega) hm
  obtain ⟨g1, g2, g3⟩ := wcirc_spec hW h1 x hrange
  refine ⟨g1, fun u hu => ?_, by rw [letsProg, ← h2] at *; exact g3⟩
  obtain ⟨hu1, hu2⟩ := h3 u hu
  rw [← hu2]
  exact g2 _ hu1

end SLC

end LinearQuerySynthesis

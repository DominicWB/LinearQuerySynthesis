import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW11a.YI
import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampI10.CopyW4a
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.Statements
import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampD11.Defs
import LinearQuerySynthesis.Consistency.Generation.Camp.D4.ExactSize
import LinearQuerySynthesis.Consistency.Generation.Camp.D4.Statements

/-!
* **`YC.yletCirc_of_fix`**: the circuit `ywcirc` of a let-program with Boolean blocks holds the values of
 a fixed point in range, its words lie below the last wire, and it has at most `2 + ylcost W xs` gates;
* **`YC.ylcost_append`**: the cost is subadditive;
* **`YC.ylcost_map_x`**: word entries cost the per-entry bound.

Stronger forms proved and used:

* **`YC.yletCirc_length_le`**: the gate count `|ywcirc W nIn (yletsProg nIn xs)| ≤ 2 + ylcost W xs` for
 every let-program reading earlier variables whose blocks have at most `W` outputs: no fixed point, no
 value, range or precondition, no `1 ≤ W`;
* **`YC.yletCirc_spec`**: the values of the evaluation `yletsEval` from any inputs in range (not only
 fixed points), with the words below the last wire;
* **`YC.ylcostAux_append`**: subadditivity from any cache state.

Method. The instruction level (part 1, `CampW11a.YI`: `ycomp_spec`, `ycomp_count`) follows
`XC.xcomp_spec` with two invariants:

* the **cache invariant** `CacheOK`: the relocated gates of the cached block lie below the first free wire
 and its wires hold the run of the block on the current values of its argument wires (`run_compose_gen`,
 the package's `run_compose` with arbitrary virtual inputs); later gates write later wires (`run_lt`), so
 at a hit the cached wires still hold the block's values;
* the **cache relation** `CacheRel` for the count: a hit of the register-level cost `yicost` is a hit of
 the compiler (the argument wires are read from the same registers, which later instructions do not
 rewrite).
-/

set_option autoImplicit false

namespace LinearQuerySynthesis

namespace Refined

namespace YC

open SLC XC

/-! ### Let-programs -/

namespace YE

/-- A block has at most `W` outputs. -/
def Out (W : ℕ) : YE → Prop
  | x _ => True
  | bc _ _ os => os.length ≤ W

end YE

/-- Every value computed by the let-program is within the word bounds. -/
def YLetsIn (W : ℕ) : List YE → (ℕ → ℤ) → ℕ → Prop
  | [], _, _ => True
  | y :: ys, v, t => y.AllIn W v ∧ YLetsIn W ys (Function.update v t (y.eval v)) (t + 1)

/-- The preconditions of the entries along the evaluation. -/
def YLetsPre : List YE → (ℕ → ℤ) → ℕ → Prop
  | [], _, _ => True
  | y :: ys, v, t => y.Pre v ∧ YLetsPre ys (Function.update v t (y.eval v)) (t + 1)

theorem YLetsOK.cons {x : YE} {xs : List YE} {t : ℕ} (h : YLetsOK (x :: xs) t) :
    x.VarsLt t ∧ YLetsOK xs (t + 1) := by
  refine ⟨?_, fun j hj => ?_⟩
  · have := h 0 (by simp)
    simp only [List.getElem_cons_zero, add_zero] at this
    exact this
  have := h (j + 1) (by simp; omega)
  simpa [Nat.add_assoc, Nat.add_comm 1 j] using this

/-- The arguments of a block read through the environment. -/
theorem argW_map_env {env : ℕ → ℕ} {t n : ℕ} {r v : ℕ → ℤ} (henv : WExp.EnvOK env t n r v)
    {args : List (ℕ × ℕ)} (hargs : ∀ a ∈ args, a.1 < t) :
    argW r (args.map fun a => (env a.1, a.2)) = argW v args := by
  funext i
  unfold argW
  rw [List.getElem?_map]
  cases h : args[i]? with
  | none => rfl
  | some a =>
    have ha : a ∈ args := List.mem_of_getElem? h
    simp only [Option.map_some]
    rw [(henv a.1 (hargs a ha)).2]

/-- A block's value is in the range of `W`-bit two's complement when it has fewer than `W` outputs. -/
theorem bcVal_inRange {W : ℕ} (v : ℕ → ℤ) (args : List (ℕ × ℕ)) (gs : List Gt) (os : List ℕ)
    (h : os.length < W) : InRange W (bcVal v args gs os) := by
  unfold bcVal InRange
  have h1 := numW_lt (run (argW v args) args.length gs) os
  have h2 : 2 ^ os.length ≤ 2 ^ (W - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : ((numW (run (argW v args) args.length gs) os : ℕ) : ℤ) < 2 ^ (W - 1) := by
    exact_mod_cast lt_of_lt_of_le h1 h2
  have h4 : (0 : ℤ) ≤ ((numW (run (argW v args) args.length gs) os : ℕ) : ℤ) := by positivity
  have h5 : (0 : ℤ) ≤ 2 ^ (W - 1) := by positivity
  exact ⟨by linarith, h3⟩

/-- **The instructions of an entry** (the analog of `XC.XE.comp_spec`). -/
theorem YE.comp_spec (env : ℕ → ℕ) {t : ℕ} (y : YE) (n : ℕ) (r v : ℕ → ℤ) (hy : y.VarsLt t)
    (henv : WExp.EnvOK env t n r v) (hpre : y.Pre v) :
    YWWF n (y.comp env n).1 ∧ (y.comp env n).2 < n + (y.comp env n).1.length ∧
      ywexec r n (y.comp env n).1 (y.comp env n).2 = y.eval v ∧
      YPre r n (y.comp env n).1 ∧
      (∀ W, y.AllIn W v → YBnd W (y.comp env n).1 ∧
        ∀ m, n ≤ m → m < n + (y.comp env n).1.length → InRange W (ywexec r n (y.comp env n).1 m)) := by
  cases y with
  | x e =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := XE.comp_spec env e n r v hy henv hpre
    have hl := XE.comp_length env e n
    refine ⟨YWWF_map_x h1, ?_, ?_, YPre_map_x _ _ _ h4, fun W hA => ⟨?_, fun m hm hm' => ?_⟩⟩
    · simp only [YE.comp, List.length_map]; omega
    · simp only [YE.comp, ywexec_map_x]; exact h3
    · intro i hi
      simp only [YE.comp, List.mem_map] at hi
      obtain ⟨a, -, rfl⟩ := hi
      trivial
    · simp only [YE.comp, List.length_map, ywexec_map_x] at hm' ⊢
      exact h5 W hA m hm (by omega)
  | bc args gs os =>
    obtain ⟨hargs, hwfg, hos⟩ := hy
    have hval : bcVal r (args.map fun a => (env a.1, a.2)) gs os = bcVal v args gs os := by
      unfold bcVal
      rw [argW_map_env henv hargs, List.length_map]
    refine ⟨fun j hj => ?_, by simp [YE.comp], ?_, ⟨trivial, trivial⟩, fun W hA => ⟨?_, fun m hm hm' => ?_⟩⟩
    · simp only [YE.comp, List.length_singleton, Nat.lt_one_iff] at hj
      subst hj
      simp only [YE.comp, List.getElem_singleton, add_zero]
      refine ⟨fun a ha => ?_, by simpa using hwfg, fun o ho => by simpa using hos o ho⟩
      obtain ⟨a0, ha0, rfl⟩ := List.mem_map.1 ha
      exact (henv a0.1 (hargs a0 ha0)).1
    · simp only [YE.comp, ywexec, Function.update_self, YIns.val]
      exact hval
    · intro i hi
      simp only [YE.comp, List.mem_singleton] at hi
      subst hi
      refine ⟨fun a ha => ?_, hA.2⟩
      obtain ⟨a0, ha0, rfl⟩ := List.mem_map.1 ha
      exact hA.1 a0 ha0
    · simp only [YE.comp, List.length_singleton] at hm'
      have hmn : m = n := by omega
      subst hmn
      simp only [YE.comp, ywexec, Function.update_self, YIns.val]
      rw [hval]
      exact bcVal_inRange v args gs os hA.2

/-- **The compiled let-program is correct** (the analog of `XC.xletsComp_spec`). -/
theorem yletsComp_spec : ∀ (xs : List YE) (env : ℕ → ℕ) (t n : ℕ) (r v : ℕ → ℤ),
    YLetsOK xs t → WExp.EnvOK env t n r v → YLetsPre xs v t →
    YWWF n (yletsComp xs env t n).1 ∧
      (∀ u < t + xs.length, (yletsComp xs env t n).2 u < n + (yletsComp xs env t n).1.length ∧
        ywexec r n (yletsComp xs env t n).1 ((yletsComp xs env t n).2 u) = yletsEval xs v t u) ∧
      YPre r n (yletsComp xs env t n).1 ∧
      (∀ W, YLetsIn W xs v t → YBnd W (yletsComp xs env t n).1 ∧
        ∀ m, n ≤ m → m < n + (yletsComp xs env t n).1.length →
          InRange W (ywexec r n (yletsComp xs env t n).1 m))
  | [], env, t, n, r, v, _, henv, _ => by
    refine ⟨fun j hj => by simp [yletsComp] at hj, fun u hu => ?_, trivial,
      fun W _ => ⟨fun i hi => by simp [yletsComp] at hi, fun m hm hm' => by
        simp [yletsComp] at hm'; omega⟩⟩
    simp only [List.length_nil, add_zero] at hu
    simp only [yletsComp, List.length_nil, add_zero, ywexec, yletsEval]
    exact henv u hu
  | y :: xs, env, t, n, r, v, hok, henv, hpre => by
    obtain ⟨hx, hxs⟩ := hok.cons
    obtain ⟨hp1, hp2⟩ := hpre
    obtain ⟨h1, h2, h3, h3p, h4⟩ := YE.comp_spec env y n r v hx henv hp1
    set P := (y.comp env n).1 with hP
    set re := (y.comp env n).2 with hre
    have henv' : WExp.EnvOK (Function.update env t re) (t + 1) (n + P.length) (ywexec r n P)
        (Function.update v t (y.eval v)) := by
      intro u hu
      by_cases hut : u = t
      · subst hut
        simp only [Function.update_self]
        exact ⟨h2, h3⟩
      · rw [Function.update_of_ne hut, Function.update_of_ne hut]
        have hu' : u < t := by omega
        have hlt := (henv u hu').1
        refine ⟨by omega, ?_⟩
        rw [ywexec_lt _ _ _ hlt]
        exact (henv u hu').2
    obtain ⟨g1, g3, g3p, g4⟩ := yletsComp_spec xs (Function.update env t re) (t + 1)
      (n + P.length) (ywexec r n P) (Function.update v t (y.eval v)) hxs henv' hp2
    set Q := (yletsComp xs (Function.update env t re) (t + 1) (n + P.length)).1 with hQ
    have hwx : ywexec r n (P ++ Q) = ywexec (ywexec r n P) (n + P.length) Q :=
      ywexec_append _ _ _ _
    refine ⟨?_, fun u hu => ?_, ?_, ?_⟩
    · simp only [yletsComp, ← hP, ← hre, ← hQ]; exact YWWF_append h1 g1
    · simp only [yletsComp, ← hP, ← hre, ← hQ, List.length_append]
      obtain ⟨g3a, g3b⟩ := g3 u (by simp at hu; omega)
      refine ⟨by omega, ?_⟩
      rw [hwx, g3b]
      rfl
    · simp only [yletsComp, ← hP, ← hre, ← hQ]
      exact YPre_append _ _ _ _ h3p g3p
    · intro W hall
      obtain ⟨hA, hrest⟩ := hall
      obtain ⟨b1, b2⟩ := h4 W hA
      obtain ⟨c1, c2⟩ := g4 W hrest
      simp only [yletsComp, ← hP, ← hre, ← hQ, List.length_append]
      refine ⟨List.forall_mem_append.2 ⟨b1, c1⟩, fun m hm hm' => ?_⟩
      rw [hwx]
      by_cases hmP : m < n + P.length
      · rw [ywexec_lt _ _ _ hmP]; exact b2 m hm hmP
      · exact c2 m (by omega) (by omega)

/-! ### Let-programs: the count -/

/-- The registers of an entry, for the count (no value): its blocks read earlier registers and its
result register is below the end of its instructions. -/
theorem YE.comp_reg {env : ℕ → ℕ} {t n : ℕ} (henv : ∀ u < t, env u < n) (y : YE) (hy : y.VarsLt t) :
    YBRd n (y.comp env n).1 ∧ (y.comp env n).2 < n + (y.comp env n).1.length := by
  cases y with
  | x e =>
    refine ⟨fun j hj => by simp only [YE.comp, List.getElem_map]; trivial, ?_⟩
    cases e with
    | e x =>
      have h := (WExp.comp_spec env x n 0 0 hy (fun u hu => ⟨henv u hu, rfl⟩)).2.1
      have hl := WExp.comp_length env x n
      simp only [YE.comp, XE.comp, List.length_map]; omega
    | div a b => simp [YE.comp, XE.comp]
    | sqrt a => simp [YE.comp, XE.comp]
  | bc args gs os =>
    refine ⟨fun j hj => ?_, by simp [YE.comp]⟩
    simp only [YE.comp, List.length_singleton, Nat.lt_one_iff] at hj
    subst hj
    simp only [YE.comp, List.getElem_singleton, add_zero]
    intro a ha
    obtain ⟨a0, ha0, rfl⟩ := List.mem_map.1 ha
    exact henv a0.1 (hy.1 a0 ha0)

theorem yletsComp_brd : ∀ (xs : List YE) (env : ℕ → ℕ) (t n : ℕ), YLetsOK xs t →
    (∀ u < t, env u < n) →
    YBRd n (yletsComp xs env t n).1 ∧
      ∀ u < t + xs.length, (yletsComp xs env t n).2 u < n + (yletsComp xs env t n).1.length
  | [], env, t, n, _, henv => by
    refine ⟨fun j hj => by simp [yletsComp] at hj, fun u hu => ?_⟩
    simp only [yletsComp, List.length_nil, add_zero] at hu ⊢
    exact henv u hu
  | y :: xs, env, t, n, hok, henv => by
    obtain ⟨hx, hxs⟩ := hok.cons
    obtain ⟨h1, h2⟩ := YE.comp_reg henv y hx
    set P := (y.comp env n).1 with hP
    set re := (y.comp env n).2 with hre
    have henv' : ∀ u < t + 1, Function.update env t re u < n + P.length := by
      intro u hu
      by_cases hut : u = t
      · subst hut; rw [Function.update_self]; exact h2
      · rw [Function.update_of_ne hut]; have := henv u (by omega); omega
    obtain ⟨g1, g2⟩ := yletsComp_brd xs (Function.update env t re) (t + 1) (n + P.length) hxs henv'
    refine ⟨?_, fun u hu => ?_⟩
    · simp only [yletsComp, ← hP, ← hre]; exact YBRd_append h1 g1
    · simp only [yletsComp, ← hP, ← hre, List.length_append]
      have := g2 u (by simp at hu; omega)
      omega

theorem yletsComp_out {W : ℕ} : ∀ (xs : List YE) (env : ℕ → ℕ) (t n : ℕ), (∀ y ∈ xs, y.Out W) →
    YOut W (yletsComp xs env t n).1
  | [], _, _, _, _ => fun i hi => by simp [yletsComp] at hi
  | y :: xs, env, t, n, h => by
    simp only [yletsComp]
    refine List.forall_mem_append.2 ⟨?_, yletsComp_out xs _ _ _ fun z hz =>
      h z (List.mem_cons_of_mem _ hz)⟩
    have hy := h y List.mem_cons_self
    cases y with
    | x e =>
      intro i hi
      simp only [YE.comp, List.mem_map] at hi
      obtain ⟨a, -, rfl⟩ := hi
      trivial
    | bc args gs os =>
      intro i hi
      simp only [YE.comp, List.mem_singleton] at hi
      subst hi
      exact hy

theorem yicost_map_x_append (W : ℕ) : ∀ (l : List XIns) (c : Option (List (ℕ × ℕ) × List Gt))
    (Q : List YIns), ∃ c', yicost W c (l.map YIns.x ++ Q) = progCost W l + yicost W c' Q
  | [], c, Q => ⟨c, by simp [progCost]⟩
  | i :: l, c, Q => by
    obtain ⟨c', h⟩ := yicost_map_x_append W l none Q
    refine ⟨c', ?_⟩
    have e : progCost W (i :: l) = insCost W i + progCost W l := by simp [progCost]
    simp only [List.map_cons, List.cons_append, yicost, yiHead, yiNext, h, e]
    omega

/-- The let-level cache against the register-level cache: equal block arguments read variables below
`t`, whose registers the environment gives. -/
def LRel (cL cI : Option (List (ℕ × ℕ) × List Gt)) (env : ℕ → ℕ) (t : ℕ) : Prop :=
  ∀ args gs, cL = some (args, gs) →
    (∀ a ∈ args, a.1 < t) ∧ cI = some (args.map (fun a => (env a.1, a.2)), gs)

/-- **The register-level cost of a compiled let-program is at most its cost `ylcostAux`.** -/
theorem yletsComp_cost (W : ℕ) : ∀ (xs : List YE) (env : ℕ → ℕ) (t n : ℕ)
    (cL cI : Option (List (ℕ × ℕ) × List Gt)), YLetsOK xs t → LRel cL cI env t →
    yicost W cI (yletsComp xs env t n).1 ≤ ylcostAux W cL xs
  | [], _, _, _, _, _, _, _ => by simp [yletsComp, yicost]
  | .x e :: ys, env, t, n, cL, cI, hok, _ => by
    obtain ⟨-, hys⟩ := hok.cons
    obtain ⟨c', hc'⟩ := yicost_map_x_append W (e.comp env n).1 cI
      (yletsComp ys (Function.update env t (e.comp env n).2) (t + 1) (n + (e.comp env n).1.length)).1
    have ih := yletsComp_cost W ys (Function.update env t (e.comp env n).2) (t + 1)
      (n + (e.comp env n).1.length) none c' hys (fun _ _ h => by simp at h)
    have hpc := XC.progCost_xe W env e n
    simp only [yletsComp, YE.comp, List.length_map, ylcostAux]
    rw [hc']
    omega
  | .bc args gs os :: ys, env, t, n, cL, cI, hok, hrel => by
    obtain ⟨hx, hys⟩ := hok.cons
    have hargs : ∀ a ∈ args, a.1 < t := hx.1
    have hmap : (args.map fun a => (Function.update env t n a.1, a.2)) =
        args.map fun a => (env a.1, a.2) :=
      List.map_congr_left fun a ha => by
        have := hargs a ha
        rw [Function.update_of_ne (by omega)]
    have ih := yletsComp_cost W ys (Function.update env t n) (t + 1) (n + 1) (some (args, gs))
      (some (args.map (fun a => (env a.1, a.2)), gs)) hys (fun args2 gs2 h => by
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨fun a ha => by have := hargs a ha; omega, by rw [hmap]⟩)
    simp only [yletsComp, YE.comp, List.length_singleton, List.singleton_append, yicost, yiHead,
      yiNext, ylcostAux]
    by_cases hL : cL = some (args, gs)
    · obtain ⟨-, hI⟩ := hrel args gs hL
      rw [ite_eq_left hI, ite_eq_left hL]; omega
    · rw [ite_eq_right hL]; split_ifs <;> omega

/-- **The gate count of the circuit of a let-program** (stronger form of the count in
`yletCirc_of_fix`): for a let-program reading earlier variables whose blocks have at most `W` outputs,
at most `2 + ylcost W xs` gates; no fixed point, value, range, precondition or `1 ≤ W`. -/
theorem yletCirc_length_le {W nIn : ℕ} {xs : List YE} (hok : YLetsOK xs nIn)
    (hout : ∀ y ∈ xs, y.Out W) : (ywcirc W nIn (yletsProg nIn xs)).length ≤ 2 + ylcost W xs := by
  have h1 := (yletsComp_brd xs id nIn nIn hok fun u hu => hu).1
  have h2 := yletsComp_out xs id nIn nIn hout
  have h3 := ywcirc_length_le (W := W) (nIn := nIn) h1 h2
  have h4 := yletsComp_cost W xs id nIn nIn none none hok (fun _ _ h => by simp at h)
  unfold ylcost yletsProg
  omega

/-- **The circuit of a let-program with Boolean blocks holds the values of its evaluation** from any
inputs in range (stronger form of the values in `yletCirc_of_fix`; the analog of `XC.xletCirc_spec`
and `XC.xletCirc_below`). -/
theorem yletCirc_spec {W nIn : ℕ} (hW : 1 ≤ W) {xs : List YE} (hok : YLetsOK xs nIn)
    (x : ℕ → ℤ) (hin : ∀ i < nIn, InRange W (x i)) (hlets : YLetsIn W xs x nIn)
    (hpre : YLetsPre xs x nIn) :
    WF (nIn * W) (ywcirc W nIn (yletsProg nIn xs)) ∧
      ∀ u < nIn + xs.length,
        Holds (run (inBits W nIn x) (nIn * W) (ywcirc W nIn (yletsProg nIn xs)))
          (ywout W nIn (yletsProg nIn xs) (yletsReg nIn xs u)) W (yletsEval xs x nIn u) ∧
        Below (nIn * W + (ywcirc W nIn (yletsProg nIn xs)).length)
          (ywout W nIn (yletsProg nIn xs) (yletsReg nIn xs u)) := by
  have henv : WExp.EnvOK id nIn nIn x x := fun u hu => ⟨hu, rfl⟩
  obtain ⟨h1, h3, h3p, h4⟩ := yletsComp_spec xs id nIn nIn x x hok henv hpre
  obtain ⟨hb, h4'⟩ := h4 W hlets
  have hrange : ∀ m < nIn + (yletsProg nIn xs).length,
      InRange W (ywexec x nIn (yletsProg nIn xs) m) := by
    intro m hm
    by_cases hmn : m < nIn
    · rw [ywexec_lt _ _ _ hmn]; exact hin m hmn
    · exact h4' m (by omega) hm
  obtain ⟨g1, g2⟩ := ywcirc_spec hW h1 hb x hrange h3p
  refine ⟨g1, fun u hu => ?_⟩
  obtain ⟨hu1, hu2⟩ := h3 u hu
  rw [← hu2]
  exact g2 _ hu1

/-! ### Fixed points -/

theorem yletsEval_eq_self : ∀ (xs : List YE) (F : ℕ → ℤ) (t : ℕ), YIsFix xs F t →
    yletsEval xs F t = F
  | [], _, _, _ => rfl
  | x :: xs, F, t, h => by
    have h0 : F t = x.eval F := by
      have := h 0 (by simp)
      simpa only [List.getElem_cons_zero, Nat.add_zero] using this
    rw [yletsEval, show Function.update F t (x.eval F) = F by rw [← h0, Function.update_eq_self]]
    exact yletsEval_eq_self xs F (t + 1) fun j hj => by
      have := h (j + 1) (by simp; omega)
      simpa [Nat.add_assoc, Nat.add_comm 1 j] using this

theorem yletsIn_of_fix : ∀ (xs : List YE) (F : ℕ → ℤ) (t W : ℕ), YIsFix xs F t →
    (∀ (j : ℕ) (hj : j < xs.length), (xs[j]).AllIn W F) → YLetsIn W xs F t
  | [], _, _, _, _, _ => trivial
  | x :: xs, F, t, W, h, hall => by
    have h0 : F t = x.eval F := by
      have := h 0 (by simp)
      simpa only [List.getElem_cons_zero, Nat.add_zero] using this
    have hF : Function.update F t (x.eval F) = F := by rw [← h0, Function.update_eq_self]
    refine ⟨by have := hall 0 (by simp); rwa [List.getElem_cons_zero] at this, ?_⟩
    rw [hF]
    exact yletsIn_of_fix xs F (t + 1) W (fun j hj => by
      have := h (j + 1) (by simp; omega)
      simpa [Nat.add_assoc, Nat.add_comm 1 j] using this)
      (fun j hj => by
        have := hall (j + 1) (by simp; omega); rwa [List.getElem_cons_succ] at this)

theorem yletsPre_of_fix : ∀ (xs : List YE) (F : ℕ → ℤ) (t : ℕ), YIsFix xs F t →
    (∀ (j : ℕ) (hj : j < xs.length), (xs[j]).Pre F) → YLetsPre xs F t
  | [], _, _, _, _ => trivial
  | x :: xs, F, t, h, hall => by
    have h0 : F t = x.eval F := by
      have := h 0 (by simp)
      simpa only [List.getElem_cons_zero, Nat.add_zero] using this
    have hF : Function.update F t (x.eval F) = F := by rw [← h0, Function.update_eq_self]
    refine ⟨by have := hall 0 (by simp); rwa [List.getElem_cons_zero] at this, ?_⟩
    rw [hF]
    exact yletsPre_of_fix xs F (t + 1) (fun j hj => by
      have := h (j + 1) (by simp; omega)
      simpa [Nat.add_assoc, Nat.add_comm 1 j] using this)
      (fun j hj => by
        have := hall (j + 1) (by simp; omega); rwa [List.getElem_cons_succ] at this)

/-! ### Cost lemmas -/

/-- A cache only lowers the cost. -/
theorem ylcostAux_le_none (W : ℕ) (c : Option (List (ℕ × ℕ) × List Gt)) :
    ∀ l : List YE, ylcostAux W c l ≤ ylcostAux W none l
  | [] => le_rfl
  | .x _ :: _ => by simp only [ylcostAux]; exact le_rfl
  | .bc args gs _ :: ys => by
    simp only [ylcostAux]
    have h0 : ¬ ((none : Option (List (ℕ × ℕ) × List Gt)) = some (args, gs)) := by simp
    rw [ite_eq_right h0]
    split_ifs <;> omega

/-- **Subadditivity from any cache state** (stronger form of `ylcost_append`). -/
theorem ylcostAux_append (W : ℕ) : ∀ (c : Option (List (ℕ × ℕ) × List Gt)) (a b : List YE),
    ylcostAux W c (a ++ b) ≤ ylcostAux W c a + ylcostAux W none b
  | c, [], b => by simpa [ylcostAux] using ylcostAux_le_none W c b
  | c, .x e :: a, b => by
    have := ylcostAux_append W none a b
    simp only [List.cons_append, ylcostAux]
    omega
  | c, .bc args gs os :: a, b => by
    have := ylcostAux_append W (some (args, gs)) a b
    simp only [List.cons_append, ylcostAux]
    omega

/--  Word entries cost the per-entry bound, from any cache state. -/
theorem ylcostAux_map_x (W : ℕ) : ∀ (c : Option (List (ℕ × ℕ) × List Gt)) (xs : List XE),
    ylcostAux W c (xs.map YE.x) =
      30 * W ^ 2 * xletsMul xs + 32 * W * xletsSize xs + 2 * xletsMul xs
  | _, [] => by simp [ylcostAux, xletsMul, xletsSize]
  | _, e :: xs => by
    have := ylcostAux_map_x W none xs
    simp only [List.map_cons, ylcostAux, this, xletsMul, xletsSize, List.sum_cons]
    ring

/-!  ### Target theorems -/

/--
 **The compiler with Boolean blocks is correct**, the analog of
`XC.xletCirc_of_fix` and `XC.xletCirc_below`: for a let-program reading earlier variables, a fixed point
`F` with inputs in range and entries within the word bounds, every variable's word holds its value, below
the last wire, and the circuit has at most `2 + ylcost W xs` gates. Proof: the instruction lemma for a
block (`relocS_WF`, the argument wires hold the bits `bitZ` by `SLC.bit_emod` (`Refined/Compose.lean:186`), the padding is the zero
wire, `numW_run`), the cache invariant (the cached gates still hold the block's virtual wires: later gates
write later wires, `run_lt`), then `xcomp_spec`'s induction with the cache; the let level as
`xletsComp_spec` (equal block arguments at the let level give equal argument wires, `YE.VarsLt`).
-/
theorem yletCirc_of_fix {W nIn : ℕ} (hW : 1 ≤ W) {xs : List YE} (hok : YLetsOK xs nIn)
    {F x : ℕ → ℤ} (hx : ∀ u < nIn, x u = F u) (hin : ∀ u < nIn, InRange W (F u))
    (hfix : YIsFix xs F nIn) (hall : ∀ y ∈ xs, y.AllIn W F ∧ y.Pre F) :
    WF (nIn * W) (ywcirc W nIn (yletsProg nIn xs)) ∧
      (∀ u < nIn + xs.length,
        Holds (run (inBits W nIn x) (nIn * W) (ywcirc W nIn (yletsProg nIn xs)))
          (ywout W nIn (yletsProg nIn xs) (yletsReg nIn xs u)) W (F u) ∧
        Below (nIn * W + (ywcirc W nIn (yletsProg nIn xs)).length)
          (ywout W nIn (yletsProg nIn xs) (yletsReg nIn xs u))) ∧
      (ywcirc W nIn (yletsProg nIn xs)).length ≤ 2 + ylcost W xs := by
  have hall' : ∀ (j : ℕ) (hj : j < xs.length), (xs[j]).AllIn W F ∧ (xs[j]).Pre F :=
    List.forall_mem_iff_getElem.1 hall
  have hlets := yletsIn_of_fix _ _ _ W hfix (fun j hj => (hall' j hj).1)
  have hpre := yletsPre_of_fix _ _ _ hfix (fun j hj => (hall' j hj).2)
  obtain ⟨c1, c2⟩ := yletCirc_spec hW hok F hin hlets hpre
  have hbits : inBits W nIn F = inBits W nIn x := inBits_agree fun u hu => (hx u hu).symm
  have heval := yletsEval_eq_self _ _ _ hfix
  have hout : ∀ y ∈ xs, y.Out W := fun y hy => by
    have hA := (hall y hy).1
    cases y with
    | x e => trivial
    | bc args gs os => exact le_of_lt hA.2
  refine ⟨c1, fun u hu => ?_, yletCirc_length_le hok hout⟩
  have := c2 u hu
  rwa [heval, hbits] at this

/--  The cost is subadditive (a block at the start of `b` may lose its sharing). -/
theorem ylcost_append (W : ℕ) (a b : List YE) : ylcost W (a ++ b) ≤ ylcost W a + ylcost W b := by
  exact ylcostAux_append W none a b

/--
 Word entries cost the per-entry bound (`progCost_xe`: `30 W²` per product,
`32 W` per node, `2` per product; at `W ≥ 1` at most `32 W²` per product and `32 W` per node).
-/
theorem ylcost_map_x (W : ℕ) (xs : List XE) :
    ylcost W (xs.map YE.x) = 30 * W ^ 2 * xletsMul xs + 32 * W * xletsSize xs + 2 * xletsMul xs := by
  exact ylcostAux_map_x W none xs

end YC

end Refined

end LinearQuerySynthesis

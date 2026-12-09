import LinearQuerySynthesis.Consistency.Generation.Camp.W1k.Below
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.Statements
import LinearQuerySynthesis.Consistency.Generation.Camp.W1k.A1Skel

set_option autoImplicit false

/-!
# Syntactic facts of let-programs with Boolean blocks (`YC`), for a `TStageY` in the machine

The `YC` analogues of the syntactic lemmas (`Fold.lean`, `Kit.lean`, `Below.lean`), with no semantic
hypothesis (`XE_comp_wwf` is used for the word entries):

* `yletsComp_wwf`: a compiled let-list with blocks reads only earlier registers (`YWWF`);
* `yletsComp_reg_lt`: the variable map stays in the compiled registers;
* `yletsComp_env_out`: compiling changes the variable map only at the new variables;
* `ycomp_snd_lt`, `ycomp_below`: every register word of `ycomp` lies below the final gate counter, with the
 sharing cache (a cached block was emitted below the counter: `CacheOK`), once every word has `W` wires;
* `yrows_below`: the rows of a stage compiled from its input rows lie below its final counter.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W11q

open Exec Gen SLC Refined Refined.XC RandomSubcubic Refined.YC

/-- Every instruction reads only earlier registers (`XWWF` for `YIns`). -/
def YWWF (n : ℕ) (prog : List YIns) : Prop :=
  ∀ (j : ℕ) (hj : j < prog.length), (prog[j]).Reads (n + j)

theorem YWWF_append {n : ℕ} {p q : List YIns} (h1 : YWWF n p) (h2 : YWWF (n + p.length) q) :
    YWWF n (p ++ q) := by
  intro j hj
  by_cases hj1 : j < p.length
  · rw [List.getElem_append_left hj1]; exact h1 j hj1
  · rw [List.getElem_append_right (by omega)]
    have := h2 (j - p.length) (by simp at hj; omega)
    rwa [show n + p.length + (j - p.length) = n + j by omega] at this

theorem YLetsOK.cons {y : YE} {ys : List YE} {t : ℕ} (h : YLetsOK (y :: ys) t) :
    y.VarsLt t ∧ YLetsOK ys (t + 1) := by
  refine ⟨?_, fun j hj => ?_⟩
  · have := h 0 (by simp)
    simp only [List.getElem_cons_zero, add_zero] at this
    exact this
  have := h (j + 1) (by simp; omega)
  simpa [Nat.add_assoc, Nat.add_comm 1 j] using this

/-- **An entry's compiled instructions read only registers below `n`**, and its register is a new one or
an earlier one. -/
theorem YE_comp_wwf (env : ℕ → ℕ) {t : ℕ} (y : YE) (n : ℕ) (hy : y.VarsLt t)
    (henv : ∀ u < t, env u < n) : YWWF n (y.comp env n).1 ∧ (y.comp env n).2 < n + (y.comp env n).1.length := by
  cases y with
  | x e =>
    obtain ⟨h1, h2⟩ := W1k.XE_comp_wwf env e n hy henv
    refine ⟨fun j hj => ?_, ?_⟩
    · simp only [YE.comp, List.length_map] at hj
      simp only [YE.comp, List.getElem_map]
      exact h1 j hj
    · simp only [YE.comp, List.length_map, XE.comp_length]
      exact h2
  | bc args gs os =>
    obtain ⟨ha, hwf, hos⟩ := hy
    refine ⟨fun j hj => ?_, ?_⟩
    · simp only [YE.comp, List.length_singleton] at hj
      obtain rfl : j = 0 := by omega
      simp only [YE.comp, List.getElem_singleton, add_zero]
      refine ⟨fun a ha' => ?_, ?_, fun o ho => ?_⟩
      · simp only [List.mem_map] at ha'
        obtain ⟨b, hb, rfl⟩ := ha'
        exact henv _ (ha b hb)
      · simpa using hwf
      · simpa using hos o ho
    · simp [YE.comp]

/-- **A compiled let-list with blocks reads only earlier registers.** -/
theorem yletsComp_wwf : ∀ (ys : List YE) (env : ℕ → ℕ) (t n : ℕ), YLetsOK ys t → (∀ u < t, env u < n) →
    YWWF n (yletsComp ys env t n).1
  | [], _, _, _, _, _ => fun j hj => by simp [yletsComp] at hj
  | y :: ys, env, t, n, hok, henv => by
    obtain ⟨hy, hys⟩ := YLetsOK.cons hok
    obtain ⟨h1, h2⟩ := YE_comp_wwf env y n hy henv
    have henv' : ∀ u < t + 1, Function.update env t (y.comp env n).2 u < n + (y.comp env n).1.length := by
      intro u hu
      by_cases h : u = t
      · subst h; rw [Function.update_self]; exact h2
      · rw [Function.update_of_ne h]; have := henv u (by omega); omega
    have ih := yletsComp_wwf ys (Function.update env t (y.comp env n).2) (t + 1)
      (n + (y.comp env n).1.length) hys henv'
    exact YWWF_append h1 ih

/-- **The variable map stays in the compiled registers.** -/
theorem yletsComp_reg_lt : ∀ (ys : List YE) (env : ℕ → ℕ) (t n : ℕ), YLetsOK ys t →
    (∀ u < t, env u < n) →
    ∀ u < t + ys.length, (yletsComp ys env t n).2 u < n + (yletsComp ys env t n).1.length
  | [], env, t, n, _, henv, u, hu => by simpa [yletsComp] using henv u (by simpa using hu)
  | y :: ys, env, t, n, hok, henv, u, hu => by
    obtain ⟨hy, hys⟩ := YLetsOK.cons hok
    have hreg := (YE_comp_wwf env y n hy henv).2
    have henv' : ∀ v < t + 1, Function.update env t (y.comp env n).2 v < n + (y.comp env n).1.length := by
      intro v hv
      rcases Nat.lt_or_ge v t with h | h
      · rw [Function.update_of_ne (by omega)]; have := henv v h; omega
      · obtain rfl : v = t := by omega
        rw [Function.update_self]; exact hreg
    have ih := yletsComp_reg_lt ys _ (t + 1) _ hys henv' u (by simp at hu; omega)
    simp only [yletsComp, List.length_append]
    omega

/-- **Compiling a let-list with blocks changes the variable map only at its new variables.** -/
theorem yletsComp_env_out : ∀ (ys : List YE) (env : ℕ → ℕ) (t n u : ℕ), (u < t ∨ t + ys.length ≤ u) →
    (yletsComp ys env t n).2 u = env u
  | [], _, _, _, _, _ => rfl
  | y :: ys, env, t, n, u, hu => by
    simp only [List.length_cons] at hu
    show (yletsComp ys (Function.update env t (y.comp env n).2) (t + 1) (n + (y.comp env n).1.length)).2 u =
      env u
    rw [yletsComp_env_out ys _ (t + 1) _ u (by omega), Function.update_of_ne (by omega)]

/-! ### The words of `ycomp` lie below the gate counter -/

/-- The later instructions leave the earlier registers' words alone. -/
theorem ycomp_snd_lt (W z0 z1 : ℕ) : ∀ (prog : List YIns) (k : ℕ) (R : ℕ → List ℕ) (n : ℕ) (c : Cache)
    (m : ℕ), m < n → (ycomp W z0 z1 k R n c prog).2 m = R m
  | [], _, _, _, _, _, _ => rfl
  | ins :: is, k, R, n, c, m, hm => by
    show (ycomp W z0 z1 (k + (ycompIns W z0 z1 k R c ins).1.length)
      (Function.update R n (ycompIns W z0 z1 k R c ins).2.1) (n + 1) (ycompIns W z0 z1 k R c ins).2.2 is).2 m = R m
    rw [ycomp_snd_lt W z0 z1 is _ _ (n + 1) _ m (by omega), Function.update_of_ne (by omega)]

/-- **The cache holds a block emitted below the counter `k`.** -/
def CacheOK (k : ℕ) (c : Cache) : Prop := ∀ aw gs b, c = some (aw, gs, b) → b + gs.length ≤ k

theorem getD_below {k z0 : ℕ} {l : List ℕ} (hl : Below k l) (hz0 : z0 < k) (i : ℕ) : l.getD i z0 < k := by
  rw [List.getD_eq_getElem?_getD]
  cases h : l[i]? with
  | none => simpa using hz0
  | some x =>
    simp only [Option.getD_some]
    exact hl x (List.mem_of_getElem? h)

/-- **A block's output word, relocated at a base `b` whose gates lie below `k'`, lies below `k'`.** -/
theorem bcAt_below {W z0 k k' b : ℕ} {aw : List ℕ} {gs : List Gt} {os : List ℕ} (hz0 : z0 < k)
    (haw : Below k aw) (hos : ∀ o ∈ os, o < aw.length + gs.length) (hb : b + gs.length ≤ k') (hk : k ≤ k') :
    Below k' (bcAt W z0 b aw gs os).2 := by
  intro x hx
  simp only [bcAt, List.mem_append, List.mem_map, List.mem_replicate] at hx
  rcases hx with ⟨o, ho, rfl⟩ | ⟨_, rfl⟩
  · have := hos o ho
    unfold relocS
    split_ifs with h
    · exact lt_of_lt_of_le (getD_below haw hz0 o) hk
    · omega
  · omega


theorem bcAt_fst_length (W z0 b : ℕ) (aw : List ℕ) (gs : List Gt) (os : List ℕ) :
    (bcAt W z0 b aw gs os).1.length = gs.length := by
  simp [bcAt]

/-- **One instruction**: its word lies below the new counter and the cache stays below it. -/
theorem ycompIns_below {W z0 z1 k n : ℕ} {R : ℕ → List ℕ} {c : Cache} (hW : 1 ≤ W) (hz0 : z0 < k)
    (hz1 : z1 < k) (hRl : ∀ i, (R i).length = W) (hRb : ∀ i < n, Below k (R i)) (hc : CacheOK k c)
    {ins : YIns} (hins : ins.Reads n) :
    Below (k + (ycompIns W z0 z1 k R c ins).1.length) (ycompIns W z0 z1 k R c ins).2.1 ∧
      CacheOK (k + (ycompIns W z0 z1 k R c ins).1.length) (ycompIns W z0 z1 k R c ins).2.2 := by
  cases ins with
  | x ins =>
    refine ⟨W1k.xcompIns_below hW hz0 hz1 hRl hRb hins, ?_⟩
    intro aw gs b h
    simp [ycompIns] at h
  | bc args gs os =>
    obtain ⟨ha, -, hos⟩ := hins
    have haw : Below k (args.map fun a => (R a.1).getD a.2 z0) := by
      intro x hx
      simp only [List.mem_map] at hx
      obtain ⟨a, ha', rfl⟩ := hx
      exact getD_below (hRb a.1 (ha a ha')) hz0 a.2
    have hos' : ∀ o ∈ os, o < (args.map fun a => (R a.1).getD a.2 z0).length + gs.length := by
      intro o ho; simpa using hos o ho
    have miss : Below (k + (bcAt W z0 k (args.map fun a => (R a.1).getD a.2 z0) gs os).1.length)
          (bcAt W z0 k (args.map fun a => (R a.1).getD a.2 z0) gs os).2 ∧
        CacheOK (k + (bcAt W z0 k (args.map fun a => (R a.1).getD a.2 z0) gs os).1.length)
          (some ((args.map fun a => (R a.1).getD a.2 z0), gs, k)) := by
      rw [bcAt_fst_length]
      refine ⟨bcAt_below hz0 haw hos' le_rfl (by omega), fun aw' gs' b h => ?_⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl, rfl⟩ := h
      omega
    rcases c with _ | ⟨aw', gs', b⟩
    · exact miss
    · by_cases h : aw' = (args.map fun a => (R a.1).getD a.2 z0) ∧ gs' = gs
      · obtain ⟨rfl, rfl⟩ := h
        simp only [ycompIns, and_self, ↓reduceIte, List.length_nil, add_zero]
        exact ⟨bcAt_below hz0 haw hos' (hc _ _ _ rfl) le_rfl, hc⟩
      · simp only [ycompIns, h, ↓reduceIte]
        exact miss

/-- **Every register word of a compiled program lies below the final gate counter**, once every word of
the final table has `W` wires (the cache: blocks emitted below the counter). -/
theorem ycomp_below {W z0 z1 : ℕ} (hW : 1 ≤ W) : ∀ (prog : List YIns) (k : ℕ) (R : ℕ → List ℕ) (n : ℕ)
    (c : Cache), YWWF n prog → z0 < k → z1 < k → (∀ i, (R i).length = W) → (∀ i < n, Below k (R i)) →
    CacheOK k c → (∀ m < n + prog.length, ((ycomp W z0 z1 k R n c prog).2 m).length = W) →
    ∀ m < n + prog.length, Below (k + (ycomp W z0 z1 k R n c prog).1.length) ((ycomp W z0 z1 k R n c prog).2 m)
  | [], k, R, n, _, _, _, _, _, hRb, _, _, m, hm => by
    simp only [List.length_nil, add_zero] at hm
    simpa [ycomp] using hRb m hm
  | ins :: is, k, R, n, c, hwf, hz0, hz1, hRl, hRb, hc, hfin, m, hm => by
    have hins : ins.Reads n := by have := hwf 0 (by simp); simpa using this
    have hwf' : YWWF (n + 1) is := fun j hj => by
      have := hwf (j + 1) (by simp; omega)
      simpa [Nat.add_assoc, Nat.add_comm 1 j] using this
    obtain ⟨h1, hc1⟩ := ycompIns_below hW hz0 hz1 hRl hRb hc hins
    have eq2 : ∀ m', (ycomp W z0 z1 k R n c (ins :: is)).2 m' =
        (ycomp W z0 z1 (k + (ycompIns W z0 z1 k R c ins).1.length)
          (Function.update R n (ycompIns W z0 z1 k R c ins).2.1) (n + 1) (ycompIns W z0 z1 k R c ins).2.2 is).2 m' :=
      fun _ => rfl
    have hlen : ((ycompIns W z0 z1 k R c ins).2.1).length = W := by
      have := hfin n (by simp)
      rw [eq2, ycomp_snd_lt W z0 z1 is _ _ (n + 1) _ n (by omega), Function.update_self] at this
      exact this
    have hRl' : ∀ i, (Function.update R n (ycompIns W z0 z1 k R c ins).2.1 i).length = W := by
      intro i
      by_cases h : i = n
      · subst h; rw [Function.update_self, hlen]
      · rw [Function.update_of_ne h, hRl]
    have hRb' : ∀ i < n + 1, Below (k + (ycompIns W z0 z1 k R c ins).1.length)
        (Function.update R n (ycompIns W z0 z1 k R c ins).2.1 i) := by
      intro i hi
      by_cases h : i = n
      · subst h; rw [Function.update_self]; exact h1
      · rw [Function.update_of_ne h]; exact (hRb i (by omega)).mono (by omega)
    have hfin' : ∀ m' < n + 1 + is.length, ((ycomp W z0 z1 (k + (ycompIns W z0 z1 k R c ins).1.length)
        (Function.update R n (ycompIns W z0 z1 k R c ins).2.1) (n + 1) (ycompIns W z0 z1 k R c ins).2.2 is).2 m').length
          = W := fun m' hm' => by
      rw [← eq2]; exact hfin m' (by simp; omega)
    have ih := ycomp_below hW is (k + (ycompIns W z0 z1 k R c ins).1.length)
      (Function.update R n (ycompIns W z0 z1 k R c ins).2.1) (n + 1) (ycompIns W z0 z1 k R c ins).2.2 hwf'
      (by omega) (by omega) hRl' hRb' hc1 hfin' m (by simp only [List.length_cons] at hm; omega)
    show Below (k + ((ycompIns W z0 z1 k R c ins).1 ++ (ycomp W z0 z1 (k + (ycompIns W z0 z1 k R c ins).1.length)
          (Function.update R n (ycompIns W z0 z1 k R c ins).2.1) (n + 1) (ycompIns W z0 z1 k R c ins).2.2 is).1).length) _
    rw [List.length_append, ← Nat.add_assoc]
    exact ih

/-- **The rows of a stage with blocks compiled from its input rows lie below its final gate counter**,
once every row has `W` wires. -/
theorem yrows_below {W nIn : ℕ} (hW : 1 ≤ W) {ys : List YE} (hok : YLetsOK ys nIn)
    (hfin : ∀ m < nIn + (yletsProg nIn ys).length,
      ((ycomp W (nIn * W) (nIn * W + 1) (nIn * W + 2) (inWords W) nIn none (yletsProg nIn ys)).2 m).length = W) :
    ∀ m < nIn + (yletsProg nIn ys).length,
      ∀ x ∈ (ycomp W (nIn * W) (nIn * W + 1) (nIn * W + 2) (inWords W) nIn none (yletsProg nIn ys)).2 m,
        x < nIn * W + 2 + (ycomp W (nIn * W) (nIn * W + 1) (nIn * W + 2) (inWords W) nIn none
          (yletsProg nIn ys)).1.length := by
  intro m hm x hx
  have hwf := yletsComp_wwf ys id nIn nIn hok (fun u hu => hu)
  have hRl : ∀ i, (inWords W i).length = W := fun i => by simp [inWords]
  exact ycomp_below hW _ (nIn * W + 2) (inWords W) nIn none hwf (by omega) (by omega) hRl
    (fun i hi y hy => W1k.inWords_lt i hi y hy) (fun _ _ _ h => by simp at h) hfin m hm x hx

end W11q

end IBC

end LinearQuerySynthesis

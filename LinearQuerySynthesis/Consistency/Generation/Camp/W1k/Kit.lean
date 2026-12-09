import LinearQuerySynthesis.Consistency.Generation.Camp.W1k.Fill
import LinearQuerySynthesis.Consistency.Generation.Camp.W1k.PhCut

set_option autoImplicit false

/-! Supporting definitions and lemmas (`Triple.seqP`, `Triple.weaken`, `Triple.ofSim`, `iter_sum`, `rep_sum`, `Triple.iteR`, ...). -/

namespace LinearQuerySynthesis

namespace IBC

namespace W1k

open Exec Gen SLC Refined Refined.XC RandomSubcubic

/-! ### Triples -/

/-- **Sequencing with the first state as a ghost.** -/
theorem Triple.seqP {pre : St → Prop} {P Q : Prog} {post₁ post : St → St → Prop}
    {post₂ : St → St → St → Prop} {T₁ T₂ : ℕ} (h₁ : Triple pre P post₁ T₁)
    (h₂ : ∀ s, pre s → Triple (post₁ s) Q (post₂ s) T₂)
    (hp : ∀ s s' s'', pre s → post₁ s s' → post₂ s s' s'' → post s s'') :
    Triple pre (.seq P Q) post (T₁ + T₂) := by
  intro s hs
  obtain ⟨a1, a2⟩ := h₁ s hs
  obtain ⟨b1, b2⟩ := h₂ s hs _ a1
  exact ⟨hp s _ _ hs a1 b1, by rw [run_seq_cost]; omega⟩

theorem Triple.weaken {pre pre' : St → Prop} {P : Prog} {post post' : St → St → Prop} {T T' : ℕ}
    (h : Triple pre P post T) (hpre : ∀ s, pre' s → pre s) (hpost : ∀ s s', pre' s → post s s' → post' s s')
    (hT : T ≤ T') : Triple pre' P post' T' := fun s hs =>
  ⟨hpost s _ hs (h s (hpre s hs)).1, (h s (hpre s hs)).2.trans hT⟩

/-- A simulation is a triple at the counted cost plus the traffic. -/
theorem Triple.ofSim {α : Type} {pre : St → Prop} {P : Prog} {c : Cnt α} {post : α → St → St → Prop}
    {X : St → ℕ} {T : ℕ} (h : Sim pre P c post X) (hX : ∀ s, pre s → c.cost + X s ≤ T) :
    Triple pre P (post c.val) T := fun s hs => ⟨(h s hs).1, (h s hs).2.trans (hX s hs)⟩

/-- **The loop with a bound per iteration**: `m` iterations from `I m` to `I 0`. -/
theorem iter_sum (f : St → Cnt St) (c : ℕ) (I : ℕ → St → Prop) (B : ℕ → ℕ)
    (hstep : ∀ m s, I (m + 1) s → I m (f s).val ∧ (f s).cost ≤ B m) :
    ∀ (m : ℕ) (s : St), I m s →
      I 0 (iter f c m s).val ∧ (iter f c m s).cost ≤ ∑ i ∈ Finset.range m, (c + B i)
  | 0, s, h => ⟨h, by simp [iter]⟩
  | m + 1, s, h => by
    obtain ⟨h1, h2⟩ := hstep m s h
    obtain ⟨i1, i2⟩ := iter_sum f c I B hstep m _ h1
    refine ⟨i1, ?_⟩
    rw [iter_succ_cost, Finset.sum_range_succ]
    omega

/-- **The repetition with a bound per iteration**: iteration `i` (counting down) costs `B i`. -/
theorem rep_sum {x : ℕ} {body : Prog} {I : ℕ → St → Prop} {B : ℕ → ℕ} {m : ℕ}
    (hstep : ∀ i s, i < m → I (i + 1) s → I i (body.run s).val ∧ (body.run s).cost ≤ B i) :
    Triple (fun s => I m s ∧ s.reg x = m) (.rep (.reg x) body) (fun _ s' => I 0 s')
      (acc x m + 1 + ∑ i ∈ Finset.range m, (cN m 1 + B i)) := by
  rintro s ⟨hI, hx⟩
  have hv : (Arg.reg x).val s = m := hx
  have hm : ((Arg.reg x).val s).toNat = m := by rw [hv]; simp
  have h := iter_sum body.run (cN m 1) (fun i t => i ≤ m ∧ I i t) B
    (fun i t ⟨hi, ht⟩ => by
      obtain ⟨a, b⟩ := hstep i t (by omega) ht
      exact ⟨⟨by omega, a⟩, b⟩) m s ⟨le_rfl, hI⟩
  refine ⟨?_, ?_⟩
  · rw [run_rep_val, hm]; exact h.1.2
  · rw [run_rep_cost, hm]
    have hc : (Arg.reg x).cost s = acc x m := by simp only [Arg.cost, hx]
    rw [hc]
    have := h.2
    omega

/-- **The branch on a register.** -/
theorem Triple.iteR {pre : St → Prop} {x : ℕ} {P Q : Prog} {post : St → St → Prop} {T₁ T₂ Tx : ℕ}
    (h₁ : Triple (fun s => pre s ∧ s.reg x ≠ 0) P post T₁) (h₂ : Triple (fun s => pre s ∧ s.reg x = 0) Q post T₂)
    (hx : ∀ s, pre s → acc x (s.reg x) ≤ Tx) :
    Triple pre (.ite (.reg x) P Q) post (Tx + 1 + max T₁ T₂) := by
  intro s hs
  have hc : (Arg.reg x).cost s = acc x (s.reg x) := rfl
  by_cases h : s.reg x ≠ 0
  · have hv : (Arg.reg x).val s ≠ 0 := h
    obtain ⟨a, b⟩ := h₁ s ⟨hs, h⟩
    rw [run_ite_pos _ _ _ _ hv]
    exact ⟨a, by have := hx s hs; simp only [hc]; omega⟩
  · have hv : ¬ (Arg.reg x).val s ≠ 0 := h
    obtain ⟨a, b⟩ := h₂ s ⟨hs, not_not.1 h⟩
    rw [run_ite_neg _ _ _ _ hv]
    exact ⟨a, by have := hx s hs; simp only [hc]; omega⟩

/-! ### The variable map outside the new variables -/

/-- **Compiling a let-list changes the variable map only at its new variables.** -/
theorem xletsComp_env_out : ∀ (xs : List XE) (env : ℕ → ℕ) (t n u : ℕ), (u < t ∨ t + xs.length ≤ u) →
    (xletsComp xs env t n).2 u = env u
  | [], _, _, _, _, _ => rfl
  | x :: xs, env, t, n, u, hu => by
    simp only [List.length_cons] at hu
    show (xletsComp xs (Function.update env t (x.comp env n).2) (t + 1) (n + (x.comp env n).1.length)).2 u =
      env u
    rw [xletsComp_env_out xs _ (t + 1) _ u (by omega), Function.update_of_ne (by omega)]

/-- **After a list of steps from the identity map at `t₀`, the map is the identity outside `[t₀, t)`.** -/
theorem foldS_vm_out (W z0 z1 : ℕ) (l : List Step) (k : ℕ) (R : ℕ → List ℕ) (t nv u : ℕ)
    (hu : u < t ∨ t + (runSteps l).length ≤ u) :
    (foldS W z0 z1 l (k, R, id, t, nv)).2.2.2.1 u = u := by
  rw [foldS_eq]
  exact xletsComp_env_out _ id t nv u hu

/-! ### The compile state in the machine -/

/-- **The compile state `σ = (k, R, vm, t, nv)` at base `b`**: counter, width, constants, `2^W`, `t`,
`nv` in registers `b, …, b + 6`, the rows in array `1`, the map in array `2` by differences. -/
def Enc (b W z0 z1 : ℕ) (σ : CSt) (s : St) : Prop :=
  s.reg b = σ.1 ∧ s.reg (b + 1) = W ∧ s.reg (b + 2) = z0 ∧ s.reg (b + 3) = z1 ∧ s.reg (b + 4) = 2 ^ W ∧
    s.reg (b + 5) = σ.2.2.2.1 ∧ s.reg (b + 6) = σ.2.2.2.2 ∧ Rows s W σ.2.2.2.2 σ.2.1 ∧
    ∀ i, s.arr 2 i = (σ.2.2.1 i : ℤ) - i

/--  The clause of the target `F1bStmtT'` for the template `q` with constant `K`. -/
def F1bFor (P : ℕ → ℕ → RT.XP → ℕ → ℕ → Prog) (q : RT.XP) (K : ℕ) : Prop :=
    ∀ (g T : ℕ) (b a : ℕ), 64 ≤ b → g + 2 + 2 * T ≤ a → 3 ≤ g →
    ∀ (Z v sh W z0 z1 k t nv : ℕ) (E : Env) (R : ℕ → List ℕ) (vm : ℕ → ℕ),
      1 ≤ W → W < Z → b + a < 2 ^ Z → sh < 2 ^ Z → RT.XP.Lt E Z [] q →
      E.TabOK → XLetsOK ((q.eval E []).map (XE.shift sh)) t → (∀ u < t, vm u < nv) →
      t + (q.eval E []).length < 2 ^ Z →
      z0 < k → z1 < k → (∀ l < nv, ∀ x ∈ R l, x < k) →
      k + ((stepC E sh q W z0 z1 (2 ^ W) k R vm t nv).val.1.1.length +
        (nv + (stepC E sh q W z0 z1 (2 ^ W) k R vm t nv).val.2.1.length + 2) * (W + 1)) < 2 ^ Z →
      ∀ (e : Bool) (kr B : ℕ) (tab : ℕ → ℕ),
        Sim (fun s => ECtx Z s v kr B tab e ∧ EnvAt s g T E ∧ s.reg b = k ∧ s.reg (b + 1) = W ∧
            s.reg (b + 2) = z0 ∧ s.reg (b + 3) = z1 ∧ s.reg (b + 4) = 2 ^ W ∧ s.reg (b + 5) = t ∧
            s.reg (b + 6) = nv ∧ s.reg (b + 7) = sh ∧ Rows s W nv R ∧
            ∀ i, s.arr 2 i = (vm i : ℤ) - i)
          (P g T q b a) (stepC E sh q W z0 z1 (2 ^ W) k R vm t nv)
          (fun r s s' => s'.out = s.out ++ tapeOf e v kr B tab r.1.1 ∧
            s'.reg b = k + r.1.1.length ∧ s'.reg (b + 5) = t + (q.eval E []).length ∧
            s'.reg (b + 6) = nv + r.2.1.length ∧ Rows s' W (nv + r.2.1.length) r.1.2 ∧
            (∀ i, s'.arr 2 i = (r.2.2 i : ℤ) - i) ∧ (∀ j < b, s'.reg j = s.reg j) ∧
            (∀ A < a, A ≠ 1 → A ≠ 2 → s'.arr A = s.arr A) ∧
            (∀ x, (x < nv * W ∨ (nv + r.2.1.length) * W ≤ x) → s'.arr 1 x = s.arr 1 x) ∧
            s'.reg (b + 1) = W ∧ s'.reg (b + 2) = z0 ∧ s'.reg (b + 3) = z1 ∧ s'.reg (b + 4) = 2 ^ W ∧
            s'.reg (b + 7) = sh)
          (fun _ => K * (RT.XP.ob E [] q + (stepC E sh q W z0 z1 (2 ^ W) k R vm t nv).val.1.1.length +
            ((stepC E sh q W z0 z1 (2 ^ W) k R vm t nv).val.2.1.length + 1) * (W + 1)) * (v + cB Z))

theorem F1bStmtT'_iff : F1bW1l.F1bStmtT' ↔ ∃ P : ℕ → ℕ → RT.XP → ℕ → ℕ → Prog, ∀ q, ∃ K, F1bFor P q K :=
  Iff.rfl

/-- The gates of one step and the state it leaves. -/
theorem foldS_one (W z0 z1 : ℕ) (st : Step) (σ : CSt) :
    foldS W z0 z1 [st] σ =
      ((cmpX W z0 z1 st.xs σ.1 σ.2.1 σ.2.2.1 σ.2.2.2.1 σ.2.2.2.2).1.1,
        (σ.1 + (cmpX W z0 z1 st.xs σ.1 σ.2.1 σ.2.2.1 σ.2.2.2.1 σ.2.2.2.2).1.1.length,
          (cmpX W z0 z1 st.xs σ.1 σ.2.1 σ.2.2.1 σ.2.2.2.1 σ.2.2.2.2).1.2,
          (cmpX W z0 z1 st.xs σ.1 σ.2.1 σ.2.2.1 σ.2.2.2.1 σ.2.2.2.2).2.2, σ.2.2.2.1 + st.xs.length,
          σ.2.2.2.2 + (cmpX W z0 z1 st.xs σ.1 σ.2.1 σ.2.2.1 σ.2.2.2.1 σ.2.2.2.2).2.1.length)) := by
  obtain ⟨k, R, vm, t, nv⟩ := σ
  simp only [foldS, List.append_nil]

/--
 **One step of `foldS` in the machine** (`F1bStmtT'` on `Enc`): the state of `foldS [(q, E, sh)]`,
its gates on the tape, registers below `b`, register `b + 7` and the arrays below `a` other than `1`, `2`
kept.
-/
theorem step_triple {P : ℕ → ℕ → RT.XP → ℕ → ℕ → Prog} {q : RT.XP} {K : ℕ} (hq : F1bFor P q K)
    {g T b a Z v sh W z0 z1 : ℕ} {E : Env} {σ : CSt} (hb : 64 ≤ b) (ha : g + 2 + 2 * T ≤ a) (hg : 3 ≤ g)
    (hW : 1 ≤ W) (hWZ : W < Z) (hbaZ : b + a < 2 ^ Z) (hsh : sh < 2 ^ Z) (hLt : RT.XP.Lt E Z [] q)
    (hTab : E.TabOK) (hok : XLetsOK ((q.eval E []).map (XE.shift sh)) σ.2.2.2.1)
    (hvm : ∀ u < σ.2.2.2.1, σ.2.2.1 u < σ.2.2.2.2) (ht : σ.2.2.2.1 + (q.eval E []).length < 2 ^ Z)
    (hz0 : z0 < σ.1) (hz1 : z1 < σ.1) (hR : ∀ l < σ.2.2.2.2, ∀ x ∈ σ.2.1 l, x < σ.1)
    (hk : σ.1 + ((stepC E sh q W z0 z1 (2 ^ W) σ.1 σ.2.1 σ.2.2.1 σ.2.2.2.1 σ.2.2.2.2).val.1.1.length +
        (σ.2.2.2.2 + (stepC E sh q W z0 z1 (2 ^ W) σ.1 σ.2.1 σ.2.2.1 σ.2.2.2.1 σ.2.2.2.2).val.2.1.length + 2) *
          (W + 1)) < 2 ^ Z)
    (e : Bool) (kr B : ℕ) (tab : ℕ → ℕ) :
    Triple (fun s => ECtx Z s v kr B tab e ∧ EnvAt s g T E ∧ Enc b W z0 z1 σ s ∧ s.reg (b + 7) = sh)
      (P g T q b a)
      (fun s s' => Enc b W z0 z1 (foldS W z0 z1 [(q, E, sh)] σ).2 s' ∧
        s'.out = s.out ++ tapeOf e v kr B tab (foldS W z0 z1 [(q, E, sh)] σ).1 ∧
        (∀ j < b, s'.reg j = s.reg j) ∧ (∀ A < a, A ≠ 1 → A ≠ 2 → s'.arr A = s.arr A) ∧
        s'.reg (b + 7) = sh)
      ((stepC E sh q W z0 z1 (2 ^ W) σ.1 σ.2.1 σ.2.2.1 σ.2.2.2.1 σ.2.2.2.2).cost +
        K * (RT.XP.ob E [] q + (stepC E sh q W z0 z1 (2 ^ W) σ.1 σ.2.1 σ.2.2.1 σ.2.2.2.1 σ.2.2.2.2).val.1.1.length +
          ((stepC E sh q W z0 z1 (2 ^ W) σ.1 σ.2.1 σ.2.2.1 σ.2.2.2.1 σ.2.2.2.2).val.2.1.length + 1) * (W + 1)) *
          (v + cB Z)) := by
  obtain ⟨k, R, vm, t, nv⟩ := σ
  have hS := hq g T b a hb ha hg Z v sh W z0 z1 k t nv E R vm hW hWZ hbaZ hsh hLt hTab hok hvm ht hz0 hz1 hR hk
    e kr B tab
  refine Triple.weaken (Triple.ofSim hS (fun _ _ => le_rfl)) ?_ ?_ le_rfl
  · rintro s ⟨hE, hEnv, ⟨h0, h1, h2, h3, h4, h5, h6, hRows, harr⟩, h7⟩
    exact ⟨hE, hEnv, h0, h1, h2, h3, h4, h5, h6, h7, hRows, harr⟩
  · rintro s s' - ⟨hout, r0, r5, r6, rows, arr2, rlt, alt, -, r1, r2, r3, r4, r7⟩
    have hv := stepC_val E sh q W z0 z1 k R vm t nv
    have hxs : (Step.xs (q, E, sh)).length = (q.eval E []).length := by
      simp only [Step.xs, List.length_map]
    rw [foldS_one]
    simp only [hv] at hout r0 r6 rows arr2
    refine ⟨⟨?_, r1, r2, r3, r4, ?_, ?_, rows, arr2⟩, hout, rlt, alt, r7⟩
    · rw [r0]; push_cast; rfl
    · rw [r5, hxs]; push_cast; rfl
    · rw [r6]; push_cast; rfl

end W1k

end IBC

end LinearQuerySynthesis


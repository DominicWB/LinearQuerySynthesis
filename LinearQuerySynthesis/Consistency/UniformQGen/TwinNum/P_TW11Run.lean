import LinearQuerySynthesis.Consistency.UniformQGen.TwinNum.Stage
import LinearQuerySynthesis.Consistency.UniformQGen.TwinNum.P_TW11Lab

set_option autoImplicit false

/-!
* `Ex`: arithmetic expressions over binding levels (literals, variables, `+`, `·`, monus), compiled to
  straight-line binders (`Ex.stps`); `letsEnv_stps` (the binders append the trace, whose last value is
  the expression's value), `letsWS_stps`, `tr_le` (every value of the trace is at most `M ^ sz`).
* `runE d a l`: evaluate `a`, `l`, then write `a, a + 1, …, a + l - 1`; `runsE`: several runs.
  **`runsE_twin`**: on a fixed environment it writes `encL (runsN …)`.
* `loadP`: copy cells `H[j], …, H[j + c - 1]` of a heap-held list into the environment;
  **`loadP_twin`**.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

namespace TW11

open Exec Gen TN Refined.RS.GenA2.TW11

/-! ### Expressions -/

/-- **An arithmetic expression** over binding levels. -/
inductive Ex where
  | c (k : ℕ)
  | v (j : ℕ)
  | add (a b : Ex)
  | mul (a b : Ex)
  | sub (a b : Ex)

namespace Ex

/-- The number of binders. -/
def sz : Ex → ℕ
  | c _ => 1
  | v _ => 1
  | add a b => a.sz + b.sz + 1
  | mul a b => a.sz + b.sz + 1
  | sub a b => a.sz + b.sz + 1

/-- The value, the variables valued by `σ`. -/
def ev (σ : ℕ → ℕ) : Ex → ℕ
  | c k => k
  | v j => σ j
  | add a b => a.ev σ + b.ev σ
  | mul a b => a.ev σ * b.ev σ
  | sub a b => a.ev σ - b.ev σ

/-- The trace: the values of the binders. -/
def tr (σ : ℕ → ℕ) : Ex → List ℕ
  | c k => [k]
  | v j => [σ j]
  | add a b => a.tr σ ++ b.tr σ ++ [a.ev σ + b.ev σ]
  | mul a b => a.tr σ ++ b.tr σ ++ [a.ev σ * b.ev σ]
  | sub a b => a.tr σ ++ b.tr σ ++ [a.ev σ - b.ev σ]

/-- The variables read. -/
def leaves : Ex → List ℕ
  | c _ => []
  | v j => [j]
  | add a b => a.leaves ++ b.leaves
  | mul a b => a.leaves ++ b.leaves
  | sub a b => a.leaves ++ b.leaves

/-- The largest literal. -/
def lit : Ex → ℕ
  | c k => k
  | v _ => 0
  | add a b => max a.lit b.lit
  | mul a b => max a.lit b.lit
  | sub a b => max a.lit b.lit

/-- **The binders**, at depth `d`; the value at level `d + sz - 1`. -/
def stps : Ex → ℕ → List Stp
  | c k, _ => [(.add, .lit k, .lit 0)]
  | v j, _ => [(.add, .var j, .lit 0)]
  | add a b, d => a.stps d ++ b.stps (d + a.sz) ++ [(.add, .var (d + a.sz - 1), .var (d + a.sz + b.sz - 1))]
  | mul a b, d => a.stps d ++ b.stps (d + a.sz) ++ [(.mul, .var (d + a.sz - 1), .var (d + a.sz + b.sz - 1))]
  | sub a b, d => a.stps d ++ b.stps (d + a.sz) ++ [(.monus, .var (d + a.sz - 1), .var (d + a.sz + b.sz - 1))]

theorem sz_pos : ∀ e : Ex, 1 ≤ e.sz
  | c _ => le_rfl
  | v _ => le_rfl
  | add _ _ => by simp only [sz]; omega
  | mul _ _ => by simp only [sz]; omega
  | sub _ _ => by simp only [sz]; omega

theorem tr_length (σ : ℕ → ℕ) : ∀ e : Ex, (e.tr σ).length = e.sz
  | c _ => rfl
  | v _ => rfl
  | add a b => by simp only [tr, sz, List.length_append, List.length_singleton, tr_length σ a, tr_length σ b]
  | mul a b => by simp only [tr, sz, List.length_append, List.length_singleton, tr_length σ a, tr_length σ b]
  | sub a b => by simp only [tr, sz, List.length_append, List.length_singleton, tr_length σ a, tr_length σ b]

theorem stps_length : ∀ (e : Ex) (d : ℕ), (e.stps d).length = e.sz
  | c _, _ => rfl
  | v _, _ => rfl
  | add a b, d => by simp only [stps, sz, List.length_append, List.length_singleton, stps_length a, stps_length b]
  | mul a b, d => by simp only [stps, sz, List.length_append, List.length_singleton, stps_length a, stps_length b]
  | sub a b, d => by simp only [stps, sz, List.length_append, List.length_singleton, stps_length a, stps_length b]

theorem tr_last (σ : ℕ → ℕ) : ∀ e : Ex, (e.tr σ).getD (e.sz - 1) 0 = e.ev σ
  | c _ => rfl
  | v _ => rfl
  | add a b => by
    have h := tr_length σ a; have h' := tr_length σ b
    simp only [tr, sz, ev, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by simp [h, h'])]
    simp [h, h']
  | mul a b => by
    have h := tr_length σ a; have h' := tr_length σ b
    simp only [tr, sz, ev, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by simp [h, h'])]
    simp [h, h']
  | sub a b => by
    have h := tr_length σ a; have h' := tr_length σ b
    simp only [tr, sz, ev, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by simp [h, h'])]
    simp [h, h']

end Ex

theorem letsEnv_app : ∀ (L₁ L₂ : List Stp) (xs : List ℤ),
    letsEnv (L₁ ++ L₂) xs = letsEnv L₂ (letsEnv L₁ xs)
  | [], _, _ => rfl
  | (_, _, _) :: L₁, L₂, _ => letsEnv_app L₁ L₂ _

theorem letsWS_app : ∀ (L₁ L₂ : List Stp) (d : ℕ), LetsWS d L₁ → LetsWS (d + L₁.length) L₂ →
    LetsWS d (L₁ ++ L₂)
  | [], _, d, _, h₂ => by simpa using h₂
  | (_, _, _) :: L₁, L₂, d, ⟨ha, hb, h₁⟩, h₂ => by
    refine ⟨ha, hb, letsWS_app L₁ L₂ (d + 1) h₁ ?_⟩
    simp only [List.length_cons] at h₂
    rwa [show d + 1 + L₁.length = d + (L₁.length + 1) by omega]

theorem getD_encL (t : List ℕ) (k : ℕ) : (encL t).getD k 0 = ((t.getD k 0 : ℕ) : ℤ) := by
  simp only [encL, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases t[k]? <;> simp

theorem monus_cast (x y : ℕ) : Op.monus.app (x : ℤ) (y : ℤ) = ((x - y : ℕ) : ℤ) := by
  show max ((x : ℤ) - y) 0 = _
  rw [max_def]; split_ifs <;> omega

/-- The value of the last binder of `e` placed after `xs`. -/
theorem getD_last (σ : ℕ → ℕ) (e : Ex) {xs : List ℤ} {d : ℕ} (hd : xs.length = d) (t : List ℤ) :
    (xs ++ encL (e.tr σ) ++ t).getD (d + e.sz - 1) 0 = (e.ev σ : ℤ) := by
  have h1 := Ex.sz_pos e
  have h2 := Ex.tr_length σ e
  rw [show d + e.sz - 1 = d + (e.sz - 1) by omega, List.append_assoc, getD_app hd,
    List.getD_append _ _ _ _ (by simp [encL, h2]; omega), getD_encL, Ex.tr_last]

theorem letsEnv_step (o : Op) (i j : ℕ) (xs : List ℤ) :
    letsEnv [(o, .var i, .var j)] xs = xs ++ [o.app (xs.getD i 0) (xs.getD j 0)] := rfl

/-- **The binders append the trace.** -/
theorem letsEnv_stps (σ : ℕ → ℕ) : ∀ (e : Ex) (d : ℕ) (xs : List ℤ), xs.length = d →
    (∀ j ∈ e.leaves, j < d ∧ xs.getD j 0 = (σ j : ℤ)) → letsEnv (e.stps d) xs = xs ++ encL (e.tr σ)
  | .c k, _, xs, _, _ => by simp [Ex.stps, Ex.tr, letsEnv, Atom.ev, Op.app, encL]
  | .v j, _, xs, _, h => by
    have := (h j (by simp [Ex.leaves])).2
    show xs ++ [Op.add.app (xs.getD j 0) 0] = _
    rw [this]; simp [Ex.tr, encL, Op.app]
  | .add a b, d, xs, hd, h => by
    have ha := letsEnv_stps σ a d xs hd (fun j hj => h j (by simp [Ex.leaves, hj]))
    have hb := letsEnv_stps σ b (d + a.sz) (xs ++ encL (a.tr σ))
      (by simp [hd, encL, Ex.tr_length]) (fun j hj => by
        obtain ⟨h1, h2⟩ := h j (by simp [Ex.leaves, hj])
        exact ⟨by omega, by rw [List.getD_append _ _ _ _ (by omega)]; exact h2⟩)
    simp only [Ex.stps, letsEnv_app, ha, hb, letsEnv_step]
    have e1 := getD_last σ a hd (encL (b.tr σ))
    have e2 := getD_last σ b (xs := xs ++ encL (a.tr σ)) (d := d + a.sz) (by simp [hd, encL, Ex.tr_length]) []
    rw [List.append_nil] at e2
    rw [e1, e2]
    simp [Ex.tr, encL, Op.app]
  | .mul a b, d, xs, hd, h => by
    have ha := letsEnv_stps σ a d xs hd (fun j hj => h j (by simp [Ex.leaves, hj]))
    have hb := letsEnv_stps σ b (d + a.sz) (xs ++ encL (a.tr σ))
      (by simp [hd, encL, Ex.tr_length]) (fun j hj => by
        obtain ⟨h1, h2⟩ := h j (by simp [Ex.leaves, hj])
        exact ⟨by omega, by rw [List.getD_append _ _ _ _ (by omega)]; exact h2⟩)
    simp only [Ex.stps, letsEnv_app, ha, hb, letsEnv_step]
    have e1 := getD_last σ a hd (encL (b.tr σ))
    have e2 := getD_last σ b (xs := xs ++ encL (a.tr σ)) (d := d + a.sz) (by simp [hd, encL, Ex.tr_length]) []
    rw [List.append_nil] at e2
    rw [e1, e2]
    simp [Ex.tr, encL, Op.app]
  | .sub a b, d, xs, hd, h => by
    have ha := letsEnv_stps σ a d xs hd (fun j hj => h j (by simp [Ex.leaves, hj]))
    have hb := letsEnv_stps σ b (d + a.sz) (xs ++ encL (a.tr σ))
      (by simp [hd, encL, Ex.tr_length]) (fun j hj => by
        obtain ⟨h1, h2⟩ := h j (by simp [Ex.leaves, hj])
        exact ⟨by omega, by rw [List.getD_append _ _ _ _ (by omega)]; exact h2⟩)
    simp only [Ex.stps, letsEnv_app, ha, hb, letsEnv_step]
    have e1 := getD_last σ a hd (encL (b.tr σ))
    have e2 := getD_last σ b (xs := xs ++ encL (a.tr σ)) (d := d + a.sz) (by simp [hd, encL, Ex.tr_length]) []
    rw [List.append_nil] at e2
    rw [e1, e2, monus_cast]
    simp [Ex.tr, encL]

/-- **The binders are well scoped.** -/
theorem letsWS_stps : ∀ (e : Ex) (d : ℕ), (∀ j ∈ e.leaves, j < d) → LetsWS d (e.stps d)
  | .c _, _, _ => ⟨trivial, trivial, trivial⟩
  | .v j, _, h => ⟨h j (by simp [Ex.leaves]), trivial, trivial⟩
  | .add a b, d, h => by
    have h1 := Ex.sz_pos a; have h2 := Ex.sz_pos b
    refine letsWS_app _ _ d (letsWS_app _ _ d (letsWS_stps a d (fun j hj => h j (by simp [Ex.leaves, hj])))
      ?_) ?_
    · rw [Ex.stps_length]
      exact letsWS_stps b _ (fun j hj => by have := h j (by simp [Ex.leaves, hj]); omega)
    · simp only [List.length_append, Ex.stps_length]
      exact ⟨show d + a.sz - 1 < d + (a.sz + b.sz) by omega, show d + a.sz + b.sz - 1 < d + (a.sz + b.sz) by omega,
        trivial⟩
  | .mul a b, d, h => by
    have h1 := Ex.sz_pos a; have h2 := Ex.sz_pos b
    refine letsWS_app _ _ d (letsWS_app _ _ d (letsWS_stps a d (fun j hj => h j (by simp [Ex.leaves, hj])))
      ?_) ?_
    · rw [Ex.stps_length]
      exact letsWS_stps b _ (fun j hj => by have := h j (by simp [Ex.leaves, hj]); omega)
    · simp only [List.length_append, Ex.stps_length]
      exact ⟨show d + a.sz - 1 < d + (a.sz + b.sz) by omega, show d + a.sz + b.sz - 1 < d + (a.sz + b.sz) by omega,
        trivial⟩
  | .sub a b, d, h => by
    have h1 := Ex.sz_pos a; have h2 := Ex.sz_pos b
    refine letsWS_app _ _ d (letsWS_app _ _ d (letsWS_stps a d (fun j hj => h j (by simp [Ex.leaves, hj])))
      ?_) ?_
    · rw [Ex.stps_length]
      exact letsWS_stps b _ (fun j hj => by have := h j (by simp [Ex.leaves, hj]); omega)
    · simp only [List.length_append, Ex.stps_length]
      exact ⟨show d + a.sz - 1 < d + (a.sz + b.sz) by omega, show d + a.sz + b.sz - 1 < d + (a.sz + b.sz) by omega,
        trivial⟩

/-! ### Bounds on the trace -/

theorem pow_mono_sz {M a b : ℕ} (hM : 1 ≤ M) (h : a ≤ b) : M ^ a ≤ M ^ b := Nat.pow_le_pow_right hM h

theorem ev_le (σ : ℕ → ℕ) {M : ℕ} (hM : 2 ≤ M) : ∀ e : Ex, (∀ j ∈ e.leaves, σ j ≤ M) → e.lit ≤ M →
    e.ev σ ≤ M ^ e.sz
  | .c k, _, hl => by simpa [Ex.ev, Ex.sz, Ex.lit] using hl
  | .v j, h, _ => by simpa [Ex.ev, Ex.sz] using h j (by simp [Ex.leaves])
  | .add a b, h, hl => by
    have ha := ev_le σ hM a (fun j hj => h j (by simp [Ex.leaves, hj])) (le_trans (le_max_left _ _) hl)
    have hb := ev_le σ hM b (fun j hj => h j (by simp [Ex.leaves, hj])) (le_trans (le_max_right _ _) hl)
    have p1 : M ^ a.sz ≤ M ^ (a.sz + b.sz) := pow_mono_sz (by omega) (by omega)
    have p2 : M ^ b.sz ≤ M ^ (a.sz + b.sz) := pow_mono_sz (by omega) (by omega)
    simp only [Ex.ev, Ex.sz]
    calc a.ev σ + b.ev σ ≤ M ^ (a.sz + b.sz) + M ^ (a.sz + b.sz) := Nat.add_le_add (ha.trans p1) (hb.trans p2)
      _ = 2 * M ^ (a.sz + b.sz) := by ring
      _ ≤ M * M ^ (a.sz + b.sz) := Nat.mul_le_mul_right _ hM
      _ = M ^ (a.sz + b.sz + 1) := by rw [pow_succ, Nat.mul_comm]
  | .mul a b, h, hl => by
    have ha := ev_le σ hM a (fun j hj => h j (by simp [Ex.leaves, hj])) (le_trans (le_max_left _ _) hl)
    have hb := ev_le σ hM b (fun j hj => h j (by simp [Ex.leaves, hj])) (le_trans (le_max_right _ _) hl)
    have p3 : M ^ (a.sz + b.sz + 1) = M ^ a.sz * M ^ b.sz * M := by rw [pow_succ, pow_add]
    simp only [Ex.ev, Ex.sz]
    calc a.ev σ * b.ev σ ≤ M ^ a.sz * M ^ b.sz := Nat.mul_le_mul ha hb
      _ ≤ M ^ a.sz * M ^ b.sz * M := Nat.le_mul_of_pos_right _ (by omega)
      _ = _ := p3.symm
  | .sub a b, h, hl => by
    have ha := ev_le σ hM a (fun j hj => h j (by simp [Ex.leaves, hj])) (le_trans (le_max_left _ _) hl)
    have p1 : M ^ a.sz ≤ M ^ (a.sz + b.sz + 1) := pow_mono_sz (by omega) (by omega)
    simp only [Ex.ev, Ex.sz]
    exact (Nat.sub_le _ _).trans (ha.trans p1)

theorem tr_le (σ : ℕ → ℕ) {M : ℕ} (hM : 2 ≤ M) : ∀ e : Ex, (∀ j ∈ e.leaves, σ j ≤ M) → e.lit ≤ M →
    ∀ x ∈ e.tr σ, x ≤ M ^ e.sz
  | .c k, _, hl => by simpa [Ex.tr, Ex.sz, Ex.lit] using hl
  | .v j, h, _ => by simpa [Ex.tr, Ex.sz] using h j (by simp [Ex.leaves])
  | .add a b, h, hl => fun x hx => by
    have hA : ∀ j ∈ a.leaves, σ j ≤ M := fun j hj => h j (by simp [Ex.leaves, hj])
    have hB : ∀ j ∈ b.leaves, σ j ≤ M := fun j hj => h j (by simp [Ex.leaves, hj])
    have lA : a.lit ≤ M := le_trans (le_max_left _ _) hl
    have lB : b.lit ≤ M := le_trans (le_max_right _ _) hl
    have p1 : M ^ a.sz ≤ M ^ (a.sz + b.sz + 1) := pow_mono_sz (by omega) (by omega)
    have p2 : M ^ b.sz ≤ M ^ (a.sz + b.sz + 1) := pow_mono_sz (by omega) (by omega)
    simp only [Ex.tr, List.mem_append, List.mem_singleton] at hx
    rcases hx with (hx | hx) | rfl
    · exact (tr_le σ hM a hA lA x hx).trans p1
    · exact (tr_le σ hM b hB lB x hx).trans p2
    · exact ev_le σ hM (.add a b) h hl
  | .mul a b, h, hl => fun x hx => by
    have hA : ∀ j ∈ a.leaves, σ j ≤ M := fun j hj => h j (by simp [Ex.leaves, hj])
    have hB : ∀ j ∈ b.leaves, σ j ≤ M := fun j hj => h j (by simp [Ex.leaves, hj])
    have lA : a.lit ≤ M := le_trans (le_max_left _ _) hl
    have lB : b.lit ≤ M := le_trans (le_max_right _ _) hl
    have p1 : M ^ a.sz ≤ M ^ (a.sz + b.sz + 1) := pow_mono_sz (by omega) (by omega)
    have p2 : M ^ b.sz ≤ M ^ (a.sz + b.sz + 1) := pow_mono_sz (by omega) (by omega)
    simp only [Ex.tr, List.mem_append, List.mem_singleton] at hx
    rcases hx with (hx | hx) | rfl
    · exact (tr_le σ hM a hA lA x hx).trans p1
    · exact (tr_le σ hM b hB lB x hx).trans p2
    · exact ev_le σ hM (.mul a b) h hl
  | .sub a b, h, hl => fun x hx => by
    have hA : ∀ j ∈ a.leaves, σ j ≤ M := fun j hj => h j (by simp [Ex.leaves, hj])
    have hB : ∀ j ∈ b.leaves, σ j ≤ M := fun j hj => h j (by simp [Ex.leaves, hj])
    have lA : a.lit ≤ M := le_trans (le_max_left _ _) hl
    have lB : b.lit ≤ M := le_trans (le_max_right _ _) hl
    have p1 : M ^ a.sz ≤ M ^ (a.sz + b.sz + 1) := pow_mono_sz (by omega) (by omega)
    have p2 : M ^ b.sz ≤ M ^ (a.sz + b.sz + 1) := pow_mono_sz (by omega) (by omega)
    simp only [Ex.tr, List.mem_append, List.mem_singleton] at hx
    rcases hx with (hx | hx) | rfl
    · exact (tr_le σ hM a hA lA x hx).trans p1
    · exact (tr_le σ hM b hB lB x hx).trans p2
    · exact ev_le σ hM (.sub a b) h hl

/-! ### One run -/

theorem flatMap_single' {α : Type} (l : List α) (f : α → ℤ) : l.flatMap (fun a => [f a]) = l.map f := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, ih]

/-- The loop of a run: `a` at level `pa`, `l` at level `d - 1`; write `a + j`, `j < l`. -/
def runLoop (d pa : ℕ) : LProg :=
  .loop (.var (d - 1)) (.bind .add (.var pa) (.var d) (.out (.var (d + 1))))

/-- **One run**: evaluate `a`, `l` at depth `d`, then write `a, …, a + l - 1`. -/
def runE (d : ℕ) (ea el : Ex) : LProg :=
  letsP (ea.stps d ++ el.stps (d + ea.sz)) (runLoop (d + ea.sz + el.sz) (d + ea.sz - 1))

theorem runLoop_twin (E : List ℤ) (pa a l B : ℕ) (hpa : pa + 1 < E.length) (ha : E.getD pa 0 = (a : ℤ))
    (hl : E.getD (E.length - 1) 0 = (l : ℤ)) (hrun : 0 < l → a + l ≤ 2 ^ B) :
    IsTwin (runLoop E.length pa) E.length (fun xs _ => xs = E) (fun _ _ => encL (List.range' a l))
      (fun _ => 2 + l * 5) (fun _ => B) := by
  set d := E.length with hd
  have hout : IsTwin (.out (.var (d + 1))) (d + 2) (fun _ _ => True) (fun ys _ => [(Atom.var (d + 1)).ev ys])
      (fun _ => 2) (fun _ => B) := isTwin_out (show d + 1 < d + 2 by omega) (fun _ _ _ => trivial)
  have hbody : IsTwin (.bind .add (.var pa) (.var d) (.out (.var (d + 1)))) (d + 1)
      (fun ys _ => ∃ j : ℕ, j < l ∧ ys = E ++ [(j : ℤ)])
      (fun ys _ => [Op.add.app (ys.getD pa 0) (ys.getD d 0)]) (fun _ => 3) (fun _ => B) := by
    refine (IsTwin.bind (pre := fun ys _ => ∃ j : ℕ, j < l ∧ ys = E ++ [(j : ℤ)]) hout .add (a := .var pa) (b := .var d)
      (show pa < d + 1 by omega) (show d < d + 1 by omega)
      (fun _ _ _ _ => trivial) (fun _ => 3) (fun _ => B) (fun _ _ _ _ => le_rfl) ?_).mono
      (fun _ _ _ h => h) (fun ys _ hl' _ => ?_) (fun _ => le_rfl) (fun _ => le_rfl)
    · intro Z xs m hxl hp hBZ _ _ _ _
      obtain ⟨j, hj, rfl⟩ := hp
      refine ⟨?_, hBZ⟩
      have e1 : (E ++ [(j : ℤ)]).getD pa 0 = (a : ℤ) := by
        rw [List.getD_append _ _ _ _ (by omega)]; exact ha
      have e2 : (E ++ [(j : ℤ)]).getD d 0 = (j : ℤ) := getD_snoc_len hd
      simp only [Atom.ev, Op.app, e1, e2]
      have h1 := hrun (by omega)
      have h2 : 2 ^ B ≤ 2 ^ Z := Nat.pow_le_pow_right (by norm_num) hBZ
      have : a + j < 2 ^ Z := by omega
      rw [← Nat.cast_add, Int.natAbs_natCast]
      exact this
    · have e3 : (ys ++ [Op.add.app ((Atom.var pa).ev ys) ((Atom.var d).ev ys)]).getD (d + 1) 0 =
          Op.add.app ((Atom.var pa).ev ys) ((Atom.var d).ev ys) := getD_snoc_len hl'.symm
      simp only [Atom.ev] at e3 ⊢
      rw [e3]
  have hloop := IsTwin.loop (pre := fun xs _ => xs = E) hbody (.var (d - 1)) (show d - 1 < d by omega)
    (fun _ => l) (fun _ => 3)
    (fun xs _ _ hp => by rw [hp]; simp only [Atom.ev]; rw [hl]; simp)
    (fun xs _ j _ hp hj => ⟨j, hj, by rw [hp]⟩) (fun _ _ _ _ hp _ => hp) (fun _ _ _ _ _ _ => le_rfl)
    (fun _ => B) (fun _ _ _ _ _ _ => le_rfl)
  refine hloop.mono (fun _ _ _ h => h) (fun xs _ _ hp => ?_) (fun _ => le_rfl) (fun _ => le_rfl)
  rw [hp, flatMap_single']
  simp only [encL, List.range'_eq_map_range, List.map_map]
  apply List.map_congr_left
  intro j _
  have e1 : (E ++ [(j : ℤ)]).getD pa 0 = (a : ℤ) := by
    rw [List.getD_append _ _ _ _ (by omega)]; exact ha
  have e2 : (E ++ [(j : ℤ)]).getD d 0 = (j : ℤ) := getD_snoc_len hd
  simp only [Function.comp_apply]
  rw [e1, e2]
  simp [Op.app]

/-- **One run is a twin** on a fixed environment. -/
theorem runE_twin (E : List ℤ) (σ : ℕ → ℕ) (ea el : Ex)
    (hleaf : ∀ j ∈ ea.leaves ++ el.leaves, j < E.length ∧ E.getD j 0 = (σ j : ℤ)) (B : ℕ)
    (hv : ∀ x ∈ ea.tr σ ++ el.tr σ, x < 2 ^ B) (hrun : 0 < el.ev σ → ea.ev σ + el.ev σ ≤ 2 ^ B) :
    IsTwin (runE E.length ea el) E.length (fun xs _ => xs = E)
      (fun _ _ => encL (List.range' (ea.ev σ) (el.ev σ)))
      (fun _ => ea.sz + el.sz + (2 + el.ev σ * 5)) (fun _ => B) := by
  set d := E.length with hd
  have hA : ∀ j ∈ ea.leaves, j < d ∧ E.getD j 0 = (σ j : ℤ) := fun j hj => hleaf j (by simp [hj])
  have hE1 := letsEnv_stps σ ea d E rfl hA
  have hE2 := letsEnv_stps σ el (d + ea.sz) (E ++ encL (ea.tr σ)) (by simp [hd, encL, Ex.tr_length])
    (fun j hj => by
      obtain ⟨h1, h2⟩ := hleaf j (by simp [hj])
      exact ⟨by omega, by rw [List.getD_append _ _ _ _ (by omega)]; exact h2⟩)
  set E' := E ++ encL (ea.tr σ) ++ encL (el.tr σ) with hE'
  have hlen : E'.length = d + ea.sz + el.sz := by
    simp only [hE', List.length_append, encL, List.length_map, Ex.tr_length]; omega
  have hlets : letsEnv (ea.stps d ++ el.stps (d + ea.sz)) E = E' := by rw [letsEnv_app, hE1, hE2]
  have h1 := Ex.sz_pos ea; have h2 := Ex.sz_pos el
  have hl' : E'.getD (E'.length - 1) 0 = (el.ev σ : ℤ) := by
    have := getD_last σ el (xs := E ++ encL (ea.tr σ)) (d := d + ea.sz)
      (by simp [hd, encL, Ex.tr_length]) []
    rw [List.append_nil] at this
    rw [hlen]; exact this
  have hloop := runLoop_twin E' (d + ea.sz - 1) (ea.ev σ) (el.ev σ) B (by omega)
    (getD_last σ ea hd.symm _) hl' hrun
  rw [hlen] at hloop
  have hL : d + (ea.stps d ++ el.stps (d + ea.sz)).length = d + ea.sz + el.sz := by
    rw [List.length_append, Ex.stps_length, Ex.stps_length]; omega
  refine lets_twin' (ea.stps d ++ el.stps (d + ea.sz)) E rfl (WB := 2 + el.ev σ * 5) (BB := B)
    (by rw [hL, hlets]; exact hloop)
    (letsWS_app _ _ d (letsWS_stps ea d (fun j hj => (hA j hj).1))
      (by rw [Ex.stps_length]; exact letsWS_stps el _ (fun j hj => by
        have := (hleaf j (by simp [hj])).1; omega)))
    _ B (by simp [Ex.stps_length]) le_rfl ?_
  rw [hlets, hE', List.append_assoc, List.drop_left' hd.symm]
  intro x hx
  simp only [encL, ← List.map_append, List.mem_map] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  rw [Int.natAbs_natCast]
  exact hv y hy

/-! ### Several runs -/

/-- **Several runs** at depth `d`. -/
def runsE (d : ℕ) : List (Ex × Ex) → LProg
  | [] => .skip
  | (a, l) :: R => .seq (runE d a l) (runsE d R)

/-- The work of the runs. -/
def runsW (σ : ℕ → ℕ) (R : List (Ex × Ex)) : ℕ :=
  (R.map fun r => r.1.sz + r.2.sz + (2 + r.2.ev σ * 5)).sum

/-- **Several runs are a twin** on a fixed environment. -/
theorem runsE_twin (E : List ℤ) (σ : ℕ → ℕ) (B : ℕ) : ∀ R : List (Ex × Ex),
    (∀ r ∈ R, ∀ j ∈ r.1.leaves ++ r.2.leaves, j < E.length ∧ E.getD j 0 = (σ j : ℤ)) →
    (∀ r ∈ R, ∀ x ∈ r.1.tr σ ++ r.2.tr σ, x < 2 ^ B) →
    (∀ r ∈ R, 0 < r.2.ev σ → r.1.ev σ + r.2.ev σ ≤ 2 ^ B) →
    IsTwin (runsE E.length R) E.length (fun xs _ => xs = E)
      (fun _ _ => encL (runsN (R.map fun r => (r.1.ev σ, r.2.ev σ)))) (fun _ => runsW σ R) (fun _ => B)
  | [], _, _, _ => (isTwin_skip _).mono (fun _ _ _ h => h) (fun _ _ _ _ => rfl) (fun _ => le_rfl)
      (fun _ => le_rfl)
  | (a, l) :: R, h1, h2, h3 => by
    have t1 := runE_twin E σ a l (h1 (a, l) (by simp)) B (h2 (a, l) (by simp)) (h3 (a, l) (by simp))
    have t2 := runsE_twin E σ B R (fun r hr => h1 r (by simp [hr])) (fun r hr => h2 r (by simp [hr]))
      (fun r hr => h3 r (by simp [hr]))
    refine (t1.seq t2 (fun _ _ _ h => h)).mono (fun _ _ _ h => h) (fun _ _ _ _ => ?_) (fun _ => ?_)
      (fun _ => le_rfl)
    · simp [runsN_cons, encL]
    · simp [runsW]

/-! ### Loading heap cells -/

/-- Copy `c` cells `H[j], …` of a list held at the heap address at level `aL` into the
environment (two levels each: the address and the cell). -/
def loadP (aL : ℕ) : ℕ → ℕ → ℕ → LProg → LProg
  | _, _, 0, body => body
  | d, j, c + 1, body => .bind .add (.var aL) (.lit j) (.hget (.var d) (loadP aL (d + 2) (j + 1) c body))

/-- The levels `loadP` adds. -/
def loadEnv (a : ℕ) (H : List ℤ) : ℕ → ℕ → List ℤ
  | _, 0 => []
  | j, c + 1 => [((a : ℤ) + (j : ℤ)), H.getD j 0] ++ loadEnv a H (j + 1) c

theorem loadEnv_length (a : ℕ) (H : List ℤ) : ∀ j c, (loadEnv a H j c).length = 2 * c
  | _, 0 => rfl
  | j, c + 1 => by simp [loadEnv, loadEnv_length a H (j + 1) c]; omega

theorem loadEnv_getD (a : ℕ) (H : List ℤ) : ∀ j c k, k < c →
    (loadEnv a H j c).getD (2 * k + 1) 0 = H.getD (j + k) 0
  | _, 0, _, h => absurd h (Nat.not_lt_zero _)
  | j, c + 1, 0, _ => by simp [loadEnv]
  | j, c + 1, k + 1, h => by
    have := loadEnv_getD a H (j + 1) c k (by omega)
    simp only [loadEnv, List.cons_append, List.nil_append]
    rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 by ring]
    simp only [List.getD_cons_succ]
    rw [this]; congr 1; omega

/-- **Loading heap cells is a twin.** -/
theorem loadP_twin (aL a : ℕ) (H : List ℤ) {body : LProg} {O : List ℤ} {WB B : ℕ} :
    ∀ (c j : ℕ) (xs0 : List ℤ), aL < xs0.length → xs0.getD aL 0 = (a : ℤ) → j + c ≤ H.length →
    IsTwin body (xs0.length + 2 * c) (fun ys m => ys = xs0 ++ loadEnv a H j c ∧ HeapAt m a H)
      (fun _ _ => O) (fun _ => WB) (fun _ => B) →
    IsTwin (loadP aL xs0.length j c body) xs0.length (fun ys m => ys = xs0 ∧ HeapAt m a H)
      (fun _ _ => O) (fun _ => 3 * c + WB) (fun _ => B)
  | 0, j, xs0, _, _, _, hb => by
    refine hb.mono (fun ys m _ h => ⟨by rw [h.1]; simp [loadEnv], h.2⟩) (fun _ _ _ _ => rfl)
      (fun _ => by omega) (fun _ => le_rfl)
  | c + 1, j, xs0, haL, ha, hjc, hb => by
    set d := xs0.length with hd
    have hlen : (xs0 ++ [((a : ℤ) + (j : ℤ)), H.getD j 0]).length = d + 2 := by simp [hd]
    have hb' : IsTwin body ((xs0 ++ [((a : ℤ) + (j : ℤ)), H.getD j 0]).length + 2 * c)
        (fun ys m => ys = (xs0 ++ [((a : ℤ) + (j : ℤ)), H.getD j 0]) ++ loadEnv a H (j + 1) c ∧ HeapAt m a H)
        (fun _ _ => O) (fun _ => WB) (fun _ => B) := by
      rw [hlen, show d + 2 + 2 * c = d + 2 * (c + 1) by ring]
      refine hb.mono (fun ys m _ h => ⟨by rw [h.1]; simp [loadEnv], h.2⟩) (fun _ _ _ _ => rfl)
        (fun _ => le_rfl) (fun _ => le_rfl)
    have ih := loadP_twin aL a H c (j + 1) (xs0 ++ [((a : ℤ) + (j : ℤ)), H.getD j 0])
      (by simp; omega) (by rw [List.getD_append _ _ _ _ haL]; exact ha) (by omega) hb'
    rw [hlen] at ih
    -- the cell
    have hg : IsTwin (.hget (.var d) (loadP aL (d + 2) (j + 1) c body)) (d + 1)
        (fun ys m => ys = xs0 ++ [((a : ℤ) + (j : ℤ))] ∧ HeapAt m a H) (fun _ _ => O)
        (fun _ => 2 + (3 * c + WB)) (fun _ => B) := by
      refine (IsTwin.hget (pre := fun ys m => ys = xs0 ++ [((a : ℤ) + (j : ℤ))] ∧ HeapAt m a H) (a := .var d) ih
        (show d < d + 1 by omega) (fun ys m _ h => ⟨?_, h.2⟩) (fun _ => 2 + (3 * c + WB))
        (fun _ => B) (fun _ _ _ _ => le_rfl) (fun Z ys m _ h hBZ _ _ _ _ => ⟨?_, hBZ⟩)).mono
        (fun _ _ _ h => h) (fun _ _ _ _ => rfl) (fun _ => le_rfl) (fun _ => le_rfl)
      · rw [h.1]
        have e1 : (xs0 ++ [((a : ℤ) + (j : ℤ))]).getD d 0 = (a : ℤ) + (j : ℤ) := getD_snoc_len hd
        simp only [Atom.ev, e1]
        have e2 : ((a : ℤ) + (j : ℤ)).toNat = a + j := by omega
        rw [e2, h.2.2 j (by omega)]
        simp
      · rw [h.1]
        have e1 : (xs0 ++ [((a : ℤ) + (j : ℤ))]).getD d 0 = (a : ℤ) + (j : ℤ) := getD_snoc_len hd
        simp only [Atom.ev, e1]
        have := h.2.1
        omega
    -- the address
    refine (IsTwin.bind (pre := fun ys m => ys = xs0 ∧ HeapAt m a H) hg .add (a := .var aL) (b := .lit (j : ℤ)) (show aL < d by omega) trivial (fun ys m _ h => ⟨?_, h.2⟩)
      (fun _ => 3 * (c + 1) + WB) (fun _ => B) (fun _ _ _ _ => by omega)
      (fun Z ys m _ h hBZ _ _ _ h2 => ⟨?_, hBZ⟩)).mono (fun _ _ _ h => h) (fun _ _ _ _ => rfl)
      (fun _ => le_rfl) (fun _ => le_rfl)
    · rw [h.1]; simp only [Atom.ev, ha, Op.app]
    · rw [h.1]; simp only [Atom.ev, ha, Op.app]
      have := h.2.1
      have e : ((a : ℤ) + (j : ℤ)).natAbs = a + j := by omega
      rw [e]; omega

end TW11

end LP

end IBC

end LinearQuerySynthesis

import LinearQuerySynthesis.Consistency.UniformQGen.W3i.Machine
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Interfaces
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Statements
import LinearQuerySynthesis.Consistency.TerminalRows.W3i.L0

set_option autoImplicit false

/-! Supporting definitions and lemmas (`L0.iter_val_congr`, `L0.iter_den_cost`, `L0.iter_run_le_den`, `Prog.den_val`, `Prog.den_cost`, `Prog.run_le_den`, ...). -/

namespace LinearQuerySynthesis

namespace IBC

open Exec Gen












/-! ## Section definitions (`L0.iter_val_congr`, `L0.iter_den_cost`, `L0.iter_run_le_den`, `Prog.den_val`, `Prog.den_cost`, ...) -/

/-- The values of `iter` depend only on the values of its step, not on the charges. -/
theorem L0.iter_val_congr (f g : St → Cnt St) (hfg : ∀ s, (f s).val = (g s).val) (c c' : ℕ) :
    ∀ (m : ℕ) (s : St), (iter f c m s).val = (iter g c' m s).val
  | 0, _ => rfl
  | m + 1, s => by
    rw [iter_succ_val, iter_succ_val, hfg s]
    exact L0.iter_val_congr f g hfg c c' m (g s).val


/-- The counted denotation of a loop: the charges at `w` are those at `0` plus `w` per step. -/
theorem L0.iter_den_cost (p : Prog) (w c : ℕ) (hv : ∀ s, (p.den w s).val = (p.run s).val)
    (hv0 : ∀ s, (p.den 0 s).val = (p.run s).val)
    (hc : ∀ s, (p.den w s).cost = (p.den 0 s).cost + w * p.steps s) :
    ∀ (m : ℕ) (s : St), (iter (p.den w) (c + w) m s).cost =
      (iter (p.den 0) (c + 0) m s).cost + w * iterSteps p.run p.steps m s
  | 0, _ => by simp [iter, iterSteps]
  | m + 1, s => by
    rw [iter_succ_cost, iter_succ_cost, hv s, hv0 s, L0.iter_den_cost p w c hv hv0 hc m (p.run s).val, hc s]
    simp only [iterSteps, Nat.mul_add, Nat.mul_one]
    omega

/-- A loop whose every iteration has access charges at most `w` costs at most its counted denotation. -/
theorem L0.iter_run_le_den (p : Prog) (w c : ℕ) (hv : ∀ s, (p.den w s).val = (p.run s).val)
    (hle : ∀ s, p.OverLe w s → (p.run s).cost ≤ (p.den w s).cost) :
    ∀ (m : ℕ) (s : St), iterAll p.run (p.OverLe w) m s →
      (iter p.run c m s).cost ≤ (iter (p.den w) (c + w) m s).cost
  | 0, _, _ => by simp [iter]
  | m + 1, s, h => by
    obtain ⟨h1, h2⟩ := h
    rw [iter_succ_cost, iter_succ_cost, hv s]
    have e1 := hle s h1
    have e2 := L0.iter_run_le_den p w c hv hle m (p.run s).val h2
    omega



theorem Prog.den_val (w : ℕ) : ∀ (P : Prog) (s : St), (P.den w s).val = (P.run s).val := by
  intro P
  induction P with
  | ins i => intro s; rfl
  | skip => intro s; rfl
  | seq p q ihp ihq =>
    intro s
    simp only [Prog.den, Prog.run]
    rw [ihp, ihq]
  | ite c p q ihp ihq =>
    intro s
    simp only [Prog.den, Prog.run]
    by_cases hc : c.val s ≠ 0
    · simp only [ite_eq_left hc]
      exact ihp s
    · simp only [ite_eq_right hc]
      exact ihq s
  | rep k p ih =>
    intro s
    simp only [Prog.den, Prog.run]
    exact L0.iter_val_congr _ _ ih _ _ _ _

theorem Prog.den_cost (w : ℕ) : ∀ (P : Prog) (s : St), (P.den w s).cost = (P.den 0 s).cost + w * P.steps s := by
  intro P
  induction P with
  | ins i => intro s; simp only [Prog.den, Prog.steps]; omega
  | skip => intro s; simp [Prog.den, Prog.steps]
  | seq p q ihp ihq =>
    intro s
    simp only [Prog.den, Prog.steps]
    rw [ihp s, Prog.den_val w p s, Prog.den_val 0 p s, ihq (p.run s).val, Nat.mul_add]
    omega
  | ite c p q ihp ihq =>
    intro s
    simp only [Prog.den, Prog.steps]
    by_cases hc : c.val s ≠ 0
    · simp only [ite_eq_left hc]
      rw [ihp s, Nat.mul_add, Nat.mul_one]
      omega
    · simp only [ite_eq_right hc]
      rw [ihq s, Nat.mul_add, Nat.mul_one]
      omega
  | rep k p ih =>
    intro s
    simp only [Prog.den, Prog.steps]
    rw [L0.iter_den_cost p w _ (Prog.den_val w p) (Prog.den_val 0 p) ih, Nat.mul_add, Nat.mul_one]
    omega

theorem Prog.run_le_den {w : ℕ} : ∀ (P : Prog) (s : St), P.OverLe w s → (P.run s).cost ≤ (P.den w s).cost := by
  intro P
  induction P with
  | ins i =>
    intro s h
    have e := L0.ins_run_cost s i
    have h' : i.over s ≤ w := h
    simp only [Prog.run, Prog.den]
    omega
  | skip => intro s _; exact le_rfl
  | seq p q ihp ihq =>
    intro s h
    obtain ⟨h1, h2⟩ := h
    have e1 := ihp s h1
    have e2 := ihq _ h2
    simp only [Prog.run, Prog.den]
    rw [Prog.den_val w p s]
    omega
  | ite c p q ihp ihq =>
    intro s h
    obtain ⟨h1, h2⟩ := h
    simp only [Prog.run, Prog.den]
    by_cases hc : c.val s ≠ 0
    · rw [ite_eq_left hc] at h2
      have := ihp s h2
      simp only [ite_eq_left hc]
      omega
    · rw [ite_eq_right hc] at h2
      have := ihq s h2
      simp only [ite_eq_right hc]
      omega
  | rep k p ih =>
    intro s h
    obtain ⟨h1, h2⟩ := h
    have := L0.iter_run_le_den p w (cN (k.val s).toNat 1) (Prog.den_val w p) ih (k.val s).toNat s h2
    simp only [Prog.run, Prog.den]
    omega



/-- **The lowering**: a simulation against the counted denotation is a simulation of the machine. -/
theorem Sim.of_simD {α : Type} {w : ℕ} {pre : St → Prop} {P : Prog} {c : Cnt α}
    {post : α → St → St → Prop} {X : St → ℕ} (h : SimD w pre P c post X)
    (hw : ∀ s, pre s → P.OverLe w s) : Sim pre P c post X := by
  intro s hs
  obtain ⟨h1, h2⟩ := h s hs
  refine ⟨?_, (Prog.run_le_den P s (hw s hs)).trans h2⟩
  rw [← Prog.den_val w P s]
  exact h1

theorem SimD.seq {α β : Type} {w : ℕ} {pre mid : St → Prop} {P Q : Prog} {c : Cnt α} {f : α → Cnt β}
    {post₁ : α → St → St → Prop} {post₂ post : β → St → St → Prop} {X Y : St → ℕ}
    (h₁ : SimD w pre P c post₁ X) (hm : ∀ s s', pre s → post₁ c.val s s' → mid s')
    (h₂ : SimD w mid Q (f c.val) post₂ Y)
    (hp : ∀ s s' s'', pre s → post₁ c.val s s' → post₂ (f c.val).val s' s'' → post (f c.val).val s s'') :
    SimD w pre (.seq P Q) (c >>= f) post (fun s => X s + Y (P.run s).val) := by
  intro s hs
  obtain ⟨a1, a2⟩ := h₁ s hs
  obtain ⟨b1, b2⟩ := h₂ _ (hm s _ hs a1)
  have e := Prog.den_val w P s
  refine ⟨?_, ?_⟩
  · simp only [Prog.den, val_bind]
    exact hp s _ _ hs a1 b1
  · simp only [Prog.den, cost_bind]
    rw [← e]
    omega

theorem simD_op (w : ℕ) (o : Op) (d x y : ℕ) (a b : ℤ) :
    SimD w (fun s => s.reg x = a ∧ s.reg y = b) (.ins (.op o (.reg d) (.reg x) (.reg y)))
      (⟨o.app a b, cI a b⟩ : Cnt ℤ) (fun r s s' => s' = s.setReg d r) (fun _ => w) := by
  rintro s ⟨hx, hy⟩
  refine ⟨?_, le_of_eq ?_⟩
  · simp only [Prog.den, Ins.run, Arg.val, Dst.put, hx, hy]
  · simp only [Prog.den, Ins.chg, Arg.val, hx, hy]

theorem SimD.ite {α : Type} {w : ℕ} {pre : St → Prop} {x : ℕ} {P Q : Prog} {b : Bool} {c₁ c₂ : Cnt α}
    {post : α → St → St → Prop} {X Y : St → ℕ}
    (hb : ∀ s, pre s → (s.reg x ≠ 0 ↔ b = true))
    (h₁ : SimD w (fun s => pre s ∧ b = true) P c₁ post X)
    (h₂ : SimD w (fun s => pre s ∧ b = false) Q c₂ post Y) :
    SimD w pre (.ite (.reg x) P Q) (if b then c₁ else c₂) post (fun s => w + max (X s) (Y s)) := by
  intro s hs
  have hbs := hb s hs
  cases b with
  | true =>
    have hx : (Arg.reg x).val s ≠ 0 := hbs.2 rfl
    obtain ⟨a1, a2⟩ := h₁ s ⟨hs, rfl⟩
    have hm := le_max_left (X s) (Y s)
    have e : Prog.den w (.ite (.reg x) P Q) s = ⟨(P.den w s).val, w + (P.den w s).cost⟩ := by
      simp only [Prog.den, ite_eq_left hx]
    rw [e]
    refine ⟨a1, ?_⟩
    show w + (P.den w s).cost ≤ c₁.cost + (w + max (X s) (Y s))
    omega
  | false =>
    have hx : ¬ (Arg.reg x).val s ≠ 0 := fun hne => Bool.false_ne_true (hbs.1 hne)
    obtain ⟨a1, a2⟩ := h₂ s ⟨hs, rfl⟩
    have hm := le_max_right (X s) (Y s)
    have e : Prog.den w (.ite (.reg x) P Q) s = ⟨(Q.den w s).val, w + (Q.den w s).cost⟩ := by
      simp only [Prog.den, ite_eq_right hx]
    rw [e]
    refine ⟨a1, ?_⟩
    show w + (Q.den w s).cost ≤ c₂.cost + (w + max (X s) (Y s))
    omega

/--  The last iteration of `iter`, split off at the end (`iter_succ_last`, renamed). -/
theorem L0.iter_succ_last (f : St → Cnt St) (c : ℕ) : ∀ (m : ℕ) (s : St),
    (iter f c (m + 1) s).val = (f (iter f c m s).val).val ∧
    (iter f c (m + 1) s).cost = (iter f c m s).cost + (c + (f (iter f c m s).val).cost)
  | 0, s => ⟨rfl, by simp [iter]⟩
  | m + 1, s => by
    obtain ⟨h1, h2⟩ := L0.iter_succ_last f c m (f s).val
    refine ⟨?_, ?_⟩
    · rw [iter_succ_val, h1, iter_succ_val]
    · rw [iter_succ_cost, h2, iter_succ_cost, iter_succ_val]
      omega

/--  **`iter` simulates `foldC`**, with the traffic `cst + X` per iteration (`iter_foldC`, renamed). -/
theorem L0.iter_foldC {σ : Type} (f : St → Cnt St) (cst X : ℕ) (I : ℕ → σ → St → Prop) (g : ℕ → σ → Cnt σ)
    (a₀ : σ) (k : ℕ)
    (hstep : ∀ i a s, i < k → I i a s → I (i + 1) (g i a).val (f s).val ∧ (f s).cost ≤ (g i a).cost + X) :
    ∀ i s, i ≤ k → I 0 a₀ s → I i (foldC g a₀ i).val (iter f cst i s).val ∧
      (iter f cst i s).cost ≤ (foldC g a₀ i).cost + i * (cst + X)
  | 0, s, _, h => ⟨h, by simp [iter, foldC]⟩
  | i + 1, s, hi, h => by
    obtain ⟨a1, a2⟩ := L0.iter_foldC f cst X I g a₀ k hstep i s (by omega) h
    obtain ⟨e1, e2⟩ := L0.iter_succ_last f cst i s
    obtain ⟨b1, b2⟩ := hstep i _ _ (by omega) a1
    refine ⟨?_, ?_⟩
    · rw [e1]; exact b1
    · rw [e2]
      simp only [foldC, cost_bind]
      rw [Nat.succ_mul]
      omega

/-- The same rule against the counted denotation (for L0 users). -/
theorem SimD.rep {σ : Type} (w : ℕ) (I : ℕ → σ → St → Prop) {x : ℕ} {body : Prog} {g : ℕ → σ → Cnt σ}
    {k : ℕ} {a₀ : σ} {X : ℕ}
    (hk : ∀ s, I 0 a₀ s → s.reg x = k)
    (hbody : ∀ i a, i < k → SimD w (I i a) body (g i a) (fun a' _ s' => I (i + 1) a' s') (fun _ => X)) :
    SimD w (I 0 a₀) (.rep (.reg x) body) (foldC g a₀ k) (fun a _ s' => I k a s')
      (fun _ => w + k * (cN k 1 + w + X)) := by
  intro s hs
  have hk' := hk s hs
  have hx : ((Arg.reg x).val s).toNat = k := by simp [Arg.val, hk']
  obtain ⟨a1, a2⟩ := L0.iter_foldC (body.den w) (cN k 1 + w) X I g a₀ k
    (fun i a t hi ht => hbody i a hi t ht) k s le_rfl hs
  simp only [Prog.den]
  rw [hx]
  refine ⟨a1, ?_⟩
  show w + _ ≤ _ + (w + k * (cN k 1 + w + X))
  omega

end IBC

end LinearQuerySynthesis


import LinearQuerySynthesis.RandomSubcubic.WiredProduct

/-! Explicitly charge relocation of the operands of every emitted primitive.
All maps consume existing lists by pattern matching and cons directly into
a suffix. In particular chained calls need not copy a growing gate prefix. -/
namespace LinearQuerySynthesis.RandomSubcubic.WiredProduct
open SLC Exec Gen

def copyC : List ℕ → List Gt → Cnt (List Gt)
  | [], tail => pure tail
  | i::is, tail => do
    let rest ← copyC is tail
    (⟨copyPin i :: rest,2⟩ : Cnt _)

def moveC (b : ℕ) : Gt → Cnt Gt
  | .const z => pure (.const z)
  | .not i => do let j ← addN b i; pure (.not j)
  | .and i j => do let i' ← addN b i; let j' ← addN b j; pure (.and i' j')
  | .xor i j => do let i' ← addN b i; let j' ← addN b j; pure (.xor i' j')

def emitC (b : ℕ) : List Gt → List Gt → Cnt (List Gt)
  | [], tail => pure tail
  | g::gs, tail => do
    let g' ← moveC b g
    let r ← emitC b gs tail
    (⟨g'::r,1⟩ : Cnt _)

def linkC (b : ℕ) (pins : List ℕ) (gs tail : List Gt) : Cnt (List Gt) := do
  let r ← emitC b gs (.const 0 :: tail)
  copyC pins r

theorem copyC_spec (pins : List ℕ) (tail : List Gt) :
    (copyC pins tail).val=pins.map copyPin ++ tail ∧ (copyC pins tail).cost=2*pins.length := by
  induction pins with
  | nil => simp [copyC]
  | cons i is ih => simp [copyC,ih.1,ih.2,Nat.mul_succ]

theorem moveC_val (b : ℕ) (g : Gt) : (moveC b g).val = move b g := by cases g <;> rfl

private theorem moveC_cost {b Z : ℕ} (hb : b < 2^Z) (g : Gt) (hg : g.Reads (2^Z)) :
    (moveC b g).cost ≤ 2*cB Z := by
  cases g with
  | const _ => simp [moveC]
  | not i =>
    simp only [moveC,cost_bind,addN_cost,cost_pure,Nat.add_zero]
    have h := cN_le_cB hb hg
    omega
  | and i j | xor i j =>
    simp only [moveC,cost_bind,addN_cost,cost_pure,Nat.add_zero]
    have hi := cN_le_cB hb hg.1
    have hj := cN_le_cB hb hg.2
    omega

theorem emitC_spec {b Z : ℕ} (hb : b < 2^Z) (gs tail : List Gt)
    (hg : ∀ g∈gs, g.Reads (2^Z)) :
    (emitC b gs tail).val = gs.map (move b) ++ tail ∧
      (emitC b gs tail).cost ≤ gs.length*(2*cB Z+1) := by
  induction gs with
  | nil => simp [emitC]
  | cons g gs ih =>
    obtain ⟨hv,hc⟩ := ih (fun x hx => hg x (List.mem_cons_of_mem g hx))
    have hg' := moveC_cost hb g (hg g (by simp))
    constructor
    · simp [emitC,hv,moveC_val]
    · change (moveC b g).cost + ((emitC b gs tail).cost+1) ≤ (gs.length+1)*(2*cB Z+1)
      rw [Nat.add_mul,Nat.one_mul]
      omega

theorem linkC_spec {b Z : ℕ} (hb : b < 2^Z) (pins : List ℕ) (gs tail : List Gt)
    (wf : WF pins.length gs) (fits : pins.length+gs.length ≤ 2^Z) :
    (linkC b pins gs tail).val = link b pins gs ++ tail ∧
      (linkC b pins gs tail).cost ≤ gs.length*(2*cB Z+1)+2*pins.length := by
  have hget (g : Gt) (h : g ∈ gs) : g.Reads (2^Z) := by
    obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp h
    rw [←e]
    have hh := wf i hi
    cases e' : gs[i] with
    | const _ => trivial
    | not j =>
      rw [e'] at hh
      change j < _ at hh ⊢
      omega
    | and j k | xor j k =>
      rw [e'] at hh
      change j < _ ∧ k < _ at hh ⊢
      omega
  obtain ⟨hv,hc⟩ := emitC_spec hb gs (.const 0 :: tail) hget
  obtain ⟨hp,cp⟩ := copyC_spec pins (emitC b gs (.const 0::tail)).val
  constructor
  · rw [linkC,val_bind,hp,hv]
    simp [link]
  · simp only [linkC,cost_bind,cp]
    omega

/-- Counted conversion of an arbitrary set of local output indices into
parent indices. Even an out-of-range local output is the valid zero wire. -/
def portsC (b n : ℕ) : List ℕ → Cnt (List ℕ)
  | [] => pure []
  | i::is => do
    let t ← ltN i n
    let j ← addN b (if t then i else n)
    let rs ← portsC b n is
    (⟨j::rs,1⟩ : Cnt _)

theorem portsC_val (b n : ℕ) (ws : List ℕ) : (portsC b n ws).val = ws.map (port b n) := by
  induction ws with
  | nil => rfl
  | cons i is ih =>
    by_cases hi : i<n
    · simp [portsC,port,hi,ih,Nat.min_eq_left hi.le]
    · simp [portsC,port,hi,ih,Nat.min_eq_right (Nat.le_of_not_gt hi)]

theorem portsC_cost {b n Z : ℕ} (hb : b<2^Z) (hn : n<2^Z) (ws : List ℕ) (hw : Below (2^Z) ws) :
    (portsC b n ws).cost ≤ ws.length*(2*cB Z+1) := by
  induction ws with
  | nil => simp [portsC]
  | cons i is ih =>
    have hi := hw i List.mem_cons_self
    have hh := ih (fun u hu => hw u (List.mem_cons_of_mem _ hu))
    have h₁ := cN_le_cB hi hn
    have h₂ : cN b (if (decide (i<n)) = true then i else n) ≤ cB Z :=
      cN_le_cB hb (by split <;> assumption)
    change cN i n + (cN b (if decide (i<n) then i else n) + ((portsC b n is).cost + 1)) ≤ (is.length+1)*(2*cB Z+1)
    rw [Nat.add_mul,Nat.one_mul]
    omega

end LinearQuerySynthesis.RandomSubcubic.WiredProduct

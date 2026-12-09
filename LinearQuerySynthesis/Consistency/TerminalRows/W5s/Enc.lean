import LinearQuerySynthesis.Consistency.TerminalRows.W5s.CLib2
set_option autoImplicit false

/-!
An expression with *atoms* for its constants, variables and shift amounts (`SE`) has a fixed template
of atoms whose values are TwinLX's `encWE` of the expression instantiated in the
environment (`tmpl_ev`). The connector's two let-programs are written once as such expressions:

* `encIdx_twin`: `RecordTerminalIndex.es W d Q` (prefix counter by a loop, enable test, second index);
* `encPay_twin`: `[RecordTerminalPayload.payload W a Q B]`, from the powers `2^a`, `2^(5a)`.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace ConnTwin

open IBC IBC.LP SLC TwinRC TW5

/-! ## Expressions with atoms -/

inductive SE where
  | var (a : Atom)
  | cst (a : Atom)
  | add (a b : SE)
  | sub (a b : SE)
  | mul (a b : SE)
  | sar (a : SE) (c : Atom)

namespace SE

def size : SE → ℕ
  | .var _ => 0
  | .cst _ => 1
  | .add a b => a.size + b.size + 1
  | .sub a b => a.size + b.size + 1
  | .mul a b => a.size + b.size + 1
  | .sar a _ => a.size + 1

def inst (env : List ℤ) : SE → WExp
  | .var a => .var (a.ev env).toNat
  | .cst a => .cst (a.ev env)
  | .add a b => .add (a.inst env) (b.inst env)
  | .sub a b => .sub (a.inst env) (b.inst env)
  | .mul a b => .mul (a.inst env) (b.inst env)
  | .sar a c => .sar (a.inst env) (c.ev env).toNat

theorem size_inst (env : List ℤ) : ∀ e : SE, (e.inst env).size = e.size
  | .var _ => rfl
  | .cst _ => rfl
  | .add a b => by simp [inst, size, WExp.size, size_inst env a, size_inst env b]
  | .sub a b => by simp [inst, size, WExp.size, size_inst env a, size_inst env b]
  | .mul a b => by simp [inst, size, WExp.size, size_inst env a, size_inst env b]
  | .sar a _ => by simp [inst, size, WExp.size, size_inst env a]

/-- Variables and shift amounts are nonnegative. -/
def NN (env : List ℤ) : SE → Prop
  | .var a => 0 ≤ a.ev env
  | .cst _ => True
  | .add a b => a.NN env ∧ b.NN env
  | .sub a b => a.NN env ∧ b.NN env
  | .mul a b => a.NN env ∧ b.NN env
  | .sar a c => a.NN env ∧ 0 ≤ c.ev env

/-- Every atom is bound below level `k`. -/
def AtWS (k : ℕ) : SE → Prop
  | .var a => a.WS k
  | .cst a => a.WS k
  | .add a b => a.AtWS k ∧ b.AtWS k
  | .sub a b => a.AtWS k ∧ b.AtWS k
  | .mul a b => a.AtWS k ∧ b.AtWS k
  | .sar a c => a.AtWS k ∧ c.WS k

/-- The operand atom (`TwinLX.opd`). -/
def opd (d : ℕ) : SE → Atom
  | .var a => a
  | _ => .lit (-(d : ℤ))

theorem opd_ev (env : List ℤ) (d : ℕ) (e : SE) (h : e.NN env) :
    (opd d e).ev env = TwinLX.opd d (e.inst env) := by
  cases e <;> simp_all [opd, inst, TwinLX.opd, NN, Atom.ev]

theorem opd_ws {k d : ℕ} {e : SE} (h : e.AtWS k) : (opd d e).WS k := by
  cases e <;> first | exact h | trivial

/-- The template of `TwinLX.encWE`. -/
def tmpl : SE → List Atom
  | .var _ => []
  | .cst a => [.lit 1, a, .lit 0, .lit 0]
  | .add a b => a.tmpl ++ b.tmpl ++ [.lit 2, opd (1 + b.size) a, opd 1 b, .lit 0]
  | .sub a b => a.tmpl ++ b.tmpl ++ [.lit 3, opd (1 + b.size) a, opd 1 b, .lit 0]
  | .mul a b => a.tmpl ++ b.tmpl ++ [.lit 4, opd (1 + b.size) a, opd 1 b, .lit 0]
  | .sar a c => a.tmpl ++ [.lit 5, opd 1 a, c, .lit 0]

theorem tmpl_ev (env : List ℤ) : ∀ e : SE, e.NN env → e.tmpl.map (Atom.ev env) = TwinLX.encWE (e.inst env)
  | .var _, _ => rfl
  | .cst _, _ => rfl
  | .add a b, h => by
    simp only [tmpl, inst, TwinLX.encWE, List.map_append, tmpl_ev env a h.1, tmpl_ev env b h.2, List.map_cons,
      List.map_nil, opd_ev env _ a h.1, opd_ev env _ b h.2, size_inst, ev_lit_eq]
  | .sub a b, h => by
    simp only [tmpl, inst, TwinLX.encWE, List.map_append, tmpl_ev env a h.1, tmpl_ev env b h.2, List.map_cons,
      List.map_nil, opd_ev env _ a h.1, opd_ev env _ b h.2, size_inst, ev_lit_eq]
  | .mul a b, h => by
    simp only [tmpl, inst, TwinLX.encWE, List.map_append, tmpl_ev env a h.1, tmpl_ev env b h.2, List.map_cons,
      List.map_nil, opd_ev env _ a h.1, opd_ev env _ b h.2, size_inst, ev_lit_eq]
  | .sar a c, h => by
    simp only [tmpl, inst, TwinLX.encWE, List.map_append, tmpl_ev env a h.1, List.map_cons,
      List.map_nil, opd_ev env _ a h.1, ev_lit_eq, Int.toNat_of_nonneg h.2]

theorem ws_nil {k : ℕ} : ∀ y ∈ ([] : List Atom), y.WS k := by simp

theorem ws_cons {k : ℕ} {x : Atom} {l : List Atom} (hx : x.WS k) (hl : ∀ y ∈ l, y.WS k) :
    ∀ y ∈ x :: l, y.WS k := by
  intro y hy; rcases List.mem_cons.1 hy with rfl | hy
  · exact hx
  · exact hl y hy

theorem ws_append {k : ℕ} {l₁ l₂ : List Atom} (h₁ : ∀ y ∈ l₁, y.WS k) (h₂ : ∀ y ∈ l₂, y.WS k) :
    ∀ y ∈ l₁ ++ l₂, y.WS k := by
  intro y hy; rcases List.mem_append.1 hy with hy | hy
  · exact h₁ y hy
  · exact h₂ y hy

theorem ws4 {k : ℕ} {a b c d : Atom} (ha : a.WS k) (hb : b.WS k) (hc : c.WS k) (hd : d.WS k) :
    ∀ y ∈ [a, b, c, d], y.WS k :=
  ws_cons ha (ws_cons hb (ws_cons hc (ws_cons hd ws_nil)))

theorem tmpl_ws {k : ℕ} : ∀ e : SE, e.AtWS k → ∀ x ∈ e.tmpl, x.WS k
  | .var _, _ => ws_nil
  | .cst _, h => ws4 trivial h trivial trivial
  | .add a b, h => ws_append (ws_append (tmpl_ws a h.1) (tmpl_ws b h.2)) (ws4 trivial (opd_ws h.1) (opd_ws h.2) trivial)
  | .sub a b, h => ws_append (ws_append (tmpl_ws a h.1) (tmpl_ws b h.2)) (ws4 trivial (opd_ws h.1) (opd_ws h.2) trivial)
  | .mul a b, h => ws_append (ws_append (tmpl_ws a h.1) (tmpl_ws b h.2)) (ws4 trivial (opd_ws h.1) (opd_ws h.2) trivial)
  | .sar a _, h => ws_append (tmpl_ws a h.1) (ws4 trivial (opd_ws h.1) h.2 trivial)

end SE

/-- The template of an entry `e x` of a let-program (`TwinLX.encLE`). -/
def entT (e : SE) : List Atom := e.tmpl ++ [.lit 6, SE.opd 1 e, .lit 0, .lit 0]

theorem entT_ev (env : List ℤ) (e : SE) (h : e.NN env) :
    (entT e).map (Atom.ev env) = TwinLX.encLE (.e (e.inst env)) := by
  simp only [entT, List.map_append, SE.tmpl_ev env e h, List.map_cons, List.map_nil, SE.opd_ev env 1 e h,
    TwinLX.encLE, ev_lit_eq]

theorem entT_ws {k : ℕ} {e : SE} (h : e.AtWS k) : ∀ x ∈ entT e, x.WS k :=
  SE.ws_append (SE.tmpl_ws e h) (SE.ws4 trivial (SE.opd_ws h) trivial trivial)


end ConnTwin

end RandomSubcubic

end LinearQuerySynthesis

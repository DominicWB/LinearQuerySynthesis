import LinearQuerySynthesis.RandomSubcubic.RawOracleGate
import LinearQuerySynthesis.RandomSubcubic.WiredChainOracle

/-! Public constant and dynamic pins connecting the raw address decoder to the
root of the one-child circuit. Target/tape data may be hardwired into the
constant pins; the original parity mask is not an input to the word reader. -/
namespace LinearQuerySynthesis.RandomSubcubic.RootPins
open SLC WiredProduct ComplexWireChain
inductive Pin (W : ℕ)
  | zero | one | tag (i : Fin W) | reg (i : Fin W)

def pin {W : ℕ} (b : ℕ) (t r : List ℕ) : Pin W → ℕ
  | .zero => b
  | .one => b+1
  | .tag i => t.getD i.val 0
  | .reg i => r.getD i.val 0

def val {W : ℕ} (q r : ℕ) : Pin W → ZMod 2
  | .zero => 0
  | .one => 1
  | .tag i => digit W (q:ℤ) i
  | .reg i => digit W (r:ℤ) i

def code {W : ℕ} (ps : List (Pin W)) (q r : ℕ) (j : ℕ) :=
   if h : j<ps.length then val q r ps[j] else 0

def headG : List Gt := [.const 0,.const 1]

theorem headWf (b : ℕ) : WF b headG := by
  intro j h
  have hj : j<2 := h
  interval_cases j <;> trivial

private theorem idxBelow {b W : ℕ} {ws : List ℕ} (h : Below b ws) (he : ws.length=W)
    (i : Fin W) : ws.getD i.val 0 < b := by
  have hi : i.val<ws.length := he ▸ i.isLt
  rw [List.getD_eq_getElem _ _ hi]
  exact h _ (List.getElem_mem hi)

theorem pins {b W : ℕ} {ts rs : List ℕ} (ht : Below b ts) (hr : Below b rs)
    (lt : ts.length=W) (lr : rs.length=W) (ps : List (Pin W)) :
    Below (b+2) (ps.map (pin b ts rs)) := by
  intro y hy
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hy
  cases a with
  | zero => dsimp [pin]; omega
  | one => dsimp [pin]; omega
  | tag i => exact (idxBelow ht lt i).trans_le (by omega)
  | reg i => exact (idxBelow hr lr i).trans_le (by omega)

theorem input_code {b W : ℕ} {ts rs : List ℕ} (ht : Below b ts) (hr : Below b rs)
    (ps : List (Pin W)) (x : Mem) (q r : ℕ)
    (t : Holds x ts W (q:ℤ)) (s : Holds x rs W (r:ℤ)) :
    input (run x b headG) (ps.map (pin b ts rs))=code ps q r := by
  funext j
  by_cases hj : j<ps.length
  · have h' : j<(ps.map (pin b ts rs)).length := by simpa using hj
    simp only [input,dite_eq_left h',code,dite_eq_left hj,List.getElem_map]
    cases hp : ps[j] with
    | zero => exact run_cons_self x b _ _
    | one => exact run_cons_self (Function.update x b 0) (b+1) _ _
    | tag i => exact (run_lt x b headG (idxBelow ht t.1 i)).trans (word_digit t _ i.isLt)
    | reg i => exact (run_lt x b headG (idxBelow hr s.1 i)).trans (word_digit s _ i.isLt)
  · simp [input,code,hj]

end LinearQuerySynthesis.RandomSubcubic.RootPins

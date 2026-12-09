import LinearQuerySynthesis.RandomSubcubic.WiredEvaluation

/-! Given the separately supplied operand width `v` and gate count `G` alongside the emitted
gate bits `data` (`3 + 2v` bits per gate: a 3-bit tag and two `v`-bit operand wire indices)
and raw input address `a`, `evaluate v G data a` executes the straight-line circuit and
returns the last wire, including allocating the wire file and reading the answer. -/
namespace LinearQuerySynthesis.RandomSubcubic.EvaluateBit
open SLC Gen Exec ProductSerial WiredEvaluation

def width (k G : ℕ) := 3 + Nat.clog 2 (k+G+1)

def workspace (a : Cells) (G : ℕ) := a ++ Array.replicate G (0:ZMod 2)

theorem workspace_load (a : Cells) (G : ℕ) : load (workspace a G)=load a := by
  funext i
  by_cases h : i<a.size
  · simp [workspace,load,Array.getElem?_append_left h]
  · have h' : a.size ≤ i := by omega
    simp only [workspace,load,Array.getElem?_append_right h',Array.getElem?_replicate,
      Array.getElem?_eq_none (by omega : a.size ≤ i),Option.getD_none]
    split <;> rfl

theorem cubic (v : ℕ) : perGate v≤1024*(v+1)^3 := by
  unfold perGate readCharge cB
  ring_nf
  omega

def evaluate (v G : ℕ) (data : List Bool) (a : Cells) : Cnt (ZMod 2) := do
  let init : Cnt Cells := ⟨workspace a G,(a.size+G+1)*cB v⟩
  let work ← init
  let out ← stream v G a.size data work
  (⟨load out.1 (a.size+G-1),3*cB v⟩ : Cnt _)

theorem correct_cost (a : Cells) (gs : List Gt) (h : WF a.size gs) :
    let v := width a.size gs.length
    let ans := evaluate v gs.length (emit v gs).val a
    ans.val = run (load a) a.size gs (a.size+gs.length-1) ∧
    ans.cost≤(a.size+gs.length+4)*cB v + gs.length*(1024*(v+1)^3) := by
  let v := width a.size gs.length
  have hv : 3≤v := by dsimp [v,width]; omega
  have hh := Nat.le_pow_clog (by decide : 1<2) (a.size+gs.length+1)
  have fit : a.size+gs.length≤2^v := (by omega : a.size+gs.length≤2^Nat.clog 2 (a.size+gs.length+1)).trans
    (Nat.pow_le_pow_right (by decide) (by unfold v width; omega))
  have sz : (workspace a gs.length).size=a.size+gs.length := by simp [workspace]
  have cert := from_bits v a.size gs (workspace a gs.length) hv h sz.ge (sz ▸ fit)
  have cv := congrFun cert.1 (a.size+gs.length-1)
  rw [workspace_load] at cv
  refine ⟨cv,?_⟩
  change (a.size+gs.length+1)*cB v + ((stream v gs.length a.size (emit v gs).val (workspace a gs.length)).cost+3*cB v)≤_
  have bound := cert.2.2.trans (Nat.mul_le_mul_left _ (cubic v))
  calc _ ≤ (a.size+gs.length+1)*cB v + (gs.length*(1024*(v+1)^3)+3*cB v) := by omega
       _ = _ := by ring

end LinearQuerySynthesis.RandomSubcubic.EvaluateBit

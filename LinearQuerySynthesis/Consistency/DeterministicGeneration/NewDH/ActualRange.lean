import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ae.BcBridge
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ae.BcDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ae.Tool
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualCore
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Machine
import LinearQuerySynthesis.Consistency.Generation.Camp.W12g.A.Frame
import LinearQuerySynthesis.Consistency.Generation.Camp.W12g.F.Base
import LinearQuerySynthesis.Consistency.Generation.Camp.W12g.F.Macro
import LinearQuerySynthesis.Consistency.Generation.Camp.W12g.F.Step

set_option autoImplicit false

namespace LinearQuerySynthesis.IBC.D11G.GY.Block

open Exec Gen SLC Refined F1bW1i F1bW1l

/-- The raw leaf has no gates. Its output selector is exactly the identity on its first k inputs. -/
theorem range_output {s : St} {b a k Z v : ℕ}
    (ha : a < 2 ^ (Z+1)) (hb : b+40 < 2 ^ (Z+1)) (hk : k < 2 ^ Z)
    (hn : s.reg (b+9) = k) (hp : s.reg (b+12) = 0) (hx : s.reg (b+13) = 0) :
    ∃ s', W11aeT.Step (B1b.fillL b a 1) s s' ((k+1)*(4*W11aeT.U (Z+1) v)) ∧
      BCY.LSt s' a 0 (List.range k) ∧
      (∀ A, A ≠ a → s'.arr A = s.arr A) ∧
      (∀ j, j ≠ b+12 → j ≠ b+13 → s'.reg j = s.reg j) ∧ s'.out = s.out := by
  obtain ⟨s', st, wr, out⟩ := B1b.fillL_spec (Y := Z) (v := v) (p := 0) (x := 0)
    (d := 1) ha hb (by decide) hn hp hx (by simpa using hk) (by simpa using hk)
  refine ⟨s', st, BCY.lst_of_word ?_, wr.2.2, fun j h₁ h₂ => st.reg_fr ?_, out⟩
  · have hrange : List.range' 0 k 1 = List.range k := List.range_eq_range'.symm
    rw [hrange] at wr
    exact wr.1
  · simp [B1b.fillL, B1b.fillB, Prog.wregs, Ins.wregs, Dst.wregs, h₁, h₂]

end LinearQuerySynthesis.IBC.D11G.GY.Block

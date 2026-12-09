import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GStore
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.LoopM
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Machine

set_option autoImplicit false

namespace LinearQuerySynthesis.IBC.D11G.GLM
open Exec Gen SLC Refined Refined.YGen RandomSubcubic

theorem forM_same {p q : Prog} (h : p.run=q.run) (n r : ℕ) :
    (forM n r p).run=(forM n r q).run := by
  have hp : (Prog.seq p (opi .add r r 1)).run=(Prog.seq q (opi .add r r 1)).run := by
    funext s; simp only [Prog.run,h]
  funext s
  simp only [forM,Prog.run] at hp ⊢
  rw [hp]

theorem mapB_group (n r : ℕ) (p q b a : Prog) :
    (forM n r (.seq p (.seq q (.seq b a)))).run=(forM n r (.seq (.seq (.seq p q) b) a)).run := by
  apply forM_same
  funext s
  simp only [Prog.run, Nat.add_assoc]

end LinearQuerySynthesis.IBC.D11G.GLM

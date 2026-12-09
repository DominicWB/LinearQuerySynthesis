import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YTmpl
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11af.AsmY
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11af.DefsY
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ag.BcY.Cache
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ag.BcY.HypB
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ah.StmtYwH
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.BlockInputs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.JoinReadyRaw
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Machine
import LinearQuerySynthesis.Consistency.Generation.Camp.W1l.Defs

set_option autoImplicit false

namespace LinearQuerySynthesis.IBC.D11G.GY.Block
open Exec Gen SLC Refined Refined.XC RandomSubcubic F1bW1i F1bW1l F1bW1l.TwoW Refined.YGen

theorem step_of_three (p₁ : Lay → AT → G1 → ℕ → ℕ → Prog)
    (pE : Lay → AT → GC → ℕ → ℕ → Prog) (pH : Lay → AT → GC → NE → ℕ → ℕ → Prog) (K : ℕ)
    (hp : ∀ (Y : Lay) (F : Fx) (Zb : ℕ), HypB Y F 12 12 → F.Z ≤ Zb → F.sh = 0 → CacheRoom Y →
      (∀ a g L d, YTSpecY Y F Zb K (BCYc.crY Y F) (.bc1 a g) L d (p₁ Y a g L d)) ∧
      (∀ a g L d, YTSpecY Y F Zb K (BCYc.crY Y F) (.bcE a g) L d (pE Y a g L d)) ∧
      ∀ a g h L d, YTSpecY Y F Zb K (BCYc.crY Y F) (.bcH a g h) L d (pH Y a g h L d)) : F1bVYwH := by
  let bc : Lay → YT → ℕ → ℕ → Prog := fun Y x =>
    match x with
    | .bc1 a g => p₁ Y a g
    | .bcE a g => pE Y a g
    | .bcH a g h => pH Y a g h
    | .raw a k => raw Y a k
    | _ => fun _ _ => .skip
  apply GY.Hinted.f1bVYwH_of_four bc (max K 20000)
  intro Y F Zb H z sh room
  obtain ⟨b1, bE, bH⟩ := hp Y F Zb H z sh room
  exact ⟨fun a g L d => GY.YTSpecY.mono (Nat.le_max_left ..) (b1 a g L d),
    fun a g L d => GY.YTSpecY.mono (Nat.le_max_left ..) (bE a g L d),
    fun a g h L d => GY.YTSpecY.mono (Nat.le_max_left ..) (bH a g h L d),
    fun a k L d => GY.YTSpecY.mono (Nat.le_max_right ..) (raw_entry H room a k L d)⟩

end LinearQuerySynthesis.IBC.D11G.GY.Block

import LinearQuerySynthesis.Consistency.TerminalRows.TwinLX.P_TW19Main
import LinearQuerySynthesis.Consistency.TerminalRows.TwinLX.P_TW19PassCT
import LinearQuerySynthesis.Consistency.TerminalRows.TwinLX.P_TW19DispC
import LinearQuerySynthesis.Consistency.TerminalRows.TwinLX.P_TW19PassC
import LinearQuerySynthesis.Consistency.TerminalRows.TwinLX.P_TW19Reg
import LinearQuerySynthesis.Consistency.TerminalRows.TwinLX.P_TW19PassB
import LinearQuerySynthesis.Consistency.TerminalRows.TwinLX.P_TW19PassA
import LinearQuerySynthesis.Consistency.TerminalRows.TwinLX.P_TW19Rv
import LinearQuerySynthesis.Consistency.TerminalRows.TwinLX.P_TW19Prog
import LinearQuerySynthesis.Consistency.TerminalRows.TwinLX.P_TW19Math
import LinearQuerySynthesis.Consistency.TerminalPrep.TwinLX.Iface
import LinearQuerySynthesis.Consistency.TerminalPrep.TwinLX.P_TW9Pos
import LinearQuerySynthesis.Consistency.TerminalRows.TwinLX.P_TW19Stmt
import LinearQuerySynthesis.Consistency.TerminalRows.TwinLX.P_TW9Out
import LinearQuerySynthesis.Consistency.TerminalRows.TwinLX.P_TW9OutP
import LinearQuerySynthesis.Consistency.TerminalRows.TwinLX.P_TW9LE
import LinearQuerySynthesis.Consistency.TerminalRows.TwinLX.P_TW9Circ
import LinearQuerySynthesis.Consistency.TerminalRows.TwinLX.P_TW9CircC
import LinearQuerySynthesis.Consistency.TerminalRows.TwinLX.P_TW9CircR
import LinearQuerySynthesis.Consistency.TerminalRows.TwinLX.P_TW9CircK
import LinearQuerySynthesis.Consistency.TerminalRows.TwinLX.P_TW9CircS
import LinearQuerySynthesis.Consistency.TerminalRows.TwinLX.P_TW9CircP
import LinearQuerySynthesis.Consistency.TerminalRows.TwinLX.P_TW9CircM
import LinearQuerySynthesis.Consistency.TerminalPrep.TwinLX.P_TW9Kit
import LinearQuerySynthesis.Consistency.TerminalPrep.TW10.PhasePf
set_option autoImplicit false

/-! Supporting definitions and lemmas (`ph_out`, `lwordPhaseC_twin`). -/

namespace LinearQuerySynthesis

namespace TwinLX

open IBC IBC.LP IBC.LP.TW10L Elem Elem.GenQ SLC Refined Refined.LX Refined.RS TwinRC

namespace TW10

/-- **The numbered phase oracle** is the phase circuit of the numbered wire map, for an injective
numbering. -/
theorem ph_out {W : Type*} [DecidableEq W] (Wd K n G : ℕ) (inW : Fin (n * K) ↪ W)
    (pad : Fin n × Fin (Wd - K) → W) (work : Fin G → W) (dflt a : W) (xs : List LE) (o : ℕ × ℕ)
    (ν : W → ℕ) (hν : Function.Injective ν) :
    phaseC (lwordPos Wd K (fB inW pad work ν) (ν dflt)) (n * Wd) (lwcirc Wd n (lletsProg n xs))
      (lpo Wd n xs o) (ν a) = ECirc.map ν (lwordPhaseC Wd K inW pad work dflt a xs o) := by
  have h := RS.GenA2.NatW.lwordPhaseC_map ⟨ν, hν⟩ Wd K inW pad work dflt a xs o
  exact h.symm

/-- **The phase oracle of a let-program with word inputs**, numbered by an injective `ν`. -/
theorem lwordPhaseC_twin : ∃ (T : LProg) (C j : ℕ), ∀ (W : Type*) [DecidableEq W]
    (Wd K n G : ℕ) (inW : Fin (n * K) ↪ W) (pad : Fin n × Fin (Wd - K) → W) (work : Fin G → W)
    (dflt a : W) (xs : List LE) (o : ℕ × ℕ) (ν : W → ℕ) (aD aP aW aX : ℕ),
    IsTwin T 13 (fun ys M => ys = [(Wd : ℤ), (K : ℤ), (n : ℤ), (G : ℤ), ((ν dflt : ℕ) : ℤ),
        ((ν a : ℕ) : ℤ), (aD : ℤ), (aP : ℤ), (aW : ℤ), (aX : ℤ), ((encLEs xs).length : ℤ),
        (o.1 : ℤ), (o.2 : ℤ)] ∧
        HeapAt M aD (encL (List.ofFn fun d : Fin (n * K) => ν (inW d))) ∧
        HeapAt M aP (encL ((List.finRange n).flatMap fun i =>
          (List.finRange (Wd - K)).map fun j => ν (pad (i, j)))) ∧
        HeapAt M aW (encL (List.ofFn fun g : Fin G => ν (work g))) ∧
        HeapAt M aX (encLEs xs) ∧
        LLetsOK xs n ∧ 1 ≤ Wd ∧ o.1 < n + xs.length ∧ o.2 < Wd ∧ Function.Injective ν)
      (fun _ _ => encC (ECirc.map ν (lwordPhaseC Wd K inW pad work dflt a xs o)))
      (fun _ => C * (n * Wd + Wd + G + (encLEs xs).length + 1) ^ j) (fun _ => C) := by
  obtain ⟨TL, CL, hL⟩ := TW9.lcircLE_twin_of TW19.lletsProg_twin
  obtain ⟨TO, CO, hO⟩ := TW9.lprogOut_twin_of TW19.lletsProg_twin TW19.lletsReg_twin
  obtain ⟨TW, CW, hW⟩ := TW9.lwordPos_twin
  obtain ⟨TP, CP, hP⟩ := phase_twin
  refine ⟨phP TL TO TW TP, 200 * (1 + CL + CO + CW + CP) ^ 2, 3,
    fun W _ Wd K n G inW pad work dflt a xs o ν aD aP aW aX => ?_⟩
  refine TW10L.IsTwin.monoP (ph_core hL hO hW hP Wd K n G inW pad work dflt a xs o ν
    aD aP aW aX) ?_ ?_ (fun _ _ _ _ => le_rfl) ?_
  · rintro ys M - ⟨rfl, hD, hPd, hWk, hX, hok, hW1, ho1, ho2, -⟩
    exact ⟨⟨hok, hW1, ho1, ho2⟩, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, hD⟩, ⟨rfl, hPd⟩, ⟨rfl, hWk⟩,
      ⟨rfl, hX⟩, rfl, rfl, rfl, trivial⟩
  · rintro ys M - ⟨-, -, -, -, -, -, -, -, -, hν⟩
    rw [ph_out Wd K n G inW pad work dflt a xs o ν hν]
  · intro _ _ _ _
    have h2 : 1 + CL + CO + CW + CP ≤ (1 + CL + CO + CW + CP) ^ 2 := Nat.le_self_pow (by norm_num) _
    show CL + CO + CW + CP + 5 ≤ 200 * (1 + CL + CO + CW + CP) ^ 2
    omega


end TW10

end TwinLX

end LinearQuerySynthesis


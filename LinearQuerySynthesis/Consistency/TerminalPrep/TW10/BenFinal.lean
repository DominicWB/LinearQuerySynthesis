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
import LinearQuerySynthesis.Consistency.TerminalPrep.TW10.BenPf
set_option autoImplicit false

/-! Supporting definitions and lemmas (`ben_out`, `lwordBen_twin`). -/

namespace LinearQuerySynthesis

namespace TwinLX

open IBC IBC.LP IBC.LP.TW10L Elem Elem.GenQ SLC Refined Refined.LX Refined.RS TwinRC

namespace TW10

/-- **The numbered lowered Bennett circuit** is the lowered Bennett circuit of the numbered wire
map, for an injective numbering. -/
theorem ben_out {W : Type*} [DecidableEq W] (Wd K n m G : ℕ) (inW : Fin (n * K) ↪ W)
    (outW : Fin m ↪ W) (pad : Fin n × Fin (Wd - K) → W) (work : Fin G → W) (dflt : W)
    (xs : List LE) (o : Fin m → ℕ × ℕ) (ν : W → ℕ) (hν : Function.Injective ν) :
    RCirc.lower (bennett (lwordPos Wd K (fB inW pad work ν) (ν dflt)) (n * Wd)
      (lwcirc Wd n (lletsProg n xs)) (lB Wd n xs o outW ν)) =
      ECirc.map ν (RCirc.lower (lwordBenRC Wd K inW outW pad work dflt xs o)) := by
  rw [RCirc.lower_map hν]
  have h := RS.GenA2.NatW.lwordBenRC_map ⟨ν, hν⟩ Wd K inW outW pad work dflt xs o
  exact (congrArg RCirc.lower h).symm

/-- **The lowered Bennett circuit of a let-program with word inputs**, numbered by an injective
`ν`. -/
theorem lwordBen_twin : ∃ (T : LProg) (C j : ℕ), ∀ (W : Type*) [DecidableEq W]
    (Wd K n m G : ℕ) (inW : Fin (n * K) ↪ W) (outW : Fin m ↪ W) (pad : Fin n × Fin (Wd - K) → W)
    (work : Fin G → W) (dflt : W) (xs : List LE) (o : Fin m → ℕ × ℕ) (ν : W → ℕ)
    (aD aP aW aO aX aQ : ℕ),
    IsTwin T 13 (fun ys M => ys = [(Wd : ℤ), (K : ℤ), (n : ℤ), (m : ℤ), (G : ℤ), ((ν dflt : ℕ) : ℤ),
        (aD : ℤ), (aP : ℤ), (aW : ℤ), (aO : ℤ), (aX : ℤ), ((encLEs xs).length : ℤ), (aQ : ℤ)] ∧
        HeapAt M aD (encL (List.ofFn fun d : Fin (n * K) => ν (inW d))) ∧
        HeapAt M aP (encL ((List.finRange n).flatMap fun i =>
          (List.finRange (Wd - K)).map fun j => ν (pad (i, j)))) ∧
        HeapAt M aW (encL (List.ofFn fun g : Fin G => ν (work g))) ∧
        HeapAt M aO (encL (List.ofFn fun j : Fin m => ν (outW j))) ∧
        HeapAt M aX (encLEs xs) ∧ HeapAt M aQ (encPr (List.ofFn o)) ∧
        LLetsOK xs n ∧ 1 ≤ Wd ∧ (∀ q, (o q).1 < n + xs.length ∧ (o q).2 < Wd) ∧
        Function.Injective ν)
      (fun _ _ => encC (ECirc.map ν (RCirc.lower (lwordBenRC Wd K inW outW pad work dflt xs o))))
      (fun _ => C * (n * Wd + Wd + m + G + (encLEs xs).length + 1) ^ j) (fun _ => C) := by
  obtain ⟨TL, CL, hL⟩ := TW9.lcircLE_twin_of TW19.lletsProg_twin
  obtain ⟨TO, CO, hO⟩ := TW9.lprogOut_twin_of TW19.lletsProg_twin TW19.lletsReg_twin
  obtain ⟨TW, CW, hW⟩ := TW9.lwordPos_twin
  obtain ⟨TB, CB, hB⟩ := bennett_twin
  refine ⟨benP TL TO TW TB, 200 * (1 + CL + CO + CW + CB) ^ 2, 3,
    fun W _ Wd K n m G inW outW pad work dflt xs o ν aD aP aW aO aX aQ => ?_⟩
  refine TW10L.IsTwin.monoP (ben_core hL hO hW hB Wd K n m G inW outW pad work dflt xs o ν
    aD aP aW aO aX aQ) ?_ ?_ (fun _ _ _ _ => le_rfl) ?_
  · rintro ys M - ⟨rfl, hD, hP, hWk, hOw, hX, hQ, hok, hW1, ho, -⟩
    exact ⟨⟨hok, hW1, ho⟩, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, hD⟩, ⟨rfl, hP⟩, ⟨rfl, hWk⟩,
      ⟨rfl, hOw⟩, ⟨rfl, hX⟩, rfl, ⟨rfl, hQ⟩, trivial⟩
  · rintro ys M - ⟨-, -, -, -, -, -, -, -, -, -, hν⟩
    rw [ben_out Wd K n m G inW outW pad work dflt xs o ν hν]
  · intro _ _ _ _
    have h1 : 1 ≤ (1 + CL + CO + CW + CB) ^ 2 := Nat.one_le_pow _ _ (by omega)
    have h2 : 1 + CL + CO + CW + CB ≤ (1 + CL + CO + CW + CB) ^ 2 := Nat.le_self_pow (by norm_num) _
    show CL + CO + CW + CB + 5 ≤ 200 * (1 + CL + CO + CW + CB) ^ 2
    omega


end TW10

end TwinLX

end LinearQuerySynthesis


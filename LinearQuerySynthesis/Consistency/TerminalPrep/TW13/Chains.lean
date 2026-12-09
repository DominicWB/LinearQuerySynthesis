import LinearQuerySynthesis.Consistency.TerminalPrep.TW13.Params
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

/-!
Each chain copies its inputs (twins over `[n, p]`) to the heap and calls one component twin (following the chain
style): `on_chain` (TwinRC `onWs_twin`), `look_chain` (a lookup entry, `outH_twin`), `flip_chain`
(the flag flip), `ben_chain` (TwinLX `lwordBen_twin`), `rnd_chain` (TwinRC `roundW_twin`),
`phs_chain` (TwinLX `lwordPhaseC_twin`), `adj_chain` (`adjC_twin`).
-/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

namespace TW13

open IBC IBC.LP Exec Gen Elem Elem.GenQ NumL SLC Refined.LX TwinRC TwinLX PrepGW Refined.CoefG

/-! ### Component twin predicates (`OnT`, `BenT`, `PhsT`, `RndT`, wire type in `Type`) -/

/-- The body of TwinRC's `onWs_twin`. -/
def OnT (T : LProg) (C : ℕ) : Prop :=
  ∀ (k : ℕ) (w : List OG) (ρ : Fin k → ℕ) (aT aW : ℕ),
    IsTwin T 4 (fun xs m => xs = [(k : ℤ), (aT : ℤ), (aW : ℤ), (w.length : ℤ)] ∧
        HeapAt m aT (encL (List.ofFn ρ)) ∧ HeapAt m aW (encOGL w))
      (fun _ _ => encC (ECirc.map ρ (onWs fun _ : Fin k => w)))
      (fun _ => C * ((k + 1) * (w.length + 1))) (fun _ => C)

/-- The body of TwinLX's `lwordBen_twin` at `W : Type`. -/
def BenT (T : LProg) (C j : ℕ) : Prop :=
  ∀ (W : Type) [DecidableEq W]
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
        HeapAt M aX (encLEs xs) ∧ HeapAt M aQ (TwinRC.encPr (List.ofFn o)) ∧
        LLetsOK xs n ∧ 1 ≤ Wd ∧ (∀ q, (o q).1 < n + xs.length ∧ (o q).2 < Wd) ∧
        Function.Injective ν)
      (fun _ _ => encC (ECirc.map ν (RCirc.lower (lwordBenRC Wd K inW outW pad work dflt xs o))))
      (fun _ => C * (n * Wd + Wd + m + G + (encLEs xs).length + 1) ^ j) (fun _ => C)

theorem benT_ex : ∃ (T : LProg) (C j : ℕ), BenT T C j := lwordBen_twin.{0}

/-- The body of TwinLX's `lwordPhaseC_twin` at `W : Type`. -/
def PhsT (T : LProg) (C j : ℕ) : Prop :=
  ∀ (W : Type) [DecidableEq W]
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
      (fun _ => C * (n * Wd + Wd + G + (encLEs xs).length + 1) ^ j) (fun _ => C)

theorem phsT_ex : ∃ (T : LProg) (C j : ℕ), PhsT T C j := lwordPhaseC_twin.{0}

/-- The body of TwinRC's `roundW_twin`. -/
def RndT (T : LProg) (C : ℕ) : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (r : ℕ)
    (cw : Fin (2 * r + 5) ↪ X) (k : PK) (ρ : Wg X r → ℕ) (aC aG : ℕ),
    IsTwin T 4 (fun xs m => xs = [(r : ℤ), (pkN k : ℤ), (aC : ℤ), (aG : ℤ)] ∧
        HeapAt m aC (tblC cw ρ) ∧ HeapAt m aG (tblG ρ) ∧ Function.Injective ρ)
      (fun _ _ => encC (ECirc.map ρ (roundW cw k)))
      (fun _ => C * (r + 1)) (fun _ => C)

end TW13

end GenA2

end RS

end Refined

end LinearQuerySynthesis

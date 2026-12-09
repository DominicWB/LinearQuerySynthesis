import LinearQuerySynthesis.Consistency.TerminalPrep.W3j.Iface
import LinearQuerySynthesis.Consistency.TerminalPrep.W3f.Copies
import LinearQuerySynthesis.Consistency.GenA2ExDefs
import LinearQuerySynthesis.Consistency.TerminalPrep.W3i.TwinDefs
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

/-! Definitions and lemmas for `LinearQuerySynthesis.Consistency.TerminalPrep.TwinNum.IDefs` (`stPoolParts`, `prmV`, `NPTwin`). -/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

open IBC IBC.LP Elem Elem.GenQ NatW PrepGW

/-! ### The values -/

section Vals

variable (n p : ℕ)

/-- **The cards of the seven parts of the stage pool** `StPoolX` at the chain's parameters, in its
summand order: the degree test, the preparation, the mixed exchange, the decoder exchange, the binary
exchange, the output-port test, the input-port test. -/
noncomputable def stPoolParts : List ℕ :=
  [Enum.card (LX.LDtA (estar (Prm.L n p)) (Prm.K₁ n p)),
    Enum.card (PrepA (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)),
    Enum.card (LX.LPMixA (ppW (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3))
      (Prm.K₁ n p) (Prm.K₁ n p) (Nat.clog 2 (Prm.L n p + 1))),
    Enum.card (LX.LPDecA (ppW (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3))),
    Enum.card (LX.LBsA (Prm.K₁ n p)),
    Enum.card (LX.LPtA (nOutX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)
      (Prm.L n p) (fieldDeg n) (Prm.K₁ n p)) 0),
    Enum.card (LX.LPtA (nInX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)
      (Prm.L n p) (fieldDeg n) (Prm.K₁ n p)) (Prm.K₁ n p))]

/-- **The scalar vector of the chain.** Index: `0` `J`, `1` `L`, `2` `K₁`, `3` `D`, `4` `qQ`, `5` `Kh`,
`6` `rCh`, `7` `KE`, `8` `d₀`, `9` `fieldDeg n`, `10` `estar L`, `11` `Enum.card (EWXE n p)`,
`12` `Enum.card (WRE n p 0)` (the terminal wires `TWrX`), `13` `Enum.card` of the terminal pool
`TPoolX`, `14` `Enum.card` of the stage pool `StPoolX`, `15` `Enum.card (WPE n p)`, `16` `Enum.card` of
the reference `QA (rCh n p) (Prm.L n p)`, `17` `nOutX`, `18` `nInX`, `19` `Nat.size J` (the depth
field), `20` `∑_{u < L} e_{u+1}`, then `21 … 27` the seven entries of `stPoolParts`. -/
noncomputable def prmV : List ℤ :=
  [(Prm.J n : ℤ), Prm.L n p, Prm.K₁ n p, Prm.D n p, Prm.qQ n p, Prm.Kh n p, rCh n p, KE n p,
    Prm.d₀ n, fieldDeg n, estar (Prm.L n p), Enum.card (EWXE n p), Enum.card (WRE n p 0),
    Enum.card (TPoolX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)),
    Enum.card (StPoolX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p)
      (fieldDeg n) (Prm.K₁ n p)),
    Enum.card (WPE n p), Enum.card (QA (rCh n p) (Prm.L n p)),
    nOutX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p) (fieldDeg n)
      (Prm.K₁ n p),
    nInX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p) (fieldDeg n)
      (Prm.K₁ n p),
    Nat.size (Prm.J n), (eusL (Prm.L n p)).sum] ++ encL (stPoolParts n p)


variable (i : ℕ)


end Vals

/-! ### The twins over `[n, p]` -/

/-- A twin over `[n, p]` writing `v n p`. -/
def NPTwin (v : ℕ → ℕ → List ℤ) : Prop :=
  ∃ (T : LProg) (C j : ℕ), ∀ (n p : ℕ),
    IsTwin T 2 (fun xs _ => xs = [(n : ℤ), (p : ℤ)]) (fun _ _ => v n p)
      (fun _ => C * (n + p + 1) ^ j) (fun _ => C * (n + p + 1))


end GenA2

end RS

end Refined

end LinearQuerySynthesis

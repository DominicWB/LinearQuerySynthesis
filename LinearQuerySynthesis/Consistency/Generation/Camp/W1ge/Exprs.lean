import LinearQuerySynthesis.Consistency.Generation.Camp.W1ge.Loops
import LinearQuerySynthesis.Refined.GenCostG

set_option autoImplicit false

/-!
The writers keep a block of registers (`b25`, then `acc, jj, tt, t`):

  `oc₀, n, p, J, d₀ | y, i, X₀, X₁, X₂ | aMr n p i (11) | j, oc, r₁, r₂ | acc, jj, tt, t`

with `y` the entry, `i = y / M`, `j = y % M`, `X_k = itS n (J - i - k)` (truncated), `oc = oc i` (the first
entry of level `i + 1`, carried from entry to entry), `r₁ = oRd (L + 1)`, `r₂ = oRd j` (the bases of the rounds of
the decoder of level `i + 1`, by a loop over the rounds), `acc, jj, tt, t` the registers of that loop.

Every number the writers compute is one of the package's expressions `Gen.AE` over a prefix of the block,
reflected by `ae_def` / `aeL_def` (value by `rfl`). The round loop never forms `2^j`: `tt j = min s (L / 2^j)` is
evaluated as `min s (L / 2^{min (size L) j})` (`div_pow_min`), so every number of the rounds stays below
`2^{O(vA2)}`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W1ge

open Exec Gen Gen.AE Gen.PrmC SLC Refined Refined.XC RandomSubcubic GenS Refined.Bin W1jB

/-! ### The block -/

/-- The global atoms: `oc₀ = oc 0`, `n`, `p`, `J`, `d₀`. -/
def gL (n p : ℕ) : List ℕ := [WireR.oc n p (RS.rCh n p) 0, n, p, Prm.J n, Prm.d₀ n]

/-- The first ten registers of the block. -/
def p10 (n p y i : ℕ) : List ℕ :=
  gL n p ++ [y, i, itS n (Prm.J n - i), itS n (Prm.J n - i - 1), itS n (Prm.J n - i - 1 - 1)]

/-- The first twenty-five registers of the block. -/
def b25 (n p y i j oc r1 r2 : ℕ) : List ℕ := p10 n p y i ++ PrmC.aMr n p i ++ [j, oc, r1, r2]

theorem gL_length (n p : ℕ) : (gL n p).length = 5 := rfl
theorem p10_length (n p y i : ℕ) : (p10 n p y i).length = 10 := rfl
theorem aMr_length (n p i : ℕ) : (PrmC.aMr n p i).length = 11 := rfl
theorem b25_length (n p y i j oc r1 r2 : ℕ) : (b25 n p y i j oc r1 r2).length = 25 := rfl

/-! ### The setup: the global atoms and the widths (atoms `[n, p, J, d₀]`) -/

ae_def oc0E (n p : ℕ) : ([n, p, Prm.J n, Prm.d₀ n]) ↦ (WireR.nIn n p (RS.rCh n p) + 3)

/-- The global atoms from `[n, p, J, d₀]`. -/
def gE : List AE := [oc0E, .atom 0, .atom 1, .atom 2, .atom 3]

theorem oc0_eq (n p : ℕ) : WireR.oc n p (RS.rCh n p) 0 = WireR.nIn n p (RS.rCh n p) + 3 := rfl

theorem gE_val (n p : ℕ) : gE.map (AE.eval [n, p, Prm.J n, Prm.d₀ n]) = gL n p := by
  simp only [gE, List.map_cons, List.map_nil, gL, oc0_eq, oc0E_val]; rfl

/-! ### The level atoms -/

/-- `J - i`, `J - i - 1`, `J - i - 2` (truncated) over `gL ++ [y, i]`. -/
aeL_def uE (n p y i : ℕ) : (gL n p ++ [y, i]) ↦ [Prm.J n - i, Prm.J n - i - 1, Prm.J n - i - 1 - 1]

/-- `aMr n p i` over the registers `n, p, J, d₀, y, i, X₀, X₁, X₂`. -/
def amE : List AE :=
  [.atom 0, .atom 1, .atom 2, .lit 0, .atom 3, .atom 5, .atom 6, .div (.atom 7) (.lit 128), .atom 7,
    .div (.atom 8) (.lit 128), .lit 0]


theorem amE_val {n p y i : ℕ} (hi : i < Prm.J n) :
    amE.map (AE.eval [n, p, Prm.J n, Prm.d₀ n, y, i, itS n (Prm.J n - i), itS n (Prm.J n - i - 1),
      itS n (Prm.J n - i - 1 - 1)]) = PrmC.aMr n p i := by
  rw [_root_.LinearQuerySynthesis.IBC.W1z.aMr_eq hi]; rfl

/-! ### `L + 1` -/

ae_def lp1E (n p : ℕ) : (gL n p) ↦ (Prm.L n p + 1)

/-! ### The rounds: `tt` without `2^j` -/

theorem div_pow_min (L j : ℕ) : L / 2 ^ j = L / 2 ^ (min (Nat.size L) j) := by
  rcases le_total j (Nat.size L) with h | h
  · rw [min_eq_right h]
  · rw [min_eq_left h]
    have h1 : L < 2 ^ Nat.size L := Nat.lt_size_self L
    have h2 : 2 ^ Nat.size L ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) h
    rw [Nat.div_eq_of_lt h1, Nat.div_eq_of_lt (lt_of_lt_of_le h1 h2)]

/-- `min s (L / 2^{min (size L) j})` from expressions of `s`, `L`, `j`. -/
def ttS (es eL ej : AE) : AE := .min es (.div eL (.pw2 (.min (.size eL) ej)))

theorem ttS_eval (es eL ej : AE) (as : List ℕ) :
    (ttS es eL ej).eval as = min (es.eval as) (eL.eval as / 2 ^ (min (Nat.size (eL.eval as)) (ej.eval as))) :=
  rfl

theorem tt_eq (n p i j : ℕ) :
    (PrmC.dP0 n p i).tt j = min (Prm.s n (i + 1)) (Prm.L n p / 2 ^ (min (Nat.size (Prm.L n p)) j)) := by
  show min (Prm.s n (i + 1)) (Prm.L n p / 2 ^ j) = _
  rw [div_pow_min]

/-- `L` over the 27 registers up to `jj`. -/
ae_def lE27 (n p y i j oc r1 r2 acc jj : ℕ) : (b25 n p y i j oc r1 r2 ++ [acc, jj]) ↦ (Prm.L n p)

/-- **`tt jj`** over the 27 registers up to `jj` (atom `17` is `s (i + 1)`, atom `26` is `jj`). -/
def ttE : AE := ttS (.atom 17) lE27 (.atom 26)

theorem ttE_val (n p y i j oc r1 r2 acc jj : ℕ) :
    ttE.eval (b25 n p y i j oc r1 r2 ++ [acc, jj]) = (PrmC.dP0 n p i).tt jj := by
  rw [ttE, ttS_eval, lE27_val, tt_eq]; rfl

/-- **`nRd jj`** over the 28 registers up to `tt jj`. -/
ae_def nrdE (n p y i j oc r1 r2 acc jj : ℕ) :
    (b25 n p y i j oc r1 r2 ++ [acc, jj, (PrmC.dP0 n p i).tt jj]) ↦ ((PrmC.dP0 n p i).nRd jj)

/-- `acc + t`, `jj + 1`, and the copy of `acc`. -/
def addE : AE := .add (.atom 25) (.atom 28)
def incE : AE := .add (.atom 26) (.lit 1)
def cpyE : AE := .atom 25

/-- The number of entries `nE i` of level `i + 1` (for its static bound). -/
ae_def nEE (n p y i j oc r2 : ℕ) : (b25 n p y i j oc (PrmC.oRdL n p i) r2) ↦ (WireR.nE n p (RS.rCh n p) i)

/-! ### The tables of the rounds (`M = L + 2`) -/

ae_def rdI (n p y : ℕ) : (gL n p ++ [y]) ↦ (y / (Prm.L n p + 2))
ae_def rdJ (n p y : ℕ) : (gL n p ++ [y]) ↦ (y % (Prm.L n p + 2))
ae_def rdLen (n p : ℕ) : ([n, p, Prm.J n, Prm.d₀ n]) ↦ (Prm.J n * (Prm.L n p + 2))
ae_def rdUpd (n p y i j oc r2 : ℕ) : (b25 n p y i j oc (PrmC.oRdL n p i) r2) ↦
  (if j + 1 = Prm.L n p + 2 then oc + WireR.nE n p (RS.rCh n p) i else oc)

/-- Table `2`: `oRd j` (atom `24`). -/
ae_def rd2E (n p y i j oc : ℕ) : (b25 n p y i j oc (PrmC.oRdL n p i) ((PrmC.dP0 n p i).oRd j)) ↦
  ((PrmC.dP0 n p i).oRd j)

/-- `L` over the 25 registers. -/
ae_def lE25 (n p y i j oc r1 r2 : ℕ) : (b25 n p y i j oc r1 r2) ↦ (Prm.L n p)

/-- Table `3`: `tt j` (atom `17` is `s (i + 1)`, atom `21` is `j`). -/
def rd3E : AE := ttS (.atom 17) lE25 (.atom 21)

theorem rd3E_val (n p y i j oc r1 r2 : ℕ) :
    rd3E.eval (b25 n p y i j oc r1 r2) = (PrmC.dP0 n p i).tt j := by
  rw [rd3E, ttS_eval, lE25_val, tt_eq]; rfl

/-- Table `4`: `oc + 4 + L m + oRd j`. -/
ae_def rd4E (n p y i j oc : ℕ) : (b25 n p y i j oc (PrmC.oRdL n p i) ((PrmC.dP0 n p i).oRd j)) ↦
  (oc + 4 + Prm.L n p * fieldDeg n + (PrmC.dP0 n p i).oRd j)

/-! ### The tables of the levels (`M = 1`) -/

ae_def lvI (n p y : ℕ) : (gL n p ++ [y]) ↦ (y / 1)
ae_def lvJ (n p y : ℕ) : (gL n p ++ [y]) ↦ (y % 1)
ae_def lvLen (n p : ℕ) : ([n, p, Prm.J n, Prm.d₀ n]) ↦ (Prm.J n * 1)
ae_def lvUpd (n p y i j oc r2 : ℕ) : (b25 n p y i j oc (PrmC.oRdL n p i) r2) ↦
  (if j + 1 = 1 then oc + WireR.nE n p (RS.rCh n p) i else oc)

end W1ge

end IBC

end LinearQuerySynthesis

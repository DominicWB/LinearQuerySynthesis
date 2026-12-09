import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Interfaces
import LinearQuerySynthesis.Refined.GenParC

set_option autoImplicit false

/-!
The first stage's chain runs over the `J` levels with environments that change per level
(`Gen.PrmC.chEnvsOf (Gen.PrmC.lvDs n p)`), and a fixed program reads an environment only from fixed array
blocks (`EnvAt`), so A1 reloads each level's seven environments into the same seven blocks inside its level
loop. The levels run from `J - 1` down to `0` (`GenS.LvT.chC`).

`lvEnv n p i κ` is the `κ`-th environment of level `i` in the step order of A1 (`selX`, `lvAdX`, `phX`,
`stAdX`, `childAX`/`childBX`, `cholX`, then the adapter `chAdX`). The phase environment is **cut to its one
table** (`cut1`): the package's `envLZ` repeats the phase table at every table index, so the uncut
environment satisfies no `EnvAt … T` (whose tables from `T` on are zero); `PhT.phX` reads table `0` only.
`lvNum n p i j` are the eight offsets of level `i` (`sh`, `inC (i + 1)`, `len`, `nZ`, `oB`, `nW`, `oA`, `oG`).

Statement only; no proof in this file.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W1k

open Exec Gen SLC Refined Refined.XC RandomSubcubic

/-- An environment cut to its table `0` (integer tables `t ≥ 1` zero). -/
def cut1 (E : Env) : Env := { E with tz := fun t j => if t = 0 then E.tz 0 j else 0 }

/-- The seven environments of level `i` of the chain, in the step order of A1. -/
def lvEnv (n p i : ℕ) : ℕ → Env
  | 0 => ((PrmC.chEnvsOf (PrmC.lvDs n p)).lv i).Esel
  | 1 => ((PrmC.chEnvsOf (PrmC.lvDs n p)).lv i).Elad
  | 2 => cut1 ((PrmC.chEnvsOf (PrmC.lvDs n p)).lv i).st.Eph
  | 3 => ((PrmC.chEnvsOf (PrmC.lvDs n p)).lv i).st.Ead
  | 4 => ((PrmC.chEnvsOf (PrmC.lvDs n p)).lv i).st.Ech
  | 5 => ((PrmC.chEnvsOf (PrmC.lvDs n p)).lv i).st.Ecl
  | _ => (PrmC.chEnvsOf (PrmC.lvDs n p)).Ead i

/-- The eight offsets of level `i` of the chain. -/
def lvNum (n p i : ℕ) : ℕ → ℕ
  | 0 => (PrmC.chEnvsOf (PrmC.lvDs n p)).sh i
  | 1 => (PrmC.chEnvsOf (PrmC.lvDs n p)).inC (i + 1)
  | 2 => (PrmC.chEnvsOf (PrmC.lvDs n p)).len i
  | 3 => ((PrmC.chEnvsOf (PrmC.lvDs n p)).lv i).nZ
  | 4 => ((PrmC.chEnvsOf (PrmC.lvDs n p)).lv i).oB
  | 5 => ((PrmC.chEnvsOf (PrmC.lvDs n p)).lv i).st.nW
  | 6 => ((PrmC.chEnvsOf (PrmC.lvDs n p)).lv i).st.oA
  | _ => ((PrmC.chEnvsOf (PrmC.lvDs n p)).lv i).st.oG

/-- **The level loader.** From `n, p` in registers `0, 1`, level `i < J` in register `b`, and the seven
blocks from `g` (each `2 + 2T` arrays) zero or holding level `i + 1`, it writes level `i`'s seven
environments into the blocks and its eight offsets into registers `b + 1, …, b + 8`; it keeps the registers
below `b` and the arrays below `a` outside the blocks; time `K (p + 1)^k N² (n + 1)^k` per level. -/
def EnvGenLv (g T : ℕ) : Prop :=
  ∃ (P : ℕ → ℕ → Prog) (K k : ℕ), ∀ b a, 16 ≤ b → g + 7 * (2 + 2 * T) ≤ a → 4 ≤ g →
    ∀ (n p i : ℕ), i < Prm.J n →
      Triple (fun s => s.reg 0 = n ∧ s.reg 1 = p ∧ s.reg b = i ∧
          ((∀ A, g ≤ A → A < g + 7 * (2 + 2 * T) → ∀ j, s.arr A j = 0) ∨
            (i + 1 < Prm.J n ∧ ∀ κ < 7, EnvAt s (g + κ * (2 + 2 * T)) T (lvEnv n p (i + 1) κ))))
        (P b a)
        (fun s s' => (∀ κ < 7, EnvAt s' (g + κ * (2 + 2 * T)) T (lvEnv n p i κ)) ∧
          (∀ j < 8, s'.reg (b + 1 + j) = (lvNum n p i j : ℤ)) ∧ (∀ j < b, s'.reg j = s.reg j) ∧
          ∀ A < a, (A < g ∨ g + 7 * (2 + 2 * T) ≤ A) → s'.arr A = s.arr A)
        (K * (p + 1) ^ k * ((2 ^ n) ^ 2 * (n + 1) ^ k))

end W1k

end IBC

end LinearQuerySynthesis

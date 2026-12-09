import LinearQuerySynthesis.Consistency.Generation.CampW9a.ColSize
import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW10h.UC3
import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW10h.EvalA2
import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW10g.A1
import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW10f.TableRB
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Statements
import LinearQuerySynthesis.Consistency.Generation.Camp.D4.ExactSize
import LinearQuerySynthesis.Consistency.Generation.CampD10.Statements

/-!
The gate list of `WireB.oracleCircB n p r U_in T C` has the size of its stages plus `3`. Each stage is bounded at the precision `rCh`:

`WireB.oracleCircB_length_le` is the pointwise form with explicit constants (stronger: one `n`, one
input, no family); the target `WireB.oracleCircB_table` follows.
-/

set_option autoImplicit false

namespace LinearQuerySynthesis

namespace Refined

namespace XC

open SLC

/-! ### The word compiler: at most `32 W²` gates per instruction, for every program -/

/-- **One compiled instruction at a word length `W ≥ 1` costs at most `32 W²` gates** (a product
`≤ 6 W²`, a quotient `8 W² + 6 W + 2`, a square root `≤ 9 W² + 21 W + 2`, every other one `≤ 6 W`). -/
theorem insCost_le_sq : type_of% @_root_.LinearQuerySynthesis.Refined.XC.insCost_le_sq' :=
  @_root_.LinearQuerySynthesis.Refined.XC.insCost_le_sq'

/-- **A compiled program at a word length `W ≥ 1` costs at most `32 W²` gates per instruction.** -/
theorem progCost_le_sq_length (W : ℕ) (hW : 1 ≤ W) :
    ∀ prog : List XIns, progCost W prog ≤ 32 * W ^ 2 * prog.length
  | [] => by simp [progCost]
  | ins :: is => by
    have h1 := insCost_le_sq W hW ins
    have h2 := progCost_le_sq_length W hW is
    simp only [progCost, List.map_cons, List.sum_cons, List.length_cons] at h2 ⊢
    rw [Nat.mul_succ]
    omega

/-- A compiled let-program has one instruction per node (as `GenX.xletsComp_length`). -/
theorem xletsComp_length_size : ∀ (xs : List XE) (env : ℕ → ℕ) (t k : ℕ),
    (xletsComp xs env t k).1.length = xletsSize xs
  | [], _, _, _ => rfl
  | x :: xs, env, t, k => by
    rw [xletsComp, List.length_append, XE.comp_length, xletsComp_length_size xs]
    simp [xletsSize]

/-- **The circuit of a let-program of size `S` at a word length `W ≥ 1` has at most `2 + 32 W² S`
gates**, for every program (the length clause of `xletCirc_spec`/`xletCirc_of_fix` without their
range and fixed-point hypotheses: the size of the compiled circuit does not depend on the values). -/
theorem xwcirc_length_le_size (W nIn : ℕ) (xs : List XE) (hW : 1 ≤ W) :
    (xwcirc W nIn (xletsProg nIn xs)).length ≤ 2 + 32 * W ^ 2 * xletsSize xs := by
  rw [xwcirc_length]
  have h := progCost_le_sq_length W hW (xletsProg nIn xs)
  have hl : (xletsProg nIn xs).length = xletsSize xs := xletsComp_length_size xs id nIn nIn
  rw [hl] at h
  omega

end XC

/-! ### The first stage and the permutation stage in table form, for every input -/

open XC Bin

/-- The gates of the first stage, for every input matrix: `2 + 32 W_h² · size`. (The package's
`WireP.prog_circuit` gives the same bound under `AddrP.Adm`.) -/
theorem WireM.gates1_length_le (n p r : ℕ)
    (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))) :
    (WireM.gates1 n p r Uin).length ≤
      2 + 32 * PrmB.Wh n p ^ 2 * xletsSize (WireP.prog n p r (AddrP.Mtop n p Uin)) := by
  have hW : 1 ≤ PrmB.Wh n p := by have := AddrP.Wh_ge n p; omega
  simp only [WireM.gates1, WireM.wordCirc, List.length_map]
  exact XC.xwcirc_length_le_size _ _ _ hW

/--  **The first stage in table form for EVERY input matrix and every `n`**. -/
theorem WireM.gates1_table_any (n p : ℕ)
    (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))) :
    (WireM.gates1 n p (RS.rCh n p) Uin).length ≤ (32 * 11182 ^ 2 * 1800000 + 2) * IBC.SA2 n p :=
  UC3.table_of (Bin.PrmB.Wh_le n p) (WireM.gates1_length_le n p (RS.rCh n p) Uin)
    (UC3.prog_size_table n p (RS.rCh n p) (AddrP.Mtop n p Uin))


/--  **The permutation stage in table form for every `n`**. -/
theorem WireQ.circQ_table_K (n p : ℕ) :
    (WireQ.circQ n p).length ≤ (32 * 11182 ^ 2 * 1800000 + 2) * IBC.SA2 n p := by
  have hW : 1 ≤ WireQ.Wq n p := by show 1 ≤ PrmB.Wh n p; have := AddrP.Wh_ge n p; omega
  exact UC3.table_of (Bin.PrmB.Wh_le n p) (XC.xwcirc_length_le_size _ _ _ hW)
    (UC3.progQ_size_table n p)

/-! ### The assembled circuit -/

namespace WireB

open SLC SLC.WExp XC Exec Bin

variable {n p r : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}

/-- **Pointwise table-size bound (`oracleCircB_length_le`, explicit constants)**: for one `n`, `p`, one input matrix
(no admissibility) and any slots, if the terminal slot, the column slot and the row stage have at most
`K_T S`, `K_C S`, `K_R S` gates, the assembled circuit has at most `(2 K₀ + K_T + K_C + K_R + 3) S`,
`K₀ = 32 · 11182² · 1800000 + 2` (first and permutation stages). -/
theorem oracleCircB_length_le (n p : ℕ)
    (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))) (T C : Slot) {KT KC KR : ℕ}
    (hT : T.circ.length ≤ KT * IBC.SA2 n p) (hC : C.circ.length ≤ KC * IBC.SA2 n p)
    (hR : (WireRB.circRB n p (RS.rCh n p)).length ≤ KR * IBC.SA2 n p) :
    (oracleCircB n p (RS.rCh n p) Uin T C).gates.length ≤
      (2 * (32 * 11182 ^ 2 * 1800000 + 2) + KT + KC + KR + 3) * IBC.SA2 n p := by
  rw [oracleCircB_length]
  have h1 := WireM.gates1_table_any n p Uin
  have hQ := WireQ.circQ_table_K n p
  have hS := WireS.SA2_pos n p
  generalize (32 * 11182 ^ 2 * 1800000 + 2) = K0 at h1 hQ ⊢
  have e : (2 * K0 + KT + KC + KR + 3) * IBC.SA2 n p =
      K0 * IBC.SA2 n p + K0 * IBC.SA2 n p + KT * IBC.SA2 n p + KC * IBC.SA2 n p +
        KR * IBC.SA2 n p + 3 * IBC.SA2 n p := by ring
  rw [e]
  omega

/-- **Eq. (A.9) table bound for `oracleCircB` (`oracleCircB_table`)** (`oracle_synthesis_10-12-26.tex:875-878`)
for any terminal and column slots in table form, for every input matrix (using `WireM.gates1_table_any`,
`WireQ.circQ_table_K`, and `XC.xwcirc_length` without admissibility; downstream all-size forms are
`gates1_table_all` and `circQ_table_all` in `Generation.Camp.W12h.C2All`). -/
theorem oracleCircB_table (T C : ℕ → ℕ → Slot)
    (hT : ∃ K : ℕ, ∀ n p : ℕ, 1 ≤ n → (T n p).circ.length ≤ K * IBC.SA2 n p)
    (hC : ∃ K : ℕ, ∀ n p : ℕ, 1 ≤ n → (C n p).circ.length ≤ K * IBC.SA2 n p) :
    ∃ K : ℕ, ∀ (n p : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))),
      1 ≤ n → (oracleCircB n p (RS.rCh n p) Uin (T n p) (C n p)).gates.length ≤ K * IBC.SA2 n p := by
  obtain ⟨KT, hKT⟩ := hT
  obtain ⟨KC, hKC⟩ := hC
  obtain ⟨KR, hKR⟩ := WireRB.circRB_table
  exact ⟨_, fun n p Uin hn =>
    oracleCircB_length_le n p Uin (T n p) (C n p) (hKT n p hn) (hKC n p hn) (hKR n p hn)⟩

end WireB

end Refined

end LinearQuerySynthesis

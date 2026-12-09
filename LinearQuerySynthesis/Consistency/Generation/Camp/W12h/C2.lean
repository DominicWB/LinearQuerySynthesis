import LinearQuerySynthesis.Consistency.Generation.Camp.W1m.C2Inter
import LinearQuerySynthesis.Consistency.Generation.Camp.D12.GenV

set_option autoImplicit false

/-!
# The generation time of Theorem A.2, `O(S v²)`, through `GenOfV`

The environment generators, level loading, numbers and sources at `BdA2` enter through the fields
`tmpl`, `src`, `nums` of `TStageInV` and `dec`, `ad`, `lv`, `nums` of `CoreInV`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W12h

open Exec Gen SLC Refined Refined.XC RandomSubcubic Refined.GenS Refined.Bin

/-- **`log SA2 = O(vA2)`**: `C · SA2 n p + n + p < 2^((C + 3) · vA2 n p)` for all `n`, `p`. -/
theorem size_lt_pow_vA2 (C n p : ℕ) : C * SA2 n p + n + p < 2 ^ ((C + 3) * vA2 n p) := by
  have hv : 2 ^ vA2 n p = 2 * 2 ^ n * 2 ^ Nat.clog 2 (n + p + 3) := by
    unfold vA2; rw [pow_add, pow_add, pow_one]
  have hm : n + p + 3 ≤ 2 ^ Nat.clog 2 (n + p + 3) := Nat.le_pow_clog (by norm_num) (n + p + 3)
  have ha : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hS : SA2 n p ≤ (2 ^ n * (n + p + 3)) ^ 3 := by
    unfold SA2
    have h1 : 2 ^ n + p ≤ 2 ^ n * (n + p + 3) := by nlinarith
    have h2 : n + p + 1 ≤ n + p + 3 := by omega
    calc (2 ^ n) ^ 2 * (2 ^ n + p) * (n + p + 1) ^ 2
        ≤ (2 ^ n) ^ 2 * (2 ^ n * (n + p + 3)) * (n + p + 3) ^ 2 := by gcongr
      _ = (2 ^ n * (n + p + 3)) ^ 3 := by ring
  generalize 2 ^ Nat.clog 2 (n + p + 3) = q at hv hm
  generalize hX : 2 ^ n * (n + p + 3) = X at hS
  have hX1 : 1 ≤ X := by rw [← hX]; nlinarith
  have hnp : n + p ≤ X ^ 3 := by
    have : n + p ≤ X := by rw [← hX]; nlinarith
    calc n + p ≤ X := this
      _ ≤ X ^ 3 := Nat.le_self_pow (by norm_num) X
  have hx : 2 * X ≤ 2 ^ vA2 n p := by rw [hv, ← hX]; nlinarith
  have hC2 : C + 1 < 2 ^ (C + 3) := by
    have := Nat.lt_two_pow_self (n := C + 3)
    omega
  calc C * SA2 n p + n + p ≤ (C + 1) * X ^ 3 := by nlinarith
    _ < 2 ^ (C + 3) * X ^ 3 := Nat.mul_lt_mul_of_pos_right hC2 (pow_pos (by omega) 3)
    _ ≤ 2 ^ (C + 3) * X ^ (C + 3) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hX1 (by omega))
    _ = (2 * X) ^ (C + 3) := by rw [mul_pow]
    _ ≤ (2 ^ vA2 n p) ^ (C + 3) := Nat.pow_le_pow_left hx _
    _ = 2 ^ ((C + 3) * vA2 n p) := by rw [← pow_mul, mul_comm]

/--
 **Theorem A.2's generation time `O(S v²)`** from the generic composition `GenOfV` at `Zw = vA2`, `Bd = BdA2`, the first-stage inputs
`CoreInV`, the four later-stage inputs `TStageInV` (terminal slot `STA`, column slot `SCA`, row stage `SRB`,
permutation stage `SQ`), `GenOfV`'s width side condition at `vA2`, and `|GwG| + HwG ≤ C · SA2` for `n ≥ 1`.
-/
theorem genA2_time_oracleCircB_of (hG : D12.GenOfV) {T : ℕ}
    (hcore : D12.CoreInV D12.BdA2 vA2 T)
    (hT : D12.TStageInV D12.BdA2 vA2 W1m.STA T) (hC : D12.TStageInV D12.BdA2 vA2 W1m.SCA T)
    (hR : D12.TStageInV D12.BdA2 vA2 W1m.SRB T) (hQ : D12.TStageInV D12.BdA2 vA2 W1m.SQ T)
    (hw : ∃ c : ℕ, ∀ (n p : ℕ) (Uin : UM n p), AddrP.Adm n p Uin →
      (W1k.GwG W1m.STA W1m.SCA W1m.SRB W1m.SQ n p Uin).length +
        W1k.HwG W1m.STA W1m.SCA W1m.SRB W1m.SQ n p Uin + n + p < 2 ^ (c * vA2 n p))
    (hlen : ∃ C : ℕ, ∀ (n p : ℕ) (Uin : UM n p), 1 ≤ n → AddrP.Adm n p Uin →
      (W1k.GwG W1m.STA W1m.SCA W1m.SRB W1m.SQ n p Uin).length +
        W1k.HwG W1m.STA W1m.SCA W1m.SRB W1m.SQ n p Uin ≤ C * SA2 n p) :
    GenTimeA2 (fun n p => Refined.Bin.OW.width n p (Refined.RS.rCh n p))
      (fun n p Uin => (Refined.WireB.oracleCircB n p (Refined.RS.rCh n p) Uin
        (Refined.WireBA.termSlotA n p (Refined.RS.rCh n p))
        (Refined.WireBA.colSlotA n p (Refined.RS.rCh n p))).gates) :=
  D12.genA2_of_genStmtV W1m.STA W1m.SCA W1m.SRB W1m.SQ _
    (hG D12.BdA2 vA2 T W1m.STA W1m.SCA W1m.SRB W1m.SQ hcore hT hC hR hQ hw)
    (fun n p Uin _ _ => (W1m.GwB_eq n p Uin).symm) hlen

/-- **Stronger input form**: one size bound `|GwG| + HwG ≤ C · SA2` for EVERY `n` (and admissible input)
gives both `GenOfV`'s width side condition (`size_lt_pow_vA2`) and the `n ≥ 1` bound. -/
theorem genA2_time_oracleCircB_of_size (hG : D12.GenOfV) {T : ℕ}
    (hcore : D12.CoreInV D12.BdA2 vA2 T)
    (hT : D12.TStageInV D12.BdA2 vA2 W1m.STA T) (hC : D12.TStageInV D12.BdA2 vA2 W1m.SCA T)
    (hR : D12.TStageInV D12.BdA2 vA2 W1m.SRB T) (hQ : D12.TStageInV D12.BdA2 vA2 W1m.SQ T)
    (hsz : ∃ C : ℕ, ∀ (n p : ℕ) (Uin : UM n p), AddrP.Adm n p Uin →
      (W1k.GwG W1m.STA W1m.SCA W1m.SRB W1m.SQ n p Uin).length +
        W1k.HwG W1m.STA W1m.SCA W1m.SRB W1m.SQ n p Uin ≤ C * SA2 n p) :
    GenTimeA2 (fun n p => Refined.Bin.OW.width n p (Refined.RS.rCh n p))
      (fun n p Uin => (Refined.WireB.oracleCircB n p (Refined.RS.rCh n p) Uin
        (Refined.WireBA.termSlotA n p (Refined.RS.rCh n p))
        (Refined.WireBA.colSlotA n p (Refined.RS.rCh n p))).gates) := by
  obtain ⟨C, hCs⟩ := hsz
  refine genA2_time_oracleCircB_of hG hcore hT hC hR hQ ⟨C + 3, fun n p Uin hA => ?_⟩
    ⟨C, fun n p Uin _ hA => hCs n p Uin hA⟩
  have h1 := hCs n p Uin hA
  have h2 := size_lt_pow_vA2 C n p
  omega




end W12h

end IBC

end LinearQuerySynthesis

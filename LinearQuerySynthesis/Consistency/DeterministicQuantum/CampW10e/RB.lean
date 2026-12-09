import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW10e.RowW
import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW10a.FixB
import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW10b.LevBRange
import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW10e.RowWS
import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW10e.WireRS1
import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW10e.WireRS2
import LinearQuerySynthesis.Consistency.Generation.AFExtra.OkB
import LinearQuerySynthesis.Consistency.Generation.AFExtra.RowLayout
import LinearQuerySynthesis.Consistency.Generation.Camp.D4.ExactSize
import LinearQuerySynthesis.Consistency.Generation.Camp.D4.Statements
import LinearQuerySynthesis.Consistency.Generation.CampD10.Statements
import LinearQuerySynthesis.Consistency.PromiseAddrLeafW

/- Supporting definitions and lemmas (`blksWB_fix_of`, `blkWB_fix_of`, `GRS_fixB_w`, `mem_blksWB`, `allIn_RB_w`, `GRS_fixB`, ...). -/


/-!
## RB: the row stage with the bit-level decoder

* **`WireRB.progRB_length`**: the length of `WireRS.progRS` (`LevB_length`: the decoder keeps its length);
* **`WireRB.progRB_ok`**: every entry reads earlier words only (`progRS_ok` with `LevB_ok`);
* **`WireRB.GRS_fixB`**: the values `WireRS.GRS` of the row stage are a fixed point of `progRB`, at the
 operator tolerance `AddrP.AdmW`: block by block, the words outside the decoders are those of `progRS`
 (`GRS_blk`), and the decoder words have the values of the old ones (`LIn.LevB_fix`, with the decoder-input bounds `WireRS.dec_LInS_w` at every level under `AddrP.AdmW`, via `WireR.G_grid_w`);
* **`WireRB.stage_circuitRB`**: the compiled program computes these values, with the exact gate count of the
 word compiler (`xletCirc_of_fix`, `xletCirc_below` with `progRB_ok`, `GRS_fixB`, the input ranges
 `WireRS.inp_rangeRS_w` and the word-range bounds `allIn_RB_w` under `AddrP.AdmW`, combining the non-decoder row words with `LIn.LevB_allIn` for the
 decoder words).
-/

set_option autoImplicit false

namespace LinearQuerySynthesis

namespace Refined

namespace WireRB

open SLC SLC.WExp XC Exec Bin


section Params

open FbC CholE Matrix ChainC Decoder WireR WireRS

variable (n p r : ℕ)


end Params

/-!  ### The values of the row stage are a fixed point of the new program -/

section Fix

open FbC CholE Matrix ChainC Decoder WireR WireRS

variable {n p r : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}
  (a : Fin (OW.width n p r) → ZMod 2)

/--
 A fixed point of every block below `j` is a fixed point of their concatenation (the converse of
`blksWS_fix`).
-/
theorem blksWB_fix_of {W : ℕ} {G : ℕ → ℤ} :
    ∀ j, (∀ i < j, XIsFix (blkWB n p r W i) G (oc n p r i)) →
      XIsFix (blksWB n p r W j) G (nIn n p r + 3)
  | 0, _ => fun j hj => absurd hj (by simp [blksWB])
  | j + 1, h => by
    simp only [blksWB]
    refine xIsFix_append.2 ⟨blksWB_fix_of j fun i hi => h i (by omega), ?_⟩
    rw [blksWB_length]
    exact h j (by omega)

/-- **A block of the new program from the old block and the bit-level decoder**: the block of level
`i + 1` of `progRB` differs from that of `progRS` only in its decoder words, which sit at the same
positions (`Lev_length`, `LevB_length`). -/
theorem blkWB_fix_of {W i : ℕ} {G : ℕ → ℤ} (h : XIsFix (blkWS n p r W i) G (oc n p r i))
    (hd : IsFix ((AddrR.dP n p W i).LevB (gB n p r i) (oDe n p r i)) G (oDe n p r i)) :
    XIsFix (blkWB n p r W i) G (oc n p r i) := by
  have hdl := DecC.DPar.Lev_length (AddrR.dP n p W i) (gB n p r i) (oDe n p r i)
  have hdlB := DecC.DPar.LevB_length (AddrR.dP n p W i) (gB n p r i) (oDe n p r i)
  have e1 : oc n p r i + [XE.e (vrE n p r W i), XE.e (mrE n p r i), XE.e (arE n p r i),
      XE.e (qrE n p r i)].length = oDe n p r i := rfl
  unfold blkWS at h
  unfold blkWB
  obtain ⟨h1, h2⟩ := xIsFix_append.1 h
  obtain ⟨-, h4⟩ := xIsFix_append.1 h2
  rw [List.length_map, hdl] at h4
  refine xIsFix_append.2 ⟨h1, xIsFix_append.2 ⟨?_, ?_⟩⟩
  · rw [e1]
    intro j hj
    rw [List.length_map] at hj
    simpa only [List.getElem_map, XE.eval] using hd j hj
  · rw [List.length_map, hdlB]
    exact h4

/-- Auxiliary specification `GRS_fixB_w`. -/
theorem GRS_fixB_w (hA : AddrP.AdmW n p Uin) :
    XIsFix (progRB n p r) (GRS n p r Uin a) (nIn n p r) := by
  obtain ⟨h1, -, h3⟩ := GRS_parts (Uin := Uin) a
  have hlen := blksWB_length n p r (WWrS n p r) (Prm.J n)
  have hB : XIsFix (blksWB n p r (WWrS n p r) (Prm.J n)) (GRS n p r Uin a) (nIn n p r + 3) :=
    blksWB_fix_of (Prm.J n) fun i hi =>
      blkWB_fix_of (GRS_blk (Uin := Uin) a hi) (dec_LInS_w a hA hi).LevB_fix
  unfold progRB
  refine xIsFix_append.2 ⟨h1, xIsFix_append.2 ⟨hB, ?_⟩⟩
  intro j hj
  simp only [List.length_singleton] at hj
  obtain rfl : j = 0 := by omega
  have e : nIn n p r + [XE.e (preN n p r), XE.e (preM n p r), XE.e (preA n p r)].length +
      (blksWB n p r (WWrS n p r) (Prm.J n)).length + 0 = outR n p r := by
    rw [show [XE.e (preN n p r), XE.e (preM n p r), XE.e (preA n p r)].length = 3 from rfl,
      Nat.add_zero, hlen]
  rw [e]
  exact h3

end Fix

/-!  ### The ranges of the entries (under `AddrP.AdmW`, with `LIn.LevB_allIn` for the decoders) -/

section Ranges

open FbC CholE Matrix ChainC WireR WireRS

variable {n p r : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}
  (a : Fin (OW.width n p r) → ZMod 2)

theorem mem_blksWB {W : ℕ} {e : XE} : ∀ j, e ∈ blksWB n p r W j → ∃ i < j, e ∈ blkWB n p r W i
  | 0, h => by simp [blksWB] at h
  | j + 1, h => by
    simp only [blksWB, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨i, hi, hm⟩ := mem_blksWB j h
      exact ⟨i, by omega, hm⟩
    · exact ⟨j, by omega, h⟩

/-- **Every entry of the row stage is in range**, and the preconditions hold. -/
theorem allIn_RB_w (hA : AddrP.AdmW n p Uin) :
    ∀ y ∈ progRB n p r, y.AllIn (WWrS n p r) (GRS n p r Uin a) ∧ y.Pre (GRS n p r Uin a) := by
  intro y hy
  unfold progRB at hy
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with (rfl | rfl | rfl) | hy | rfl
  · exact ⟨preN_allInS a, trivial⟩
  · exact ⟨preM_allInS a, trivial⟩
  · exact ⟨preA_allInS a, trivial⟩
  · obtain ⟨i, hi, hm⟩ := mem_blksWB (n := n) (p := p) (r := r) _ hy
    have hi' : i < Prm.J n := hi
    unfold blkWB at hm
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hm
    rcases hm with (rfl | rfl | rfl | rfl) | ⟨x, hx, rfl⟩ | hm | rfl
    · exact ⟨vr_allInS a hi', trivial⟩
    · exact ⟨mr_allInS a hi', trivial⟩
    · exact ⟨ar_allInS a hi', trivial⟩
    · exact ⟨qr_allInS_w a hA hi', trivial⟩
    · exact ⟨(dec_LInS_w a hA hi').LevB_allIn (Rl_ltS hi') x hx, trivial⟩
    · obtain ⟨x₁, V⟩ := row_valid a i (WWrS n p r)
      exact (row_setupS_w a hA hi').allIn_pre V (htARS (n := n) (p := p) (r := r)) (hWrRS i)
        (Kt_le n p r) (by show 1 ≤ tDw n p r; unfold tDw; omega) (hmaskRS a i) y hm
    · exact ⟨sel_allInRS_w a hA hi', trivial⟩
  · exact ⟨fin_allInRS_w a hA, trivial⟩
end Ranges

/-!  ### The targets -/

variable {n p r : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}


/--
 INTERFACE: **the values `WireRS.GRS` of the row stage are a fixed point of the new
program** (block by block: `WireRS.GRS_fix`, and `LIn.LevB_fix` with `WireRS.dec_LInS_w`), at the operator
tolerance `AdmW` (the proofs at `Adm`, ported with `_w` lemmas; the `Adm` form follows by
`AddrP.Adm.admW`).
-/
theorem GRS_fixB (hA : AddrP.AdmW n p Uin) (a : Fin (OW.width n p r) → ZMod 2) :
    XIsFix (progRB n p r) (WireRS.GRS n p r Uin a) (WireR.nIn n p r) := by
  exact GRS_fixB_w a hA

/--
 INTERFACE: **the circuit of the new row stage computes the values `WireRS.GRS`** (so its
output agrees with `WireRS.GRS_out_w` under `AdmW`), with the exact gate count of the word compiler.
Proof: `xletCirc_of_fix`, `xletCirc_below` with `progRB_ok`, `GRS_fixB`, and the ranges of `allIn_RB_w`
(using `LIn.LevB_allIn` for the decoder entries).
-/
theorem stage_circuitRB (hA : AddrP.AdmW n p Uin) (a : Fin (OW.width n p r) → ZMod 2) :
    WF (WireR.nIn n p r * WireRS.WWrS n p r) (circRB n p r) ∧
      (∀ u < WireR.nIn n p r + (progRB n p r).length,
        Holds (run (inBits (WireRS.WWrS n p r) (WireR.nIn n p r) (WireRS.GRS n p r Uin a))
          (WireR.nIn n p r * WireRS.WWrS n p r) (circRB n p r)) (outWRB n p r u) (WireRS.WWrS n p r)
          (WireRS.GRS n p r Uin a u)) ∧
      (∀ u < WireR.nIn n p r + (progRB n p r).length,
        Below (WireR.nIn n p r * WireRS.WWrS n p r + (circRB n p r).length) (outWRB n p r u)) ∧
      (circRB n p r).length =
        2 + XC.progCost (WireRS.WWrS n p r) (xletsProg (WireR.nIn n p r) (progRB n p r)) := by
  have hW : 1 ≤ WireRS.WWrS n p r := by have := WireRS.WWrS_lin n p r; omega
  have hin : ∀ u < WireR.nIn n p r, InRange (WireRS.WWrS n p r) (WireRS.GRS n p r Uin a u) :=
    fun u hu => WireRS.inp_rangeRS_w a hA hu
  obtain ⟨c1, c2, -⟩ := xletCirc_of_fix hW (progRB_ok n p r) (x := WireRS.GRS n p r Uin a)
    (fun _ _ => rfl) hin (GRS_fixB hA a) (allIn_RB_w a hA)
  exact ⟨c1, c2, xletCirc_below hW (progRB_ok n p r) hin (GRS_fixB hA a) (allIn_RB_w a hA),
    XC.xwcirc_length _ _ _⟩

end WireRB

end Refined

end LinearQuerySynthesis

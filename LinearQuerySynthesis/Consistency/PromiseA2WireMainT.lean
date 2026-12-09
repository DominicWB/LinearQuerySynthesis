import LinearQuerySynthesis.Consistency.PromiseAddrLeafW
import LinearQuerySynthesis.Refined.WireMainT
import LinearQuerySynthesis.Consistency.PromiseA2WireProg

/-! # Theorem A.2 under the operator tolerance: the declarations of `Refined/WireMainT.lean` re-threaded -/

/-! ## `LinearQuerySynthesis.Refined.WireMainT` re-threaded at `tolW` -/
/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
set_option autoImplicit false

namespace LinearQuerySynthesis

namespace Refined

namespace WireM

open SLC SLC.WExp XC Exec Bin

section Frame

variable (n p r : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)))

end Frame

section C1

variable {n p r : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}
  (a : Fin (OW.width n p r) → ZMod 2)

/-- **The first stage on its word circuit**: the wire `relocW t` holds wire `t` of the word
circuit on the input words. -/
theorem w1run_reloc_w (hA : AddrP.AdmW n p Uin) (t : ℕ) :
    w1run n p r Uin a (relocW (PrmB.Wh n p) (WireP.nIn n p r * PrmB.Wh n p) (WireP.nIn n p r) t) =
      run (inBits (PrmB.Wh n p) (WireP.nIn n p r) (WireP.inp n p r a))
        (WireP.nIn n p r * PrmB.Wh n p) (wordCirc n p r Uin) t := by
  obtain ⟨c1, -, -⟩ := WireP.prog_circuit_w a hA
  have hne : 0 < (wordCirc n p r Uin).length := by simp [wordCirc, xwcirc]
  have h0 : (wordCirc n p r Uin)[0] = Gt.const 0 := rfl
  have hx : ∀ i < WireP.nIn n p r, WireP.inp n p r a i = 0 ∨ WireP.inp n p r a i = 1 :=
    fun i hi => by rw [← WireP.G_inp (Uin := Uin) a hi]; exact WireP.G_bit01 a hi
  unfold w1run inW gates1
  rw [inp_eq a]
  exact run_relocate (gs := wordCirc n p r Uin) Wh_pos c1 hne h0 (WireP.inp n p r a) hx t

/-- The values of the first stage are in range. -/
theorem G_range_w (hA : AddrP.AdmW n p Uin) {u : ℕ}
    (hu : u < WireP.nIn n p r + (WireP.prog n p r (AddrP.Mtop n p Uin)).length) :
    InRange (PrmB.Wh n p) (WireP.G n p r Uin a u) := by
  by_cases h : u < WireP.nIn n p r
  · rw [WireP.G_inp a h]; exact WireP.inp_range a u
  · obtain ⟨j, rfl⟩ : ∃ j, u = WireP.nIn n p r + j := ⟨u - WireP.nIn n p r, by omega⟩
    have hj : j < (WireP.prog n p r (AddrP.Mtop n p Uin)).length := by omega
    rw [WireP.G_fix_w a hA j hj]
    exact ChainC.xe_inRange ((WireP.prog_allIn_w a hA _ (List.getElem_mem hj)).1)

/-- **The bits of the variable words of the first stage.** -/
theorem c1_bit_w (hA : AddrP.AdmW n p Uin) {u : ℕ}
    (hu : u < WireP.nIn n p r + (WireP.prog n p r (AddrP.Mtop n p Uin)).length)
    {b : ℕ} (hb : b < PrmB.Wh n p) :
    (w1run n p r Uin a (relocW (PrmB.Wh n p) (WireP.nIn n p r * PrmB.Wh n p) (WireP.nIn n p r)
        ((ws1 n p r Uin u).getD b 0))).val =
      (WireP.G n p r Uin a u % 2 ^ PrmB.Wh n p).toNat / 2 ^ b % 2 ∧
    relocW (PrmB.Wh n p) (WireP.nIn n p r * PrmB.Wh n p) (WireP.nIn n p r)
        ((ws1 n p r Uin u).getD b 0) < base2 n p r Uin := by
  obtain ⟨c1, c2, -⟩ := WireP.prog_circuit_w a hA
  obtain ⟨hlen, hnum⟩ := c2 u hu
  have hbelow := xletCirc_below Wh_pos (WireP.prog_ok'_w hA) (F := WireP.G n p r Uin a)
    (fun u hu => by rw [WireP.G_inp a hu]; exact WireP.inp_range a u) (WireP.G_fix_w a hA)
    (WireP.prog_allIn_w a hA) u hu
  have hbl : b < (ws1 n p r Uin u).length := by unfold ws1; rw [hlen]; exact hb
  refine ⟨?_, ?_⟩
  · rw [w1run_reloc_w a hA, bit_numW _ _ hbl]
    have e : numW (run (inBits (PrmB.Wh n p) (WireP.nIn n p r) (WireP.inp n p r a))
        (WireP.nIn n p r * PrmB.Wh n p) (wordCirc n p r Uin)) (ws1 n p r Uin u) =
        (WireP.G n p r Uin a u % 2 ^ PrmB.Wh n p).toNat := by
      have : ((numW (run (inBits (PrmB.Wh n p) (WireP.nIn n p r) (WireP.inp n p r a))
          (WireP.nIn n p r * PrmB.Wh n p) (wordCirc n p r Uin)) (ws1 n p r Uin u) : ℕ) : ℤ) =
          WireP.G n p r Uin a u % 2 ^ PrmB.Wh n p := hnum
      omega
    rw [e]
  · have hmem : (ws1 n p r Uin u).getD b 0 ∈ (ws1 n p r Uin u) := by
      rw [List.getD_eq_getElem _ _ hbl]; exact List.getElem_mem hbl
    have h1 := hbelow _ hmem
    have hlen' : (gates1 n p r Uin).length = (wordCirc n p r Uin).length := by
      simp [gates1]
    unfold base2
    rw [hlen']
    unfold relocW
    split_ifs with h2 h3
    · have : ((ws1 n p r Uin u).getD b 0) / PrmB.Wh n p < WireP.nIn n p r :=
        Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h2)
      show _ < WireP.nIn n p r + _
      omega
    · have : 0 < (wordCirc n p r Uin).length := by simp [wordCirc, xwcirc]
      show _ < WireP.nIn n p r + _
      omega
    · show (ws1 n p r Uin u).getD b 0 - WireP.nIn n p r * PrmB.Wh n p + WireP.nIn n p r <
        WireP.nIn n p r + _
      unfold wordCirc at *
      omega

end C1

section Terminal

variable (n p r : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)))

end Terminal

section TerminalCorrect

variable {n p r : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}

variable (a : Fin (OW.width n p r) → ZMod 2)

end TerminalCorrect

section Envelope

variable (n p r : ℕ)

variable {n p r} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}

end Envelope

end WireM

end Refined

end LinearQuerySynthesis

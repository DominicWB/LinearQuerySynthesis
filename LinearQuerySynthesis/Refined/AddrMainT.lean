/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.TermStage

set_option autoImplicit false

/-!
# The raw-address circuit with the terminal stage

The circuit `AddrP.oracleCirc` (first stage, word length `W_h`) followed by the terminal stage
`AddrT.circT` (word length `W_T`), whose input words are read from the words of the first stage
(sign-extended or truncated), and a final `XOR` of the two output bits.

* `AddrM.w1run`: the wires after the first stage; `c1_bit`: the bits of its variable words;
* **`compose_C1`**: any word circuit whose input words are variables of the first stage, appended
  after it, computes its own wire values;
* `AddrM.oracleCircT`; **`oracleCircT_eval`**: its output is the sum of the parities of the two
  stages; **`oracleCircT_bit`**: it computes `PrmB.oracleBit` at every address that is not a
  lookup site, at the sites `(0, c)` of level `0` (terminal records and the others), and at the
  permutation sites `(l, 6)`, `(l, 7)` of every level.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace AddrM

open SLC XC Exec Bin AddrP

section Frame

variable (n p : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)))

/-- The input bits of an address as wire values. -/
def inW (a : Fin (PrmB.width n p) → ZMod 2) : ℕ → ZMod 2 :=
  fun t => if h : t < PrmB.width n p then a ⟨t, h⟩ else 0

/-- **The wires after the first stage.** -/
noncomputable def w1run (a : Fin (PrmB.width n p) → ZMod 2) : ℕ → ZMod 2 :=
  run (inW n p a) (PrmB.width n p) (oracleCirc n p Uin).gates

/-- The first wire after the first stage. -/
noncomputable abbrev base2 : ℕ := PrmB.width n p + (oracleCirc n p Uin).gates.length

/-- The word of variable `u` of the first stage, in the frame of its word circuit. -/
noncomputable def ws1 (u : ℕ) : List ℕ :=
  xwout (PrmB.Wh n p) (nIn n p) (xletsProg (nIn n p) (prog n p (Mtop n p Uin)))
    (xletsReg (nIn n p) (prog n p (Mtop n p Uin)) u)

/-- **The source wires of a stage read from the first stage**: bit `b` of input word `k` of a
stage of word length `W` is bit `min b (W_h - 1)` of variable `srcV k`. -/
noncomputable def srcW (srcV : ℕ → ℕ) (W : ℕ) (t : ℕ) : ℕ :=
  relocW (PrmB.Wh n p) (nIn n p * PrmB.Wh n p) (nIn n p)
    ((ws1 n p Uin (srcV (t / W))).getD (min (t % W) (PrmB.Wh n p - 1)) 0)

theorem prog_len : nIn n p + (prog n p (Mtop n p Uin)).length = outPos n p + 1 := by
  unfold prog outPos
  simp only [List.length_append, List.length_map, decP_length, valP_length, adP_length,
    permP_length, finP_length]
  unfold oR oP oA oV
  omega

theorem width_eq : PrmB.width n p = nIn n p := rfl

end Frame

section C1

variable {n p : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}
  (a : Fin (PrmB.width n p) → ZMod 2)

theorem Wh_pos : 1 ≤ PrmB.Wh n p := by have := Wh_ge n p; omega

/-- **The first stage on its word circuit**: the wire `relocW t` holds wire `t` of the word
circuit on the input words. -/
theorem w1run_reloc (hA : Adm n p Uin) (t : ℕ) :
    w1run n p Uin a (relocW (PrmB.Wh n p) (nIn n p * PrmB.Wh n p) (nIn n p) t) =
      run (inBits (PrmB.Wh n p) (nIn n p) (inp n p a)) (nIn n p * PrmB.Wh n p) (wordCirc n p Uin) t := by
  obtain ⟨c1, -, -⟩ := prog_circuit a hA
  have hne : 0 < (wordCirc n p Uin).length := by simp [wordCirc, xwcirc]
  have h0 : (wordCirc n p Uin)[0] = Gt.const 0 := rfl
  have hx : ∀ i < nIn n p, inp n p a i = 0 ∨ inp n p a i = 1 := fun i hi => by
    rw [← G_inp (Uin := Uin) a hi]; exact G_bit01 a hi
  unfold w1run inW
  rw [inp_eq a]
  exact run_relocate (gs := wordCirc n p Uin) Wh_pos c1 hne h0 (inp n p a) hx t

/-- The values of the first stage are in range. -/
theorem G_range (hA : Adm n p Uin) {u : ℕ} (hu : u < nIn n p + (prog n p (Mtop n p Uin)).length) :
    InRange (PrmB.Wh n p) (G n p Uin a u) := by
  by_cases h : u < nIn n p
  · rw [G_inp a h]; exact inp_range a u
  · obtain ⟨j, rfl⟩ : ∃ j, u = nIn n p + j := ⟨u - nIn n p, by omega⟩
    have hj : j < (prog n p (Mtop n p Uin)).length := by omega
    rw [G_fix a hA j hj]
    exact ChainC.xe_inRange ((prog_allIn a hA _ (List.getElem_mem hj)).1)

/-- **The bits of the variable words of the first stage.** -/
theorem c1_bit (hA : Adm n p Uin) {u : ℕ} (hu : u < nIn n p + (prog n p (Mtop n p Uin)).length)
    {b : ℕ} (hb : b < PrmB.Wh n p) :
    (w1run n p Uin a (relocW (PrmB.Wh n p) (nIn n p * PrmB.Wh n p) (nIn n p)
        ((ws1 n p Uin u).getD b 0))).val =
      (G n p Uin a u % 2 ^ PrmB.Wh n p).toNat / 2 ^ b % 2 ∧
    relocW (PrmB.Wh n p) (nIn n p * PrmB.Wh n p) (nIn n p) ((ws1 n p Uin u).getD b 0) <
      base2 n p Uin := by
  obtain ⟨c1, c2, -⟩ := prog_circuit a hA
  obtain ⟨hlen, hnum⟩ := c2 u hu
  have hbelow := xletCirc_below Wh_pos (prog_ok' hA) (F := G n p Uin a)
    (fun u hu => by rw [G_inp a hu]; exact inp_range a u) (G_fix a hA) (prog_allIn a hA) u hu
  have hbl : b < (ws1 n p Uin u).length := by unfold ws1; rw [hlen]; exact hb
  refine ⟨?_, ?_⟩
  · rw [w1run_reloc a hA, bit_numW _ _ hbl]
    have h0 : 0 ≤ G n p Uin a u % 2 ^ PrmB.Wh n p := Int.emod_nonneg _ (by positivity)
    have e : numW (run (inBits (PrmB.Wh n p) (nIn n p) (inp n p a)) (nIn n p * PrmB.Wh n p)
        (wordCirc n p Uin)) (ws1 n p Uin u) = (G n p Uin a u % 2 ^ PrmB.Wh n p).toNat := by
      have : ((numW (run (inBits (PrmB.Wh n p) (nIn n p) (inp n p a)) (nIn n p * PrmB.Wh n p)
          (wordCirc n p Uin)) (ws1 n p Uin u) : ℕ) : ℤ) = G n p Uin a u % 2 ^ PrmB.Wh n p := hnum
      omega
    rw [e]
  · have hmem : (ws1 n p Uin u).getD b 0 ∈ (ws1 n p Uin u) := by
      rw [List.getD_eq_getElem _ _ hbl]; exact List.getElem_mem hbl
    have h1 := hbelow _ hmem
    have hlen' : (oracleCirc n p Uin).gates.length = (wordCirc n p Uin).length := by
      simp [oracleCirc]
    unfold base2
    rw [hlen']
    unfold relocW
    split_ifs with h2 h3
    · have : ((ws1 n p Uin u).getD b 0) / PrmB.Wh n p < nIn n p :=
        Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h2)
      rw [width_eq]; omega
    · have : 0 < (wordCirc n p Uin).length := by simp [wordCirc, xwcirc]
      rw [width_eq]; omega
    · rw [width_eq]
      show (ws1 n p Uin u).getD b 0 - nIn n p * PrmB.Wh n p + nIn n p < _
      unfold wordCirc at *
      omega

/-- **A stage read from the first stage.** A word circuit on `nIn₂` input words of `W` bits whose
input word `k` is the value of variable `srcV k` of the first stage, appended after the first
stage, holds on wire `relocS t` the value of wire `t` of its word circuit. -/
theorem compose_C1 (hA : Adm n p Uin) {W nIn₂ : ℕ} {gs : List Gt} (hwf : WF (nIn₂ * W) gs)
    (F : ℕ → ℤ) (srcV : ℕ → ℕ)
    (hsrcV : ∀ k < nIn₂, srcV k < nIn n p + (prog n p (Mtop n p Uin)).length)
    (hF : ∀ k < nIn₂, F k = G n p Uin a (srcV k)) :
    ∀ t < nIn₂ * W + gs.length,
      run (w1run n p Uin a) (base2 n p Uin)
          (gs.map (Gt.reloc (relocS (srcW n p Uin srcV W) (nIn₂ * W) (base2 n p Uin))))
          (relocS (srcW n p Uin srcV W) (nIn₂ * W) (base2 n p Uin) t) =
        run (inBits W nIn₂ F) (nIn₂ * W) gs t := by
  have hW1 := Wh_pos (n := n) (p := p)
  have hkey : ∀ t < nIn₂ * W, w1run n p Uin a (srcW n p Uin srcV W t) = inBits W nIn₂ F t ∧
      srcW n p Uin srcV W t < base2 n p Uin := by
    intro t ht
    have hW : 0 < W := by
      rcases Nat.eq_zero_or_pos W with h | h
      · rw [h, Nat.mul_zero] at ht; omega
      · exact h
    have hk : t / W < nIn₂ := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact ht)
    have hb : min (t % W) (PrmB.Wh n p - 1) < PrmB.Wh n p := by omega
    obtain ⟨h1, h2⟩ := c1_bit a hA (hsrcV _ hk) hb
    refine ⟨?_, h2⟩
    unfold srcW
    have hbits : inBits W nIn₂ F t =
        (((F (t / W) % 2 ^ W).toNat / 2 ^ (t % W) % 2 : ℕ) : ZMod 2) := by
      unfold inBits; rw [ite_eq_left ht]
    rw [hbits, hF _ hk, bit_ext hW1 (G_range a hA (hsrcV _ hk)) (Nat.mod_lt _ hW), ← h1,
      ZMod.natCast_zmod_val]
  exact run_compose hwf (w1run n p Uin a) (base2 n p Uin) (srcW n p Uin srcV W)
    (fun t ht => (hkey t ht).2) F (fun t ht => (hkey t ht).1)

end C1

section Terminal

variable (n p : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)))

/-- The renumbering of the terminal stage. -/
noncomputable def relT : ℕ → ℕ :=
  relocS (srcW n p Uin (AddrT.src1 n p) (AddrT.WT n p)) (AddrT.nT n p * AddrT.WT n p) (base2 n p Uin)

/-- The output wire of the terminal stage (word circuit). -/
noncomputable def outT2 : ℕ := (AddrT.outW n p (AddrT.outT n p)).headD 0

/-- **The raw-address circuit with the terminal stage**: the first stage, the terminal stage
reading the words of the first stage, and the `XOR` of their output bits. -/
noncomputable def oracleCircT : BCirc (PrmB.width n p) where
  gates := (oracleCirc n p Uin).gates ++
    ((AddrT.circT n p).map (Gt.reloc (relT n p Uin)) ++
      [Gt.xor (oracleCirc n p Uin).out (relT n p Uin (outT2 n p))])
  out := base2 n p Uin + (AddrT.circT n p).length

end Terminal

section TerminalCorrect

variable {n p : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}

theorem src1_lt {k : ℕ} (hk : k < AddrT.nT n p) :
    AddrT.src1 n p k < nIn n p + (prog n p (Mtop n p Uin)).length := by
  rw [prog_len]
  have hFD := AddrP.FD_eq n p
  have hdg : ∀ f, f < FD n p → dg n p f < oV n p := fun f hf => dg_lt n p hf
  have hoV : oV n p + AN n p < oA n p := by unfold oA; omega
  have hoA : oA n p + nCh n p + (chainP n p).length ≤ outPos n p := by
    unfold outPos oR oP; omega
  have hKM : AddrT.KMt n p ≤ nIn n p := by
    show Prm.K₁ n p + Prm.KW n p ≤ KM n p + AN n p; unfold KM; omega
  have hnIn : nIn n p ≤ oV n p := by unfold oV; omega
  have hfU := AddrT.fU_ge (n := n) (p := p)
  unfold AddrT.src1
  split_ifs with h1 h2 h3 h4 h5 h6 h7
  · omega
  · omega
  · have := hdg (fU n p + 2) (by omega); omega
  · have := hdg (fU n p + 1) (by omega); omega
  · have := hdg 1 (by omega); omega
  · have := hdg 4 (by omega); omega
  · have := hdg 8 (by omega); omega
  · have hfr := AddrP.bL_frame (L := Prm.L n p) (m := fieldDeg n) (d₀ := Prm.d₀ n) (W := PrmB.Wh n p)
      (Dτ := Prm.Dτ n p) (s := Prm.s n) (Kf := PrmB.Kf n) (eS := PrmB.eS n p) (Prm.J n) 0
      (Nat.zero_le _)
    have hin0 : ChainC.inCh (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (Prm.s n) 0 =
        2 * (Prm.d₀ n * Prm.d₀ n) := by simp [ChainC.inCh, dimR]
    have hnil : (ChainC.chP (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (PrmB.Wh n p) (Prm.Dτ n p) (Prm.s n)
        (PrmB.Kf n) (PrmB.eS n p) 0).length = 0 := rfl
    have hk' : k - (AddrT.KMt n p + 6) < 2 * (Prm.d₀ n * Prm.d₀ n) := by
      unfold AddrT.nT at hk; unfold AddrT.dT at hk; omega
    unfold AddrT.b0
    unfold nCh chainP at hoA
    omega

variable (a : Fin (PrmB.width n p) → ZMod 2)

/-- **The output of the circuit** is the sum of the parities of the two stages. -/
theorem oracleCircT_eval (hA : Adm n p Uin) :
    (oracleCircT n p Uin).eval a =
      ((G n p Uin a (outPos n p) : ℤ) : ZMod 2) +
        ((AddrT.GT n p Uin a (AddrT.outT n p) : ℤ) : ZMod 2) := by
  obtain ⟨t1, t2, t3, -⟩ := AddrT.stage_circuit a hA
  have hWT : 1 ≤ AddrT.WT n p := by have := (AddrT.WT_big n p).2; omega
  have hcomp := compose_C1 a hA t1 (AddrT.GT n p Uin a) (AddrT.src1 n p)
    (fun k hk => src1_lt hk) (fun k hk => AddrT.GT_inp a hk)
  have hout2 : AddrT.outT n p < AddrT.nT n p + (AddrT.progT n p).length := AddrT.outT_lt n p
  have hmem : outT2 n p < AddrT.nT n p * AddrT.WT n p + (AddrT.circT n p).length := by
    obtain ⟨hlen, -⟩ := t2 _ hout2
    have hne : AddrT.outW n p (AddrT.outT n p) ≠ [] := by
      intro h; rw [h] at hlen; simp at hlen; omega
    have := t3 _ hout2 (outT2 n p) (by
      unfold outT2
      cases h : AddrT.outW n p (AddrT.outT n p) with
      | nil => exact absurd h hne
      | cons x xs => simp)
    exact this
  -- the first stage's output wire is below the second stage
  have hc1out : (oracleCirc n p Uin).out < base2 n p Uin := by
    obtain ⟨c1, c2, -⟩ := prog_circuit a hA
    have hlt : outPos n p < nIn n p + (prog n p (Mtop n p Uin)).length := by
      rw [prog_len]; omega
    have hb := (c1_bit a hA hlt (b := 0) Wh_pos).2
    unfold oracleCirc wordOut
    simp only []
    have e : (ws1 n p Uin (outPos n p)).getD 0 0 =
        (xwout (PrmB.Wh n p) (nIn n p) (xletsProg (nIn n p) (prog n p (Mtop n p Uin)))
          (xletsReg (nIn n p) (prog n p (Mtop n p Uin)) (outPos n p))).headD 0 := by
      unfold ws1
      cases xwout (PrmB.Wh n p) (nIn n p) (xletsProg (nIn n p) (prog n p (Mtop n p Uin)))
          (xletsReg (nIn n p) (prog n p (Mtop n p Uin)) (outPos n p)) <;> rfl
    rw [← e]
    exact hb
  unfold BCirc.eval oracleCircT
  simp only []
  rw [run_append, run_append, List.length_map]
  show run (run (w1run n p Uin a) (base2 n p Uin) ((AddrT.circT n p).map (Gt.reloc (relT n p Uin))))
    (base2 n p Uin + (AddrT.circT n p).length) _ (base2 n p Uin + (AddrT.circT n p).length) = _
  rw [run_cons_self]
  simp only [Gt.val]
  rw [run_lt _ _ _ hc1out]
  congr 1
  · -- the first stage
    have := oracleCirc_eval hA a
    unfold BCirc.eval at this
    exact this
  · -- the terminal stage
    unfold relT
    rw [hcomp _ hmem]
    exact AddrP.bit_of_holds (t2 _ hout2) hWT

/-- At the tags of level `0` the first stage outputs `0`. -/
theorem c1_level0 (hA : Adm n p Uin) (h : τv n p a < 8) : G n p Uin a (outPos n p) = 0 := by
  have hlt : τv n p a < (Prm.J n + 1) * 8 := by omega
  obtain ⟨hj, -⟩ := digits_of_tag a hlt
  have hj0 : jdv n p a = 0 := by rw [hj]; omega
  rw [out_eq a hA]
  have hsum : ∑ i ∈ Finset.range (Prm.J n), (if (jdv n p a : ℤ) = (i + 1 : ℕ) then (1 : ℤ) else 0) *
      ((if (kdv n p a : ℤ) = 6 then 1 else 0) * G n p Uin a (oP n p + i * Bsz n + (2 * Nm n + 3)) +
        (if (kdv n p a : ℤ) = 7 then 1 else 0) *
          G n p Uin a (oP n p + i * Bsz n + (2 * Nm n + 4))) = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [hj0, ite_eq_right (by push_cast; omega), zero_mul]
  rw [hsum, mul_zero]

/-- **The circuit with the terminal stage computes the refined oracle bit** at every address whose
tag is not a lookup site, is a site `(0, c)` of level `0` (the two terminal records and the other
tags), or is a permutation site `(l, 6)`, `(l, 7)` of a level `1 ≤ l ≤ J`. When `J = 0` these are
all the addresses. -/
theorem oracleCircT_bit (hA : Adm n p Uin)
    (hcase : (Prm.J n + 1) * 8 ≤ τv n p a ∨ τv n p a < 8 ∨
      (8 ≤ τv n p a ∧ τv n p a < (Prm.J n + 1) * 8 ∧ (τv n p a % 8 = 6 ∨ τv n p a % 8 = 7))) :
    (oracleCircT n p Uin).eval a = PrmB.oracleBit n p Uin a := by
  rw [oracleCircT_eval a hA]
  rcases hcase with h | h | ⟨h1, h2, h3⟩
  · rw [AddrT.term_zero a hA (by omega), Int.cast_zero, add_zero]
    exact (bit_idle a hA h).symm
  · by_cases h2 : τv n p a < 2
    · rw [c1_level0 a hA h, Int.cast_zero, zero_add]
      exact (AddrT.term_bit a hA h2).symm
    · rw [AddrT.term_zero a hA (by omega), Int.cast_zero, add_zero]
      exact (bit_zero a hA (c := ⟨τv n p a % 8, Nat.mod_lt _ (by norm_num)⟩)
        (show 2 ≤ τv n p a % 8 by omega) (by show τv n p a = 8 * 0 + τv n p a % 8; omega)).symm
  · rw [AddrT.term_zero a hA (by omega), Int.cast_zero, add_zero]
    obtain ⟨i, hi⟩ : ∃ i, τv n p a / 8 = i + 1 := ⟨τv n p a / 8 - 1, by omega⟩
    exact (bit_perm a hA (i := i) (by omega) (c := ⟨τv n p a % 8, Nat.mod_lt _ (by norm_num)⟩)
      (by rcases h3 with h | h
          · left; exact Fin.ext h
          · right; exact Fin.ext h)
      (by show τv n p a = 8 * (i + 1) + τv n p a % 8; omega)).symm

/-- **When `J = 0`, the circuit computes the refined oracle bit at every address.** -/
theorem oracleCircT_bit_J0 (hA : Adm n p Uin) (hJ : Prm.J n = 0) :
    (oracleCircT n p Uin).eval a = PrmB.oracleBit n p Uin a := by
  apply oracleCircT_bit a hA
  by_cases h : τv n p a < 8
  · exact Or.inr (Or.inl h)
  · left; rw [hJ]; omega

/-- The number of gates of the circuit with the terminal stage. -/
theorem oracleCircT_gates (hA : Adm n p Uin) :
    (oracleCircT n p Uin).gates.length ≤
      2 + 32 * PrmB.Wh n p ^ 2 * xletsSize (prog n p (Mtop n p Uin)) +
        (2 + 32 * AddrT.WT n p ^ 2 * xletsSize (AddrT.progT n p)) + 1 := by
  have h1 := oracleCirc_gates hA
  obtain ⟨a'⟩ : Nonempty (Fin (PrmB.width n p) → ZMod 2) := ⟨fun _ => 0⟩
  have h2 := (AddrT.stage_circuit a' hA).2.2.2
  simp only [oracleCircT, List.length_append, List.length_map, List.length_singleton]
  omega

end TerminalCorrect

end AddrM

end Refined

end LinearQuerySynthesis

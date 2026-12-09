/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.WireTerm
import LinearQuerySynthesis.Refined.StageBd

set_option autoImplicit false

/-!
# The classical circuit of the wire oracle at the terminal addresses

The first stage `WireP.prog` on the bits of a wire address (word length `W_h`), followed by the
terminal stage `WireT.progT` (word length `W_T`), whose input words are read from the words of the
first stage (sign-extended or truncated). The output wire is the output bit of the terminal stage.

* `WireM.w1run`: the wires after the first stage; `c1_bit`: the bits of its variable words;
* `compose_C1`: a word circuit whose input words are variables of the first stage, appended
  after it, computes its own wire values;
* `WireM.oracleCircWT`; `oracleCircWT_eval`: its output is the output word of the terminal stage
  mod `2`;
* **`oracleCircWT_bit`**: at every terminal address (depth `0`) the circuit computes
  `OW.oracleBitWire`, for every mask, including the empty column numbers and the kinds other than
  the two lookups; **`oracleCircWT_zero`**: at every other depth it outputs `0`;
* `oracleCircWT_gates`: its gate count is at most
  `2 + 32 W_h² S₁ + 2 + 32 W_T² S_T`, with `S₁`, `S_T` the sizes of the two programs;
* the envelopes, with `N = 2^n`, `U = 16384 (n + p + 1)` and `V = U + r` (`r` the coefficient
  precision): `W_h ≤ U` (`GateX.env`), **`WTW_le`**: `W_T ≤ 256 V²`, `S1W_le`:
  `S₁ ≤ 415552 N³ + 128 U⁴ N²`, `STW_le`: `S_T ≤ 128 V²`; **`oracleCircWT_gates_le`**: at most
  `13297664 U² N³ + 4096 U⁶ N² + 2^28 V⁶ + 4` gates.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace WireM

open SLC SLC.WExp XC Exec Bin

section Frame

variable (n p r : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)))

/-- The compiled word circuit of the first stage. -/
noncomputable def wordCirc : List Gt :=
  xwcirc (PrmB.Wh n p) (WireP.nIn n p r)
    (xletsProg (WireP.nIn n p r) (WireP.prog n p r (AddrP.Mtop n p Uin)))

/-- **The first stage on the address bits**: the word circuit with its input words read from the
address bits. -/
noncomputable def gates1 : List Gt :=
  (wordCirc n p r Uin).map
    (Gt.reloc (relocW (PrmB.Wh n p) (WireP.nIn n p r * PrmB.Wh n p) (WireP.nIn n p r)))

/-- The input bits of an address as wire values. -/
def inW (a : Fin (OW.width n p r) → ZMod 2) : ℕ → ZMod 2 :=
  fun t => if h : t < OW.width n p r then a ⟨t, h⟩ else 0

/-- **The wires after the first stage.** -/
noncomputable def w1run (a : Fin (OW.width n p r) → ZMod 2) : ℕ → ZMod 2 :=
  run (inW n p r a) (OW.width n p r) (gates1 n p r Uin)

/-- The first wire after the first stage. -/
noncomputable abbrev base2 : ℕ := OW.width n p r + (gates1 n p r Uin).length

/-- The word of variable `u` of the first stage, in the frame of its word circuit. -/
noncomputable def ws1 (u : ℕ) : List ℕ :=
  xwout (PrmB.Wh n p) (WireP.nIn n p r)
    (xletsProg (WireP.nIn n p r) (WireP.prog n p r (AddrP.Mtop n p Uin)))
    (xletsReg (WireP.nIn n p r) (WireP.prog n p r (AddrP.Mtop n p Uin)) u)

/-- **The source wires of a stage read from the first stage**: bit `b` of input word `k` of a
stage of word length `W` is bit `min b (W_h - 1)` of variable `srcV k`. -/
noncomputable def srcW (srcV : ℕ → ℕ) (W : ℕ) (t : ℕ) : ℕ :=
  relocW (PrmB.Wh n p) (WireP.nIn n p r * PrmB.Wh n p) (WireP.nIn n p r)
    ((ws1 n p r Uin (srcV (t / W))).getD (min (t % W) (PrmB.Wh n p - 1)) 0)

end Frame

section C1

variable {n p r : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}
  (a : Fin (OW.width n p r) → ZMod 2)

theorem Wh_pos : 1 ≤ PrmB.Wh n p := by have := AddrP.Wh_ge n p; omega

theorem inp_eq :
    (fun t => if h : t < OW.width n p r then a ⟨t, h⟩ else 0) =
      (fun t => if t < WireP.nIn n p r then ((WireP.inp n p r a t : ℤ) : ZMod 2) else 0) := by
  funext t
  by_cases h : t < WireP.nIn n p r
  · rw [dite_eq_left h, ite_eq_left h, WireP.inp, dite_eq_left h, Int.cast_natCast,
      ZMod.natCast_zmod_val]
  · rw [dite_eq_right h, ite_eq_right h]

/-- **The first stage on its word circuit**: the wire `relocW t` holds wire `t` of the word
circuit on the input words. -/
theorem w1run_reloc (hA : AddrP.Adm n p Uin) (t : ℕ) :
    w1run n p r Uin a (relocW (PrmB.Wh n p) (WireP.nIn n p r * PrmB.Wh n p) (WireP.nIn n p r) t) =
      run (inBits (PrmB.Wh n p) (WireP.nIn n p r) (WireP.inp n p r a))
        (WireP.nIn n p r * PrmB.Wh n p) (wordCirc n p r Uin) t := by
  obtain ⟨c1, -, -⟩ := WireP.prog_circuit a hA
  have hne : 0 < (wordCirc n p r Uin).length := by simp [wordCirc, xwcirc]
  have h0 : (wordCirc n p r Uin)[0] = Gt.const 0 := rfl
  have hx : ∀ i < WireP.nIn n p r, WireP.inp n p r a i = 0 ∨ WireP.inp n p r a i = 1 :=
    fun i hi => by rw [← WireP.G_inp (Uin := Uin) a hi]; exact WireP.G_bit01 a hi
  unfold w1run inW gates1
  rw [inp_eq a]
  exact run_relocate (gs := wordCirc n p r Uin) Wh_pos c1 hne h0 (WireP.inp n p r a) hx t

/-- The values of the first stage are in range. -/
theorem G_range (hA : AddrP.Adm n p Uin) {u : ℕ}
    (hu : u < WireP.nIn n p r + (WireP.prog n p r (AddrP.Mtop n p Uin)).length) :
    InRange (PrmB.Wh n p) (WireP.G n p r Uin a u) := by
  by_cases h : u < WireP.nIn n p r
  · rw [WireP.G_inp a h]; exact WireP.inp_range a u
  · obtain ⟨j, rfl⟩ : ∃ j, u = WireP.nIn n p r + j := ⟨u - WireP.nIn n p r, by omega⟩
    have hj : j < (WireP.prog n p r (AddrP.Mtop n p Uin)).length := by omega
    rw [WireP.G_fix a hA j hj]
    exact ChainC.xe_inRange ((WireP.prog_allIn a hA _ (List.getElem_mem hj)).1)

/-- **The bits of the variable words of the first stage.** -/
theorem c1_bit (hA : AddrP.Adm n p Uin) {u : ℕ}
    (hu : u < WireP.nIn n p r + (WireP.prog n p r (AddrP.Mtop n p Uin)).length)
    {b : ℕ} (hb : b < PrmB.Wh n p) :
    (w1run n p r Uin a (relocW (PrmB.Wh n p) (WireP.nIn n p r * PrmB.Wh n p) (WireP.nIn n p r)
        ((ws1 n p r Uin u).getD b 0))).val =
      (WireP.G n p r Uin a u % 2 ^ PrmB.Wh n p).toNat / 2 ^ b % 2 ∧
    relocW (PrmB.Wh n p) (WireP.nIn n p r * PrmB.Wh n p) (WireP.nIn n p r)
        ((ws1 n p r Uin u).getD b 0) < base2 n p r Uin := by
  obtain ⟨c1, c2, -⟩ := WireP.prog_circuit a hA
  obtain ⟨hlen, hnum⟩ := c2 u hu
  have hbelow := xletCirc_below Wh_pos (WireP.prog_ok' hA) (F := WireP.G n p r Uin a)
    (fun u hu => by rw [WireP.G_inp a hu]; exact WireP.inp_range a u) (WireP.G_fix a hA)
    (WireP.prog_allIn a hA) u hu
  have hbl : b < (ws1 n p r Uin u).length := by unfold ws1; rw [hlen]; exact hb
  refine ⟨?_, ?_⟩
  · rw [w1run_reloc a hA, bit_numW _ _ hbl]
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

/-- **A stage read from the first stage.** A word circuit on `nIn₂` input words of `W` bits whose
input word `k` is the value of variable `srcV k` of the first stage, appended after the first
stage, holds on wire `relocS t` the value of wire `t` of its word circuit. -/
theorem compose_C1 (hA : AddrP.Adm n p Uin) {W nIn₂ : ℕ} {gs : List Gt}
    (hwf : WF (nIn₂ * W) gs) (F : ℕ → ℤ) (srcV : ℕ → ℕ)
    (hsrcV : ∀ k < nIn₂, srcV k < WireP.nIn n p r + (WireP.prog n p r (AddrP.Mtop n p Uin)).length)
    (hF : ∀ k < nIn₂, F k = WireP.G n p r Uin a (srcV k)) :
    ∀ t < nIn₂ * W + gs.length,
      run (w1run n p r Uin a) (base2 n p r Uin)
          (gs.map (Gt.reloc (relocS (srcW n p r Uin srcV W) (nIn₂ * W) (base2 n p r Uin))))
          (relocS (srcW n p r Uin srcV W) (nIn₂ * W) (base2 n p r Uin) t) =
        run (inBits W nIn₂ F) (nIn₂ * W) gs t := by
  have hW1 := Wh_pos (n := n) (p := p)
  have hkey : ∀ t < nIn₂ * W, w1run n p r Uin a (srcW n p r Uin srcV W t) = inBits W nIn₂ F t ∧
      srcW n p r Uin srcV W t < base2 n p r Uin := by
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
  exact run_compose hwf (w1run n p r Uin a) (base2 n p r Uin) (srcW n p r Uin srcV W)
    (fun t ht => (hkey t ht).2) F (fun t ht => (hkey t ht).1)

end C1

section Terminal

variable (n p r : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)))

/-- The renumbering of the terminal stage. -/
noncomputable def relT : ℕ → ℕ :=
  relocS (srcW n p r Uin (WireT.src1 n p r) (WireT.WT n p r))
    (WireT.nT n p r * WireT.WT n p r) (base2 n p r Uin)

/-- The output wire of the terminal stage (word circuit). -/
def outT2 : ℕ := (WireT.outW n p r (WireT.outT n p r)).headD 0

/-- **The classical circuit of the wire oracle at the terminal addresses**: the first stage on the
address bits, then the terminal stage reading the words of the first stage; the output is the
output bit of the terminal stage. -/
noncomputable def oracleCircWT : BCirc (OW.width n p r) where
  gates := gates1 n p r Uin ++ (WireT.circT n p r).map (Gt.reloc (relT n p r Uin))
  out := relT n p r Uin (outT2 n p r)

end Terminal

section TerminalCorrect

variable {n p r : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}

theorem src1_lt {k : ℕ} (hk : k < WireT.nT n p r) :
    WireT.src1 n p r k < WireP.nIn n p r + (WireP.prog n p r (AddrP.Mtop n p Uin)).length := by
  rw [WireP.prog_length]
  have hKM : WireT.KMt n p r ≤ WireP.nIn n p r := by
    show OW.KM n p r ≤ OW.width n p r
    unfold OW.width; omega
  have hlb : OW.pLb n p r + Prm.K₁ n p ≤ WireP.nIn n p r := by
    simp only [WireP.nIn, OW.width, OW.pLb, OW.pO, OW.pA, OW.pM, OW.pX, OW.pC, OW.pJ, OW.locW]
    omega
  unfold WireT.src1
  split_ifs with h1 h2 h3 h4 h5 h6 h7
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · unfold WireT.mB at h7; omega
  · have hfr := AddrP.bL_frame (L := Prm.L n p) (m := fieldDeg n) (d₀ := Prm.d₀ n)
      (W := PrmB.Wh n p) (Dτ := Prm.Dτ n p) (s := Prm.s n) (Kf := PrmB.Kf n) (eS := PrmB.eS n p)
      (Prm.J n) 0 (Nat.zero_le _)
    have hin0 : ChainC.inCh (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (Prm.s n) 0 =
        2 * (Prm.d₀ n * Prm.d₀ n) := by simp [ChainC.inCh, dimR]
    have hnil : (ChainC.chP (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (PrmB.Wh n p) (Prm.Dτ n p)
        (Prm.s n) (PrmB.Kf n) (PrmB.eS n p) 0).length = 0 := rfl
    have hq' : k - WireT.mB n p r < 2 * (Prm.d₀ n * Prm.d₀ n) := by
      unfold WireT.nT at hk; unfold WireT.mB at h7 ⊢; unfold WireT.dT at hk; omega
    unfold WireP.oA WireT.b0 AddrT.b0
    unfold AddrP.nCh AddrP.chainP
    omega

variable (a : Fin (OW.width n p r) → ZMod 2)

/-- **The output of the circuit** is the output word of the terminal stage, mod `2`. -/
theorem oracleCircWT_eval (hA : AddrP.Adm n p Uin) :
    (oracleCircWT n p r Uin).eval a =
      ((WireT.GT n p r Uin a (WireT.outT n p r) : ℤ) : ZMod 2) := by
  obtain ⟨t1, t2, t3, -⟩ := WireT.stage_circuit a hA
  have hWT : 1 ≤ WireT.WT n p r := by
    have := WireT.WT_ge (n := n) (p := p) (r := r); omega
  have hcomp := compose_C1 a hA t1 (WireT.GT n p r Uin a) (WireT.src1 n p r)
    (fun k hk => src1_lt hk) (fun k hk => WireT.GT_inp a hk)
  have hout2 : WireT.outT n p r < WireT.nT n p r + (WireT.progT n p r).length :=
    WireT.outT_lt n p r
  have hmem : outT2 n p r < WireT.nT n p r * WireT.WT n p r + (WireT.circT n p r).length := by
    obtain ⟨hlen, -⟩ := t2 _ hout2
    have hne : WireT.outW n p r (WireT.outT n p r) ≠ [] := by
      intro h; rw [h] at hlen; simp at hlen; omega
    exact t3 _ hout2 (outT2 n p r) (by
      unfold outT2
      cases h : WireT.outW n p r (WireT.outT n p r) with
      | nil => exact absurd h hne
      | cons x xs => simp)
  unfold BCirc.eval oracleCircWT
  simp only []
  rw [run_append]
  show run (w1run n p r Uin a) (base2 n p r Uin)
    ((WireT.circT n p r).map (Gt.reloc (relT n p r Uin))) (relT n p r Uin (outT2 n p r)) = _
  unfold relT
  rw [hcomp _ hmem]
  exact AddrP.bit_of_holds (t2 _ hout2) hWT

/-- **Terminal addresses (depth `0`)**: at every terminal address (depth `0`) the circuit computes the
wire oracle bit `OW.oracleBitWire`, for every mask: the two lookups at the column numbers
`X < d₀ + L`, and `0` at the empty column numbers `X ≥ d₀ + L` and at the other kinds. -/
theorem oracleCircWT_bit (hA : AddrP.Adm n p Uin) (h0 : OW.depthW a = 0) :
    (oracleCircWT n p r Uin).eval a = OW.oracleBitWire n p r Uin a := by
  rw [oracleCircWT_eval a hA, WireT.term_bit a hA h0]

/-- **Away from the terminal addresses** the circuit outputs `0`. -/
theorem oracleCircWT_zero (hA : AddrP.Adm n p Uin) (h0 : OW.depthW a ≠ 0) :
    (oracleCircWT n p r Uin).eval a = 0 := by
  rw [oracleCircWT_eval a hA, WireT.term_zero a hA h0, Int.cast_zero]

/-- **The number of gates of the circuit**: the first stage and the terminal stage. -/
theorem oracleCircWT_gates (hA : AddrP.Adm n p Uin) :
    (oracleCircWT n p r Uin).gates.length ≤
      (2 + 32 * PrmB.Wh n p ^ 2 * xletsSize (WireP.prog n p r (AddrP.Mtop n p Uin))) +
        (2 + 32 * WireT.WT n p r ^ 2 * xletsSize (WireT.progT n p r)) := by
  obtain ⟨a'⟩ : Nonempty (Fin (OW.width n p r) → ZMod 2) := ⟨fun _ => 0⟩
  have h1 := (WireP.prog_circuit a' hA).2.2
  have h2 := (WireT.stage_circuit a' hA).2.2.2
  simp only [oracleCircWT, gates1, List.length_append, List.length_map]
  unfold wordCirc
  omega

end TerminalCorrect

/-! ### The envelopes -/

section Envelope

variable (n p r : ℕ)

/-- The envelope of the wire stages: `U + r`, with `r` the coefficient precision. -/
def V : ℕ := GateX.U n p + r

theorem V_big : 16384 ≤ V n p r := by have := GateX.U_big n p; unfold V; omega

theorem fldE_size (o K : ℕ) : (WireP.fldE o K).size = 3 * K + 1 := by
  unfold WireP.fldE
  rw [sumF_size]
  have : ∑ i ∈ Finset.range K, ((WExp.mul (.cst (2 ^ i)) (.var (o + i))).size + 1) =
      ∑ _i ∈ Finset.range K, 3 := Finset.sum_congr rfl fun i _ => by simp only [WExp.size]
  rw [this, Finset.sum_const, Finset.card_range, smul_eq_mul]
  ring

theorem decP_size : xletsSize (WireP.decP n p r) ≤ 5 * (3 * GateX.U n p + 6) := by
  obtain ⟨hL, hD, hlam, hJ, hm, hK₁, hqQ, hK₂, hKh, hbF, hbB, hprec, hbR, hes, heP, hbZ, hWh,
    heS⟩ := GateX.env n p
  have hjw := WireP.jW_le (n := n)
  have hU := GateX.U_big n p
  unfold WireP.decP
  rw [xletsSize_ofFn]
  calc ∑ u : Fin 5, (WireP.decEnt n p r u).size ≤ ∑ _u : Fin 5, (3 * GateX.U n p + 6) :=
        Finset.sum_le_sum fun u _ => by
          unfold WireP.decEnt
          split_ifs <;> simp only [XE.size, fldE_size, geZ, WExp.size] <;> omega
    _ = 5 * (3 * GateX.U n p + 6) := by simp

theorem adP_size (M : ChainC.Mat (Prm.d₀ n) (Prm.s n) (Prm.J n)) :
    xletsSize (WireP.adP n p r M) ≤ AddrP.nCh n p * (3 * GateX.U n p + 1) := by
  obtain ⟨hL, hD, hlam, hJ, hm, hK₁, hqQ, hK₂, hKh, hbF, hbB, hprec, hbR, hes, heP, hbZ, hWh,
    heS⟩ := GateX.env n p
  unfold WireP.adP
  rw [xletsSize_ofFn]
  calc ∑ q : Fin (AddrP.nCh n p), (WireP.adEnt n p r M q).size ≤
        ∑ _q : Fin (AddrP.nCh n p), (3 * GateX.U n p + 1) :=
        Finset.sum_le_sum fun q _ => by
          unfold WireP.adEnt
          split_ifs with h
          · simp only [XE.size]
            unfold WireP.gwE
            split_ifs with h0
            · rw [fldE_size]; omega
            · rw [fldE_size]
              have hz := WireP.nZ_pos n p
              have hmod := Nat.mod_lt (q : ℕ) hz
              have hnz : WireP.nZ n p = 1 + Prm.L n p * fieldDeg n := rfl
              have hu : ((q : ℕ) % WireP.nZ n p - 1) / fieldDeg n < Prm.L n p := by
                apply Nat.div_lt_of_lt_mul
                rw [Nat.mul_comm]; omega
              have he := eu_le_estar (L := Prm.L n p)
                (u := ((q : ℕ) % WireP.nZ n p - 1) / fieldDeg n + 1) (Nat.le_add_left 1 _)
                (Nat.succ_le_of_lt hu)
              omega
          · simp only [XE.size, WExp.size]; omega
    _ = AddrP.nCh n p * (3 * GateX.U n p + 1) := by simp

/-- **The size of the program of the first stage.** -/
theorem prog_size (M : ChainC.Mat (Prm.d₀ n) (Prm.s n) (Prm.J n)) :
    xletsSize (WireP.prog n p r M) ≤ 5 * (3 * GateX.U n p + 6) +
      AddrP.nCh n p * (3 * GateX.U n p + 1) +
      (415552 * (2 ^ n) ^ 3 + 38 * 2 ^ n * (1 + Prm.L n p * fieldDeg n + estar (Prm.L n p) + 1)) := by
  unfold WireP.prog
  simp only [xletsSize_append, xletsSize_map_shift]
  have h1 := decP_size n p r
  have h2 := adP_size n p r M
  have h4 : xletsSize (AddrP.chainP n p) ≤
      415552 * (2 ^ n) ^ 3 + 38 * 2 ^ n * (1 + Prm.L n p * fieldDeg n + estar (Prm.L n p) + 1) :=
    (ChainC.chain_size (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (PrmB.Wh n p) (Prm.Dτ n p)
      (Prm.s n) (PrmB.Kf n) (PrmB.eS n p) (Prm.J n)).trans (PrmB.history_sum_le n p)
  omega

/-- **The program of the first stage has size at most `415552 N³ + 128 U⁴ N²`.** -/
theorem S1W_le (M : ChainC.Mat (Prm.d₀ n) (Prm.s n) (Prm.J n)) :
    xletsSize (WireP.prog n p r M) ≤
      415552 * (2 ^ n) ^ 3 + 128 * (GateX.U n p ^ 4 * (2 ^ n * 2 ^ n)) := by
  have h0 := prog_size n p r M
  have hnC := GateX.nCh_le n p
  obtain ⟨hL, hD, hlam, hJ, hm, hK₁, hqQ, hK₂, hKh, hbF, hbB, hprec, hbR, hes, heP, hbZ, hWh,
    heS⟩ := GateX.env n p
  have hU := GateX.U_big n p
  have hN : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have h1 : AddrP.nCh n p * (3 * GateX.U n p + 1) ≤
      (2 * GateX.U n p ^ 3 + 2 * (2 ^ n * 2 ^ n)) * (4 * GateX.U n p) :=
    Nat.mul_le_mul hnC (by omega)
  have hLm := Nat.mul_le_mul hL hm
  have hUU : 16384 * GateX.U n p ≤ GateX.U n p * GateX.U n p := Nat.mul_le_mul_right _ hU
  have h2 : 2 ^ n * (1 + Prm.L n p * fieldDeg n + estar (Prm.L n p) + 1) ≤
      2 ^ n * (2 * (GateX.U n p * GateX.U n p)) := Nat.mul_le_mul_left _ (by omega)
  have l1 : GateX.U n p ^ 4 ≤ GateX.U n p ^ 4 * (2 ^ n * 2 ^ n) :=
    Nat.le_mul_of_pos_right _ (by positivity)
  have l2 : GateX.U n p * (2 ^ n * 2 ^ n) ≤ GateX.U n p ^ 4 * (2 ^ n * 2 ^ n) :=
    Nat.mul_le_mul_right _ (Nat.le_self_pow (by norm_num) _)
  have l3 : GateX.U n p * GateX.U n p * 2 ^ n ≤ GateX.U n p ^ 4 * (2 ^ n * 2 ^ n) :=
    Nat.mul_le_mul (by rw [← sq]; exact Nat.pow_le_pow_right (by omega) (by norm_num))
      (Nat.le_mul_self _)
  have l4 : GateX.U n p ≤ GateX.U n p ^ 4 * (2 ^ n * 2 ^ n) :=
    (Nat.le_self_pow (by norm_num) _).trans l1
  nlinarith

/-- **The word length of the terminal stage is at most `256 V²`.** -/
theorem WTW_le : WireT.WT n p r ≤ 256 * (V n p r * V n p r) := by
  obtain ⟨hL, hD, hlam, hJ, hm, hK₁, hqQ, hK₂, hKh, hbF, hbB, hprec, hbR, hes, heP, hbZ, hWh,
    heS⟩ := GateX.env n p
  have hd := (Prm.ok n p).hd0'
  have he0 := heS 0
  have hV : V n p r = GateX.U n p + r := rfl
  have hVb := V_big n p r
  have hVV : 16384 * V n p r ≤ V n p r * V n p r := Nat.mul_le_mul_right _ hVb
  have h3 : (Prm.prec n p + 3) * (Prm.bB n p + 1) ≤ (2 * V n p r) * (2 * V n p r) :=
    Nat.mul_le_mul (by omega) (by omega)
  have e3 : 2 * V n p r * (2 * V n p r) = 4 * (V n p r * V n p r) := by ring
  unfold WireT.WT
  simp only [TmC.TPar.V0, WireT.tP, WireT.aT, WireT.eSc, WireT.eT, WireT.dT, WireT.KRq, TmW.KR,
    GtC.Ks, GtC.sF, GtC.pF, CfB.bP, CoefR.phPrec, CoefR.KF, CoefR.SW, Nat.reduceMul,
    Nat.reduceAdd]
  omega

/-- **The program of the terminal stage has size at most `128 V²`.** -/
theorem STW_le : xletsSize (WireT.progT n p r) ≤ 128 * (V n p r * V n p r) := by
  have h0 := WireT.progT_size n p r
  obtain ⟨hL, hD, hlam, hJ, hm, hK₁, hqQ, hK₂, hKh, hbF, hbB, hprec, hbR, hes, heP, hbZ, hWh,
    heS⟩ := GateX.env n p
  have hd := (Prm.ok n p).hd0'
  have hV : V n p r = GateX.U n p + r := rfl
  have hVb := V_big n p r
  have hVV : 16384 * V n p r ≤ V n p r * V n p r := Nat.mul_le_mul_right _ hVb
  have h2 : ((WireT.T n p r).nPre + 5) * (WireT.T n p r).S0 ≤ 2100 * (40 * V n p r) := by
    apply Nat.mul_le_mul
    · simp only [TmC.TPar.nPre, WireT.tP, WireT.dT]; omega
    · simp only [TmC.TPar.S0, WireT.tP, WireT.dT, WireT.KRq, TmW.KR, CoefR.KF, CoefR.SW]
      omega
  have h3 : (3 * Prm.bB n p + 8) * (3 * Prm.bB n p + 20) ≤ (4 * V n p r) * (4 * V n p r) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h4 : (Prm.qQ n p + 7) * (3 * Prm.qQ n p + 7) ≤ (2 * V n p r) * (4 * V n p r) :=
    Nat.mul_le_mul (by omega) (by omega)
  have e1 : 4 * V n p r * (4 * V n p r) = 16 * (V n p r * V n p r) := by ring
  have e2 : 2 * V n p r * (4 * V n p r) = 8 * (V n p r * V n p r) := by ring
  have e4 : 2100 * (40 * V n p r) = 84000 * V n p r := by ring
  unfold WireT.termWB at h0
  simp only [WireT.KRq, TmW.KR, Nat.reduceMul, Nat.reduceAdd] at h0
  omega

variable {n p r} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}

/-- **The gate count of the terminal circuit in terms of the envelopes**: with `N = 2^n`,
`U = 16384 (n + p + 1)` and `V = U + r`, at most `13297664 U² N³ + 4096 U⁶ N² + 2^28 V⁶ + 4`
gates. -/
theorem oracleCircWT_gates_le (hA : AddrP.Adm n p Uin) :
    (oracleCircWT n p r Uin).gates.length ≤
      13297664 * (GateX.U n p ^ 2 * (2 ^ n) ^ 3) + 4096 * (GateX.U n p ^ 6 * (2 ^ n * 2 ^ n)) +
        268435456 * V n p r ^ 6 + 4 := by
  have h0 := oracleCircWT_gates (r := r) hA
  have hS1 := S1W_le n p r (AddrP.Mtop n p Uin)
  have hST := STW_le n p r
  have hWT := WTW_le n p r
  have hWh : PrmB.Wh n p ≤ GateX.U n p := (GateX.env n p).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h1 : PrmB.Wh n p ^ 2 * xletsSize (WireP.prog n p r (AddrP.Mtop n p Uin)) ≤
      GateX.U n p ^ 2 * (415552 * (2 ^ n) ^ 3 + 128 * (GateX.U n p ^ 4 * (2 ^ n * 2 ^ n))) :=
    Nat.mul_le_mul (Nat.pow_le_pow_left hWh 2) hS1
  have h2 : WireT.WT n p r ^ 2 * xletsSize (WireT.progT n p r) ≤
      (256 * (V n p r * V n p r)) ^ 2 * (128 * (V n p r * V n p r)) :=
    Nat.mul_le_mul (Nat.pow_le_pow_left hWT 2) hST
  have e1 : GateX.U n p ^ 2 * (415552 * (2 ^ n) ^ 3 + 128 * (GateX.U n p ^ 4 * (2 ^ n * 2 ^ n))) =
      415552 * (GateX.U n p ^ 2 * (2 ^ n) ^ 3) + 128 * (GateX.U n p ^ 6 * (2 ^ n * 2 ^ n)) := by
    ring
  have e2 : (256 * (V n p r * V n p r)) ^ 2 * (128 * (V n p r * V n p r)) =
      8388608 * V n p r ^ 6 := by ring
  have e3 : 32 * PrmB.Wh n p ^ 2 * xletsSize (WireP.prog n p r (AddrP.Mtop n p Uin)) =
      32 * (PrmB.Wh n p ^ 2 * xletsSize (WireP.prog n p r (AddrP.Mtop n p Uin))) := by ring
  have e4 : 32 * WireT.WT n p r ^ 2 * xletsSize (WireT.progT n p r) =
      32 * (WireT.WT n p r ^ 2 * xletsSize (WireT.progT n p r)) := by ring
  rw [e1] at h1
  rw [e2] at h2
  rw [e3, e4] at h0
  omega

end Envelope

end WireM

end Refined

end LinearQuerySynthesis

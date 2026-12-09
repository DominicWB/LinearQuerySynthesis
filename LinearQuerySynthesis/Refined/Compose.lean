/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.AddrReloc
import LinearQuerySynthesis.Refined.XCompose

set_option autoImplicit false

/-!
# Composing compiled word circuits at different word lengths

A word circuit compiled for `nIn` input words of `W` bits can be appended to a running circuit
whose wires already hold the input words, possibly at another word length.

* `relocS src k base`: input bit `t < k` is read from wire `src t`; gate `j` moves to `base + j`.
* **`run_compose`**: if the wires `src t` hold the input bits, the appended gates compute the
  wire values of the word circuit.
* `xletCirc_below`: the words of the variables of a compiled let-program lie below the end of its
  circuit.
* `bit_numW`, `bit_emod`, **`bit_ext`**: the bits of a word; bit `b` of `v mod 2^{W₂}` is bit
  `min b (W₁ - 1)` of `v mod 2^{W₁}` for `v` in the range of `W₁`-bit two's complement (sign
  extension or truncation).
-/

namespace LinearQuerySynthesis

namespace SLC

/-! ### Appending a relocated circuit -/

/-- The renumbering: input bit `t < k` read from wire `src t`, gate `j` moved from `k + j` to
`base + j`. -/
def relocS (src : ℕ → ℕ) (k base : ℕ) (t : ℕ) : ℕ := if t < k then src t else t - k + base

theorem relocS_lt {src : ℕ → ℕ} {k base t : ℕ} (h : t < k) : relocS src k base t = src t := by
  unfold relocS; rw [ite_eq_left h]

theorem relocS_ge (src : ℕ → ℕ) (k base j : ℕ) : relocS src k base (k + j) = base + j := by
  unfold relocS; rw [ite_eq_right (by omega)]; omega

theorem relocS_WF {k base : ℕ} {src : ℕ → ℕ} (hsrc : ∀ t < k, src t < base) {gs : List Gt}
    (hwf : WF k gs) : WF base (gs.map (Gt.reloc (relocS src k base))) := by
  intro j hj
  rw [List.length_map] at hj
  rw [List.getElem_map]
  have key : ∀ i < k + j, relocS src k base i < base + j := by
    intro i hi
    unfold relocS
    split_ifs with h
    · have := hsrc i h; omega
    · omega
  have hg := hwf j hj
  generalize gs[j] = g at hg ⊢
  cases g with
  | const b => trivial
  | not i => exact key i hg
  | and i i' => exact ⟨key i hg.1, key i' hg.2⟩
  | xor i i' => exact ⟨key i hg.1, key i' hg.2⟩

/-- **Appending a relocated word circuit.** If the wires `src t` (all below `base`) hold the input
bits of the words `x`, then running the relocated gates from `base` puts on wire `relocS t` the
value of wire `t` of the word circuit on `x`. -/
theorem run_compose {W nIn : ℕ} {gs : List Gt} (hwf : WF (nIn * W) gs) (w : ℕ → ZMod 2)
    (base : ℕ) (src : ℕ → ℕ) (hsrc : ∀ t < nIn * W, src t < base) (x : ℕ → ℤ)
    (hx : ∀ t < nIn * W, w (src t) = inBits W nIn x t) :
    ∀ t < nIn * W + gs.length,
      run w base (gs.map (Gt.reloc (relocS src (nIn * W) base))) (relocS src (nIn * W) base t) =
        run (inBits W nIn x) (nIn * W) gs t := by
  set k := nIn * W with hk
  set gs' := gs.map (Gt.reloc (relocS src k base)) with hgs'
  have hwf' : WF base gs' := relocS_WF hsrc hwf
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro ht
    by_cases htk : t < k
    · rw [relocS_lt htk, run_lt _ _ _ (hsrc t htk), hx t htk, run_lt _ _ _ htk]
    · obtain ⟨j, rfl⟩ : ∃ j, t = k + j := ⟨t - k, by omega⟩
      have hj : j < gs.length := by omega
      have hj' : j < gs'.length := by rw [hgs', List.length_map]; exact hj
      rw [relocS_ge, run_spec w base gs' hwf' j hj', run_spec _ k gs hwf j hj]
      simp only [hgs', List.getElem_map]
      rw [Gt.reloc_val]
      exact Gt.val_congr (hwf j hj) fun i hi => ih i hi (by omega)

/-- The relocated gates are well formed (from `base`). -/
theorem compose_WF {W nIn : ℕ} {gs : List Gt} (hwf : WF (nIn * W) gs) (base : ℕ)
    (src : ℕ → ℕ) (hsrc : ∀ t < nIn * W, src t < base) :
    WF base (gs.map (Gt.reloc (relocS src (nIn * W) base))) :=
  relocS_WF hsrc hwf

end SLC

namespace Refined

namespace XC

open SLC

/-! ### The words of a compiled program lie below the end of its circuit -/

/-- **The variable words lie below the end of the circuit.** -/
theorem xwcirc_below {W nIn : ℕ} (hW : 1 ≤ W) {prog : List XIns} (hwf : XWWF nIn prog)
    (x : ℕ → ℤ) (hrange : ∀ m < nIn + prog.length, InRange W (xwexec x nIn prog m))
    (hpre : XPre x nIn prog) :
    ∀ m < nIn + prog.length,
      Below (nIn * W + (xwcirc W nIn prog).length) (xwout W nIn prog m) := by
  set w₀ := inBits W nIn x
  set w₂ := run w₀ (nIn * W) [Gt.const 0, Gt.const 1] with hw₂
  have hz0 : w₂ (nIn * W) = 0 := by
    rw [hw₂, run_cons, run_cons, run_nil, Function.update_of_ne (by omega), Function.update_self]
    rfl
  have hz1 : w₂ (nIn * W + 1) = 1 := by
    rw [hw₂, run_cons, run_cons, run_nil, Function.update_self]; rfl
  have hR : ∀ i < nIn, Holds w₂ (inWords W i) W (x i) ∧ Below (nIn * W + 2) (inWords W i) := by
    intro i hi
    have hb : Below (nIn * W) (inWords W i) := by
      intro t ht
      rw [inWords, List.mem_range'_1] at ht
      nlinarith
    exact ⟨(inBits_holds W nIn x hi hW).run hb _, hb.mono (by omega)⟩
  obtain ⟨-, hspec, -⟩ := xcomp_spec hW prog w₂ (nIn * W + 2) (inWords W) nIn x hwf
    (by omega) (by omega) hz0 hz1 hR hrange hpre
  intro m hm
  have hb := (hspec m hm).2
  unfold xwout
  have e : (xwcirc W nIn prog).length = 2 + (xcomp W (nIn * W) (nIn * W + 1) (nIn * W + 2)
      (inWords W) nIn prog).1.length := by
    rw [xwcirc, List.length_cons, List.length_cons]; omega
  rw [e]
  exact hb.mono (by omega)


/-- **The words of the variables of a compiled let-program lie below the end of its circuit**, for a
fixed point in range (the hypotheses of `xletCirc_of_fix`). -/
theorem xletCirc_below {W nIn : ℕ} (hW : 1 ≤ W) {xs : List XE} (hok : XLetsOK xs nIn)
    {F : ℕ → ℤ} (hin : ∀ u < nIn, InRange W (F u))
    (hfix : XIsFix xs F nIn) (hall : ∀ y ∈ xs, y.AllIn W F ∧ y.Pre F) :
    ∀ u < nIn + xs.length,
      Below (nIn * W + (xwcirc W nIn (xletsProg nIn xs)).length)
        (xwout W nIn (xletsProg nIn xs) (xletsReg nIn xs u)) := by
  have hall' : ∀ (j : ℕ) (hj : j < xs.length), (xs[j]).AllIn W F ∧ (xs[j]).Pre F :=
    forall_getElem_iff.2 hall
  have hlets := xletsIn_of_fix _ _ _ W hfix (fun j hj => (hall' j hj).1)
  have hpre := xletsPre_of_fix _ _ _ hfix (fun j hj => (hall' j hj).2)
  have henv : WExp.EnvOK id nIn nIn F F := fun u hu => ⟨hu, rfl⟩
  obtain ⟨h1, h2, h3, h3p, h4⟩ := xletsComp_spec xs id nIn nIn F F hok henv hpre
  have hrange : ∀ m < nIn + (xletsProg nIn xs).length,
      InRange W (xwexec F nIn (xletsProg nIn xs) m) := by
    intro m hm
    by_cases hmn : m < nIn
    · rw [xwexec_lt _ _ _ hmn]; exact hin m hmn
    · exact h4 W hlets m (by omega) hm
  have hb := xwcirc_below hW h1 F hrange h3p
  intro u hu
  obtain ⟨hu1, -⟩ := h3 u hu
  exact hb _ hu1

end XC

end Refined

namespace SLC

/-! ### Bits of words -/

/-- Bit `b` of the number on a list of wires is the value of wire `b`. -/
theorem bit_numW (w : ℕ → ZMod 2) : ∀ (ws : List ℕ) {b : ℕ}, b < ws.length →
    (w (ws.getD b 0)).val = numW w ws / 2 ^ b % 2
  | [], b, h => by simp at h
  | i :: is, 0, _ => by
    simp only [List.getD_cons_zero, numW, pow_zero, Nat.div_one]
    have := ZMod.val_lt (w i)
    omega
  | i :: is, b + 1, h => by
    simp only [List.getD_cons_succ, numW]
    have ih := bit_numW w is (b := b) (by simp at h; omega)
    have hf := ZMod.val_lt (w i)
    have e : ((w i).val + 2 * numW w is) / 2 ^ (b + 1) = numW w is / 2 ^ b := by
      rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by norm_num : 0 < 2),
        Nat.div_eq_of_lt hf, zero_add]
    rw [ih, e]

/-- Bit `b < N` of `v mod 2^N` is the parity of `⌊v / 2^b⌋`. -/
theorem bit_emod (v : ℤ) {N b : ℕ} (hb : b < N) :
    (((v % 2 ^ N).toNat / 2 ^ b % 2 : ℕ) : ℤ) = v / 2 ^ b % 2 := by
  have h2N : (0 : ℤ) < 2 ^ N := by positivity
  have h2b : (0 : ℤ) < 2 ^ b := by positivity
  have hr0 : 0 ≤ v % 2 ^ N := Int.emod_nonneg _ h2N.ne'
  have e1 : (((v % 2 ^ N).toNat / 2 ^ b % 2 : ℕ) : ℤ) = v % 2 ^ N / 2 ^ b % 2 := by
    have ht : ((v % 2 ^ N).toNat : ℤ) = v % 2 ^ N := Int.toNat_of_nonneg hr0
    push_cast [ht]
    rfl
  rw [e1]
  -- v = 2^N q + r
  have hv : v = v % 2 ^ N + 2 ^ N * (v / 2 ^ N) := (Int.emod_add_mul_ediv v (2 ^ N)).symm
  have hsplit : (2 : ℤ) ^ N = 2 ^ b * (2 * 2 ^ (N - b - 1)) := by
    rw [← pow_succ', ← pow_add]; congr 1; omega
  conv_rhs => rw [hv]
  rw [show v % 2 ^ N + 2 ^ N * (v / 2 ^ N) = v % 2 ^ N + 2 ^ b * (2 * (2 ^ (N - b - 1) * (v / 2 ^ N)))
    by rw [hsplit]; ring]
  rw [Int.add_mul_ediv_left _ _ h2b.ne', Int.add_mul_emod_self_left]

/-- **Sign extension and truncation**: for `v` in the range of `W₁`-bit two's complement, bit
`b < W₂` of `v mod 2^{W₂}` is bit `min b (W₁ - 1)` of `v mod 2^{W₁}`. -/
theorem bit_ext {W₁ W₂ : ℕ} (hW₁ : 1 ≤ W₁) {v : ℤ} (hv : InRange W₁ v) {b : ℕ} (hb : b < W₂) :
    (v % 2 ^ W₂).toNat / 2 ^ b % 2 = (v % 2 ^ W₁).toNat / 2 ^ (min b (W₁ - 1)) % 2 := by
  have h1 := bit_emod v hb
  have h2 := bit_emod v (N := W₁) (b := min b (W₁ - 1)) (by omega)
  have key : v / 2 ^ b % 2 = v / 2 ^ (min b (W₁ - 1)) % 2 := by
    by_cases hbW : b ≤ W₁ - 1
    · rw [min_eq_left hbW]
    · rw [min_eq_right (by omega)]
      obtain ⟨hlo, hhi⟩ := hv
      have hpb : (0 : ℤ) < 2 ^ b := by positivity
      have hpw : (0 : ℤ) < 2 ^ (W₁ - 1) := by positivity
      have hle : (2 : ℤ) ^ (W₁ - 1) ≤ 2 ^ b := pow_le_pow_right₀ (by norm_num) (by omega)
      by_cases hs : 0 ≤ v
      · rw [Int.ediv_eq_zero_of_lt hs (by linarith), Int.ediv_eq_zero_of_lt hs hhi]
      · have hm1 : ∀ c : ℤ, 0 < c → -c ≤ v → v < 0 → v / c = -1 := by
          intro c hc hlo' hneg
          have hq := Int.emod_add_mul_ediv v c
          have hr0 := Int.emod_nonneg v hc.ne'
          have hr1 := Int.emod_lt_of_pos v hc
          rcases lt_trichotomy (v / c) (-1) with h | h | h
          · have h2 : v / c ≤ -2 := by omega
            nlinarith
          · exact h
          · have h2 : 0 ≤ v / c := by omega
            nlinarith
        rw [hm1 _ hpb (by linarith) (by omega), hm1 _ hpw hlo (by omega)]
  have : ((((v % 2 ^ W₂).toNat / 2 ^ b % 2 : ℕ)) : ℤ) =
      ((((v % 2 ^ W₁).toNat / 2 ^ (min b (W₁ - 1)) % 2 : ℕ)) : ℤ) := by
    rw [h1, h2, key]
  exact_mod_cast this

end SLC

end LinearQuerySynthesis

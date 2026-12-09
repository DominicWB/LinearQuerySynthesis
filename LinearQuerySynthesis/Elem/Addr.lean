/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Elem.NumEnc
import LinearQuerySynthesis.SLExpr

/-!
# The address computation of a lookup site

The query of a compiled lookup (`Elem/Compile.lean`) reads the mask and the address wires; the
oracle `Prm.oracleBitX` expects the binary digits of `v = r + c_R (u + N τ)`. For a numbered
encoding (`Elem/NumEnc.lean`) the number `r` of the register is a linear function of the bits, so
`v = C + ∑_w c_w x_w` for constants `C` (the site) and `c_w`. The let-program `linExp` computes it
from one input word per register wire, the word compiler of `SLExpr.lean` turns it into a Boolean
circuit, and Bennett's construction writes its low `aw` bits on clean address wires.

* `linExp C cs i`: the expression `∑_j cs_j · var (i + j) + C`; `linExp_eval`, `linExp_size`,
  `linExp_allIn`.
* `numW_testBit`: the bits of a word.
* `wcirc_below`: the output words of a compiled word program lie among its wires.
* `AW Wd nW G aw`: the address wires (padding of the input words, Bennett work, the address bits).
* `convRC`, **`convRC_spec`**: the address computation satisfies `ConvSpec` for the address
  function `convA`; **`convA_addr`**: on a register state whose linear number is below `2^aw`,
  the address bits are the binary digits of `C + ∑_w c_w x_w`.
-/

open scoped Matrix

namespace LinearQuerySynthesis

namespace Elem

open Matrix SLC

/-! ### The linear expression -/

/-- `∑_j cs_j · var (i + j) + C`. -/
def linExp (C : ℤ) : List ℤ → ℕ → WExp
  | [], _ => .cst C
  | c :: cs, i => .add (.mul (.cst c) (.var i)) (linExp C cs (i + 1))

/-- `∑_j cs_j · v (i + j)`. -/
def linSum (v : ℕ → ℤ) : List ℤ → ℕ → ℤ
  | [], _ => 0
  | c :: cs, i => c * v i + linSum v cs (i + 1)

theorem linExp_eval (C : ℤ) (v : ℕ → ℤ) : ∀ (cs : List ℤ) (i : ℕ),
    (linExp C cs i).eval v = C + linSum v cs i
  | [], i => by simp [linExp, WExp.eval, linSum]
  | c :: cs, i => by
    rw [linExp, WExp.eval, WExp.eval, WExp.eval, WExp.eval, linExp_eval C v cs (i + 1), linSum]
    ring

theorem linSum_ofFn (v : ℕ → ℤ) : ∀ (n : ℕ) (f : Fin n → ℤ) (i : ℕ),
    linSum v (List.ofFn f) i = ∑ j : Fin n, f j * v (i + j)
  | 0, f, i => by simp [linSum]
  | n + 1, f, i => by
    rw [List.ofFn_succ, linSum, linSum_ofFn v n _ (i + 1), Fin.sum_univ_succ]
    simp only [Fin.val_zero, add_zero, Fin.val_succ]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show i + (j + 1 : ℕ) = i + 1 + j by omega]

theorem linSum_nonneg (v : ℕ → ℤ) (hv : ∀ j, 0 ≤ v j) : ∀ (cs : List ℤ) (i : ℕ),
    (∀ c ∈ cs, 0 ≤ c) → 0 ≤ linSum v cs i
  | [], _, _ => le_rfl
  | c :: cs, i, h => by
    rw [linSum]
    exact add_nonneg (mul_nonneg (h c List.mem_cons_self) (hv i))
      (linSum_nonneg v hv cs (i + 1) fun c' hc' => h c' (List.mem_cons_of_mem _ hc'))

theorem linExp_size (C : ℤ) : ∀ (cs : List ℤ) (i : ℕ), (linExp C cs i).size = 3 * cs.length + 1
  | [], _ => rfl
  | c :: cs, i => by
    rw [linExp, WExp.size, WExp.size, WExp.size, WExp.size, linExp_size C cs (i + 1),
      List.length_cons]
    ring

theorem linExp_varsLt (C : ℤ) : ∀ (cs : List ℤ) (i t : ℕ), i + cs.length ≤ t →
    (linExp C cs i).VarsLt t
  | [], _, _, _ => trivial
  | c :: cs, i, t, h => by
    simp only [List.length_cons] at h
    refine ⟨⟨trivial, ?_⟩, linExp_varsLt C cs (i + 1) t (by omega)⟩
    show i < t
    omega

/-- **The values of the linear expression lie in range** for nonnegative coefficients and inputs
in `{0, 1}`, when the coefficients and the total are in range. -/
theorem linExp_allIn {Wd : ℕ} (hWd : 2 ≤ Wd) (C : ℤ) (hC : 0 ≤ C) (v : ℕ → ℤ)
    (hv : ∀ j, 0 ≤ v j ∧ v j ≤ 1) :
    ∀ (cs : List ℤ) (i : ℕ), (∀ c ∈ cs, 0 ≤ c ∧ c < 2 ^ (Wd - 1)) →
      (linExp C cs i).eval v < 2 ^ (Wd - 1) → (linExp C cs i).AllIn Wd v
  | [], i, _, hlt => by
    have hpos : (0 : ℤ) ≤ 2 ^ (Wd - 1) := by positivity
    simp only [linExp, WExp.eval] at hlt
    show InRange Wd C
    exact ⟨by linarith, hlt⟩
  | c :: cs, i, hcs, hlt => by
    have hc := hcs c List.mem_cons_self
    have hcs' : ∀ c ∈ cs, 0 ≤ c ∧ c < 2 ^ (Wd - 1) := fun c' h => hcs c' (List.mem_cons_of_mem _ h)
    have hpow : (2 : ℤ) ≤ 2 ^ (Wd - 1) := by
      have : 1 ≤ Wd - 1 := by omega
      calc (2 : ℤ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (Wd - 1) := pow_le_pow_right₀ (by norm_num) this
    have hrest : 0 ≤ (linExp C cs (i + 1)).eval v := by
      rw [linExp_eval]
      exact add_nonneg hC (linSum_nonneg v (fun j => (hv j).1) cs (i + 1)
        fun c' h => (hcs' c' h).1)
    have hterm : 0 ≤ c * v i ∧ c * v i ≤ c := by
      constructor
      · exact mul_nonneg hc.1 (hv i).1
      · calc c * v i ≤ c * 1 := mul_le_mul_of_nonneg_left (hv i).2 hc.1
          _ = c := mul_one c
    have hsum : (linExp C (c :: cs) i).eval v = c * v i + (linExp C cs (i + 1)).eval v := by
      simp only [linExp, WExp.eval]
    rw [hsum] at hlt
    refine ⟨⟨?_, ?_, ?_⟩, linExp_allIn hWd C hC v hv cs (i + 1) hcs' (by linarith), ?_⟩
    · show InRange Wd c
      exact ⟨by linarith, hc.2⟩
    · show InRange Wd (v i)
      exact ⟨by linarith [(hv i).1], by linarith [(hv i).2]⟩
    · show InRange Wd (c * v i)
      exact ⟨by linarith, by linarith⟩
    · show InRange Wd (c * v i + (linExp C cs (i + 1)).eval v)
      exact ⟨by linarith, hlt⟩

/-! ### Bits of words -/

/-- **The bits of a word.** -/
theorem numW_testBit (w : ℕ → ZMod 2) : ∀ (ws : List ℕ) (j : ℕ), j < ws.length →
    (w (ws.getD j 0)).val = numW w ws / 2 ^ j % 2
  | [], j, h => by simp at h
  | a :: ws, 0, _ => by
    have h := ZMod.val_lt (w a)
    simp only [List.getD_cons_zero, numW, pow_zero, Nat.div_one]
    omega
  | a :: ws, j + 1, h => by
    have h0 := ZMod.val_lt (w a)
    simp only [List.length_cons] at h
    rw [List.getD_cons_succ, numW_testBit w ws j (by omega), numW, pow_succ, mul_comm (2 ^ j),
      ← Nat.div_div_eq_div_mul]
    congr 2
    omega

/-- **The output words of a compiled word program lie among its wires.** -/
theorem wcirc_below {W nIn : ℕ} (hW : 1 ≤ W) {prog : List WIns} (hwf : WWF nIn prog)
    (x : ℕ → ℤ) (hrange : ∀ m < nIn + prog.length, InRange W (wexec x nIn prog m)) :
    ∀ m < nIn + prog.length, Below (nIn * W + (wcirc W nIn prog).length) (wout W nIn prog m) := by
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
  obtain ⟨_, hspec, _⟩ := comp_spec hW prog w₂ (nIn * W + 2) (inWords W) nIn x hwf
    (by omega) (by omega) hz0 hz1 hR hrange
  intro m hm
  have h := (hspec m hm).2
  rw [wout]
  have hl : (wcirc W nIn prog).length =
      (comp W (nIn * W) (nIn * W + 1) (nIn * W + 2) (inWords W) nIn prog).1.length + 2 := by
    rw [wcirc, List.length_cons, List.length_cons]
  rw [hl]
  refine h.mono (by omega)

/-! ### The address computation -/

/-- **The address wires**: the padding of the input words (all but the lowest bit of the word of
each register wire), the work wires of the circuit, and the address bits. -/
abbrev AW (nW Wd G aw : ℕ) := (Fin nW × Fin (Wd - 1)) ⊕ (Fin G ⊕ Fin aw)

instance instDecidableEqAW (nW Wd G aw : ℕ) : DecidableEq (AW nW Wd G aw) :=
  inferInstanceAs (DecidableEq ((Fin nW × Fin (Wd - 1)) ⊕ (Fin G ⊕ Fin aw)))

instance instFintypeAW (nW Wd G aw : ℕ) : Fintype (AW nW Wd G aw) :=
  inferInstanceAs (Fintype ((Fin nW × Fin (Wd - 1)) ⊕ (Fin G ⊕ Fin aw)))

/-- The number of work wires: the gate bound of `letCirc_spec`. -/
def convG (nW Wd : ℕ) : ℕ := 2 + 6 * Wd ^ 2 * (3 * nW + 1)

variable {W : Type*} [DecidableEq W] [Fintype W] {K nW : ℕ}

section Conv

variable (K) (Wd aw : ℕ) (eW : Fin nW ≃ W)

/-- The wire of the circuit wire `s`: input word `i` (wire `iWd + j`) on register wire `i` for
`j = 0` and on a padding wire for `j ≥ 1`; gate wires on work wires. -/
def convPos (s : ℕ) : CW W K (AW nW Wd (convG nW Wd) aw) :=
  if h : s < nW * Wd then
    if hj : s % Wd = 0 then Sum.inl (eW ⟨s / Wd, (Nat.div_lt_iff_lt_mul (by
        rcases Nat.eq_zero_or_pos Wd with h0 | h0
        · simp [h0] at h
        · exact h0)).2 h⟩)
    else auxW K (Sum.inl (⟨s / Wd, (Nat.div_lt_iff_lt_mul (by
        rcases Nat.eq_zero_or_pos Wd with h0 | h0
        · simp [h0] at h
        · exact h0)).2 h⟩, ⟨s % Wd - 1, by
        have := Nat.mod_lt s (show 0 < Wd by
          rcases Nat.eq_zero_or_pos Wd with h0 | h0
          · simp [h0] at h
          · exact h0)
        omega⟩))
  else if h' : s - nW * Wd < convG nW Wd then
    auxW K (Sum.inr (Sum.inl ⟨s - nW * Wd, h'⟩))
  else respW W K _

variable (c : W → ℕ) (C : ℕ)

/-- The let-program: `C + ∑_i c_i x_i`, one input word per register wire. -/
def convProg : List WExp := [linExp C (List.ofFn fun i : Fin nW => (c (eW i) : ℤ)) 0]

/-- The Boolean circuit of the address. -/
def convGs : List Gt := wcirc Wd nW (letsProg nW (convProg eW c C))

/-- The output word of the address. -/
def convOut : List ℕ :=
  wout Wd nW (letsProg nW (convProg eW c C)) (letsReg nW (convProg eW c C) nW)

/-- The outputs copied to the address bits. -/
def convList : List (ℕ × CW W K (AW nW Wd (convG nW Wd) aw)) :=
  List.ofFn fun j : Fin aw => ((convOut Wd eW c C).getD j 0, auxW K (Sum.inr (Sum.inr j)))

/-- **The address computation**: Bennett's construction of the address circuit. -/
def convRC : RCirc (CW W K (AW nW Wd (convG nW Wd) aw)) :=
  bennett (convPos K Wd aw eW) (nW * Wd) (convGs Wd eW c C) (convList K Wd aw eW c C)

/-- The inputs of the address circuit on the register state `x`. -/
def convIn (x : St W) : ℕ → ZMod 2 := fun s =>
  (cleanSt x : St (CW W K (AW nW Wd (convG nW Wd) aw))) (convPos K Wd aw eW s)

/-- **The address**: the circuit outputs on the address bits, zero elsewhere. -/
def convA (x : St W) : St (AW nW Wd (convG nW Wd) aw)
  | Sum.inr (Sum.inr j) =>
    run (convIn K Wd aw eW x) (nW * Wd) (convGs Wd eW c C) ((convOut Wd eW c C).getD j 0)
  | _ => 0

end Conv

section ConvFacts

variable (K) {Wd : ℕ} (aw : ℕ) (eW : Fin nW ≃ W) (c : W → ℕ) (C : ℕ)

theorem convProg_ok : LetsOK (convProg eW c C) nW := by
  intro j hj
  simp only [convProg, List.length_singleton] at hj
  obtain rfl : j = 0 := by omega
  exact linExp_varsLt _ _ 0 _ (by simp)

theorem letsSize_convProg : letsSize (convProg eW c C) = 3 * nW + 1 := by
  simp [letsSize, convProg, linExp_size]

/-- **The structure of the address circuit**: well formed, at most `convG` gates, the output word
of `Wd` wires among the wires of the circuit. -/
theorem convGs_facts (hWd : 2 ≤ Wd) (hcf : ∀ w, (c w : ℤ) < 2 ^ (Wd - 1))
    (hC : (C : ℤ) < 2 ^ (Wd - 1)) :
    WF (nW * Wd) (convGs Wd eW c C) ∧ (convGs Wd eW c C).length ≤ convG nW Wd ∧
      Below (nW * Wd + (convGs Wd eW c C).length) (convOut Wd eW c C) ∧
      (convOut Wd eW c C).length = Wd := by
  set es := convProg eW c C with hes
  have hok := convProg_ok eW c C
  set x₀ : ℕ → ℤ := fun _ => 0 with hx₀
  have hin : ∀ i < nW, InRange Wd (x₀ i) := fun i _ => by
    refine ⟨?_, by simp [hx₀]⟩
    simp [hx₀]
  have hcs : ∀ c' ∈ List.ofFn (fun i : Fin nW => (c (eW i) : ℤ)), 0 ≤ c' ∧ c' < 2 ^ (Wd - 1) := by
    intro c' hc'
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hc'
    exact ⟨by positivity, hcf _⟩
  have hlets : LetsIn Wd es x₀ nW := by
    refine ⟨linExp_allIn hWd C (by positivity) x₀ (fun _ => by simp [hx₀]) _ 0 hcs ?_, trivial⟩
    rw [linExp_eval]
    have : linSum x₀ (List.ofFn fun i : Fin nW => (c (eW i) : ℤ)) 0 = 0 := by
      rw [linSum_ofFn]; simp [hx₀]
    rw [this, add_zero]; exact hC
  obtain ⟨g1, g2, g3⟩ := letCirc_spec (by omega) hok x₀ hin hlets
  have henv : WExp.EnvOK id nW nW x₀ x₀ := fun u hu => ⟨hu, rfl⟩
  obtain ⟨h1, h2, h3, h4⟩ := letsComp_spec es id nW nW x₀ x₀ hok henv
  have hrange : ∀ m < nW + (letsProg nW es).length,
      InRange Wd (wexec x₀ nW (letsProg nW es) m) := by
    intro m hm
    by_cases hmn : m < nW
    · rw [wexec_lt _ _ _ hmn]; exact hin m hmn
    · exact h4 Wd hlets m (by omega) hm
  have hb := wcirc_below (by omega) h1 x₀ hrange
  obtain ⟨hu1, _⟩ := h3 nW (by simp [hes, convProg])
  refine ⟨g1, ?_, ?_, ?_⟩
  · rw [convGs, ← hes]
    have := g3
    rw [letsSize_convProg] at this
    exact this
  · exact hb _ hu1
  · exact (g2 nW (by simp [convProg])).1

theorem convPos_lt {s : ℕ} (hs : s < nW * Wd) (h0 : s % Wd = 0) :
    convPos K Wd aw eW s = Sum.inl (eW ⟨s / Wd, (Nat.div_lt_iff_lt_mul (by
        rcases Nat.eq_zero_or_pos Wd with h | h
        · simp [h] at hs
        · exact h)).2 hs⟩) := by
  rw [convPos, dite_eq_left hs, dite_eq_left h0]

theorem convPos_pad {s : ℕ} (hs : s < nW * Wd) (h0 : s % Wd ≠ 0) :
    ∃ p, convPos K Wd aw eW s = auxW K (Sum.inl p) ∧ (p.1 : ℕ) = s / Wd ∧ (p.2 : ℕ) = s % Wd - 1 := by
  refine ⟨_, by rw [convPos, dite_eq_left hs, dite_eq_right h0], rfl, rfl⟩

theorem convPos_work {s : ℕ} (hs : nW * Wd ≤ s) (hG : s - nW * Wd < convG nW Wd) :
    convPos K Wd aw eW s = auxW K (Sum.inr (Sum.inl ⟨s - nW * Wd, hG⟩)) := by
  rw [convPos, dite_eq_right (by omega), dite_eq_left hG]

/-- **The circuit wires are distinct.** -/
theorem convPos_inj : InjBelow (convPos K Wd aw eW) (nW * Wd + convG nW Wd) := by
  intro s t hs ht e
  have key : ∀ u, u = u / Wd * Wd + u % Wd := fun u => by
    rw [mul_comm]; exact (Nat.div_add_mod u Wd).symm
  by_cases hs1 : s < nW * Wd <;> by_cases ht1 : t < nW * Wd
  · by_cases hs0 : s % Wd = 0 <;> by_cases ht0 : t % Wd = 0
    · rw [convPos_lt K aw eW hs1 hs0, convPos_lt K aw eW ht1 ht0] at e
      have e' := congrArg Fin.val (eW.injective (Sum.inl_injective e))
      simp only at e'
      rw [key s, key t, e', hs0, ht0]
    · obtain ⟨q, hq, _, _⟩ := convPos_pad K aw eW ht1 ht0
      rw [convPos_lt K aw eW hs1 hs0, hq] at e
      simp [auxW] at e
    · obtain ⟨p, hp, _, _⟩ := convPos_pad K aw eW hs1 hs0
      rw [convPos_lt K aw eW ht1 ht0, hp] at e
      simp [auxW] at e
    · obtain ⟨p, hp, hp1, hp2⟩ := convPos_pad K aw eW hs1 hs0
      obtain ⟨q, hq, hq1, hq2⟩ := convPos_pad K aw eW ht1 ht0
      rw [hp, hq] at e
      simp only [auxW, Sum.inr.injEq, Sum.inl.injEq] at e
      subst e
      rw [key s, key t, ← hp1, ← hq1]
      congr 1
      omega
  · obtain ⟨hG⟩ : t - nW * Wd < convG nW Wd ∧ True := ⟨by omega, trivial⟩
    rw [convPos_work K aw eW (by omega) hG] at e
    by_cases hs0 : s % Wd = 0
    · rw [convPos_lt K aw eW hs1 hs0] at e; simp [auxW] at e
    · obtain ⟨p, hp, _, _⟩ := convPos_pad K aw eW hs1 hs0
      rw [hp] at e; simp [auxW] at e
  · obtain ⟨hG⟩ : s - nW * Wd < convG nW Wd ∧ True := ⟨by omega, trivial⟩
    rw [convPos_work K aw eW (by omega) hG] at e
    by_cases ht0 : t % Wd = 0
    · rw [convPos_lt K aw eW ht1 ht0] at e; simp [auxW] at e
    · obtain ⟨q, hq, _, _⟩ := convPos_pad K aw eW ht1 ht0
      rw [hq] at e; simp [auxW] at e
  · rw [convPos_work K aw eW (by omega) (by omega), convPos_work K aw eW (by omega) (by omega)] at e
    simp only [auxW, Sum.inr.injEq, Sum.inl.injEq, Fin.mk.injEq] at e
    omega

theorem convPos_ne_addr (j : Fin aw) {s : ℕ} (hs : s < nW * Wd + convG nW Wd) :
    convPos K Wd aw eW s ≠ auxW K (Sum.inr (Sum.inr j)) := by
  by_cases hs1 : s < nW * Wd
  · by_cases hs0 : s % Wd = 0
    · rw [convPos_lt K aw eW hs1 hs0]; simp [auxW]
    · obtain ⟨p, hp, _, _⟩ := convPos_pad K aw eW hs1 hs0
      rw [hp]; simp [auxW]
  · rw [convPos_work K aw eW (by omega) (by omega)]; simp [auxW]

/-- **The address computation satisfies `ConvSpec`**: it writes `convA x` on the clean address
wires and changes nothing else. -/
theorem convRC_spec {Wd : ℕ} (hWd : 2 ≤ Wd) (haw : aw ≤ Wd) (hcf : ∀ w, (c w : ℤ) < 2 ^ (Wd - 1))
    (hC : (C : ℤ) < 2 ^ (Wd - 1)) :
    ConvSpec (convRC K Wd aw eW c C) (convA K Wd aw eW c C) := by
  obtain ⟨hwf, hlen, hbel, hol⟩ := convGs_facts eW c C hWd hcf hC
  have hinj : InjBelow (convPos K Wd aw eW) (nW * Wd + (convGs Wd eW c C).length) :=
    (convPos_inj K aw eW).mono (by omega)
  have hnd : ((convList K Wd aw eW c C).map Prod.snd).Nodup := by
    simp only [convList, List.map_ofFn, Function.comp_def]
    exact List.nodup_ofFn.2 fun j j' h => by simpa [auxW] using h
  have hmem : ∀ o ∈ convList K Wd aw eW c C, ∃ j : Fin aw,
      o = ((convOut Wd eW c C).getD j 0, auxW K (Sum.inr (Sum.inr j))) := by
    intro o ho
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 ho
    exact ⟨j, rfl⟩
  have hout : ∀ o ∈ convList K Wd aw eW c C, o.1 < nW * Wd + (convGs Wd eW c C).length := by
    intro o ho
    obtain ⟨j, rfl⟩ := hmem o ho
    apply hbel
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact List.getElem_mem _
  have htgt : ∀ o ∈ convList K Wd aw eW c C, ∀ n, n < nW * Wd + (convGs Wd eW c C).length →
      convPos K Wd aw eW n ≠ o.2 := by
    intro o ho n hn
    obtain ⟨j, rfl⟩ := hmem o ho
    exact convPos_ne_addr K aw eW j (by omega)
  intro w x
  rw [show convRC K Wd aw eW c C = bennett (convPos K Wd aw eW) (nW * Wd) (convGs Wd eW c C)
    (convList K Wd aw eW c C) from rfl]
  set z : St (CW W K (AW nW Wd (convG nW Wd) aw)) := phiE.symm ((w, (0, x)), 0) with hz
  have hcl : Clean (convPos K Wd aw eW) (nW * Wd) (convGs Wd eW c C).length z := by
    intro n hn1 hn2
    rw [convPos_work K aw eW hn1 (by omega)]
    rfl
  obtain ⟨b1, b2⟩ := bennett_spec hinj hwf hnd hout htgt hcl
  -- the inputs do not see the buffer
  have hrun : ∀ m, m < nW * Wd + (convGs Wd eW c C).length →
      run (fun i => z (convPos K Wd aw eW i)) (nW * Wd) (convGs Wd eW c C) m =
        run (convIn K Wd aw eW x) (nW * Wd) (convGs Wd eW c C) m := by
    intro m hm
    refine run_congr hwf (fun i hi => ?_) m hm
    show z (convPos K Wd aw eW i) = (cleanSt x : St (CW W K _)) (convPos K Wd aw eW i)
    by_cases hi0 : i % Wd = 0
    · rw [convPos_lt K aw eW hi hi0]; rfl
    · obtain ⟨p, hp, _, _⟩ := convPos_pad K aw eW hi hi0
      rw [hp]; rfl
  funext v
  rcases v with v | (k | (p | (g | j))) | u
  · -- a register wire
    rw [b2 _ fun o ho => by obtain ⟨j, rfl⟩ := hmem o ho; simp [auxW]]
    rfl
  · -- a buffer wire
    rw [b2 _ fun o ho => by obtain ⟨j, rfl⟩ := hmem o ho; simp [auxW]]
    rfl
  · -- a padding wire
    rw [b2 _ fun o ho => by obtain ⟨j, rfl⟩ := hmem o ho; simp [auxW]]
    rfl
  · -- a work wire
    rw [b2 _ fun o ho => by obtain ⟨j, rfl⟩ := hmem o ho; simp [auxW]]
    rfl
  · -- an address bit
    have hj := b1 _ (List.mem_ofFn.2 ⟨j, rfl⟩)
    simp only at hj
    rw [show (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr j)))) : CW W K _) =
      auxW K (Sum.inr (Sum.inr j)) from rfl, hj, hrun _ (hout _ (List.mem_ofFn.2 ⟨j, rfl⟩))]
    show (0 : ZMod 2) + _ = _
    rw [zero_add]
    rfl
  · -- the response
    rw [b2 _ fun o ho => by obtain ⟨j, rfl⟩ := hmem o ho; simp [auxW]]
    rfl

/-- The integer inputs of the let-program on a register state: the bits of the wires. -/
def convX (x : St W) : ℕ → ℤ := fun i => if h : i < nW then ((x (eW ⟨i, h⟩)).val : ℤ) else 0

theorem convX_bounds (x : St W) (i : ℕ) : 0 ≤ convX eW x i ∧ convX eW x i ≤ 1 := by
  unfold convX
  split_ifs
  · have := ZMod.val_lt (x (eW ⟨i, by assumption⟩))
    constructor
    · positivity
    · exact_mod_cast Nat.lt_succ_iff.1 this
  · simp

/-- **The inputs of the address circuit are the bits of the register wires.** -/
theorem convIn_eq_inBits (x : St W) {i : ℕ} (hi : i < nW * Wd) :
    convIn K Wd aw eW x i = inBits Wd nW (convX eW x) i := by
  have hWd : 0 < Wd := by
    rcases Nat.eq_zero_or_pos Wd with h | h
    · subst h; simp at hi
    · exact h
  have hq : i / Wd < nW := (Nat.div_lt_iff_lt_mul hWd).2 hi
  have hval : convX eW x (i / Wd) = ((x (eW ⟨i / Wd, hq⟩)).val : ℤ) := by
    simp [convX, hq]
  have hb := ZMod.val_lt (x (eW ⟨i / Wd, hq⟩))
  have hmod : convX eW x (i / Wd) % 2 ^ Wd = convX eW x (i / Wd) := by
    rw [hval]
    refine Int.emod_eq_of_lt (by positivity) ?_
    have : (2 : ℤ) ≤ 2 ^ Wd := by
      calc (2 : ℤ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ Wd := pow_le_pow_right₀ (by norm_num) hWd
    omega
  rw [inBits, ite_eq_left hi, hmod, hval, Int.toNat_natCast]
  by_cases h0 : i % Wd = 0
  · rw [convIn, convPos_lt K aw eW hi h0, h0, pow_zero, Nat.div_one, Nat.mod_eq_of_lt hb,
      ZMod.natCast_zmod_val]
    rfl
  · obtain ⟨p, hp, _, _⟩ := convPos_pad K aw eW hi h0
    rw [convIn, hp]
    have h2 : 2 ≤ 2 ^ (i % Wd) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (i % Wd) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.div_eq_of_lt (by omega), Nat.zero_mod, Nat.cast_zero]
    rfl

/-- **The address bits** on a register state whose linear number `C + ∑ c_w x_w` is below
`2^aw`: its binary digits. -/
theorem convA_addr {Wd : ℕ} (hWd : 2 ≤ Wd) (haw : aw < Wd) (hcf : ∀ w, (c w : ℤ) < 2 ^ (Wd - 1))
    (x : St W) (hv : C + ∑ i : Fin nW, c (eW i) * (x (eW i)).val < 2 ^ aw) (j : Fin aw) :
    convA K Wd aw eW c C x (Sum.inr (Sum.inr j)) =
      natBits aw (C + ∑ i : Fin nW, c (eW i) * (x (eW i)).val) j := by
  set v : ℕ := C + ∑ i : Fin nW, c (eW i) * (x (eW i)).val with hvdef
  have hpow : (2 : ℤ) ^ aw ≤ 2 ^ (Wd - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hC : (C : ℤ) < 2 ^ (Wd - 1) := by
    have : (C : ℤ) ≤ v := by rw [hvdef]; push_cast; linarith [Finset.sum_nonneg fun i (_ : i ∈
      Finset.univ) => (by positivity : (0 : ℤ) ≤ (c (eW i) : ℤ) * ((x (eW i)).val : ℤ))]
    have : (v : ℤ) < 2 ^ aw := by exact_mod_cast hv
    linarith
  obtain ⟨hwf, hlen, hbel, hol⟩ := convGs_facts eW c C hWd hcf hC
  set es := convProg eW c C with hes
  have hok := convProg_ok eW c C
  have hin : ∀ i < nW, InRange Wd (convX eW x i) := fun i _ => by
    obtain ⟨h1, h2⟩ := convX_bounds eW x i
    have : (2 : ℤ) ≤ 2 ^ (Wd - 1) := by
      calc (2 : ℤ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (Wd - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    exact ⟨by linarith, by linarith⟩
  have hcs : ∀ c' ∈ List.ofFn (fun i : Fin nW => (c (eW i) : ℤ)), 0 ≤ c' ∧ c' < 2 ^ (Wd - 1) := by
    intro c' hc'
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hc'
    exact ⟨by positivity, hcf _⟩
  have heval : (linExp C (List.ofFn fun i : Fin nW => (c (eW i) : ℤ)) 0).eval (convX eW x) = v := by
    rw [linExp_eval, linSum_ofFn, hvdef]
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [convX]
  have hlets : LetsIn Wd es (convX eW x) nW := by
    refine ⟨linExp_allIn hWd C (by positivity) (convX eW x) (convX_bounds eW x) _ 0 hcs ?_, trivial⟩
    rw [heval]
    have : (v : ℤ) < 2 ^ aw := by exact_mod_cast hv
    linarith
  obtain ⟨_, g2, _⟩ := letCirc_spec (by omega) hok (convX eW x) hin hlets
  have hH := g2 nW (by simp [convProg])
  rw [show letsEval es (convX eW x) nW nW = v by
    rw [hes, convProg, letsEval_cons, heval]] at hH
  -- the word holds `v`
  have hnum : numW (run (inBits Wd nW (convX eW x)) (nW * Wd) (convGs Wd eW c C))
      (convOut Wd eW c C) = v := by
    have h2 := hH.2
    have hvW : (v : ℤ) < 2 ^ Wd := by
      have : (v : ℤ) < 2 ^ aw := by exact_mod_cast hv
      have : (2 : ℤ) ^ aw ≤ 2 ^ Wd := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    rw [Int.emod_eq_of_lt (by positivity) hvW] at h2
    exact_mod_cast h2
  have hj : (j : ℕ) < (convOut Wd eW c C).length := by rw [hol]; omega
  have hmem : (convOut Wd eW c C).getD j 0 < nW * Wd + (convGs Wd eW c C).length := by
    apply hbel
    rw [List.getD_eq_getElem _ _ hj]
    exact List.getElem_mem _
  have hrun : run (convIn K Wd aw eW x) (nW * Wd) (convGs Wd eW c C) ((convOut Wd eW c C).getD j 0) =
      run (inBits Wd nW (convX eW x)) (nW * Wd) (convGs Wd eW c C) ((convOut Wd eW c C).getD j 0) :=
    run_congr hwf (fun i hi => convIn_eq_inBits K aw eW x hi) _ hmem
  show run (convIn K Wd aw eW x) (nW * Wd) (convGs Wd eW c C) ((convOut Wd eW c C).getD j 0) = _
  rw [hrun]
  apply ZMod.val_injective
  rw [numW_testBit _ _ _ hj, hnum, natBits_apply, Nat.mod_eq_of_lt hv]

/-! ### Numbered encodings -/

theorem coeff_lt_pow {Y : Type*} {Wd : ℕ} (haw : aw < Wd) (N : NumEnc Y W) (hN : N.CoeffLt)
    (hcard : N.card ≤ 2 ^ aw) (w : W) : (N.coeff w : ℤ) < 2 ^ (Wd - 1) := by
  have h1 : N.coeff w < 2 ^ aw := (hN w).trans_le hcard
  have h2 : 2 ^ aw ≤ 2 ^ (Wd - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  exact_mod_cast h1.trans_le h2

/-- **The address computation for a numbered encoding**: `ConvSpec`, with coefficients below
`2^aw`, constant below `2^aw` and `aw < Wd`. -/
theorem convRC_spec_numEnc {Y : Type*} {Wd : ℕ} (hWd : 2 ≤ Wd) (haw : aw < Wd) (N : NumEnc Y W)
    (hN : N.CoeffLt) (hcard : N.card ≤ 2 ^ aw) (hC : C < 2 ^ aw) :
    ConvSpec (convRC K Wd aw eW N.coeff C) (convA K Wd aw eW N.coeff C) := by
  refine convRC_spec K aw eW N.coeff C hWd haw.le (coeff_lt_pow aw haw N hN hcard) ?_
  have h2 : 2 ^ aw ≤ 2 ^ (Wd - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  exact_mod_cast hC.trans_le h2

/-- **The address on a code**: the binary digits of `C + num y`. -/
theorem convA_numEnc {Y : Type*} {Wd : ℕ} (hWd : 2 ≤ Wd) (haw : aw < Wd) (N : NumEnc Y W)
    (hN : N.CoeffLt) (hcard : N.card ≤ 2 ^ aw) (y : Y) (hv : C + N.num y < 2 ^ aw) (j : Fin aw) :
    convA K Wd aw eW N.coeff C (N.E.enc y) (Sum.inr (Sum.inr j)) = natBits aw (C + N.num y) j := by
  have hsum : (N.num y : ℕ) = ∑ i : Fin nW, N.coeff (eW i) * (N.E.enc y (eW i)).val := by
    rw [N.num_eq y]
    exact (Equiv.sum_comp eW (fun w => N.coeff w * (N.E.enc y w).val)).symm
  rw [hsum] at hv ⊢
  exact convA_addr K aw eW N.coeff C hWd haw (coeff_lt_pow aw haw N hN hcard) _ hv j

end ConvFacts

end Elem

end LinearQuerySynthesis

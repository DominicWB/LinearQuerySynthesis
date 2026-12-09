/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Elem.Perm
import LinearQuerySynthesis.SLBlock

/-!
# Permutations of bits from let-programs

The permutation circuit of `Elem/Perm.lean` with its two Boolean circuits compiled from
let-programs: one input word per bit (the bit on its wire, the other bits of the word on clean
padding wires), the gates of the compiled program on clean work wires, and each output bit a chosen
bit of a chosen variable of the program.

* `bitsZ b`: the bits as the integer inputs of a let-program.
* `wordPos`: the wires of the compiled program; `wordPos_inj`, `wordPos_input`.
* `holds_bit`, `letCirc_below`: the bits of the words of a compiled program, and where they lie.
* `ProgBits`: the let-program computes the bits `c` from the bits `b`.
* `wordPermRC`, **`wordPermRC_spec`**: for forward and inverse programs, the circuit writes `σ(b)`
  on the input wires and changes nothing else; `length_wordPermRC_le`.
-/

open scoped Matrix

namespace LinearQuerySynthesis

namespace Elem

open Matrix SLC

variable {W : Type*}

/-- The bits as the integer inputs of a let-program. -/
def bitsZ {n : ℕ} (b : Fin n → ZMod 2) : ℕ → ℤ := fun i =>
  if h : i < n then ((b ⟨i, h⟩).val : ℤ) else 0

theorem bitsZ_bounds {n : ℕ} (b : Fin n → ZMod 2) (i : ℕ) : 0 ≤ bitsZ b i ∧ bitsZ b i ≤ 1 := by
  unfold bitsZ
  split_ifs with h
  · have := ZMod.val_lt (b ⟨i, h⟩)
    constructor
    · positivity
    · exact_mod_cast Nat.lt_succ_iff.1 this
  · simp

theorem bitsZ_inRange {n Wd : ℕ} (hWd : 2 ≤ Wd) (b : Fin n → ZMod 2) (i : ℕ) :
    InRange Wd (bitsZ b i) := by
  obtain ⟨h1, h2⟩ := bitsZ_bounds b i
  have : (2 : ℤ) ≤ 2 ^ (Wd - 1) := by
    calc (2 : ℤ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (Wd - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  exact ⟨by linarith, by linarith⟩

/-! ### The wires of a compiled program -/

/-- **The wires of a compiled program**: input word `i` has its lowest bit on `f (inl i)` and its
other bits on the padding wires `f (inr (inl (i, ·)))`; gate `g` on the work wire
`f (inr (inr g))`. -/
def wordPos (Wd : ℕ) {n G : ℕ} (f : Fin n ⊕ ((Fin n × Fin (Wd - 1)) ⊕ Fin G) → W) (dflt : W)
    (s : ℕ) : W :=
  if h : s < n * Wd then
    if hj : s % Wd = 0 then f (Sum.inl ⟨s / Wd, (Nat.div_lt_iff_lt_mul (by
        rcases Nat.eq_zero_or_pos Wd with h0 | h0
        · simp [h0] at h
        · exact h0)).2 h⟩)
    else f (Sum.inr (Sum.inl (⟨s / Wd, (Nat.div_lt_iff_lt_mul (by
        rcases Nat.eq_zero_or_pos Wd with h0 | h0
        · simp [h0] at h
        · exact h0)).2 h⟩, ⟨s % Wd - 1, by
        have := Nat.mod_lt s (show 0 < Wd by
          rcases Nat.eq_zero_or_pos Wd with h0 | h0
          · simp [h0] at h
          · exact h0)
        omega⟩)))
  else if h' : s - n * Wd < G then f (Sum.inr (Sum.inr ⟨s - n * Wd, h'⟩)) else dflt

section WordPos

variable {Wd n G : ℕ} (f : Fin n ⊕ ((Fin n × Fin (Wd - 1)) ⊕ Fin G) → W) (dflt : W)

theorem wordPos_bit {s : ℕ} (hs : s < n * Wd) (h0 : s % Wd = 0) :
    ∃ i : Fin n, wordPos Wd f dflt s = f (Sum.inl i) ∧ (i : ℕ) = s / Wd :=
  ⟨_, by rw [wordPos, dite_eq_left hs, dite_eq_left h0], rfl⟩

theorem wordPos_pad {s : ℕ} (hs : s < n * Wd) (h0 : s % Wd ≠ 0) :
    ∃ p : Fin n × Fin (Wd - 1), wordPos Wd f dflt s = f (Sum.inr (Sum.inl p)) ∧
      (p.1 : ℕ) = s / Wd ∧ (p.2 : ℕ) = s % Wd - 1 :=
  ⟨_, by rw [wordPos, dite_eq_left hs, dite_eq_right h0], rfl, rfl⟩

theorem wordPos_work {s : ℕ} (hs : n * Wd ≤ s) (hG : s - n * Wd < G) :
    wordPos Wd f dflt s = f (Sum.inr (Sum.inr ⟨s - n * Wd, hG⟩)) := by
  rw [wordPos, dite_eq_right (show ¬ s < n * Wd by omega), dite_eq_left hG]

/-- **The wires of a compiled program are distinct.** -/
theorem wordPos_inj (hf : Function.Injective f) : InjBelow (wordPos Wd f dflt) (n * Wd + G) := by
  intro s t hs ht e
  have key : ∀ u, u = u / Wd * Wd + u % Wd := fun u => by
    rw [mul_comm]; exact (Nat.div_add_mod u Wd).symm
  by_cases hs1 : s < n * Wd <;> by_cases ht1 : t < n * Wd
  · by_cases hs0 : s % Wd = 0 <;> by_cases ht0 : t % Wd = 0
    · obtain ⟨i, hi, hi'⟩ := wordPos_bit f dflt hs1 hs0
      obtain ⟨i', hj, hj'⟩ := wordPos_bit f dflt ht1 ht0
      rw [hi, hj] at e
      have := Sum.inl_injective (hf e)
      rw [key s, key t, ← hi', ← hj', this, hs0, ht0]
    · obtain ⟨i, hi, _⟩ := wordPos_bit f dflt hs1 hs0
      obtain ⟨q, hq, _, _⟩ := wordPos_pad f dflt ht1 ht0
      rw [hi, hq] at e
      exact absurd (hf e) (by simp)
    · obtain ⟨p, hp, _, _⟩ := wordPos_pad f dflt hs1 hs0
      obtain ⟨i, hi, _⟩ := wordPos_bit f dflt ht1 ht0
      rw [hp, hi] at e
      exact absurd (hf e) (by simp)
    · obtain ⟨p, hp, hp1, hp2⟩ := wordPos_pad f dflt hs1 hs0
      obtain ⟨q, hq, hq1, hq2⟩ := wordPos_pad f dflt ht1 ht0
      rw [hp, hq] at e
      have e' := hf e
      simp only [Sum.inr.injEq, Sum.inl.injEq] at e'
      subst e'
      rw [key s, key t, ← hp1, ← hq1]
      congr 1
      omega
  · rw [wordPos_work (s := t) f dflt (by omega) (by omega)] at e
    by_cases hs0 : s % Wd = 0
    · obtain ⟨i, hi, _⟩ := wordPos_bit f dflt hs1 hs0
      rw [hi] at e; exact absurd (hf e) (by simp)
    · obtain ⟨p, hp, _, _⟩ := wordPos_pad f dflt hs1 hs0
      rw [hp] at e; exact absurd (hf e) (by simp)
  · rw [wordPos_work (s := s) f dflt (by omega) (by omega)] at e
    by_cases ht0 : t % Wd = 0
    · obtain ⟨i, hi, _⟩ := wordPos_bit f dflt ht1 ht0
      rw [hi] at e; exact absurd (hf e) (by simp)
    · obtain ⟨q, hq, _, _⟩ := wordPos_pad f dflt ht1 ht0
      rw [hq] at e; exact absurd (hf e) (by simp)
  · rw [wordPos_work (s := s) f dflt (by omega) (by omega),
      wordPos_work (s := t) f dflt (by omega) (by omega)] at e
    have e' := hf e
    simp only [Sum.inr.injEq, Fin.mk.injEq] at e'
    omega

/-- The wires of a compiled program are wires of `f`. -/
theorem wordPos_mem {s : ℕ} (hs : s < n * Wd + G) : ∃ a, wordPos Wd f dflt s = f a := by
  by_cases h1 : s < n * Wd
  · by_cases h0 : s % Wd = 0
    · obtain ⟨i, hi, _⟩ := wordPos_bit f dflt h1 h0; exact ⟨_, hi⟩
    · obtain ⟨p, hp, _⟩ := wordPos_pad f dflt h1 h0; exact ⟨_, hp⟩
  · exact ⟨_, wordPos_work (s := s) f dflt (by omega) (by omega)⟩

/-- **The inputs of a compiled program are the bits**, when the padding wires are clean. -/
theorem wordPos_input (x : St W) (hpad : ∀ p, x (f (Sum.inr (Sum.inl p))) = 0) {s : ℕ}
    (hs : s < n * Wd) :
    x (wordPos Wd f dflt s) = inBits Wd n (bitsZ fun i => x (f (Sum.inl i))) s := by
  have hWd : 0 < Wd := by
    rcases Nat.eq_zero_or_pos Wd with h | h
    · subst h; simp at hs
    · exact h
  have hq : s / Wd < n := (Nat.div_lt_iff_lt_mul hWd).2 hs
  have hval : bitsZ (fun i => x (f (Sum.inl i))) (s / Wd) =
      ((x (f (Sum.inl ⟨s / Wd, hq⟩))).val : ℤ) := by
    simp [bitsZ, hq]
  have hb := ZMod.val_lt (x (f (Sum.inl ⟨s / Wd, hq⟩)))
  have hmod : bitsZ (fun i => x (f (Sum.inl i))) (s / Wd) % 2 ^ Wd =
      bitsZ (fun i => x (f (Sum.inl i))) (s / Wd) := by
    rw [hval]
    refine Int.emod_eq_of_lt (by positivity) ?_
    have : (2 : ℤ) ≤ 2 ^ Wd := by
      calc (2 : ℤ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ Wd := pow_le_pow_right₀ (by norm_num) hWd
    omega
  rw [inBits, ite_eq_left hs, hmod, hval, Int.toNat_natCast]
  by_cases h0 : s % Wd = 0
  · obtain ⟨i, hi, hi'⟩ := wordPos_bit f dflt hs h0
    have : i = ⟨s / Wd, hq⟩ := Fin.ext hi'
    rw [hi, this, h0, pow_zero, Nat.div_one, Nat.mod_eq_of_lt hb, ZMod.natCast_zmod_val]
  · obtain ⟨p, hp, _, _⟩ := wordPos_pad f dflt hs h0
    rw [hp, hpad]
    have h2 : 2 ≤ 2 ^ (s % Wd) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (s % Wd) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.div_eq_of_lt (by omega), Nat.zero_mod, Nat.cast_zero]

end WordPos

variable [DecidableEq W] [Fintype W]

/-! ### Bits of the words of a compiled program -/

/-- **A bit of a word holding a nonnegative value.** -/
theorem holds_bit {w : ℕ → ZMod 2} {ws : List ℕ} {Wd : ℕ} {v : ℤ} (h : Holds w ws Wd v)
    (h0 : 0 ≤ v) (hv : v < 2 ^ Wd) {j : ℕ} (hj : j < Wd) :
    (w (ws.getD j 0)).val = v.toNat / 2 ^ j % 2 := by
  have hl : j < ws.length := by rw [h.1]; exact hj
  rw [numW_testBit w ws j hl]
  have h2 := h.2
  rw [Int.emod_eq_of_lt h0 hv] at h2
  have : numW w ws = v.toNat := by omega
  rw [this]

/-- **The values of a let-program are in range.** -/
theorem letsEval_inRange {Wd nIn : ℕ} {es : List WExp} (hok : LetsOK es nIn) {x : ℕ → ℤ}
    (hlets : LetsIn Wd es x nIn) (hin : ∀ i < nIn, InRange Wd (x i)) :
    ∀ u < nIn + es.length, InRange Wd (letsEval es x nIn u) := by
  have henv : WExp.EnvOK id nIn nIn x x := fun u hu => ⟨hu, rfl⟩
  obtain ⟨_, _, h3, h4⟩ := letsComp_spec es id nIn nIn x x hok henv
  intro u hu
  obtain ⟨hu1, hu2⟩ := h3 u hu
  rw [← hu2]
  by_cases hm : (letsComp es id nIn nIn).2 u < nIn
  · rw [wexec_lt _ _ _ hm]; exact hin _ hm
  · exact h4 Wd hlets _ (by omega) hu1

/-- **The words of a compiled let-program lie among its wires.** -/
theorem letCirc_below {Wd nIn : ℕ} (hW : 1 ≤ Wd) {es : List WExp} (hok : LetsOK es nIn)
    (x : ℕ → ℤ) (hin : ∀ i < nIn, InRange Wd (x i)) (hlets : LetsIn Wd es x nIn) :
    ∀ u < nIn + es.length, Below (nIn * Wd + (wcirc Wd nIn (letsProg nIn es)).length)
      (wout Wd nIn (letsProg nIn es) (letsReg nIn es u)) := by
  have henv : WExp.EnvOK id nIn nIn x x := fun u hu => ⟨hu, rfl⟩
  obtain ⟨h1, h2, h3, h4⟩ := letsComp_spec es id nIn nIn x x hok henv
  have hrange : ∀ m < nIn + (letsProg nIn es).length,
      InRange Wd (wexec x nIn (letsProg nIn es) m) := by
    intro m hm
    by_cases hmn : m < nIn
    · rw [wexec_lt _ _ _ hmn]; exact hin m hmn
    · exact h4 Wd hlets m (by omega) hm
  have hb := wcirc_below hW h1 x hrange
  intro u hu
  exact hb _ (h3 u hu).1

/-! ### The permutation circuit of two let-programs -/

/-- **The let-program `es` computes the bits `c` from the bits `b`**: its values are in range and
the output bit `q` is the bit `(o q).2` of the variable `(o q).1`, a nonnegative value. -/
def ProgBits (Wd : ℕ) {n m : ℕ} (es : List WExp) (o : Fin m → ℕ × ℕ) (b : Fin n → ZMod 2)
    (c : Fin m → ZMod 2) : Prop :=
  LetsIn Wd es (bitsZ b) n ∧ ∀ q, (o q).1 < n + es.length ∧ (o q).2 < Wd ∧
    0 ≤ letsEval es (bitsZ b) n (o q).1 ∧
    (letsEval es (bitsZ b) n (o q).1).toNat / 2 ^ (o q).2 % 2 = (c q).val

/-- The output wires of a compiled program. -/
def progOut (Wd n : ℕ) {m : ℕ} (es : List WExp) (o : Fin m → ℕ × ℕ) (q : Fin m) : ℕ :=
  (wout Wd n (letsProg n es) (letsReg n es (o q).1)).getD (o q).2 0

/-- **The permutation circuit of a forward and an inverse let-program** on the bits `inW`, with
copy wires `outW`, padding wires `pad` and work wires `work`. -/
def wordPermRC (Wd : ℕ) {n G : ℕ} (inW outW : Fin n ↪ W) (pad : Fin n × Fin (Wd - 1) → W)
    (work : Fin G → W) (dflt : W) (esF esI : List WExp) (oF oI : Fin n → ℕ × ℕ) : RCirc W :=
  permRC inW outW (wordPos Wd (Sum.elim inW (Sum.elim pad work)) dflt) (n * Wd)
    (wcirc Wd n (letsProg n esF)) (progOut Wd n esF oF)
    (wordPos Wd (Sum.elim outW (Sum.elim pad work)) dflt) (n * Wd)
    (wcirc Wd n (letsProg n esI)) (progOut Wd n esI oI)

theorem length_wordPermRC_le (Wd : ℕ) {n G : ℕ} (inW outW : Fin n ↪ W)
    (pad : Fin n × Fin (Wd - 1) → W) (work : Fin G → W) (dflt : W) (esF esI : List WExp)
    (oF oI : Fin n → ℕ × ℕ) :
    (wordPermRC Wd inW outW pad work dflt esF esI oF oI).length ≤
      4 * (wcirc Wd n (letsProg n esF)).length + 4 * (wcirc Wd n (letsProg n esI)).length +
        5 * n :=
  length_permRC_le _ _ _ _ _ _ _ _ _ _

/-- The output wires of a compiled program are among its wires. -/
theorem progOut_lt {Wd n m : ℕ} (hWd : 2 ≤ Wd) {es : List WExp} (hok : LetsOK es n)
    {o : Fin m → ℕ × ℕ} {b : Fin n → ZMod 2} {c : Fin m → ZMod 2} (hP : ProgBits Wd es o b c)
    (q : Fin m) :
    progOut Wd n es o q < n * Wd + (wcirc Wd n (letsProg n es)).length := by
  have hbel := letCirc_below (by omega) hok (bitsZ b) (fun i _ => bitsZ_inRange hWd b i) hP.1
  obtain ⟨_, g2, _⟩ := letCirc_spec (by omega) hok (bitsZ b) (fun i _ => bitsZ_inRange hWd b i)
    hP.1
  obtain ⟨hq1, hq2, _⟩ := hP.2 q
  have hH := g2 _ hq1
  apply hbel _ hq1
  rw [progOut, List.getD_eq_getElem _ _ (by rw [hH.1]; exact hq2)]
  exact List.getElem_mem _

omit [DecidableEq W] [Fintype W] in
/-- The outputs of a compiled program on a state whose padding wires are clean are the bits it
computes. -/
theorem outs_progBits {Wd n m G : ℕ} (hWd : 2 ≤ Wd)
    {f : Fin n ⊕ ((Fin n × Fin (Wd - 1)) ⊕ Fin G) → W} {dflt : W} {es : List WExp}
    (hok : LetsOK es n) {o : Fin m → ℕ × ℕ} (x : St W)
    (hpad : ∀ p, x (f (Sum.inr (Sum.inl p))) = 0) {c : Fin m → ZMod 2}
    (hP : ProgBits Wd es o (fun i => x (f (Sum.inl i))) c) :
    outs (wordPos Wd f dflt) (n * Wd) (wcirc Wd n (letsProg n es)) (progOut Wd n es o) x = c := by
  set b : Fin n → ZMod 2 := fun i => x (f (Sum.inl i)) with hb
  obtain ⟨g1, g2, _⟩ := letCirc_spec (by omega) hok (bitsZ b) (fun i _ => bitsZ_inRange hWd b i)
    hP.1
  funext q
  obtain ⟨hq1, hq2, hq3, hq4⟩ := hP.2 q
  have hH := g2 _ hq1
  have hlt : letsEval es (bitsZ b) n (o q).1 < 2 ^ Wd := by
    have := (letsEval_inRange hok hP.1 (fun i _ => bitsZ_inRange hWd b i) _ hq1).2
    have h2 : (2 : ℤ) ^ (Wd - 1) ≤ 2 ^ Wd := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  show run (fun i => x (wordPos Wd f dflt i)) (n * Wd) (wcirc Wd n (letsProg n es))
      (progOut Wd n es o q) = c q
  rw [run_congr g1 (fun i hi => wordPos_input f dflt x hpad hi) _ (progOut_lt hWd hok hP q)]
  apply ZMod.val_injective
  rw [progOut, holds_bit hH hq3 hlt hq2, hq4]

/-- **The permutation circuit of two let-programs**: on a state whose copy, padding and work wires
are clean, if the forward program computes the bits `c` from the bits on `inW` and the inverse
program computes the bits on `inW` back from `c`, the circuit writes `c` on `inW` and changes
nothing else. -/
theorem wordPermRC_spec {Wd n G : ℕ} (hWd : 2 ≤ Wd) {inW outW : Fin n ↪ W}
    {pad : Fin n × Fin (Wd - 1) → W} {work : Fin G → W} {dflt : W}
    (hinj : Function.Injective (Sum.elim inW (Sum.elim outW (Sum.elim pad work))))
    {esF esI : List WExp} {oF oI : Fin n → ℕ × ℕ} (hokF : LetsOK esF n) (hokI : LetsOK esI n)
    (hGF : 2 + 6 * Wd ^ 2 * letsSize esF ≤ G) (hGI : 2 + 6 * Wd ^ 2 * letsSize esI ≤ G)
    {x : St W} {c : Fin n → ZMod 2}
    (hpad : ∀ p, x (pad p) = 0) (hwork : ∀ g, x (work g) = 0) (hout0 : ∀ j, x (outW j) = 0)
    (hF : ProgBits Wd esF oF (fun i => x (inW i)) c)
    (hI : ProgBits Wd esI oI c (fun i => x (inW i))) :
    RCirc.perm (wordPermRC Wd inW outW pad work dflt esF esI oF oI) x =
      (wireLens inW).set x c := by
  set big := Sum.elim inW (Sum.elim outW (Sum.elim pad work)) with hbig
  have hne : ∀ a a', a ≠ a' → big a ≠ big a' := fun a a' h e => h (hinj e)
  have hio : ∀ j j', inW j ≠ outW j' := fun j j' =>
    hne (Sum.inl j) (Sum.inr (Sum.inl j')) (by simp)
  have hpo : ∀ p j, pad p ≠ outW j := fun p j =>
    hne (Sum.inr (Sum.inr (Sum.inl p))) (Sum.inr (Sum.inl j)) (by simp)
  have hwo : ∀ g j, work g ≠ outW j := fun g j =>
    hne (Sum.inr (Sum.inr (Sum.inr g))) (Sum.inr (Sum.inl j)) (by simp)
  have hpi : ∀ p j, pad p ≠ inW j := fun p j =>
    hne (Sum.inr (Sum.inr (Sum.inl p))) (Sum.inl j) (by simp)
  have hwi : ∀ g j, work g ≠ inW j := fun g j =>
    hne (Sum.inr (Sum.inr (Sum.inr g))) (Sum.inl j) (by simp)
  have hfF : Sum.elim inW (Sum.elim pad work) =
      big ∘ Sum.elim Sum.inl (Sum.inr ∘ Sum.inr) := by
    funext a; rcases a with i | p | g <;> rfl
  have hfI : Sum.elim outW (Sum.elim pad work) =
      big ∘ Sum.elim (Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inr) := by
    funext a; rcases a with i | p | g <;> rfl
  have hinjF : Function.Injective (Sum.elim inW (Sum.elim pad work)) := by
    rw [hfF]
    exact hinj.comp (Function.Injective.sumElim Sum.inl_injective
      (Sum.inr_injective.comp Sum.inr_injective) (fun _ _ => by simp))
  have hinjI : Function.Injective (Sum.elim outW (Sum.elim pad work)) := by
    rw [hfI]
    exact hinj.comp (Function.Injective.sumElim (Sum.inr_injective.comp Sum.inl_injective)
      (Sum.inr_injective.comp Sum.inr_injective) (fun _ _ => by simp))
  -- the forward and inverse circuits
  set b : Fin n → ZMod 2 := fun i => x (inW i) with hb
  obtain ⟨f1, -, f3⟩ := letCirc_spec (by omega) hokF (bitsZ b)
    (fun i _ => bitsZ_inRange hWd b i) hF.1
  obtain ⟨i1, -, i3⟩ := letCirc_spec (by omega) hokI (bitsZ c)
    (fun i _ => bitsZ_inRange hWd c i) hI.1
  have hlF : (wcirc Wd n (letsProg n esF)).length ≤ G := f3.trans hGF
  have hlI : (wcirc Wd n (letsProg n esI)).length ≤ G := i3.trans hGI
  -- the outputs
  have hoF : outs (wordPos Wd (Sum.elim inW (Sum.elim pad work)) dflt) (n * Wd)
      (wcirc Wd n (letsProg n esF)) (progOut Wd n esF oF) x = c :=
    outs_progBits (f := Sum.elim inW (Sum.elim pad work)) hWd hokF x hpad hF
  set x' := (wireLens outW).set x c with hx'
  have hx'o : (fun i => x' (outW i)) = c := funext fun i => wireLens_set_tgt _ _ _ _
  have hoI : outs (wordPos Wd (Sum.elim outW (Sum.elim pad work)) dflt) (n * Wd)
      (wcirc Wd n (letsProg n esI)) (progOut Wd n esI oI) x' = b := by
    refine outs_progBits (f := Sum.elim outW (Sum.elim pad work)) hWd hokI x' (fun p => ?_) ?_
    · show x' (pad p) = 0
      rw [hx', wireLens_set_of_not fun j e => hpo p j e.symm]
      exact hpad p
    · show ProgBits Wd esI oI (fun i => x' (outW i)) b
      rw [hx'o]; exact hI
  unfold wordPermRC
  rw [permRC_spec hio ((wordPos_inj _ dflt hinjF).mono (by omega)) f1
      (fun j => progOut_lt hWd hokF hF j)
      (fun j m hm => by
        obtain ⟨a, ha⟩ := wordPos_mem (Sum.elim inW (Sum.elim pad work)) dflt
          (show m < n * Wd + G by omega)
        rw [ha]
        rcases a with i | p | g
        · exact hio i j
        · exact hpo p j
        · exact hwo g j)
      ((wordPos_inj _ dflt hinjI).mono (by omega)) i1
      (fun j => progOut_lt hWd hokI hI j)
      (fun j m hm => by
        obtain ⟨a, ha⟩ := wordPos_mem (Sum.elim outW (Sum.elim pad work)) dflt
          (show m < n * Wd + G by omega)
        rw [ha]
        rcases a with i | p | g
        · exact fun e => hio j i e.symm
        · exact hpi p j
        · exact hwi g j)
      (fun j m hm1 hm2 => by
        rw [wordPos_work (s := m) _ dflt hm1 (by omega)]
        exact hwo _ j)
      (fun m hm1 hm2 => by
        rw [wordPos_work (s := m) _ dflt hm1 (by omega)]
        exact hwork _)
      (fun m hm1 hm2 => by
        rw [wordPos_work (s := m) _ dflt hm1 (by omega)]
        exact hwork _)
      hout0
      (fun j => by rw [hoF, ← hx', hoI]), hoF]

/-- **A classical permutation of an encoded register from two let-programs**: when the bits on
`inW` determine the code (the rest unchanged by `τ`), with clean copy, padding and work wires, and
the forward and inverse programs compute the permuted bits, the lowered circuit implements
`permMat τ` exactly. -/
theorem Impl.of_wordPerm {Y : Type*} [Fintype Y] [DecidableEq Y] {E : Enc Y W}
    {τ : Equiv.Perm Y} {Wd n G : ℕ} (hWd : 2 ≤ Wd) {inW outW : Fin n ↪ W}
    {pad : Fin n × Fin (Wd - 1) → W} {work : Fin G → W} {dflt : W}
    (hinj : Function.Injective (Sum.elim inW (Sum.elim outW (Sum.elim pad work))))
    {esF esI : List WExp} {oF oI : Fin n → ℕ × ℕ} (hokF : LetsOK esF n) (hokI : LetsOK esI n)
    (hGF : 2 + 6 * Wd ^ 2 * letsSize esF ≤ G) (hGI : 2 + 6 * Wd ^ 2 * letsSize esI ≤ G)
    (hpad : ∀ y p, E.enc y (pad p) = 0) (hwork : ∀ y g, E.enc y (work g) = 0)
    (hout0 : ∀ y j, E.enc y (outW j) = 0)
    (hrest : ∀ y w, (∀ j, inW j ≠ w) → E.enc (τ y) w = E.enc y w)
    (hF : ∀ y, ProgBits Wd esF oF (fun i => E.enc y (inW i)) (fun i => E.enc (τ y) (inW i)))
    (hI : ∀ y, ProgBits Wd esI oI (fun i => E.enc (τ y) (inW i)) (fun i => E.enc y (inW i))) :
    Impl E (ECirc.eval (RCirc.lower (wordPermRC Wd inW outW pad work dflt esF esI oF oI)))
      (permMat τ) 0 := by
  rw [RCirc.eval_lower]
  refine Impl.of_perm fun y => ?_
  rw [wordPermRC_spec hWd hinj hokF hokI hGF hGI (hpad y) (hwork y) (hout0 y) (hF y) (hI y)]
  funext w
  by_cases hw : ∃ j, inW j = w
  · obtain ⟨j, rfl⟩ := hw
    rw [wireLens_set_tgt]
  · simp only [not_exists] at hw
    rw [wireLens_set_of_not hw, hrest y w hw]

/-! ### Phase oracles of let-programs -/

/-- **The phase oracle of a let-program**: compute bit `o.2` of variable `o.1` onto the clean wire
`a`, apply `Z`, uncompute. -/
def wordPhaseC (Wd : ℕ) {n G : ℕ} (inW : Fin n ↪ W) (pad : Fin n × Fin (Wd - 1) → W)
    (work : Fin G → W) (dflt a : W) (es : List WExp) (o : ℕ × ℕ) : ECirc W :=
  phaseC (wordPos Wd (Sum.elim inW (Sum.elim pad work)) dflt) (n * Wd)
    (wcirc Wd n (letsProg n es)) (progOut Wd n es (fun _ : Fin 1 => o) 0) a

theorem length_wordPhaseC_le (Wd : ℕ) {n G : ℕ} (inW : Fin n ↪ W)
    (pad : Fin n × Fin (Wd - 1) → W) (work : Fin G → W) (dflt a : W) (es : List WExp)
    (o : ℕ × ℕ) :
    (wordPhaseC Wd inW pad work dflt a es o).length ≤
      2 * (19 * (4 * (wcirc Wd n (letsProg n es)).length + 1)) + 4 :=
  length_phaseC_le _ _ _ _ _

/-- **A phase oracle from a let-program**: when the program computes the bit `f y` from the bits on
`inW` of the code of `y`, with clean padding, work and target wires, the circuit implements the
diagonal of `(-1)^{f}` exactly. -/
theorem Impl.of_wordPhase {Y : Type*} [Fintype Y] [DecidableEq Y] {E : Enc Y W} (y₀ : Y)
    {Wd n G : ℕ} (hWd : 2 ≤ Wd) {inW : Fin n ↪ W} {pad : Fin n × Fin (Wd - 1) → W}
    {work : Fin G → W} {dflt a : W}
    (hinj : Function.Injective (Sum.elim inW (Sum.elim pad work)))
    (ha : ∀ x, Sum.elim inW (Sum.elim pad work) x ≠ a)
    {es : List WExp} (hok : LetsOK es n) (hG : 2 + 6 * Wd ^ 2 * letsSize es ≤ G) {o : ℕ × ℕ}
    (hpad : ∀ y p, E.enc y (pad p) = 0) (hwork : ∀ y g, E.enc y (work g) = 0)
    (hea : ∀ y, E.enc y a = 0) (f : Y → ZMod 2)
    (hP : ∀ y, ProgBits Wd es (fun _ : Fin 1 => o) (fun i => E.enc y (inW i)) (fun _ => f y)) :
    Impl E (ECirc.eval (wordPhaseC Wd inW pad work dflt a es o)) (diagonal fun y => sgn (f y))
      0 := by
  obtain ⟨g1, -, g3⟩ := letCirc_spec (by omega) hok _
    (fun i _ => bitsZ_inRange hWd (fun i => E.enc y₀ (inW i)) i) (hP y₀).1
  have hl : (wcirc Wd n (letsProg n es)).length ≤ G := g3.trans hG
  refine phaseC_impl ((wordPos_inj _ dflt hinj).mono (by omega)) g1
    (progOut_lt hWd hok (hP y₀) 0) (fun m hm => ?_) E (fun y m hm1 hm2 => ?_) hea f
    (fun y => ?_)
  · obtain ⟨x, hx⟩ := wordPos_mem (Sum.elim inW (Sum.elim pad work)) dflt
      (show m < n * Wd + G by omega)
    rw [hx]; exact ha x
  · rw [wordPos_work (s := m) _ dflt hm1 (by omega)]
    exact hwork y _
  · have h := outs_progBits (f := Sum.elim inW (Sum.elim pad work)) (dflt := dflt) hWd hok
      (E.enc y) (fun p => hpad y p) (hP y)
    exact congrFun h 0

/-- **A reflection about the image of a basis embedding is a phase oracle**: the diagonal of
`(-1)^{[y ∈ S]}` for `S` the image. -/
theorem refl_eq_diagonal {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {e : X → Y}
    (he : Function.Injective e) (S : Y → Prop) [DecidablePred S] (hS : ∀ y, S y ↔ ∃ x, e x = y) :
    1 - (2 : ℂ) • (basisEmb e * (basisEmb e)ᴴ) =
      diagonal fun y => sgn (if S y then 1 else 0) := by
  rw [basisEmb_mul_conjTranspose he S hS, indMat, ← diagonal_one, ← diagonal_smul,
    diagonal_sub]
  congr 1; funext y
  by_cases h : S y <;> simp [h, sgn]; norm_num

/-- The negated reflection: the diagonal of `(-1)^{[y ∉ S]}`. -/
theorem neg_refl_eq_diagonal {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] {e : X → Y}
    (he : Function.Injective e) (S : Y → Prop) [DecidablePred S] (hS : ∀ y, S y ↔ ∃ x, e x = y) :
    -(1 - (2 : ℂ) • (basisEmb e * (basisEmb e)ᴴ)) =
      diagonal fun y => sgn (if S y then 0 else 1) := by
  rw [refl_eq_diagonal he S hS, diagonal_neg]
  congr 1; funext y
  by_cases h : S y <;> simp [h, sgn]


end Elem

end LinearQuerySynthesis

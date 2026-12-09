/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Elem.WordAct
import LinearQuerySynthesis.Refined.LinX

/-!
# Word inputs: compute, act, uncompute, permutations and phase oracles with linear gate counts

The circuits of `Elem/WordAct.lean` and `Elem/WordPerm.lean` read one bit per input word and charge
`6W²` gates per instruction. Here the compiled programs are those of `LinX.lean` (selections, gates
counted per instruction), and every input word carries `K` data bits on its own wires, the other
`Wd - K` bits of the word on clean padding wires.

* `wordsZ b`: the integer inputs, word `i` the number with bits `b (j + K i)`, `j < K`.
* `lwordPos`: the wires of the compiled program; `lwordPos_inj`, `lwordPos_input`.
* `LProgBits`: the let-program computes the bits `c` from the data bits `b`.
* `lwordBenRC`, **`lwordBenRC_spec`**: the Bennett circuit adds the output bits to the target
  wires; `lwordActC`, **`Impl.of_lwordAct`**: compute, act, uncompute.
* `lwordPermRC`, **`Impl.of_lwordPerm`**: a classical permutation of the data bits from a forward
  and an inverse program.
* `lwordPhaseC`, **`Impl.of_lwordPhase`**: the phase oracle of a computed bit.

Each circuit has at most `4(2 + lletsCost)` reversible gates per Bennett circuit, plus the copies.
-/

open scoped Matrix Matrix.Norms.L2Operator

namespace LinearQuerySynthesis

namespace Refined

namespace LX

open Matrix SLC Elem

/-! ### Input words -/

section Words

variable {n K : ℕ}

theorem flat_lt {n K i j : ℕ} (hi : i < n) (hj : j < K) : j + K * i < n * K := by
  have : K * i + K ≤ K * n := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hi
  rw [Nat.mul_comm n K]; omega

/-- **The integer inputs**: word `i` holds the number with bits `b (j + K i)`, `j < K`. -/
def wordsZ (b : Fin (n * K) → ZMod 2) (i : ℕ) : ℤ :=
  if h : i < n then (bitsNat fun j : Fin K => b ⟨j + K * i, flat_lt h j.2⟩ : ℤ) else 0

theorem wordsZ_nonneg (b : Fin (n * K) → ZMod 2) (i : ℕ) : 0 ≤ wordsZ b i := by
  unfold wordsZ; split_ifs <;> positivity

theorem wordsZ_lt (b : Fin (n * K) → ZMod 2) (i : ℕ) : wordsZ b i < 2 ^ K := by
  unfold wordsZ; split_ifs
  · exact_mod_cast bitsNat_lt _
  · positivity

theorem wordsZ_inRange {Wd : ℕ} (hK : K < Wd) (b : Fin (n * K) → ZMod 2) (i : ℕ) :
    InRange Wd (wordsZ b i) := by
  have h1 := wordsZ_nonneg b i
  have h2 := wordsZ_lt b i
  have h3 : (2 : ℤ) ^ K ≤ 2 ^ (Wd - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h4 : (0 : ℤ) ≤ 2 ^ (Wd - 1) := by positivity
  exact ⟨by linarith, by linarith⟩

/-- The bits of an input word. -/
theorem wordsZ_bit (b : Fin (n * K) → ZMod 2) {i : ℕ} (hi : i < n) (t : ℕ) :
    (wordsZ b i).toNat / 2 ^ t % 2 = if h : t < K then (b ⟨t + K * i, flat_lt hi h⟩).val else 0 := by
  rw [wordsZ, dite_eq_left hi, Int.toNat_natCast]
  split_ifs with h
  · have e := natBits_apply K (bitsNat fun j : Fin K => b ⟨j + K * i, flat_lt hi j.2⟩) ⟨t, h⟩
    rw [natBits_bitsNat, Nat.mod_eq_of_lt (bitsNat_lt _)] at e
    exact e.symm
  · have h1 := bitsNat_lt fun j : Fin K => b ⟨j + K * i, flat_lt hi j.2⟩
    have h2 : 2 ^ K ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.div_eq_of_lt (by omega)]

end Words

/-! ### The wires of a compiled program with word inputs -/

section Pos

variable {W : Type*}

theorem pos_of_lt_mul {s n Wd : ℕ} (h : s < n * Wd) : 0 < Wd :=
  Nat.pos_of_ne_zero fun e => by subst e; simp at h

/-- **The wires of a compiled program with word inputs**: bit `j < K` of input word `i` on the
data wire `f (inl (j + K i))`, bit `j ≥ K` on the padding wire `f (inr (inl (i, j - K)))`; gate
wire `g` on the work wire `f (inr (inr g))`. -/
def lwordPos (Wd K : ℕ) {n G : ℕ} (f : Fin (n * K) ⊕ ((Fin n × Fin (Wd - K)) ⊕ Fin G) → W)
    (dflt : W) (s : ℕ) : W :=
  if h : s < n * Wd then
    if hj : s % Wd < K then
      f (Sum.inl ⟨s % Wd + K * (s / Wd),
        flat_lt (Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at h)) hj⟩)
    else f (Sum.inr (Sum.inl (⟨s / Wd, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at h)⟩,
      ⟨s % Wd - K, by have := Nat.mod_lt s (pos_of_lt_mul h); omega⟩)))
  else if h' : s - n * Wd < G then f (Sum.inr (Sum.inr ⟨s - n * Wd, h'⟩)) else dflt

variable {Wd K n G : ℕ} (f : Fin (n * K) ⊕ ((Fin n × Fin (Wd - K)) ⊕ Fin G) → W) (dflt : W)

theorem lwordPos_data {s : ℕ} (hs : s < n * Wd) (hj : s % Wd < K) :
    ∃ d : Fin (n * K), lwordPos Wd K f dflt s = f (Sum.inl d) ∧
      (d : ℕ) = s % Wd + K * (s / Wd) :=
  ⟨_, by rw [lwordPos, dite_eq_left hs, dite_eq_left hj], rfl⟩

theorem lwordPos_pad {s : ℕ} (hs : s < n * Wd) (hj : ¬ s % Wd < K) :
    ∃ p : Fin n × Fin (Wd - K), lwordPos Wd K f dflt s = f (Sum.inr (Sum.inl p)) ∧
      (p.1 : ℕ) = s / Wd ∧ (p.2 : ℕ) = s % Wd - K :=
  ⟨_, by rw [lwordPos, dite_eq_left hs, dite_eq_right hj], rfl, rfl⟩

theorem lwordPos_work {s : ℕ} (hs : n * Wd ≤ s) (hG : s - n * Wd < G) :
    lwordPos Wd K f dflt s = f (Sum.inr (Sum.inr ⟨s - n * Wd, hG⟩)) := by
  rw [lwordPos, dite_eq_right (show ¬ s < n * Wd by omega), dite_eq_left hG]

/-- **The wires of a compiled program are distinct.** -/
theorem lwordPos_inj (hf : Function.Injective f) :
    InjBelow (lwordPos Wd K f dflt) (n * Wd + G) := by
  intro s t hs ht e
  have key : ∀ u, u = u / Wd * Wd + u % Wd := fun u => by
    rw [mul_comm]; exact (Nat.div_add_mod u Wd).symm
  by_cases hs1 : s < n * Wd <;> by_cases ht1 : t < n * Wd
  · have hWd := pos_of_lt_mul hs1
    have hsm := Nat.mod_lt s hWd
    have htm := Nat.mod_lt t hWd
    by_cases hs0 : s % Wd < K <;> by_cases ht0 : t % Wd < K
    · obtain ⟨d, hd, hd'⟩ := lwordPos_data f dflt hs1 hs0
      obtain ⟨d', he, he'⟩ := lwordPos_data f dflt ht1 ht0
      rw [hd, he] at e
      have e' := congrArg Fin.val (Sum.inl_injective (hf e))
      rw [hd', he'] at e'
      have hK : 0 < K := by omega
      have h1 : s / Wd = t / Wd := by
        have a1 : (s % Wd + K * (s / Wd)) / K = s / Wd := by
          rw [Nat.add_mul_div_left _ _ hK, Nat.div_eq_of_lt hs0, zero_add]
        have a2 : (t % Wd + K * (t / Wd)) / K = t / Wd := by
          rw [Nat.add_mul_div_left _ _ hK, Nat.div_eq_of_lt ht0, zero_add]
        rw [← a1, ← a2, e']
      have h2 : s % Wd = t % Wd := by rw [h1] at e'; omega
      rw [key s, key t, h1, h2]
    · obtain ⟨d, hd, _⟩ := lwordPos_data f dflt hs1 hs0
      obtain ⟨q, hq, _, _⟩ := lwordPos_pad f dflt ht1 ht0
      rw [hd, hq] at e
      exact absurd (hf e) (by simp)
    · obtain ⟨p, hp, _, _⟩ := lwordPos_pad f dflt hs1 hs0
      obtain ⟨d, hd, _⟩ := lwordPos_data f dflt ht1 ht0
      rw [hp, hd] at e
      exact absurd (hf e) (by simp)
    · obtain ⟨p, hp, hp1, hp2⟩ := lwordPos_pad f dflt hs1 hs0
      obtain ⟨q, hq, hq1, hq2⟩ := lwordPos_pad f dflt ht1 ht0
      rw [hp, hq] at e
      have e' := hf e
      simp only [Sum.inr.injEq, Sum.inl.injEq] at e'
      subst e'
      rw [key s, key t, ← hp1, ← hq1]
      congr 1
      omega
  · rw [lwordPos_work (s := t) f dflt (by omega) (by omega)] at e
    by_cases hs0 : s % Wd < K
    · obtain ⟨d, hd, _⟩ := lwordPos_data f dflt hs1 hs0
      rw [hd] at e; exact absurd (hf e) (by simp)
    · obtain ⟨p, hp, _, _⟩ := lwordPos_pad f dflt hs1 hs0
      rw [hp] at e; exact absurd (hf e) (by simp)
  · rw [lwordPos_work (s := s) f dflt (by omega) (by omega)] at e
    by_cases ht0 : t % Wd < K
    · obtain ⟨d, hd, _⟩ := lwordPos_data f dflt ht1 ht0
      rw [hd] at e; exact absurd (hf e) (by simp)
    · obtain ⟨q, hq, _, _⟩ := lwordPos_pad f dflt ht1 ht0
      rw [hq] at e; exact absurd (hf e) (by simp)
  · rw [lwordPos_work (s := s) f dflt (by omega) (by omega),
      lwordPos_work (s := t) f dflt (by omega) (by omega)] at e
    have e' := hf e
    simp only [Sum.inr.injEq, Fin.mk.injEq] at e'
    omega

/-- The wires of a compiled program are wires of `f`. -/
theorem lwordPos_mem {s : ℕ} (hs : s < n * Wd + G) : ∃ a, lwordPos Wd K f dflt s = f a := by
  by_cases h1 : s < n * Wd
  · by_cases h0 : s % Wd < K
    · obtain ⟨d, hd, _⟩ := lwordPos_data f dflt h1 h0; exact ⟨_, hd⟩
    · obtain ⟨p, hp, _⟩ := lwordPos_pad f dflt h1 h0; exact ⟨_, hp⟩
  · exact ⟨_, lwordPos_work (s := s) f dflt (by omega) (by omega)⟩

/-- **The inputs of a compiled program are the words of the data bits**, when the padding wires
are clean. -/
theorem lwordPos_input (x : St W) (hpad : ∀ p, x (f (Sum.inr (Sum.inl p))) = 0) {s : ℕ}
    (hs : s < n * Wd) (hK : K < Wd) :
    x (lwordPos Wd K f dflt s) = inBits Wd n (wordsZ fun d => x (f (Sum.inl d))) s := by
  have hWd := pos_of_lt_mul hs
  have hq : s / Wd < n := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hs)
  have hmod : wordsZ (fun d => x (f (Sum.inl d))) (s / Wd) % 2 ^ Wd =
      wordsZ (fun d => x (f (Sum.inl d))) (s / Wd) := by
    refine Int.emod_eq_of_lt (wordsZ_nonneg _ _) ?_
    have h1 := wordsZ_lt (fun d => x (f (Sum.inl d))) (s / Wd)
    have h2 : (2 : ℤ) ^ K ≤ 2 ^ Wd := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  rw [inBits, ite_eq_left hs, hmod, wordsZ_bit _ hq]
  by_cases h0 : s % Wd < K
  · obtain ⟨d, hd, hd'⟩ := lwordPos_data f dflt hs h0
    have hdx : d = ⟨s % Wd + K * (s / Wd), flat_lt hq h0⟩ := Fin.ext hd'
    rw [hd, dite_eq_left h0, hdx, ZMod.natCast_zmod_val]
  · obtain ⟨p, hp, _, _⟩ := lwordPos_pad f dflt hs h0
    rw [hp, hpad, dite_eq_right h0, Nat.cast_zero]

end Pos

/-! ### Outputs of a compiled program -/

section Outs

variable {W : Type*}

/-- **The let-program `xs` computes the bits `c` from the data bits `b`**: its values are in range
and output `q` is the bit `(o q).2` of the variable `(o q).1`, a nonnegative value. -/
def LProgBits (Wd : ℕ) {n K : ℕ} {ι : Type*} (xs : List LE) (o : ι → ℕ × ℕ)
    (b : Fin (n * K) → ZMod 2) (c : ι → ZMod 2) : Prop :=
  LLetsIn Wd xs (wordsZ b) n ∧ ∀ q, (o q).1 < n + xs.length ∧ (o q).2 < Wd ∧
    0 ≤ lletsEval xs (wordsZ b) n (o q).1 ∧
    (lletsEval xs (wordsZ b) n (o q).1).toNat / 2 ^ (o q).2 % 2 = (c q).val

/-- The output wires of a compiled program. -/
def lprogOut (Wd n : ℕ) {ι : Type*} (xs : List LE) (o : ι → ℕ × ℕ) (q : ι) : ℕ :=
  (lwout Wd n (lletsProg n xs) (lletsReg n xs (o q).1)).getD (o q).2 0

theorem lprogOut_lt {Wd n K : ℕ} {ι : Type*} (hK : K < Wd) {xs : List LE} (hok : LLetsOK xs n)
    {o : ι → ℕ × ℕ} {b : Fin (n * K) → ZMod 2} {c : ι → ZMod 2} (hP : LProgBits Wd xs o b c)
    (q : ι) : lprogOut Wd n xs o q < n * Wd + (lwcirc Wd n (lletsProg n xs)).length := by
  obtain ⟨-, g2, -⟩ := lletCirc_spec (by omega) hok (wordsZ b)
    (fun i _ => wordsZ_inRange hK b i) hP.1
  obtain ⟨hq1, hq2, -⟩ := hP.2 q
  obtain ⟨hH, hB⟩ := g2 _ hq1
  have hl : (o q).2 < (lwout Wd n (lletsProg n xs) (lletsReg n xs (o q).1)).length := by
    rw [hH.1]; exact hq2
  unfold lprogOut
  rw [List.getD_eq_getElem _ _ hl]
  exact hB _ (List.getElem_mem hl)

/-- **The outputs of a compiled let-program** on a state with clean padding wires are the bits it
computes. -/
theorem outs_lprogBits {Wd n K G m : ℕ} (hK : K < Wd)
    {f : Fin (n * K) ⊕ ((Fin n × Fin (Wd - K)) ⊕ Fin G) → W} {dflt : W} {xs : List LE}
    (hok : LLetsOK xs n) {o : Fin m → ℕ × ℕ} (x : St W)
    (hpad : ∀ p, x (f (Sum.inr (Sum.inl p))) = 0) {c : Fin m → ZMod 2}
    (hP : LProgBits Wd xs o (fun d => x (f (Sum.inl d))) c) :
    outs (lwordPos Wd K f dflt) (n * Wd) (lwcirc Wd n (lletsProg n xs)) (lprogOut Wd n xs o) x =
      c := by
  set b : Fin (n * K) → ZMod 2 := fun d => x (f (Sum.inl d)) with hb
  obtain ⟨g1, g2, -⟩ := lletCirc_spec (by omega) hok (wordsZ b)
    (fun i _ => wordsZ_inRange hK b i) hP.1
  funext q
  obtain ⟨hq1, hq2, hq3, hq4⟩ := hP.2 q
  have hH := (g2 _ hq1).1
  have hlt : lletsEval xs (wordsZ b) n (o q).1 < 2 ^ Wd := by
    have := (lletsEval_inRange hok hP.1 (fun i _ => wordsZ_inRange hK b i) _ hq1).2
    have h2 : (2 : ℤ) ^ (Wd - 1) ≤ 2 ^ Wd := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  show run (fun i => x (lwordPos Wd K f dflt i)) (n * Wd) (lwcirc Wd n (lletsProg n xs))
      (lprogOut Wd n xs o q) = c q
  rw [run_congr g1 (fun i hi => lwordPos_input f dflt x hpad hi hK) _
    (lprogOut_lt hK hok hP q)]
  apply ZMod.val_injective
  rw [lprogOut, holds_bit hH hq3 hlt hq2, hq4]

end Outs

/-! ### Compute, act, uncompute -/

section Act

variable {W : Type*} [DecidableEq W] [Fintype W]
variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- **The Bennett circuit** adding the outputs `o` of a let-program with word inputs to the wires
`outW`. -/
def lwordBenRC (Wd K : ℕ) {n m G : ℕ} (inW : Fin (n * K) ↪ W) (outW : Fin m ↪ W)
    (pad : Fin n × Fin (Wd - K) → W) (work : Fin G → W) (dflt : W) (xs : List LE)
    (o : Fin m → ℕ × ℕ) : RCirc W :=
  bennett (lwordPos Wd K (Sum.elim inW (Sum.elim pad work)) dflt) (n * Wd)
    (lwcirc Wd n (lletsProg n xs)) (List.ofFn fun j => (lprogOut Wd n xs o j, outW j))

theorem length_lwordBenRC_le (Wd K : ℕ) {n m G : ℕ} (inW : Fin (n * K) ↪ W) (outW : Fin m ↪ W)
    (pad : Fin n × Fin (Wd - K) → W) (work : Fin G → W) (dflt : W) (xs : List LE)
    (o : Fin m → ℕ × ℕ) :
    (lwordBenRC Wd K inW outW pad work dflt xs o).length ≤ 4 * (2 + lletsCost Wd xs) + m := by
  have h1 := length_bennett_le (lwordPos Wd K (Sum.elim inW (Sum.elim pad work)) dflt) (n * Wd)
    (lwcirc Wd n (lletsProg n xs)) (List.ofFn fun j => (lprogOut Wd n xs o j, outW j))
  have h2 := length_lletsCirc_le Wd n xs
  unfold lwordBenRC
  simp only [List.length_ofFn] at h1
  omega

/-- **The Bennett circuit of a let-program with word inputs**: on a state with clean padding and
work wires whose data bits the program maps to the bits `c`, the circuit adds `c` to the wires
`outW` and changes nothing else. -/
theorem lwordBenRC_spec {Wd K n m G : ℕ} (hK : K < Wd) {inW : Fin (n * K) ↪ W}
    {outW : Fin m ↪ W} {pad : Fin n × Fin (Wd - K) → W} {work : Fin G → W} {dflt : W}
    (hinj : Function.Injective (Sum.elim inW (Sum.elim pad work)))
    (hout : ∀ a j, Sum.elim inW (Sum.elim pad work) a ≠ outW j)
    {xs : List LE} (hok : LLetsOK xs n) (hG : 2 + lletsCost Wd xs ≤ G)
    {o : Fin m → ℕ × ℕ} {x : St W} {c : Fin m → ZMod 2}
    (hpad : ∀ p, x (pad p) = 0) (hwork : ∀ g, x (work g) = 0)
    (hP : LProgBits Wd xs o (fun i => x (inW i)) c) :
    RCirc.perm (lwordBenRC Wd K inW outW pad work dflt xs o) x =
      (wireLens outW).set x (fun j => x (outW j) + c j) := by
  set b : Fin (n * K) → ZMod 2 := fun i => x (inW i) with hb
  obtain ⟨g1, -, -⟩ := lletCirc_spec (by omega) hok (wordsZ b)
    (fun i _ => wordsZ_inRange hK b i) hP.1
  have hl : (lwcirc Wd n (lletsProg n xs)).length ≤ G := (length_lletsCirc_le Wd n xs).trans hG
  have hnd : ((List.ofFn fun j => (lprogOut Wd n xs o j, outW j)).map Prod.snd).Nodup := by
    simp only [List.map_ofFn, Function.comp_def]
    exact List.nodup_ofFn.2 outW.injective
  have ho := outs_lprogBits (f := Sum.elim inW (Sum.elim pad work)) (dflt := dflt) hK hok x
    (fun p => hpad p) hP
  obtain ⟨a1, a2⟩ := bennett_spec ((lwordPos_inj _ dflt hinj).mono (by omega)) g1 hnd
    (fun p hp => by obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hp; exact lprogOut_lt hK hok hP j)
    (fun p hp q hq => by
      obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hp
      obtain ⟨a, ha⟩ := lwordPos_mem (Sum.elim inW (Sum.elim pad work)) dflt
        (show q < n * Wd + G by omega)
      rw [ha]; exact hout a j)
    (fun q hq1 hq2 => by
      rw [lwordPos_work (s := q) _ dflt hq1 (by omega)]
      exact hwork _)
  unfold lwordBenRC
  funext w
  by_cases hw : ∃ j, outW j = w
  · obtain ⟨j, rfl⟩ := hw
    have a1' := a1 _ (List.mem_ofFn.2 ⟨j, rfl⟩)
    simp only at a1'
    rw [wireLens_set_tgt, a1']
    exact congrArg (x (outW j) + ·) (congrFun ho j)
  · simp only [not_exists] at hw
    rw [wireLens_set_of_not hw, a2 w fun p hp => by
      obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hp; exact hw j]

/-- **Compute, act, uncompute**: the Bennett circuit of the let-program, the circuit `c`, the
Bennett circuit again. -/
def lwordActC (Wd K : ℕ) {n m G : ℕ} (inW : Fin (n * K) ↪ W) (outW : Fin m ↪ W)
    (pad : Fin n × Fin (Wd - K) → W) (work : Fin G → W) (dflt : W) (xs : List LE)
    (o : Fin m → ℕ × ℕ) (c : ECirc W) : ECirc W :=
  RCirc.lower (lwordBenRC Wd K inW outW pad work dflt xs o) ++ c ++
    RCirc.lower (lwordBenRC Wd K inW outW pad work dflt xs o)

theorem length_lwordActC_le (Wd K : ℕ) {n m G : ℕ} (inW : Fin (n * K) ↪ W) (outW : Fin m ↪ W)
    (pad : Fin n × Fin (Wd - K) → W) (work : Fin G → W) (dflt : W) (xs : List LE)
    (o : Fin m → ℕ × ℕ) (c : ECirc W) :
    (lwordActC Wd K inW outW pad work dflt xs o c).length ≤
      2 * (19 * (4 * (2 + lletsCost Wd xs) + m)) + c.length := by
  have h1 := RCirc.length_lower_le (lwordBenRC Wd K inW outW pad work dflt xs o)
  have h2 := length_lwordBenRC_le Wd K inW outW pad work dflt xs o
  simp only [lwordActC, List.length_append]
  omega

/-- **Compute, act, uncompute, as an implementation**: when the let-program computes the bits
`cv y` from the data bits of every code, with clean padding, work and output wires, and the
circuit `c` implements `G` through the encoding `E'` with `cv y` written on `outW`, the conjugated
circuit implements `G` through `E` with the same error. -/
theorem Impl.of_lwordAct {E : Enc Y W} {Wd K n m G : ℕ} (hK : K < Wd) {inW : Fin (n * K) ↪ W}
    {outW : Fin m ↪ W} {pad : Fin n × Fin (Wd - K) → W} {work : Fin G → W} {dflt : W}
    (hinj : Function.Injective (Sum.elim inW (Sum.elim pad work)))
    (hout : ∀ a j, Sum.elim inW (Sum.elim pad work) a ≠ outW j)
    {xs : List LE} (hok : LLetsOK xs n) (hG : 2 + lletsCost Wd xs ≤ G)
    {o : Fin m → ℕ × ℕ}
    (hpad : ∀ y p, E.enc y (pad p) = 0) (hwork : ∀ y g, E.enc y (work g) = 0)
    (hout0 : ∀ y j, E.enc y (outW j) = 0) (cv : Y → Fin m → ZMod 2)
    (hP : ∀ y, LProgBits Wd xs o (fun i => E.enc y (inW i)) (cv y))
    {E' : Enc Y W} (hE' : ∀ y, E'.enc y = (wireLens outW).set (E.enc y) (cv y))
    {c : ECirc W} {Gm : Matrix Y Y ℂ} {ε : ℝ} (hM : Impl E' c.eval Gm ε) :
    Impl E (lwordActC Wd K inW outW pad work dflt xs o c).eval Gm ε := by
  have h1 : ∀ y, RCirc.perm (lwordBenRC Wd K inW outW pad work dflt xs o) (E.enc y) =
      (wireLens outW).set (E.enc y) (cv y) := by
    intro y
    rw [lwordBenRC_spec hK hinj hout hok hG (hpad y) (hwork y) (hP y)]
    congr 1; funext j; rw [hout0, zero_add]
  have hset : ∀ y, ∀ a, (wireLens outW).set (E.enc y) (cv y) (Sum.elim inW (Sum.elim pad work) a) =
      E.enc y (Sum.elim inW (Sum.elim pad work) a) := fun y a =>
    wireLens_set_of_not (fun j e => hout a j e.symm) _ _
  unfold lwordActC
  refine Impl.conj_circ (fun y => ?_) (Impl.congr_enc (fun y => ?_) hM)
  · show RCirc.perm _ (RCirc.perm _ (E.enc y)) = E.enc y
    rw [h1, lwordBenRC_spec hK hinj hout hok hG (c := cv y)
      (fun p => (hset y (Sum.inr (Sum.inl p))).trans (hpad y p))
      (fun g => (hset y (Sum.inr (Sum.inr g))).trans (hwork y g))
      (by
        have : (fun i => (wireLens outW).set (E.enc y) (cv y) (inW i)) =
            fun i => E.enc y (inW i) := funext fun i => hset y (Sum.inl i)
        rw [this]; exact hP y)]
    funext w
    by_cases hw : ∃ j, outW j = w
    · obtain ⟨j, rfl⟩ := hw
      rw [wireLens_set_tgt, wireLens_set_tgt, hout0]
      generalize cv y j = b
      revert b; decide
    · simp only [not_exists] at hw
      rw [wireLens_set_of_not hw, wireLens_set_of_not hw]
  · rw [hE']
    exact (h1 y).symm

end Act

/-! ### Permutations of data bits -/

section Perm

variable {W : Type*} [DecidableEq W] [Fintype W]

/-- **The permutation circuit of two let-programs with word inputs** on the data bits `inW`, with
copy wires `outW`, padding wires `pad` and work wires `work`. -/
def lwordPermRC (Wd K : ℕ) {n G : ℕ} (inW outW : Fin (n * K) ↪ W)
    (pad : Fin n × Fin (Wd - K) → W) (work : Fin G → W) (dflt : W) (xsF xsI : List LE)
    (oF oI : Fin (n * K) → ℕ × ℕ) : RCirc W :=
  permRC inW outW (lwordPos Wd K (Sum.elim inW (Sum.elim pad work)) dflt) (n * Wd)
    (lwcirc Wd n (lletsProg n xsF)) (lprogOut Wd n xsF oF)
    (lwordPos Wd K (Sum.elim outW (Sum.elim pad work)) dflt) (n * Wd)
    (lwcirc Wd n (lletsProg n xsI)) (lprogOut Wd n xsI oI)

theorem length_lwordPermRC_le (Wd K : ℕ) {n G : ℕ} (inW outW : Fin (n * K) ↪ W)
    (pad : Fin n × Fin (Wd - K) → W) (work : Fin G → W) (dflt : W) (xsF xsI : List LE)
    (oF oI : Fin (n * K) → ℕ × ℕ) :
    (lwordPermRC Wd K inW outW pad work dflt xsF xsI oF oI).length ≤
      4 * (2 + lletsCost Wd xsF) + 4 * (2 + lletsCost Wd xsI) + 5 * (n * K) := by
  have h := length_permRC_le inW outW (lwordPos Wd K (Sum.elim inW (Sum.elim pad work)) dflt)
    (n * Wd) (lwcirc Wd n (lletsProg n xsF)) (lprogOut Wd n xsF oF)
    (lwordPos Wd K (Sum.elim outW (Sum.elim pad work)) dflt) (n * Wd)
    (lwcirc Wd n (lletsProg n xsI)) (lprogOut Wd n xsI oI)
  have h1 := length_lletsCirc_le Wd n xsF
  have h2 := length_lletsCirc_le Wd n xsI
  unfold lwordPermRC
  omega

/-- **The lowered permutation circuit**, for a common bound `B` on the work wires of both programs. -/
theorem length_lowerLPerm_le (Wd K : ℕ) {n G : ℕ} (inW outW : Fin (n * K) ↪ W)
    (pad : Fin n × Fin (Wd - K) → W) (work : Fin G → W) (dflt : W) (xsF xsI : List LE)
    (oF oI : Fin (n * K) → ℕ × ℕ) {B : ℕ} (hF : 2 + lletsCost Wd xsF ≤ B)
    (hI : 2 + lletsCost Wd xsI ≤ B) :
    (RCirc.lower (lwordPermRC Wd K inW outW pad work dflt xsF xsI oF oI)).length ≤
      19 * (8 * B + 5 * (n * K)) := by
  have h1 := RCirc.length_lower_le (lwordPermRC Wd K inW outW pad work dflt xsF xsI oF oI)
  have h2 := length_lwordPermRC_le Wd K inW outW pad work dflt xsF xsI oF oI
  omega

/-- **The permutation circuit of two let-programs with word inputs**: on a state whose copy,
padding and work wires are clean, if the forward program computes the bits `c` from the data bits
and the inverse program computes the data bits back from `c`, the circuit writes `c` on `inW` and
changes nothing else. -/
theorem lwordPermRC_spec {Wd K n G : ℕ} (hK : K < Wd) {inW outW : Fin (n * K) ↪ W}
    {pad : Fin n × Fin (Wd - K) → W} {work : Fin G → W} {dflt : W}
    (hinj : Function.Injective (Sum.elim inW (Sum.elim outW (Sum.elim pad work))))
    {xsF xsI : List LE} {oF oI : Fin (n * K) → ℕ × ℕ} (hokF : LLetsOK xsF n)
    (hokI : LLetsOK xsI n) (hGF : 2 + lletsCost Wd xsF ≤ G) (hGI : 2 + lletsCost Wd xsI ≤ G)
    {x : St W} {c : Fin (n * K) → ZMod 2}
    (hpad : ∀ p, x (pad p) = 0) (hwork : ∀ g, x (work g) = 0) (hout0 : ∀ j, x (outW j) = 0)
    (hF : LProgBits Wd xsF oF (fun i => x (inW i)) c)
    (hI : LProgBits Wd xsI oI c (fun i => x (inW i))) :
    RCirc.perm (lwordPermRC Wd K inW outW pad work dflt xsF xsI oF oI) x =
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
  set b : Fin (n * K) → ZMod 2 := fun i => x (inW i) with hb
  obtain ⟨f1, -, -⟩ := lletCirc_spec (by omega) hokF (wordsZ b)
    (fun i _ => wordsZ_inRange hK b i) hF.1
  obtain ⟨i1, -, -⟩ := lletCirc_spec (by omega) hokI (wordsZ c)
    (fun i _ => wordsZ_inRange hK c i) hI.1
  have hlF : (lwcirc Wd n (lletsProg n xsF)).length ≤ G :=
    (length_lletsCirc_le Wd n xsF).trans hGF
  have hlI : (lwcirc Wd n (lletsProg n xsI)).length ≤ G :=
    (length_lletsCirc_le Wd n xsI).trans hGI
  have hoF : outs (lwordPos Wd K (Sum.elim inW (Sum.elim pad work)) dflt) (n * Wd)
      (lwcirc Wd n (lletsProg n xsF)) (lprogOut Wd n xsF oF) x = c :=
    outs_lprogBits (f := Sum.elim inW (Sum.elim pad work)) hK hokF x hpad hF
  set x' := (wireLens outW).set x c with hx'
  have hx'o : (fun i => x' (outW i)) = c := funext fun i => wireLens_set_tgt _ _ _ _
  have hoI : outs (lwordPos Wd K (Sum.elim outW (Sum.elim pad work)) dflt) (n * Wd)
      (lwcirc Wd n (lletsProg n xsI)) (lprogOut Wd n xsI oI) x' = b := by
    refine outs_lprogBits (f := Sum.elim outW (Sum.elim pad work)) hK hokI x' (fun p => ?_) ?_
    · show x' (pad p) = 0
      rw [hx', wireLens_set_of_not fun j e => hpo p j e.symm]
      exact hpad p
    · show LProgBits Wd xsI oI (fun i => x' (outW i)) b
      rw [hx'o]; exact hI
  unfold lwordPermRC
  rw [permRC_spec hio ((lwordPos_inj _ dflt hinjF).mono (by omega)) f1
      (fun j => lprogOut_lt hK hokF hF j)
      (fun j q hq => by
        obtain ⟨a, ha⟩ := lwordPos_mem (Sum.elim inW (Sum.elim pad work)) dflt
          (show q < n * Wd + G by omega)
        rw [ha]
        rcases a with i | p | g
        · exact hio i j
        · exact hpo p j
        · exact hwo g j)
      ((lwordPos_inj _ dflt hinjI).mono (by omega)) i1
      (fun j => lprogOut_lt hK hokI hI j)
      (fun j q hq => by
        obtain ⟨a, ha⟩ := lwordPos_mem (Sum.elim outW (Sum.elim pad work)) dflt
          (show q < n * Wd + G by omega)
        rw [ha]
        rcases a with i | p | g
        · exact fun e => hio j i e.symm
        · exact hpi p j
        · exact hwi g j)
      (fun j q hq1 hq2 => by
        rw [lwordPos_work (s := q) _ dflt hq1 (by omega)]
        exact hwo _ j)
      (fun q hq1 hq2 => by
        rw [lwordPos_work (s := q) _ dflt hq1 (by omega)]
        exact hwork _)
      (fun q hq1 hq2 => by
        rw [lwordPos_work (s := q) _ dflt hq1 (by omega)]
        exact hwork _)
      hout0
      (fun j => by rw [hoF, ← hx', hoI]), hoF]

/-- **A classical permutation of an encoded register from two let-programs with word inputs**:
when the data bits on `inW` determine the code (the rest unchanged by `τ`), with clean copy,
padding and work wires, and the forward and inverse programs compute the permuted bits, the
lowered circuit implements `permMat τ` exactly. -/
theorem Impl.of_lwordPerm {Y : Type*} [Fintype Y] [DecidableEq Y] {E : Enc Y W}
    {τ : Equiv.Perm Y} {Wd K n G : ℕ} (hK : K < Wd) {inW outW : Fin (n * K) ↪ W}
    {pad : Fin n × Fin (Wd - K) → W} {work : Fin G → W} {dflt : W}
    (hinj : Function.Injective (Sum.elim inW (Sum.elim outW (Sum.elim pad work))))
    {xsF xsI : List LE} {oF oI : Fin (n * K) → ℕ × ℕ} (hokF : LLetsOK xsF n)
    (hokI : LLetsOK xsI n) (hGF : 2 + lletsCost Wd xsF ≤ G) (hGI : 2 + lletsCost Wd xsI ≤ G)
    (hpad : ∀ y p, E.enc y (pad p) = 0) (hwork : ∀ y g, E.enc y (work g) = 0)
    (hout0 : ∀ y j, E.enc y (outW j) = 0)
    (hrest : ∀ y w, (∀ j, inW j ≠ w) → E.enc (τ y) w = E.enc y w)
    (hF : ∀ y, LProgBits Wd xsF oF (fun i => E.enc y (inW i)) (fun i => E.enc (τ y) (inW i)))
    (hI : ∀ y, LProgBits Wd xsI oI (fun i => E.enc (τ y) (inW i)) (fun i => E.enc y (inW i))) :
    Impl E (ECirc.eval (RCirc.lower (lwordPermRC Wd K inW outW pad work dflt xsF xsI oF oI)))
      (permMat τ) 0 := by
  rw [RCirc.eval_lower]
  refine Impl.of_perm fun y => ?_
  rw [lwordPermRC_spec hK hinj hokF hokI hGF hGI (hpad y) (hwork y) (hout0 y) (hF y) (hI y)]
  funext w
  by_cases hw : ∃ j, inW j = w
  · obtain ⟨j, rfl⟩ := hw
    rw [wireLens_set_tgt]
  · simp only [not_exists] at hw
    rw [wireLens_set_of_not hw, hrest y w hw]

end Perm

/-! ### Phase oracles -/

section Phase

variable {W : Type*} [DecidableEq W] [Fintype W]

/-- **The phase oracle of a let-program with word inputs**: compute bit `o.2` of variable `o.1`
onto the clean wire `a`, apply `Z`, uncompute. -/
def lwordPhaseC (Wd K : ℕ) {n G : ℕ} (inW : Fin (n * K) ↪ W) (pad : Fin n × Fin (Wd - K) → W)
    (work : Fin G → W) (dflt a : W) (xs : List LE) (o : ℕ × ℕ) : ECirc W :=
  phaseC (lwordPos Wd K (Sum.elim inW (Sum.elim pad work)) dflt) (n * Wd)
    (lwcirc Wd n (lletsProg n xs)) (lprogOut Wd n xs (fun _ : Fin 1 => o) 0) a

theorem length_lwordPhaseC_le (Wd K : ℕ) {n G : ℕ} (inW : Fin (n * K) ↪ W)
    (pad : Fin n × Fin (Wd - K) → W) (work : Fin G → W) (dflt a : W) (xs : List LE)
    (o : ℕ × ℕ) :
    (lwordPhaseC Wd K inW pad work dflt a xs o).length ≤
      2 * (19 * (4 * (2 + lletsCost Wd xs) + 1)) + 4 := by
  have h1 := length_phaseC_le (lwordPos Wd K (Sum.elim inW (Sum.elim pad work)) dflt) (n * Wd)
    (lwcirc Wd n (lletsProg n xs)) (lprogOut Wd n xs (fun _ : Fin 1 => o) 0) a
  have h2 := length_lletsCirc_le Wd n xs
  unfold lwordPhaseC
  omega

/-- **A phase oracle from a let-program with word inputs**: when the program computes the bit
`f y` from the data bits of the code of `y`, with clean padding, work and target wires, the
circuit implements the diagonal of `(-1)^{f}` exactly. -/
theorem Impl.of_lwordPhase {Y : Type*} [Fintype Y] [DecidableEq Y] {E : Enc Y W} (y₀ : Y)
    {Wd K n G : ℕ} (hK : K < Wd) {inW : Fin (n * K) ↪ W} {pad : Fin n × Fin (Wd - K) → W}
    {work : Fin G → W} {dflt a : W}
    (hinj : Function.Injective (Sum.elim inW (Sum.elim pad work)))
    (ha : ∀ x, Sum.elim inW (Sum.elim pad work) x ≠ a)
    {xs : List LE} (hok : LLetsOK xs n) (hG : 2 + lletsCost Wd xs ≤ G) {o : ℕ × ℕ}
    (hpad : ∀ y p, E.enc y (pad p) = 0) (hwork : ∀ y g, E.enc y (work g) = 0)
    (hea : ∀ y, E.enc y a = 0) (f : Y → ZMod 2)
    (hP : ∀ y, LProgBits Wd xs (fun _ : Fin 1 => o) (fun i => E.enc y (inW i)) (fun _ => f y)) :
    Impl E (ECirc.eval (lwordPhaseC Wd K inW pad work dflt a xs o))
      (diagonal fun y => sgn (f y)) 0 := by
  obtain ⟨g1, -, -⟩ := lletCirc_spec (by omega) hok _
    (fun i _ => wordsZ_inRange hK (fun i => E.enc y₀ (inW i)) i) (hP y₀).1
  have hl : (lwcirc Wd n (lletsProg n xs)).length ≤ G := (length_lletsCirc_le Wd n xs).trans hG
  refine phaseC_impl ((lwordPos_inj _ dflt hinj).mono (by omega)) g1
    (lprogOut_lt hK hok (hP y₀) 0) (fun q hq => ?_) E (fun y q hq1 hq2 => ?_) hea f
    (fun y => ?_)
  · obtain ⟨x, hx⟩ := lwordPos_mem (Sum.elim inW (Sum.elim pad work)) dflt
      (show q < n * Wd + G by omega)
    rw [hx]; exact ha x
  · rw [lwordPos_work (s := q) _ dflt hq1 (by omega)]
    exact hwork y _
  · have h := outs_lprogBits (f := Sum.elim inW (Sum.elim pad work)) (dflt := dflt) hK hok
      (E.enc y) (fun p => hpad y p) (hP y)
    exact congrFun h 0

end Phase

end LX

end Refined

end LinearQuerySynthesis

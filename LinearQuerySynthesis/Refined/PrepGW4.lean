/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.PrepGW3
import LinearQuerySynthesis.Refined.LinHh

/-!
# The preparation on the words of the wire oracle in elementary gates: the interval unitary

The interval unitary of the wire words, `IvB.famWUW = ivW (adW …)`, is one amplification round
of the attenuated preparation `A = crotW · (hadAt h ⊗ 1)` with the reflections about the clean
offset, workspace and flag, and about the flag `1` with a clean workspace, then the flag flip. Its
adjoint is `A† R_υ A (-R_ι) A† X_f`. Every factor is implemented exactly on the register of the
preparation:

* the Hadamards on the low `h` offset bits by the circuit of the equal-register construction with the linear mask flip
  (`LHh.lpHh_impl`), the width
  being the width field of the wire word (`xHh_impl`);
* the flag rotation and its adjoint by the coefficient gadget (`xCr_impl`, `xCrAdj_impl`);
* `-R_ι` by the zero test of the offset, the workspace and the flag, read as one word
  (`nzProg`, `xNRι_impl`);
* `R_υ` by the test `[workspace clean ∧ flag = 1]`, the equality of one word to `2 ^ (r + 2)`
  (`eqProg`, `xRυ_impl`);
* the flag flip by one `X` (`xFlip_impl`).

**`xUd_impl`**: the circuit implements `ctrl c ↦ (famWUW (c.2.2.1))†`, exactly.
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false

namespace LinearQuerySynthesis

namespace Refined

namespace PrepGW

open Matrix SLC Elem PrepX PrepG CoefG LX

/-! ### The tests `[V ≠ 0]` and `[V = c]` of one word -/

section Tests

theorem bitsNat_eq_zero_iff {K : ℕ} (w : Fin K → ZMod 2) : bitsNat w = 0 ↔ ∀ j, w j = 0 := by
  constructor
  · intro h j
    have := natBits_bitsNat w
    rw [h] at this
    rw [← this]
    apply ZMod.val_injective
    rw [natBits_apply]; simp
  · intro h
    rw [bitsNat_eq_sum]
    exact Finset.sum_eq_zero fun j _ => by rw [h j]; simp

theorem LProgBits_of_eq {Wd n K : ℕ} {ι : Type*} {xs : List LE} {o : ι → ℕ × ℕ}
    {b : Fin (n * K) → ZMod 2} {c c' : ι → ZMod 2} (h : LProgBits Wd xs o b c) (hc : c = c') :
    LProgBits Wd xs o b c' := hc ▸ h

/-- **The test `[V ≠ 0]`** of a word `V` of `N` bits: `1 + ⌊(V - 1) / 2^N⌋`. -/
def nzProg (N : ℕ) : List LE := [.e (.add (.cst 1) (.sar (.sub (.var 0) (.cst 1)) N))]

/-- **The test `[V = c]`** of a word `V` of `N` bits: `⌊(V - c) / 2^N⌋ - ⌊(V - c - 1) / 2^N⌋`. -/
def eqProg (N c : ℕ) : List LE :=
  [.e (.sub (.sar (.sub (.var 0) (.cst c)) N) (.sar (.sub (.var 0) (.cst (c + 1))) N))]

theorem nzProg_ok (N : ℕ) : LLetsOK (nzProg N) 1 := by
  refine lletsOK_cons ?_ (lletsOK_nil _)
  simp only [LE.VarsLt, WExp.VarsLt, true_and, and_true]
  omega

theorem eqProg_ok (N c : ℕ) : LLetsOK (eqProg N c) 1 := by
  refine lletsOK_cons ?_ (lletsOK_nil _)
  simp only [LE.VarsLt, WExp.VarsLt, and_true]
  omega

theorem lletsCost_nzProg (N W : ℕ) : lletsCost W (nzProg N) = 13 * W := by
  simp only [lletsCost, nzProg, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LE.cost,
    wcostE]
  ring

theorem lletsCost_eqProg (N c W : ℕ) : lletsCost W (eqProg N c) = 20 * W := by
  simp only [lletsCost, eqProg, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LE.cost,
    wcostE]
  ring

theorem inRange_two (N : ℕ) {x : ℤ} :
    InRange (N + 2) x ↔ -(2 * 2 ^ N) ≤ x ∧ x < 2 * 2 ^ N := by
  have : (2 : ℤ) ^ (N + 2 - 1) = 2 * 2 ^ N := by
    rw [show N + 2 - 1 = N + 1 by omega, pow_succ]; ring
  rw [InRange, this]

/-- The floor of `x / 2^N` for `-2^N ≤ x < 2^N`: `-1` or `0`. -/
theorem sar_sign {N : ℕ} {x : ℤ} (h0 : -(2 ^ N) ≤ x) (h1 : x < 2 ^ N) :
    x / 2 ^ N = if x < 0 then -1 else 0 := by
  split_ifs with h
  · exact ediv_pow_neg_one h0 h
  · exact Int.ediv_eq_zero_of_lt (by omega) h1

/-- **The test `[V ≠ 0]` is in range and computes the bit.** -/
theorem nzProg_bits {N : ℕ} (b : Fin (1 * N) → ZMod 2) :
    LProgBits (N + 2) (nzProg N) (fun _ : Fin 1 => (1, 0)) b
      (fun _ => if wordsZ b 0 = 0 then 0 else 1) := by
  obtain ⟨V, hV⟩ : ∃ V, wordsZ b 0 = V := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F, lletsEval (nzProg N) (wordsZ b) 1 = F := ⟨_, rfl⟩
  have h0 : 0 ≤ V := hV ▸ wordsZ_nonneg b 0
  have h1 : V < 2 ^ N := hV ▸ wordsZ_lt b 0
  have hp : (0 : ℤ) < 2 ^ N := by positivity
  have f0 : F 0 = V := by
    rw [← hF, lletsEval_lt _ _ _ (by norm_num)]; exact hV
  have hs : (V - 1) / 2 ^ N = if V - 1 < 0 then -1 else 0 := sar_sign (by omega) (by omega)
  have hfix := lletsEval_fix _ (wordsZ b) _ (nzProg_ok N) 0 (by simp [nzProg])
  rw [hF] at hfix
  have f1 : F 1 = if V = 0 then 0 else 1 := by
    rw [hfix]
    show 1 + (F 0 - 1) / 2 ^ N = _
    rw [f0, hs]
    split_ifs <;> omega
  refine ⟨LLetsIn_of_fix _ _ _ _ (nzProg_ok N) fun j hj => ?_, fun _ => ⟨?_, ?_, ?_, ?_⟩⟩
  · have hj0 : j = 0 := by simpa [nzProg] using hj
    subst hj0
    rw [hF]
    simp only [nzProg, List.getElem_cons_zero, LE.AllIn, WExp.AllIn, WExp.eval, inRange_two, f0,
      hs]
    split_ifs <;> omega
  · show 1 < 1 + 1
    omega
  · show 0 < N + 2
    omega
  · show 0 ≤ lletsEval (nzProg N) (wordsZ b) 1 1
    rw [hF, f1]
    split_ifs <;> norm_num
  · show (lletsEval (nzProg N) (wordsZ b) 1 1).toNat / 2 ^ 0 % 2 =
      (if wordsZ b 0 = 0 then (0 : ZMod 2) else 1).val
    rw [hF, f1, hV]
    split_ifs <;> rfl

/-- **The test `[V = c]` is in range and computes the bit.** -/
theorem eqProg_bits {N c : ℕ} (hc : c < 2 ^ N) (b : Fin (1 * N) → ZMod 2) :
    LProgBits (N + 2) (eqProg N c) (fun _ : Fin 1 => (1, 0)) b
      (fun _ => if wordsZ b 0 = c then 1 else 0) := by
  obtain ⟨V, hV⟩ : ∃ V, wordsZ b 0 = V := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F, lletsEval (eqProg N c) (wordsZ b) 1 = F := ⟨_, rfl⟩
  have h0 : 0 ≤ V := hV ▸ wordsZ_nonneg b 0
  have h1 : V < 2 ^ N := hV ▸ wordsZ_lt b 0
  have hcz : (c : ℤ) < 2 ^ N := by exact_mod_cast hc
  have hc0 : (0 : ℤ) ≤ c := by positivity
  have f0 : F 0 = V := by
    rw [← hF, lletsEval_lt _ _ _ (by norm_num)]; exact hV
  have hs1 : (V - c) / 2 ^ N = if V - c < 0 then -1 else 0 := sar_sign (by omega) (by omega)
  have hs2 : (V - (c + 1)) / 2 ^ N = if V - (c + 1) < 0 then -1 else 0 :=
    sar_sign (by omega) (by omega)
  have hfix := lletsEval_fix _ (wordsZ b) _ (eqProg_ok N c) 0 (by simp [eqProg])
  rw [hF] at hfix
  have f1 : F 1 = if V = c then 1 else 0 := by
    rw [hfix]
    show (F 0 - c) / 2 ^ N - (F 0 - (c + 1)) / 2 ^ N = _
    rw [f0, hs1, hs2]
    split_ifs <;> omega
  refine ⟨LLetsIn_of_fix _ _ _ _ (eqProg_ok N c) fun j hj => ?_, fun _ => ⟨?_, ?_, ?_, ?_⟩⟩
  · have hj0 : j = 0 := by simpa [eqProg] using hj
    subst hj0
    rw [hF]
    simp only [eqProg, List.getElem_cons_zero, LE.AllIn, WExp.AllIn, WExp.eval, inRange_two, f0,
      hs1, hs2]
    split_ifs <;> omega
  · show 1 < 1 + 1
    omega
  · show 0 < N + 2
    omega
  · show 0 ≤ lletsEval (eqProg N c) (wordsZ b) 1 1
    rw [hF, f1]
    split_ifs <;> norm_num
  · show (lletsEval (eqProg N c) (wordsZ b) 1 1).toNat / 2 ^ 0 % 2 =
      (if wordsZ b 0 = c then (1 : ZMod 2) else 0).val
    rw [hF, f1, hV]
    split_ifs <;> rfl

/-- The value of one word of `N` bits read as all its data bits. -/
theorem wordsZ_one (N : ℕ) (b : Fin (1 * N) → ZMod 2) :
    wordsZ b 0 = (bitsNat fun j : Fin N => b ⟨j, by have := j.2; omega⟩ : ℤ) := by
  rw [wordsZ, dite_eq_left (by norm_num)]
  congr 2

theorem wordsZ_one_eq_zero_iff {N : ℕ} (b : Fin (1 * N) → ZMod 2) :
    wordsZ b 0 = 0 ↔ ∀ j, b j = 0 := by
  rw [wordsZ_one, Nat.cast_eq_zero, bitsNat_eq_zero_iff]
  constructor
  · intro h j
    have := h ⟨j, by have := j.2; omega⟩
    exact this
  · intro h j
    exact h _

theorem wordsZ_one_eq_pow_iff {K : ℕ} (b : Fin (1 * (K + 1)) → ZMod 2) :
    wordsZ b 0 = ((2 ^ K : ℕ) : ℤ) ↔
      (∀ j : Fin K, b ⟨j, by have := j.2; omega⟩ = 0) ∧ b ⟨K, by omega⟩ = 1 := by
  rw [wordsZ_one, Nat.cast_inj, bitsNat_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last]
  have hlt := bitsNat_lt fun j : Fin K => b ⟨j, by have := j.2; omega⟩
  have h01 := bit01 (b ⟨K, by omega⟩)
  constructor
  · intro h
    rcases h01 with h' | h'
    · rw [h'] at h
      omega
    · rw [h'] at h
      have hz : bitsNat (fun j : Fin K => b ⟨j, by have := j.2; omega⟩) = 0 := by omega
      exact ⟨(bitsNat_eq_zero_iff _).1 hz, (zmod2_eq_one_iff _).2 h'⟩
  · rintro ⟨hz, ho⟩
    rw [(bitsNat_eq_zero_iff _).2 hz, ho]
    show 0 + 2 ^ K * 1 = 2 ^ K
    ring

end Tests

/-! ### The wires and ancillas of the reflections -/

section RWires

/-- The work wires of the two tests. -/
def gNι (q r : ℕ) : ℕ := 2 + 13 * ((q + (r + 2) + 1) + 2)
def gNυ (r : ℕ) : ℕ := 2 + 20 * (((r + 2) + 1) + 2)

/-- **The ancillas of the two reflections**: padding and work wires of each test, one phase
target. -/
abbrev RPA (q r : ℕ) := ((Fin 1 × Fin ((q + (r + 2) + 1) + 2 - (q + (r + 2) + 1))) ⊕ Fin (gNι q r)) ⊕
  (((Fin 1 × Fin (((r + 2) + 1) + 2 - ((r + 2) + 1))) ⊕ Fin (gNυ r)) ⊕ Unit)

variable {K₁ q Kh r β : ℕ} {WT : Type*} [Fintype WT] [DecidableEq WT] {P : Type*} [Fintype P]
  [DecidableEq P] (ga : GPA q r ↪ P)

theorem r2_lt_nW (r : ℕ) {j : ℕ} (h : j < r + 2) : j < nW r := by unfold nW; omega

variable (K₁ Kh β WT) in
/-- The bits of the first test: the offset, the workspace (branch, integer, failure), the flag. -/
def rιInF (j : Fin (q + (r + 2) + 1)) : XWg K₁ q Kh r β WT P :=
  if h1 : (j : ℕ) < q then offW K₁ q Kh r β WT ⟨j, h1⟩
  else if h2 : (j : ℕ) < q + (r + 2) then gwA K₁ Kh β WT ga ⟨(j : ℕ) - q, r2_lt_nW r (by omega)⟩
  else flagW K₁ q Kh r β WT

variable (K₁ Kh β WT) in
/-- The bits of the second test: the workspace, the flag. -/
def rυInF (j : Fin ((r + 2) + 1)) : XWg K₁ q Kh r β WT P :=
  if h2 : (j : ℕ) < r + 2 then gwA K₁ Kh β WT ga ⟨j, r2_lt_nW r h2⟩
  else flagW K₁ q Kh r β WT

theorem rιInF_inj : Function.Injective (rιInF K₁ Kh β WT ga) := by
  intro j j' h
  have hj := j.2
  have hj' := j'.2
  unfold rιInF at h
  split_ifs at h with h1 h2 h3 h4 h5 h6 h7 h8
  all_goals first
    | (simp only [offW, Sum.inl.injEq, Sum.inr.injEq, Fin.mk.injEq] at h; ext; omega)
    | (have := (gwA K₁ Kh β WT ga).injective h; simp only [Fin.mk.injEq] at this; ext; omega)
    | (exact absurd h (gw_ne_off _ _ _))
    | (exact absurd h.symm (gw_ne_off _ _ _))
    | (exact absurd h (gw_ne_flag _ _).symm)
    | (exact absurd h.symm (gw_ne_flag _ _).symm)
    | (simp [offW, flagW] at h)

theorem rυInF_inj : Function.Injective (rυInF K₁ Kh β WT ga) := by
  intro j j' h
  have hj := j.2
  have hj' := j'.2
  unfold rυInF at h
  split_ifs at h with h1 h2
  all_goals first
    | (have := (gwA K₁ Kh β WT ga).injective h; simp only [Fin.mk.injEq] at this; ext; omega)
    | (exact absurd h (gw_ne_flag _ _).symm)
    | (exact absurd h.symm (gw_ne_flag _ _).symm)
    | (ext; omega)

variable (K₁ Kh β WT) in
def rιIn : Fin (q + (r + 2) + 1) ↪ XWg K₁ q Kh r β WT P := ⟨rιInF K₁ Kh β WT ga, rιInF_inj ga⟩

variable (K₁ Kh β WT) in
def rυIn : Fin ((r + 2) + 1) ↪ XWg K₁ q Kh r β WT P := ⟨rυInF K₁ Kh β WT ga, rυInF_inj ga⟩

variable (K₁ Kh β WT) in
/-- The bits of the first test, as the data bits of one word. -/
def rιIn1 : Fin (1 * (q + (r + 2) + 1)) ↪ XWg K₁ q Kh r β WT P :=
  ⟨fun d => rιIn K₁ Kh β WT ga ⟨d, by have := d.2; omega⟩, fun a b h => by
    have := (rιIn K₁ Kh β WT ga).injective h
    ext; simpa using congrArg Fin.val this⟩

variable (K₁ Kh β WT) in
/-- The bits of the second test, as the data bits of one word. -/
def rυIn1 : Fin (1 * ((r + 2) + 1)) ↪ XWg K₁ q Kh r β WT P :=
  ⟨fun d => rυIn K₁ Kh β WT ga ⟨d, by have := d.2; omega⟩, fun a b h => by
    have := (rυIn K₁ Kh β WT ga).injective h
    ext; simpa using congrArg Fin.val this⟩

variable (ra : RPA q r ↪ P)

variable (K₁ Kh β WT) in
/-- The phase target. -/
def rTgt : XWg K₁ q Kh r β WT P := poolW K₁ q Kh r β WT (ra (.inr (.inr ())))

variable (K₁ Kh β WT) in
/-- **`-R_ι` in elementary gates**: the phase of `[offset, workspace or flag ≠ 0]`. -/
def nRιC : ECirc (XWg K₁ q Kh r β WT P) :=
  lwordPhaseC ((q + (r + 2) + 1) + 2) (q + (r + 2) + 1) (n := 1) (rιIn1 K₁ Kh β WT ga)
    (fun p => poolW K₁ q Kh r β WT (ra (.inl (.inl p))))
    (fun g => poolW K₁ q Kh r β WT (ra (.inl (.inr g)))) (rTgt K₁ Kh β WT ra)
    (rTgt K₁ Kh β WT ra) (nzProg ((q + (r + 2) + 1))) (1, 0)

variable (K₁ Kh β WT) in
/-- **`R_υ` in elementary gates**: the phase of `[workspace clean ∧ flag = 1]`. -/
def rυC : ECirc (XWg K₁ q Kh r β WT P) :=
  lwordPhaseC (((r + 2) + 1) + 2) (((r + 2) + 1)) (n := 1) (rυIn1 K₁ Kh β WT ga)
    (fun p => poolW K₁ q Kh r β WT (ra (.inr (.inl (.inl p)))))
    (fun g => poolW K₁ q Kh r β WT (ra (.inr (.inl (.inr g))))) (rTgt K₁ Kh β WT ra)
    (rTgt K₁ Kh β WT ra) (eqProg (((r + 2) + 1)) (2 ^ (r + 2))) (1, 0)

end RWires

/-! ### The values of the tests -/

section RVals

variable {K₁ q Kh r β : ℕ} {Tg WT : Type*} [Fintype Tg] [DecidableEq Tg] [Fintype WT]
  [DecidableEq WT] {P : Type*} [Fintype P] [DecidableEq P] {NT : NumEnc Tg WT} (ga : GPA q r ↪ P)

theorem ws_zero_iff (u : Gadget.Unif r) (f : Fin 2) :
    (∀ j : Fin (r + 2), wsSt u f ⟨j, r2_lt_nW r j.2⟩ = 0) ↔ u = Gadget.u0 r ∧ f = 0 := by
  constructor
  · intro h
    have hu : ue r u = ue r (Gadget.u0 r) := by
      rw [ue_u0]
      funext i
      have := h ⟨i, by omega⟩
      simp only [wsSt] at this
      rw [dite_eq_left i.2] at this
      exact this
    refine ⟨(ue r).injective hu, ?_⟩
    have := h ⟨r + 1, by omega⟩
    simp only [wsSt] at this
    rw [dite_eq_right (by omega), ite_true] at this
    exact (fz_eq_zero_iff f).1 this
  · rintro ⟨rfl, rfl⟩ j
    simp only [wsSt]
    split_ifs with h1 h2
    · rw [ue_u0]; rfl
    · rfl
    · rfl

theorem rι_val (y : XRg Tg K₁ q Kh r β) (j : Fin (q + (r + 2) + 1)) :
    (xEnc NT (ppW K₁ q Kh r β) P r).enc y (rιIn K₁ Kh β WT ga j) =
      if h1 : (j : ℕ) < q then natBits q y.2.1.val ⟨j, h1⟩
      else if h2 : (j : ℕ) < q + (r + 2) then wsSt y.2.2.1 y.2.2.2.1 ⟨(j : ℕ) - q,
        r2_lt_nW r (by omega)⟩
      else bz y.2.2.2.2 := by
  show (xEnc NT (ppW K₁ q Kh r β) P r).enc y (rιInF K₁ Kh β WT ga j) = _
  unfold rιInF
  split_ifs
  · rfl
  · exact xws _ y _
  · exact x_flag y

theorem rυ_val (y : XRg Tg K₁ q Kh r β) (j : Fin ((r + 2) + 1)) :
    (xEnc NT (ppW K₁ q Kh r β) P r).enc y (rυIn K₁ Kh β WT ga j) =
      if h2 : (j : ℕ) < r + 2 then wsSt y.2.2.1 y.2.2.2.1 ⟨j, r2_lt_nW r h2⟩
      else bz y.2.2.2.2 := by
  show (xEnc NT (ppW K₁ q Kh r β) P r).enc y (rυInF K₁ Kh β WT ga j) = _
  unfold rυInF
  split_ifs
  · exact xws _ y _
  · exact x_flag y

end RVals

/-! ### The two reflections, exactly -/

section RImpl

variable {K₁ q Kh r β : ℕ} {Tg WT : Type*} [Fintype Tg] [DecidableEq Tg] [Nonempty Tg]
  [Fintype WT] [DecidableEq WT] {P : Type*} [Fintype P] [DecidableEq P] {NT : NumEnc Tg WT}
  (ga : GPA q r ↪ P) (ra : RPA q r ↪ P)

theorem natBits_eq_zero_iff {K v : ℕ} (hv : v < 2 ^ K) : (∀ j, natBits K v j = 0) ↔ v = 0 := by
  constructor
  · intro h
    rw [← bitsNat_natBits hv]
    exact (bitsNat_eq_zero_iff _).2 h
  · rintro rfl j
    apply ZMod.val_injective
    rw [natBits_apply]; simp

theorem bz_eq_zero_iff (t : Bool) : bz t = 0 ↔ t = false := by cases t <;> decide

theorem bz_eq_one_iff (t : Bool) : bz t = 1 ↔ t = true := by cases t <;> decide

theorem zval_eq_zero (z : ZMod 2) : ((z.val : ℤ) = 0) ↔ z = 0 := by
  constructor
  · intro h
    have : z.val = 0 := by exact_mod_cast h
    exact (ZMod.val_eq_zero z).1 this
  · rintro rfl; rfl

theorem zval_eq_one (z : ZMod 2) : ((z.val : ℤ) = 1) ↔ z = 1 := by
  constructor
  · intro h
    have : z.val = 1 := by exact_mod_cast h
    exact (zmod2_eq_one_iff z).2 this
  · rintro rfl; rfl

/-- The value of `-R_ι`: `0` on the clean offset, workspace and flag. -/
def fRι (y : XRg Tg K₁ q Kh r β) : ZMod 2 :=
  if y.2 = ((0 : Fin (2 ^ q)), IvC.fw₀ r) then 0 else 1

/-- The value of `R_υ`: `1` on a clean workspace with the flag `1`. -/
def fRυ (y : XRg Tg K₁ q Kh r β) : ZMod 2 :=
  if y.2.2 = (Gadget.u0 r, 0, true) then 1 else 0

theorem rι_progBits (y : XRg Tg K₁ q Kh r β) :
    LProgBits ((q + (r + 2) + 1) + 2) (nzProg ((q + (r + 2) + 1))) (fun _ : Fin 1 => (1, 0))
      (fun i => (xEnc NT (ppW K₁ q Kh r β) P r).enc y (rιIn1 K₁ Kh β WT ga i))
      (fun _ => fRι y) := by
  have hv := rι_val (NT := NT) (P := P) (WT := WT) ga y
  obtain ⟨b, hb⟩ : ∃ b, (fun i => (xEnc NT (ppW K₁ q Kh r β) P r).enc y
    (rιIn K₁ Kh β WT ga i)) = b := ⟨_, rfl⟩
  have hv' : ∀ j : Fin (q + (r + 2) + 1), b j =
      if h1 : (j : ℕ) < q then natBits q y.2.1.val ⟨j, h1⟩
      else if h2 : (j : ℕ) < q + (r + 2) then wsSt y.2.2.1 y.2.2.2.1 ⟨(j : ℕ) - q,
        r2_lt_nW r (by omega)⟩
      else bz y.2.2.2.2 := fun j => by rw [← hb]; exact hv j
  have hb1 : (fun i => (xEnc NT (ppW K₁ q Kh r β) P r).enc y (rιIn1 K₁ Kh β WT ga i)) =
      fun d : Fin (1 * (q + (r + 2) + 1)) => b ⟨d, by have := d.2; omega⟩ := by rw [← hb]; rfl
  rw [hb1]
  have key : (∀ j : Fin (1 * (q + (r + 2) + 1)), b ⟨j, by have := j.2; omega⟩ = 0) ↔
      y.2 = ((0 : Fin (2 ^ q)), IvC.fw₀ r) := by
    constructor
    · intro h0
      have hoff : y.2.1 = 0 := by
        have : (∀ j : Fin q, natBits q y.2.1.val j = 0) := fun j => by
          have := h0 ⟨j, by have := j.2; omega⟩
          rwa [hv', dite_eq_left (by simp)] at this
        exact Fin.ext ((natBits_eq_zero_iff y.2.1.2).1 this)
      have hws : y.2.2.1 = Gadget.u0 r ∧ y.2.2.2.1 = 0 := by
        refine (ws_zero_iff _ _).1 fun j => ?_
        have := h0 ⟨q + j, by have := j.2; omega⟩
        rw [hv', dite_eq_right (by simp), dite_eq_left (by simp)] at this
        rw [← this]
        congr 1; ext; simp
      have ht : y.2.2.2.2 = false := by
        have := h0 ⟨q + (r + 2), by omega⟩
        rw [hv', dite_eq_right (by simp), dite_eq_right (by simp)] at this
        exact (bz_eq_zero_iff _).1 this
      obtain ⟨y1, v, u, f, t⟩ := y
      simp only at hoff hws ht
      rw [hoff, hws.1, hws.2, ht]; rfl
    · intro h j
      have hoff : y.2.1 = 0 := congrArg Prod.fst h
      have hu : y.2.2.1 = Gadget.u0 r := congrArg (fun z => z.2.1) h
      have hf : y.2.2.2.1 = 0 := congrArg (fun z => z.2.2.1) h
      have ht : y.2.2.2.2 = false := congrArg (fun z => z.2.2.2) h
      rw [hv']
      split_ifs with h1 h2
      · rw [hoff]; apply ZMod.val_injective; rw [natBits_apply]; simp
      · have := (ws_zero_iff y.2.2.1 y.2.2.2.1).2 ⟨hu, hf⟩ ⟨(j : ℕ) - q, by
          dsimp only at h1 h2; omega⟩
        rw [← this]
      · rw [ht]; rfl
  refine LProgBits_of_eq (nzProg_bits _) (funext fun _ => ?_)
  rw [fRι]
  by_cases hc : y.2 = ((0 : Fin (2 ^ q)), IvC.fw₀ r)
  · rw [ite_eq_left ((wordsZ_one_eq_zero_iff _).2 (key.2 hc)), ite_eq_left hc]
  · rw [ite_eq_right (fun h' => hc (key.1 ((wordsZ_one_eq_zero_iff _).1 h'))),
      ite_eq_right hc]

theorem rυ_progBits (y : XRg Tg K₁ q Kh r β) :
    LProgBits (((r + 2) + 1) + 2) (eqProg (((r + 2) + 1)) (2 ^ (r + 2))) (fun _ : Fin 1 => (1, 0))
      (fun i => (xEnc NT (ppW K₁ q Kh r β) P r).enc y (rυIn1 K₁ Kh β WT ga i))
      (fun _ => fRυ y) := by
  have hv := rυ_val (NT := NT) (P := P) (WT := WT) ga y
  obtain ⟨b, hb⟩ : ∃ b, (fun i => (xEnc NT (ppW K₁ q Kh r β) P r).enc y
    (rυIn K₁ Kh β WT ga i)) = b := ⟨_, rfl⟩
  have hv' : ∀ j : Fin ((r + 2) + 1), b j =
      if h2 : (j : ℕ) < r + 2 then wsSt y.2.2.1 y.2.2.2.1 ⟨j, r2_lt_nW r h2⟩
      else bz y.2.2.2.2 := fun j => by rw [← hb]; exact hv j
  have hb1 : (fun i => (xEnc NT (ppW K₁ q Kh r β) P r).enc y (rυIn1 K₁ Kh β WT ga i)) =
      fun d : Fin (1 * ((r + 2) + 1)) => b ⟨d, by have := d.2; omega⟩ := by rw [← hb]; rfl
  rw [hb1]
  have key : ((∀ j : Fin (r + 2), b ⟨j, by have := j.2; omega⟩ = 0) ∧ b ⟨r + 2, by omega⟩ = 1) ↔
      y.2.2 = (Gadget.u0 r, 0, true) := by
    constructor
    · rintro ⟨h0, ht⟩
      have hws : y.2.2.1 = Gadget.u0 r ∧ y.2.2.2.1 = 0 := by
        refine (ws_zero_iff _ _).1 fun j => ?_
        have := h0 j
        rw [hv', dite_eq_left j.2] at this
        exact this
      have ht' : y.2.2.2.2 = true := by
        rw [hv', dite_eq_right (by simp)] at ht
        exact (bz_eq_one_iff _).1 ht
      obtain ⟨y1, v, u, f, t⟩ := y
      simp only at hws ht'
      rw [hws.1, hws.2, ht']
    · intro h
      have hu : y.2.2.1 = Gadget.u0 r := congrArg (fun z => z.1) h
      have hf : y.2.2.2.1 = 0 := congrArg (fun z => z.2.1) h
      have ht : y.2.2.2.2 = true := congrArg (fun z => z.2.2) h
      refine ⟨fun j => ?_, ?_⟩
      · rw [hv', dite_eq_left j.2]
        exact (ws_zero_iff y.2.2.1 y.2.2.2.1).2 ⟨hu, hf⟩ j
      · rw [hv', dite_eq_right (by simp), ht]; rfl
  have hc2 : 2 ^ (r + 2) < 2 ^ ((r + 2) + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  refine LProgBits_of_eq (eqProg_bits hc2 _) (funext fun _ => ?_)
  have e := wordsZ_one_eq_pow_iff (K := r + 2)
    fun d : Fin (1 * ((r + 2) + 1)) => b ⟨d, by have := d.2; omega⟩
  rw [fRυ]
  by_cases hc : y.2.2 = (Gadget.u0 r, 0, true)
  · rw [ite_eq_left (e.2 (key.2 hc)), ite_eq_left hc]
  · rw [ite_eq_right (fun h' => hc (key.1 (e.1 h'))), ite_eq_right hc]

end RImpl

/-! ### The gates of the interval unitary, exactly -/

section Gates

variable {K₁ q Kh r β : ℕ} {Tg WT : Type*} [Fintype Tg] [DecidableEq Tg] [Nonempty Tg]
  [Fintype WT] [DecidableEq WT] {P : Type*} [Fintype P] [DecidableEq P] {NT : NumEnc Tg WT}
  (ga : GPA q r ↪ P) (ra : RPA q r ↪ P)

theorem gwA_inr {j : ℕ} (hj : j < r + 2) :
    ∃ w, gwA K₁ Kh β WT ga (P := P) ⟨j, r2_lt_nW r hj⟩ = Sum.inr w := by
  simp only [gw, Function.Embedding.coeFn_mk, gwF]
  split_ifs
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · omega

theorem rιIn_not_pool (j : Fin (q + (r + 2) + 1)) (p : P) :
    rιIn K₁ Kh β WT ga j ≠ poolW K₁ q Kh r β WT p := by
  show rιInF K₁ Kh β WT ga j ≠ _
  unfold rιInF
  split_ifs with h1 h2
  · simp [offW, poolW]
  · obtain ⟨w, hw⟩ := gwA_inr (K₁ := K₁) (Kh := Kh) (β := β) (WT := WT) ga
      (show (j : ℕ) - q < r + 2 by omega)
    rw [hw]; simp [poolW]
  · simp [flagW, poolW]

theorem rιIn1_not_pool (j : Fin (1 * (q + (r + 2) + 1))) (p : P) :
    rιIn1 K₁ Kh β WT ga j ≠ poolW K₁ q Kh r β WT p :=
  rιIn_not_pool ga _ p

theorem rυIn_not_pool (j : Fin ((r + 2) + 1)) (p : P) :
    rυIn K₁ Kh β WT ga j ≠ poolW K₁ q Kh r β WT p := by
  show rυInF K₁ Kh β WT ga j ≠ _
  unfold rυInF
  split_ifs with h2
  · obtain ⟨w, hw⟩ := gwA_inr (K₁ := K₁) (Kh := Kh) (β := β) (WT := WT) ga h2
    rw [hw]; simp [poolW]
  · simp [flagW, poolW]

theorem rυIn1_not_pool (j : Fin (1 * ((r + 2) + 1))) (p : P) :
    rυIn1 K₁ Kh β WT ga j ≠ poolW K₁ q Kh r β WT p :=
  rυIn_not_pool ga _ p

/-- A register value. -/
noncomputable def y₀ : XRg Tg K₁ q Kh r β := ((Classical.arbitrary Tg, (0, (0, 0))), (0, IvC.fw₀ r))

/-- **`-R_ι`, exactly.** -/
theorem xNRι_impl :
    Impl (xEnc NT (ppW K₁ q Kh r β) P r) (nRιC K₁ Kh β WT ga ra).eval
      (diagonal fun y : XRg Tg K₁ q Kh r β => sgn (fRι y)) 0 := by
  refine LX.Impl.of_lwordPhase y₀ (by omega) ?_ ?_ (nzProg_ok _) ?_ (fun y p => x_pool y _)
    (fun y g => x_pool y _) (fun y => x_pool y _) fRι (fun y => rι_progBits ga y)
  · rintro (i | p | g) (i' | p' | g') h <;> simp only [Sum.elim_inl, Sum.elim_inr] at h
    · rw [(rιIn1 K₁ Kh β WT ga).injective h]
    · exact absurd h (rιIn1_not_pool ga _ _)
    · exact absurd h (rιIn1_not_pool ga _ _)
    · exact absurd h.symm (rιIn1_not_pool ga _ _)
    · simp only [poolW, Sum.inl.injEq, Sum.inr.injEq] at h; simpa using ra.injective h
    · simp only [poolW, Sum.inl.injEq, Sum.inr.injEq] at h; simpa using ra.injective h
    · exact absurd h.symm (rιIn1_not_pool ga _ _)
    · simp only [poolW, Sum.inl.injEq, Sum.inr.injEq] at h; simpa using ra.injective h
    · simp only [poolW, Sum.inl.injEq, Sum.inr.injEq] at h; simpa using ra.injective h
  · rintro (i | p | g) h <;> simp only [Sum.elim_inl, Sum.elim_inr] at h
    · exact rιIn1_not_pool ga _ _ h
    · simp only [poolW, Sum.inl.injEq, Sum.inr.injEq] at h; simpa using ra.injective h
    · simp only [poolW, Sum.inl.injEq, Sum.inr.injEq] at h; simpa using ra.injective h
  · rw [lletsCost_nzProg]; rfl

/-- **`R_υ`, exactly.** -/
theorem xRυ_impl :
    Impl (xEnc NT (ppW K₁ q Kh r β) P r) (rυC K₁ Kh β WT ga ra).eval
      (diagonal fun y : XRg Tg K₁ q Kh r β => sgn (fRυ y)) 0 := by
  refine LX.Impl.of_lwordPhase y₀ (by omega) ?_ ?_ (eqProg_ok _ _) ?_ (fun y p => x_pool y _)
    (fun y g => x_pool y _) (fun y => x_pool y _) fRυ (fun y => rυ_progBits ga y)
  · rintro (i | p | g) (i' | p' | g') h <;> simp only [Sum.elim_inl, Sum.elim_inr] at h
    · rw [(rυIn1 K₁ Kh β WT ga).injective h]
    · exact absurd h (rυIn1_not_pool ga _ _)
    · exact absurd h (rυIn1_not_pool ga _ _)
    · exact absurd h.symm (rυIn1_not_pool ga _ _)
    · simp only [poolW, Sum.inl.injEq, Sum.inr.injEq] at h; simpa using ra.injective h
    · simp only [poolW, Sum.inl.injEq, Sum.inr.injEq] at h; simpa using ra.injective h
    · exact absurd h.symm (rυIn1_not_pool ga _ _)
    · simp only [poolW, Sum.inl.injEq, Sum.inr.injEq] at h; simpa using ra.injective h
    · simp only [poolW, Sum.inl.injEq, Sum.inr.injEq] at h; simpa using ra.injective h
  · rintro (i | p | g) h <;> simp only [Sum.elim_inl, Sum.elim_inr] at h
    · exact rυIn1_not_pool ga _ _ h
    · simp only [poolW, Sum.inl.injEq, Sum.inr.injEq] at h; simpa using ra.injective h
    · simp only [poolW, Sum.inl.injEq, Sum.inr.injEq] at h; simpa using ra.injective h
  · rw [lletsCost_eqProg]; rfl

end Gates

/-! ### The interval unitary as a product -/

section Product

variable {q Kh r β : ℕ}

/-- The Hadamards on the low `h` offset bits, the flag register untouched. -/
noncomputable def hadM (w : Fin (CoefW.KW q Kh r β) → ZMod 2) :
    Matrix (Fin (2 ^ q) × IvC.FW r) (Fin (2 ^ q) × IvC.FW r) ℂ :=
  hadAt q (CoefR.hFW (splitR w)) ⊗ₖ (1 : Matrix (IvC.FW r) (IvC.FW r) ℂ)

/-- The flag rotation read from the word. -/
noncomputable def crM (w : Fin (CoefW.KW q Kh r β) → ZMod 2) :
    Matrix (Fin (2 ^ q) × IvC.FW r) (Fin (2 ^ q) × IvC.FW r) ℂ :=
  IvC.crotW r (CoefW.dW w) (IvC.wRot r (CoefR.aFW (splitR w)) (CoefR.bFW (splitR w)) IvC.pyB)
    (IvC.wRot r (2 ^ r) 0 IvC.pyB)

/-- The reflection about the clean offset, workspace and flag. -/
noncomputable def rιM : Matrix (Fin (2 ^ q) × IvC.FW r) (Fin (2 ^ q) × IvC.FW r) ℂ :=
  1 - (2 : ℂ) • ((IvC.Jw (Q := 2 ^ q) r * ket ((0 : Fin (2 ^ q)), false)) *
    (IvC.Jw (Q := 2 ^ q) r * ket ((0 : Fin (2 ^ q)), false))ᴴ)

/-- The reflection about the flag `1` with a clean workspace. -/
noncomputable def rυM : Matrix (Fin (2 ^ q) × IvC.FW r) (Fin (2 ^ q) × IvC.FW r) ℂ :=
  1 - (2 : ℂ) • ((IvC.Jw (Q := 2 ^ q) r * flagOne (Q := 2 ^ q)) *
    (IvC.Jw (Q := 2 ^ q) r * flagOne (Q := 2 ^ q))ᴴ)

theorem hadAt_conjTranspose' (q h : ℕ) : (hadAt q h)ᴴ = hadAt q h := by
  rw [hadAt, conjTranspose_submatrix, ctrl_conjTranspose]
  simp only [hadamard_conjTranspose]

theorem hadM_conjTranspose (w : Fin (CoefW.KW q Kh r β) → ZMod 2) : (hadM w)ᴴ = hadM w := by
  rw [hadM, conjTranspose_kronecker, hadAt_conjTranspose', conjTranspose_one]

theorem refl_conjTranspose {X A : Type*} [Fintype X] [DecidableEq X] [Fintype A]
    (v : Matrix X A ℂ) : (1 - (2 : ℂ) • (v * vᴴ))ᴴ = 1 - (2 : ℂ) • (v * vᴴ) := by
  rw [conjTranspose_sub, conjTranspose_one, conjTranspose_smul, conjTranspose_mul,
    conjTranspose_conjTranspose]
  simp

theorem flipW_inv : (IvC.flipW (Q := 2 ^ q) r)⁻¹ = IvC.flipW r := Equiv.ext fun _ => rfl

/-- **The adjoint of the interval unitary of a wire word**:
`famWUW† = H_h crot† R_υ crot H_h (-R_ι) H_h crot† X_f`. -/
theorem famWUW_adj (w : Fin (CoefW.KW q Kh r β) → ZMod 2) :
    (IvB.famWUW q Kh r β w)ᴴ = hadM w * (crM w)ᴴ * rυM * crM w * hadM w * (-rιM) * hadM w *
      (crM w)ᴴ * permMat (IvC.flipW r) := by
  have hA : IvC.adW r q (CoefR.hFW (splitR w)) (CoefW.dW w)
      (IvC.wRot r (CoefR.aFW (splitR w)) (CoefR.bFW (splitR w)) IvC.pyB)
      (IvC.wRot r (2 ^ r) 0 IvC.pyB) = crM w * hadM w := rfl
  have hO : oaaRound (crM w * hadM w) (IvC.Jw r * ket ((0 : Fin (2 ^ q)), false))
      (IvC.Jw r * flagOne) =
      -((crM w * hadM w) * rιM * (crM w * hadM w)ᴴ * rυM * (crM w * hadM w)) := rfl
  have eι : (rιM (q := q) (r := r))ᴴ = rιM := refl_conjTranspose _
  have eυ : (rυM (q := q) (r := r))ᴴ = rυM := refl_conjTranspose _
  rw [IvB.famWUW, IvC.ivW, hA, hO, conjTranspose_mul, permMat_conjTranspose, flipW_inv,
    conjTranspose_neg]
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, hadM_conjTranspose, eι, eυ]
  simp only [Matrix.mul_assoc, Matrix.neg_mul, Matrix.mul_neg]

end Product

/-! ### The gates as controlled matrices -/

section Ctrl

variable {K₁ q Kh r β : ℕ} {Tg : Type*} [Fintype Tg] [DecidableEq Tg]

theorem flip_ctrl :
    ((permMat (pFlipY Tg (ppW K₁ q Kh r β))) ⊗ₖ (1 : Matrix (WS r) (WS r) ℂ)).submatrix xgE xgE =
      ctrl fun _ : PCtl Tg K₁ (CoefW.KW q Kh r β) => permMat (IvC.flipW (Q := 2 ^ q) r) := by
  ext ⟨c, v, u, f, t⟩ ⟨c', v', u', f', t'⟩
  simp only [submatrix_apply, kroneckerMap_apply, permMat, Matrix.of_apply, one_apply, ctrl_apply,
    xgE, Equiv.coe_fn_mk, pFlipY, IvC.flipW, Prod.mk.injEq]
  by_cases h1 : c = c' <;> by_cases h2 : v = v' <;> by_cases h3 : u = u' <;> by_cases h4 : f = f' <;>
    simp [h1, h2, h3, h4]

theorem had_ctrl :
    ((pGHh Tg (ppW K₁ q Kh r β)) ⊗ₖ (1 : Matrix (WS r) (WS r) ℂ)).submatrix xgE xgE =
      ctrl fun c : PCtl Tg K₁ (CoefW.KW q Kh r β) => hadM (q := q) (Kh := Kh) (r := r) (β := β)
        c.2.2.1 := by
  ext ⟨c, v, u, f, t⟩ ⟨c', v', u', f', t'⟩
  simp only [submatrix_apply, kroneckerMap_apply, one_apply, ctrl_apply, xgE, Equiv.coe_fn_mk,
    pGHh, hadM, pHW_eq]
  by_cases h1 : c = c'
  · subst h1
    by_cases h3 : u = u' <;> by_cases h4 : f = f' <;> by_cases h5 : t = t' <;> simp [h3, h4, h5]
  · simp [h1]

theorem rι_ctrl :
    (diagonal fun y : XRg Tg K₁ q Kh r β => sgn (fRι y)) =
      ctrl fun _ : PCtl Tg K₁ (CoefW.KW q Kh r β) => -(rιM (q := q) (r := r)) := by
  have hι : IvC.Jw (Q := 2 ^ q) r * ket ((0 : Fin (2 ^ q)), false) =
      basisEmb (fun _ : Unit => ((0 : Fin (2 ^ q)), IvC.fw₀ r)) := by
    rw [IvC.Jw_mul_ket]; rfl
  have h := neg_refl_eq_diagonal (e := fun _ : Unit => ((0 : Fin (2 ^ q)), IvC.fw₀ r))
    (fun a b _ => rfl) (fun s => s = ((0 : Fin (2 ^ q)), IvC.fw₀ r))
    (fun s => ⟨fun h => ⟨(), h.symm⟩, fun ⟨_, h⟩ => h.symm⟩)
  rw [rιM, hι, h]
  ext ⟨c, s⟩ ⟨c', s'⟩
  simp only [diagonal_apply, ctrl_apply, fRι, Prod.mk.injEq]
  by_cases h1 : c = c' <;> by_cases h2 : s = s' <;> simp [h1, h2]

theorem rυ_ctrl :
    (diagonal fun y : XRg Tg K₁ q Kh r β => sgn (fRυ y)) =
      ctrl fun _ : PCtl Tg K₁ (CoefW.KW q Kh r β) => rυM (q := q) (r := r) := by
  have hυ : IvC.Jw (Q := 2 ^ q) r * flagOne (Q := 2 ^ q) =
      basisEmb (fun v : Fin (2 ^ q) => (v, ((Gadget.u0 r, 0, true) : IvC.FW r))) := by
    ext ⟨v, w⟩ v'
    rw [Matrix.mul_apply, Finset.sum_eq_single (v', true)]
    · simp only [IvC.Jw_apply, flagOne, basisEmb, Matrix.of_apply, ite_true, mul_one]
      obtain ⟨u, f, t⟩ := w
      by_cases h1 : v = v' <;> simp [h1]
    · intro b _ hb
      simp only [flagOne, Matrix.of_apply]
      rw [ite_eq_right (fun h => hb h), mul_zero]
    · simp
  have h := refl_eq_diagonal (e := fun v : Fin (2 ^ q) => (v, ((Gadget.u0 r, 0, true) : IvC.FW r)))
    (fun a b hab => (Prod.mk.injEq _ _ _ _ ▸ hab).1)
    (fun s => s.2 = ((Gadget.u0 r, 0, true) : IvC.FW r))
    (fun s => ⟨fun h => ⟨s.1, by rw [← h]⟩, fun ⟨_, h⟩ => by rw [← h]⟩)
  rw [rυM, hυ, h]
  ext ⟨c, s⟩ ⟨c', s'⟩
  simp only [diagonal_apply, ctrl_apply, fRυ, Prod.mk.injEq]
  by_cases h1 : c = c' <;> by_cases h2 : s = s' <;> simp [h1, h2]

end Ctrl

/-! ### Exact implementations compose -/

section Exact

variable {W Y : Type*} [Fintype W] [DecidableEq W] [Fintype Y] [DecidableEq Y]

theorem implEq0 {E : Enc Y W} {M : Matrix (St W) (St W) ℂ} {G : Matrix Y Y ℂ}
    (h : Impl E M G 0) : M * E.emb = E.emb * G := by
  unfold Impl at h
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h)

/-- **Exact implementations compose**, with no condition on the norms. -/
theorem implAppend0 {E : Enc Y W} {c₁ c₂ : ECirc W} {G₁ G₂ : Matrix Y Y ℂ}
    (h₁ : Impl E c₁.eval G₁ 0) (h₂ : Impl E c₂.eval G₂ 0) :
    Impl E (c₁ ++ c₂).eval (G₂ * G₁) 0 := by
  refine Impl.of_eq ?_
  rw [ECirc.eval_append, Matrix.mul_assoc, implEq0 h₁, ← Matrix.mul_assoc, implEq0 h₂,
    Matrix.mul_assoc]

end Exact

/-! ### The adjoint interval unitary in elementary gates -/

section Asm

variable {K₁ q Kh r β : ℕ} {Tg WT : Type*} [Fintype Tg] [DecidableEq Tg] [Nonempty Tg]
  [Fintype WT] [DecidableEq WT] {P : Type*} [Fintype P] [DecidableEq P] {NT : NumEnc Tg WT}
  (ga : GPA q r ↪ P) (ra : RPA q r ↪ P) (xa : LHh.LXorA (ppW K₁ q Kh r β) ↪ P)

variable (K₁ Kh β WT P) in
/-- The flag flip. -/
def flipC : ECirc (XWg K₁ q Kh r β WT P) :=
  (xW (pFlagW WT (ppW K₁ q Kh r β) (P := P) 0)).map Sum.inl

variable (K₁ Kh β WT) in
/-- The Hadamards on the low `h` offset bits. -/
noncomputable def hhC : ECirc (XWg K₁ q Kh r β WT P) :=
  (LHh.lpHhC (ppW K₁ q Kh r β) WT xa).map Sum.inl

variable (K₁ Kh β WT) in
/-- **The adjoint of the interval unitary in elementary gates**:
`X_f`, `crot†`, `H_h`, `-R_ι`, `H_h`, `crot`, `R_υ`, `crot†`, `H_h`. -/
noncomputable def udC : ECirc (XWg K₁ q Kh r β WT P) :=
  flipC K₁ Kh β WT P ++ (crC K₁ Kh β WT ga).adj ++ hhC K₁ Kh β WT xa ++
    nRιC K₁ Kh β WT ga ra ++ hhC K₁ Kh β WT xa ++ crC K₁ Kh β WT ga ++ rυC K₁ Kh β WT ga ra ++
    (crC K₁ Kh β WT ga).adj ++ hhC K₁ Kh β WT xa

theorem xFlip_impl :
    Impl (xEnc NT (ppW K₁ q Kh r β) P r) (flipC K₁ Kh β WT P).eval
      (ctrl fun _ : PCtl Tg K₁ (CoefW.KW q Kh r β) => permMat (IvC.flipW (Q := 2 ^ q) r)) 0 := by
  rw [← flip_ctrl]
  exact impl_lift _ pXf_impl

theorem xHh_impl (hKh : q < 2 ^ Kh) :
    Impl (xEnc NT (ppW K₁ q Kh r β) P r) (hhC K₁ Kh β WT xa).eval
      (ctrl fun c : PCtl Tg K₁ (CoefW.KW q Kh r β) => hadM (q := q) (Kh := Kh) (r := r) (β := β)
        c.2.2.1) 0 := by
  rw [← had_ctrl]
  exact impl_lift _ (LHh.lpHh_impl xa (ppW_ok hKh))

/-- **The adjoint interval unitary of the wire words, exactly**: `ctrl c ↦ (famWUW (c.2.2.1))†`. -/
theorem xUd_impl (hKh : q < 2 ^ Kh) :
    Impl (xEnc NT (ppW K₁ q Kh r β) P r) (udC K₁ Kh β WT ga ra xa).eval
      (ctrl fun c : PCtl Tg K₁ (CoefW.KW q Kh r β) => (IvB.famWUW q Kh r β c.2.2.1)ᴴ) 0 := by
  have h1 := xFlip_impl (NT := NT) (Tg := Tg) (K₁ := K₁) (q := q) (Kh := Kh) (r := r) (β := β)
    (WT := WT) (P := P)
  have h2 := xCrAdj_impl (NT := NT) (Tg := Tg) (K₁ := K₁) (Kh := Kh) (β := β) (WT := WT) ga
  have h3 := xHh_impl (NT := NT) (Tg := Tg) (WT := WT) xa hKh
  have h4 := xNRι_impl (NT := NT) (Tg := Tg) (K₁ := K₁) (Kh := Kh) (β := β) (WT := WT) ga ra
  have h6 := xCr_impl (NT := NT) (Tg := Tg) (K₁ := K₁) (Kh := Kh) (β := β) (WT := WT) ga
  have h7 := xRυ_impl (NT := NT) (Tg := Tg) (K₁ := K₁) (Kh := Kh) (β := β) (WT := WT) ga ra
  rw [rι_ctrl] at h4
  rw [rυ_ctrl] at h7
  rw [ctrl_conjTranspose] at h2
  have h := implAppend0 (implAppend0 (implAppend0 (implAppend0 (implAppend0 (implAppend0
    (implAppend0 (implAppend0 h1 h2) h3) h4) h3) h6) h7) h2) h3
  simp only [ctrl_mul_ctrl] at h
  convert h using 2
  · rfl
  · funext c
    rw [famWUW_adj]
    simp only [Matrix.mul_assoc]
    rfl

end Asm

end PrepGW

end Refined

end LinearQuerySynthesis

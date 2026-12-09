/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.ArithCirc
import LinearQuerySynthesis.SLExpr

/-!
# Word programs with division and square root

The word programs of `SLWord.lean` (constants, `+`, `-`, `×`, arithmetic shift) are extended by two
instructions with `O(W²)`-gate circuits (`ArithCirc.lean`):

* `XIns.div i j`: `⌊r_i / r_j⌋` for `r_i ≥ 0` and `r_j ≥ 1` (restoring division `udivG`);
* `XIns.sqrt i`: `⌊√r_i⌋` for `r_i ≥ 0` (restoring square root `usqrtG`, padded with zero wires).

* `xwexec`: the integer semantics; `XPre`: the preconditions of the two new instructions along the
  execution.
* **`xcomp_spec`**: if every register value lies in the range of `W`-bit two's complement and the
  preconditions hold, every register word of the compiled circuit holds its value; at most `32W²`
  gates per instruction. **`xwcirc_spec`**: the same for the circuit with input words.
* Let-programs (`XE`): an entry is an expression of `SLExpr.lean`, or a division or square root of
  earlier variables. **`xletCirc_spec`**: the circuit of a let-program holds every variable's value,
  with at most `2 + 32W²·size` gates. `XIsFix` and **`xletsEval_eq_self`**: values satisfying the
  defining equations are those computed.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace XC

open SLC

/-! ### Instructions -/

/-- An instruction of an extended word program. -/
inductive XIns where
  | w : WIns → XIns
  | div : ℕ → ℕ → XIns
  | sqrt : ℕ → XIns

namespace XIns

/-- The value of an instruction on the register values `r`. -/
def val (r : ℕ → ℤ) : XIns → ℤ
  | w ins => ins.val r
  | div i j => r i / r j
  | sqrt i => (Nat.sqrt (r i).toNat : ℤ)

/-- The registers read are below `n`. -/
def Reads (n : ℕ) : XIns → Prop
  | w ins => ins.Reads n
  | div i j => i < n ∧ j < n
  | sqrt i => i < n

/-- The precondition of an instruction: a nonnegative dividend and a positive divisor, a
nonnegative radicand. -/
def Pre (r : ℕ → ℤ) : XIns → Prop
  | w _ => True
  | div i j => 0 ≤ r i ∧ 1 ≤ r j
  | sqrt i => 0 ≤ r i

theorem val_congr {n : ℕ} {ins : XIns} (h : ins.Reads n) {r r' : ℕ → ℤ}
    (hr : ∀ i < n, r i = r' i) : ins.val r = ins.val r' := by
  cases ins with
  | w ins => exact WIns.val_congr h hr
  | div i j => simp only [val]; rw [hr i h.1, hr j h.2]
  | sqrt i => simp only [val]; rw [hr i h]

end XIns

/-- **The integer semantics** of an extended word program: instruction `j` writes register
`n + j`. -/
def xwexec (r : ℕ → ℤ) (n : ℕ) : List XIns → ℕ → ℤ
  | [] => r
  | ins :: is => xwexec (Function.update r n (ins.val r)) (n + 1) is

theorem xwexec_lt (r : ℕ → ℤ) (n : ℕ) (prog : List XIns) {i : ℕ} (hi : i < n) :
    xwexec r n prog i = r i := by
  induction prog generalizing r n with
  | nil => rfl
  | cons ins is ih => rw [xwexec, ih _ _ (by omega), Function.update_of_ne (by omega)]

theorem xwexec_append (r : ℕ → ℤ) (n : ℕ) (p q : List XIns) :
    xwexec r n (p ++ q) = xwexec (xwexec r n p) (n + p.length) q := by
  induction p generalizing r n with
  | nil => simp [xwexec]
  | cons ins is ih =>
    rw [List.cons_append, xwexec, ih, xwexec, List.length_cons]
    congr 1; omega

theorem xwexec_map_w (r : ℕ → ℤ) (n : ℕ) (prog : List WIns) :
    xwexec r n (prog.map XIns.w) = wexec r n prog := by
  induction prog generalizing r n with
  | nil => rfl
  | cons ins is ih => rw [List.map_cons, xwexec, wexec, ← ih]; rfl

theorem xwexec_single (r : ℕ → ℤ) (m : ℕ) (ins : XIns) :
    xwexec r m [ins] = Function.update r m (ins.val r) := rfl

/-- Every instruction reads only earlier registers. -/
def XWWF (n : ℕ) (prog : List XIns) : Prop :=
  ∀ (j : ℕ) (hj : j < prog.length), (prog[j]).Reads (n + j)

theorem XWWF_append {n : ℕ} {p q : List XIns} (h1 : XWWF n p) (h2 : XWWF (n + p.length) q) :
    XWWF n (p ++ q) := by
  intro j hj
  by_cases hj1 : j < p.length
  · rw [List.getElem_append_left hj1]; exact h1 j hj1
  · rw [List.getElem_append_right (by omega)]
    have := h2 (j - p.length) (by simp at hj; omega)
    rwa [show n + p.length + (j - p.length) = n + j by omega] at this

theorem XWWF_map_w {n : ℕ} {prog : List WIns} (h : WWF n prog) : XWWF n (prog.map XIns.w) := by
  intro j hj
  simp only [List.getElem_map]
  exact h j (by simpa using hj)

/-- **The preconditions along the execution.** -/
def XPre : (ℕ → ℤ) → ℕ → List XIns → Prop
  | _, _, [] => True
  | r, n, ins :: is => ins.Pre r ∧ XPre (Function.update r n (ins.val r)) (n + 1) is

theorem XPre_append : ∀ (r : ℕ → ℤ) (n : ℕ) (p q : List XIns), XPre r n p →
    XPre (xwexec r n p) (n + p.length) q → XPre r n (p ++ q)
  | _, _, [], _, _, h => by simpa [xwexec] using h
  | r, n, ins :: is, q, ⟨h1, h2⟩, h3 => by
    refine ⟨h1, XPre_append _ _ is q h2 ?_⟩
    rw [xwexec, List.length_cons] at h3
    rwa [show n + 1 + is.length = n + (is.length + 1) by omega]

theorem XPre_map_w : ∀ (r : ℕ → ℤ) (n : ℕ) (prog : List WIns), XPre r n (prog.map XIns.w)
  | _, _, [] => trivial
  | _, _, _ :: is => ⟨trivial, XPre_map_w _ _ is⟩

/-! ### The compiler -/

/-- The gates of one instruction at the first free wire `k`, and the word of its result. -/
def xcompIns (W z0 z1 k : ℕ) (R : ℕ → List ℕ) : XIns → List Gt × List ℕ
  | .w ins => compIns W z0 z1 k R ins
  | .div i j => (udivG k (R i) (R j), udivQ k (R i) (R j))
  | .sqrt i => (usqrtG k (R i), usqrtQ k (R i) ++ List.replicate (W - ((R i).length + 1) / 2) z0)

theorem holds_nonneg {w : ℕ → ZMod 2} {ws : List ℕ} {W : ℕ} {v : ℤ} (h : Holds w ws W v)
    (hr : InRange W v) (hv : 0 ≤ v) : (numW w ws : ℤ) = v := by
  rw [h.2, Int.emod_eq_of_lt hv]
  have : (2 : ℤ) ^ (W - 1) ≤ 2 ^ W := pow_le_pow_right₀ (by norm_num) (by omega)
  linarith [hr.2]

theorem xcompIns_spec (w : ℕ → ZMod 2) {W z0 z1 k n : ℕ} {R : ℕ → List ℕ} {r : ℕ → ℤ}
    (hW : 1 ≤ W) (hz0 : z0 < k) (hz1 : z1 < k) (hw0 : w z0 = 0) (hw1 : w z1 = 1)
    (hR : ∀ i < n, Holds w (R i) W (r i) ∧ Below k (R i) ∧ InRange W (r i))
    {ins : XIns} (hins : ins.Reads n) (hpre : ins.Pre r) :
    WF k (xcompIns W z0 z1 k R ins).1 ∧
      Below (k + (xcompIns W z0 z1 k R ins).1.length) (xcompIns W z0 z1 k R ins).2 ∧
      Holds (run w k (xcompIns W z0 z1 k R ins).1) (xcompIns W z0 z1 k R ins).2 W (ins.val r) ∧
      (xcompIns W z0 z1 k R ins).1.length ≤ 32 * W ^ 2 := by
  cases ins with
  | w ins =>
    obtain ⟨h1, h2, h3, h4⟩ := compIns_spec w hW hz0 hz1 hw0 hw1 hR hins
    exact ⟨h1, h2, h3, by simp only [xcompIns]; nlinarith⟩
  | div i j =>
    obtain ⟨hi, hj⟩ := hins
    obtain ⟨hpi, hpj⟩ := hpre
    obtain ⟨hRi, hRik, hRir⟩ := hR i hi
    obtain ⟨hRj, hRjk, hRjr⟩ := hR j hj
    have ei := holds_nonneg hRi hRir hpi
    have ej := holds_nonneg hRj hRjr (by omega)
    have hB : 1 ≤ numW w (R j) := by
      have : (1 : ℤ) ≤ numW w (R j) := by rw [ej]; exact hpj
      exact_mod_cast this
    obtain ⟨u1, u2, u3, u4, u5⟩ := udiv_spec w hRik hRjk hB
    refine ⟨u1, u3, ⟨by simp only [xcompIns]; rw [u4, hRi.1], ?_⟩, ?_⟩
    · simp only [xcompIns, XIns.val]
      rw [u5, Int.natCast_div, ei, ej]
      have hq0 : 0 ≤ r i / r j := Int.ediv_nonneg hpi (by omega)
      have hq1 : r i / r j ≤ r i := Int.ediv_le_self _ hpi
      have : (2 : ℤ) ^ (W - 1) ≤ 2 ^ W := pow_le_pow_right₀ (by norm_num) (by omega)
      rw [Int.emod_eq_of_lt hq0 (by linarith [hRir.2])]
    · simp only [xcompIns]
      rw [u2, hRi.1, hRj.1]; nlinarith
  | sqrt i =>
    have hi : i < n := hins
    obtain ⟨hRi, hRik, hRir⟩ := hR i hi
    have ei := holds_nonneg hRi hRir hpre
    obtain ⟨u1, u2, u3, u4, u5⟩ := usqrt_spec w hRik
    rw [hRi.1] at u2 u4
    have hm : (W + 1) / 2 ≤ W := by omega
    refine ⟨u1, ?_, ⟨?_, ?_⟩, ?_⟩
    · intro x hx
      simp only [xcompIns, List.mem_append] at hx
      rcases hx with hx | hx
      · exact u3 x hx
      · rw [List.eq_of_mem_replicate hx]; omega
    · simp only [xcompIns, List.length_append, List.length_replicate, u4, hRi.1]; omega
    · simp only [xcompIns, XIns.val]
      rw [numW_append, u5, hRi.1,
        numW_replicate_zero _ (by rw [run_lt _ _ _ hz0, hw0]) _, mul_zero, add_zero]
      have hnum : numW w (R i) = (r i).toNat := by
        have : ((numW w (R i) : ℕ) : ℤ) = ((r i).toNat : ℤ) := by
          rw [ei, Int.toNat_of_nonneg hpre]
        exact_mod_cast this
      rw [hnum]
      have hs0 : (0 : ℤ) ≤ (Nat.sqrt (r i).toNat : ℤ) := by positivity
      have hs1 : (Nat.sqrt (r i).toNat : ℤ) ≤ r i := by
        have := Nat.sqrt_le_self (r i).toNat
        have h2 : ((r i).toNat : ℤ) = r i := Int.toNat_of_nonneg hpre
        calc (Nat.sqrt (r i).toNat : ℤ) ≤ ((r i).toNat : ℤ) := by exact_mod_cast this
          _ = r i := h2
      have : (2 : ℤ) ^ (W - 1) ≤ 2 ^ W := pow_le_pow_right₀ (by norm_num) (by omega)
      rw [Int.emod_eq_of_lt hs0 (by linarith [hRir.2])]
    · simp only [xcompIns]
      rw [u2]
      have h1 : (W + 1) / 2 * (9 * ((W + 1) / 2) + 21) ≤ W * (9 * W + 21) :=
        Nat.mul_le_mul hm (by omega)
      nlinarith

/-- **The compiler**: the gates of an extended word program and the final register words. -/
def xcomp (W z0 z1 : ℕ) : ℕ → (ℕ → List ℕ) → ℕ → List XIns → List Gt × (ℕ → List ℕ)
  | _, R, _, [] => ([], R)
  | k, R, n, ins :: is =>
    ((xcompIns W z0 z1 k R ins).1 ++
        (xcomp W z0 z1 (k + (xcompIns W z0 z1 k R ins).1.length)
          (Function.update R n (xcompIns W z0 z1 k R ins).2) (n + 1) is).1,
      (xcomp W z0 z1 (k + (xcompIns W z0 z1 k R ins).1.length)
          (Function.update R n (xcompIns W z0 z1 k R ins).2) (n + 1) is).2)

/-- **The extended compiler is correct.** If every register value lies in the range of `W`-bit
two's complement and the preconditions hold along the execution, every register word of the
compiled circuit holds its value; at most `32W²` gates per instruction. -/
theorem xcomp_spec {W z0 z1 : ℕ} (hW : 1 ≤ W) : ∀ (prog : List XIns) (w : ℕ → ZMod 2) (k : ℕ)
    (R : ℕ → List ℕ) (n : ℕ) (r : ℕ → ℤ), XWWF n prog → z0 < k → z1 < k → w z0 = 0 →
    w z1 = 1 → (∀ i < n, Holds w (R i) W (r i) ∧ Below k (R i)) →
    (∀ m < n + prog.length, InRange W (xwexec r n prog m)) → XPre r n prog →
    WF k (xcomp W z0 z1 k R n prog).1 ∧
      (∀ m < n + prog.length,
        Holds (run w k (xcomp W z0 z1 k R n prog).1) ((xcomp W z0 z1 k R n prog).2 m) W
          (xwexec r n prog m) ∧
        Below (k + (xcomp W z0 z1 k R n prog).1.length) ((xcomp W z0 z1 k R n prog).2 m)) ∧
      (xcomp W z0 z1 k R n prog).1.length ≤ 32 * W ^ 2 * prog.length
  | [], w, k, R, n, r, _, _, _, _, _, hR, _, _ => by
    refine ⟨fun j hj => by simp [xcomp] at hj, fun m hm => ?_, by simp [xcomp]⟩
    simp only [List.length_nil, add_zero] at hm
    simpa [xcomp, run, xwexec] using hR m hm
  | ins :: is, w, k, R, n, r, hwf, hz0, hz1, hw0, hw1, hR, hrange, hpre => by
    have hins : ins.Reads n := by
      have := hwf 0 (by simp)
      simp only [List.getElem_cons_zero, add_zero] at this
      exact this
    have hwf' : XWWF (n + 1) is := fun j' hj' => by
      have := hwf (j' + 1) (by simp; omega)
      simpa [Nat.add_assoc, Nat.add_comm 1 j'] using this
    have hRr : ∀ i < n, Holds w (R i) W (r i) ∧ Below k (R i) ∧ InRange W (r i) := by
      intro i hi
      have := hrange i (by simp; omega)
      rw [xwexec, xwexec_lt _ _ _ (by omega), Function.update_of_ne (by omega)] at this
      exact ⟨(hR i hi).1, (hR i hi).2, this⟩
    obtain ⟨hp1, hp2⟩ := hpre
    obtain ⟨hwf1, hbel1, hhol1, hlen1⟩ := xcompIns_spec w hW hz0 hz1 hw0 hw1 hRr hins hp1
    set p := xcompIns W z0 z1 k R ins with hp
    set w₁ := run w k p.1 with hw₁
    have hR' : ∀ i < n + 1, Holds w₁ (Function.update R n p.2 i) W
        (Function.update r n (ins.val r) i) ∧
        Below (k + p.1.length) (Function.update R n p.2 i) := by
      intro i hi
      by_cases hin : i = n
      · subst hin
        simp only [Function.update_self]
        exact ⟨hhol1, hbel1⟩
      · rw [Function.update_of_ne hin, Function.update_of_ne hin]
        have hi' : i < n := by omega
        exact ⟨(hR i hi').1.run (hR i hi').2 _, (hR i hi').2.mono (by omega)⟩
    obtain ⟨hwf2, hspec2, hlen2⟩ := xcomp_spec (z0 := z0) (z1 := z1) hW is w₁ (k + p.1.length)
      (Function.update R n p.2) (n + 1) (Function.update r n (ins.val r)) hwf' (by omega)
      (by omega) (by rw [hw₁, run_lt _ _ _ hz0, hw0]) (by rw [hw₁, run_lt _ _ _ hz1, hw1]) hR'
      (fun m hm => by have := hrange m (by simp; omega); rwa [xwexec] at this) hp2
    refine ⟨?_, fun m hm => ?_, ?_⟩
    · simp only [xcomp, ← hp]; exact WF_append hwf1 hwf2
    · obtain ⟨h1, h2⟩ := hspec2 m (by simp at hm; omega)
      simp only [xcomp, ← hp, xwexec, List.length_append]
      refine ⟨?_, by rw [← Nat.add_assoc]; exact h2⟩
      rw [run_append, ← hw₁]; exact h1
    · simp only [xcomp, ← hp, List.length_append, List.length_cons]
      have h6 : 32 * W ^ 2 * (is.length + 1) = 32 * W ^ 2 * is.length + 32 * W ^ 2 := by ring
      linarith [hlen1, hlen2, h6]

/-- **The circuit of an extended word program** with `nIn` input registers: the inputs, the
constants `0` and `1`, then the compiled instructions. -/
def xwcirc (W nIn : ℕ) (prog : List XIns) : List Gt :=
  Gt.const 0 :: Gt.const 1 ::
    (xcomp W (nIn * W) (nIn * W + 1) (nIn * W + 2) (inWords W) nIn prog).1

/-- The words of the registers in `xwcirc`. -/
def xwout (W nIn : ℕ) (prog : List XIns) (m : ℕ) : List ℕ :=
  (xcomp W (nIn * W) (nIn * W + 1) (nIn * W + 2) (inWords W) nIn prog).2 m

/-- **The circuit of an extended word program is correct.** -/
theorem xwcirc_spec {W nIn : ℕ} (hW : 1 ≤ W) {prog : List XIns} (hwf : XWWF nIn prog)
    (x : ℕ → ℤ) (hrange : ∀ m < nIn + prog.length, InRange W (xwexec x nIn prog m))
    (hpre : XPre x nIn prog) :
    WF (nIn * W) (xwcirc W nIn prog) ∧
      (∀ m < nIn + prog.length,
        Holds (run (inBits W nIn x) (nIn * W) (xwcirc W nIn prog)) (xwout W nIn prog m) W
          (xwexec x nIn prog m)) ∧
      (xwcirc W nIn prog).length ≤ 2 + 32 * W ^ 2 * prog.length := by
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
  obtain ⟨hwf2, hspec, hlen⟩ := xcomp_spec hW prog w₂ (nIn * W + 2) (inWords W) nIn x hwf
    (by omega) (by omega) hz0 hz1 hR hrange hpre
  have hrun : run w₀ (nIn * W) (xwcirc W nIn prog) =
      run w₂ (nIn * W + 2) (xcomp W (nIn * W) (nIn * W + 1) (nIn * W + 2) (inWords W) nIn
        prog).1 := by
    rw [xwcirc, show Gt.const 0 :: Gt.const 1 :: (xcomp W (nIn * W) (nIn * W + 1) (nIn * W + 2)
      (inWords W) nIn prog).1 = [Gt.const 0, Gt.const 1] ++ (xcomp W (nIn * W) (nIn * W + 1)
      (nIn * W + 2) (inWords W) nIn prog).1 from rfl, run_append, ← hw₂]
    rfl
  refine ⟨?_, fun m hm => ?_, ?_⟩
  · rw [xwcirc, show Gt.const 0 :: Gt.const 1 :: (xcomp W (nIn * W) (nIn * W + 1) (nIn * W + 2)
      (inWords W) nIn prog).1 = [Gt.const 0, Gt.const 1] ++ (xcomp W (nIn * W) (nIn * W + 1)
      (nIn * W + 2) (inWords W) nIn prog).1 from rfl]
    refine WF_append (fun j hj => ?_) hwf2
    match j, hj with
    | 0, _ => trivial
    | 1, _ => trivial
  · rw [hrun, xwout]; exact (hspec m hm).1
  · rw [xwcirc, List.length_cons, List.length_cons]; omega

/-! ### Let-programs with division and square root -/

/-- An entry of an extended let-program: an expression, or a division or square root of earlier
variables. -/
inductive XE where
  | e : WExp → XE
  | div : ℕ → ℕ → XE
  | sqrt : ℕ → XE

namespace XE

/-- The value of an entry. -/
def eval (v : ℕ → ℤ) : XE → ℤ
  | e x => x.eval v
  | div a b => v a / v b
  | sqrt a => (Nat.sqrt (v a).toNat : ℤ)

/-- The number of instructions of an entry. -/
def size : XE → ℕ
  | e x => x.size
  | div _ _ => 1
  | sqrt _ => 1

/-- The variables used are below `t`. -/
def VarsLt (t : ℕ) : XE → Prop
  | e x => x.VarsLt t
  | div a b => a < t ∧ b < t
  | sqrt a => a < t

/-- The values computed lie in the range of `W`-bit two's complement. -/
def AllIn (W : ℕ) (v : ℕ → ℤ) : XE → Prop
  | e x => x.AllIn W v
  | div a b => InRange W (v a / v b)
  | sqrt a => InRange W (Nat.sqrt (v a).toNat : ℤ)

/-- The precondition of an entry. -/
def Pre (v : ℕ → ℤ) : XE → Prop
  | e _ => True
  | div a b => 0 ≤ v a ∧ 1 ≤ v b
  | sqrt a => 0 ≤ v a

theorem eval_congr {t : ℕ} {x : XE} (h : x.VarsLt t) {v v' : ℕ → ℤ}
    (hv : ∀ u < t, v u = v' u) : x.eval v = x.eval v' := by
  cases x with
  | e x => exact WExp.eval_congr h hv
  | div a b => simp only [eval]; rw [hv a h.1, hv b h.2]
  | sqrt a => simp only [eval]; rw [hv a h]

/-- The instructions of an entry and the register of its result. -/
def comp (env : ℕ → ℕ) : XE → ℕ → List XIns × ℕ
  | e x, n => ((x.comp env n).1.map XIns.w, (x.comp env n).2)
  | div a b, n => ([.div (env a) (env b)], n)
  | sqrt a, n => ([.sqrt (env a)], n)

theorem comp_length (env : ℕ → ℕ) (x : XE) (n : ℕ) : (x.comp env n).1.length = x.size := by
  cases x with
  | e x => simp [comp, size, WExp.comp_length]
  | div a b => rfl
  | sqrt a => rfl

theorem comp_spec (env : ℕ → ℕ) {t : ℕ} (x : XE) (n : ℕ) (r v : ℕ → ℤ) (hx : x.VarsLt t)
    (henv : WExp.EnvOK env t n r v) (hpre : x.Pre v) :
    XWWF n (x.comp env n).1 ∧ (x.comp env n).2 < n + x.size ∧
      xwexec r n (x.comp env n).1 (x.comp env n).2 = x.eval v ∧
      XPre r n (x.comp env n).1 ∧
      (∀ W, x.AllIn W v → ∀ m, n ≤ m → m < n + x.size →
        InRange W (xwexec r n (x.comp env n).1 m)) := by
  cases x with
  | e x =>
    obtain ⟨h1, h2, h3, h4⟩ := WExp.comp_spec env x n r v hx henv
    refine ⟨XWWF_map_w h1, h2, ?_, XPre_map_w _ _ _, ?_⟩
    · simp only [comp, eval]; rw [xwexec_map_w]; exact h3
    · intro W ha m hm hm'
      simp only [comp]; rw [xwexec_map_w]; exact h4 W ha m hm hm'
  | div a b =>
    obtain ⟨ha, hb⟩ := hx
    obtain ⟨hea, hra⟩ := henv a ha
    obtain ⟨heb, hrb⟩ := henv b hb
    refine ⟨fun j hj => ?_, by simp [comp, size], ?_, ?_, ?_⟩
    · simp only [comp, List.length_singleton, Nat.lt_one_iff] at hj
      subst hj
      simp only [comp, List.getElem_singleton, add_zero]
      exact ⟨hea, heb⟩
    · simp only [comp, eval, xwexec_single, Function.update_self, XIns.val]; rw [hra, hrb]
    · simp only [comp, XPre, XIns.Pre]; rw [hra, hrb]; exact ⟨hpre, trivial⟩
    · intro W ha' m hm hm'
      simp only [size] at hm'
      have : m = n := by omega
      subst this
      simp only [comp, xwexec_single, Function.update_self, XIns.val]
      rw [hra, hrb]; exact ha'
  | sqrt a =>
    have ha : a < t := hx
    obtain ⟨hea, hra⟩ := henv a ha
    refine ⟨fun j hj => ?_, by simp [comp, size], ?_, ?_, ?_⟩
    · simp only [comp, List.length_singleton, Nat.lt_one_iff] at hj
      subst hj
      simp only [comp, List.getElem_singleton, add_zero]
      exact hea
    · simp only [comp, eval, xwexec_single, Function.update_self, XIns.val]; rw [hra]
    · simp only [comp, XPre, XIns.Pre]; rw [hra]; exact ⟨hpre, trivial⟩
    · intro W ha' m hm hm'
      simp only [size] at hm'
      have : m = n := by omega
      subst this
      simp only [comp, xwexec_single, Function.update_self, XIns.val]
      rw [hra]; exact ha'

end XE

/-- **The semantics of an extended let-program**: entry `j` defines variable `t + j`. -/
def xletsEval : List XE → (ℕ → ℤ) → ℕ → ℕ → ℤ
  | [], v, _ => v
  | x :: xs, v, t => xletsEval xs (Function.update v t (x.eval v)) (t + 1)

/-- The compiled let-program and the final register of each variable. -/
def xletsComp : List XE → (ℕ → ℕ) → ℕ → ℕ → List XIns × (ℕ → ℕ)
  | [], env, _, _ => ([], env)
  | x :: xs, env, t, n =>
    ((x.comp env n).1 ++ (xletsComp xs (Function.update env t (x.comp env n).2) (t + 1)
        (n + (x.comp env n).1.length)).1,
      (xletsComp xs (Function.update env t (x.comp env n).2) (t + 1)
        (n + (x.comp env n).1.length)).2)

/-- Entry `j` uses only the variables below `t + j`. -/
def XLetsOK (xs : List XE) (t : ℕ) : Prop :=
  ∀ (j : ℕ) (hj : j < xs.length), (xs[j]).VarsLt (t + j)

/-- The total size of an extended let-program. -/
def xletsSize (xs : List XE) : ℕ := (xs.map XE.size).sum

/-- Every value computed by the let-program lies in the range of `W`-bit two's complement. -/
def XLetsIn (W : ℕ) : List XE → (ℕ → ℤ) → ℕ → Prop
  | [], _, _ => True
  | x :: xs, v, t => x.AllIn W v ∧ XLetsIn W xs (Function.update v t (x.eval v)) (t + 1)

/-- The preconditions of the entries along the evaluation. -/
def XLetsPre : List XE → (ℕ → ℤ) → ℕ → Prop
  | [], _, _ => True
  | x :: xs, v, t => x.Pre v ∧ XLetsPre xs (Function.update v t (x.eval v)) (t + 1)

theorem xletsEval_lt : ∀ (xs : List XE) (v : ℕ → ℤ) (t : ℕ) {u : ℕ}, u < t →
    xletsEval xs v t u = v u
  | [], _, _, _, _ => rfl
  | x :: xs, v, t, u, hu => by
    rw [xletsEval, xletsEval_lt xs _ _ (by omega), Function.update_of_ne (by omega)]

theorem XLetsOK.cons {x : XE} {xs : List XE} {t : ℕ} (h : XLetsOK (x :: xs) t) :
    x.VarsLt t ∧ XLetsOK xs (t + 1) := by
  refine ⟨?_, fun j hj => ?_⟩
  · have := h 0 (by simp)
    simp only [List.getElem_cons_zero, add_zero] at this
    exact this
  have := h (j + 1) (by simp; omega)
  simpa [Nat.add_assoc, Nat.add_comm 1 j] using this

/-- **The compiled extended let-program is correct.** -/
theorem xletsComp_spec : ∀ (xs : List XE) (env : ℕ → ℕ) (t n : ℕ) (r v : ℕ → ℤ),
    XLetsOK xs t → WExp.EnvOK env t n r v → XLetsPre xs v t →
    XWWF n (xletsComp xs env t n).1 ∧ (xletsComp xs env t n).1.length = xletsSize xs ∧
      (∀ u < t + xs.length, (xletsComp xs env t n).2 u < n + (xletsComp xs env t n).1.length ∧
        xwexec r n (xletsComp xs env t n).1 ((xletsComp xs env t n).2 u) = xletsEval xs v t u) ∧
      XPre r n (xletsComp xs env t n).1 ∧
      (∀ W, XLetsIn W xs v t → ∀ m, n ≤ m → m < n + (xletsComp xs env t n).1.length →
        InRange W (xwexec r n (xletsComp xs env t n).1 m))
  | [], env, t, n, r, v, _, henv, _ => by
    refine ⟨fun j hj => by simp [xletsComp] at hj, by simp [xletsComp, xletsSize],
      fun u hu => ?_, trivial, fun W _ m hm hm' => by simp [xletsComp] at hm'; omega⟩
    simp only [List.length_nil, add_zero] at hu
    simp only [xletsComp, List.length_nil, add_zero, xwexec, xletsEval]
    exact henv u hu
  | x :: xs, env, t, n, r, v, hok, henv, hpre => by
    obtain ⟨hx, hxs⟩ := hok.cons
    obtain ⟨hp1, hp2⟩ := hpre
    obtain ⟨h1, h2, h3, h3p, h4⟩ := XE.comp_spec env x n r v hx henv hp1
    have hl := XE.comp_length env x n
    set P := (x.comp env n).1 with hP
    set re := (x.comp env n).2 with hre
    have henv' : WExp.EnvOK (Function.update env t re) (t + 1) (n + P.length) (xwexec r n P)
        (Function.update v t (x.eval v)) := by
      intro u hu
      by_cases hut : u = t
      · subst hut
        simp only [Function.update_self]
        exact ⟨by omega, h3⟩
      · rw [Function.update_of_ne hut, Function.update_of_ne hut]
        have hu' : u < t := by omega
        have hlt := (henv u hu').1
        refine ⟨by omega, ?_⟩
        rw [xwexec_lt _ _ _ hlt]
        exact (henv u hu').2
    obtain ⟨g1, g2, g3, g3p, g4⟩ := xletsComp_spec xs (Function.update env t re) (t + 1)
      (n + P.length) (xwexec r n P) (Function.update v t (x.eval v)) hxs henv' hp2
    set Q := (xletsComp xs (Function.update env t re) (t + 1) (n + P.length)).1 with hQ
    have hwx : xwexec r n (P ++ Q) = xwexec (xwexec r n P) (n + P.length) Q :=
      xwexec_append _ _ _ _
    refine ⟨?_, ?_, fun u hu => ?_, ?_, ?_⟩
    · simp only [xletsComp, ← hP, ← hre, ← hQ]; exact XWWF_append h1 g1
    · simp only [xletsComp, ← hP, ← hre, ← hQ, List.length_append]
      rw [g2, hl]
      simp [xletsSize]
    · simp only [xletsComp, ← hP, ← hre, ← hQ, List.length_append]
      obtain ⟨g3a, g3b⟩ := g3 u (by simp at hu; omega)
      refine ⟨by omega, ?_⟩
      rw [hwx, g3b]
      rfl
    · simp only [xletsComp, ← hP, ← hre, ← hQ]
      exact XPre_append _ _ _ _ h3p g3p
    · intro W hall m hm hm'
      obtain ⟨hA, hrest⟩ := hall
      simp only [xletsComp, ← hP, ← hre, ← hQ, List.length_append] at hm' ⊢
      rw [hwx]
      by_cases hmP : m < n + P.length
      · rw [xwexec_lt _ _ _ hmP]; exact h4 W hA m hm (by omega)
      · exact g4 W hrest m (by omega) (by omega)

/-- The compiled program of an extended let-program with `nIn` inputs. -/
def xletsProg (nIn : ℕ) (xs : List XE) : List XIns := (xletsComp xs id nIn nIn).1

/-- The register of each variable. -/
def xletsReg (nIn : ℕ) (xs : List XE) (u : ℕ) : ℕ := (xletsComp xs id nIn nIn).2 u

/-- **The circuit of an extended let-program is correct.** For inputs in range, a let-program
whose values all lie in the range of `W`-bit two's complement and whose divisions and square roots
meet their preconditions, every variable's word holds its value after running the circuit. At
most `2 + 32W² × size` gates. -/
theorem xletCirc_spec {W nIn : ℕ} (hW : 1 ≤ W) {xs : List XE} (hok : XLetsOK xs nIn)
    (x : ℕ → ℤ) (hin : ∀ i < nIn, InRange W (x i)) (hlets : XLetsIn W xs x nIn)
    (hpre : XLetsPre xs x nIn) :
    WF (nIn * W) (xwcirc W nIn (xletsProg nIn xs)) ∧
      (∀ u < nIn + xs.length,
        Holds (run (inBits W nIn x) (nIn * W) (xwcirc W nIn (xletsProg nIn xs)))
          (xwout W nIn (xletsProg nIn xs) (xletsReg nIn xs u)) W (xletsEval xs x nIn u)) ∧
      (xwcirc W nIn (xletsProg nIn xs)).length ≤ 2 + 32 * W ^ 2 * xletsSize xs := by
  have henv : WExp.EnvOK id nIn nIn x x := fun u hu => ⟨hu, rfl⟩
  obtain ⟨h1, h2, h3, h3p, h4⟩ := xletsComp_spec xs id nIn nIn x x hok henv hpre
  have hrange : ∀ m < nIn + (xletsProg nIn xs).length,
      InRange W (xwexec x nIn (xletsProg nIn xs) m) := by
    intro m hm
    by_cases hmn : m < nIn
    · rw [xwexec_lt _ _ _ hmn]; exact hin m hmn
    · exact h4 W hlets m (by omega) hm
  obtain ⟨g1, g2, g3⟩ := xwcirc_spec hW h1 x hrange h3p
  refine ⟨g1, fun u hu => ?_, by rw [xletsProg, ← h2] at *; exact g3⟩
  obtain ⟨hu1, hu2⟩ := h3 u hu
  rw [← hu2]
  exact g2 _ hu1

/-! ### Fixed points -/

/-- The values `F` satisfy the defining equations of `xs` from position `t`. -/
def XIsFix (xs : List XE) (F : ℕ → ℤ) (t : ℕ) : Prop :=
  ∀ (j : ℕ) (hj : j < xs.length), F (t + j) = (xs[j]).eval F

/-- **A fixed point is reproduced by the let-program.** -/
theorem xletsEval_eq_self : ∀ (xs : List XE) (F : ℕ → ℤ) (t : ℕ), XIsFix xs F t →
    xletsEval xs F t = F
  | [], _, _, _ => rfl
  | x :: xs, F, t, h => by
    have h0 : F t = x.eval F := by
      have := h 0 (by simp)
      simpa only [List.getElem_cons_zero, Nat.add_zero] using this
    rw [xletsEval, show Function.update F t (x.eval F) = F by rw [← h0, Function.update_eq_self]]
    exact xletsEval_eq_self xs F (t + 1) fun j hj => by
      have := h (j + 1) (by simp; omega)
      simpa [Nat.add_assoc, Nat.add_comm 1 j] using this

/-- The ranges along the evaluation of a fixed point: every entry's computed value is in range. -/
theorem xletsIn_of_fix : ∀ (xs : List XE) (F : ℕ → ℤ) (t W : ℕ), XIsFix xs F t →
    (∀ (j : ℕ) (hj : j < xs.length), (xs[j]).AllIn W F) → XLetsIn W xs F t
  | [], _, _, _, _, _ => trivial
  | x :: xs, F, t, W, h, hall => by
    have h0 : F t = x.eval F := by
      have := h 0 (by simp)
      simpa only [List.getElem_cons_zero, Nat.add_zero] using this
    have hF : Function.update F t (x.eval F) = F := by rw [← h0, Function.update_eq_self]
    refine ⟨by have := hall 0 (by simp); rwa [List.getElem_cons_zero] at this, ?_⟩
    rw [hF]
    exact xletsIn_of_fix xs F (t + 1) W (fun j hj => by
      have := h (j + 1) (by simp; omega)
      simpa [Nat.add_assoc, Nat.add_comm 1 j] using this)
      (fun j hj => by
        have := hall (j + 1) (by simp; omega); rwa [List.getElem_cons_succ] at this)

/-- The preconditions along the evaluation of a fixed point. -/
theorem xletsPre_of_fix : ∀ (xs : List XE) (F : ℕ → ℤ) (t : ℕ), XIsFix xs F t →
    (∀ (j : ℕ) (hj : j < xs.length), (xs[j]).Pre F) → XLetsPre xs F t
  | [], _, _, _, _ => trivial
  | x :: xs, F, t, h, hall => by
    have h0 : F t = x.eval F := by
      have := h 0 (by simp)
      simpa only [List.getElem_cons_zero, Nat.add_zero] using this
    have hF : Function.update F t (x.eval F) = F := by rw [← h0, Function.update_eq_self]
    refine ⟨by have := hall 0 (by simp); rwa [List.getElem_cons_zero] at this, ?_⟩
    rw [hF]
    exact xletsPre_of_fix xs F (t + 1) (fun j hj => by
      have := h (j + 1) (by simp; omega)
      simpa [Nat.add_assoc, Nat.add_comm 1 j] using this)
      (fun j hj => by
        have := hall (j + 1) (by simp; omega); rwa [List.getElem_cons_succ] at this)

end XC

end Refined

end LinearQuerySynthesis

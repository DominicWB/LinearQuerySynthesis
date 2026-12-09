/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.WordX
import LinearQuerySynthesis.Elem.Addr
import LinearQuerySynthesis.SLLen

/-!
# Word programs with selections, and gate counts per instruction

The word programs of `SLWord.lean` charge every instruction `6W²` gates, the cost of a
multiplication. For the counts of Appendix H.4 (Eqs. (H.24)–(H.25)) the local operations must cost
gates linear in their word length. This file keeps the compiled circuits of `SLWord.lean` and
adds:

* `wcost`, **`length_compIns_le_wcost`**: the gates of one instruction: `W` for a constant, `5W` for
  an addition, `6W` for a subtraction, `6W²` for a multiplication, none for a shift.
* `selG`, `selO`: a selection of one of two words by a bit, `3W` gates (`b ⊕ c(a ⊕ b)` per bit).
* `LIns`: the word instructions, the selection `sel c i j` (`r_i` if `r_c` is odd, else `r_j`) and
  the left shift `shl i s` (`2^s r_i`, no gates: the word moved up by `s` wires).
  **`lcomp_spec`**: the compiled program holds every register value, with at most
  `∑ LIns.cost W` gates. **`lwcirc_spec`**: the same for the circuit with input words.
* `wcostE`, **`comp_wcost`**: the gates of the instructions of an expression.
* Let-programs (`LE`): an entry is an expression of `SLExpr.lean`, a selection (`sel`), or a left shift (`shl`) of earlier
  variables. **`lletCirc_spec`**: the circuit of a let-program holds every variable's value, with at
  most `2 + lletsCost W xs` gates. `LIsFix`, **`lletsEval_eq_self`**, `lletsIn_of_fix`: values
  satisfying the defining equations are those computed.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace LX

open SLC

/-! ### The gates of one word instruction -/

/-- **The gates of a word instruction** on `W`-bit words. -/
def wcost (W : ℕ) : WIns → ℕ
  | .cst _ => W
  | .add _ _ => 5 * W
  | .sub _ _ => 6 * W
  | .mul _ _ => 6 * W ^ 2
  | .sar _ _ => 0

theorem length_compIns_le_wcost (w : ℕ → ZMod 2) {W z0 z1 k n : ℕ} {R : ℕ → List ℕ}
    {r : ℕ → ℤ} (hz0 : z0 < k) (hw0 : w z0 = 0)
    (hR : ∀ i < n, Holds w (R i) W (r i) ∧ Below k (R i) ∧ InRange W (r i))
    {ins : WIns} (hins : ins.Reads n) :
    (compIns W z0 z1 k R ins).1.length ≤ wcost W ins := by
  cases ins with
  | cst c => simp [compIns, natG_length, wcost]
  | add i j =>
    obtain ⟨hi, hj⟩ := hins
    have hRi := (hR i hi).1
    have hRj := (hR j hj).1
    have hl : (R i).length = (R j).length := by rw [hRi.1, hRj.1]
    simp only [compIns, addW_length _ _ _ _ hl, hRi.1, wcost, le_refl]
  | sub i j =>
    obtain ⟨hi, hj⟩ := hins
    have hRi := (hR i hi).1
    have hRj := (hR j hj).1
    have hl : (R i).length = (R j).length := by rw [hRi.1, hRj.1]
    simp only [compIns, subG_length _ _ _ _ hl, hRj.1, wcost, le_refl]
  | mul i j =>
    obtain ⟨hi, hj⟩ := hins
    obtain ⟨hRi, hRik, -⟩ := hR i hi
    obtain ⟨hRj, hRjk, -⟩ := hR j hj
    exact (mulG_spec w hRi hRj hRik hRjk hz0 hw0).2.2.2
  | sar i c => simp [compIns, wcost]

/-! ### Selection of a word by a bit -/

/-- **Selection gates** at the first free wire `k`, controlled by the wire `c`: per bit the wires
`a ⊕ b`, `c(a ⊕ b)` and `b ⊕ c(a ⊕ b)`. -/
def selG : ℕ → ℕ → List ℕ → List ℕ → List Gt
  | k, c, a :: as, b :: bs => [.xor a b, .and c k, .xor b (k + 1)] ++ selG (k + 3) c as bs
  | _, _, _, _ => []

/-- The output word of `selG`. -/
def selO : ℕ → List ℕ → List ℕ → List ℕ
  | k, _ :: as, _ :: bs => (k + 2) :: selO (k + 3) as bs
  | _, _, _ => []

theorem selG_length : ∀ (k c : ℕ) (as bs : List ℕ), as.length = bs.length →
    (selG k c as bs).length = 3 * as.length
  | k, c, a :: as, b :: bs, h => by
    simp only [selG, List.length_append, List.length_cons, List.length_nil]
    rw [selG_length (k + 3) c as bs (by simpa using h)]; ring
  | _, _, [], _, _ => by simp [selG]
  | _, _, _ :: _, [], h => by simp at h

theorem selO_length : ∀ (k : ℕ) (as bs : List ℕ), as.length = bs.length →
    (selO k as bs).length = as.length
  | k, a :: as, b :: bs, h => by
    simp only [selO, List.length_cons]; rw [selO_length (k + 3) as bs (by simpa using h)]
  | _, [], _, _ => by simp [selO]
  | _, _ :: _, [], h => by simp at h

theorem selO_below : ∀ (k : ℕ) (as bs : List ℕ), as.length = bs.length →
    Below (k + 3 * as.length) (selO k as bs)
  | k, a :: as, b :: bs, h => by
    intro x hx
    simp only [selO, List.mem_cons] at hx
    rcases hx with rfl | hx
    · simp only [List.length_cons]; omega
    · have := selO_below (k + 3) as bs (by simpa using h) x hx
      simp only [List.length_cons]; omega
  | _, [], _, _ => fun x hx => by simp [selO] at hx
  | _, _ :: _, [], h => by simp at h

theorem selG_WF : ∀ (k c : ℕ) (as bs : List ℕ), Below k as → Below k bs → c < k →
    WF k (selG k c as bs)
  | k, c, a :: as, b :: bs, ha, hb, hc => by
    have ha' := ha a List.mem_cons_self
    have hb' := hb b List.mem_cons_self
    simp only [selG]
    refine WF_append ?_ ?_
    · intro j hj
      match j, hj with
      | 0, _ => show a < k + 0 ∧ b < k + 0; omega
      | 1, _ => show c < k + 1 ∧ k < k + 1; omega
      | 2, _ => show b < k + 2 ∧ k + 1 < k + 2; omega
      | n + 3, h => exact absurd h (by simp)
    · simp only [List.length_cons, List.length_nil]
      exact selG_WF (k + 3) c as bs (fun i hi => by have := ha i (List.mem_cons_of_mem _ hi); omega)
        (fun i hi => by have := hb i (List.mem_cons_of_mem _ hi); omega) (by omega)
  | _, _, [], _, _, _, _ => fun j hj => by simp [selG] at hj
  | _, _, _ :: _, [], _, _, _ => fun j hj => by simp [selG] at hj

theorem sel_bit (x y z : ZMod 2) : y + x * (z + y) = if x = 1 then z else y := by
  revert x y z; decide

/-- **The selection gates select**: the number on the output word is the number on `as` if the
control is one, on `bs` otherwise. -/
theorem selG_numW (w : ℕ → ZMod 2) : ∀ (k c : ℕ) (as bs : List ℕ), as.length = bs.length →
    Below k as → Below k bs → c < k →
    numW (run w k (selG k c as bs)) (selO k as bs) = if w c = 1 then numW w as else numW w bs
  | k, c, a :: as, b :: bs, h, ha, hb, hc => by
    have ha' := ha a List.mem_cons_self
    have hb' := hb b List.mem_cons_self
    have has : Below k as := fun i hi => ha i (List.mem_cons_of_mem _ hi)
    have hbs : Below k bs := fun i hi => hb i (List.mem_cons_of_mem _ hi)
    set w₁ := run w k [.xor a b, .and c k, .xor b (k + 1)] with hw₁
    have hrun : run w k (selG k c (a :: as) (b :: bs)) = run w₁ (k + 3) (selG (k + 3) c as bs) := by
      rw [selG, run_append]; rfl
    have hlow : ∀ i < k, w₁ i = w i := fun i hi => run_lt w k _ hi
    have hwf3 : WF k [Gt.xor a b, Gt.and c k, Gt.xor b (k + 1)] := by
      intro j hj
      match j, hj with
      | 0, _ => show a < k + 0 ∧ b < k + 0; omega
      | 1, _ => show c < k + 1 ∧ k < k + 1; omega
      | 2, _ => show b < k + 2 ∧ k + 1 < k + 2; omega
      | n + 3, h => exact absurd h (by simp)
    have r0 : w₁ (k + 0) = w₁ a + w₁ b := run_spec w k _ hwf3 0 (by simp)
    have r1 : w₁ (k + 1) = w₁ c * w₁ k := run_spec w k _ hwf3 1 (by simp)
    have r2 : w₁ (k + 2) = w₁ b + w₁ (k + 1) := run_spec w k _ hwf3 2 (by simp)
    rw [add_zero] at r0
    have h2 : w₁ (k + 2) = w b + w c * (w a + w b) := by
      rw [r2, r1, r0, hlow a ha', hlow b hb', hlow c hc]
    have ih := selG_numW w₁ (k + 3) c as bs (by simpa using h)
      (has.mono (by omega)) (hbs.mono (by omega)) (by omega)
    rw [hrun, selO, numW, run_lt _ _ _ (show k + 2 < k + 3 by omega), h2, ih, hlow c hc,
      numW_congr (fun i hi => hlow i (has i hi)), numW_congr (fun i hi => hlow i (hbs i hi)),
      sel_bit]
    split_ifs <;> simp [numW]
  | _, _, [], [], _, _, _, _ => by simp [selG, selO, numW, run]
  | _, _, [], _ :: _, h, _, _, _ => by simp at h
  | _, _, _ :: _, [], h, _, _, _ => by simp at h

/-! ### Instructions with selection -/

/-- An instruction of a word program with selections. -/
inductive LIns where
  | w : WIns → LIns
  | sel : ℕ → ℕ → ℕ → LIns
  | shl : ℕ → ℕ → LIns

namespace LIns

/-- The value of an instruction: `sel c i j` is `r_i` if `r_c` is odd, `r_j` otherwise;
`shl i s` is `2^s r_i`. -/
def val (r : ℕ → ℤ) : LIns → ℤ
  | w ins => ins.val r
  | sel c i j => if r c % 2 = 1 then r i else r j
  | shl i s => r i * 2 ^ s

/-- The registers read are below `n`. -/
def Reads (n : ℕ) : LIns → Prop
  | w ins => ins.Reads n
  | sel c i j => c < n ∧ i < n ∧ j < n
  | shl i _ => i < n

/-- **The gates of an instruction** on `W`-bit words. -/
def cost (W : ℕ) : LIns → ℕ
  | w ins => wcost W ins
  | sel _ _ _ => 3 * W
  | shl _ _ => 0

theorem val_congr {n : ℕ} {ins : LIns} (h : ins.Reads n) {r r' : ℕ → ℤ}
    (hr : ∀ i < n, r i = r' i) : ins.val r = ins.val r' := by
  cases ins with
  | w ins => exact WIns.val_congr h hr
  | sel c i j => simp only [val]; rw [hr c h.1, hr i h.2.1, hr j h.2.2]
  | shl i s => simp only [val]; rw [hr i h]

end LIns

/-- **The integer semantics** of a word program with selections: instruction `j` writes register
`n + j`. -/
def lwexec (r : ℕ → ℤ) (n : ℕ) : List LIns → ℕ → ℤ
  | [] => r
  | ins :: is => lwexec (Function.update r n (ins.val r)) (n + 1) is

theorem lwexec_lt (r : ℕ → ℤ) (n : ℕ) (prog : List LIns) {i : ℕ} (hi : i < n) :
    lwexec r n prog i = r i := by
  induction prog generalizing r n with
  | nil => rfl
  | cons ins is ih => rw [lwexec, ih _ _ (by omega), Function.update_of_ne (by omega)]

theorem lwexec_append (r : ℕ → ℤ) (n : ℕ) (p q : List LIns) :
    lwexec r n (p ++ q) = lwexec (lwexec r n p) (n + p.length) q := by
  induction p generalizing r n with
  | nil => simp [lwexec]
  | cons ins is ih =>
    rw [List.cons_append, lwexec, ih, lwexec, List.length_cons]
    congr 1; omega

theorem lwexec_map_w (r : ℕ → ℤ) (n : ℕ) (prog : List WIns) :
    lwexec r n (prog.map LIns.w) = wexec r n prog := by
  induction prog generalizing r n with
  | nil => rfl
  | cons ins is ih => rw [List.map_cons, lwexec, wexec, ← ih]; rfl

theorem lwexec_single (r : ℕ → ℤ) (m : ℕ) (ins : LIns) :
    lwexec r m [ins] = Function.update r m (ins.val r) := rfl

/-- Every instruction reads only earlier registers. -/
def LWWF (n : ℕ) (prog : List LIns) : Prop :=
  ∀ (j : ℕ) (hj : j < prog.length), (prog[j]).Reads (n + j)

theorem LWWF_append {n : ℕ} {p q : List LIns} (h1 : LWWF n p) (h2 : LWWF (n + p.length) q) :
    LWWF n (p ++ q) := by
  intro j hj
  by_cases hj1 : j < p.length
  · rw [List.getElem_append_left hj1]; exact h1 j hj1
  · rw [List.getElem_append_right (by omega)]
    have := h2 (j - p.length) (by simp at hj; omega)
    rwa [show n + p.length + (j - p.length) = n + j by omega] at this

theorem LWWF_map_w {n : ℕ} {prog : List WIns} (h : WWF n prog) : LWWF n (prog.map LIns.w) := by
  intro j hj
  simp only [List.getElem_map]
  exact h j (by simpa using hj)

/-! ### The compiler -/

/-- The gates of one instruction at the first free wire `k`, and the word of its result. -/
def lcompIns (W z0 z1 k : ℕ) (R : ℕ → List ℕ) : LIns → List Gt × List ℕ
  | .w ins => compIns W z0 z1 k R ins
  | .sel c i j => (selG k ((R c).getD 0 z0) (R i) (R j), selO k (R i) (R j))
  | .shl i s => ([], (List.replicate s z0 ++ R i).take W)

/-- The lowest bit of a held word. -/
theorem holds_bit0 {w : ℕ → ZMod 2} {ws : List ℕ} {W : ℕ} {v : ℤ} (h : Holds w ws W v)
    (hW : 1 ≤ W) (z : ℕ) : w (ws.getD 0 z) = 1 ↔ v % 2 = 1 := by
  obtain ⟨hl, hn⟩ := h
  obtain ⟨a, as, rfl⟩ : ∃ a as, ws = a :: as := by
    cases ws with
    | nil => simp at hl; omega
    | cons a as => exact ⟨a, as, rfl⟩
  simp only [List.getD_cons_zero]
  have h2 : (2 : ℤ) ∣ 2 ^ W := dvd_pow_self 2 (by omega)
  have e1 : ((numW w (a :: as) : ℕ) : ℤ) % 2 = v % 2 := by
    rw [hn, Int.emod_emod_of_dvd _ h2]
  simp only [numW] at e1
  push_cast at e1
  have hb : (w a).val < 2 := ZMod.val_lt _
  have e2 : (((w a).val : ℤ) + 2 * (numW w as : ℤ)) % 2 = ((w a).val : ℤ) := by
    rw [Int.add_mul_emod_self_left]; exact Int.emod_eq_of_lt (by positivity) (by omega)
  rw [e2] at e1
  constructor
  · intro ha
    rw [ha, show (1 : ZMod 2).val = 1 from rfl] at e1
    exact_mod_cast e1.symm
  · intro hv
    rw [hv] at e1
    have : (w a).val = 1 := by exact_mod_cast e1
    rw [← ZMod.natCast_zmod_val (w a), this]; rfl

theorem lcompIns_spec (w : ℕ → ZMod 2) {W z0 z1 k n : ℕ} {R : ℕ → List ℕ} {r : ℕ → ℤ}
    (hW : 1 ≤ W) (hz0 : z0 < k) (hz1 : z1 < k) (hw0 : w z0 = 0) (hw1 : w z1 = 1)
    (hR : ∀ i < n, Holds w (R i) W (r i) ∧ Below k (R i) ∧ InRange W (r i))
    {ins : LIns} (hins : ins.Reads n) :
    WF k (lcompIns W z0 z1 k R ins).1 ∧
      Below (k + (lcompIns W z0 z1 k R ins).1.length) (lcompIns W z0 z1 k R ins).2 ∧
      Holds (run w k (lcompIns W z0 z1 k R ins).1) (lcompIns W z0 z1 k R ins).2 W (ins.val r) ∧
      (lcompIns W z0 z1 k R ins).1.length ≤ ins.cost W := by
  cases ins with
  | w ins =>
    obtain ⟨h1, h2, h3, -⟩ := compIns_spec w hW hz0 hz1 hw0 hw1 hR hins
    exact ⟨h1, h2, h3, length_compIns_le_wcost w hz0 hw0 hR hins⟩
  | sel c i j =>
    obtain ⟨hc, hi, hj⟩ := hins
    obtain ⟨hRc, hRck, -⟩ := hR c hc
    obtain ⟨hRi, hRik, -⟩ := hR i hi
    obtain ⟨hRj, hRjk, -⟩ := hR j hj
    have hl : (R i).length = (R j).length := by rw [hRi.1, hRj.1]
    have hcw : (R c).getD 0 z0 < k := by
      obtain ⟨a, as, e⟩ : ∃ a as, R c = a :: as := by
        cases h : R c with
        | nil => rw [h] at hRc; simp [Holds] at hRc; omega
        | cons a as => exact ⟨a, as, rfl⟩
      rw [e, List.getD_cons_zero]; exact hRck a (by rw [e]; exact List.mem_cons_self)
    have hlen : (selG k ((R c).getD 0 z0) (R i) (R j)).length = 3 * W := by
      rw [selG_length _ _ _ _ hl, hRi.1]
    refine ⟨selG_WF _ _ _ _ hRik hRjk hcw, ?_, ⟨?_, ?_⟩, by simp only [lcompIns, hlen, LIns.cost]; rfl⟩
    · simp only [lcompIns, selG_length _ _ _ _ hl]; exact selO_below _ _ _ hl
    · simp only [lcompIns]; rw [selO_length _ _ _ hl, hRi.1]
    · simp only [lcompIns, LIns.val]
      rw [selG_numW w k _ _ _ hl hRik hRjk hcw]
      have hiff := holds_bit0 hRc hW z0
      by_cases hb : r c % 2 = 1
      · simp only [hiff.2 hb, hb, ite_true]; exact hRi.2
      · have hb' : ¬ w ((R c).getD 0 z0) = 1 := fun e => hb (hiff.1 e)
        simp only [hb', hb, ite_false]; exact hRj.2
  | shl i s =>
    have hi : i < n := hins
    obtain ⟨hRi, hRik, -⟩ := hR i hi
    refine ⟨fun j hj => by simp [lcompIns] at hj, ?_, ⟨?_, ?_⟩, by simp [lcompIns, LIns.cost]⟩
    · intro x hx
      simp only [lcompIns, List.length_nil, add_zero] at hx ⊢
      rcases List.mem_append.1 (List.mem_of_mem_take hx) with hx | hx
      · rw [List.eq_of_mem_replicate hx]; exact hz0
      · exact hRik x hx
    · simp only [lcompIns, List.length_take, List.length_append, List.length_replicate, hRi.1]
      omega
    · simp only [lcompIns, LIns.val, run_nil]
      rw [numW_take, numW_append, XC.numW_replicate_zero w hw0, zero_add, List.length_replicate]
      push_cast
      rw [hRi.2, Int.mul_emod, Int.emod_emod_of_dvd _ (dvd_refl _), ← Int.mul_emod, mul_comm]

/-- **The compiler**: the gates of a word program with selections and the final register words. -/
def lcomp (W z0 z1 : ℕ) : ℕ → (ℕ → List ℕ) → ℕ → List LIns → List Gt × (ℕ → List ℕ)
  | _, R, _, [] => ([], R)
  | k, R, n, ins :: is =>
    ((lcompIns W z0 z1 k R ins).1 ++
        (lcomp W z0 z1 (k + (lcompIns W z0 z1 k R ins).1.length)
          (Function.update R n (lcompIns W z0 z1 k R ins).2) (n + 1) is).1,
      (lcomp W z0 z1 (k + (lcompIns W z0 z1 k R ins).1.length)
          (Function.update R n (lcompIns W z0 z1 k R ins).2) (n + 1) is).2)

/-- The gates charged to a program. -/
def progCost (W : ℕ) (prog : List LIns) : ℕ := (prog.map (LIns.cost W)).sum

theorem progCost_cons (W : ℕ) (ins : LIns) (is : List LIns) :
    progCost W (ins :: is) = ins.cost W + progCost W is := by
  simp [progCost]

theorem progCost_append (W : ℕ) (p q : List LIns) :
    progCost W (p ++ q) = progCost W p + progCost W q := by
  simp [progCost]

/-- **The compiler is correct, with gates per instruction.** If every register value lies in the
range of `W`-bit two's complement, every register word of the compiled circuit holds its value;
the circuit has at most `progCost W prog` gates. -/
theorem lcomp_spec {W z0 z1 : ℕ} (hW : 1 ≤ W) : ∀ (prog : List LIns) (w : ℕ → ZMod 2) (k : ℕ)
    (R : ℕ → List ℕ) (n : ℕ) (r : ℕ → ℤ), LWWF n prog → z0 < k → z1 < k → w z0 = 0 →
    w z1 = 1 → (∀ i < n, Holds w (R i) W (r i) ∧ Below k (R i)) →
    (∀ m < n + prog.length, InRange W (lwexec r n prog m)) →
    WF k (lcomp W z0 z1 k R n prog).1 ∧
      (∀ m < n + prog.length,
        Holds (run w k (lcomp W z0 z1 k R n prog).1) ((lcomp W z0 z1 k R n prog).2 m) W
          (lwexec r n prog m) ∧
        Below (k + (lcomp W z0 z1 k R n prog).1.length) ((lcomp W z0 z1 k R n prog).2 m)) ∧
      (lcomp W z0 z1 k R n prog).1.length ≤ progCost W prog
  | [], w, k, R, n, r, _, _, _, _, _, hR, _ => by
    refine ⟨fun j hj => by simp [lcomp] at hj, fun m hm => ?_, by simp [lcomp, progCost]⟩
    simp only [List.length_nil, add_zero] at hm
    simpa [lcomp, run, lwexec] using hR m hm
  | ins :: is, w, k, R, n, r, hwf, hz0, hz1, hw0, hw1, hR, hrange => by
    have hins : ins.Reads n := by
      have := hwf 0 (by simp)
      simp only [List.getElem_cons_zero, add_zero] at this
      exact this
    have hwf' : LWWF (n + 1) is := fun j' hj' => by
      have := hwf (j' + 1) (by simp; omega)
      simpa [Nat.add_assoc, Nat.add_comm 1 j'] using this
    have hRr : ∀ i < n, Holds w (R i) W (r i) ∧ Below k (R i) ∧ InRange W (r i) := by
      intro i hi
      have := hrange i (by simp; omega)
      rw [lwexec, lwexec_lt _ _ _ (by omega), Function.update_of_ne (by omega)] at this
      exact ⟨(hR i hi).1, (hR i hi).2, this⟩
    obtain ⟨hwf1, hbel1, hhol1, hlen1⟩ := lcompIns_spec w hW hz0 hz1 hw0 hw1 hRr hins
    set p := lcompIns W z0 z1 k R ins with hp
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
    obtain ⟨hwf2, hspec2, hlen2⟩ := lcomp_spec (z0 := z0) (z1 := z1) hW is w₁ (k + p.1.length)
      (Function.update R n p.2) (n + 1) (Function.update r n (ins.val r)) hwf' (by omega)
      (by omega) (by rw [hw₁, run_lt _ _ _ hz0, hw0]) (by rw [hw₁, run_lt _ _ _ hz1, hw1]) hR'
      (fun m hm => by have := hrange m (by simp; omega); rwa [lwexec] at this)
    refine ⟨?_, fun m hm => ?_, ?_⟩
    · simp only [lcomp, ← hp]; exact WF_append hwf1 hwf2
    · obtain ⟨h1, h2⟩ := hspec2 m (by simp at hm; omega)
      simp only [lcomp, ← hp, lwexec, List.length_append]
      refine ⟨?_, by rw [← Nat.add_assoc]; exact h2⟩
      rw [run_append, ← hw₁]; exact h1
    · simp only [lcomp, ← hp, List.length_append, progCost_cons]
      omega

/-- **The circuit of a word program with selections** with `nIn` input registers: the inputs, the
constants `0` and `1`, then the compiled instructions. -/
def lwcirc (W nIn : ℕ) (prog : List LIns) : List Gt :=
  Gt.const 0 :: Gt.const 1 ::
    (lcomp W (nIn * W) (nIn * W + 1) (nIn * W + 2) (inWords W) nIn prog).1

/-- The words of the registers in `lwcirc`. -/
def lwout (W nIn : ℕ) (prog : List LIns) (m : ℕ) : List ℕ :=
  (lcomp W (nIn * W) (nIn * W + 1) (nIn * W + 2) (inWords W) nIn prog).2 m

/-- **The circuit of a word program with selections is correct**, with at most
`2 + progCost W prog` gates. -/
theorem lwcirc_spec {W nIn : ℕ} (hW : 1 ≤ W) {prog : List LIns} (hwf : LWWF nIn prog)
    (x : ℕ → ℤ) (hrange : ∀ m < nIn + prog.length, InRange W (lwexec x nIn prog m)) :
    WF (nIn * W) (lwcirc W nIn prog) ∧
      (∀ m < nIn + prog.length,
        Holds (run (inBits W nIn x) (nIn * W) (lwcirc W nIn prog)) (lwout W nIn prog m) W
          (lwexec x nIn prog m) ∧
        Below (nIn * W + (lwcirc W nIn prog).length) (lwout W nIn prog m)) ∧
      (lwcirc W nIn prog).length ≤ 2 + progCost W prog := by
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
  obtain ⟨hwf2, hspec, hlen⟩ := lcomp_spec hW prog w₂ (nIn * W + 2) (inWords W) nIn x hwf
    (by omega) (by omega) hz0 hz1 hR hrange
  have hsplit : lwcirc W nIn prog = [Gt.const 0, Gt.const 1] ++
      (lcomp W (nIn * W) (nIn * W + 1) (nIn * W + 2) (inWords W) nIn prog).1 := rfl
  have hrun : run w₀ (nIn * W) (lwcirc W nIn prog) =
      run w₂ (nIn * W + 2) (lcomp W (nIn * W) (nIn * W + 1) (nIn * W + 2) (inWords W) nIn
        prog).1 := by
    rw [hsplit, run_append, ← hw₂]; rfl
  refine ⟨?_, fun m hm => ⟨?_, ?_⟩, ?_⟩
  · rw [hsplit]
    refine WF_append (fun j hj => ?_) hwf2
    match j, hj with
    | 0, _ => trivial
    | 1, _ => trivial
  · rw [hrun, lwout]; exact (hspec m hm).1
  · rw [lwout, hsplit, List.length_append]
    have := (hspec m hm).2
    simpa [Nat.add_assoc] using this
  · rw [hsplit, List.length_append]; simp only [List.length_cons, List.length_nil]; omega

/-! ### Gate counts without range conditions -/

/-- **One instruction**: at most `ins.cost W` gates and a result word of `W` wires, whatever the
register values. -/
theorem lcompIns_len {W z0 z1 k : ℕ} {R : ℕ → List ℕ} (hR : ∀ i, (R i).length = W)
    (ins : LIns) :
    (lcompIns W z0 z1 k R ins).1.length ≤ ins.cost W ∧
      (lcompIns W z0 z1 k R ins).2.length = W := by
  cases ins with
  | w ins =>
    cases ins with
    | cst c => exact ⟨by simp [lcompIns, compIns, natG_length, LIns.cost, wcost], by
        simp [lcompIns, compIns]⟩
    | add i j =>
      have hl : (R i).length = (R j).length := by rw [hR i, hR j]
      refine ⟨?_, ?_⟩
      · simp only [lcompIns, compIns, LIns.cost, wcost]; rw [addW_length _ _ _ _ hl, hR i]
      · simp only [lcompIns, compIns]; rw [addSum_length _ _ _ _ hl, hR i]
    | sub i j =>
      have hl : (R i).length = (R j).length := by rw [hR i, hR j]
      refine ⟨?_, ?_⟩
      · simp only [lcompIns, compIns, LIns.cost, wcost]; rw [subG_length _ _ _ _ hl, hR j]
      · simp only [lcompIns, compIns, subOut]; rw [addSum_length _ _ _ _ (by simp [hl]), hR i]
    | mul i j => exact mulG_len (hR i) (hR j)
    | sar i c =>
      refine ⟨?_, ?_⟩
      · simp [lcompIns, compIns, LIns.cost, wcost]
      · simp only [lcompIns, compIns]; rw [sarW_length, hR i]
  | sel c i j =>
    have hl : (R i).length = (R j).length := by rw [hR i, hR j]
    refine ⟨?_, ?_⟩
    · simp only [lcompIns, LIns.cost]; rw [selG_length _ _ _ _ hl, hR i]
    · simp only [lcompIns]; rw [selO_length _ _ _ hl, hR i]
  | shl i s =>
    refine ⟨by simp [lcompIns, LIns.cost], ?_⟩
    simp only [lcompIns, List.length_take, List.length_append, List.length_replicate, hR i]
    omega

/-- **The compiler emits at most `progCost W prog` gates**, whatever the register values. -/
theorem lcomp_len {W z0 z1 : ℕ} : ∀ (prog : List LIns) (k : ℕ) (R : ℕ → List ℕ) (n : ℕ),
    (∀ i, (R i).length = W) → (lcomp W z0 z1 k R n prog).1.length ≤ progCost W prog
  | [], k, R, n, _ => by simp [lcomp, progCost]
  | ins :: is, k, R, n, hR => by
    obtain ⟨h1, h2⟩ := lcompIns_len (z0 := z0) (z1 := z1) (k := k) hR ins
    have hR' : ∀ i, (Function.update R n (lcompIns W z0 z1 k R ins).2 i).length = W := by
      intro i
      by_cases hi : i = n
      · subst hi; rw [Function.update_self, h2]
      · rw [Function.update_of_ne hi, hR i]
    have ih := lcomp_len (z0 := z0) (z1 := z1) is (k + (lcompIns W z0 z1 k R ins).1.length)
      (Function.update R n (lcompIns W z0 z1 k R ins).2) (n + 1) hR'
    simp only [lcomp, List.length_append, progCost_cons]
    omega

/-- **The gates of a word program with selections**, whatever its inputs. -/
theorem length_lwcirc_le (W nIn : ℕ) (prog : List LIns) :
    (lwcirc W nIn prog).length ≤ 2 + progCost W prog := by
  have h := lcomp_len (W := W) (z0 := nIn * W) (z1 := nIn * W + 1) prog (nIn * W + 2)
    (inWords W) nIn (fun i => by simp [inWords])
  simp only [lwcirc, List.length_cons]
  omega

/-! ### The gates of an expression -/

/-- **The gates of the instructions of an expression** on `W`-bit words. -/
def wcostE (W : ℕ) : WExp → ℕ
  | .var _ => 0
  | .cst _ => W
  | .add a b => wcostE W a + wcostE W b + 5 * W
  | .sub a b => wcostE W a + wcostE W b + 6 * W
  | .mul a b => wcostE W a + wcostE W b + 6 * W ^ 2
  | .sar a _ => wcostE W a

theorem comp_wcost (W : ℕ) (env : ℕ → ℕ) : ∀ (e : WExp) (n : ℕ),
    (((e.comp env n).1).map (wcost W)).sum = wcostE W e
  | .var _, _ => rfl
  | .cst _, _ => by simp [WExp.comp, wcost, wcostE]
  | .add a b, n => by
    simp only [WExp.comp, List.map_append, List.sum_append, comp_wcost W env a,
      comp_wcost W env b, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, wcost, wcostE]
    ring
  | .sub a b, n => by
    simp only [WExp.comp, List.map_append, List.sum_append, comp_wcost W env a,
      comp_wcost W env b, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, wcost, wcostE]
    ring
  | .mul a b, n => by
    simp only [WExp.comp, List.map_append, List.sum_append, comp_wcost W env a,
      comp_wcost W env b, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, wcost, wcostE]
    ring
  | .sar a c, n => by
    simp only [WExp.comp, List.map_append, List.sum_append, comp_wcost W env a, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, wcost, wcostE]
    ring

theorem progCost_map_w (W : ℕ) (prog : List WIns) :
    progCost W (prog.map LIns.w) = (prog.map (wcost W)).sum := by
  simp [progCost, LIns.cost, Function.comp_def]

/-! ### Let-programs with selections -/

/-- An entry of a let-program with selections: an expression, or a selection of earlier
variables (`v_i` if `v_c` is odd, `v_j` otherwise). -/
inductive LE where
  | e : WExp → LE
  | sel : ℕ → ℕ → ℕ → LE
  | shl : ℕ → ℕ → LE

namespace LE

/-- The value of an entry. -/
def eval (v : ℕ → ℤ) : LE → ℤ
  | e x => x.eval v
  | sel c i j => if v c % 2 = 1 then v i else v j
  | shl i s => v i * 2 ^ s

/-- The number of instructions of an entry. -/
def size : LE → ℕ
  | e x => x.size
  | sel _ _ _ => 1
  | shl _ _ => 1

/-- **The gates of an entry** on `W`-bit words. -/
def cost (W : ℕ) : LE → ℕ
  | e x => wcostE W x
  | sel _ _ _ => 3 * W
  | shl _ _ => 0

/-- The variables used are below `t`. -/
def VarsLt (t : ℕ) : LE → Prop
  | e x => x.VarsLt t
  | sel c i j => c < t ∧ i < t ∧ j < t
  | shl i _ => i < t

/-- The values computed lie in the range of `W`-bit two's complement. -/
def AllIn (W : ℕ) (v : ℕ → ℤ) : LE → Prop
  | e x => x.AllIn W v
  | sel c i j => InRange W (if v c % 2 = 1 then v i else v j)
  | shl i s => InRange W (v i * 2 ^ s)

theorem eval_congr {t : ℕ} {x : LE} (h : x.VarsLt t) {v v' : ℕ → ℤ}
    (hv : ∀ u < t, v u = v' u) : x.eval v = x.eval v' := by
  cases x with
  | e x => exact WExp.eval_congr h hv
  | sel c i j => simp only [eval]; rw [hv c h.1, hv i h.2.1, hv j h.2.2]
  | shl i s => simp only [eval]; rw [hv i h]

/-- The instructions of an entry and the register of its result. -/
def comp (env : ℕ → ℕ) : LE → ℕ → List LIns × ℕ
  | e x, n => ((x.comp env n).1.map LIns.w, (x.comp env n).2)
  | sel c i j, n => ([.sel (env c) (env i) (env j)], n)
  | shl i s, n => ([.shl (env i) s], n)

theorem comp_length (env : ℕ → ℕ) (x : LE) (n : ℕ) : (x.comp env n).1.length = x.size := by
  cases x with
  | e x => simp [comp, size, WExp.comp_length]
  | sel c i j => rfl
  | shl i s => rfl

theorem comp_cost (W : ℕ) (env : ℕ → ℕ) (x : LE) (n : ℕ) :
    progCost W (x.comp env n).1 = x.cost W := by
  cases x with
  | e x => rw [comp, progCost_map_w, comp_wcost]; rfl
  | sel c i j => simp [comp, progCost, LIns.cost, cost]
  | shl i s => simp [comp, progCost, LIns.cost, cost]

theorem comp_spec (env : ℕ → ℕ) {t : ℕ} (x : LE) (n : ℕ) (r v : ℕ → ℤ) (hx : x.VarsLt t)
    (henv : WExp.EnvOK env t n r v) :
    LWWF n (x.comp env n).1 ∧ (x.comp env n).2 < n + x.size ∧
      lwexec r n (x.comp env n).1 (x.comp env n).2 = x.eval v ∧
      (∀ W, x.AllIn W v → ∀ m, n ≤ m → m < n + x.size →
        InRange W (lwexec r n (x.comp env n).1 m)) := by
  cases x with
  | e x =>
    obtain ⟨h1, h2, h3, h4⟩ := WExp.comp_spec env x n r v hx henv
    refine ⟨LWWF_map_w h1, h2, ?_, ?_⟩
    · simp only [comp, eval]; rw [lwexec_map_w]; exact h3
    · intro W ha m hm hm'
      simp only [comp]; rw [lwexec_map_w]; exact h4 W ha m hm hm'
  | sel c i j =>
    obtain ⟨hc, hi, hj⟩ := hx
    obtain ⟨hec, hrc⟩ := henv c hc
    obtain ⟨hei, hri⟩ := henv i hi
    obtain ⟨hej, hrj⟩ := henv j hj
    refine ⟨fun q hq => ?_, by simp [comp, size], ?_, ?_⟩
    · simp only [comp, List.length_singleton, Nat.lt_one_iff] at hq
      subst hq
      simp only [comp, List.getElem_singleton, add_zero]
      exact ⟨hec, hei, hej⟩
    · simp only [comp, eval, lwexec_single, Function.update_self, LIns.val]
      rw [hrc, hri, hrj]
    · intro W ha' m hm hm'
      simp only [size] at hm'
      have : m = n := by omega
      subst this
      simp only [comp, lwexec_single, Function.update_self, LIns.val]
      rw [hrc, hri, hrj]; exact ha'
  | shl i s =>
    have hi : i < t := hx
    obtain ⟨hei, hri⟩ := henv i hi
    refine ⟨fun q hq => ?_, by simp [comp, size], ?_, ?_⟩
    · simp only [comp, List.length_singleton, Nat.lt_one_iff] at hq
      subst hq
      simp only [comp, List.getElem_singleton, add_zero]
      exact hei
    · simp only [comp, eval, lwexec_single, Function.update_self, LIns.val]
      rw [hri]
    · intro W ha' m hm hm'
      simp only [size] at hm'
      have : m = n := by omega
      subst this
      simp only [comp, lwexec_single, Function.update_self, LIns.val]
      rw [hri]; exact ha'

end LE

/-- **The semantics of a let-program with selections**: entry `j` defines variable `t + j`. -/
def lletsEval : List LE → (ℕ → ℤ) → ℕ → ℕ → ℤ
  | [], v, _ => v
  | x :: xs, v, t => lletsEval xs (Function.update v t (x.eval v)) (t + 1)

/-- The compiled let-program and the final register of each variable. -/
def lletsComp : List LE → (ℕ → ℕ) → ℕ → ℕ → List LIns × (ℕ → ℕ)
  | [], env, _, _ => ([], env)
  | x :: xs, env, t, n =>
    ((x.comp env n).1 ++ (lletsComp xs (Function.update env t (x.comp env n).2) (t + 1)
        (n + (x.comp env n).1.length)).1,
      (lletsComp xs (Function.update env t (x.comp env n).2) (t + 1)
        (n + (x.comp env n).1.length)).2)

/-- Entry `j` uses only the variables below `t + j`. -/
def LLetsOK (xs : List LE) (t : ℕ) : Prop :=
  ∀ (j : ℕ) (hj : j < xs.length), (xs[j]).VarsLt (t + j)

theorem lletsOK_nil (t : ℕ) : LLetsOK [] t := fun j hj => absurd hj (by simp)

theorem lletsOK_cons {x : LE} {xs : List LE} {t : ℕ} (h1 : x.VarsLt t)
    (h2 : LLetsOK xs (t + 1)) : LLetsOK (x :: xs) t := by
  intro j hj
  cases j with
  | zero => simpa using h1
  | succ j =>
    have := h2 j (by simpa using hj)
    simpa [Nat.add_assoc, Nat.add_comm 1 j] using this

/-- The total size of a let-program. -/
def lletsSize (xs : List LE) : ℕ := (xs.map LE.size).sum

/-- **The gates charged to a let-program** on `W`-bit words. -/
def lletsCost (W : ℕ) (xs : List LE) : ℕ := (xs.map (LE.cost W)).sum

/-- Every value computed by the let-program lies in the range of `W`-bit two's complement. -/
def LLetsIn (W : ℕ) : List LE → (ℕ → ℤ) → ℕ → Prop
  | [], _, _ => True
  | x :: xs, v, t => x.AllIn W v ∧ LLetsIn W xs (Function.update v t (x.eval v)) (t + 1)

theorem lletsEval_lt : ∀ (xs : List LE) (v : ℕ → ℤ) (t : ℕ) {u : ℕ}, u < t →
    lletsEval xs v t u = v u
  | [], _, _, _, _ => rfl
  | x :: xs, v, t, u, hu => by
    rw [lletsEval, lletsEval_lt xs _ _ (by omega), Function.update_of_ne (by omega)]

theorem LLetsOK.cons {x : LE} {xs : List LE} {t : ℕ} (h : LLetsOK (x :: xs) t) :
    x.VarsLt t ∧ LLetsOK xs (t + 1) := by
  refine ⟨?_, fun j hj => ?_⟩
  · have := h 0 (by simp)
    simp only [List.getElem_cons_zero, add_zero] at this
    exact this
  have := h (j + 1) (by simp; omega)
  simpa [Nat.add_assoc, Nat.add_comm 1 j] using this

/-- **The compiled let-program is correct**, and charged its cost. -/
theorem lletsComp_spec : ∀ (xs : List LE) (env : ℕ → ℕ) (t n : ℕ) (r v : ℕ → ℤ),
    LLetsOK xs t → WExp.EnvOK env t n r v →
    LWWF n (lletsComp xs env t n).1 ∧ (lletsComp xs env t n).1.length = lletsSize xs ∧
      (∀ W, progCost W (lletsComp xs env t n).1 = lletsCost W xs) ∧
      (∀ u < t + xs.length, (lletsComp xs env t n).2 u < n + (lletsComp xs env t n).1.length ∧
        lwexec r n (lletsComp xs env t n).1 ((lletsComp xs env t n).2 u) = lletsEval xs v t u) ∧
      (∀ W, LLetsIn W xs v t → ∀ m, n ≤ m → m < n + (lletsComp xs env t n).1.length →
        InRange W (lwexec r n (lletsComp xs env t n).1 m))
  | [], env, t, n, r, v, _, henv => by
    refine ⟨fun j hj => by simp [lletsComp] at hj, by simp [lletsComp, lletsSize],
      fun W => by simp [lletsComp, lletsCost, progCost], fun u hu => ?_,
      fun W _ m hm hm' => by simp [lletsComp] at hm'; omega⟩
    simp only [List.length_nil, add_zero] at hu
    simp only [lletsComp, List.length_nil, add_zero, lwexec, lletsEval]
    exact henv u hu
  | x :: xs, env, t, n, r, v, hok, henv => by
    obtain ⟨hx, hxs⟩ := hok.cons
    obtain ⟨h1, h2, h3, h4⟩ := LE.comp_spec env x n r v hx henv
    have hl := LE.comp_length env x n
    set P := (x.comp env n).1 with hP
    set re := (x.comp env n).2 with hre
    have henv' : WExp.EnvOK (Function.update env t re) (t + 1) (n + P.length) (lwexec r n P)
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
        rw [lwexec_lt _ _ _ hlt]
        exact (henv u hu').2
    obtain ⟨g1, g2, gc, g3, g4⟩ := lletsComp_spec xs (Function.update env t re) (t + 1)
      (n + P.length) (lwexec r n P) (Function.update v t (x.eval v)) hxs henv'
    set Q := (lletsComp xs (Function.update env t re) (t + 1) (n + P.length)).1 with hQ
    have hwx : lwexec r n (P ++ Q) = lwexec (lwexec r n P) (n + P.length) Q :=
      lwexec_append _ _ _ _
    refine ⟨?_, ?_, fun W => ?_, fun u hu => ?_, ?_⟩
    · simp only [lletsComp, ← hP, ← hre, ← hQ]; exact LWWF_append h1 g1
    · simp only [lletsComp, ← hP, ← hre, ← hQ, List.length_append]
      rw [g2, hl]
      simp [lletsSize]
    · simp only [lletsComp, ← hP, ← hre, ← hQ]
      rw [progCost_append, gc W, hP, LE.comp_cost]
      simp [lletsCost]
    · simp only [lletsComp, ← hP, ← hre, ← hQ, List.length_append]
      obtain ⟨g3a, g3b⟩ := g3 u (by simp at hu; omega)
      refine ⟨by omega, ?_⟩
      rw [hwx, g3b]
      rfl
    · intro W hall m hm hm'
      obtain ⟨hA, hrest⟩ := hall
      simp only [lletsComp, ← hP, ← hre, ← hQ, List.length_append] at hm' ⊢
      rw [hwx]
      by_cases hmP : m < n + P.length
      · rw [lwexec_lt _ _ _ hmP]; exact h4 W hA m hm (by omega)
      · exact g4 W hrest m (by omega) (by omega)

/-- The compiled program of a let-program with `nIn` inputs. -/
def lletsProg (nIn : ℕ) (xs : List LE) : List LIns := (lletsComp xs id nIn nIn).1

/-- The register of each variable. -/
def lletsReg (nIn : ℕ) (xs : List LE) (u : ℕ) : ℕ := (lletsComp xs id nIn nIn).2 u

/-- **The circuit of a let-program with selections is correct.** For inputs in range and a
let-program whose values all lie in the range of `W`-bit two's complement, every variable's word
holds its value after running the circuit, and lies among its wires. At most
`2 + lletsCost W xs` gates. -/
theorem lletCirc_spec {W nIn : ℕ} (hW : 1 ≤ W) {xs : List LE} (hok : LLetsOK xs nIn)
    (x : ℕ → ℤ) (hin : ∀ i < nIn, InRange W (x i)) (hlets : LLetsIn W xs x nIn) :
    WF (nIn * W) (lwcirc W nIn (lletsProg nIn xs)) ∧
      (∀ u < nIn + xs.length,
        Holds (run (inBits W nIn x) (nIn * W) (lwcirc W nIn (lletsProg nIn xs)))
          (lwout W nIn (lletsProg nIn xs) (lletsReg nIn xs u)) W (lletsEval xs x nIn u) ∧
        Below (nIn * W + (lwcirc W nIn (lletsProg nIn xs)).length)
          (lwout W nIn (lletsProg nIn xs) (lletsReg nIn xs u))) ∧
      (lwcirc W nIn (lletsProg nIn xs)).length ≤ 2 + lletsCost W xs := by
  have henv : WExp.EnvOK id nIn nIn x x := fun u hu => ⟨hu, rfl⟩
  obtain ⟨h1, h2, hc, h3, h4⟩ := lletsComp_spec xs id nIn nIn x x hok henv
  have hrange : ∀ m < nIn + (lletsProg nIn xs).length,
      InRange W (lwexec x nIn (lletsProg nIn xs) m) := by
    intro m hm
    by_cases hmn : m < nIn
    · rw [lwexec_lt _ _ _ hmn]; exact hin m hmn
    · exact h4 W hlets m (by omega) hm
  obtain ⟨g1, g2, g3⟩ := lwcirc_spec hW h1 x hrange
  refine ⟨g1, fun u hu => ?_, ?_⟩
  · obtain ⟨hu1, hu2⟩ := h3 u hu
    rw [← hu2]
    exact g2 _ hu1
  · exact g3.trans (le_of_eq (by rw [← hc W]))

/-- The compiled let-program is charged its cost. -/
theorem lletsComp_cost (W : ℕ) : ∀ (xs : List LE) (env : ℕ → ℕ) (t n : ℕ),
    progCost W (lletsComp xs env t n).1 = lletsCost W xs
  | [], env, t, n => by simp [lletsComp, lletsCost, progCost]
  | x :: xs, env, t, n => by
    simp only [lletsComp]
    rw [progCost_append, LE.comp_cost, lletsComp_cost W xs]
    simp [lletsCost]

/-- **The gates of the circuit of a let-program with selections**, whatever its inputs. -/
theorem length_lletsCirc_le (W n : ℕ) (xs : List LE) :
    (lwcirc W n (lletsProg n xs)).length ≤ 2 + lletsCost W xs := by
  have h := length_lwcirc_le W n (lletsProg n xs)
  rwa [lletsProg, lletsComp_cost] at h

theorem LE.allIn_congr {W t : ℕ} {x : LE} (h : x.VarsLt t) {v v' : ℕ → ℤ}
    (hv : ∀ u < t, v u = v' u) (ha : x.AllIn W v) : x.AllIn W v' := by
  cases x with
  | e x => exact WExp.allIn_congr h hv ha
  | sel c i j =>
    simp only [LE.AllIn] at ha ⊢
    rw [← hv c h.1, ← hv i h.2.1, ← hv j h.2.2]; exact ha
  | shl i s =>
    simp only [LE.AllIn] at ha ⊢
    rw [← hv i h]; exact ha

theorem lletsEval_cons (x : LE) (xs : List LE) (v : ℕ → ℤ) (t : ℕ) :
    lletsEval (x :: xs) v t t = x.eval v := by
  rw [lletsEval, lletsEval_lt _ _ _ (by omega), Function.update_self]

/-- **Every variable holds the value of its entry on the final values.** -/
theorem lletsEval_fix : ∀ (xs : List LE) (v : ℕ → ℤ) (t : ℕ), LLetsOK xs t →
    ∀ (j : ℕ) (hj : j < xs.length), lletsEval xs v t (t + j) = (xs[j]).eval (lletsEval xs v t)
  | [], _, _, _, j, hj => absurd hj (by simp)
  | x :: xs, v, t, hok, j, hj => by
    obtain ⟨hx, hxs⟩ := hok.cons
    cases j with
    | zero =>
      simp only [add_zero, List.getElem_cons_zero]
      rw [lletsEval_cons]
      exact LE.eval_congr hx fun u hu => (lletsEval_lt _ _ _ hu).symm
    | succ j =>
      simp only [List.getElem_cons_succ]
      have hj' : j < xs.length := by simp at hj; omega
      have := lletsEval_fix xs (Function.update v t (x.eval v)) (t + 1) hxs j hj'
      rw [show t + (j + 1) = t + 1 + j by omega, lletsEval, this]

/-- **The range condition on the final values.** -/
theorem LLetsIn_of_fix (W : ℕ) : ∀ (xs : List LE) (v : ℕ → ℤ) (t : ℕ), LLetsOK xs t →
    (∀ (j : ℕ) (hj : j < xs.length), (xs[j]).AllIn W (lletsEval xs v t)) → LLetsIn W xs v t
  | [], _, _, _, _ => trivial
  | x :: xs, v, t, hok, h => by
    obtain ⟨hx, hxs⟩ := hok.cons
    refine ⟨?_, LLetsIn_of_fix W xs _ (t + 1) hxs fun j hj => ?_⟩
    · have h0 := h 0 (by simp)
      simp only [List.getElem_cons_zero] at h0
      exact LE.allIn_congr hx (fun u hu => lletsEval_lt _ _ _ hu) h0
    · have := h (j + 1) (by simp; omega)
      simp only [List.getElem_cons_succ] at this
      exact this

/-- **The values of a let-program are in range.** -/
theorem lletsEval_inRange {Wd nIn : ℕ} {xs : List LE} (hok : LLetsOK xs nIn) {x : ℕ → ℤ}
    (hlets : LLetsIn Wd xs x nIn) (hin : ∀ i < nIn, InRange Wd (x i)) :
    ∀ u < nIn + xs.length, InRange Wd (lletsEval xs x nIn u) := by
  have henv : WExp.EnvOK id nIn nIn x x := fun u hu => ⟨hu, rfl⟩
  obtain ⟨_, _, _, h3, h4⟩ := lletsComp_spec xs id nIn nIn x x hok henv
  intro u hu
  obtain ⟨hu1, hu2⟩ := h3 u hu
  rw [← hu2]
  by_cases hm : (lletsComp xs id nIn nIn).2 u < nIn
  · rw [lwexec_lt _ _ _ hm]; exact hin _ hm
  · exact h4 Wd hlets _ (by omega) hu1

/-! ### Fixed points -/

/-- The values `F` satisfy the defining equations of `xs` from position `t`. -/
def LIsFix (xs : List LE) (F : ℕ → ℤ) (t : ℕ) : Prop :=
  ∀ (j : ℕ) (hj : j < xs.length), F (t + j) = (xs[j]).eval F

/-- **A fixed point is reproduced by the let-program.** -/
theorem lletsEval_eq_self : ∀ (xs : List LE) (F : ℕ → ℤ) (t : ℕ), LIsFix xs F t →
    lletsEval xs F t = F
  | [], _, _, _ => rfl
  | x :: xs, F, t, h => by
    have h0 : F t = x.eval F := by
      have := h 0 (by simp)
      simpa only [List.getElem_cons_zero, Nat.add_zero] using this
    rw [lletsEval, show Function.update F t (x.eval F) = F by rw [← h0, Function.update_eq_self]]
    exact lletsEval_eq_self xs F (t + 1) fun j hj => by
      have := h (j + 1) (by simp; omega)
      simpa [Nat.add_assoc, Nat.add_comm 1 j] using this

/-- The ranges along the evaluation of a fixed point. -/
theorem lletsIn_of_fix : ∀ (xs : List LE) (F : ℕ → ℤ) (t W : ℕ), LIsFix xs F t →
    (∀ (j : ℕ) (hj : j < xs.length), (xs[j]).AllIn W F) → LLetsIn W xs F t
  | [], _, _, _, _, _ => trivial
  | x :: xs, F, t, W, h, hall => by
    have h0 : F t = x.eval F := by
      have := h 0 (by simp)
      simpa only [List.getElem_cons_zero, Nat.add_zero] using this
    have hF : Function.update F t (x.eval F) = F := by rw [← h0, Function.update_eq_self]
    refine ⟨by have := hall 0 (by simp); rwa [List.getElem_cons_zero] at this, ?_⟩
    rw [hF]
    exact lletsIn_of_fix xs F (t + 1) W (fun j hj => by
      have := h (j + 1) (by simp; omega)
      simpa [Nat.add_assoc, Nat.add_comm 1 j] using this)
      (fun j hj => by
        have := hall (j + 1) (by simp; omega); rwa [List.getElem_cons_succ] at this)

end LX

end Refined

end LinearQuerySynthesis

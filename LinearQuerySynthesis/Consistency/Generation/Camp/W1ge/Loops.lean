import LinearQuerySynthesis.Consistency.Generation.Camp.W1z.Atoms
import LinearQuerySynthesis.Consistency.Generation.Camp.W1gd.Final

set_option autoImplicit false

/-!
* `RegsAt s c L`: the registers `c, c + 1, …` hold the list `L`; its append, cons and frame rules, so that
 `AtomsAt` of a block is assembled from its pieces;
* **`evP_step`**, **`evPL_step`**: the evaluators (`evP_spec`, `evPL_spec`) with the frame stated below the
 scratch base;
* **`repI_spec`**: a counted loop with an invariant indexed by the iteration;
* **`loopX_spec`**: the schedule rounds `loopS` for any number of rounds (`loopX_spec`, same proof);
* **`pwXr`**, **`pwXr_spec`**: `x:= itS n u` (`1`, `n` doublings, `u` rounds), relocatable, with explicit time.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W1ge

open Exec Gen W1jB

/-! ### Registers holding a list -/

/-- The registers `c, c + 1, …` hold the list `L`. -/
def RegsAt (s : St) (c : ℕ) (L : List ℕ) : Prop := ∀ i < L.length, s.reg (c + i) = ((L.getD i 0 : ℕ) : ℤ)

theorem atomsAt_iff {s : St} {c : ℕ} {L : List ℕ} {zr Z : ℕ} :
    W1ga.AtomsAt s c L zr Z ↔ RegsAt s c L ∧ s.reg zr = (Z : ℤ) := Iff.rfl

theorem regsAt_nil (s : St) (c : ℕ) : RegsAt s c [] := fun i hi => by simp at hi

theorem regsAt_append {s : St} {c : ℕ} {L₁ L₂ : List ℕ} :
    RegsAt s c (L₁ ++ L₂) ↔ RegsAt s c L₁ ∧ RegsAt s (c + L₁.length) L₂ := by
  constructor
  · intro h
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · have := h i (by simp; omega)
      rwa [List.getD_append _ _ _ _ hi] at this
    · have := h (L₁.length + i) (by simp; omega)
      rw [List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left] at this
      rw [← this]; congr 1; omega
  · rintro ⟨h1, h2⟩ i hi
    rcases Nat.lt_or_ge i L₁.length with h | h
    · rw [List.getD_append _ _ _ _ h]; exact h1 i h
    · rw [List.getD_append_right _ _ _ _ h]
      have := h2 (i - L₁.length) (by simp at hi; omega)
      rw [← this]; congr 1; omega

theorem regsAt_cons {s : St} {c x : ℕ} {L : List ℕ} :
    RegsAt s c (x :: L) ↔ s.reg c = (x : ℤ) ∧ RegsAt s (c + 1) L := by
  constructor
  · intro h
    refine ⟨by simpa using h 0 (by simp), fun i hi => ?_⟩
    have := h (i + 1) (by simp; omega)
    rw [show c + 1 + i = c + (i + 1) by omega, this]; rfl
  · rintro ⟨h1, h2⟩ i hi
    rcases i with _ | i
    · simpa using h1
    · have := h2 i (by simp at hi; omega)
      rw [show c + (i + 1) = c + 1 + i by omega, this]; rfl

theorem regsAt_single {s : St} {c x : ℕ} : RegsAt s c [x] ↔ s.reg c = (x : ℤ) := by
  rw [regsAt_cons]; exact ⟨fun h => h.1, fun h => ⟨h, regsAt_nil _ _⟩⟩

theorem regsAt_frame {s s' : St} {c : ℕ} {L : List ℕ} (h : RegsAt s c L)
    (hk : ∀ i < L.length, s'.reg (c + i) = s.reg (c + i)) : RegsAt s' c L :=
  fun i hi => (hk i hi).trans (h i hi)

theorem regsAt_frame_lt {s s' : St} {c : ℕ} {L : List ℕ} (h : RegsAt s c L)
    (hk : ∀ j, c ≤ j → j < c + L.length → s'.reg j = s.reg j) : RegsAt s' c L :=
  regsAt_frame h fun i hi => hk (c + i) (by omega) (by omega)

/-! ### Evaluation steps -/

/--  **One evaluation** (`evP_spec`) with the frame below the scratch base. -/
theorem evP_step {c k zr w d : ℕ} {e : AE} {as : List ℕ} {Z Zi : ℕ} {s : St}
    (hk : as.length = k) (hcw : c + k ≤ w) (hzw : zr < w) (hZ : 2 ≤ Z) (hL : e.Lt as Z) (hd : d < w)
    (hw : w + W1ga.scr e < 2 ^ Zi) (hs : W1ga.AtomsAt s c as zr Z) :
    ((W1ga.evP c k zr w d e).run s).val.reg d = ((e.eval as : ℕ) : ℤ) ∧
    (∀ j, j ≠ d → j < w → ((W1ga.evP c k zr w d e).run s).val.reg j = s.reg j) ∧
    ((W1ga.evP c k zr w d e).run s).val.arr = s.arr ∧ ((W1ga.evP c k zr w d e).run s).val.out = s.out ∧
    ((W1ga.evP c k zr w d e).run s).cost ≤ 8 * (e.ops + 1) * AE.opC Z * cB Zi := by
  obtain ⟨⟨v1, v2, v3, v4⟩, vc⟩ := W1ga.evP_spec c k zr w d e as Z Zi hk hcw hzw hZ hL (by omega) hw s hs
  exact ⟨v1, fun j hj hjw => v2 j hj (Or.inl hjw), v3, v4, vc⟩

/--  **A list of evaluations** (`evPL_spec`) into `d, d + 1, …`, with the frame below the scratch base. -/
theorem evPL_step {c k zr w d : ℕ} {es : List AE} {as : List ℕ} {Z Zi : ℕ} {s : St}
    (hk : as.length = k) (hcw : c + k ≤ w) (hzw : zr < w) (hZ : 2 ≤ Z) (hdw : d + es.length ≤ w)
    (hdc : d + es.length ≤ c ∨ c + k ≤ d) (hzd : zr < d ∨ d + es.length ≤ zr) (hL : ∀ e ∈ es, e.Lt as Z)
    (hw : w + W1ga.scrL es < 2 ^ Zi) (hs : W1ga.AtomsAt s c as zr Z) :
    RegsAt ((W1ga.evPL c k zr w d es).run s).val d (es.map (AE.eval as)) ∧
    (∀ j, (j < d ∨ d + es.length ≤ j) → j < w → ((W1ga.evPL c k zr w d es).run s).val.reg j = s.reg j) ∧
    ((W1ga.evPL c k zr w d es).run s).val.arr = s.arr ∧ ((W1ga.evPL c k zr w d es).run s).val.out = s.out ∧
    ((W1ga.evPL c k zr w d es).run s).cost ≤ 8 * (AE.opsL es + es.length) * AE.opC Z * cB Zi := by
  obtain ⟨⟨v1, v2, v3, v4⟩, vc⟩ :=
    W1ga.evPL_spec c k zr w as Z Zi hk hcw hzw hZ es d hdw hdc hzd hL hw s hs
  exact ⟨fun j hj => v1 j (by simpa using hj), fun j hj hjw => v2 j hj (Or.inl hjw), v3, v4, vc⟩

/-! ### A loop with an indexed invariant -/

/-- **A counted loop**: `len` iterations (count in register `cnt`), the invariant `I k` before iteration `k`. -/
theorem repI_spec (cnt : ℕ) (body : Prog) (len Zi c : ℕ) (I : ℕ → St → Prop)
    (hcnt : cnt < 2 ^ Zi) (hlen : len < 2 ^ Zi) (hZ : 1 ≤ Zi)
    (hbody : ∀ k < len, Triple (I k) body (fun _ s' => I (k + 1) s') c) :
    Triple (fun s => I 0 s ∧ s.reg cnt = len) (.rep (.reg cnt) body) (fun _ s' => I len s')
      (2 * Zi + 2 + len * (cB Zi + c)) := by
  intro s ⟨h0, hc⟩
  let Inv : ℕ → St → Prop := fun m t => m ≤ len ∧ I (len - m) t
  have hstep : ∀ m t, Inv (m + 1) t → Inv m (body.run t).val ∧ (body.run t).cost ≤ c := by
    intro m t ⟨hm, ht⟩
    obtain ⟨h1, h2⟩ := hbody (len - (m + 1)) (by omega) t ht
    refine ⟨⟨by omega, ?_⟩, h2⟩
    rw [show len - m = len - (m + 1) + 1 by omega]; exact h1
  have hit := iter_rule body.run (cN len 1) c Inv hstep len s ⟨le_rfl, by rw [Nat.sub_self]; exact h0⟩
  have hcnt' : (Arg.val s (.reg cnt)).toNat = len := by show (s.reg cnt).toNat = len; rw [hc]; simp
  obtain ⟨⟨_, hI⟩, hcost⟩ := hit
  refine ⟨?_, ?_⟩
  · show I len ((Prog.rep (.reg cnt) body).run s).val
    rw [run_rep_val, hcnt']; rw [Nat.sub_zero] at hI; exact hI
  · rw [run_rep_cost, hcnt']
    have e1 : (Arg.reg cnt).cost s ≤ Zi + Zi + 1 := by
      show acc cnt (s.reg cnt) ≤ _; rw [hc]; exact acc_le hcnt (by simpa using hlen)
    have e2 : cN len 1 ≤ cB Zi := cN_le_cB hlen (Nat.one_lt_two_pow_iff.2 (by omega))
    have e3 : len * (cN len 1 + c) ≤ len * (cB Zi + c) := Nat.mul_le_mul_left _ (by omega)
    omega



/-! ### `x := itS n u`, relocatable -/

/--
 `x:= 1`, `n` doublings (count in register `0`), `C:= 0`, `u` rounds of the schedule (count in register
`u`, scratch `C, T, Q`); the constants by the evaluator with no atoms (width register `zr`, scratch `w`).
-/
def pwXr (c w zr x u C T Q : ℕ) : Prog :=
  .seq (W1ga.evP c 0 zr w x (.lit 1)) (.seq (W1jB.dblS x)
    (.seq (W1ga.evP c 0 zr w C (.lit 0)) (W1jB.loopS x C T Q u)))

/-- The time of `pwXr`. -/
def pwXc (n Bv Z Zi D : ℕ) : ℕ :=
  2 * (8 * AE.opC Z * cB Zi) + ((Zi + D + 2) + n * (cB D + 3 * (Zi + D + 1) + cB D)) +
    ((Zi + D + 2) + Bv * (6 * cB D + 15 * (Zi + D + 1)))

theorem lit_lt {k Z : ℕ} (hZ : 2 ≤ Z) (hk : k < 4) : (AE.lit k).Lt [] Z := by
  show k < 2 ^ Z
  have : 4 ≤ 2 ^ Z := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hZ)
  omega

/-- **`x := itS n u`**: values, frame (registers below `w` other than `x, C, T, Q`), time `pwXc`. -/
theorem pwXr_spec (n c w zr x u C T Q Zi D Z Bv : ℕ) (s : St)
    (hx0 : x ≠ 0) (hxC : x ≠ C) (hxT : x ≠ T) (hxQ : x ≠ Q) (hCT : C ≠ T) (hCQ : C ≠ Q) (hTQ : T ≠ Q)
    (hxu : x ≠ u) (hCu : C ≠ u) (hzx : zr ≠ x)
    (hxw : x < w) (hCw : C < w) (hTw : T < w) (hQw : Q < w) (huw : u < w) (hzw : zr < w) (hcw : c ≤ w)
    (hW : w + 8 < 2 ^ Zi) (hZ : 2 ≤ Z) (hnD : 2 ^ (n + 1) < 2 ^ D) (hn : n < 2 ^ D) (hBD : Bv + 1 < 2 ^ D)
    (h256 : 256 < 2 ^ D) (hz : s.reg zr = (Z : ℤ)) (h0 : s.reg 0 = n) (hu : s.reg u = Bv) :
    ((pwXr c w zr x u C T Q).run s).val.reg x = (W1jB.itS n Bv : ℤ) ∧
    (∀ r, r ≠ x → r ≠ C → r ≠ T → r ≠ Q → r < w → ((pwXr c w zr x u C T Q).run s).val.reg r = s.reg r) ∧
    ((pwXr c w zr x u C T Q).run s).val.arr = s.arr ∧ ((pwXr c w zr x u C T Q).run s).val.out = s.out ∧
    ((pwXr c w zr x u C T Q).run s).cost ≤ pwXc n Bv Z Zi D := by
  have hscr : W1ga.scr (AE.lit 1) = 8 := rfl
  have hscr0 : W1ga.scr (AE.lit 0) = 8 := rfl
  obtain ⟨a1, a2, a3, a4, ac⟩ := evP_step (c := c) (k := 0) (zr := zr) (w := w) (d := x) (e := .lit 1)
    (as := []) (Z := Z) (Zi := Zi) rfl (by omega) hzw hZ (lit_lt hZ (by norm_num)) hxw (by rw [hscr]; omega)
    ⟨fun i hi => by simp at hi, hz⟩
  set s1 := ((W1ga.evP c 0 zr w x (.lit 1)).run s).val with hs1
  have r1n : s1.reg 0 = n := by rw [a2 0 (Ne.symm hx0) (by omega), h0]
  have r1x : s1.reg x = 1 := by rw [a1]; rfl
  obtain ⟨d1, d2, d3, d4, d5⟩ := W1jB.dblS_spec n x Zi D (by omega) (Nat.two_pow_pos _) hnD hn s1 r1n r1x
  set s2 := ((W1jB.dblS x).run s1).val with hs2
  have r2z : s2.reg zr = Z := by rw [d2 zr hzx, a2 zr hzx hzw, hz]
  obtain ⟨b1, b2, b3, b4, bc⟩ := evP_step (c := c) (k := 0) (zr := zr) (w := w) (d := C) (e := .lit 0)
    (as := []) (Z := Z) (Zi := Zi) (s := s2) rfl (by omega) hzw hZ (lit_lt hZ (by norm_num)) hCw
    (by rw [hscr0]; omega) ⟨fun i hi => by simp at hi, r2z⟩
  set s3 := ((W1ga.evP c 0 zr w C (.lit 0)).run s2).val with hs3
  have r3x : s3.reg x = ((2 ^ n : ℕ) : ℤ) := by rw [b2 x hxC hxw, d1]
  have r3C : s3.reg C = 0 := by rw [b1]; rfl
  have r3u : s3.reg u = Bv := by
    rw [b2 u (Ne.symm hCu) huw, d2 u (Ne.symm hxu), a2 u (Ne.symm hxu) huw, hu]
  have h2n : 2 ^ n < 2 ^ D := lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) (by omega)) hnD
  obtain ⟨l1, l2, l3, l4, l5⟩ := _root_.LinearQuerySynthesis.IBC.W1z.loopX_spec n x C T Q u Zi D Bv hxC hxT hxQ hCT hCQ hTQ (by omega) (by omega)
    (by omega) (by omega) (by omega) h2n hBD h256 s3 r3x r3C r3u
  have hval : ((pwXr c w zr x u C T Q).run s).val = ((W1jB.loopS x C T Q u).run s3).val := rfl
  have hcost : ((pwXr c w zr x u C T Q).run s).cost = ((W1ga.evP c 0 zr w x (.lit 1)).run s).cost +
      (((W1jB.dblS x).run s1).cost + (((W1ga.evP c 0 zr w C (.lit 0)).run s2).cost +
        ((W1jB.loopS x C T Q u).run s3).cost)) := rfl
  rw [hval, hcost]
  refine ⟨l1, fun r h1 h2 h3 h4 hr => ?_, ?_, ?_, ?_⟩
  · rw [l2 r h1 h2 h3 h4, b2 r h2 hr, d2 r h1, a2 r h1 hr]
  · rw [l3, b3, d3, a3]
  · rw [l4, b4, d4, a4]
  · have e1 : (AE.lit 1).ops = 0 := rfl
    have e0 : (AE.lit 0).ops = 0 := rfl
    rw [e1] at ac; rw [e0] at bc
    have e8 : 8 * (0 + 1) * AE.opC Z * cB Zi = 8 * AE.opC Z * cB Zi := by ring
    rw [e8] at ac bc
    unfold pwXc
    omega

end W1ge

end IBC

end LinearQuerySynthesis

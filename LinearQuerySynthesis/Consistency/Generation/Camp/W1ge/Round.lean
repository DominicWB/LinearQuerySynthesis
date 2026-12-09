import LinearQuerySynthesis.Consistency.Generation.Camp.W1ge.Exprs

set_option autoImplicit false

/-!
`rsP c zr w K`: `acc:= 0`, `jj:= 0`, then (count in register `K`) `tt:= tt jj`, `t:= nRd jj`,
`acc:= acc + t`, `jj:= jj + 1`, all by the evaluator over the block at `c` (width register `zr`).

**`rsP_spec`**: from the block `b25` at `c`, the count `cnt` in `K`, register `c + 25` ends at `oRd cnt` (the base of
round `cnt` of the decoder of level `i + 1`) and `c + 26` at `cnt`; the registers below the scratch base `w`
outside `c + 25 … c + 28`, the arrays and the tape are kept; time `rsC`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W1ge

open Exec Gen Gen.AE Gen.PrmC SLC Refined Refined.XC RandomSubcubic GenS Refined.Bin W1jB

/-- **The loop over the rounds.** -/
def rsP (c zr w K : ℕ) : Prog :=
  .seq (W1ga.evP c 0 zr w (c + 25) (.lit 0))
    (.seq (W1ga.evP c 0 zr w (c + 26) (.lit 0))
      (.rep (.reg K)
        (.seq (W1ga.evP c 27 zr w (c + 27) ttE)
          (.seq (W1ga.evP c 28 zr w (c + 28) nrdE)
            (.seq (W1ga.evP c 29 zr w (c + 25) addE)
              (W1ga.evP c 27 zr w (c + 26) incE))))))

/-- The operations of one round. -/
def opsR : ℕ := ttE.ops + nrdE.ops + addE.ops + incE.ops + 4

/-- The time of the loop over `cnt` rounds. -/
def rsC (cnt Z Zi : ℕ) : ℕ :=
  2 * (8 * AE.opC Z * cB Zi) + (2 * Zi + 2 + cnt * (cB Zi + 8 * opsR * AE.opC Z * cB Zi))

theorem oRd_succ (D : DecC.DPar) (j : ℕ) : D.oRd (j + 1) = D.oRd j + D.nRd j := rfl

/-- The bounds the loop needs, round by round. -/
def RsLt (n p y i j oc r1 r2 cnt Z : ℕ) : Prop :=
  ∀ jj < cnt,
    ttE.Lt (b25 n p y i j oc r1 r2 ++ [(PrmC.dP0 n p i).oRd jj, jj]) Z ∧
    nrdE.Lt (b25 n p y i j oc r1 r2 ++ [(PrmC.dP0 n p i).oRd jj, jj, (PrmC.dP0 n p i).tt jj]) Z ∧
    addE.Lt (b25 n p y i j oc r1 r2 ++ [(PrmC.dP0 n p i).oRd jj, jj, (PrmC.dP0 n p i).tt jj,
      (PrmC.dP0 n p i).nRd jj]) Z ∧
    incE.Lt (b25 n p y i j oc r1 r2 ++ [(PrmC.dP0 n p i).oRd (jj + 1), jj]) Z

theorem regsAt_b25_ext {s : St} {c : ℕ} {L : List ℕ} {xs : List ℕ} (h : RegsAt s c L) (hL : L.length = 25)
    (hx : RegsAt s (c + 25) xs) : RegsAt s c (L ++ xs) :=
  regsAt_append.2 ⟨h, by rw [hL]; exact hx⟩

/-- **The loop over the rounds meets its specification.** -/
theorem rsP_spec (n p y i j oc r1 r2 cnt c zr w K Z Zi : ℕ) (s : St)
    (hK1 : K < c + 25 ∨ c + 29 ≤ K) (hKw : K < w) (hcw : c + 29 ≤ w) (hz1 : zr < c + 25 ∨ c + 29 ≤ zr)
    (hzw : zr < w) (hW : w + 4 * opsR + 8 < 2 ^ Zi) (hZ : 2 ≤ Z) (hcZ : cnt < 2 ^ Zi) (hZi : 1 ≤ Zi)
    (hLt : RsLt n p y i j oc r1 r2 cnt Z)
    (hs : W1ga.AtomsAt s c (b25 n p y i j oc r1 r2) zr Z) (hKv : s.reg K = cnt) :
    ((rsP c zr w K).run s).val.reg (c + 25) = ((PrmC.dP0 n p i).oRd cnt : ℤ) ∧
    ((rsP c zr w K).run s).val.reg (c + 26) = (cnt : ℤ) ∧
    (∀ r, r < w → (r < c + 25 ∨ c + 29 ≤ r) → ((rsP c zr w K).run s).val.reg r = s.reg r) ∧
    ((rsP c zr w K).run s).val.arr = s.arr ∧ ((rsP c zr w K).run s).val.out = s.out ∧
    ((rsP c zr w K).run s).cost ≤ rsC cnt Z Zi := by
  obtain ⟨hR, hzv⟩ := hs
  have hsc : ∀ e : AE, e.ops ≤ opsR → w + W1ga.scr e < 2 ^ Zi := fun e he => by
    unfold W1ga.scr; omega
  have hops : ttE.ops + nrdE.ops + addE.ops + incE.ops + 4 = opsR := rfl
  -- the two initial moves
  obtain ⟨a1, a2, a3, a4, ac⟩ := evP_step (c := c) (k := 0) (zr := zr) (w := w) (d := c + 25) (e := .lit 0)
    (as := []) (Z := Z) (Zi := Zi) (s := s) rfl (by omega) hzw hZ (lit_lt hZ (by norm_num)) (by omega)
    (hsc _ (Nat.zero_le _)) ⟨fun i hi => by simp at hi, hzv⟩
  set s1 := ((W1ga.evP c 0 zr w (c + 25) (.lit 0)).run s).val with hs1
  have hz1' : s1.reg zr = Z := by rw [a2 zr (by omega) hzw, hzv]
  obtain ⟨b1, b2, b3, b4, bc⟩ := evP_step (c := c) (k := 0) (zr := zr) (w := w) (d := c + 26) (e := .lit 0)
    (as := []) (Z := Z) (Zi := Zi) (s := s1) rfl (by omega) hzw hZ (lit_lt hZ (by norm_num)) (by omega)
    (hsc _ (Nat.zero_le _)) ⟨fun i hi => by simp at hi, hz1'⟩
  set s2 := ((W1ga.evP c 0 zr w (c + 26) (.lit 0)).run s1).val with hs2
  have k2 : ∀ r, r < w → (r < c + 25 ∨ c + 29 ≤ r) → s2.reg r = s.reg r := fun r hr h =>
    by rw [b2 r (by omega) hr, a2 r (by omega) hr]
  -- the loop
  let body : Prog := .seq (W1ga.evP c 27 zr w (c + 27) ttE)
    (.seq (W1ga.evP c 28 zr w (c + 28) nrdE) (.seq (W1ga.evP c 29 zr w (c + 25) addE)
      (W1ga.evP c 27 zr w (c + 26) incE)))
  let I : ℕ → St → Prop := fun k t => t.reg (c + 25) = ((PrmC.dP0 n p i).oRd k : ℤ) ∧ t.reg (c + 26) = (k : ℤ) ∧
    (∀ r, r < w → (r < c + 25 ∨ c + 29 ≤ r) → t.reg r = s.reg r) ∧ t.arr = s.arr ∧ t.out = s.out
  have hI0 : I 0 s2 := ⟨by rw [b2 (c + 25) (by omega) (by omega), a1]; rfl, by rw [b1]; rfl, k2,
    by rw [b3, a3], by rw [b4, a4]⟩
  have hbody : ∀ k < cnt, Triple (I k) body (fun _ s' => I (k + 1) s') (8 * opsR * AE.opC Z * cB Zi) := by
    intro k hk t ⟨t1, t2, t3, t4, t5⟩
    obtain ⟨L1, L2, L3, L4⟩ := hLt k hk
    have hRt : RegsAt t c (b25 n p y i j oc r1 r2) :=
      regsAt_frame_lt hR fun r hr1 hr2 => t3 r (by rw [b25_length] at hr2; omega) (Or.inl (by
        rw [b25_length] at hr2; omega))
    have hzt : t.reg zr = Z := by rw [t3 zr hzw hz1, hzv]
    -- `tt := tt k`
    have hA1 : W1ga.AtomsAt t c (b25 n p y i j oc r1 r2 ++ [(PrmC.dP0 n p i).oRd k, k]) zr Z :=
      ⟨regsAt_b25_ext hRt (b25_length _ _ _ _ _ _ _ _) (regsAt_cons.2 ⟨t1, regsAt_single.2 (by rw [← t2])⟩),
        hzt⟩
    obtain ⟨e1, e2, e3, e4, ec⟩ := evP_step (c := c) (k := 27) (zr := zr) (w := w) (d := c + 27) (e := ttE)
      (Zi := Zi) (s := t) (by simp [b25_length]) (by omega) hzw hZ L1 (by omega) (hsc _ (by unfold opsR; omega)) hA1
    set t1' := ((W1ga.evP c 27 zr w (c + 27) ttE).run t).val with ht1'
    rw [ttE_val] at e1
    -- `t := nRd k`
    have hA2 : W1ga.AtomsAt t1' c (b25 n p y i j oc r1 r2 ++ [(PrmC.dP0 n p i).oRd k, k,
        (PrmC.dP0 n p i).tt k]) zr Z := by
      refine ⟨?_, by rw [e2 zr (by omega) hzw, hzt]⟩
      have h3 : RegsAt t1' c (b25 n p y i j oc r1 r2 ++ [(PrmC.dP0 n p i).oRd k, k]) :=
        regsAt_frame_lt hA1.1 fun r hr1 hr2 => e2 r (by simp [b25_length] at hr2; omega) (by
          simp [b25_length] at hr2; omega)
      have : b25 n p y i j oc r1 r2 ++ [(PrmC.dP0 n p i).oRd k, k, (PrmC.dP0 n p i).tt k] =
          (b25 n p y i j oc r1 r2 ++ [(PrmC.dP0 n p i).oRd k, k]) ++ [(PrmC.dP0 n p i).tt k] := by simp
      rw [this]
      exact regsAt_append.2 ⟨h3, regsAt_single.2 (by simpa [b25_length] using e1)⟩
    obtain ⟨f1, f2, f3, f4, fc⟩ := evP_step (c := c) (k := 28) (zr := zr) (w := w) (d := c + 28) (e := nrdE)
      (Zi := Zi) (s := t1') (by simp [b25_length]) (by omega) hzw hZ L2 (by omega)
      (hsc _ (by unfold opsR; omega)) hA2
    set t2' := ((W1ga.evP c 28 zr w (c + 28) nrdE).run t1').val with ht2'
    rw [nrdE_val] at f1
    -- `acc := acc + t`
    have hA3 : W1ga.AtomsAt t2' c (b25 n p y i j oc r1 r2 ++ [(PrmC.dP0 n p i).oRd k, k,
        (PrmC.dP0 n p i).tt k, (PrmC.dP0 n p i).nRd k]) zr Z := by
      refine ⟨?_, by rw [f2 zr (by omega) hzw, e2 zr (by omega) hzw, hzt]⟩
      have h3 : RegsAt t2' c (b25 n p y i j oc r1 r2 ++ [(PrmC.dP0 n p i).oRd k, k, (PrmC.dP0 n p i).tt k]) :=
        regsAt_frame_lt hA2.1 fun r hr1 hr2 => f2 r (by simp [b25_length] at hr2; omega) (by
          simp [b25_length] at hr2; omega)
      have : b25 n p y i j oc r1 r2 ++ [(PrmC.dP0 n p i).oRd k, k, (PrmC.dP0 n p i).tt k,
          (PrmC.dP0 n p i).nRd k] = (b25 n p y i j oc r1 r2 ++ [(PrmC.dP0 n p i).oRd k, k,
            (PrmC.dP0 n p i).tt k]) ++ [(PrmC.dP0 n p i).nRd k] := by simp
      rw [this]
      exact regsAt_append.2 ⟨h3, regsAt_single.2 (by simpa [b25_length] using f1)⟩
    obtain ⟨g1, g2, g3, g4, gc⟩ := evP_step (c := c) (k := 29) (zr := zr) (w := w) (d := c + 25) (e := addE)
      (Zi := Zi) (s := t2') (by simp [b25_length]) (by omega) hzw hZ L3 (by omega)
      (hsc _ (by unfold opsR; omega)) hA3
    set t3' := ((W1ga.evP c 29 zr w (c + 25) addE).run t2').val with ht3'
    have g1' : t3'.reg (c + 25) = ((PrmC.dP0 n p i).oRd (k + 1) : ℤ) := by
      rw [g1, oRd_succ]; rfl
    -- `jj := jj + 1`
    have hA4 : W1ga.AtomsAt t3' c (b25 n p y i j oc r1 r2 ++ [(PrmC.dP0 n p i).oRd (k + 1), k]) zr Z := by
      refine ⟨?_, by rw [g2 zr (by omega) hzw, f2 zr (by omega) hzw, e2 zr (by omega) hzw, hzt]⟩
      refine regsAt_b25_ext ?_ (b25_length _ _ _ _ _ _ _ _) (regsAt_cons.2 ⟨g1', regsAt_single.2 ?_⟩)
      · exact regsAt_frame_lt hRt fun r hr1 hr2 => by
          rw [b25_length] at hr2
          rw [g2 r (by omega) (by omega), f2 r (by omega) (by omega), e2 r (by omega) (by omega)]
      · rw [g2 (c + 25 + 1) (by omega) (by omega), f2 (c + 25 + 1) (by omega) (by omega),
          e2 (c + 25 + 1) (by omega) (by omega), show c + 25 + 1 = c + 26 by omega, t2]
    obtain ⟨h1, h2, h3, h4, hc⟩ := evP_step (c := c) (k := 27) (zr := zr) (w := w) (d := c + 26) (e := incE)
      (Zi := Zi) (s := t3') (by simp [b25_length]) (by omega) hzw hZ L4 (by omega)
      (hsc _ (by unfold opsR; omega)) hA4
    have hval : (body.run t).val = ((W1ga.evP c 27 zr w (c + 26) incE).run t3').val := rfl
    have hcost : (body.run t).cost = ((W1ga.evP c 27 zr w (c + 27) ttE).run t).cost +
        (((W1ga.evP c 28 zr w (c + 28) nrdE).run t1').cost + (((W1ga.evP c 29 zr w (c + 25) addE).run t2').cost +
          ((W1ga.evP c 27 zr w (c + 26) incE).run t3').cost)) := rfl
    refine ⟨⟨?_, ?_, fun r hr hr' => ?_, ?_, ?_⟩, ?_⟩
    · show (body.run t).val.reg (c + 25) = _
      rw [hval, h2 (c + 25) (by omega) (by omega), g1']
    · show (body.run t).val.reg (c + 26) = _
      rw [hval, h1]
      show ((incE.eval _ : ℕ) : ℤ) = _
      have : incE.eval (b25 n p y i j oc r1 r2 ++ [(PrmC.dP0 n p i).oRd (k + 1), k]) = k + 1 := by
        show (b25 n p y i j oc r1 r2 ++ [(PrmC.dP0 n p i).oRd (k + 1), k]).getD 26 0 + 1 = k + 1
        rw [List.getD_append_right _ _ _ _ (by simp [b25_length])]
        simp [b25_length]
      rw [this]
    · show (body.run t).val.reg r = _
      rw [hval, h2 r (by omega) hr, g2 r (by omega) hr, f2 r (by omega) hr, e2 r (by omega) hr, t3 r hr hr']
    · show (body.run t).val.arr = _
      rw [hval, h3, g3, f3, e3, t4]
    · show (body.run t).val.out = _
      rw [hval, h4, g4, f4, e4, t5]
    · rw [hcost]
      have e : 8 * opsR * AE.opC Z * cB Zi = 8 * (ttE.ops + 1) * AE.opC Z * cB Zi +
          (8 * (nrdE.ops + 1) * AE.opC Z * cB Zi + (8 * (addE.ops + 1) * AE.opC Z * cB Zi +
            8 * (incE.ops + 1) * AE.opC Z * cB Zi)) := by rw [← hops]; ring
      rw [e]; omega
  have hloop := repI_spec K body cnt Zi (8 * opsR * AE.opC Z * cB Zi) I (by omega) hcZ hZi hbody s2
    ⟨hI0, by rw [k2 K hKw hK1, hKv]⟩
  obtain ⟨⟨l1, l2, l3, l4, l5⟩, lc⟩ := hloop
  have hval : ((rsP c zr w K).run s).val = ((Prog.rep (.reg K) body).run s2).val := rfl
  have hcost : ((rsP c zr w K).run s).cost = ((W1ga.evP c 0 zr w (c + 25) (.lit 0)).run s).cost +
      (((W1ga.evP c 0 zr w (c + 26) (.lit 0)).run s1).cost + ((Prog.rep (.reg K) body).run s2).cost) := rfl
  refine ⟨by rw [hval]; exact l1, by rw [hval]; exact l2, fun r hr hr' => by rw [hval]; exact l3 r hr hr',
    by rw [hval]; exact l4, by rw [hval]; exact l5, ?_⟩
  rw [hcost]
  have e0 : (AE.lit 0).ops = 0 := rfl
  rw [e0] at ac bc
  have e8 : 8 * (0 + 1) * AE.opC Z * cB Zi = 8 * AE.opC Z * cB Zi := by ring
  rw [e8] at ac bc
  unfold rsC
  omega

end W1ge

end IBC

end LinearQuerySynthesis

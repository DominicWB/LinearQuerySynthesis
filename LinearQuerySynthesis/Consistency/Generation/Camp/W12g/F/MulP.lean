import LinearQuerySynthesis.Consistency.Generation.Camp.W12g.B2VBase
import LinearQuerySynthesis.Consistency.Generation.Camp.W12g.A.B1aStep
import LinearQuerySynthesis.Consistency.Generation.Camp.W12g.F.Mul
--

set_option autoImplicit false

/-! Supporting definitions and lemmas (`mulAux_len_ge`, `mloop_iter`, `mpre`, `mpost`, `mulP`, `mulP_wr`, ...). -/

namespace LinearQuerySynthesis

namespace IBC

namespace B1b

open Exec Gen SLC Refined Refined.XC RandomSubcubic

local infixr:60 " ⨾ " => Prog.seq

/-- Each row of the schoolbook product has at least `5 W` gates. -/
theorem mulAux_len_ge {W z0 : ℕ} {as : List ℕ} (hW : as.length = W) :
    ∀ (bs : List ℕ) (k : ℕ) (acc : List ℕ) (j : ℕ), acc.length = W → j + bs.length ≤ W →
      bs.length * (5 * W) ≤ (mulAux W z0 as k acc j bs).1.length
  | [], _, _, _, _, _ => by simp
  | bj :: bs, k, acc, j, hacc, hj => by
    simp only [List.length_cons] at hj
    have hl := mulStep_length (z0 := z0) (acc := acc) (j := j) (b := bj) k hW hacc (by omega)
    have hs := mulStep_snd_length (W := W) (z0 := z0) (as := as) (j := j) (b := bj) k hacc (by omega)
    have ih := mulAux_len_ge (z0 := z0) hW bs (k + (mulStep W z0 as k acc j bj).1.length) (mulStep W z0 as k acc j bj).2
      (j + 1) hs (by omega)
    have e1 : (mulAux W z0 as k acc j (bj :: bs)).1 = (mulStep W z0 as k acc j bj).1 ++
        (mulAux W z0 as (k + (mulStep W z0 as k acc j bj).1.length) (mulStep W z0 as k acc j bj).2
          (j + 1) bs).1 := rfl
    have h5 : 5 * W ≤ (mulStep W z0 as k acc j bj).1.length := by rw [hl]; omega
    rw [e1, List.length_append, List.length_cons]
    linarith [ih, h5]

/-- **The multiplication loop**: one step per remaining bit `b_j, b_{j+1}, …` of `bs`. -/
theorem mloop_iter {Y v kr B b a W z0 oa ob : ℕ} {tab : ℕ → ℕ} {e : Bool} {as : List ℕ} (c0 : ℕ)
    (hb8 : 8 ≤ b) (ha2 : 2 ≤ a) (hbn : b + 40 < 2 ^ (Y + 1)) (han : a + 4 < 2 ^ (Y + 1)) (hY : 3 ≤ Y)
    (hW : as.length = W) (has : ∀ x ∈ as, x < 2 ^ Y) (hz0 : z0 + W < 2 ^ Y) (hoa : oa + W < 2 ^ Y)
    (hob : ob + W < 2 ^ Y) :
    ∀ (bs : List ℕ) (s : St) (kc j : ℕ) (acc : List ℕ), j + bs.length = W → ECtx Y s v kr B tab e →
      s.reg (b + 1) = W → s.reg (b + 2) = z0 → s.reg (b + 3) = oa → s.reg (b + 4) = ob →
      s.reg (b + 19) = j → s.reg b = kc → Hd s 1 oa as → Hd s 1 (ob + j) bs → Hd s a 0 acc →
      acc.length = W → (∀ x ∈ bs, x < 2 ^ Y) → (∀ x ∈ acc, x < 2 ^ Y) →
      kc + (mulAux W z0 as kc acc j bs).1.length < 2 ^ Y →
      ∃ s', Iter (mstep b a) c0 bs.length s s' (bs.length * (c0 + (W + 1) * (150 * U (Y + 1) v))) ∧
        s'.out = s.out ++ tapeOf e v kr B tab (mulAux W z0 as kc acc j bs).1 ∧
        s'.reg b = ((kc + (mulAux W z0 as kc acc j bs).1.length : ℕ) : ℤ) ∧
        Hd s' a 0 (mulAux W z0 as kc acc j bs).2 ∧ (∀ x ∈ (mulAux W z0 as kc acc j bs).2, x < 2 ^ Y) ∧
        s'.arr 1 = s.arr 1
  | [], s, kc, j, acc, _, _, _, _, _, _, _, hk, _, _, hR, _, _, haccv, _ =>
    ⟨s, (Iter.zero _ _ _).mono (by simp), by simp [mulAux, _root_.LinearQuerySynthesis.IBC.B2V.tapeOf_nil], by simpa [mulAux] using hk,
      by simpa [mulAux] using hR, by simpa [mulAux] using haccv, rfl⟩
  | bj :: bs, s, kc, j, acc, hjb, hc, h1, h2, h3, h4, h19, hk, hA, hB, hR, hacc, hbv, haccv, hkn => by
    simp only [List.length_cons] at hjb
    have hsl := mulStep_length (z0 := z0) (acc := acc) (j := j) (b := bj) kc hW hacc (by omega)
    have hs2 := mulStep_snd_length (W := W) (z0 := z0) (as := as) (j := j) (b := bj) kc hacc (by omega)
    have e1 : (mulAux W z0 as kc acc j (bj :: bs)).1 = (mulStep W z0 as kc acc j bj).1 ++
        (mulAux W z0 as (kc + (mulStep W z0 as kc acc j bj).1.length) (mulStep W z0 as kc acc j bj).2
          (j + 1) bs).1 := rfl
    have e2 : (mulAux W z0 as kc acc j (bj :: bs)).2 =
        (mulAux W z0 as (kc + (mulStep W z0 as kc acc j bj).1.length) (mulStep W z0 as kc acc j bj).2
          (j + 1) bs).2 := rfl
    rw [e1, List.length_append] at hkn
    obtain ⟨s1, st1, o1, k1, i1, R1, V1, A1, hc1⟩ := mstep_spec (j := j) (bj := bj) hc hb8 ha2 hbn han hY hW hacc
      (by omega) h1 h2 h3 h4 h19 hk hA hB.head hR has (hbv bj List.mem_cons_self) haccv hz0
      (by rw [hsl] at hkn; omega) hoa hob
    have F : ∀ r, ((r < b + 6 ∧ r ≠ b) ∨ r = b + 22) → s1.reg r = s.reg r := fun r hr => Step.reg_fr st1 (mstep_wr hr)
    obtain ⟨s2, it2, o2, k2, Q2, V2, A2⟩ := mloop_iter c0 hb8 ha2 hbn han hY hW has hz0 hoa hob bs s1
      (kc + (mulStep W z0 as kc acc j bj).1.length) (j + 1) _ (by omega) hc1 (by rw [F _ (by omega)]; exact h1)
      (by rw [F _ (by omega)]; exact h2) (by rw [F _ (by omega)]; exact h3) (by rw [F _ (by omega)]; exact h4) i1
      (by rw [k1, hsl]) (hA.of_arr A1) (hB.tail.of_arr A1) R1 hs2
      (fun x hx => hbv x (List.mem_cons_of_mem _ hx)) V1 (by omega)
    refine ⟨s2, Iter.succ' st1 it2, ?_, ?_, ?_, ?_, ?_⟩
    · rw [o2, o1, List.append_assoc, ← _root_.LinearQuerySynthesis.IBC.B1a.tapeOf_append, e1]
    · rw [k2, e1, List.length_append]; push_cast; ring
    · rw [e2]; exact Q2
    · rw [e2]; exact V2
    · rw [A2, A1]

/-! ### The multiplication program -/

def mpre (b a : ℕ) : Prog :=
  (.ins (.mov (.reg (b + 9)) (.reg (b + 1))) ⨾ .ins (.mov (.reg (b + 12)) (.imm 0)) ⨾
    .ins (.mov (.reg (b + 13)) (.reg (b + 2)))) ⨾ fillL b a 0 ⨾
  (.ins (.mov (.reg (b + 19)) (.imm 0)) ⨾ .ins (.mov (.reg (b + 22)) (.reg (b + 1))))

def mpost (b a : ℕ) : Prog :=
  (.ins (.mov (.reg (b + 9)) (.reg (b + 1))) ⨾ .ins (.mov (.reg (b + 10)) (.imm 0)) ⨾
    .ins (.mov (.reg (b + 12)) (.reg (b + 5)))) ⨾ cpyL b a 1

/-- **The machine twin of `mulGC`**: registers `b` (gate counter `k`), `b + 1 = W`, `b + 2 = z0`, `b + 3 = oa`,
`b + 4 = ob`, `b + 5 = o`; scratch registers `b + 6 … b + 22`, scratch arrays `a … a + 2`. -/
def mulP (b a : ℕ) : Prog := mpre b a ⨾ .rep (.reg (b + 22)) (mstep b a) ⨾ mpost b a

theorem mulP_wr {b a r : ℕ} (hr : r < b) : r ∉ (mulP b a).wregs := by
  simp only [mulP, Prog.wregs, List.mem_append, not_or]
  refine ⟨?_, mstep_wr (Or.inl ⟨by omega, by omega⟩), ?_⟩
  · simp [mpre, fillL, fillB, Prog.wregs, Ins.wregs, Dst.wregs]
    omega
  · simp [mpost, cpyL, cpyB, Prog.wregs, Ins.wregs, Dst.wregs]
    omega

theorem mulP_warr {b a A : ℕ} (hA : A < a) (h1 : A ≠ 1) : A ∉ (mulP b a).warrs := by
  simp only [mulP, Prog.warrs, List.mem_append, not_or]
  refine ⟨?_, mstep_warr (by omega) (by omega) (by omega), ?_⟩
  · simp [mpre, fillL, fillB, Prog.warrs, Ins.warrs, Dst.arrs]
    omega
  · simp [mpost, cpyL, cpyB, Prog.warrs, Ins.warrs, Dst.arrs]
    omega

/-- **The multiplication program, exactly**: the tape of `mulG`, the product word at `o`, the counter, the frame;
cost at most `(W + 1)² · 170 · U (Y + 1) v`. The input words may overlap the output. -/
theorem mulP_spec {Y v kr B b a W z0 k oa ob o : ℕ} {tab : ℕ → ℕ} {e : Bool} {as bs : List ℕ} {s : St}
    (hc : ECtx Y s v kr B tab e) (hb8 : 8 ≤ b) (ha2 : 2 ≤ a) (hbn : b + 40 < 2 ^ (Y + 1))
    (han : a + 4 < 2 ^ (Y + 1)) (hY : 3 ≤ Y) (hW : as.length = W) (hWb : bs.length = W)
    (h0 : s.reg b = k) (h1 : s.reg (b + 1) = W) (h2 : s.reg (b + 2) = z0) (h3 : s.reg (b + 3) = oa)
    (h4 : s.reg (b + 4) = ob) (h5 : s.reg (b + 5) = o) (hA : Word s oa as) (hB : Word s ob bs)
    (has : ∀ x ∈ as, x < 2 ^ Y) (hbs : ∀ x ∈ bs, x < 2 ^ Y) (hz0 : z0 + W < 2 ^ Y)
    (hkG : k + (mulG W z0 k as bs).1.length < 2 ^ Y) (hoa : oa + W < 2 ^ Y) (hob : ob + W < 2 ^ Y)
    (ho : o + W < 2 ^ Y) :
    ∃ s', Step (mulP b a) s s' ((W + 1) * ((W + 1) * (170 * U (Y + 1) v))) ∧
      s'.out = s.out ++ tapeOf e v kr B tab (mulG W z0 k as bs).1 ∧ Word s' o (mulG W z0 k as bs).2 ∧
      s'.reg b = s.reg b + (mulG W z0 k as bs).1.length ∧ Keeps b a o (mulG W z0 k as bs).2.length s s' := by
  have hP := _root_.LinearQuerySynthesis.IBC.B1a.pow_succ' Y
  have hQl : (mulG W z0 k as bs).2.length = W :=
    (mulAux_length W z0 as hW k (List.replicate W z0) 0 bs (by simp) (by omega)).1
  -- the accumulator `replicate W z0`
  obtain ⟨s3, st3, hs3⟩ := Step.ex
    ((stMovR (Z := Y) (v := v) (d := b + 9) (x := b + 1) (n := W) (s := s) (by omega) (by omega) h1
      (by omega)).seq
    ((stSetI (Z := Y) (v := v) (d := b + 12) (j := 0) (by omega) (by omega)).seq
    (stMovR (Z := Y) (v := v) (d := b + 13) (x := b + 2) (n := z0) (by omega) (by omega) (by ags; exact h2)
      (by omega))))
  obtain ⟨s4, st4, w4, o4⟩ := fillL_spec (Y := Y) (v := v) (b := b) (A := a) (d := 0) (n := W) (p := 0)
    (x := z0) (s := s3) (by omega) hbn (by omega) (by rw [hs3]; ags) (by rw [hs3]; ags) (by rw [hs3]; ags)
    (by omega) (by omega)
  have F4 : ∀ r, (r < b + 6 ∨ b + 19 ≤ r) → s4.reg r = s3.reg r := fun r hr => Step.reg_fr st4 (fillL_wr hr)
  obtain ⟨s6, st6, hs6⟩ := Step.ex
    ((stSetI (Z := Y) (v := v) (d := b + 19) (j := 0) (s := s4) (by omega) (by omega)).seq
    (stMovR (Z := Y) (v := v) (d := b + 22) (x := b + 1) (n := W) (by omega) (by omega)
      (by ags; rw [F4 _ (by omega), hs3]; ags; exact h1) (by omega)))
  have stpre := st3.seq (st4.seq st6)
  have G6 : ∀ r, (r < b + 6 ∨ b + 23 ≤ r) → s6.reg r = s.reg r := by
    intro r hr; rw [hs6]; ags; rw [F4 r (by omega), hs3]; ags
  have hA6 : ∀ A, A ≠ a → s6.arr A = s.arr A := by
    intro A hA'; rw [hs6]; ags; rw [w4.2.2 A hA', hs3]; ags
  have hc6 : ECtx Y s6 v kr B tab e := _root_.LinearQuerySynthesis.IBC.B1a.ECtx.frame hc (fun r hr => G6 r (by omega)) (hA6 0 (by omega))
  have hR6 : Hd s6 a 0 (List.replicate W z0) := by
    rw [← range'_zero_step]
    exact w4.1.congr (fun t _ _ => by rw [hs6]; ags)
  -- the loop
  obtain ⟨s7, it7, o7, k7, Q7, V7, A7⟩ := mloop_iter (Y := Y) (v := v) (b := b) (a := a) (W := W) (z0 := z0)
    (oa := oa) (ob := ob) (as := as) (cN W 1) hb8 ha2 hbn han hY hW has hz0 hoa hob bs s6 k 0
    (List.replicate W z0) (by omega) hc6 (by rw [G6 _ (by omega)]; exact h1) (by rw [G6 _ (by omega)]; exact h2)
    (by rw [G6 _ (by omega)]; exact h3) (by rw [G6 _ (by omega)]; exact h4) (by rw [hs6]; ags)
    (by rw [G6 _ (by omega)]; exact h0) ((word_iff.1 hA).of_arr (hA6 1 (by omega)))
    ((word_iff.1 hB).of_arr (hA6 1 (by omega))) hR6 (by simp) hbs
    (by intro y hy; rw [List.eq_of_mem_replicate hy]; omega) hkG
  rw [hWb] at it7
  have st7 := rep_iter (Y := Y) (W := v) (r := b + 22) (by omega) (by rw [hs6]; ags) (by omega) it7
  have F7 : ∀ r, ((r < b + 6 ∧ r ≠ b) ∨ r = b + 22) → s7.reg r = s6.reg r :=
    fun r hr => Step.reg_fr st7 (mstep_wr hr)
  -- the product word to `o`
  obtain ⟨s10, st10, hs10⟩ := Step.ex
    ((stMovR (Z := Y) (v := v) (d := b + 9) (x := b + 1) (n := W) (s := s7) (by omega) (by omega)
      (by rw [F7 _ (by omega), G6 _ (by omega)]; exact h1) (by omega)).seq
    ((stSetI (Z := Y) (v := v) (d := b + 10) (j := 0) (by omega) (by omega)).seq
    (stMovR (Z := Y) (v := v) (d := b + 12) (x := b + 5) (n := o) (by omega) (by omega)
      (by ags; rw [F7 _ (by omega), G6 _ (by omega)]; exact h5) (by omega))))
  obtain ⟨s11, st11, w11, o11⟩ := cpyL_spec (Y := Y) (v := v) (b := b) (A1 := a) (A3 := 1) (p := 0) (q := o)
    (l := (mulG W z0 k as bs).2) (s := s10) (by omega) (by omega) hbn (by omega) (by rw [hs10, hQl]; ags)
    (by rw [hs10]; ags) (by rw [hs10]; ags) (Q7.congr (fun t _ _ => by rw [hs10]; ags)) V7 (by rw [hQl]; omega)
    (by rw [hQl]; omega)
  have F11 : ∀ r, (r < b + 6 ∨ b + 19 ≤ r) → s11.reg r = s10.reg r := fun r hr => Step.reg_fr st11 (cpyL_wr hr)
  have stall := stpre.seq (st7.seq (st10.seq st11))
  refine ⟨s11, stall.mono ?_, ?_, w11.1, ?_, ?_⟩
  · rw [hQl]
    linarith only [Nat.zero_le (W * W * U (Y + 1) v), Nat.zero_le (W * U (Y + 1) v), Nat.zero_le (U (Y + 1) v)]
  · rw [o11, hs10]; ags
    rw [o7, hs6]; ags
    rw [o4, hs3]; ags
    rfl
  · rw [F11 _ (by omega), hs10]; ags; rw [k7, h0]; push_cast; rfl
  · refine ⟨fun j hj => Step.reg_fr stall (mulP_wr hj), fun A hA h1' => Step.arr_fr stall (mulP_warr hA h1'),
      fun t ht => ?_⟩
    rw [w11.2.1 t ht, hs10]; ags; rw [A7, hA6 1 (by omega)]

/-- **Explicit multiplication twin (`twin_mulGC_explicit`)**: uses `mulP` with constant `5100`, wire/word/offset
bounds directly below `2^(Z + 1)` (no extra `4 W + 4` slack), `z0 + W < 2^(Z + 1)`, and no disjointness
requirement between inputs and output. -/
theorem twin_mulGC_explicit (b a : ℕ) (hb : 8 ≤ b) (ha : 2 ≤ a) (Z v W z0 k oa ob o : ℕ) (as bs : List ℕ)
    (hW : as.length = W) (hWb : bs.length = W) (hba : b + a < 2 ^ Z)
    (hk : k + (mulGC W z0 k as bs).val.1.length < 2 ^ (Z + 1)) (hz0 : z0 + W < 2 ^ (Z + 1))
    (hoa : oa + W < 2 ^ (Z + 1)) (hob : ob + W < 2 ^ (Z + 1)) (ho : o + W < 2 ^ (Z + 1))
    (has : ∀ x ∈ as, x < 2 ^ (Z + 1)) (hbs : ∀ x ∈ bs, x < 2 ^ (Z + 1)) :
    Twin Z b a v (fun s => s.reg b = k ∧ s.reg (b + 1) = W ∧ s.reg (b + 2) = z0 ∧
        s.reg (b + 3) = oa ∧ s.reg (b + 4) = ob ∧ s.reg (b + 5) = o ∧ Word s oa as ∧ Word s ob bs)
      (mulP b a) (mulGC W z0 k as bs) Prod.fst o Prod.snd
      (5100 * ((mulGC W z0 k as bs).val.1.length + W + 1) * (v + cB Z)) := by
  apply twin_of
  intro e kr B tab s hc hpre
  obtain ⟨h0, h1, h2, h3, h4, h5, hA, hB⟩ := hpre
  obtain ⟨hbn, han, hY⟩ := names_ok hb ha hba
  rw [mulGC_val] at hk ⊢
  obtain ⟨s', st, p1, p2, p3, p4⟩ := mulP_spec (Y := Z + 1) (ECtx.up hc) hb ha hbn han hY hW hWb h0 h1 h2 h3 h4
    h5 hA hB has hbs hz0 hk hoa hob ho
  refine ⟨s', st.mono ?_, p1, p2, p3, p4⟩
  have hu := U_le Z v
  have hG : bs.length * (5 * W) ≤ (mulG W z0 k as bs).1.length :=
    mulAux_len_ge (z0 := z0) hW bs k (List.replicate W z0) 0 (by simp) (by omega)
  rw [hWb] at hG
  generalize (mulG W z0 k as bs).1.length = G at hG ⊢
  generalize U (Z + 1 + 1) v = u at hu ⊢
  generalize v + cB Z = w at hu ⊢
  have hsq : (W + 1) * (W + 1) ≤ G + W + 1 := by nlinarith
  calc (W + 1) * ((W + 1) * (170 * u)) ≤ (W + 1) * ((W + 1) * (170 * (30 * w))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hu))
    _ = 5100 * ((W + 1) * (W + 1)) * w := by ring
    _ ≤ 5100 * (G + W + 1) * w := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hsq)

end B1b

end IBC

end LinearQuerySynthesis

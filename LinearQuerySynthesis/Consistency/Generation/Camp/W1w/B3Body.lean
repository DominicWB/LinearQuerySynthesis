import LinearQuerySynthesis.Consistency.Generation.Camp.W1z.RootM
import LinearQuerySynthesis.Consistency.Generation.Camp.W12i.F1aD.Code
import LinearQuerySynthesis.Consistency.Generation.Camp.W12i.F1aD.Main
import LinearQuerySynthesis.Consistency.Generation.Camp.W1w.B3Run

set_option autoImplicit false

/-! Supporting definitions and lemmas (`Runs`, `Runs.seq`, `divP`, `stP`, `incP`, `bodyP`, ...). -/

namespace LinearQuerySynthesis

namespace IBC

namespace W1k

namespace W1wB3

open Exec Gen SLC Refined Refined.XC RandomSubcubic W1wB5

/-- **A run with its final state and a cost bound.** -/
def Runs (P : Prog) (s s' : St) (C : ℕ) : Prop := (P.run s).val = s' ∧ (P.run s).cost ≤ C

theorem Runs.seq {P Q : Prog} {s s₁ s₂ : St} {C₁ C₂ : ℕ} (h₁ : Runs P s s₁ C₁) (h₂ : Runs Q s₁ s₂ C₂) :
    Runs (.seq P Q) s s₂ (C₁ + C₂) := by
  refine ⟨?_, ?_⟩
  · rw [run_seq_val, h₁.1]; exact h₂.1
  · rw [run_seq_cost]
    have := h₁.2
    have := h₂.2
    rw [h₁.1]
    omega

/-- `r80 := r4 / r11`. -/
def divP : Prog := .ins (.op .div (.reg 80) (.reg 4) (.reg 11))

/-- `A_{aX j}[r4] := r6`. -/
def stP (j : ℕ) : Prog := .ins (.mov (.idx (Lay.aX j) 4) (.reg 6))

/-- `r4 := r4 + 1`. -/
def incP : Prog := .ins (.op .add (.reg 4) (.reg 4) (.imm 1))

/-- **One table entry.** -/
def bodyP (j g T : ℕ) (tS : NE) : Prog :=
  .seq divP (.seq (W1uF.TmplM.neP g T 1 80 tS 81) (.seq wordP (.seq relocP (.seq (stP j) incP))))

theorem divP_spec (s : St) (t W Z : ℕ) (h4 : s.reg 4 = t) (h11 : s.reg 11 = W) (hZ : 9 ≤ Z)
    (ht : t < 2 ^ Z) (hW : W < 2 ^ Z) :
    Runs divP s (s.setReg 80 ((t / W : ℕ) : ℤ)) (2 * cB Z) := by
  have hbig := big hZ
  have hB := cB_big (Z := Z) (by omega)
  have b1 : acc 4 (t : ℤ) ≤ 2 * Z + 1 := accN (by omega) ht
  have b2 : acc 11 (W : ℤ) ≤ 2 * Z + 1 := accN (by omega) hW
  have b3 : acc 80 ((t / W : ℕ) : ℤ) ≤ 2 * Z + 1 :=
    accN (by omega) (lt_of_le_of_lt (Nat.div_le_self _ _) ht)
  have c1 : cI (t : ℤ) (W : ℤ) ≤ cB Z := cIN ht hW
  refine ⟨?_, ?_⟩
  · simp only [divP, run_ins, Ins.run, Arg.val, Dst.put, h4, h11, _root_.LinearQuerySynthesis.IBC.W1z.cast_div]
  · simp only [divP, run_ins, Ins.run, Arg.val, Arg.cost, Dst.cost, h4, h11, _root_.LinearQuerySynthesis.IBC.W1z.cast_div]
    omega

theorem stP_spec (j : ℕ) (s : St) (t x Z : ℕ) (h4 : s.reg 4 = t) (h6 : s.reg 6 = x) (hZ : 9 ≤ Z)
    (ht : t < 2 ^ Z) (hx : x < 2 ^ Z) (hj : Lay.aX j < 2 ^ Z) :
    Runs (stP j) s (s.setArr (Lay.aX j) t (x : ℤ)) (cB Z) := by
  have hbig := big hZ
  have hB := cB_big (Z := Z) (by omega)
  have b1 : acc 6 (x : ℤ) ≤ 2 * Z + 1 := accN (by omega) hx
  have b2 : acc 4 (t : ℤ) ≤ 2 * Z + 1 := accN (by omega) ht
  have b3 : acc t (x : ℤ) ≤ 2 * Z + 1 := accN ht hx
  have b4 : (Lay.aX j).size ≤ Z := size_le' hj
  refine ⟨?_, ?_⟩
  · simp only [stP, run_ins, Ins.run, Arg.val, Dst.put, h4, h6, Int.toNat_natCast]
  · simp only [stP, run_ins, Ins.run, Arg.val, Arg.cost, Dst.cost, h4, h6, Int.toNat_natCast]
    omega

theorem incP_spec (s : St) (t Z : ℕ) (h4 : s.reg 4 = t) (hZ : 9 ≤ Z) (ht : t + 1 < 2 ^ Z) :
    Runs incP s (s.setReg 4 ((t + 1 : ℕ) : ℤ)) (2 * cB Z) := by
  have hbig := big hZ
  have hB := cB_big (Z := Z) (by omega)
  have n1 : Int.natAbs 1 = 1 := rfl
  have b1 : acc 4 (t : ℤ) ≤ 2 * Z + 1 := accN (by omega) (by omega)
  have b2 : acc 4 ((t + 1 : ℕ) : ℤ) ≤ 2 * Z + 1 := accN (by omega) ht
  have c1 : cI (t : ℤ) 1 ≤ cB Z := cI_le_cB (by rw [Int.natAbs_natCast]; omega) (by rw [n1]; omega)
  have s1 : Nat.size 1 ≤ Z := _root_.LinearQuerySynthesis.IBC.Kill.lit_size (by omega) (by norm_num)
  have e1 : Op.app .add (t : ℤ) 1 = ((t + 1 : ℕ) : ℤ) := by simp only [Op.app]; push_cast; rfl
  refine ⟨?_, ?_⟩
  · simp only [incP, run_ins, Ins.run, Arg.val, Dst.put, h4, e1]
  · simp only [incP, run_ins, Ins.run, Arg.val, Arg.cost, Dst.cost, h4, e1, n1]
    omega

/-- The template's register charge in units of `cB Z`. -/
theorem nesz_cost (m Z : ℕ) (hZ : 1 ≤ Z) (R : ℕ) :
    m * (12 * (R.size + Z + 1)) ≤ 12 * m * (R + 1) * cB Z := by
  have hB := cB_big hZ
  have h1 : R.size ≤ R := Nat.size_le.2 Nat.lt_two_pow_self
  have h2 : R ≤ R * cB Z := Nat.le_mul_of_pos_right R (by omega)
  have h3 : R.size + Z + 1 ≤ (R + 1) * cB Z := by rw [Nat.add_mul, one_mul]; omega
  calc m * (12 * (R.size + Z + 1)) ≤ m * (12 * ((R + 1) * cB Z)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h3)
    _ = 12 * m * (R + 1) * cB Z := by ring

theorem getD_mem_of_lt {l : List ℕ} {i : ℕ} (h : i < l.length) : l.getD i 0 ∈ l := by
  rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem h

/-- The template's constant per entry. -/
def Kb (tS : NE) : ℕ := tS.ob + 12 * W1uF.neSz tS * (82 + W1uF.neSz tS) + 60

/-- **One table entry.** -/
theorem bodyP_spec (j g T : ℕ) (tS : NE) (E : Env) (s : St) (t W Wh kIn K₁ nv kk Z u : ℕ)
    (R : ℕ → List ℕ) (vm : ℕ → ℕ)
    (h4 : s.reg 4 = t) (h11 : s.reg 11 = W) (h65 : s.reg 65 = Wh) (h66 : s.reg 66 = kIn)
    (h19 : s.reg 19 = K₁) (hE : EnvAt s g T E) (hR : Rows s Wh nv R) (hvm : ∀ i, s.arr 2 i = (vm i : ℤ) - i)
    (hrow : ∀ l < nv, ∀ x ∈ R l, x < kk)
    (hZ : 9 ≤ Z) (hA : g + 2 + 2 * T ≤ 2 ^ Z) (hLt : tS.Lt E [t / W] Z) (hu : tS.eval E [t / W] = u)
    (hvu : vm u < nv) (hWh : 1 ≤ Wh) (ht : t + 1 < 2 ^ Z) (hW : W < 2 ^ Z) (huZ : u < 2 ^ Z)
    (hnv : nv * Wh < 2 ^ Z) (hk : kIn < 2 ^ Z) (hkk : kk + K₁ < 2 ^ Z) (hj : Lay.aX j < 2 ^ Z) :
    ((bodyP j g T tS).run s).val.reg 4 = ((t + 1 : ℕ) : ℤ) ∧
    (∀ r, (r < 4 ∨ (11 ≤ r ∧ r < 80)) → ((bodyP j g T tS).run s).val.reg r = s.reg r) ∧
    ((bodyP j g T tS).run s).val.arr (Lay.aX j) t =
      (relocW Wh kIn K₁ ((R (vm u)).getD (min (t % W) (Wh - 1)) 0) : ℤ) ∧
    (∀ t', t' ≠ t → ((bodyP j g T tS).run s).val.arr (Lay.aX j) t' = s.arr (Lay.aX j) t') ∧
    (∀ A, A ≠ Lay.aX j → ((bodyP j g T tS).run s).val.arr A = s.arr A) ∧
    ((bodyP j g T tS).run s).val.out = s.out ∧
    ((bodyP j g T tS).run s).cost ≤ Kb tS * cB Z := by
  have hbig := big hZ
  have hB := cB_big (Z := Z) (by omega)
  -- the entry's word and its renumbering
  have hvW : (vm u + 1) * Wh ≤ nv * Wh := Nat.mul_le_mul_right _ hvu
  have hvW' : (vm u + 1) * Wh = vm u * Wh + Wh := by ring
  have hvW'' : vm u ≤ vm u * Wh := Nat.le_mul_of_pos_right _ hWh
  have hmin : min (t % W) (Wh - 1) < Wh := by omega
  have hlen : (R (vm u)).length = Wh := (hR (vm u) hvu).1
  have hw : (R (vm u)).getD (min (t % W) (Wh - 1)) 0 < kk :=
    hrow _ hvu _ (getD_mem_of_lt (by rw [hlen]; exact hmin))
  obtain ⟨w, hw'⟩ : ∃ w, (R (vm u)).getD (min (t % W) (Wh - 1)) 0 = w := ⟨_, rfl⟩
  rw [hw'] at hw ⊢
  have hrl : relocW Wh kIn K₁ w ≤ w + K₁ := by
    unfold relocW
    split
    · split
      · exact le_trans (Nat.div_le_self _ _) (by omega)
      · omega
    · omega
  -- step 1: the context
  have st1 := divP_spec s t W Z h4 h11 hZ (by omega) hW
  obtain ⟨s₁, hs₁⟩ : ∃ s₁, s.setReg 80 ((t / W : ℕ) : ℤ) = s₁ := ⟨_, rfl⟩
  rw [hs₁] at st1
  have r1 : ∀ r, r ≠ 80 → s₁.reg r = s.reg r := fun r hr => by
    rw [← hs₁]; exact _root_.LinearQuerySynthesis.IBC.F1aD.TmplM.setReg_ne _ _ hr
  have a1 : s₁.arr = s.arr := by rw [← hs₁]; rfl
  have o1 : s₁.out = s.out := by rw [← hs₁]; rfl
  have c1 : s₁.reg 80 = ((t / W : ℕ) : ℤ) := by rw [← hs₁]; exact _root_.LinearQuerySynthesis.IBC.F1aD.TmplM.setReg_self _ _ _
  -- step 2: the source variable
  have hE₁ : EnvAt s₁ g T E := by rw [← hs₁]; exact _root_.LinearQuerySynthesis.IBC.F1aD.TmplM.envAt_setReg hE _ _
  have hC₁ : CtxAt s₁ 80 [t / W] := fun i hi => by
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0; simpa using c1
  have ev := W1uF.TmplM.neP_ev (g := g) (T := T) (L := 1) (c := 80) (E := E) (ctx := [t / W]) (Z := Z)
    (R := 81 + W1uF.neSz tS) (W := 12 * ((81 + W1uF.neSz tS).size + Z + 1)) rfl hA (by omega) le_rfl tS 81
    (by norm_num) le_rfl hLt s₁ hE₁ hC₁
  obtain ⟨s₂, hs₂⟩ : ∃ s₂, ((W1uF.TmplM.neP g T 1 80 tS 81).run s₁).val = s₂ := ⟨_, rfl⟩
  have st2 : Runs (W1uF.TmplM.neP g T 1 80 tS 81) s₁ s₂
      ((tS.evalC E [t / W]).cost + W1uF.neSz tS * (12 * ((81 + W1uF.neSz tS).size + Z + 1))) :=
    ⟨hs₂, ev.2.2.2.2⟩
  have v2 : s₂.reg 81 = (u : ℤ) := by rw [← hs₂, ev.1, NE.evalC_val, hu]
  have r2 : ∀ r < 81, s₂.reg r = s₁.reg r := fun r hr => by rw [← hs₂]; exact ev.2.1 r hr
  have a2 : s₂.arr = s₁.arr := by rw [← hs₂]; exact ev.2.2.1
  have o2 : s₂.out = s₁.out := by rw [← hs₂]; exact ev.2.2.2.1
  -- step 3: the word entry
  have e2 : s₂.arr 2 u = (vm u : ℤ) - u := by rw [a2, a1, hvm]
  have e1 : s₂.arr 1 (vm u * Wh + min (t % W) (Wh - 1)) = (w : ℤ) := by
    rw [a2, a1, rows_read hR hvu hmin, hw']
  have hab : ((vm u : ℤ) - u).natAbs < 2 ^ Z := by omega
  have wd := wordP_spec s₂ u t W Wh (vm u) w Z ((vm u : ℤ) - u) v2
    (by rw [r2 4 (by omega), r1 4 (by omega), h4]) (by rw [r2 11 (by omega), r1 11 (by omega), h11])
    (by rw [r2 65 (by omega), r1 65 (by omega), h65]) e2 (by ring) e1 hZ huZ (by omega) hW (by omega) hab
    (by omega) (by omega) (by omega)
  obtain ⟨s₃, hs₃⟩ : ∃ s₃, (wordP.run s₂).val = s₃ := ⟨_, rfl⟩
  rw [hs₃] at wd
  have st3 : Runs wordP s₂ s₃ (30 * cB Z) := ⟨hs₃, wd.2.2.2.2⟩
  have r3 : ∀ r, r ≠ 6 → r ≠ 7 → r ≠ 8 → r ≠ 9 → s₃.reg r = s₂.reg r := wd.2.1
  -- step 4: the renumbering
  have rl := relocP_spec s₃ w kIn Wh K₁ Z wd.1
    (by rw [r3 66 (by omega) (by omega) (by omega) (by omega), r2 66 (by omega), r1 66 (by omega), h66])
    (by rw [r3 65 (by omega) (by omega) (by omega) (by omega), r2 65 (by omega), r1 65 (by omega), h65])
    (by rw [r3 19 (by omega) (by omega) (by omega) (by omega), r2 19 (by omega), r1 19 (by omega), h19])
    hZ (by omega) hk (by omega)
  obtain ⟨s₄, hs₄⟩ : ∃ s₄, (relocP.run s₃).val = s₄ := ⟨_, rfl⟩
  rw [hs₄] at rl
  have st4 : Runs relocP s₃ s₄ (10 * cB Z) := ⟨hs₄, rl.2.2.2.2⟩
  have r4 : ∀ r, r ≠ 6 → r ≠ 9 → r ≠ 10 → s₄.reg r = s₃.reg r := rl.2.1
  -- the frame of steps 1 to 4
  have f4 : ∀ r, (r < 6 ∨ (11 ≤ r ∧ r < 80)) → s₄.reg r = s.reg r := fun r hr => by
    rw [r4 r (by omega) (by omega) (by omega), r3 r (by omega) (by omega) (by omega) (by omega),
      r2 r (by omega), r1 r (by omega)]
  have a4 : s₄.arr = s.arr := by rw [rl.2.2.1, wd.2.2.1, a2, a1]
  have o4 : s₄.out = s.out := by rw [rl.2.2.2.1, wd.2.2.2.1, o2, o1]
  -- step 5: the store
  have st5 := stP_spec j s₄ t (relocW Wh kIn K₁ w) Z (by rw [f4 4 (by omega), h4]) rl.1 hZ (by omega)
    (by omega) hj
  -- step 6: the next entry
  have st6 := incP_spec (s₄.setArr (Lay.aX j) t (relocW Wh kIn K₁ w : ℤ)) t Z
    (by rw [show (s₄.setArr (Lay.aX j) t (relocW Wh kIn K₁ w : ℤ)).reg 4 = s₄.reg 4 from rfl, f4 4 (by omega),
      h4]) hZ ht
  have hall := st1.seq (st2.seq (st3.seq (st4.seq (st5.seq st6))))
  obtain ⟨hv, hc⟩ := hall
  have hev := NE.cost_le E [t / W] tS hLt
  have hsz := nesz_cost (W1uF.neSz tS) Z (by omega) (81 + W1uF.neSz tS)
  have hK : Kb tS * cB Z = tS.ob * cB Z + 12 * W1uF.neSz tS * (81 + W1uF.neSz tS + 1) * cB Z + 60 * cB Z := by
    unfold Kb; ring
  simp only [bodyP] at hv hc ⊢
  rw [hv]
  refine ⟨?_, fun r hr => ?_, ?_, fun t' ht' => ?_, fun A hA' => ?_, ?_, ?_⟩
  · exact _root_.LinearQuerySynthesis.IBC.F1aD.TmplM.setReg_self _ _ _
  · rw [_root_.LinearQuerySynthesis.IBC.F1aD.TmplM.setReg_ne _ _ (by omega)]
    exact f4 r (by omega)
  · simp [St.setReg, St.setArr]
  · simp [St.setReg, St.setArr, ht', a4]
  · simp [St.setReg, St.setArr, hA', a4]
  · simp [St.setReg, St.setArr, o4]
  · omega

end W1wB3

end W1k

end IBC

end LinearQuerySynthesis


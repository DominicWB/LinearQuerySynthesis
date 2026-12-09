import LinearQuerySynthesis.Consistency.Candidates.W5ao.PfRow
set_option autoImplicit false

/-! Supporting definitions and lemmas (`aw`, `al`, `brC_ws`, `brH_ws`, `brT_ws`, `brX_ws`, ...). -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace RowsTwin

open IBC IBC.LP IBC.LP.TW5

theorem aw {i d : ℕ} (h : i < d) : (Atom.var i).WS d := h

theorem al (k : ℤ) (d : ℕ) : (Atom.lit k).WS d := trivial

theorem brC_ws : brC.WS 13 := call_ws rfl (by simp [Atom.WS]) emP_ws

theorem brH_ws : brH.WS 14 :=
  ⟨aw (by omega), aw (by omega), aw (by omega), aw (by omega), aw (by omega), aw (by omega),
    call_ws rfl (by simp [Atom.WS]) emP_ws⟩

theorem brT_ws : brT.WS 15 :=
  ⟨aw (by omega), al _ _, aw (by omega), aw (by omega), call_ws rfl (by simp [Atom.WS]) emP_ws⟩

theorem brX_ws : brX.WS 15 :=
  ⟨aw (by omega), aw (by omega), al _ _, aw (by omega), aw (by omega), aw (by omega), aw (by omega), al _ _,
    aw (by omega), aw (by omega), aw (by omega), aw (by omega), aw (by omega), aw (by omega), aw (by omega),
    aw (by omega), aw (by omega), aw (by omega), aw (by omega), aw (by omega),
    call_ws rfl (by simp [Atom.WS]) emP_ws⟩

theorem rowQ_ws : rowQ.WS 10 :=
  ⟨aw (by omega), aw (by omega), aw (by omega), aw (by omega), aw (by omega), al _ _,
    aw (by omega), ⟨aw (by omega), al _ _, aw (by omega), brH_ws, aw (by omega), al _ _, aw (by omega), brX_ws,
      brT_ws⟩, brC_ws⟩

/-- **Row `i` of the gate with code `(κ, a, b)`.** -/
theorem rowQ_pt {d4 o d P i κ a b pa pb N : ℕ} {Q : Mem → Prop} (hQ : HMono Q)
    (hN : bndR d4 o d P i pa pb ≤ N) :
    PT rowQ (envR d4 o d P i κ a b pa pb) Q
      ((List.range d).flatMap fun j => tmpl (rowN κ a b P pa pb i) o d4 j) (30 + d * 117) (N + 64).size := by
  have hN' := hN
  unfold bndR at hN'
  have hdiv : i / pa ≤ i := Nat.div_le_self _ _
  have hb := mod2_le (i / pa)
  unfold rowQ
  by_cases hP : i < P
  · refine pt_mono (W := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (12 + d * 117))))))))) ?_ ?_ le_rfl
    rotate_left
    · omega
    refine pt_bindB .lt (.var 4) (.var 3) (by simp [Atom.WS, envR]) (by simp [Atom.WS, envR])
      (x := 1) (N := N) (by simp [Atom.ev, Op.app, envR, hP]) (by simp; omega) ?_
    refine pt_bindB .div (.var 4) (.var 8) (by simp [Atom.WS, envR]) (by simp [Atom.WS, envR])
      (x := ((i / pa : ℕ) : ℤ)) (N := N) (by simp [Atom.ev, Op.app, envR])
      (by simp only [Int.natAbs_natCast]; omega) ?_
    refine pt_bindB .mod (.var 11) (.lit 2) (by simp [Atom.WS, envR]) trivial
      (x := ((i / pa % 2 : ℕ) : ℤ)) (N := N) (by simp [Atom.ev, Op.app, envR])
      (by simp only [Int.natAbs_natCast]; omega) ?_
    refine pt_iteT (.var 10) (by simp [Atom.WS, envR]) (by simp [Atom.ev, envR]) ?_
      (by simpa [envR] using brC_ws)
    by_cases h0 : κ = 0
    · refine pt_bindB .eq (.var 5) (.lit 0) (by simp [Atom.WS, envR]) trivial (x := 1) (N := N)
        (by simp [Atom.ev, Op.app, envR, h0]) (by simp; omega) ?_
      refine pt_iteT (.var 13) (by simp [Atom.WS, envR]) (by simp [Atom.ev, envR]) ?_
        (⟨aw (by simp [envR]), al _ _, aw (by simp [envR]), by simpa [envR] using brX_ws,
          by simpa [envR] using brT_ws⟩)
      have e : rowN κ a b P pa pb i = (2, i - i / pa % 2 * pa, i - i / pa % 2 * pa + pa, i / pa % 2) := by
        simp [rowN, hP, h0]
      rw [e]
      exact pt_mono (brH_pt hQ hN _ _ _) (by omega) le_rfl
    · refine pt_bindB .eq (.var 5) (.lit 0) (by simp [Atom.WS, envR]) trivial (x := 0) (N := N)
        (by simp [Atom.ev, Op.app, envR]; omega) (by simp) ?_
      refine pt_iteF (.var 13) (by simp [Atom.WS, envR]) (by simp [Atom.ev, envR]) ?_
        (by simpa [envR] using brH_ws)
      by_cases h3 : κ = 3
      · refine pt_bindB .eq (.var 5) (.lit 3) (by simp [Atom.WS, envR]) trivial (x := 1) (N := N)
          (by simp [Atom.ev, Op.app, envR, h3]) (by simp; omega) ?_
        refine pt_iteT (.var 14) (by simp [Atom.WS, envR]) (by simp [Atom.ev, envR]) ?_
          (by simpa [envR] using brT_ws)
        have e : rowN κ a b P pa pb i = (0, xcN a b pa pb i, xcN a b pa pb i, 0) := by
          simp [rowN, hP, h3]
        rw [e]
        exact pt_mono (brX_pt hQ hN _ _ _ _) (by omega) le_rfl
      · refine pt_bindB .eq (.var 5) (.lit 3) (by simp [Atom.WS, envR]) trivial (x := 0) (N := N)
          (by simp [Atom.ev, Op.app, envR]; omega) (by simp) ?_
        refine pt_iteF (.var 14) (by simp [Atom.WS, envR]) (by simp [Atom.ev, envR]) ?_
          (by simpa [envR] using brX_ws)
        have e : rowN κ a b P pa pb i = (i / pa % 2, i, i, if κ = 2 then i / pa % 2 else 0) := by
          simp [rowN, hP, h0, h3]
        rw [e]
        exact pt_mono (brT_pt hQ hN _ _ _ _) (by omega) le_rfl
  · refine pt_mono (W := 1 + (1 + (1 + (1 + (2 + d * 117))))) ?_ (by omega) le_rfl
    refine pt_bindB .lt (.var 4) (.var 3) (by simp [Atom.WS, envR]) (by simp [Atom.WS, envR])
      (x := 0) (N := N) (by simp [Atom.ev, Op.app, envR]; omega) (by simp) ?_
    refine pt_bindB .div (.var 4) (.var 8) (by simp [Atom.WS, envR]) (by simp [Atom.WS, envR])
      (x := ((i / pa : ℕ) : ℤ)) (N := N) (by simp [Atom.ev, Op.app, envR])
      (by simp only [Int.natAbs_natCast]; omega) ?_
    refine pt_bindB .mod (.var 11) (.lit 2) (by simp [Atom.WS, envR]) trivial
      (x := ((i / pa % 2 : ℕ) : ℤ)) (N := N) (by simp [Atom.ev, Op.app, envR])
      (by simp only [Int.natAbs_natCast]; omega) ?_
    refine pt_iteF (.var 10) (by simp [Atom.WS, envR]) (by simp [Atom.ev, envR]) ?_
      (⟨aw (by simp [envR]), al _ _, aw (by simp [envR]), by simpa [envR] using brH_ws, aw (by simp [envR]),
        al _ _, aw (by simp [envR]), by simpa [envR] using brX_ws, by simpa [envR] using brT_ws⟩)
    have e : rowN κ a b P pa pb i = (0, i, i, 0) := by simp [rowN, hP]
    rw [e]
    exact brC_pt hQ hN _ _

/-- The parameters of `gateP`. -/
def envG (d4 o d P κ a b pa pb : ℕ) : List ℤ :=
  [(d4 : ℤ), (o : ℤ), (d : ℤ), (P : ℤ), (κ : ℤ), (a : ℤ), (b : ℤ), (pa : ℤ), (pb : ℤ)]

theorem bndR_mono {d4 o d P i pa pb : ℕ} (hi : i ≤ d) : bndR d4 o d P i pa pb ≤ bndR d4 o d P d pa pb := by
  unfold bndR
  have : d4 * (2 * (i + pa + pb)) ≤ d4 * (2 * (d + pa + pb)) := Nat.mul_le_mul_left _ (by omega)
  omega

theorem gateBody_ws :
    (rowQ.call 10 10 [.var 0, .var 1, .var 2, .var 3, .var 9, .var 4, .var 5, .var 6, .var 7, .var 8]).WS 10 :=
  call_ws rfl (by simp [Atom.WS]) rowQ_ws

/-- **All rows of the gate with code `(κ, a, b)`.** -/
theorem gateP_pt {d4 o d P κ a b pa pb N : ℕ} {Q : Mem → Prop} (hQ : HMono Q)
    (hN : bndR d4 o d P d pa pb ≤ N) :
    PT gateP (envG d4 o d P κ a b pa pb) Q
      ((List.range d).flatMap fun i => (List.range d).flatMap fun j => tmpl (rowN κ a b P pa pb i) o d4 j)
      (2 + d * (34 + d * 117)) (N + 64).size := by
  refine pt_mono (pt_loop (.var 2) (by simp [Atom.WS, envG]) rfl (C := d) (by simp [Atom.ev, envG])
    (stableM_of_hmono hQ) (by simpa [envG] using gateBody_ws) _
    (fun _ => 30 + d * 117) _ (fun i hi => ?_)) (by rw [sum_const_range]; ring_nf; omega) le_rfl
  refine pt_callB (rowQ_pt (o := o) (κ := κ) (a := a) (b := b) hQ ((bndR_mono hi.le).trans hN))
    [.var 0, .var 1, .var 2, .var 3, .var 9, .var 4, .var 5, .var 6, .var 7, .var 8] rfl rfl (by simp [envG])
    (by simp [Atom.WS]) ?_ (fun _ h => h) (by simp [argsLmax, Atom.lmax])
  simp [argVals, Atom.ev, envG, envR]

end RowsTwin

end RandomSubcubic

end LinearQuerySynthesis

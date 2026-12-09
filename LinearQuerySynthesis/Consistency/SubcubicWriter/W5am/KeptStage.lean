import LinearQuerySynthesis.Consistency.SubcubicWriter.W5am.Lib

set_option autoImplicit false

/-!
# Opaque-environment arithmetic stages for `KeptMain`

Each helper transforms an opaque environment `E` of fixed length by a small chain of scalar binds
and heap reads (`stage1AP`, `stage1BP`, `stage2AP`, `stage2BP`, `stage2CP`, `divAddP`, `divSubAddP`),
so downstream assembly never unfolds `partArgs` inside nested binders.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace KeptTwin

open IBC IBC.LP SLC TwinRC TW5 ConnTwin

theorem shiftP1 {E : List ℤ} {H : Mem → Prop} {k : ℕ} {T : LProg} {v : List ℤ} {w b : ℕ}
    (hk : E.length = k) (hT : IsTwin T k (Pin E H) (fun _ _ => v) (fun _ => w) (fun _ => b)) (t : ℤ) :
    IsTwin (shiftP T k 1) (k + 1) (Pin (E ++ [t]) H) (fun _ _ => v) (fun _ => w) (fun _ => b) where
  ws := ws_shiftP hT.ws
  run ys m _ hp := by
    obtain ⟨rfl, hm⟩ := hp; rw [run_shiftP T hk (by simp) m]; exact hT.run E m hk ⟨rfl, hm⟩
  work ys m _ hp := by
    obtain ⟨rfl, hm⟩ := hp; rw [work_shiftP T hk (by simp) m]; exact hT.work E m hk ⟨rfl, hm⟩
  fits Z ys m _ hp hZ hE hM h1 := by
    obtain ⟨rfl, hm⟩ := hp
    rw [fits_shiftP T hk (by simp) Z m, run_shiftP T hk (by simp) m]
    exact hT.fits Z E m hk ⟨rfl, hm⟩ hZ (fun x hx => hE x (List.mem_append_left _ hx)) hM h1

theorem countShiftP {E : List ℤ} {H : Mem → Prop} {k : ℕ} {p body : LProg} {v u : List ℤ} {wp bp wb bb : ℕ}
    (hH : HM H) (hk : E.length = k)
    (hp : IsTwin p k (Pin E H) (fun _ _ => v) (fun _ => wp) (fun _ => bp))
    (hb : IsTwin body (k + 1) (Pin (E ++ [(v.length : ℤ)]) H) (fun _ _ => u) (fun _ => wb) (fun _ => bb)) :
    IsTwin (.count (shiftP p k 1) body) k (Pin E H) (fun _ _ => u) (fun _ => 4 + wp + wb) (fun _ => max bp bb) :=
  countP hH hk (shiftP1 hk hp) hb

private theorem getD_app_left {E l : List ℤ} {k j : ℕ} (hLen : E.length = k) (hj : j < k) :
    (E ++ l).getD j 0 = E.getD j 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]

private theorem getD_app_right {E l : List ℤ} {k j : ℕ} (hLen : E.length = k) :
    (E ++ l).getD (k + j) 0 = l.getD j 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by omega), hLen, Nat.add_sub_cancel_left]

/-! ## Stage 1A: `S_A` and `ePow` (levels 27 → 34) -/

def stage1AP (body : LProg) : LProg :=
  .bind .add (av 20) (av 8) <|
  .bind .add (av 27) (av 3) <|
  .bind .add (av 28) (al 10) <|
  .bind .add (av 29) (av 6) <|
  .bind .mul (al 5) (av 30) <|
  .bind .add (av 31) (av 5) <|
  .bind .add (av 32) (al 1) <|
  body

theorem stage1A_twin {E : List ℤ} {H : Mem → Prop} {body : LProg} {out : List ℤ} {wB bB cap : ℕ}
    {L K₁ K₂ Bbits D : ℕ} (hLen : E.length = 27)
    (he3 : E.getD 3 0 = (L : ℤ)) (he5 : E.getD 5 0 = (K₁ : ℤ)) (he6 : E.getD 6 0 = (K₂ : ℤ))
    (he8 : E.getD 8 0 = (Bbits : ℤ)) (he20 : E.getD 20 0 = (D : ℤ))
    (hcap : cap.size ≤ bB)
    (hlim : 5 * (D + Bbits + L + 10 + K₂) + K₁ + 1 ≤ cap)
    (hb : IsTwin body 34 (Pin (E ++ [((D + Bbits : ℕ) : ℤ), ((D + Bbits + L : ℕ) : ℤ),
      ((D + Bbits + L + 10 : ℕ) : ℤ), ((D + Bbits + L + 10 + K₂ : ℕ) : ℤ),
      ((5 * (D + Bbits + L + 10 + K₂) : ℕ) : ℤ), ((5 * (D + Bbits + L + 10 + K₂) + K₁ : ℕ) : ℤ),
      ((5 * (D + Bbits + L + 10 + K₂) + K₁ + 1 : ℕ) : ℤ)]) H)
      (fun _ _ => out) (fun _ => wB) (fun _ => bB)) :
    IsTwin (stage1AP body) 27 (Pin E H) (fun _ _ => out) (fun _ => wB + 7) (fun _ => bB) := by
  apply weakC (pre := Pin E H) (v := out)
  · unfold stage1AP
    apply bindP (s := ((D + Bbits : ℕ) : ℤ)) (bV := cap.size)
    · simp [Atom.WS]
    · simp [Atom.WS]
    · exact hLen
    · show Op.app .add (E.getD 20 0) (E.getD 8 0) = _; rw [he20, he8]; exact op_add _ _
    · exact fit_sz (y := cap) (c := 0) (by omega)
    apply bindP (s := ((D + Bbits + L : ℕ) : ℤ)) (bV := cap.size)
    · simp [Atom.WS]
    · simp [Atom.WS]
    · simp [hLen]
    · show Op.app .add ((E ++ _).getD (27 + 0) 0) ((E ++ _).getD 3 0) = _
      rw [getD_app_right hLen, getD_app_left hLen (by omega), he3]; exact op_add _ _
    · exact fit_sz (y := cap) (c := 0) (by omega)
    apply bindP (s := ((D + Bbits + L + 10 : ℕ) : ℤ)) (bV := cap.size)
    · simp [Atom.WS]
    · trivial
    · simp [hLen]
    · show Op.app .add (((E ++ _) ++ _).getD (27 + 1) 0) 10 = _
      simp only [List.append_assoc]; rw [getD_app_right hLen]; exact op_add _ 10
    · exact fit_sz (y := cap) (c := 0) (by omega)
    apply bindP (s := ((D + Bbits + L + 10 + K₂ : ℕ) : ℤ)) (bV := cap.size)
    · simp [Atom.WS]
    · simp [Atom.WS]
    · simp [hLen]
    · show Op.app .add ((((E ++ _) ++ _) ++ _).getD (27 + 2) 0) ((((E ++ _) ++ _) ++ _).getD 6 0) = _
      simp only [List.append_assoc]; rw [getD_app_right hLen, getD_app_left hLen (by omega), he6]; exact op_add _ _
    · exact fit_sz (y := cap) (c := 0) (by omega)
    apply bindP (s := ((5 * (D + Bbits + L + 10 + K₂) : ℕ) : ℤ)) (bV := cap.size)
    · trivial
    · simp [Atom.WS]
    · simp [hLen]
    · show Op.app .mul 5 (((((E ++ _) ++ _) ++ _) ++ _).getD (27 + 3) 0) = _
      simp only [List.append_assoc]; rw [getD_app_right hLen]; exact op_mul 5 _
    · exact fit_sz (y := cap) (c := 0) (by omega)
    apply bindP (s := ((5 * (D + Bbits + L + 10 + K₂) + K₁ : ℕ) : ℤ)) (bV := cap.size)
    · simp [Atom.WS]
    · simp [Atom.WS]
    · simp [hLen]
    · show Op.app .add ((((((E ++ _) ++ _) ++ _) ++ _) ++ _).getD (27 + 4) 0)
        ((((((E ++ _) ++ _) ++ _) ++ _) ++ _).getD 5 0) = _
      simp only [List.append_assoc]; rw [getD_app_right hLen, getD_app_left hLen (by omega), he5]; exact op_add _ _
    · exact fit_sz (y := cap) (c := 0) (by omega)
    apply bindP (s := ((5 * (D + Bbits + L + 10 + K₂) + K₁ + 1 : ℕ) : ℤ)) (bV := cap.size)
    · simp [Atom.WS]
    · trivial
    · simp [hLen]
    · show Op.app .add (((((((E ++ _) ++ _) ++ _) ++ _) ++ _) ++ _).getD (27 + 5) 0) 1 = _
      simp only [List.append_assoc]; rw [getD_app_right hLen]; exact op_add _ 1
    · exact fit_sz (y := cap) (c := 0) hlim
    exact rePin (by simp [List.append_assoc]) hb
  · exact fun _ _ _ hp => hp
  · rfl
  · omega
  · simp only [max_le_iff]; omega

/-! ## Stage 1B: read `2^K₁`, `2^K₂`, `2^Bbits` from `aPow` (levels 37 → 43) -/

def stage1BP (body : LProg) : LProg :=
  .bind .add (av 36) (av 5) <| .hget (av 37) <|
  .bind .add (av 36) (av 6) <| .hget (av 39) <|
  .bind .add (av 36) (av 8) <| .hget (av 41) <|
  body

theorem stage1B_twin {E : List ℤ} {H : Mem → Prop} {body : LProg} {out : List ℤ} {wB bB : ℕ}
    {K₁ K₂ Bbits aPow nPow : ℕ} (hLen : E.length = 37)
    (he5 : E.getD 5 0 = (K₁ : ℤ)) (he6 : E.getD 6 0 = (K₂ : ℤ)) (he8 : E.getD 8 0 = (Bbits : ℤ))
    (he36 : E.getD 36 0 = (aPow : ℤ))
    (hPow : ∀ m, H m → HeapAt m aPow (encL ((List.range nPow).map (2 ^ ·))))
    (h1 : K₁ < nPow) (h2 : K₂ < nPow) (h3 : Bbits < nPow)
    (hb : IsTwin body 43 (Pin (E ++ [((aPow + K₁ : ℕ) : ℤ), ((2 ^ K₁ : ℕ) : ℤ),
      ((aPow + K₂ : ℕ) : ℤ), ((2 ^ K₂ : ℕ) : ℤ), ((aPow + Bbits : ℕ) : ℤ), ((2 ^ Bbits : ℕ) : ℤ)]) H)
      (fun _ _ => out) (fun _ => wB) (fun _ => bB)) :
    IsTwin (stage1BP body) 37 (Pin E H) (fun _ _ => out) (fun _ => wB + 9) (fun _ => bB) := by
  have hp : ∀ (j : ℕ), j < nPow → ∀ m, H m → aPow + j < m.heap.length ∧ m.heap.getD (aPow + j) 0 = ((2 ^ j : ℕ) : ℤ) := by
    intro j hj m hm
    have hgt := hget_encL (hPow m hm) (j := j) (by simp; omega)
    rw [pow_getD' hj] at hgt
    exact hgt
  apply weakC (pre := Pin E H) (v := out)
  · unfold stage1BP
    apply bindP (s := ((aPow + K₁ : ℕ) : ℤ)) (bV := 0)
    · simp [Atom.WS]
    · simp [Atom.WS]
    · exact hLen
    · show Op.app .add (E.getD 36 0) (E.getD 5 0) = _; rw [he36, he5]; exact op_add _ _
    · exact fit_addr (fun m hm => (hp K₁ h1 m hm).1)
    apply hgetP (s := ((2 ^ K₁ : ℕ) : ℤ))
    · simp [Atom.WS]
    · simp [hLen]
    · intro m hm
      have ev : (av 37).ev (E ++ [((aPow + K₁ : ℕ) : ℤ)]) = ((aPow + K₁ : ℕ) : ℤ) := by
        show (E ++ _).getD (37 + 0) 0 = _; rw [getD_app_right hLen]; rfl
      rw [ev, Int.toNat_natCast]; exact hp K₁ h1 m hm
    apply bindP (s := ((aPow + K₂ : ℕ) : ℤ)) (bV := 0)
    · simp [Atom.WS]
    · simp [Atom.WS]
    · simp [hLen]
    · show Op.app .add (((E ++ _) ++ _).getD 36 0) (((E ++ _) ++ _).getD 6 0) = _
      simp only [List.append_assoc]; rw [getD_app_left hLen (by omega), getD_app_left hLen (by omega), he36, he6]
      exact op_add _ _
    · exact fit_addr (fun m hm => (hp K₂ h2 m hm).1)
    apply hgetP (s := ((2 ^ K₂ : ℕ) : ℤ))
    · simp [Atom.WS]
    · simp [hLen]
    · intro m hm
      simp only [Atom.ev, List.append_assoc]
      rw [show 39 = 37 + 2 from rfl, getD_app_right hLen]
      simpa using hp K₂ h2 m hm
    apply bindP (s := ((aPow + Bbits : ℕ) : ℤ)) (bV := 0)
    · simp [Atom.WS]
    · simp [Atom.WS]
    · simp [hLen]
    · show Op.app .add (((((E ++ _) ++ _) ++ _) ++ _).getD 36 0) (((((E ++ _) ++ _) ++ _) ++ _).getD 8 0) = _
      simp only [List.append_assoc]; rw [getD_app_left hLen (by omega), getD_app_left hLen (by omega), he36, he8]
      exact op_add _ _
    · exact fit_addr (fun m hm => (hp Bbits h3 m hm).1)
    apply hgetP (s := ((2 ^ Bbits : ℕ) : ℤ))
    · simp [Atom.WS]
    · simp [hLen]
    · intro m hm
      simp only [Atom.ev, List.append_assoc]
      rw [show 41 = 37 + 4 from rfl, getD_app_right hLen]
      simpa using hp Bbits h3 m hm
    exact rePin (by simp [List.append_assoc]) hb
  · exact fun _ _ _ hp => hp
  · rfl
  · omega
  · simp only [max_le_iff]; omega

/-! ## Stage 2A: read divisors & moduli (levels 43 → 52) -/

def stage2AP (body : LProg) : LProg :=
  .bind .add (av 16) (av 3) <|
  .bind .div (av 23) (av 43) <|
  .bind .mul (av 40) (av 38) <|
  .bind .mul (av 38) (av 45) <|
  .bind .mul (av 46) (av 7) <|
  .bind .mul (av 47) (al 2) <|
  .bind .mul (av 22) (av 48) <|
  .bind .mul (av 49) (av 7) <|
  .bind .mul (av 50) (av 45) <|
  body

theorem stage2A_twin {E : List ℤ} {H : Mem → Prop} {body : LProg} {out : List ℤ} {wB bB cap : ℕ}
    {L Q k' ci ci' pK1 pK2 : ℕ} (hLen : E.length = 43)
    (he3 : E.getD 3 0 = (L : ℤ)) (he7 : E.getD 7 0 = (Q : ℤ)) (he16 : E.getD 16 0 = (k' : ℤ))
    (he22 : E.getD 22 0 = (ci : ℤ)) (he23 : E.getD 23 0 = (ci' : ℤ))
    (he38 : E.getD 38 0 = (pK1 : ℤ)) (he40 : E.getD 40 0 = (pK2 : ℤ))
    (hcap : cap.size ≤ bB)
    (h1 : k' + L ≤ cap) (h2 : ci' / (k' + L) ≤ cap)
    (h3 : pK2 * pK1 ≤ cap) (h4 : pK1 * (pK2 * pK1) ≤ cap)
    (h5 : pK1 * (pK2 * pK1) * Q ≤ cap) (h6 : pK1 * (pK2 * pK1) * Q * 2 ≤ cap)
    (h7 : ci * (pK1 * (pK2 * pK1) * Q * 2) ≤ cap)
    (h8 : ci * (pK1 * (pK2 * pK1) * Q * 2) * Q ≤ cap)
    (h9 : ci * (pK1 * (pK2 * pK1) * Q * 2) * Q * (pK2 * pK1) ≤ cap)
    (hb : IsTwin body 52 (Pin (E ++ [((k' + L : ℕ) : ℤ), ((ci' / (k' + L) : ℕ) : ℤ),
      ((pK2 * pK1 : ℕ) : ℤ), ((pK1 * (pK2 * pK1) : ℕ) : ℤ),
      ((pK1 * (pK2 * pK1) * Q : ℕ) : ℤ), ((pK1 * (pK2 * pK1) * Q * 2 : ℕ) : ℤ),
      ((ci * (pK1 * (pK2 * pK1) * Q * 2) : ℕ) : ℤ),
      ((ci * (pK1 * (pK2 * pK1) * Q * 2) * Q : ℕ) : ℤ),
      ((ci * (pK1 * (pK2 * pK1) * Q * 2) * Q * (pK2 * pK1) : ℕ) : ℤ)]) H)
      (fun _ _ => out) (fun _ => wB) (fun _ => bB)) :
    IsTwin (stage2AP body) 43 (Pin E H) (fun _ _ => out) (fun _ => wB + 9) (fun _ => bB) := by
  apply weakC (pre := Pin E H) (v := out)
  · unfold stage2AP
    apply bindP (s := ((k' + L : ℕ) : ℤ)) (bV := cap.size)
    · simp [Atom.WS]
    · simp [Atom.WS]
    · exact hLen
    · show Op.app .add (E.getD 16 0) (E.getD 3 0) = _; rw [he16, he3]; exact op_add _ _
    · exact fit_sz (y := cap) (c := 0) h1
    apply bindP (s := ((ci' / (k' + L) : ℕ) : ℤ)) (bV := cap.size)
    · simp [Atom.WS]
    · simp [Atom.WS]
    · simp [hLen]
    · show Op.app .div ((E ++ _).getD 23 0) ((E ++ _).getD (43 + 0) 0) = _
      rw [getD_app_left hLen (by omega), he23, getD_app_right hLen]; exact op_div _ _
    · exact fit_sz (y := cap) (c := 0) h2
    apply bindP (s := ((pK2 * pK1 : ℕ) : ℤ)) (bV := cap.size)
    · simp [Atom.WS]
    · simp [Atom.WS]
    · simp [hLen]
    · show Op.app .mul (((E ++ _) ++ _).getD 40 0) (((E ++ _) ++ _).getD 38 0) = _
      simp only [List.append_assoc]; rw [getD_app_left hLen (by omega), getD_app_left hLen (by omega), he40, he38]
      exact op_mul _ _
    · exact fit_sz (y := cap) (c := 0) h3
    apply bindP (s := ((pK1 * (pK2 * pK1) : ℕ) : ℤ)) (bV := cap.size)
    · simp [Atom.WS]
    · simp [Atom.WS]
    · simp [hLen]
    · show Op.app .mul ((((E ++ _) ++ _) ++ _).getD 38 0) ((((E ++ _) ++ _) ++ _).getD (43 + 2) 0) = _
      simp only [List.append_assoc]; rw [getD_app_left hLen (by omega), he38, getD_app_right hLen]
      exact op_mul _ _
    · exact fit_sz (y := cap) (c := 0) h4
    apply bindP (s := ((pK1 * (pK2 * pK1) * Q : ℕ) : ℤ)) (bV := cap.size)
    · simp [Atom.WS]
    · simp [Atom.WS]
    · simp [hLen]
    · show Op.app .mul (((((E ++ _) ++ _) ++ _) ++ _).getD (43 + 3) 0)
        (((((E ++ _) ++ _) ++ _) ++ _).getD 7 0) = _
      simp only [List.append_assoc]; rw [getD_app_right hLen, getD_app_left hLen (by omega), he7]
      exact op_mul _ _
    · exact fit_sz (y := cap) (c := 0) h5
    apply bindP (s := ((pK1 * (pK2 * pK1) * Q * 2 : ℕ) : ℤ)) (bV := cap.size)
    · simp [Atom.WS]
    · trivial
    · simp [hLen]
    · show Op.app .mul ((((((E ++ _) ++ _) ++ _) ++ _) ++ _).getD (43 + 4) 0) 2 = _
      simp only [List.append_assoc]; rw [getD_app_right hLen]; exact op_mul _ 2
    · exact fit_sz (y := cap) (c := 0) h6
    apply bindP (s := ((ci * (pK1 * (pK2 * pK1) * Q * 2) : ℕ) : ℤ)) (bV := cap.size)
    · simp [Atom.WS]
    · simp [Atom.WS]
    · simp [hLen]
    · show Op.app .mul (((((((E ++ _) ++ _) ++ _) ++ _) ++ _) ++ _).getD 22 0)
        (((((((E ++ _) ++ _) ++ _) ++ _) ++ _) ++ _).getD (43 + 5) 0) = _
      simp only [List.append_assoc]; rw [getD_app_left hLen (by omega), he22, getD_app_right hLen]
      exact op_mul _ _
    · exact fit_sz (y := cap) (c := 0) h7
    apply bindP (s := ((ci * (pK1 * (pK2 * pK1) * Q * 2) * Q : ℕ) : ℤ)) (bV := cap.size)
    · simp [Atom.WS]
    · simp [Atom.WS]
    · simp [hLen]
    · show Op.app .mul ((((((((E ++ _) ++ _) ++ _) ++ _) ++ _) ++ _) ++ _).getD (43 + 6) 0)
        ((((((((E ++ _) ++ _) ++ _) ++ _) ++ _) ++ _) ++ _).getD 7 0) = _
      simp only [List.append_assoc]; rw [getD_app_right hLen, getD_app_left hLen (by omega), he7]
      exact op_mul _ _
    · exact fit_sz (y := cap) (c := 0) h8
    apply bindP (s := ((ci * (pK1 * (pK2 * pK1) * Q * 2) * Q * (pK2 * pK1) : ℕ) : ℤ)) (bV := cap.size)
    · simp [Atom.WS]
    · simp [Atom.WS]
    · simp [hLen]
    · show Op.app .mul (((((((((E ++ _) ++ _) ++ _) ++ _) ++ _) ++ _) ++ _) ++ _).getD (43 + 7) 0)
        (((((((((E ++ _) ++ _) ++ _) ++ _) ++ _) ++ _) ++ _) ++ _).getD (43 + 2) 0) = _
      simp only [List.append_assoc]; rw [getD_app_right hLen, getD_app_right hLen]; exact op_mul _ _
    · exact fit_sz (y := cap) (c := 0) h9
    exact rePin (by simp [List.append_assoc]) hb
  · exact fun _ _ _ hp => hp
  · rfl
  · omega
  · simp only [max_le_iff]; omega

/-! ## Stage 2B: `dd`, `bigA`, `W + 2` (levels 52 → 61) -/

def stage2BP (body : LProg) : LProg :=
  .bind .add (av 3) (al 1) <|
  .bind .mul (av 52) (av 15) <|
  .bind .add (av 7) (av 38) <|
  .bind .add (av 54) (av 42) <|
  .bind .mul (al 2) (av 53) <|
  .bind .add (av 55) (av 56) <|
  .bind .add (av 57) (av 43) <|
  .bind .add (av 58) (al 1) <|
  .bind .add (av 19) (al 2) <|
  body

theorem stage2B_twin {E : List ℤ} {H : Mem → Prop} {body : LProg} {out : List ℤ} {wB bB cap : ℕ}
    {L Q k W pK1 pB M0 : ℕ} (hLen : E.length = 52)
    (he3 : E.getD 3 0 = (L : ℤ)) (he7 : E.getD 7 0 = (Q : ℤ)) (he15 : E.getD 15 0 = (k : ℤ))
    (he19 : E.getD 19 0 = (W : ℤ)) (he38 : E.getD 38 0 = (pK1 : ℤ)) (he42 : E.getD 42 0 = (pB : ℤ))
    (he43 : E.getD 43 0 = (M0 : ℤ))
    (hcap : cap.size ≤ bB)
    (hL : L + 1 ≤ cap) (hbig : Q + pK1 + pB + 2 * ((L + 1) * k) + M0 + 1 ≤ cap) (hW2 : W + 2 ≤ cap)
    (hb : IsTwin body 61 (Pin (E ++ [((L + 1 : ℕ) : ℤ), (((L + 1) * k : ℕ) : ℤ),
      ((Q + pK1 : ℕ) : ℤ), ((Q + pK1 + pB : ℕ) : ℤ), ((2 * ((L + 1) * k) : ℕ) : ℤ),
      ((Q + pK1 + pB + 2 * ((L + 1) * k) : ℕ) : ℤ),
      ((Q + pK1 + pB + 2 * ((L + 1) * k) + M0 : ℕ) : ℤ),
      ((Q + pK1 + pB + 2 * ((L + 1) * k) + M0 + 1 : ℕ) : ℤ), ((W + 2 : ℕ) : ℤ)]) H)
      (fun _ _ => out) (fun _ => wB) (fun _ => bB)) :
    IsTwin (stage2BP body) 52 (Pin E H) (fun _ _ => out) (fun _ => wB + 9) (fun _ => bB) := by
  apply weakC (pre := Pin E H) (v := out)
  · unfold stage2BP
    apply bindP (s := ((L + 1 : ℕ) : ℤ)) (bV := cap.size)
    · simp [Atom.WS]
    · trivial
    · exact hLen
    · show Op.app .add (E.getD 3 0) 1 = _; rw [he3]; exact op_add L 1
    · exact fit_sz (y := cap) (c := 0) hL
    apply bindP (s := (((L + 1) * k : ℕ) : ℤ)) (bV := cap.size)
    · simp [Atom.WS]
    · simp [Atom.WS]
    · simp [hLen]
    · show Op.app .mul ((E ++ _).getD (52 + 0) 0) ((E ++ _).getD 15 0) = _
      rw [getD_app_right hLen, getD_app_left hLen (by omega), he15]; exact op_mul _ _
    · exact fit_sz (y := cap) (c := 0) (by omega)
    apply bindP (s := ((Q + pK1 : ℕ) : ℤ)) (bV := cap.size)
    · simp [Atom.WS]
    · simp [Atom.WS]
    · simp [hLen]
    · show Op.app .add (((E ++ _) ++ _).getD 7 0) (((E ++ _) ++ _).getD 38 0) = _
      simp only [List.append_assoc]; rw [getD_app_left hLen (by omega), getD_app_left hLen (by omega), he7, he38]
      exact op_add _ _
    · exact fit_sz (y := cap) (c := 0) (by omega)
    apply bindP (s := ((Q + pK1 + pB : ℕ) : ℤ)) (bV := cap.size)
    · simp [Atom.WS]
    · simp [Atom.WS]
    · simp [hLen]
    · show Op.app .add ((((E ++ _) ++ _) ++ _).getD (52 + 2) 0) ((((E ++ _) ++ _) ++ _).getD 42 0) = _
      simp only [List.append_assoc]; rw [getD_app_right hLen, getD_app_left hLen (by omega), he42]; exact op_add _ _
    · exact fit_sz (y := cap) (c := 0) (by omega)
    apply bindP (s := ((2 * ((L + 1) * k) : ℕ) : ℤ)) (bV := cap.size)
    · trivial
    · simp [Atom.WS]
    · simp [hLen]
    · show Op.app .mul 2 (((((E ++ _) ++ _) ++ _) ++ _).getD (52 + 1) 0) = _
      simp only [List.append_assoc]; rw [getD_app_right hLen]; exact op_mul 2 _
    · exact fit_sz (y := cap) (c := 0) (by omega)
    apply bindP (s := ((Q + pK1 + pB + 2 * ((L + 1) * k) : ℕ) : ℤ)) (bV := cap.size)
    · simp [Atom.WS]
    · simp [Atom.WS]
    · simp [hLen]
    · show Op.app .add ((((((E ++ _) ++ _) ++ _) ++ _) ++ _).getD (52 + 3) 0)
        ((((((E ++ _) ++ _) ++ _) ++ _) ++ _).getD (52 + 4) 0) = _
      simp only [List.append_assoc]; rw [getD_app_right hLen, getD_app_right hLen]; exact op_add _ _
    · exact fit_sz (y := cap) (c := 0) (by omega)
    apply bindP (s := ((Q + pK1 + pB + 2 * ((L + 1) * k) + M0 : ℕ) : ℤ)) (bV := cap.size)
    · simp [Atom.WS]
    · simp [Atom.WS]
    · simp [hLen]
    · show Op.app .add (((((((E ++ _) ++ _) ++ _) ++ _) ++ _) ++ _).getD (52 + 5) 0)
        (((((((E ++ _) ++ _) ++ _) ++ _) ++ _) ++ _).getD 43 0) = _
      simp only [List.append_assoc]; rw [getD_app_right hLen, getD_app_left hLen (by omega), he43]; exact op_add _ _
    · exact fit_sz (y := cap) (c := 0) (by omega)
    apply bindP (s := ((Q + pK1 + pB + 2 * ((L + 1) * k) + M0 + 1 : ℕ) : ℤ)) (bV := cap.size)
    · simp [Atom.WS]
    · trivial
    · simp [hLen]
    · show Op.app .add ((((((((E ++ _) ++ _) ++ _) ++ _) ++ _) ++ _) ++ _).getD (52 + 6) 0) 1 = _
      simp only [List.append_assoc]; rw [getD_app_right hLen]; exact op_add _ 1
    · exact fit_sz (y := cap) (c := 0) hbig
    apply bindP (s := ((W + 2 : ℕ) : ℤ)) (bV := cap.size)
    · simp [Atom.WS]
    · trivial
    · simp [hLen]
    · show Op.app .add (((((((((E ++ _) ++ _) ++ _) ++ _) ++ _) ++ _) ++ _) ++ _).getD 19 0) 2 = _
      simp only [List.append_assoc]; rw [getD_app_left hLen (by omega), he19]; exact op_add W 2
    · exact fit_sz (y := cap) (c := 0) hW2
    exact rePin (by simp [List.append_assoc]) hb
  · exact fun _ _ _ hp => hp
  · rfl
  · omega
  · simp only [max_le_iff]; omega

/-! ## Stage 2C: `aa`, `WL`, `wd`, `2^aa`, `2^(5*aa)` (levels 63 → 73) -/

def stage2CP (body : LProg) : LProg :=
  .bind .add (av 61) (av 6) <|
  .bind .mul (al 5) (av 63) <|
  .bind .add (av 64) (al 3) <|
  .bind .mul (av 65) (al 200) <|
  .bind .add (av 66) (al 4) <|
  .bind .add (av 5) (av 6) <|
  .bind .add (av 36) (av 63) <| .hget (av 69) <|
  .bind .add (av 36) (av 64) <| .hget (av 71) <|
  body

theorem stage2C_twin {E : List ℤ} {H : Mem → Prop} {body : LProg} {out : List ℤ} {wB bB cap : ℕ}
    {K₁ K₂ aPow nPow szA : ℕ} (hLen : E.length = 63)
    (he5 : E.getD 5 0 = (K₁ : ℤ)) (he6 : E.getD 6 0 = (K₂ : ℤ))
    (he36 : E.getD 36 0 = (aPow : ℤ)) (he61 : E.getD 61 0 = (szA : ℤ))
    (hPow : ∀ m, H m → HeapAt m aPow (encL ((List.range nPow).map (2 ^ ·))))
    (h5a : 5 * (szA + K₂) < nPow)
    (hcap : cap.size ≤ bB)
    (hWL : wa (szA + K₂) ≤ cap) (hwd : K₁ + K₂ ≤ cap)
    (hb : IsTwin body 73 (Pin (E ++ [((szA + K₂ : ℕ) : ℤ), ((5 * (szA + K₂) : ℕ) : ℤ),
      ((5 * (szA + K₂) + 3 : ℕ) : ℤ), (((5 * (szA + K₂) + 3) * 200 : ℕ) : ℤ),
      ((wa (szA + K₂) : ℕ) : ℤ), ((K₁ + K₂ : ℕ) : ℤ),
      ((aPow + (szA + K₂) : ℕ) : ℤ), ((2 ^ (szA + K₂) : ℕ) : ℤ),
      ((aPow + 5 * (szA + K₂) : ℕ) : ℤ), ((2 ^ (5 * (szA + K₂)) : ℕ) : ℤ)]) H)
      (fun _ _ => out) (fun _ => wB) (fun _ => bB)) :
    IsTwin (stage2CP body) 63 (Pin E H) (fun _ _ => out) (fun _ => wB + 12) (fun _ => bB) := by
  let a := szA + K₂
  have hwa : wa a = (5 * a + 3) * 200 + 4 := rfl
  have hWL' : (5 * a + 3) * 200 + 4 ≤ cap := by rw [← hwa]; exact hWL
  have hp : ∀ (j : ℕ), j < nPow → ∀ m, H m → aPow + j < m.heap.length ∧ m.heap.getD (aPow + j) 0 = ((2 ^ j : ℕ) : ℤ) := by
    intro j hj m hm
    have hgt := hget_encL (hPow m hm) (j := j) (by simp; omega)
    rw [pow_getD' hj] at hgt
    exact hgt
  apply weakC (pre := Pin E H) (v := out)
  · unfold stage2CP
    apply bindP (s := (a : ℤ)) (bV := cap.size)
    · simp [Atom.WS]
    · simp [Atom.WS]
    · exact hLen
    · show Op.app .add (E.getD 61 0) (E.getD 6 0) = _; rw [he61, he6]; exact op_add _ _
    · exact fit_sz (y := cap) (c := 0) (by omega)
    apply bindP (s := ((5 * a : ℕ) : ℤ)) (bV := cap.size)
    · trivial
    · simp [Atom.WS]
    · simp [hLen]
    · show Op.app .mul 5 ((E ++ _).getD (63 + 0) 0) = _
      rw [getD_app_right hLen]; exact op_mul 5 a
    · exact fit_sz (y := cap) (c := 0) (by omega)
    apply bindP (s := ((5 * a + 3 : ℕ) : ℤ)) (bV := cap.size)
    · simp [Atom.WS]
    · trivial
    · simp [hLen]
    · show Op.app .add (((E ++ _) ++ _).getD (63 + 1) 0) 3 = _
      simp only [List.append_assoc]; rw [getD_app_right hLen]; exact op_add _ 3
    · exact fit_sz (y := cap) (c := 0) (by omega)
    apply bindP (s := (((5 * a + 3) * 200 : ℕ) : ℤ)) (bV := cap.size)
    · simp [Atom.WS]
    · trivial
    · simp [hLen]
    · show Op.app .mul ((((E ++ _) ++ _) ++ _).getD (63 + 2) 0) 200 = _
      simp only [List.append_assoc]; rw [getD_app_right hLen]; exact op_mul _ 200
    · exact fit_sz (y := cap) (c := 0) (by omega)
    apply bindP (s := ((wa a : ℕ) : ℤ)) (bV := cap.size)
    · simp [Atom.WS]
    · trivial
    · simp [hLen]
    · show Op.app .add (((((E ++ _) ++ _) ++ _) ++ _).getD (63 + 3) 0) 4 = _
      simp only [List.append_assoc]; rw [getD_app_right hLen]; exact op_add _ 4
    · exact fit_sz (y := cap) (c := 0) hWL
    apply bindP (s := ((K₁ + K₂ : ℕ) : ℤ)) (bV := cap.size)
    · simp [Atom.WS]
    · simp [Atom.WS]
    · simp [hLen]
    · show Op.app .add ((((((E ++ _) ++ _) ++ _) ++ _) ++ _).getD 5 0)
        ((((((E ++ _) ++ _) ++ _) ++ _) ++ _).getD 6 0) = _
      simp only [List.append_assoc]; rw [getD_app_left hLen (by omega), getD_app_left hLen (by omega), he5, he6]
      exact op_add _ _
    · exact fit_sz (y := cap) (c := 0) hwd
    apply bindP (s := ((aPow + a : ℕ) : ℤ)) (bV := 0)
    · simp [Atom.WS]
    · simp [Atom.WS]
    · simp [hLen]
    · show Op.app .add (((((((E ++ _) ++ _) ++ _) ++ _) ++ _) ++ _).getD 36 0)
        (((((((E ++ _) ++ _) ++ _) ++ _) ++ _) ++ _).getD (63 + 0) 0) = _
      simp only [List.append_assoc]; rw [getD_app_left hLen (by omega), he36, getD_app_right hLen]
      exact op_add _ _
    · exact fit_addr (fun m hm => (hp a (by omega) m hm).1)
    apply hgetP (s := ((2 ^ a : ℕ) : ℤ))
    · simp [Atom.WS]
    · simp [hLen]
    · intro m hm
      simp only [Atom.ev, List.append_assoc]
      rw [show 69 = 63 + 6 from rfl, getD_app_right hLen]
      simpa using hp a (by omega) m hm
    apply bindP (s := ((aPow + 5 * a : ℕ) : ℤ)) (bV := 0)
    · simp [Atom.WS]
    · simp [Atom.WS]
    · simp [hLen]
    · show Op.app .add (((((((((E ++ _) ++ _) ++ _) ++ _) ++ _) ++ _) ++ _) ++ _).getD 36 0)
        (((((((((E ++ _) ++ _) ++ _) ++ _) ++ _) ++ _) ++ _) ++ _).getD (63 + 1) 0) = _
      simp only [List.append_assoc]; rw [getD_app_left hLen (by omega), he36, getD_app_right hLen]
      exact op_add _ _
    · exact fit_addr (fun m hm => (hp (5 * a) h5a m hm).1)
    apply hgetP (s := ((2 ^ (5 * a) : ℕ) : ℤ))
    · simp [Atom.WS]
    · simp [hLen]
    · intro m hm
      simp only [Atom.ev, List.append_assoc]
      rw [show 71 = 63 + 8 from rfl, getD_app_right hLen]
      change (((aPow + 5 * a : ℕ) : ℤ)).toNat < m.heap.length ∧
        m.heap.getD (((aPow + 5 * a : ℕ) : ℤ)).toNat 0 = ((2 ^ (5 * a) : ℕ) : ℤ)
      rw [Int.toNat_natCast]
      exact hp (5 * a) h5a m hm
    exact rePin (by simp [a, List.append_assoc]) hb
  · exact fun _ _ _ hp => hp
  · rfl
  · omega
  · simp only [max_le_iff]; omega

/-! ## Small post-count arithmetic helpers (`divAdd` and `divSubAdd`) -/

def divAddP (k ibase : ℕ) (body : LProg) : LProg :=
  .bind .div (av k) (al 3) <| .bind .add (av ibase) (av (k + 1)) <| body

theorem divAdd_twin {E : List ℤ} {H : Mem → Prop} {body : LProg} {out : List ℤ} {k ibase wB bB cap base len : ℕ}
    (hLen : E.length = k) (hi : ibase < k) (heBase : E.getD ibase 0 = (base : ℤ))
    (hcap : cap.size ≤ bB) (hlim : base + len ≤ cap)
    (hb : IsTwin body (k + 3) (Pin (E ++ [((3 * len : ℕ) : ℤ), (len : ℤ), ((base + len : ℕ) : ℤ)]) H)
      (fun _ _ => out) (fun _ => wB) (fun _ => bB)) :
    IsTwin (divAddP k ibase body) (k + 1) (Pin (E ++ [((3 * len : ℕ) : ℤ)]) H)
      (fun _ _ => out) (fun _ => wB + 2) (fun _ => bB) := by
  apply weakC (pre := Pin (E ++ [((3 * len : ℕ) : ℤ)]) H) (v := out)
  · unfold divAddP
    apply bindP (s := (len : ℤ)) (bV := cap.size)
    · simp [Atom.WS]
    · trivial
    · simp [hLen]
    · show Op.app .div ((E ++ _).getD (k + 0) 0) 3 = _
      rw [getD_app_right hLen]; show ((3 * len : ℕ) : ℤ) / 3 = _; push_cast; omega
    · exact fit_sz (y := cap) (c := 0) (by omega)
    apply bindP (s := ((base + len : ℕ) : ℤ)) (bV := cap.size)
    · simp [Atom.WS]; omega
    · simp [Atom.WS]
    · simp [hLen]
    · show Op.app .add (((E ++ _) ++ _).getD ibase 0) (((E ++ _) ++ _).getD (k + 1) 0) = _
      rw [List.append_assoc, getD_app_left hLen hi, heBase, getD_app_right hLen]; exact op_add _ _
    · exact fit_sz (y := cap) (c := 0) hlim
    exact rePin (by simp [List.append_assoc]) hb
  · exact fun _ _ _ hp => hp
  · rfl
  · omega
  · simp only [max_le_iff]; omega

def divSubAddP (k ibase : ℕ) (body : LProg) : LProg :=
  .bind .div (av k) (al 3) <| .bind .sub (av (k + 1)) (al 1) <| .bind .add (av ibase) (av (k + 1)) <| body

theorem divSubAdd_twin {E : List ℤ} {H : Mem → Prop} {body : LProg} {out : List ℤ} {k ibase wB bB cap base len : ℕ}
    (hLen : E.length = k) (hi : ibase < k) (heBase : E.getD ibase 0 = (base : ℤ))
    (hlen1 : 1 ≤ len) (hcap : cap.size ≤ bB) (hlim : base + len ≤ cap)
    (hb : IsTwin body (k + 4)
      (Pin (E ++ [((3 * len : ℕ) : ℤ), (len : ℤ), ((len - 1 : ℕ) : ℤ), ((base + len : ℕ) : ℤ)]) H)
      (fun _ _ => out) (fun _ => wB) (fun _ => bB)) :
    IsTwin (divSubAddP k ibase body) (k + 1) (Pin (E ++ [((3 * len : ℕ) : ℤ)]) H)
      (fun _ _ => out) (fun _ => wB + 3) (fun _ => bB) := by
  apply weakC (pre := Pin (E ++ [((3 * len : ℕ) : ℤ)]) H) (v := out)
  · unfold divSubAddP
    apply bindP (s := (len : ℤ)) (bV := cap.size)
    · simp [Atom.WS]
    · trivial
    · simp [hLen]
    · show Op.app .div ((E ++ _).getD (k + 0) 0) 3 = _
      rw [getD_app_right hLen]; show ((3 * len : ℕ) : ℤ) / 3 = _; push_cast; omega
    · exact fit_sz (y := cap) (c := 0) (by omega)
    apply bindP (s := ((len - 1 : ℕ) : ℤ)) (bV := cap.size)
    · simp [Atom.WS]
    · trivial
    · simp [hLen]
    · show Op.app .sub (((E ++ _) ++ _).getD (k + 1) 0) 1 = _
      rw [List.append_assoc, getD_app_right hLen]; exact op_sub hlen1
    · exact fit_sz (y := cap) (c := 0) (by omega)
    apply bindP (s := ((base + len : ℕ) : ℤ)) (bV := cap.size)
    · simp [Atom.WS]; omega
    · simp [Atom.WS]
    · simp [hLen]
    · show Op.app .add ((((E ++ _) ++ _) ++ _).getD ibase 0) ((((E ++ _) ++ _) ++ _).getD (k + 1) 0) = _
      simp only [List.append_assoc]; rw [getD_app_left hLen hi, heBase, getD_app_right hLen]; exact op_add _ _
    · exact fit_sz (y := cap) (c := 0) hlim
    exact rePin (by simp [List.append_assoc]) hb
  · exact fun _ _ _ hp => hp
  · rfl
  · omega
  · simp only [max_le_iff]; omega


end KeptTwin

end RandomSubcubic

end LinearQuerySynthesis

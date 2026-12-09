import LinearQuerySynthesis.Consistency.SubcubicWriter.W5o.ProgI

set_option autoImplicit false

/-!
# Kernel let-program emission twin (`prog_twin_proved`)

Proves `prog_twin_proved` for the zeroed kernel let-program `prog0`.
Also collects reusable kernel-parameter bounds (`kd_eq`, `kW_eq`, `kd_ge`, `kD_lt_pow`, `outBase_kb`,
`kWork_ge`) used by `GatesT` and `KOutT`.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace KernelTwin

open IBC IBC.LP Bilinear BilinearEmit ComplexWireChain

/-! ## Kernel parameter bounds -/

theorem kd_eq (K : Kernel) :
    kd K = 2 * (2 * K.w + 3 * (K.s * K.h)) + (1 + K.r + K.k + K.k * K.k) * K.C + (3 * K.q.den) * K.h + 4 := by
  simp only [kd, ExactProduct.divideBits, BooleanLower.bitWidth, BooleanLower.guard]
  ring

theorem kW_eq (K : Kernel) : K.W = 11 * kd K + 1 := rfl

theorem kd_ge (K : Kernel) :
    4 ≤ kd K ∧ 3 * K.h + 1 ≤ kd K ∧ K.C ≤ kd K ∧ K.w ≤ kd K ∧ K.s * K.h ≤ kd K := by
  have hden := K.q.den_pos
  have hk := K.hk
  have hr := K.hr
  rw [kd_eq]
  refine ⟨by omega, by nlinarith, by nlinarith, by omega, by omega⟩

theorem kW_ge (K : Kernel) : 45 ≤ K.W ∧ K.h + 1 ≤ K.W ∧ 5 * kd K + 1 ≤ K.W := by
  have h := kd_ge K
  rw [kW_eq]; omega

theorem kD_lt_pow (K : Kernel) : kD K < 2 ^ kd K := by
  unfold kD ExactProduct.denominator
  have h1 : K.q.den < 2 ^ K.q.den := Nat.lt_two_pow_self
  have h2 : K.q.den ^ (3 * K.h) ≤ (2 ^ K.q.den) ^ (3 * K.h) := Nat.pow_le_pow_left h1.le _
  rw [← pow_mul] at h2
  have h3 : K.q.den * (3 * K.h) < kd K := by rw [kd_eq]; nlinarith
  exact lt_of_le_of_lt h2 (Nat.pow_lt_pow_right (by norm_num) h3)

theorem outBase_kb (K : Kernel) : outBase K.k K.r K.h (kb K) = cells K.k K.h + count K.k K.r K.h := by
  have h1 := outBase_add_cells K.k K.r K.h (kb K)
  change outBase K.k K.r K.h (kb K) + cells K.k K.h = 2 * cells K.k K.h + count K.k K.r K.h at h1
  omega

theorem kWork_ge (K : Kernel) :
    1 ≤ kWork K ∧ K.W + 1 ≤ kWork K ∧ count K.k K.r K.h + cells K.k K.h + 1 ≤ kWork K ∧
      (count K.k K.r K.h + cells K.k K.h + 1) * (K.W + 1) ≤ kWork K ∧
      (count K.k K.r K.h + cells K.k K.h + 1) * (K.W + 1) ^ 2 ≤ kWork K := by
  unfold kWork
  have hW : 1 ≤ K.W + 1 := by omega
  have hW2 : K.W + 1 ≤ (K.W + 1) ^ 2 := by nlinarith
  have hW3 : (K.W + 1) ^ 2 ≤ (K.W + 1) ^ 3 := by nlinarith
  have hN : 1 ≤ count K.k K.r K.h + cells K.k K.h + 1 := by omega
  refine ⟨by nlinarith, ?_, ?_, ?_, ?_⟩
  · calc K.W + 1 ≤ 1 * (K.W + 1) ^ 3 := by nlinarith
      _ ≤ (count K.k K.r K.h + cells K.k K.h + 1) * (K.W + 1) ^ 3 := Nat.mul_le_mul_right _ hN
  · calc count K.k K.r K.h + cells K.k K.h + 1 = (count K.k K.r K.h + cells K.k K.h + 1) * 1 := by ring
      _ ≤ (count K.k K.r K.h + cells K.k K.h + 1) * (K.W + 1) ^ 3 := Nat.mul_le_mul_left _ (by nlinarith)
  · exact Nat.mul_le_mul_left _ (le_trans hW2 hW3)
  · exact Nat.mul_le_mul_left _ hW3

def coefMax {k r : ℕ} (q : Scheme k r) : ℕ :=
  (coefTab q).foldr (fun v acc => max v.natAbs acc) 0

private theorem foldr_max_le : ∀ (l : List ℤ) (v : ℤ), v ∈ l → v.natAbs ≤ l.foldr (fun x acc => max x.natAbs acc) 0
  | [], _, h => by simp at h
  | x :: l, v, h => by
    simp only [List.mem_cons, List.foldr_cons] at h ⊢
    rcases h with rfl | h
    · exact le_max_left _ _
    · exact (foldr_max_le l v h).trans (le_max_right _ _)

theorem coefTab_abs_le {k r : ℕ} (q : Scheme k r) : ∀ v ∈ coefTab q, v.natAbs ≤ coefMax q :=
  foldr_max_le (coefTab q)

/-! ## Descent output length and last 5 entries -/

theorem descOut_len (k r h x b : ℕ) : (descOut k r h x b).length = 5 * (h + 1) := by
  unfold descOut
  rw [List.length_flatMap]
  simp [st5]; ring

theorem descOut_split (k r h x b : ℕ) :
    descOut k r h x b = (List.range h).flatMap (fun j => st5 (dS k r h x b j)) ++ st5 (dS k r h x b h) := by
  simp [descOut, List.range_succ]

theorem descOut_last5 {m : Mem} {aD k r h x b : ℕ} (hD : HeapAt m aD (descOut k r h x b)) :
    let st := dS k r h x b h
    let endD := aD + (descOut k r h x b).length
    m.heap.getD (endD - 5) 0 = (st.1 : ℤ) ∧
    m.heap.getD (endD - 4) 0 = (st.2.1 : ℤ) ∧
    m.heap.getD (endD - 3) 0 = (st.2.2.1 : ℤ) ∧
    m.heap.getD (endD - 2) 0 = (st.2.2.2.1 : ℤ) ∧
    m.heap.getD (endD - 1) 0 = (st.2.2.2.2 : ℤ) := by
  set st := dS k r h x b h
  set P := (List.range h).flatMap (fun j => st5 (dS k r h x b j))
  have hP : P.length = 5 * h := by rw [List.length_flatMap]; simp [st5]; ring
  have hsp : descOut k r h x b = P ++ st5 st := descOut_split k r h x b
  have hlen : (descOut k r h x b).length = 5 * h + 5 := by rw [descOut_len]; ring
  have aux : ∀ r' < 5, m.heap.getD (aD + (5 * h + r')) 0 = (st5 st).getD r' 0 := fun r' hr' => by
    rw [hD.2 (5 * h + r') (by omega), hsp, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by omega), hP, show 5 * h + r' - 5 * h = r' by omega,
      ← List.getD_eq_getElem?_getD]
  have e0 : aD + (descOut k r h x b).length - 5 = aD + (5 * h + 0) := by omega
  have e1 : aD + (descOut k r h x b).length - 4 = aD + (5 * h + 1) := by omega
  have e2 : aD + (descOut k r h x b).length - 3 = aD + (5 * h + 2) := by omega
  have e3 : aD + (descOut k r h x b).length - 2 = aD + (5 * h + 3) := by omega
  have e4 : aD + (descOut k r h x b).length - 1 = aD + (5 * h + 4) := by omega
  exact ⟨by rw [e0, aux 0 (by omega)]; rfl, by rw [e1, aux 1 (by omega)]; rfl,
    by rw [e2, aux 2 (by omega)]; rfl, by rw [e3, aux 3 (by omega)]; rfl,
    by rw [e4, aux 4 (by omega)]; rfl⟩

/-! ## Bilinear line body (`bilinB`) and division line body (`divB`) -/

/-- After `descP` is materialized at depth 12 (`[h, aT, aC, cnt, c, kb, obase, t5d, x, lenD, endD, aD]`),
read the last 5 values and call `emitP`. -/
def bilinBody (k r : ℕ) : LProg :=
  .bind .sub (.var 10) (.lit 5) <| .hget (.var 12) <|
  .bind .sub (.var 10) (.lit 4) <| .hget (.var 14) <|
  .bind .sub (.var 10) (.lit 3) <| .hget (.var 16) <|
  .bind .sub (.var 10) (.lit 2) <| .hget (.var 18) <|
  .bind .sub (.var 10) (.lit 1) <| .hget (.var 20) <|
  (emitP k r).call 8 22 [.var 0, .var 1, .var 2, .var 13, .var 15, .var 17, .var 19, .var 21]

/-- One bilinear line at depth 9 (`[h, aT, aC, cnt, c, kb, obase, t5d, x]`). -/
def bilinB (k r : ℕ) : LProg :=
  matP 9 (shiftP ((descP r).call 4 9 [.var 0, .var 1, .var 8, .var 5]) 9 1) (bilinBody k r)

/-- One zeroed division line at depth 9 (`[h, aT, aC, cnt, c, kb, obase, t5d, l]`). -/
def divB : LProg :=
  .bind .add (.var 6) (.var 8) <|
  TW5.outs [.lit 1, .lit 0, .lit 0, .lit 0, .lit 2, .var 9, .lit (-1), .lit 0,
    .lit 1, .lit 0, .lit 0, .lit 0, .lit 4, .lit (-2), .lit (-1), .lit 0,
    .lit 5, .lit (-1), .var 7, .lit 0, .lit 1, .lit 0, .lit 0, .lit 0,
    .lit 3, .lit (-2), .lit (-1), .lit 0, .lit 6, .lit (-1), .lit 0, .lit 0]

/-- Core program at depth 8 (`[h, aT, aC, cnt, c, kb, obase, t5d]`). -/
def progCore (k r : ℕ) : LProg := .seq (.loop (.var 3) (bilinB k r)) (.loop (.var 4) divB)

/-- Fit width for `progCore` (for a given `h`, `kb`, `obase`). -/
def coreB (k r h : ℕ) : ℕ :=
  max (emitB k r (2 * cells k h + count k r h) h) (descBw k r h (count k r h) (2 * cells k h) + 20)

theorem bilinBody_twin {k r : ℕ} (q : Scheme k r) (hk : 0 < k) (hr : 0 < r)
    (h aT aC obase t5d x : ℕ) (hx : x < count k r h) :
    IsTwin (bilinBody k r) 12
      (fun ys m => ∃ aD : ℕ, ys = [(h : ℤ), (aT : ℤ), (aC : ℤ), ((count k r h : ℕ) : ℤ),
          ((cells k h : ℕ) : ℤ), ((2 * cells k h : ℕ) : ℤ), (obase : ℤ), (t5d : ℤ), (x : ℤ),
          (((descOut k r h x (2 * cells k h)).length : ℕ) : ℤ),
          ((aD + (descOut k r h x (2 * cells k h)).length : ℕ) : ℤ), (aD : ℤ)] ∧
        HeapAt m aT (pf (levPairs k r h)) ∧ HeapAt m aC (coefTab q) ∧
        HeapAt m aD (descOut k r h x (2 * cells k h)))
      (fun _ _ => emitT q h (dS k r h x (2 * cells k h) h))
      (fun _ => 15 + emitW k r) (fun _ => coreB k r h) := by
  set b := 2 * cells k h with hb_def
  set st := dS k r h x b h with hst_def
  obtain ⟨hlv, hbx, hoa, hob, hxlt, hterm⟩ := dS_term k r h x b (by omega) hx
  set lev := st.1
  set x' := st.2.1
  set oa := st.2.2.1
  set ob := st.2.2.2.1
  set base := st.2.2.2.2
  have hY : b + x ≤ 2 * cells k h + count k r h := by omega
  have hE := emit_twin q hk hr h aT aC lev x' oa ob base (2 * cells k h + count k r h)
    hlv (hoa.trans hY) (hob.trans hY) (hbx.trans hY) hxlt hterm
  have hDL : (descOut k r h x b).length = 5 * (h + 1) := descOut_len k r h x b
  let e12 (aD : ℕ) : List ℤ :=
    [(h : ℤ), (aT : ℤ), (aC : ℤ), ((count k r h : ℕ) : ℤ), ((cells k h : ℕ) : ℤ), (b : ℤ), (obase : ℤ),
     (t5d : ℤ), (x : ℤ), ((descOut k r h x b).length : ℤ), ((aD + (descOut k r h x b).length : ℕ) : ℤ), (aD : ℤ)]
  let Q (aD : ℕ) (m : Mem) : Prop :=
    HeapAt m aT (pf (levPairs k r h)) ∧ HeapAt m aC (coefTab q) ∧ HeapAt m aD (descOut k r h x b)
  let e22 (aD : ℕ) : List ℤ := e12 aD ++
    [((aD + (descOut k r h x b).length - 5 : ℕ) : ℤ), (lev : ℤ),
     ((aD + (descOut k r h x b).length - 4 : ℕ) : ℤ), (x' : ℤ),
     ((aD + (descOut k r h x b).length - 3 : ℕ) : ℤ), (oa : ℤ),
     ((aD + (descOut k r h x b).length - 2 : ℕ) : ℤ), (ob : ℤ),
     ((aD + (descOut k r h x b).length - 1 : ℕ) : ℤ), (base : ℤ)]
  have hcall : IsTwin ((emitP k r).call 8 22 [.var 0, .var 1, .var 2, .var 13, .var 15, .var 17, .var 19, .var 21]) 22
      (fun ys m => ∃ aD, ys = e22 aD ∧ Q aD m)
      (fun _ _ => emitT q h st) (fun _ => emitW k r) (fun _ => coreB k r h) := by
    have hC := TW5.callS (k := 22) (pre := fun ys m => ∃ aD, ys = e22 aD ∧ Q aD m) hE
      [.var 0, .var 1, .var 2, .var 13, .var 15, .var 17, .var 19, .var 21] rfl (by simp [Atom.WS])
      (by
        rintro ys m - ⟨aD, rfl, hT, hC, -⟩
        refine ⟨?_, hT, hC⟩
        simp [argVals, e22, e12, Atom.ev])
    exact hC.mono (fun _ _ _ hp => hp) (fun _ _ _ _ => rfl) (fun _ => le_refl _)
      (fun _ => by simp [TW5.argsLmax, Atom.lmax, coreB])
  have hsub_lt : ∀ (aD m_len j : ℕ), aD + (descOut k r h x b).length ≤ m_len → 1 ≤ j → j ≤ 5 →
      aD + (descOut k r h x b).length - j < m_len := fun aD m_len j hm h1 h5 => by omega
  have hsub_eq : ∀ (aD j : ℕ), j ≤ 5 →
      ((aD + (descOut k r h x b).length : ℕ) : ℤ) - (j : ℤ) = ((aD + (descOut k r h x b).length - j : ℕ) : ℤ) :=
    fun aD j hj => by omega
  -- Peel back the 5 (sub + hget) pairs cleanly
  have h21 := TW5.hget (k := 21) (.var 20) (by simp [Atom.WS]) hcall
    (pre := fun ys m => ∃ aD, ys = e12 aD ++
      [((aD + (descOut k r h x b).length - 5 : ℕ) : ℤ), (lev : ℤ),
       ((aD + (descOut k r h x b).length - 4 : ℕ) : ℤ), (x' : ℤ),
       ((aD + (descOut k r h x b).length - 3 : ℕ) : ℤ), (oa : ℤ),
       ((aD + (descOut k r h x b).length - 2 : ℕ) : ℤ), (ob : ℤ),
       ((aD + (descOut k r h x b).length - 1 : ℕ) : ℤ)] ∧ Q aD m)
    (W := fun _ => 2 + emitW k r) (B := fun _ => coreB k r h)
    (by
      rintro ys m - ⟨aD, rfl, hQ⟩
      refine ⟨aD, ?_, hQ⟩
      have h5 := (descOut_last5 hQ.2.2).2.2.2.2
      simp only [e22, e12, Atom.ev, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero,
        Int.toNat_natCast, h5, base, st])
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => by omega) (fun _ _ _ _ => le_refl _)
    (by
      rintro ys m - ⟨aD, rfl, hQ⟩
      simp only [e12, Atom.ev, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero,
        Int.toNat_natCast]
      exact hsub_lt aD m.heap.length 1 hQ.2.2.1 (by omega) (by omega))
  have h20 := TW5.bind (k := 20) .sub (.var 10) (.lit 1) (by simp [Atom.WS]) (by simp [Atom.WS]) h21
    (pre := fun ys m => ∃ aD, ys = e12 aD ++
      [((aD + (descOut k r h x b).length - 5 : ℕ) : ℤ), (lev : ℤ),
       ((aD + (descOut k r h x b).length - 4 : ℕ) : ℤ), (x' : ℤ),
       ((aD + (descOut k r h x b).length - 3 : ℕ) : ℤ), (oa : ℤ),
       ((aD + (descOut k r h x b).length - 2 : ℕ) : ℤ), (ob : ℤ)] ∧ Q aD m)
    (W := fun _ => 3 + emitW k r) (B := fun _ => coreB k r h)
    (by
      rintro ys m - ⟨aD, rfl, hQ⟩
      refine ⟨aD, ?_, hQ⟩
      simp only [e12, Atom.ev, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero]
      have := hsub_eq aD 1 (by omega); simp only [Nat.cast_one] at this; rw [this])
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => by omega) (fun _ _ _ _ => le_refl _)
    (by
      rintro Z ys m - ⟨aD, rfl, hQ⟩ _ _ hM _ _
      have := hsub_lt aD m.heap.length 1 hQ.2.2.1 (by omega) (by omega)
      have := hM.2.2.2
      simp only [e12, Atom.ev, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero]
      have hs := hsub_eq aD 1 (by omega); simp only [Nat.cast_one] at hs
      rw [hs, Int.natAbs_natCast]; omega)
  have h19 := TW5.hget (k := 19) (.var 18) (by simp [Atom.WS]) h20
    (pre := fun ys m => ∃ aD, ys = e12 aD ++
      [((aD + (descOut k r h x b).length - 5 : ℕ) : ℤ), (lev : ℤ),
       ((aD + (descOut k r h x b).length - 4 : ℕ) : ℤ), (x' : ℤ),
       ((aD + (descOut k r h x b).length - 3 : ℕ) : ℤ), (oa : ℤ),
       ((aD + (descOut k r h x b).length - 2 : ℕ) : ℤ)] ∧ Q aD m)
    (W := fun _ => 5 + emitW k r) (B := fun _ => coreB k r h)
    (by
      rintro ys m - ⟨aD, rfl, hQ⟩
      refine ⟨aD, ?_, hQ⟩
      have h4 := (descOut_last5 hQ.2.2).2.2.2.1
      simp only [e12, Atom.ev, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero,
        Int.toNat_natCast, h4, ob, st])
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => by omega) (fun _ _ _ _ => le_refl _)
    (by
      rintro ys m - ⟨aD, rfl, hQ⟩
      simp only [e12, Atom.ev, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero,
        Int.toNat_natCast]
      exact hsub_lt aD m.heap.length 2 hQ.2.2.1 (by omega) (by omega))
  have h18 := TW5.bind (k := 18) .sub (.var 10) (.lit 2) (by simp [Atom.WS]) (by simp [Atom.WS]) h19
    (pre := fun ys m => ∃ aD, ys = e12 aD ++
      [((aD + (descOut k r h x b).length - 5 : ℕ) : ℤ), (lev : ℤ),
       ((aD + (descOut k r h x b).length - 4 : ℕ) : ℤ), (x' : ℤ),
       ((aD + (descOut k r h x b).length - 3 : ℕ) : ℤ), (oa : ℤ)] ∧ Q aD m)
    (W := fun _ => 6 + emitW k r) (B := fun _ => coreB k r h)
    (by
      rintro ys m - ⟨aD, rfl, hQ⟩
      refine ⟨aD, ?_, hQ⟩
      simp only [e12, Atom.ev, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero]
      have := hsub_eq aD 2 (by omega); simp only [Nat.cast_ofNat] at this; rw [this])
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => by omega) (fun _ _ _ _ => le_refl _)
    (by
      rintro Z ys m - ⟨aD, rfl, hQ⟩ _ _ hM _ _
      have := hsub_lt aD m.heap.length 2 hQ.2.2.1 (by omega) (by omega)
      have := hM.2.2.2
      simp only [e12, Atom.ev, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero]
      have hs := hsub_eq aD 2 (by omega); simp only [Nat.cast_ofNat] at hs
      rw [hs, Int.natAbs_natCast]; omega)
  have h17 := TW5.hget (k := 17) (.var 16) (by simp [Atom.WS]) h18
    (pre := fun ys m => ∃ aD, ys = e12 aD ++
      [((aD + (descOut k r h x b).length - 5 : ℕ) : ℤ), (lev : ℤ),
       ((aD + (descOut k r h x b).length - 4 : ℕ) : ℤ), (x' : ℤ),
       ((aD + (descOut k r h x b).length - 3 : ℕ) : ℤ)] ∧ Q aD m)
    (W := fun _ => 8 + emitW k r) (B := fun _ => coreB k r h)
    (by
      rintro ys m - ⟨aD, rfl, hQ⟩
      refine ⟨aD, ?_, hQ⟩
      have h3 := (descOut_last5 hQ.2.2).2.2.1
      simp only [e12, Atom.ev, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero,
        Int.toNat_natCast, h3, oa, st])
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => by omega) (fun _ _ _ _ => le_refl _)
    (by
      rintro ys m - ⟨aD, rfl, hQ⟩
      simp only [e12, Atom.ev, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero,
        Int.toNat_natCast]
      exact hsub_lt aD m.heap.length 3 hQ.2.2.1 (by omega) (by omega))
  have h16 := TW5.bind (k := 16) .sub (.var 10) (.lit 3) (by simp [Atom.WS]) (by simp [Atom.WS]) h17
    (pre := fun ys m => ∃ aD, ys = e12 aD ++
      [((aD + (descOut k r h x b).length - 5 : ℕ) : ℤ), (lev : ℤ),
       ((aD + (descOut k r h x b).length - 4 : ℕ) : ℤ), (x' : ℤ)] ∧ Q aD m)
    (W := fun _ => 9 + emitW k r) (B := fun _ => coreB k r h)
    (by
      rintro ys m - ⟨aD, rfl, hQ⟩
      refine ⟨aD, ?_, hQ⟩
      simp only [e12, Atom.ev, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero]
      have := hsub_eq aD 3 (by omega); simp only [Nat.cast_ofNat] at this; rw [this])
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => by omega) (fun _ _ _ _ => le_refl _)
    (by
      rintro Z ys m - ⟨aD, rfl, hQ⟩ _ _ hM _ _
      have := hsub_lt aD m.heap.length 3 hQ.2.2.1 (by omega) (by omega)
      have := hM.2.2.2
      simp only [e12, Atom.ev, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero]
      have hs := hsub_eq aD 3 (by omega); simp only [Nat.cast_ofNat] at hs
      rw [hs, Int.natAbs_natCast]; omega)
  have h15 := TW5.hget (k := 15) (.var 14) (by simp [Atom.WS]) h16
    (pre := fun ys m => ∃ aD, ys = e12 aD ++
      [((aD + (descOut k r h x b).length - 5 : ℕ) : ℤ), (lev : ℤ),
       ((aD + (descOut k r h x b).length - 4 : ℕ) : ℤ)] ∧ Q aD m)
    (W := fun _ => 11 + emitW k r) (B := fun _ => coreB k r h)
    (by
      rintro ys m - ⟨aD, rfl, hQ⟩
      refine ⟨aD, ?_, hQ⟩
      have h2 := (descOut_last5 hQ.2.2).2.1
      simp only [e12, Atom.ev, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero,
        Int.toNat_natCast, h2, x', st])
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => by omega) (fun _ _ _ _ => le_refl _)
    (by
      rintro ys m - ⟨aD, rfl, hQ⟩
      simp only [e12, Atom.ev, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero,
        Int.toNat_natCast]
      exact hsub_lt aD m.heap.length 4 hQ.2.2.1 (by omega) (by omega))
  have h14 := TW5.bind (k := 14) .sub (.var 10) (.lit 4) (by simp [Atom.WS]) (by simp [Atom.WS]) h15
    (pre := fun ys m => ∃ aD, ys = e12 aD ++
      [((aD + (descOut k r h x b).length - 5 : ℕ) : ℤ), (lev : ℤ)] ∧ Q aD m)
    (W := fun _ => 12 + emitW k r) (B := fun _ => coreB k r h)
    (by
      rintro ys m - ⟨aD, rfl, hQ⟩
      refine ⟨aD, ?_, hQ⟩
      simp only [e12, Atom.ev, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero]
      have := hsub_eq aD 4 (by omega); simp only [Nat.cast_ofNat] at this; rw [this])
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => by omega) (fun _ _ _ _ => le_refl _)
    (by
      rintro Z ys m - ⟨aD, rfl, hQ⟩ _ _ hM _ _
      have := hsub_lt aD m.heap.length 4 hQ.2.2.1 (by omega) (by omega)
      have := hM.2.2.2
      simp only [e12, Atom.ev, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero]
      have hs := hsub_eq aD 4 (by omega); simp only [Nat.cast_ofNat] at hs
      rw [hs, Int.natAbs_natCast]; omega)
  have h13 := TW5.hget (k := 13) (.var 12) (by simp [Atom.WS]) h14
    (pre := fun ys m => ∃ aD, ys = e12 aD ++
      [((aD + (descOut k r h x b).length - 5 : ℕ) : ℤ)] ∧ Q aD m)
    (W := fun _ => 14 + emitW k r) (B := fun _ => coreB k r h)
    (by
      rintro ys m - ⟨aD, rfl, hQ⟩
      refine ⟨aD, ?_, hQ⟩
      have h1 := (descOut_last5 hQ.2.2).1
      simp only [e12, Atom.ev, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero,
        Int.toNat_natCast, h1, lev, st])
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => by omega) (fun _ _ _ _ => le_refl _)
    (by
      rintro ys m - ⟨aD, rfl, hQ⟩
      simp only [e12, Atom.ev, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero,
        Int.toNat_natCast]
      exact hsub_lt aD m.heap.length 5 hQ.2.2.1 (by omega) (by omega))
  exact TW5.bind (k := 12) .sub (.var 10) (.lit 5) (by simp [Atom.WS]) (by simp [Atom.WS]) h13
    (pre := fun ys m => ∃ aD, ys = e12 aD ∧ Q aD m)
    (W := fun _ => 15 + emitW k r) (B := fun _ => coreB k r h)
    (by
      rintro ys m - ⟨aD, rfl, hQ⟩
      refine ⟨aD, ?_, hQ⟩
      simp only [e12, Atom.ev, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero]
      have := hsub_eq aD 5 (by omega); simp only [Nat.cast_ofNat] at this; rw [this])
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => by omega) (fun _ _ _ _ => le_refl _)
    (by
      rintro Z ys m - ⟨aD, rfl, hQ⟩ _ _ hM _ _
      have := hsub_lt aD m.heap.length 5 hQ.2.2.1 (by omega) (by omega)
      have := hM.2.2.2
      simp only [e12, Atom.ev, Op.app, List.getD_cons_succ, List.getD_cons_zero]
      have hs := hsub_eq aD 5 (by omega); simp only [Nat.cast_ofNat] at hs
      rw [hs, Int.natAbs_natCast]; omega)

theorem progCore_twin {k r : ℕ} (q : Scheme k r) (hk : 0 < k) (hr : 0 < r)
    (h aT aC obase t5d : ℕ) :
    IsTwin (progCore k r) 8
      (fun xs m => xs = [(h : ℤ), (aT : ℤ), (aC : ℤ), ((count k r h : ℕ) : ℤ), ((cells k h : ℕ) : ℤ),
          ((2 * cells k h : ℕ) : ℤ), (obase : ℤ), (t5d : ℤ)] ∧
        HeapAt m aT (pf (levPairs k r h)) ∧ HeapAt m aC (coefTab q))
      (fun _ _ =>
        (List.range (count k r h)).flatMap (fun x => emitT q h (dS k r h x (2 * cells k h) h)) ++
        (List.range (cells k h)).flatMap (fun l => divEnc (obase + l) t5d))
      (fun _ => 2 + count k r h * (100 * (h + 1) + emitW k r + 42) + (2 + cells k h * (65 + 2)))
      (fun _ => max (coreB k r h) ((obase + cells k h + 10).size + 10)) := by
  let P8 : List ℤ → Mem → Prop := fun xs m =>
    xs = [(h : ℤ), (aT : ℤ), (aC : ℤ), ((count k r h : ℕ) : ℤ), ((cells k h : ℕ) : ℤ),
      ((2 * cells k h : ℕ) : ℤ), (obase : ℤ), (t5d : ℤ)] ∧
    HeapAt m aT (pf (levPairs k r h)) ∧ HeapAt m aC (coefTab q)
  have hS : TW5.Stable P8 := fun _ _ P env ⟨h1, h2, h3⟩ => ⟨h1, TW5.heapAt_run h2 P env, TW5.heapAt_run h3 P env⟩
  -- Loop 1: bilinear lines
  let f1 : ℕ → List ℤ := fun x => emitT q h (dS k r h x (2 * cells k h) h)
  have hbilin_x : ∀ x : ℕ, IsTwin (bilinB k r) 9
      (fun ys m => x < count k r h ∧
        ys = [(h : ℤ), (aT : ℤ), (aC : ℤ), ((count k r h : ℕ) : ℤ), ((cells k h : ℕ) : ℤ),
          ((2 * cells k h : ℕ) : ℤ), (obase : ℤ), (t5d : ℤ), (x : ℤ)] ∧
        HeapAt m aT (pf (levPairs k r h)) ∧ HeapAt m aC (coefTab q))
      (fun ys _ => f1 (ys.getD 8 0).toNat)
      (fun _ => 100 * (h + 1) + emitW k r + 40) (fun _ => coreB k r h) := by
    intro x
    by_cases hx : x < count k r h
    · have hD := desc_twin k r h aT x (2 * cells k h) hk hr (by omega)
      have hDC := TW5.callS (k := 9)
        (pre := fun ys m => ys = [(h : ℤ), (aT : ℤ), (aC : ℤ), ((count k r h : ℕ) : ℤ), ((cells k h : ℕ) : ℤ),
            ((2 * cells k h : ℕ) : ℤ), (obase : ℤ), (t5d : ℤ), (x : ℤ)] ∧
          HeapAt m aT (pf (levPairs k r h)) ∧ HeapAt m aC (coefTab q))
        hD [.var 0, .var 1, .var 8, .var 5] rfl (by simp [Atom.WS])
        (by rintro ys m - ⟨rfl, hT, -⟩; exact ⟨by simp [argVals, Atom.ev], hT⟩)
      have hBB := bilinBody_twin q hk hr h aT aC obase t5d x hx
      have hM := IsTwin.mat hDC hBB
        (by
          rintro ys m - ⟨rfl, hT, hC⟩
          exact ⟨(((descP r).call 4 9 [.var 0, .var 1, .var 8, .var 5]).run _ m).heap.length,
            by simp [matEnv], heapAt_mat hT _ _ _, heapAt_mat hC _ _ _, heapAt_end _ _ _⟩)
        (fun _ => 100 * (h + 1) + emitW k r + 40) (fun _ => coreB k r h)
        (fun _ _ _ _ => by rw [descOut_len]; omega)
        (fun _ _ _ _ => by
          refine ⟨?_, le_refl _⟩
          simp only [TW5.argsLmax, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Atom.lmax,
            max_le_iff, Nat.zero_le, and_true]
          unfold coreB descBw
          have := Nat.size_le_size (show 2 * cells k h + x + count k r h + h + 3 * r + 4 ≤
            2 * cells k h + count k r h + count k r h + h + 3 * r + 4 by omega)
          omega)
      exact hM.mono (fun _ _ _ hp => hp.2) (by rintro ys _ _ ⟨_, rfl, _, _⟩; simp [f1])
        (fun _ => le_refl _) (fun _ => le_refl _)
    · have h0 := count_ge hk hr h
      have hD0 := desc_twin k r h aT 0 (2 * cells k h) hk hr (by omega)
      have hDC0 := TW5.callS (k := 9) (pre := fun _ _ => False) hD0 [.var 0, .var 1, .var 8, .var 5]
        rfl (by simp [Atom.WS]) (fun _ _ _ h => h.elim)
      have hBB0 := bilinBody_twin q hk hr h aT aC obase t5d 0 (by omega)
      have hws : (bilinB k r).WS 9 :=
        (IsTwin.mat hDC0 hBB0 (fun _ _ _ h => h.elim) (fun _ => 0) (fun _ => 0)
          (fun _ _ _ h => h.elim) (fun _ _ _ h => h.elim)).ws
      exact ⟨hws, fun _ _ _ hp => absurd hp.1 hx, fun _ _ _ hp => absurd hp.1 hx,
        fun _ _ _ _ hp => absurd hp.1 hx⟩
  have hb1 : IsTwin (bilinB k r) 9
      (fun ys m => ∃ (xs : List ℤ) (x : ℕ), ys = xs ++ [(x : ℤ)] ∧ xs.length = 8 ∧ x < count k r h ∧ P8 xs m)
      (fun ys _ => f1 (ys.getD 8 0).toNat) (fun _ => 100 * (h + 1) + emitW k r + 40) (fun _ => coreB k r h) := by
    have hex := isTwin_ex (ι := ℕ) 0 hbilin_x
    exact hex.mono (by rintro ys m - ⟨xs, x, rfl, -, hx, rfl, hT, hC⟩; exact ⟨x, hx, rfl, hT, hC⟩)
      (fun _ _ _ _ => rfl) (fun _ => le_refl _) (fun _ => le_refl _)
  have hL1 := loopG hS (count k r h) (.var 3) (by simp [Atom.WS]) rfl
    (by rintro xs m - ⟨rfl, -⟩; simp [Atom.ev]) f1 (100 * (h + 1) + emitW k r + 40) (coreB k r h) hb1
  -- Loop 2: division lines
  let f2 : ℕ → List ℤ := fun l => divEnc (obase + l) t5d
  have hb2 : IsTwin divB 9
      (fun ys m => ∃ (xs : List ℤ) (l : ℕ), ys = xs ++ [(l : ℤ)] ∧ xs.length = 8 ∧ l < cells k h ∧ P8 xs m)
      (fun ys _ => f2 (ys.getD 8 0).toNat) (fun _ => 65) (fun _ => (obase + cells k h + 10).size + 10) := by
    refine TW5.ofFits (by simp [divB, LProg.WS, Atom.WS, TW5.outs]) ?_ ?_ ?_
      (fun _ => by simp [divB, LProg.lmax, Atom.lmax, TW5.outs])
    · rintro ys m - ⟨xs, l, rfl, -, -, rfl, -, -⟩
      simp only [divB, LProg.run, Atom.ev, Op.app, TW5.outs_run, List.cons_append, List.nil_append,
        List.getD_cons_succ, List.getD_cons_zero, List.map_cons, List.map_nil, Int.toNat_natCast, f2, divEnc]
      simp
    · rintro ys m - -; simp [divB, LProg.work, TW5.outs_work]
    · rintro Z ys m - ⟨xs, l, rfl, -, hl, rfl, -, -⟩ hB _ _ hbuf _
      have hcap : obase + cells k h + 10 < 2 ^ Z :=
        lt_of_lt_of_le (Nat.lt_size_self _) (Nat.pow_le_pow_right (by norm_num) (by omega))
      simp only [divB, LProg.Fits, Atom.ev, Op.app, List.cons_append, List.nil_append,
        List.getD_cons_succ, List.getD_cons_zero]
      rw [show (obase : ℤ) + (l : ℤ) = ((obase + l : ℕ) : ℤ) by push_cast; ring, Int.natAbs_natCast]
      exact ⟨by omega, TW5.outs_fits _ _ _ (by simp; omega)⟩
  have hL2 := loopG hS (cells k h) (.var 4) (by simp [Atom.WS]) rfl
    (by rintro xs m - ⟨rfl, -⟩; simp [Atom.ev]) f2 65 ((obase + cells k h + 10).size + 10) hb2
  exact TW5.seqS hS hL1 hL2

/-! ## Setup and `prog_twin_proved` -/

/-- Stage 2 of setup at depth 10 (`[h, C, w, s, aT, aC, cnt, c, kb, obase]`): compute `5 * kd` and call `progCore`. -/
def progSetup2 {k r : ℕ} (q : Scheme k r) : LProg :=
  chain [(.mul, .var 3, .var 0), (.mul, .lit 3, .var 10), (.mul, .lit 2, .var 2), (.add, .var 12, .var 11),
    (.mul, .lit 2, .var 13), (.mul, .lit ((1 + r + k + k * k : ℕ) : ℤ), .var 1), (.add, .var 14, .var 15),
    (.mul, .lit ((3 * q.den : ℕ) : ℤ), .var 0), (.add, .var 16, .var 17), (.add, .var 18, .lit 4),
    (.mul, .lit 5, .var 19)] <|
  (progCore k r).call 8 21 [.var 0, .var 4, .var 5, .var 6, .var 7, .var 8, .var 9, .var 20]

/-- Stage 1 of setup at depth 10 (`[h, C, w, s, lenT, endT, aT, lenC, endC, aC]`): read `k^h, count`, compute `c, kb, obase`. -/
def progSetup1 {k r : ℕ} (q : Scheme k r) : LProg :=
  .bind .add (.var 0) (.var 0) <|
  .bind .add (.var 6) (.var 10) <|
  .hget (.var 11) <|
  .bind .add (.var 11) (.lit 1) <|
  .hget (.var 13) <|
  .bind .mul (.var 12) (.var 12) <|
  .bind .add (.var 15) (.var 15) <|
  .bind .add (.var 15) (.var 14) <|
  (progSetup2 q).call 10 18 [.var 0, .var 1, .var 2, .var 3, .var 6, .var 9, .var 14, .var 15, .var 16, .var 17]

/-- **The let-program twin** over `[h, C, w, s]`. -/
def progP {k r : ℕ} (q : Scheme k r) : LProg :=
  matP 4 (shiftP ((levP k r).call 1 4 [.var 0]) 4 1) <|
  matP 7 (shiftP (litT (coefTab q)) 7 1) <|
  progSetup1 q

/-- Scheme-dependent constant for `prog_twin_proved`. -/
def progC {k r : ℕ} (q : Scheme k r) : ℕ :=
  (k * k + k + 2) * (k + 1) + 30 * (r * (k * k)) + emitW k r + litMax k + litMax r +
    coefMax q + 3 * q.den + 2 * k + 4 * r + 400

theorem coreB_le_progC {k r : ℕ} (q : Scheme k r) (hk : 0 < k) (hr : 0 < r) (h C w s : ℕ) :
    let K := kern q hk hr h C w s
    max (coreB k r h) ((outBase k r h (kb K) + cells k h + 10).size + 10) ≤ (progC q * kWork K).size + progC q := by
  dsimp only
  set K := kern q hk hr h C w s
  have hKW := kWork_ge K
  have hKk : K.k = k := rfl
  have hKr : K.r = r := rfl
  have hKh : K.h = h := rfl
  rw [hKk, hKr, hKh] at hKW
  have hcc : cells k h ≤ count k r h := cells_le_count h
  have hcg : h + 1 ≤ count k r h := count_ge hk hr h
  have hob : outBase k r h (kb K) = cells k h + count k r h := outBase_kb K
  have hC1 : (k * k + k + 2) * (k + 1) + 30 * (r * (k * k)) + 100 ≤ progC q := by unfold progC; omega
  have hprod : (k * k + k + 2) * (cells k h + 1) * (k + 1) ≤ (k * k + k + 2) * (k + 1) * (count k r h + cells k h + 1) := by
    calc (k * k + k + 2) * (cells k h + 1) * (k + 1)
        = (k * k + k + 2) * (k + 1) * (cells k h + 1) := by ring
      _ ≤ (k * k + k + 2) * (k + 1) * (count k r h + cells k h + 1) := Nat.mul_le_mul_left _ (by omega)
  have hcap1 : 2 * cells k h + count k r h + (k * k + k + 2) * (cells k h + 1) * (k + 1) +
      2 * count k r h + 2 * cells k h + 3 * (r * (k * k)) + 2 * h + 10 ≤ progC q * kWork K := by
    have e1 : (k * k + k + 2) * (k + 1) * (count k r h + cells k h + 1) +
        (30 * (r * (k * k)) + 100) * (count k r h + cells k h + 1) ≤ progC q * kWork K := by
      have : ((k * k + k + 2) * (k + 1) + (30 * (r * (k * k)) + 100)) * (count k r h + cells k h + 1) ≤
          progC q * kWork K := Nat.mul_le_mul hC1 hKW.2.2.1
      linarith
    have e2 : 3 * (r * (k * k)) ≤ 30 * (r * (k * k)) * (count k r h + cells k h + 1) := by
      calc 3 * (r * (k * k)) ≤ 30 * (r * (k * k)) * 1 := by omega
        _ ≤ 30 * (r * (k * k)) * (count k r h + cells k h + 1) := Nat.mul_le_mul_left _ (by omega)
    nlinarith
  have hcap2 : 2 * cells k h + count k r h + count k r h + h + 3 * r + 4 ≤ progC q * kWork K := by
    have : (4 * r + 100) * (count k r h + cells k h + 1) ≤ progC q * kWork K :=
      Nat.mul_le_mul (by unfold progC; omega) hKW.2.2.1
    nlinarith
  have hcap3 : outBase k r h (kb K) + cells k h + 10 ≤ progC q * kWork K := by
    rw [hob]
    have : 100 * (count k r h + cells k h + 1) ≤ progC q * kWork K :=
      Nat.mul_le_mul (by unfold progC; omega) hKW.2.2.1
    nlinarith
  have hC_emit : litMax k + litMax r + 3 * (r * (k * k)) + k * k + 2 * r + 10 ≤ progC q := by
    have : k * k ≤ r * (k * k) := Nat.le_mul_of_pos_left _ hr
    unfold progC; omega
  have hC_desc : 2 * r + 6 + 20 ≤ progC q := by unfold progC; omega
  have hC_10 : 10 ≤ progC q := by unfold progC; omega
  simp only [max_le_iff, coreB]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · unfold emitB
    have := Nat.size_le_size hcap1
    omega
  · unfold descBw
    have := Nat.size_le_size hcap2
    omega
  · have := Nat.size_le_size hcap3
    omega

set_option maxHeartbeats 1000000 in
theorem progSetup2_twin {k r : ℕ} (q : Scheme k r) (hk : 0 < k) (hr : 0 < r)
    (h C w s aT aC : ℕ) :
    let K := kern q hk hr h C w s
    IsTwin (progSetup2 q) 10
      (fun xs m => xs = [(h : ℤ), (C : ℤ), (w : ℤ), (s : ℤ), (aT : ℤ), (aC : ℤ),
          ((count k r h : ℕ) : ℤ), ((cells k h : ℕ) : ℤ), ((kb K : ℕ) : ℤ), ((outBase k r h (kb K) : ℕ) : ℤ)] ∧
        HeapAt m aT (pf (levPairs k r h)) ∧ HeapAt m aC (coefTab q))
      (fun _ _ => progEnc K)
      (fun _ => 11 + (2 + count k r h * (100 * (h + 1) + emitW k r + 42) + (2 + cells k h * (65 + 2))))
      (fun _ => (progC q * kWork K).size + progC q) := by
  set K := kern q hk hr h C w s
  have hcore := progCore_twin q hk hr h aT aC (outBase k r h (kb K)) (5 * kd K)
  have hBcore := coreB_le_progC q hk hr h C w s
  have hkd := kd_eq K
  have hkdge := kd_ge K
  have hWge := kW_ge K
  have hKW := kWork_ge K
  set ops : List (IBC.Op × Atom × Atom) :=
    [(.mul, .var 3, .var 0), (.mul, .lit 3, .var 10), (.mul, .lit 2, .var 2), (.add, .var 12, .var 11),
     (.mul, .lit 2, .var 13), (.mul, .lit ((1 + r + k + k * k : ℕ) : ℤ), .var 1), (.add, .var 14, .var 15),
     (.mul, .lit ((3 * q.den : ℕ) : ℤ), .var 0), (.add, .var 16, .var 17), (.add, .var 18, .lit 4),
     (.mul, .lit 5, .var 19)] with hops
  have hlen : ops.length = 11 := by rw [hops]; rfl
  let xs0 : List ℤ := [(h : ℤ), (C : ℤ), (w : ℤ), (s : ℤ), (aT : ℤ), (aC : ℤ),
    ((count k r h : ℕ) : ℤ), ((cells k h : ℕ) : ℤ), ((kb K : ℕ) : ℤ), ((outBase k r h (kb K) : ℕ) : ℤ)]
  set v0 := s * h
  set v1 := 3 * v0
  set v2 := 2 * w
  set v3 := v2 + v1
  set v4 := 2 * v3
  set v5 := (1 + r + k + k * k) * C
  set v6 := v4 + v5
  set v7 := (3 * q.den) * h
  set v8 := v6 + v7
  set v9 := v8 + 4
  set v10 := 5 * v9
  have hv9 : v9 = kd K := by simp only [v9, v8, v7, v6, v5, v4, v3, v2, v1, v0]; rw [hkd]; rfl
  have hv10 : v10 = 5 * kd K := by rw [← hv9]
  have e0 : (s : ℤ) * (h : ℤ) = (v0 : ℤ) := by push_cast [v0]; ring
  have e1 : 3 * (v0 : ℤ) = (v1 : ℤ) := by push_cast [v1]; ring
  have e2 : 2 * (w : ℤ) = (v2 : ℤ) := by push_cast [v2]; ring
  have e3 : (v2 : ℤ) + (v1 : ℤ) = (v3 : ℤ) := by push_cast [v3]; ring
  have e4 : 2 * (v3 : ℤ) = (v4 : ℤ) := by push_cast [v4]; ring
  have e5 : ((1 + r + k + k * k : ℕ) : ℤ) * (C : ℤ) = (v5 : ℤ) := by push_cast [v5]; ring
  have e6 : (v4 : ℤ) + (v5 : ℤ) = (v6 : ℤ) := by push_cast [v6]; ring
  have e7 : ((3 * q.den : ℕ) : ℤ) * (h : ℤ) = (v7 : ℤ) := by push_cast [v7]; ring
  have e8 : (v6 : ℤ) + (v7 : ℤ) = (v8 : ℤ) := by push_cast [v8]; ring
  have e9 : (v8 : ℤ) + 4 = (v9 : ℤ) := by push_cast [v9]; ring
  have e10 : 5 * (v9 : ℤ) = (v10 : ℤ) := by push_cast [v10]; ring
  have hargs : argVals (xs0 ++ chainVals ops xs0) [.var 0, .var 4, .var 5, .var 6, .var 7, .var 8, .var 9, .var 20] =
      [(h : ℤ), (aT : ℤ), (aC : ℤ), ((count k r h : ℕ) : ℤ), ((cells k h : ℕ) : ℤ),
       ((2 * cells k h : ℕ) : ℤ), ((outBase k r h (kb K) : ℕ) : ℤ), ((5 * kd K : ℕ) : ℤ)] := by
    simp only [argVals, chainVals, xs0, Atom.ev, Op.app, hops, List.cons_append, List.nil_append,
      List.getD_cons_succ, List.getD_cons_zero, List.map_cons, List.map_nil,
      e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, hv10, kb, K, kern]
  have hC := TW5.callS (k := 10 + ops.length)
    (pre := fun ys m => ys = xs0 ++ chainVals ops xs0 ∧ HeapAt m aT (pf (levPairs k r h)) ∧ HeapAt m aC (coefTab q))
    hcore [.var 0, .var 4, .var 5, .var 6, .var 7, .var 8, .var 9, .var 20] rfl (by rw [hlen]; simp [Atom.WS])
    (by rintro ys m - ⟨rfl, hT, hC⟩; rw [hargs]; exact ⟨rfl, hT, hC⟩)
  have hch := chain_twin ops (k := 10)
    (pre := fun xs m => xs = xs0 ∧ HeapAt m aT (pf (levPairs k r h)) ∧ HeapAt m aC (coefTab q))
    (B := fun _ => (progC q * kWork K).size + progC q) (by rw [hops]; simp [ChainWS, Atom.WS]) hC
    (by rintro xs m - ⟨rfl, hT, hC⟩; exact ⟨rfl, hT, hC⟩)
    (by rintro xs m - -; simp only [TW5.argsLmax, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
        Atom.lmax, max_le_iff, Nat.zero_le, and_true]; exact max_le_iff.mp hBcore)
    (by
      rintro Z xs m - ⟨rfl, -⟩ hBZ _ v' hv'
      have hcap : progC q * kWork K < 2 ^ Z :=
        lt_of_lt_of_le (Nat.lt_size_self _) (Nat.pow_le_pow_right (by norm_num) (by omega))
      have hW_lt : 5 * kd K < progC q * kWork K := by
        have : 1 ≤ progC q := by unfold progC; omega
        nlinarith [hWge.2.2, hKW.2.1]
      simp only [chainVals, xs0, Atom.ev, Op.app, hops, List.cons_append, List.nil_append,
        List.getD_cons_succ, List.getD_cons_zero, List.mem_cons, List.not_mem_nil, or_false,
        e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, hv10] at hv'
      rcases hv' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals rw [Int.natAbs_natCast]; omega)
  refine hch.mono (fun _ _ _ hp => hp) (fun _ _ _ _ => rfl) (fun _ => by rw [hlen]) (fun _ => le_refl _)

theorem progSetup1_twin {k r : ℕ} (q : Scheme k r) (hk : 0 < k) (hr : 0 < r) (h C w s : ℕ) :
    let K := kern q hk hr h C w s
    IsTwin (progSetup1 q) 10
      (fun xs m => ∃ (lenT endT aT lenC endC aC : ℕ),
        xs = [(h : ℤ), (C : ℤ), (w : ℤ), (s : ℤ), (lenT : ℤ), (endT : ℤ), (aT : ℤ),
          (lenC : ℤ), (endC : ℤ), (aC : ℤ)] ∧
        HeapAt m aT (pf (levPairs k r h)) ∧ HeapAt m aC (coefTab q))
      (fun _ _ => progEnc K)
      (fun _ => 21 + (2 + count k r h * (100 * (h + 1) + emitW k r + 42) + (2 + cells k h * (65 + 2))))
      (fun _ => (progC q * kWork K).size + progC q) := by
  dsimp only
  set K := kern q hk hr h C w s
  have hKW := kWork_ge K
  have hKk : K.k = k := rfl
  have hKr : K.r = r := rfl
  have hKh : K.h = h := rfl
  rw [hKk, hKr, hKh] at hKW
  have hcc : cells k h ≤ count k r h := cells_le_count h
  have hcg : h + 1 ≤ count k r h := count_ge hk hr h
  have hob : outBase k r h (kb K) = cells k h + count k r h := outBase_kb K
  have hcapZ : ∀ Z, (progC q * kWork K).size + progC q ≤ Z → progC q * kWork K < 2 ^ Z := fun Z hZ =>
    lt_of_lt_of_le (Nat.lt_size_self _) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hC100 : 100 ≤ progC q := by unfold progC; omega
  have hS2 := isTwin_ex (ι := ℕ × ℕ) (0, 0) fun p => progSetup2_twin q hk hr h C w s p.1 p.2
  let base10 (p : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : List ℤ :=
    [(h : ℤ), (C : ℤ), (w : ℤ), (s : ℤ), (p.1 : ℤ), (p.2.1 : ℤ), (p.2.2.1 : ℤ),
     (p.2.2.2.1 : ℤ), (p.2.2.2.2.1 : ℤ), (p.2.2.2.2.2 : ℤ)]
  let Q (p : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) (m : Mem) : Prop :=
    HeapAt m p.2.2.1 (pf (levPairs k r h)) ∧ HeapAt m p.2.2.2.2.2 (coefTab q)
  have hTl : ∀ aT m, HeapAt m aT (pf (levPairs k r h)) → aT + 2 * (h + 1) ≤ m.heap.length := fun aT m hT => by
    have := hT.1; simpa [pf_length, levPairs] using this
  let W2 := 11 + (2 + count k r h * (100 * (h + 1) + emitW k r + 42) + (2 + cells k h * (65 + 2)))
  let B0 := (progC q * kWork K).size + progC q
  have hcall : IsTwin ((progSetup2 q).call 10 18 [.var 0, .var 1, .var 2, .var 3, .var 6, .var 9,
      .var 14, .var 15, .var 16, .var 17]) 18
      (fun ys m => ∃ p, ys = base10 p ++
        [((2 * h : ℕ) : ℤ), ((p.2.2.1 + 2 * h : ℕ) : ℤ), ((k ^ h : ℕ) : ℤ),
         ((p.2.2.1 + 2 * h + 1 : ℕ) : ℤ), ((count k r h : ℕ) : ℤ), ((cells k h : ℕ) : ℤ),
         ((kb K : ℕ) : ℤ), ((outBase k r h (kb K) : ℕ) : ℤ)] ∧ Q p m)
      (fun _ _ => progEnc K) (fun _ => W2) (fun _ => B0) := by
    have hC := TW5.callS (k := 18)
      (pre := fun ys m => ∃ p, ys = base10 p ++
        [((2 * h : ℕ) : ℤ), ((p.2.2.1 + 2 * h : ℕ) : ℤ), ((k ^ h : ℕ) : ℤ),
         ((p.2.2.1 + 2 * h + 1 : ℕ) : ℤ), ((count k r h : ℕ) : ℤ), ((cells k h : ℕ) : ℤ),
         ((kb K : ℕ) : ℤ), ((outBase k r h (kb K) : ℕ) : ℤ)] ∧ Q p m)
      hS2 [.var 0, .var 1, .var 2, .var 3, .var 6, .var 9, .var 14, .var 15, .var 16, .var 17]
      rfl (by simp [Atom.WS])
      (by
        rintro ys m - ⟨p, rfl, hT, hC⟩
        exact ⟨(p.2.2.1, p.2.2.2.2.2), by simp [argVals, base10, Atom.ev]; exact ⟨rfl, rfl⟩, hT, hC⟩)
    exact hC.mono (fun _ _ _ hp => hp) (fun _ _ _ _ => rfl) (fun _ => le_refl _)
      (fun _ => by simp [TW5.argsLmax, Atom.lmax, B0]; exact le_refl _)
  have h17 := TW5.bind (k := 17) .add (.var 15) (.var 14) (by simp [Atom.WS]) (by simp [Atom.WS]) hcall
    (pre := fun ys m => ∃ p, ys = base10 p ++
      [((2 * h : ℕ) : ℤ), ((p.2.2.1 + 2 * h : ℕ) : ℤ), ((k ^ h : ℕ) : ℤ),
       ((p.2.2.1 + 2 * h + 1 : ℕ) : ℤ), ((count k r h : ℕ) : ℤ), ((cells k h : ℕ) : ℤ),
       ((kb K : ℕ) : ℤ)] ∧ Q p m)
    (W := fun _ => W2 + 1) (B := fun _ => B0)
    (by
      rintro ys m - ⟨p, rfl, hQ⟩
      refine ⟨p, ?_, hQ⟩
      simp only [base10, Atom.ev, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ,
        List.getD_cons_zero, List.cons.injEq, and_true, true_and, hob]
      push_cast; ring)
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => by omega) (fun _ _ _ _ => le_refl _)
    (by
      rintro Z ys m - ⟨p, rfl, -⟩ hB _ _ _ _
      have := hcapZ Z hB
      simp only [base10, Atom.ev, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero]
      rw [show (cells k h : ℤ) + (count k r h : ℤ) = ((cells k h + count k r h : ℕ) : ℤ) by push_cast; ring,
        Int.natAbs_natCast]
      nlinarith [hKW.2.2.1])
  have h16 := TW5.bind (k := 16) .add (.var 15) (.var 15) (by simp [Atom.WS]) (by simp [Atom.WS]) h17
    (pre := fun ys m => ∃ p, ys = base10 p ++
      [((2 * h : ℕ) : ℤ), ((p.2.2.1 + 2 * h : ℕ) : ℤ), ((k ^ h : ℕ) : ℤ),
       ((p.2.2.1 + 2 * h + 1 : ℕ) : ℤ), ((count k r h : ℕ) : ℤ), ((cells k h : ℕ) : ℤ)] ∧ Q p m)
    (W := fun _ => W2 + 2) (B := fun _ => B0)
    (by
      rintro ys m - ⟨p, rfl, hQ⟩
      refine ⟨p, ?_, hQ⟩
      simp only [base10, Atom.ev, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ,
        List.getD_cons_zero, List.cons.injEq, and_true, true_and, kb, K, kern]
      push_cast; ring)
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => by omega) (fun _ _ _ _ => le_refl _)
    (by
      rintro Z ys m - ⟨p, rfl, -⟩ hB _ _ _ _
      have := hcapZ Z hB
      simp only [base10, Atom.ev, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero]
      rw [show (cells k h : ℤ) + (cells k h : ℤ) = ((2 * cells k h : ℕ) : ℤ) by push_cast; ring, Int.natAbs_natCast]
      nlinarith [hKW.2.2.1])
  have h15 := TW5.bind (k := 15) .mul (.var 12) (.var 12) (by simp [Atom.WS]) (by simp [Atom.WS]) h16
    (pre := fun ys m => ∃ p, ys = base10 p ++
      [((2 * h : ℕ) : ℤ), ((p.2.2.1 + 2 * h : ℕ) : ℤ), ((k ^ h : ℕ) : ℤ),
       ((p.2.2.1 + 2 * h + 1 : ℕ) : ℤ), ((count k r h : ℕ) : ℤ)] ∧ Q p m)
    (W := fun _ => W2 + 3) (B := fun _ => B0)
    (by
      rintro ys m - ⟨p, rfl, hQ⟩
      refine ⟨p, ?_, hQ⟩
      simp only [base10, Atom.ev, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ,
        List.getD_cons_zero, List.cons.injEq, and_true, true_and, cells]
      push_cast; ring)
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => by omega) (fun _ _ _ _ => le_refl _)
    (by
      rintro Z ys m - ⟨p, rfl, -⟩ hB _ _ _ _
      have := hcapZ Z hB
      simp only [base10, Atom.ev, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero]
      rw [show ((k ^ h : ℕ) : ℤ) * ((k ^ h : ℕ) : ℤ) = ((cells k h : ℕ) : ℤ) by push_cast [cells]; ring,
        Int.natAbs_natCast]
      nlinarith [hKW.2.2.1])
  have h14 := TW5.hget (k := 14) (.var 13) (by simp [Atom.WS]) h15
    (pre := fun ys m => ∃ p, ys = base10 p ++
      [((2 * h : ℕ) : ℤ), ((p.2.2.1 + 2 * h : ℕ) : ℤ), ((k ^ h : ℕ) : ℤ),
       ((p.2.2.1 + 2 * h + 1 : ℕ) : ℤ)] ∧ Q p m)
    (W := fun _ => W2 + 5) (B := fun _ => B0)
    (by
      rintro ys m - ⟨p, rfl, hQ⟩
      refine ⟨p, ?_, hQ⟩
      have hr2 := (lev_read hQ.1 le_rfl).2
      rw [← Nat.add_assoc] at hr2
      simp only [base10, Atom.ev, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero,
        Int.toNat_natCast, hr2])
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => by omega) (fun _ _ _ _ => le_refl _)
    (by
      rintro ys m - ⟨p, rfl, hQ⟩
      have := hTl p.2.2.1 m hQ.1
      simp only [base10, Atom.ev, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero,
        Int.toNat_natCast]
      omega)
  have h13 := TW5.bind (k := 13) .add (.var 11) (.lit 1) (by simp [Atom.WS]) (by simp [Atom.WS]) h14
    (pre := fun ys m => ∃ p, ys = base10 p ++
      [((2 * h : ℕ) : ℤ), ((p.2.2.1 + 2 * h : ℕ) : ℤ), ((k ^ h : ℕ) : ℤ)] ∧ Q p m)
    (W := fun _ => W2 + 6) (B := fun _ => B0)
    (by
      rintro ys m - ⟨p, rfl, hQ⟩
      refine ⟨p, ?_, hQ⟩
      simp only [base10, Atom.ev, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ,
        List.getD_cons_zero, List.cons.injEq, and_true, true_and]
      push_cast; ring)
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => by omega) (fun _ _ _ _ => le_refl _)
    (by
      rintro Z ys m - ⟨p, rfl, hQ⟩ _ _ hM _ _
      have := hTl p.2.2.1 m hQ.1; have := hM.2.2.2
      simp only [base10, Atom.ev, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero]
      omega)
  have h12 := TW5.hget (k := 12) (.var 11) (by simp [Atom.WS]) h13
    (pre := fun ys m => ∃ p, ys = base10 p ++
      [((2 * h : ℕ) : ℤ), ((p.2.2.1 + 2 * h : ℕ) : ℤ)] ∧ Q p m)
    (W := fun _ => W2 + 8) (B := fun _ => B0)
    (by
      rintro ys m - ⟨p, rfl, hQ⟩
      refine ⟨p, ?_, hQ⟩
      have hr1 := (lev_read hQ.1 le_rfl).1
      simp only [base10, Atom.ev, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero,
        Int.toNat_natCast, hr1])
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => by omega) (fun _ _ _ _ => le_refl _)
    (by
      rintro ys m - ⟨p, rfl, hQ⟩
      have := hTl p.2.2.1 m hQ.1
      simp only [base10, Atom.ev, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero,
        Int.toNat_natCast]
      omega)
  have h11 := TW5.bind (k := 11) .add (.var 6) (.var 10) (by simp [Atom.WS]) (by simp [Atom.WS]) h12
    (pre := fun ys m => ∃ p, ys = base10 p ++ [((2 * h : ℕ) : ℤ)] ∧ Q p m)
    (W := fun _ => W2 + 9) (B := fun _ => B0)
    (by
      rintro ys m - ⟨p, rfl, hQ⟩
      refine ⟨p, ?_, hQ⟩
      simp only [base10, Atom.ev, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ,
        List.getD_cons_zero, List.cons.injEq, and_true, true_and]
      push_cast; ring)
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => by omega) (fun _ _ _ _ => le_refl _)
    (by
      rintro Z ys m - ⟨p, rfl, hQ⟩ _ _ hM _ _
      have := hTl p.2.2.1 m hQ.1; have := hM.2.2.2
      simp only [base10, Atom.ev, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero]
      omega)
  have h10 := TW5.bind (k := 10) .add (.var 0) (.var 0) (by simp [Atom.WS]) (by simp [Atom.WS]) h11
    (pre := fun ys m => ∃ p, ys = base10 p ∧ Q p m)
    (W := fun _ => W2 + 10) (B := fun _ => B0)
    (by
      rintro ys m - ⟨p, rfl, hQ⟩
      refine ⟨p, ?_, hQ⟩
      simp only [base10, Atom.ev, Op.app, List.cons_append, List.nil_append, 
        List.getD_cons_zero, List.cons.injEq, and_true, true_and]
      push_cast; ring)
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => by omega) (fun _ _ _ _ => le_refl _)
    (by
      rintro Z ys m - ⟨p, rfl, -⟩ hB _ _ _ _
      have := hcapZ Z hB
      simp only [base10, Atom.ev, Op.app, List.getD_cons_zero]
      rw [show (h : ℤ) + (h : ℤ) = ((2 * h : ℕ) : ℤ) by push_cast; ring, Int.natAbs_natCast]
      nlinarith [hKW.2.2.1])
  exact h10.mono
    (by rintro xs m - ⟨a, b, c, d, e, f, rfl, hT, hC⟩; exact ⟨(a, b, c, d, e, f), rfl, hT, hC⟩)
    (fun _ _ _ _ => rfl) (fun _ => by simp only [W2]; omega) (fun _ => le_refl _)

/-- **Explicit twin of `progP q`** (used by `prog_twin_proved`, `GatesT`, and `KOutT`). -/
theorem progP_twin {k r : ℕ} (q : Scheme k r) (hk : 0 < k) (hr : 0 < r) (h C w s : ℕ) :
    IsTwin (progP q) 4 (fun xs _ => xs = [(h : ℤ), (C : ℤ), (w : ℤ), (s : ℤ)])
      (fun _ _ => TwinLX.encLEs ((prog0 (kern q hk hr h C w s)).map Refined.LX.LE.e))
      (fun _ => progC q * kWork (kern q hk hr h C w s))
      (fun _ => (progC q * kWork (kern q hk hr h C w s)).size + progC q) := by
  set K := kern q hk hr h C w s
  have hKW := kWork_ge K
  have hWge := kW_ge K
  have hKk : K.k = k := rfl
  have hKr : K.r = r := rfl
  have hKh : K.h = h := rfl
  rw [hKk, hKr, hKh] at hKW
  rw [hKh] at hWge
  have hcg : h + 1 ≤ count k r h := count_ge hk hr h
  let B0 := (progC q * kWork K).size + progC q
  -- Materialize coefTab q at depth 7
  have hS1 := progSetup1_twin q hk hr h C w s
  have hLit := litT_twin (k := 7)
    (pre := fun xs m => ∃ (lenT endT aT : ℕ),
      xs = [(h : ℤ), (C : ℤ), (w : ℤ), (s : ℤ), (lenT : ℤ), (endT : ℤ), (aT : ℤ)] ∧
      HeapAt m aT (pf (levPairs k r h)))
    (B := fun _ => B0) (coefTab q) (fun _ v hv => (coefTab_abs_le q v hv).trans (by unfold B0 progC; omega))
  have hM7 := IsTwin.mat hLit hS1
    (fun xs m _ ⟨lenT, endT, aT, hx, hT⟩ => ⟨lenT, endT, aT, (coefTab q).length,
      ((litT (coefTab q)).run xs m).heap.length + (coefTab q).length,
      ((litT (coefTab q)).run xs m).heap.length, by rw [hx]; simp [matEnv],
      heapAt_mat hT _ _ _, heapAt_end _ _ _⟩)
    (fun _ => 9 * (coefTab q).length + 31 +
      (2 + count k r h * (100 * (h + 1) + emitW k r + 42) + (2 + cells k h * (65 + 2))))
    (fun _ => B0)
    (fun _ _ _ _ => by omega) (fun _ _ _ _ => ⟨le_refl _, le_refl _⟩)
  -- Materialize levPairs at depth 4
  have hLev := TW5.callS (k := 4)
    (pre := fun xs _ => xs = [(h : ℤ), (C : ℤ), (w : ℤ), (s : ℤ)])
    (lev_twin k r h hk hr) [.var 0] rfl (by simp [Atom.WS])
    (by rintro xs m - rfl; simp [argVals, Atom.ev])
  have hM4 := IsTwin.mat hLev hM7
    (fun xs m _ hx => ⟨(pf (levPairs k r h)).length,
      (((levP k r).call 1 4 [.var 0]).run xs m).heap.length + (pf (levPairs k r h)).length,
      (((levP k r).call 1 4 [.var 0]).run xs m).heap.length, by rw [hx]; simp [matEnv], heapAt_end _ _ _⟩)
    (fun _ => progC q * kWork K) (fun _ => B0)
    (fun _ _ _ _ => by
      have hpf : (pf (levPairs k r h)).length = 2 * (h + 1) := by simp [pf_length, levPairs]
      have hct : (coefTab q).length = 3 * (r * (k * k)) := coefTab_length q
      rw [hpf, hct]
      have e1 : count k r h * (h + 1) ≤ (count k r h + cells k h + 1) * (K.W + 1) :=
        Nat.mul_le_mul (by omega) (by omega)
      have e2 : (count k r h + cells k h + 1) * (K.W + 1) ≤ kWork K := hKW.2.2.2.1
      have e3 : count k r h * (emitW k r + 42) ≤ (emitW k r + 42) * kWork K := by
        rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
      have e4 : 27 * (r * (k * k)) ≤ 30 * (r * (k * k)) * kWork K := by nlinarith [hKW.1]
      have e5 : 100 * (count k r h * (h + 1)) ≤ 100 * kWork K := Nat.mul_le_mul_left 100 (le_trans e1 e2)
      have e6 : (30 * (r * (k * k)) + emitW k r + 350) * kWork K ≤ progC q * kWork K :=
        Nat.mul_le_mul_right _ (by unfold progC; omega)
      have e7 : cells k h * 67 + 46 * (h + 1) + 48 ≤ 120 * kWork K := by nlinarith [hKW.2.2.1, hcg]
      have : count k r h * (100 * (h + 1) + emitW k r + 42) =
          100 * (count k r h * (h + 1)) + count k r h * (emitW k r + 42) := by ring
      linarith)
    (fun _ _ _ _ => by
      refine ⟨?_, le_refl _⟩
      simp only [TW5.argsLmax, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Atom.lmax,
        max_le_iff, Nat.zero_le, and_true]
      unfold levB' B0
      have hcap : count k r h + cells k h + k + 2 * r + 2 ≤ progC q * kWork K := by
        have : (k + 2 * r + 10) * (count k r h + cells k h + 1) ≤ progC q * kWork K :=
          Nat.mul_le_mul (by unfold progC; omega) hKW.2.2.1
        nlinarith
      have := Nat.size_le_size hcap
      have hC_lev : k + 2 * r + 2 ≤ progC q := by unfold progC; omega
      omega)
  exact hM4.mono (fun _ _ _ hp => hp) (fun _ _ _ _ => progEnc_eq K) (fun _ => le_refl _) (fun _ => le_refl _)

/-- **The let-program twin (`prog_twin_proved`)** via `progP_twin`. -/
theorem prog_twin_proved {k r : ℕ} (q : Scheme k r) (hk : 0 < k) (hr : 0 < r) :
    ∃ (T : LProg) (Cst : ℕ), ∀ (h C w s : ℕ),
      IsTwin T 4 (fun xs _ => xs = [(h : ℤ), (C : ℤ), (w : ℤ), (s : ℤ)])
        (fun _ _ => TwinLX.encLEs ((prog0 (kern q hk hr h C w s)).map Refined.LX.LE.e))
        (fun _ => Cst * kWork (kern q hk hr h C w s))
        (fun _ => (Cst * kWork (kern q hk hr h C w s)).size + Cst) :=
  ⟨progP q, progC q, progP_twin q hk hr⟩

end KernelTwin

end RandomSubcubic

end LinearQuerySynthesis

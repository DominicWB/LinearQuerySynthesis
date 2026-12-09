import LinearQuerySynthesis.Consistency.Candidates.W5k.G1aGauss
set_option autoImplicit false

/-!
`gport_twin`: the twin of `encPort V (WiredRowsGaussian.port s V base z₀ z₁ ptr)` from the pin words
`ptr` on the heap (`encAP`, all words of width `W`).
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace RowsTwin

open IBC IBC.LP IBC.LP.TW5 SLC TwinRC Elem OracleRecords WordNumerics HornerTwin

/-! ## The port, cell by cell -/

theorem addSum_getD : ∀ (k : ℕ) (as bs : List ℕ) (c t : ℕ), t < as.length → t < bs.length →
    (addSum k as bs c).getD t 0 = k + 5 * t + 1
  | _, [], _, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | _, _ :: _, [], _, _, _, h => absurd h (Nat.not_lt_zero _)
  | k, _ :: as, _ :: bs, c, 0, _, _ => by simp [addSum]
  | k, _ :: as, _ :: bs, c, t + 1, h1, h2 => by
    simp only [addSum, List.getD_cons_succ]
    rw [addSum_getD (k + 5) as bs (k + 4) t (by simpa using h1) (by simpa using h2)]
    ring

theorem fsum_l {s : ℕ} (i : ℕ) (hi : i < s) (h : i < s + s) :
    finSumFinEquiv.symm (⟨i, h⟩ : Fin (s + s)) = Sum.inl ⟨i, hi⟩ := by
  rw [Equiv.symm_apply_eq, finSumFinEquiv_apply_left]; rfl

theorem fsum_r {s : ℕ} (i : ℕ) (hi : s ≤ i) (h : i < s + s) :
    finSumFinEquiv.symm (⟨i, h⟩ : Fin (s + s)) = Sum.inr ⟨i - s, by omega⟩ := by
  rw [Equiv.symm_apply_eq, finSumFinEquiv_apply_right]; ext; simp; omega

section Port

variable {s W V base z₀ z₁ a : ℕ} {ptr : ComplexFeedbackInput.ArrayPins s}

/-- Element `t` of a word resized to `V`, as a number. -/
def rz (V : ℕ) (p : List ℕ) (t : ℕ) : ℤ := (((WiredScreen.resize p V).getD t 0 : ℕ) : ℤ)

theorem port_ll (i j t : ℕ) (hi : i < s) (hj : j < s) :
    WiredRowsGaussian.port s V base z₀ z₁ ptr ⟨i, by omega⟩ ⟨j, by omega⟩ t =
      (WiredScreen.resize (ptr ⟨i, hi⟩ ⟨j, hj⟩ 0) V).getD t 0 := by
  simp only [WiredRowsGaussian.port, WiredRowsGaussian.asWord, fsum_l i hi, fsum_l j hj]

theorem port_rl (i j t : ℕ) (hi : s ≤ i) (hi' : i < s + s) (hj : j < s) :
    WiredRowsGaussian.port s V base z₀ z₁ ptr ⟨i, hi'⟩ ⟨j, by omega⟩ t =
      (WiredScreen.resize (ptr ⟨i - s, by omega⟩ ⟨j, hj⟩ 1) V).getD t 0 := by
  simp only [WiredRowsGaussian.port, WiredRowsGaussian.asWord, fsum_r i hi hi', fsum_l j hj]

theorem port_rr (i j t : ℕ) (hi : s ≤ i) (hi' : i < s + s) (hj : s ≤ j) (hj' : j < s + s) :
    WiredRowsGaussian.port s V base z₀ z₁ ptr ⟨i, hi'⟩ ⟨j, hj'⟩ t =
      (WiredScreen.resize (ptr ⟨i - s, by omega⟩ ⟨j - s, by omega⟩ 0) V).getD t 0 := by
  simp only [WiredRowsGaussian.port, WiredRowsGaussian.asWord, fsum_r i hi hi', fsum_r j hj hj']

theorem port_lr (i j t : ℕ) (hi : i < s) (hj : s ≤ j) (hj' : j < s + s) (ht : t < V) :
    WiredRowsGaussian.port s V base z₀ z₁ ptr ⟨i, by omega⟩ ⟨j, hj'⟩ t =
      base + (i * s + (j - s)) * (6 * V) + V + 5 * t + 1 := by
  simp only [WiredRowsGaussian.port, WiredRowsGaussian.asWord, fsum_l i hi, fsum_r j hj hj',
    WiredRowsGaussian.negOut, subOut]
  have hq : ((finProdFinEquiv (⟨i, hi⟩, ⟨j - s, by omega⟩) : Fin (s * s)) : ℕ) = i * s + (j - s) := by
    simp [finProdFinEquiv]; ring
  have hlt : i * s + (j - s) < s * s := by
    have : (i + 1) * s ≤ s * s := Nat.mul_le_mul_right _ hi
    rw [Nat.succ_mul] at this; omega
  rw [hq, imag_length V ptr _ hlt, addSum_getD _ _ _ _ _ (by simp; exact ht) (by simp; exact ht)]

/-! ## The program -/

/-- Write element `t` (level 10) of word `2 q + c` (level `iq`), at depth `k`. -/
def pRd (k iq : ℕ) (c : ℤ) : LProg := rdQ k 1 6 iq 10 (.lit c) (fun v => TW5.outs [v])

/-- The cell at `i` (level 8), `j` (level 9), `t` (level 10); flags at levels 11, 12. -/
def pB : LProg :=
  .bind .lt (.var 8) (.var 0) (.bind .lt (.var 9) (.var 0)
    (.ite (.var 11)
      (.ite (.var 12)
        (.bind .mul (.var 8) (.var 0) (.bind .add (.var 13) (.var 9) (pRd 15 14 0)))
        (.bind .sub (.var 9) (.var 0) (.bind .mul (.var 8) (.var 0) (.bind .add (.var 14) (.var 13)
          (.bind .mul (.var 15) (.lit 6) (.bind .mul (.var 16) (.var 2) (.bind .add (.var 3) (.var 17)
            (.bind .add (.var 18) (.var 2) (.bind .mul (.var 10) (.lit 5) (.bind .add (.var 19) (.var 20)
              (.bind .add (.var 21) (.lit 1) (TW5.outs [.var 22]))))))))))))
      (.ite (.var 12)
        (.bind .sub (.var 8) (.var 0) (.bind .mul (.var 13) (.var 0) (.bind .add (.var 14) (.var 9)
          (pRd 16 15 1))))
        (.bind .sub (.var 8) (.var 0) (.bind .sub (.var 9) (.var 0) (.bind .mul (.var 13) (.var 0)
          (.bind .add (.var 15) (.var 14) (pRd 17 16 0))))))))

/-- Parameters `[s, W, V, base, z₀, z₁, a]`. -/
def gportP : LProg := .bind .add (.var 0) (.var 0) (.loop (.var 7) (.loop (.var 7) (.loop (.var 2) pB)))

/-- The cell `(i, j)` element `t` of the port, `0` off the port. -/
def pv (s V base z₀ z₁ : ℕ) (ptr : ComplexFeedbackInput.ArrayPins s) (i j t : ℕ) : ℤ :=
  if h : i < s + s ∧ j < s + s then ((WiredRowsGaussian.port s V base z₀ z₁ ptr ⟨i, h.1⟩ ⟨j, h.2⟩ t : ℕ) : ℤ)
  else 0

theorem pRd_pt (hP : ∀ x y c, (ptr x y c).length = W) {L : List ℤ} {k iq : ℕ} (hk : L.length = k)
    (x y : ℕ) (hx : x < s) (hy : y < s) (c : ℕ) (hc : c < 2) (t : ℕ) (ht : t < V)
    (hiq : iq < L.length) (h10 : 10 < L.length)
    (eW : L.getD 1 0 = W) (ea : L.getD 6 0 = a) (eq : L.getD iq 0 = ((x * s + y : ℕ) : ℤ))
    (et : L.getD 10 0 = t) :
    PT (pRd k iq c) L (fun m => HeapAt m a (encAP ptr)) [rz V (ptr ⟨x, hx⟩ ⟨y, hy⟩ ⟨c, hc⟩) t] 19
      (gB s W V base z₀ z₁) := by
  have hlen := encAP_length ptr W hP
  have hq : (x * s + y + 1) * (2 * W) ≤ s * s * (2 * W) := by
    apply Nat.mul_le_mul_right
    have : (x + 1) * s ≤ s * s := Nat.mul_le_mul_right _ hx
    rw [Nat.succ_mul] at this; omega
  have h2 : s * s * (2 * W) = s * (s * (2 * W)) := by ring
  have h1 : ((x * s + y) * 2 + c) * W + W ≤ (x * s + y + 1) * (2 * W) := by
    have : ((x * s + y) * 2 + c) * W + W = ((x * s + y) * 2 + c + 1) * W := by ring
    rw [this, show (x * s + y + 1) * (2 * W) = ((x * s + y) * 2 + 2) * W by ring]
    exact Nat.mul_le_mul_right _ (by omega)
  unfold pRd
  refine pt_mono (W := 11 + 2) ?_ (by norm_num) le_rfl
  refine pt_rdQ (W := W) (a := a) (q := x * s + y) (t := t) (c := c)
    (v := (((ptr ⟨x, hx⟩ ⟨y, hy⟩ ⟨c, hc⟩).getD (min t (W - 1)) 0 : ℕ) : ℤ)) hk (by omega) (by omega) hiq h10
    eW ea eq et (by simp [Atom.WS]) (by rfl) (by simp [TW5.outs, LProg.WS, Atom.WS])
    (by simp [TW5.outs, LProg.WS, Atom.WS]) (fun hW m hQ => ?_) (fun hW m hQ => ?_) (fun hW => ?_) (fun hW => ?_)
  · have e := encAP_getD ptr W hP ⟨x, hx⟩ ⟨y, hy⟩ ⟨c, hc⟩ (min t (W - 1)) (by omega)
    simp only at e
    rw [show a + ((x * s + y) * 2 + c) * W + min t (W - 1) = a + (((x * s + y) * 2 + c) * W + min t (W - 1)) by ring,
      hQ.2 _ (by rw [hlen]; omega), e]
  · have := hQ.1; rw [hlen] at this; omega
  · refine pt_mono (pt_eq (pt_outs [.lit 0] (by simp [Atom.WS])) ?_) (by simp) (by simp [argsLmax, Atom.lmax])
    simp only [rz]; rw [resize_getD _ _ _ ht, hP]; simp [Atom.ev, hW]
  · refine pt_mono (pt_eq (pt_outs [.var (L.length + 8)] (by simp [Atom.WS])) ?_) (by simp)
      (by simp [argsLmax, Atom.lmax])
    simp only [rz]; rw [resize_getD _ _ _ ht, hP]
    simp only [Atom.ev, List.map_cons, List.map_nil, getD_app_len, List.getD_cons_succ, List.getD_cons_zero]
    simp [hW]

theorem pB_pt (hP : ∀ x y c, (ptr x y c).length = W) (i j t : ℕ) (hi : i < s + s) (hj : j < s + s) (ht : t < V) :
    PT pB ([(s : ℤ), (W : ℤ), (V : ℤ), (base : ℤ), (z₀ : ℤ), (z₁ : ℤ), (a : ℤ)] ++ [((s + s : ℕ) : ℤ)] ++
      [(i : ℤ)] ++ [(j : ℤ)] ++ [(t : ℤ)]) (fun m => HeapAt m a (encAP ptr))
      [pv s V base z₀ z₁ ptr i j t] 27 (gB s W V base z₀ z₁) := by
  have h6 : 6 ≤ 6 * (s * s + 1) * (V + 1) := by nlinarith
  have hss : s * s * (6 * V) ≤ 6 * (s * s + 1) * (V + 1) := by nlinarith
  have hss2 : s * s ≤ 6 * (s * s + 1) * (V + 1) := by nlinarith
  unfold pB
  refine pt_mono (W := 1 + (1 + (1 + (1 + 23)))) ?_ (by norm_num) le_rfl
  refine pt_bind .lt (.var 8) (.var 0) (by simp [Atom.WS]) (by simp [Atom.WS])
    (x := if i < s then 1 else 0) (by simp [Atom.ev, Op.app]) ?_ (fun Z m hB _ _ _ _ => by
      have := gB_lt hB
      split_ifs
      · show 1 < 2 ^ Z; omega
      · show 0 < 2 ^ Z; omega)
  refine pt_bind .lt (.var 9) (.var 0) (by simp [Atom.WS]) (by simp [Atom.WS])
    (x := if j < s then 1 else 0) (by simp [Atom.ev, Op.app]) ?_ (fun Z m hB _ _ _ _ => by
      have := gB_lt hB
      split_ifs
      · show 1 < 2 ^ Z; omega
      · show 0 < 2 ^ Z; omega)
  by_cases hi' : i < s <;> by_cases hj' : j < s
  · -- the real part
    refine pt_iteT (.var 11) (by simp [Atom.WS]) (by simp [Atom.ev, hi']) ?_
      (by simp [pRd, rdQ, rdF, TW5.outs, LProg.WS, Atom.WS])
    refine pt_iteT (.var 12) (by simp [Atom.WS]) (by simp [Atom.ev, hj']) ?_
      (by simp [TW5.outs, LProg.WS, Atom.WS])
    refine pt_mono (W := 1 + (1 + 19)) ?_ (by norm_num) le_rfl
    have hq : i * s + j < s * s := by
      have : (i + 1) * s ≤ s * s := Nat.mul_le_mul_right _ hi'
      rw [Nat.succ_mul] at this; omega
    refine pt_bind .mul (.var 8) (.var 0) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := ((i * s : ℕ) : ℤ))
      (by simp [Atom.ev, Op.app]) ?_ (fun Z m hB _ _ _ _ => by have := gB_lt hB; simp only [Int.natAbs_natCast]; omega)
    refine pt_bind .add (.var 13) (.var 9) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := ((i * s + j : ℕ) : ℤ))
      (by simp [Atom.ev, Op.app]) ?_ (fun Z m hB _ _ _ _ => by have := gB_lt hB; simp only [Int.natAbs_natCast]; omega)
    refine pt_eq (pRd_pt hP (by simp) i j hi' hj' 0 (by norm_num) t ht (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp)) ?_
    simp only [pv, hi, hj, and_self, ↓reduceDIte, port_ll i j t hi' hj']
    rfl
  · -- the negated imaginary part
    refine pt_iteT (.var 11) (by simp [Atom.WS]) (by simp [Atom.ev, hi']) ?_
      (by simp [pRd, rdQ, rdF, TW5.outs, LProg.WS, Atom.WS])
    refine pt_iteF (.var 12) (by simp [Atom.WS]) (by simp [Atom.ev, hj']) ?_
      (by simp [pRd, rdQ, rdF, TW5.outs, LProg.WS, Atom.WS])
    refine pt_mono (W := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 2)))))))))) ?_ (by norm_num) le_rfl
    have hq : i * s + (j - s) < s * s := by
      have : (i + 1) * s ≤ s * s := Nat.mul_le_mul_right _ hi'
      rw [Nat.succ_mul] at this; omega
    have hq6 : (i * s + (j - s)) * (6 * V) + 6 * V ≤ s * s * (6 * V) := by
      have := Nat.mul_le_mul_right (6 * V) hq; rw [Nat.succ_mul] at this; omega
    have hq1 : (i * s + (j - s)) * 6 ≤ (i * s + (j - s)) * (6 * V) := Nat.mul_le_mul_left _ (by omega)
    refine pt_bind .sub (.var 9) (.var 0) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := ((j - s : ℕ) : ℤ))
      (by simp [Atom.ev, Op.app, Nat.cast_sub (show s ≤ j by omega)]) ?_
      (fun Z m hB _ _ _ _ => by have := gB_lt hB; simp only [Int.natAbs_natCast]; omega)
    refine pt_bind .mul (.var 8) (.var 0) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := ((i * s : ℕ) : ℤ))
      (by simp [Atom.ev, Op.app]) ?_ (fun Z m hB _ _ _ _ => by have := gB_lt hB; simp only [Int.natAbs_natCast]; omega)
    refine pt_bind .add (.var 14) (.var 13) (by simp [Atom.WS]) (by simp [Atom.WS])
      (x := ((i * s + (j - s) : ℕ) : ℤ))
      (by simp [Atom.ev, Op.app]) ?_ (fun Z m hB _ _ _ _ => by have := gB_lt hB; simp only [Int.natAbs_natCast]; omega)
    refine pt_bind .mul (.var 15) (.lit 6) (by simp [Atom.WS]) (by simp [Atom.WS])
      (x := (((i * s + (j - s)) * 6 : ℕ) : ℤ))
      (by simp [Atom.ev, Op.app]) ?_ (fun Z m hB _ _ _ _ => by have := gB_lt hB; simp only [Int.natAbs_natCast]; omega)
    refine pt_bind .mul (.var 16) (.var 2) (by simp [Atom.WS]) (by simp [Atom.WS])
      (x := (((i * s + (j - s)) * (6 * V) : ℕ) : ℤ))
      (by simp [Atom.ev, Op.app]; ring) ?_
      (fun Z m hB _ _ _ _ => by have := gB_lt hB; simp only [Int.natAbs_natCast]; omega)
    refine pt_bind .add (.var 3) (.var 17) (by simp [Atom.WS]) (by simp [Atom.WS])
      (x := ((base + (i * s + (j - s)) * (6 * V) : ℕ) : ℤ))
      (by simp [Atom.ev, Op.app]) ?_ (fun Z m hB _ _ _ _ => by have := gB_lt hB; simp only [Int.natAbs_natCast]; omega)
    refine pt_bind .add (.var 18) (.var 2) (by simp [Atom.WS]) (by simp [Atom.WS])
      (x := ((base + (i * s + (j - s)) * (6 * V) + V : ℕ) : ℤ))
      (by simp [Atom.ev, Op.app]) ?_ (fun Z m hB _ _ _ _ => by have := gB_lt hB; simp only [Int.natAbs_natCast]; omega)
    refine pt_bind .mul (.var 10) (.lit 5) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := ((5 * t : ℕ) : ℤ))
      (by simp [Atom.ev, Op.app]; ring) ?_
      (fun Z m hB _ _ _ _ => by have := gB_lt hB; simp only [Int.natAbs_natCast]; omega)
    refine pt_bind .add (.var 19) (.var 20) (by simp [Atom.WS]) (by simp [Atom.WS])
      (x := ((base + (i * s + (j - s)) * (6 * V) + V + 5 * t : ℕ) : ℤ))
      (by simp [Atom.ev, Op.app]) ?_ (fun Z m hB _ _ _ _ => by have := gB_lt hB; simp only [Int.natAbs_natCast]; omega)
    refine pt_bind .add (.var 21) (.lit 1) (by simp [Atom.WS]) (by simp [Atom.WS])
      (x := ((base + (i * s + (j - s)) * (6 * V) + V + 5 * t + 1 : ℕ) : ℤ))
      (by simp [Atom.ev, Op.app]) ?_ (fun Z m hB _ _ _ _ => by have := gB_lt hB; simp only [Int.natAbs_natCast]; omega)
    refine pt_mono (pt_eq (pt_outs [.var 22] (by simp [Atom.WS])) ?_) (by simp) (by simp [argsLmax, Atom.lmax])
    simp only [pv, hi, hj, and_self, ↓reduceDIte, port_lr i j t hi' (by omega) hj ht]
    simp [Atom.ev]
  · -- the imaginary part
    refine pt_iteF (.var 11) (by simp [Atom.WS]) (by simp [Atom.ev, hi']) ?_
      (by simp [pRd, rdQ, rdF, TW5.outs, LProg.WS, Atom.WS])
    refine pt_iteT (.var 12) (by simp [Atom.WS]) (by simp [Atom.ev, hj']) ?_
      (by simp [pRd, rdQ, rdF, TW5.outs, LProg.WS, Atom.WS])
    refine pt_mono (W := 1 + (1 + (1 + 19))) ?_ (by norm_num) le_rfl
    have hq : (i - s) * s + j < s * s := by
      have : (i - s + 1) * s ≤ s * s := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.succ_mul] at this; omega
    refine pt_bind .sub (.var 8) (.var 0) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := ((i - s : ℕ) : ℤ))
      (by simp [Atom.ev, Op.app, Nat.cast_sub (show s ≤ i by omega)]) ?_
      (fun Z m hB _ _ _ _ => by have := gB_lt hB; simp only [Int.natAbs_natCast]; omega)
    refine pt_bind .mul (.var 13) (.var 0) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := (((i - s) * s : ℕ) : ℤ))
      (by simp [Atom.ev, Op.app]) ?_ (fun Z m hB _ _ _ _ => by have := gB_lt hB; simp only [Int.natAbs_natCast]; omega)
    refine pt_bind .add (.var 14) (.var 9) (by simp [Atom.WS]) (by simp [Atom.WS])
      (x := (((i - s) * s + j : ℕ) : ℤ))
      (by simp [Atom.ev, Op.app]) ?_ (fun Z m hB _ _ _ _ => by have := gB_lt hB; simp only [Int.natAbs_natCast]; omega)
    refine pt_eq (pRd_pt hP (by simp) (i - s) j (by omega) hj' 1 (by norm_num) t ht (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp)) ?_
    simp only [pv, hi, hj, and_self, ↓reduceDIte, port_rl i j t (by omega) hi hj']
    rfl
  · -- the real part again
    refine pt_iteF (.var 11) (by simp [Atom.WS]) (by simp [Atom.ev, hi']) ?_
      (by simp [pRd, rdQ, rdF, TW5.outs, LProg.WS, Atom.WS])
    refine pt_iteF (.var 12) (by simp [Atom.WS]) (by simp [Atom.ev, hj']) ?_
      (by simp [pRd, rdQ, rdF, TW5.outs, LProg.WS, Atom.WS])
    refine pt_mono (W := 1 + (1 + (1 + (1 + 19)))) ?_ (by norm_num) le_rfl
    have hq : (i - s) * s + (j - s) < s * s := by
      have : (i - s + 1) * s ≤ s * s := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.succ_mul] at this; omega
    refine pt_bind .sub (.var 8) (.var 0) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := ((i - s : ℕ) : ℤ))
      (by simp [Atom.ev, Op.app, Nat.cast_sub (show s ≤ i by omega)]) ?_
      (fun Z m hB _ _ _ _ => by have := gB_lt hB; simp only [Int.natAbs_natCast]; omega)
    refine pt_bind .sub (.var 9) (.var 0) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := ((j - s : ℕ) : ℤ))
      (by simp [Atom.ev, Op.app, Nat.cast_sub (show s ≤ j by omega)]) ?_
      (fun Z m hB _ _ _ _ => by have := gB_lt hB; simp only [Int.natAbs_natCast]; omega)
    refine pt_bind .mul (.var 13) (.var 0) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := (((i - s) * s : ℕ) : ℤ))
      (by simp [Atom.ev, Op.app]) ?_ (fun Z m hB _ _ _ _ => by have := gB_lt hB; simp only [Int.natAbs_natCast]; omega)
    refine pt_bind .add (.var 15) (.var 14) (by simp [Atom.WS]) (by simp [Atom.WS])
      (x := (((i - s) * s + (j - s) : ℕ) : ℤ))
      (by simp [Atom.ev, Op.app]) ?_ (fun Z m hB _ _ _ _ => by have := gB_lt hB; simp only [Int.natAbs_natCast]; omega)
    refine pt_eq (pRd_pt hP (by simp) (i - s) (j - s) (by omega) (by omega) 0 (by norm_num) t ht (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp)) ?_
    simp only [pv, hi, hj, and_self, ↓reduceDIte, port_rr i j t (by omega) hi (by omega) hj]
    rfl

theorem gport_pt (hP : ∀ x y c, (ptr x y c).length = W) :
    PT gportP [(s : ℤ), (W : ℤ), (V : ℤ), (base : ℤ), (z₀ : ℤ), (z₁ : ℤ), (a : ℤ)] (fun m => HeapAt m a (encAP ptr))
      ((List.range (s + s)).flatMap fun i => (List.range (s + s)).flatMap fun j =>
        (List.range V).flatMap fun t => [pv s V base z₀ z₁ ptr i j t])
      (1 + (2 + (s + s) * (2 + (s + s) * (2 + V * 29 + 2) + 2))) (gB s W V base z₀ z₁) := by
  have hS := stableM_heapAt a (encAP ptr)
  unfold gportP
  refine pt_bind .add (.var 0) (.var 0) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := ((s + s : ℕ) : ℤ))
    (by simp [Atom.ev, Op.app]) ?_ (fun Z m hB _ _ _ _ => by
      have := gB_lt hB
      have : s ≤ 6 * (s * s + 1) * (V + 1) := le_trans (Nat.le_mul_self s) (by nlinarith)
      simp only [Int.natAbs_natCast]; omega)
  refine pt_mono (pt_loop (.var 7) (by simp [Atom.WS]) rfl (C := s + s) (by simp [Atom.ev]) hS
    (by simp [pB, pRd, rdQ, rdF, TW5.outs, LProg.WS, Atom.WS]) _ (fun _ => 2 + (s + s) * (2 + V * 29 + 2))
      _ (fun i hi => ?_)) (by simp) le_rfl
  refine pt_mono (pt_loop (.var 7) (by simp [Atom.WS]) rfl (C := s + s) (by simp [Atom.ev]) hS
    (by simp [pB, pRd, rdQ, rdF, TW5.outs, LProg.WS, Atom.WS]) _ (fun _ => 2 + V * 29)
      _ (fun j hj => ?_)) (by simp) le_rfl
  exact pt_mono (pt_loop (.var 2) (by simp [Atom.WS]) rfl (C := V) (by simp [Atom.ev]) hS
    (by simp [pB, pRd, rdQ, rdF, TW5.outs, LProg.WS, Atom.WS]) _ (fun _ => 27)
      _ (fun t ht => pB_pt hP i j t hi hj ht)) (by simp) le_rfl

/-- **The realification port** (`gport_twin` of the interface). -/
theorem gport_twin : ∃ (T : LProg) (C : ℕ), ∀ (s W V base z₀ z₁ : ℕ)
    (ptr : ComplexFeedbackInput.ArrayPins s) (a : ℕ), (∀ x y c, (ptr x y c).length = W) →
    IsTwin T 7 (fun xs m => xs = [(s : ℤ), (W : ℤ), (V : ℤ), (base : ℤ), (z₀ : ℤ), (z₁ : ℤ), (a : ℤ)] ∧
        HeapAt m a (encAP ptr))
      (fun _ _ => encPort V (WiredRowsGaussian.port s V base z₀ z₁ ptr))
      (fun _ => C * (s * s + 1) * (V + 1))
      (fun _ => (s + W + V + base + z₀ + z₁ + 6 * (s * s + 1) * (V + 1)).size + C) := by
  refine ⟨gportP, 150, fun s W V base z₀ z₁ ptr a hP => of_pt (gport_pt hP) ?_ ?_ (by simp [gB])⟩
  · unfold encPort
    rw [encL_flatMap]
    refine (finRange_flatMap _ _ _ (fun i hi => ?_)).symm
    rw [encL_flatMap]
    refine finRange_flatMap _ _ _ (fun j hj => ?_)
    rw [flatMap_single]
    simp only [encL, List.map_map]
    refine List.map_congr_left (fun t _ => ?_)
    simp [pv, hi, hj]
  · have e1 : 1 + (2 + (s + s) * (2 + (s + s) * (2 + V * 29 + 2) + 2)) =
        3 + 8 * s + 16 * (s * s) + 116 * (s * s * V) := by ring
    have e2 : 150 * (s * s + 1) * (V + 1) = 150 * (s * s * V) + 150 * (s * s) + 150 * V + 150 := by ring
    have : s ≤ s * s + 1 := by nlinarith
    rw [e1, e2]; omega

end Port

end RowsTwin

end RandomSubcubic

end LinearQuerySynthesis

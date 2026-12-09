import LinearQuerySynthesis.Consistency.UniformQGen.TW8.Amp3Body
import LinearQuerySynthesis.Consistency.UniformQGen.TW8.Amp3Q

/-!
* `body2T`: six bindings, then the main body.
* `matQT`: `Q` copied to the heap (`IsTwin.mat`), then `body2`.
* `body1T`: the width, `|D|` and the data offset read from the numbers, then `matQT`.
-/

set_option autoImplicit false

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

namespace Amp3T

open SLC Elem Elem.GenQ NumL IBC IBC.LP

/-- The output of the main body. -/
def mainO (W : ℕ) (Q : List ℕ) (osN : List (NOp Unit)) : List ℤ :=
  (encNL (fun _ : Unit => (0 : ℤ)) 1 osN ++ encE [EG.H W, EG.H (W + 1)]) ++
    (encE (phC W Q (cp0 W Q.length)) ++
      ((encE [EG.H (W + 1), EG.H W] ++ encNL (fun _ : Unit => (0 : ℤ)) 1 (nopAdjL osN)) ++
        (encE (phC W Q (cp1 W Q.length)) ++
          (encNL (fun _ : Unit => (0 : ℤ)) 1 osN ++ encE [EG.H W, EG.H (W + 1)]))))

/-- The work of `qP`. -/
def wQ (W d : ℕ) : ℕ := (2 + W * (4 + (2 + 9 * d) + 3 + 2)) + (1 + 2 * 2)

/-- The work of `body2`. -/
def wB2 (len q : ℕ) : ℕ := 1 + (1 + (1 + (1 + (1 + (1 + (100 * len + 1744 * q + 800))))))

/-- The work of the copy of `Q` and `body2`. -/
def wM (W : ℕ) (D : List ℕ) (len : ℕ) : ℕ :=
  wQ W D.length + 7 * (encL (qL W D)).length + wB2 len (qL W D).length + 10

/-! ### The constants (depth 15) -/

section B2

variable (W : ℕ) (Q : List ℕ) (osN : List (NOp Unit)) (a Bc : ℕ)

/-- The values `body2` binds (levels 15, …, 20). -/
def tl2 : List ℕ :=
  [W + 2, Q.length * 2, W + 2 + Q.length * 2, W + 2 + Q.length * 2 + 1, W + 2 + Q.length * 2 + 2, W + 1]

/-- What `body2` needs of the environment and the heap. -/
structure R2 (L : List ℕ) (m : Mem) : Prop where
  e2 : L.getD 2 0 = a
  e3 : L.getD 3 0 = osN.length
  e8 : L.getD 8 0 = W
  e12 : L.getD 12 0 = Q.length
  hE : HeapAt m a (encNL (fun _ : Unit => (0 : ℤ)) 1 osN)
  hQ : HeapAt m (L.getD 14 0) (encL Q)

theorem mainT2 (hK : ∀ o ∈ osN, nopTlen o ≤ 1) (hBc : 4 ≤ Bc) (hV : W + 2 + Q.length * 2 + 2 < 2 ^ Bc) :
    IsTwin mainP (15 + 5 + 1) (PC 15 (fun _ => tl2 W Q) (R2 W Q osN a) (5 + 1))
      (fun _ _ => mainO W Q osN) (fun _ => 100 * osN.length + 1744 * Q.length + 800) (fun _ => Bc) := by
  refine TW5.weaken (mainM W Q osN a Bc hK hBc hV) ?_ (fun _ _ _ _ => rfl) (fun _ _ _ _ => le_rfl)
    (fun _ _ _ _ => le_rfl)
  rintro xs m - ⟨L, hL, rfl, hR⟩
  refine ⟨L ++ tl2 W Q, rfl, ⟨by simp [hL, tl2], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hR.hE, ?_⟩
  · rw [getD_app_lt (by omega), hR.e2]
  · rw [getD_app_lt (by omega), hR.e3]
  · rw [getD_app_lt (by omega), hR.e8]
  · rw [getD_app_lt (by omega), hR.e12]
  · rw [getD_app_ge (by omega), hL]; rfl
  · rw [getD_app_ge (by omega), hL]; rfl
  · rw [getD_app_ge (by omega), hL]; rfl
  · rw [getD_app_ge (by omega), hL]; rfl
  · rw [getD_app_ge (by omega), hL]; rfl
  · rw [getD_app_lt (by omega)]; exact hR.hQ

/-- **The constants** `body2` (depth 15), then the main body. -/
theorem body2T (hK : ∀ o ∈ osN, nopTlen o ≤ 1) (hBc : 4 ≤ Bc) (hV : W + 2 + Q.length * 2 + 2 < 2 ^ Bc) :
    IsTwin body2 (15 + 0) (PC 15 (fun _ => tl2 W Q) (R2 W Q osN a) 0) (fun _ _ => mainO W Q osN)
      (fun _ => wB2 osN.length Q.length) (fun _ => Bc) := by
  have hF : ∀ ys zs : List ℤ, ys.length = 15 →
      (fun _ : List ℤ => mainO W Q osN) (ys ++ zs) = (fun _ : List ℤ => mainO W Q osN) ys :=
    fun _ _ _ => rfl
  have hr : ∀ r, r < 6 → ∀ (L : List ℕ) (m : Mem), L.length = 15 → R2 W Q osN a L m →
      r < ((fun _ : List ℕ => tl2 W Q) L).length := fun r hr _ _ _ _ => by simp [tl2]; omega
  have t5 := cBind (k0 := 15) (r := 5) (c := fun _ => tl2 W Q) (R := R2 W Q osN a)
    (F := fun _ => mainO W Q osN) hF .add (x := v 8) (y := .lit 1) (ws_var (by omega)) trivial
    (mainT2 W Q osN a Bc hK hBc hV) (hr 5 (by omega))
    (fun L m hL hR => by
      simp only [Atom.ev]
      rw [getD_lo hL (by norm_num), hR.e8]
      show (W : ℤ) + 1 = ((W + 1 : ℕ) : ℤ)
      omega)
    (fun _ _ _ _ => Or.inl (by show W + 1 < 2 ^ Bc; omega))
  have t4 := cBind (k0 := 15) (r := 4) (c := fun _ => tl2 W Q) (R := R2 W Q osN a)
    (F := fun _ => mainO W Q osN) hF .add (x := v 17) (y := .lit 2) (ws_var (by omega)) trivial t5
    (hr 4 (by omega))
    (fun L m hL hR => by
      simp only [Atom.ev]
      rw [getD_hi hL (by norm_num)]
      show ((W + 2 + Q.length * 2 : ℕ) : ℤ) + 2 = ((W + 2 + Q.length * 2 + 2 : ℕ) : ℤ)
      omega)
    (fun _ _ _ _ => Or.inl (by show W + 2 + Q.length * 2 + 2 < 2 ^ Bc; omega))
  have t3 := cBind (k0 := 15) (r := 3) (c := fun _ => tl2 W Q) (R := R2 W Q osN a)
    (F := fun _ => mainO W Q osN) hF .add (x := v 17) (y := .lit 1) (ws_var (by omega)) trivial t4
    (hr 3 (by omega))
    (fun L m hL hR => by
      simp only [Atom.ev]
      rw [getD_hi hL (by norm_num)]
      show ((W + 2 + Q.length * 2 : ℕ) : ℤ) + 1 = ((W + 2 + Q.length * 2 + 1 : ℕ) : ℤ)
      omega)
    (fun _ _ _ _ => Or.inl (by show W + 2 + Q.length * 2 + 1 < 2 ^ Bc; omega))
  have t2 := cBind (k0 := 15) (r := 2) (c := fun _ => tl2 W Q) (R := R2 W Q osN a)
    (F := fun _ => mainO W Q osN) hF .add (x := v 15) (y := v 16) (ws_var (by omega))
    (ws_var (by omega)) t3 (hr 2 (by omega))
    (fun L m hL hR => by
      simp only [Atom.ev]
      rw [getD_hi hL (by norm_num), getD_hi hL (by norm_num)]
      show ((W + 2 : ℕ) : ℤ) + ((Q.length * 2 : ℕ) : ℤ) = ((W + 2 + Q.length * 2 : ℕ) : ℤ)
      omega)
    (fun _ _ _ _ => Or.inl (by show W + 2 + Q.length * 2 < 2 ^ Bc; omega))
  have t1 := cBind (k0 := 15) (r := 1) (c := fun _ => tl2 W Q) (R := R2 W Q osN a)
    (F := fun _ => mainO W Q osN) hF .mul (x := v 12) (y := .lit 2) (ws_var (by omega)) trivial t2
    (hr 1 (by omega))
    (fun L m hL hR => by
      simp only [Atom.ev]
      rw [getD_lo hL (by norm_num), hR.e12]
      show ((Q.length : ℕ) : ℤ) * 2 = ((Q.length * 2 : ℕ) : ℤ)
      omega)
    (fun _ _ _ _ => Or.inl (by show Q.length * 2 < 2 ^ Bc; omega))
  exact cBind (k0 := 15) (r := 0) (c := fun _ => tl2 W Q) (R := R2 W Q osN a)
    (F := fun _ => mainO W Q osN) hF .add (x := v 8) (y := .lit 2) (ws_var (by omega)) trivial t1
    (hr 0 (by omega))
    (fun L m hL hR => by
      simp only [Atom.ev]
      rw [getD_lo hL (by norm_num), hR.e8]
      show (W : ℤ) + 2 = ((W + 2 : ℕ) : ℤ)
      omega)
    (fun _ _ _ _ => Or.inl (by show W + 2 < 2 ^ Bc; omega))

end B2

/-! ### The wires `Q` copied to the heap (depth 12) -/

/-- **`Q`, then the constants and the main body** (depth 12). -/
theorem matQT (W : ℕ) (D : List ℕ) (osN : List (NOp Unit)) (a Bc : ℕ) {pre : List ℤ → Mem → Prop}
    (hK : ∀ o ∈ osN, nopTlen o ≤ 1) (hBc : 4 ≤ Bc)
    (hV : W + 2 + (qL W D).length * 2 + 2 < 2 ^ Bc)
    (hP : ∀ xs m, xs.length = 12 → pre xs m → ∃ L : List ℕ, L.length = 12 ∧ xs = L.map Nat.cast ∧
      L.getD 2 0 = a ∧ L.getD 3 0 = osN.length ∧ L.getD 8 0 = W ∧ L.getD 10 0 = D.length ∧
      HeapAt m (L.getD 11 0) (encL D) ∧ HeapAt m a (encNL (fun _ : Unit => (0 : ℤ)) 1 osN)) :
    IsTwin (matP 12 (shiftP qP 12 1) body2) 12 pre (fun _ _ => mainO W (qL W D) osN)
      (fun _ => wM W D osN.length) (fun _ => Bc) := by
  have hq := TW5.weaken (qT W D Bc (by omega) (by omega)) (pre' := pre)
    (fun xs m hl hp => by
      obtain ⟨L, hL, hx, -, -, h8, h10, hD, -⟩ := hP xs m hl hp
      exact ⟨L, hL, hx, h8, h10, hD⟩)
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
  refine IsTwin.mat hq (body2T W (qL W D) osN a Bc hK hBc hV) ?_ _ _ (fun _ _ _ _ => le_rfl)
    (fun _ _ _ _ => ⟨le_rfl, le_rfl⟩)
  intro xs m hl hp
  obtain ⟨L, hL, rfl, h2, h3, h8, -, -, hE⟩ := hP xs m hl hp
  refine ⟨L ++ [(encL (qL W D)).length, (qP.run (L.map Nat.cast) m).heap.length + (encL (qL W D)).length,
    (qP.run (L.map Nat.cast) m).heap.length], by simp [hL], by simp [matEnv], ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [getD_app_lt (by omega), h2]
  · rw [getD_app_lt (by omega), h3]
  · rw [getD_app_lt (by omega), h8]
  · rw [getD_app_ge (by omega), hL]
    simp [encL]
  · exact heapAt_ext (TW5.heapAt_run hE _ _) _ _
  · rw [getD_app_ge (by omega), hL]
    exact heapAt_top _ _ _

/-! ### The numbers (depth 7) -/

section B1

variable (n p : ℕ) (osN : List (NOp Unit)) (a Bc : ℕ)

/-- The output of the numbers twin (row T-nums). -/
noncomputable def numsO : List ℤ :=
  [((numsE n p).sE : ℤ), (numsE n p).width, (numsE n p).width3, (numsE n p).resp, (numsE n p).k1,
    (numsE n p).eL, (numsE n p).eE, (numsE n p).nR, (numsE n p).rq0, (numsE n p).data.length] ++
    encL (numsE n p).data ++ [((numsE n p).addrIn.length : ℤ)] ++ encL (numsE n p).addrIn

theorem length_numsO : (numsO n p).length = 11 + (numsE n p).data.length + (numsE n p).addrIn.length := by
  simp [numsO, encL]
  omega

/-- The values `body1` binds (levels 7, …, 11). -/
noncomputable def c1 (L : List ℕ) : List ℕ :=
  [L.getD 6 0 + 1, (numsE n p).width, L.getD 6 0 + 9, (numsE n p).data.length, L.getD 6 0 + 10]

/-- What `body1` needs of the environment and the heap. -/
def R1 (L : List ℕ) (m : Mem) : Prop :=
  L.getD 2 0 = a ∧ L.getD 3 0 = osN.length ∧ HeapAt m a (encNL (fun _ : Unit => (0 : ℤ)) 1 osN) ∧
    HeapAt m (L.getD 6 0) (numsO n p)

theorem R1_lt {L : List ℕ} {m : Mem} (h : R1 n p osN a L m) {j : ℕ} (hj : j < 11) :
    L.getD 6 0 + j < m.heap.length := by
  have h1 := h.2.2.2.1
  have h2 := length_numsO n p
  omega

/-- **The numbers read** `body1` (depth 7), then `Q`, the constants and the main body. -/
theorem body1T (hK : ∀ o ∈ osN, nopTlen o ≤ 1) (hBc : 4 ≤ Bc)
    (hV : (numsE n p).width + 2 + (qL (numsE n p).width (numsE n p).data).length * 2 + 2 < 2 ^ Bc) :
    IsTwin body1 (7 + 0) (PC 7 (c1 n p) (R1 n p osN a) 0)
      (fun _ _ => mainO (numsE n p).width (qL (numsE n p).width (numsE n p).data) osN)
      (fun _ => 1 + (2 + (1 + (2 + (1 + wM (numsE n p).width (numsE n p).data osN.length))))) (fun _ => Bc) := by
  have hF : ∀ ys zs : List ℤ, ys.length = 7 →
      (fun _ : List ℤ => mainO (numsE n p).width (qL (numsE n p).width (numsE n p).data) osN) (ys ++ zs) =
        (fun _ : List ℤ => mainO (numsE n p).width (qL (numsE n p).width (numsE n p).data) osN) ys :=
    fun _ _ _ => rfl
  have hr : ∀ r, r < 5 → ∀ (L : List ℕ) (m : Mem), L.length = 7 → R1 n p osN a L m →
      r < (c1 n p L).length := fun r hr _ _ _ _ => by simp [c1]; omega
  have t5 := matQT (numsE n p).width (numsE n p).data osN a Bc (pre := PC 7 (c1 n p) (R1 n p osN a) 5)
    hK hBc hV (fun xs m hl hp => by
      obtain ⟨L, hL, rfl, h2, h3, hE, hN⟩ := hp
      refine ⟨L ++ (c1 n p L).take 5, by simp [hL, c1], rfl, ?_, ?_, ?_, ?_, ?_, hE⟩
      · rw [getD_app_lt (by omega), h2]
      · rw [getD_app_lt (by omega), h3]
      · rw [getD_app_ge (by omega), hL]; rfl
      · rw [getD_app_ge (by omega), hL]; rfl
      · rw [getD_app_ge (by omega), hL]
        exact TW5.heapAt_drop (TW5.heapAt_take (TW5.heapAt_take hN)))
  have t4 := cBind (k0 := 7) (r := 4) (c := c1 n p) (R := R1 n p osN a) hF .add (x := v 6) (y := .lit 10)
    (ws_var (by omega)) trivial t5 (hr 4 (by omega))
    (fun L m hL _ => by
      simp only [Atom.ev]
      rw [getD_lo hL (by norm_num)]
      show ((L.getD 6 0 : ℕ) : ℤ) + 10 = ((L.getD 6 0 + 10 : ℕ) : ℤ)
      omega)
    (fun L m _ hR => Or.inr (R1_lt n p osN a hR (by norm_num)))
  have t3 := cGet (k0 := 7) (r := 3) (c := c1 n p) (R := R1 n p osN a) hF (x := v 9) (ws_var (by omega))
    t4 (hr 3 (by omega))
    (fun L m hL hR => by
      simp only [Atom.ev]
      rw [getD_hi hL (by norm_num)]
      show (((L.getD 6 0 + 9 : ℕ)) : ℤ).toNat < _
      rw [Int.toNat_natCast]
      exact R1_lt n p osN a hR (by norm_num))
    (fun L m hL hR => by
      simp only [Atom.ev]
      rw [getD_hi hL (by norm_num)]
      show m.heap.getD (((L.getD 6 0 + 9 : ℕ)) : ℤ).toNat 0 = (((numsE n p).data.length : ℕ) : ℤ)
      rw [Int.toNat_natCast, TW5.heapAt_read hR.2.2.2 (by rw [length_numsO]; omega)]
      rfl)
  have t2 := cBind (k0 := 7) (r := 2) (c := c1 n p) (R := R1 n p osN a) hF .add (x := v 6) (y := .lit 9)
    (ws_var (by omega)) trivial t3 (hr 2 (by omega))
    (fun L m hL _ => by
      simp only [Atom.ev]
      rw [getD_lo hL (by norm_num)]
      show ((L.getD 6 0 : ℕ) : ℤ) + 9 = ((L.getD 6 0 + 9 : ℕ) : ℤ)
      omega)
    (fun L m _ hR => Or.inr (R1_lt n p osN a hR (by norm_num)))
  have t1 := cGet (k0 := 7) (r := 1) (c := c1 n p) (R := R1 n p osN a) hF (x := v 7) (ws_var (by omega))
    t2 (hr 1 (by omega))
    (fun L m hL hR => by
      simp only [Atom.ev]
      rw [getD_hi hL (by norm_num)]
      show (((L.getD 6 0 + 1 : ℕ)) : ℤ).toNat < _
      rw [Int.toNat_natCast]
      exact R1_lt n p osN a hR (by norm_num))
    (fun L m hL hR => by
      simp only [Atom.ev]
      rw [getD_hi hL (by norm_num)]
      show m.heap.getD (((L.getD 6 0 + 1 : ℕ)) : ℤ).toNat 0 = (((numsE n p).width : ℕ) : ℤ)
      rw [Int.toNat_natCast, TW5.heapAt_read hR.2.2.2 (by rw [length_numsO]; omega)]
      rfl)
  exact cBind (k0 := 7) (r := 0) (c := c1 n p) (R := R1 n p osN a) hF .add (x := v 6) (y := .lit 1)
    (ws_var (by omega)) trivial t1 (hr 0 (by omega))
    (fun L m hL _ => by
      simp only [Atom.ev]
      rw [getD_lo hL (by norm_num)]
      show ((L.getD 6 0 : ℕ) : ℤ) + 1 = ((L.getD 6 0 + 1 : ℕ) : ℤ)
      omega)
    (fun L m _ hR => Or.inr (R1_lt n p osN a hR (by norm_num)))

end B1

end Amp3T

end GenA2

end RS

end Refined

end LinearQuerySynthesis


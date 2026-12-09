import LinearQuerySynthesis.Consistency.UniformQGen.TW3.UnGlue
import LinearQuerySynthesis.Consistency.UniformQGen.TW3.LeafDefs

set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1000000

/-!
The leaves (twins over `[n, p, i, t₁, t₂]` resp. `[n, p, i]`, values depending on `n p i` only, at
levels `i + 1 ≤ J`):

* `ColLeaf`: `encNLU tgP (colE n p i (tgAt J i t₁) (tgAt J i t₂))` (the numbered column preparation);
* `RowLeaf`: `encNLU tgP (rowE n p i (tgAt J i t₁) (tgAt J i t₂))` (the numbered row preparation);
* `G4Leaf`: `encC (g4E n p i)` (the numbered degree test).

**`unIn_twin_of`**, **`unOut_twin_of`**: assemble the input- and output-transform twins from the three leaf twins. The programs: copy `c₅` (`cpyP`), the column leaf, copy `c₂`, the row leaf
copied to the heap and written adjoint (`mat_adj_twin`), the degree-test leaf, copy `c₅` (then `c₆`).
Work: `21 (2 |c₅| + |c₂| (+ |c₆|))` (`7` per written number of the transforms, at most `7 · wsz`) plus
a polynomial in `n + p` from the leaves.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

open IBC IBC.LP Elem Elem.GenQ NumL

/-! ### The values -/

theorem unIn_value (n p i : ℕ) (c₅ c₂ : ECirc (WL n p (i + 1))) :
    encNLU tgP ((unInE n p i c₅ c₂).map (EOp.num num)) =
      encC (ECirc.map num c₅) ++ (encNLU tgP (colE n p i (tgAt (Prm.J n) i 0) (tgAt (Prm.J n) i 1)) ++
        (encC (ECirc.map num c₂) ++
          (encNLU tgP (nopAdjL (rowE n p i (tgAt (Prm.J n) i 2) (tgAt (Prm.J n) i 3))) ++
            (encC (g4E n p i) ++ encC (ECirc.map num c₅))))) := by
  rw [unInE_num, unInXN]
  simp only [tw3_encNLU_append, encNLU_nofCirc, nadjL_eq_nopAdjL, List.append_assoc]

theorem unOut_value (n p i : ℕ) (c₅ c₂ c₆ : ECirc (WL n p (i + 1))) :
    encNLU tgP ((unOutE n p i c₅ c₂ c₆).map (EOp.num num)) =
      encC (ECirc.map num c₅) ++ (encNLU tgP (colE n p i (tgAt (Prm.J n) i 4) (tgAt (Prm.J n) i 5)) ++
        (encC (ECirc.map num c₂) ++
          (encNLU tgP (nopAdjL (rowE n p i (tgAt (Prm.J n) i 2) (tgAt (Prm.J n) i 3))) ++
            (encC (g4E n p i) ++ (encC (ECirc.map num c₅) ++ encC (ECirc.map num c₆)))))) := by
  rw [unOutE_num, unOutXN]
  simp only [tw3_encNLU_append, encNLU_nofCirc, nadjL_eq_nopAdjL, List.append_assoc]

theorem unIn_wsz (n p i : ℕ) (c₅ c₂ : ECirc (WL n p (i + 1))) :
    3 * (2 * c₅.length + c₂.length) ≤ wszT ((unInE n p i c₅ c₂).map (EOp.num num)) := by
  rw [unInE_num, unInXN]
  simp only [wszT_append, wszT_nofCirc, ECirc.length_map]
  omega

theorem unOut_wsz (n p i : ℕ) (c₅ c₂ c₆ : ECirc (WL n p (i + 1))) :
    3 * (2 * c₅.length + c₂.length + c₆.length) ≤ wszT ((unOutE n p i c₅ c₂ c₆).map (EOp.num num)) := by
  rw [unOutE_num, unOutXN]
  simp only [wszT_append, wszT_nofCirc, ECirc.length_map]
  omega

/-! ### Small facts -/

theorem lit_lt8 {Z : ℕ} (hZ : 3 ≤ Z) {a : Atom} (ha : a = .lit 0 ∨ a = .lit 1 ∨ a = .lit 2 ∨ a = .lit 3 ∨
    a = .lit 4 ∨ a = .lit 5) : a.Lit Z := by
  have : 2 ^ 3 ≤ 2 ^ Z := Nat.pow_le_pow_right (by norm_num) hZ
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Atom.Lit] <;> norm_num <;> omega

theorem pow_le_big {N S x J : ℕ} (hN : N ≤ S) (hS : 1 ≤ S) (hx : x ≤ J) : N ^ x ≤ S ^ J :=
  (Nat.pow_le_pow_left hN x).trans (Nat.pow_le_pow_right hS hx)

/-! ### The programs -/

/-- **The program of T-unIn** (parameters `[n, p, i, a₅, |c₅|, a₂, |c₂|]`). -/
def unInP (TC TR TG PA : LProg) : LProg :=
  .seq (cpyP 7 3 4)
    (.seq (TC.call 5 7 [.var 0, .var 1, .var 2, .lit 0, .lit 1])
      (.seq (cpyP 7 5 6)
        (.seq (matP 7 (shiftP (TR.call 5 7 [.var 0, .var 1, .var 2, .lit 2, .lit 3]) 7 1)
            (PA.call 2 10 [.var 9, .var 7]))
          (.seq (TG.call 3 7 [.var 0, .var 1, .var 2]) (cpyP 7 3 4)))))

/-- **The program of T-unOut** (parameters `[n, p, i, a₅, |c₅|, a₂, |c₂|, a₆, |c₆|]`). -/
def unOutP (TC TR TG PA : LProg) : LProg :=
  .seq (cpyP 9 3 4)
    (.seq (TC.call 5 9 [.var 0, .var 1, .var 2, .lit 4, .lit 5])
      (.seq (cpyP 9 5 6)
        (.seq (matP 9 (shiftP (TR.call 5 9 [.var 0, .var 1, .var 2, .lit 2, .lit 3]) 9 1)
            (PA.call 2 12 [.var 11, .var 9]))
          (.seq (TG.call 3 9 [.var 0, .var 1, .var 2]) (.seq (cpyP 9 3 4) (cpyP 9 7 8))))))

/-! ### The reductions -/

theorem unIn_twin_of (hC : ColLeaf) (hR : RowLeaf) (hG : G4Leaf) :
    ∃ (T : LProg) (C j : ℕ), ∀ (n p : ℕ) (i : ℕ) (c₅ c₂ : ECirc (WL n p (i + 1))) (a₅ a₂ : ℕ),
    IsTwin T 7 (fun xs m => xs = [(n : ℤ), (p : ℤ), (i : ℤ), (a₅ : ℤ), (c₅.length : ℤ), (a₂ : ℤ), (c₂.length : ℤ)] ∧ (i + 1 ≤ Prm.J n) ∧ (HeapAt m a₅ (encC (ECirc.map num c₅))) ∧ (HeapAt m a₂ (encC (ECirc.map num c₂))))
      (fun _ _ => encNLU tgP ((unInE n p i c₅ c₂).map (EOp.num num)))
      (fun _ => 64 * wszT ((unInE n p i c₅ c₂).map (EOp.num num)) + C * (n + p + c₅.length + c₂.length + 1) ^ j) (fun _ => C * (n + p + 1)) := by
  obtain ⟨TC, Cc, jc, hTC⟩ := hC
  obtain ⟨TR, Cr, jr, hTR⟩ := hR
  obtain ⟨TG, Cg, jg, hTG⟩ := hG
  obtain ⟨PA, hPA⟩ := adjNLU_twin
  refine ⟨unInP TC TR TG PA, Cc + 68 * Cr + Cg + 60, jc + jr + jg, ?_⟩
  intro n p i c₅ c₂ a₅ a₂
  set D := Cc + 68 * Cr + Cg + 60 with hD
  set xs₀ : List ℤ := [(n : ℤ), (p : ℤ), (i : ℤ), (a₅ : ℤ), (c₅.length : ℤ), (a₂ : ℤ), (c₂.length : ℤ)]
    with hxs₀
  set Q : Mem → Prop := fun m => (i + 1 ≤ Prm.J n) ∧ (HeapAt m a₅ (encC (ECirc.map num c₅))) ∧
    (HeapAt m a₂ (encC (ECirc.map num c₂))) with hQdef
  have hQ : StableH Q := stableH_and (stableH_const _) (stableH_and (stableH_heapAt _ _) (stableH_heapAt _ _))
  have hN1 : 1 ≤ n + p + 1 := by omega
  have hBc3 : 3 ≤ D * (n + p + 1) := le_trans (by omega) (Nat.le_mul_of_pos_right D hN1)
  have hlit : ∀ Z, D * (n + p + 1) ≤ Z → ∀ (k₁ k₂ : ℕ), k₁ ≤ 5 → k₂ ≤ 5 →
      ∀ a ∈ [Atom.var 0, .var 1, .var 2, .lit (k₁ : ℤ), .lit (k₂ : ℤ)], a.Lit Z := by
    intro Z hZ k₁ k₂ h₁ h₂ a ha
    have h8 : 2 ^ 3 ≤ 2 ^ Z := Nat.pow_le_pow_right (by norm_num) (by omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl <;> simp only [Atom.Lit, Int.natAbs_natCast] <;> omega
  have hlit3 : ∀ Z, D * (n + p + 1) ≤ Z → ∀ a ∈ [Atom.var 0, .var 1, .var 2], a.Lit Z := by
    intro Z _ a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl <;> trivial
  have hws5 : ∀ (k₁ k₂ : ℤ), ∀ a ∈ [Atom.var 0, .var 1, .var 2, .lit k₁, .lit k₂], a.WS 7 := by
    intro k₁ k₂ a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl <;> simp [Atom.WS]
  have hws3 : ∀ a ∈ [Atom.var 0, .var 1, .var 2], a.WS 7 := by
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl <;> simp [Atom.WS]
  -- the pieces
  have h1 := cpy_twin (d := 7) (a := 3) (l := 4) (by norm_num) (by norm_num)
    (pre := fun xs m => xs = xs₀ ∧ Q m) (ECirc.map num c₅) a₅
    (by rintro xs m _ ⟨rfl, hq⟩; exact ⟨by simp [hxs₀], by simp [hxs₀, ECirc.length_map], hq.2.1⟩)
    (fun _ => D * (n + p + 1))
  have h3 := cpy_twin (d := 7) (a := 5) (l := 6) (by norm_num) (by norm_num)
    (pre := fun xs m => xs = xs₀ ∧ Q m) (ECirc.map num c₂) a₂
    (by rintro xs m _ ⟨rfl, hq⟩; exact ⟨by simp [hxs₀], by simp [hxs₀, ECirc.length_map], hq.2.2⟩)
    (fun _ => D * (n + p + 1))
  have h2 := leaf_call (d := 7) (xs₀ := xs₀) (hTC n p i 0 1) rfl (hws5 0 1) (by simp [hxs₀, argVals, Atom.ev])
    (R := Q) (fun _ hq => hq.1) (D * (n + p + 1))
    (Nat.mul_le_mul_right _ (by omega)) (fun Z hZ => hlit Z hZ 0 1 (by norm_num) (by norm_num))
  have h5 := leaf_call (d := 7) (xs₀ := xs₀) (hTG n p i) rfl hws3 (by simp [hxs₀, argVals, Atom.ev])
    (R := Q) (fun _ hq => hq.1) (D * (n + p + 1))
    (Nat.mul_le_mul_right _ (by omega)) hlit3
  have hr := leaf_call (d := 7) (xs₀ := xs₀) (hTR n p i 2 3) rfl (hws5 2 3) (by simp [hxs₀, argVals, Atom.ev])
    (R := Q) (fun _ hq => hq.1) (D * (n + p + 1))
    (Nat.mul_le_mul_right _ (by omega)) (fun Z hZ => hlit Z hZ 2 3 (by norm_num) (by norm_num))
  have h4 := mat_adj_twin (k := 7) (xs₀ := xs₀) (by simp [hxs₀]) tgP _ hr (fun a => hPA tgP _ a) hBc3
  have hseq := seqK hQ h1 (seqK hQ h2 (seqK hQ h3 (seqK hQ h4 (seqK hQ h5 h1))))
  refine hseq.mono (fun _ _ _ h => h) (fun _ _ _ _ => (unIn_value n p i c₅ c₂).symm) ?_ (fun _ => le_refl _)
  intro _
  -- the work
  have hw := unIn_wsz n p i c₅ c₂
  have l5 : (ECirc.map num c₅).length = c₅.length := ECirc.length_map _ _
  have l2 : (ECirc.map num c₂).length = c₂.length := ECirc.length_map _ _
  rw [l5, l2]
  set S := n + p + c₅.length + c₂.length + 1
  set X := S ^ (jc + jr + jg)
  have hS : 1 ≤ S := by omega
  have hX : 1 ≤ X := Nat.one_le_pow _ _ hS
  have hc : Cc * (n + p + 1) ^ jc ≤ Cc * X := Nat.mul_le_mul_left _ (pow_le_big (by omega) hS (by omega))
  have hr' : Cr * (n + p + 1) ^ jr ≤ Cr * X := Nat.mul_le_mul_left _ (pow_le_big (by omega) hS (by omega))
  have hg : Cg * (n + p + 1) ^ jg ≤ Cg * X := Nat.mul_le_mul_left _ (pow_le_big (by omega) hS (by omega))
  have e1 : D * X = Cc * X + 68 * (Cr * X) + Cg * X + 60 * X := by rw [hD]; ring
  rw [e1]
  omega

theorem unOut_twin_of (hC : ColLeaf) (hR : RowLeaf) (hG : G4Leaf) :
    ∃ (T : LProg) (C j : ℕ), ∀ (n p : ℕ) (i : ℕ) (c₅ c₂ c₆ : ECirc (WL n p (i + 1))) (a₅ a₂ a₆ : ℕ),
    IsTwin T 9 (fun xs m => xs = [(n : ℤ), (p : ℤ), (i : ℤ), (a₅ : ℤ), (c₅.length : ℤ), (a₂ : ℤ), (c₂.length : ℤ), (a₆ : ℤ), (c₆.length : ℤ)] ∧ (i + 1 ≤ Prm.J n) ∧ (HeapAt m a₅ (encC (ECirc.map num c₅))) ∧ (HeapAt m a₂ (encC (ECirc.map num c₂))) ∧ (HeapAt m a₆ (encC (ECirc.map num c₆))))
      (fun _ _ => encNLU tgP ((unOutE n p i c₅ c₂ c₆).map (EOp.num num)))
      (fun _ => 64 * wszT ((unOutE n p i c₅ c₂ c₆).map (EOp.num num)) + C * (n + p + c₅.length + c₂.length + c₆.length + 1) ^ j) (fun _ => C * (n + p + 1)) := by
  obtain ⟨TC, Cc, jc, hTC⟩ := hC
  obtain ⟨TR, Cr, jr, hTR⟩ := hR
  obtain ⟨TG, Cg, jg, hTG⟩ := hG
  obtain ⟨PA, hPA⟩ := adjNLU_twin
  refine ⟨unOutP TC TR TG PA, Cc + 68 * Cr + Cg + 60, jc + jr + jg, ?_⟩
  intro n p i c₅ c₂ c₆ a₅ a₂ a₆
  set D := Cc + 68 * Cr + Cg + 60 with hD
  set xs₀ : List ℤ := [(n : ℤ), (p : ℤ), (i : ℤ), (a₅ : ℤ), (c₅.length : ℤ), (a₂ : ℤ), (c₂.length : ℤ),
    (a₆ : ℤ), (c₆.length : ℤ)] with hxs₀
  set Q : Mem → Prop := fun m => (i + 1 ≤ Prm.J n) ∧ (HeapAt m a₅ (encC (ECirc.map num c₅))) ∧
    (HeapAt m a₂ (encC (ECirc.map num c₂))) ∧ (HeapAt m a₆ (encC (ECirc.map num c₆))) with hQdef
  have hQ : StableH Q := stableH_and (stableH_const _)
    (stableH_and (stableH_heapAt _ _) (stableH_and (stableH_heapAt _ _) (stableH_heapAt _ _)))
  have hN1 : 1 ≤ n + p + 1 := by omega
  have hBc3 : 3 ≤ D * (n + p + 1) := le_trans (by omega) (Nat.le_mul_of_pos_right D hN1)
  have hlit : ∀ Z, D * (n + p + 1) ≤ Z → ∀ (k₁ k₂ : ℕ), k₁ ≤ 5 → k₂ ≤ 5 →
      ∀ a ∈ [Atom.var 0, .var 1, .var 2, .lit (k₁ : ℤ), .lit (k₂ : ℤ)], a.Lit Z := by
    intro Z hZ k₁ k₂ h₁ h₂ a ha
    have h8 : 2 ^ 3 ≤ 2 ^ Z := Nat.pow_le_pow_right (by norm_num) (by omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl <;> simp only [Atom.Lit, Int.natAbs_natCast] <;> omega
  have hlit3 : ∀ Z, D * (n + p + 1) ≤ Z → ∀ a ∈ [Atom.var 0, .var 1, .var 2], a.Lit Z := by
    intro Z _ a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl <;> trivial
  have hws5 : ∀ (k₁ k₂ : ℤ), ∀ a ∈ [Atom.var 0, .var 1, .var 2, .lit k₁, .lit k₂], a.WS 9 := by
    intro k₁ k₂ a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl <;> simp [Atom.WS]
  have hws3 : ∀ a ∈ [Atom.var 0, .var 1, .var 2], a.WS 9 := by
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl <;> simp [Atom.WS]
  have h1 := cpy_twin (d := 9) (a := 3) (l := 4) (by norm_num) (by norm_num)
    (pre := fun xs m => xs = xs₀ ∧ Q m) (ECirc.map num c₅) a₅
    (by rintro xs m _ ⟨rfl, hq⟩; exact ⟨by simp [hxs₀], by simp [hxs₀, ECirc.length_map], hq.2.1⟩)
    (fun _ => D * (n + p + 1))
  have h3 := cpy_twin (d := 9) (a := 5) (l := 6) (by norm_num) (by norm_num)
    (pre := fun xs m => xs = xs₀ ∧ Q m) (ECirc.map num c₂) a₂
    (by rintro xs m _ ⟨rfl, hq⟩; exact ⟨by simp [hxs₀], by simp [hxs₀, ECirc.length_map], hq.2.2.1⟩)
    (fun _ => D * (n + p + 1))
  have h7 := cpy_twin (d := 9) (a := 7) (l := 8) (by norm_num) (by norm_num)
    (pre := fun xs m => xs = xs₀ ∧ Q m) (ECirc.map num c₆) a₆
    (by rintro xs m _ ⟨rfl, hq⟩; exact ⟨by simp [hxs₀], by simp [hxs₀, ECirc.length_map], hq.2.2.2⟩)
    (fun _ => D * (n + p + 1))
  have h2 := leaf_call (d := 9) (xs₀ := xs₀) (hTC n p i 4 5) rfl (hws5 4 5) (by simp [hxs₀, argVals, Atom.ev])
    (R := Q) (fun _ hq => hq.1) (D * (n + p + 1))
    (Nat.mul_le_mul_right _ (by omega)) (fun Z hZ => hlit Z hZ 4 5 (by norm_num) (by norm_num))
  have h5 := leaf_call (d := 9) (xs₀ := xs₀) (hTG n p i) rfl hws3 (by simp [hxs₀, argVals, Atom.ev])
    (R := Q) (fun _ hq => hq.1) (D * (n + p + 1))
    (Nat.mul_le_mul_right _ (by omega)) hlit3
  have hr := leaf_call (d := 9) (xs₀ := xs₀) (hTR n p i 2 3) rfl (hws5 2 3) (by simp [hxs₀, argVals, Atom.ev])
    (R := Q) (fun _ hq => hq.1) (D * (n + p + 1))
    (Nat.mul_le_mul_right _ (by omega)) (fun Z hZ => hlit Z hZ 2 3 (by norm_num) (by norm_num))
  have h4 := mat_adj_twin (k := 9) (xs₀ := xs₀) (by simp [hxs₀]) tgP _ hr (fun a => hPA tgP _ a) hBc3
  have hseq := seqK hQ h1 (seqK hQ h2 (seqK hQ h3 (seqK hQ h4 (seqK hQ h5 (seqK hQ h1 h7)))))
  refine hseq.mono (fun _ _ _ h => h) (fun _ _ _ _ => (unOut_value n p i c₅ c₂ c₆).symm) ?_
    (fun _ => le_refl _)
  intro _
  have hw := unOut_wsz n p i c₅ c₂ c₆
  have l5 : (ECirc.map num c₅).length = c₅.length := ECirc.length_map _ _
  have l2 : (ECirc.map num c₂).length = c₂.length := ECirc.length_map _ _
  have l6 : (ECirc.map num c₆).length = c₆.length := ECirc.length_map _ _
  rw [l5, l2, l6]
  set S := n + p + c₅.length + c₂.length + c₆.length + 1
  set X := S ^ (jc + jr + jg)
  have hS : 1 ≤ S := by omega
  have hX : 1 ≤ X := Nat.one_le_pow _ _ hS
  have hc : Cc * (n + p + 1) ^ jc ≤ Cc * X := Nat.mul_le_mul_left _ (pow_le_big (by omega) hS (by omega))
  have hr' : Cr * (n + p + 1) ^ jr ≤ Cr * X := Nat.mul_le_mul_left _ (pow_le_big (by omega) hS (by omega))
  have hg : Cg * (n + p + 1) ^ jg ≤ Cg * X := Nat.mul_le_mul_left _ (pow_le_big (by omega) hS (by omega))
  have e1 : D * X = Cc * X + 68 * (Cr * X) + Cg * X + 60 * X := by rw [hD]; ring
  rw [e1]
  omega

end GenA2

end RS

end Refined

end LinearQuerySynthesis

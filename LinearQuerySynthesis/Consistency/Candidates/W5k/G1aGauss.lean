import LinearQuerySynthesis.Consistency.TerminalRows.TwinLX.P_TW9CircM
import LinearQuerySynthesis.Consistency.Candidates.W5k.G1aRead
set_option autoImplicit false

/-!
`gauss_twin`: the twin of `WiredRowsGaussian.gates s V base z₀ z₁ ptr` (one ripple subtraction per
entry) from the pin words `ptr` on the heap (`encAP`, all words of width `W`).
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace RowsTwin

open IBC IBC.LP IBC.LP.TW5 SLC TwinRC Elem OracleRecords WordNumerics HornerTwin

/-! ## The gate lists -/

theorem negs_eq (W base z₀ z₁ : ℕ) (inputs : ℕ → List ℕ) : ∀ n : ℕ,
    WiredRowsGaussian.negs W base z₀ z₁ inputs n =
      (List.range n).flatMap fun j => SLC.subG (base + j * (6 * W)) (List.replicate W z₀) (inputs j) z₁
  | 0 => rfl
  | n + 1 => by
    rw [WiredRowsGaussian.negs, negs_eq W base z₀ z₁ inputs n, List.range_succ, List.flatMap_append,
      List.flatMap_cons, List.flatMap_nil, List.append_nil]

theorem notW_eq : ∀ (k : ℕ) (bs : List ℕ), notW k bs = bs.map Gt.not := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.TwinLX.TW9.notW_eq, *]

theorem addW_eq : ∀ (n k : ℕ) (as bs : List ℕ) (c : ℕ), as.length = n → bs.length = n →
    addW k as bs c = (List.range n).flatMap fun i =>
      fullAdd (k + 5 * i) (as.getD i 0) (bs.getD i 0) (if i = 0 then c else k + 5 * i - 1)
  | 0, k, [], [], c, _, _ => by simp [addW]
  | n + 1, k, a :: as, b :: bs, c, ha, hb => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at ha hb
    rw [addW, addW_eq n (k + 5) as bs (k + 4) ha hb, List.range_succ_eq_map, List.flatMap_cons,
      List.flatMap_map]
    simp only [Nat.mul_zero, Nat.add_zero, List.getD_cons_zero, ↓reduceIte, List.getD_cons_succ]
    congr 1
    refine List.flatMap_congr (fun i _ => ?_)
    simp only [Nat.succ_eq_add_one, Nat.add_one_ne_zero, ↓reduceIte]
    have e1 : k + 5 + 5 * i = k + 5 * (i + 1) := by ring
    rw [e1]
    congr 1
    split_ifs <;> omega

/-- The fifteen numbers of full adder `i` of the subtraction at `k` (`V` bits). -/
def addL (k V z₀ z₁ i : ℕ) : List ℤ :=
  [3, (z₀ : ℤ), ((k + i : ℕ) : ℤ), 3, ((k + V + 5 * i : ℕ) : ℤ),
    (((if i = 0 then z₁ else k + V + 5 * i - 1) : ℕ) : ℤ), 2, (z₀ : ℤ), ((k + i : ℕ) : ℤ), 2,
    ((k + V + 5 * i : ℕ) : ℤ), (((if i = 0 then z₁ else k + V + 5 * i - 1) : ℕ) : ℤ), 3,
    ((k + V + 5 * i + 2 : ℕ) : ℤ), ((k + V + 5 * i + 3 : ℕ) : ℤ)]

theorem encGtL_subG (k V z₀ z₁ : ℕ) (bs : List ℕ) (hbs : bs.length = V) :
    encGtL (SLC.subG k (List.replicate V z₀) bs z₁) =
      (List.range V).flatMap (fun i => [1, ((bs.getD i 0 : ℕ) : ℤ), 0]) ++
        (List.range V).flatMap (addL k V z₀ z₁) := by
  rw [SLC.subG, encGtL, List.flatMap_append, notW_eq, hbs,
    addW_eq V (k + V) _ _ z₁ (by simp) (by simp), List.flatMap_assoc]
  congr 1
  · conv_lhs => rw [eq_map_getD bs 0, hbs]
    simp [List.flatMap_map, encGt]
  · refine List.flatMap_congr (fun i hi => ?_)
    have hi := List.mem_range.mp hi
    have h1 : (List.replicate V z₀).getD i 0 = z₀ := by simp [List.getD_eq_getElem?_getD, hi]
    have h2 : (List.range' k V).getD i 0 = k + i := by simp [List.getD_eq_getElem?_getD, hi]
    rw [h1, h2]
    rfl

theorem imag_length {s : ℕ} (V : ℕ) (ptr : ComplexFeedbackInput.ArrayPins s) (j : ℕ) (hj : j < s * s) :
    (WiredRowsGaussian.imag s V ptr j).length = V := by
  simp [WiredRowsGaussian.imag, hj, WiredScreen.resize_length]

theorem imag_getD {s : ℕ} (V W : ℕ) (ptr : ComplexFeedbackInput.ArrayPins s) (hP : ∀ x y c, (ptr x y c).length = W)
    (j : ℕ) (hj : j < s * s) (i : ℕ) (hi : i < V) :
    (WiredRowsGaussian.imag s V ptr j).getD i 0 =
      if W = 0 then 0 else (ptr ⟨j / s, Nat.div_lt_of_lt_mul hj⟩ ⟨j % s, Nat.mod_lt _ (by
        rcases Nat.eq_zero_or_pos s with h | h
        · subst h; simp at hj
        · exact h)⟩ 1).getD (min i (W - 1)) 0 := by
  simp only [WiredRowsGaussian.imag, hj, ↓reduceDIte]
  rw [resize_getD _ _ _ hi, hP]
  rfl

/-! ## The twin -/

/-- The fifteen atoms of one full adder, with carry atom `c`. -/
def gTmpl (c : Atom) : List Atom :=
  [.lit 3, .var 4, .var 18, .lit 3, .var 15, c, .lit 2, .var 4, .var 18, .lit 2, .var 15, c, .lit 3, .var 16, .var 17]

/-- The negations of entry `j` (level 8), bit `i` (level 9). -/
def gNB : LProg := rdQ 10 1 6 8 9 (.lit 1) (fun v => TW5.outs [.lit 1, v, .lit 0])

/-- The full adders of entry `j` (level 8), bit `i` (level 9). -/
def gAB : LProg :=
  .bind .mul (.var 8) (.lit 6) (.bind .mul (.var 10) (.var 2) (.bind .add (.var 3) (.var 11)
    (.bind .add (.var 12) (.var 2) (.bind .mul (.var 9) (.lit 5) (.bind .add (.var 13) (.var 14)
      (.bind .add (.var 15) (.lit 2) (.bind .add (.var 15) (.lit 3) (.bind .add (.var 12) (.var 9)
        (.ite (.var 9) (.bind .sub (.var 15) (.lit 1) (TW5.outs (gTmpl (.var 19))))
          (TW5.outs (gTmpl (.var 5))))))))))))

/-- Parameters `[s, W, V, base, z₀, z₁, a]`. -/
def gaussP : LProg :=
  .bind .mul (.var 0) (.var 0) (.loop (.var 7) (.seq (.loop (.var 2) gNB) (.loop (.var 2) gAB)))

section Gauss

variable {s W V base z₀ z₁ a : ℕ} {ptr : ComplexFeedbackInput.ArrayPins s}

/-- The fit width of the realification twins. -/
def gB (s W V base z₀ z₁ : ℕ) : ℕ := (s + W + V + base + z₀ + z₁ + 6 * (s * s + 1) * (V + 1)).size + 3

theorem gB_lt {Z : ℕ} (h : gB s W V base z₀ z₁ ≤ Z) : s + W + V + base + z₀ + z₁ + 6 * (s * s + 1) * (V + 1) < 2 ^ Z :=
  lt_of_size_le' h

theorem gNB_pt (hP : ∀ x y c, (ptr x y c).length = W) (j i : ℕ) (hj : j < s * s) (hi : i < V) :
    PT gNB ([(s : ℤ), (W : ℤ), (V : ℤ), (base : ℤ), (z₀ : ℤ), (z₁ : ℤ), (a : ℤ)] ++ [((s * s : ℕ) : ℤ)] ++
      [(j : ℤ)] ++ [(i : ℤ)]) (fun m => HeapAt m a (encAP ptr))
      [1, (((WiredRowsGaussian.imag s V ptr j).getD i 0 : ℕ) : ℤ), 0] 17 (gB s W V base z₀ z₁) := by
  have hs : 0 < s := by
    rcases Nat.eq_zero_or_pos s with h | h
    · subst h; simp at hj
    · exact h
  have hxy : j / s * s + j % s = j := Nat.div_add_mod' j s
  have hlen := encAP_length ptr W hP
  have hjj : (j + 1) * (2 * W) ≤ s * s * (2 * W) := Nat.mul_le_mul_right _ hj
  unfold gNB
  refine pt_mono (W := 11 + 6) ?_ (by norm_num) le_rfl
  refine pt_rdQ (W := W) (a := a) (q := j) (t := i) (c := 1) (v := (((ptr ⟨j / s, Nat.div_lt_of_lt_mul hj⟩
      ⟨j % s, Nat.mod_lt _ hs⟩ 1).getD (min i (W - 1)) 0 : ℕ) : ℤ)) (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp [Atom.WS]) (by rfl)
    (by simp [TW5.outs, LProg.WS, Atom.WS]) (by simp [TW5.outs, LProg.WS, Atom.WS]) (fun hW m hQ => ?_)
    (fun hW m hQ => ?_) (fun hW => ?_) (fun hW => ?_)
  · have e := encAP_getD ptr W hP ⟨j / s, Nat.div_lt_of_lt_mul hj⟩ ⟨j % s, Nat.mod_lt _ hs⟩ 1 (min i (W - 1))
      (by omega)
    simp only [hxy, Fin.val_one] at e
    have h1 : (j * 2 + 1) * W + W = (j + 1) * (2 * W) := by ring
    have h2 : s * s * (2 * W) = s * (s * (2 * W)) := by ring
    rw [show a + (j * 2 + 1) * W + min i (W - 1) = a + ((j * 2 + 1) * W + min i (W - 1)) by ring,
      hQ.2 _ (by rw [hlen]; omega), e]
  · have := hQ.1; rw [hlen] at this
    have h1 : (j * 2 + 1) * W + W = (j + 1) * (2 * W) := by ring
    have h2 : s * s * (2 * W) = s * (s * (2 * W)) := by ring
    omega
  · refine pt_mono (pt_eq (pt_outs [.lit 1, .lit 0, .lit 0] (by simp [Atom.WS])) ?_) (by simp) (by simp [argsLmax, Atom.lmax, gB])
    rw [imag_getD V W ptr hP j hj i hi]; simp [Atom.ev, hW]
  · refine pt_mono (pt_eq (pt_outs [.lit 1, .var 18, .lit 0] (by simp [Atom.WS])) ?_) (by simp) (by simp [argsLmax, Atom.lmax, gB])
    rw [imag_getD V W ptr hP j hj i hi]; simp [Atom.ev, hW]

theorem gAB_pt (j i : ℕ) (hj : j < s * s) (hi : i < V) :
    PT gAB ([(s : ℤ), (W : ℤ), (V : ℤ), (base : ℤ), (z₀ : ℤ), (z₁ : ℤ), (a : ℤ)] ++ [((s * s : ℕ) : ℤ)] ++
      [(j : ℤ)] ++ [(i : ℤ)]) (fun m => HeapAt m a (encAP ptr))
      (addL (base + j * (6 * V)) V z₀ z₁ i) 41 (gB s W V base z₀ z₁) := by
  have hj6 : j * (6 * V) + 6 * V ≤ s * s * (6 * V) := by
    have := Nat.mul_le_mul_right (6 * V) hj; rw [Nat.succ_mul] at this; omega
  have hss : s * s * (6 * V) ≤ 6 * (s * s + 1) * (V + 1) := by nlinarith
  have hj1 : j * 6 ≤ j * (6 * V) := Nat.mul_le_mul_left _ (by omega)
  unfold gAB
  refine pt_mono (W := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 32))))))))) ?_ (by norm_num) le_rfl
  refine pt_bind .mul (.var 8) (.lit 6) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := ((j * 6 : ℕ) : ℤ))
    (by simp [Atom.ev, Op.app]) ?_ (fun Z m hB _ _ _ _ => by have := gB_lt hB; simp only [Int.natAbs_natCast]; omega)
  refine pt_bind .mul (.var 10) (.var 2) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := ((j * (6 * V) : ℕ) : ℤ))
    (by simp [Atom.ev, Op.app]; ring) ?_ (fun Z m hB _ _ _ _ => by have := gB_lt hB; simp only [Int.natAbs_natCast]; omega)
  refine pt_bind .add (.var 3) (.var 11) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := ((base + j * (6 * V) : ℕ) : ℤ))
    (by simp [Atom.ev, Op.app]) ?_ (fun Z m hB _ _ _ _ => by have := gB_lt hB; simp only [Int.natAbs_natCast]; omega)
  refine pt_bind .add (.var 12) (.var 2) (by simp [Atom.WS]) (by simp [Atom.WS])
    (x := ((base + j * (6 * V) + V : ℕ) : ℤ))
    (by simp [Atom.ev, Op.app]) ?_ (fun Z m hB _ _ _ _ => by have := gB_lt hB; simp only [Int.natAbs_natCast]; omega)
  refine pt_bind .mul (.var 9) (.lit 5) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := ((5 * i : ℕ) : ℤ))
    (by simp [Atom.ev, Op.app]; ring) ?_ (fun Z m hB _ _ _ _ => by have := gB_lt hB; simp only [Int.natAbs_natCast]; omega)
  refine pt_bind .add (.var 13) (.var 14) (by simp [Atom.WS]) (by simp [Atom.WS])
    (x := ((base + j * (6 * V) + V + 5 * i : ℕ) : ℤ))
    (by simp [Atom.ev, Op.app]) ?_ (fun Z m hB _ _ _ _ => by have := gB_lt hB; simp only [Int.natAbs_natCast]; omega)
  refine pt_bind .add (.var 15) (.lit 2) (by simp [Atom.WS]) (by simp [Atom.WS])
    (x := ((base + j * (6 * V) + V + 5 * i + 2 : ℕ) : ℤ))
    (by simp [Atom.ev, Op.app]) ?_ (fun Z m hB _ _ _ _ => by have := gB_lt hB; simp only [Int.natAbs_natCast]; omega)
  refine pt_bind .add (.var 15) (.lit 3) (by simp [Atom.WS]) (by simp [Atom.WS])
    (x := ((base + j * (6 * V) + V + 5 * i + 3 : ℕ) : ℤ))
    (by simp [Atom.ev, Op.app]) ?_ (fun Z m hB _ _ _ _ => by have := gB_lt hB; simp only [Int.natAbs_natCast]; omega)
  refine pt_bind .add (.var 12) (.var 9) (by simp [Atom.WS]) (by simp [Atom.WS])
    (x := ((base + j * (6 * V) + i : ℕ) : ℤ))
    (by simp [Atom.ev, Op.app]) ?_ (fun Z m hB _ _ _ _ => by have := gB_lt hB; simp only [Int.natAbs_natCast]; omega)
  by_cases hi0 : i = 0
  · refine pt_mono (W := 1 + 2 * (gTmpl (.var 5)).length) (pt_iteF (.var 9) (by simp [Atom.WS])
      (by simp [Atom.ev, hi0]) (pt_mono (pt_eq (pt_outs (gTmpl (.var 5)) (by simp [gTmpl, Atom.WS])) ?_) le_rfl
        (by simp [argsLmax, Atom.lmax, gTmpl, gB]))
      (by simp [gTmpl, TW5.outs, LProg.WS, Atom.WS])) (by simp [gTmpl]) le_rfl
    subst hi0
    simp [gTmpl, Atom.ev, addL]
  · refine pt_mono (W := 1 + (1 + 2 * (gTmpl (.var 19)).length)) (pt_iteT (.var 9) (by simp [Atom.WS])
      (by simp [Atom.ev, hi0]) ?_ (by simp [gTmpl, TW5.outs, LProg.WS, Atom.WS])) (by simp [gTmpl]) le_rfl
    refine pt_bind .sub (.var 15) (.lit 1) (by simp [Atom.WS]) (by simp [Atom.WS])
      (x := ((base + j * (6 * V) + V + 5 * i - 1 : ℕ) : ℤ)) (by
        have h1 : 1 ≤ base + j * (6 * V) + V + 5 * i := by omega
        simp [Atom.ev, Op.app, Nat.cast_sub h1])
      (pt_mono (pt_eq (pt_outs (gTmpl (.var 19)) (by simp [gTmpl, Atom.WS])) ?_) le_rfl
        (by simp [argsLmax, Atom.lmax, gTmpl, gB]))
      (fun Z m hB _ _ _ _ => by have := gB_lt hB; simp only [Int.natAbs_natCast]; omega)
    simp [gTmpl, Atom.ev, addL, hi0]

theorem gauss_pt (hP : ∀ x y c, (ptr x y c).length = W) :
    PT gaussP [(s : ℤ), (W : ℤ), (V : ℤ), (base : ℤ), (z₀ : ℤ), (z₁ : ℤ), (a : ℤ)] (fun m => HeapAt m a (encAP ptr))
      ((List.range (s * s)).flatMap fun j =>
        (List.range V).flatMap (fun i => [1, (((WiredRowsGaussian.imag s V ptr j).getD i 0 : ℕ) : ℤ), 0]) ++
          (List.range V).flatMap (addL (base + j * (6 * V)) V z₀ z₁))
      (1 + (2 + s * s * (2 + V * 19 + (2 + V * 43) + 2))) (gB s W V base z₀ z₁) := by
  have hS := stableM_heapAt a (encAP ptr)
  unfold gaussP
  refine pt_bind .mul (.var 0) (.var 0) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := ((s * s : ℕ) : ℤ))
    (by simp [Atom.ev, Op.app]) ?_ (fun Z m hB _ _ _ _ => by
      have := gB_lt hB; have : s * s ≤ 6 * (s * s + 1) * (V + 1) := by nlinarith
      simp only [Int.natAbs_natCast]; omega)
  refine pt_mono (pt_loop (.var 7) (by simp [Atom.WS]) rfl (C := s * s) (by simp [Atom.ev]) hS
    (by simp [gNB, gAB, rdQ, rdF, gTmpl, TW5.outs, LProg.WS, Atom.WS]) _ (fun _ => 2 + V * 19 + (2 + V * 43))
      _ (fun j hj => ?_)) (by simp) le_rfl
  refine pt_mono (pt_seq hS
    (pt_loop (.var 2) (by simp [Atom.WS]) rfl (C := V) (by simp [Atom.ev]) hS
      (by simp [gNB, rdQ, rdF, TW5.outs, LProg.WS, Atom.WS]) _ (fun _ => 17) _ (fun i hi => gNB_pt hP j i hj hi))
    (pt_loop (.var 2) (by simp [Atom.WS]) rfl (C := V) (by simp [Atom.ev]) hS
      (by simp [gAB, gTmpl, TW5.outs, LProg.WS, Atom.WS]) _ (fun _ => 41) _ (fun i hi => gAB_pt j i hj hi)))
    (by simp) (by simp)

/-- **The realification gates** (`gauss_twin` of the interface). -/
theorem gauss_twin : ∃ (T : LProg) (C : ℕ), ∀ (s W V base z₀ z₁ : ℕ)
    (ptr : ComplexFeedbackInput.ArrayPins s) (a : ℕ), (∀ x y c, (ptr x y c).length = W) →
    IsTwin T 7 (fun xs m => xs = [(s : ℤ), (W : ℤ), (V : ℤ), (base : ℤ), (z₀ : ℤ), (z₁ : ℤ), (a : ℤ)] ∧
        HeapAt m a (encAP ptr))
      (fun _ _ => encGtL (WiredRowsGaussian.gates s V base z₀ z₁ ptr))
      (fun _ => C * (s * s + 1) * (V + 1))
      (fun _ => (s + W + V + base + z₀ + z₁ + 6 * (s * s + 1) * (V + 1)).size + C) := by
  refine ⟨gaussP, 68, fun s W V base z₀ z₁ ptr a hP => of_pt (gauss_pt hP) ?_ ?_ (by simp [gB])⟩
  · rw [WiredRowsGaussian.gates, negs_eq, encGtL, List.flatMap_assoc]
    refine List.flatMap_congr (fun j hj => ?_)
    rw [← encGtL, encGtL_subG _ _ _ _ _ (imag_length V ptr j (List.mem_range.mp hj))]
  · nlinarith

end Gauss

end RowsTwin

end RandomSubcubic

end LinearQuerySynthesis

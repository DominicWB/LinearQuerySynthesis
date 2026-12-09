import LinearQuerySynthesis.Consistency.SubcubicWriter.W5am.PinGeometry
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ax.FComb
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ak.Kit
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ae.ColBase
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5j.G0Basic

set_option autoImplicit false

namespace LinearQuerySynthesis.RandomSubcubic.KeptTwin
open IBC IBC.LP IBC.LP.TW5 IBC.LP.FrE SLC TwinRC OracleRecords RecordRoot RecordDispatchStage RecursiveSchedule ColTwin BodyTwin RecordColumnKept
attribute [-instance] Refined.instEnumPiFin
noncomputable section

def endPinP (Ta : LProg) : LProg :=
  .bind .div (.var 27) (.lit 3) <| .bind .add (.var 5) (.var 6) <| .bind .add (.var 26) (.var 28) <|
  .bind .mul (.lit 3) (.var 29) <| .bind .sub (.var 30) (.var 31) <| .bind .add (.var 32) (.lit 2) <|
  Ta.call 3 34 [.var 33, .lit 3, .var 29]

abbrev KeptSpec (f : Config → (ℕ → ℕ) → ℕ → ℕ → List ℤ) := ∃ (T : LProg) (c j : ℕ), ∀ (C₀ n p i q : ℕ),
  i < (final C₀ n p).J → IsTwin T 27 (fun xs _ => xs = partArgs C₀ n p i q)
    (fun _ _ => f (final C₀ n p) (exponent C₀ n p) i q)
    (fun _ => tailWork C₀ n p i c j) (fun _ => (q + tailWork C₀ n p i c j).size + c * (tailSmall C₀ n p i + 1))

private theorem endPin_aux {Ta : LProg} {a : ℕ}
    (ha : ∀ (s d w : ℕ), IsTwin Ta 3 (fun xs _ => xs = [(s : ℤ), (d : ℤ), (w : ℤ)])
      (fun _ _ => encL ((List.range w).map fun t => s + d * t)) (fun _ => a * (w + 1))
      (fun _ => (s + d * w).size + a))
    {E : List ℤ} {K₁ K₂ q D B cap : ℕ}
    (hLen : E.length = 27)
    (he5 : E.getD 5 0 = (K₁ : ℤ)) (he6 : E.getD 6 0 = (K₂ : ℤ)) (he26 : E.getD 26 0 = (q : ℤ))
    (hStop : 3 * (K₁ + K₂) ≤ q + D)
    (h1 : D ≤ cap) (h2 : K₁ + K₂ ≤ cap) (h3 : q + D ≤ cap) (h4 : 3 * (K₁ + K₂) ≤ cap)
    (h5 : q + D - 3 * (K₁ + K₂) + 2 ≤ cap)
    (hcap : cap.size ≤ B) (h3B : 3 ≤ B)
    (hsb : (q + D - 3 * (K₁ + K₂) + 2 + 3 * (K₁ + K₂)).size + a ≤ B) :
    PT (endPinP Ta) (E ++ [((3 * D : ℕ) : ℤ)]) (fun _ => True)
      (encL (progression (q + D - 3 * (K₁ + K₂) + 2) (K₁ + K₂))) (6 + a * (K₁ + K₂ + 1)) B := by
  let width := K₁ + K₂
  let start := q + D - 3 * width + 2
  have gL : ∀ (l : List ℤ) (j : ℕ), j < 27 → (E ++ l).getD j 0 = E.getD j 0 := by
    intro l j hj; rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]
  have gR : ∀ (l : List ℤ) (j : ℕ), (E ++ l).getD (27 + j) 0 = l.getD j 0 := by
    intro l j; rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by omega), hLen, Nat.add_sub_cancel_left]
  have hElen : (E ++ [((3 * D : ℕ) : ℤ)]).length = 28 := by simp [hLen]
  unfold endPinP
  apply wmono (hB := le_rfl)
  apply bindE (x := (D : ℤ)) (by simp [Atom.WS, hLen]) (by simp [Atom.WS])
    (by show ((E ++ [((3 * D : ℕ) : ℤ)]).getD (27 + 0) 0) / 3 = (D : ℤ)
        rw [gR _ 0]; show ((3 * D : ℕ) : ℤ) / 3 = (D : ℤ); push_cast; omega)
    (natB (x := D) h1 hcap)
  apply bindE (x := (width : ℤ)) (by simp [Atom.WS, hLen]) (by simp [Atom.WS, hLen])
    (by show ((E ++ _) ++ _).getD 5 0 + ((E ++ _) ++ _).getD 6 0 = (width : ℤ)
        rw [List.append_assoc, gL _ 5 (by omega), gL _ 6 (by omega), he5, he6]; unfold width; push_cast; rfl)
    (natB (x := width) h2 hcap)
  apply bindE (x := ((q + D : ℕ) : ℤ)) (by simp [Atom.WS, hLen]) (by simp [Atom.WS, hLen])
    (by show (((E ++ _) ++ _) ++ _).getD 26 0 + (((E ++ _) ++ _) ++ _).getD (27 + 1) 0 = _
        simp only [List.append_assoc]; rw [gL _ 26 (by omega), he26, gR _ 1]; push_cast; rfl)
    (natB (x := q + D) h3 hcap)
  apply bindE (x := ((3 * width : ℕ) : ℤ)) (by simp [Atom.WS]) (by simp [Atom.WS, hLen])
    (by show 3 * ((((E ++ _) ++ _) ++ _) ++ _).getD (27 + 2) 0 = _
        simp only [List.append_assoc]; rw [gR _ 2]; push_cast; rfl)
    (natB (x := 3 * width) h4 hcap)
  apply bindE (x := ((q + D - 3 * width : ℕ) : ℤ)) (by simp [Atom.WS, hLen]) (by simp [Atom.WS, hLen])
    (by show (((((E ++ _) ++ _) ++ _) ++ _) ++ _).getD (27 + 3) 0 -
          (((((E ++ _) ++ _) ++ _) ++ _) ++ _).getD (27 + 4) 0 = _
        simp only [List.append_assoc]; rw [gR _ 3, gR _ 4]; exact (Int.ofNat_sub hStop).symm)
    (natB (x := q + D - 3 * width) (by omega) hcap)
  apply bindE (x := (start : ℤ)) (by simp [Atom.WS, hLen]) (by simp [Atom.WS])
    (by show ((((((E ++ _) ++ _) ++ _) ++ _) ++ _) ++ _).getD (27 + 5) 0 + 2 = _
        simp only [List.append_assoc]; rw [gR _ 5]; unfold start; push_cast; rfl)
    (natB (x := start) h5 hcap)
  have hargs : argVals (((((((E ++ [((3 * D : ℕ) : ℤ)]) ++ [(D : ℤ)]) ++ [(width : ℤ)]) ++ [((q + D : ℕ) : ℤ)]) ++
      [((3 * width : ℕ) : ℤ)]) ++ [((q + D - 3 * width : ℕ) : ℤ)]) ++ [(start : ℤ)]) [.var 33, .lit 3, .var 29] =
      [(start : ℤ), (3 : ℤ), (width : ℤ)] := by
    simp only [argVals, List.map_cons, List.map_nil, Atom.ev, List.append_assoc]
    change [(E ++ _).getD (27 + 6) 0, 3, (E ++ _).getD (27 + 2) 0] = _
    rw [gR _ 6, gR _ 2]; rfl
  have hlm : ∀ x ∈ ([Atom.var 33, Atom.lit 3, Atom.var 29] : List Atom), x.lmax ≤ B := by
    have hsz3 : (3 : ℕ).size = 2 := by decide
    simp [Atom.lmax]; omega
  have h34 : (E ++ [((3 * D : ℕ) : ℤ)]).length + 1 + 1 + 1 + 1 + 1 + 1 = 34 := by simp [hLen]
  rw [h34]
  apply callW (args := [.var 33, .lit 3, .var 29]) (preTrue (ha start 3 width)) rfl
    (by simp [Atom.WS]) hlm hsb hargs (fun _ _ => trivial) le_rfl
  dsimp only [width]; omega

theorem end_pins_from_gates (gs : Config → (ℕ → ℕ) → ℕ → ℕ → List Gt)
    (ps : Config → (ℕ → ℕ) → ℕ → ℕ → List ℕ)
    (hgeom : ∀ C es i q, ps C es i q = progression (q + (gs C es i q).length - 3 * keptWidth C + 2) (keptWidth C) ∧
      3 * keptWidth C ≤ q + (gs C es i q).length)
    (genSpec : KeptSpec (fun C es i q => encGtL (gs C es i q))) :
    KeptSpec (fun C es i q => encL (ps C es i q)) := by
  obtain ⟨T, c, j, h⟩ := genSpec
  obtain ⟨Ta, a, ha⟩ := GateTwin.affine_twin
  let cc := 10 * (c + a + 1)
  refine ⟨.count (shiftP T 27 1) (endPinP Ta), cc, j + 1, fun C₀ n p i q hi => ?_⟩
  let C := final C₀ n p
  let es := exponent C₀ n p
  let E := partArgs C₀ n p i q
  let D := (gs C es i q).length
  let width := keptWidth C
  let start := q + D - 3 * width + 2
  let scale := X C₀ n p i (j + 1)
  let W := tailWork C₀ n p i c j
  let W' := tailWork C₀ n p i cc (j + 1)
  let S := tailSmall C₀ n p i + 1
  let B := (q + W').size + cc * S
  have gen : PT T E (fun _ => True) (encGtL (gs C es i q)) W ((q + W).size + c * S) := preTrue (h C₀ n p i q hi)
  have hD := IBC.LP.W5ak.pt_len gen (m := ⟨[], []⟩) trivial
  rw [IBC.LP.W5ak.encGtL_length] at hD
  change 3 * D ≤ W at hD
  obtain ⟨pin, hStop⟩ := hgeom C es i q
  change 3 * width ≤ q + D at hStop
  change ps C es i q = progression start width at pin
  have wx : W ≤ c * scale := by
    apply le_trans (ColTwin.tailWork_mono (c' := c) (j' := j + 1) le_rfl (by omega))
    exact le_of_eq (ColTwin.tailWork_eq _ _)
  have ws : width + 1 ≤ S := by unfold width keptWidth S tailSmall C; dsimp only; omega
  have ss : S ≤ scale := ColTwin.small_le_X (by omega)
  have sp : 1 ≤ scale := ColTwin.X_pos _
  have wt : W' = 10 * (c * scale + a * scale + scale) := by unfold W' cc scale; rw [ColTwin.tailWork_eq]; ring
  have aw := Nat.mul_le_mul_left a (ws.trans ss)
  have aw' : a ≤ cc * S :=
    (show a ≤ cc by unfold cc; omega).trans (Nat.le_mul_of_pos_right _ (by unfold S; omega))
  have h10B : 10 ≤ B := by
    have : 10 ≤ cc * S := (show 10 ≤ cc by unfold cc; omega).trans (Nat.le_mul_of_pos_right _ (by unfold S; omega))
    unfold B; omega
  have oldB : (q + W).size + c * S ≤ B :=
    Nat.add_le_add (Nat.size_le_size (by omega)) (Nat.mul_le_mul_right S (by unfold cc; omega))
  have hcap : (q + W').size ≤ B := Nat.le_add_right _ _
  have sb : (start + 3 * width).size + a ≤ B :=
    Nat.add_le_add (Nat.size_le_size (by unfold start; omega)) aw'
  have hb : PT (endPinP Ta) (E ++ [((encGtL (gs C es i q)).length : ℤ)]) (fun _ => True)
      (encL (progression start width)) (6 + a * (width + 1)) B := by
    rw [IBC.LP.W5ak.encGtL_length]
    have hwid : C.K₁ + C.K₂ = width := rfl
    exact endPin_aux ha (ColTwin.partArgs_length C₀ n p i q) rfl rfl rfl hStop
      (by omega) (by omega) (by omega) (by omega) (by omega) hcap (by omega) sb
  have g := IBC.LP.W5ak.pt_count IBC.LP.W5ak.hmono_true gen hb
  have endg := pt_mono (pt_eq (o' := encL (ps C es i q)) g (congrArg encL pin.symm))
    (show 4 + W + (6 + a * (width + 1)) ≤ W' by omega) (max_le oldB le_rfl)
  exact endg.mono (fun _ _ _ e => ⟨e, trivial⟩) (fun _ _ _ _ => rfl) (fun _ => le_rfl) (fun _ => le_rfl)

theorem kept1_from_block (blockGen : KeptSpec (fun C es i q => encGtL (block C es i q))) :
    KeptSpec (fun C es i q => encL (pins1 C es i q)) :=
  end_pins_from_gates block pins1 (fun C es i q => (kept_pin_geometry C es i q).2) blockGen

def prefix1 (C : Config) (es : ℕ → ℕ) (i q : ℕ) : List Gt :=
  inReads C es i q ++ (tabGates C es i q ++ (pub1 C es i q).code)

theorem prefix1_end (C : Config) (es : ℕ → ℕ) (i q : ℕ) :
    q + (prefix1 C es i q).length = b3 C es i q := by
  simp only [prefix1, List.length_append, b3, b2, b1]
  omega

theorem kept0_from_prefix1 (pfxGen : KeptSpec (fun C es i q => encGtL (prefix1 C es i q))) :
    KeptSpec (fun C es i q => encL (pins0 C es i q)) :=
  end_pins_from_gates prefix1 pins0
    (fun C es i q => by rw [prefix1_end]; exact pins0_at_b3 C es i q) pfxGen

end
end LinearQuerySynthesis.RandomSubcubic.KeptTwin

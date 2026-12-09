import LinearQuerySynthesis.Consistency.SubcubicWriter.W5au.B3SubDefs
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5z.DivMath

set_option autoImplicit false

/-!
# B3P: arithmetic and patch bits of `RecordTerminalPayload`

Proves `ok_payload` (`LetsOK [payload (width a) a Q B] 3`) and `wbits_payload`: the patch bits
`wbits (width a) [payload (width a) a Q B]` equal `payBits a Q B`, expressed via `DivZ.shB` and
`DivZ.kB` so they can be computed bit-serially without holding any `O(a)`-bit constant in a word.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace PlanTwin

namespace W5bq

open SLC FrontTwin FrontTwin.DivZ RecordTerminalPayload

theorem width_eq (a : ℕ) : width a = 1000 * a + 604 := by
  unfold width; omega

theorem a_le_width (a : ℕ) : a ≤ width a := by
  rw [width_eq]; omega

theorem width_pos (a : ℕ) : 1 ≤ width a := by
  rw [width_eq]; omega

theorem width_sq (a : ℕ) : (width a + 1) ^ 2 ≤ 1000000 * (a + 1) ^ 2 := by
  have h : width a + 1 ≤ 1000 * (a + 1) := by rw [width_eq]; omega
  calc (width a + 1) ^ 2 ≤ (1000 * (a + 1)) ^ 2 := Nat.pow_le_pow_left h 2
    _ = 1000000 * (a + 1) ^ 2 := by ring

theorem ok_payload (a Q B : ℕ) : LetsOK [payload (width a) a Q B] 3 := by
  intro j hj
  have hj0 : j = 0 := by simpa using hj
  subst hj0
  have vs : ∀ (u : WExp), u.VarsLt 3 → ∀ m : ℕ, (remE a m u).VarsLt 3 := fun u hu m =>
    ⟨hu, trivial, WExp.varsLt_divE hu _ _ _⟩
  have vD : (WExp.sub (.var 1) (.var 0)).VarsLt 3 := ⟨show 1 < 3 by decide, show 0 < 3 by decide⟩
  have vN : (sat (width a) (.sub (.var 1) (.var 0))).VarsLt 3 := ⟨WExp.varsLt_geZ vD, vD⟩
  exact ⟨vs (.var 2) (show 2 < 3 by decide) B, trivial,
    vs _ vN (Q + 1), trivial, vs (.var 0) (show 0 < 3 by decide) (Q + 1)⟩

/-- The `W`-bit representations of the three constants of `divE _ m (2^a) (5*a)`. -/
def payDB (a m : ℕ) : List ℕ :=
  let W := width a
  shB m a W ++ kB m (5 * a) W ++ shB 1 a W

/-- The patch bits of `RecordTerminalPayload.payload (width a) a Q B`. -/
def payBits (a Q B : ℕ) : List ℕ :=
  let W := width a
  [0, 1] ++
    (shB B 0 W ++
      (payDB a B ++
        (shB B 0 W ++
          (shB 1 0 W ++
            (shB (Q + 1) 0 W ++
              (shB 1 0 W ++
                (payDB a (Q + 1) ++
                  (shB (Q + 1) 0 W ++
                    (shB (Q + 1) 0 W ++ payDB a (Q + 1))))))))))

theorem flat_divE_pay (a m : ℕ) (u : WExp) :
    (csts (WExp.divE u m (2 ^ a) (5 * a))).flatMap (cbits (width a)) =
      (csts u).flatMap (cbits (width a)) ++ payDB a m := by
  have ha := a_le_width a
  have h1 : cbits (width a) ((2 ^ a * m : ℕ) : ℤ) = shB m a (width a) := cbits_shift m a (width a) ha
  have h2 : cbits (width a) (((2 ^ (5 * a) + m - 1) / m : ℕ) : ℤ) = kB m (5 * a) (width a) :=
    cbits_K m (5 * a) (width a)
  have h3 : cbits (width a) ((2 ^ a : ℕ) : ℤ) = shB 1 a (width a) := by
    have := cbits_shift 1 a (width a) ha
    simpa [Nat.mul_one] using this
  simp only [WExp.divE, csts, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, Nat.cast_pow, Nat.cast_ofNat, payDB]
  have e3 : ((2 : ℤ) ^ a) = ((2 ^ a : ℕ) : ℤ) := by push_cast; rfl
  rw [e3, h1, h2, h3]
  simp [List.append_assoc]

theorem flat_remE_pay (a m : ℕ) (u : WExp) :
    (csts (remE a m u)).flatMap (cbits (width a)) =
      (csts u).flatMap (cbits (width a)) ++ shB m 0 (width a) ++
        (csts u).flatMap (cbits (width a)) ++ payDB a m := by
  have h0 : cbits (width a) (m : ℤ) = shB m 0 (width a) := by
    have := cbits_shift m 0 (width a) (Nat.zero_le _)
    simpa using this
  simp only [remE, csts, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    flat_divE_pay, h0, List.append_assoc]

theorem wbits_payload (a Q B : ℕ) :
    wbits (width a) [payload (width a) a Q B] = payBits a Q B := by
  have h1 : cbits (width a) (1 : ℤ) = shB 1 0 (width a) := by
    have := cbits_shift 1 0 (width a) (Nat.zero_le _)
    simpa using this
  have hB : cbits (width a) (B : ℤ) = shB B 0 (width a) := by
    have := cbits_shift B 0 (width a) (Nat.zero_le _)
    simpa using this
  have hQ : cbits (width a) (((Q + 1 : ℕ) : ℤ)) = shB (Q + 1) 0 (width a) := by
    have := cbits_shift (Q + 1) 0 (width a) (Nat.zero_le _)
    simpa using this
  have hsat : (csts (sat (width a) (.sub (.var 1) (.var 0)))).flatMap (cbits (width a)) =
      shB 1 0 (width a) := by
    simp [sat, WExp.geZ, csts, h1]
  simp only [wbits, payload, List.flatMap_cons, List.flatMap_nil, List.append_nil, csts,
    List.flatMap_append, flat_remE_pay, hsat, hB, hQ, payBits]
  simp [List.append_assoc]

end W5bq

end PlanTwin

end RandomSubcubic

end LinearQuerySynthesis

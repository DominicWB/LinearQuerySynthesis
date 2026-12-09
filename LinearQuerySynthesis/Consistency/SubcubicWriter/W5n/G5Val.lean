import LinearQuerySynthesis.Consistency.SubcubicWriter.W5n.G5Top

set_option autoImplicit false

/-!
`encCodes_sampled`: on a tape whose depths all hold `R` seeds, `encCodes (sampled J K sb ms gs tape)` is
what `codesP2` writes (`codesP2_run`), level by level (`levelOut`).
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace SampleTwin

theorem hornerV_congr (L r : ℕ) (f₁ f₂ : ℕ → ℕ) (hL : 0 < L) (h : ∀ d < L, f₁ d = f₂ d) :
    ∀ g i V, hornerV L r f₁ g i V = hornerV L r f₂ g i V
  | 0, _, _ => rfl
  | g + 1, i, V => by
    rw [hornerV, hornerV, h _ (Nat.mod_lt _ hL), hornerV_congr L r f₁ f₂ hL h g]

/-- **One seed**: its code word written bit by bit is `bitsOf K (seedVal …)`. -/
theorem seed_bits (m g K sb a : ℕ) :
    encCode (GateFields.code m K (PublicWalk.sample (SampledCodes.alphabet m) 0 (2 ^ sb) g a)) =
      bitsOf K (seedVal (2 ^ sb / alen m ^ g * alen m ^ g) (alen m ^ g) g (alen m) (GateFields.radix m) (sm m) a) := by
  have hL : 0 < (SampledCodes.alphabet m).length := by rw [alphabet_length]; exact alen_pos m
  have hidx : Screen.seedIndex (2 ^ sb) ((SampledCodes.alphabet m).length ^ g) a <
      (SampledCodes.alphabet m).length ^ g := Screen.seedIndex_lt _ _ _ (by positivity)
  unfold GateFields.code PublicWalk.sample
  rw [encCode_natBits, bitsOf, seedVal]
  congr 1
  funext t
  congr 3
  have := horner_eq (SampledCodes.alphabet m) hL (GateFields.radix m) g _ 0 hidx
  rw [zero_mul, zero_add] at this
  rw [← this, alphabet_length]
  rw [alphabet_length] at hidx
  unfold Screen.seedIndex
  apply hornerV_congr _ _ _ _ (alen_pos m)
  intro d hd
  show letter m d = sm m * SampledCodes.slot d
  rw [letter_eq m d hd]
  unfold sm
  split_ifs <;> simp

theorem flatMap_getD (f : ℕ → List ℤ) : ∀ (w : List ℕ),
    w.flatMap f = (List.range w.length).flatMap fun c => f (w.getD c 0)
  | [] => by simp
  | x :: w => by
    rw [List.flatMap_cons, flatMap_getD f w, List.length_cons, List.range_succ_eq_map, List.flatMap_cons,
      List.flatMap_map]
    simp

theorem flatMap_range_congr {R : ℕ} {f g : ℕ → List ℤ} (h : ∀ c < R, f c = g c) :
    (List.range R).flatMap f = (List.range R).flatMap g := by
  simp only [List.flatMap_def]
  congr 1
  exact List.map_congr_left fun c hc => h c (List.mem_range.1 hc)

/-- **The encoded code lists**, level by level. -/
theorem encCodes_sampled (J K sb R : ℕ) (ms gs : ℕ → ℕ) (tape : Pipeline.SeedPrefix)
    (hR : ∀ w ∈ tape, w.length = R) :
    encCodes (sampled J K sb ms gs tape) = (List.range J).flatMap fun i =>
      levelOut J K R tape.length (2 ^ sb) i (ms i) (gs i)
        (fun c => tape.flatten.getD ((tape.length - 1 - (J - i - 1)) * R + c) 0) := by
  unfold encCodes sampled
  rw [List.flatMap_map]
  congr 1
  funext i
  rw [show J - (i + 1) = J - i - 1 by omega]
  unfold levelOut
  by_cases h : J - i - 1 < tape.length
  · rw [ite_eq_left h, seedsAt_lt tape _ h]
    have hmem : tape.getD (tape.length - 1 - (J - i - 1)) [] ∈ tape := by
      rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
    have hw := hR _ hmem
    rw [List.length_map, hw, List.flatMap_map, flatMap_getD, hw]
    congr 1
    unfold levelBits
    apply flatMap_range_congr
    intro c hc
    dsimp only
    rw [seed_bits, flatten_getD R tape hR _ c (by omega) hc]
  · rw [ite_eq_right h, seedsAt_ge tape _ (by omega)]
    simp

end SampleTwin

end RandomSubcubic

end LinearQuerySynthesis

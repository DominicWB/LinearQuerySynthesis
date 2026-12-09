import LinearQuerySynthesis.Consistency.SubcubicWriter.W5m.G4Prog

set_option autoImplicit false

/-! Supporting definitions and lemmas (`map_val_finRange`, `flatMap_finRange`, `bit_eq`, `bitsOf`, `rootVal`, `encPin_bit`, ...). -/

namespace LinearQuerySynthesis.RandomSubcubic.RootTwin

open IBC IBC.LP

theorem map_val_finRange (n : ℕ) : (List.finRange n).map (fun i : Fin n => (i : ℕ)) = List.range n := by
  apply List.ext_getElem <;> simp

theorem flatMap_finRange {α : Type} (n : ℕ) (f : ℕ → List α) :
    (List.finRange n).flatMap (fun i : Fin n => f i) = (List.range n).flatMap f := by
  rw [← map_val_finRange, List.flatMap_map]

/-- The bit `l` of the two's-complement residue modulo `2^N` is the parity of `⌊y / 2^l⌋`. -/
theorem bit_eq (N : ℕ) (y : ℤ) (l : ℕ) (hl : l < N) :
    (((y % 2 ^ N).toNat / 2 ^ l % 2 : ℕ) : ℤ) = y / 2 ^ l % 2 := by
  have hM : (0 : ℤ) < 2 ^ N := by positivity
  have hr : 0 ≤ y % 2 ^ N := Int.emod_nonneg _ (by positivity)
  have e1 : (((y % 2 ^ N).toNat / 2 ^ l % 2 : ℕ) : ℤ) = (y % 2 ^ N) / 2 ^ l % 2 := by
    push_cast
    rw [Int.toNat_of_nonneg hr]
  rw [e1]
  have hy : y = y % 2 ^ N + 2 ^ l * (2 * (2 ^ (N - l - 1) * (y / 2 ^ N))) := by
    have h1 : (2 : ℤ) ^ N = 2 ^ l * (2 * 2 ^ (N - l - 1)) := by
      rw [← pow_succ', ← pow_add]; congr 1; omega
    have h2 := Int.emod_add_mul_ediv y (2 ^ N)
    rw [h1] at h2 ⊢
    calc y = y % (2 ^ l * (2 * 2 ^ (N - l - 1))) + 2 ^ l * (2 * 2 ^ (N - l - 1)) * (y / (2 ^ l * (2 * 2 ^ (N - l - 1)))) := h2.symm
      _ = _ := by ring
  conv_rhs => rw [hy]
  rw [Int.add_mul_ediv_left _ _ (by positivity), Int.add_mul_emod_self_left]

/-- The bits of a word at width `N`: `[⌊y / 2^l⌋ mod 2, 0]` for `l < N`. -/
def bitsOf (N : ℕ) (y : ℤ) : List ℤ := (List.range N).flatMap fun l : ℕ => [y / 2 ^ l % 2, 0]

/-- The explicit encoded root pins. -/
def rootVal (W e : ℕ) (ws : List ℤ) : List ℤ :=
  [0, 0, 1, 0] ++ ((List.range W).flatMap fun i : ℕ => [2, (i : ℤ)]) ++
    ((List.range W).flatMap fun i : ℕ => [3, (i : ℤ)]) ++ ws.flatMap (bitsOf (e + 4))

theorem encPin_bit {W : ℕ} (N : ℕ) (y : ℤ) (l : ℕ) (hl : l < N) :
    encPin (if ComplexWireChain.digit N y l = 1 then (RootPins.Pin.one : RootPins.Pin W) else .zero) =
      [y / 2 ^ l % 2, 0] := by
  have hb := bit_eq N y l hl
  set n := (y % 2 ^ N).toNat / 2 ^ l % 2 with hn
  have hn2 : n < 2 := Nat.mod_lt _ (by norm_num)
  have hd : ComplexWireChain.digit N y l = (n : ZMod 2) := rfl
  rw [hd]
  interval_cases n
  · rw [← hb]; simp [encPin]
  · rw [← hb]; simp [encPin]

theorem labels_bool : Enum.labels Bool = [false, true] := rfl

theorem bits_finRange {W : ℕ} (N : ℕ) (y : ℤ) :
    (List.finRange N).flatMap (fun l : Fin N =>
      encPin (if ComplexWireChain.digit N y l = 1 then (RootPins.Pin.one : RootPins.Pin W) else .zero)) =
      bitsOf N y := by
  rw [bitsOf, ← flatMap_finRange]
  apply List.flatMap_congr
  intro l _
  exact encPin_bit N y l l.isLt

theorem finRange_two : List.finRange 2 = [0, 1] := rfl

theorem encPins_rootPorts {d : ℕ} (W e : ℕ) (X : Exec.QArr d d) :
    encPins (RecordRoot.rootPorts W e X) = rootVal W e (rootIn e X) := by
  have hs : RecordRoot.rootPorts W e X =
      (Enum.labels (RecordRoot.Slot d W e)).map (RecordRoot.rootPin X) := by
    simp only [RecordRoot.rootPorts, RecordRoot.slots, Exec.labels_eq_map, List.map_map, List.ofFn_eq_map]
    rfl
  rw [hs]
  simp only [Exec.labels_sum, Exec.labels_prod, Exec.labels_fin, labels_bool, encPins,
    List.map_append, List.map_map, List.flatMap_append, List.flatMap_map]
  unfold rootVal rootIn
  simp only [List.append_assoc]
  have hT : (List.finRange W).flatMap (fun a => encPin ((RecordRoot.rootPin (e := e) X ∘ Sum.inr ∘ Sum.inl) a)) =
      (List.range W).flatMap (fun i : ℕ => [2, (i : ℤ)]) := by
    rw [← flatMap_finRange]; rfl
  have hR : (List.finRange W).flatMap (fun a => encPin ((RecordRoot.rootPin (e := e) X ∘ Sum.inr ∘ Sum.inr ∘ Sum.inl) a)) =
      (List.range W).flatMap (fun i : ℕ => [3, (i : ℤ)]) := by
    rw [← flatMap_finRange]; rfl
  rw [hT, hR]
  have h0 : List.flatMap (fun a => encPin ((RecordRoot.rootPin (W := W) (e := e) X ∘ Sum.inl) a)) [false, true] =
      ([0, 0, 1, 0] : List ℤ) := rfl
  rw [h0]
  simp only [List.cons_append, List.nil_append]
  congr 4
  congr 1
  congr 1
  simp only [List.product, List.flatMap_assoc, List.flatMap_map]
  apply List.flatMap_congr
  intro i _
  apply List.flatMap_congr
  intro j _
  simp only [finRange_two, List.flatMap_cons, List.flatMap_nil, List.append_nil, Function.comp_apply]
  rw [← bits_finRange (W := W), ← bits_finRange (W := W)]
  rfl

end LinearQuerySynthesis.RandomSubcubic.RootTwin

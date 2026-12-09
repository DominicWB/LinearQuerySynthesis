import LinearQuerySynthesis.Consistency.SubcubicWriter.W5l.Tool

set_option autoImplicit false

/-!
* `LP1 k pre K`: the body precondition of a loop (`xs ++ [i]`, `pre xs`, `i < K xs`); stable.
* `loopU`: a loop whose body output depends on the parameters and the index only.
* `wl`: the work of a loop, in product form.
* `px_*`: reading parameters.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace ScreenTwin

open IBC IBC.LP SLC TwinRC Exec ComplexWireChain GateTwin HornerTwin

/-- The body precondition of a loop over `i < K xs`. -/
def LP1 (k : ℕ) (pre : List ℤ → Mem → Prop) (K : List ℤ → ℕ) : List ℤ → Mem → Prop :=
  fun ys m => ∃ (xs : List ℤ) (i : ℕ), xs.length = k ∧ ys = xs ++ [(i : ℤ)] ∧ pre xs m ∧ i < K xs

theorem LP1_stable {k : ℕ} {pre : List ℤ → Mem → Prop} {K : List ℤ → ℕ} (hS : TW5.Stable pre) :
    TW5.Stable (LP1 k pre K) := by
  rintro ys m P env ⟨xs, i, hl, rfl, hp, hi⟩
  exact ⟨xs, i, hl, rfl, hS xs m P env hp, hi⟩

theorem px_snoc {xs : List ℤ} {k : ℕ} (hl : xs.length = k) (i : ℕ) : TW5.px (xs ++ [(i : ℤ)]) k = i := by
  simp [TW5.px, List.getD_eq_getElem?_getD, hl]

/-- **A loop with a stable precondition**: the body's output is a function of the parameters and the
index. -/
theorem loopU {T : LProg} {k : ℕ} {pre : List ℤ → Mem → Prop} (hS : TW5.Stable pre) (c : Atom)
    (hc : c.WS k) (K : List ℤ → ℕ) (hK : ∀ xs m, xs.length = k → pre xs m → (c.ev xs).toNat = K xs)
    {f : List ℤ → ℕ → List ℤ} {Wu Bu : List ℤ → ℕ}
    (hT : IsTwin T (k + 1) (LP1 k pre K) (fun ys _ => f (ys.take k) (TW5.px ys k))
      (fun ys => Wu (ys.take k)) (fun ys => Bu (ys.take k))) :
    IsTwin (.loop c T) k pre (fun xs _ => (List.range (K xs)).flatMap (f xs))
      (fun xs => 2 + K xs * (Wu xs + 2)) Bu := by
  have h := IsTwin.loop hT c hc K Wu hK (fun xs m i hl hp hi => ⟨xs, i, hl, rfl, hp, hi⟩)
    (fun xs m i hl hp hi => hS xs m T _ hp) (fun xs m i hl hp hi => by rw [take_of_len' _ hl]) Bu
    (fun xs m i hl hp hi => by rw [take_of_len' _ hl])
  refine h.mono (fun _ _ _ hp => hp) (fun xs m hl hp => ?_) (fun _ => le_refl _) (fun _ => le_refl _)
  congr 1
  funext i
  rw [take_of_len' _ hl, px_snoc hl]

/-- The work of a loop in product form. -/
theorem wl {a X K Wu : ℕ} (hX : 1 ≤ X) (h : Wu ≤ a * X) : 2 + K * (Wu + 2) ≤ (a + 4) * ((K + 1) * X) := by
  have h1 : K * (Wu + 2) ≤ K * (a * X + 2 * X) := Nat.mul_le_mul_left _ (by omega)
  have h2 : (a + 4) * ((K + 1) * X) = K * (a * X + 2 * X) + (2 * K * X + (a + 4) * X) := by ring
  rw [h2]
  have : 2 ≤ (a + 4) * X := by nlinarith
  omega

/-- Values bounded by the work (`IsTwin.fits` gives `m.buf.length + W xs < 2 ^ Z`). -/
theorem lt_pow_of_le_work {v W Z b : ℕ} (hv : v ≤ W) (h : b + W < 2 ^ Z) : v < 2 ^ Z := by omega

theorem natAbs_lt_of_nat {v : ℕ} {Z : ℕ} (h : v < 2 ^ Z) : ((v : ℤ)).natAbs < 2 ^ Z := by simpa using h

theorem encL_flatMap {α : Type*} (l : List α) (f : α → List ℕ) :
    encL (l.flatMap f) = l.flatMap (fun a => encL (f a)) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.flatMap_cons, encL, List.map_append] at ih ⊢; rw [ih]

theorem encL_map {α : Type*} (l : List α) (g : α → ℕ) : encL (l.map g) = l.flatMap (fun a => [(g a : ℤ)]) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.flatMap_cons, encL] at ih ⊢; rw [ih]; rfl

end ScreenTwin

end RandomSubcubic

end LinearQuerySynthesis

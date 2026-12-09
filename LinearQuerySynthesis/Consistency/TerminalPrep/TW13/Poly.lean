import LinearQuerySynthesis.Consistency.TerminalPrep.TW13.ProgL
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

/-!
* `Poly f`: `f n p ≤ C (n + p + 1)^j`; closed under sums, constants, envelopes of linear sizes;
* **`np_of_chain`**: a twin over `[n, p]` at every `n p`, with work below a polynomial and width
  `Cb (n + p + 1)`, is an `NPTwin`;
* `np_at`: an `NPTwin` at one `n p`, with any larger width.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

namespace TW13

open IBC IBC.LP Exec Gen Elem Elem.GenQ NumL SLC Refined.LX TwinRC TwinLX PrepGW

/-- **A polynomial envelope** in `n + p + 1`. -/
def Poly (f : ℕ → ℕ → ℕ) : Prop := ∃ C j : ℕ, ∀ n p, f n p ≤ C * (n + p + 1) ^ j

theorem Poly.const (c : ℕ) : Poly fun _ _ => c :=
  ⟨c, 0, fun _ _ => by simp⟩

theorem Poly.np (C j : ℕ) : Poly fun n p => C * (n + p + 1) ^ j := ⟨C, j, fun _ _ => le_rfl⟩

theorem Poly.add {f g : ℕ → ℕ → ℕ} (hf : Poly f) (hg : Poly g) : Poly fun n p => f n p + g n p := by
  obtain ⟨C₁, j₁, h₁⟩ := hf
  obtain ⟨C₂, j₂, h₂⟩ := hg
  refine ⟨C₁ + C₂, j₁ + j₂, fun n p => ?_⟩
  beta_reduce
  have hm : 1 ≤ n + p + 1 := by omega
  have e1 := Nat.mul_le_mul_left C₁ (pow_le_pow_add_left (n + p + 1) j₁ j₂ hm)
  have e2 := Nat.mul_le_mul_left C₂ (pow_le_pow_add_right (n + p + 1) j₁ j₂ hm)
  have := h₁ n p
  have := h₂ n p
  rw [Nat.add_mul]
  omega

theorem Poly.mul_const {f : ℕ → ℕ → ℕ} (c : ℕ) (hf : Poly f) : Poly fun n p => c * f n p := by
  obtain ⟨C, j, h⟩ := hf
  refine ⟨c * C, j, fun n p => ?_⟩
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left c (h n p)

theorem Poly.mono {f g : ℕ → ℕ → ℕ} (hg : Poly g) (h : ∀ n p, f n p ≤ g n p) : Poly f := by
  obtain ⟨C, j, hC⟩ := hg
  exact ⟨C, j, fun n p => (h n p).trans (hC n p)⟩

/-- **A power of a linear size.** -/
theorem Poly.pow_lin {s : ℕ → ℕ → ℕ} (c C j : ℕ) (hs : ∀ n p, s n p ≤ c * (n + p + 1)) :
    Poly fun n p => C * (s n p) ^ j := by
  refine ⟨C * c ^ j, j, fun n p => ?_⟩
  rw [Nat.mul_assoc, ← Nat.mul_pow]
  exact Nat.mul_le_mul_left C (Nat.pow_le_pow_left (hs n p) j)

/-- **A chain over `[n, p]` at every `n p` is an `NPTwin`.** -/
theorem np_of_chain {T : LProg} {v : ℕ → ℕ → List ℤ} {f : ℕ → ℕ → ℕ} (hf : Poly f) (Cb : ℕ)
    (h : ∀ n p, ∃ W, W ≤ f n p ∧ IsTwin T 2 (fun xs _ => xs = [(n : ℤ), (p : ℤ)] ∧ True)
      (fun _ _ => v n p) (fun _ => W) (fun _ => Cb * (n + p + 1))) :
    NPTwin v := by
  obtain ⟨C, j, hC⟩ := hf
  refine ⟨T, C + Cb, j, fun n p => ?_⟩
  obtain ⟨W, hW, hT⟩ := h n p
  refine hT.mono (fun _ _ _ hp => ⟨hp, trivial⟩) (fun _ _ _ _ => rfl) (fun _ => ?_)
    (fun _ => Nat.mul_le_mul_right _ (by omega))
  have := hC n p
  have : C * (n + p + 1) ^ j ≤ (C + Cb) * (n + p + 1) ^ j := Nat.mul_le_mul_right _ (by omega)
  omega

/-- **An `NPTwin` at one `n p`**, with the precondition of a chain and any larger width. -/
theorem np_at {T : LProg} {v : ℕ → ℕ → List ℤ} {C j : ℕ}
    (h : ∀ n p : ℕ, IsTwin T 2 (fun xs _ => xs = [(n : ℤ), (p : ℤ)]) (fun _ _ => v n p)
      (fun _ => C * (n + p + 1) ^ j) (fun _ => C * (n + p + 1))) (n p B : ℕ) (hB : C * (n + p + 1) ≤ B) :
    IsTwin T 2 (fun xs _ => xs = [(n : ℤ), (p : ℤ)] ∧ True) (fun _ _ => v n p)
      (fun _ => C * (n + p + 1) ^ j) (fun _ => B) :=
  (h n p).mono (fun _ _ _ hp => hp.1) (fun _ _ _ _ => rfl) (fun _ => le_rfl) (fun _ => hB)


end TW13

end GenA2

end RS

end Refined

end LinearQuerySynthesis

import LinearQuerySynthesis.Consistency.SubcubicWriter.W5o.GridT

set_option autoImplicit false

/-!
`unitP init o₁ o₂ k args`: bind the output length `B₀`, write the initial digits (`init`), then run the
grid on them (`gridP`, called on `args`, which evaluate to `[N, σ, α, β, γ, s₀, B₀]`). Its output is
`pf (lst f s₀ A (σ N))` (`unit_twin`). Also: `loopG`, a loop of `n` steps with a stable precondition
(after `loopF`), and `isTwin_ex`.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace KernelTwin

open IBC IBC.LP

/-- A twin for every value of a hidden parameter is a twin under the existential. -/
theorem isTwin_ex {ι : Type} {T : LProg} {k : ℕ} {pre : ι → List ℤ → Mem → Prop} {out : List ℤ → Mem → List ℤ}
    {W B : List ℤ → ℕ} (i₀ : ι) (h : ∀ i, IsTwin T k (pre i) out W B) :
    IsTwin T k (fun xs m => ∃ i, pre i xs m) out W B where
  ws := (h i₀).ws
  run xs m hl := fun ⟨i, hp⟩ => (h i).run xs m hl hp
  work xs m hl := fun ⟨i, hp⟩ => (h i).work xs m hl hp
  fits Z xs m hl := fun ⟨i, hp⟩ => (h i).fits Z xs m hl hp

theorem getD_snoc_k' {xs : List ℤ} {k : ℕ} (hk : xs.length = k) (x : ℤ) : (xs ++ [x]).getD k 0 = x := by
  subst hk; simp

/--  **A loop of `n` steps** (`loopF`, under a new name): step `i` writes `f i`. -/
theorem loopG {k : ℕ} {pre : List ℤ → Mem → Prop} (hS : TW5.Stable pre) {body : LProg} (n : ℕ) (c : Atom)
    (hc : c.WS k) (hc0 : c.lmax = 0) (hn : ∀ xs m, xs.length = k → pre xs m → (c.ev xs).toNat = n)
    (f : ℕ → List ℤ) (wb bB : ℕ)
    (hb : IsTwin body (k + 1) (fun ys m => ∃ (xs : List ℤ) (i : ℕ), ys = xs ++ [(i : ℤ)] ∧ xs.length = k ∧ i < n ∧ pre xs m)
      (fun ys _ => f (ys.getD k 0).toNat) (fun _ => wb) (fun _ => bB)) :
    IsTwin (.loop c body) k pre (fun _ _ => (List.range n).flatMap f) (fun _ => 2 + n * (wb + 2))
      (fun _ => bB) := by
  have h := TW5.loopS (B := fun _ => bB) c hc hc0 hS hb
    (fun xs m i hk hp hi => ⟨xs, i, rfl, hk, by rw [hn xs m hk hp] at hi; exact hi, hp⟩)
    (fun _ _ _ _ _ _ => le_refl _)
  refine TW5.weaken h (fun _ _ _ hp => hp) (fun xs m hk hp => ?_) (fun xs m hk hp => ?_)
    (fun _ _ _ _ => le_refl _)
  · simp only [hn xs m hk hp, getD_snoc_k' hk, Int.toNat_natCast]
  · simp [hn xs m hk hp]

/-- **One bit-serial unit.** -/
def unitP (init : LProg) (o₁ o₂ : IBC.Op) (k : ℕ) (args : List Atom) : LProg :=
  .blen (.seq init ((gridP o₁ o₂).call 7 (k + 1) args))

theorem unit_twin (o₁ o₂ : IBC.Op) (α β γ s₀ : ℤ) (A : List ℤ) (σ : ℕ) (V V' : ℕ) (hA : 0 < A.length)
    (hV : V ≤ V') (hs0 : 0 ≤ s₀ ∧ s₀ ≤ V) (hAb : ∀ a ∈ A, a = 0 ∨ a = 1)
    (hf : ∀ s b : ℤ, 0 ≤ s → s ≤ V → (b = 0 ∨ b = 1) → 0 ≤ α * s ∧ 0 ≤ β * b ∧ α * s + β * b ≤ V' ∧
      (o₁.app (α * s + β * b) γ).natAbs ≤ V' ∧ (o₂.app (α * s + β * b) γ).natAbs ≤ V')
    (hc : ∀ s b : ℤ, 0 ≤ s → s ≤ (V : ℤ) → (b = 0 ∨ b = 1) → PairOK V (stepG α β γ o₁ o₂ s b))
    {k : ℕ} {pre : List ℤ → Mem → Prop} (hSt : TW5.Stable pre) {init : LProg} {args : List Atom} {WI BI Bu : ℕ}
    (hlen : args.length = 7) (hws : ∀ a ∈ args, a.WS (k + 1)) (hlit : TW5.argsLmax args ≤ Bu)
    (hargv : ∀ xs m (B : ℕ), xs.length = k → pre xs m →
      argVals (xs ++ [(B : ℤ)]) args = [(A.length : ℤ), (σ : ℤ), α, β, γ, s₀, (B : ℤ)])
    (hI : IsTwin init (k + 1) (fun ys m => ∃ xs, ys = xs ++ [(m.buf.length : ℤ)] ∧ xs.length = k ∧ pre xs m)
      (fun _ _ => pf (A.map fun a => (a, 0))) (fun _ => WI) (fun _ => BI)) :
    IsTwin (unitP init o₁ o₂ k args) k pre
      (fun _ _ => pf (lst (stepG α β γ o₁ o₂) s₀ A (σ * A.length)))
      (fun _ => WI + 26 * (σ * A.length) + 4)
      (fun _ => max BI (max (V' + 2 * (σ * A.length) + 1).size Bu)) := by
  have hG := isTwin_ex (ι := ℕ) 0 fun B₀ => grid_twin o₁ o₂ α β γ s₀ A σ B₀ V V' hA hV hs0 hAb hf hc
  have hC := TW5.call hG args hlen (k := k + 1) hws
    (fun ys m => ∃ (xs : List ℤ) (B : ℕ), ys = xs ++ [(B : ℤ)] ∧ xs.length = k ∧ pre xs m ∧
      ∃ pfx, m.buf = pfx ++ pf (A.map fun a => (a, 0)) ∧ pfx.length = B)
    (by
      rintro ys m - ⟨xs, B, rfl, hxl, hp, pfx, hbuf, hpfx⟩
      exact ⟨B, hargv xs m B hxl hp, pfx, hbuf, hpfx⟩)
  have hS := TW5.seq hI hC (pre := fun ys m => ∃ xs, ys = xs ++ [(m.buf.length : ℤ)] ∧ xs.length = k ∧ pre xs m)
    (out := fun _ _ => pf (A.map fun a => (a, 0)) ++ pf ((List.range (σ * A.length)).map
      (cellG (stepG α β γ o₁ o₂) s₀ A)))
    (by
      rintro ys m hl ⟨xs, rfl, hxl, hp⟩
      exact ⟨⟨xs, rfl, hxl, hp⟩, xs, m.buf.length, rfl, hxl, hSt xs m init _ hp, m.buf,
        hI.run _ m hl ⟨xs, rfl, hxl, hp⟩, rfl⟩)
    (fun _ _ _ _ => rfl)
  refine (hS.blen (pre := pre) (fun xs m hl hp => ⟨xs, rfl, hl, hp⟩)
    (fun _ => WI + 26 * (σ * A.length) + 4) (fun _ => max BI (max (V' + 2 * (σ * A.length) + 1).size Bu))
    (fun _ _ _ _ => by omega) (fun Z xs m _ _ hB _ _ _ _ => ?_)).mono (fun _ _ _ hp => hp)
    (fun _ _ _ _ => by simp [lst, pf_append]) (fun _ => le_refl _) (fun _ => le_refl _)
  simp only [max_le_iff] at hB ⊢
  exact ⟨hB.1, hB.2.1, hB.2.2.trans' hlit⟩

end KernelTwin

end RandomSubcubic

end LinearQuerySynthesis

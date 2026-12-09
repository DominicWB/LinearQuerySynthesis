import LinearQuerySynthesis.Consistency.SubcubicWriter.W5o.GridP
import LinearQuerySynthesis.Consistency.TerminalRows.TW5.Glue2
import LinearQuerySynthesis.Consistency.UniformQGen.TW5.Glue2
import LinearQuerySynthesis.Consistency.TerminalPrep.W3i.TwinLibB

set_option autoImplicit false

/-!
`gridP o₁ o₂` over the parameters `[N, σ, α, β, γ, s₀, B₀]`: with the initial digits `A` (`N` of them)
already written as pairs `(a, 0)` from output position `B₀` on, it runs `σ N` steps of
`stepG α β γ o₁ o₂` and writes their pairs (`grid_twin`).
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace KernelTwin

open IBC IBC.LP

/-- One step of the grid at `[N, σ, α, β, γ, s₀, B₀, σN, t]`. -/
def gridBody (o₁ o₂ : IBC.Op) : LProg :=
  .bind .mod (.var 8) (.var 0) <|
  .blen <|
  .bind .sub (.var 10) (.lit 1) <|
  .bget (.var 11) <|
  .bind .eq (.var 9) (.lit 0) <|
  .bind .mul (.var 13) (.var 5) <|
  .bind .sub (.lit 1) (.var 13) <|
  .bind .mul (.var 15) (.var 12) <|
  .bind .add (.var 14) (.var 16) <|
  .bind .add (.var 8) (.var 8) <|
  .bind .add (.var 6) (.var 18) <|
  .bget (.var 19) <|
  .bind .mul (.var 2) (.var 17) <|
  .bind .mul (.var 3) (.var 20) <|
  .bind .add (.var 21) (.var 22) <|
  .bind o₁ (.var 23) (.var 4) <|
  .bind o₂ (.var 23) (.var 4) <|
  .seq (.out (.var 24)) (.out (.var 25))

/-- **The grid** over `[N, σ, α, β, γ, s₀, B₀]`. -/
def gridP (o₁ o₂ : IBC.Op) : LProg := .bind .mul (.var 1) (.var 0) (.loop (.var 7) (gridBody o₁ o₂))

@[simp] theorem app_add' (a b : ℤ) : IBC.Op.add.app a b = a + b := rfl
@[simp] theorem app_sub' (a b : ℤ) : IBC.Op.sub.app a b = a - b := rfl
@[simp] theorem app_mul' (a b : ℤ) : IBC.Op.mul.app a b = a * b := rfl
@[simp] theorem app_mod' (a b : ℤ) : IBC.Op.mod.app a b = a % b := rfl
@[simp] theorem app_div' (a b : ℤ) : IBC.Op.div.app a b = a / b := rfl
@[simp] theorem app_eq' (a b : ℤ) : IBC.Op.eq.app a b = if a = b then 1 else 0 := rfl

theorem nab {x : ℤ} {B Z : ℕ} (h0 : 0 ≤ x) (h1 : x ≤ B) (hB : B < 2 ^ Z) : x.natAbs < 2 ^ Z := by omega

section Body

variable (o₁ o₂ : IBC.Op) (α β γ s₀ : ℤ) (A : List ℤ) (σ B₀ : ℕ)

/-- The value of the step program, from the two output cells it reads. -/
def gridOut (t : ℕ) (m : Mem) : List ℤ :=
  [o₁.app (α * ((if (t : ℤ) % (A.length : ℤ) = 0 then 1 else 0) * s₀ +
      (1 - (if (t : ℤ) % (A.length : ℤ) = 0 then 1 else 0)) * m.buf.getD (((m.buf.length : ℤ) - 1).toNat) 0) +
      β * m.buf.getD (((B₀ : ℤ) + ((t : ℤ) + (t : ℤ))).toNat) 0) γ,
    o₂.app (α * ((if (t : ℤ) % (A.length : ℤ) = 0 then 1 else 0) * s₀ +
      (1 - (if (t : ℤ) % (A.length : ℤ) = 0 then 1 else 0)) * m.buf.getD (((m.buf.length : ℤ) - 1).toNat) 0) +
      β * m.buf.getD (((B₀ : ℤ) + ((t : ℤ) + (t : ℤ))).toNat) 0) γ]

theorem gridBody_run (t : ℕ) (m : Mem) :
    ((gridBody o₁ o₂).run [(A.length : ℤ), (σ : ℤ), α, β, γ, s₀, (B₀ : ℤ), ((σ * A.length : ℕ) : ℤ), (t : ℤ)]
      m).buf = m.buf ++ gridOut o₁ o₂ α β γ s₀ A B₀ t m := by
  simp [gridBody, LProg.run, Atom.ev, IBC.Op.app, gridOut]

theorem gridBody_work (env : List ℤ) (m : Mem) : (gridBody o₁ o₂).work env m ≤ 24 := by
  simp [gridBody, LProg.work]

theorem gridBody_fits (t : ℕ) (m : Mem) (Z V V' : ℕ) (hV : V ≤ V') (hV'Z : V' < 2 ^ Z)
    (hL : 0 < m.buf.length) (hbt : B₀ + 2 * t < m.buf.length) (hLZ : m.buf.length + 2 < 2 ^ Z)
    (hv : 0 ≤ m.buf[m.buf.length - 1]?.getD 0 ∧ m.buf[m.buf.length - 1]?.getD 0 ≤ V)
    (hb : m.buf[B₀ + 2 * t]?.getD 0 = 0 ∨ m.buf[B₀ + 2 * t]?.getD 0 = 1)
    (hs0 : 0 ≤ s₀ ∧ s₀ ≤ V)
    (hf : ∀ s b : ℤ, 0 ≤ s → s ≤ V → (b = 0 ∨ b = 1) → 0 ≤ α * s ∧ 0 ≤ β * b ∧ α * s + β * b ≤ V' ∧
      (o₁.app (α * s + β * b) γ).natAbs ≤ V' ∧ (o₂.app (α * s + β * b) γ).natAbs ≤ V') :
    (gridBody o₁ o₂).Fits Z [(A.length : ℤ), (σ : ℤ), α, β, γ, s₀, (B₀ : ℤ), ((σ * A.length : ℕ) : ℤ), (t : ℤ)] m := by
  have e : ((B₀ : ℤ) + ((t : ℤ) + (t : ℤ))).toNat = B₀ + 2 * t := by omega
  have hVZ : (V : ℤ) < 2 ^ Z := by exact_mod_cast lt_of_le_of_lt hV hV'Z
  have hV'Z' : (V' : ℤ) < 2 ^ Z := by exact_mod_cast hV'Z
  have hLZ' : (m.buf.length : ℤ) + 2 < 2 ^ Z := by exact_mod_cast hLZ
  have hmod : ((t : ℤ) % (A.length : ℤ)).natAbs ≤ t := by
    rw [show ((t : ℤ) % (A.length : ℤ)) = ((t % A.length : ℕ) : ℤ) by push_cast; rfl, Int.natAbs_natCast]
    exact Nat.mod_le _ _
  simp [gridBody, LProg.Fits, LProg.run, Atom.ev]
  simp only [e]
  generalize hvv : m.buf[m.buf.length - 1]?.getD 0 = v at hv ⊢
  generalize hbb : m.buf[B₀ + 2 * t]?.getD 0 = b at hb ⊢
  have hb' : 0 ≤ b ∧ b ≤ 1 := by rcases hb with h | h <;> rw [h] <;> norm_num
  have t1 : t < 2 ^ Z := by omega
  have hs0Z := nab hs0.1 hs0.2 (lt_of_le_of_lt hV hV'Z)
  have hvZ := nab hv.1 hv.2 (lt_of_le_of_lt hV hV'Z)
  have n0 : Int.natAbs 0 < 2 ^ Z := by simp only [Int.natAbs_zero]; omega
  have n1 : Int.natAbs 1 < 2 ^ Z := by simp only [Int.natAbs_one]; omega
  by_cases hd : (A.length : ℤ) ∣ (t : ℤ)
  · obtain ⟨f1, f2, f3, f4, f5⟩ := hf s₀ b hs0.1 hs0.2 hb
    simp only [hd, ite_true, sub_self, zero_mul, add_zero]
    exact ⟨lt_of_le_of_lt hmod t1, by omega, hL, n1, hs0Z, n0, n0, hs0Z, by omega, by omega, hbt,
      nab f1 (by linarith) hV'Z, nab f2 (by linarith) hV'Z, nab (by linarith) f3 hV'Z,
      lt_of_le_of_lt f4 hV'Z, lt_of_le_of_lt f5 hV'Z, by omega, by omega⟩
  · obtain ⟨f1, f2, f3, f4, f5⟩ := hf v b hv.1 hv.2 hb
    simp only [hd, ite_false, sub_zero, one_mul, zero_add]
    exact ⟨lt_of_le_of_lt hmod t1, by omega, hL, n0, n0, n1, hvZ, hvZ, by omega, by omega, hbt,
      nab f1 (by linarith) hV'Z, nab f2 (by linarith) hV'Z, nab (by linarith) f3 hV'Z,
      lt_of_le_of_lt f4 hV'Z, lt_of_le_of_lt f5 hV'Z, by omega, by omega⟩

end Body

/-! ## Bounds of the grid values -/

theorem getD_app_right {α : Type} (A B : List α) (d : α) (i : ℕ) :
    (A ++ B).getD (A.length + i) d = B.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right]

section Bounds

variable (f : ℤ → ℤ → ℤ × ℤ) (V : ℕ)

/-- A pair of the grid: an output bit and a state in `[0, V]`. -/
def PairOK (x : ℤ × ℤ) : Prop := (x.1 = 0 ∨ x.1 = 1) ∧ 0 ≤ x.2 ∧ x.2 ≤ V

theorem stage_ok (hc : ∀ s b : ℤ, 0 ≤ s → s ≤ (V : ℤ) → (b = 0 ∨ b = 1) → PairOK V (f s b)) :
    ∀ (s : ℤ) (A : List ℤ), 0 ≤ s → s ≤ V → (∀ a ∈ A, a = 0 ∨ a = 1) → ∀ x ∈ stage f s A, PairOK V x
  | _, [], _, _, _ => by simp [stage]
  | s, a :: A, h0, h1, hA => by
    intro x hx
    simp only [stage, List.mem_cons] at hx
    have hp := hc s a h0 h1 (hA a (by simp))
    rcases hx with rfl | hx
    · exact hp
    · exact stage_ok hc _ A hp.2.1 hp.2.2 (fun b hb => hA b (by simp [hb])) x hx

theorem getD_ok {α : Type} {P : α → Prop} {l : List α} {d : α} (hl : ∀ x ∈ l, P x) (hd : P d) (i : ℕ) :
    P (l.getD i d) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : l[i]? with
  | none => exact hd
  | some x => exact hl x (List.mem_of_getElem? h)

theorem Rg_bits (hc : ∀ s b : ℤ, 0 ≤ s → s ≤ (V : ℤ) → (b = 0 ∨ b = 1) → PairOK V (f s b)) (s₀ : ℤ) (hs : 0 ≤ s₀ ∧ s₀ ≤ V)
    (A : List ℤ) (hA : ∀ a ∈ A, a = 0 ∨ a = 1) : ∀ i, ∀ a ∈ Rg f s₀ A i, a = 0 ∨ a = 1
  | 0 => hA
  | i + 1 => by
    intro a ha
    rw [Rg_succ, List.mem_map] at ha
    obtain ⟨x, hx, rfl⟩ := ha
    exact (stage_ok f V hc s₀ _ hs.1 hs.2 (Rg_bits hc s₀ hs A hA i) x hx).1

theorem lst_ok (hc : ∀ s b : ℤ, 0 ≤ s → s ≤ (V : ℤ) → (b = 0 ∨ b = 1) → PairOK V (f s b)) (s₀ : ℤ) (hs : 0 ≤ s₀ ∧ s₀ ≤ V)
    (A : List ℤ) (hA : ∀ a ∈ A, a = 0 ∨ a = 1) (t : ℕ) : ∀ x ∈ lst f s₀ A t, PairOK V x := by
  intro x hx
  simp only [lst, List.mem_append, List.mem_map, List.mem_range] at hx
  rcases hx with ⟨a, ha, rfl⟩ | ⟨u, _, rfl⟩
  · exact ⟨hA a ha, le_refl _, by positivity⟩
  · exact getD_ok (stage_ok f V hc s₀ _ hs.1 hs.2 (Rg_bits f V hc s₀ hs A hA _)) ⟨Or.inl rfl, le_refl _, by positivity⟩ _

end Bounds

/-! ## The grid twin -/

section Twin

variable (o₁ o₂ : IBC.Op) (α β γ s₀ : ℤ) (A : List ℤ) (σ B₀ : ℕ)

theorem gridOut_eq (t : ℕ) (m : Mem) (hA : 0 < A.length) (pfx : List ℤ)
    (hbuf : m.buf = pfx ++ pf (lst (stepG α β γ o₁ o₂) s₀ A t)) (hpfx : pfx.length = B₀) :
    gridOut o₁ o₂ α β γ s₀ A B₀ t m = pf [cellG (stepG α β γ o₁ o₂) s₀ A t] := by
  have hlen : m.buf.length = B₀ + 2 * (A.length + t) := by
    rw [hbuf, List.length_append, pf_length, length_lst, hpfx]
  have r1 : (((m.buf.length : ℤ) - 1).toNat) = pfx.length + (2 * (A.length + t - 1) + 1) := by
    rw [hlen, hpfx]; omega
  have r2 : (((B₀ : ℤ) + ((t : ℤ) + (t : ℤ))).toNat) = pfx.length + 2 * t := by rw [hpfx]; omega
  have g1 := (pf_getD (lst (stepG α β γ o₁ o₂) s₀ A t) (A.length + t - 1) (by rw [length_lst]; omega)).2
  have g2 := (pf_getD (lst (stepG α β γ o₁ o₂) s₀ A t) t (by rw [length_lst]; omega)).1
  have hc := cellG_step (stepG α β γ o₁ o₂) s₀ A t hA
  have hm : ((t : ℤ) % (A.length : ℤ) = 0) ↔ t % A.length = 0 := by
    rw [show ((t : ℤ) % (A.length : ℤ)) = ((t % A.length : ℕ) : ℤ) by push_cast; rfl]; omega
  unfold gridOut
  rw [r1, r2, hbuf, getD_app_right, getD_app_right, g1, g2, hc]
  simp only [pf, List.flatMap_cons, List.flatMap_nil, List.append_nil, stepG]
  by_cases h : t % A.length = 0
  · simp [hm.2 h, h]
  · simp [mt hm.1 h, h]

/-- **The grid.** -/
theorem grid_twin (V V' : ℕ) (hA : 0 < A.length) (hV : V ≤ V') (hs0 : 0 ≤ s₀ ∧ s₀ ≤ V)
    (hAb : ∀ a ∈ A, a = 0 ∨ a = 1)
    (hf : ∀ s b : ℤ, 0 ≤ s → s ≤ V → (b = 0 ∨ b = 1) → 0 ≤ α * s ∧ 0 ≤ β * b ∧ α * s + β * b ≤ V' ∧
      (o₁.app (α * s + β * b) γ).natAbs ≤ V' ∧ (o₂.app (α * s + β * b) γ).natAbs ≤ V')
    (hc : ∀ s b : ℤ, 0 ≤ s → s ≤ (V : ℤ) → (b = 0 ∨ b = 1) → PairOK V (stepG α β γ o₁ o₂ s b)) :
    IsTwin (gridP o₁ o₂) 7
      (fun xs m => xs = [(A.length : ℤ), (σ : ℤ), α, β, γ, s₀, (B₀ : ℤ)] ∧
        ∃ pfx, m.buf = pfx ++ pf (A.map fun a => (a, 0)) ∧ pfx.length = B₀)
      (fun _ _ => pf ((List.range (σ * A.length)).map (cellG (stepG α β γ o₁ o₂) s₀ A)))
      (fun _ => 26 * (σ * A.length) + 3) (fun _ => (V' + 2 * (σ * A.length) + 1).size) := by
  set f := stepG α β γ o₁ o₂ with hfdef
  set Bf := (V' + 2 * (σ * A.length) + 1).size with hBf
  have hBZ : ∀ Z, Bf ≤ Z → V' + 2 * (σ * A.length) + 1 < 2 ^ Z := fun Z hZ =>
    lt_of_lt_of_le (Nat.lt_size_self _) (Nat.pow_le_pow_right (by norm_num) hZ)
  -- the body
  have hb : IsTwin (gridBody o₁ o₂) 9
      (fun ys m => ∃ (t : ℕ) (pfx : List ℤ), ys = [(A.length : ℤ), (σ : ℤ), α, β, γ, s₀, (B₀ : ℤ),
        ((σ * A.length : ℕ) : ℤ), (t : ℤ)] ∧ t < σ * A.length ∧ m.buf = pfx ++ pf (lst f s₀ A t) ∧
        pfx.length = B₀)
      (fun ys _ => pf [cellG f s₀ A (ys.getD 8 0).toNat]) (fun _ => 24) (fun _ => Bf) := by
    refine TW5.ofFits (by simp [gridBody, LProg.WS, Atom.WS]) ?_ ?_ ?_ ?_
    · rintro ys m - ⟨t, pfx, rfl, -, hbuf, hpfx⟩
      rw [gridBody_run, gridOut_eq o₁ o₂ α β γ s₀ A B₀ t m hA pfx hbuf hpfx]
      simp only [List.getD_cons_succ, List.getD_cons_zero, Int.toNat_natCast]
      rfl
    · rintro ys m - ⟨t, pfx, rfl, -, -, -⟩
      exact gridBody_work o₁ o₂ _ _
    · rintro Z ys m - ⟨t, pfx, rfl, ht, hbuf, hpfx⟩ hB _ _ h1 _
      have hZ := hBZ Z hB
      have hlen : m.buf.length = B₀ + 2 * (A.length + t) := by
        rw [hbuf, List.length_append, pf_length, length_lst, hpfx]
      have hok := lst_ok f V hc s₀ hs0 A hAb t
      have g1 := (pf_getD (lst f s₀ A t) (A.length + t - 1) (by rw [length_lst]; omega)).2
      have g2 := (pf_getD (lst f s₀ A t) t (by rw [length_lst]; omega)).1
      have p1 := getD_ok hok (show PairOK V (0, 0) from ⟨Or.inl rfl, le_refl _, by positivity⟩) (A.length + t - 1)
      have p2 := getD_ok hok (show PairOK V (0, 0) from ⟨Or.inl rfl, le_refl _, by positivity⟩) t
      have e1 : m.buf.length - 1 = pfx.length + (2 * (A.length + t - 1) + 1) := by rw [hlen, hpfx]; omega
      have e2 : B₀ + 2 * t = pfx.length + 2 * t := by rw [hpfx]
      apply gridBody_fits o₁ o₂ α β γ s₀ A σ B₀ t m Z V V' hV (by omega) (by omega) (by omega) (by omega)
      · rw [← List.getD_eq_getElem?_getD, e1, hbuf, getD_app_right, g1]
        exact p1.2
      · rw [← List.getD_eq_getElem?_getD, e2, hbuf, getD_app_right, g2]
        exact p2.1
      · exact hs0
      · exact hf
    · intro _
      have : 0 < Bf := Nat.size_pos.mpr (by omega)
      simp [gridBody, LProg.lmax, Atom.lmax]
      omega
  have hl := TW5.loop (k := 8) (.var 7) (by simp [Atom.WS]) hb
    (pre := fun xs' m => xs' = [(A.length : ℤ), (σ : ℤ), α, β, γ, s₀, (B₀ : ℤ), ((σ * A.length : ℕ) : ℤ)] ∧
      ∃ pfx, m.buf = pfx ++ pf (A.map fun a => (a, 0)) ∧ pfx.length = B₀)
    (out := fun _ _ => pf ((List.range (σ * A.length)).map (cellG f s₀ A)))
    (W := fun _ => 26 * (σ * A.length) + 2) (B := fun _ => Bf)
    (fun _ _ i m' => ∃ pfx, m'.buf = pfx ++ pf (lst f s₀ A i) ∧ pfx.length = B₀)
    (fun _ i => pf [cellG f s₀ A i])
    (by
      rintro xs m - ⟨-, pfx, hbuf, hpfx⟩
      exact ⟨pfx, by simp [lst, hbuf], hpfx⟩)
    (by
      rintro xs m i m' - ⟨rfl, -⟩ hi ⟨pfx, hbuf, hpfx⟩
      simp only [Atom.ev, List.getD_cons_succ, List.getD_cons_zero, Int.toNat_natCast] at hi
      have hpre : ∃ (t : ℕ) (pfx : List ℤ), [(A.length : ℤ), (σ : ℤ), α, β, γ, s₀, (B₀ : ℤ),
          ((σ * A.length : ℕ) : ℤ)] ++ [(i : ℤ)] = [(A.length : ℤ), (σ : ℤ), α, β, γ, s₀, (B₀ : ℤ),
          ((σ * A.length : ℕ) : ℤ), (t : ℤ)] ∧ t < σ * A.length ∧ m'.buf = pfx ++ pf (lst f s₀ A t) ∧
          pfx.length = B₀ := ⟨i, pfx, rfl, hi, hbuf, hpfx⟩
      refine ⟨hpre, by simp, pfx, ?_, hpfx⟩
      rw [hb.run _ _ (by simp) hpre, hbuf]
      simp only [lst, List.range_succ, List.map_append, List.map_cons, List.map_nil, pf_append,
        List.append_assoc]
      simp)
    (by
      intro xs m _ _
      simp only [pf, List.flatMap_map, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      simp [Atom.ev, *] at *)
    (by
      rintro xs m - ⟨rfl, -⟩
      simp [Atom.ev]
      linarith)
    (fun _ _ _ _ _ _ => le_refl _) rfl
  have hw := TW5.bind (k := 7) .mul (.var 1) (.var 0) (by simp [Atom.WS]) (by simp [Atom.WS]) hl
    (pre := fun xs m => xs = [(A.length : ℤ), (σ : ℤ), α, β, γ, s₀, (B₀ : ℤ)] ∧
        ∃ pfx, m.buf = pfx ++ pf (A.map fun a => (a, 0)) ∧ pfx.length = B₀)
    (out := fun _ _ => pf ((List.range (σ * A.length)).map (cellG f s₀ A)))
    (W := fun _ => 26 * (σ * A.length) + 3) (B := fun _ => Bf)
    (by
      rintro xs m - ⟨rfl, h⟩
      refine ⟨?_, h⟩
      simp [Atom.ev])
    (fun _ _ _ _ => rfl)
    (fun _ _ _ _ => by omega)
    (fun _ _ _ _ => le_refl _)
    (by
      rintro Z xs m - ⟨rfl, -⟩ hB _ _ _ _
      have := hBZ Z hB
      simp only [Atom.ev, List.getD_cons_succ, List.getD_cons_zero, app_mul']
      rw [show (σ : ℤ) * (A.length : ℤ) = ((σ * A.length : ℕ) : ℤ) by push_cast; ring, Int.natAbs_natCast]
      omega)
  exact hw

end Twin

end KernelTwin

end RandomSubcubic

end LinearQuerySynthesis

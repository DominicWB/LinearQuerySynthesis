import LinearQuerySynthesis.Consistency.SubcubicWriter.W5o.UnitT

set_option autoImplicit false

/-!
`bits_twin`: over `[W, d, den, σ]` (`1 ≤ d`, `1 ≤ den`, `5 d + 1 ≤ W`) the twin `bitsP` writes `btabS W d den σ`,
by three bit-serial units (`σ` multiplications of `1` by `den` on `d` bits; `σ` divisions of `2^(5d) - 1` by
`den` on `5d + 1` bits; one increment) and three table loops.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace KernelTwin

open IBC IBC.LP

/-! ## The initial digits -/

theorem bitsL_one (d : ℕ) : bitsL d 1 = (List.range d).map fun p => if p = 0 then (1 : ℤ) else 0 := by
  apply List.map_congr_left; intro p _
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp
  · rw [Nat.div_eq_of_lt (Nat.one_lt_two_pow (by omega))]; simp [show p ≠ 0 by omega]

theorem bitsM_ones (E : ℕ) :
    bitsM (E + 1) (2 ^ E - 1) = (List.range (E + 1)).map fun p => if p = 0 then (0 : ℤ) else 1 := by
  apply List.map_congr_left; intro p hp
  have hp' := List.mem_range.mp hp
  rcases Nat.eq_zero_or_pos p with rfl | hp0
  · rw [Nat.div_eq_of_lt (by simp)]; simp
  · simp only [show p ≠ 0 by omega, ite_false]
    set j := E + 1 - 1 - p with hj
    have hjE : j < E := by omega
    have e1 : 2 ^ E = 2 ^ j * 2 ^ (E - j) := by rw [← pow_add]; congr 1; omega
    have hpos : 0 < 2 ^ j := Nat.two_pow_pos _
    have ha : 2 ≤ 2 ^ (E - j) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (E - j) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have e2 : 2 ^ E - 1 = (2 ^ j - 1) + 2 ^ j * (2 ^ (E - j) - 1) := by
      rw [e1, Nat.mul_sub_one]
      have : 2 ^ j ≤ 2 ^ j * 2 ^ (E - j) := Nat.le_mul_of_pos_right _ (by omega)
      omega
    rw [e2, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt (by omega), Nat.zero_add]
    have hev : 2 ^ (E - j) % 2 = 0 := by
      rw [show E - j = (E - j - 1) + 1 by omega, pow_succ]; simp
    norm_cast
    omega

/-! ## The value bounds of the three units -/

theorem mul_ok (β : ℕ) (hβ : 1 ≤ β) :
    (∀ s b : ℤ, 0 ≤ s → s ≤ (β : ℤ) → (b = 0 ∨ b = 1) → 0 ≤ 1 * s ∧ 0 ≤ (β : ℤ) * b ∧
      1 * s + (β : ℤ) * b ≤ ((2 * β : ℕ) : ℤ) ∧ (IBC.Op.mod.app (1 * s + (β : ℤ) * b) 2).natAbs ≤ 2 * β ∧
      (IBC.Op.div.app (1 * s + (β : ℤ) * b) 2).natAbs ≤ 2 * β) ∧
    (∀ s b : ℤ, 0 ≤ s → s ≤ (β : ℤ) → (b = 0 ∨ b = 1) → PairOK β (stepG 1 β 2 .mod .div s b)) := by
  constructor
  · intro s b h0 h1 hb
    rcases hb with rfl | rfl <;> simp only [app_mod', app_div'] <;> push_cast <;> refine ⟨by omega, by omega, by omega, by omega, by omega⟩
  · intro s b h0 h1 hb
    rcases hb with rfl | rfl <;> simp only [PairOK, stepG, app_mod', app_div'] <;> omega

theorem div_ok (μ : ℕ) (hμ : 1 ≤ μ) :
    (∀ s b : ℤ, 0 ≤ s → s ≤ ((μ - 1 : ℕ) : ℤ) → (b = 0 ∨ b = 1) → 0 ≤ 2 * s ∧ 0 ≤ 1 * b ∧
      2 * s + 1 * b ≤ ((2 * μ : ℕ) : ℤ) ∧ (IBC.Op.div.app (2 * s + 1 * b) μ).natAbs ≤ 2 * μ ∧
      (IBC.Op.mod.app (2 * s + 1 * b) μ).natAbs ≤ 2 * μ) ∧
    (∀ s b : ℤ, 0 ≤ s → s ≤ ((μ - 1 : ℕ) : ℤ) → (b = 0 ∨ b = 1) →
      PairOK (μ - 1) (stepG 2 1 μ .div .mod s b)) := by
  have hμ' : (0 : ℤ) < μ := by exact_mod_cast hμ
  have key : ∀ s b : ℤ, 0 ≤ s → s ≤ ((μ - 1 : ℕ) : ℤ) → (b = 0 ∨ b = 1) →
      0 ≤ (2 * s + 1 * b) / μ ∧ (2 * s + 1 * b) / μ < 2 ∧ 0 ≤ (2 * s + 1 * b) % μ ∧
        (2 * s + 1 * b) % μ < μ := by
    intro s b h0 h1 hb
    have hw0 : 0 ≤ 2 * s + 1 * b := by rcases hb with rfl | rfl <;> omega
    have hw1 : 2 * s + 1 * b < 2 * μ := by rcases hb with rfl | rfl <;> omega
    exact ⟨Int.ediv_nonneg hw0 hμ'.le, Int.ediv_lt_of_lt_mul hμ' (by linarith), Int.emod_nonneg _ hμ'.ne',
      Int.emod_lt_of_pos _ hμ'⟩
  constructor
  · intro s b h0 h1 hb
    obtain ⟨k1, k2, k3, k4⟩ := key s b h0 h1 hb
    push_cast
    simp only [app_mod', app_div']
    rcases hb with rfl | rfl <;> refine ⟨by omega, by omega, by omega, by omega, by omega⟩
  · intro s b h0 h1 hb
    obtain ⟨k1, k2, k3, k4⟩ := key s b h0 h1 hb
    simp only [PairOK, stepG, app_mod', app_div']
    omega

/-! ## The initial digits as twins -/

/-- `[d = 1 (p = 0)…]`: the digits of `1`, as pairs, at depth `7` (`d` is parameter `1`). -/
def initDP : LProg := .loop (.var 1) (.seq (.bind .eq (.var 7) (.lit 0) (.out (.var 8))) (.out (.lit 0)))

/-- The digits of `2^(5d) - 1` (most significant first), as pairs, at depth `10` (`N` is parameter `5`). -/
def initFP : LProg :=
  .loop (.var 5) (.seq (.bind .eq (.var 10) (.lit 0) (.bind .sub (.lit 1) (.var 11) (.out (.var 12)))) (.out (.lit 0)))

/-- The digits of the division result reversed, as pairs, at depth `13` (read at `aF`, parameter `11`). -/
def initIP : LProg :=
  .loop (.var 5) (.bind .mul (.var 3) (.var 5) <| .bind .add (.var 14) (.var 5) <| .bind .sub (.var 15) (.lit 1) <|
    .bind .sub (.var 16) (.var 13) <| .bind .add (.var 17) (.var 17) <| .bind .add (.var 11) (.var 18) <|
    .hget (.var 19) <| .seq (.out (.var 20)) (.out (.lit 0)))

theorem pf_map_pair (A : List ℤ) : pf (A.map fun a => (a, 0)) = A.flatMap fun a => [a, 0] := by
  simp [pf, List.flatMap_map]

theorem stable_const (P : List ℤ → Prop) : TW5.Stable (fun xs (_ : Mem) => P xs) := fun _ _ _ _ h => h

/-- The first six parameters of the bit-table twin. -/
def env6 (W d den σ : ℕ) : List ℤ :=
  [(W : ℤ), (d : ℤ), (den : ℤ), (σ : ℤ), ((5 * d : ℕ) : ℤ), ((5 * d + 1 : ℕ) : ℤ)]

theorem initD_twin (W d den σ : ℕ) :
    IsTwin initDP 7 (fun ys m => ∃ xs, ys = xs ++ [(m.buf.length : ℤ)] ∧ xs.length = 6 ∧ xs = env6 W d den σ)
      (fun _ _ => pf ((bitsL d 1).map fun a => (a, 0))) (fun _ => 7 * d + 2) (fun _ => 2) := by
  let fD : ℕ → List ℤ := fun p => [if p = 0 then (1 : ℤ) else 0, 0]
  have hb : IsTwin (.seq (.bind .eq (.var 7) (.lit 0) (.out (.var 8))) (.out (.lit 0))) (7 + 1)
      (fun ys m => ∃ (xs : List ℤ) (i : ℕ), ys = xs ++ [(i : ℤ)] ∧ xs.length = 7 ∧ i < d ∧
        ∃ B : ℤ, xs = env6 W d den σ ++ [B])
      (fun ys _ => fD (ys.getD 7 0).toNat) (fun _ => 5) (fun _ => 2) := by
    refine TW5.ofFits (by simp [LProg.WS, Atom.WS]) ?_ ?_ ?_ (fun _ => by simp [LProg.lmax, Atom.lmax])
    · rintro ys m - ⟨xs, i, rfl, hxl, -, B, rfl⟩
      simp only [LProg.run, Atom.ev, env6, app_eq', List.cons_append, List.nil_append, List.getD_cons_succ,
        List.getD_cons_zero, Int.toNat_natCast, List.append_assoc]
      by_cases h : i = 0 <;> simp [h, fD]
    · rintro ys m - -; simp [LProg.work]
    · rintro Z ys m - ⟨xs, i, rfl, hxl, -, B, rfl⟩ hB _ _ h1 _
      have : 1 < 2 ^ Z := Nat.one_lt_two_pow (by omega)
      simp only [LProg.Fits, LProg.run, Atom.ev, env6, app_eq', List.cons_append, List.nil_append,
        List.getD_cons_succ, List.getD_cons_zero, List.length_append, List.length_singleton]
      refine ⟨⟨by split_ifs <;> simp; omega, by omega⟩, by omega⟩
  have hl := loopG (k := 7) (pre := fun ys _ => ∃ B : ℤ, ys = env6 W d den σ ++ [B]) (stable_const _) d (.var 1)
    (by simp [Atom.WS]) rfl (by rintro ys m - ⟨B, rfl⟩; simp [Atom.ev, env6]) fD 5 2 hb
  refine hl.mono (fun ys m _ ⟨xs, h1, _, h3⟩ => ⟨_, h3 ▸ h1⟩) (fun _ _ _ _ => ?_)
    (fun _ => by ring_nf; omega) (fun _ => le_refl _)
  rw [bitsL_one, pf_map_pair, List.flatMap_map]

theorem initF_twin (W d den σ : ℕ) :
    IsTwin initFP 10 (fun ys m => ∃ xs, ys = xs ++ [(m.buf.length : ℤ)] ∧ xs.length = 9 ∧
        ∃ a b c : ℤ, xs = env6 W d den σ ++ [a, b, c])
      (fun _ _ => pf ((bitsM (5 * d + 1) (2 ^ (5 * d) - 1)).map fun a => (a, 0)))
      (fun _ => 8 * (5 * d + 1) + 2) (fun _ => 2) := by
  let fF : ℕ → List ℤ := fun p => [if p = 0 then (0 : ℤ) else 1, 0]
  have hb : IsTwin (.seq (.bind .eq (.var 10) (.lit 0) (.bind .sub (.lit 1) (.var 11) (.out (.var 12))))
      (.out (.lit 0))) (10 + 1)
      (fun ys m => ∃ (xs : List ℤ) (i : ℕ), ys = xs ++ [(i : ℤ)] ∧ xs.length = 10 ∧ i < 5 * d + 1 ∧
        ∃ a b c B : ℤ, xs = env6 W d den σ ++ [a, b, c, B])
      (fun ys _ => fF (ys.getD 10 0).toNat) (fun _ => 6) (fun _ => 2) := by
    refine TW5.ofFits (by simp [LProg.WS, Atom.WS]) ?_ ?_ ?_ (fun _ => by simp [LProg.lmax, Atom.lmax])
    · rintro ys m - ⟨xs, i, rfl, hxl, -, a, b, c, B, rfl⟩
      simp only [LProg.run, Atom.ev, env6, app_eq', app_sub', List.cons_append, List.nil_append,
        List.getD_cons_succ, List.getD_cons_zero, Int.toNat_natCast, List.append_assoc]
      by_cases h : i = 0 <;> simp [h, fF]
    · rintro ys m - -; simp [LProg.work]
    · rintro Z ys m - ⟨xs, i, rfl, hxl, -, a, b, c, B, rfl⟩ hB _ _ h1 _
      have : 1 < 2 ^ Z := Nat.one_lt_two_pow (by omega)
      simp only [LProg.Fits, LProg.run, Atom.ev, env6, app_eq', app_sub', List.cons_append, List.nil_append,
        List.getD_cons_succ, List.getD_cons_zero, List.length_append, List.length_singleton]
      refine ⟨⟨by split_ifs <;> simp; omega, by split_ifs <;> simp; omega, by omega⟩, by omega⟩
  have hl := loopG (k := 10) (pre := fun ys _ => ∃ a b c B : ℤ, ys = env6 W d den σ ++ [a, b, c, B])
    (stable_const _) (5 * d + 1) (.var 5) (by simp [Atom.WS]) rfl
    (by rintro ys m - ⟨a, b, c, B, rfl⟩; simp [Atom.ev, env6]; omega) fF 6 2 hb
  refine hl.mono (fun ys m _ ⟨xs, h1, _, a, b, c, h3⟩ => ⟨a, b, c, (m.buf.length : ℤ), by rw [h1, h3]; simp⟩)
    (fun _ _ _ _ => ?_) (fun _ => by ring_nf; omega) (fun _ => le_refl _)
  rw [bitsM_ones, pf_map_pair, List.flatMap_map]

/-- **A heap-held grid**: the digits of the last stage. -/
theorem heap_lst {m : Mem} {a : ℕ} (f : ℤ → ℤ → ℤ × ℤ) (s₀ : ℤ) (A : List ℤ) (σ : ℕ) (hA : 0 < A.length)
    (h : HeapAt m a (pf (lst f s₀ A (σ * A.length)))) {j : ℕ} (hj : j < A.length) :
    m.heap.getD (a + 2 * (σ * A.length + j)) 0 = (Rg f s₀ A σ).getD j 0 := by
  rw [h.2 _ (by rw [pf_length, length_lst]; nlinarith), (pf_getD _ _ (by rw [length_lst]; omega)).1,
    lst_fst f s₀ A _ _ hA (by omega)]
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hA, Nat.div_eq_of_lt hj, Nat.zero_add,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]

/-- The division grid of the bit table. -/
abbrev fF (den : ℕ) : ℤ → ℤ → ℤ × ℤ := stepG 2 1 den .div .mod

theorem initI_twin (W d den σ : ℕ) (hd : 1 ≤ d) :
    IsTwin initIP 13 (fun ys m => ∃ xs, ys = xs ++ [(m.buf.length : ℤ)] ∧ xs.length = 12 ∧
        ∃ (a b c e g : ℤ) (aF : ℕ), xs = env6 W d den σ ++ [a, b, c, e, g, (aF : ℤ)] ∧
          HeapAt m aF (pf (lst (fF den) 0 (bitsM (5 * d + 1) (2 ^ (5 * d) - 1)) (σ * (5 * d + 1)))))
      (fun _ _ => pf ((Fbits (5 * d) den σ).reverse.map fun a => (a, 0)))
      (fun _ => 14 * (5 * d + 1) + 2) (fun _ => 2) := by
  set AF := bitsM (5 * d + 1) (2 ^ (5 * d) - 1) with hAF
  have hAFl : AF.length = 5 * d + 1 := by simp [hAF, bitsM]
  let fI : ℕ → List ℤ := fun p => [(Fbits (5 * d) den σ).getD (5 * d + 1 - 1 - p) 0, 0]
  have hb : IsTwin (.bind .mul (.var 3) (.var 5) <| .bind .add (.var 14) (.var 5) <| .bind .sub (.var 15) (.lit 1) <|
      .bind .sub (.var 16) (.var 13) <| .bind .add (.var 17) (.var 17) <| .bind .add (.var 11) (.var 18) <|
      .hget (.var 19) <| .seq (.out (.var 20)) (.out (.lit 0))) (13 + 1)
      (fun ys m => ∃ (xs : List ℤ) (i : ℕ), ys = xs ++ [(i : ℤ)] ∧ xs.length = 13 ∧ i < 5 * d + 1 ∧
        ∃ (a b c e g B : ℤ) (aF : ℕ), xs = env6 W d den σ ++ [a, b, c, e, g, (aF : ℤ), B] ∧
          HeapAt m aF (pf (lst (fF den) 0 AF (σ * (5 * d + 1)))))
      (fun ys _ => fI (ys.getD 13 0).toNat) (fun _ => 12) (fun _ => 2) := by
    refine TW5.ofFits (by simp [LProg.WS, Atom.WS]) ?_ ?_ ?_ (fun _ => by simp [LProg.lmax, Atom.lmax])
    · rintro ys m - ⟨xs, i, rfl, hxl, hi, a, b, c, e, g, B, aF, rfl, hH⟩
      have hr := heap_lst (fF den) 0 AF σ (by omega) (hAFl ▸ hH) (j := 5 * d + 1 - 1 - i) (by omega)
      rw [hAFl] at hr
      simp only [LProg.run, Atom.ev, env6, app_add', app_sub', app_mul', List.cons_append, List.nil_append,
        List.getD_cons_succ, List.getD_cons_zero, Int.toNat_natCast, List.append_assoc]
      rw [show (σ : ℤ) * ((5 * d + 1 : ℕ) : ℤ) = ((σ * (5 * d + 1) : ℕ) : ℤ) by push_cast; ring]
      have ea : ∀ S : ℕ, ((aF : ℤ) + ((S : ℤ) + ((5 * d + 1 : ℕ) : ℤ) - 1 - (i : ℤ) +
          ((S : ℤ) + ((5 * d + 1 : ℕ) : ℤ) - 1 - (i : ℤ)))).toNat = aF + 2 * (S + (5 * d + 1 - 1 - i)) := by
        intro S; push_cast; omega
      rw [ea, hr]
      rfl
    · rintro ys m - -; simp [LProg.work]
    · rintro Z ys m - ⟨xs, i, rfl, hxl, hi, a, b, c, e, g, B, aF, rfl, hH⟩ hBZ hE hM h1 h2
      have hHl := hH.1
      rw [pf_length, length_lst, hAFl] at hHl
      have hZ := hM.2.2.2
      simp only [LProg.Fits, LProg.run, Atom.ev, env6, app_add', app_sub', app_mul', List.cons_append,
        List.nil_append, List.getD_cons_succ, List.getD_cons_zero, List.length_append, List.length_singleton]
      rw [show (σ : ℤ) * ((5 * d + 1 : ℕ) : ℤ) = ((σ * (5 * d + 1) : ℕ) : ℤ) by push_cast; ring]
      generalize σ * (5 * d + 1) = S at hHl ⊢
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  have hSt : TW5.Stable (fun ys (m : Mem) => ∃ (a b c e g B : ℤ) (aF : ℕ),
      ys = env6 W d den σ ++ [a, b, c, e, g, (aF : ℤ), B] ∧
        HeapAt m aF (pf (lst (fF den) 0 AF (σ * (5 * d + 1))))) :=
    fun _ _ P env ⟨a, b, c, e, g, B, aF, h, hH⟩ => ⟨a, b, c, e, g, B, aF, h, TW5.heapAt_run hH P env⟩
  have hl := loopG (k := 13) hSt (5 * d + 1) (.var 5) (by simp [Atom.WS]) rfl
    (by rintro ys m - ⟨a, b, c, e, g, B, aF, rfl, -⟩; simp [Atom.ev, env6]; omega) fI 12 2
    (hb.mono (fun ys m _ ⟨xs, i, h1, h2, h3, a, b, c, e, g, B, aF, h4, h5⟩ =>
      ⟨xs, i, h1, h2, h3, a, b, c, e, g, B, aF, h4, h5⟩) (fun _ _ _ _ => rfl) (fun _ => le_refl _)
      (fun _ => le_refl _))
  have hFl : (Fbits (5 * d) den σ).length = 5 * d + 1 := by
    rw [Fbits, show iterStage (stepDiv (den : ℤ)) 0 σ (bitsM (5 * d + 1) (2 ^ (5 * d) - 1)) =
      Rg (fF den) 0 AF σ from rfl, length_Rg, hAFl]
  refine hl.mono (fun ys m _ ⟨xs, h1, _, a, b, c, e, g, aF, h3, hH⟩ =>
      ⟨a, b, c, e, g, (m.buf.length : ℤ), aF, by rw [h1, h3]; simp, hH⟩)
    (fun _ _ _ _ => ?_) (fun _ => by ring_nf; omega) (fun _ => le_refl _)
  rw [pf_map_pair]
  have hrev : (Fbits (5 * d) den σ).reverse =
      (List.range (5 * d + 1)).map fun p => (Fbits (5 * d) den σ).getD (5 * d + 1 - 1 - p) 0 := by
    apply List.ext_getElem (by simp [hFl])
    intro n h1 h2
    simp only [List.length_map, List.length_range] at h2
    rw [List.getElem_reverse, List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega)]
    simp only [Option.getD_some, hFl]
  rw [hrev, List.flatMap_map]

/-! ## The table loops -/

theorem flatMap_one {α β : Type} (g : α → β) (l : List α) : l.flatMap (fun x => [g x]) = l.map g := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [ih]

@[simp] theorem app_le' (a b : ℤ) : IBC.Op.le.app a b = if a ≤ b then 1 else 0 := rfl
@[simp] theorem app_lt' (a b : ℤ) : IBC.Op.lt.app a b = if a < b then 1 else 0 := rfl

/-- The multiplication grid of the bit table. -/
abbrev fD (den : ℕ) : ℤ → ℤ → ℤ × ℤ := stepG 1 den 2 .mod .div

/-- The increment grid of the bit table. -/
abbrev fI1 : ℤ → ℤ → ℤ × ℤ := stepG 1 1 2 .mod .div

/-- The fifteen parameters of the table loops. -/
def env15 (W d den σ : ℕ) (l : List ℕ) : List ℤ := env6 W d den σ ++ l.map fun x : ℕ => (x : ℤ)

/-- **The heap of the table loops**: the multiplication grid at `aD`, the increment grid at `aI`. -/
def TabPre (W d den σ : ℕ) (xs : List ℤ) (m : Mem) : Prop :=
  ∃ (lD hD aD lF hF aF lI hI aI : ℕ), xs = env15 W d den σ [lD, hD, aD, lF, hF, aF, lI, hI, aI] ∧
    HeapAt m aD (pf (lst (fD den) 0 (bitsL d 1) (σ * d))) ∧
    HeapAt m aI (pf (lst fI1 1 (Fbits (5 * d) den σ).reverse (1 * (5 * d + 1))))

theorem tabPre_stable (W d den σ : ℕ) : TW5.Stable (TabPre W d den σ) :=
  fun _ _ P env ⟨lD, hD, aD, lF, hF, aF, lI, hI, aI, h, h1, h2⟩ =>
    ⟨lD, hD, aD, lF, hF, aF, lI, hI, aI, h, TW5.heapAt_run h1 P env, TW5.heapAt_run h2 P env⟩

def tab1B : LProg :=
  .bind .le (.var 1) (.var 15) <| .bind .add (.var 1) (.var 1) <| .bind .lt (.var 15) (.var 17) <|
  .bind .mul (.var 16) (.var 18) <|
  .ite (.var 19)
    (.bind .mul (.var 3) (.var 1) <| .bind .add (.var 20) (.var 15) <| .bind .sub (.var 21) (.var 1) <|
      .bind .add (.var 22) (.var 22) <| .bind .add (.var 8) (.var 23) <| .hget (.var 24) (.out (.var 25)))
    (.out (.lit 0))

def tab2B : LProg :=
  .bind .lt (.var 15) (.var 5) <|
  .ite (.var 16)
    (.bind .add (.var 5) (.var 15) <| .bind .add (.var 17) (.var 17) <| .bind .add (.var 14) (.var 18) <|
      .hget (.var 19) (.out (.var 20)))
    (.out (.lit 0))

def tab3B : LProg := .bind .eq (.var 15) (.var 1) (.out (.var 16))

def tableP : LProg := .seq (.loop (.var 0) tab1B) (.seq (.loop (.var 0) tab2B) (.loop (.var 0) tab3B))

theorem tab1_twin (W d den σ : ℕ) (hd : 1 ≤ d) :
    IsTwin (.loop (.var 0) tab1B) 15 (TabPre W d den σ)
      (fun _ _ => (List.range W).map fun s => if d ≤ s ∧ s < 2 * d then (Dbits d den σ).getD (s - d) 0 else 0)
      (fun _ => 2 + W * 18) (fun _ => 2) := by
  let f1 : ℕ → List ℤ := fun s => [if d ≤ s ∧ s < 2 * d then (Dbits d den σ).getD (s - d) 0 else 0]
  have hDl : (bitsL d 1).length = d := by simp [bitsL]
  have hb : IsTwin tab1B (15 + 1)
      (fun ys m => ∃ (xs : List ℤ) (i : ℕ), ys = xs ++ [(i : ℤ)] ∧ xs.length = 15 ∧ i < W ∧ TabPre W d den σ xs m)
      (fun ys _ => f1 (ys.getD 15 0).toNat) (fun _ => 16) (fun _ => 2) := by
    refine TW5.ofFits (by simp [tab1B, LProg.WS, Atom.WS]) ?_ ?_ ?_ (fun _ => by simp [tab1B, LProg.lmax, Atom.lmax])
    · rintro ys m - ⟨xs, i, rfl, -, hi, lD, hD, aD, lF, hF, aF, lI, hI, aI, rfl, hH, -⟩
      simp only [tab1B, LProg.run, Atom.ev, env15, env6, app_add', app_sub', app_mul', app_le', app_lt',
        List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.getD_cons_succ,
        List.getD_cons_zero, Int.toNat_natCast, f1]
      by_cases h : d ≤ i ∧ i < 2 * d
      · have hH' : HeapAt m aD (pf (lst (fD den) 0 (bitsL d 1) (σ * (bitsL d 1).length))) := by
          rw [hDl]; exact hH
        have hr := heap_lst (fD den) 0 (bitsL d 1) σ (by omega) hH' (j := i - d) (by omega)
        rw [hDl] at hr
        have ea : ((aD : ℤ) + ((σ : ℤ) * (d : ℤ) + (i : ℤ) - (d : ℤ) + ((σ : ℤ) * (d : ℤ) + (i : ℤ) - (d : ℤ)))).toNat =
            aD + 2 * (σ * d + (i - d)) := by
          rw [show (σ : ℤ) * (d : ℤ) = ((σ * d : ℕ) : ℤ) by push_cast; ring]
          generalize σ * d = S; omega
        have hr' : m.heap[aD + 2 * (σ * d + (i - d))]?.getD 0 = (Dbits d den σ).getD (i - d) 0 := by
          rw [← List.getD_eq_getElem?_getD]; exact hr
        simp [h.1, h.2, show (i : ℤ) < d + d by omega, ea, hr']
      · have h' : ¬ ((d : ℤ) ≤ i ∧ (i : ℤ) < d + d) := by omega
        by_cases h1 : d ≤ i
        · simp [h1, show ¬ (i : ℤ) < d + d by omega, show ¬ i < 2 * d by omega]
        · simp [show ¬ (d : ℤ) ≤ i by omega, h1]
    · rintro ys m - -
      simp only [tab1B, LProg.work]
      split_ifs <;> simp
    · rintro Z ys m - ⟨xs, i, rfl, -, hi, lD, hD, aD, lF, hF, aF, lI, hI, aI, rfl, hH, -⟩ hBZ _ hM h1 _
      have hHl := hH.1
      rw [pf_length, length_lst, hDl] at hHl
      have hZ := hM.2.2.2
      have h2Z : 1 < 2 ^ Z := Nat.one_lt_two_pow (by omega)
      simp only [tab1B, LProg.Fits, Atom.ev, env15, env6, app_add', app_sub', app_mul', app_le',
        app_lt', List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.getD_cons_succ,
        List.getD_cons_zero]
      rw [show (σ : ℤ) * (d : ℤ) = ((σ * d : ℕ) : ℤ) by push_cast; ring]
      generalize hS : σ * d = S at hHl ⊢
      by_cases h : d ≤ i ∧ i < 2 * d
      · simp [h.1, show (i : ℤ) < d + d by omega]
        refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
      · have hZ0 : Z ≠ 0 := by rintro rfl; simp at h2Z
        by_cases h1 : d ≤ i
        · simp [h1, show ¬ (i : ℤ) < d + d by omega]
          exact ⟨hZ0, by omega, by omega⟩
        · simp [show ¬ (d : ℤ) ≤ i by omega]
          exact ⟨by omega, by split_ifs <;> simp; omega, by omega⟩
  have hl := loopG (k := 15) (tabPre_stable W d den σ) W (.var 0) (by simp [Atom.WS]) rfl
    (by rintro ys m - ⟨lD, hD, aD, lF, hF, aF, lI, hI, aI, rfl, -, -⟩; simp [Atom.ev, env15, env6]) f1 16 2 hb
  refine hl.mono (fun _ _ _ hp => hp) (fun _ _ _ _ => ?_) (fun _ => by ring_nf; omega) (fun _ => le_refl _)
  exact flatMap_one _ _

theorem tab2_twin (W d den σ : ℕ) :
    IsTwin (.loop (.var 0) tab2B) 15 (TabPre W d den σ)
      (fun _ _ => (List.range W).map fun s => if s < 5 * d + 1 then (Ibits (5 * d) den σ).getD s 0 else 0)
      (fun _ => 2 + W * 13) (fun _ => 2) := by
  let f2 : ℕ → List ℤ := fun s => [if s < 5 * d + 1 then (Ibits (5 * d) den σ).getD s 0 else 0]
  have hFl : (Fbits (5 * d) den σ).length = 5 * d + 1 := by
    rw [Fbits, show iterStage (stepDiv (den : ℤ)) 0 σ (bitsM (5 * d + 1) (2 ^ (5 * d) - 1)) =
      Rg (fF den) 0 (bitsM (5 * d + 1) (2 ^ (5 * d) - 1)) σ from rfl, length_Rg]
    simp [bitsM]
  have hAl : (Fbits (5 * d) den σ).reverse.length = 5 * d + 1 := by rw [List.length_reverse, hFl]
  have hb : IsTwin tab2B (15 + 1)
      (fun ys m => ∃ (xs : List ℤ) (i : ℕ), ys = xs ++ [(i : ℤ)] ∧ xs.length = 15 ∧ i < W ∧ TabPre W d den σ xs m)
      (fun ys _ => f2 (ys.getD 15 0).toNat) (fun _ => 11) (fun _ => 2) := by
    refine TW5.ofFits (by simp [tab2B, LProg.WS, Atom.WS]) ?_ ?_ ?_ (fun _ => by simp [tab2B, LProg.lmax, Atom.lmax])
    · rintro ys m - ⟨xs, i, rfl, -, hi, lD, hD, aD, lF, hF, aF, lI, hI, aI, rfl, -, hH⟩
      simp only [tab2B, LProg.run, Atom.ev, env15, env6, app_add', app_lt', List.map_cons, List.map_nil,
        List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero, Int.toNat_natCast, f2]
      by_cases h : i < 5 * d + 1
      · have hH' : HeapAt m aI (pf (lst fI1 1 (Fbits (5 * d) den σ).reverse
            (1 * (Fbits (5 * d) den σ).reverse.length))) := by rw [hAl]; exact hH
        have hr := heap_lst fI1 1 (Fbits (5 * d) den σ).reverse 1 (by omega) hH' (j := i) (by omega)
        rw [hAl] at hr
        have hr' : m.heap[aI + 2 * (1 * (5 * d + 1) + i)]?.getD 0 = (Ibits (5 * d) den σ).getD i 0 := by
          rw [← List.getD_eq_getElem?_getD]; exact hr
        have ea : ((aI : ℤ) + (((5 * d + 1 : ℕ) : ℤ) + (i : ℤ) + (((5 * d + 1 : ℕ) : ℤ) + (i : ℤ)))).toNat =
            aI + 2 * (1 * (5 * d + 1) + i) := by push_cast; omega
        rw [ea]
        rw [Nat.one_mul, List.getD_eq_getElem?_getD] at hr'
        simp [h, show (i : ℤ) < 5 * d + 1 by omega, hr']
      · simp [h, show ¬ (i : ℤ) < 5 * d + 1 by omega]
    · rintro ys m - -
      simp only [tab2B, LProg.work]
      split_ifs <;> simp
    · rintro Z ys m - ⟨xs, i, rfl, -, hi, lD, hD, aD, lF, hF, aF, lI, hI, aI, rfl, -, hH⟩ hBZ _ hM h1 _
      have hHl := hH.1
      rw [pf_length, length_lst, List.length_reverse, hFl] at hHl
      have hZ := hM.2.2.2
      have h2Z : 1 < 2 ^ Z := Nat.one_lt_two_pow (by omega)
      simp only [tab2B, LProg.Fits, Atom.ev, env15, env6, app_add', app_lt', List.map_cons, List.map_nil,
        List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero]
      by_cases h : i < 5 * d + 1
      · simp [show (i : ℤ) < 5 * d + 1 by omega]
        refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
      · simp [show ¬ (i : ℤ) < 5 * d + 1 by omega]
        omega
  have hl := loopG (k := 15) (tabPre_stable W d den σ) W (.var 0) (by simp [Atom.WS]) rfl
    (by rintro ys m - ⟨lD, hD, aD, lF, hF, aF, lI, hI, aI, rfl, -, -⟩; simp [Atom.ev, env15, env6]) f2 11 2 hb
  refine hl.mono (fun _ _ _ hp => hp) (fun _ _ _ _ => ?_) (fun _ => by ring_nf; omega) (fun _ => le_refl _)
  exact flatMap_one _ _

theorem tab3_twin (W d den σ : ℕ) :
    IsTwin (.loop (.var 0) tab3B) 15 (TabPre W d den σ)
      (fun _ _ => (List.range W).map fun s => if s = d then (1 : ℤ) else 0) (fun _ => 2 + W * 5) (fun _ => 2) := by
  let f3 : ℕ → List ℤ := fun s => [if s = d then (1 : ℤ) else 0]
  have hb : IsTwin tab3B (15 + 1)
      (fun ys m => ∃ (xs : List ℤ) (i : ℕ), ys = xs ++ [(i : ℤ)] ∧ xs.length = 15 ∧ i < W ∧ TabPre W d den σ xs m)
      (fun ys _ => f3 (ys.getD 15 0).toNat) (fun _ => 3) (fun _ => 2) := by
    refine TW5.ofFits (by simp [tab3B, LProg.WS, Atom.WS]) ?_ ?_ ?_ (fun _ => by simp [tab3B, LProg.lmax, Atom.lmax])
    · rintro ys m - ⟨xs, i, rfl, -, hi, lD, hD, aD, lF, hF, aF, lI, hI, aI, rfl, -, -⟩
      simp only [tab3B, LProg.run, Atom.ev, env15, env6, app_eq', List.map_cons, List.map_nil,
        List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero, Int.toNat_natCast, f3]
      by_cases h : i = d <;> simp [h]
    · rintro ys m - -; simp [tab3B, LProg.work]
    · rintro Z ys m - ⟨xs, i, rfl, -, hi, lD, hD, aD, lF, hF, aF, lI, hI, aI, rfl, -, -⟩ hBZ _ hM h1 _
      have h2Z : 1 < 2 ^ Z := Nat.one_lt_two_pow (by omega)
      simp only [tab3B, LProg.Fits, Atom.ev, env15, env6, app_eq', List.map_cons, List.map_nil,
        List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero]
      exact ⟨by split_ifs <;> simp; omega, by omega⟩
  have hl := loopG (k := 15) (tabPre_stable W d den σ) W (.var 0) (by simp [Atom.WS]) rfl
    (by rintro ys m - ⟨lD, hD, aD, lF, hF, aF, lI, hI, aI, rfl, -, -⟩; simp [Atom.ev, env15, env6]) f3 3 2 hb
  refine hl.mono (fun _ _ _ hp => hp) (fun _ _ _ _ => ?_) (fun _ => by ring_nf; omega) (fun _ => le_refl _)
  exact flatMap_one _ _

/-- **The three table loops**: `btabS`. -/
theorem table_twin (W d den σ : ℕ) (hd : 1 ≤ d) :
    IsTwin tableP 15 (TabPre W d den σ) (fun _ _ => btabS W d den σ) (fun _ => 6 + W * 36) (fun _ => 2) := by
  have h := TW5.seqS (tabPre_stable W d den σ) (tab1_twin W d den σ hd)
    (TW5.seqS (tabPre_stable W d den σ) (tab2_twin W d den σ) (tab3_twin W d den σ))
  refine h.mono (fun _ _ _ hp => hp) (fun _ _ _ _ => ?_) (fun _ => by ring_nf; omega) (fun _ => by simp)
  simp [btabS, List.append_assoc]

/-! ## The three units -/

/-- The multiplication unit (`σ` multiplications of `1` by `den` on `d` bits). -/
def unitD : LProg := unitP initDP .mod .div 6 [.var 1, .var 3, .lit 1, .var 2, .lit 2, .lit 0, .var 6]

/-- The division unit (`σ` divisions of `2^(5d) - 1` by `den` on `5 d + 1` bits). -/
def unitF : LProg := unitP initFP .div .mod 9 [.var 5, .var 3, .lit 2, .lit 1, .var 2, .lit 0, .var 9]

/-- The increment unit (one increment of the reversed division result). -/
def unitI : LProg := unitP initIP .mod .div 12 [.var 5, .lit 1, .lit 1, .lit 1, .lit 2, .lit 1, .var 12]

/-- The output of the multiplication unit. -/
abbrev outD (d den σ : ℕ) : List ℤ := pf (lst (fD den) 0 (bitsL d 1) (σ * d))
/-- The output of the division unit. -/
abbrev outF (d den σ : ℕ) : List ℤ := pf (lst (fF den) 0 (bitsM (5 * d + 1) (2 ^ (5 * d) - 1)) (σ * (5 * d + 1)))
/-- The output of the increment unit. -/
abbrev outI (d den σ : ℕ) : List ℤ := pf (lst fI1 1 (Fbits (5 * d) den σ).reverse (1 * (5 * d + 1)))

theorem bits01_L (d : ℕ) : ∀ a ∈ bitsL d 1, a = 0 ∨ a = 1 := by
  intro a ha
  simp only [bitsL, List.mem_map, List.mem_range] at ha
  obtain ⟨p, -, rfl⟩ := ha
  have := Nat.mod_lt (1 / 2 ^ p) (show 0 < 2 by norm_num)
  omega

theorem bits01_M (N X : ℕ) : ∀ a ∈ bitsM N X, a = 0 ∨ a = 1 := by
  intro a ha
  simp only [bitsM, List.mem_map, List.mem_range] at ha
  obtain ⟨p, -, rfl⟩ := ha
  have := Nat.mod_lt (X / 2 ^ (N - 1 - p)) (show 0 < 2 by norm_num)
  omega

theorem unitD_twin (W d den σ : ℕ) (hd : 1 ≤ d) (hden : 1 ≤ den) {pre : List ℤ → Mem → Prop}
    (hSt : TW5.Stable pre) (hp : ∀ xs m, xs.length = 6 → pre xs m → xs = env6 W d den σ) :
    IsTwin unitD 6 pre (fun _ _ => outD d den σ) (fun _ => (7 * d + 2) + 26 * (σ * d) + 4)
      (fun _ => max 2 (max (2 * den + 2 * (σ * d) + 1).size 2)) := by
  have hl : (bitsL d 1).length = d := by simp [bitsL]
  have h := unit_twin .mod .div 1 den 2 0 (bitsL d 1) σ den (2 * den) (by omega) (by omega)
    ⟨le_refl _, by positivity⟩ (bits01_L d) (mul_ok den hden).1 (mul_ok den hden).2 (k := 6) hSt (init := initDP)
    (args := [.var 1, .var 3, .lit 1, .var 2, .lit 2, .lit 0, .var 6]) (Bu := 2) rfl
    (by simp [Atom.WS]) (by simp [TW5.argsLmax, Atom.lmax])
    (by intro xs m B hxl hpx; rw [hp xs m hxl hpx]; simp [argVals, Atom.ev, env6, hl])
    ((initD_twin W d den σ).mono (fun ys m _ ⟨xs, h1, h2, h3⟩ => ⟨xs, h1, h2, hp xs m h2 h3⟩)
      (fun _ _ _ _ => rfl) (fun _ => le_refl _) (fun _ => le_refl _))
  rw [hl] at h
  exact h

theorem unitF_twin (W d den σ : ℕ) (hden : 1 ≤ den) {pre : List ℤ → Mem → Prop}
    (hSt : TW5.Stable pre) (hp : ∀ xs m, xs.length = 9 → pre xs m → ∃ a b c : ℤ, xs = env6 W d den σ ++ [a, b, c]) :
    IsTwin unitF 9 pre (fun _ _ => outF d den σ) (fun _ => (8 * (5 * d + 1) + 2) + 26 * (σ * (5 * d + 1)) + 4)
      (fun _ => max 2 (max (2 * den + 2 * (σ * (5 * d + 1)) + 1).size 2)) := by
  have hl : (bitsM (5 * d + 1) (2 ^ (5 * d) - 1)).length = 5 * d + 1 := by simp [bitsM]
  have h := unit_twin .div .mod 2 1 den 0 (bitsM (5 * d + 1) (2 ^ (5 * d) - 1)) σ (den - 1) (2 * den)
    (by omega) (by omega) ⟨le_refl _, by positivity⟩ (bits01_M _ _) (div_ok den hden).1 (div_ok den hden).2
    (k := 9) hSt (init := initFP) (args := [.var 5, .var 3, .lit 2, .lit 1, .var 2, .lit 0, .var 9]) (Bu := 2) rfl (by simp [Atom.WS]) (by simp [TW5.argsLmax, Atom.lmax])
    (by
      intro xs m B hxl hpx
      obtain ⟨a, b, c, rfl⟩ := hp xs m hxl hpx
      simp [argVals, Atom.ev, env6, hl])
    ((initF_twin W d den σ).mono (fun ys m _ ⟨xs, h1, h2, h3⟩ => ⟨xs, h1, h2, hp xs m h2 h3⟩)
      (fun _ _ _ _ => rfl) (fun _ => le_refl _) (fun _ => le_refl _))
  rw [hl] at h
  exact h

theorem unitI_twin (W d den σ : ℕ) (hd : 1 ≤ d) (hden : 1 ≤ den) {pre : List ℤ → Mem → Prop}
    (hSt : TW5.Stable pre) (hp : ∀ xs m, xs.length = 12 → pre xs m →
      ∃ (a b c e g : ℤ) (aF : ℕ), xs = env6 W d den σ ++ [a, b, c, e, g, (aF : ℤ)] ∧ HeapAt m aF (outF d den σ)) :
    IsTwin unitI 12 pre (fun _ _ => outI d den σ) (fun _ => (14 * (5 * d + 1) + 2) + 26 * (1 * (5 * d + 1)) + 4)
      (fun _ => max 2 (max (2 + 2 * (1 * (5 * d + 1)) + 1).size 2)) := by
  have hFl : (Fbits (5 * d) den σ).length = 5 * d + 1 := by
    rw [Fbits, show iterStage (stepDiv (den : ℤ)) 0 σ (bitsM (5 * d + 1) (2 ^ (5 * d) - 1)) =
      Rg (fF den) 0 (bitsM (5 * d + 1) (2 ^ (5 * d) - 1)) σ from rfl, length_Rg]
    simp [bitsM]
  have hl : (Fbits (5 * d) den σ).reverse.length = 5 * d + 1 := by rw [List.length_reverse, hFl]
  have hrb : ∀ a ∈ (Fbits (5 * d) den σ).reverse, a = 0 ∨ a = 1 := by
    intro a ha
    rw [List.mem_reverse] at ha
    exact Rg_bits (fF den) (den - 1) (div_ok den hden).2 0 ⟨le_refl _, by positivity⟩ _ (bits01_M _ _) σ a ha
  have h := unit_twin .mod .div 1 ((1 : ℕ) : ℤ) 2 1 (Fbits (5 * d) den σ).reverse 1 1 2 (by omega) (by omega)
    ⟨by norm_num, by norm_num⟩ hrb (mul_ok 1 le_rfl).1 (mul_ok 1 le_rfl).2 (k := 12) hSt (init := initIP)
    (args := [.var 5, .lit 1, .lit 1, .lit 1, .lit 2, .lit 1, .var 12]) (Bu := 2) rfl
    (by simp [Atom.WS]) (by simp [TW5.argsLmax, Atom.lmax])
    (by
      intro xs m B hxl hpx
      obtain ⟨a, b, c, e, g, aF, rfl, -⟩ := hp xs m hxl hpx
      simp [argVals, Atom.ev, env6, hl])
    ((initI_twin W d den σ hd).mono (fun ys m _ ⟨xs, h1, h2, h3⟩ => ⟨xs, h1, h2, hp xs m h2 h3⟩)
      (fun _ _ _ _ => rfl) (fun _ => le_refl _) (fun _ => le_refl _))
  rw [hl] at h
  exact h

/-! ## The bit table -/

theorem heapAt_app {m : Mem} {a : ℕ} {l : List ℤ} (h : HeapAt m a l) (b t : List ℤ) :
    HeapAt ⟨b, m.heap ++ t⟩ a l := by
  refine ⟨by simp only [List.length_append]; have := h.1; omega, fun j hj => ?_⟩
  have h2 := h.2 j hj
  have h1 := h.1
  simp only [List.getD_eq_getElem?_getD] at h2 ⊢
  rw [List.getElem?_append_left (by omega)]
  exact h2

theorem heapAt_end (b h t : List ℤ) : HeapAt ⟨b, h ++ t⟩ h.length t := by
  refine ⟨by simp, fun j hj => ?_⟩
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]

/-- The heap after a copy keeps every list that was on the heap. -/
theorem heapAt_mat {m : Mem} {a : ℕ} {l : List ℤ} (h : HeapAt m a l) (T : LProg) (env : List ℤ)
    (v : List ℤ) : HeapAt (matMem m (T.run env m) v) a l :=
  heapAt_app (TW5.heapAt_run h T env) m.buf v

/-- **The bit-table twin.** -/
def bitsP : LProg :=
  .bind .mul (.lit 5) (.var 1) <| .bind .add (.var 4) (.lit 1) <|
    matP 6 (shiftP unitD 6 1) (matP 9 (shiftP unitF 9 1) (matP 12 (shiftP unitI 12 1) tableP))

/-- The fit width of the bit table. -/
def bitsB (W den σ : ℕ) : ℕ := (2 * den + 2 * ((σ + 1) * (W + 1)) + 3).size + 2

set_option maxHeartbeats 1000000 in
theorem bits_twin_at (W d den σ : ℕ) (hd : 1 ≤ d) (hden : 1 ≤ den) (hW : 5 * d + 1 ≤ W) :
    IsTwin bitsP 4 (fun xs _ => xs = [(W : ℤ), (d : ℤ), (den : ℤ), (σ : ℤ)]) (fun _ _ => btabS W d den σ)
      (fun _ => 400 * ((σ + 1) * (W + 1))) (fun _ => bitsB W den σ) := by
  set N := 5 * d + 1 with hN
  have hsz : ∀ x, x ≤ 2 * den + 2 * ((σ + 1) * (W + 1)) + 3 → x.size ≤ bitsB W den σ := fun x hx =>
    (Nat.size_le_size hx).trans (by unfold bitsB; omega)
  have h2B : 2 ≤ bitsB W den σ := by unfold bitsB; omega
  have hσd : σ * d ≤ (σ + 1) * (W + 1) := by nlinarith
  have hσN : σ * N ≤ (σ + 1) * (W + 1) := by nlinarith
  -- the table, at depth 15
  have h15 := table_twin W d den σ hd
  -- the increment unit, at depth 12
  let P12 : List ℤ → Mem → Prop := fun xs m => ∃ (lD hD aD lF hF aF : ℕ),
    xs = env6 W d den σ ++ [(lD : ℤ), (hD : ℤ), (aD : ℤ), (lF : ℤ), (hF : ℤ), (aF : ℤ)] ∧
      HeapAt m aD (outD d den σ) ∧ HeapAt m aF (outF d den σ)
  have hS12 : TW5.Stable P12 := fun _ _ P env ⟨lD, hD, aD, lF, hF, aF, h, h1, h2⟩ =>
    ⟨lD, hD, aD, lF, hF, aF, h, TW5.heapAt_run h1 P env, TW5.heapAt_run h2 P env⟩
  have hI := unitI_twin W d den σ hd hden hS12
    (fun xs m _ ⟨lD, hD, aD, lF, hF, aF, h, _, h2⟩ => ⟨lD, hD, aD, lF, hF, aF, h, h2⟩)
  have m12 := IsTwin.mat hI h15 (pre := P12)
    (fun xs m _ ⟨lD, hD, aD, lF, hF, aF, h, h1, h2⟩ => ⟨lD, hD, aD, lF, hF, aF, (outI d den σ).length,
      (unitI.run xs m).heap.length + (outI d den σ).length, (unitI.run xs m).heap.length,
      by rw [h]; simp [matEnv, env15], heapAt_mat h1 _ _ _, heapAt_end _ _ _⟩)
    (fun _ => (14 * N + 2 + 26 * (1 * N) + 4) + 7 * (outI d den σ).length + (6 + W * 36) + 10)
    (fun _ => bitsB W den σ) (fun _ _ _ _ => le_refl _)
    (fun _ _ _ _ => ⟨by simp only [max_le_iff]; exact ⟨h2B, hsz _ (by nlinarith), h2B⟩, h2B⟩)
  -- the division unit, at depth 9
  let P9 : List ℤ → Mem → Prop := fun xs m => ∃ (lD hD aD : ℕ),
    xs = env6 W d den σ ++ [(lD : ℤ), (hD : ℤ), (aD : ℤ)] ∧ HeapAt m aD (outD d den σ)
  have hS9 : TW5.Stable P9 := fun _ _ P env ⟨lD, hD, aD, h, h1⟩ => ⟨lD, hD, aD, h, TW5.heapAt_run h1 P env⟩
  have hF := unitF_twin W d den σ hden hS9 (fun xs m _ ⟨lD, hD, aD, h, _⟩ => ⟨lD, hD, aD, h⟩)
  have m9 := IsTwin.mat hF m12 (pre := P9)
    (fun xs m _ ⟨lD, hD, aD, h, h1⟩ => ⟨lD, hD, aD, (outF d den σ).length,
      (unitF.run xs m).heap.length + (outF d den σ).length, (unitF.run xs m).heap.length,
      by rw [h]; simp [matEnv], heapAt_mat h1 _ _ _, heapAt_end _ _ _⟩)
    (fun _ => ((8 * N + 2) + 26 * (σ * N) + 4) + 7 * (outF d den σ).length +
      ((14 * N + 2 + 26 * (1 * N) + 4) + 7 * (outI d den σ).length + (6 + W * 36) + 10) + 10)
    (fun _ => bitsB W den σ) (fun _ _ _ _ => le_refl _)
    (fun _ _ _ _ => ⟨by simp only [max_le_iff]; exact ⟨h2B, hsz _ (by nlinarith), h2B⟩, le_refl _⟩)
  -- the multiplication unit, at depth 6
  have hD := unitD_twin W d den σ hd hden (pre := fun xs _ => xs = env6 W d den σ) (stable_const _)
    (fun _ _ _ h => h)
  have m6 := IsTwin.mat hD m9 (pre := fun xs _ => xs = env6 W d den σ)
    (fun xs m _ h => ⟨(outD d den σ).length, (unitD.run xs m).heap.length + (outD d den σ).length,
      (unitD.run xs m).heap.length, by rw [h]; simp [matEnv], heapAt_end _ _ _⟩)
    (fun _ => ((7 * d + 2) + 26 * (σ * d) + 4) + 7 * (outD d den σ).length +
      (((8 * N + 2) + 26 * (σ * N) + 4) + 7 * (outF d den σ).length +
      ((14 * N + 2 + 26 * (1 * N) + 4) + 7 * (outI d den σ).length + (6 + W * 36) + 10) + 10) + 10)
    (fun _ => bitsB W den σ) (fun _ _ _ _ => le_refl _)
    (fun _ _ _ _ => ⟨by simp only [max_le_iff]; exact ⟨h2B, hsz _ (by nlinarith), h2B⟩, le_refl _⟩)
  -- the two binds
  have hlenD : (outD d den σ).length = 2 * (d + σ * d) := by
    simp only [outD, pf_length, length_lst]; simp [bitsL]
  have hlenF : (outF d den σ).length = 2 * (N + σ * N) := by
    simp only [outF, pf_length, length_lst]; simp [bitsM, hN]
  have hlenI : (outI d den σ).length = 2 * (N + 1 * N) := by
    simp only [outI, pf_length, length_lst, List.length_reverse]
    rw [Fbits, show iterStage (stepDiv (den : ℤ)) 0 σ (bitsM (5 * d + 1) (2 ^ (5 * d) - 1)) =
      Rg (fF den) 0 (bitsM (5 * d + 1) (2 ^ (5 * d) - 1)) σ from rfl, length_Rg]
    simp [bitsM, hN]
  have hB5 : ∀ Z, bitsB W den σ ≤ Z → 2 * den + 2 * ((σ + 1) * (W + 1)) + 3 < 2 ^ Z := fun Z hZ =>
    lt_of_lt_of_le (Nat.lt_size_self _) (Nat.pow_le_pow_right (by norm_num) (by unfold bitsB at hZ; omega))
  have hb2 := TW5.bind (k := 5) .add (.var 4) (.lit 1) (by simp [Atom.WS]) (by simp [Atom.WS]) m6
    (pre := fun xs _ => xs = [(W : ℤ), (d : ℤ), (den : ℤ), (σ : ℤ), ((5 * d : ℕ) : ℤ)])
    (out := fun _ _ => btabS W d den σ)
    (W := fun _ => 399 * ((σ + 1) * (W + 1))) (B := fun _ => bitsB W den σ)
    (by rintro xs m - rfl; simp [Atom.ev, env6])
    (fun _ _ _ _ => rfl)
    (by
      intro xs m _ _
      rw [hlenD, hlenF, hlenI]
      have hX : (σ + 1) * (W + 1) = σ * W + σ + W + 1 := by ring
      have e1 : σ * d ≤ σ * W := Nat.mul_le_mul_left _ (by omega)
      have e2 : σ * N ≤ σ * W := Nat.mul_le_mul_left _ hW
      rw [hX]
      nlinarith)
    (fun _ _ _ _ => le_refl _)
    (by
      rintro Z xs m - rfl hB _ _ _ _
      have := hB5 Z hB
      simp only [Atom.ev, List.getD_cons_succ, List.getD_cons_zero, app_add']
      rw [show ((5 * d : ℕ) : ℤ) + 1 = ((5 * d + 1 : ℕ) : ℤ) by push_cast; ring, Int.natAbs_natCast]
      nlinarith)
  have hb1 := TW5.bind (k := 4) .mul (.lit 5) (.var 1) (by simp [Atom.WS]) (by simp [Atom.WS]) hb2
    (pre := fun xs _ => xs = [(W : ℤ), (d : ℤ), (den : ℤ), (σ : ℤ)])
    (out := fun _ _ => btabS W d den σ)
    (W := fun _ => 400 * ((σ + 1) * (W + 1))) (B := fun _ => bitsB W den σ)
    (by rintro xs m - rfl; simp [Atom.ev])
    (fun _ _ _ _ => rfl)
    (by
      intro xs m _ _
      have : 1 ≤ (σ + 1) * (W + 1) := by nlinarith
      omega)
    (fun _ _ _ _ => le_refl _)
    (by
      rintro Z xs m - rfl hB _ _ _ _
      have := hB5 Z hB
      simp only [Atom.ev, List.getD_cons_succ, List.getD_cons_zero, app_mul']
      rw [show (5 : ℤ) * (d : ℤ) = ((5 * d : ℕ) : ℤ) by push_cast; ring, Int.natAbs_natCast]
      nlinarith)
  exact hb1

end KernelTwin

end RandomSubcubic

end LinearQuerySynthesis

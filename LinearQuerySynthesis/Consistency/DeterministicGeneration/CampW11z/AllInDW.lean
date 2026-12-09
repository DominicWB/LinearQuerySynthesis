import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11z.Gd
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.Statements

/-!
# The blocks of `LevD` fit the word length

* `DecC.DPar.LevD_allInW` (stronger form): for every valuation `v`, every entry of `LevD` reads bits
  below `W` and has fewer than `W` outputs, under the width hypotheses `1 < W`, `bS < W`, `e_* ≤ W` and
  `e_{u+1} < W` (`u < L`) only: no fixed point, no field, no grid point;
(The packaged `LIn.LevD_allIn` corollary from `LIn.hW` and `LIn.hEu` is proved in `CampW11c/AllInD.lean`.)

The widths used: `bR t ≤ max 1 bS` (`t ≤ s`), `L + 1 < bS` when `s ≥ 1` (the only entries with
`L + 1`- or `(j + 1)`-bit operands exist when `s ≥ 1`), `e_*`, `e_{u+1}`; the outputs of `negL`, `incL`,
`sumExtL` are at most as long as their first operand (`CampW11z.Gd`).
-/

set_option autoImplicit false

namespace LinearQuerySynthesis

namespace Refined

namespace YC

open SLC XC

/-- Argument bit indices below `W`. -/
def ArgW (W : ℕ) (args : List (ℕ × ℕ)) : Prop := ∀ a ∈ args, a.2 < W

theorem argW_bitsA {x B W : ℕ} (h : B ≤ W) : ArgW W (bitsA x B) := fun _ ha =>
  lt_of_lt_of_le (mem_bitsA ha).2 h

theorem argW_varsA {k W : ℕ} {p : ℕ → ℕ} (h : 0 < W) : ArgW W (varsA k p) := fun a ha => by
  obtain ⟨i, _, _, e⟩ := mem_varsA ha
  rw [e]; exact h

theorem argW_append {W : ℕ} {l₁ l₂ : List (ℕ × ℕ)} (h₁ : ArgW W l₁) (h₂ : ArgW W l₂) :
    ArgW W (l₁ ++ l₂) := fun a ha => by
  rcases List.mem_append.1 ha with h | h
  · exact h₁ a h
  · exact h₂ a h

theorem argW_nil (W : ℕ) : ArgW W [] := fun _ h => absurd h List.not_mem_nil

theorem argW_cons {W x q : ℕ} {l : List (ℕ × ℕ)} (h₁ : q < W) (h₂ : ArgW W l) : ArgW W ((x, q) :: l) :=
  fun a ha => by
    rcases List.mem_cons.1 ha with rfl | h
    · exact h₁
    · exact h₂ a h

theorem argW_flatMap {α : Type} {W : ℕ} {l : List α} {f : α → List (ℕ × ℕ)}
    (h : ∀ x ∈ l, ArgW W (f x)) : ArgW W (l.flatMap f) := fun a ha => by
  obtain ⟨x, hx, ha⟩ := List.mem_flatMap.1 ha
  exact h x hx a ha

theorem bc1_ai {args : List (ℕ × ℕ)} {b : Bld ℕ} {W : ℕ} {v : ℕ → ℤ} (hA : ArgW W args) (h1 : 1 < W) :
    (bc1 args b).AllIn W v ∧ (bc1 args b).Pre v :=
  ⟨⟨hA, h1⟩, trivial⟩

theorem bcH_ai {args : List (ℕ × ℕ)} {b : Bld (List ℕ)} {h W : ℕ} {v : ℕ → ℤ} (hA : ArgW W args)
    (h1 : 1 < W) : (bcH args b h).AllIn W v ∧ (bcH args b h).Pre v :=
  ⟨⟨hA, h1⟩, trivial⟩

theorem bcE_ai {args : List (ℕ × ℕ)} {b : Bld (List ℕ)} {W : ℕ} {v : ℕ → ℤ} (hA : ArgW W args)
    (hl : (b.run args.length).2.length < W) : (bcE args b).AllIn W v ∧ (bcE args b).Pre v :=
  ⟨⟨hA, hl⟩, trivial⟩

/-- Every entry of a let-program within the word bounds. -/
def AllL (W : ℕ) (v : ℕ → ℤ) (l : List YE) : Prop := ∀ y ∈ l, y.AllIn W v ∧ y.Pre v

theorem allL_append {W : ℕ} {v : ℕ → ℤ} {l₁ l₂ : List YE} (h₁ : AllL W v l₁) (h₂ : AllL W v l₂) :
    AllL W v (l₁ ++ l₂) := fun y hy => by
  rcases List.mem_append.1 hy with h | h
  · exact h₁ y h
  · exact h₂ y h

theorem allL_ofFn {W n : ℕ} {v : ℕ → ℤ} {f : Fin n → YE} (h : ∀ i, (f i).AllIn W v ∧ (f i).Pre v) :
    AllL W v (List.ofFn f) := fun y hy => by
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hy
  exact h i

theorem allL_single {W : ℕ} {v : ℕ → ℤ} {y : YE} (h : y.AllIn W v ∧ y.Pre v) : AllL W v [y] :=
  fun y' hy => by rw [List.mem_singleton.1 hy]; exact h

end YC

namespace DecC

namespace DPar

open SLC XC YC

variable {D : DPar}

/-- The pivot-count width `bR t` of a round (`t ≤ s`) is below `W`. -/
theorem bR_lt (h1 : 1 < D.W) (hb : D.bS < D.W) {t : ℕ} (ht : t ≤ D.s) : bR t < D.W := by
  rcases Nat.eq_zero_or_pos D.s with hs | hs
  · have : t = 0 := by omega
    subst this
    show Nat.size 1 < D.W
    rw [Nat.size_one]; exact h1
  · have hbS : D.bS = Nat.size (D.s * 2 ^ (D.L + 1) + D.L) := rfl
    have h2 : 2 ^ 1 ≤ 2 ^ (D.L + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : D.s * 2 ^ 1 ≤ D.s * 2 ^ (D.L + 1) := Nat.mul_le_mul_left _ h2
    have h4 : t + 1 ≤ D.s * 2 ^ (D.L + 1) + D.L := by rw [pow_one] at h3; omega
    exact lt_of_le_of_lt (Nat.size_le_size h4) (hbS ▸ hb)

/-- With labels, `L + 1 < W` (`bS ≥ size 2^{L+1} = L + 2`). -/
theorem L_lt (hb : D.bS < D.W) (hs : 0 < D.s) : D.L + 1 < D.W := by
  have hbS : D.bS = Nat.size (D.s * 2 ^ (D.L + 1) + D.L) := rfl
  have h3 : 1 * 2 ^ (D.L + 1) ≤ D.s * 2 ^ (D.L + 1) := Nat.mul_le_mul_right _ hs
  rw [Nat.one_mul] at h3
  have h4 := Nat.size_le_size (show 2 ^ (D.L + 1) ≤ D.s * 2 ^ (D.L + 1) + D.L by omega)
  rw [Nat.size_pow, ← hbS] at h4
  omega

/-- **Stronger form of `LIn.LevD_allIn`**: the entries of `LevD` fit the word length `W` under the width
hypotheses alone (`1 < W`, `bS < W`, `e_* ≤ W`, `e_{u+1} < W` for `u < L`), for every valuation `v`,
every grid offset and all tables; no fixed point, field or grid point. -/
theorem LevD_allInW {pg o : ℕ} (h1 : 1 < D.W) (hb : D.bS < D.W) (he : D.es ≤ D.W)
    (hu : ∀ u < D.L, D.eu u < D.W) (v : ℕ → ℤ) :
    ∀ y ∈ D.LevD pg o, y.AllIn D.W v ∧ y.Pre v := by
  have hW0 : 0 < D.W := by omega
  have hL : 0 < D.s → D.L + 1 < D.W := L_lt hb
  have hcol : ∀ t, t ≤ D.s → ∀ (pM : ℕ → ℕ → ℕ → ℕ) (pr c o' : ℕ),
      AllL D.W v (D.colBD t pM pr c o') := by
    intro t ht pM pr c o'
    have hR := bR_lt h1 hb ht
    have a1 : AllL D.W v (isrBD t pr) := allL_ofFn fun _ => bc1_ai (argW_bitsA hR.le) h1
    have a2 : AllL D.W v (geBD t o') := allL_ofFn fun _ => bc1_ai (argW_varsA hW0) h1
    have a3 : AllL D.W v (D.candBD t pM c o') := allL_ofFn fun _ =>
      bc1_ai (argW_append (argW_varsA hW0) (argW_cons hW0 (argW_nil _))) h1
    have a4 : AllL D.W v (npBD t o') := allL_ofFn fun x => by
      split_ifs
      · exact bc1_ai (argW_nil _) h1
      · exact bc1_ai (argW_cons hW0 (argW_cons hW0 (argW_nil _))) h1
    have a5 : AllL D.W v (fsBD t o') := allL_ofFn fun _ =>
      bc1_ai (argW_cons hW0 (argW_cons hW0 (argW_nil _))) h1
    have a6 : AllL D.W v [fdED t o'] := allL_single (bc1_ai (argW_cons hW0 (argW_nil _)) h1)
    have a7 : AllL D.W v (D.prBD t pM o') := allL_ofFn fun _ =>
      bc1_ai (argW_append (argW_varsA hW0) (argW_varsA hW0)) h1
    have a8 : AllL D.W v (D.rrBD t pM o') := allL_ofFn fun _ =>
      bc1_ai (argW_append (argW_varsA hW0) (argW_varsA hW0)) h1
    have a9 : AllL D.W v (D.ivBD t c o') := allL_ofFn fun w => by
      split_ifs <;> first
        | exact bc1_ai (argW_nil _) h1
        | exact bc1_ai (argW_varsA hW0) h1
        | exact bcH_ai (argW_append (argW_varsA hW0) (argW_varsA hW0)) h1
    have a10 : AllL D.W v (D.nrBD t o') := allL_ofFn fun _ =>
      bcH_ai (argW_append (argW_varsA hW0) (argW_varsA hW0)) h1
    have a11 : AllL D.W v (D.srBD t pM o') := allL_ofFn fun _ =>
      bc1_ai (argW_cons hW0 (argW_cons hW0 (argW_cons hW0 (argW_nil _)))) h1
    have a12 : AllL D.W v (D.elBD t c o') := allL_ofFn fun _ =>
      bcH_ai (argW_append (argW_append (argW_varsA hW0) (argW_varsA hW0)) (argW_varsA hW0)) h1
    have a13 : AllL D.W v (D.nwBD t pM o') := allL_ofFn fun _ =>
      bc1_ai (argW_cons hW0 (argW_cons hW0 (argW_cons hW0 (argW_cons hW0 (argW_cons hW0
        (argW_nil _)))))) h1
    have a14 : AllL D.W v [pcED t pr o'] := allL_single (bcE_ai
      (argW_append (argW_bitsA hR.le) (argW_cons hW0 (argW_nil _)))
      (lt_of_le_of_lt (incL_len _ _ _) (by rw [List.length_range]; exact hR)))
    unfold colBD
    exact allL_append (allL_append (allL_append (allL_append (allL_append (allL_append
      (allL_append (allL_append (allL_append (allL_append (allL_append (allL_append
      (allL_append a1 a2) a3) a4) a5) a6) a7) a8) a9) a10) a11) a12) a13) a14
  have hcols : ∀ j o' c, AllL D.W v (D.colsBD j o' c) := by
    intro j o' c
    induction c with
    | zero => exact fun y hy => absurd hy (by simp [colsBD])
    | succ c ih =>
      rw [colsBD]
      exact allL_append ih (hcol _ (min_le_left _ _) _ _ _ _)
  have hrd : ∀ j, j ≤ D.L → ∀ pw pd o', AllL D.W v (D.rdBD j pw pd o') := by
    intro j hj pw pd o'
    have b1 : AllL D.W v (D.sBD j pw pd o') := allL_ofFn fun w => by
      have hw : (w : ℕ) < 2 * D.tt j * D.m := w.2
      have ht : 0 < D.tt j := Nat.pos_of_ne_zero fun e => by rw [e] at hw; simp at hw
      have hs : 0 < D.s := lt_of_lt_of_le ht (min_le_left _ _)
      have hLs := hL hs
      split_ifs
      · exact bc1_ai (argW_append (argW_bitsA (by omega))
          (argW_flatMap fun _ _ => argW_bitsA (by omega))) h1
      · exact bc1_ai (argW_varsA hW0) h1
    have b2 : AllL D.W v [bcE [] (pure [])] := allL_single (bcE_ai (argW_nil _) hW0)
    have b4 : AllL D.W v (D.apBD j o') := allL_ofFn fun k => by
      split_ifs
      · exact bc1_ai (argW_nil _) h1
      · exact bc1_ai (argW_cons hW0 (argW_cons hW0 (argW_nil _))) h1
    have b5 : AllL D.W v (D.fnBD j o') := allL_ofFn fun _ =>
      bc1_ai (argW_cons hW0 (argW_cons hW0 (argW_nil _))) h1
    have b6 : AllL D.W v (D.e2BD j o') := allL_ofFn fun _ =>
      bc1_ai (argW_flatMap fun _ _ => argW_varsA hW0) h1
    have b7 : AllL D.W v (D.zBD j o') := allL_ofFn fun _ => bc1_ai (argW_varsA hW0) h1
    have b8 : AllL D.W v (D.hBD j o') := allL_ofFn fun _ =>
      bc1_ai (argW_append (argW_varsA hW0) (argW_varsA hW0)) h1
    have b9 : AllL D.W v (D.dBD j pd o') := allL_ofFn fun i => by
      have hLs := hL (lt_of_le_of_lt (Nat.zero_le _) i.2)
      refine ⟨⟨argW_append (argW_bitsA (by omega)) (argW_cons hW0 (argW_nil _)), ?_⟩, trivial⟩
      show (List.range (j + 1)).length < D.W
      rw [List.length_range]; omega
    unfold rdBD
    exact allL_append (allL_append (allL_append (allL_append (allL_append (allL_append
      (allL_append (allL_append b1 b2) (hcols _ _ _)) b4) b5) b6) b7) b8) b9
  have hrds : ∀ j, j ≤ D.L + 1 → AllL D.W v (D.rdsBD o j) := by
    intro j
    induction j with
    | zero => exact fun _ y hy => absurd hy (by simp [rdsBD])
    | succ j ih =>
      intro hj
      rw [rdsBD]
      exact allL_append (ih (by omega)) (hrd j (by omega) _ _ _)
  have hwL : ∀ w : Fin D.nW, (w : ℕ) / D.m < D.L := fun w =>
    Nat.div_lt_of_lt_mul (by have := w.2; simp only [nW] at this; rw [Nat.mul_comm]; exact this)
  have c1 : AllL D.W v (D.wvBD pg) := allL_ofFn fun w => bcE_ai (argW_bitsA (hu _ (hwL w)).le)
    (lt_of_le_of_lt (negL_len _ _) (by rw [List.length_range]; exact hu _ (hwL w)))
  have c2 : AllL D.W v D.d0BD := allL_ofFn fun _ => bcE_ai (argW_nil _) hW0
  have f1 : AllL D.W v
      [bcE ((List.range D.s).flatMap fun i => bitsA (D.pdR o (D.L + 1) + i) (D.L + 1))
        (sumExtL D.bS ((List.range D.s).map fun i => List.range' ((D.L + 1) * i) (D.L + 1))),
      bc1 (bitsA (D.pSd o) D.bS) (leConstL (List.range D.bS) D.L),
      bc1 (bitsA pg D.es ++ bitsA (D.pSd o) D.es)
        (do let r ← addL (List.range D.es) (List.range' D.es D.es); norL r)] := by
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl
    · exact bcE_ai (argW_flatMap fun i hi => argW_bitsA (hL (by
          have := List.mem_range.1 hi; omega)).le) (lt_of_le_of_lt (sumExtL_len _ _ _) hb)
    · exact bc1_ai (argW_bitsA hb.le) h1
    · exact bc1_ai (argW_append (argW_bitsA he) (argW_bitsA he)) h1
  have f2 : AllL D.W v (D.cuBD pg o) := allL_ofFn fun w =>
    bc1_ai (argW_append (argW_bitsA (hu _ (hwL w)).le)
      (argW_flatMap fun _ _ => argW_bitsA (hu _ (hwL w)).le)) h1
  have f3 : AllL D.W v [bc1 ([(D.pLe o, 0), (D.pC0 o, 0)] ++ varsA D.nW (D.oCu o + ·))
      (andL (List.range (D.nW + 2)))] :=
    allL_single (bc1_ai (argW_append (argW_cons hW0 (argW_cons hW0 (argW_nil _))) (argW_varsA hW0)) h1)
  have f4 : AllL D.W v (List.ofFn fun i : Fin D.s => bc1 (bitsA (D.pdR o (D.L + 1) + i) (D.L + 1))
      (orL (List.range (D.L + 1)))) := allL_ofFn fun i =>
    bc1_ai (argW_bitsA (hL (lt_of_le_of_lt (Nat.zero_le _) i.2)).le) h1
  have c4 : AllL D.W v (D.finBD pg o) := by
    unfold finBD
    exact allL_append (allL_append (allL_append f1 f2) f3) f4
  unfold LevD
  exact allL_append (allL_append (allL_append c1 c2) (hrds _ le_rfl)) c4

end DPar

end DecC

end Refined

end LinearQuerySynthesis

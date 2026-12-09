import LinearQuerySynthesis.Consistency.Generation.Camp.W12i.F1aD.K
import LinearQuerySynthesis.Consistency.Generation.Camp.W1u.F1aMain

set_option autoImplicit false

/-! Supporting definitions and lemmas (`sim_of_ev`, `F1a_NE_sz`, `F1a_ZE_sz`, `tmpl_bound`, `F1a_NE_tmpl`, `F1a_ZE_tmpl`, ...). -/


/-!
Unproved uniform-`K` comparison shape (not proved here; the live proved interface statements below are `F1a_NE_sz`/`F1a_ZE_sz` with uniform `K` and size-dependent traffic, and `F1a_NE_tmpl`/`F1a_ZE_tmpl` with `∃ K` after `∀ t`):
```
-- unproved comparison target (uniform K before ∀ t):
F1a_NE_target: ∃ (P: ℕ → ℕ → ℕ → NE → ℕ → ℕ → ℕ → Prog) (K: ℕ),
    ∀ (g T L: ℕ) (t: NE) (c b a: ℕ), c + L ≤ b → g + 2 + 2 * T ≤ a → 2 ≤ g →
    ∀ (Z: ℕ) (E: Env) (ctx: List ℕ), ctx.length = L → b + a < 2 ^ Z → t.Lt E ctx Z →
      Sim (fun s => EnvAt s g T E ∧ CtxAt s c ctx) (P g T L t c b a) (t.evalC E ctx)
        (fun x s s' => s'.reg b = x ∧ Keeps b a 0 0 s s') (fun _ => K * (t.ob + 1) * cB Z)
F1a_ZE_target: (the same with `ZE`)
```

* `F1a_NE_sz`, `F1a_ZE_sz`: the interface statements with the traffic `K · sz t · (cB Z + size (sz t))`
  (`sz` = `neSz`/`zeSz`: nodes of the template plus the bit lengths of its parameter indices), uniform `K`.
* `F1a_NE_tmpl`, `F1a_ZE_tmpl`: the interface statements with `∃ K` moved after `∀ t` (the constant may
  depend on the template, which is a constant of the construction); traffic `K (t.ob + 1) cB Z` as
  specified above. Derived from `*_sz`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W1uF

open Exec Gen




/-- The machine-level conclusion from a run of the template code. -/
theorem sim_of_ev {α : Type} {P : Prog} {b a : ℕ} {s : St} {c : Cnt α} (ι : α → ℤ) {S Z : ℕ}
    (h : TmplM.Ev P b s (ι c.val) (c.cost + S * (12 * ((b + S).size + Z + 1)))) (hb : b < 2 ^ Z) :
    ((P.run s).val.reg b = ι c.val ∧ Keeps b a 0 0 s (P.run s).val) ∧
      (P.run s).cost ≤ c.cost + 12 * S * (cB Z + S.size) := by
  obtain ⟨e1, e2, e3, e4, e5⟩ := h
  refine ⟨⟨e1, e2, fun A _ _ => by rw [e3], fun i _ => by rw [e3]⟩, ?_⟩
  have h1 : b.size ≤ Z := Nat.size_le.2 hb
  have h2 := _root_.LinearQuerySynthesis.IBC.F1aD.size_add_le b S
  have h3 := _root_.LinearQuerySynthesis.IBC.F1aD.two_Z_le_cB Z
  have key : S * (12 * ((b + S).size + Z + 1)) ≤ 12 * S * (cB Z + S.size) := by
    rw [show S * (12 * ((b + S).size + Z + 1)) = 12 * S * ((b + S).size + Z + 1) by ring]
    exact Nat.mul_le_mul_left _ (by omega)
  omega

/-- **F1a, natural-number templates** (corrected form of the target `F1a_NE`): one program per template,
uniform constant `K = 12`, traffic `K · neSz t · (cB Z + size (neSz t))`. -/
theorem F1a_NE_sz : ∃ (P : ℕ → ℕ → ℕ → NE → ℕ → ℕ → ℕ → Prog) (K : ℕ),
    ∀ (g T L : ℕ) (t : NE) (c b a : ℕ), c + L ≤ b → g + 2 + 2 * T ≤ a → 2 ≤ g →
    ∀ (Z : ℕ) (E : Env) (ctx : List ℕ), ctx.length = L → b + a < 2 ^ Z → t.Lt E ctx Z →
      Sim (fun s => EnvAt s g T E ∧ CtxAt s c ctx) (P g T L t c b a) (t.evalC E ctx)
        (fun x s s' => s'.reg b = x ∧ Keeps b a 0 0 s s')
        (fun _ => K * neSz t * (cB Z + (neSz t).size)) := by
  refine ⟨fun g T L t c b _ => TmplM.neP g T L c t b, 12, ?_⟩
  intro g T L t c b a hcb hga hg Z E ctx hL hba hlt s hs
  have hZ : 1 ≤ Z := _root_.LinearQuerySynthesis.IBC.F1aD.one_le_Z_of hba (by omega)
  exact sim_of_ev (fun n : ℕ => (n : ℤ)) (TmplM.neP_ev (c := c) hL (by omega) hZ le_rfl t b hcb le_rfl
    hlt s hs.1 hs.2) (by omega)

/-- **F1a, integer templates** (corrected form of the target `F1a_ZE`): one program per template,
uniform constant `K = 12`, traffic `K · zeSz t · (cB Z + size (zeSz t))`. -/
theorem F1a_ZE_sz : ∃ (P : ℕ → ℕ → ℕ → ZE → ℕ → ℕ → ℕ → Prog) (K : ℕ),
    ∀ (g T L : ℕ) (t : ZE) (c b a : ℕ), c + L ≤ b → g + 2 + 2 * T ≤ a → 2 ≤ g →
    ∀ (Z : ℕ) (E : Env) (ctx : List ℕ), ctx.length = L → b + a < 2 ^ Z → t.Lt E ctx Z →
      Sim (fun s => EnvAt s g T E ∧ CtxAt s c ctx) (P g T L t c b a) (t.evalC E ctx)
        (fun x s s' => s'.reg b = x ∧ Keeps b a 0 0 s s')
        (fun _ => K * zeSz t * (cB Z + (zeSz t).size)) := by
  refine ⟨fun g T L t c b _ => TmplM.zeP g T L c t b, 12, ?_⟩
  intro g T L t c b a hcb hga hg Z E ctx hL hba hlt s hs
  have hZ : 1 ≤ Z := _root_.LinearQuerySynthesis.IBC.F1aD.one_le_Z_of hba (by omega)
  exact sim_of_ev (fun z : ℤ => z) (TmplM.zeP_ev (c := c) hL (by omega) hZ le_rfl t b hcb le_rfl
    hlt s hs.1 hs.2) (by omega)

theorem tmpl_bound (K S o Z : ℕ) :
    K * S * (cB Z + S.size) ≤ K * S * (1 + S.size) * (o + 1) * cB Z := by
  have hB : 1 ≤ cB Z := le_trans (by omega) (_root_.LinearQuerySynthesis.IBC.F1aD.two_Z_le_cB Z)
  have h7 : cB Z + S.size ≤ (1 + S.size) * cB Z := by nlinarith
  have h8 : (1 + S.size) * cB Z ≤ (1 + S.size) * (o + 1) * cB Z := by
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by omega))
  calc K * S * (cB Z + S.size) ≤ K * S * ((1 + S.size) * (o + 1) * cB Z) :=
        Nat.mul_le_mul_left _ (h7.trans h8)
    _ = K * S * (1 + S.size) * (o + 1) * cB Z := by ring

/-- **F1a, natural-number templates, in the target form with a per-template constant**: the target `F1a_NE` with `∃ K` after `∀ t`. -/
theorem F1a_NE_tmpl : ∃ (P : ℕ → ℕ → ℕ → NE → ℕ → ℕ → ℕ → Prog), ∀ t : NE, ∃ K : ℕ,
    ∀ (g T L : ℕ) (c b a : ℕ), c + L ≤ b → g + 2 + 2 * T ≤ a → 2 ≤ g →
    ∀ (Z : ℕ) (E : Env) (ctx : List ℕ), ctx.length = L → b + a < 2 ^ Z → t.Lt E ctx Z →
      Sim (fun s => EnvAt s g T E ∧ CtxAt s c ctx) (P g T L t c b a) (t.evalC E ctx)
        (fun x s s' => s'.reg b = x ∧ Keeps b a 0 0 s s') (fun _ => K * (t.ob + 1) * cB Z) := by
  obtain ⟨P, K, h⟩ := F1a_NE_sz
  exact ⟨P, fun t => ⟨K * neSz t * (1 + (neSz t).size), fun g T L c b a h1 h2 h3 Z E ctx h4 h5 h6 =>
    (h g T L t c b a h1 h2 h3 Z E ctx h4 h5 h6).mono (fun _ _ => tmpl_bound K (neSz t) t.ob Z)⟩⟩

/-- **F1a, integer templates, in the target form with a per-template constant**: the target `F1a_ZE`
with `∃ K` after `∀ t`. -/
theorem F1a_ZE_tmpl : ∃ (P : ℕ → ℕ → ℕ → ZE → ℕ → ℕ → ℕ → Prog), ∀ t : ZE, ∃ K : ℕ,
    ∀ (g T L : ℕ) (c b a : ℕ), c + L ≤ b → g + 2 + 2 * T ≤ a → 2 ≤ g →
    ∀ (Z : ℕ) (E : Env) (ctx : List ℕ), ctx.length = L → b + a < 2 ^ Z → t.Lt E ctx Z →
      Sim (fun s => EnvAt s g T E ∧ CtxAt s c ctx) (P g T L t c b a) (t.evalC E ctx)
        (fun x s s' => s'.reg b = x ∧ Keeps b a 0 0 s s') (fun _ => K * (t.ob + 1) * cB Z) := by
  obtain ⟨P, K, h⟩ := F1a_ZE_sz
  exact ⟨P, fun t => ⟨K * zeSz t * (1 + (zeSz t).size), fun g T L c b a h1 h2 h3 Z E ctx h4 h5 h6 =>
    (h g T L t c b a h1 h2 h3 Z E ctx h4 h5 h6).mono (fun _ _ => tmpl_bound K (zeSz t) t.ob Z)⟩⟩

/-! ## Section definitions (`sim_of_evK`, `F1a_NE_szK_at`, `F1a_ZE_szK_at`, `F1a_NE_szK`, `F1a_ZE_szK`) -/


/--
 The machine-level conclusion from a run of the template code, with the full frame (`sim_of_ev`
keeps only `Keeps b a 0 0`).
-/
theorem sim_of_evK {α : Type} {P : Prog} {b : ℕ} {s : St} {c : Cnt α} (ι : α → ℤ) {S Z : ℕ}
    (h : TmplM.Ev P b s (ι c.val) (c.cost + S * (12 * ((b + S).size + Z + 1)))) (hb : b < 2 ^ Z) :
    ((P.run s).val.reg b = ι c.val ∧ (∀ j < b, (P.run s).val.reg j = s.reg j) ∧
      (P.run s).val.arr = s.arr ∧ (P.run s).val.out = s.out) ∧
      (P.run s).cost ≤ c.cost + 12 * S * (cB Z + S.size) :=
  ⟨⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩, (sim_of_ev (a := 0) ι h hb).2⟩

/-- **F1a, natural-number templates, full frame, explicit program and constant** (`K = 12`; the
hypothesis `2 ≤ g` of the target shape is not needed). -/
theorem F1a_NE_szK_at :
    ∀ (g T L : ℕ) (t : NE) (c b a : ℕ), c + L ≤ b → g + 2 + 2 * T ≤ a →
    ∀ (Z : ℕ) (E : Env) (ctx : List ℕ), ctx.length = L → b + a < 2 ^ Z → t.Lt E ctx Z →
      Sim (fun s => EnvAt s g T E ∧ CtxAt s c ctx) (TmplM.neP g T L c t b) (t.evalC E ctx)
        (fun x s s' => s'.reg b = x ∧ (∀ j < b, s'.reg j = s.reg j) ∧ s'.arr = s.arr ∧ s'.out = s.out)
        (fun _ => 12 * neSz t * (cB Z + (neSz t).size)) := by
  intro g T L t c b a hcb hga Z E ctx hL hba hlt s hs
  have hZ : 1 ≤ Z := _root_.LinearQuerySynthesis.IBC.F1aD.one_le_Z_of hba (by omega)
  exact sim_of_evK (fun n : ℕ => (n : ℤ)) (TmplM.neP_ev (c := c) hL (by omega) hZ le_rfl t b hcb le_rfl
    hlt s hs.1 hs.2) (by omega)

/-- **F1a, integer templates, full frame, explicit program and constant** (`K = 12`; the hypothesis
`2 ≤ g` of the target shape is not needed). -/
theorem F1a_ZE_szK_at :
    ∀ (g T L : ℕ) (t : ZE) (c b a : ℕ), c + L ≤ b → g + 2 + 2 * T ≤ a →
    ∀ (Z : ℕ) (E : Env) (ctx : List ℕ), ctx.length = L → b + a < 2 ^ Z → t.Lt E ctx Z →
      Sim (fun s => EnvAt s g T E ∧ CtxAt s c ctx) (TmplM.zeP g T L c t b) (t.evalC E ctx)
        (fun x s s' => s'.reg b = x ∧ (∀ j < b, s'.reg j = s.reg j) ∧ s'.arr = s.arr ∧ s'.out = s.out)
        (fun _ => 12 * zeSz t * (cB Z + (zeSz t).size)) := by
  intro g T L t c b a hcb hga Z E ctx hL hba hlt s hs
  have hZ : 1 ≤ Z := _root_.LinearQuerySynthesis.IBC.F1aD.one_le_Z_of hba (by omega)
  exact sim_of_evK (fun z : ℤ => z) (TmplM.zeP_ev (c := c) hL (by omega) hZ le_rfl t b hcb le_rfl
    hlt s hs.1 hs.2) (by omega)

/--
 **Natural-number templates, full frame** (`F1a_NE_szK`, uniform constant `K = 12` with `neSz` traffic): the
program and `K = 12`.
-/
theorem F1a_NE_szK : ∃ (P : ℕ → ℕ → ℕ → NE → ℕ → ℕ → ℕ → Prog) (K : ℕ),
    ∀ (g T L : ℕ) (t : NE) (c b a : ℕ), c + L ≤ b → g + 2 + 2 * T ≤ a → 2 ≤ g →
    ∀ (Z : ℕ) (E : Env) (ctx : List ℕ), ctx.length = L → b + a < 2 ^ Z → t.Lt E ctx Z →
      Sim (fun s => EnvAt s g T E ∧ CtxAt s c ctx) (P g T L t c b a) (t.evalC E ctx)
        (fun x s s' => s'.reg b = x ∧ (∀ j < b, s'.reg j = s.reg j) ∧ s'.arr = s.arr ∧ s'.out = s.out)
        (fun _ => K * neSz t * (cB Z + (neSz t).size)) :=
  ⟨fun g T L t c b _ => TmplM.neP g T L c t b, 12,
    fun g T L t c b a h1 h2 _ => F1a_NE_szK_at g T L t c b a h1 h2⟩

/--
 **Integer templates, full frame** (`F1a_ZE_szK`, uniform constant `K = 12` with `zeSz` traffic): the program and
`K = 12`.
-/
theorem F1a_ZE_szK : ∃ (P : ℕ → ℕ → ℕ → ZE → ℕ → ℕ → ℕ → Prog) (K : ℕ),
    ∀ (g T L : ℕ) (t : ZE) (c b a : ℕ), c + L ≤ b → g + 2 + 2 * T ≤ a → 2 ≤ g →
    ∀ (Z : ℕ) (E : Env) (ctx : List ℕ), ctx.length = L → b + a < 2 ^ Z → t.Lt E ctx Z →
      Sim (fun s => EnvAt s g T E ∧ CtxAt s c ctx) (P g T L t c b a) (t.evalC E ctx)
        (fun x s s' => s'.reg b = x ∧ (∀ j < b, s'.reg j = s.reg j) ∧ s'.arr = s.arr ∧ s'.out = s.out)
        (fun _ => K * zeSz t * (cB Z + (zeSz t).size)) :=
  ⟨fun g T L t c b _ => TmplM.zeP g T L c t b, 12,
    fun g T L t c b a h1 h2 _ => F1a_ZE_szK_at g T L t c b a h1 h2⟩



end W1uF

end IBC

end LinearQuerySynthesis


import LinearQuerySynthesis.Consistency.Generation.Camp.W1z.Reloc
import LinearQuerySynthesis.Consistency.Generation.Camp.W12i.F1aD.Main

set_option autoImplicit false

/-! # The full-frame F1a theorems (`F1a_NE_szK_at`, `F1a_ZE_szK_at`), on the machine -/

namespace LinearQuerySynthesis

namespace IBC

namespace F1aD

open Exec Gen

theorem size_add_le (x y : ℕ) : (x + y).size ≤ x.size + y.size  := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.IBC.W1z.size_add_le, *]

theorem two_Z_le_cB (Z : ℕ) : 2 * Z + 1 ≤ cB Z := by
  unfold cB; nlinarith

theorem one_le_Z_of {b a Z : ℕ} (h : b + a < 2 ^ Z) (ha : 2 ≤ a) : 1 ≤ Z := by
  rcases Nat.eq_zero_or_pos Z with h0 | h0
  · subst h0; simp at h; omega
  · exact h0

/-- The machine-level conclusion from a run of the template code. -/
theorem sim_of_ev {α : Type} {P : Prog} {b a : ℕ} {s : St} {c : Cnt α} (ι : α → ℤ) {S Z : ℕ}
    (h : TmplM.Ev P b s (ι c.val) (c.cost + S * (12 * ((b + S).size + Z + 1)))) (hb : b < 2 ^ Z) :
    ((P.run s).val.reg b = ι c.val ∧ Keeps b a 0 0 s (P.run s).val) ∧
      (P.run s).cost ≤ c.cost + 12 * S * (cB Z + S.size) := by
  obtain ⟨e1, e2, e3, e4, e5⟩ := h
  refine ⟨⟨e1, e2, fun A _ _ => by rw [e3], fun i _ => by rw [e3]⟩, ?_⟩
  have h1 : b.size ≤ Z := Nat.size_le.2 hb
  have h2 := size_add_le b S
  have h3 := two_Z_le_cB Z
  have key : S * (12 * ((b + S).size + Z + 1)) ≤ 12 * S * (cB Z + S.size) := by
    rw [show S * (12 * ((b + S).size + Z + 1)) = 12 * S * ((b + S).size + Z + 1) by ring]
    exact Nat.mul_le_mul_left _ (by omega)
  omega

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
  have hZ : 1 ≤ Z := one_le_Z_of hba (by omega)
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
  have hZ : 1 ≤ Z := one_le_Z_of hba (by omega)
  exact sim_of_evK (fun z : ℤ => z) (TmplM.zeP_ev (c := c) hL (by omega) hZ le_rfl t b hcb le_rfl
    hlt s hs.1 hs.2) (by omega)

end F1aD

end IBC

end LinearQuerySynthesis


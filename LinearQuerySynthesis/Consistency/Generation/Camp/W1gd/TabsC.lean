import LinearQuerySynthesis.Consistency.Generation.Camp.W1gd.NumTab

set_option autoImplicit false

/-!
* `enE`: the thirteen numbers `prmsR` reflected over `[n, p, J n, d₀ n]`, the strides `S6, S7, S8` through
  `sB = 2^n - d₀ n` (`sB_eq`); static checks by `decide` (degree `1`);
* **`tab_en`**: `TabW` of `envWRb`'s numbers.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W1gd

open Exec Gen Gen.AE Gen.PrmC Refined W1jB

aeL_def enE (n p : ℕ) : ([n, p, Prm.J n, Prm.d₀ n]) ↦
  [WireR.WWr n p (RS.rCh n p) - 1, Prm.J n, Prm.L n p, Prm.K₁ n p, WireR.KMr n p (RS.rCh n p),
    WireR.nIn n p (RS.rCh n p), WireR.cWBw n p (RS.rCh n p),
    Prm.qQ n p + WireR.K2r n p (RS.rCh n p) + Prm.K₁ n p, Prm.qQ n p, Prm.bB n p,
    Prm.L n p * fieldDeg n * (2 ^ n - Prm.d₀ n),
    (2 ^ n - Prm.d₀ n) * ((2 ^ n - Prm.d₀ n) + 1) * fieldDeg n,
    (2 ^ n - Prm.d₀ n) * ((2 ^ n - Prm.d₀ n) + 1) * fieldDeg n * fieldDeg n]

/-- The static bounds of `[n, p, J n, d₀ n]`. -/
def caD : List SB := ca0 ++ [(255, 0, 8, 0)]

theorem enE_wf : wfL 1 caD enE = true := by decide
theorem enE_mx : mxL caD enE ≤ 400000 := by decide
theorem enE_scr : W1ga.scrL enE ≤ 4000 := by decide
theorem enE_len : enE.length ≤ 40 := by decide

theorem atomsD (n p : ℕ) : AtomsOK (Prm.Tb n p) [n, p, Prm.J n, Prm.d₀ n] caD := by
  have hn : n ≤ Prm.Tb n p := by unfold Prm.Tb; omega
  have hp : p ≤ Prm.Tb n p := by unfold Prm.Tb; omega
  have hJ : Prm.J n ≤ Prm.Tb n p := by have := Prm.J_le n; unfold Prm.Tb; omega
  exact atomsOK_cons (meets_T hn) (atomsOK_cons (meets_T hp) (atomsOK_cons (meets_T hJ)
    (atomsOK_cons (meets_255 (by have := d0_lt n; omega)) atomsOK_nil)))

theorem mem_static {D K : ℕ} {ca : List SB} : ∀ es : List AE, wfL D ca es = true → mxL ca es ≤ K →
    ∀ e ∈ es, e.wf D ca = true ∧ e.mx ca ≤ K
  | [], _, _ => fun e he => absurd he (List.not_mem_nil)
  | e :: es, hw, hm => by
    simp only [wfL, List.all_cons, Bool.and_eq_true] at hw
    simp only [mxL, List.map_cons, List.foldr_cons, max_le_iff] at hm
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨hw.1, hm.1⟩
    · exact mem_static es hw.2 hm.2 x hx

theorem prmsR_eq (n p : ℕ) : enE.map (AE.eval [n, p, Prm.J n, Prm.d₀ n]) = WRowT.prmsR n p (RS.rCh n p) := by
  rw [enE_val]
  simp only [WRowT.prmsR, WRowT.S6, WRowT.S7, WRowT.S8, sB_eq]

/-- **`envWRb`'s numbers.** -/
theorem tab_en : TabW (fun n p i => (((EWR n p).en i : ℕ) : ℤ)) := by
  have h := numTab enE (fun n p => WRowT.prmsR n p (RS.rCh n p)) (2000 * 400000) enE_len prmsR_eq
    (fun n p e he => by
      obtain ⟨hw, hm⟩ := mem_static enE enE_wf enE_mx e he
      have h := lt_of_static (Prm.Tb_pos n p) (atomsD n p) (D := 1) (K := 400000) (by decide) e hw hm
      have e1 : 400000 * Prm.Tb n p ^ 1 + 2 = 2000 * 400000 * (n + p + 1) + 2 := by unfold Prm.Tb; ring
      rw [e1] at h; exact h)
    enE_scr
  exact h

end W1gd

end IBC

end LinearQuerySynthesis


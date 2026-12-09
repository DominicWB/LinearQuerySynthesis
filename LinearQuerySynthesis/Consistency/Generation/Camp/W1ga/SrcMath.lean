import LinearQuerySynthesis.Consistency.Generation.Camp.W1ga.Tab

set_option autoImplicit false

/-!
* **`bL_sum`**: `bL x l = ∑_{l ≤ j < x} (inCh (j + 1) + |PL j|)` for `l ≤ x` (the package's recursion);
* `eOC`, `eC`: the entries `10` (`o_C`) and `45 + 57` (`inCh (j + 1) + lvLen j`) of the package's level list
  `lvRE` over the atoms `aMr n p j`; **`eOC_val`**, **`eC_val`**, static checks at degree `1`;
* **`aMr_eq`**: the atoms of level `J - 1 - k` from the schedule iterates `itS n (k + 1), itS n k,
  itS n (k - 1)`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W1ga

open Exec Gen Gen.AE SLC Refined Refined.XC RandomSubcubic Refined.GenS Refined.Bin W1jB

/-- **The base of a level frame as a sum.** -/
theorem bL_sum {𝔽 : Type*} [Field 𝔽] (L m d₀ W Dτ : ℕ) (s : ℕ → ℕ) (Kf : (s : ℕ) → Code 𝔽 s m) (eS : ℕ → ℕ)
    (l : ℕ) : ∀ x, l ≤ x → AddrS.bL L m d₀ W Dτ s Kf eS x l =
      ∑ j ∈ Finset.Ico l x, (ChainC.inCh L m d₀ s (j + 1) + (ChainC.PL L m d₀ W Dτ s Kf eS j).length)
  | 0, h => by
    obtain rfl : l = 0 := by omega
    simp [AddrS.bL]
  | x + 1, h => by
    rcases Nat.eq_or_lt_of_le h with e | h'
    · subst e
      simp [AddrS.bL]
    · rw [AddrS.bL, ite_eq_right (by omega), bL_sum L m d₀ W Dτ s Kf eS l x (by omega),
        Finset.sum_Ico_succ_top (by omega)]
      ring

/-- The `o_C` entry of a level. -/
def eOC : AE := PrmC.lvRE.getD 10 (.lit 0)

/-- The frame of a level: `inCh (j + 1) + lvLen j`. -/
def eC : AE := .add (PrmC.lvRE.getD 45 (.lit 0)) (PrmC.lvRE.getD 57 (.lit 0))

theorem eOC_wf : eOC.wf 1 PrmC.caM = true := by decide
theorem eOC_mx : eOC.mx PrmC.caM ≤ 50000 := by decide
theorem eC_wf : eC.wf 1 PrmC.caM = true := by decide
theorem eC_mx : eC.mx PrmC.caM ≤ 50000 := by decide
theorem eOC_ops : eOC.ops ≤ 1100 := by decide
theorem eC_ops : eC.ops ≤ 1100 := by decide

theorem getD_eval (as : List ℕ) (i : ℕ) : (PrmC.lvRE.getD i (.lit 0)).eval as = (PrmC.lvRE.map (AE.eval as)).getD i 0 := by
  rw [← List.getD_map (f := AE.eval as)]; rfl

theorem eOC_val (n p j : ℕ) : eOC.eval (PrmC.aMr n p j) = SelC.oC (Prm.dimL n j) (Prm.s n (j + 1)) := by
  rw [eOC, getD_eval, PrmC.lvRE_val]; rfl

theorem eC_val (n p j : ℕ) : eC.eval (PrmC.aMr n p j) =
    ChainC.inCh (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (Prm.s n) (j + 1) + PrmC.lvLen n p j := by
  show (PrmC.lvRE.getD 45 (.lit 0)).eval _ + (PrmC.lvRE.getD 57 (.lit 0)).eval _ = _
  rw [getD_eval, getD_eval, PrmC.lvRE_val]; rfl

theorem ltLv {e : AE} (hw : e.wf 1 PrmC.caM = true) (hm : e.mx PrmC.caM ≤ 50000) (n p j : ℕ) (hj : j ≤ Prm.J n) :
    e.Lt (PrmC.aMr n p j) (ZG n p) := by
  have := lt_of_static (by have := Prm.Tb_ge n p; omega) (PrmC.atomsMr n p hj) (by decide) e hw hm
  rwa [pow_one] at this

/-- `dim n m = itS n (J - m)`. -/
theorem dim_eq (n m : ℕ) : Prm.dim n m = itS n (Prm.J n - m) := rfl

/-- **The atoms of level `J - 1 - k`** from the iterates of the schedule. -/
theorem aMr_eq (n p k : ℕ) (hk : k < Prm.J n) :
    PrmC.aMr n p (Prm.J n - 1 - k) = [n, p, Prm.J n, 0, Prm.d₀ n, Prm.J n - 1 - k, itS n (k + 1), itS n k / 128,
      itS n k, itS n (k - 1) / 128, 0] := by
  have h1 : Prm.dimL n (Prm.J n - 1 - k) = itS n (k + 1) := by
    show dimR (Prm.d₀ n) (Prm.s n) _ = _
    rw [Prm.dimR_eq n _ (by omega), dim_eq]; congr 1; omega
  have h2 : Prm.dimL n (Prm.J n - 1 - k + 1) = itS n k := by
    show dimR (Prm.d₀ n) (Prm.s n) _ = _
    rw [Prm.dimR_eq n _ (by omega), dim_eq]; congr 1; omega
  have h3 : Prm.s n (Prm.J n - 1 - k + 1) = itS n k / 128 := by
    show Prm.dim n _ / 128 = _; rw [dim_eq]; congr 2; omega
  have h4 : Prm.s n (Prm.J n - 1 - k + 2) = itS n (k - 1) / 128 := by
    show Prm.dim n _ / 128 = _; rw [dim_eq]; congr 2; omega
  show [n, p, Prm.J n, 0, Prm.d₀ n, _, Prm.dimL n _, Prm.s n _, Prm.dimL n _, Prm.s n _, 0] = _
  rw [h1, h2, h3, h4]

end W1ga

end IBC

end LinearQuerySynthesis


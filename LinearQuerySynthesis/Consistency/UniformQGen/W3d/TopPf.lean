import LinearQuerySynthesis.Consistency.GenA2Top

/-!
# Explicit circuit clauses alias (`osE_clauses_pf`)

Re-exports `GenA2.osE_clauses` from `GenA2Top`.
-/

namespace LinearQuerySynthesis
namespace Refined
namespace RS
namespace GenA2

theorem osE_clauses_pf (n p : ℕ) :
    ClausesA2 n p (WRE n p (Prm.J n) ⊕ (WPE n p ⊕ QA (rCh n p) (Prm.L n p))) (AW n p) (osE n p)
      (selE n p) (dWE n p) (awE n p) (eRE n p) :=
  osE_clauses n p

end GenA2
end RS
end Refined
end LinearQuerySynthesis

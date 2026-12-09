import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11b.GadRun
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.Statements

/-!
# Normal forms of the `YC` gadgets as gate loops

Pure `Bld` identities (no GL yet): the accumulators of `xorL`, `andL`, `orL` are `foldlM`s, the
ripple-carry adder `addC` is a `foldlM` of full-adder steps over the bit pairs, the complement `notL` is a
`mapM` of `notG`.
-/

set_option autoImplicit false

namespace LinearQuerySynthesis
namespace Refined
namespace YC

open SLC

/-! ## Accumulators as folds -/

theorem xorAcc_eq_foldlM : ∀ (bs : List ℕ) (acc : ℕ), xorAcc acc bs = bs.foldlM (fun c b => xorG c b) acc
  | [], _ => rfl
  | b :: bs, acc => by
    show (do let c ← xorG acc b; xorAcc c bs) = (do let c ← xorG acc b; bs.foldlM (fun c b => xorG c b) c)
    congr 1; funext c; exact xorAcc_eq_foldlM bs c

theorem andAcc_eq_foldlM : ∀ (bs : List ℕ) (acc : ℕ), andAcc acc bs = bs.foldlM (fun c b => andG c b) acc
  | [], _ => rfl
  | b :: bs, acc => by
    show (do let c ← andG acc b; andAcc c bs) = (do let c ← andG acc b; bs.foldlM (fun c b => andG c b) c)
    congr 1; funext c; exact andAcc_eq_foldlM bs c

theorem orAcc_eq_foldlM : ∀ (bs : List ℕ) (acc : ℕ), orAcc acc bs = bs.foldlM (fun c b => orG c b) acc
  | [], _ => rfl
  | b :: bs, acc => by
    show (do let c ← orG acc b; orAcc c bs) = (do let c ← orG acc b; bs.foldlM (fun c b => orG c b) c)
    congr 1; funext c; exact orAcc_eq_foldlM bs c

/-! ## The ripple-carry adder as a fold of full-adder steps -/

/-- **One full-adder step**: on the bit pair `q` and the carry `acc.2`, the sum wire is appended to `acc.1`
(the gates are `fullAdd k q.1 q.2 acc.2`). -/
def addStep (acc : List ℕ × ℕ) (q : ℕ × ℕ) : Bld (List ℕ × ℕ) := do
  let d ← xorG q.1 q.2
  let s ← xorG d acc.2
  let e ← andG q.1 q.2
  let f ← andG d acc.2
  let c' ← xorG e f
  pure (acc.1 ++ [s], c')

theorem run_addStep (acc : List ℕ × ℕ) (q : ℕ × ℕ) (k : ℕ) :
    (addStep acc q).run k = (fullAdd k q.1 q.2 acc.2, (acc.1 ++ [k + 1], k + 4)) := rfl

theorem run_foldlM_addStep : ∀ (xs ys : List ℕ) (pre : List ℕ) (c k : ℕ),
    ((xs.zip ys).foldlM addStep (pre, c)).run k =
      (addW k xs ys c, (pre ++ addSum k xs ys c, addCarry k xs ys c))
  | [], _, pre, c, k => by simp [addW, addSum, addCarry]
  | _ :: _, [], pre, c, k => by simp [addW, addSum, addCarry]
  | a :: xs, b :: ys, pre, c, k => by
    rw [List.zip_cons_cons, run_foldlM_cons, run_addStep]
    simp only [fullAdd_length]
    rw [run_foldlM_addStep xs ys (pre ++ [k + 1]) (k + 4) (k + 5)]
    simp [addW, addSum, addCarry]


/-! ## The complement as a `mapM` -/

theorem notW_eq_map : ∀ (k : ℕ) (xs : List ℕ), notW k xs = xs.map Gt.not
  | _, [] => rfl
  | k, a :: as => by simp [notW, notW_eq_map (k + 1) as]


/-! ## Ranges -/


theorem zip_range_range' (t : ℕ) :
    (List.range t).zip (List.range' t t) = (List.range t).map fun i => (i, t + i) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp

end YC
end Refined
end LinearQuerySynthesis

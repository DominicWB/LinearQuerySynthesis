import LinearQuerySynthesis.Consistency.Generation.Camp.W12a.Setup

set_option autoImplicit false

/-!
# Straight-line and branching blocks charged per executed step

`Ok R V P s`: every instruction executed by `P` from `s` costs at most `U R V`, every test at most `U R V`
(no loops). Then the cost is at most `steps · U R V` (`ok_cost`).
-/

namespace LinearQuerySynthesis

namespace IBC

namespace CstW12a

open Exec Gen SLC

/-- One instruction costs at most `U R V` (irreducible, so that unification never unfolds a run). -/
@[irreducible] def IOk (R V : ℕ) (i : Ins) (s : St) : Prop := (i.run s).cost ≤ U R V

/-- Every executed instruction and test costs at most `U R V` (no loops). -/
def Ok (R V : ℕ) : Prog → St → Prop
  | .ins i, s => IOk R V i s
  | .skip, _ => True
  | .seq p q, s => Ok R V p s ∧ Ok R V q (p.run s).val
  | .ite c p q, s => c.cost s + 1 ≤ U R V ∧ (if c.val s ≠ 0 then Ok R V p s else Ok R V q s)
  | .rep _ _, _ => False

/-- The static size: instructions, plus one per test, the longer branch. -/
def sz : Prog → ℕ
  | .ins _ => 1
  | .skip => 0
  | .seq p q => sz p + sz q
  | .ite _ p q => 1 + max (sz p) (sz q)
  | .rep _ _ => 0

theorem ok_cost {R V : ℕ} : ∀ (P : Prog) (s : St), Ok R V P s → (P.run s).cost ≤ sz P * U R V
  | .ins i, s, h => by
    change IOk R V i s at h
    unfold IOk at h
    show (i.run s).cost ≤ 1 * U R V
    rw [one_mul]; exact h
  | .skip, s, _ => by simp [sz]
  | .seq p q, s, h => by
    have a := ok_cost p s h.1
    have b := ok_cost q _ h.2
    rw [run_seq_cost]; simp only [sz]; rw [Nat.add_mul]; omega
  | .ite c p q, s, h => by
    obtain ⟨h1, h2⟩ := h
    have hp : sz p * U R V ≤ max (sz p) (sz q) * U R V := Nat.mul_le_mul_right _ (le_max_left _ _)
    have hq : sz q * U R V ≤ max (sz p) (sz q) * U R V := Nat.mul_le_mul_right _ (le_max_right _ _)
    by_cases hc : c.val s ≠ 0
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)] at h2
      have := ok_cost p s h2
      simp only [Prog.run, sz, ite_eq_left_of_eq_true _ _ (eq_true hc)]; rw [Nat.add_mul, one_mul]; omega
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)] at h2
      have := ok_cost q s h2
      simp only [Prog.run, sz, ite_eq_right_of_eq_false _ _ (eq_false hc)]; rw [Nat.add_mul, one_mul]; omega
  | .rep _ _, _, h => h.elim

theorem ite_val (c : Arg) (p q : Prog) (s : St) :
    ((Prog.ite c p q).run s).val = if c.val s ≠ 0 then (p.run s).val else (q.run s).val := by
  simp only [Prog.run]; split <;> rfl

@[simp] theorem skip_val (s : St) : (Prog.skip.run s).val = s := rfl

section OkIns

variable {R V : ℕ} {s : St}

theorem ok_mvR {d x : ℕ} (hd : d.size ≤ R) (hx : x.size ≤ R) (hv : (s.reg x).natAbs.size ≤ V) :
    Ok R V (mvR d x) s := by
  change IOk R V _ s; unfold IOk; exact mvR_cost hd hx hv
theorem ok_mvI {d : ℕ} {k : ℤ} (hd : d.size ≤ R) (hk : k.natAbs.size ≤ V) : Ok R V (mvI d k) s := by
  change IOk R V _ s; unfold IOk; exact mvI_cost hd hk
theorem ok_opR {o : Op} {d x y : ℕ} (hd : d.size ≤ R) (hx : x.size ≤ R) (hy : y.size ≤ R)
    (hvx : (s.reg x).natAbs.size ≤ V) (hvy : (s.reg y).natAbs.size ≤ V) : Ok R V (opR o d x y) s := by
  change IOk R V _ s; unfold IOk; exact opR_cost hd hx hy hvx hvy
theorem ok_opI {o : Op} {d x : ℕ} {k : ℤ} (hd : d.size ≤ R) (hx : x.size ≤ R)
    (hvx : (s.reg x).natAbs.size ≤ V) (hk : k.natAbs.size ≤ V) : Ok R V (opI o d x k) s := by
  change IOk R V _ s; unfold IOk; exact opI_cost hd hx hvx hk
theorem ok_rdA {d A r : ℕ} (hd : d.size ≤ R) (hA : A.size ≤ R) (hr : r.size ≤ R)
    (hvr : (s.reg r).natAbs.size ≤ V) (hv : (s.arr A (s.reg r).toNat).natAbs.size ≤ V) : Ok R V (rdA d A r) s := by
  change IOk R V _ s; unfold IOk; exact rdA_cost hd hA hr hvr hv
theorem ok_wrA {A r x : ℕ} (hA : A.size ≤ R) (hr : r.size ≤ R) (hx : x.size ≤ R)
    (hvr : (s.reg r).natAbs.size ≤ V) (hvx : (s.reg x).natAbs.size ≤ V) : Ok R V (wrA A r x) s := by
  change IOk R V _ s; unfold IOk; exact wrA_cost hA hr hx hvr hvx

theorem acc1_le {g : ℕ} {x : ℤ} (hg : g.size ≤ R) (hx : x.natAbs.size ≤ V) : acc g x + 1 ≤ U R V := by
  simp only [acc, U]; nlinarith

end OkIns

theorem ok_mono {R V V' : ℕ} (hV : V ≤ V') : ∀ (P : Prog) (s : St), Ok R V P s → Ok R V' P s
  | .ins i, s, h => by
    change IOk R V i s at h; change IOk R V' i s
    unfold IOk at h ⊢; exact h.trans (U_mono le_rfl hV)
  | .skip, _, _ => trivial
  | .seq p q, s, h => ⟨ok_mono hV p s h.1, ok_mono hV q _ h.2⟩
  | .ite c p q, s, h => by
    refine ⟨h.1.trans (U_mono le_rfl hV), ?_⟩
    have h2 := h.2
    split
    · next hc => rw [ite_eq_left_of_eq_true _ _ (eq_true hc)] at h2; exact ok_mono hV p s h2
    · next hc => rw [ite_eq_right_of_eq_false _ _ (eq_false hc)] at h2; exact ok_mono hV q s h2
  | .rep _ _, _, h => h.elim

/-! ## Value sizes -/

theorem sz_pow2 (n : ℕ) : ((2 : ℤ) ^ n).natAbs.size = n + 1 := by
  rw [Int.natAbs_pow]; simp [Nat.size_pow]

theorem sz_nat (n : ℕ) : ((n : ℤ)).natAbs.size = n.size := by simp

theorem sz_ite01 (p : Prop) [Decidable p] : (if p then (1 : ℤ) else 0).natAbs.size ≤ 1 := by
  split <;> simp

end CstW12a

end IBC

end LinearQuerySynthesis

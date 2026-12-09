import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualCore
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Machine
import LinearQuerySynthesis.Consistency.Generation.Camp.W1l.Defs
import LinearQuerySynthesis.Consistency.Generation.Camp.W1l.Tool

set_option autoImplicit false

namespace LinearQuerySynthesis.IBC.D11G.GY.Block
open Exec Gen SLC Refined F1bW1i F1bW1l

/-- The block instruction reads a fixed register header above the caller's registers. -/
def source (s : St) : Option ℕ → ℤ
  | none => 0
  | some r => s.reg r

def load (r : ℕ) : Option ℕ → Prog
  | none => mvi r 0
  | some j => mv r j

def header (b : ℕ) : List (ℕ × Option ℕ) → Prog
  | [] => .skip
  | (i,j) :: xs => .seq (load (b+i) j) (header b xs)

theorem load_spec {Z r : ℕ} {s : St} (j : Option ℕ) (hr : r < 2^(Z+1))
    (hj : ∀ t, j = some t → t < 2^(Z+1)) (hv : (source s j).natAbs < 2^(Z+1)) :
    ((load r j).run s).val = s.setReg r (source s j) ∧ ((load r j).run s).cost ≤ 8*cB Z := by
  cases j with
  | none => exact ⟨rfl, mvi_cost_le hr hv⟩
  | some j => exact ⟨rfl, mv_cost_le hr (hj _ rfl) hv⟩

theorem header_spec {Z b : ℕ} (hb : b < 2^(Z+1)) :
    ∀ (xs : List (ℕ × Option ℕ)) (s : St), (xs.map Prod.fst).Nodup →
      (∀ i j, (i,j) ∈ xs → b+i < 2^(Z+1) ∧ (∀ t, j = some t → t < b) ∧ (source s j).natAbs < 2^(Z+1)) →
      let s' := ((header b xs).run s).val
      (∀ i j, (i,j) ∈ xs → s'.reg (b+i) = source s j) ∧
      (∀ r, (∀ i j, (i,j) ∈ xs → r ≠ b+i) → s'.reg r = s.reg r) ∧
      s'.arr = s.arr ∧ s'.out = s.out ∧ ((header b xs).run s).cost ≤ (8*xs.length)*cB Z
  | [], s, _, _ => by simp [header, run_skip, val_pure, cost_pure]
  | (i,j) :: xs, s, uniq, ok => by
    have u := List.nodup_cons.1 (show (i :: xs.map Prod.fst).Nodup from uniq)
    have h := ok i j List.mem_cons_self
    obtain ⟨eq, cost⟩ := load_spec j h.1 (fun t ht => (h.2.1 t ht).trans hb) h.2.2
    let s₁ := s.setReg (b+i) (source s j)
    have val_eq {k : Option ℕ} (hk : ∀ t, k = some t → t < b) : source s₁ k = source s k := by
      cases k with
      | none => rfl
      | some t => exact sR_ne _ _ (by have := hk t rfl; omega)
    have old : ∀ i' j', (i',j') ∈ xs → b+i' < 2^(Z+1) ∧ (∀ t, j' = some t → t < b) ∧
        (source s₁ j').natAbs < 2^(Z+1) := by
      intro i' j' hm
      have hh := ok i' j' (List.mem_cons_of_mem _ hm)
      rw [val_eq hh.2.1]; exact hh
    obtain ⟨wr, keep, ar, ot, tc⟩ := header_spec hb xs s₁ u.2 old
    simp only [header, run_seq_val, run_seq_cost, eq, List.length_cons]
    refine ⟨?_, ?_, ar, ot, ?_⟩
    · intro i' j' hm
      rcases List.mem_cons.mp hm with he | hm
      · cases he
        apply (keep _ ?_).trans (sR_self ..)
        intro d k hd he
        have di : d = i := by omega
        exact u.1 (List.mem_map.2 ⟨(d,k), hd, di⟩)
      · exact (wr _ _ hm).trans (val_eq (old _ _ hm).2.1)
    · intro r hr
      exact (keep r (fun d k h => hr d k (List.mem_cons_of_mem _ h))).trans
        (sR_ne _ _ (hr i j List.mem_cons_self))
    · rw [Nat.mul_add, Nat.mul_one, Nat.add_mul]
      dsimp only [s₁] at tc
      omega

end LinearQuerySynthesis.IBC.D11G.GY.Block

import LinearQuerySynthesis.Consistency.SubcubicWriter.W5aa.RBStep
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5u.G1dSub

set_option autoImplicit false

/-!
* `cbits` of naturals, `2^b`, `-2^b`, and `0` in closed form (`encL_cbits_nat`, `encL_cbits_pow`,
  `encL_cbits_negpow`, `encL_cbits_zero`);
* `rootRe b K`, `rootIm b K` through the integer chain `rreZ`/`rimZ` (`rootRe_eq`, `rootIm_eq`);
* the output loop `outbP` (`outb_run`, `outb_fits`; the low-index program `lowP` is in `RBDefs.lean` / `RBTop.lean`).
-/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

namespace W5aa

open Exec Gen W5q RandomSubcubic.FrontTwin

/-! ### The bits written -/

theorem cbit_nat (W x t : ℕ) (ht : t < W) :
    ((x : ℤ) % 2 ^ W).toNat / 2 ^ t % 2 = (x.testBit t).toNat := by
  have e : ((x : ℤ) % 2 ^ W).toNat = x % 2 ^ W := by
    have : ((x : ℤ) % 2 ^ W) = ((x % 2 ^ W : ℕ) : ℤ) := by push_cast; rfl
    rw [this, Int.toNat_natCast]
  rw [e, ← Nat.toNat_testBit, Nat.testBit_mod_two_pow, decide_eq_true ht, Bool.true_and]

theorem encL_cbits_nat (W x : ℕ) : encL (cbits W (x : ℤ)) = (List.range W).map fun t => ((x.testBit t).toNat : ℤ) := by
  unfold encL cbits
  rw [List.map_map]
  exact List.map_congr_left fun t ht => by
    simp only [Function.comp_apply]
    rw [cbit_nat W x t (List.mem_range.1 ht)]

theorem encL_cbits_pow (W b : ℕ) :
    encL (cbits W ((2 : ℤ) ^ b)) = (List.range W).map fun (t : ℕ) => if (t : ℤ) = (b : ℤ) then (1 : ℤ) else 0 := by
  have : ((2 : ℤ) ^ b) = (((2 ^ b : ℕ)) : ℤ) := by push_cast; rfl
  rw [this, encL_cbits_nat]
  exact List.map_congr_left fun t _ => by
    rw [Nat.testBit_two_pow]
    by_cases h : b = t
    · subst h; simp
    · have h' : ¬ ((t : ℤ) = (b : ℤ)) := by intro e; exact h (by exact_mod_cast e.symm)
      simp [h, h']

theorem encL_cbits_negpow (W b : ℕ) :
    encL (cbits W (0 - (2 : ℤ) ^ b)) = (List.range W).map fun (t : ℕ) => if (b : ℤ) ≤ (t : ℤ) then (1 : ℤ) else 0 := by
  unfold encL cbits
  rw [List.map_map]
  refine List.map_congr_left fun t ht => ?_
  have ht' := List.mem_range.1 ht
  simp only [Function.comp_apply]
  rcases Nat.lt_or_ge b W with hb | hb
  · have hWb : (2 : ℤ) ^ W = 2 ^ b * 2 ^ (W - b) := by rw [← pow_add]; congr 1; omega
    have h2 : (1 : ℕ) ≤ 2 ^ (W - b) := Nat.one_le_two_pow
    have h3 : ((2 ^ b * (2 ^ (W - b) - 1) : ℕ) : ℤ) = 2 ^ W - 2 ^ b := by
      rw [hWb]; push_cast [Nat.cast_sub h2]; ring
    have hpb : (0 : ℤ) < 2 ^ b := by positivity
    have hpW : (2 : ℤ) ^ b < 2 ^ W := by exact_mod_cast Nat.pow_lt_pow_right (by norm_num) hb
    have e : (0 - (2 : ℤ) ^ b) % 2 ^ W = ((2 ^ b * (2 ^ (W - b) - 1) : ℕ) : ℤ) := by
      rw [h3, show (0 : ℤ) - 2 ^ b = (2 ^ W - 2 ^ b) + (-1) * 2 ^ W by ring, Int.add_mul_emod_self_right,
        Int.emod_eq_of_lt (by omega) (by omega)]
    rw [e, Int.toNat_natCast, ← Nat.toNat_testBit, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_sub_one]
    by_cases hbt : b ≤ t
    · have : ((b : ℤ) ≤ (t : ℤ)) := by exact_mod_cast hbt
      simp [hbt, this]; omega
    · have : ¬ ((b : ℤ) ≤ (t : ℤ)) := by exact_mod_cast hbt
      simp [hbt, this]
  · have e : (0 - (2 : ℤ) ^ b) % 2 ^ W = 0 := by
      have h1 : (2 : ℤ) ^ b = 2 ^ W * 2 ^ (b - W) := by rw [← pow_add]; congr 1; omega
      apply Int.emod_eq_zero_of_dvd
      rw [h1, zero_sub]
      exact dvd_neg.2 (dvd_mul_right _ _)
    have : ¬ ((b : ℤ) ≤ (t : ℤ)) := by omega
    rw [e]; simp [this]

theorem encL_cbits_zero (W : ℕ) : encL (cbits W 0) = (List.range W).map fun (_ : ℕ) => (0 : ℤ) := by
  have := encL_cbits_nat W 0
  simp only [Nat.cast_zero, Nat.zero_testBit, Bool.toNat_false] at this
  exact this

theorem rootRe_eq (b K : ℕ) : Refined.PhaseC.rootRe b K = rreZ b K := rre_eq b K

theorem rootIm_eq (b K : ℕ) : Refined.PhaseC.rootIm b K = rimZ b K := rim_eq b K

/-! ### The output loop -/

section Outb

variable {a L W x : ℕ}

/-- The body of `outbP`. -/
def outbBody : LProg :=
  .bind .lt (.var 3) (.var 1) <|
    .ite (.var 4) (.bind .add (.var 0) (.var 3) <| .hget (.var 5) <| .out (.var 6)) (.out (.lit 0))

theorem outbP_eq : outbP = .loop (.var 2) outbBody := rfl

theorem outbBody_run (hx : x < 2 ^ L) {t : ℕ} {m : Mem} (hA : HeapAt ⟨[], m.heap⟩ a (bitsOf L x)) :
    (outbBody.run [(a : ℤ), (L : ℤ), (W : ℤ), (t : ℤ)] m).buf = m.buf ++ [((x.testBit t).toNat : ℤ)] ∧
      outbBody.work [(a : ℤ), (L : ℤ), (W : ℤ), (t : ℤ)] m ≤ 7 := by
  by_cases htL : t < L
  · have h1 : (t : ℤ) < (L : ℤ) := by exact_mod_cast htL
    have e1 : ((a : ℤ) + (t : ℤ)).toNat = a + t := by omega
    have e2 : m.heap.getD (a + t) 0 = ((x.testBit t).toNat : ℤ) := by
      rw [hA.2 t (by simp; omega), getD_bitsOf_lt hx]
    simp only [outbBody, LProg.run, LProg.work, ev_var, Op.app, List.getD_cons_succ, List.getD_cons_zero,
      List.cons_append, List.nil_append, h1, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true, e1, e2]
    exact ⟨trivial, by omega⟩
  · have h1 : ¬ (t : ℤ) < (L : ℤ) := by exact_mod_cast htL
    have e2 : ((x.testBit t).toNat : ℤ) = 0 := by rw [testBit_ge hx (by omega)]; rfl
    simp only [outbBody, LProg.run, LProg.work, ev_var, Op.app, List.getD_cons_succ, List.getD_cons_zero,
      List.cons_append, List.nil_append, h1, ↓reduceIte, ne_eq, not_true_eq_false, e2]
    exact ⟨rfl, by omega⟩

theorem flatMap_single (f : ℕ → ℤ) (l : List ℕ) : l.flatMap (fun t => [f t]) = l.map f := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, ih]

theorem outb_run (hx : x < 2 ^ L) {m : Mem} (hA : HeapAt m a (bitsOf L x)) :
    (outbP.run [(a : ℤ), (L : ℤ), (W : ℤ)] m).buf = m.buf ++ encL (cbits W (x : ℤ)) ∧
      outbP.work [(a : ℤ), (L : ℤ), (W : ℤ)] m ≤ 2 + W * 9 := by
  obtain ⟨h1, h2⟩ := loopOut_spec (env := [(a : ℤ), (L : ℤ), (W : ℤ)]) (body := outbBody) (K := W) (Wo := 7)
    (Q := fun h => HeapAt ⟨[], h⟩ a (bitsOf L x)) (F := fun t => [((x.testBit t).toNat : ℤ)]) (c := .var 2)
    (by simp) (hmono_heapAt _ _) (fun t _ m' hq => by simpa using outbBody_run (W := W) hx hq) (m := m) hA
  rw [outbP_eq, encL_cbits_nat]
  refine ⟨?_, h2⟩
  rw [h1, flatMap_single]

theorem outb_fits {Z : ℕ} (hx : x < 2 ^ L) {m : Mem} (hA : HeapAt m a (bitsOf L x)) (hZ4 : 4 ≤ 2 ^ Z)
    (h1 : m.buf.length + (2 + W * 9) < 2 ^ Z) (h2 : m.heap.length + (2 + W * 9) < 2 ^ Z) :
    outbP.Fits Z [(a : ℤ), (L : ℤ), (W : ℤ)] m := by
  rw [outbP_eq]
  refine loopOut_fits (env := [(a : ℤ), (L : ℤ), (W : ℤ)]) (body := outbBody) (K := W) (Wo := 7)
    (Q := fun h => HeapAt ⟨[], h⟩ a (bitsOf L x)) (F := fun t => [((x.testBit t).toNat : ℤ)]) (c := .var 2)
    (by simp) (hmono_heapAt _ _) (fun t _ m' hq => by simpa using outbBody_run (W := W) hx hq)
    (fun t _ m' hq hb hh => ?_) (m := m) hA (by omega) (by omega)
  have hl : a + L ≤ m'.heap.length := by have := hq.1; simpa using this
  have hc : 0 ≤ ((x.testBit t).toNat : ℤ) ∧ ((x.testBit t).toNat : ℤ) ≤ 1 := by
    cases x.testBit t <;> simp
  by_cases htL : t < L
  · have h1 : (t : ℤ) < (L : ℤ) := by exact_mod_cast htL
    have e1 : ((a : ℤ) + (t : ℤ)).toNat = a + t := by omega
    simp only [List.cons_append, List.nil_append, outbBody, LProg.Fits, ev_var, Op.app,
      List.getD_cons_succ, List.getD_cons_zero, h1, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true, e1]
    (repeat' apply And.intro) <;> omega
  · have h1 : ¬ (t : ℤ) < (L : ℤ) := by exact_mod_cast htL
    simp only [List.cons_append, List.nil_append, outbBody, LProg.Fits, ev_var, Op.app,
      List.getD_cons_succ, List.getD_cons_zero, h1, ↓reduceIte, ne_eq, not_true_eq_false]
    (repeat' apply And.intro) <;> omega

end Outb

end W5aa

end LP

end IBC

end LinearQuerySynthesis

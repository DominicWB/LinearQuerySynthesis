import LinearQuerySynthesis.Consistency.SubcubicWriter.W5n.G5Leaf

set_option autoImplicit false

/-!
Every value a leaf module computes is below `2^Z` under explicit bounds on the heap length and on the
values it reads.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace SampleTwin

open IBC IBC.LP TW5

theorem natAbs_cast_lt {v Z : ℕ} (h : v < 2 ^ Z) : ((v : ℤ)).natAbs < 2 ^ Z := by simpa using h

theorem stepP_fits (Z d : ℕ) (a : Atom) (env : List ℤ) (hd : env.length = d) (ha : a.WS d) (H : List ℤ)
    (x : ℤ) (b : List ℤ) (h1 : H.length + 2 < 2 ^ Z) (h2 : (x * a.ev env).natAbs < 2 ^ Z) :
    (stepP d a).Fits Z env ⟨b, H ++ [x]⟩ := by
  subst hd
  have hev : ∀ news : List ℤ, a.ev (env ++ news) = a.ev env := fun news => atom_ev_append rfl ha news
  simp only [stepP, av, al, LProg.Fits, Op.app, List.append_assoc, hev, ev_var, ev_lit, getD_len,
    getD_len_add, List.cons_append, List.nil_append, List.getD_cons_zero, List.getD_cons_succ, top_snoc]
  refine ⟨?_, ?_, h2, ?_⟩
  · simp only [List.length_append, List.length_singleton]; omega
  · simp only [List.length_append, List.length_singleton]; omega
  · simp only [List.length_append, List.length_singleton]; omega

/-- `k` power steps fit. -/
theorem iterF_pow (Z : ℕ) (f : ℕ → Mem → Mem) (F : ℕ → Mem → Prop) (c : ℤ) (b : List ℤ)
    (hf : ∀ i (L : List ℤ) (x : ℤ), f i ⟨b, L ++ [x]⟩ = ⟨b, L ++ [x] ++ [x * c]⟩)
    (hF : ∀ i (L : List ℤ) (x : ℤ), L.length + 2 < 2 ^ Z → (x * c).natAbs < 2 ^ Z → F i ⟨b, L ++ [x]⟩) :
    ∀ (k i : ℕ) (L : List ℤ) (x : ℤ), L.length + k + 1 < 2 ^ Z → (∀ j ≤ k, (x * c ^ j).natAbs < 2 ^ Z) →
      iterF f F i k ⟨b, L ++ [x]⟩
  | 0, _, _, _, _, _ => trivial
  | k + 1, i, L, x, hl, hv => by
    refine ⟨hF i L x (by omega) (by simpa using hv 1 (by omega)), ?_⟩
    rw [hf]
    exact iterF_pow Z f F c b hf hF k (i + 1) (L ++ [x]) (x * c) (by simp; omega)
      (fun j hj => by rw [mul_assoc, ← pow_succ']; exact hv (j + 1) (by omega))

theorem powP_fits (Z A C : ℕ) (H b : List ℤ) (h1 : H.length + C + 2 < 2 ^ Z) (h2 : ∀ j ≤ C, A ^ j < 2 ^ Z) :
    powP.Fits Z [(A : ℤ), (C : ℤ)] ⟨b, H⟩ := by
  simp only [powP, LProg.Fits, LProg.run, ev_var, ev_lit, av, al, List.getD_cons_succ, List.getD_cons_zero,
    Int.toNat_natCast]
  refine ⟨by omega, ?_⟩
  exact iterF_pow Z _ _ (A : ℤ) b
    (fun i L x => by rw [stepP_run 3 (Atom.var 0) _ (by simp) (by simp [Atom.WS])]; rfl)
    (fun i L x hl hx => stepP_fits Z 3 (Atom.var 0) _ (by simp) (by simp [Atom.WS]) L x b hl
      (by simp only [ev_var, List.cons_append, List.nil_append, List.getD_cons_zero]; exact hx))
    C 0 H 1 (by omega) (fun j hj => by simpa using natAbs_cast_lt (h2 j hj))

end SampleTwin

end RandomSubcubic

end LinearQuerySynthesis

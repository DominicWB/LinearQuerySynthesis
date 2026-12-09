import LinearQuerySynthesis.Consistency.SubcubicWriter.W5z.DivProg

set_option autoImplicit false

/-!
`PT` twins of `halvP`, `shP`, `ldP`, `cyP`, `kP`: every intermediate value is at most `2m + 2`, an
environment value, or a heap address, so the fit widths are `1`, `2` or `(2m + 2).size`.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace FrontTwin

namespace DivZ

open IBC IBC.LP IBC.LP.TW5 IBC.LP.TW5.ZK SLC

theorem natAbs_le_env {Z : ℕ} {L : List ℤ} (hE : EnvB Z L) {y x : ℕ} (hx : (x : ℤ) ∈ L) (hy : y ≤ x) :
    ((y : ℕ) : ℤ).natAbs < 2 ^ Z := by
  have := hE _ hx; simp only [Int.natAbs_natCast] at this ⊢; omega

theorem one_lt_pow {Z B : ℕ} (hB : 1 ≤ B) (hZ : B ≤ Z) : 1 < 2 ^ Z := by
  exact Nat.one_lt_two_pow (by omega)

theorem flatMap_single (n : ℕ) (f : ℕ → ℤ) : (List.range n).flatMap (fun t => [f t]) = (List.range n).map f := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.flatMap_append, List.map_append, ih]; rfl

/-! ## Halving -/

section Halv

variable {Q : Mem → Prop}

theorem halvBody_pt (hS : StableM Q) (x n t h : ℕ) :
    PT halvBody ([(x : ℤ), (n : ℤ)] ++ [(t : ℤ)] ++ [((h + 1 : ℕ) : ℤ)] ++ [(h : ℤ)] ++
      [((x / 2 ^ t : ℕ) : ℤ)]) Q [((x / 2 ^ t % 2 : ℕ) : ℤ)] (1 + (2 + (1 + 2))) 1 := by
  unfold halvBody
  refine pt_bind .mod (.var 5) (.lit 2) (by simp [Atom.WS]) (by simp [Atom.WS])
    (x := ((x / 2 ^ t % 2 : ℕ) : ℤ)) (by simp [Atom.ev, Op.app]) ?_
    (fun Z m hB _ _ _ _ => by
      have := one_lt_pow (le_refl 1) hB
      have : x / 2 ^ t % 2 < 2 := Nat.mod_lt _ (by norm_num)
      simp only [Int.natAbs_natCast]; omega)
  refine pt_mono (pt_eq (pt_seq hS (pt_out1 (.var 6) (by simp [Atom.WS]))
    (pt_bind .div (.var 5) (.lit 2) (by simp [Atom.WS]) (by simp [Atom.WS])
      (x := ((x / 2 ^ t / 2 : ℕ) : ℤ)) (by simp [Atom.ev, Op.app])
      (pt_push1 (.var 7) (by simp [Atom.WS]))
      (fun Z m _ hE _ _ _ => natAbs_le_env hE (x := x) (by simp)
        ((Nat.div_le_self _ _).trans (Nat.div_le_self _ _))))) (by simp [Atom.ev])) le_rfl (by simp [Atom.lmax])

theorem halvBody_he (hS : StableM Q) (x n t h : ℕ) :
    HE halvBody ([(x : ℤ), (n : ℤ)] ++ [(t : ℤ)] ++ [((h + 1 : ℕ) : ℤ)] ++ [(h : ℤ)] ++
      [((x / 2 ^ t : ℕ) : ℤ)]) Q [((x / 2 ^ (t + 1) : ℕ) : ℤ)] := by
  unfold halvBody
  refine he_bind .mod (.var 5) (.lit 2) (x := ((x / 2 ^ t % 2 : ℕ) : ℤ)) (by simp [Atom.ev, Op.app]) ?_
  refine he_eq (he_seq hS (he_noPush rfl) (he_bind .div (.var 5) (.lit 2)
    (x := ((x / 2 ^ t / 2 : ℕ) : ℤ)) (by simp [Atom.ev, Op.app]) (he_push (.var 7)))) ?_
  simp [Atom.ev, pow_succ, Nat.div_div_eq_div_mul]

theorem halv_pt (hS : StableM Q) (x n : ℕ) :
    PT halvP [(x : ℤ), (n : ℤ)] Q (encL ((List.range n).map fun t => x / 2 ^ t % 2)) (12 * n + 4) 1 := by
  unfold halvP
  have hl := pt_stLoop (L := [(x : ℤ), (n : ℤ)]) hS (.var 1) (by simp [Atom.WS]) rfl (C := n)
    (by simp [Atom.ev]) (by simp [halvBody, LProg.WS, Atom.WS]) (fun t => ((x / 2 ^ t : ℕ) : ℤ))
    (fun t => [((x / 2 ^ t % 2 : ℕ) : ℤ)]) _ _ (fun t _ h => halvBody_pt hS x n t h)
    (fun t _ h => halvBody_he hS x n t h)
  refine pt_mono (pt_eq (pt_seq' (pt_push1 (Q := Q) (.var 0) (by simp [Atom.WS])) hl
    (fun m hm => ⟨hm, hS m _ _ hm, ?_⟩)) ?_) ?_ (by simp [Atom.lmax])
  · simpa [LProg.run, Atom.ev] using topIs_push m m.buf (x : ℤ)
  · rw [List.nil_append, flatMap_single]; simp [encL]
  · omega

end Halv

/-! ## Shifted bits -/

section Sh

variable {Q : Mem → Prop}

theorem sh_pt (hS : StableM Q) (x s W : ℕ) (hs : s ≤ W) :
    PT shP [(x : ℤ), (s : ℤ), (W : ℤ)] Q (encL (shB x s W)) (12 * W + 8) 1 := by
  unfold shP
  have h0 := pt_loop (L := [(x : ℤ), (s : ℤ), (W : ℤ)]) (Q := Q) (.var 1) (by simp [Atom.WS]) rfl (C := s)
    (by simp [Atom.ev]) hS (body := .out (.lit 0)) (by simp [LProg.WS, Atom.WS]) (fun _ => [0])
    (fun _ => 2) 0 (fun i _ => pt_out1 (.lit 0) (by simp [Atom.WS]))
  have h1 : PT (.bind .sub (.var 2) (.var 1) (halvP.call 2 4 [.var 0, .var 3])) [(x : ℤ), (s : ℤ), (W : ℤ)] Q
      (encL ((List.range (W - s)).map fun t => x / 2 ^ t % 2)) (1 + (12 * (W - s) + 4)) (max 1 0) := by
    refine pt_bind .sub (.var 2) (.var 1) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := ((W - s : ℕ) : ℤ))
      (by simp [Atom.ev, Op.app]; omega) ?_
      (fun Z m _ hE _ _ _ => natAbs_le_env hE (x := W) (by simp) (Nat.sub_le _ _))
    exact pt_callP (L := [(x : ℤ), (s : ℤ), (W : ℤ)] ++ [((W - s : ℕ) : ℤ)]) (halv_pt hS x (W - s))
      [.var 0, .var 3] rfl (by simp [Atom.WS])
      (by simp [argVals, Atom.ev]) (fun _ h => h)
  refine pt_mono (pt_eq (pt_seq hS h0 h1) ?_) ?_ (by simp)
  · rw [flatMap_single, shB]; simp [encL]
  · simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
    omega

end Sh

end DivZ

end FrontTwin

end RandomSubcubic

end LinearQuerySynthesis

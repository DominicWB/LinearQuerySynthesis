import LinearQuerySynthesis.Consistency.SubcubicWriter.W5n.G5Sem

set_option autoImplicit false

/-! Their runs, works and fits, on their own parameter lists. -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace SampleTwin

open IBC IBC.LP TW5

theorem getD_snoc_of_eq {l : List ℤ} {x : ℤ} {n : ℕ} (h : n = l.length) : (l ++ [x]).getD n 0 = x := by
  subst h; exact getD_snoc_eq l x

theorem getD_snoc_of_lt {l : List ℤ} {x : ℤ} {n : ℕ} (h : n < l.length) :
    (l ++ [x]).getD n 0 = l.getD n 0 := getD_append_lt h

theorem getD_len_add (env l : List ℤ) (k : ℕ) : (env ++ l).getD (env.length + k) 0 = l.getD k 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), ← List.getD_eq_getElem?_getD]
  congr 1; omega

theorem getD_len (env l : List ℤ) : (env ++ l).getD env.length 0 = l.getD 0 0 := by
  simpa using getD_len_add env l 0

theorem ev_var (env : List ℤ) (i : ℕ) : Atom.ev env (Atom.var i) = env.getD i 0 := rfl

theorem ev_lit (env : List ℤ) (k : ℤ) : Atom.ev env (Atom.lit k) = k := rfl

/-- The top of a heap that ends with `x`. -/
theorem top_snoc (H : List ℤ) (x : ℤ) :
    (H ++ [x]).getD (((H ++ [x]).length : ℤ) - 1).toNat 0 = x := by
  rw [show (((H ++ [x]).length : ℤ) - 1).toNat = H.length by
    simp only [List.length_append, List.length_cons, List.length_nil]; omega]
  exact getD_snoc_eq H x

/-- The two top cells of a heap that ends with `i, V`. -/
theorem top2_fst (H : List ℤ) (i V : ℤ) :
    (H ++ [i, V]).getD (((H ++ [i, V]).length : ℤ) - 2).toNat 0 = i := by
  rw [show (((H ++ [i, V]).length : ℤ) - 2).toNat = H.length by
    simp only [List.length_append, List.length_cons, List.length_nil]; omega]
  simp

theorem top2_snd (H : List ℤ) (i V : ℤ) :
    (H ++ [i, V]).getD (((H ++ [i, V]).length : ℤ) - 1).toNat 0 = V := by
  rw [show (((H ++ [i, V]).length : ℤ) - 1).toNat = H.length + 1 by
    simp only [List.length_append, List.length_cons, List.length_nil]; omega]
  simp

/-! ### One power step and `powP` -/

theorem stepP_run (d : ℕ) (a : Atom) (env : List ℤ) (hd : env.length = d) (ha : a.WS d) (H : List ℤ)
    (x : ℤ) (b : List ℤ) :
    (stepP d a).run env ⟨b, H ++ [x]⟩ = ⟨b, H ++ [x] ++ [x * a.ev env]⟩ := by
  subst hd
  have hev : ∀ news : List ℤ, a.ev (env ++ news) = a.ev env := fun news => atom_ev_append rfl ha news
  simp only [stepP, av, al, LProg.run, Op.app, List.append_assoc, hev, ev_var, ev_lit, getD_len, getD_len_add,
    List.cons_append, List.nil_append, List.getD_cons_zero, List.getD_cons_succ, top_snoc]

theorem stepP_work (d : ℕ) (a : Atom) (env : List ℤ) (m : Mem) : (stepP d a).work env m = 7 := by
  simp only [stepP, LProg.work]

/-- `k` power steps from a heap ending with `x`. -/
theorem iterM_pow (f : ℕ → Mem → Mem) (c : ℤ) (b : List ℤ)
    (hf : ∀ i (L : List ℤ) (x : ℤ), f i ⟨b, L ++ [x]⟩ = ⟨b, L ++ [x] ++ [x * c]⟩) :
    ∀ (k i : ℕ) (L : List ℤ) (x : ℤ),
      iterM f i k ⟨b, L ++ [x]⟩ = ⟨b, L ++ (List.range (k + 1)).map fun j => x * c ^ j⟩
  | 0, i, L, x => by simp [iterM]
  | k + 1, i, L, x => by
    rw [iterM, hf, iterM_pow f c b hf k (i + 1) (L ++ [x]) (x * c), List.range_succ_eq_map (n := k + 1)]
    simp only [List.map_cons, List.map_map, List.append_assoc, List.cons_append, List.nil_append, pow_zero,
      mul_one, Function.comp_def, Nat.succ_eq_add_one]
    congr 3
    exact List.map_congr_left fun j _ => by ring

theorem iterW_const (f : ℕ → Mem → Mem) (g : ℕ → Mem → ℕ) (w : ℕ) (hg : ∀ i m, g i m = w) :
    ∀ (k i : ℕ) (m : Mem), iterW f g i k m = k * (w + 2)
  | 0, _, _ => by simp [iterW]
  | k + 1, i, m => by rw [iterW, hg, iterW_const f g w hg k]; ring

theorem powP_run (A C : ℕ) (H b : List ℤ) :
    powP.run [(A : ℤ), (C : ℤ)] ⟨b, H⟩ = ⟨b, H ++ (List.range (C + 1)).map fun k => ((A ^ k : ℕ) : ℤ)⟩ := by
  simp only [powP, LProg.run, ev_var, ev_lit, av, al]
  have := iterM_pow (fun i m' => (stepP 3 (Atom.var 0)).run ([(A : ℤ), (C : ℤ)] ++ [(i : ℤ)]) m') (A : ℤ) b
    (fun i L x => by rw [stepP_run 3 (Atom.var 0) _ (by simp) (by simp [Atom.WS])]; rfl) C 0 H 1
  simp only [List.getD_cons_succ, List.getD_cons_zero, Int.toNat_natCast]
  rw [this]
  simp

theorem powP_work (A C : ℕ) (m : Mem) : powP.work [(A : ℤ), (C : ℤ)] m = 4 + 9 * C := by
  simp only [powP, LProg.work, ev_var, av, al, List.getD_cons_succ, List.getD_cons_zero, Int.toNat_natCast]
  rw [iterW_const _ _ 7 (fun i m => stepP_work _ _ _ _)]
  ring

/-! ### Digit steps -/

theorem digStep_run (L r s i V : ℕ) (hs : s ≤ 1) (H b : List ℤ) :
    digStep.run [(L : ℤ), (r : ℤ), (s : ℤ)] ⟨b, H ++ [(i : ℤ), (V : ℤ)]⟩ =
      ⟨b, H ++ [(i : ℤ), (V : ℤ)] ++ [((i / L : ℕ) : ℤ), ((V * r + s * SampledCodes.slot (i % L) : ℕ) : ℤ)]⟩ := by
  simp only [digStep, av, al, LProg.run, Op.app, List.append_assoc, ev_var, ev_lit,
    List.cons_append, List.nil_append, List.getD_cons_zero, List.getD_cons_succ, top2_fst, top2_snd]
  simp only [Mem.mk.injEq, List.append_cancel_left_eq, List.cons.injEq, true_and, and_true]
  have hm : (i : ℤ) % (L : ℤ) = ((i % L : ℕ) : ℤ) := by norm_cast
  have hd : (i : ℤ) / (L : ℤ) = ((i / L : ℕ) : ℤ) := by norm_cast
  rw [hm, hd]
  refine ⟨rfl, ?_⟩
  generalize i % L = u
  unfold SampledCodes.slot
  generalize hP : (V : ℤ) * (r : ℤ) = P
  have hP' : ((V * r : ℕ) : ℤ) = P := by rw [← hP]; push_cast; ring
  interval_cases s <;> split_ifs <;> push_cast <;> omega

theorem digStep_work (env : List ℤ) (m : Mem) : digStep.work env m = 24 := by
  simp only [digStep, LProg.work]

theorem argVals_dig (g L r s c : ℤ) :
    argVals [g, L, r, s, c] [Atom.var 1, Atom.var 2, Atom.var 3] = [L, r, s] := rfl

/-- `k` digit steps. -/
theorem iterM_dig (L r s : ℕ) (hs : s ≤ 1) (b : List ℤ) (hL : 0 < L) :
    ∀ (k c i V : ℕ) (H : List ℤ), ∃ H' : List ℤ, H'.length = H.length + 2 * k ∧
      iterM (fun _ m' => digStep.run [(L : ℤ), (r : ℤ), (s : ℤ)] m') c k ⟨b, H ++ [(i : ℤ), (V : ℤ)]⟩ =
        ⟨b, H' ++ [((i / L ^ k : ℕ) : ℤ),
          ((hornerV L r (fun d => s * SampledCodes.slot d) k i V : ℕ) : ℤ)]⟩
  | 0, c, i, V, H => ⟨H, by simp, by simp [iterM, hornerV]⟩
  | k + 1, c, i, V, H => by
    obtain ⟨H', hl, he⟩ := iterM_dig L r s hs b hL k (c + 1) (i / L) (V * r + s * SampledCodes.slot (i % L))
      (H ++ [(i : ℤ), (V : ℤ)])
    refine ⟨H', by rw [hl]; simp; ring, ?_⟩
    rw [iterM, digStep_run L r s i V hs H b, he, Nat.div_div_eq_div_mul, ← pow_succ', hornerV]

theorem digLoop_run (g L r s i V : ℕ) (hs : s ≤ 1) (hL : 0 < L) (H b : List ℤ) :
    ∃ H' : List ℤ, H'.length = H.length + 2 * g ∧
      digLoop.run [(g : ℤ), (L : ℤ), (r : ℤ), (s : ℤ)] ⟨b, H ++ [(i : ℤ), (V : ℤ)]⟩ =
        ⟨b, H' ++ [((i / L ^ g : ℕ) : ℤ), ((hornerV L r (fun d => s * SampledCodes.slot d) g i V : ℕ) : ℤ)]⟩ := by
  obtain ⟨H', hl, he⟩ := iterM_dig L r s hs b hL g 0 i V H
  refine ⟨H', hl, ?_⟩
  simp only [digLoop, LProg.run, ev_var, av, List.getD_cons_zero, Int.toNat_natCast]
  have hf : (fun (c : ℕ) (m' : Mem) => (digStep.call 3 5 [Atom.var 1, Atom.var 2, Atom.var 3]).run
      ([(g : ℤ), (L : ℤ), (r : ℤ), (s : ℤ)] ++ [(c : ℤ)]) m') = fun _ m' => digStep.run [(L : ℤ), (r : ℤ), (s : ℤ)] m' := by
    funext c m'
    rw [run_call (by simp) (by simp) (by simp [Atom.WS])]
    simp [argVals, ev_var]
  rw [hf]; exact he

theorem digLoop_work (g L r s : ℕ) (m : Mem) : digLoop.work [(g : ℤ), (L : ℤ), (r : ℤ), (s : ℤ)] m = 2 + 26 * g := by
  simp only [digLoop, LProg.work, ev_var, av, List.getD_cons_zero, Int.toNat_natCast]
  rw [iterW_const _ _ 24 (fun c m' => by
    rw [work_call (by simp) (by simp) (by simp [Atom.WS])]; exact digStep_work _ _)]
  ring

/-! ### Bit steps -/

theorem bitStep_run (v : ℕ) (H b : List ℤ) :
    bitStep.run [] ⟨b, H ++ [(v : ℤ)]⟩ = ⟨b ++ [((v % 2 : ℕ) : ℤ)], H ++ [(v : ℤ)] ++ [((v / 2 : ℕ) : ℤ)]⟩ := by
  simp only [bitStep, av, al, LProg.run, Op.app, List.append_assoc, ev_var, ev_lit,
    List.cons_append, List.nil_append, List.getD_cons_zero, List.getD_cons_succ, top_snoc]
  simp only [Mem.mk.injEq, List.append_cancel_left_eq, List.cons.injEq, true_and, and_true]
  constructor <;> norm_cast

theorem bitStep_work (env : List ℤ) (m : Mem) : bitStep.work env m = 10 := by
  simp only [bitStep, LProg.work]

theorem iterM_bit : ∀ (k c v : ℕ) (H b : List ℤ), ∃ H' : List ℤ, H'.length = H.length + k ∧
    iterM (fun _ m' => bitStep.run [] m') c k ⟨b, H ++ [(v : ℤ)]⟩ =
      ⟨b ++ (List.range k).map (fun t => ((v / 2 ^ t % 2 : ℕ) : ℤ)), H' ++ [((v / 2 ^ k : ℕ) : ℤ)]⟩
  | 0, c, v, H, b => ⟨H, by simp, by simp [iterM]⟩
  | k + 1, c, v, H, b => by
    obtain ⟨H', hl, he⟩ := iterM_bit k (c + 1) (v / 2) (H ++ [(v : ℤ)]) (b ++ [((v % 2 : ℕ) : ℤ)])
    refine ⟨H', by rw [hl]; simp; ring, ?_⟩
    rw [iterM, bitStep_run v H b, he, Nat.div_div_eq_div_mul, ← pow_succ', List.range_succ_eq_map (n := k)]
    simp only [List.map_cons, List.map_map, List.append_assoc, List.singleton_append, pow_zero, Nat.div_one,
      Function.comp_def, Nat.succ_eq_add_one, Nat.div_div_eq_div_mul, ← pow_succ']

theorem bitLoop_run (K v : ℕ) (H b : List ℤ) : ∃ H' : List ℤ, H'.length = H.length + K ∧
    bitLoop.run [(K : ℤ)] ⟨b, H ++ [(v : ℤ)]⟩ =
      ⟨b ++ (List.range K).map (fun t => ((v / 2 ^ t % 2 : ℕ) : ℤ)), H' ++ [((v / 2 ^ K : ℕ) : ℤ)]⟩ := by
  obtain ⟨H', hl, he⟩ := iterM_bit K 0 v H b
  refine ⟨H', hl, ?_⟩
  simp only [bitLoop, LProg.run, ev_var, av, List.getD_cons_zero, Int.toNat_natCast]
  have hf : (fun (c : ℕ) (m' : Mem) => (bitStep.call 0 2 []).run ([(K : ℤ)] ++ [(c : ℤ)]) m') =
      fun _ m' => bitStep.run [] m' := by
    funext c m'
    rw [run_call (by simp) (by simp) (by simp)]
    rfl
  rw [hf]; exact he

theorem bitLoop_work (K : ℕ) (m : Mem) : bitLoop.work [(K : ℤ)] m = 2 + 12 * K := by
  simp only [bitLoop, LProg.work, ev_var, av, List.getD_cons_zero, Int.toNat_natCast]
  rw [iterW_const _ _ 10 (fun c m' => by rw [work_call (by simp) (by simp) (by simp)]; exact bitStep_work _ _)]
  ring

end SampleTwin

end RandomSubcubic

end LinearQuerySynthesis

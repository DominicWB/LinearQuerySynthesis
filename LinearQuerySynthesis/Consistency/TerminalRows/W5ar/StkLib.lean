import LinearQuerySynthesis.Consistency.TerminalPrep.TwinRC.Kit
import LinearQuerySynthesis.Consistency.TerminalRows.W5an.G3eLib
import LinearQuerySynthesis.Consistency.TerminalRows.W5ar.StkProg
set_option autoImplicit false

/-!
* `pw2_twin`: `pw2P` writes `2^0, …, 2^N` (work `4 + 9N`, fit width `N + 2`);
* `clog_twin`: `clogP` writes one mark per `i < N` with `2^i < x`, reading the powers on the heap;
  `marks_length`: there are `clog₂ x` marks when `clog₂ x ≤ N`;
* `length_encGtL`, `encWords_length`, `out_le_work`: lengths of outputs.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace TermTwin

namespace E3

open IBC IBC.LP TW5 ConnTwin TwinRC

/-! ### Lengths -/

export _root_.LinearQuerySynthesis.TwinRC (length_encGtL)

theorem encWords_length (n w : ℕ) (f : ℕ → List ℕ) (hf : ∀ i < n, (f i).length = w) :
    (encWords n f).length = n * w := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.RandomSubcubic.TermAsm.encWords_length, *]

/-- The output of a twin is at most its work. -/
theorem out_le_work {T : LProg} {k : ℕ} {pre : List ℤ → Mem → Prop} {v : List ℤ} {W B : List ℤ → ℕ}
    (h : IsTwin T k pre (fun _ _ => v) W B) (xs : List ℤ) (m : Mem) (hl : xs.length = k) (hp : pre xs m) :
    v.length ≤ W xs := by
  have h1 := run_len_work T xs m
  rw [h.run xs m hl hp, List.length_append] at h1
  have h2 := h.work xs m hl hp
  omega

/-! ### Powers of two -/

/-- The loop body of `pw2P`. -/
def pw2Body : LProg := .blen (.bind .sub (av 2) (al 1) (.bget (av 3) (.bind .mul (av 4) (al 2) (.out (av 5)))))

theorem pw2P_eq : pw2P = .seq (.out (al 1)) (.loop (av 0) pw2Body) := rfl

theorem pw2Body_run (a b : ℤ) (L : List ℤ) (x : ℤ) (H : List ℤ) :
    pw2Body.run ([a] ++ [b]) ⟨L ++ [x], H⟩ = ⟨L ++ [x] ++ [x * 2], H⟩ := by
  have e : (((L ++ [x]).length : ℤ) - 1).toNat = L.length := by simp
  simp only [pw2Body, LProg.run, Atom.ev, Op.app, List.cons_append, List.nil_append,
    List.getD_cons_succ, List.getD_cons_zero, e, getD_snoc_eq]

theorem pw2Body_work (env : List ℤ) (m : Mem) : pw2Body.work env m = 7 := by
  simp only [pw2Body, LProg.work]

theorem pw2Body_fits (Z : ℕ) (a b : ℤ) (L : List ℤ) (x : ℤ) (H : List ℤ) (h1 : L.length + 2 < 2 ^ Z)
    (h2 : (x * 2).natAbs < 2 ^ Z) : pw2Body.Fits Z ([a] ++ [b]) ⟨L ++ [x], H⟩ := by
  have e : (((L ++ [x]).length : ℤ) - 1).toNat = L.length := by simp
  simp only [pw2Body, LProg.Fits, Atom.ev, Op.app, List.cons_append, List.nil_append,
    List.getD_cons_succ, List.getD_cons_zero, e, getD_snoc_eq]
  refine ⟨?_, ?_, h2, ?_⟩
  · simp only [List.length_append, List.length_singleton]; omega
  · simp only [List.length_append, List.length_singleton]; omega
  · simp only [List.length_append, List.length_singleton]; omega

theorem pw2_iter (a : ℤ) (H : List ℤ) : ∀ (k i : ℕ) (L : List ℤ) (x : ℤ),
    iterM (fun i m' => pw2Body.run ([a] ++ [(i : ℤ)]) m') i k ⟨L ++ [x], H⟩ =
      ⟨L ++ (List.range (k + 1)).map fun j => x * 2 ^ j, H⟩
  | 0, i, L, x => by simp [iterM]
  | k + 1, i, L, x => by
    rw [iterM, pw2Body_run, pw2_iter a H k (i + 1) (L ++ [x]) (x * 2), List.range_succ_eq_map (n := k + 1)]
    simp only [List.map_cons, List.map_map, List.append_assoc, List.cons_append, List.nil_append, pow_zero,
      mul_one, Function.comp_def, Nat.succ_eq_add_one]
    congr 3
    exact List.map_congr_left fun j _ => by ring

theorem iterW_const' (f : ℕ → Mem → Mem) (g : ℕ → Mem → ℕ) (w : ℕ) (hg : ∀ i m, g i m = w) :
    ∀ (k i : ℕ) (m : Mem), iterW f g i k m = k * (w + 2)
  | 0, _, _ => by simp [iterW]
  | k + 1, i, m => by rw [iterW, hg, iterW_const' f g w hg k]; ring

theorem pw2_iterF (Z : ℕ) (a : ℤ) (H : List ℤ) : ∀ (k i : ℕ) (L : List ℤ) (x : ℤ),
    L.length + k + 1 < 2 ^ Z → (∀ j ≤ k, (x * 2 ^ j).natAbs < 2 ^ Z) →
    iterF (fun i m' => pw2Body.run ([a] ++ [(i : ℤ)]) m') (fun i m' => pw2Body.Fits Z ([a] ++ [(i : ℤ)]) m')
      i k ⟨L ++ [x], H⟩
  | 0, _, _, _, _, _ => trivial
  | k + 1, i, L, x, hl, hv => by
    refine ⟨pw2Body_fits Z a i L x H (by omega) (by simpa using hv 1 (by omega)), ?_⟩
    beta_reduce
    rw [pw2Body_run]
    exact pw2_iterF Z a H k (i + 1) (L ++ [x]) (x * 2) (by simp; omega)
      (fun j hj => by rw [mul_assoc, ← pow_succ']; exact hv (j + 1) (by omega))

theorem encL_pows (N : ℕ) :
    encL ((List.range (N + 1)).map (2 ^ ·)) = (List.range (N + 1)).map fun j => (1 : ℤ) * 2 ^ j := by
  simp only [encL, List.map_map]
  exact List.map_congr_left fun j _ => by simp

/-- **Powers of two**: `pw2P` on `[N]` writes `2^0, …, 2^N`. -/
theorem pw2_twin (N : ℕ) : IsTwin pw2P 1 (Pin [(N : ℤ)] (fun _ => True))
    (fun _ _ => encL ((List.range (N + 1)).map (2 ^ ·))) (fun _ => 4 + 9 * N) (fun _ => N + 2) := by
  refine TW5.ofFits (by simp [pw2P, LProg.WS, Atom.WS]) ?_ ?_ ?_ ?_
  · rintro xs m - ⟨rfl, -⟩
    rw [pw2P_eq]
    simp only [LProg.run, Atom.ev, List.getD_cons_zero, Int.toNat_natCast]
    rw [pw2_iter, encL_pows]
  · rintro xs m - ⟨rfl, -⟩
    rw [pw2P_eq]
    simp only [LProg.work, Atom.ev, List.getD_cons_zero, Int.toNat_natCast]
    rw [iterW_const' _ _ 7 (fun i m => pw2Body_work _ _)]
    omega
  · rintro Z xs m - ⟨rfl, -⟩ hB - - h1 -
    rw [pw2P_eq]
    simp only [LProg.Fits, LProg.run, Atom.ev, List.getD_cons_zero, Int.toNat_natCast]
    refine ⟨by omega, ?_⟩
    refine pw2_iterF Z _ _ N 0 m.buf 1 (by omega) (fun j hj => ?_)
    have : (2 : ℕ) ^ j < 2 ^ Z := Nat.pow_lt_pow_right (by norm_num) (by omega)
    simpa using this
  · intro xs
    simp [pw2P, LProg.lmax, Atom.lmax]

/-! ### Counting marks -/

theorem marks_length_min (x : ℕ) : ∀ N : ℕ,
    ((List.range N).flatMap fun i => if 2 ^ i < x then [(0 : ℤ)] else []).length = min N (Nat.clog 2 x)
  | 0 => by simp
  | N + 1 => by
    rw [List.range_succ, List.flatMap_append, List.length_append, marks_length_min x N, List.flatMap_singleton]
    have hc := Nat.lt_clog_iff_pow_lt (b := 2) (by norm_num) (x := x) (y := N)
    by_cases h : 2 ^ N < x
    · have := hc.2 h; simp only [h, ↓reduceIte, List.length_singleton]; omega
    · have : ¬ N < Nat.clog 2 x := fun h' => h (hc.1 h'); simp only [h, ↓reduceIte, List.length_nil]; omega

theorem marks_length (x N : ℕ) (hN : Nat.clog 2 x ≤ N) :
    ((List.range N).flatMap fun i => if 2 ^ i < x then [(0 : ℤ)] else []).length = Nat.clog 2 x := by
  rw [marks_length_min]; omega

theorem pows_getD (N i : ℕ) (hi : i < N + 1) : ((List.range (N + 1)).map (2 ^ ·)).getD i 0 = 2 ^ i := by
  rw [List.getD_eq_getElem _ _ (by simpa using hi)]
  simp

/-- **Marks**: `clogP` on `[N, aw, x]` with `2^0, …, 2^N` at `aw` writes one `0` per `i < N` with
`2^i < x`. -/
theorem clog_twin (N aw x : ℕ) {H : Mem → Prop} (hH : HM H)
    (hP : ∀ m, H m → HeapAt m aw (encL ((List.range (N + 1)).map (2 ^ ·)))) :
    IsTwin clogP 3 (Pin [(N : ℤ), (aw : ℤ), (x : ℤ)] H)
      (fun _ _ => (List.range N).flatMap fun i => if 2 ^ i < x then [(0 : ℤ)] else [])
      (fun _ => 2 + N * (7 + 2)) (fun _ => 1) := by
  have hb : ∀ i < N, IsTwin (.bind .add (av 1) (av 3) (.hget (av 4) (.bind .lt (av 5) (av 2)
      (.ite (av 6) (TW5.outs [al 0]) .skip)))) (3 + 1) (Pin ([(N : ℤ), (aw : ℤ), (x : ℤ)] ++ [(i : ℤ)]) H)
      (fun _ _ => if 2 ^ i < x then [(0 : ℤ)] else []) (fun _ => 7) (fun _ => 1) := by
    intro i hi
    have h4 := iteP (k := 7) (E := [(N : ℤ), (aw : ℤ), (x : ℤ)] ++ [(i : ℤ)] ++ [((aw + i : ℕ) : ℤ)] ++
      [((2 ^ i : ℕ) : ℤ)] ++ [((if 2 ^ i < x then 1 else 0 : ℕ) : ℤ)]) (H := H) (av 6) (by simp [Atom.WS])
      (fun _ => outsP [al 0] (by simp [Atom.WS])) (fun _ => TW5.skip _)
      (TW5.outs_ws _ (by simp [Atom.WS])) trivial
    have h3 := bindP .lt (av 5) (av 2) (by simp [Atom.WS]) (by simp [Atom.WS]) (by rfl)
      (s := ((if 2 ^ i < x then 1 else 0 : ℕ) : ℤ)) (by exact op_lt (2 ^ i) x)
      (fit_sz (H := H) (y := 1) (c := 0) (by split_ifs <;> omega)) h4
    have h2 := hgetP (av 4) (by simp [Atom.WS]) (by rfl) (s := ((2 ^ i : ℕ) : ℤ)) (fun m hm => by
      have h := hget_encL (hP m hm) (j := i) (by simp; omega)
      rw [pows_getD N i (by omega)] at h
      exact h) h3
    have h1 := bindP .add (av 1) (av 3) (by simp [Atom.WS]) (by simp [Atom.WS]) (by rfl)
      (s := ((aw + i : ℕ) : ℤ)) (by exact op_add aw i)
      (fit_addr (fun m hm => by have := (hP m hm).1; simp [encL] at this; omega)) h2
    refine weakC h1 (fun _ _ _ hp => hp) ?_ ?_ ?_
    · show (if ((if 2 ^ i < x then 1 else 0 : ℕ) : ℤ) ≠ 0 then [(0 : ℤ)] else []) = _
      by_cases h : 2 ^ i < x <;> simp [h]
    · simp
    · simp [TW5.argsLmax, Atom.lmax]
  exact loopP (E := [(N : ℤ), (aw : ℤ), (x : ℤ)]) (H := H) hH N (av 0) (by simp [Atom.WS]) rfl rfl
    (by simp [Atom.ev]) _ 7 1
    ⟨by simp [Atom.WS], by simp [Atom.WS], by simp [Atom.WS], by simp [Atom.WS], by simp [Atom.WS],
      by simp [Atom.WS], TW5.outs_ws _ (by simp [Atom.WS]), trivial⟩ hb

end E3

end TermTwin

end RandomSubcubic

end LinearQuerySynthesis

import LinearQuerySynthesis.Consistency.SubcubicWriter.W5o.Chain
import LinearQuerySynthesis.Consistency.TerminalRows.TwinLX.P_TW19Main
import LinearQuerySynthesis.Consistency.TerminalRows.TwinLX.P_TW9LE
import LinearQuerySynthesis.Consistency.TerminalRows.TwinLX.P_TW9Out

set_option autoImplicit false

/-! Supporting definitions and lemmas (`wcircLets_twin_clean`, `flatMap_range_mul`, `encPr_len`, `woPairB`, `woP`, `loopF'`, ...). -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace KernelTwin

open IBC IBC.LP SLC TwinRC GateTwin

/-! ## Word-circuit emission twin (`wcircLets_twin`) -/

theorem wcircLets_twin_clean : ∃ (T : LProg) (C : ℕ), ∀ (W n : ℕ) (es : List WExp) (aE : ℕ),
    IsTwin T 4 (fun xs m => xs = [(W : ℤ), (n : ℤ), (aE : ℤ),
          ((TwinLX.encLEs (es.map Refined.LX.LE.e)).length : ℤ)] ∧
        HeapAt m aE (TwinLX.encLEs (es.map Refined.LX.LE.e)) ∧ LetsOK es n ∧ 1 ≤ W)
      (fun _ _ => encGtL (wcirc W n (letsProg n es)))
      (fun _ => C * (n + (TwinLX.encLEs (es.map Refined.LX.LE.e)).length + 1) * (W + 1) ^ 2)
      (fun _ => C) := by
  obtain ⟨T, C, h⟩ := TwinLX.TW9.lcircLE_twin_of TwinLX.TW19.lletsProg_twin
  refine ⟨T, C, fun W n es aE => ?_⟩
  have h1 := h W n (es.map Refined.LX.LE.e) aE
  rw [lletsProg_map_e, lwcirc_map_w] at h1
  exact TW5.weaken h1 (fun _ _ _ hp => ⟨hp.1, hp.2.1, (lletsOK_map_e es n).2 hp.2.2.1, hp.2.2.2⟩)
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)

/-! ## Canonical output-wire emission twin (`woutLets_twin_clean`) -/

private theorem flatMap_range_mul {α : Type} (d : α) (word : α → List ℕ) {W : ℕ} (hW : 0 < W) :
    ∀ l : List α, (∀ x ∈ l, (word x).length = W) →
      (List.range (l.length * W)).map (fun j => (word (l.getD (j / W) d)).getD (j % W) 0) = l.flatMap word
  | [], _ => by simp
  | x :: l, h => by
    have hx := h x (by simp)
    rw [List.length_cons, show (l.length + 1) * W = W + l.length * W by ring, List.range_add,
      List.map_append, List.map_map, List.flatMap_cons]
    congr 1
    · rw [List.map_congr_left (g := fun j => (word x).getD j 0) (fun j hj => by
        rw [List.mem_range] at hj; rw [Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj]; rfl)]
      rw [← hx]; exact map_getD_self (word x)
    · rw [List.map_congr_left (g := fun j => (word (l.getD (j / W) d)).getD (j % W) 0) (fun j _ => by
        simp only [Function.comp_apply, Nat.add_div_left _ hW, Nat.add_mod_left]
        rfl)]
      exact flatMap_range_mul d word hW l (fun y hy => h y (by simp [hy]))

private theorem encPr_len (o : List (ℕ × ℕ)) : (encPr o).length = 2 * o.length := by
  induction o with
  | nil => rfl
  | cons p o ih => simp [encPr] at ih ⊢; omega

/-- Pair-emission loop body at depth 8 over `[W, n, aE, lenE, aU, lenU, lenO, j]`. -/
private def woPairB : LProg :=
  .bind .div (.var 7) (.var 0) <|
  .bind .mod (.var 7) (.var 0) <|
  .bind .add (.var 4) (.var 8) <|
  .hget (.var 10) <|
  TW5.outs [.var 11, .var 9]

/-- Canonical output-wire emission program at depth 6 over `[W, n, aE, lenE, aU, lenU]`. -/
private def woP (TL : LProg) : LProg :=
  .bind .mul (.var 5) (.var 0) <|
  matP 7 (shiftP (.loop (.var 6) woPairB) 7 1) <|
  TL.call 6 10 [.var 0, .var 1, .var 2, .var 3, .var 9, .var 6]

private theorem loopF' {k : ℕ} {pre : List ℤ → Mem → Prop} (hS : TW5.Stable pre) {body : LProg} (n : ℕ) (c : Atom)
    (hc : c.WS k) (hc0 : c.lmax = 0) (hn : ∀ xs m, xs.length = k → pre xs m → (c.ev xs).toNat = n)
    (f : ℕ → List ℤ) (wb bB : ℕ)
    (hb : IsTwin body (k + 1) (fun ys m => ∃ (xs : List ℤ) (i : ℕ), ys = xs ++ [(i : ℤ)] ∧ xs.length = k ∧
        i < n ∧ pre xs m)
      (fun ys _ => f (ys.getD k 0).toNat) (fun _ => wb) (fun _ => bB)) :
    IsTwin (.loop c body) k pre (fun _ _ => (List.range n).flatMap f) (fun _ => 2 + n * (wb + 2))
      (fun _ => bB) := by
  have h := TW5.loopS (B := fun _ => bB) c hc hc0 hS hb
    (fun xs m i hk hp hi => ⟨xs, i, rfl, hk, by rw [hn xs m hk hp] at hi; exact hi, hp⟩)
    (fun _ _ _ _ _ _ => le_refl _)
  refine TW5.weaken h (fun _ _ _ hp => hp) (fun xs m hk hp => ?_) (fun xs m hk hp => ?_)
    (fun _ _ _ _ => le_refl _)
  · subst hk; simp only [hn xs m rfl hp, getD_snoc_eq, Int.toNat_natCast]
  · simp [hn xs m hk hp]

theorem woutLets_twin_clean : ∃ (T : LProg) (C : ℕ), ∀ (W n : ℕ) (es : List WExp) (us : List ℕ) (aE aU : ℕ),
    IsTwin T 6 (fun xs m => xs = [(W : ℤ), (n : ℤ), (aE : ℤ),
          ((TwinLX.encLEs (es.map Refined.LX.LE.e)).length : ℤ), (aU : ℤ), (us.length : ℤ)] ∧
        HeapAt m aE (TwinLX.encLEs (es.map Refined.LX.LE.e)) ∧ HeapAt m aU (encL us) ∧
        LetsOK es n ∧ 1 ≤ W ∧ ∀ u ∈ us, u < n + es.length)
      (fun _ _ => encL (us.flatMap fun u => wout W n (letsProg n es) (letsReg n es u)))
      (fun _ => C * (n + (TwinLX.encLEs (es.map Refined.LX.LE.e)).length + us.length + 1) * (W + 1) ^ 3)
      (fun _ => (C * (n + (TwinLX.encLEs (es.map Refined.LX.LE.e)).length + us.length + 1) *
        (W + 1) ^ 3).size + C) := by
  obtain ⟨TL, CL, hL⟩ := TwinLX.TW9.lprogOut_twin_of TwinLX.TW19.lletsProg_twin TwinLX.TW19.lletsReg_twin
  refine ⟨woP TL, CL + 40, fun W n es us aE aU => ?_⟩
  set E := TwinLX.encLEs (es.map Refined.LX.LE.e) with hE
  set o : List (ℕ × ℕ) := (List.range (us.length * W)).map (fun j => (us.getD (j / W) 0, j % W)) with ho
  set Y := (n + E.length + us.length + 1) * (W + 1) ^ 3 with hY
  set BF := ((CL + 40) * (n + E.length + us.length + 1) * (W + 1) ^ 3).size + (CL + 40) with hBF
  set F : Prop := 1 ≤ W ∧ LetsOK es n ∧ ∀ u ∈ us, u < n + es.length with hF
  have hol : o.length = us.length * W := by simp [ho]
  have hCY : (CL + 40) * (n + E.length + us.length + 1) * (W + 1) ^ 3 = (CL + 40) * Y := by
    rw [hY, Nat.mul_assoc]
  have hW1_pow : 1 ≤ (W + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have ho_le_Y : us.length * W ≤ Y := by
    have h1 : us.length * W ≤ (n + E.length + us.length + 1) * (W + 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    have h2 : (n + E.length + us.length + 1) * (W + 1) ≤ (n + E.length + us.length + 1) * (W + 1) ^ 3 :=
      Nat.mul_le_mul_left _ (by
        rw [show (W + 1) ^ 3 = (W + 1) * (W + 1) ^ 2 by ring]
        exact Nat.le_mul_of_pos_right _ hW1_pow)
    exact le_trans h1 h2
  have hX_le_Y : (n + E.length + o.length + 1) * (W + 1) ^ 2 ≤ Y := by
    have h1 : n + E.length + o.length + 1 ≤ (n + E.length + us.length + 1) * (W + 1) := by
      rw [hol]
      have : n + E.length + 1 ≤ (n + E.length + 1) * (W + 1) := Nat.le_mul_of_pos_right _ (by omega)
      have : us.length * W ≤ us.length * (W + 1) := Nat.mul_le_mul_left _ (by omega)
      linarith
    calc (n + E.length + o.length + 1) * (W + 1) ^ 2
        ≤ ((n + E.length + us.length + 1) * (W + 1)) * (W + 1) ^ 2 := Nat.mul_le_mul_right _ h1
      _ = Y := by rw [hY]; ring
  have hBZ : ∀ Z, BF ≤ Z → us.length * W < 2 ^ Z := fun Z hZ => by
    have hlt : (CL + 40) * Y < 2 ^ Z := by
      rw [← hCY]
      exact lt_of_lt_of_le (Nat.lt_size_self _) (Nat.pow_le_pow_right (by norm_num) (by rw [hBF] at hZ; omega))
    have : Y ≤ (CL + 40) * Y := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hlpo : ∀ q, TwinLX.lpo W n (es.map Refined.LX.LE.e) q =
      (wout W n (letsProg n es) (letsReg n es q.1)).getD q.2 0 :=
    fun q => by simp only [TwinLX.lpo, lletsProg_map_e, lwout_map_w, lletsReg_map_e]
  have hleq : 1 ≤ W → o.map (TwinLX.lpo W n (es.map Refined.LX.LE.e)) =
      us.flatMap fun u => wout W n (letsProg n es) (letsReg n es u) := by
    intro hW
    rw [ho, List.map_map]
    rw [← flatMap_range_mul 0 (fun u => wout W n (letsProg n es) (letsReg n es u)) hW us
      (fun u _ => comp_snd_len _ _ _ _ (fun _ => by simp [inWords]) _)]
    refine List.map_congr_left (fun j _ => ?_)
    simp only [Function.comp_apply, hlpo]
  -- Pair emission loop at depth 7
  let env7 : List ℤ := [(W : ℤ), (n : ℤ), (aE : ℤ), (E.length : ℤ), (aU : ℤ), (us.length : ℤ),
    ((us.length * W : ℕ) : ℤ)]
  let f : ℕ → List ℤ := fun j => [((us.getD (j / W) 0 : ℕ) : ℤ), ((j % W : ℕ) : ℤ)]
  have hof : encPr o = (List.range (us.length * W)).flatMap f := by
    simp only [ho, encPr, List.flatMap_map, f]
  have hS : TW5.Stable (fun ys m => ys = env7 ∧ F ∧ HeapAt m aE E ∧ HeapAt m aU (encL us)) :=
    fun _ _ P env h => ⟨h.1, h.2.1, TW5.heapAt_run h.2.2.1 P env, TW5.heapAt_run h.2.2.2 P env⟩
  have hb : IsTwin woPairB 8 (fun ys m => ∃ (xs : List ℤ) (j : ℕ), ys = xs ++ [(j : ℤ)] ∧ xs.length = 7 ∧
      j < us.length * W ∧ (xs = env7 ∧ F ∧ HeapAt m aE E ∧ HeapAt m aU (encL us)))
      (fun ys _ => f (ys.getD 7 0).toNat) (fun _ => 9) (fun _ => BF) := by
    refine TW5.ofFits (by simp [woPairB, TW5.outs, LProg.WS, Atom.WS]) ?_ ?_ ?_
      (fun _ => by simp [woPairB, TW5.outs, LProg.lmax, Atom.lmax])
    all_goals
      first
      | (rintro ys m - ⟨xs, j, rfl, -, hj, rfl, hF', -, hU⟩)
      | (rintro Z ys m - ⟨xs, j, rfl, -, hj, rfl, hF', -, hU⟩ hB - hM h1 -)
    all_goals
      have hW1 : 0 < W := hF'.1
      have hi : j / W < us.length := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hj)
      have hh := TW5.heapAt_encL hU hi
      have hlt := TW5.heapAt_encL_lt hU hi
      have e1 : (j : ℤ) / (W : ℤ) = ((j / W : ℕ) : ℤ) := (Int.natCast_div j W).symm
      have e2 : (j : ℤ) % (W : ℤ) = ((j % W : ℕ) : ℤ) := (Int.natCast_mod j W).symm
    · simp only [woPairB, env7, LProg.run, Atom.ev, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ,
        List.getD_cons_zero, e1, e2, TW5.toNat_cast_add, hh, TW5.outs_run, List.map_cons, List.map_nil,
        Int.toNat_natCast, f]
    · simp [woPairB, LProg.work, TW5.outs_work]
    · have hZ := hBZ Z hB
      have hd : j / W ≤ j := Nat.div_le_self j W
      have hm : j % W ≤ j := Nat.mod_le j W
      simp only [woPairB, env7, LProg.Fits, Atom.ev, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ,
        List.getD_cons_zero, e1, e2, TW5.toNat_cast_add]
      refine ⟨by rw [Int.natAbs_natCast]; omega, by rw [Int.natAbs_natCast]; omega,
        by rw [← Nat.cast_add, Int.natAbs_natCast]; have := hM.2.2.2; omega, hlt,
        TW5.outs_fits _ _ _ (by simp; omega)⟩
  have hloop := loopF' hS (us.length * W) (.var 6) (by simp [Atom.WS]) rfl
    (by rintro xs m - ⟨rfl, -⟩; simp [env7, Atom.ev]) f 9 BF hb
  have hloop' : IsTwin (.loop (.var 6) woPairB) 7
      (fun ys m => ys = env7 ∧ F ∧ HeapAt m aE E ∧ HeapAt m aU (encL us))
      (fun _ _ => encPr o) (fun _ => 2 + us.length * W * 11) (fun _ => BF) :=
    TW5.weaken hloop (fun _ _ _ hp => hp) (fun _ _ _ _ => hof.symm) (fun _ _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
  -- Call TL at depth 10
  have hLex := isTwin_ex (ι := ℕ) 0 fun aO => hL W n (es.map Refined.LX.LE.e) o aE aO
  have hcallL : IsTwin (TL.call 6 10 [.var 0, .var 1, .var 2, .var 3, .var 9, .var 6]) 10
      (fun ys m => ∃ (endO aO : ℕ), ys = env7 ++ [((2 * o.length : ℕ) : ℤ), (endO : ℤ), (aO : ℤ)] ∧
        F ∧ HeapAt m aE E ∧ HeapAt m aO (encPr o))
      (fun _ _ => encL (o.map (TwinLX.lpo W n (es.map Refined.LX.LE.e))))
      (fun _ => CL * (n + E.length + o.length + 1) * (W + 1) ^ 2)
      (fun _ => max CL (TW5.argsLmax [.var 0, .var 1, .var 2, .var 3, .var 9, .var 6])) :=
    TW5.call hLex _ rfl (by simp [Atom.WS]) _ (by
      rintro ys m - ⟨endO, aO, rfl, hF', hE', hO⟩
      refine ⟨aO, ?_, hE', hO, (lletsOK_map_e es n).2 hF'.2.1, hF'.1, ?_⟩
      · simp [argVals, env7, Atom.ev, hE, hol]
      · intro q hq
        obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hq
        rw [List.mem_range] at hj
        have hW1 : 0 < W := hF'.1
        have hi : j / W < us.length := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hj)
        refine ⟨?_, Nat.mod_lt _ hW1⟩
        have := hF'.2.2 (us.getD (j / W) 0) (by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi)
        simpa using this)
  -- Materialize encPr o at depth 7
  have hmat := IsTwin.mat hloop' hcallL
    (by
      rintro ys m - ⟨rfl, hF', hE', hU⟩
      refine ⟨((LProg.loop (.var 6) woPairB).run env7 m).heap.length + 2 * o.length,
        ((LProg.loop (.var 6) woPairB).run env7 m).heap.length, ?_, hF',
        heapAt_mat hE' _ _ _, heapAt_end _ _ _⟩
      simp [matEnv, encPr_len])
    (fun _ => (2 + us.length * W * 11) + 7 * (2 * o.length) + CL * (n + E.length + o.length + 1) * (W + 1) ^ 2 + 10)
    (fun _ => BF)
    (fun _ _ _ _ => by simp [encPr_len])
    (fun _ _ _ _ => ⟨le_rfl, max_le (by rw [hBF]; omega) (by simp [TW5.argsLmax, Atom.lmax])⟩)
  -- Bind lenO = us.length * W at depth 6
  have hbind := TW5.bind (k := 6) .mul (.var 5) (.var 0) (by simp [Atom.WS]) (by simp [Atom.WS]) hmat
    (pre := fun xs m => xs = [(W : ℤ), (n : ℤ), (aE : ℤ), (E.length : ℤ), (aU : ℤ), (us.length : ℤ)] ∧
      HeapAt m aE E ∧ HeapAt m aU (encL us) ∧ LetsOK es n ∧ 1 ≤ W ∧ ∀ u ∈ us, u < n + es.length)
    (W := fun _ => (CL + 40) * (n + E.length + us.length + 1) * (W + 1) ^ 3)
    (B := fun _ => BF)
    (by
      rintro xs m - ⟨rfl, hE', hU, hok, hW, hus⟩
      exact ⟨by simp [env7, Atom.ev, Op.app], ⟨hW, hok, hus⟩, hE', hU⟩)
    (fun _ _ _ _ => rfl)
    (fun _ _ _ _ => by
      rw [hCY, hol]
      have h1 : CL * (n + E.length + us.length * W + 1) * (W + 1) ^ 2 ≤ CL * Y := by
        rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (by rwa [hol] at hX_le_Y)
      have hY1 : 1 ≤ Y := by rw [hY]; exact Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
      nlinarith [ho_le_Y, h1, hY1])
    (fun _ _ _ _ => le_rfl)
    (by
      rintro Z xs m - ⟨rfl, -⟩ hB - - - -
      have := hBZ Z hB
      simp only [Atom.ev, Op.app, List.getD_cons_succ, List.getD_cons_zero]
      rw [← Nat.cast_mul, Int.natAbs_natCast]; exact this)
  exact TW5.weaken hbind (fun _ _ _ hp => hp)
    (fun _ _ _ hp => by rw [hleq hp.2.2.2.2.1])
    (fun _ _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)

end KernelTwin

end RandomSubcubic

end LinearQuerySynthesis

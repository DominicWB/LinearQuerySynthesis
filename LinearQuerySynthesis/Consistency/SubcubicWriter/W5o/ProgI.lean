import LinearQuerySynthesis.Consistency.SubcubicWriter.W5o.ProgH

set_option autoImplicit false

/-!
* `outPart k r` at depth `19`: the output-line branch (paired with `formPart k r` from `ProgH`).
* `emitP k r` at depth `8` over `[h, aT, aC, lev, x, oa, ob, base]`: emits `emitT q h (lev, x, oa, ob, base)`.
* `dS_term`: every terminal descent state `dS k r h x b h` (`x < count k r h`) satisfies the preconditions
  of `emit_twin`.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace KernelTwin

open IBC IBC.LP Bilinear BilinearEmit

/-! ## Pure facts about `outBase` and terminal descent states -/

theorem outBase_add_cells (k r : ℕ) : ∀ (H base : ℕ), outBase k r H base + cells k H = base + count k r H
  | 0, base => by simp [outBase, cells, count]
  | H + 1, base => by simp only [outBase, count]; ring

theorem outBase_childBase (k r H base t : ℕ) :
    outBase k r H (childBase k r H base t) = base + 2 * r * cells k H + (count k r H - cells k H) + t * count k r H := by
  have h1 := outBase_add_cells k r H (childBase k r H base t)
  have h2 := cells_le_count (k := k) (r := r) H
  change outBase k r H (childBase k r H base t) + cells k H =
    base + 2 * r * cells k H + t * count k r H + count k r H at h1
  omega

theorem dstep_lt {k r h : ℕ} (lev xx oa ob base : ℕ) (_hlev : lev ≤ h) (hx : xx < count k r (h - lev)) :
    (dstep (k := k) (r := r) h (lev, xx, oa, ob, base)).2.1 <
      count k r (h - (dstep (k := k) (r := r) h (lev, xx, oa, ob, base)).1) := by
  simp only [dstep]
  split_ifs with hc
  · set H := h - lev - 1
    have hH : h - (lev + 1) = H := by omega
    rw [hH]
    have hpos : 0 < count k r H := by
      rcases Nat.eq_zero_or_pos (count k r H) with h0 | h0
      · rw [h0] at hc; simp at hc; omega
      · exact h0
    exact Nat.mod_lt _ hpos
  · exact hx

theorem dS_lt (k r h x b : ℕ) (hb : cells k h ≤ b) (hx : x < count k r h) :
    ∀ j, (dS k r h x b j).2.1 < count k r (h - (dS k r h x b j).1)
  | 0 => by simpa [dS] using hx
  | j + 1 => by
    have ih := dS_lt k r h x b hb hx j
    have hi := (dS_inv k r h x b hb j).1
    rw [dS, Function.iterate_succ_apply', ← dS]
    generalize dS k r h x b j = st at ih hi ⊢
    obtain ⟨lev, xx, oa, ob, base⟩ := st
    exact dstep_lt lev xx oa ob base hi ih

theorem dstep_stopped_or_inc (k r h : ℕ) (st : ℕ × ℕ × ℕ × ℕ × ℕ) :
    (dstep (k := k) (r := r) h st).1 = st.1 + 1 ∨
      (dstep (k := k) (r := r) h st = st ∧
        (h ≤ st.1 ∨ st.2.1 < 2 * r * cells k (h - st.1 - 1) ∨
          2 * r * cells k (h - st.1 - 1) + r * count k r (h - st.1 - 1) ≤ st.2.1)) := by
  obtain ⟨lev, xx, oa, ob, base⟩ := st
  simp only [dstep]
  split_ifs with hc
  · left; rfl
  · right; refine ⟨rfl, ?_⟩
    by_cases h1 : h ≤ lev
    · left; exact h1
    · by_cases h2 : xx < 2 * r * cells k (h - lev - 1)
      · right; left; exact h2
      · right; right; omega

theorem dS_term_aux (k r h x b : ℕ) : ∀ j,
    (dS k r h x b j).1 = j ∨
      (h ≤ (dS k r h x b j).1 ∨
        (dS k r h x b j).2.1 < 2 * r * cells k (h - (dS k r h x b j).1 - 1) ∨
        2 * r * cells k (h - (dS k r h x b j).1 - 1) + r * count k r (h - (dS k r h x b j).1 - 1) ≤
          (dS k r h x b j).2.1)
  | 0 => Or.inl rfl
  | j + 1 => by
    have ih := dS_term_aux k r h x b j
    rw [dS, Function.iterate_succ_apply', ← dS]
    rcases ih with hj | hterm
    · rcases dstep_stopped_or_inc k r h (dS k r h x b j) with hinc | ⟨hfix, ht⟩
      · left; omega
      · right; rw [hfix]; exact ht
    · have hfix : dstep (k := k) (r := r) h (dS k r h x b j) = dS k r h x b j := by
        simp only [dstep]
        split_ifs with hc
        · exfalso; rcases hterm with h1 | h2 | h3 <;> omega
        · rfl
      right; rw [hfix]; exact hterm

/-- **Every terminal descent state** `dS k r h x b h` (`x < count k r h`) is bounded and non-recursive. -/
theorem dS_term (k r h x b : ℕ) (hb : cells k h ≤ b) (hx : x < count k r h) :
    let st := dS k r h x b h
    st.1 ≤ h ∧ st.2.2.2.2 + st.2.1 ≤ b + x ∧ st.2.2.1 ≤ b + x ∧ st.2.2.2.1 ≤ b + x ∧
      st.2.1 < count k r (h - st.1) ∧
      (h ≤ st.1 ∨ st.2.1 < 2 * r * cells k (h - st.1 - 1) ∨
        2 * r * cells k (h - st.1 - 1) + r * count k r (h - st.1 - 1) ≤ st.2.1) := by
  have h1 := dS_inv2 k r h x b hb h
  have h2 := dS_lt k r h x b hb hx h
  have h3 := dS_term_aux k r h x b h
  refine ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, h2, ?_⟩
  rcases h3 with heq | ht
  · left; omega
  · exact ht

/-! ## The output-line branch at depth 19 -/

/-- Stage 2 of the output branch at depth 10 over `[aC, base, P, cnt, c, F, i, u, j, v]`. -/
def outPart2 (k r : ℕ) : LProg :=
  chain [(.mul, .var 7, .var 2), (.add, .var 10, .var 9), (.add, .var 1, .var 5), (.sub, .var 3, .var 4),
    (.add, .var 12, .var 13), (.add, .var 14, .var 11), (.mul, .var 6, .lit k), (.add, .var 16, .var 8),
    (.mul, .var 17, .lit r), (.add, .lit ((2 * (r * (k * k)) : ℕ) : ℤ), .var 18), (.add, .var 0, .var 19)] <|
  (outT r).call 4 21 [.lit r, .var 15, .var 3, .var 20]

/-- The output-line branch at depth 19 over `env19 ++ [0]`. -/
def outPart (k r : ℕ) : LProg :=
  chain [(.mul, .lit r, .var 15), (.add, .var 17, .var 19), (.sub, .var 4, .var 20), (.mul, .lit k, .var 13),
    (.div, .var 21, .var 22), (.mod, .var 21, .var 22), (.div, .var 23, .var 13), (.mod, .var 23, .var 13),
    (.div, .var 24, .var 13), (.mod, .var 24, .var 13)] <|
  (outPart2 k r).call 10 29 [.var 2, .var 7, .var 13, .var 15, .var 16, .var 17, .var 25, .var 26, .var 27, .var 28]

/-- Fit width for the output branch and `emitP`. -/
def emitB (k r Y h : ℕ) : ℕ :=
  (Y + (k * k + k + 2) * (cells k h + 1) * (k + 1) + 2 * count k r h + 2 * cells k h +
    3 * (r * (k * k)) + 2 * h + 10).size + litMax k + litMax r + 3 * (r * (k * k)) + k * k + 2 * r + 10

set_option maxHeartbeats 1000000 in
theorem outPart2_twin {k r : ℕ} (q : Scheme k r) (hk : 0 < k) (hr : 0 < r)
    (aC base H i u j v Y h : ℕ) (hHh : H < h) (hi : i < k) (hj : j < k)
    (hu : u < k ^ H) (hv : v < k ^ H) (hbase : base + 2 * r * cells k H + r * count k r H ≤ Y) :
    IsTwin (outPart2 k r) 10
      (fun xs m => xs = [(aC : ℤ), (base : ℤ), ((k ^ H : ℕ) : ℤ), ((count k r H : ℕ) : ℤ),
          ((cells k H : ℕ) : ℤ), ((2 * r * cells k H : ℕ) : ℤ), (i : ℤ), (u : ℤ), (j : ℤ), (v : ℤ)] ∧
        HeapAt m aC (coefTab q))
      (fun _ _ => dotEnc r (fun t => qO q i j t)
          (fun t => outBase k r H (childBase k r H base t) + u * k ^ H + v) ++ endEnc)
      (fun _ => 11 + (2 + r * (24 + 2) + 2 * (outTail r).length))
      (fun _ => emitB k r Y h) := by
  set P := k ^ H with hP
  set cnt := count k r H with hcnt
  set c := cells k H with hc
  set F := 2 * r * c with hF
  have hcP : c = P * P := rfl
  have hc_le : c ≤ cnt := cells_le_count H
  have hcnt_le : cnt ≤ count k r h := count_le hr (by omega)
  have hc_le_h : c ≤ cells k h := by
    have : P ≤ k ^ h := Nat.pow_le_pow_right hk (by omega)
    exact Nat.mul_le_mul this this
  have huv : u * P + v < c := by
    have : u * P + P ≤ P * P := by
      calc u * P + P = (u + 1) * P := by ring
        _ ≤ P * P := Nat.mul_le_mul_right P hu
    rw [hcP]; omega
  set A0 := base + F + (cnt - c) + (u * P + v) with hA0
  set cbo := 2 * (r * (k * k)) + (i * k + j) * r with hcbo
  have hcbo_le : cbo + r ≤ (coefTab q).length := by
    rw [coefTab_length, hcbo]
    have h1 : i * k + j + 1 ≤ k * k := by
      have : i * k + k ≤ k * k := by
        calc i * k + k = (i + 1) * k := by ring
          _ ≤ k * k := Nat.mul_le_mul_right k hi
      omega
    have h2 : (i * k + j) * r + r = (i * k + j + 1) * r := by ring
    have h3 : (i * k + j + 1) * r ≤ k * k * r := Nat.mul_le_mul_right r h1
    nlinarith
  have hX : A0 + r * cnt ≤ Y + cnt := by rw [hA0]; omega
  have hOT := outT_twin (coefTab q) r A0 cnt aC cbo (Y + cnt) hcbo_le hX
  set ops : List (IBC.Op × Atom × Atom) :=
    [(.mul, .var 7, .var 2), (.add, .var 10, .var 9), (.add, .var 1, .var 5), (.sub, .var 3, .var 4),
     (.add, .var 12, .var 13), (.add, .var 14, .var 11), (.mul, .var 6, .lit k), (.add, .var 16, .var 8),
     (.mul, .var 17, .lit r), (.add, .lit ((2 * (r * (k * k)) : ℕ) : ℤ), .var 18), (.add, .var 0, .var 19)] with hops
  have hlen : ops.length = 11 := by rw [hops]; rfl
  have hsub : (cnt : ℤ) - (c : ℤ) = ((cnt - c : ℕ) : ℤ) := by omega
  let xs0 : List ℤ := [(aC : ℤ), (base : ℤ), (P : ℤ), (cnt : ℤ), (c : ℤ), (F : ℤ), (i : ℤ), (u : ℤ), (j : ℤ), (v : ℤ)]
  have e_uP : (u : ℤ) * (P : ℤ) = ((u * P : ℕ) : ℤ) := by push_cast; ring
  have e_uPv : ((u * P : ℕ) : ℤ) + (v : ℤ) = ((u * P + v : ℕ) : ℤ) := by push_cast; ring
  have e_bF : (base : ℤ) + (F : ℤ) = ((base + F : ℕ) : ℤ) := by push_cast; ring
  have e_bFc : ((base + F : ℕ) : ℤ) + ((cnt - c : ℕ) : ℤ) = ((base + F + (cnt - c) : ℕ) : ℤ) := by push_cast; ring
  have e_A0 : ((base + F + (cnt - c) : ℕ) : ℤ) + ((u * P + v : ℕ) : ℤ) = (A0 : ℤ) := by rw [hA0]; push_cast; ring
  have e_ik : (i : ℤ) * (k : ℤ) = ((i * k : ℕ) : ℤ) := by push_cast; ring
  have e_ikj : ((i * k : ℕ) : ℤ) + (j : ℤ) = ((i * k + j : ℕ) : ℤ) := by push_cast; ring
  have e_ikjr : ((i * k + j : ℕ) : ℤ) * (r : ℤ) = (((i * k + j) * r : ℕ) : ℤ) := by push_cast; ring
  have e_cbo : ((2 * (r * (k * k)) : ℕ) : ℤ) + (((i * k + j) * r : ℕ) : ℤ) = (cbo : ℤ) := by rw [hcbo]; push_cast; ring
  have e_cb : (aC : ℤ) + (cbo : ℤ) = ((aC + cbo : ℕ) : ℤ) := by push_cast; ring
  have hargs : argVals (xs0 ++ chainVals ops xs0) [.lit r, .var 15, .var 3, .var 20] =
      [(r : ℤ), (A0 : ℤ), (cnt : ℤ), ((aC + cbo : ℕ) : ℤ)] := by
    simp only [argVals, chainVals, xs0, Atom.ev, Op.app, hops, List.cons_append, List.nil_append,
      List.getD_cons_succ, List.getD_cons_zero, List.map_cons, List.map_nil,
      e_uP, e_uPv, e_bF, hsub, e_bFc, e_A0, e_ik, e_ikj, e_ikjr, e_cbo, e_cb]
  have hC := TW5.callS (k := 10 + ops.length)
    (pre := fun ys m => ys = xs0 ++ chainVals ops xs0 ∧ HeapAt m aC (coefTab q)) hOT
    [.lit r, .var 15, .var 3, .var 20] rfl (by rw [hlen]; simp [Atom.WS])
    (by rintro ys m - ⟨rfl, hT⟩; rw [hargs]; exact ⟨rfl, hT⟩)
  have hch := chain_twin ops (k := 10)
    (pre := fun xs m => xs = xs0 ∧ HeapAt m aC (coefTab q)) (B := fun _ => emitB k r Y h)
    (by rw [hops]; simp [ChainWS, Atom.WS]) hC
    (by rintro xs m - ⟨rfl, hT⟩; exact ⟨rfl, hT⟩)
    (by
      rintro xs m - -
      simp only [max_le_iff, TW5.argsLmax, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Atom.lmax,
        Int.natAbs_natCast]
      refine ⟨?_, by unfold emitB; omega⟩
      unfold outTB emitB
      have := Nat.size_le_size (show Y + cnt ≤ Y + (k * k + k + 2) * (cells k h + 1) * (k + 1) +
        2 * count k r h + 2 * cells k h + 3 * (r * (k * k)) + 2 * h + 10 by omega)
      omega)
    (by
      rintro Z xs m - ⟨rfl, hT⟩ hBZ hM v' hv'
      have hcap : Y + (k * k + k + 2) * (cells k h + 1) * (k + 1) + 2 * count k r h + 2 * cells k h +
          3 * (r * (k * k)) + 2 * h + 10 < 2 ^ Z :=
        lt_of_lt_of_le (Nat.lt_size_self _) (Nat.pow_le_pow_right (by norm_num) (by unfold emitB at hBZ; omega))
      have hHl := hT.1; rw [coefTab_length] at hHl
      have hHZ := hM.2.2.2
      have hik : i * k ≤ k * k := Nat.mul_le_mul_right k hi.le
      have hikj : i * k + j < k * k := by
        have : i * k + k ≤ k * k := by
          calc i * k + k = (i + 1) * k := by ring
            _ ≤ k * k := Nat.mul_le_mul_right k hi
        omega
      have hikjr : (i * k + j) * r ≤ r * (k * k) := by
        calc (i * k + j) * r ≤ (k * k) * r := Nat.mul_le_mul_right r hikj.le
          _ = r * (k * k) := by ring
      have hkk : k * k ≤ 3 * (r * (k * k)) := by nlinarith
      simp only [chainVals, xs0, Atom.ev, Op.app, hops, List.cons_append, List.nil_append,
        List.getD_cons_succ, List.getD_cons_zero, List.mem_cons, List.not_mem_nil, or_false,
        e_uP, e_uPv, e_bF, hsub, e_bFc, e_A0, e_ik, e_ikj, e_ikjr, e_cbo, e_cb] at hv'
      rcases hv' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals rw [Int.natAbs_natCast]; omega)
  refine hch.mono (fun _ _ _ hp => hp) (fun _ _ _ _ => ?_) (fun _ => by rw [hlen]) (fun _ => le_refl _)
  congr 1
  refine dotEnc_congr r _ _ _ _ (fun t ht => ?_) (fun t _ => ?_)
  · rw [hcbo, show 2 * (r * (k * k)) + (i * k + j) * r + t = 2 * (r * (k * k)) + (i * (k * r) + (j * r + t)) by ring]
    exact coefTab_O q i j t hi hj ht
  · rw [outBase_childBase, hA0, hF, hcnt, hc, hP]; omega

set_option maxHeartbeats 1000000 in
theorem outPart_twin {k r : ℕ} (q : Scheme k r) (hk : 0 < k) (hr : 0 < r)
    (h aT aC lev x oa ob base Y : ℕ) (hlev : lev < h)
    (hx_lo : 2 * r * cells k (h - lev - 1) + r * count k r (h - lev - 1) ≤ x)
    (hx_hi : x < count k r (h - lev)) (hbase : base + x ≤ Y) :
    IsTwin (outPart k r) 19
      (fun xs m => xs = env19 k r h aT aC lev x oa ob base ++ [0] ∧ HeapAt m aC (coefTab q))
      (fun _ _ => outLineEnc q (h - lev - 1) base
        (x - 2 * r * cells k (h - lev - 1) - r * count k r (h - lev - 1)))
      (fun _ => 21 + (2 + r * (24 + 2) + 2 * (outTail r).length))
      (fun _ => emitB k r Y h) := by
  set H := h - lev - 1 with hH
  have hH1 : h - lev = H + 1 := by omega
  set P := k ^ H with hP
  set P1 := k * P with hP1
  set cnt := count k r H with hcnt
  set c := cells k H with hc
  set F := 2 * r * c with hF
  set y := x - (F + r * cnt) with hy
  set I := y / P1 with hI
  set J := y % P1 with hJ
  set i := I / P with hi_def
  set u := I % P with hu_def
  set j := J / P with hj_def
  set v := J % P with hv_def
  have hPpos : 0 < P := pow_pos hk H
  have hP1pos : 0 < P1 := Nat.mul_pos hk hPpos
  have hP1eq : P1 = k ^ (H + 1) := by rw [hP1, hP, pow_succ']
  have hx_lo' : F + r * cnt ≤ x := by rw [hF, hcnt, hc]; exact hx_lo
  have hy_lt : y < P1 * P1 := by
    rw [hH1, count] at hx_hi
    have hc1 : cells k (H + 1) = P1 * P1 := by rw [cells, hP1eq]
    rw [← hc, ← hcnt, ← hF, hc1] at hx_hi
    omega
  have hI_lt : I < P1 := by rw [hI, Nat.div_lt_iff_lt_mul hP1pos]; exact hy_lt
  have hJ_lt : J < P1 := Nat.mod_lt _ hP1pos
  have hi_lt : i < k := by rw [hi_def, Nat.div_lt_iff_lt_mul hPpos]; rw [hP1] at hI_lt; exact hI_lt
  have hj_lt : j < k := by rw [hj_def, Nat.div_lt_iff_lt_mul hPpos]; rw [hP1] at hJ_lt; exact hJ_lt
  have hu_lt : u < P := Nat.mod_lt _ hPpos
  have hv_lt : v < P := Nat.mod_lt _ hPpos
  have hOP2 := outPart2_twin q hk hr aC base H i u j v Y h (by omega) hi_lt hj_lt hu_lt hv_lt
    (by rw [← hc, ← hcnt, ← hF]; omega)
  set ops : List (IBC.Op × Atom × Atom) :=
    [(.mul, .lit r, .var 15), (.add, .var 17, .var 19), (.sub, .var 4, .var 20), (.mul, .lit k, .var 13),
     (.div, .var 21, .var 22), (.mod, .var 21, .var 22), (.div, .var 23, .var 13), (.mod, .var 23, .var 13),
     (.div, .var 24, .var 13), (.mod, .var 24, .var 13)] with hops
  have hlen : ops.length = 10 := by rw [hops]; rfl
  let xs0 := env19 k r h aT aC lev x oa ob base ++ [0]
  have hrcz : (r : ℤ) * (cnt : ℤ) = ((r * cnt : ℕ) : ℤ) := by push_cast; ring
  have hFrcz : (F : ℤ) + ((r * cnt : ℕ) : ℤ) = ((F + r * cnt : ℕ) : ℤ) := by push_cast; ring
  have hyz : (x : ℤ) - ((F + r * cnt : ℕ) : ℤ) = (y : ℤ) := by omega
  have hP1z : (k : ℤ) * (P : ℤ) = (P1 : ℤ) := by rw [hP1]; push_cast; ring
  have hIz : (y : ℤ) / (P1 : ℤ) = (I : ℤ) := by rw [hI]; push_cast; rfl
  have hJz : (y : ℤ) % (P1 : ℤ) = (J : ℤ) := by rw [hJ]; push_cast; rfl
  have hiz : (I : ℤ) / (P : ℤ) = (i : ℤ) := by rw [hi_def]; push_cast; rfl
  have huz : (I : ℤ) % (P : ℤ) = (u : ℤ) := by rw [hu_def]; push_cast; rfl
  have hjz : (J : ℤ) / (P : ℤ) = (j : ℤ) := by rw [hj_def]; push_cast; rfl
  have hvz : (J : ℤ) % (P : ℤ) = (v : ℤ) := by rw [hv_def]; push_cast; rfl
  have hargs : argVals (xs0 ++ chainVals ops xs0)
      [.var 2, .var 7, .var 13, .var 15, .var 16, .var 17, .var 25, .var 26, .var 27, .var 28] =
      [(aC : ℤ), (base : ℤ), (P : ℤ), (cnt : ℤ), (c : ℤ), (F : ℤ), (i : ℤ), (u : ℤ), (j : ℤ), (v : ℤ)] := by
    simp only [argVals, chainVals, xs0, env19, Atom.ev, Op.app, hops, List.cons_append, List.nil_append,
      List.getD_cons_succ, List.getD_cons_zero, List.map_cons, List.map_nil, ← hH, ← hP, ← hcnt, ← hc, ← hF,
      hrcz, hFrcz, hyz, hP1z, hIz, hJz, hiz, huz, hjz, hvz]
  have hC := TW5.callS (k := 19 + ops.length)
    (pre := fun ys m => ys = xs0 ++ chainVals ops xs0 ∧ HeapAt m aC (coefTab q)) hOP2
    [.var 2, .var 7, .var 13, .var 15, .var 16, .var 17, .var 25, .var 26, .var 27, .var 28]
    rfl (by rw [hlen]; simp [Atom.WS])
    (by rintro ys m - ⟨rfl, hT⟩; rw [hargs]; exact ⟨rfl, hT⟩)
  have hch := chain_twin ops (k := 19)
    (pre := fun xs m => xs = xs0 ∧ HeapAt m aC (coefTab q)) (B := fun _ => emitB k r Y h)
    (by rw [hops]; simp [ChainWS, Atom.WS]) hC
    (by rintro xs m - ⟨rfl, hT⟩; exact ⟨rfl, hT⟩)
    (by rintro xs m - -; simp [TW5.argsLmax, Atom.lmax])
    (by
      rintro Z xs m - ⟨rfl, -⟩ hBZ _ v' hv'
      have hcap : Y + (k * k + k + 2) * (cells k h + 1) * (k + 1) + 2 * count k r h + 2 * cells k h +
          3 * (r * (k * k)) + 2 * h + 10 < 2 ^ Z :=
        lt_of_lt_of_le (Nat.lt_size_self _) (Nat.pow_le_pow_right (by norm_num) (by unfold emitB at hBZ; omega))
      have hFrc_le : F + r * cnt ≤ count k r h := by
        have h1 : F + r * cnt ≤ count k r (H + 1) := by rw [hF, hcnt, hc]; simp only [count]; omega
        exact h1.trans (count_le hr (by omega))
      have hx_le : x ≤ Y := by omega
      have hP1_le : P1 ≤ cells k h := by
        have h1 : P1 ≤ k ^ h := by rw [hP1eq]; exact Nat.pow_le_pow_right hk (by omega)
        have h2 : 0 < k ^ h := pow_pos hk h
        exact le_trans h1 (Nat.le_mul_of_pos_right _ h2)
      have hk_le : k ≤ 3 * (r * (k * k)) := by nlinarith
      have hP_le : P ≤ cells k h := le_trans (Nat.le_mul_of_pos_left P hk) hP1_le
      have hI_le : I ≤ cells k h := le_trans hI_lt.le hP1_le
      have hJ_le : J ≤ cells k h := le_trans hJ_lt.le hP1_le
      simp only [chainVals, xs0, env19, Atom.ev, Op.app, hops, List.cons_append, List.nil_append,
        List.getD_cons_succ, List.getD_cons_zero, List.mem_cons, List.not_mem_nil, or_false,
        ← hH, ← hP, ← hcnt, ← hc, ← hF, hrcz, hFrcz, hyz, hP1z, hIz, hJz, hiz, huz, hjz, hvz] at hv'
      rcases hv' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals rw [Int.natAbs_natCast]; omega)
  refine hch.mono (fun _ _ _ hp => hp) (fun _ _ _ _ => ?_) (fun _ => by rw [hlen]; omega) (fun _ => le_refl _)
  have hy_eq : x - 2 * r * cells k H - r * count k r H = y := by rw [hy, hF, hcnt, hc]; omega
  rw [hy_eq]
  unfold outLineEnc
  dsimp only
  rw [← hP1eq, ← hI, ← hJ, ← hP, ← hi_def, ← hj_def, ← hu_def, ← hv_def]

theorem outPart_ws {k r : ℕ} (q : Scheme k r) (hk : 0 < k) (hr : 0 < r) : (outPart k r).WS 19 :=
  (outPart_twin q hk hr 1 0 0 0 (2 * r + r) 0 0 0 (3 * r) (by omega)
    (by simp [cells, count]) (by simp [cells, count]; nlinarith) (by omega)).ws

theorem formPart_ws {k r : ℕ} (q : Scheme k r) (hk : 0 < k) (hr : 0 < r) : (formPart k r).WS 19 :=
  (formPart_twin q hk hr 1 0 0 0 0 0 0 0 0 (by omega) (by simp [cells]; positivity) le_rfl le_rfl).ws

/-! ## Full `emitT` twin at depth 8 -/

/-- The work of one `emitP` call (constant depending only on `k, r`). -/
def emitW (k r : ℕ) : ℕ :=
  60 + k * k * (60 + 8 * k + 2) + 2 * (formTail k).length + r * (24 + 2) + 2 * (outTail r).length

/-- **The line emitter** at depth 8 over `[h, aT, aC, lev, x, oa, ob, base]`. -/
def emitP (k r : ℕ) : LProg :=
  .bind .lt (.var 3) (.var 0) <|
  .ite (.var 8)
    (.bind .sub (.var 0) (.var 3) <|
     .bind .sub (.var 9) (.lit 1) <|
     .bind .add (.var 10) (.var 10) <|
     .bind .add (.var 1) (.var 11) <|
     .hget (.var 12) <|
     .bind .add (.var 12) (.lit 1) <|
     .hget (.var 14) <|
     .bind .mul (.var 13) (.var 13) <|
     .bind .mul (.lit (2 * r)) (.var 16) <|
     .bind .lt (.var 4) (.var 17) <|
     .ite (.var 18) (formPart k r) (outPart k r))
    (TW5.outs [.lit 4, .var 5, .var 6, .lit 0, .lit 6, .lit (-1), .lit 0, .lit 0])

/-- **Emission of a terminal descent line.** -/
theorem emit_twin {k r : ℕ} (q : Scheme k r) (hk : 0 < k) (hr : 0 < r)
    (h aT aC lev x oa ob base Y : ℕ)
    (hlev : lev ≤ h) (hoa : oa ≤ Y) (hob : ob ≤ Y) (hbase : base + x ≤ Y)
    (hx_lt : x < count k r (h - lev))
    (hterm : h ≤ lev ∨ x < 2 * r * cells k (h - lev - 1) ∨
      2 * r * cells k (h - lev - 1) + r * count k r (h - lev - 1) ≤ x) :
    IsTwin (emitP k r) 8
      (fun xs m => xs = [(h : ℤ), (aT : ℤ), (aC : ℤ), (lev : ℤ), (x : ℤ), (oa : ℤ), (ob : ℤ), (base : ℤ)] ∧
        HeapAt m aT (pf (levPairs k r h)) ∧ HeapAt m aC (coefTab q))
      (fun _ _ => emitT q h (lev, x, oa, ob, base))
      (fun _ => emitW k r) (fun _ => emitB k r Y h) := by
  have hcapZ : ∀ Z, emitB k r Y h ≤ Z →
      Y + (k * k + k + 2) * (cells k h + 1) * (k + 1) + 2 * count k r h + 2 * cells k h +
        3 * (r * (k * k)) + 2 * h + 10 < 2 ^ Z := fun Z hZ =>
    lt_of_lt_of_le (Nat.lt_size_self _) (Nat.pow_le_pow_right (by norm_num) (by unfold emitB at hZ; omega))
  -- Else branch (depth 9): `h ≤ lev`, outputs `mulEnc oa ob`
  have hMul : IsTwin (TW5.outs [.lit 4, .var 5, .var 6, .lit 0, .lit 6, .lit (-1), .lit 0, .lit 0]) 9
      (fun xs _ => xs = [(h : ℤ), (aT : ℤ), (aC : ℤ), (lev : ℤ), (x : ℤ), (oa : ℤ), (ob : ℤ), (base : ℤ), 0])
      (fun _ _ => mulEnc oa ob) (fun _ => 16) (fun _ => emitB k r Y h) := by
    refine TW5.ofFits (by simp [TW5.outs, LProg.WS, Atom.WS]) ?_ ?_ ?_
      (fun _ => by simp [TW5.outs, LProg.lmax, Atom.lmax, emitB])
    · rintro xs m - rfl
      rw [TW5.outs_run]
      simp [Atom.ev, mulEnc]
    · rintro xs m - -; simp [TW5.outs_work]
    · rintro Z xs m - rfl _ _ _ h1 _; exact TW5.outs_fits _ _ _ (by simp; omega)
  -- Helper for `lev < h` inner branch (depth 9)
  have hThen : IsTwin
      (.bind .sub (.var 0) (.var 3) <| .bind .sub (.var 9) (.lit 1) <| .bind .add (.var 10) (.var 10) <|
       .bind .add (.var 1) (.var 11) <| .hget (.var 12) <| .bind .add (.var 12) (.lit 1) <|
       .hget (.var 14) <| .bind .mul (.var 13) (.var 13) <| .bind .mul (.lit (2 * r)) (.var 16) <|
       .bind .lt (.var 4) (.var 17) <| .ite (.var 18) (formPart k r) (outPart k r)) 9
      (fun xs m => lev < h ∧
        xs = [(h : ℤ), (aT : ℤ), (aC : ℤ), (lev : ℤ), (x : ℤ), (oa : ℤ), (ob : ℤ), (base : ℤ), 1] ∧
        HeapAt m aT (pf (levPairs k r h)) ∧ HeapAt m aC (coefTab q))
      (fun _ _ => if x < 2 * r * cells k (h - lev - 1) then formLineEnc q (h - lev - 1) oa ob x
        else outLineEnc q (h - lev - 1) base (x - 2 * r * cells k (h - lev - 1) - r * count k r (h - lev - 1)))
      (fun _ => emitW k r - 10) (fun _ => emitB k r Y h) := by
    by_cases hlt : lev < h
    · set H := h - lev - 1 with hH
      have hHle : H ≤ h := by omega
      have hcnt_le : count k r H ≤ count k r h := count_le hr hHle
      have hc_le : cells k H ≤ cells k h := by
        have : k ^ H ≤ k ^ h := Nat.pow_le_pow_right hk hHle
        exact Nat.mul_le_mul this this
      have hF_le : 2 * r * cells k H ≤ count k r h := by
        have h1 : 2 * r * cells k H ≤ count k r (H + 1) := by simp only [count]; omega
        exact h1.trans (count_le hr (by omega))
      -- Inner ite at depth 19
      have hite19 : IsTwin (.ite (.var 18) (formPart k r) (outPart k r)) 19
          (fun xs m => xs = env19 k r h aT aC lev x oa ob base ++
              [(if x < 2 * r * cells k H then (1 : ℤ) else 0)] ∧ HeapAt m aC (coefTab q))
          (fun _ _ => if x < 2 * r * cells k H then formLineEnc q H oa ob x
            else outLineEnc q H base (x - 2 * r * cells k H - r * count k r H))
          (fun _ => emitW k r - 30) (fun _ => emitB k r Y h) := by
        by_cases hxf : x < 2 * r * cells k H
        · have hFP := formPart_twin q hk hr h aT aC lev x oa ob base Y hlt hxf hoa hob
          have hdummy : IsTwin (outPart k r) 19 (fun _ _ => False) (fun _ _ => []) (fun _ => 0) (fun _ => 0) :=
            ⟨outPart_ws q hk hr, fun _ _ _ h => h.elim, fun _ _ _ h => h.elim, fun _ _ _ _ h => h.elim⟩
          refine TW5.ite (.var 18) (by simp [Atom.WS]) hFP hdummy ?_ ?_
          · rintro xs m - ⟨rfl, hC⟩ _
            refine ⟨⟨by simp [hxf], hC⟩, by simp [← hH, hxf], ?_, ?_⟩
            · unfold emitW; omega
            · unfold formPB emitB
              rw [← hH]
              have hx_cnt : x ≤ count k r h := le_trans hx_lt.le (count_le hr (by omega))
              have hprod : (k * k + k + 2) * (cells k H + 1) * (k + 1) ≤ (k * k + k + 2) * (cells k h + 1) * (k + 1) :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
              have hsz := Nat.size_le_size (show Y + (k * k + k + 2) * (cells k H + 1) * (k + 1) + x + 2 * cells k H +
                3 * (r * (k * k)) + 2 ≤ Y + (k * k + k + 2) * (cells k h + 1) * (k + 1) + 2 * count k r h +
                2 * cells k h + 3 * (r * (k * k)) + 2 * h + 10 by omega)
              have hrkk : r * k * k = r * (k * k) := by ring
              omega
          · rintro xs m - ⟨rfl, -⟩ hc0
            simp only [Atom.ev, env19, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero,
              hxf, ↓reduceIte] at hc0
            exact (one_ne_zero hc0).elim
        · have hxlo : 2 * r * cells k H + r * count k r H ≤ x := by
            rcases hterm with h1 | h2 | h3
            · omega
            · exact absurd h2 hxf
            · exact h3
          have hOP := outPart_twin q hk hr h aT aC lev x oa ob base Y hlt hxlo hx_lt hbase
          have hdummy : IsTwin (formPart k r) 19 (fun _ _ => False) (fun _ _ => []) (fun _ => 0) (fun _ => 0) :=
            ⟨formPart_ws q hk hr, fun _ _ _ h => h.elim, fun _ _ _ h => h.elim, fun _ _ _ _ h => h.elim⟩
          refine TW5.ite (.var 18) (by simp [Atom.WS]) hdummy hOP ?_ ?_
          · rintro xs m - ⟨rfl, -⟩ hc1
            simp only [Atom.ev, env19, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero,
              hxf, ↓reduceIte] at hc1
            exact (hc1 rfl).elim
          · rintro xs m - ⟨rfl, hC⟩ _
            refine ⟨⟨by simp [hxf], hC⟩, by simp [← hH, hxf], ?_, le_refl _⟩
            unfold emitW; omega
      -- Now peel back the 10 prefix steps from depth 9 to depth 19
      let e9 : List ℤ := [(h : ℤ), (aT : ℤ), (aC : ℤ), (lev : ℤ), (x : ℤ), (oa : ℤ), (ob : ℤ), (base : ℤ), 1]
      let e10 := e9 ++ [((h - lev : ℕ) : ℤ)]
      let e11 := e10 ++ [(H : ℤ)]
      let e12 := e11 ++ [((2 * H : ℕ) : ℤ)]
      let e13 := e12 ++ [((aT + 2 * H : ℕ) : ℤ)]
      let e14 := e13 ++ [((k ^ H : ℕ) : ℤ)]
      let e15 := e14 ++ [((aT + 2 * H + 1 : ℕ) : ℤ)]
      let e16 := e15 ++ [((count k r H : ℕ) : ℤ)]
      let e17 := e16 ++ [((cells k H : ℕ) : ℤ)]
      let e18 := e17 ++ [((2 * r * cells k H : ℕ) : ℤ)]
      have he18 : e18 = env19 k r h aT aC lev x oa ob base := by
        simp only [e18, e17, e16, e15, e14, e13, e12, e11, e10, e9, env19, hH]; rfl
      have h18 := TW5.bind (k := 18) .lt (.var 4) (.var 17) (by simp [Atom.WS]) (by simp [Atom.WS]) hite19
        (pre := fun xs m => xs = e18 ∧ HeapAt m aC (coefTab q))
        (W := fun _ => emitW k r - 28) (B := fun _ => emitB k r Y h)
        (by
          rintro xs m - ⟨rfl, hC⟩
          refine ⟨?_, hC⟩
          rw [he18]; simp only [env19, Atom.ev, Op.app, List.getD_cons_succ, List.getD_cons_zero, ← hH, Nat.cast_lt])
        (fun _ _ _ _ => rfl) (fun _ _ _ _ => by unfold emitW; omega) (fun _ _ _ _ => le_refl _)
        (by
          rintro Z xs m - ⟨rfl, -⟩ hB _ _ _ _
          have := hcapZ Z hB
          have h1Z : 1 < 2 ^ Z := by omega
          rw [he18]; simp only [env19, Atom.ev, Op.app, List.getD_cons_succ, List.getD_cons_zero]
          split_ifs <;> simp only [Int.natAbs_one, Int.natAbs_zero] <;> omega)
      have h17 := TW5.bind (k := 17) .mul (.lit (2 * r)) (.var 16) (by simp [Atom.WS]) (by simp [Atom.WS]) h18
        (pre := fun xs m => xs = e17 ∧ HeapAt m aC (coefTab q))
        (W := fun _ => emitW k r - 26) (B := fun _ => emitB k r Y h)
        (by
          rintro xs m - ⟨rfl, hC⟩
          refine ⟨?_, hC⟩
          simp only [e18, e17, e16, e15, e14, e13, e12, e11, e10, e9, Atom.ev, Op.app, List.cons_append,
            List.nil_append, List.getD_cons_succ, List.getD_cons_zero, List.cons.injEq, and_true, true_and]
          push_cast; ring)
        (fun _ _ _ _ => rfl) (fun _ _ _ _ => by unfold emitW; omega) (fun _ _ _ _ => le_refl _)
        (by
          rintro Z xs m - ⟨rfl, -⟩ hB _ _ _ _
          have := hcapZ Z hB
          simp only [e17, e16, e15, e14, e13, e12, e11, e10, e9, Atom.ev, Op.app, List.cons_append,
            List.nil_append, List.getD_cons_succ, List.getD_cons_zero]
          rw [show (2 * (r : ℤ)) * (cells k H : ℤ) = ((2 * r * cells k H : ℕ) : ℤ) by push_cast; ring,
            Int.natAbs_natCast]
          omega)
      have h16 := TW5.bind (k := 16) .mul (.var 13) (.var 13) (by simp [Atom.WS]) (by simp [Atom.WS]) h17
        (pre := fun xs m => xs = e16 ∧ HeapAt m aC (coefTab q))
        (W := fun _ => emitW k r - 24) (B := fun _ => emitB k r Y h)
        (by
          rintro xs m - ⟨rfl, hC⟩
          refine ⟨?_, hC⟩
          simp only [e17, e16, e15, e14, e13, e12, e11, e10, e9, Atom.ev, Op.app, List.cons_append,
            List.nil_append, List.getD_cons_succ, List.getD_cons_zero, cells, List.cons.injEq, and_true, true_and]
          push_cast; ring)
        (fun _ _ _ _ => rfl) (fun _ _ _ _ => by unfold emitW; omega) (fun _ _ _ _ => le_refl _)
        (by
          rintro Z xs m - ⟨rfl, -⟩ hB _ _ _ _
          have := hcapZ Z hB
          simp only [e16, e15, e14, e13, e12, e11, e10, e9, Atom.ev, Op.app, List.cons_append,
            List.nil_append, List.getD_cons_succ, List.getD_cons_zero]
          rw [show ((k ^ H : ℕ) : ℤ) * ((k ^ H : ℕ) : ℤ) = ((cells k H : ℕ) : ℤ) by push_cast [cells]; ring,
            Int.natAbs_natCast]
          omega)
      have hTl : ∀ m, HeapAt m aT (pf (levPairs k r h)) → aT + 2 * (h + 1) ≤ m.heap.length := fun m hT => by
        have := hT.1; simpa [pf_length, levPairs] using this
      have h15 := TW5.hget (k := 15) (.var 14) (by simp [Atom.WS]) h16
        (pre := fun xs m => xs = e15 ∧ HeapAt m aT (pf (levPairs k r h)) ∧ HeapAt m aC (coefTab q))
        (W := fun _ => emitW k r - 22) (B := fun _ => emitB k r Y h)
        (by
          rintro xs m - ⟨rfl, hT, hC⟩
          refine ⟨?_, hC⟩
          have hr2 := (lev_read hT hHle).2
          rw [← Nat.add_assoc] at hr2
          simp only [e16, e15, e14, e13, e12, e11, e10, e9, Atom.ev, List.cons_append, List.nil_append,
            List.getD_cons_succ, List.getD_cons_zero, Int.toNat_natCast, hr2])
        (fun _ _ _ _ => rfl) (fun _ _ _ _ => by unfold emitW; omega) (fun _ _ _ _ => le_refl _)
        (by
          rintro xs m - ⟨rfl, hT, -⟩
          have := hTl m hT
          simp only [e15, e14, e13, e12, e11, e10, e9, Atom.ev, List.cons_append, List.nil_append,
            List.getD_cons_succ, List.getD_cons_zero, Int.toNat_natCast]
          omega)
      have h14 := TW5.bind (k := 14) .add (.var 12) (.lit 1) (by simp [Atom.WS]) (by simp [Atom.WS]) h15
        (pre := fun xs m => xs = e14 ∧ HeapAt m aT (pf (levPairs k r h)) ∧ HeapAt m aC (coefTab q))
        (W := fun _ => emitW k r - 20) (B := fun _ => emitB k r Y h)
        (by
          rintro xs m - ⟨rfl, hT, hC⟩
          refine ⟨?_, hT, hC⟩
          simp only [e15, e14, e13, e12, e11, e10, e9, Atom.ev, Op.app, List.cons_append, List.nil_append,
            List.getD_cons_succ, List.getD_cons_zero, List.cons.injEq, and_true, true_and]
          push_cast; ring)
        (fun _ _ _ _ => rfl) (fun _ _ _ _ => by unfold emitW; omega) (fun _ _ _ _ => le_refl _)
        (by
          rintro Z xs m - ⟨rfl, hT, -⟩ _ _ hM _ _
          have := hTl m hT; have := hM.2.2.2
          simp only [e14, e13, e12, e11, e10, e9, Atom.ev, Op.app, List.cons_append, List.nil_append,
            List.getD_cons_succ, List.getD_cons_zero]
          omega)
      have h13 := TW5.hget (k := 13) (.var 12) (by simp [Atom.WS]) h14
        (pre := fun xs m => xs = e13 ∧ HeapAt m aT (pf (levPairs k r h)) ∧ HeapAt m aC (coefTab q))
        (W := fun _ => emitW k r - 18) (B := fun _ => emitB k r Y h)
        (by
          rintro xs m - ⟨rfl, hT, hC⟩
          refine ⟨?_, hT, hC⟩
          have hr1 := (lev_read hT hHle).1
          simp only [e14, e13, e12, e11, e10, e9, Atom.ev, List.cons_append, List.nil_append,
            List.getD_cons_succ, List.getD_cons_zero, Int.toNat_natCast, hr1])
        (fun _ _ _ _ => rfl) (fun _ _ _ _ => by unfold emitW; omega) (fun _ _ _ _ => le_refl _)
        (by
          rintro xs m - ⟨rfl, hT, -⟩
          have := hTl m hT
          simp only [e13, e12, e11, e10, e9, Atom.ev, List.cons_append, List.nil_append,
            List.getD_cons_succ, List.getD_cons_zero, Int.toNat_natCast]
          omega)
      have h12 := TW5.bind (k := 12) .add (.var 1) (.var 11) (by simp [Atom.WS]) (by simp [Atom.WS]) h13
        (pre := fun xs m => xs = e12 ∧ HeapAt m aT (pf (levPairs k r h)) ∧ HeapAt m aC (coefTab q))
        (W := fun _ => emitW k r - 16) (B := fun _ => emitB k r Y h)
        (by
          rintro xs m - ⟨rfl, hT, hC⟩
          refine ⟨?_, hT, hC⟩
          simp only [e13, e12, e11, e10, e9, Atom.ev, Op.app, List.cons_append, List.nil_append,
            List.getD_cons_succ, List.getD_cons_zero, List.cons.injEq, and_true, true_and]
          push_cast; ring)
        (fun _ _ _ _ => rfl) (fun _ _ _ _ => by unfold emitW; omega) (fun _ _ _ _ => le_refl _)
        (by
          rintro Z xs m - ⟨rfl, hT, -⟩ _ _ hM _ _
          have := hTl m hT; have := hM.2.2.2
          simp only [e12, e11, e10, e9, Atom.ev, Op.app, List.cons_append, List.nil_append,
            List.getD_cons_succ, List.getD_cons_zero]
          omega)
      have h11 := TW5.bind (k := 11) .add (.var 10) (.var 10) (by simp [Atom.WS]) (by simp [Atom.WS]) h12
        (pre := fun xs m => xs = e11 ∧ HeapAt m aT (pf (levPairs k r h)) ∧ HeapAt m aC (coefTab q))
        (W := fun _ => emitW k r - 14) (B := fun _ => emitB k r Y h)
        (by
          rintro xs m - ⟨rfl, hT, hC⟩
          refine ⟨?_, hT, hC⟩
          simp only [e12, e11, e10, e9, Atom.ev, Op.app, List.cons_append, List.nil_append,
            List.getD_cons_succ, List.getD_cons_zero, List.cons.injEq, and_true, true_and]
          push_cast; ring)
        (fun _ _ _ _ => rfl) (fun _ _ _ _ => by unfold emitW; omega) (fun _ _ _ _ => le_refl _)
        (by
          rintro Z xs m - ⟨rfl, -⟩ hB _ _ _ _
          have := hcapZ Z hB
          simp only [e11, e10, e9, Atom.ev, Op.app, List.cons_append, List.nil_append,
            List.getD_cons_succ, List.getD_cons_zero]
          omega)
      have h10 := TW5.bind (k := 10) .sub (.var 9) (.lit 1) (by simp [Atom.WS]) (by simp [Atom.WS]) h11
        (pre := fun xs m => xs = e10 ∧ HeapAt m aT (pf (levPairs k r h)) ∧ HeapAt m aC (coefTab q))
        (W := fun _ => emitW k r - 12) (B := fun _ => emitB k r Y h)
        (by
          rintro xs m - ⟨rfl, hT, hC⟩
          refine ⟨?_, hT, hC⟩
          simp only [e11, e10, e9, Atom.ev, Op.app, List.cons_append, List.nil_append,
            List.getD_cons_succ, List.getD_cons_zero, List.cons.injEq, and_true, true_and]
          omega)
        (fun _ _ _ _ => rfl) (fun _ _ _ _ => by unfold emitW; omega) (fun _ _ _ _ => le_refl _)
        (by
          rintro Z xs m - ⟨rfl, -⟩ hB _ _ _ _
          have := hcapZ Z hB
          simp only [e10, e9, Atom.ev, Op.app, List.cons_append, List.nil_append,
            List.getD_cons_succ, List.getD_cons_zero]
          rw [show ((h - lev : ℕ) : ℤ) - 1 = ((h - lev - 1 : ℕ) : ℤ) by omega, Int.natAbs_natCast]
          omega)
      have h9 := TW5.bind (k := 9) .sub (.var 0) (.var 3) (by simp [Atom.WS]) (by simp [Atom.WS]) h10
        (pre := fun xs m => lev < h ∧ xs = e9 ∧ HeapAt m aT (pf (levPairs k r h)) ∧ HeapAt m aC (coefTab q))
        (W := fun _ => emitW k r - 10) (B := fun _ => emitB k r Y h)
        (by
          rintro xs m - ⟨_, rfl, hT, hC⟩
          refine ⟨?_, hT, hC⟩
          simp only [e10, e9, Atom.ev, Op.app, List.cons_append, List.nil_append,
            List.getD_cons_succ, List.getD_cons_zero, List.cons.injEq, and_true, true_and]
          omega)
        (fun _ _ _ _ => rfl) (fun _ _ _ _ => by unfold emitW; omega) (fun _ _ _ _ => le_refl _)
        (by
          rintro Z xs m - ⟨_, rfl, -⟩ hB _ _ _ _
          have := hcapZ Z hB
          simp only [e9, Atom.ev, Op.app, List.getD_cons_succ, List.getD_cons_zero]
          rw [show (h : ℤ) - (lev : ℤ) = ((h - lev : ℕ) : ℤ) by omega, Int.natAbs_natCast]
          omega)
      exact h9
    · -- vacuous `lev < h` branch: only need WS!
      refine ⟨?_, fun _ _ _ hp => absurd hp.1 hlt, fun _ _ _ hp => absurd hp.1 hlt,
        fun _ _ _ _ hp => absurd hp.1 hlt⟩
      simp [LProg.WS, Atom.WS, formPart_ws q hk hr, outPart_ws q hk hr]
  -- Combine with outer ite at depth 9
  have hite9 := TW5.ite (.var 8) (by simp [Atom.WS]) hThen hMul
    (pre := fun xs m => xs = [(h : ℤ), (aT : ℤ), (aC : ℤ), (lev : ℤ), (x : ℤ), (oa : ℤ), (ob : ℤ), (base : ℤ),
        if lev < h then 1 else 0] ∧ HeapAt m aT (pf (levPairs k r h)) ∧ HeapAt m aC (coefTab q))
    (out := fun _ _ => emitT q h (lev, x, oa, ob, base))
    (W := fun _ => emitW k r - 2) (B := fun _ => emitB k r Y h)
    (by
      rintro xs m - ⟨rfl, hT, hC⟩ hc1
      have hlt : lev < h := by
        by_contra hge
        simp only [Atom.ev, List.getD_cons_succ, List.getD_cons_zero, hge, ↓reduceIte] at hc1
        exact hc1 rfl
      refine ⟨⟨hlt, by simp [hlt], hT, hC⟩, ?_, by unfold emitW; omega, le_refl _⟩
      simp [emitT, show ¬ h ≤ lev by omega])
    (by
      rintro xs m - ⟨rfl, -, -⟩ hc0
      have hge : h ≤ lev := by
        by_contra hlt
        have hlt' : lev < h := by omega
        simp only [Atom.ev, List.getD_cons_succ, List.getD_cons_zero, hlt', ↓reduceIte] at hc0
        exact one_ne_zero hc0
      refine ⟨by simp [show ¬ lev < h by omega], ?_, by unfold emitW; omega, le_refl _⟩
      simp [emitT, hge])
  -- Outer bind `lt lev h` at depth 8
  exact TW5.bind (k := 8) .lt (.var 3) (.var 0) (by simp [Atom.WS]) (by simp [Atom.WS]) hite9
    (pre := fun xs m => xs = [(h : ℤ), (aT : ℤ), (aC : ℤ), (lev : ℤ), (x : ℤ), (oa : ℤ), (ob : ℤ), (base : ℤ)] ∧
      HeapAt m aT (pf (levPairs k r h)) ∧ HeapAt m aC (coefTab q))
    (out := fun _ _ => emitT q h (lev, x, oa, ob, base))
    (W := fun _ => emitW k r) (B := fun _ => emitB k r Y h)
    (by
      rintro xs m - ⟨rfl, hT, hC⟩
      refine ⟨?_, hT, hC⟩
      simp [Atom.ev, Op.app])
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => by unfold emitW; omega) (fun _ _ _ _ => le_refl _)
    (by
      rintro Z xs m - ⟨rfl, -⟩ hB _ _ _ _
      have := hcapZ Z hB
      have h1Z : 1 < 2 ^ Z := by omega
      simp only [Atom.ev, Op.app, List.getD_cons_succ, List.getD_cons_zero]
      split_ifs <;> simp only [Int.natAbs_one, Int.natAbs_zero] <;> omega)

end KernelTwin

end RandomSubcubic

end LinearQuerySynthesis

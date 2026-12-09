import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ai.Width

set_option autoImplicit false

/-!
`owP TC`: the width (`widthP`, copied to the heap and read back), the let-program (`testP`, copied to the
heap), then `compLets_twin` program `TC`. `flP TO`: the same, then `[s]` copied to the heap,
`compLetsOut_twin` program `TO` (the result word, copied to the heap) and its top cell.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace ScreenTwin

open IBC IBC.LP SLC TwinRC GateTwin

/-! ### Tools over explicit parameter lists -/

/-- **Read a heap cell** whose value the memory condition fixes. -/
theorem hgetE {a : Atom} {body : LProg} {k : ℕ} {L : List ℤ} {Q : Mem → Prop} {v : ℤ}
    {out : List ℤ} {WB BB : ℕ} (ha : a.WS k)
    (hv : ∀ m, Q m → (a.ev L).toNat < m.heap.length ∧ m.heap.getD (a.ev L).toNat 0 = v)
    (hT : IsTwin body (k + 1) (PE (L ++ [v]) Q) (fun _ _ => out) (fun _ => WB) (fun _ => BB)) :
    IsTwin (.hget a body) k (PE L Q) (fun _ _ => out) (fun _ => 2 + WB) (fun _ => BB) :=
  TW5.hget a ha hT (by rintro xs m - ⟨rfl, hQ⟩; exact ⟨by rw [(hv m hQ).2], hQ⟩)
    (by rintro xs m - ⟨rfl, -⟩; rfl) (fun _ _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
    (by rintro xs m - ⟨rfl, hQ⟩; exact (hv m hQ).1)

/-- **Bind a value bounded by the heap length** (a heap address). -/
theorem bindM {o : Op} {a b : Atom} {body : LProg} {k : ℕ} {L : List ℤ} {Q : Mem → Prop} {v : ℕ}
    {out : List ℤ} {WB BB : ℕ} (ha : a.WS k) (hb : b.WS k) (hv : o.app (a.ev L) (b.ev L) = v)
    (hT : IsTwin body (k + 1) (PE (L ++ [(v : ℤ)]) Q) (fun _ _ => out) (fun _ => WB) (fun _ => BB))
    (hlt : ∀ m, Q m → v ≤ m.heap.length) :
    IsTwin (.bind o a b body) k (PE L Q) (fun _ _ => out) (fun _ => 1 + WB) (fun _ => BB) := by
  refine TW5.bind o a b ha hb hT ?_ (fun _ _ _ _ => rfl) (fun _ _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl) ?_
  · rintro xs m - ⟨rfl, hQ⟩; exact ⟨by rw [hv], hQ⟩
  · rintro Z xs m - ⟨rfl, hQ⟩ - - hM - -
    rw [hv, Int.natAbs_natCast]
    exact lt_of_le_of_lt (hlt m hQ) hM.2.2.2

/-- **A test decided by the parameters**: the taken branch. -/
theorem iteE_pos {p q : LProg} {k : ℕ} {L : List ℤ} {Q : Mem → Prop} (c : Atom) (hc : c.WS k)
    (h : c.ev L ≠ 0) {o : List ℤ} {W1 B1 : ℕ}
    (hp : IsTwin p k (PE L Q) (fun _ _ => o) (fun _ => W1) (fun _ => B1)) (hq : q.WS k) :
    IsTwin (.ite c p q) k (PE L Q) (fun _ _ => o) (fun _ => 1 + W1) (fun _ => B1) := by
  have hF : IsTwin q k (fun _ _ => False) (fun _ _ => o) (fun _ => W1) (fun _ => B1) :=
    { ws := hq, run := fun _ _ _ h => h.elim, work := fun _ _ _ h => h.elim,
      fits := fun _ _ _ _ h => h.elim }
  refine TW5.ite c hc hp hF ?_ ?_
  · rintro xs m - hP -; exact ⟨hP, rfl, le_rfl, le_rfl⟩
  · rintro xs m - ⟨rfl, -⟩ h0; exact absurd h0 h

theorem iteE_neg {p q : LProg} {k : ℕ} {L : List ℤ} {Q : Mem → Prop} (c : Atom) (hc : c.WS k)
    (h : c.ev L = 0) {o : List ℤ} {W2 B2 : ℕ} (hp : p.WS k)
    (hq : IsTwin q k (PE L Q) (fun _ _ => o) (fun _ => W2) (fun _ => B2)) :
    IsTwin (.ite c p q) k (PE L Q) (fun _ _ => o) (fun _ => 1 + W2) (fun _ => B2) := by
  have hF : IsTwin p k (fun _ _ => False) (fun _ _ => o) (fun _ => W2) (fun _ => B2) :=
    { ws := hp, run := fun _ _ _ h => h.elim, work := fun _ _ _ h => h.elim,
      fits := fun _ _ _ _ h => h.elim }
  refine TW5.ite c hc hF hq ?_ ?_
  · rintro xs m - ⟨rfl, -⟩ h0; exact absurd h h0
  · rintro xs m - hP -; exact ⟨hP, rfl, le_rfl, le_rfl⟩

/-! ### Facts about the trace test -/

theorem trace_vars' (s t : ℕ) (h : s ≤ t) : (WiredScreen.traceE s).VarsLt t := by
  induction s with
  | zero => trivial
  | succ s ih => exact ⟨ih (by omega), by show s < t; omega⟩

theorem letsOK_testE (s e u : ℕ) : LetsOK [WiredScreen.testE s e u] s :=
  BlkOK.letsOK fun f hf => by
    simp only [List.mem_singleton] at hf
    subst hf
    exact ⟨⟨trivial, trace_vars' s s le_rfl⟩, trivial⟩

theorem encLEs_testE_length (s e u : ℕ) :
    (TwinLX.encLEs ([WiredScreen.testE s e u].map Refined.LX.LE.e)).length = 4 * s + 24 := by
  rw [encLEs_testE, teList_length]

theorem width_ge (s e u v : ℕ) : 6 * u + e + v + 5 ≤ WiredScreen.width s e u v := by
  simp only [WiredScreen.width]; omega

/-! ### `onWires` -/

/--  The trace test wired to earlier words (params `s e u v base z₀ z₁ aR`; `TC`: `compLets` twin). -/
def owP (TC : LProg) : LProg :=
  matP 8 (shiftP (widthP.call 4 8 [.var 0, .var 1, .var 2, .var 3]) 8 1)
    (.hget (.var 10)
      (matP 12 (shiftP (testP.call 3 12 [.var 0, .var 1, .var 2]) 12 1)
        (TC.call 8 15 [.var 11, .var 0, .var 4, .var 5, .var 6, .var 14, .var 12, .var 7])))

/-- The memory condition of `onWires`. -/
abbrev owQ (s e u v z₀ z₁ : ℕ) (pins : ℕ → List ℕ) (aR : ℕ) : Mem → Prop :=
  fun m => HeapAt m aR (encL (srcTab s pins z₀ z₁)) ∧ ∀ i < s, (pins i).length = WiredScreen.width s e u v

theorem owQ_ms (s e u v z₀ z₁ : ℕ) (pins : ℕ → List ℕ) (aR : ℕ) : MS (owQ s e u v z₀ z₁ pins aR) :=
  MS_and MS_heapAt (MS_const _)

/-- The width, copied to the heap at `a`, is read back. -/
theorem read_one {m : Mem} {a : ℕ} {x : ℤ} (h : HeapAt m a [x]) : a < m.heap.length ∧ m.heap.getD a 0 = x := by
  have h1 := TW5.heapAt_lt h (j := 0) (by simp)
  have h2 := TW5.heapAt_read h (j := 0) (by simp)
  simp only [Nat.add_zero] at h1 h2
  exact ⟨h1, h2⟩

/-- **`onWires` with explicit work and width** for a given `compLets` twin. -/
theorem ow_core (TC : LProg) (CC : ℕ) (hC : ∀ (W n k z0 z1 : ℕ) (R : ℕ → List ℕ) (es : List WExp) (aE aR : ℕ),
      IsTwin TC 8 (fun xs m => xs = [(W : ℤ), (n : ℤ), (k : ℤ), (z0 : ℤ), (z1 : ℤ), (aE : ℤ),
            ((TwinLX.encLEs (es.map Refined.LX.LE.e)).length : ℤ), (aR : ℤ)] ∧
          HeapAt m aE (TwinLX.encLEs (es.map Refined.LX.LE.e)) ∧ HeapAt m aR (encL (srcTab n R z0 z1)) ∧
          LetsOK es n ∧ 1 ≤ W ∧ ∀ i < n, (R i).length = W)
        (fun _ _ => encGtL (SLC.comp W z0 z1 k R n (letsProg n es)).1)
        (fun _ => CC * (n + (TwinLX.encLEs (es.map Refined.LX.LE.e)).length + 1) * (W + 1) ^ 2)
        (fun _ => (k + CC * (n + (TwinLX.encLEs (es.map Refined.LX.LE.e)).length + 1) * (W + 1) ^ 2).size +
          CC))
    (s e u v base z₀ z₁ : ℕ) (pins : ℕ → List ℕ) (aR : ℕ) :
    IsTwin (owP TC) 8 (PE [(s : ℤ), (e : ℤ), (u : ℤ), (v : ℤ), (base : ℤ), (z₀ : ℤ), (z₁ : ℤ), (aR : ℤ)]
        (owQ s e u v z₀ z₁ pins aR))
      (fun _ _ => encGtL (WiredScreen.onWires s e u v base z₀ z₁ pins).1)
      (fun _ => 8 * (14 + 10 * s) + (2 + (8 * (69 + 18 * u + 9 * e + 10 * s) +
        CC * (s + (4 * s + 24) + 1) * (WiredScreen.width s e u v + 1) ^ 2 + 10)) + 10)
      (fun _ => max ((WiredScreen.width s e u v).size + 6) (max (6 * u + e + 64)
        ((base + CC * (s + (4 * s + 24) + 1) * (WiredScreen.width s e u v + 1) ^ 2).size + CC))) := by
  set W := WiredScreen.width s e u v with hWd
  set L : List ℤ := [(s : ℤ), (e : ℤ), (u : ℤ), (v : ℤ), (base : ℤ), (z₀ : ℤ), (z₁ : ℤ), (aR : ℤ)] with hL
  have hQ := owQ_ms s e u v z₀ z₁ pins aR
  have hW1 : 1 ≤ W := le_trans (by omega) (width_ge s e u v)
  have h1 := callE (k := 8) (L := L) (pre := PE L (owQ s e u v z₀ z₁ pins aR)) (Q' := fun _ => True)
    (width_prog s e u v) [.var 0, .var 1, .var 2, .var 3] rfl (by simp [Atom.WS]) (by simp [L, argVals, Atom.ev])
    (fun _ _ => trivial) (fun _ _ h => h.1) (by simp [TW5.argsLmax, Atom.lmax])
  have hb : ∀ a : ℕ, IsTwin (.hget (.var 10)
      (matP 12 (shiftP (testP.call 3 12 [.var 0, .var 1, .var 2]) 12 1)
        (TC.call 8 15 [.var 11, .var 0, .var 4, .var 5, .var 6, .var 14, .var 12, .var 7]))) (8 + 3)
      (PE (L ++ [(([(W : ℤ)] : List ℤ).length : ℤ), ((a + ([(W : ℤ)] : List ℤ).length : ℕ) : ℤ), (a : ℤ)])
        (fun m => owQ s e u v z₀ z₁ pins aR m ∧ HeapAt m a [(W : ℤ)]))
      (fun _ _ => encGtL (WiredScreen.onWires s e u v base z₀ z₁ pins).1)
      (fun _ => 2 + (8 * (69 + 18 * u + 9 * e + 10 * s) +
        CC * (s + (TwinLX.encLEs ([WiredScreen.testE s e u].map Refined.LX.LE.e)).length + 1) * (W + 1) ^ 2 +
          10))
      (fun _ => max (6 * u + e + 64)
        ((base + CC * (s + (TwinLX.encLEs ([WiredScreen.testE s e u].map Refined.LX.LE.e)).length + 1) *
          (W + 1) ^ 2).size + CC)) := by
    intro a
    set L11 := L ++ [(([(W : ℤ)] : List ℤ).length : ℤ), ((a + ([(W : ℤ)] : List ℤ).length : ℕ) : ℤ), (a : ℤ)]
    set Q11 : Mem → Prop := fun m => owQ s e u v z₀ z₁ pins aR m ∧ HeapAt m a [(W : ℤ)]
    have hQ11 : MS Q11 := MS_and hQ MS_heapAt
    have h2 := callE (k := 12) (L := L11 ++ [(W : ℤ)]) (pre := PE (L11 ++ [(W : ℤ)]) Q11)
      (Q' := fun _ => True) (testE_prog s e u) [.var 0, .var 1, .var 2] rfl (by simp [Atom.WS])
      (by simp [L11, L, argVals, Atom.ev]) (fun _ _ => trivial) (fun _ _ h => h.1)
      (by simp [TW5.argsLmax, Atom.lmax])
    refine hgetE (v := (W : ℤ)) (by simp [Atom.WS]) (fun m hm => ?_) (matE hQ11 (by simp [L11, L]) h2
      (fun a' => callE (k := 15) (hC W s base z₀ z₁ pins [WiredScreen.testE s e u] a' aR)
        [.var 11, .var 0, .var 4, .var 5, .var 6, .var 14, .var 12, .var 7] rfl (by simp [Atom.WS])
        (by simp [L11, L, argVals, Atom.ev]) (fun m hm => ⟨hm.2.2, hm.2.1.1.1, letsOK_testE s e u, hW1, hm.2.1.1.2⟩)
        (fun _ _ h => h.1) (by simp [TW5.argsLmax, Atom.lmax])))
    have e10 : ((Atom.var 10).ev L11).toNat = a := by simp [L11, L, Atom.ev]
    rw [e10]
    exact read_one hm.2
  exact (matE hQ (by simp [L]) h1 hb).mono (fun _ _ _ h => h) (fun _ _ _ _ => rfl)
    (fun _ => by rw [encLEs_testE_length]) (fun _ => by rw [encLEs_testE_length])

/-- Arithmetic for the target bounds: `x ≤ C (s + 1) X` pieces. -/
theorem ow_arith (s u e CC W : ℕ) (hW : 6 * u + e + 5 ≤ W) (j : ℕ) (hj : 1 ≤ j) :
    let X := (W + 1) ^ j
    W + 1 ≤ X ∧ 1 ≤ X ∧ X ≤ (s + 1) * X ∧ s + 1 ≤ (s + 1) * X ∧
      CC * (s + (4 * s + 24) + 1) * X ≤ 25 * (CC * ((s + 1) * X)) ∧
      CC * (s + (4 * s + 24) + 1 + 1) * X ≤ 26 * (CC * ((s + 1) * X)) := by
  intro X
  have h1 : W + 1 ≤ X := by
    show W + 1 ≤ (W + 1) ^ j
    calc W + 1 = (W + 1) ^ 1 := (pow_one _).symm
      _ ≤ (W + 1) ^ j := Nat.pow_le_pow_right (by omega) hj
  refine ⟨h1, by omega, Nat.le_mul_of_pos_left X (by omega), Nat.le_mul_of_pos_right _ (by omega), ?_, ?_⟩
  · calc CC * (s + (4 * s + 24) + 1) * X ≤ CC * (25 * (s + 1)) * X := by gcongr; omega
      _ = 25 * (CC * ((s + 1) * X)) := by ring
  · calc CC * (s + (4 * s + 24) + 1 + 1) * X ≤ CC * (26 * (s + 1)) * X := by gcongr; omega
      _ = 26 * (CC * ((s + 1) * X)) := by ring

/-- **`onWires_twin'`** (from `compLets_twin`): `C = 1000 + 25 C₀`. -/
theorem onWires_twin' : ∃ (T : LProg) (C : ℕ), ∀ (s e u v base z₀ z₁ : ℕ) (pins : ℕ → List ℕ) (aR : ℕ),
    IsTwin T 8 (fun xs m => xs = [(s : ℤ), (e : ℤ), (u : ℤ), (v : ℤ), (base : ℤ), (z₀ : ℤ), (z₁ : ℤ), (aR : ℤ)] ∧
        HeapAt m aR (encL (srcTab s pins z₀ z₁)) ∧ ∀ i < s, (pins i).length = WiredScreen.width s e u v)
      (fun _ _ => encGtL (WiredScreen.onWires s e u v base z₀ z₁ pins).1)
      (fun _ => C * (s + 1) * (WiredScreen.width s e u v + 1) ^ 2)
      (fun _ => (base + C * (s + 1) * (WiredScreen.width s e u v + 1) ^ 2).size + 6 * u + e + C) := by
  obtain ⟨TC, CC, hC⟩ := compLets_twin
  refine ⟨owP TC, 1000 + 25 * CC, fun s e u v base z₀ z₁ pins aR =>
    (ow_core TC CC hC s e u v base z₀ z₁ pins aR).mono (fun _ _ _ h => h) (fun _ _ _ _ => rfl)
      (fun _ => ?_) (fun _ => ?_)⟩
  all_goals
    have hWg := width_ge s e u v
    obtain ⟨a1, a2, a3, a4, a5, -⟩ := ow_arith s u e CC (WiredScreen.width s e u v) (by omega) 2
      (by norm_num)
    have he : (1000 + 25 * CC) * (s + 1) * (WiredScreen.width s e u v + 1) ^ 2 =
        1000 * ((s + 1) * (WiredScreen.width s e u v + 1) ^ 2) +
          25 * (CC * ((s + 1) * (WiredScreen.width s e u v + 1) ^ 2)) := by ring
  · rw [he]; omega
  · have s1 := Nat.size_le_size (show base + CC * (s + (4 * s + 24) + 1) * (WiredScreen.width s e u v + 1) ^ 2 ≤
      base + (1000 + 25 * CC) * (s + 1) * (WiredScreen.width s e u v + 1) ^ 2 by rw [he]; omega)
    have s2 := Nat.size_le_size (show WiredScreen.width s e u v ≤
      base + (1000 + 25 * CC) * (s + 1) * (WiredScreen.width s e u v + 1) ^ 2 by rw [he]; omega)
    omega

/-! ### The flag -/

/-- An output from an explicit parameter. -/
theorem outE' {k : ℕ} {L : List ℤ} {Q : Mem → Prop} (hk : L.length = k) (j : ℕ) (hj : j < k) (x : ℤ)
    (hx : L.getD j 0 = x) :
    IsTwin (.out (.var j)) k (PE L Q) (fun _ _ => [x]) (fun _ => 2) (fun _ => 0) :=
  (TW5.out (.var j) (by simp [Atom.WS]; omega) (PE L Q)).mono (fun _ _ _ h => h)
    (by rintro xs m - ⟨rfl, -⟩; simp only [Atom.ev, hx]) (fun _ => le_rfl) (fun _ => by simp [Atom.lmax])

/-- The top cell of the word at level 20 (its length at level 18), depth 21. -/
def topP : LProg :=
  .ite (.var 18) (.bind .add (.var 20) (.var 18) (.bind .sub (.var 21) (.lit 1) (.hget (.var 22) (.out (.var 23)))))
    (.out (.lit 0))

theorem getD_at {L t : List ℤ} {n i : ℕ} (hL : L.length = n) (hi : n ≤ i) :
    (L ++ t).getD i 0 = t.getD (i - n) 0 := by
  subst hL
  obtain ⟨j, rfl⟩ : ∃ j, i = L.length + j := ⟨i - L.length, by omega⟩
  rw [getD_len_add]
  simp

theorem top_prog (L : List ℤ) (hL : L.length = 18) (Q : Mem → Prop) (word : List ℕ) (aw : ℕ) :
    IsTwin topP 21 (PE (L ++ [((encL word).length : ℤ), ((aw + (encL word).length : ℕ) : ℤ), (aw : ℤ)])
        (fun m => Q m ∧ HeapAt m aw (encL word)))
      (fun _ _ => [((SLC.topW word : ℕ) : ℤ)]) (fun _ => 8) (fun _ => 0) := by
  have hlen : (encL word).length = word.length := by simp [encL]
  set L21 := L ++ [((encL word).length : ℤ), ((aw + (encL word).length : ℕ) : ℤ), (aw : ℤ)] with hL21
  have hl21 : L21.length = 21 := by simp [L21, hL]
  have g18 : L21.getD 18 0 = (word.length : ℤ) := by
    rw [hL21, getD_at hL (le_refl 18)]; simp [hlen]
  have g20 : L21.getD 20 0 = (aw : ℤ) := by
    rw [hL21, getD_at hL (by norm_num : 18 ≤ 20)]; simp
  by_cases h0 : word.length = 0
  · have hw : word = [] := List.length_eq_zero_iff.1 h0
    subst hw
    refine (iteE_neg (o := [0]) (W2 := 2) (B2 := 0) (.var 18) (by simp [Atom.WS])
      (by show L21.getD 18 0 = 0; rw [g18]; rfl)
      (by simp [LProg.WS, Atom.WS]) ((TW5.out (.lit 0) trivial _).mono (fun _ _ _ h => h)
        (fun _ _ _ _ => rfl) (fun _ => le_rfl) (fun _ => by simp [Atom.lmax]))).mono (fun _ _ _ h => h)
      (fun _ _ _ _ => by simp [SLC.topW]) (fun _ => by omega) (fun _ => le_rfl)
  · have l22 : (L21 ++ [((aw + word.length : ℕ) : ℤ)]).length = 22 := by simp [hl21]
    have l23 : (L21 ++ [((aw + word.length : ℕ) : ℤ)] ++ [((aw + word.length - 1 : ℕ) : ℤ)]).length = 23 := by
      simp [hl21]
    refine (iteE_pos (o := [((word.getD (word.length - 1) 0 : ℕ) : ℤ)]) (W1 := 1 + (1 + (2 + 2))) (B1 := 0)
      (.var 18) (by simp [Atom.WS]) (by show L21.getD 18 0 ≠ 0; rw [g18]; exact_mod_cast h0)
      (bindM (v := aw + word.length) (by simp [Atom.WS]) (by simp [Atom.WS])
        (by show L21.getD 20 0 + L21.getD 18 0 = _; rw [g20, g18]; push_cast; rfl)
        (bindM (v := aw + word.length - 1) (by simp [Atom.WS]) (by simp [Atom.WS])
          (by simp only [Atom.ev, Op.app]; rw [getD_at hl21 (le_refl 21)]; simp; omega)
          (hgetE (v := ((word.getD (word.length - 1) 0 : ℕ) : ℤ)) (by simp [Atom.WS]) (fun m hm => ?_)
            (outE' (by simp [hl21]) 23 (by omega) ((word.getD (word.length - 1) 0 : ℕ) : ℤ)
              (by rw [getD_at l23 (le_refl 23)]; simp)))
          (fun m hm => by have := hm.2.1; rw [hlen] at this; omega))
        (fun m hm => by have := hm.2.1; rw [hlen] at this; omega))
      (by simp [LProg.WS, Atom.WS])).mono (fun _ _ _ h => h) (fun _ _ _ _ => by simp [SLC.topW])
      (fun _ => by omega) (fun _ => le_rfl)
    have e22 : ((Atom.var 22).ev (L21 ++ [((aw + word.length : ℕ) : ℤ)] ++
        [((aw + word.length - 1 : ℕ) : ℤ)])).toNat = aw + (word.length - 1) := by
      simp only [Atom.ev]; rw [getD_at l22 (le_refl 22)]
      simp; omega
    rw [e22]
    have hj : word.length - 1 < (encL word).length := by rw [hlen]; omega
    refine ⟨TW5.heapAt_lt hm.2 hj, ?_⟩
    rw [TW5.heapAt_read hm.2 hj, TW5.encL_getD]

/--  The flag of the trace test (params `s e u v base z₀ z₁ aR`; `TO`: `compLetsOut` twin). -/
def flP (TO : LProg) : LProg :=
  matP 8 (shiftP (widthP.call 4 8 [.var 0, .var 1, .var 2, .var 3]) 8 1)
    (.hget (.var 10)
      (matP 12 (shiftP (testP.call 3 12 [.var 0, .var 1, .var 2]) 12 1)
        (matP 15 (shiftP (.out (.var 0)) 15 1)
          (matP 18 (shiftP (TO.call 10 18 [.var 11, .var 0, .var 4, .var 5, .var 6, .var 14, .var 12, .var 7,
              .var 17, .var 15]) 18 1) topP))))

/-- **The flag with explicit work and width** for a given `compLetsOut` twin. -/
theorem fl_core (TO : LProg) (CO : ℕ) (hO : ∀ (W n k z0 z1 : ℕ) (R : ℕ → List ℕ)
      (es : List WExp) (us : List ℕ) (aE aR aU : ℕ),
      IsTwin TO 10 (fun xs m => xs = [(W : ℤ), (n : ℤ), (k : ℤ), (z0 : ℤ), (z1 : ℤ), (aE : ℤ),
            ((TwinLX.encLEs (es.map Refined.LX.LE.e)).length : ℤ), (aR : ℤ), (aU : ℤ), (us.length : ℤ)] ∧
          HeapAt m aE (TwinLX.encLEs (es.map Refined.LX.LE.e)) ∧ HeapAt m aR (encL (srcTab n R z0 z1)) ∧
          HeapAt m aU (encL us) ∧ LetsOK es n ∧ 1 ≤ W ∧ (∀ i < n, (R i).length = W) ∧
          ∀ u ∈ us, u < n + es.length)
        (fun _ _ => encL (us.flatMap fun u => (SLC.comp W z0 z1 k R n (letsProg n es)).2 (letsReg n es u)))
        (fun _ => CO * (n + (TwinLX.encLEs (es.map Refined.LX.LE.e)).length + us.length + 1) * (W + 1) ^ 3)
        (fun _ => (k + CO * (n + (TwinLX.encLEs (es.map Refined.LX.LE.e)).length + us.length + 1) *
          (W + 1) ^ 3).size + CO))
    (s e u v base z₀ z₁ : ℕ) (pins : ℕ → List ℕ) (aR : ℕ) :
    IsTwin (flP TO) 8 (PE [(s : ℤ), (e : ℤ), (u : ℤ), (v : ℤ), (base : ℤ), (z₀ : ℤ), (z₁ : ℤ), (aR : ℤ)]
        (owQ s e u v z₀ z₁ pins aR))
      (fun _ _ => [((WiredScreen.flag s e u v base z₀ z₁ pins : ℕ) : ℤ)])
      (fun _ => 8 * (14 + 10 * s) + (2 + (8 * (69 + 18 * u + 9 * e + 10 * s) + (8 * 2 + (8 *
        (CO * (s + (4 * s + 24) + 1 + 1) * (WiredScreen.width s e u v + 1) ^ 3) + 8 + 10) + 10) + 10)) + 10)
      (fun _ => max ((WiredScreen.width s e u v).size + 6) (max (6 * u + e + 64) (max 0
        (max ((base + CO * (s + (4 * s + 24) + 1 + 1) * (WiredScreen.width s e u v + 1) ^ 3).size + CO) 0)))) := by
  set W := WiredScreen.width s e u v with hWd
  set L : List ℤ := [(s : ℤ), (e : ℤ), (u : ℤ), (v : ℤ), (base : ℤ), (z₀ : ℤ), (z₁ : ℤ), (aR : ℤ)] with hL
  set es : List WExp := [WiredScreen.testE s e u] with hes
  set word : List ℕ := [s].flatMap fun u' => (SLC.comp W z₀ z₁ base pins s (letsProg s es)).2 (letsReg s es u')
    with hword
  set nE := (TwinLX.encLEs (es.map Refined.LX.LE.e)).length with hnE
  have hnE' : nE = 4 * s + 24 := encLEs_testE_length s e u
  have hQ := owQ_ms s e u v z₀ z₁ pins aR
  have hW1 : 1 ≤ W := le_trans (by omega) (width_ge s e u v)
  have h1 := callE (k := 8) (L := L) (pre := PE L (owQ s e u v z₀ z₁ pins aR)) (Q' := fun _ => True)
    (width_prog s e u v) [.var 0, .var 1, .var 2, .var 3] rfl (by simp [Atom.WS]) (by simp [L, argVals, Atom.ev])
    (fun _ _ => trivial) (fun _ _ h => h.1) (by simp [TW5.argsLmax, Atom.lmax])
  have hb : ∀ a : ℕ, IsTwin (.hget (.var 10)
      (matP 12 (shiftP (testP.call 3 12 [.var 0, .var 1, .var 2]) 12 1)
        (matP 15 (shiftP (.out (.var 0)) 15 1)
          (matP 18 (shiftP (TO.call 10 18 [.var 11, .var 0, .var 4, .var 5, .var 6, .var 14, .var 12, .var 7,
              .var 17, .var 15]) 18 1) topP)))) (8 + 3)
      (PE (L ++ [(([(W : ℤ)] : List ℤ).length : ℤ), ((a + ([(W : ℤ)] : List ℤ).length : ℕ) : ℤ), (a : ℤ)])
        (fun m => owQ s e u v z₀ z₁ pins aR m ∧ HeapAt m a [(W : ℤ)]))
      (fun _ _ => [((SLC.topW word : ℕ) : ℤ)])
      (fun _ => 2 + (8 * (69 + 18 * u + 9 * e + 10 * s) + (8 * 2 + (8 *
        (CO * (s + nE + ([s] : List ℕ).length + 1) * (W + 1) ^ 3) + 8 + 10) + 10) + 10))
      (fun _ => max (6 * u + e + 64) (max 0
        (max ((base + CO * (s + nE + ([s] : List ℕ).length + 1) * (W + 1) ^ 3).size + CO) 0))) := by
    intro a
    set L11 := L ++ [(([(W : ℤ)] : List ℤ).length : ℤ), ((a + ([(W : ℤ)] : List ℤ).length : ℕ) : ℤ), (a : ℤ)]
    set Q11 : Mem → Prop := fun m => owQ s e u v z₀ z₁ pins aR m ∧ HeapAt m a [(W : ℤ)]
    have hQ11 : MS Q11 := MS_and hQ MS_heapAt
    have h2 := callE (k := 12) (L := L11 ++ [(W : ℤ)]) (pre := PE (L11 ++ [(W : ℤ)]) Q11)
      (Q' := fun _ => True) (testE_prog s e u) [.var 0, .var 1, .var 2] rfl (by simp [Atom.WS])
      (by simp [L11, L, argVals, Atom.ev]) (fun _ _ => trivial) (fun _ _ h => h.1)
      (by simp [TW5.argsLmax, Atom.lmax])
    have hc : ∀ a' : ℕ, IsTwin (matP 15 (shiftP (.out (.var 0)) 15 1)
          (matP 18 (shiftP (TO.call 10 18 [.var 11, .var 0, .var 4, .var 5, .var 6, .var 14, .var 12, .var 7,
              .var 17, .var 15]) 18 1) topP)) (12 + 3)
        (PE (L11 ++ [(W : ℤ)] ++ [(nE : ℤ), ((a' + nE : ℕ) : ℤ), (a' : ℤ)])
          (fun m => Q11 m ∧ HeapAt m a' (TwinLX.encLEs (es.map Refined.LX.LE.e))))
        (fun _ _ => [((SLC.topW word : ℕ) : ℤ)])
        (fun _ => 8 * 2 + (8 * (CO * (s + nE + ([s] : List ℕ).length + 1) * (W + 1) ^ 3) + 8 + 10) + 10)
        (fun _ => max 0 (max ((base + CO * (s + nE + ([s] : List ℕ).length + 1) * (W + 1) ^ 3).size + CO) 0)) := by
      intro a'
      set L15 := L11 ++ [(W : ℤ)] ++ [(nE : ℤ), ((a' + nE : ℕ) : ℤ), (a' : ℤ)]
      set Q15 : Mem → Prop := fun m => Q11 m ∧ HeapAt m a' (TwinLX.encLEs (es.map Refined.LX.LE.e))
      have hQ15 : MS Q15 := MS_and hQ11 MS_heapAt
      have hl15 : L15.length = 15 := by simp [L15, L11, L]
      refine matE hQ15 hl15 (outE' hl15 0 (by norm_num) (s : ℤ) (by simp [L15, L11, L])) (fun aU => ?_)
      set L18 := L15 ++ [(([(s : ℤ)] : List ℤ).length : ℤ), ((aU + ([(s : ℤ)] : List ℤ).length : ℕ) : ℤ), (aU : ℤ)]
      have hl18 : L18.length = 18 := by simp [L18, hl15]
      have hQ18 : MS (fun m => Q15 m ∧ HeapAt m aU [(s : ℤ)]) := MS_and hQ15 MS_heapAt
      exact matE hQ18 hl18 (callE (k := 18) (hO W s base z₀ z₁ pins es [s] a' aR aU)
        [.var 11, .var 0, .var 4, .var 5, .var 6, .var 14, .var 12, .var 7, .var 17, .var 15] rfl
        (by simp [Atom.WS]) (by simp [L18, L15, L11, L, argVals, Atom.ev, nE])
        (fun m hm => ⟨hm.2.1.2, hm.2.1.1.1.1, hm.2.2, letsOK_testE s e u, hW1, hm.2.1.1.1.2, by simp [es]⟩)
        (fun _ _ h => h.1) (by simp [TW5.argsLmax, Atom.lmax]))
        (fun aw => top_prog L18 hl18 _ word aw)
    refine hgetE (v := (W : ℤ)) (by simp [Atom.WS]) (fun m hm => ?_) (matE hQ11 (by simp [L11, L]) h2 hc)
    have e10 : ((Atom.var 10).ev L11).toNat = a := by simp [L11, L, Atom.ev]
    rw [e10]
    exact read_one hm.2
  refine (matE hQ (by simp [L]) h1 hb).mono (fun _ _ _ h => h) (fun _ _ _ _ => ?_)
    (fun _ => by simp only [hnE', List.length_singleton]; rfl)
    (fun _ => by simp only [hnE', List.length_singleton]; rfl)
  simp [word, WiredScreen.flag, WiredScreen.onWires, es, hWd]

/-- **`flag_twin'`** (from `compLetsOut_twin`): `C = 1000 + 208 C₀`. -/
theorem flag_twin' : ∃ (T : LProg) (C : ℕ), ∀ (s e u v base z₀ z₁ : ℕ) (pins : ℕ → List ℕ) (aR : ℕ),
    IsTwin T 8 (fun xs m => xs = [(s : ℤ), (e : ℤ), (u : ℤ), (v : ℤ), (base : ℤ), (z₀ : ℤ), (z₁ : ℤ), (aR : ℤ)] ∧
        HeapAt m aR (encL (srcTab s pins z₀ z₁)) ∧ ∀ i < s, (pins i).length = WiredScreen.width s e u v)
      (fun _ _ => [((WiredScreen.flag s e u v base z₀ z₁ pins : ℕ) : ℤ)])
      (fun _ => C * (s + 1) * (WiredScreen.width s e u v + 1) ^ 3)
      (fun _ => (base + C * (s + 1) * (WiredScreen.width s e u v + 1) ^ 3).size + 6 * u + e + C) := by
  obtain ⟨TO, CO, hO⟩ := compLetsOut_twin
  refine ⟨flP TO, 1000 + 208 * CO, fun s e u v base z₀ z₁ pins aR =>
    (fl_core TO CO hO s e u v base z₀ z₁ pins aR).mono (fun _ _ _ h => h) (fun _ _ _ _ => rfl)
      (fun _ => ?_) (fun _ => ?_)⟩
  all_goals
    have hWg := width_ge s e u v
    obtain ⟨a1, a2, a3, a4, -, a6⟩ := ow_arith s u e CO (WiredScreen.width s e u v) (by omega) 3
      (by norm_num)
    have he : (1000 + 208 * CO) * (s + 1) * (WiredScreen.width s e u v + 1) ^ 3 =
        1000 * ((s + 1) * (WiredScreen.width s e u v + 1) ^ 3) +
          208 * (CO * ((s + 1) * (WiredScreen.width s e u v + 1) ^ 3)) := by ring
  · rw [he]; omega
  · have s1 := Nat.size_le_size (show base + CO * (s + (4 * s + 24) + 1 + 1) * (WiredScreen.width s e u v + 1) ^ 3 ≤
      base + (1000 + 208 * CO) * (s + 1) * (WiredScreen.width s e u v + 1) ^ 3 by rw [he]; omega)
    have s2 := Nat.size_le_size (show WiredScreen.width s e u v ≤
      base + (1000 + 208 * CO) * (s + 1) * (WiredScreen.width s e u v + 1) ^ 3 by rw [he]; omega)
    omega

end ScreenTwin

end RandomSubcubic

end LinearQuerySynthesis


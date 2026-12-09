import LinearQuerySynthesis.Consistency.TerminalRows.W5j.G0Lets
import LinearQuerySynthesis.Consistency.TerminalRows.W5ap.Prog
import LinearQuerySynthesis.Consistency.TerminalRows.W5p.FRPins
import LinearQuerySynthesis.Consistency.TerminalRows.W5q.G3C
import LinearQuerySynthesis.Consistency.TerminalRows.W5t.CapF
set_option autoImplicit false

/-! Supporting definitions and lemmas (`hs_of_hmono`, `pt_countK`, `twin_len`, `pt_trueQ`, `sizeOut`, `div_pow_ne_zero_iff`, ...). -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace PreTwin

open IBC IBC.LP IBC.LP.TW5 GuardTwin TermTwin.FR TwinRC

/-! ## Combinators -/

theorem hs_of_hmono {Q : Mem → Prop} (h : HMono Q) : HS Q := fun m b t hq => h m t b hq

theorem pt_countK {L : List ℤ} {Q : Mem → Prop} {p body : LProg} {o ob : List ℤ} {Wp Wb B : ℕ}
    (hQ : HMono Q)
    (hp : ∀ bl : ℕ, PT p (L ++ [(bl : ℤ)]) Q o Wp B)
    (hb : PT body (L ++ [(o.length : ℤ)]) Q ob Wb B) :
    PT (.count p body) L Q ob (4 + Wp + Wb) B := by
  have hp' := twin_of_pts (L := L) (e := 1) (fun bl => [(bl : ℤ)]) (fun _ => rfl) (fun _ m => Q m) hp
  unfold PT at hb
  rw [List.length_append, List.length_singleton] at hb
  have h := IsTwin.count (pre := fun xs m => xs = L ∧ Q m) hp' hb
    (fun xs m _ hpre => ⟨m.buf.length, by rw [hpre.1], hpre.2⟩)
    (fun xs m _ hpre => by
      refine ⟨by rw [hpre.1], ?_⟩
      obtain ⟨t, ht⟩ := run_hprefix p (xs ++ [(m.buf.length : ℤ)]) m
      rw [ht]; exact hQ m t m.buf hpre.2)
    (fun _ => 4 + Wp + Wb) (fun _ => B) (fun _ _ _ _ => le_rfl) (fun _ _ _ _ => ⟨le_rfl, le_rfl⟩)
  exact h


theorem twin_len {T : LProg} {k : ℕ} {pre : List ℤ → Mem → Prop} {out : List ℤ → Mem → List ℤ}
    {W B : List ℤ → ℕ} (h : IsTwin T k pre out W B) (xs : List ℤ) (m : Mem) (hl : xs.length = k)
    (hp : pre xs m) : (out xs m).length ≤ W xs := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.RandomSubcubic.GateTwin.out_le_work, *]

/-- A twin whose precondition fixes the arguments only. -/
theorem pt_trueQ {T : LProg} {k : ℕ} {L' : List ℤ} {o : List ℤ} {W B : ℕ}
    (h : IsTwin T k (fun xs _ => xs = L') (fun _ _ => o) (fun _ => W) (fun _ => B)) :
    IsTwin T k (fun xs m => xs = L' ∧ (fun _ => True) m) (fun _ _ => o) (fun _ => W) (fun _ => B) :=
  weaken h (fun _ _ _ hp => hp.1) (fun _ _ _ _ => rfl) (fun _ _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)

/-! ## `Nat.size` in unary -/

/-- The output of `sizeP` at `[X, K]`. -/
def sizeOut (X K : ℕ) : List ℤ := (List.range K).flatMap fun i => if X / 2 ^ i = 0 then [] else [0]

theorem div_pow_ne_zero_iff (X i : ℕ) : X / 2 ^ i ≠ 0 ↔ i < X.size := by
  rw [Ne, Nat.div_eq_zero_iff_lt (by positivity), not_lt, ← not_lt, ← Nat.size_le, not_le]

theorem sizeOut_min (X : ℕ) : ∀ K, (sizeOut X K).length = min K X.size
  | 0 => by simp [sizeOut]
  | K + 1 => by
    have ih := sizeOut_min X K
    have hs : sizeOut X (K + 1) = sizeOut X K ++ (if X / 2 ^ K = 0 then [] else [0]) := by
      simp only [sizeOut, List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]
    rw [hs, List.length_append, ih]
    by_cases hK : K < X.size
    · have e : X / 2 ^ K ≠ 0 := (div_pow_ne_zero_iff X K).2 hK
      simp only [e, ↓reduceIte, List.length_singleton]; omega
    · have e : X / 2 ^ K = 0 := by
        by_contra hc; exact hK ((div_pow_ne_zero_iff X K).1 hc)
      simp only [e, ↓reduceIte, List.length_nil]; omega

theorem sizeOut_length (X K : ℕ) (h : X.size ≤ K) : (sizeOut X K).length = X.size := by
  rw [sizeOut_min]; omega

theorem sizeOut_le (X K : ℕ) : (sizeOut X K).length ≤ K := by
  rw [sizeOut_min]; omega

/-- The loop body of `sizeP` at `[X, K, h, i]`. -/
theorem sizeBody_pt (X K h i : ℕ) (hi : i < K) {Q : Mem → Prop} :
    PT (.bind .add (.var 2) (.var 3) (.hget (.var 4) (.ite (.var 5) (.out (.lit 0)) .skip)))
      [(X : ℤ), (K : ℤ), (h : ℤ), (i : ℤ)]
      (fun m => Q m ∧ HeapAt m h ((List.range (K + 1)).map fun j => ((X / 2 ^ j : ℕ) : ℤ)))
      (if X / 2 ^ i = 0 then [] else [0]) 6 0 := by
  have hT : ((List.range (K + 1)).map fun j => ((X / 2 ^ j : ℕ) : ℤ)).getD i 0 = ((X / 2 ^ i : ℕ) : ℤ) := by
    simp [List.getD_eq_getElem?_getD, show i < K + 1 by omega]
  have hite : PT (.ite (.var 5) (.out (.lit 0)) .skip)
      [(X : ℤ), (K : ℤ), (h : ℤ), (i : ℤ), ((h + i : ℕ) : ℤ), ((X / 2 ^ i : ℕ) : ℤ)]
      (fun m => Q m ∧ HeapAt m h ((List.range (K + 1)).map fun j => ((X / 2 ^ j : ℕ) : ℤ)))
      (if X / 2 ^ i = 0 then [] else [0]) 3 0 := by
    by_cases hz : X / 2 ^ i = 0
    · simp only [hz, ↓reduceIte]
      exact pt_mono (pt_iteF (.var 5) (by simp [Atom.WS]) (by simp [Atom.ev]) pt_skip
        (by simp [LProg.WS, Atom.WS])) (by norm_num) le_rfl
    · simp only [hz, ↓reduceIte]
      exact pt_mono (pt_iteT (.var 5) (by simp [Atom.WS]) (by simp [Atom.ev]; exact_mod_cast hz)
        (pt_out (.lit 0) trivial rfl) (by simp [LProg.WS])) (by norm_num) (by simp [Atom.lmax])
  have hget := pt_hget (L := [(X : ℤ), (K : ℤ), (h : ℤ), (i : ℤ), ((h + i : ℕ) : ℤ)])
    (Q := fun m => Q m ∧ HeapAt m h ((List.range (K + 1)).map fun j => ((X / 2 ^ j : ℕ) : ℤ)))
    (.var 4) (by simp [Atom.WS]) (x := ((X / 2 ^ i : ℕ) : ℤ))
    (fun m hq => by
      have e : (Atom.var 4).ev [(X : ℤ), (K : ℤ), (h : ℤ), (i : ℤ), ((h + i : ℕ) : ℤ)] =
        ((h + i : ℕ) : ℤ) := rfl
      rw [e, Int.toNat_natCast, hq.2.2 i (by simp; omega), hT])
    (fun m hq => by
      have e : (Atom.var 4).ev [(X : ℤ), (K : ℤ), (h : ℤ), (i : ℤ), ((h + i : ℕ) : ℤ)] =
        ((h + i : ℕ) : ℤ) := rfl
      rw [e, Int.toNat_natCast]; have := hq.2.1; simp only [List.length_map, List.length_range] at this
      omega) hite
  exact pt_mono (pt_bind .add (.var 2) (.var 3) (by simp [Atom.WS]) (by simp [Atom.WS])
    (x := ((h + i : ℕ) : ℤ)) (by simp [Atom.ev, Op.app]) hget (fun Z m _ _ hM hq _ => by
      have h1 := hq.2.1; have h2 := hM.2.2.2
      simp only [List.length_map, List.length_range] at h1
      simp only [Int.natAbs_natCast]; omega)) (by norm_num) le_rfl

/-- **`sizeP` at `[X, K]`** writes `sizeOut X K` (of length `size X` when `size X ≤ K`). -/
theorem sizeP_pt (X K : ℕ) {Q : Mem → Prop} (hQ : HMono Q) :
    PT sizeP [(X : ℤ), (K : ℤ)] Q (sizeOut X K) (16 * K + 7) 0 := by
  have hQ' : HS Q := hs_of_hmono hQ
  have hb : ∀ h : ℕ, PT (.loop (.var 1) (.bind .add (.var 2) (.var 3) (.hget (.var 4)
      (.ite (.var 5) (.out (.lit 0)) .skip)))) ([(X : ℤ), (K : ℤ)] ++ [(h : ℤ)])
      (fun m => Q m ∧ HeapAt m h ((List.range (K + 1)).map fun j => ((X / 2 ^ j : ℕ) : ℤ)))
      (sizeOut X K) (2 + ∑ i ∈ Finset.range K, (6 + 2)) 0 := fun h =>
    pt_loop (L := [(X : ℤ), (K : ℤ), (h : ℤ)])
      (Q := fun m => Q m ∧ HeapAt m h ((List.range (K + 1)).map fun j => ((X / 2 ^ j : ℕ) : ℤ)))
      (.var 1) (by simp [Atom.WS]) rfl (C := K) (by simp [Atom.ev])
      (HS.stable (hs_and hQ' (hs_heapAt _ _)))
      (body := .bind .add (.var 2) (.var 3) (.hget (.var 4) (.ite (.var 5) (.out (.lit 0)) .skip)))
      (by simp [LProg.WS, Atom.WS]) (fun i => if X / 2 ^ i = 0 then [] else [0]) (fun _ => 6) 0
      (fun i hi => sizeBody_pt X K h i hi)
  have ht := pt_tab (o := .div) (v := 2) (x0 := .var 0) (c := .var 1) (k := 2)
    (L := [(X : ℤ), (K : ℤ)]) (Q := Q) rfl hQ'
    (by simp [Atom.WS]) (by simp [Atom.WS]) rfl (fun j => ((X / 2 ^ j : ℕ) : ℤ)) (K := K)
    (by simp [Atom.ev]) (by simp [Atom.ev])
    (fun j => by
      have e : X / 2 ^ (j + 1) = X / 2 ^ j / 2 := by rw [pow_succ, Nat.div_div_eq_div_mul]
      rw [e]; simp only [Op.app]; omega)
    (Bt := 0) (fun Z _ hE j _ => by
      have := hE (X : ℤ) (by simp)
      simp only [Int.natAbs_natCast] at this ⊢
      exact lt_of_le_of_lt (Nat.div_le_self _ _) this) hb
  refine pt_mono ht ?_ ?_
  · simp [Finset.sum_const, Finset.card_range]; omega
  · simp [Atom.lmax]

/-! ## The progression `s, …, s + n - 1` -/

theorem listP_pt (s n : ℕ) {Q : Mem → Prop} (hQ : HMono Q) :
    PT listP [(s : ℤ), (n : ℤ)] Q (encL ((List.range n).map fun t => s + t)) (5 * n + 2) (s + n).size := by
  have hl := pt_loop (L := [(s : ℤ), (n : ℤ)]) (Q := Q) (.var 1) (by simp [Atom.WS]) rfl (C := n)
    (by simp [Atom.ev]) hQ.stable (body := .bind .add (.var 0) (.var 2) (.out (.var 3)))
    (by simp [LProg.WS, Atom.WS]) (fun i => [((s + i : ℕ) : ℤ)]) (fun _ => 3) (s + n).size
    (fun i hi => by
      refine pt_mono (pt_bind .add (.var 0) (.var 2) (by simp [Atom.WS]) (by simp [Atom.WS])
        (x := ((s + i : ℕ) : ℤ)) (by simp [Atom.ev, Op.app])
        (pt_mono (pt_out (.var 3) (by simp [Atom.WS]) rfl) le_rfl (Nat.zero_le _))
        (fun Z m hB _ _ _ _ => ?_)) le_rfl le_rfl
      simp only [Int.natAbs_natCast]
      exact lt_of_lt_of_le (lt_of_le_of_lt (by omega : s + i ≤ s + n) (Nat.lt_size_self _))
        (Nat.pow_le_pow_right (by norm_num) hB))
  refine pt_mono (pt_eq hl ?_) ?_ le_rfl
  · rw [GuardTwin.flatMap_single]; simp [encL]
  · simp [Finset.sum_const, Finset.card_range]; omega

/-! ## The target sub-twin statements as propositions -/

/-- Interface predicate for `capGates_twin'`. -/
def CGSpec (T : LProg) (C : ℕ) : Prop :=
  ∀ (base d w e u : ℕ) (P : ComplexFeedbackInput.ArrayPins d) (a : ℕ), (∀ i j k, (P i j k).length = u) →
    IsTwin T 6 (fun xs m => xs = [(base : ℤ), (d : ℤ), (w : ℤ), (e : ℤ), (u : ℤ), (a : ℤ)] ∧
        HeapAt m a (TermTwin.encAP P))
      (fun _ _ => encGtL (WiredArrayCap.gates base w e P))
      (fun _ => C * (d * d + 1) * (w + e + u + 6) ^ 3)
      (fun _ => (base + C * (d * d + 1) * (w + e + 6) ^ 3).size + C * (e + 2))

/-- Interface predicate for `capFlag_twin'`. -/
def CFSpec (T : LProg) (C : ℕ) : Prop :=
  ∀ (base d w e : ℕ),
    IsTwin T 4 (fun xs _ => xs = [(base : ℤ), (d : ℤ), (w : ℤ), (e : ℤ)])
      (fun _ _ => [(WiredArrayCap.flag base d w e : ℤ)])
      (fun _ => C * (d * d + 1) * (w + e + 6) ^ 3)
      (fun _ => (base + C * (d * d + 1) * (w + e + 6) ^ 3).size + C * (e + 2))

/-- Interface predicate for `FR.fieldGatesD_twin`. -/
def FGSpec (T : LProg) (C : ℕ) : Prop :=
  ∀ (base U D M : ℕ) (reg : List ℕ) (a : ℕ),
    IsTwin T 7 (fun xs m => xs = [(base : ℤ), (U : ℤ), (D : ℤ), (M : ℤ), (a : ℤ), (reg.length : ℤ),
          (FieldRead.bits U D M : ℤ)] ∧ HeapAt m a (encL reg))
      (fun _ _ => encGtL (FieldRead.gates base U D M reg))
      (fun _ => C * (FieldRead.bits U D M + reg.length + 1) ^ 3)
      (fun _ => (base + C * (FieldRead.bits U D M + reg.length + 1) ^ 3).size +
        C * (FieldRead.bits U D M + 1))

/-- Interface predicate for `FR.fieldPinsD_twin`. -/
def FPSpec (T : LProg) (C : ℕ) : Prop :=
  ∀ (base U D M B : ℕ) (reg : List ℕ) (a : ℕ),
    IsTwin T 8 (fun xs m => xs = [(base : ℤ), (U : ℤ), (D : ℤ), (M : ℤ), (B : ℤ), (a : ℤ),
          (reg.length : ℤ), (FieldRead.bits U D M : ℤ)] ∧ HeapAt m a (encL reg))
      (fun _ _ => encL (FieldRead.pins base U D M B reg))
      (fun _ => C * (FieldRead.bits U D M + reg.length + B + 1) ^ 3)
      (fun _ => (base + C * (FieldRead.bits U D M + reg.length + 1) ^ 3).size +
        C * (FieldRead.bits U D M + 1))

theorem cg_ex : ∃ T C, CGSpec T C := capGates_twin'
theorem cf_ex : ∃ T C, CFSpec T C := capFlag_twin'
theorem fg_ex : ∃ T C, FGSpec T C := TermTwin.FR.fieldGatesD_twin
theorem fp_ex : ∃ T C, FPSpec T C := TermTwin.FR.fieldPinsD_twin

end PreTwin

end RandomSubcubic

end LinearQuerySynthesis

import LinearQuerySynthesis.Consistency.SubcubicWriter.W5u.TopDefs
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ax.CapExact
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ay.PortLive

set_option autoImplicit false

/-! Supporting definitions and lemmas (`guard_pt_ns`, `guard_twin_ns`, `guard_twin_of_ns`). -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace FrontTwin

open IBC IBC.LP IBC.LP.TW5 SLC TwinRC HornerTwin OracleRecords RecordRoot ComplexFeedbackInput

theorem guard_pt_ns (Tc Tf Tl Tr : LProg) (Cc Cf Cl Cr C base w e sel d v a fl lv : ℕ) (P : ArrayPins d)
    (chk : List Gt) (hC : Cc + Cf + Cl + 4 * Cr + 100 ≤ C)
    (hc : IsTwin Tc 6 (fun xs mm => xs = [(base : ℤ), (w : ℤ), (e : ℤ), (d : ℤ), (v : ℤ), (a : ℤ)] ∧
        HeapAt mm a (encAP P)) (fun _ _ => encGtL chk)
      (fun _ => Cc * (d * d + 1) * (v + (w + e + 6) ^ 3))
      (fun _ => (base + v + Cc * (d * d + 1) * (v + (w + e + 6) ^ 3)).size + Cc))
    (hf : IsTwin Tf 4 (fun xs _ => xs = [(base : ℤ), (d : ℤ), (w : ℤ), (e : ℤ)]) (fun _ _ => [(fl : ℤ)])
      (fun _ => Cf * (d * d + 1) * (w + e + 6) ^ 3) (fun _ => (base + Cf * (d * d + 1) * (w + e + 6) ^ 3).size + Cf))
    (hl : IsTwin Tl 4 (fun xs _ => xs = [(base : ℤ), (w : ℤ), (e : ℤ), (d : ℤ)]) (fun _ _ => [(lv : ℤ)])
      (fun _ => Cl * (d * d + 1) * (w + e + 6) ^ 3) (fun _ => (base + Cl * (d * d + 1) * (w + e + 6) ^ 3).size + Cl))
    (hr : IsTwin Tr 4 (fun xs mm => xs = [((d * (d * 2) : ℕ) : ℤ), (v : ℤ), ((e + 4 : ℕ) : ℤ), (a : ℤ)] ∧
        HeapAt mm a (RowsTwin.encWords (d * (d * 2)) (apWord P)))
      (fun _ _ => RowsTwin.encWords (d * (d * 2)) fun q => WiredScreen.resize (apWord P q) (e + 4))
      (fun _ => Cr * (d * (d * 2) + 1) * ((e + 4) + 1))
      (fun _ => (d * (d * 2) + v + (e + 4) + 1).size + Cr)) :
    PT (guardP Tc Tf Tl Tr) [(base : ℤ), (w : ℤ), (e : ℤ), (sel : ℤ), (d : ℤ), (v : ℤ), (a : ℤ)]
      (fun mm => HeapAt mm a (encAP P))
      (encGtL chk ++ ([2, (sel : ℤ), (fl : ℤ)] ++ (List.range (d * (d * 2) * (e + 4))).flatMap fun t =>
        [2, (lv : ℤ), ((((List.range (d * (d * 2))).flatMap fun q =>
          WiredScreen.resize (apWord P q) (e + 4)).getD t 0 : ℕ) : ℤ)]))
      (C * (d * d + 1) * (v + (w + e + 6) ^ 3))
      ((base + v + C * (d * d + 1) * (v + (w + e + 6) ^ 3)).size + C) := by
  have harith := (guard_arith Cc Cf Cl Cr d w e v).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hC))
  obtain ⟨s1, s2, s3, s4, s5⟩ := cap_sizes d w e
  have hMX : (d * d + 1) * (w + e + 6) ^ 3 ≤ (d * d + 1) * (v + (w + e + 6) ^ 3) :=
    Nat.mul_le_mul_left _ (by omega)
  generalize hM : (d * d + 1) * (w + e + 6) ^ 3 = M at s1 s2 s3 s4 s5 hMX
  obtain ⟨Bq, hBq⟩ : ∃ Bq, (base + v + C * (d * d + 1) * (v + (w + e + 6) ^ 3)).size + C = Bq := ⟨_, rfl⟩
  rw [hBq]
  have lpins : ((List.range (d * (d * 2))).flatMap fun q => WiredScreen.resize (apWord P q) (e + 4)).length =
      d * (d * 2) * (e + 4) :=
    flatMap_range_length' _ (e + 4) _ (fun _ _ => WiredScreen.resize_length _ _)
  have lvr : (RowsTwin.encWords (d * (d * 2)) fun q => WiredScreen.resize (apWord P q) (e + 4)).length =
      d * (d * 2) * (e + 4) := by simp only [RowsTwin.encWords, encL, List.length_map]; exact lpins
  have hX1 : ∀ c, c ≤ C → c * (d * d + 1) * (v + (w + e + 6) ^ 3) ≤ C * (d * d + 1) * (v + (w + e + 6) ^ 3) :=
    fun c hc => Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc)
  have hXM : ∀ c, c * (d * d + 1) * (w + e + 6) ^ 3 ≤ c * (d * d + 1) * (v + (w + e + 6) ^ 3) := fun c => by
    rw [Nat.mul_assoc, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (show (w + e + 6) ^ 3 ≤ v + (w + e + 6) ^ 3 by omega))
  have hsz : ∀ Z x, Bq ≤ Z → x ≤ base + v + C * (d * d + 1) * (v + (w + e + 6) ^ 3) → x < 2 ^ Z :=
    fun Z x hZ hx => lt_of_size_le (C := C) (le_trans (Nat.add_le_add_right (size_mono hx) C) (hBq ▸ hZ))
  have hBC : ∀ x c, x ≤ base + v + C * (d * d + 1) * (v + (w + e + 6) ^ 3) → c ≤ C → x.size + c ≤ Bq :=
    fun x c hx hc => hBq ▸ Nat.add_le_add (size_mono hx) hc
  have big : ∀ x, x ≤ 4 * M →
      x ≤ base + v + C * (d * d + 1) * (v + (w + e + 6) ^ 3) := fun x hx => by
    have : 100 * (d * d + 1) * (w + e + 6) ^ 3 ≤ C * (d * d + 1) * (v + (w + e + 6) ^ 3) :=
      (hXM 100).trans (hX1 100 (by omega))
    have e3 : 100 * (d * d + 1) * (w + e + 6) ^ 3 = 100 * M := by rw [← hM]; ring
    omega
  have hS : StableM (fun mm => HeapAt mm a (encAP P)) := (hmono_heapAt _ _).stableM
  unfold guardP
  have c0 := pt_call_w5u (L := [(base : ℤ), (w : ℤ), (e : ℤ), (sel : ℤ), (d : ℤ), (v : ℤ), (a : ℤ)])
    (Q := fun mm => HeapAt mm a (encAP P)) hc [.var 0, .var 1, .var 2, .var 4, .var 5, .var 6] rfl
    (by simp [Atom.WS]) (fun mm hq => ⟨by simp [argVals, Atom.ev], hq⟩) (fun _ _ => rfl)
  have hc0B : max ((base + v + Cc * (d * d + 1) * (v + (w + e + 6) ^ 3)).size + Cc)
      (argsLmax [.var 0, .var 1, .var 2, .var 4, .var 5, .var 6]) ≤ Bq := by
    simp only [argsLmax, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Atom.lmax]
    exact max_le (hBC _ _ (by have := hX1 Cc (by omega); omega) (by omega)) (by omega)
  refine pt_mono (pt_seq (W₂ := Cf * (d * d + 1) * (w + e + 6) ^ 3 + 7 * 1 +
      (2 + (Cl * (d * d + 1) * (w + e + 6) ^ 3 + 7 * 1 + (2 + (2 * 3 + (1 + (1 + (1 +
        (Cr * (d * (d * 2) + 1) * ((e + 4) + 1) + 7 * (d * (d * 2) * (e + 4)) +
          (2 + 11 * (d * (d * 2) * (e + 4))) + 10)))))) + 10)) + 10) (B₂ := Bq) hS c0 ?_)
    harith (max_le hc0B le_rfl)
  have c1 := pt_call_w5u (L := [(base : ℤ), (w : ℤ), (e : ℤ), (sel : ℤ), (d : ℤ), (v : ℤ), (a : ℤ)])
    (Q := fun mm => HeapAt mm a (encAP P)) hf [.var 0, .var 4, .var 1, .var 2] rfl
    (by simp [Atom.WS]) (fun _ _ => by simp [argVals, Atom.ev]) (fun _ _ => rfl)
  refine pt_mono (pt_mat_w5u (WB := 2 + (Cl * (d * d + 1) * (w + e + 6) ^ 3 + 7 * 1 + (2 + (2 * 3 + (1 + (1 + (1 +
        (Cr * (d * (d * 2) + 1) * ((e + 4) + 1) + 7 * (d * (d * 2) * (e + 4)) +
          (2 + 11 * (d * (d * 2) * (e + 4))) + 10)))))) + 10)) (BB := Bq)
    (hmono_heapAt _ _) c1 (fun af => ?_)) le_rfl ?_
  rotate_left
  · simp only [argsLmax, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Atom.lmax]
    exact max_le (max_le (hBC _ _ (by have := hXM Cf; have := hX1 Cf (by omega); omega) (by omega))
      (by omega)) le_rfl
  refine pt_hget (.var 9) (by simp [Atom.WS]) (x := (fl : ℤ)) (fun mm hq => ?_) (fun mm hq => ?_) ?_
  · have h := hq.2.2 0 (by simp)
    simpa [Atom.ev] using h
  · have h := hq.2.1
    simp [Atom.ev] at h ⊢; omega
  have c2 := pt_call_w5u (L := [(base : ℤ), (w : ℤ), (e : ℤ), (sel : ℤ), (d : ℤ), (v : ℤ), (a : ℤ)] ++
      [(([(fl : ℤ)]).length : ℤ), ((af + ([(fl : ℤ)]).length : ℕ) : ℤ), (af : ℤ)] ++ [(fl : ℤ)])
    (Q := fun mm => HeapAt mm a (encAP P) ∧ HeapAt mm af [(fl : ℤ)]) hl [.var 0, .var 1, .var 2, .var 4] rfl
    (by simp [Atom.WS]) (fun _ _ => by simp [argVals, Atom.ev]) (fun _ _ => rfl)
  refine pt_mono (pt_mat_w5u (WB := 2 + (2 * 3 + (1 + (1 + (1 +
        (Cr * (d * (d * 2) + 1) * ((e + 4) + 1) + 7 * (d * (d * 2) * (e + 4)) +
          (2 + 11 * (d * (d * 2) * (e + 4))) + 10)))))) (BB := Bq)
    (hmono_and (hmono_heapAt _ _) (hmono_heapAt _ _)) c2 (fun al => ?_)) le_rfl ?_
  rotate_left
  · simp only [argsLmax, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Atom.lmax]
    exact max_le (max_le (hBC _ _ (by have := hXM Cl; have := hX1 Cl (by omega); omega) (by omega))
      (by omega)) le_rfl
  refine pt_hget (.var 13) (by simp [Atom.WS]) (x := (lv : ℤ)) (fun mm hq => ?_) (fun mm hq => ?_) ?_
  · have h := hq.2.2 0 (by simp)
    simpa [Atom.ev] using h
  · have h := hq.2.1
    simp [Atom.ev] at h ⊢; omega
  have hS2 : StableM (fun mm => (HeapAt mm a (encAP P) ∧ HeapAt mm af [(fl : ℤ)]) ∧ HeapAt mm al [(lv : ℤ)]) :=
    (hmono_and (hmono_and (hmono_heapAt _ _) (hmono_heapAt _ _)) (hmono_heapAt _ _)).stableM
  refine pt_mono (pt_seq (W₂ := 1 + (1 + (1 + (Cr * (d * (d * 2) + 1) * ((e + 4) + 1) + 7 * (d * (d * 2) * (e + 4)) +
          (2 + 11 * (d * (d * 2) * (e + 4))) + 10)))) (B₂ := Bq) hS2
      (pt_outs [.lit 2, .var 3, .var 10] (by simp [Atom.WS])) ?_) (le_of_eq rfl)
    (max_le (by simp only [argsLmax, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Atom.lmax]; rw [← hBq]; simp; omega) le_rfl)
  have hB2 : 2 ≤ Bq := by rw [← hBq]; have := Nat.le_add_left 100 (Cc + Cf + Cl + 4 * Cr); omega
  refine pt_bind .add (.var 2) (.lit 4) (by simp [Atom.WS]) (by simp [Atom.WS])
    (x := ((e + 4 : ℕ) : ℤ)) (by simp [Atom.ev, Op.app]) ?_
    (fun Z mm hZ _ _ _ _ => by have := hsz Z (e + 4) hZ (big _ (by linarith [s5, Nat.zero_le (d * d)])); rw [Int.natAbs_natCast]; exact this)
  refine pt_bind .mul (.var 4) (.var 4) (by simp [Atom.WS]) (by simp [Atom.WS])
    (x := ((d * d : ℕ) : ℤ)) (by simp [Atom.ev, Op.app]) ?_
    (fun Z mm hZ _ _ _ _ => by have := hsz Z (d * d) hZ (big _ (by linarith [s5, Nat.zero_le (d * d)])); rw [Int.natAbs_natCast]; exact this)
  refine pt_bind .mul (.var 16) (.lit 2) (by simp [Atom.WS]) (by simp [Atom.WS])
    (x := ((d * (d * 2) : ℕ) : ℤ)) (by simp [Atom.ev, Op.app]; ring) ?_
    (fun Z mm hZ _ _ _ _ => by have := hsz Z (d * (d * 2)) hZ (big _ (by linarith [s1])); rw [Int.natAbs_natCast]; exact this)
  have c3 := pt_call_w5u (L := [(base : ℤ), (w : ℤ), (e : ℤ), (sel : ℤ), (d : ℤ), (v : ℤ), (a : ℤ)] ++
      [(([(fl : ℤ)]).length : ℤ), ((af + ([(fl : ℤ)]).length : ℕ) : ℤ), (af : ℤ)] ++ [(fl : ℤ)] ++
      [(([(lv : ℤ)]).length : ℤ), ((al + ([(lv : ℤ)]).length : ℕ) : ℤ), (al : ℤ)] ++ [(lv : ℤ)] ++
      [((e + 4 : ℕ) : ℤ)] ++ [((d * d : ℕ) : ℤ)] ++ [((d * (d * 2) : ℕ) : ℤ)])
    (Q := fun mm => (HeapAt mm a (encAP P) ∧ HeapAt mm af [(fl : ℤ)]) ∧ HeapAt mm al [(lv : ℤ)]) hr
    [.var 17, .var 5, .var 15, .var 6] rfl (by simp [Atom.WS])
    (fun mm hq => ⟨by simp [argVals, Atom.ev], by have h := encAP_words P; rw [show WiredArrayCap.N d = d * (d * 2) from rfl] at h; rw [← h]; exact hq.1.1⟩) (fun _ _ => rfl)
  refine pt_mono (pt_mat_w5u (WB := 2 + 11 * (d * (d * 2) * (e + 4))) (BB := Bq)
    (hmono_and (hmono_and (hmono_heapAt _ _) (hmono_heapAt _ _)) (hmono_heapAt _ _)) c3 (fun ar => ?_))
    (by rw [lvr]) ?_
  · refine andLoop_pt _ 21 20 14 18 (by simp) (by simp) (by simp) (by simp) ar lv (d * (d * 2) * (e + 4))
      (by simp) (by simp) (by simp [lvr]) _ _
      (hmono_and (hmono_and (hmono_and (hmono_heapAt _ _) (hmono_heapAt _ _)) (hmono_heapAt _ _))
        (hmono_heapAt _ _)).stableM (fun mm hq => hq.2) (le_of_eq lpins.symm) Bq hB2
  · simp only [argsLmax, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Atom.lmax]
    have hb4 : d * (d * 2) + (e + 4) + 1 ≤ 4 * M := by linarith [s1, s5, Nat.zero_le (d * d)]
    have h100 : 100 * M ≤ C * (d * d + 1) * (v + (w + e + 6) ^ 3) := by
      have := (hXM 100).trans (hX1 100 (by omega))
      have e3 : 100 * (d * d + 1) * (w + e + 6) ^ 3 = 100 * M := by rw [← hM]; ring
      omega
    exact max_le (max_le (hBC _ _ (by omega) (by omega)) (by simp [])) le_rfl

theorem guard_twin_ns : ∃ (T : LProg) (C : ℕ), ∀ (base w e sel d v : ℕ) (P : ArrayPins d) (a : ℕ),
    (∀ x y k, (P x y k).length = v) →
    IsTwin T 7 (fun xs mm => xs = [(base : ℤ), (w : ℤ), (e : ℤ), (sel : ℤ), (d : ℤ), (v : ℤ), (a : ℤ)] ∧
        HeapAt mm a (encAP P))
      (fun _ _ => encGtL (WiredScreenGuard.gs base w e sel P))
      (fun _ => C * (d * d + 1) * (v + (w + e + 6) ^ 3))
      (fun _ => (base + v + C * (d * d + 1) * (v + (w + e + 6) ^ 3)).size + C) := by
  obtain ⟨Tc, Cc, hc⟩ := cap_twin_pf_concrete
  obtain ⟨Tf, Cf, hf⟩ := capFlag_twin_pf_concrete
  obtain ⟨Tl, Cl, hl⟩ := guardLive_twin_pf
  obtain ⟨Tr, Cr, hr⟩ := RowsTwin.resizeTab_twin_concrete
  refine ⟨guardP Tc Tf Tl Tr, Cc + Cf + Cl + 4 * Cr + 100, fun base w e sel d v P a hP => ?_⟩
  have hfw : ∀ q < d * (d * 2), (apWord P q).length = v := by
    intro q hq; have hq' : q < WiredArrayCap.N d := hq; unfold apWord; rw [dite_eq_left hq']; exact hP _ _ _
  have key := guard_pt_ns Tc Tf Tl Tr Cc Cf Cl Cr (Cc + Cf + Cl + 4 * Cr + 100) base w e sel d v a
    (WiredArrayCap.flag base d w e) (WiredScreenGuard.live base w e P) P (WiredArrayCap.gates base w e P) le_rfl
    (hc base w e d v P a hP) (hf base d w e) (hl base w e d P) (hr (d * (d * 2)) v (e + 4) (apWord P) a hfw)
  have e1 : encGtL (WiredScreenGuard.gs base w e sel P) = encGtL (WiredArrayCap.gates base w e P) ++
      ([2, (sel : ℤ), (WiredArrayCap.flag base d w e : ℤ)] ++
        (List.range (d * (d * 2) * (e + 4))).flatMap fun t => [2, (WiredScreenGuard.live base w e P : ℤ),
          ((((List.range (d * (d * 2))).flatMap fun q =>
            WiredScreen.resize (apWord P q) (e + 4)).getD t 0 : ℕ) : ℤ)]) := by
    simp only [WiredScreenGuard.gs, WiredScreenGuard.check, WiredScreenGuard.both, encGtL, List.flatMap_append,
      List.flatMap_cons, List.flatMap_nil, List.append_nil]
    congr 2
    exact encGtL_reset e _ P
  rw [e1]
  exact key

/-- **`guard_twin_of_ns`**: derives the weaker wire-dependent guard twin from `guard_twin_ns`. -/
theorem guard_twin_of_ns : ∃ (T : LProg) (C : ℕ), ∀ (base w e sel d v : ℕ) (P : ArrayPins d) (a : ℕ),
    (∀ x y k, (P x y k).length = v) →
    IsTwin T 7 (fun xs mm => xs = [(base : ℤ), (w : ℤ), (e : ℤ), (sel : ℤ), (d : ℤ), (v : ℤ), (a : ℤ)] ∧
        HeapAt mm a (encAP P))
      (fun _ _ => encGtL (WiredScreenGuard.gs base w e sel P))
      (fun _ => C * (d * d + 1) * (v + (w + e + 6) ^ 3))
      (fun _ => (base + sel + v + C * (d * d + 1) * (v + (w + e + 6) ^ 3)).size + C) := by
  obtain ⟨T, C, h⟩ := guard_twin_ns
  exact ⟨T, C, fun base w e sel d v P a hP => (h base w e sel d v P a hP).mono (fun _ _ _ hp => hp)
    (fun _ _ _ _ => rfl) (fun _ => le_rfl) (fun _ => Nat.add_le_add_right (Nat.size_le_size (by omega)) _)⟩

end FrontTwin

end RandomSubcubic

end LinearQuerySynthesis


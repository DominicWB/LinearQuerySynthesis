import LinearQuerySynthesis.Consistency.SubcubicWriter.W5u.CompFlag

set_option autoImplicit false

/-!
`guardP` and `guard_pt`: guard program and pointwise twin combining the cap, the AND of the selected
wire with the cap flag, and the reset AND per resized pin (`guardLive_twin_pf`, `resizeTab_twin`).
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace FrontTwin

open IBC IBC.LP IBC.LP.TW5 SLC TwinRC HornerTwin OracleRecords RecordRoot ComplexFeedbackInput

/-- The resized pins of the reset, as words in the enumeration order. -/
theorem ofFn_inref_eq {d : ℕ} (V : ℕ) (hV : 0 < V) (P : ArrayPins d) :
    List.ofFn (WiredScreenReset.inref V P) =
      (List.range (WiredArrayCap.N d)).flatMap (fun q => WiredScreen.resize (apWord P q) V) := by
  have hl := flatMap_range_length' (fun q => WiredScreen.resize (apWord P q) V) V (WiredArrayCap.N d)
    (resize_words_len P V)
  apply List.ext_getElem (by rw [List.length_ofFn, hl]; rfl)
  intro t h1 h2
  rw [List.getElem_ofFn]
  have ht : t < WiredArrayCap.N d * V := by
    have := h1; simp only [List.length_ofFn] at this; exact this
  have hq : t / V < WiredArrayCap.N d := (Nat.div_lt_iff_lt_mul hV).mpr ht
  have e1 := flatMap_range_getD' (fun q => WiredScreen.resize (apWord P q) V) V 0 (WiredArrayCap.N d)
    (resize_words_len P V) (t / V) (t % V) hq (Nat.mod_lt _ hV)
  rw [Nat.div_add_mod' t V] at e1
  rw [← List.getD_eq_getElem _ 0 h2, e1]
  simp only [WiredScreenReset.inref, apWord, dite_eq_left hq]
  rfl

/-- One AND of the live wire (variable `iL`) with pin `t` of the heap list at variable `iA`. -/
def andB (k iA iL : ℕ) : LProg :=
  .bind .add (.var iA) (.var k) (.hget (.var (k + 1)) (outs [.lit 2, .var iL, .var (k + 2)]))

theorem andB_pt (E : List ℤ) (iA iL : ℕ) (hA : iA < E.length) (hL : iL < E.length) (a live : ℕ)
    (ea : E.getD iA 0 = a) (el : E.getD iL 0 = live) (l : List ℕ) (Q : Mem → Prop)
    (hQ : ∀ m, Q m → HeapAt m a (encL l)) (t : ℕ) (ht : t < l.length) (Bb : ℕ) (hBb : 2 ≤ Bb) :
    PT (andB E.length iA iL) (E ++ [(t : ℤ)]) Q [2, (live : ℤ), ((l.getD t 0 : ℕ) : ℤ)] 9 Bb := by
  have ga : ∀ l' : List ℤ, (E ++ l').getD iA 0 = a := fun l' => by rw [getD_append_lt hA, ea]
  have gl : ∀ l' : List ℤ, (E ++ l').getD iL 0 = live := fun l' => by rw [getD_append_lt hL, el]
  have gi : ∀ (l' : List ℤ) (j : ℕ), (E ++ l').getD (E.length + j) 0 = l'.getD j 0 :=
    fun l' j => getD_app_len E l' j
  have g0 : ∀ l' : List ℤ, (E ++ l').getD E.length 0 = l'.getD 0 0 := fun l' => getD_app_zero E l'
  refine pt_mono (W := 1 + (2 + 6)) ?_ (by norm_num) le_rfl
  refine pt_bind .add (.var iA) (.var E.length) (by simp only [Atom.WS, List.length_append, List.length_singleton]; omega) (by simp [Atom.WS])
    (x := ((a + t : ℕ) : ℤ)) (by simp only [Atom.ev, Op.app, ga, g0, List.getD_cons_zero]; push_cast; ring)
    ?_ (fun Z m _ _ _ hq h2 => ?_)
  rotate_left
  · have := heapAt_encL_lt' (hQ m hq) ht; simp; omega
  refine pt_hget (.var (E.length + 1)) (by simp [Atom.WS]) (x := ((l.getD t 0 : ℕ) : ℤ))
    (fun m hq => ?_) (fun m hq => ?_) ?_
  · simp only [Atom.ev, List.append_assoc, List.singleton_append, gi, List.getD_cons_succ, List.getD_cons_zero, Int.toNat_natCast]
    exact heapAt_encL_get (hQ m hq) ht
  · simp only [Atom.ev, List.append_assoc, List.singleton_append, gi, List.getD_cons_succ, List.getD_cons_zero, Int.toNat_natCast]
    exact heapAt_encL_lt' (hQ m hq) ht
  exact pt_mono (pt_eq (pt_outs [.lit 2, .var iL, .var (E.length + 2)] (by simp [Atom.WS]; omega))
    (by simp only [List.map_cons, List.map_nil, Atom.ev, List.append_assoc, List.cons_append, List.nil_append, gi, gl, List.getD_cons_succ, List.getD_cons_zero]))
    (by simp) (by simp [argsLmax, Atom.lmax]; omega)

theorem andLoop_pt (E : List ℤ) (k iA iL iC : ℕ) (hk : E.length = k) (hA : iA < E.length)
    (hL : iL < E.length) (hC : iC < E.length) (a live c : ℕ) (ea : E.getD iA 0 = a)
    (el : E.getD iL 0 = live) (ec : E.getD iC 0 = c) (l : List ℕ) (Q : Mem → Prop) (hS : StableM Q)
    (hQ : ∀ m, Q m → HeapAt m a (encL l)) (hc : c ≤ l.length) (Bb : ℕ) (hBb : 2 ≤ Bb) :
    PT (.loop (.var iC) (andB k iA iL)) E Q
      ((List.range c).flatMap fun t => [2, (live : ℤ), ((l.getD t 0 : ℕ) : ℤ)]) (2 + 11 * c) Bb := by
  subst hk
  have h := pt_loop (.var iC) (by simp [Atom.WS]; omega) rfl (C := c)
    (by simp only [Atom.ev, ec, Int.toNat_natCast]) hS
    (by simp [andB, outs, LProg.WS, Atom.WS]; omega)
    (fun t => [2, (live : ℤ), ((l.getD t 0 : ℕ) : ℤ)]) (fun _ => 9) Bb
    (fun t ht => andB_pt E iA iL hA hL a live ea el l Q hQ t (by omega) Bb hBb)
  refine pt_mono h ?_ le_rfl
  simp [Finset.sum_const, Finset.card_range]; omega

/-- The gates of the reset as heap reads. -/
theorem encGtL_reset {d : ℕ} (e live : ℕ) (P : ArrayPins d) :
    encGtL (WiredScreenReset.gates e live P) =
      (List.range (WiredArrayCap.N d * (e + 4))).flatMap fun t => [2, (live : ℤ),
        ((((List.range (WiredArrayCap.N d)).flatMap fun q => WiredScreen.resize (apWord P q) (e + 4)).getD t 0 : ℕ) : ℤ)] := by
  have hpins := ofFn_inref_eq (e + 4) (by omega) P
  have e1 : encGtL (WiredScreenReset.gates e live P) = (List.finRange (WiredScreenReset.N d * (e + 4))).flatMap
      (fun t => encGt (Gt.and live (WiredScreenReset.inref (e + 4) P t))) := by
    simp [WiredScreenReset.gates, encGtL, List.ofFn_eq_map, List.flatMap_map]
  rw [e1, finRange_flatMap']
  refine List.flatMap_congr (fun t ht => ?_)
  have ht' : t < WiredScreenReset.N d * (e + 4) := List.mem_range.mp ht
  rw [dite_eq_left ht']
  have e2 : WiredScreenReset.inref (e + 4) P ⟨t, ht'⟩ =
      ((List.range (WiredArrayCap.N d)).flatMap fun q => WiredScreen.resize (apWord P q) (e + 4)).getD t 0 := by
    rw [← hpins, List.getD_eq_getElem _ _ (by simpa using ht'), List.getElem_ofFn]
  rw [e2]; rfl

/-! ## The guard -/

/-- The program of `guard_twin_ns`: the cap; the flag and the live wire to variables; the AND of the
selected wire with the flag; the resized pins to the heap; one AND per pin. -/
def guardP (Tc Tf Tl Tr : LProg) : LProg :=
  .seq (Tc.call 6 7 [.var 0, .var 1, .var 2, .var 4, .var 5, .var 6])
    (matP 7 (shiftP (Tf.call 4 7 [.var 0, .var 4, .var 1, .var 2]) 7 1)
      (.hget (.var 9)
        (matP 11 (shiftP (Tl.call 4 11 [.var 0, .var 1, .var 2, .var 4]) 11 1)
          (.hget (.var 13)
            (.seq (outs [.lit 2, .var 3, .var 10])
              (.bind .add (.var 2) (.lit 4) (.bind .mul (.var 4) (.var 4) (.bind .mul (.var 16) (.lit 2)
                (matP 18 (shiftP (Tr.call 4 18 [.var 17, .var 5, .var 15, .var 6]) 18 1)
                  (.loop (.var 18) (andB 21 20 14)))))))))))

theorem guard_arith (Cc Cf Cl Cr d w e v : ℕ) :
    Cc * (d * d + 1) * (v + (w + e + 6) ^ 3) + (Cf * (d * d + 1) * (w + e + 6) ^ 3 + 7 * 1 +
      (2 + (Cl * (d * d + 1) * (w + e + 6) ^ 3 + 7 * 1 + (2 + (2 * 3 + (1 + (1 + (1 +
        (Cr * (d * (d * 2) + 1) * ((e + 4) + 1) + 7 * (d * (d * 2) * (e + 4)) +
          (2 + 11 * (d * (d * 2) * (e + 4))) + 10)))))) + 10)) + 10) ≤
    (Cc + Cf + Cl + 4 * Cr + 100) * (d * d + 1) * (v + (w + e + 6) ^ 3) := by
  obtain ⟨s1, s2, s3, s4, s5⟩ := cap_sizes d w e
  generalize hX : (d * d + 1) * (v + (w + e + 6) ^ 3) = X
  generalize hM : (d * d + 1) * (w + e + 6) ^ 3 = M at s1 s2 s3 s4 s5
  have hMX : M ≤ X := by rw [← hM, ← hX]; exact Nat.mul_le_mul_left _ (by omega)
  have e1 : ∀ c, c * (d * d + 1) * (v + (w + e + 6) ^ 3) = c * X := fun c => by rw [← hX]; ring
  have e2 : ∀ c, c * (d * d + 1) * (w + e + 6) ^ 3 = c * M := fun c => by rw [← hM]; ring
  rw [e1, e1, e2, e2]
  have hNe : d * (d * 2) * (e + 4) ≤ 2 * M := by
    have : d * (d * 2) * (e + 4) ≤ d * (d * 2) * (w + e + 5) := Nat.mul_le_mul_left _ (by omega)
    omega
  have hR : Cr * (d * (d * 2) + 1) * ((e + 4) + 1) ≤ 2 * (Cr * M) := by
    calc Cr * (d * (d * 2) + 1) * ((e + 4) + 1) ≤ Cr * ((d * (d * 2) + 1) * ((w + e + 5) + 1) ^ 3) := by
          rw [Nat.mul_assoc]; apply Nat.mul_le_mul_left
          calc (d * (d * 2) + 1) * ((e + 4) + 1) ≤ (d * (d * 2) + 1) * ((w + e + 5) + 1) :=
                Nat.mul_le_mul_left _ (by omega)
            _ ≤ (d * (d * 2) + 1) * ((w + e + 5) + 1) ^ 3 :=
                Nat.mul_le_mul_left _ (Nat.le_self_pow (by omega) _)
      _ ≤ Cr * (2 * M) := Nat.mul_le_mul_left _ s4
      _ = 2 * (Cr * M) := by ring
  have m1 : 1 ≤ M := by omega
  have hf : Cf * M ≤ Cf * X := Nat.mul_le_mul_left _ hMX
  have hl : Cl * M ≤ Cl * X := Nat.mul_le_mul_left _ hMX
  have hr : Cr * M ≤ Cr * X := Nat.mul_le_mul_left _ hMX
  have eC : (Cc + Cf + Cl + 4 * Cr + 100) * X = Cc * X + Cf * X + Cl * X + 4 * (Cr * X) + 100 * X := by ring
  linarith [Nat.zero_le (Cr * X), Nat.zero_le (Cc * X), Nat.zero_le (Cf * X), Nat.zero_le (Cl * X)]

theorem guard_pt (Tc Tf Tl Tr : LProg) (Cc Cf Cl Cr C base w e sel d v a fl lv : ℕ) (P : ArrayPins d)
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
      ((base + sel + v + C * (d * d + 1) * (v + (w + e + 6) ^ 3)).size + C) := by
  have harith := (guard_arith Cc Cf Cl Cr d w e v).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hC))
  obtain ⟨s1, s2, s3, s4, s5⟩ := cap_sizes d w e
  have hMX : (d * d + 1) * (w + e + 6) ^ 3 ≤ (d * d + 1) * (v + (w + e + 6) ^ 3) :=
    Nat.mul_le_mul_left _ (by omega)
  generalize hM : (d * d + 1) * (w + e + 6) ^ 3 = M at s1 s2 s3 s4 s5 hMX
  obtain ⟨Bq, hBq⟩ : ∃ Bq, (base + sel + v + C * (d * d + 1) * (v + (w + e + 6) ^ 3)).size + C = Bq := ⟨_, rfl⟩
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
  have hsz : ∀ Z x, Bq ≤ Z → x ≤ base + sel + v + C * (d * d + 1) * (v + (w + e + 6) ^ 3) → x < 2 ^ Z :=
    fun Z x hZ hx => lt_of_size_le (C := C) (le_trans (Nat.add_le_add_right (size_mono hx) C) (hBq ▸ hZ))
  have hBC : ∀ x c, x ≤ base + sel + v + C * (d * d + 1) * (v + (w + e + 6) ^ 3) → c ≤ C → x.size + c ≤ Bq :=
    fun x c hx hc => hBq ▸ Nat.add_le_add (size_mono hx) hc
  have big : ∀ x, x ≤ 4 * M →
      x ≤ base + sel + v + C * (d * d + 1) * (v + (w + e + 6) ^ 3) := fun x hx => by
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


end FrontTwin

end RandomSubcubic

end LinearQuerySynthesis


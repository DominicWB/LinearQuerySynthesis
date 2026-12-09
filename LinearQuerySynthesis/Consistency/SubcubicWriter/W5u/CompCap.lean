import LinearQuerySynthesis.Consistency.SubcubicWriter.W5y.CapGates
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5u.CompGates

set_option autoImplicit false

/-!
`capP` and `cap_pt`: array-cap program and pointwise twin combining `resizeTab_twin` (in
`WiredArrayCap.enum` / `encAP` order), `ovfGates_twin_pf`, and `link_twin`.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace FrontTwin

open IBC IBC.LP IBC.LP.TW5 SLC TwinRC HornerTwin OracleRecords RecordRoot ComplexFeedbackInput

/-! ## Lists of words in enumeration order -/

-- length lemma for fixed-width flatMap ranges
theorem flatMap_range_length' {α : Type} (g : ℕ → List α) (w : ℕ) :
    ∀ n : ℕ, (∀ j < n, (g j).length = w) → ((List.range n).flatMap g).length = n * w
  | 0, _ => by simp
  | n + 1, hg => by
    rw [List.range_succ, List.flatMap_append, List.length_append, flatMap_range_length' g w n
      (fun i hi => hg i (by omega)), List.flatMap_cons, List.flatMap_nil, List.append_nil, hg n (by omega)]
    ring

theorem flatMap_range_getD' {α : Type} (g : ℕ → List α) (w : ℕ) (d : α) :
    ∀ (n : ℕ), (∀ j < n, (g j).length = w) → ∀ j u, j < n → u < w →
      ((List.range n).flatMap g).getD (j * w + u) d = (g j).getD u d
  | 0, _, _, _, hj, _ => absurd hj (Nat.not_lt_zero _)
  | n + 1, hg, j, u, hj, hu => by
    have hlen := flatMap_range_length' g w n (fun i hi => hg i (by omega))
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rcases Nat.lt_or_ge j n with h | h
    · have hjw : j * w + u < n * w := by
        have : (j + 1) * w ≤ n * w := Nat.mul_le_mul_right _ h
        rw [Nat.succ_mul] at this; omega
      rw [List.getD_append _ _ _ _ (by rw [hlen]; exact hjw),
        flatMap_range_getD' g w d n (fun i hi => hg i (by omega)) j u h hu]
    · have hjn : j = n := by omega
      subst hjn
      rw [List.getD_append_right _ _ _ _ (by rw [hlen]; omega), hlen, Nat.add_sub_cancel_left]

theorem flatMap_range_mul' {α : Type} (g : ℕ → List α) (b : ℕ) :
    ∀ a : ℕ, (List.range (a * b)).flatMap g = (List.range a).flatMap fun i => (List.range b).flatMap fun j => g (i * b + j)
  | 0 => by simp
  | a + 1 => by
    rw [Nat.succ_mul, List.range_add, List.flatMap_append, flatMap_range_mul' g b a, List.range_succ,
      List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.flatMap_map]


theorem finRange_flatMap' {α : Type} (n : ℕ) (g : Fin n → List α) :
    (List.finRange n).flatMap g = (List.range n).flatMap (fun j => if h : j < n then g ⟨j, h⟩ else []) := by
  have e : (List.finRange n).map Fin.val = List.range n := List.ext_getElem (by simp) (fun i h1 h2 => by simp)
  rw [← e, List.flatMap_map]
  exact List.flatMap_congr (fun x _ => by simp [x.2])

/-- **The words of an array of pin words in the enumeration order** `WiredArrayCap.enum`. -/
def apWord {d : ℕ} (P : ArrayPins d) (q : ℕ) : List ℕ :=
  if h : q < WiredArrayCap.N d then
    P ((WiredArrayCap.enum d).symm ⟨q, h⟩).1 ((WiredArrayCap.enum d).symm ⟨q, h⟩).2.1
      ((WiredArrayCap.enum d).symm ⟨q, h⟩).2.2
  else []

theorem enum_val {d : ℕ} (i j : Fin d) (k : Fin 2) :
    ((WiredArrayCap.enum d (i, j, k) : Fin _) : ℕ) = i * (d * 2) + (j * 2 + k) := by
  show ((k : ℕ) + 2 * j) + (d * 2) * i = _
  ring

theorem apWord_at {d : ℕ} (P : ArrayPins d) (i j : Fin d) (k : Fin 2) :
    apWord P (i * (d * 2) + (j * 2 + k)) = P i j k := by
  have hq : (i : ℕ) * (d * 2) + (j * 2 + k) < WiredArrayCap.N d := by
    rw [← enum_val]; exact (WiredArrayCap.enum d (i, j, k)).isLt
  have hs : (WiredArrayCap.enum d).symm ⟨(i : ℕ) * (d * 2) + (j * 2 + k), hq⟩ = (i, j, k) := by
    rw [Equiv.symm_apply_eq]; ext; rw [enum_val]
  unfold apWord
  rw [dite_eq_left hq, hs]

/-- `encAP` lists the words in the enumeration order. -/
theorem encAP_words {d : ℕ} (P : ArrayPins d) :
    encAP P = RowsTwin.encWords (WiredArrayCap.N d) (apWord P) := by
  unfold encAP RowsTwin.encWords
  rw [show WiredArrayCap.N d = d * (d * 2) from rfl, flatMap_range_mul' _ (d * 2) d]
  simp only [encL, List.map_flatMap]
  rw [finRange_flatMap']
  refine List.flatMap_congr (fun i hi => ?_)
  have hi' : i < d := List.mem_range.mp hi
  rw [dite_eq_left hi', finRange_flatMap', flatMap_range_mul' _ 2 d]
  refine List.flatMap_congr (fun j hj => ?_)
  have hj' : j < d := List.mem_range.mp hj
  rw [dite_eq_left hj', finRange_flatMap']
  refine List.flatMap_congr (fun k hk => ?_)
  have hk' : k < 2 := List.mem_range.mp hk
  rw [dite_eq_left hk']
  have := apWord_at P ⟨i, hi'⟩ ⟨j, hj'⟩ ⟨k, hk'⟩
  simp only at this
  rw [this]

theorem resize_words_len {d : ℕ} (P : ArrayPins d) (V : ℕ) :
    ∀ q < WiredArrayCap.N d, (WiredScreen.resize (apWord P q) V).length = V :=
  fun _ _ => WiredScreen.resize_length _ _

/-- The resized pins of the cap, as a list of words in the enumeration order. -/
theorem ofFn_ref_eq {d : ℕ} (w e : ℕ) (P : ArrayPins d) :
    List.ofFn (WiredArrayCap.ref w e P) =
      (List.range (WiredArrayCap.N d)).flatMap (fun q => WiredScreen.resize (apWord P q) (WiredArrayCap.dimW w e)) := by
  set W := WiredArrayCap.dimW w e with hW
  have hWp : 0 < W := by simp [hW, WiredArrayCap.dimW]
  have hl := flatMap_range_length' (fun q => WiredScreen.resize (apWord P q) W) W (WiredArrayCap.N d)
    (resize_words_len P W)
  apply List.ext_getElem (by rw [List.length_ofFn, hl])
  intro t h1 h2
  rw [List.getElem_ofFn]
  have ht : t < WiredArrayCap.N d * W := by simpa using h1
  have hq : t / W < WiredArrayCap.N d := (Nat.div_lt_iff_lt_mul hWp).mpr ht
  have e1 := flatMap_range_getD' (fun q => WiredScreen.resize (apWord P q) W) W 0 (WiredArrayCap.N d)
    (resize_words_len P W) (t / W) (t % W) hq (Nat.mod_lt _ hWp)
  rw [Nat.div_add_mod' t W] at e1
  rw [← List.getD_eq_getElem _ 0 h2, e1]
  simp only [WiredArrayCap.ref, apWord, dite_eq_left hq]
  rfl

/-! ## The overflow test reads earlier wires -/

theorem ovf_vars (W cap : ℕ) : ∀ n t, n ≤ t → (WiredOverflow.expr W cap n).VarsLt t
  | 0, _, _ => trivial
  | n + 1, t, h => ⟨ovf_vars W cap n t (by omega), by
      simp [WiredOverflow.single, WExp.geZ, WExp.VarsLt]; omega⟩

theorem ovf_reads (W cap n : ℕ) (hW : 1 ≤ W) : ∀ g ∈ WiredOverflow.gates W cap n,
    g.Reads (n * W + (WiredOverflow.gates W cap n).length) := by
  have hok : LetsOK [WiredOverflow.expr W cap n] n := by
    intro j hj; simp at hj; subst hj; simpa using ovf_vars W cap n n le_rfl
  exact wcirc_reads hW (wwf_lets hok)

/-! ## Arithmetic of the cap's work -/

theorem cap_arith (Cr Co Cl d w e v g : ℕ)
    (hg : 3 * g ≤ Co * (d * (d * 2) + 1) * ((w + e + 5) + 1) ^ 2) :
    1 + (1 + (1 + (1 + (Cr * (d * (d * 2) + 1) * ((w + e + 5) + 1) + 7 * (d * (d * 2) * (w + e + 5)) +
      (Co * (d * (d * 2) + 1) * ((w + e + 5) + 1) ^ 2 + 7 * (3 * g) +
        (1 + Cl * (d * (d * 2) * (w + e + 5) + g + 1)) + 10) + 10)))) ≤
    (2 * Cr + 16 * Co + 3 * Cl + 2 * Cl * Co + 50) * (d * d + 1) * (v + (w + e + 6) ^ 3) := by
  generalize hA : d * d + 1 = A
  generalize hU : w + e + 6 = U
  have hN1 : d * (d * 2) + 1 ≤ 2 * A := by rw [← hA]; nlinarith
  have hNU : d * (d * 2) * (w + e + 5) ≤ 2 * (A * U) := by
    rw [← hA, ← hU]; nlinarith [Nat.zero_le (d * d * (w + e + 5))]
  have hU1 : 1 ≤ U := by omega
  have hA1 : 1 ≤ A := by omega
  have hUU : (w + e + 5) + 1 = U := by omega
  try rw [hUU] at hg
  obtain ⟨M, hM⟩ : ∃ M, M = A * U ^ 3 := ⟨_, rfl⟩
  have m1 : A * U ≤ M := by
    rw [hM]; exact Nat.mul_le_mul_left _ (by nlinarith [Nat.pow_le_pow_right hU1 (show 1 ≤ 3 by omega)])
  have m2 : A * U ^ 2 ≤ M := by rw [hM]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hU1 (by omega))
  have m0 : 1 ≤ M := by rw [hM]; nlinarith [Nat.one_le_pow 3 U hU1]
  have t1 : Cr * (d * (d * 2) + 1) * U ≤ 2 * (Cr * M) := by
    calc Cr * (d * (d * 2) + 1) * U ≤ Cr * (2 * A) * U := by gcongr
      _ = 2 * (Cr * (A * U)) := by ring
      _ ≤ 2 * (Cr * M) := by gcongr
  have t2 : 7 * (d * (d * 2) * (w + e + 5)) ≤ 14 * M := by linarith [hNU, m1]
  have t3 : Co * (d * (d * 2) + 1) * U ^ 2 ≤ 2 * (Co * M) := by
    calc Co * (d * (d * 2) + 1) * U ^ 2 ≤ Co * (2 * A) * U ^ 2 := by gcongr
      _ = 2 * (Co * (A * U ^ 2)) := by ring
      _ ≤ 2 * (Co * M) := by gcongr
  have t5 : Cl * (d * (d * 2) * (w + e + 5) + g + 1) ≤ 2 * (Cl * M) + 2 * (Cl * (Co * M)) + Cl * M := by
    calc Cl * (d * (d * 2) * (w + e + 5) + g + 1) ≤ Cl * (2 * M + 2 * (Co * M) + M) :=
          Nat.mul_le_mul_left Cl (by linarith [hNU, m1, m0, hg, t3])
      _ = 2 * (Cl * M) + 2 * (Cl * (Co * M)) + Cl * M := by ring
  have hfin : (2 * Cr + 16 * Co + 3 * Cl + 2 * Cl * Co + 50) * M ≤
      (2 * Cr + 16 * Co + 3 * Cl + 2 * Cl * Co + 50) * A * (v + U ^ 3) := by
    rw [hM, Nat.mul_assoc (2 * Cr + 16 * Co + 3 * Cl + 2 * Cl * Co + 50) A]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left A (show U ^ 3 ≤ v + U ^ 3 by omega))
  have hgM : g ≤ 2 * (Co * M) := by linarith [hg, t3]
  have e2 : (2 * Cr + 16 * Co + 3 * Cl + 2 * Cl * Co + 50) * M =
      2 * (Cr * M) + 16 * (Co * M) + 3 * (Cl * M) + 2 * (Cl * (Co * M)) + 50 * M := by ring
  linarith [t1, t2, t3, hgM, t5, hfin, e2, m0]

theorem cap_fit_arith (Cr Co Cl d w e v g : ℕ)
    (hg : 3 * g ≤ Co * (d * (d * 2) + 1) * ((w + e + 5) + 1) ^ 2) :
    d * (d * 2) + (w + e + 5) + e + 2 + d * (d * 2) * (w + e + 5) + g + d * d ≤
    (2 * Cr + 16 * Co + 3 * Cl + 2 * Cl * Co + 50) * (d * d + 1) * (v + (w + e + 6) ^ 3) := by
  generalize hA : d * d + 1 = A
  generalize hU : w + e + 6 = U
  have hN1 : d * (d * 2) + 1 ≤ 2 * A := by rw [← hA]; nlinarith
  have hNU : d * (d * 2) * (w + e + 5) ≤ 2 * (A * U) := by
    rw [← hA, ← hU]; nlinarith [Nat.zero_le (d * d * (w + e + 5))]
  have hU1 : 1 ≤ U := by omega
  have hA1 : 1 ≤ A := by omega
  have hUU : (w + e + 5) + 1 = U := by omega
  try rw [hUU] at hg
  obtain ⟨M, hM⟩ : ∃ M, M = A * U ^ 3 := ⟨_, rfl⟩
  have m1 : A * U ≤ M := by
    rw [hM]; exact Nat.mul_le_mul_left _ (by nlinarith [Nat.pow_le_pow_right hU1 (show 1 ≤ 3 by omega)])
  have m2 : A * U ^ 2 ≤ M := by rw [hM]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hU1 (by omega))
  have mA : A ≤ A * U := Nat.le_mul_of_pos_right _ (by omega)
  have mU : U ≤ A * U := Nat.le_mul_of_pos_left _ (by omega)
  have t3 : Co * (d * (d * 2) + 1) * U ^ 2 ≤ 2 * (Co * M) := by
    calc Co * (d * (d * 2) + 1) * U ^ 2 ≤ Co * (2 * A) * U ^ 2 := by gcongr
      _ = 2 * (Co * (A * U ^ 2)) := by ring
      _ ≤ 2 * (Co * M) := by gcongr
  have hgM : g ≤ 2 * (Co * M) := by linarith [hg, t3]
  have hdd : d * d < A := by omega
  have hfin : (2 * Cr + 16 * Co + 3 * Cl + 2 * Cl * Co + 50) * M ≤
      (2 * Cr + 16 * Co + 3 * Cl + 2 * Cl * Co + 50) * A * (v + U ^ 3) := by
    rw [hM, Nat.mul_assoc (2 * Cr + 16 * Co + 3 * Cl + 2 * Cl * Co + 50) A]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left A (show U ^ 3 ≤ v + U ^ 3 by omega))
  have e2 : (2 * Cr + 16 * Co + 3 * Cl + 2 * Cl * Co + 50) * M =
      2 * (Cr * M) + 16 * (Co * M) + 3 * (Cl * M) + 2 * (Cl * (Co * M)) + 50 * M := by ring
  linarith [hN1, hNU, m1, hgM, hfin, e2, mA, mU, hdd, Nat.zero_le (Cr * M), Nat.zero_le (Cl * M),
    Nat.zero_le (Cl * (Co * M))]

/-! ## The cap -/

/-- The program of `cap_twin_pf_concrete`: `W' = w + e + 5`, `N = 2 d²`, the resized words and the overflow test to
the heap, the link. -/
def capP (Tr To Tl : LProg) : LProg :=
  .bind .add (.var 1) (.var 2) (.bind .add (.var 6) (.lit 5) (.bind .mul (.var 3) (.var 3)
    (.bind .mul (.var 8) (.lit 2)
      (matP 10 (shiftP (Tr.call 4 10 [.var 9, .var 4, .var 7, .var 5]) 10 1)
        (matP 13 (shiftP (To.call 3 13 [.var 7, .var 2, .var 9]) 13 1)
          (.bind .div (.var 13) (.lit 3) (Tl.call 5 17 [.var 0, .var 12, .var 10, .var 15, .var 16])))))))

theorem cap_pt (Tr To Tl : LProg) (Cr Co Cl base w e d v a : ℕ) (f : ℕ → List ℕ) (gs : List Gt)
    (hr : IsTwin Tr 4 (fun xs mm => xs = [((d * (d * 2) : ℕ) : ℤ), (v : ℤ), ((w + e + 5 : ℕ) : ℤ), (a : ℤ)] ∧
        HeapAt mm a (RowsTwin.encWords (d * (d * 2)) f))
      (fun _ _ => RowsTwin.encWords (d * (d * 2)) fun q => WiredScreen.resize (f q) (w + e + 5))
      (fun _ => Cr * (d * (d * 2) + 1) * ((w + e + 5) + 1))
      (fun _ => (d * (d * 2) + v + (w + e + 5) + 1).size + Cr))
    (ho : IsTwin To 3 (fun xs _ => xs = [((w + e + 5 : ℕ) : ℤ), (e : ℤ), ((d * (d * 2) : ℕ) : ℤ)])
      (fun _ _ => encGtL gs) (fun _ => Co * (d * (d * 2) + 1) * ((w + e + 5) + 1) ^ 2)
      (fun _ => ((w + e + 5) + e + d * (d * 2) + 2).size + Co))
    (hl : ∀ aP aG : ℕ, IsTwin Tl 5 (fun xs mm => xs = [(base : ℤ), (aP : ℤ),
          (((List.range (d * (d * 2))).flatMap fun q => WiredScreen.resize (f q) (w + e + 5)).length : ℤ),
          (aG : ℤ), (gs.length : ℤ)] ∧
        HeapAt mm aP (encL ((List.range (d * (d * 2))).flatMap fun q => WiredScreen.resize (f q) (w + e + 5))) ∧
        HeapAt mm aG (encGtL gs))
      (fun _ _ => encGtL (WiredProduct.link base
        ((List.range (d * (d * 2))).flatMap fun q => WiredScreen.resize (f q) (w + e + 5)) gs))
      (fun _ => Cl * (((List.range (d * (d * 2))).flatMap fun q => WiredScreen.resize (f q) (w + e + 5)).length +
        gs.length + 1))
      (fun _ => (base + (d * (d * 2) * (w + e + 5) + gs.length)).size + Cl))
    (hg : 3 * gs.length ≤ Co * (d * (d * 2) + 1) * ((w + e + 5) + 1) ^ 2) :
    PT (capP Tr To Tl) [(base : ℤ), (w : ℤ), (e : ℤ), (d : ℤ), (v : ℤ), (a : ℤ)]
      (fun mm => HeapAt mm a (RowsTwin.encWords (d * (d * 2)) f))
      (encGtL (WiredProduct.link base
        ((List.range (d * (d * 2))).flatMap fun q => WiredScreen.resize (f q) (w + e + 5)) gs))
      ((2 * Cr + 16 * Co + 3 * Cl + 2 * Cl * Co + 50) * (d * d + 1) * (v + (w + e + 6) ^ 3))
      ((base + v + (2 * Cr + 16 * Co + 3 * Cl + 2 * Cl * Co + 50) * (d * d + 1) * (v + (w + e + 6) ^ 3)).size +
        (2 * Cr + 16 * Co + 3 * Cl + 2 * Cl * Co + 50)) := by
  have harith := cap_arith Cr Co Cl d w e v gs.length hg
  have hfit := cap_fit_arith Cr Co Cl d w e v gs.length hg
  generalize hCdef : 2 * Cr + 16 * Co + 3 * Cl + 2 * Cl * Co + 50 = C at harith hfit ⊢
  generalize hX : C * (d * d + 1) * (v + (w + e + 6) ^ 3) = X at harith hfit ⊢
  generalize hBq : (base + v + X).size + C = Bq
  set g := gs.length with hgdef
  set N := d * (d * 2) with hN
  set W' := w + e + 5 with hW'
  set pins := (List.range N).flatMap fun q => WiredScreen.resize (f q) W' with hpins
  have lpins : pins.length = N * W' := flatMap_range_length' _ W' N (fun _ _ => WiredScreen.resize_length _ _)
  have hsz : ∀ Z x, Bq ≤ Z → x ≤ base + v + X → x < 2 ^ Z := fun Z x hZ hx =>
    lt_of_size_le (C := C) (le_trans (Nat.add_le_add_right (size_mono hx) C) (hBq ▸ hZ))
  have hBC : ∀ x c, x ≤ base + v + X → c ≤ C → x.size + c ≤ Bq :=
    fun x c hx hc => hBq ▸ Nat.add_le_add (size_mono hx) hc
  have lvr : (RowsTwin.encWords N fun q => WiredScreen.resize (f q) W').length = N * W' := by
    simp only [RowsTwin.encWords, encL, List.length_map]; exact lpins
  have lvp : (encGtL gs).length = 3 * g := encGtL_len gs
  have Cbig : 50 ≤ C := by omega
  unfold capP
  have c1 := pt_call_w5u (L := [(base : ℤ), (w : ℤ), (e : ℤ), (d : ℤ), (v : ℤ), (a : ℤ)] ++ [((w + e : ℕ) : ℤ)] ++
      [((W' : ℕ) : ℤ)] ++ [((d * d : ℕ) : ℤ)] ++ [((N : ℕ) : ℤ)])
    (Q := fun mm => HeapAt mm a (RowsTwin.encWords N f)) hr [.var 9, .var 4, .var 7, .var 5] rfl
    (by simp [Atom.WS]) (fun mm hq => ⟨by simp [argVals, Atom.ev], hq⟩) (fun _ _ => rfl)
  refine pt_mono (W := 1 + (1 + (1 + (1 + (Cr * (N + 1) * (W' + 1) + 7 * (N * W') +
      (Co * (N + 1) * (W' + 1) ^ 2 + 7 * (3 * g) + (1 + Cl * (N * W' + g + 1)) + 10) + 10))))) (B := Bq)
    ?_ harith le_rfl
  refine pt_bind .add (.var 1) (.var 2) (by simp [Atom.WS]) (by simp [Atom.WS])
    (x := ((w + e : ℕ) : ℤ)) (by simp only [Atom.ev, Op.app, List.getD_cons_succ, List.getD_cons_zero]; push_cast; ring) ?_
    (fun Z mm hZ _ _ _ _ => by have := hsz Z (w + e) hZ (by omega); simp; omega)
  refine pt_bind .add (.var 6) (.lit 5) (by simp [Atom.WS]) (by simp [Atom.WS])
    (x := ((W' : ℕ) : ℤ)) (by simp only [Atom.ev, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero, hW']; push_cast; ring) ?_
    (fun Z mm hZ _ _ _ _ => by have := hsz Z W' hZ (by omega); simp; omega)
  refine pt_bind .mul (.var 3) (.var 3) (by simp [Atom.WS]) (by simp [Atom.WS])
    (x := ((d * d : ℕ) : ℤ)) (by simp only [Atom.ev, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero]; push_cast; ring) ?_
    (fun Z mm hZ _ _ _ _ => by have := hsz Z (d * d) hZ (by omega); simp; omega)
  refine pt_bind .mul (.var 8) (.lit 2) (by simp [Atom.WS]) (by simp [Atom.WS])
    (x := ((N : ℕ) : ℤ)) (by simp only [Atom.ev, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero, hN]; push_cast; ring) ?_
    (fun Z mm hZ _ _ _ _ => by have := hsz Z N hZ (by omega); simp; omega)
  refine pt_mono (pt_mat_w5u (WB := Co * (N + 1) * (W' + 1) ^ 2 + 7 * (encGtL gs).length +
      (1 + Cl * (pins.length + g + 1)) + 10) (BB := Bq) (hmono_heapAt _ _) c1 (fun ar => ?_))
    (by rw [lvr, lvp, lpins]) ?_
  · have c2 := pt_call_w5u (L := [(base : ℤ), (w : ℤ), (e : ℤ), (d : ℤ), (v : ℤ), (a : ℤ)] ++ [((w + e : ℕ) : ℤ)] ++
        [((W' : ℕ) : ℤ)] ++ [((d * d : ℕ) : ℤ)] ++ [((N : ℕ) : ℤ)] ++
        [((RowsTwin.encWords N fun q => WiredScreen.resize (f q) W').length : ℤ),
          ((ar + (RowsTwin.encWords N fun q => WiredScreen.resize (f q) W').length : ℕ) : ℤ), (ar : ℤ)])
      (Q := fun mm => HeapAt mm a (RowsTwin.encWords N f) ∧
        HeapAt mm ar (RowsTwin.encWords N fun q => WiredScreen.resize (f q) W')) ho
      [.var 7, .var 2, .var 9] rfl (by simp [Atom.WS]) (fun _ _ => by simp [argVals, Atom.ev]) (fun _ _ => rfl)
    refine pt_mono (pt_mat_w5u (WB := 1 + Cl * (pins.length + g + 1)) (BB := Bq)
      (hmono_and (hmono_heapAt _ _) (hmono_heapAt _ _)) c2 (fun ag => ?_)) (le_of_eq rfl) ?_
    · refine pt_bind .div (.var 13) (.lit 3) (by simp [Atom.WS]) (by simp [Atom.WS])
        (x := (g : ℤ)) (by simp only [Atom.ev, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero, lvp]; push_cast; omega) ?_
        (fun Z mm hZ _ _ _ _ => by have := hsz Z g hZ (by omega); simp; omega)
      have c3 := pt_call_w5u (L := [(base : ℤ), (w : ℤ), (e : ℤ), (d : ℤ), (v : ℤ), (a : ℤ)] ++ [((w + e : ℕ) : ℤ)] ++
          [((W' : ℕ) : ℤ)] ++ [((d * d : ℕ) : ℤ)] ++ [((N : ℕ) : ℤ)] ++
          [((RowsTwin.encWords N fun q => WiredScreen.resize (f q) W').length : ℤ),
            ((ar + (RowsTwin.encWords N fun q => WiredScreen.resize (f q) W').length : ℕ) : ℤ), (ar : ℤ)] ++
          [((encGtL gs).length : ℤ), ((ag + (encGtL gs).length : ℕ) : ℤ), (ag : ℤ)] ++ [(g : ℤ)])
        (Q := fun mm => (HeapAt mm a (RowsTwin.encWords N f) ∧
          HeapAt mm ar (RowsTwin.encWords N fun q => WiredScreen.resize (f q) W')) ∧ HeapAt mm ag (encGtL gs))
        (hl ar ag) [.var 0, .var 12, .var 10, .var 15, .var 16] rfl (by simp [Atom.WS])
        (fun mm hq => ⟨by simp [argVals, Atom.ev, lvr, lpins], hq.1.2, hq.2⟩) (fun _ _ => rfl)
      refine pt_mono c3 (le_of_eq rfl) ?_
      simp only [argsLmax, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Atom.lmax]
      exact max_le (hBC _ _ (by omega) (by omega)) (Nat.zero_le _)
    · simp only [argsLmax, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Atom.lmax]
      exact max_le (max_le (hBC _ _ (by omega) (by omega)) (Nat.zero_le _)) le_rfl
  · simp only [argsLmax, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Atom.lmax]
    exact max_le (max_le (hBC _ _ (by omega) (by omega)) (Nat.zero_le _)) le_rfl


end FrontTwin

end RandomSubcubic

end LinearQuerySynthesis


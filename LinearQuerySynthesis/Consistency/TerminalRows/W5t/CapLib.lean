import LinearQuerySynthesis.Consistency.Candidates.W5k.G1aLib
import LinearQuerySynthesis.Consistency.TerminalPrep.TwinRC.Kit
import LinearQuerySynthesis.Consistency.TerminalRows.W5p.FRLib
import LinearQuerySynthesis.Gen.QOracleC
import LinearQuerySynthesis.Consistency.TerminalRows.W5t.Rows
import LinearQuerySynthesis.Consistency.TerminalRows.W5t.Tag
set_option autoImplicit false

/-! Supporting definitions and lemmas (`WcSpec`, `LinkSpec`, `OutSpec`, `capBlk`, `opd_expr`, `size_single`, ...). -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace GuardTwin

open IBC IBC.LP IBC.LP.TW5 SLC TwinRC

/-! ## Section definitions (`WcSpec`, `LinkSpec`, `OutSpec`) -/

/-- `GateTwin.wcircLets_twin`, for a given program and constant. -/
def WcSpec (T : LProg) (C : ℕ) : Prop := ∀ (W n : ℕ) (es : List WExp) (aE : ℕ),
    IsTwin T 4 (fun xs m => xs = [(W : ℤ), (n : ℤ), (aE : ℤ),
          ((TwinLX.encLEs (es.map Refined.LX.LE.e)).length : ℤ)] ∧
        HeapAt m aE (TwinLX.encLEs (es.map Refined.LX.LE.e)) ∧ LetsOK es n ∧ 1 ≤ W)
      (fun _ _ => encGtL (wcirc W n (letsProg n es)))
      (fun _ => C * (n + (TwinLX.encLEs (es.map Refined.LX.LE.e)).length + 1) * (W + 1) ^ 2)
      (fun _ => C)

/-- `GateTwin.link_twin`, for a given program and constant. -/
def LinkSpec (T : LProg) (C : ℕ) : Prop := ∀ (b top : ℕ) (pins : List ℕ) (gs : List Gt) (aP aG : ℕ),
    (∀ g ∈ gs, g.Reads top) →
    IsTwin T 5 (fun xs m => xs = [(b : ℤ), (aP : ℤ), (pins.length : ℤ), (aG : ℤ), (gs.length : ℤ)] ∧
        HeapAt m aP (encL pins) ∧ HeapAt m aG (encGtL gs))
      (fun _ _ => encGtL (WiredProduct.link b pins gs))
      (fun _ => C * (pins.length + gs.length + 1)) (fun _ => (b + top).size + C)

/-- `GateTwin.compLetsOut_twin`, for a given program and constant. -/
def OutSpec (T : LProg) (C : ℕ) : Prop := ∀ (W n k z0 z1 : ℕ) (R : ℕ → List ℕ)
    (es : List WExp) (us : List ℕ) (aE aR aU : ℕ),
    IsTwin T 10 (fun xs m => xs = [(W : ℤ), (n : ℤ), (k : ℤ), (z0 : ℤ), (z1 : ℤ), (aE : ℤ),
          ((TwinLX.encLEs (es.map Refined.LX.LE.e)).length : ℤ), (aR : ℤ), (aU : ℤ), (us.length : ℤ)] ∧
        HeapAt m aE (TwinLX.encLEs (es.map Refined.LX.LE.e)) ∧ HeapAt m aR (encL (GateTwin.srcTab n R z0 z1)) ∧
        HeapAt m aU (encL us) ∧ LetsOK es n ∧ 1 ≤ W ∧ (∀ i < n, (R i).length = W) ∧
        ∀ u ∈ us, u < n + es.length)
      (fun _ _ => encL (us.flatMap fun u => (SLC.comp W z0 z1 k R n (letsProg n es)).2 (letsReg n es u)))
      (fun _ => C * (n + (TwinLX.encLEs (es.map Refined.LX.LE.e)).length + us.length + 1) * (W + 1) ^ 3)
      (fun _ => (k + C * (n + (TwinLX.encLEs (es.map Refined.LX.LE.e)).length + us.length + 1) *
        (W + 1) ^ 3).size + C)

/-! ## The encoded guard expression -/

/-- Block `i` of the encoded guard expression (48 numbers). -/
def capBlk (Wm1 cap i : ℕ) : List ℤ :=
  [1, 1, 0, 0, 1, (cap : ℤ), 0, 0, 3, -1, (i : ℤ), 0, 5, -1, (Wm1 : ℤ), 0, 2, -4, -1, 0,
   1, 1, 0, 0, 1, (cap : ℤ), 0, 0, 2, -1, (i : ℤ), 0, 5, -1, (Wm1 : ℤ), 0, 2, -4, -1, 0,
   4, -6, -1, 0, 4, -12, -1, 0]

theorem opd_expr (W cap n d : ℕ) : TwinLX.opd d (WiredOverflow.expr W cap n) = -(d : ℤ) := by
  cases n <;> rfl

theorem size_single (W cap i : ℕ) : (WiredOverflow.single W cap i).size = 11 := by
  simp [WiredOverflow.single, WExp.size, WExp.size_geZ]

theorem encWE_single (W cap i : ℕ) :
    TwinLX.encWE (WiredOverflow.single W cap i) ++ [4, -12, -1, 0] = capBlk (W - 1) cap i := by
  simp [WiredOverflow.single, WExp.geZ, TwinLX.encWE, TwinLX.opd, WExp.size, capBlk]

theorem encWE_expr (W cap : ℕ) : ∀ n, TwinLX.encWE (WiredOverflow.expr W cap n) =
    [1, 1, 0, 0] ++ (List.range n).flatMap (capBlk (W - 1) cap)
  | 0 => rfl
  | n + 1 => by
    have e1 : TwinLX.opd 1 (WiredOverflow.single W cap n) = -1 := by
      simp [WiredOverflow.single, TwinLX.opd]
    rw [WiredOverflow.expr, TwinLX.encWE, encWE_expr W cap n, opd_expr, size_single, e1, List.range_succ,
      List.flatMap_append]
    simp [← encWE_single]

theorem encLEs_cap (W cap n : ℕ) : TwinLX.encLEs ([WiredOverflow.expr W cap n].map Refined.LX.LE.e) =
    [1, 1, 0, 0] ++ (List.range n).flatMap (capBlk (W - 1) cap) ++ [6, -1, 0, 0] := by
  simp [TwinLX.encLEs, TwinLX.encLE, encWE_expr, opd_expr]

theorem encLEs_cap_length (W cap n : ℕ) :
    (TwinLX.encLEs ([WiredOverflow.expr W cap n].map Refined.LX.LE.e)).length = 48 * n + 8 := by
  rw [encLEs_cap, List.length_append, List.length_append,
    flatMap_range_length _ 48 n (fun _ _ => by simp [capBlk])]
  simp; ring

/-- Block `i` as atoms over `[W - 1, cap, n, i]`. -/
def capBlkA : List Atom :=
  [.lit 1, .lit 1, .lit 0, .lit 0, .lit 1, .var 1, .lit 0, .lit 0, .lit 3, .lit (-1), .var 3, .lit 0,
   .lit 5, .lit (-1), .var 0, .lit 0, .lit 2, .lit (-4), .lit (-1), .lit 0,
   .lit 1, .lit 1, .lit 0, .lit 0, .lit 1, .var 1, .lit 0, .lit 0, .lit 2, .lit (-1), .var 3, .lit 0,
   .lit 5, .lit (-1), .var 0, .lit 0, .lit 2, .lit (-4), .lit (-1), .lit 0,
   .lit 4, .lit (-6), .lit (-1), .lit 0, .lit 4, .lit (-12), .lit (-1), .lit 0]

/-- **The encoded guard expression** over `[W - 1, cap, n]`. -/
def encP : LProg :=
  .seq (outs [.lit 1, .lit 1, .lit 0, .lit 0])
    (.seq (.loop (.var 2) (outs capBlkA)) (outs [.lit 6, .lit (-1), .lit 0, .lit 0]))

theorem encP_pt (W cap n : ℕ) :
    PT encP [((W - 1 : ℕ) : ℤ), (cap : ℤ), (n : ℤ)] (fun _ => True)
      (TwinLX.encLEs ([WiredOverflow.expr W cap n].map Refined.LX.LE.e)) (18 + 98 * n) 12 := by
  have hS : StableM (fun _ : Mem => True) := fun _ _ _ _ => trivial
  have hl := pt_loop (L := [((W - 1 : ℕ) : ℤ), (cap : ℤ), (n : ℤ)]) (Q := fun _ => True) (.var 2)
    (by simp [Atom.WS]) rfl (C := n) (by simp [Atom.ev]) hS (by simp [capBlkA, outs, LProg.WS, Atom.WS])
    (fun i => capBlk (W - 1) cap i) (fun _ => 96) 12 (fun i _ => pt_eq (pt_mono (pt_outs capBlkA
      (by simp [capBlkA, Atom.WS])) (by simp [capBlkA]) (by simp [capBlkA, argsLmax, Atom.lmax]))
      (by simp [capBlkA, capBlk, Atom.ev]))
  refine pt_eq (pt_mono (pt_seq hS (pt_outs [.lit 1, .lit 1, .lit 0, .lit 0] (by simp [Atom.WS]))
    (pt_seq hS hl (pt_outs [.lit 6, .lit (-1), .lit 0, .lit 0] (by simp [Atom.WS]))))
    (by simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, List.length_cons, List.length_nil]; omega)
    (by simp [argsLmax, Atom.lmax])) ?_
  rw [encLEs_cap]
  simp [Atom.ev]

/-! ## The pins of the guard -/

/-- The words of the array in the order of `WiredArrayCap.enum`. -/
def capWord {d : ℕ} (P : ComplexFeedbackInput.ArrayPins d) (t : ℕ) : List ℕ :=
  if h : t < WiredArrayCap.N d then
    P ((WiredArrayCap.enum d).symm ⟨t, h⟩).1 ((WiredArrayCap.enum d).symm ⟨t, h⟩).2.1
      ((WiredArrayCap.enum d).symm ⟨t, h⟩).2.2
  else []

theorem enum_symm (d i j c : ℕ) (hi : i < d) (hj : j < d) (hc : c < 2)
    (h : i * (d * 2) + (j * 2 + c) < WiredArrayCap.N d) :
    (WiredArrayCap.enum d).symm ⟨i * (d * 2) + (j * 2 + c), h⟩ = (⟨i, hi⟩, ⟨j, hj⟩, ⟨c, hc⟩) := by
  rw [Equiv.symm_apply_eq]
  apply Fin.ext
  show i * (d * 2) + (j * 2 + c) = c + 2 * j + d * 2 * i
  ring

theorem capWord_length {d u : ℕ} (P : ComplexFeedbackInput.ArrayPins d) (hP : ∀ x y c, (P x y c).length = u)
    (t : ℕ) (ht : t < WiredArrayCap.N d) : (capWord P t).length = u := by
  simp only [capWord, ht, ↓reduceDIte, hP]

theorem encAP_eq {d : ℕ} (P : ComplexFeedbackInput.ArrayPins d) :
    TermTwin.encAP P = TermTwin.encWords (WiredArrayCap.N d) (capWord P) := by
  unfold TermTwin.encAP TermTwin.encWords
  rw [encL_flatMap, WiredArrayCap.N, flatMap_range_mul _ (d * 2) d]
  apply finRange_flatMap
  intro i hi
  rw [flatMap_range_mul _ 2 d]
  apply finRange_flatMap
  intro j hj
  apply finRange_flatMap
  intro c hc
  have h : i * (d * 2) + (j * 2 + c) < WiredArrayCap.N d := by
    unfold WiredArrayCap.N; nlinarith
  show encL (P ⟨i, hi⟩ ⟨j, hj⟩ ⟨c, hc⟩) = encL (capWord P (i * (d * 2) + (j * 2 + c)))
  simp only [capWord, h, ↓reduceDIte]
  rw [enum_symm d i j c hi hj hc h]

export _root_.LinearQuerySynthesis.RandomSubcubic.RowsTwin (eq_map_getD)

theorem capPins {d : ℕ} (w e : ℕ) (P : ComplexFeedbackInput.ArrayPins d) :
    List.ofFn (WiredArrayCap.ref w e P) =
      (List.range (WiredArrayCap.N d)).flatMap fun t => WiredScreen.resize (capWord P t) (WiredArrayCap.dimW w e) := by
  have e1 : WiredArrayCap.ref w e P = fun j : Fin (WiredArrayCap.N d * WiredArrayCap.dimW w e) =>
      (fun t r => (WiredScreen.resize (capWord P t) (WiredArrayCap.dimW w e)).getD r 0)
        (j.val / WiredArrayCap.dimW w e) (j.val % WiredArrayCap.dimW w e) := by
    funext j
    have hj : j.val / WiredArrayCap.dimW w e < WiredArrayCap.N d :=
      (Nat.div_lt_iff_lt_mul (by simp [WiredArrayCap.dimW])).mpr j.isLt
    simp only [WiredArrayCap.ref, capWord, hj, ↓reduceDIte]
  rw [e1]
  refine (ofFn_divmod (WiredArrayCap.N d) (WiredArrayCap.dimW w e)
    (fun t r => (WiredScreen.resize (capWord P t) (WiredArrayCap.dimW w e)).getD r 0)).trans ?_
  refine List.flatMap_congr (fun t _ => ?_)
  conv_rhs => rw [eq_map_getD (WiredScreen.resize (capWord P t) (WiredArrayCap.dimW w e)) 0,
    WiredScreen.resize_length]

/-!  ## Resized words (after `G1aLib.lean`) -/

export _root_.LinearQuerySynthesis.RandomSubcubic.RowsTwin (resize_getD)

export _root_.LinearQuerySynthesis.RandomSubcubic.RowsTwin (resize_eq)

/-- Body at `[n, w, V, a, j, t]`: element `t` of word `j` resized. -/
def capRzB : LProg :=
  .ite (.var 1)
    (.bind .monus (.var 1) (.lit 1) (.bind .monus (.var 5) (.var 6) (.bind .monus (.var 5) (.var 7)
      (.bind .mul (.var 4) (.var 1) (.bind .add (.var 3) (.var 9) (.bind .add (.var 10) (.var 8)
        (.hget (.var 11) (outs [.var 12]))))))))
    (outs [.lit 0])

/-- **Resized words** over `[n, w, V, a]`. -/
def capRzP : LProg := .loop (.var 0) (.loop (.var 2) capRzB)

@[simp] theorem monus_nat' : type_of% @_root_.LinearQuerySynthesis.RandomSubcubic.TermTwin.FR.monus_nat :=
  @_root_.LinearQuerySynthesis.RandomSubcubic.TermTwin.FR.monus_nat

@[simp] theorem monus_one' : type_of% @_root_.LinearQuerySynthesis.RandomSubcubic.TermTwin.FR.monus_one :=
  @_root_.LinearQuerySynthesis.RandomSubcubic.TermTwin.FR.monus_one

theorem envB_mem : type_of% @_root_.LinearQuerySynthesis.RandomSubcubic.TermTwin.FR.envB_get :=
  @_root_.LinearQuerySynthesis.RandomSubcubic.TermTwin.FR.envB_get

theorem capRzB_pt (n w V a j t : ℕ) (f : ℕ → List ℕ) (hf : ∀ j < n, (f j).length = w) (hj : j < n)
    (ht : t < V) :
    PT capRzB ([(n : ℤ), (w : ℤ), (V : ℤ), (a : ℤ)] ++ [(j : ℤ)] ++ [(t : ℤ)])
      (fun m => HeapAt m a (TermTwin.encWords n f))
      [if w = 0 then 0 else (((f j).getD (min t (w - 1)) 0 : ℕ) : ℤ)] 11 0 := by
  have hlenE : ((List.range n).flatMap f).length = n * w := flatMap_range_length f w n hf
  by_cases hw : w = 0
  · simp only [hw, ↓reduceIte]
    exact pt_mono (pt_iteF (.var 1) (by simp [Atom.WS]) (by simp [Atom.ev])
      (pt_eq (pt_outs [.lit 0] (by simp [Atom.WS])) (by simp [Atom.ev]))
      (by simp [LProg.WS, Atom.WS, TW5.outs])) (by simp) (by simp [argsLmax, Atom.lmax])
  simp only [hw, ↓reduceIte]
  have hjw : j * w + w ≤ n * w := by
    have : (j + 1) * w ≤ n * w := Nat.mul_le_mul_right _ hj
    rw [Nat.succ_mul] at this; omega
  refine pt_mono (W := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (2 + 2)))))))) ?_ (by norm_num) le_rfl
  refine pt_iteT (.var 1) (by simp [Atom.WS]) (by simp [Atom.ev, hw]) ?_ (by simp [LProg.WS, Atom.WS, TW5.outs])
  refine pt_bind .monus (.var 1) (.lit 1) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := ((w - 1 : ℕ) : ℤ))
    (by simp [Atom.ev, Op.app]) ?_ (fun Z m _ hE _ _ _ => ?_)
  swap
  · have := envB_mem hE (x := w) (by simp); simp; omega
  refine pt_bind .monus (.var 5) (.var 6) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := ((t - (w - 1) : ℕ) : ℤ))
    (by simp [Atom.ev, Op.app]) ?_ (fun Z m _ hE _ _ _ => ?_)
  swap
  · have := envB_mem hE (x := V) (by simp); simp; omega
  refine pt_bind .monus (.var 5) (.var 7) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := ((min t (w - 1) : ℕ) : ℤ))
    (by simp [Atom.ev, Op.app]; omega) ?_ (fun Z m _ hE _ _ _ => ?_)
  swap
  · have := envB_mem hE (x := V) (by simp); simp; omega
  refine pt_bind .mul (.var 4) (.var 1) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := ((j * w : ℕ) : ℤ))
    (by simp [Atom.ev, Op.app]) ?_ (fun Z m _ _ hM hQ h2 => ?_)
  swap
  · have := hQ.1; have := hM.2.2.2
    simp only [TermTwin.encWords, encL, List.length_map, hlenE] at *; simp; omega
  refine pt_bind .add (.var 3) (.var 9) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := ((a + j * w : ℕ) : ℤ))
    (by simp [Atom.ev, Op.app]) ?_ (fun Z m _ _ hM hQ h2 => ?_)
  swap
  · have := hQ.1; have := hM.2.2.2
    simp only [TermTwin.encWords, encL, List.length_map, hlenE] at *; simp; omega
  refine pt_bind .add (.var 10) (.var 8) (by simp [Atom.WS]) (by simp [Atom.WS])
    (x := ((a + (j * w + min t (w - 1)) : ℕ) : ℤ)) (by simp [Atom.ev, Op.app]; ring) ?_
    (fun Z m _ _ hM hQ h2 => ?_)
  swap
  · have := hQ.1; have := hM.2.2.2
    simp only [TermTwin.encWords, encL, List.length_map, hlenE] at *; simp; omega
  refine pt_hget (.var 11) (by simp [Atom.WS]) (x := (((f j).getD (min t (w - 1)) 0 : ℕ) : ℤ))
    (fun m hQ => ?_) (fun m hQ => ?_) ?_
  · have hQ' : HeapAt m a (encL ((List.range n).flatMap f)) := hQ
    simp only [Atom.ev, List.cons_append, List.nil_append, List.getD_cons_succ,
      List.getD_cons_zero, Int.toNat_natCast]
    rw [heapAt_encL hQ' (by rw [hlenE]; omega), flatMap_range_getD f w 0 n hf j _ hj (by omega)]
  · have hQ' : HeapAt m a (encL ((List.range n).flatMap f)) := hQ
    simp only [Atom.ev, List.cons_append, List.nil_append, List.getD_cons_succ,
      List.getD_cons_zero, Int.toNat_natCast]
    exact heapAt_encL_lt hQ' (by rw [hlenE]; omega)
  · exact pt_mono (pt_eq (pt_outs [.var 12] (by simp [Atom.WS])) (by simp [Atom.ev])) (by simp)
      (by simp [argsLmax, Atom.lmax])

theorem capRz_pt (n w V a : ℕ) (f : ℕ → List ℕ) (hf : ∀ j < n, (f j).length = w) :
    PT capRzP [(n : ℤ), (w : ℤ), (V : ℤ), (a : ℤ)] (fun m => HeapAt m a (TermTwin.encWords n f))
      (TermTwin.encWords n fun j => WiredScreen.resize (f j) V) (2 + n * (4 + 13 * V)) 0 := by
  have hS := hs_heapAt a (TermTwin.encWords n f)
  refine pt_eq (pt_mono (pt_loop (.var 0) (by simp [Atom.WS]) rfl (C := n) (by simp [Atom.ev]) hS.stable
    (by simp [capRzB, TW5.outs, LProg.WS, Atom.WS])
    (fun j => (List.range V).flatMap fun t => [if w = 0 then 0 else (((f j).getD (min t (w - 1)) 0 : ℕ) : ℤ)])
    (fun _ => 2 + V * 13) 0 (fun j hj => ?_))
    (by simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]; nlinarith) le_rfl) ?_
  · exact pt_mono (pt_loop (.var 2) (by simp [Atom.WS]) rfl (C := V) (by simp [Atom.ev]) hS.stable
      (by simp [capRzB, TW5.outs, LProg.WS, Atom.WS]) _ (fun _ => 11) 0
      (fun t ht => capRzB_pt n w V a j t f hf hj ht)) (by simp) le_rfl
  · simp only [TermTwin.encWords, encL_flatMap]
    refine List.flatMap_congr (fun j hj => ?_)
    rw [resize_eq, hf j (List.mem_range.mp hj), flatMap_single]
    simp only [encL, List.map_map]
    refine List.map_congr_left (fun t _ => ?_)
    split_ifs <;> simp

/-! ## Facts on the guard circuit -/

theorem expr_varsLt (W cap : ℕ) : ∀ {n t : ℕ}, n ≤ t → (WiredOverflow.expr W cap n).VarsLt t
  | 0, _, _ => trivial
  | n + 1, t, h => ⟨expr_varsLt W cap (by omega), WExp.varsLt_geZ ⟨trivial, (show n < t by omega)⟩,
      WExp.varsLt_geZ ⟨trivial, (show n < t by omega)⟩⟩

theorem cap_letsOK (W cap n : ℕ) : LetsOK [WiredOverflow.expr W cap n] n := by
  intro j hj
  simp only [List.length_singleton] at hj
  have : j = 0 := by omega
  subst this
  exact expr_varsLt W cap (by simp)

theorem cap_gates_facts (W cap n : ℕ) (hW : 2 ≤ W) (hcap : cap < 2 ^ (W - 1)) :
    WF (n * W) (WiredOverflow.gates W cap n) ∧
      (WiredOverflow.gates W cap n).length ≤ 2 + 6 * W ^ 2 * (12 * n + 1) := by
  obtain ⟨wf, len, -⟩ := WiredOverflow.test hW (fun _ => 0) (fun i _ => by
    simp only [abs_zero, zero_add]; exact_mod_cast hcap)
  exact ⟨wf, len⟩

export _root_.LinearQuerySynthesis.Gen (reads_of_WF)

theorem encGtL_length : type_of% @_root_.LinearQuerySynthesis.TwinRC.length_encGtL :=
  @_root_.LinearQuerySynthesis.TwinRC.length_encGtL

end GuardTwin

end RandomSubcubic

end LinearQuerySynthesis

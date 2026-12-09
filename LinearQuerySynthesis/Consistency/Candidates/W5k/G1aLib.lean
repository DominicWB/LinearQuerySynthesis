import LinearQuerySynthesis.Consistency.TerminalRows.W5be.RLoop
import LinearQuerySynthesis.Consistency.TerminalRows.W5j.G0Basic
import LinearQuerySynthesis.Consistency.TerminalRows.W5j.G0Lib
import LinearQuerySynthesis.Consistency.TerminalRows.W5p.FRLib
import LinearQuerySynthesis.Consistency.TerminalRows.W5t.Lib
import LinearQuerySynthesis.Consistency.Candidates.W5k.G1aDefs
import LinearQuerySynthesis.Consistency.Candidates.TW5.Point2
set_option autoImplicit false

/-! Supporting definitions and lemmas (`eq_map_getD`, `resize_getD`, `resize_eq`, `encL_flatMap`, `stableM_heapAt`, `stableM_and`, ...). -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace RowsTwin

open IBC IBC.LP IBC.LP.TW5 SLC TwinRC Elem OracleRecords WordNumerics HornerTwin

/-! ## Lists -/

export _root_.LinearQuerySynthesis.RandomSubcubic.GuardTwin (flatMap_range_length)

export _root_.LinearQuerySynthesis.RandomSubcubic.GuardTwin (flatMap_range_getD)

theorem eq_map_getD {α : Type} (l : List α) (d : α) : l = (List.range l.length).map fun t => l.getD t d := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]

theorem resize_getD (p : List ℕ) (V t : ℕ) (ht : t < V) :
    (WiredScreen.resize p V).getD t 0 = if p.length = 0 then 0 else p.getD (min t (p.length - 1)) 0 := by
  unfold WiredScreen.resize
  by_cases h1 : V ≤ p.length
  · have h2 : p.length ≠ 0 := by omega
    simp only [h1, h2, ↓reduceIte]
    rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt ht, ← List.getD_eq_getElem?_getD,
      Nat.min_eq_left (by omega)]
  · simp only [h1, ↓reduceIte]
    rcases Nat.lt_or_ge t p.length with h3 | h3
    · have h2 : p.length ≠ 0 := by omega
      simp only [h2, ↓reduceIte]
      rw [List.getD_append _ _ _ _ h3, Nat.min_eq_left (by omega)]
    · rw [List.getD_append_right _ _ _ _ h3, List.getD_replicate]
      · by_cases h2 : p.length = 0
        · simp only [h2, ↓reduceIte]; rw [List.eq_nil_of_length_eq_zero h2]; rfl
        · simp only [h2, ↓reduceIte]; rw [Nat.min_eq_right (by omega)]; rfl
      · omega

theorem resize_eq (p : List ℕ) (V : ℕ) :
    WiredScreen.resize p V = (List.range V).map fun t =>
      if p.length = 0 then 0 else p.getD (min t (p.length - 1)) 0 := by
  conv_lhs => rw [eq_map_getD (WiredScreen.resize p V) 0, WiredScreen.resize_length]
  exact List.map_congr_left fun t ht => resize_getD p V t (List.mem_range.mp ht)

export _root_.LinearQuerySynthesis.RandomSubcubic.GateTwin (flatMap_single)

theorem encL_flatMap {α : Type} (l : List α) (g : α → List ℕ) : encL (l.flatMap g) = l.flatMap fun x => encL (g x) := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.RandomSubcubic.RowTwin.ReadsR.encL_flatMap, *]

export _root_.LinearQuerySynthesis.RandomSubcubic.GuardTwin (flatMap_range_mul)

/-! ## Twin helpers -/

theorem stableM_heapAt (a : ℕ) (l : List ℤ) : StableM (fun m => HeapAt m a l) :=
  fun _ P env h => heapAt_run h P env

theorem stableM_and {Q R : Mem → Prop} (h1 : StableM Q) (h2 : StableM R) : StableM (fun m => Q m ∧ R m) :=
  fun m P env h => ⟨h1 m P env h.1, h2 m P env h.2⟩

theorem sum_const_range (C W : ℕ) : ∑ _i ∈ Finset.range C, W = C * W := by simp

theorem envB_mem : type_of% @_root_.LinearQuerySynthesis.RandomSubcubic.TermTwin.FR.envB_get :=
  @_root_.LinearQuerySynthesis.RandomSubcubic.TermTwin.FR.envB_get

theorem lt_of_size_le' : type_of% @_root_.LinearQuerySynthesis.RandomSubcubic.GateTwin.lt_of_size_le :=
  @_root_.LinearQuerySynthesis.RandomSubcubic.GateTwin.lt_of_size_le

@[simp] theorem monus_nat : type_of% @_root_.LinearQuerySynthesis.RandomSubcubic.TermTwin.FR.monus_nat :=
  @_root_.LinearQuerySynthesis.RandomSubcubic.TermTwin.FR.monus_nat

@[simp] theorem monus_one : type_of% @_root_.LinearQuerySynthesis.RandomSubcubic.TermTwin.FR.monus_one :=
  @_root_.LinearQuerySynthesis.RandomSubcubic.TermTwin.FR.monus_one

/-- A PT twin as a target-form twin. -/
theorem of_pt {P : LProg} {L : List ℤ} {Q : Mem → Prop} {o o' : List ℤ} {W W' B B' : ℕ}
    (h : PT P L Q o W B) (ho : o = o') (hW : W ≤ W') (hB : B ≤ B') :
    IsTwin P L.length (fun xs m => xs = L ∧ Q m) (fun _ _ => o') (fun _ => W') (fun _ => B') :=
  pt_mono (pt_eq h ho) hW hB

/-! ## Resized words -/

/-- Body at `[n, w, V, a, j, t]`: write element `t` of word `j` resized. -/
def rzBody : LProg :=
  .ite (.var 1)
    (.bind .monus (.var 1) (.lit 1) (.bind .monus (.var 5) (.var 6) (.bind .monus (.var 5) (.var 7)
      (.bind .mul (.var 4) (.var 1) (.bind .add (.var 3) (.var 9) (.bind .add (.var 10) (.var 8)
        (.hget (.var 11) (outs [.var 12]))))))))
    (outs [.lit 0])

def rzP : LProg := .loop (.var 0) (.loop (.var 2) rzBody)

theorem rzBody_pt (n w V a j t : ℕ) (f : ℕ → List ℕ) (hf : ∀ j < n, (f j).length = w) (hj : j < n)
    (ht : t < V) :
    PT rzBody ([(n : ℤ), (w : ℤ), (V : ℤ), (a : ℤ)] ++ [(j : ℤ)] ++ [(t : ℤ)]) (fun m => HeapAt m a (encWords n f))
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
  rotate_left
  · have := envB_mem hE (x := w) (by simp); simp; omega
  refine pt_bind .monus (.var 5) (.var 6) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := ((t - (w - 1) : ℕ) : ℤ))
    (by simp [Atom.ev, Op.app]) ?_ (fun Z m _ hE _ _ _ => ?_)
  rotate_left
  · have := envB_mem hE (x := V) (by simp); simp; omega
  refine pt_bind .monus (.var 5) (.var 7) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := ((min t (w - 1) : ℕ) : ℤ))
    (by simp [Atom.ev, Op.app]; omega) ?_ (fun Z m _ hE _ _ _ => ?_)
  rotate_left
  · have := envB_mem hE (x := V) (by simp); simp; omega
  refine pt_bind .mul (.var 4) (.var 1) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := ((j * w : ℕ) : ℤ))
    (by simp [Atom.ev, Op.app]) ?_ (fun Z m _ _ _ hQ h2 => ?_)
  rotate_left
  · have := hQ.1; simp only [encWords, encL, List.length_map, hlenE] at this; simp; omega
  refine pt_bind .add (.var 3) (.var 9) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := ((a + j * w : ℕ) : ℤ))
    (by simp [Atom.ev, Op.app]) ?_ (fun Z m _ _ _ hQ h2 => ?_)
  rotate_left
  · have := hQ.1; simp only [encWords, encL, List.length_map, hlenE] at this; simp; omega
  refine pt_bind .add (.var 10) (.var 8) (by simp [Atom.WS]) (by simp [Atom.WS])
    (x := ((a + (j * w + min t (w - 1)) : ℕ) : ℤ)) (by simp [Atom.ev, Op.app]; ring) ?_
    (fun Z m _ _ _ hQ h2 => ?_)
  rotate_left
  · have := hQ.1; simp only [encWords, encL, List.length_map, hlenE] at this; simp; omega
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

theorem rz_pt (n w V a : ℕ) (f : ℕ → List ℕ) (hf : ∀ j < n, (f j).length = w) :
    PT rzP [(n : ℤ), (w : ℤ), (V : ℤ), (a : ℤ)] (fun m => HeapAt m a (encWords n f))
      ((List.range n).flatMap fun j => (List.range V).flatMap fun t =>
        [if w = 0 then 0 else (((f j).getD (min t (w - 1)) 0 : ℕ) : ℤ)])
      (2 + n * (2 + V * 13 + 2)) 0 := by
  have hS := stableM_heapAt a (encWords n f)
  refine pt_mono (pt_loop (.var 0) (by simp [Atom.WS]) rfl (C := n) (by simp [Atom.ev]) hS
    (by simp [rzBody, TW5.outs, LProg.WS, Atom.WS]) _ (fun _ => 2 + V * 13) 0 (fun j hj => ?_))
    (by simp) le_rfl
  exact pt_mono (pt_loop (.var 2) (by simp [Atom.WS]) rfl (C := V) (by simp [Atom.ev]) hS
    (by simp [rzBody, TW5.outs, LProg.WS, Atom.WS]) _ (fun _ => 11) 0
    (fun t ht => rzBody_pt n w V a j t f hf hj ht)) (by simp) le_rfl

/-- **Resized words** (`resizeTab_twin` of the interface). -/
theorem resizeTab_twin : ∃ (T : LProg) (C : ℕ), ∀ (n w V : ℕ) (f : ℕ → List ℕ) (a : ℕ),
    (∀ j < n, (f j).length = w) →
    IsTwin T 4 (fun xs m => xs = [(n : ℤ), (w : ℤ), (V : ℤ), (a : ℤ)] ∧ HeapAt m a (encWords n f))
      (fun _ _ => encWords n fun j => WiredScreen.resize (f j) V)
      (fun _ => C * (n + 1) * (V + 1)) (fun _ => (n + w + V + 1).size + C) := by
  refine ⟨rzP, 17, fun n w V f a hf => of_pt (rz_pt n w V a f hf) ?_ ?_ (Nat.zero_le _)⟩
  · simp only [encWords, encL_flatMap]
    refine List.flatMap_congr (fun j hj => ?_)
    rw [resize_eq, hf j (List.mem_range.mp hj), flatMap_single]
    simp only [encL, List.map_map]
    refine List.map_congr_left (fun t _ => ?_)
    split_ifs <;> simp
  · nlinarith

end RowsTwin

end RandomSubcubic

end LinearQuerySynthesis

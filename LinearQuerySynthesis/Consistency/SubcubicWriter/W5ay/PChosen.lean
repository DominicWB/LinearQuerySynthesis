import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ab.PhaseGates
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5k.G1aPins
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ay.PPre

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-!
After the prefix (`pre_twin`) the selector's pins are on the heap. The chosen array `H.chosen` is the
window `pins[1 + K + q · outW + t]`, `q < 2 d d`, `t < outW`, in `encAP` order (`chosen_formula`): two
loops, each cell read from the heap when it lies inside the pin list (else `0`, as `getD` gives).
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace FrontTwin

namespace PortW

open IBC IBC.LP SLC TwinRC HornerTwin OracleRecords RecursiveSchedule RecordRoot
open ComplexFeedbackInput ComplexWireChain IBC.LP.HorE Exec Gen

/-! ## Branches on exact parameters -/

theorem iteTE {p q : LProg} {k : ℕ} {L : List ℤ} {P : Mem → Prop} {c : Atom} {o : List ℤ} {W B : ℕ}
    (hc : c.WS k) (h0 : c.ev L ≠ 0)
    (hp : IsTwin p k (fun ys m => ys = L ∧ P m) (fun _ _ => o) (fun _ => W) (fun _ => B)) (hq : q.WS k) :
    IsTwin (.ite c p q) k (fun ys m => ys = L ∧ P m) (fun _ _ => o) (fun _ => 1 + W) (fun _ => B) :=
  TW5.ite c hc hp (TW5.vac (out := fun _ _ => o) (W := fun _ => W) (B := fun _ => B) hq)
    (fun _ _ _ h _ => ⟨h, rfl, le_refl _, le_refl _⟩)
    (fun _ _ _ h he => absurd (h.1 ▸ he) h0)

theorem iteFE {p q : LProg} {k : ℕ} {L : List ℤ} {P : Mem → Prop} {c : Atom} {o : List ℤ} {W B : ℕ}
    (hc : c.WS k) (h0 : c.ev L = 0)
    (hq : IsTwin q k (fun ys m => ys = L ∧ P m) (fun _ _ => o) (fun _ => W) (fun _ => B)) (hp : p.WS k) :
    IsTwin (.ite c p q) k (fun ys m => ys = L ∧ P m) (fun _ _ => o) (fun _ => 1 + W) (fun _ => B) :=
  TW5.ite c hc (TW5.vac (out := fun _ _ => o) (W := fun _ => W) (B := fun _ => B) hp) hq
    (fun _ _ _ h he => absurd (h.1 ▸ he) (not_not.2 h0))
    (fun _ _ _ h _ => ⟨h, rfl, le_refl _, le_refl _⟩)

/-- A comparison bit fits every width `Z ≥ 1`. -/
theorem bit01 {P : Mem → Prop} {B : ℕ} (hB : 1 ≤ B) (a b : ℤ) :
    ∀ Z m, P m → B ≤ Z → MemB Z m → (if a < b then (1 : ℤ) else 0).natAbs < 2 ^ Z := by
  intro Z _ _ hZ _
  have : 2 ≤ 2 ^ Z := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ Z := Nat.pow_le_pow_right (by norm_num) (by omega)
  split_ifs
  · change 1 < 2 ^ Z
    omega
  · change 0 < 2 ^ Z
    omega

theorem lt_app1 (u v : ℤ) (a b : ℕ) (hu : u = a) (hv : v = b) (h : a < b) :
    Op.app .lt u v = ((1 : ℕ) : ℤ) := by
  subst hu hv; simp [Op.app, h]

theorem lt_app0 (u v : ℤ) (a b : ℕ) (hu : u = a) (hv : v = b) (h : b ≤ a) :
    Op.app .lt u v = ((0 : ℕ) : ℤ) := by
  subst hu hv; simp [Op.app]; omega

theorem flatMap_single {α β : Type} (l : List α) (f : α → β) : l.flatMap (fun x => [f x]) = l.map f := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, ih]

/-- Reading a guarded cell of a heap-held word. -/
theorem heap_cell {m : Mem} {a : ℕ} {l : List ℕ} (h : HeapAt m a (encL l)) {j : ℕ} (hj : j < l.length) :
    a + j < m.heap.length ∧ m.heap.getD (a + j) 0 = ((l.getD j 0 : ℕ) : ℤ) := by
  have h1 := h.1
  rw [encL_len] at h1
  refine ⟨by omega, ?_⟩
  rw [h.2 j (by rw [encL_len]; exact hj), TW5.encL_getD]

/-! ## The window loop -/

/-- The body after the prefix (level 68). -/
def chBody : LProg :=
  .bind .add (.var 25) (.lit 1)
  (.loop (.var 52)
    (.bind .mul (.var 69) (.var 20)
    (.bind .add (.var 68) (.var 70)
    (.loop (.var 20)
      (.bind .add (.var 71) (.var 72)
      (.bind .lt (.var 73) (.var 65)
      (.ite (.var 74)
        (.bind .add (.var 67) (.var 73) (.hget (.var 75) (outsP [.var 76])))
        (outsP [.lit 0]))))))))

/-- The cell the window loop writes at `q, t`. -/
noncomputable def chCell {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p)) (q t : ℕ) : ℤ :=
  (((H.F.layout.mux (nxt H) H.ds).pins.getD (1 + (H.C.K₁ + H.C.K₂) + q * H.F.layout.outW + t) 0 : ℕ) : ℤ)

theorem chosen_cells {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p)) :
    (List.range (H.d * H.d * 2)).flatMap (fun q => (List.range H.F.layout.outW).flatMap fun t => [chCell H q t]) =
      encAP H.chosen := by
  rw [chosen_eq, chosen_formula, RowsTwin.encWords, encL, List.map_flatMap,
    show H.F.layout.d * (H.F.layout.d * 2) = H.d * H.d * 2 by change H.d * (H.d * 2) = _; ring]
  refine List.flatMap_congr (fun q _ => ?_)
  rw [flatMap_single, List.map_map]
  rfl

/-- A loop whose iterations have works bounded by a common `WB`. -/
theorem loopE' {body : LProg} {k : ℕ} {L : List ℤ} {P : Mem → Prop} {c : Atom} {K : ℕ}
    {g : ℕ → List ℤ} {B : ℕ} (WB : ℕ) (hP : HP P) (hL : L.length = k) (hc : c.WS k) (hK : (c.ev L).toNat = K)
    (hcB : c.lmax ≤ B) (hws : body.WS (k + 1))
    (hb : ∀ i < K, ∃ W : ℕ, IsTwin body (k + 1) (fun ys m => ys = L ++ [(i : ℤ)] ∧ P m) (fun _ _ => g i)
      (fun _ => W) (fun _ => B) ∧ W ≤ WB) :
    IsTwin (.loop c body) k (fun ys m => ys = L ∧ P m) (fun _ _ => (List.range K).flatMap g)
      (fun _ => 2 + K * (WB + 2)) (fun _ => B) :=
  loopE hP hL hc hK hcB hws (fun i hi => by
    obtain ⟨W, h, hW⟩ := hb i hi
    exact wmono h hW le_rfl)

theorem ch_twin {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p)) (aK aU : ℕ) (C : ℕ) (hC1 : 8 ≤ C)
    (aR aG aX aS aM : ℕ) :
    IsTwin chBody 68 (fun ys m => ys = Lpre H aK aU aR aG aX aS aM ∧ Qpre H aK aU aR aG aX aS aM m)
      (fun _ _ => encAP H.chosen) (fun _ => 64 * frontWork H) (fun _ => bB H C) := by
  obtain ⟨d1, di1, W1, D1, e1, ex1, base1, card1, div1, prime1, tol1, w1, outW1, V1, K12_1, b1⟩ := pubs H
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, mch, mdd, -⟩ := meas H
  have f1 := fW1 H
  have hout : H.F.layout.outW ≤ frontWork H := wid_le_work H (HorW.outW_le H)
  have hK : H.C.K₁ + H.C.K₂ ≤ frontWork H := cnt_le_work H (HorW.cnt_K H)
  have hB1 : 1 ≤ bB H C := le_trans (by omega) (bB_ge H C)
  have hCW : 8 * frontWork H ≤ C * frontWork H := Nat.mul_le_mul_right _ hC1
  have hP := hpQ H aK aU aR aG aX aS aM
  have h : ∃ Wc : ℕ, IsTwin chBody 68
      (fun ys m => ys = Lpre H aK aU aR aG aX aS aM ∧ Qpre H aK aU aR aG aX aS aM m)
      (fun _ _ => (List.range (H.d * H.d * 2)).flatMap
        (fun q => (List.range H.F.layout.outW).flatMap fun t => [chCell H q t]))
      (fun _ => Wc) (fun _ => bB H C) ∧ Wc ≤ 64 * frontWork H := by
    refine ⟨1 + (2 + (H.d * H.d * 2) * ((4 + 10 * H.F.layout.outW) + 2)), ?_, ?_⟩
    · refine bindE (x := ((1 + (H.C.K₁ + H.C.K₂) : ℕ) : ℤ)) (by simp [Atom.WS]) (by simp [Atom.WS])
        (by simp only [Lpre]; psimp) (nb H (M := frontWork H) (by omega) (fun _ _ => by omega)) ?_
      refine loopE' (4 + 10 * H.F.layout.outW) hP
        (by simp only [List.length_append, Lpre_length, List.length_cons, List.length_nil])
        (by simp [Atom.WS]) (by simp only [Lpre]; psimp)
        (by simp [Atom.lmax]) (by simp [Atom.WS, LProg.WS, outsP]) (fun q hq => ?_)
      have hq' : q * H.F.layout.outW ≤ H.d * H.d * 2 * H.F.layout.outW := Nat.mul_le_mul_right _ hq.le
      refine ⟨1 + (1 + (2 + H.F.layout.outW * (8 + 2))), ?_, ?_⟩
      · refine bindE (x := ((q * H.F.layout.outW : ℕ) : ℤ)) (by simp [Atom.WS]) (by simp [Atom.WS])
          (by simp only [Lpre]; psimp) (nb H (M := 2 * frontWork H) (by omega) (fun _ _ => by omega)) ?_
        refine bindE (x := ((1 + (H.C.K₁ + H.C.K₂) + q * H.F.layout.outW : ℕ) : ℤ)) (by simp [Atom.WS])
          (by simp [Atom.WS]) (by simp only [Lpre]; psimp)
          (nb H (M := 3 * frontWork H) (by omega) (fun _ _ => by omega)) ?_
        refine loopE' 8 hP
          (by simp only [List.length_append, Lpre_length, List.length_cons, List.length_nil])
          (by simp [Atom.WS]) (by simp only [Lpre]; psimp)
          (by simp [Atom.lmax]) (by simp [Atom.WS, LProg.WS, outsP]) (fun t ht => ?_)
        have hidx : 1 + (H.C.K₁ + H.C.K₂) + q * H.F.layout.outW + t ≤ frontNum H + 4 * frontWork H := by omega
        by_cases hlt : 1 + (H.C.K₁ + H.C.K₂) + q * H.F.layout.outW + t < (pinsE H).length
        · have hlt' : 1 + (H.C.K₁ + H.C.K₂) + q * H.F.layout.outW + t <
              (H.F.layout.mux (nxt H) H.ds).pins.length := by
            simpa only [pinsE, encL_len] using hlt
          refine ⟨8, ?_, ?_⟩
          · refine bindE (WB := 7) (x := ((1 + (H.C.K₁ + H.C.K₂) + q * H.F.layout.outW + t : ℕ) : ℤ)) (by simp [Atom.WS])
              (by simp [Atom.WS]) (by simp only [Lpre]; psimp)
              (nb H (M := 4 * frontWork H) (by omega) (fun _ _ => hidx)) ?_
            refine bindE (WB := 6) (x := ((1 : ℕ) : ℤ)) (by simp [Atom.WS]) (by simp [Atom.WS])
              (lt_app1 _ _ _ _ (by simp only [Lpre]; psimp) (by simp only [Lpre]; psimp) hlt)
              (nb H (M := frontWork H) (by omega) (fun _ _ => by omega)) ?_
            refine iteTE (W := 5) (by simp [Atom.WS]) (by simp only [Lpre]; psimp) ?_
              (by simp [Atom.WS, LProg.WS, outsP])
            refine bindE (WB := 4) (x := ((aM + (1 + (H.C.K₁ + H.C.K₂) + q * H.F.layout.outW + t) : ℕ) : ℤ))
              (by simp [Atom.WS]) (by simp [Atom.WS]) (by simp only [Lpre]; psimp)
              (HorW.bda (fun m hm => (heap_cell hm.2 hlt').1)) ?_
            refine hgetE (WB := 2) (x := chCell H q t) (by simp [Atom.WS]) (fun m hm => ?_) ?_
            · have hc := heap_cell hm.2 hlt'
              simp only [Atom.ev, Lpre, List.append_assoc, List.cons_append, List.nil_append]
              exact ⟨hc.1, hc.2⟩
            · exact outsE (by simp [Atom.WS]) (by simp [Atom.lmax]) (by simp only [Lpre]; psimp)
          · simp
        · have hge : (H.F.layout.mux (nxt H) H.ds).pins.length ≤
              1 + (H.C.K₁ + H.C.K₂) + q * H.F.layout.outW + t := by
            simp only [pinsE, encL_len] at hlt; omega
          refine ⟨5, ?_, ?_⟩
          · refine bindE (WB := 4) (x := ((1 + (H.C.K₁ + H.C.K₂) + q * H.F.layout.outW + t : ℕ) : ℤ)) (by simp [Atom.WS])
              (by simp [Atom.WS]) (by simp only [Lpre]; psimp)
              (nb H (M := 4 * frontWork H) (by omega) (fun _ _ => hidx)) ?_
            refine bindE (WB := 3) (x := ((0 : ℕ) : ℤ)) (by simp [Atom.WS]) (by simp [Atom.WS])
              (lt_app0 _ _ (1 + (H.C.K₁ + H.C.K₂) + q * H.F.layout.outW + t) (pinsE H).length
                (by simp only [Lpre]; psimp) (by simp only [Lpre]; psimp) (Nat.le_of_not_gt hlt))
              (nb H (M := frontWork H) (by omega) (fun _ _ => by omega)) ?_
            refine iteFE (W := 2) (by simp [Atom.WS]) (by simp only [Lpre]; psimp)
              (outsE (by simp [Atom.WS]) (by simp [Atom.lmax]) ?_) (by simp [Atom.WS, LProg.WS, outsP])
            simp only [List.map_cons, List.map_nil, Atom.ev, chCell]
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]
            rfl
          · simp
      · omega
    · have := mdd
      have := mch
      nlinarith
  obtain ⟨Wc, h1, h2⟩ := h
  exact omono (wmono h1 h2 le_rfl) (chosen_cells H)

/-!  ## The interface statement -/

/-- Proof of the `FrontTwin.chosen_twin_stmt` interface proposition (`chosen_twin_pf`). -/
theorem chosen_twin_pf : ∃ (T : LProg) (C : ℕ), ∀ (C₀ n p i : ℕ) (H : ChildFrame C₀ n p i (final C₀ n p))
    (aK aU : ℕ), FrontOK H →
    IsTwin T 38 (fun xs mm => xs = frontArgs H aK aU ∧ FrontHeap H aK aU mm)
      (fun _ _ => encAP H.chosen)
      (fun _ => C * frontWork H)
      (fun _ => (frontNum H + C * frontWork H).size + frontLit H + C) := by
  obtain ⟨TA, Ca, hA⟩ := GateTwin.affine_twin
  obtain ⟨TQ, Cq, hQ⟩ := quot_twin_pf
  obtain ⟨TR, Cr, hR⟩ := quotRefs_twin_pf
  obtain ⟨TI, Ci, hI⟩ := RowsTwin.inputPins_twin_concrete
  obtain ⟨TG, Cg, hG⟩ := FrontTwin.PhT.phase_gates_checked
  obtain ⟨TM, Cm, hM⟩ := HorW.muxPins_twin'
  refine ⟨preP TA TQ TR TI TG TM chBody, 1024 * (Ca + Cq + Cr + Ci + Cg + Cm + 1), fun C₀ n p i H aK aU hOK => ?_⟩
  have hC : cPre Ca Cq Cr Ci Cg Cm ≤ 1024 * (Ca + Cq + Cr + Ci + Cg + Cm + 1) := by unfold cPre; omega
  have key := pre_twin H aK aU hOK hA hQ hR hI hG hM _ hC (fun aR aG aX aS aM =>
    ch_twin H aK aU _ (by omega) aR aG aX aS aM)
  refine wmono key ?_ le_rfl
  have e : (wPre Ca Cq Cr Ci Cg Cm + 64) * frontWork H ≤ 1024 * (Ca + Cq + Cr + Ci + Cg + Cm + 1) * frontWork H :=
    Nat.mul_le_mul_right _ (by unfold wPre; omega)
  rw [Nat.add_mul] at e
  exact e

end PortW

end FrontTwin

end RandomSubcubic

end LinearQuerySynthesis


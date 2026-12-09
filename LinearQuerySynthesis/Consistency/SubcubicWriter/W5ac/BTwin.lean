import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ac.BStage

set_option autoImplicit false

/-! Supporting definitions and lemmas (`CompH`, `FlagH`, `FullH`, `scrW`, `scrW_le`, `dimW_le`, ...). -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace FrontTwin

namespace BuildB

open IBC IBC.LP IBC.LP.BuildB IBC.LP.TW5 SLC TwinRC HornerTwin OracleRecords RecursiveSchedule RecordRoot
open ComplexFeedbackInput ComplexWireChain

/-!  ## The target twins used by the tails -/

/-- Interface predicate for `complete_twin'` (`complete_twin_S`). -/
def CompH (T : LProg) (C : ℕ) : Prop := ∀ (K : Kernel) (d base z o u e v c : ℕ)
    (hH : d + d ≤ K.k ^ K.h) (A : Port (d + d) (d + d)) (aA aG aT : ℕ),
    (∀ g ∈ K.gs, g.Reads (K.p + K.gs.length)) →
    IsTwin T 14 (fun xs m => xs = [(base : ℤ), (z : ℤ), (o : ℤ), (u : ℤ), (e : ℤ), (v : ℤ), (c : ℤ), (d : ℤ),
          (K.W : ℤ), ((K.k ^ K.h : ℕ) : ℤ), (K.gs.length : ℤ), (aA : ℤ), (aG : ℤ), (aT : ℤ)] ∧
        HeapAt m aA (encPort K.W A) ∧ HeapAt m aG (encGtL K.gs) ∧ HeapAt m aT (encPort K.W (kOut K)))
      (fun _ _ => encGtL (WiredScreen.complete K base z o hH A u e v c).1)
      (fun _ => C * ((u + 1) * ((K.k ^ K.h + 1) ^ 2 * (K.W + 1) + K.gs.length) +
        (d + 1) * (WiredScreen.width d (WiredScreen.gramE e u) u (WiredScreen.numBits e v c u) + 1) ^ 2))
      (fun _ => (base + (u + 1) * K.cost + C * (d + 1) *
        (WiredScreen.width d (WiredScreen.gramE e u) u (WiredScreen.numBits e v c u) + 1) ^ 2).size +
        6 * u + WiredScreen.gramE e u + C)

/-- Interface predicate for `completeFlag_twin'` (`completeFlag_twin_S`). -/
def FlagH (T : LProg) (C : ℕ) : Prop := ∀ (K : Kernel) (d base z o u e v c : ℕ)
    (hH : d + d ≤ K.k ^ K.h) (A : Port (d + d) (d + d)) (aA aG aT : ℕ),
    (∀ g ∈ K.gs, g.Reads (K.p + K.gs.length)) →
    IsTwin T 14 (fun xs m => xs = [(base : ℤ), (z : ℤ), (o : ℤ), (u : ℤ), (e : ℤ), (v : ℤ), (c : ℤ), (d : ℤ),
          (K.W : ℤ), ((K.k ^ K.h : ℕ) : ℤ), (K.gs.length : ℤ), (aA : ℤ), (aG : ℤ), (aT : ℤ)] ∧
        HeapAt m aA (encPort K.W A) ∧ HeapAt m aG (encGtL K.gs) ∧ HeapAt m aT (encPort K.W (kOut K)))
      (fun _ _ => [(((WiredScreen.complete K base z o hH A u e v c).2 : ℕ) : ℤ)])
      (fun _ => C * ((u + 1) * ((K.k ^ K.h + 1) ^ 2 * (K.W + 1) + K.gs.length) +
        (d + 1) * (WiredScreen.width d (WiredScreen.gramE e u) u (WiredScreen.numBits e v c u) + 1) ^ 3))
      (fun _ => (base + (u + 1) * K.cost + C * (d + 1) *
        (WiredScreen.width d (WiredScreen.gramE e u) u (WiredScreen.numBits e v c u) + 1) ^ 3).size +
        6 * u + WiredScreen.gramE e u + C)

/--  The body of `full_twin`. -/
def FullH (T : LProg) (C : ℕ) : Prop := ∀ (Cf : Config) (L : WiredRowsCandidate.Layout Cf)
    (m g w₀ : ℕ) (src : ℕ → List ℕ) (aU aP aR V' : ℕ), RowsTwin.CandOK L m g w₀ src →
    IsTwin T 19 (fun xs mm => xs = RowsTwin.candArgs L m g w₀ aU aP aR ++ [(V' : ℤ)] ∧
        RowsTwin.CandHeap L src aU aP aR mm)
      (fun _ _ => encAP fun x y c => WiredScreen.resize (L.full x y c) V')
      (fun _ => C * (RowsTwin.candWork L g + L.d * L.d * (V' + 1)))
      (fun _ => (RowsTwin.candNums L w₀ + V' + C * (RowsTwin.candWork L g + L.d * L.d * (V' + 1))).size + C)

noncomputable section

variable {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p)) (aK aU aS b j : ℕ)

/-! ## Bounds for the tails -/

/--  The screen width of candidate `j` (the `width` of the charges). -/
abbrev scrW : ℕ :=
  WiredScreen.width (H.C.drop (i + 1)) (WiredScreen.gramE (H.C.testBits i) (power H.C i)) (power H.C i)
    (WiredScreen.numBits (H.C.testBits i) (H.F.layout.work (cu H j)) H.F.layout.c (power H.C i))

theorem scrW_le : scrW H j ≤ frontWid H := by
  have h1 := screenW_mono (H.C.drop (i + 1)) (H.C.testBits i) (power H.C i) H.F.layout.c (work_le H 0 j)
  have h2 := wid_ge H
  simp only [scrW]
  omega

theorem dimW_le {x k : ℕ} (hx : x ≤ frontWid H) (hk : k ≤ 4) :
    (H.C.drop (i + 1) + 1) * (x + 1) ^ k ≤ candW H := by
  have h1 : H.C.drop (i + 1) + 1 ≤ frontDim H ^ 2 :=
    le_trans (dim_ge H).2 (Nat.le_self_pow (by norm_num) _)
  have h2 : (x + 1) ^ k ≤ (frontWid H + 1) ^ 4 :=
    le_trans (Nat.pow_le_pow_left (by omega) k) (Nat.pow_le_pow_right (by omega) hk)
  exact le_trans (Nat.mul_le_mul h1 h2) (candW_ge H).2.2.2

theorem ker_le : (power H.C i + 1) * ((H.F.K.k ^ H.F.K.h + 1) ^ 2 * (H.F.K.W + 1) + H.F.K.gs.length) ≤ candW H ∧
    (power H.C i + 1) * H.F.K.cost ≤ candW H := by
  have c := (cnt_ge H).2.2
  obtain ⟨k1, k2⟩ := ker_ge H
  have w := (candW_ge H).2.2.1
  exact ⟨le_trans (Nat.mul_le_mul c k1) w, le_trans (Nat.mul_le_mul c k2) w⟩

theorem cnt2_le : (stp H + 1) * (KK H + 1) ≤ 2 * candW H := by
  obtain ⟨c1, c2, -⟩ := cnt_ge H
  have hX : frontCnt H ^ 2 ≤ candW H := by
    unfold candW
    have : 1 ≤ frontKer H + frontDim H ^ 2 * (frontWid H + 1) ^ 4 :=
      le_trans (Nat.mul_le_mul (Nat.one_le_pow _ _ (by have := (dim_ge H).1; omega))
        (Nat.one_le_pow _ _ (by omega))) (Nat.le_add_left _ _)
    exact Nat.le_mul_of_pos_right _ this
  calc (stp H + 1) * (KK H + 1) ≤ frontCnt H * (2 * frontCnt H) := Nat.mul_le_mul (by omega) (by omega)
    _ = 2 * frontCnt H ^ 2 := by ring
    _ ≤ 2 * candW H := Nat.mul_le_mul_left _ hX

theorem full_le : H.d * H.d * (H.F.layout.outW + 1) ≤ candW H := by
  have d1 := (dim_ge H).1
  have w := wid_ge H
  calc H.d * H.d * (H.F.layout.outW + 1) ≤ frontDim H ^ 2 * (frontWid H + 1) ^ 4 := by
        rw [pow_two]
        exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega))
          (le_trans (by omega) (Nat.le_self_pow (by norm_num) _))
    _ ≤ _ := (candW_ge H).2.2.2

theorem cmul (c : ℕ) {x y : ℕ} (h : x ≤ y) : c * x ≤ c * y := Nat.mul_le_mul_left _ h

/-! ## The tails -/

section Tails

variable {Tdec Tfront Tport Tcomp Tflag Tfull : LProg} {Cd Ca Cp Cb Cg Cf K₀ : ℕ}

theorem L6_length (aR aA : ℕ) : (L6 H aK aU aS b j aR aA).length = 61 := by
  simp only [L6, L5, L4, L3, L2, L1, X0, List.length_append, List.length_cons, List.length_nil,
    frontArgs_length]

theorem compA_ws : ∀ a ∈ compA, a.WS 61 := by
  intro a ha
  simp only [compA, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;>
    simp only [Atom.WS] <;> omega

theorem argsLmax_compA : argsLmax compA = 1 := rfl

/--  the complete screen at the state `L6` (the front's length and base, the coarse port at `aA`). -/
theorem comp_pt (aR aA : ℕ) (hok : FrontOK H) (hcomp : CompH Tcomp Cb) {K₀ : ℕ}
    (hK : fr H b j + Cb * candW H + candW H ≤ K₀ * candW H) (hC : Cb ≤ K₀) (hK1 : 1 ≤ K₀) :
    PT (Tcomp.call 14 61 compA) (L6 H aK aU aS b j aR aA) (Q2 H aK aU aS b j aR aA)
      (encGtL (WiredScreen.complete H.F.K (b + fr H b j) 0 1 H.F.layout.padded (LL H b j).P (power H.C i)
        (H.C.testBits i) (H.F.layout.work (cu H j)) H.F.layout.c).1)
      (Cb * ((power H.C i + 1) * ((H.F.K.k ^ H.F.K.h + 1) ^ 2 * (H.F.K.W + 1) + H.F.K.gs.length) +
        (H.C.drop (i + 1) + 1) * (scrW H j + 1) ^ 2)) (Btot H b K₀) := by
  have kl := ker_le H
  have dw := dimW_le H (scrW_le H j) (k := 2) (by omega)
  have dw' : Cb * (H.C.drop (i + 1) + 1) * (scrW H j + 1) ^ 2 ≤ Cb * candW H := by
    rw [Nat.mul_assoc]; exact cmul Cb dw
  refine pt_call (hcomp H.F.K (H.C.drop (i + 1)) (b + fr H b j) 0 1 (power H.C i) (H.C.testBits i)
      (H.F.layout.work (cu H j)) H.F.layout.c H.F.layout.padded (LL H b j).P aA aK
      (aK + H.F.K.gs.length * 3) (kernel_reads _ hok.cert)) (L6_length H aK aU aS b j aR aA) compA rfl
    compA_ws (by simp only [compA]; evalL; rfl) (fun m hq => ⟨rfl, hq.2, ?_, ?_⟩) (fun _ _ => rfl) le_rfl ?_
  · exact TW5.heapAt_take hq.1.1.1.1
  · have := TW5.heapAt_drop hq.1.1.1.1
    rwa [encGtL_length, Nat.mul_comm] at this
  · refine max_le ?_ (by rw [argsLmax_compA]; unfold Btot; omega)
    have hlit : 6 * power H.C i + WiredScreen.gramE (H.C.testBits i) (power H.C i) = frontLit H := rfl
    have hs := Nat.size_le_size (show b + fr H b j + (power H.C i + 1) * H.F.K.cost + Cb * (H.C.drop (i + 1) + 1) *
      (scrW H j + 1) ^ 2 ≤ frontNum H + b + K₀ * candW H by omega)
    simp only [scrW] at hs
    unfold Btot
    omega

/--  the flag at the state `L6`. -/
theorem flag_pt (aR aA : ℕ) (hok : FrontOK H) (hflag : FlagH Tflag Cg) {K₀ : ℕ}
    (hK : fr H b j + Cg * candW H + candW H ≤ K₀ * candW H) (hC : Cg ≤ K₀) (hK1 : 1 ≤ K₀) :
    PT (Tflag.call 14 61 compA) (L6 H aK aU aS b j aR aA) (Q2 H aK aU aS b j aR aA)
      [(((WiredScreen.complete H.F.K (b + fr H b j) 0 1 H.F.layout.padded (LL H b j).P (power H.C i)
        (H.C.testBits i) (H.F.layout.work (cu H j)) H.F.layout.c).2 : ℕ) : ℤ)]
      (Cg * ((power H.C i + 1) * ((H.F.K.k ^ H.F.K.h + 1) ^ 2 * (H.F.K.W + 1) + H.F.K.gs.length) +
        (H.C.drop (i + 1) + 1) * (scrW H j + 1) ^ 3)) (Btot H b K₀) := by
  have kl := ker_le H
  have dw := dimW_le H (scrW_le H j) (k := 3) (by omega)
  have dw' : Cg * (H.C.drop (i + 1) + 1) * (scrW H j + 1) ^ 3 ≤ Cg * candW H := by
    rw [Nat.mul_assoc]; exact cmul Cg dw
  refine pt_call (hflag H.F.K (H.C.drop (i + 1)) (b + fr H b j) 0 1 (power H.C i) (H.C.testBits i)
      (H.F.layout.work (cu H j)) H.F.layout.c H.F.layout.padded (LL H b j).P aA aK
      (aK + H.F.K.gs.length * 3) (kernel_reads _ hok.cert)) (L6_length H aK aU aS b j aR aA) compA rfl
    compA_ws (by simp only [compA]; evalL; rfl) (fun m hq => ⟨rfl, hq.2, ?_, ?_⟩) (fun _ _ => rfl) le_rfl ?_
  · exact TW5.heapAt_take hq.1.1.1.1
  · have := TW5.heapAt_drop hq.1.1.1.1
    rwa [encGtL_length, Nat.mul_comm] at this
  · refine max_le ?_ (by rw [argsLmax_compA]; unfold Btot; omega)
    have hlit : 6 * power H.C i + WiredScreen.gramE (H.C.testBits i) (power H.C i) = frontLit H := rfl
    have hs := Nat.size_le_size (show b + fr H b j + (power H.C i + 1) * H.F.K.cost + Cg * (H.C.drop (i + 1) + 1) *
      (scrW H j + 1) ^ 3 ≤ frontNum H + b + K₀ * candW H by omega)
    simp only [scrW] at hs
    unfold Btot
    omega

/--  the front at the state `L6`. -/
theorem front6_pt (aR aA : ℕ) (hok : FrontOK H) (hj : j < H.ds.length) (hfront : FrontH Tfront Ca) {K₀ : ℕ}
    (hK : 32 * (Ca * candW H) + 5 * candW H ≤ K₀ * candW H) (hC : Ca ≤ K₀) (hK1 : 1 ≤ K₀) :
    PT (Tfront.call 18 61 candA) (L6 H aK aU aS b j aR aA) (Q2 H aK aU aS b j aR aA) (frV H b j)
      (Ca * RowsTwin.candWork (LL H b j) (stp H)) (Btot H b K₀) := by
  have c1 := candNums_le H b j
  have c2 := mul32 H Ca (candWork_le H b j)
  have cw1 := (candW_ge H).2.1
  exact pt_call (hfront _ (LL H b j) (GateBank.wires H.C i) (stp H) (H.F.layout.w + 2) H.F.layout.source
      (aU + j * KK H) aS aR (candOK H b j)) (L6_length H aK aU aS b j aR aA) candA rfl (candA_ws 61 (by omega))
    (by simp only [candA]; evalL; simp only [RowsTwin.candArgs]; rfl)
    (fun m hq => ⟨rfl, candHeap H aK aU aS b j hok hj hq.1⟩) (fun _ _ => rfl) le_rfl
    (max_le (size_Btot H b (by omega) hC) (by rw [argsLmax_candA]; unfold Btot; omega))

/--  the full words at width `outW` at the state `L6`. -/
theorem full6_pt (aR aA : ℕ) (hok : FrontOK H) (hj : j < H.ds.length) (hfull : FullH Tfull Cf) {K₀ : ℕ}
    (hK : 33 * (Cf * candW H) + 5 * candW H ≤ K₀ * candW H) (hC : Cf ≤ K₀) (hK1 : 1 ≤ K₀) :
    PT (Tfull.call 19 61 (candA ++ [.var 20])) (L6 H aK aU aS b j aR aA) (Q2 H aK aU aS b j aR aA)
      (encAP fun x y c => WiredScreen.resize ((LL H b j).full x y c) H.F.layout.outW)
      (Cf * (RowsTwin.candWork (LL H b j) (stp H) + H.d * H.d * (H.F.layout.outW + 1))) (Btot H b K₀) := by
  have c1 := candNums_le H b j
  have c2 := candWork_le H b j
  have c3 := full_le H
  have c4 : Cf * (RowsTwin.candWork (LL H b j) (stp H) + H.d * H.d * (H.F.layout.outW + 1)) ≤
      33 * (Cf * candW H) :=
    calc _ ≤ Cf * (33 * candW H) := cmul Cf (by omega)
      _ = 33 * (Cf * candW H) := by ring
  have cw1 := (candW_ge H).2.1
  have hws : ∀ a ∈ candA ++ [.var 20], a.WS 61 := by
    intro a ha
    rcases List.mem_append.1 ha with h | h
    · exact candA_ws 61 (by omega) a h
    · simp only [List.mem_singleton] at h; subst h; show 20 < 61; omega
  have hl : argsLmax (candA ++ [.var 20]) = 1 := rfl
  exact pt_call (hfull _ (LL H b j) (GateBank.wires H.C i) (stp H) (H.F.layout.w + 2) H.F.layout.source
      (aU + j * KK H) aS aR H.F.layout.outW (candOK H b j)) (L6_length H aK aU aS b j aR aA) _ rfl hws
    (by simp only [candA, List.cons_append, List.nil_append]; evalL; simp only [RowsTwin.candArgs]; rfl)
    (fun m hq => ⟨rfl, candHeap H aK aU aS b j hok hj hq.1⟩) (fun _ _ => rfl) le_rfl
    (max_le (by
        have hs := Nat.size_le_size (show RowsTwin.candNums (LL H b j) (H.F.layout.w + 2) + H.F.layout.outW +
          Cf * (RowsTwin.candWork (LL H b j) (stp H) + (LL H b j).d * (LL H b j).d * (H.F.layout.outW + 1)) ≤
          frontNum H + b + K₀ * candW H by
            have e : (LL H b j).d = H.d := rfl
            rw [e]; omega)
        unfold Btot; omega)
      (by rw [hl]; unfold Btot; omega))

/-- The code word, from the heap, at the state `L6`. -/
theorem code6_pt (aR aA : ℕ) (hj : j < H.ds.length) {K₀ : ℕ} :
    PT (outHP.call 2 61 [.var 45, .var 25]) (L6 H aK aU aS b j aR aA) (Q2 H aK aU aS b j aR aA)
      (RowsTwin.encBits (cu H j)) (7 * KK H + 2) (Btot H b K₀) := by
  have hws : ∀ a ∈ ([.var 45, .var 25] : List Atom), a.WS 61 := by
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with h | h <;> subst h <;> show _ < 61 <;> omega
  refine pt_call (outH_twin (RowsTwin.encBits (cu H j)) (aU + j * KK H)) (L6_length H aK aU aS b j aR aA) _ rfl
    hws ?_ (fun m hq => ⟨rfl, q0_code H aK aU aS j hq.1.1 hj⟩) (fun _ _ => rfl) (by rw [encBits_length])
    (by simp [argsLmax, Atom.lmax])
  evalL
  rw [encBits_length]

end Tails

end

end BuildB

end FrontTwin

end RandomSubcubic

end LinearQuerySynthesis

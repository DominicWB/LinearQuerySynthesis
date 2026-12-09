import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ab.PhaseRefs
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5bk.PFacts
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5m.RoutesPublic
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5k.G1aGauss
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5bj.HP12Defs

set_option autoImplicit false

/-! Supporting definitions and lemmas (`AlTwin`, `GaTwin`, `PhRTwin`, `size_le_hgB`, `constant_le_hgB`, `lmax_le_hgB`, ...). -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace FrontTwin

namespace HorG

noncomputable section

open IBC IBC.LP SLC TwinRC HornerTwin OracleRecords RecursiveSchedule RecordRoot
open IBC.LP.HorE Exec Gen ComplexWireChain ComplexFeedback ComplexFeedbackRoute ComplexFeedbackInput
open ComplexFeedbackFull HorW

/-! ## Shapes of the target twins used -/

/-- Interface predicate for `aligned_twin_concrete`. -/
abbrev AlTwin (TA : LProg) (Ca : ℕ) : Prop := ∀ (e f V z d w : ℕ) (P : ArrayPins d) (a : ℕ),
    (∀ i j k, (P i j k).length = w) →
    IsTwin TA 7 (fun xs m => xs = [(e : ℤ), (f : ℤ), (V : ℤ), (z : ℤ), (d : ℤ), (w : ℤ), (a : ℤ)] ∧
        HeapAt m a (encAP P))
      (fun _ _ => encAP (aligned e f V z P))
      (fun _ => Ca * (d * d * (V + 1) + 1)) (fun _ => (2 * d * d + e + f + V).size + Ca)

/--  `gauss_twin`. -/
abbrev GaTwin (TG : LProg) (Cg : ℕ) : Prop := ∀ (s W V base z₀ z₁ : ℕ)
    (ptr : ArrayPins s) (a : ℕ), (∀ x y c, (ptr x y c).length = W) →
    IsTwin TG 7 (fun xs m => xs = [(s : ℤ), (W : ℤ), (V : ℤ), (base : ℤ), (z₀ : ℤ), (z₁ : ℤ), (a : ℤ)] ∧
        HeapAt m a (encAP ptr))
      (fun _ _ => encGtL (WiredRowsGaussian.gates s V base z₀ z₁ ptr))
      (fun _ => Cg * (s * s + 1) * (V + 1))
      (fun _ => (s + W + V + base + z₀ + z₁ + 6 * (s * s + 1) * (V + 1)).size + Cg)

/-- Interface predicate for `phaseRefs_twin_stmt`. -/
abbrev PhRTwin (TR : LProg) (Cr : ℕ) : Prop := ∀ (A : WiredPhase.Layout) (ws : List ℕ) (aW : ℕ),
    IsTwin TR 9 (fun xs mm => xs = phArgs A aW ws ∧ HeapAt mm aW (encL ws))
      (fun _ _ => encAP (fun i j a => (A.numbered ws).refs i j a))
      (fun _ => Cr * phWork A)
      (fun _ => (A.base + A.z₀ + A.P + A.t + Cr * phWork A).size + Cr)

/-! ## Small facts -/

theorem size_le_hgB {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p)) (b : ℕ) (grid : List ℕ)
    (C x c : ℕ) (hx : x ≤ frontNum H + (hlay H b grid).offZ + C * frontWork H) (hc : c ≤ C) :
    x.size + c ≤ hgB H b grid C := by
  unfold hgB
  have := Nat.size_le_size hx
  omega

theorem constant_le_hgB {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p)) (b : ℕ) (grid : List ℕ)
    (C : ℕ) : C ≤ hgB H b grid C := by
  unfold hgB; omega

/-- The literals of a call list are at most `1`. -/
theorem lmax_le_hgB {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p)) (b : ℕ) (grid : List ℕ)
    {C : ℕ} (hC : 1 ≤ C) {args : List Atom} (h : ∀ a ∈ args, a.lmax ≤ 1) :
    ∀ a ∈ args, a.lmax ≤ hgB H b grid C :=
  fun a ha => (h a ha).trans (hC.trans (constant_le_hgB H b grid C))

section Meas

variable {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p))

theorem dF : H.d ≤ frontWork H := by
  have := dimF_le_X H; have := X_le_work H
  have : H.d ≤ frontDim H := by unfold frontDim; omega
  omega

theorem ddF : H.d * H.d ≤ frontWork H := (dd_le H).trans (X_le_work H)

theorem ddkF : H.d * H.d * H.F.K.W ≤ frontWork H :=
  (ddw_le H (by unfold frontDim; omega) (kW_le H)).trans (X_le_work H)

theorem kF : H.F.K.W ≤ frontWork H := ((kW_le H).trans (wid_le_X H)).trans (X_le_work H)

theorem mixF : H.C.mixBits i ≤ frontWork H := by
  have : H.C.mixBits i ≤ frontWid H := by unfold frontWid; omega
  exact (this.trans (wid_le_X H)).trans (X_le_work H)

theorem sF : H.C.drop (i + 1) ≤ frontWork H := by
  have := dimF_le_X H; have := X_le_work H
  have : H.C.drop (i + 1) ≤ frontDim H := by unfold frontDim; omega
  omega

theorem ssF : H.C.drop (i + 1) * H.C.drop (i + 1) ≤ frontWork H := (ss_le H).trans (X_le_work H)

theorem sskF : H.C.drop (i + 1) * H.C.drop (i + 1) * H.F.K.W ≤ frontWork H := (ssw_le H).trans (X_le_work H)

theorem sspF : H.C.drop (i + 1) * H.C.drop (i + 1) * (WiredScreenNumber.Stage.template H.F.layout 0).W ≤
    frontWork H :=
  (ddw_le H (by unfold frontDim; omega) (by unfold frontWid; omega)).trans (X_le_work H)

theorem primeN : H.C.prime ≤ frontNum H := pub_le H 14

end Meas

/-! ## P1: the realification gates of the selected array -/

section P1

variable {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p)) (b aK aP aG : ℕ) (grid : List ℕ)

/-- The slices' address is inside the heap. -/
theorem slice_addr {m : Mem} (hp : HgHeap H b aK aP aG grid m) :
    aP + 1 + (H.C.K₁ + H.C.K₂) ≤ m.heap.length := by
  have h1 := hp.2.1.1
  simp only [encL, List.length_map, mux_pins_length] at h1
  omega

/-- The two bound values: `aP + 1`, `aP + 1 + K`. -/
abbrev x1 : ℤ := ((aP + 1 : ℕ) : ℤ)

abbrev x2 : ℤ := ((aP + 1 + (H.C.K₁ + H.C.K₂) : ℕ) : ℤ)

/-- The body: the realification gates of the aligned slices at `a` (level `35`). -/
theorem p1_gauss {TG : LProg} {Cg : ℕ} (hG : GaTwin TG Cg) (C : ℕ) (hC : Cg + 30 ≤ C) (a : ℕ) :
    IsTwin (p1Ga TG) 35
      (fun ys m => ys = hgArgs H b aK aP aG grid ++ [x1 aP] ++ [x2 H aP] ++
          [((encAP (hlay H b grid).aPins).length : ℤ), ((a + (encAP (hlay H b grid).aPins).length : ℕ) : ℤ),
            (a : ℤ)] ∧
        (HgHeap H b aK aP aG grid m ∧ HeapAt m a (encAP (hlay H b grid).aPins)))
      (fun _ _ => encGtL (hlay H b grid).aGs)
      (fun _ => Cg * ((hlay H b grid).D * (hlay H b grid).D + 1) * ((hlay H b grid).kernel.W + 1))
      (fun _ => hgB H b grid C) := by
  refine callE (hG (hlay H b grid).D (hlay H b grid).kernel.W (hlay H b grid).kernel.W (hlay H b grid).base
    (hlay H b grid).z (hlay H b grid).o (hlay H b grid).aPins a
    (aligned_length (hlay H b grid).ea (hlay H b grid).e (hlay H b grid).kernel.W (hlay H b grid).z
      (hlay H b grid).ap)) rfl (by simp [Atom.WS]) (lmax_le_hgB H b grid (by omega) (by simp [Atom.lmax]))
    ?_ ?_ (fun _ hp => hp.2)
  · intro m _
    refine size_le_hgB H b grid C _ _ ?_ (by omega)
    rw [lay_D, lay_kernel, lay_z, lay_o]
    have h1 := base_le_offA H b grid; have h2 := offA_le_offZ H b grid
    have := dF H; have := ddF H; have := ddkF H; have := kF H; have := one_le_work H
    have e : 6 * (H.d * H.d + 1) * (H.F.K.W + 1) =
        6 * (H.d * H.d * H.F.K.W) + 6 * (H.d * H.d) + 6 * H.F.K.W + 6 := by ring
    have hCF : 30 * frontWork H ≤ C * frontWork H := Nat.mul_le_mul_right _ (by omega)
    omega
  · simp only [argVals, List.map_cons, List.map_nil, Atom.ev, hgArgs, List.cons_append,
      List.nil_append, List.getD_cons_succ, List.getD_cons_zero, lay_D, lay_kernel, lay_z, lay_o]
    rfl

/-- The aligned slices (level `32`). -/
theorem p1_aligned {TA : LProg} {Ca : ℕ} (hA : AlTwin TA Ca) (C : ℕ) (hC : Ca + 5 ≤ C) :
    IsTwin (p1Al TA) 32
      (fun ys m => ys = hgArgs H b aK aP aG grid ++ [x1 aP] ++ [x2 H aP] ∧ HgHeap H b aK aP aG grid m)
      (fun _ _ => encAP (hlay H b grid).aPins)
      (fun _ => Ca * ((hlay H b grid).D * (hlay H b grid).D * ((hlay H b grid).kernel.W + 1) + 1))
      (fun _ => hgB H b grid C) := by
  refine callE (hA (hlay H b grid).ea (hlay H b grid).e (hlay H b grid).kernel.W (hlay H b grid).z
    (hlay H b grid).D H.F.layout.outW (hlay H b grid).ap (aP + 1 + (H.C.K₁ + H.C.K₂))
    (slices_length H (HorW.nxt H b grid))) rfl (by simp [Atom.WS])
    (lmax_le_hgB H b grid (by omega) (by simp [Atom.lmax])) ?_ ?_ (fun _ hp => slices_heapAt H hp.2.1)
  · intro m _
    refine size_le_hgB H b grid C _ _ ?_ (by omega)
    rw [lay_D, lay_kernel, lay_ea]
    have := ddF H; have := kF H; have := mixF H; have := e_le H b grid; have := one_le_work H
    have e : 2 * H.d * H.d = 2 * (H.d * H.d) := by ring
    have hCF : 5 * frontWork H ≤ C * frontWork H := Nat.mul_le_mul_right _ (by omega)
    omega
  · simp only [argVals, List.map_cons, List.map_nil, Atom.ev, hgArgs, List.cons_append,
      List.nil_append, List.getD_cons_succ, List.getD_cons_zero, lay_D, lay_kernel, lay_z, lay_ea]
    rfl

/-- **P1, the core**: the program `aGsP` with its exact work. -/
theorem aGs_core {TA TG : LProg} {Ca Cg : ℕ} (hA : AlTwin TA Ca) (hG : GaTwin TG Cg) (C : ℕ)
    (hC : Ca + Cg + 30 ≤ C) :
    IsTwin (aGsP TA TG) 30 (fun xs mm => xs = hgArgs H b aK aP aG grid ∧ HgHeap H b aK aP aG grid mm)
      (fun _ _ => encGtL (hlay H b grid).aGs)
      (fun _ => 1 + (1 + (Ca * ((hlay H b grid).D * (hlay H b grid).D * ((hlay H b grid).kernel.W + 1) + 1) +
        7 * (encAP (hlay H b grid).aPins).length +
        Cg * ((hlay H b grid).D * (hlay H b grid).D + 1) * ((hlay H b grid).kernel.W + 1) + 10)))
      (fun _ => hgB H b grid C) := by
  have hP := hp_hgHeap H b aK aP aG grid
  have hmat := matE (k := 32) hP (by simp only [List.length_append, hgArgs_length, List.length_singleton])
    (p1_aligned H b aK aP aG grid hA C (by omega)) (fun a => p1_gauss H b aK aP aG grid hG C (by omega) a)
  have h2 := bindE (L := hgArgs H b aK aP aG grid ++ [x1 aP]) (o := .add) (a := .var 30) (b := .var 3)
    (x := x2 H aP) (by simp [Atom.WS]) (by simp [Atom.WS])
    (by simp only [Atom.ev, Op.app, hgArgs, List.cons_append, List.nil_append, List.getD_cons_succ,
          List.getD_cons_zero]; push_cast; ring)
    (bdaLe (fun m hp => slice_addr H b aK aP aG grid hp)) hmat
  exact bindE (L := hgArgs H b aK aP aG grid) (o := .add) (a := .var 19) (b := .lit 1) (x := x1 aP)
    (by simp [Atom.WS]) (by simp [Atom.WS])
    (by simp only [Atom.ev, Op.app, hgArgs, List.getD_cons_succ, List.getD_cons_zero]; push_cast; ring)
    (bdaLe (fun m hp => by have := slice_addr H b aK aP aG grid hp; omega)) h2

end P1

/-- **P1** without `FrontOK` (the proof does not use it). -/
theorem aGs_twin_strong : ∃ (T : LProg) (C : ℕ), ∀ (C₀ n p i : ℕ) (H : ChildFrame C₀ n p i (final C₀ n p))
    (b aK aP aG : ℕ) (grid : List ℕ),
    IsTwin T 30 (fun xs mm => xs = hgArgs H b aK aP aG grid ∧ HgHeap H b aK aP aG grid mm)
      (fun _ _ => encGtL (hlay H b grid).aGs)
      (fun _ => C * frontWork H) (fun _ => hgB H b grid C) := by
  obtain ⟨TA, Ca, hA⟩ := HornerTwin.aligned_twin_concrete
  obtain ⟨TG, Cg, hG⟩ := RowsTwin.gauss_twin_concrete
  refine ⟨aGsP TA TG, 3 * Ca + 4 * Cg + 64, fun C₀ n p i H b aK aP aG grid => ?_⟩
  refine wmono (aGs_core H b aK aP aG grid hA hG _ (by omega)) ?_ le_rfl
  have hl : (encAP (hlay H b grid).aPins).length = H.d * H.d * (2 * H.F.K.W) :=
    encAP_length (d := H.d) _ (aligned_length (hlay H b grid).ea (hlay H b grid).e (hlay H b grid).kernel.W
      (hlay H b grid).z (hlay H b grid).ap)
  rw [hl, lay_D, lay_kernel]
  have := ddF H; have := ddkF H; have := kF H; have := one_le_work H
  have e1 : Ca * (H.d * H.d * (H.F.K.W + 1) + 1) ≤ Ca * (3 * frontWork H) := by
    refine Nat.mul_le_mul_left _ ?_
    have : H.d * H.d * (H.F.K.W + 1) = H.d * H.d * H.F.K.W + H.d * H.d := by ring
    omega
  have e2 : Cg * (H.d * H.d + 1) * (H.F.K.W + 1) ≤ Cg * (4 * frontWork H) := by
    rw [Nat.mul_assoc]
    refine Nat.mul_le_mul_left _ ?_
    have : (H.d * H.d + 1) * (H.F.K.W + 1) = H.d * H.d * H.F.K.W + H.d * H.d + H.F.K.W + 1 := by ring
    omega
  have e3 : (3 * Ca + 4 * Cg + 64) * frontWork H =
      3 * (Ca * frontWork H) + 4 * (Cg * frontWork H) + 64 * frontWork H := by ring
  have e4 : Ca * (3 * frontWork H) = 3 * (Ca * frontWork H) := by ring
  have e5 : Cg * (4 * frontWork H) = 4 * (Cg * frontWork H) := by ring
  have e6 : 7 * (H.d * H.d * (2 * H.F.K.W)) = 14 * (H.d * H.d * H.F.K.W) := by ring
  omega

/-- **P1 (`aGs_twin'`)**: proves `HorG.aGs_twin_stmt` from `aGs_twin_strong`. -/
theorem aGs_twin' : ∃ (T : LProg) (C : ℕ), ∀ (C₀ n p i : ℕ) (H : ChildFrame C₀ n p i (final C₀ n p))
    (b aK aP aG : ℕ) (grid : List ℕ), FrontOK H →
    IsTwin T 30 (fun xs mm => xs = hgArgs H b aK aP aG grid ∧ HgHeap H b aK aP aG grid mm)
      (fun _ _ => encGtL (hlay H b grid).aGs)
      (fun _ => C * frontWork H) (fun _ => hgB H b grid C) := by
  obtain ⟨T, C, h⟩ := aGs_twin_strong
  exact ⟨T, C, fun C₀ n p i H b aK aP aG grid _ => h C₀ n p i H b aK aP aG grid⟩

example : aGs_twin_stmt := aGs_twin'

/-! ## P2: the realification gates of the phase array -/

section P2

variable {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p)) (b aK aP aG : ℕ) (grid : List ℕ)

/-- The phase refs as `phaseRefs_twin_stmt` writes them. -/
abbrev refsE : List ℤ := encAP (fun x y a => ((phA H b).numbered grid).refs x y a)

/-- The phase refs (level `30`). -/
theorem p2_refs {TR : LProg} {Cr : ℕ} (hR : PhRTwin TR Cr) (C : ℕ) (hC : Cr + 1 ≤ C) :
    IsTwin (p2Ph TR) 30
      (fun ys m => ys = hgArgs H b aK aP aG grid ∧ HgHeap H b aK aP aG grid m)
      (fun _ _ => refsE H b grid) (fun _ => Cr * phWork (phA H b)) (fun _ => hgB H b grid C) := by
  refine callE (hR (phA H b) grid aG) rfl (by simp [phAtoms2, Atom.WS])
    (lmax_le_hgB H b grid (by omega) (by simp [phAtoms2, Atom.lmax])) ?_ ?_ (fun _ hp => hp.2.2)
  · intro m _
    refine size_le_hgB H b grid C _ _ ?_ (by omega)
    have e : (phA H b).base + (phA H b).z₀ + (phA H b).P + (phA H b).t + Cr * phWork (phA H b) =
        b + 0 + H.C.prime + (H.C.tolerance i + 1) + Cr * phWork (phA H b) := rfl
    rw [e]
    have h1 := b_le_base H b grid; have h2 := base_le_offA H b grid; have h3 := offA_le_offZ H b grid
    have := primeN H; have := (tolK_le H).1
    have h4 : Cr * phWork (phA H b) ≤ Cr * frontWork H := Nat.mul_le_mul_left _ (phWork_le H b)
    have hCF : (Cr + 1) * frontWork H ≤ C * frontWork H := Nat.mul_le_mul_right _ hC
    have e2 : (Cr + 1) * frontWork H = Cr * frontWork H + frontWork H := by ring
    omega
  · rw [phArgs_eq]
    simp only [phAtoms2, argVals, List.map_cons, List.map_nil, Atom.ev, hgArgs, List.getD_cons_succ,
      List.getD_cons_zero]

/-- The aligned phase refs (level `33`). -/
theorem p2_aligned {TA : LProg} {Ca : ℕ} (hA : AlTwin TA Ca) (C : ℕ) (hC : Ca + 5 ≤ C) (a1 : ℕ) :
    IsTwin (p2Al TA) 33
      (fun ys m => ys = hgArgs H b aK aP aG grid ++ [((refsE H b grid).length : ℤ),
          ((a1 + (refsE H b grid).length : ℕ) : ℤ), (a1 : ℤ)] ∧
        (HgHeap H b aK aP aG grid m ∧ HeapAt m a1 (refsE H b grid)))
      (fun _ _ => encAP (hlay H b grid).zPins)
      (fun _ => Ca * ((hlay H b grid).s * (hlay H b grid).s * ((hlay H b grid).kernel.W + 1) + 1))
      (fun _ => hgB H b grid C) := by
  refine callE (hA (hlay H b grid).ez (hlay H b grid).e (hlay H b grid).kernel.W (hlay H b grid).z
    (hlay H b grid).s (WiredScreenNumber.Stage.template H.F.layout 0).W (hlay H b grid).zp a1
    (fun x y k => numbered_refs_length (phA H b) grid x y k)) rfl (by simp [Atom.WS])
    (lmax_le_hgB H b grid (by omega) (by simp [Atom.lmax])) ?_ ?_ (fun _ hp => hp.2)
  · intro m _
    refine size_le_hgB H b grid C _ _ ?_ (by omega)
    rw [lay_s, lay_kernel, lay_ez]
    have := ssF H; have := kF H; have := ph_le H; have := e_le H b grid; have := one_le_work H
    have e : 2 * H.C.drop (i + 1) * H.C.drop (i + 1) = 2 * (H.C.drop (i + 1) * H.C.drop (i + 1)) := by ring
    have hCF : 5 * frontWork H ≤ C * frontWork H := Nat.mul_le_mul_right _ (by omega)
    omega
  · simp only [argVals, List.map_cons, List.map_nil, Atom.ev, hgArgs, List.cons_append,
      List.nil_append, List.getD_cons_succ, List.getD_cons_zero, lay_s, lay_kernel, lay_z, lay_ez]
    rfl

/-- The realification gates of the aligned phase refs (level `36`). -/
theorem p2_gauss {TG : LProg} {Cg : ℕ} (hG : GaTwin TG Cg) (C : ℕ) (hC : Cg + 30 ≤ C) (a1 a2 : ℕ) :
    IsTwin (p2Ga TG) 36
      (fun ys m => ys = hgArgs H b aK aP aG grid ++ [((refsE H b grid).length : ℤ),
          ((a1 + (refsE H b grid).length : ℕ) : ℤ), (a1 : ℤ)] ++
          [((encAP (hlay H b grid).zPins).length : ℤ), ((a2 + (encAP (hlay H b grid).zPins).length : ℕ) : ℤ),
            (a2 : ℤ)] ∧
        ((HgHeap H b aK aP aG grid m ∧ HeapAt m a1 (refsE H b grid)) ∧
          HeapAt m a2 (encAP (hlay H b grid).zPins)))
      (fun _ _ => encGtL (hlay H b grid).zGs)
      (fun _ => Cg * ((hlay H b grid).s * (hlay H b grid).s + 1) * ((hlay H b grid).kernel.W + 1))
      (fun _ => hgB H b grid C) := by
  refine callE (hG (hlay H b grid).s (hlay H b grid).kernel.W (hlay H b grid).kernel.W (hlay H b grid).offA
    (hlay H b grid).z (hlay H b grid).o (hlay H b grid).zPins a2
    (aligned_length (hlay H b grid).ez (hlay H b grid).e (hlay H b grid).kernel.W (hlay H b grid).z
      (hlay H b grid).zp)) rfl (by simp [Atom.WS]) (lmax_le_hgB H b grid (by omega) (by simp [Atom.lmax]))
    ?_ ?_ (fun _ hp => hp.2)
  · intro m _
    refine size_le_hgB H b grid C _ _ ?_ (by omega)
    rw [lay_s, lay_kernel, lay_z, lay_o]
    have h2 := offA_le_offZ H b grid
    have := sF H; have := ssF H; have := sskF H; have := kF H; have := one_le_work H
    have e : 6 * (H.C.drop (i + 1) * H.C.drop (i + 1) + 1) * (H.F.K.W + 1) =
        6 * (H.C.drop (i + 1) * H.C.drop (i + 1) * H.F.K.W) + 6 * (H.C.drop (i + 1) * H.C.drop (i + 1)) +
          6 * H.F.K.W + 6 := by ring
    have hCF : 30 * frontWork H ≤ C * frontWork H := Nat.mul_le_mul_right _ (by omega)
    omega
  · simp only [argVals, List.map_cons, List.map_nil, Atom.ev, hgArgs, List.cons_append,
      List.nil_append, List.getD_cons_succ, List.getD_cons_zero, lay_s, lay_kernel, lay_z, lay_o]
    rfl

/-- **P2, the core**: the program `zGsP` with its exact work. -/
theorem zGs_core {TR TA TG : LProg} {Cr Ca Cg : ℕ} (hR : PhRTwin TR Cr) (hA : AlTwin TA Ca)
    (hG : GaTwin TG Cg) (C : ℕ) (hC : Cr + Ca + Cg + 30 ≤ C) :
    IsTwin (zGsP TR TA TG) 30 (fun xs mm => xs = hgArgs H b aK aP aG grid ∧ HgHeap H b aK aP aG grid mm)
      (fun _ _ => encGtL (hlay H b grid).zGs)
      (fun _ => Cr * phWork (phA H b) + 7 * (refsE H b grid).length +
        (Ca * ((hlay H b grid).s * (hlay H b grid).s * ((hlay H b grid).kernel.W + 1) + 1) +
          7 * (encAP (hlay H b grid).zPins).length +
          Cg * ((hlay H b grid).s * (hlay H b grid).s + 1) * ((hlay H b grid).kernel.W + 1) + 10) + 10)
      (fun _ => hgB H b grid C) := by
  have hP := hp_hgHeap H b aK aP aG grid
  have hbody : ∀ a1 : ℕ, IsTwin (matP 33 (shiftP (p2Al TA) 33 1) (p2Ga TG)) 33
      (fun ys m => ys = hgArgs H b aK aP aG grid ++ [((refsE H b grid).length : ℤ),
          ((a1 + (refsE H b grid).length : ℕ) : ℤ), (a1 : ℤ)] ∧
        (HgHeap H b aK aP aG grid m ∧ HeapAt m a1 (refsE H b grid)))
      (fun _ _ => encGtL (hlay H b grid).zGs)
      (fun _ => Ca * ((hlay H b grid).s * (hlay H b grid).s * ((hlay H b grid).kernel.W + 1) + 1) +
          7 * (encAP (hlay H b grid).zPins).length +
          Cg * ((hlay H b grid).s * (hlay H b grid).s + 1) * ((hlay H b grid).kernel.W + 1) + 10)
      (fun _ => hgB H b grid C) := fun a1 =>
    matE (k := 33) (hP.and (hp_heapAt _ _))
      (by simp only [List.length_append, hgArgs_length, List.length_cons, List.length_nil])
      (p2_aligned H b aK aP aG grid hA C (by omega) a1) (fun a2 => p2_gauss H b aK aP aG grid hG C (by omega) a1 a2)
  exact matE (k := 30) hP (hgArgs_length H b aK aP aG grid) (p2_refs H b aK aP aG grid hR C (by omega)) hbody

end P2

/-- **P2** without `FrontOK` (the proof does not use it). -/
theorem zGs_strong_from_refs (hRefs : FrontTwin.phaseRefs_twin_stmt) : ∃ (T : LProg) (C : ℕ), ∀ (C₀ n p i : ℕ) (H : ChildFrame C₀ n p i (final C₀ n p))
    (b aK aP aG : ℕ) (grid : List ℕ),
    IsTwin T 30 (fun xs mm => xs = hgArgs H b aK aP aG grid ∧ HgHeap H b aK aP aG grid mm)
      (fun _ _ => encGtL (hlay H b grid).zGs)
      (fun _ => C * frontWork H) (fun _ => hgB H b grid C) := by
  obtain ⟨TR, Cr, hR⟩ := hRefs
  obtain ⟨TA, Ca, hA⟩ := HornerTwin.aligned_twin_concrete
  obtain ⟨TG, Cg, hG⟩ := RowsTwin.gauss_twin_concrete
  refine ⟨zGsP TR TA TG, Cr + 3 * Ca + 4 * Cg + 64, fun C₀ n p i H b aK aP aG grid => ?_⟩
  refine wmono (zGs_core H b aK aP aG grid hR hA hG _ (by omega)) ?_ le_rfl
  have hl1 : (refsE H b grid).length =
      H.C.drop (i + 1) * H.C.drop (i + 1) * (2 * (WiredScreenNumber.Stage.template H.F.layout 0).W) :=
    encAP_length (d := H.C.drop (i + 1)) _ (fun x y k => numbered_refs_length (phA H b) grid x y k)
  have hl2 : (encAP (hlay H b grid).zPins).length = H.C.drop (i + 1) * H.C.drop (i + 1) * (2 * H.F.K.W) :=
    encAP_length (d := H.C.drop (i + 1)) _ (aligned_length (hlay H b grid).ez (hlay H b grid).e
      (hlay H b grid).kernel.W (hlay H b grid).z (hlay H b grid).zp)
  rw [hl1, hl2, lay_s, lay_kernel]
  have := ssF H; have := sskF H; have := sspF H; have := kF H; have := one_le_work H
  have e0 : Cr * phWork (phA H b) ≤ Cr * frontWork H := Nat.mul_le_mul_left _ (phWork_le H b)
  have e1 : Ca * (H.C.drop (i + 1) * H.C.drop (i + 1) * (H.F.K.W + 1) + 1) ≤ Ca * (3 * frontWork H) := by
    refine Nat.mul_le_mul_left _ ?_
    have : H.C.drop (i + 1) * H.C.drop (i + 1) * (H.F.K.W + 1) =
        H.C.drop (i + 1) * H.C.drop (i + 1) * H.F.K.W + H.C.drop (i + 1) * H.C.drop (i + 1) := by ring
    omega
  have e2 : Cg * (H.C.drop (i + 1) * H.C.drop (i + 1) + 1) * (H.F.K.W + 1) ≤ Cg * (4 * frontWork H) := by
    rw [Nat.mul_assoc]
    refine Nat.mul_le_mul_left _ ?_
    have : (H.C.drop (i + 1) * H.C.drop (i + 1) + 1) * (H.F.K.W + 1) =
        H.C.drop (i + 1) * H.C.drop (i + 1) * H.F.K.W + H.C.drop (i + 1) * H.C.drop (i + 1) + H.F.K.W + 1 := by
      ring
    omega
  have e3 : (Cr + 3 * Ca + 4 * Cg + 64) * frontWork H =
      Cr * frontWork H + 3 * (Ca * frontWork H) + 4 * (Cg * frontWork H) + 64 * frontWork H := by ring
  have e4 : Ca * (3 * frontWork H) = 3 * (Ca * frontWork H) := by ring
  have e5 : Cg * (4 * frontWork H) = 4 * (Cg * frontWork H) := by ring
  have e6 : 7 * (H.C.drop (i + 1) * H.C.drop (i + 1) * (2 * H.F.K.W)) =
      14 * (H.C.drop (i + 1) * H.C.drop (i + 1) * H.F.K.W) := by ring
  have e7 : 7 * (H.C.drop (i + 1) * H.C.drop (i + 1) * (2 * (WiredScreenNumber.Stage.template H.F.layout 0).W)) =
      14 * (H.C.drop (i + 1) * H.C.drop (i + 1) * (WiredScreenNumber.Stage.template H.F.layout 0).W) := by ring
  omega

/-- **P2 (`zGs_from_refs`)**: conditional proof of `HorG.zGs_twin_stmt` (instantiated below as `zGs_twin'`). -/
theorem zGs_from_refs (hRefs : FrontTwin.phaseRefs_twin_stmt) : ∃ (T : LProg) (C : ℕ), ∀ (C₀ n p i : ℕ) (H : ChildFrame C₀ n p i (final C₀ n p))
    (b aK aP aG : ℕ) (grid : List ℕ), FrontOK H →
    IsTwin T 30 (fun xs mm => xs = hgArgs H b aK aP aG grid ∧ HgHeap H b aK aP aG grid mm)
      (fun _ _ => encGtL (hlay H b grid).zGs)
      (fun _ => C * frontWork H) (fun _ => hgB H b grid C) := by
  obtain ⟨T, C, h⟩ := zGs_strong_from_refs hRefs
  exact ⟨T, C, fun C₀ n p i H b aK aP aG grid _ => h C₀ n p i H b aK aP aG grid⟩

theorem zGs_twin' : zGs_twin_stmt := zGs_from_refs FrontTwin.PhT.phase_refs_checked

example : zGs_twin_stmt := zGs_twin'

end

end HorG

end FrontTwin

end RandomSubcubic

end LinearQuerySynthesis


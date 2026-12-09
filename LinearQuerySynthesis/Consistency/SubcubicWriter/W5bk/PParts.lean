import LinearQuerySynthesis.Consistency.SubcubicWriter.W5bk.PGather

set_option autoImplicit false

/-! Supporting definitions and lemmas (`range_flat`, `tab_twin`, `partT`, `partZ`, `partR`, `partQ`, ...). -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace FrontTwin

namespace HorG

open IBC IBC.LP SLC TwinRC HornerTwin OracleRecords RecursiveSchedule RecordRoot
open IBC.LP.HorE Exec Gen ComplexWireChain ComplexFeedback ComplexFeedbackRoute ComplexFeedbackInput
open ComplexFeedbackFull HorW

theorem range_flat (n : ℕ) : (List.range n).flatMap (fun j : ℕ => [(j : ℤ)]) = encL (List.range' 0 n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, ih, List.range'_concat]
    simp [encL]

section Parts

variable {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p)) (b aK aP aG : ℕ) (grid : List ℕ)

/-- The table `0, …, D - 1` (level `44`). -/
theorem tab_twin (C : ℕ) (aA aQ aR aZ : ℕ) :
    IsTwin tabP 44 (fun ys m => ys = e44 H b aK aP aG grid aA aQ aR aZ ∧ Q44 H b aK aP aG grid aA aQ aR aZ m)
      (fun _ _ => oT H) (fun _ => 6 * frontWork H) (fun _ => hgB H b grid C) := by
  have hP := hp44 H b aK aP aG grid aA aQ aR aZ
  have h := loopE (k := 44) (L := e44 H b aK aP aG grid aA aQ aR aZ) (g := fun j : ℕ => [(j : ℤ)]) (K := H.d) (B := hgB H b grid C) hP rfl
    (c := .var 0) (by simp [Atom.WS]) (by evs_bk) (by simp [Atom.lmax]) (body := outsP [.var 44])
    (by simp [outsP, LProg.WS, Atom.WS])
    (fun j _ => outsE (by simp [Atom.WS]) (by simp [Atom.lmax]) (by evs_bk))
  refine wmono (omono h (range_flat H.d)) ?_ le_rfl
  have := d_le_bigW H; have := bigW_le H; have := one_le_bigW H
  simp only [List.length_singleton]
  omega

/-- **Levels `44`–`48`**: the table, the two table addresses, then `partG`. -/
theorem partT {TQ TG : LProg} {Cq Cg : ℕ} (hOK : FrontOK H) (hq : GaT TQ Cq) (hg : GPolyT TG Cg) (C : ℕ)
    (hC : Cq + Cg + 20 ≤ C) (aA aQ aR aZ : ℕ) :
    IsTwin (portsT TQ TG) 44 (fun ys m => ys = e44 H b aK aP aG grid aA aQ aR aZ ∧
        Q44 H b aK aP aG grid aA aQ aR aZ m)
      (fun _ _ => portsEnc H b grid) (fun _ => (4 * Cq + Cg + 30) * frontWork H) (fun _ => hgB H b grid C) := by
  have hP := hp44 H b aK aP aG grid aA aQ aR aZ
  have hs := s_le_d H
  have hdi := dimi_le H
  have hb : ∀ aT : ℕ, IsTwin (.bind .add (.var 46) (.var 1) (.bind .add (.var 46) (.var 2) (portsG TQ TG))) 47
      (fun ys m => ys = e47 H b aK aP aG grid aA aQ aR aZ aT ∧ Q47' H b aK aP aG grid aA aQ aR aZ aT m)
      (fun _ _ => portsEnc H b grid) (fun _ => 1 + (1 + (4 * Cq + Cg) * frontWork H))
      (fun _ => hgB H b grid C) := fun aT =>
    bindE (x := ((aT + H.C.drop (i + 1) : ℕ) : ℤ)) (by simp [Atom.WS]) (by simp [Atom.WS])
      (by simp only [Op.app]; evs_bk)
      (bdaLe (fun m hm => by have := hm.2.1; rw [oT_length] at this; omega))
      (bindE (x := ((aT + dim H.C i : ℕ) : ℤ)) (by simp [Atom.WS]) (by simp [Atom.WS])
        (by simp only [Op.app]; evs_bk)
        (bdaLe (fun m hm => by have := hm.2.1; rw [oT_length] at this; omega))
        (partG H b aK aP aG grid hOK hq hg C hC aA aQ aR aZ aT))
  refine wmono (matE hP rfl (tab_twin H b aK aP aG grid C aA aQ aR aZ) hb) ?_ le_rfl
  have := oT_le H; have := one_le_work H
  have e : (4 * Cq + Cg + 30) * frontWork H = (4 * Cq + Cg) * frontWork H + 30 * frontWork H := by ring
  omega

/-- **Levels `41`–`43`**: the aligned phase array, then `partT`. -/
theorem partZ {TA TQ TG : LProg} {Ca Cq Cg : ℕ} (hOK : FrontOK H) (hA : AlT TA Ca) (hq : GaT TQ Cq)
    (hg : GPolyT TG Cg) (C : ℕ) (hC : Ca + Cq + Cg + 20 ≤ C) (aA aQ aR : ℕ) :
    IsTwin (portsZ TA TQ TG) 41 (fun ys m => ys = e41 H b aK aP aG grid aA aQ aR ∧
        Q41 H b aK aP aG grid aA aQ aR m)
      (fun _ _ => portsEnc H b grid) (fun _ => (4 * Cq + Cg + Ca + 60) * frontWork H)
      (fun _ => hgB H b grid C) := by
  have hP := hp41 H b aK aP aG grid aA aQ aR
  have hs := s_le_d H
  have hT : IsTwin (TA.call 7 41 [.var 6, .var 7, .var 8, .lit 0, .var 1, .var 29, .var 40]) 41
      (fun ys m => ys = e41 H b aK aP aG grid aA aQ aR ∧ Q41 H b aK aP aG grid aA aQ aR m)
      (fun _ _ => oZ H b grid) (fun _ => Ca * frontWork H) (fun _ => hgB H b grid C) :=
    wmono (callE (hA (Exec.phaseBits (H.C.drop (i + 1)) H.C.K (H.C.tolerance i + 1)) (hlay H b grid).e
      H.F.K.W 0 (H.C.drop (i + 1)) (WiredScreenNumber.Stage.template H.F.layout 0).W (hlay H b grid).zp aR
      (fun x y c => numbered_refs_length (phA H b) grid x y c)) rfl (by simp [Atom.WS])
      (fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Atom.lmax])
      (fun _ _ => le_hgB H b grid 5 (by have := alB_le H b grid hs (ph_le H); omega) (by omega) (by omega))
      (by evs_bk) (fun m hm => hm.2))
      (Nat.mul_le_mul_left _ ((sqW_le_bigW H hs).trans (bigW_le H))) le_rfl
  refine wmono (matE hP rfl hT (fun aZ => partT H b aK aP aG grid hOK hq hg C (by omega) aA aQ aR aZ)) ?_ le_rfl
  have := oZ_le H b grid; have := one_le_work H
  have e : (4 * Cq + Cg + Ca + 60) * frontWork H =
      (4 * Cq + Cg + 30) * frontWork H + Ca * frontWork H + 30 * frontWork H := by ring
  omega

/-- **Levels `38`–`40`**: the phase refs, then `partZ`. -/
theorem partR {TA TR TQ TG : LProg} {Ca Cr Cq Cg : ℕ} (hOK : FrontOK H) (hA : AlT TA Ca) (hR : PrT TR Cr)
    (hq : GaT TQ Cq) (hg : GPolyT TG Cg) (C : ℕ) (hC : Ca + Cr + Cq + Cg + 20 ≤ C) (aA aQ : ℕ) :
    IsTwin (portsR TA TR TQ TG) 38 (fun ys m => ys = e38 H b aK aP aG grid aA aQ ∧
        Q38 H b aK aP aG grid aA aQ m)
      (fun _ _ => portsEnc H b grid) (fun _ => (4 * Cq + Cg + Ca + Cr + 90) * frontWork H)
      (fun _ => hgB H b grid C) := by
  have hP := hp38 H b aK aP aG grid aA aQ
  have hph := phWork_le H b
  have hT : IsTwin (TR.call 9 38 [.var 20, .var 21, .var 22, .var 23, .var 24, .var 25, .var 26, .var 27,
        .var 28]) 38
      (fun ys m => ys = e38 H b aK aP aG grid aA aQ ∧ Q38 H b aK aP aG grid aA aQ m)
      (fun _ _ => oR H b grid) (fun _ => Cr * frontWork H) (fun _ => hgB H b grid C) := by
    refine wmono (callE (hR (phA H b) grid aG) rfl (by simp [Atom.WS]) (by simp [Atom.lmax]) ?_ ?_
      (fun m hm => hm.1.1.2.2)) (Nat.mul_le_mul_left _ hph) le_rfl
    · intro _ _
      refine le_hgB H b grid Cr ?_ (by omega) (by omega)
      have e1 : (phA H b).base = b := rfl
      have e2 : (phA H b).z₀ = 0 := rfl
      have e3 : (phA H b).P = H.C.prime := rfl
      have e4 : (phA H b).t = H.C.tolerance i + 1 := rfl
      have h1 := pub_two_le H 14 15 (by norm_num) (by norm_num)
      rw [pub14, pub15] at h1
      have h2 := (b_le_base H b grid).trans ((base_le_offA H b grid).trans (offA_le_offZ H b grid))
      have h3 := Nat.mul_le_mul_left Cr hph
      omega
    · rw [phArgs_eq]; evs_bk
  refine wmono (matE hP rfl hT (fun aR => partZ H b aK aP aG grid hOK hA hq hg C (by omega) aA aQ aR)) ?_ le_rfl
  have := oR_le H b grid; have := one_le_work H
  have e : (4 * Cq + Cg + Ca + Cr + 90) * frontWork H =
      (4 * Cq + Cg + Ca + 60) * frontWork H + Cr * frontWork H + 30 * frontWork H := by ring
  omega

/-- **Levels `35`–`37`**: the realification port of the selected array, then `partR`. -/
theorem partQ {TA TR TQ TG : LProg} {Ca Cr Cq Cg : ℕ} (hOK : FrontOK H) (hA : AlT TA Ca) (hR : PrT TR Cr)
    (hq : GaT TQ Cq) (hg : GPolyT TG Cg) (C : ℕ) (hC : Ca + Cr + Cq + Cg + 20 ≤ C) (aA : ℕ) :
    IsTwin (portsQ TA TR TQ TG) 35 (fun ys m => ys = e35 H b aK aP aG grid aA ∧
        Q35 H b aK aP aG grid aA m)
      (fun _ _ => portsEnc H b grid) (fun _ => (4 * Cq + 2 * Cg + Ca + Cr + 130) * frontWork H)
      (fun _ => hgB H b grid C) := by
  have hP := hp35 H b aK aP aG grid aA
  have hT : IsTwin (TG.call 7 35 [.var 0, .var 8, .var 8, .var 14, .lit 0, .lit 1, .var 34]) 35
      (fun ys m => ys = e35 H b aK aP aG grid aA ∧ Q35 H b aK aP aG grid aA m)
      (fun _ _ => oQ H b grid) (fun _ => Cg * frontWork H) (fun _ => hgB H b grid C) := by
    refine wmono (callE (hg H.d H.F.K.W H.F.K.W (hlay H b grid).base 0 1 (hlay H b grid).aPins aA
      (fun x y c => aligned_length _ _ _ _ _ x y c)) rfl (by simp [Atom.WS]) ?_ ?_ (by evs_bk)
      (fun m hm => hm.2)) ?_ le_rfl
    · intro x hx
      have := one_le_hgB H b grid (C := C) (by omega)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Atom.lmax, this]
    · intro _ _
      refine le_hgB H b grid 10 ?_ (by omega) (by omega)
      have h1 := gpB_le_bigW H (le_refl H.d)
      have h2 := bigW_le H
      have h3 := (base_le_offA H b grid).trans (offA_le_offZ H b grid)
      omega
    · rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ ((sq_le_bigW H (le_refl _)).trans (bigW_le H))
  refine wmono (matE hP rfl hT (fun aQ => partR H b aK aP aG grid hOK hA hR hq hg C hC aA aQ)) ?_ le_rfl
  have := oQ_le H b grid; have := one_le_work H
  have e : (4 * Cq + 2 * Cg + Ca + Cr + 130) * frontWork H =
      (4 * Cq + Cg + Ca + Cr + 90) * frontWork H + Cg * frontWork H + 40 * frontWork H := by ring
  omega

/-- **Levels `32`–`34`**: the aligned selected array, then `partQ`. -/
theorem partA {TA TR TQ TG : LProg} {Ca Cr Cq Cg : ℕ} (hOK : FrontOK H) (hA : AlT TA Ca) (hR : PrT TR Cr)
    (hq : GaT TQ Cq) (hg : GPolyT TG Cg) (C : ℕ) (hC : Ca + Cr + Cq + Cg + 20 ≤ C) :
    IsTwin (portsA TA TR TQ TG) 32 (fun ys m => ys = e32 H b aK aP aG grid ∧ HgHeap H b aK aP aG grid m)
      (fun _ _ => portsEnc H b grid) (fun _ => (4 * Cq + 2 * Cg + 2 * Ca + Cr + 160) * frontWork H)
      (fun _ => hgB H b grid C) := by
  have hP := hp_hgHeap H b aK aP aG grid
  have hT : IsTwin (TA.call 7 32 [.var 5, .var 7, .var 8, .lit 0, .var 0, .var 4, .var 31]) 32
      (fun ys m => ys = e32 H b aK aP aG grid ∧ HgHeap H b aK aP aG grid m)
      (fun _ _ => oA H b grid) (fun _ => Ca * frontWork H) (fun _ => hgB H b grid C) :=
    wmono (callE (hA (H.C.mixBits i) (hlay H b grid).e H.F.K.W 0 H.d H.F.layout.outW (hlay H b grid).ap
      (aP + 1 + (H.C.K₁ + H.C.K₂)) (fun x y c => slices_length H (nxt H b grid) x y c)) rfl (by simp [Atom.WS])
      (fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Atom.lmax])
      (fun _ _ => le_hgB H b grid 5 (by have := alB_le H b grid (le_refl H.d) (mix_le H); omega) (by omega)
        (by omega))
      (by evs_bk) (fun m hm => slices_heapAt H hm.2.1))
      (Nat.mul_le_mul_left _ ((sqW_le_bigW H (le_refl _)).trans (bigW_le H))) le_rfl
  refine wmono (matE hP rfl hT (fun aA => partQ H b aK aP aG grid hOK hA hR hq hg C hC aA)) ?_ le_rfl
  have := oA_le H b grid; have := one_le_work H
  have e : (4 * Cq + 2 * Cg + 2 * Ca + Cr + 160) * frontWork H =
      (4 * Cq + 2 * Cg + Ca + Cr + 130) * frontWork H + Ca * frontWork H + 30 * frontWork H := by ring
  omega

/-- The selector's flag and code pins lie below the heap length. -/
theorem pins_addr {m : Mem} (hm : HgHeap H b aK aP aG grid m) : aP + 1 + (H.C.K₁ + H.C.K₂) ≤ m.heap.length := by
  have h1 := hm.2.1.1
  have h2 := mux_pins_length H (nxt H b grid)
  simp only [encL, List.length_map] at h1
  omega

/-- **Levels `30`–`31`**, then `partA`: the whole program. -/
theorem partTop {TA TR TQ TG : LProg} {Ca Cr Cq Cg : ℕ} (hOK : FrontOK H) (hA : AlT TA Ca) (hR : PrT TR Cr)
    (hq : GaT TQ Cq) (hg : GPolyT TG Cg) (C : ℕ) (hC : Ca + Cr + Cq + Cg + 20 ≤ C) :
    IsTwin (portsP TA TR TQ TG) 30 (fun ys m => ys = hgArgs H b aK aP aG grid ∧ HgHeap H b aK aP aG grid m)
      (fun _ _ => portsEnc H b grid) (fun _ => 1 + (1 + (4 * Cq + 2 * Cg + 2 * Ca + Cr + 160) * frontWork H))
      (fun _ => hgB H b grid C) :=
  bindE (x := ((aP + 1 : ℕ) : ℤ)) (by simp [Atom.WS]) (by simp [Atom.WS])
    (by simp only [Op.app, Atom.ev, hgArgs, List.getD_cons_succ, List.getD_cons_zero]; push_cast; ring)
    (bdaLe (fun m hm => by have := pins_addr H b aK aP aG grid hm; omega))
    (bindE (x := ((aP + 1 + (H.C.K₁ + H.C.K₂) : ℕ) : ℤ)) (by simp [Atom.WS]) (by simp [Atom.WS])
      (by
        simp only [Op.app, Atom.ev, hgArgs, List.cons_append, List.nil_append, List.getD_cons_succ,
          List.getD_cons_zero]
        push_cast; ring)
      (bdaLe (fun m hm => pins_addr H b aK aP aG grid hm))
      (partA H b aK aP aG grid hOK hA hR hq hg C hC))

end Parts

end HorG

end FrontTwin

end RandomSubcubic

end LinearQuerySynthesis

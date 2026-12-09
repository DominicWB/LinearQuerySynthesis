import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ai.Complete

set_option autoImplicit false

/-! # Complete-screen twins `complete_twin'` and `completeFlag_twin'` -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace ScreenTwin

open IBC IBC.LP SLC TwinRC Exec ComplexWireChain GateTwin HornerTwin

/-- The bound facts shared by the two target forms. -/
theorem cm_facts (K : Kernel) (d u g W : ℕ) (j : ℕ) (hj : 1 ≤ j) :
    1 ≤ (K.k ^ K.h + 1) ^ 2 * (K.W + 1) ∧
      (K.k ^ K.h + 1) ^ 2 * (K.W + 1) ≤ (u + 1) * ((K.k ^ K.h + 1) ^ 2 * (K.W + 1) + g) ∧
      d + 1 ≤ (d + 1) * (W + 1) ∧ (d + 1) * (W + 1) ≤ (d + 1) * (W + 1) ^ j ∧ W ≤ (d + 1) * (W + 1) ^ j := by
  have hX : 1 ≤ (K.k ^ K.h + 1) ^ 2 * (K.W + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hWj : W + 1 ≤ (W + 1) ^ j := by
    calc W + 1 = (W + 1) ^ 1 := (pow_one _).symm
      _ ≤ (W + 1) ^ j := Nat.pow_le_pow_right (by omega) hj
  refine ⟨hX, ?_, Nat.le_mul_of_pos_right _ (by omega), Nat.mul_le_mul_left _ hWj, ?_⟩
  · calc (K.k ^ K.h + 1) ^ 2 * (K.W + 1) ≤ (K.k ^ K.h + 1) ^ 2 * (K.W + 1) + g := Nat.le_add_right _ _
      _ ≤ (u + 1) * ((K.k ^ K.h + 1) ^ 2 * (K.W + 1) + g) := Nat.le_mul_of_pos_left _ (by omega)
  · calc W ≤ W + 1 := Nat.le_succ W
      _ ≤ (W + 1) ^ j := hWj
      _ ≤ (d + 1) * (W + 1) ^ j := Nat.le_mul_of_pos_left _ (by omega)

/-- **`complete_twin'`**, from `plan_twin'` and `onWires_twin'`, with constant `C = C_plan + C_ow + 1000`. -/
theorem complete_twin' : ∃ (T : LProg) (C : ℕ), ∀ (K : Kernel) (d base z o u e v c : ℕ)
    (H : d + d ≤ K.k ^ K.h) (A : Port (d + d) (d + d)) (aA aG aT : ℕ),
    (∀ g ∈ K.gs, g.Reads (K.p + K.gs.length)) →
    IsTwin T 14 (fun xs m => xs = [(base : ℤ), (z : ℤ), (o : ℤ), (u : ℤ), (e : ℤ), (v : ℤ), (c : ℤ), (d : ℤ),
          (K.W : ℤ), ((K.k ^ K.h : ℕ) : ℤ), (K.gs.length : ℤ), (aA : ℤ), (aG : ℤ), (aT : ℤ)] ∧
        HeapAt m aA (encPort K.W A) ∧ HeapAt m aG (encGtL K.gs) ∧ HeapAt m aT (encPort K.W (kOut K)))
      (fun _ _ => encGtL (WiredScreen.complete K base z o H A u e v c).1)
      (fun _ => C * ((u + 1) * ((K.k ^ K.h + 1) ^ 2 * (K.W + 1) + K.gs.length) +
        (d + 1) * (WiredScreen.width d (WiredScreen.gramE e u) u (WiredScreen.numBits e v c u) + 1) ^ 2))
      (fun _ => (base + (u + 1) * K.cost + C * (d + 1) *
        (WiredScreen.width d (WiredScreen.gramE e u) u (WiredScreen.numBits e v c u) + 1) ^ 2).size +
        6 * u + WiredScreen.gramE e u + C) := by
  obtain ⟨TP, CP, hP⟩ := plan_twin'
  obtain ⟨TO, CO, hO⟩ := onWires_twin'
  refine ⟨cmP TP TO, CP + CO + 1000, fun K d base z o u e v c H A aA aG aT hR => ?_⟩
  have hQ : MS (powQ K d A aA aG aT) := MS_and MS_heapAt (MS_and MS_heapAt MS_heapAt)
  have hrest := cm_rest TO
    (fun s e u v base z₀ z₁ pins => encGtL (WiredScreen.onWires s e u v base z₀ z₁ pins).1)
    (fun s e u v => CO * (s + 1) * (WiredScreen.width s e u v + 1) ^ 2)
    (fun s e u v base => (base + CO * (s + 1) * (WiredScreen.width s e u v + 1) ^ 2).size + 6 * u + e + CO)
    hO K d base z o u e v c H A aA aG aT
  have hplan := callE (k := 14) (L := cmL14 K d base z o u e v c aA aG aT)
    (pre := PE (cmL14 K d base z o u e v c aA aG aT) (powQ K d A aA aG aT))
    (hP K d base z o u H A aA aG aT hR)
    [.var 0, .var 1, .var 2, .var 3, .var 7, .var 8, .var 9, .var 10, .var 11, .var 12, .var 13] rfl
    (by simp [Atom.WS]) (by simp [argVals, Atom.ev]) (fun _ h => h.2) (fun _ _ h => h.1)
    (by simp [TW5.argsLmax, Atom.lmax])
  set Wd := WiredScreen.width d (WiredScreen.gramE e u) u (WiredScreen.numBits e v c u) with hWd
  obtain ⟨f1, f2, f3, f4, f5⟩ := cm_facts K d u K.gs.length Wd 2 (by norm_num)
  refine (seqE hQ hplan hrest).mono (fun _ _ _ h => h) (fun _ _ _ _ => ?_) (fun _ => ?_) (fun _ => ?_)
  · have hc1 : (WiredScreen.complete K base z o H A u e v c).1 = (ComplexGram.plan K base z o H A u).gs ++
        (WiredScreen.onWires d (WiredScreen.gramE e u) u (WiredScreen.numBits e v c u) (base + (u + 1) * K.cost)
          z o (WiredScreen.diagPins (ComplexGram.plan K base z o H A u).out K.W Wd)).1 := by
      simp only [WiredScreen.complete, plan_len, Wd]
    rw [hc1, encGtL_append]
  · have e1 : CP * (u + 1) * ((K.k ^ K.h + 1) ^ 2 * (K.W + 1) + K.gs.length) =
        CP * ((u + 1) * ((K.k ^ K.h + 1) ^ 2 * (K.W + 1) + K.gs.length)) := by ring
    have e2 : CO * (d + 1) * (Wd + 1) ^ 2 = CO * ((d + 1) * (Wd + 1) ^ 2) := by ring
    have e3 : (CP + CO + 1000) * ((u + 1) * ((K.k ^ K.h + 1) ^ 2 * (K.W + 1) + K.gs.length) +
        (d + 1) * (Wd + 1) ^ 2) =
        CP * ((u + 1) * ((K.k ^ K.h + 1) ^ 2 * (K.W + 1) + K.gs.length)) + CO * ((d + 1) * (Wd + 1) ^ 2) +
        (CP * ((d + 1) * (Wd + 1) ^ 2) + CO * ((u + 1) * ((K.k ^ K.h + 1) ^ 2 * (K.W + 1) + K.gs.length))) +
        1000 * ((u + 1) * ((K.k ^ K.h + 1) ^ 2 * (K.W + 1) + K.gs.length)) + 1000 * ((d + 1) * (Wd + 1) ^ 2) := by
      ring
    rw [e1, e2, e3]
    omega
  · have hC : CO * (d + 1) * (Wd + 1) ^ 2 ≤ (CP + CO + 1000) * (d + 1) * (Wd + 1) ^ 2 := by gcongr; omega
    have hC' : Wd ≤ (CP + CO + 1000) * (d + 1) * (Wd + 1) ^ 2 := by
      have : (d + 1) * (Wd + 1) ^ 2 ≤ (CP + CO + 1000) * (d + 1) * (Wd + 1) ^ 2 := by
        rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ (by omega)
      omega
    have s1 := Nat.size_le_size (Nat.le_add_right (base + (u + 1) * K.cost)
      ((CP + CO + 1000) * (d + 1) * (Wd + 1) ^ 2))
    have s2 := Nat.size_le_size (Nat.add_le_add_left hC (base + (u + 1) * K.cost))
    have s3 := Nat.size_le_size (le_trans hC' (Nat.le_add_left _ (base + (u + 1) * K.cost)))
    omega

/-- **The flag of the complete screen without the reading condition** (stronger: the flag program never
reads the kernel's gate list). -/
theorem completeFlag_twin_noR : ∃ (T : LProg) (C : ℕ), ∀ (K : Kernel) (d base z o u e v c : ℕ)
    (H : d + d ≤ K.k ^ K.h) (A : Port (d + d) (d + d)) (aA aG aT : ℕ),
    IsTwin T 14 (fun xs m => xs = [(base : ℤ), (z : ℤ), (o : ℤ), (u : ℤ), (e : ℤ), (v : ℤ), (c : ℤ), (d : ℤ),
          (K.W : ℤ), ((K.k ^ K.h : ℕ) : ℤ), (K.gs.length : ℤ), (aA : ℤ), (aG : ℤ), (aT : ℤ)] ∧
        HeapAt m aA (encPort K.W A) ∧ HeapAt m aG (encGtL K.gs) ∧ HeapAt m aT (encPort K.W (kOut K)))
      (fun _ _ => [(((WiredScreen.complete K base z o H A u e v c).2 : ℕ) : ℤ)])
      (fun _ => C * ((u + 1) * ((K.k ^ K.h + 1) ^ 2 * (K.W + 1) + K.gs.length) +
        (d + 1) * (WiredScreen.width d (WiredScreen.gramE e u) u (WiredScreen.numBits e v c u) + 1) ^ 3))
      (fun _ => (base + (u + 1) * K.cost + C * (d + 1) *
        (WiredScreen.width d (WiredScreen.gramE e u) u (WiredScreen.numBits e v c u) + 1) ^ 3).size +
        6 * u + WiredScreen.gramE e u + C) := by
  obtain ⟨TF, CF, hF⟩ := flag_twin'
  refine ⟨cmRest TF, CF + 1000, fun K d base z o u e v c H A aA aG aT => ?_⟩
  have hrest := cm_rest TF
    (fun s e u v base z₀ z₁ pins => [((WiredScreen.flag s e u v base z₀ z₁ pins : ℕ) : ℤ)])
    (fun s e u v => CF * (s + 1) * (WiredScreen.width s e u v + 1) ^ 3)
    (fun s e u v base => (base + CF * (s + 1) * (WiredScreen.width s e u v + 1) ^ 3).size + 6 * u + e + CF)
    hF K d base z o u e v c H A aA aG aT
  set Wd := WiredScreen.width d (WiredScreen.gramE e u) u (WiredScreen.numBits e v c u) with hWd
  obtain ⟨f1, f2, f3, f4, f5⟩ := cm_facts K d u K.gs.length Wd 3 (by norm_num)
  refine hrest.mono (fun _ _ _ h => h) (fun _ _ _ _ => ?_) (fun _ => ?_) (fun _ => ?_)
  · simp only [WiredScreen.complete, WiredScreen.flag, plan_len, Wd]
  · have e2 : CF * (d + 1) * (Wd + 1) ^ 3 = CF * ((d + 1) * (Wd + 1) ^ 3) := by ring
    have e3 : (CF + 1000) * ((u + 1) * ((K.k ^ K.h + 1) ^ 2 * (K.W + 1) + K.gs.length) +
        (d + 1) * (Wd + 1) ^ 3) =
        CF * ((d + 1) * (Wd + 1) ^ 3) + CF * ((u + 1) * ((K.k ^ K.h + 1) ^ 2 * (K.W + 1) + K.gs.length)) +
        1000 * ((u + 1) * ((K.k ^ K.h + 1) ^ 2 * (K.W + 1) + K.gs.length)) + 1000 * ((d + 1) * (Wd + 1) ^ 3) := by
      ring
    rw [e2, e3]
    omega
  · have hC : CF * (d + 1) * (Wd + 1) ^ 3 ≤ (CF + 1000) * (d + 1) * (Wd + 1) ^ 3 := by gcongr; omega
    have hC' : Wd ≤ (CF + 1000) * (d + 1) * (Wd + 1) ^ 3 := by
      have : (d + 1) * (Wd + 1) ^ 3 ≤ (CF + 1000) * (d + 1) * (Wd + 1) ^ 3 := by
        rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ (by omega)
      omega
    have s1 := Nat.size_le_size (Nat.le_add_right (base + (u + 1) * K.cost)
      ((CF + 1000) * (d + 1) * (Wd + 1) ^ 3))
    have s2 := Nat.size_le_size (Nat.add_le_add_left hC (base + (u + 1) * K.cost))
    have s3 := Nat.size_le_size (le_trans hC' (Nat.le_add_left _ (base + (u + 1) * K.cost)))
    omega

/-- **`completeFlag_twin'`** (from `completeFlag_twin_noR`; the reading hypothesis is unused). -/
theorem completeFlag_twin' : ∃ (T : LProg) (C : ℕ), ∀ (K : Kernel) (d base z o u e v c : ℕ)
    (H : d + d ≤ K.k ^ K.h) (A : Port (d + d) (d + d)) (aA aG aT : ℕ),
    (∀ g ∈ K.gs, g.Reads (K.p + K.gs.length)) →
    IsTwin T 14 (fun xs m => xs = [(base : ℤ), (z : ℤ), (o : ℤ), (u : ℤ), (e : ℤ), (v : ℤ), (c : ℤ), (d : ℤ),
          (K.W : ℤ), ((K.k ^ K.h : ℕ) : ℤ), (K.gs.length : ℤ), (aA : ℤ), (aG : ℤ), (aT : ℤ)] ∧
        HeapAt m aA (encPort K.W A) ∧ HeapAt m aG (encGtL K.gs) ∧ HeapAt m aT (encPort K.W (kOut K)))
      (fun _ _ => [(((WiredScreen.complete K base z o H A u e v c).2 : ℕ) : ℤ)])
      (fun _ => C * ((u + 1) * ((K.k ^ K.h + 1) ^ 2 * (K.W + 1) + K.gs.length) +
        (d + 1) * (WiredScreen.width d (WiredScreen.gramE e u) u (WiredScreen.numBits e v c u) + 1) ^ 3))
      (fun _ => (base + (u + 1) * K.cost + C * (d + 1) *
        (WiredScreen.width d (WiredScreen.gramE e u) u (WiredScreen.numBits e v c u) + 1) ^ 3).size +
        6 * u + WiredScreen.gramE e u + C) := by
  obtain ⟨T, C, h⟩ := completeFlag_twin_noR
  exact ⟨T, C, fun K d base z o u e v c H A aA aG aT _ => h K d base z o u e v c H A aA aG aT⟩

end ScreenTwin

end RandomSubcubic

end LinearQuerySynthesis


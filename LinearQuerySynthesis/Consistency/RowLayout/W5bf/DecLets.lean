import LinearQuerySynthesis.Consistency.RowLayout.W5bf.Kit
import LinearQuerySynthesis.Consistency.RowLayout.W5ba.FqPrms
import LinearQuerySynthesis.Consistency.RowLayout.W5bb.FqTabFrozen
set_option autoImplicit false

/-!
# The decoder let-program from its six numbers

`decP_pt`: from `W, s, L, P, KM, A` the program `decP` writes the TwinLX encoding of the decoder
`FqC.QPar.Dec ⟨W, s, L, P, KM, A⟩ 1 (L + 2)`: it copies the 19 numbers `FqT.prms` (1a) and the three
tables `fqTab` (1b) to the heap, writes the directory of the tables, and runs the compiled template
`dec_twin`. `decLets_twin`: combines `fqPrms_twin_le` (under `P ≤ 2^(KM + A)`) and `fqTab_twin_W5bb`.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace W5bf

open SLC IBC IBC.LP IBC.LP.TW5 IBC.LP.W5ag TwinRC

/-- The decoder's parameters. -/
abbrev qp (W s L P KM A : ℕ) : FqC.QPar := ⟨W, s, L, P, KM, A⟩

/-- The decoder's let-program from `W, s, L, P, KM, A` (levels `0..5`). -/
def decP (TP TT : LProg) : LProg :=
  matP 6 (shiftP (TP.call 6 6 [av 0, av 1, av 2, av 3, av 4, av 5]) 6 1)
    (matP 9 (shiftP (TT.call 3 9 [av 1, av 2, av 3]) 9 1)
      (.bind .add (av 11) (av 1) (.bind .mul (av 1) (av 2) (.bind .add (av 12) (av 13)
        (.bind .add (av 2) (al 1)
          (matP 16 (shiftP (outs [av 11, av 1, av 12, av 13, av 14, av 15]) 16 1)
            ((IBC.LP.TC.cP IBC.LP.TC.Y0 [] Gen.FqT.decT 4).call 4 19 [av 8, av 18, av 18, al 0])))))))

/-- The six parameters. -/
abbrev eA (W s L P KM A : ℕ) : List ℤ := [(W : ℤ), (s : ℤ), (L : ℤ), (P : ℤ), (KM : ℤ), (A : ℤ)]

theorem fqTab_eq (W s L P KM A : ℕ) :
    IBC.LP.TC.fqTab ⟨0, s, L, P, 0, 0⟩ = IBC.LP.TC.fqTab (qp W s L P KM A) := rfl

theorem natAbs_le_heap {x : ℕ} {Z k : ℕ} {m : Mem} (h : x ≤ m.heap.length) (h2 : m.heap.length + k < 2 ^ Z) :
    ((x : ℕ) : ℤ).natAbs < 2 ^ Z := by
  rw [Int.natAbs_natCast]; omega

theorem le_c19 (cP cT x : ℕ) : 19 ≤ (cP + cT + 19) * (x + 1) :=
  le_trans (by omega : 19 ≤ (cP + cT + 19) * 1) (Nat.mul_le_mul_left _ (by omega))

theorem mul_le_64cube (a b : ℕ) : (a + 1) * (b + 1) ≤ 64 * (a + b + 1) ^ 3 := by
  have h1 : (a + 1) * (b + 1) ≤ (a + b + 1) * (a + b + 1) := Nat.mul_le_mul (by omega) (by omega)
  have h2 : (a + b + 1) * (a + b + 1) ≤ (a + b + 1) * (a + b + 1) * (a + b + 1) :=
    Nat.le_mul_of_pos_right _ (by omega)
  have h3 : (a + b + 1) ^ 3 = (a + b + 1) * (a + b + 1) * (a + b + 1) := by ring
  omega

theorem work_arith (cP cT F s L p KM A : ℕ) :
    cP * (KM + A + p + 1) + 7 * 19 + (cT * (s + 1) * (L + 1) * (p + 1) + 7 * (s + s * L + (L + 1)) +
      (1 + (1 + (1 + (1 + (2 * 6 + 7 * 6 + 23098 * (F + 1) + 10))))) + 10) + 10 ≤
    (cP + cT + 23098 + 300) * (F + (s + 1) * (L + 1) * (p + 1) + KM + A + 1) := by
  have hX1 : s + s * L + (L + 1) ≤ (s + 1) * (L + 1) * (p + 1) := by
    have e : s + s * L + (L + 1) = (s + 1) * (L + 1) := by ring
    rw [e]; exact Nat.le_mul_of_pos_right _ (by omega)
  have hX2 : p + 1 ≤ (s + 1) * (L + 1) * (p + 1) := Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (by omega))
  rw [show cT * (s + 1) * (L + 1) * (p + 1) = cT * ((s + 1) * (L + 1) * (p + 1)) by ring]
  generalize (s + 1) * (L + 1) * (p + 1) = X at *
  have i1 : cP * (KM + A + p + 1) ≤ cP * (F + X + KM + A + 1) := Nat.mul_le_mul_left _ (by omega)
  have i2 : cT * X ≤ cT * (F + X + KM + A + 1) := Nat.mul_le_mul_left _ (by omega)
  rw [Nat.add_mul (cP + cT + 23098) 300, Nat.add_mul (cP + cT) 23098, Nat.add_mul cP cT]
  omega

theorem decP_pt {TP TT : LProg} {cP cT : ℕ}
    (hTP : ∀ W s L P KM A : ℕ, P ≤ 2 ^ (KM + A) → IsTwin TP 6 (fun xs _ => xs = eA W s L P KM A)
      (fun _ _ => encL (Gen.FqT.prms ⟨W, s, L, P, KM, A⟩ 1 (L + 2)))
      (fun _ => cP * (KM + A + P.size + 1))
      (fun _ => (64 * (s + L + 1) ^ 3).size + cP * (KM + A + P.size + 1)))
    (hTT : ∀ s L P : ℕ, P.Prime → IsTwin TT 3 (fun xs _ => xs = [(s : ℤ), (L : ℤ), (P : ℤ)])
      (fun _ _ => (IBC.LP.TC.fqTab ⟨0, s, L, P, 0, 0⟩).flatten)
      (fun _ => cT * (s + 1) * (L + 1) * (P.size + 1))
      (fun _ => ((s + 1) * (L + 1)).size + cT * (P.size + 1)))
    (W s L P KM A : ℕ) (hP : P.Prime) (hPle : P ≤ 2 ^ (KM + A)) :
    PT (decP TP TT) (eA W s L P KM A) (fun _ => True)
      (TwinLX.encLEs (((qp W s L P KM A).Dec 1 (L + 2)).map Refined.LX.LE.e))
      ((cP + cT + 23098 + 300) * (Gen.FqT.fqOps (qp W s L P KM A) + (s + 1) * (L + 1) * (P.size + 1) + KM + A + 1))
      ((13 * IBC.LP.TC.fqM (qp W s L P KM A) 1 (L + 2) ^ 3).size + (64 * (s + L + 1) ^ 3).size +
        (cP + cT + 19) * (KM + A + P.size + 1)) := by
  set R := qp W s L P KM A with hR
  set B := (13 * IBC.LP.TC.fqM R 1 (L + 2) ^ 3).size + (64 * (s + L + 1) ^ 3).size +
    (cP + cT + 19) * (KM + A + P.size + 1) with hB
  set V1 := encL (Gen.FqT.prms R 1 (L + 2)) with hV1
  set t0 := (IBC.LP.TC.fqTab R).getD 0 [] with ht0
  set t1 := (IBC.LP.TC.fqTab R).getD 1 [] with ht1
  set t2 := (IBC.LP.TC.fqTab R).getD 2 [] with ht2
  have hV2 : (IBC.LP.TC.fqTab ⟨0, s, L, P, 0, 0⟩).flatten = t0 ++ (t1 ++ t2) := by
    rw [fqTab_eq W s L P KM A]; simp [IBC.LP.TC.fqTab, t0, t1, t2, R]
  have l0 : t0.length = s := by simp [t0, IBC.LP.TC.fqTab, R]
  have l1 : t1.length = s * L := by simp [t1, IBC.LP.TC.fqTab, R]
  have l2 : t2.length = L + 1 := by simp [t2, IBC.LP.TC.fqTab, R]
  set V2 := t0 ++ (t1 ++ t2) with hV2d
  have lV1 : V1.length = 19 := by simp [V1, encL, Gen.FqT.prms]
  have lV2 : V2.length = s + s * L + (L + 1) := by simp [V2, l0, l1, l2]; omega
  have hP1 : 1 ≤ P := hP.one_lt.le
  have hS1 : HMono (fun m : Mem => True ∧ HeapAt m 0 V1) := hmono_and hmono_true (hmono_heapAt _ _)
  -- the call of the compiled decoder template
  have hD : ∀ a1 a2 a3 : ℕ,
      let E3 := eA W s L P KM A ++ [(V1.length : ℤ), ((a1 + V1.length : ℕ) : ℤ), (a1 : ℤ)] ++
        [(V2.length : ℤ), ((a2 + V2.length : ℕ) : ℤ), (a2 : ℤ)] ++ [((a2 + s : ℕ) : ℤ)] ++ [((s * L : ℕ) : ℤ)] ++
        [((a2 + s + s * L : ℕ) : ℤ)] ++ [((L + 1 : ℕ) : ℤ)]
      let V3 := encL [a2, s, a2 + s, s * L, a2 + s + s * L, L + 1]
      PT ((IBC.LP.TC.cP IBC.LP.TC.Y0 [] Gen.FqT.decT 4).call 4 19 [av 8, av 18, av 18, al 0])
        (E3 ++ [(V3.length : ℤ), ((a3 + V3.length : ℕ) : ℤ), (a3 : ℤ)])
        (fun m => (((True ∧ HeapAt m a1 V1) ∧ HeapAt m a2 V2) ∧ HeapAt m a3 V3))
        (TwinLX.encLEs ((R.Dec 1 (L + 2)).map Refined.LX.LE.e)) (23098 * (Gen.FqT.fqOps R + 1)) B := by
    intro a1 a2 a3 E3 V3
    have h := pt_call (L := E3 ++ [(V3.length : ℤ), ((a3 + V3.length : ℕ) : ℤ), (a3 : ℤ)])
      (Q := fun m => (((True ∧ HeapAt m a1 V1) ∧ HeapAt m a2 V2) ∧ HeapAt m a3 V3))
      (IBC.LP.TC.dec_twin R 1 (L + 2) a1 a3 a3 hP1) [av 8, av 18, av 18, al 0] rfl
      (by simp [Atom.WS, E3, V3])
      (fun m hm => by
        refine ⟨by simp [argVals, Atom.ev, E3, V3], hm.1.1.2, ?_⟩
        have hT := hm.1.2
        have hZ := hm.2
        intro t ht
        have ht3 : t < 3 := by simpa [IBC.LP.TC.fqTab] using ht
        have hZ1 : HeapAt m a3 [(a2 : ℤ), (s : ℤ)] := by
          have := heapAt_take (l₁ := [(a2 : ℤ), (s : ℤ)]) (l₂ := encL [a2 + s, s * L, a2 + s + s * L, L + 1])
            (by simpa [V3, encL] using hZ)
          exact this
        have hZ2 : HeapAt m (a3 + 2) [((a2 + s : ℕ) : ℤ), ((s * L : ℕ) : ℤ)] := by
          have := heapAt_drop (l₁ := [(a2 : ℤ), (s : ℤ)]) (l₂ := encL [a2 + s, s * L, a2 + s + s * L, L + 1])
            (by simpa [V3, encL] using hZ)
          exact heapAt_take (l₂ := encL [a2 + s + s * L, L + 1]) (by simpa [encL] using this)
        have hZ3 : HeapAt m (a3 + 2 * 2) [((a2 + s + s * L : ℕ) : ℤ), ((L + 1 : ℕ) : ℤ)] := by
          have := heapAt_drop (l₁ := [(a2 : ℤ), (s : ℤ), ((a2 + s : ℕ) : ℤ), ((s * L : ℕ) : ℤ)])
            (l₂ := encL [a2 + s + s * L, L + 1]) (by simpa [V3, encL] using hZ)
          simpa [encL] using this
        have hT0 : HeapAt m a2 t0 := heapAt_take hT
        have hT1 : HeapAt m (a2 + s) t1 := by
          have := heapAt_take (heapAt_drop hT); rwa [l0] at this
        have hT2 : HeapAt m (a2 + s + s * L) t2 := by
          have := heapAt_drop (heapAt_drop hT); rw [l0, l1] at this; exact this
        interval_cases t
        · refine ⟨a2, ?_, hT0⟩
          show HeapAt m (a3 + 2 * 0) [(a2 : ℤ), (t0.length : ℤ)]
          rw [l0]; simpa using hZ1
        · refine ⟨a2 + s, ?_, hT1⟩
          show HeapAt m (a3 + 2 * 1) [((a2 + s : ℕ) : ℤ), (t1.length : ℤ)]
          rw [l1]; simpa using hZ2
        · refine ⟨a2 + s + s * L, ?_, hT2⟩
          show HeapAt m (a3 + 2 * 2) [((a2 + s + s * L : ℕ) : ℤ), (t2.length : ℤ)]
          rw [l2]; exact hZ3)
      (fun _ _ => rfl)
    have e : (E3 ++ [(V3.length : ℤ), ((a3 + V3.length : ℕ) : ℤ), (a3 : ℤ)]).length = 19 := by simp [E3]
    rw [e] at h
    refine pt_mono h le_rfl (max_le ?_ (by simp [argsLmax, Atom.lmax]))
    rw [hB]; have := le_c19 cP cT (KM + A + P.size); omega
  -- the directory of the tables
  have hM3 : ∀ a1 a2 : ℕ,
      let E3 := eA W s L P KM A ++ [(V1.length : ℤ), ((a1 + V1.length : ℕ) : ℤ), (a1 : ℤ)] ++
        [(V2.length : ℤ), ((a2 + V2.length : ℕ) : ℤ), (a2 : ℤ)] ++ [((a2 + s : ℕ) : ℤ)] ++ [((s * L : ℕ) : ℤ)] ++
        [((a2 + s + s * L : ℕ) : ℤ)] ++ [((L + 1 : ℕ) : ℤ)]
      PT (matP 16 (shiftP (outs [av 11, av 1, av 12, av 13, av 14, av 15]) 16 1)
            ((IBC.LP.TC.cP IBC.LP.TC.Y0 [] Gen.FqT.decT 4).call 4 19 [av 8, av 18, av 18, al 0]))
        E3 (fun m => ((True ∧ HeapAt m a1 V1) ∧ HeapAt m a2 V2))
        (TwinLX.encLEs ((R.Dec 1 (L + 2)).map Refined.LX.LE.e))
        (2 * 6 + 7 * 6 + 23098 * (Gen.FqT.fqOps R + 1) + 10) B := by
    intro a1 a2 E3
    have hO := pt_outs (L := E3) (Q := fun m => ((True ∧ HeapAt m a1 V1) ∧ HeapAt m a2 V2))
      [av 11, av 1, av 12, av 13, av 14, av 15] (by simp [Atom.WS, E3])
    have hO' := pt_mono (pt_eq hO (o' := encL [a2, s, a2 + s, s * L, a2 + s + s * L, L + 1])
      (by simp [Atom.ev, E3, encL])) (W' := 2 * 6) (B' := B) (by simp) (by simp [argsLmax, Atom.lmax])
    have h := pt_mat (hmono_and (hmono_and hmono_true (hmono_heapAt _ _)) (hmono_heapAt _ _)) hO'
      (fun a3 => hD a1 a2 a3)
    have e : E3.length = 16 := by simp [E3]
    rw [e] at h
    exact pt_maxB (pt_mono h (by simp [encL]) le_rfl)
  -- the table addresses
  have hBd : ∀ a1 a2 : ℕ,
      PT (.bind .add (av 11) (av 1) (.bind .mul (av 1) (av 2) (.bind .add (av 12) (av 13)
          (.bind .add (av 2) (al 1)
            (matP 16 (shiftP (outs [av 11, av 1, av 12, av 13, av 14, av 15]) 16 1)
              ((IBC.LP.TC.cP IBC.LP.TC.Y0 [] Gen.FqT.decT 4).call 4 19 [av 8, av 18, av 18, al 0]))))))
        (eA W s L P KM A ++ [(V1.length : ℤ), ((a1 + V1.length : ℕ) : ℤ), (a1 : ℤ)] ++
          [(V2.length : ℤ), ((a2 + V2.length : ℕ) : ℤ), (a2 : ℤ)])
        (fun m => ((True ∧ HeapAt m a1 V1) ∧ HeapAt m a2 V2))
        (TwinLX.encLEs ((R.Dec 1 (L + 2)).map Refined.LX.LE.e))
        (1 + (1 + (1 + (1 + (2 * 6 + 7 * 6 + 23098 * (Gen.FqT.fqOps R + 1) + 10))))) B := by
    intro a1 a2
    have hl : ∀ m : Mem, ((True ∧ HeapAt m a1 V1) ∧ HeapAt m a2 V2) → a2 + V2.length ≤ m.heap.length :=
      fun m hm => hm.2.1
    refine pt_bind .add (av 11) (av 1) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := ((a2 + s : ℕ) : ℤ))
      (by simp [Op.app, Atom.ev]) ?_ (fun Z m _ _ _ hq h2 => natAbs_le_heap (by have := hl m hq; omega) h2)
    refine pt_bind .mul (av 1) (av 2) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := ((s * L : ℕ) : ℤ))
      (by simp [Op.app, Atom.ev]) ?_ (fun Z m _ _ _ hq h2 => natAbs_le_heap (by have := hl m hq; omega) h2)
    refine pt_bind .add (av 12) (av 13) (by simp [Atom.WS]) (by simp [Atom.WS])
      (x := ((a2 + s + s * L : ℕ) : ℤ))
      (by simp [Op.app, Atom.ev]) ?_ (fun Z m _ _ _ hq h2 => natAbs_le_heap (by have := hl m hq; omega) h2)
    refine pt_bind .add (av 2) (al 1) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := ((L + 1 : ℕ) : ℤ))
      (by simp [Op.app, Atom.ev]) (hM3 a1 a2)
      (fun Z m _ _ _ hq h2 => natAbs_le_heap (by have := hl m hq; omega) h2)
  -- the tables
  have hM2 : ∀ a1 : ℕ,
      PT (matP 9 (shiftP (TT.call 3 9 [av 1, av 2, av 3]) 9 1)
          (.bind .add (av 11) (av 1) (.bind .mul (av 1) (av 2) (.bind .add (av 12) (av 13)
            (.bind .add (av 2) (al 1)
              (matP 16 (shiftP (outs [av 11, av 1, av 12, av 13, av 14, av 15]) 16 1)
                ((IBC.LP.TC.cP IBC.LP.TC.Y0 [] Gen.FqT.decT 4).call 4 19 [av 8, av 18, av 18, al 0])))))))
        (eA W s L P KM A ++ [(V1.length : ℤ), ((a1 + V1.length : ℕ) : ℤ), (a1 : ℤ)])
        (fun m => True ∧ HeapAt m a1 V1)
        (TwinLX.encLEs ((R.Dec 1 (L + 2)).map Refined.LX.LE.e))
        (cT * (s + 1) * (L + 1) * (P.size + 1) + 7 * V2.length +
          (1 + (1 + (1 + (1 + (2 * 6 + 7 * 6 + 23098 * (Gen.FqT.fqOps R + 1) + 10))))) + 10) B := by
    intro a1
    have h := pt_call (L := eA W s L P KM A ++ [(V1.length : ℤ), ((a1 + V1.length : ℕ) : ℤ), (a1 : ℤ)])
      (Q := fun m => True ∧ HeapAt m a1 V1) (hTT s L P hP) [av 1, av 2, av 3] rfl (by simp [Atom.WS])
      (fun m _ => by simp [argVals, Atom.ev]) (fun _ _ => hV2)
    have e : (eA W s L P KM A ++ [(V1.length : ℤ), ((a1 + V1.length : ℕ) : ℤ), (a1 : ℤ)]).length = 9 := by simp
    rw [e] at h
    have h' := pt_mono h le_rfl (B' := B) (max_le ?_ (by simp [argsLmax, Atom.lmax]))
    · have hm := pt_mat (hmono_and hmono_true (hmono_heapAt _ _)) h' (fun a2 => hBd a1 a2)
      rw [e] at hm
      exact pt_maxB hm
    · have h1 : ((s + 1) * (L + 1)).size ≤ (64 * (s + L + 1) ^ 3).size :=
        W5ag.size_le_of_le (mul_le_64cube s L)
      have h2 : cT * (P.size + 1) ≤ (cP + cT + 19) * (KM + A + P.size + 1) :=
        Nat.mul_le_mul (by omega) (by omega)
      rw [hB]; omega
  -- the numbers
  have h := pt_call (L := eA W s L P KM A) (Q := fun _ => True) (hTP W s L P KM A hPle)
    [av 0, av 1, av 2, av 3, av 4, av 5] rfl (by simp [Atom.WS]) (fun m _ => by simp [argVals, Atom.ev])
    (fun _ _ => rfl)
  have e : (eA W s L P KM A).length = 6 := rfl
  rw [e] at h
  have h' := pt_mono h le_rfl (B' := B) (max_le ?_ (by simp [argsLmax, Atom.lmax]))
  · have hm := pt_mat hmono_true h' hM2
    rw [e] at hm
    refine pt_mono (pt_maxB hm) ?_ le_rfl
    rw [lV1, lV2]
    exact work_arith cP cT (Gen.FqT.fqOps R) s L P.size KM A
  · have h2 : cP * (KM + A + P.size + 1) ≤ (cP + cT + 19) * (KM + A + P.size + 1) :=
      Nat.mul_le_mul (by omega) le_rfl
    rw [hB]; omega

/--  **The decoder's let-program from its six numbers** (1a, 1b and `dec_twin`). -/
theorem decLets_twin : ∃ (T : LProg) (c : ℕ), ∀ (W s L P KM A : ℕ), P.Prime → P ≤ 2 ^ (KM + A) →
    IsTwin T 6 (fun xs _ => xs = eA W s L P KM A)
      (fun _ _ => TwinLX.encLEs (((qp W s L P KM A).Dec 1 (L + 2)).map Refined.LX.LE.e))
      (fun _ => c * (Gen.FqT.fqOps (qp W s L P KM A) + (s + 1) * (L + 1) * (P.size + 1) + KM + A + 1))
      (fun _ => (13 * IBC.LP.TC.fqM (qp W s L P KM A) 1 (L + 2) ^ 3).size + (64 * (s + L + 1) ^ 3).size +
        c * (KM + A + P.size + 1)) := by
  obtain ⟨TP, cP, hTP⟩ := RowTwin.fqPrms_twin_le
  obtain ⟨TT, cT, hTT⟩ := RowTwin.fqTab_twin_W5bb
  refine ⟨decP TP TT, cP + cT + 23098 + 300, fun W s L P KM A hP hPle => ?_⟩
  have h := of_pt_true (decP_pt hTP hTT W s L P KM A hP hPle) le_rfl
    (B' := (13 * IBC.LP.TC.fqM (qp W s L P KM A) 1 (L + 2) ^ 3).size + (64 * (s + L + 1) ^ 3).size +
        (cP + cT + 23098 + 300) * (KM + A + P.size + 1))
    (by have := Nat.mul_le_mul_right (KM + A + P.size + 1) (show cP + cT + 19 ≤ cP + cT + 23098 + 300 by omega)
        omega)
  exact h

end W5bf

end RandomSubcubic

end LinearQuerySynthesis


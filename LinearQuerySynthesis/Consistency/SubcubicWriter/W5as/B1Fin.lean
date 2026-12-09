import LinearQuerySynthesis.Consistency.SubcubicWriter.W5as.B1CtxB

set_option autoImplicit false

/-! # The values of the twins and the three finishers (level 108) -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace PlanTwin

namespace B1

open IBC IBC.LP IBC.LP.W5aeK IBC.LP.TW5 SLC TwinRC HornerTwin GateTwin RecordColumn RecordColumn.Arrays
  ColumnWords ComplexFeedbackInput

/-! ## Values -/

section Vals

variable {P : RecordColumn.Shape} {d : ℕ} (G : Plan P d)

theorem prefTab_eq : prefTab G = encL (srcTab P.n (Seed.pref P G.w G.e G.base G.zp G.op G.inPins) G.zp G.op) := by
  unfold prefTab srcTab us1 encL
  rw [List.map_append, List.flatMap_map]
  simp only [Nat.one_mul, List.map_cons, List.map_nil]
  rfl

theorem rOut_eq : encL ((usR P G.L).flatMap fun u => (planG G).2 (letsReg P.n (P.code G.L) u)) = encR G := by
  unfold encR usR
  congr 1
  simp only [List.flatMap_assoc, List.flatMap_map]
  rfl

/-- The let-variables of the floor ports. -/
def usF : List ℕ := (List.range (G.D + 1)).map fun i => 2 * G.D + G.D + 1 + 1 * i

theorem encF_eq : encF G = encL ((usF G).flatMap fun u => (massC G).2 (letsReg (2 * G.D) (esF G) u)) := by
  unfold encF usF
  congr 1
  rw [List.flatMap_map]
  refine List.flatMap_congr fun i _ => ?_
  rw [show 2 * G.D + G.D + 1 + 1 * i = 2 * G.D + (G.D + 1 + i) by ring]
  rfl

theorem floors_eq : encGtL G.floorsG = encGtL (prepG G).1 ++ (encGtL (planG G).1 ++ encGtL (massC G).1) := by
  show encGtL ((prepG G).1 ++ (planG G).1 ++ (massC G).1) = _
  rw [GateTwin.encGtL_append, GateTwin.encGtL_append, List.append_assoc]

end Vals

theorem stable_Q108 {P : RecordColumn.Shape} {d : ℕ} (G : Plan P d)
    (wa wz aA aZ aR aT aL aRR aDR aCR hD hL hIn hES hU1 hP hEC hUR hRt hMI hEE : ℕ) :
    StableH (Q108 G wa wz aA aZ aR aT aL aRR aDR aCR hD hL hIn hES hU1 hP hEC hUR hRt hMI hEE) := by
  have h0 := stable_planHeap G wa wz aA aZ aR aT aL aRR aDR aCR
  exact stableH_and (stableH_and (stableH_and (stableH_and (stableH_and (stableH_and (stableH_and (stableH_and (stableH_and (stableH_and (stableH_and h0 (stableH_heapAt _ _)) (stableH_heapAt _ _)) (stableH_heapAt _ _)) (stableH_heapAt _ _)) (stableH_heapAt _ _)) (stableH_heapAt _ _)) (stableH_heapAt _ _)) (stableH_heapAt _ _)) (stableH_heapAt _ _)) (stableH_heapAt _ _)) (stableH_heapAt _ _)

/-! ## Finishers -/

/-- The seed, the row cache and the floors, in this order. -/
def floorsP (cl : LProg) : LProg :=
  .seq (cl.call 8 108 [av 49, av 55, av 17, av 18, av 19, av 80, av 78, av 77])
    (.seq (cl.call 8 108 [av 49, av 54, av 83, av 18, av 19, av 92, av 90, av 89])
      (cl.call 8 108 [av 74, av 58, av 95, av 18, av 19, av 107, av 105, av 104]))

/-- The seed-port table. -/
def seedRP (co : LProg) : LProg := co.call 10 108 [av 49, av 54, av 83, av 18, av 19, av 92, av 90, av 89, av 98, av 96]

/-- The floor-port table. -/
def massFP (af co : LProg) : LProg :=
  mt (af.call 3 108 [av 60, al 1, av 61]) 108
    (co.call 10 111 [av 74, av 58, av 95, av 18, av 19, av 107, av 105, av 104, av 110, av 61])

section Fin

variable {P : RecordColumn.Shape} {d : ℕ} (G : Plan P d)
  (wa wz aA aZ aR aT aL aRR aDR aCR hD hL hIn hES hU1 hP hEC hUR hRt hMI hEE : ℕ)

set_option maxHeartbeats 1000000 in
theorem floorsP_twin {cl : LProg} {t Bt : ℕ} (hBt : 1 ≤ Bt)
    (hc1 : IsTwin cl 8 (fun xs m => xs = [(G.w : ℤ), ((P.n + 1 : ℕ) : ℤ), (G.base : ℤ),
          (G.zp : ℤ), (G.op : ℤ), (hES : ℤ), ((encS G).length : ℤ), (hIn : ℤ)] ∧
          (HeapAt m hES (encS G) ∧ HeapAt m hIn (inTab G)))
      (fun _ _ => encGtL (prepG G).1) (fun _ => t) (fun _ => Bt))
    (hc2 : IsTwin cl 8 (fun xs m => xs = [(G.w : ℤ), (P.n : ℤ), (base1 G : ℤ),
          (G.zp : ℤ), (G.op : ℤ), (hEC : ℤ), ((encC G).length : ℤ), (hP : ℤ)] ∧
          (HeapAt m hEC (encC G) ∧ HeapAt m hP (prefTab G)))
      (fun _ _ => encGtL (planG G).1) (fun _ => t) (fun _ => Bt))
    (hc3 : IsTwin cl 8 (fun xs m => xs = [(G.w' : ℤ), ((2 * G.D : ℕ) : ℤ), ((G.base + G.seed.length : ℕ) : ℤ),
          (G.zp : ℤ), (G.op : ℤ), (hEE : ℤ), ((encE G).length : ℤ), (hMI : ℤ)] ∧
          (HeapAt m hEE (encE G) ∧ HeapAt m hMI (mIn G)))
      (fun _ _ => encGtL (massC G).1) (fun _ => t) (fun _ => Bt)) :
    IsTwin (floorsP cl) 108
      (fun ys m => ys = env108 G wa wz aA aZ aR aT aL aRR aDR aCR hD hL hIn hES hU1 hP hEC hUR hRt hMI hEE ∧
        Q108 G wa wz aA aZ aR aT aL aRR aDR aCR hD hL hIn hES hU1 hP hEC hUR hRt hMI hEE m)
      (fun _ _ => encGtL G.floorsG) (fun _ => t + (t + t)) (fun _ => Bt) := by
  have hS := stable_Q108 G wa wz aA aZ aR aT aL aRR aDR aCR hD hL hIn hES hU1 hP hEC hUR hRt hMI hEE
  have hlit := litS hBt
  rw [floors_eq]
  refine seqP hS (callP hc1 rfl (by simp [Atom.WS]) (fun xs hx => by subst hx; ev_simp_as)
    (fun _ hm => ⟨hm.1.1.1.1.1.1.1.2, hm.1.1.1.1.1.1.1.1.2⟩) Bt le_rfl (hlit _ (by simp [Atom.lmax])))
    (seqP hS (callP hc2 rfl (by simp [Atom.WS]) (fun xs hx => by subst hx; ev_simp_as)
      (fun _ hm => ⟨hm.1.1.1.1.2, hm.1.1.1.1.1.2⟩) Bt le_rfl (hlit _ (by simp [Atom.lmax])))
      (callP hc3 rfl (by simp [Atom.WS]) (fun xs hx => by subst hx; ev_simp_as)
        (fun _ hm => ⟨hm.2, hm.1.2⟩) Bt le_rfl (hlit _ (by simp [Atom.lmax]))))

set_option maxHeartbeats 1000000 in
theorem seedRP_twin {co : LProg} {t Bt : ℕ} (hBt : 1 ≤ Bt)
    (hco2 : IsTwin co 10 (fun xs m => xs = [(G.w : ℤ), (P.n : ℤ), (base1 G : ℤ),
          (G.zp : ℤ), (G.op : ℤ), (hEC : ℤ), ((encC G).length : ℤ), (hP : ℤ), (hUR : ℤ),
          ((encL (usR P G.L)).length : ℤ)] ∧
          (HeapAt m hEC (encC G) ∧ HeapAt m hP (prefTab G) ∧ HeapAt m hUR (encL (usR P G.L))))
      (fun _ _ => encR G) (fun _ => t) (fun _ => Bt)) :
    IsTwin (seedRP co) 108
      (fun ys m => ys = env108 G wa wz aA aZ aR aT aL aRR aDR aCR hD hL hIn hES hU1 hP hEC hUR hRt hMI hEE ∧
        Q108 G wa wz aA aZ aR aT aL aRR aDR aCR hD hL hIn hES hU1 hP hEC hUR hRt hMI hEE m)
      (fun _ _ => encR G) (fun _ => t) (fun _ => Bt) :=
  callP hco2 rfl (by simp [Atom.WS]) (fun xs hx => by subst hx; ev_simp_as)
    (fun _ hm => ⟨hm.1.1.1.1.2, hm.1.1.1.1.1.2, hm.1.1.1.2⟩) Bt le_rfl (litS hBt _ (by simp [Atom.lmax]))

set_option maxHeartbeats 1000000 in
theorem massFP_twin {af co : LProg} {t Bt : ℕ} (hBt : 1 ≤ Bt)
    (haf : IsTwin af 3 (fun xs (_ : Mem) => xs = [((2 * G.D + G.D + 1 : ℕ) : ℤ), ((1 : ℕ) : ℤ),
          ((G.D + 1 : ℕ) : ℤ)] ∧ True) (fun _ _ => encL (usF G)) (fun _ => t) (fun _ => Bt))
    (hco3 : ∀ hUF : ℕ, IsTwin co 10 (fun xs m => xs = [(G.w' : ℤ), ((2 * G.D : ℕ) : ℤ),
          ((G.base + G.seed.length : ℕ) : ℤ), (G.zp : ℤ), (G.op : ℤ), (hEE : ℤ), ((encE G).length : ℤ), (hMI : ℤ),
          (hUF : ℤ), ((G.D + 1 : ℕ) : ℤ)] ∧
          (HeapAt m hEE (encE G) ∧ HeapAt m hMI (mIn G) ∧ HeapAt m hUF (encL (usF G))))
      (fun _ _ => encF G) (fun _ => t) (fun _ => Bt)) :
    IsTwin (massFP af co) 108
      (fun ys m => ys = env108 G wa wz aA aZ aR aT aL aRR aDR aCR hD hL hIn hES hU1 hP hEC hUR hRt hMI hEE ∧
        Q108 G wa wz aA aZ aR aT aL aRR aDR aCR hD hL hIn hES hU1 hP hEC hUR hRt hMI hEE m)
      (fun _ _ => encF G) (fun _ => 8 * t + t + 10) (fun _ => Bt) := by
  have hS := stable_Q108 G wa wz aA aZ aR aT aL aRR aDR aCR hD hL hIn hES hU1 hP hEC hUR hRt hMI hEE
  have hlit := litS hBt
  unfold massFP mt
  apply matK (xs₁ := _) (hnext := fun _ => rfl)
  case hk => rfl
  case hQ => exact hS
  case hR =>
    exact callP haf rfl (by simp [Atom.WS]) (fun xs hx => by subst hx; ev_simp_as) (fun _ _ => trivial) Bt le_rfl
      (hlit _ (by simp [Atom.lmax]))
  intro hUF
  exact callP (hco3 hUF) rfl (by simp [Atom.WS]) (fun xs hx => by subst hx; ev_simp_as)
    (fun _ hm => ⟨hm.1.2, hm.1.1.2, hm.2⟩) Bt le_rfl (hlit _ (by simp [Atom.lmax]))

end Fin

end B1

end PlanTwin

end RandomSubcubic

end LinearQuerySynthesis

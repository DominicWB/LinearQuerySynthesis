import LinearQuerySynthesis.Consistency.SubcubicWriter.W5as.B1Ctx

set_option autoImplicit false

/-! # Stages B-E of the context and the composed context `ctx_twin` -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace PlanTwin

namespace B1

open IBC IBC.LP IBC.LP.W5aeK IBC.LP.TW5 SLC TwinRC HornerTwin GateTwin RecordColumn RecordColumn.Arrays
  ColumnWords ComplexFeedbackInput

theorem litS {Bt : ℕ} (hBt : 1 ≤ Bt) : ∀ (l : List Atom), (∀ a ∈ l, a.lmax ≤ 1) → ∀ Z, Bt ≤ Z → ∀ a ∈ l, a.Lit Z :=
  fun l hl _Z hZ => lit_small (hBt.trans hZ) l hl

/-! ## Stage B: the bit sizes and `w'` -/

set_option maxHeartbeats 2000000 in
theorem stB_twin {P : RecordColumn.Shape} {d : ℕ} (G : Plan P d) (wa wz aA aZ aR aT aL aRR aDR aCR : ℕ)
    {sz body : LProg} {t Bt Wb V : ℕ} {u : List ℤ} {Q : Mem → Prop} (hS : StableH Q) (hBt : 1 ≤ Bt)
    (hsmall : SmallB G V) (hv' : ∀ x : ℕ, x ≤ V → ∀ Z, Bt ≤ Z → ((x : ℤ)).natAbs < 2 ^ Z)
    (hsD : IsTwin sz 2 (fun xs (_ : Mem) => xs = [(G.D : ℤ), (G.D : ℤ)] ∧ True)
      (fun _ _ => [(G.D.size : ℤ)]) (fun _ => t) (fun _ => Bt))
    (hsL : IsTwin sz 2 (fun xs (_ : Mem) => xs = [(G.L : ℤ), (G.L : ℤ)] ∧ True)
      (fun _ _ => [(G.L.size : ℤ)]) (fun _ => t) (fun _ => Bt))
    (hbody : ∀ hD hL : ℕ, IsTwin body 75
      (fun ys m => ys = envB G wa wz aA aZ aR aT aL aRR aDR aCR hD hL ∧
        ((Q m ∧ HeapAt m hD [(G.D.size : ℤ)]) ∧ HeapAt m hL [(G.L.size : ℤ)]))
      (fun _ _ => u) (fun _ => Wb) (fun _ => Bt)) :
    IsTwin (stB sz body) 62 (fun xs m => xs = envA G wa wz aA aZ aR aT aL aRR aDR aCR ∧ Q m)
      (fun _ _ => u) (fun _ => 20 * t + 50 + Wb) (fun _ => Bt) := by
  unfold SmallB at hsmall
  have hlit := litS hBt
  apply mono_K (hB := le_refl _)
  case h =>
    unfold stB mt
    apply matK (xs₁ := _) (hnext := fun _ => rfl)
    case hk => rfl
    case hQ => exact hS
    case hR =>
      exact callP hsD rfl (by simp [Atom.WS]) (fun xs hx => by subst hx; ev_simp_as) (fun _ _ => trivial) Bt le_rfl
        (hlit _ (by simp [Atom.lmax]))
    intro hD
    apply hget_K (wsv 64 65 (by norm_num)) (A := hD) (x := (G.D.size : ℤ)) (hnext := rfl)
    · ev_simp_as; simp
    · intro m hm; exact heap1 hm.2
    apply matK (xs₁ := _) (hnext := fun _ => rfl)
    case hk => rfl
    case hQ => exact stableH_and hS (stableH_heapAt _ _)
    case hR =>
      exact callP hsL rfl (by simp [Atom.WS]) (fun xs hx => by subst hx; ev_simp_as) (fun _ _ => trivial) Bt le_rfl
        (hlit _ (by simp [Atom.lmax]))
    intro hL
    apply hget_K (wsv 68 69 (by norm_num)) (A := hL) (x := (G.L.size : ℤ)) (hnext := rfl)
    · ev_simp_as; simp
    · intro m hm; exact heap1 hm.2
    apply bind_K .add (wsv 65 70 (by norm_num)) (wsv 8 70 (by norm_num)) (x := ((G.D.size + G.Q.size : ℕ) : ℤ))
      (hxB := hv' _ (by omega)) (hnext := rfl)
    · ev_simp_as; push_cast; ring
    apply bind_K .add (wsv 70 71 (by norm_num)) (wsv 69 71 (by norm_num))
      (x := ((G.D.size + G.Q.size + G.L.size : ℕ) : ℤ)) (hxB := hv' _ (by omega)) (hnext := rfl)
    · ev_simp_as; push_cast; ring
    apply bind_K .add (wsv 49 72 (by norm_num)) (wsv 49 72 (by norm_num)) (x := ((G.w + G.w : ℕ) : ℤ))
      (hxB := hv' _ (by omega)) (hnext := rfl)
    · ev_simp_as; push_cast; ring
    apply bind_K .add (wsv 71 73 (by norm_num)) (wsv 72 73 (by norm_num))
      (x := ((G.D.size + G.Q.size + G.L.size + (G.w + G.w) : ℕ) : ℤ)) (hxB := hv' _ (by omega)) (hnext := rfl)
    · ev_simp_as; push_cast; ring
    apply bind_K .add (wsv 73 74 (by norm_num)) (wsl 8 74) (x := (G.w' : ℤ))
      (hxB := hv' _ (by omega)) (hnext := rfl)
    · ev_simp_as; rw [w'_eq G]; push_cast; ring
    exact (hbody hD hL).mono (fun ys m _ h => ⟨by rw [h.1]; ev_simp_as, h.2⟩) (fun _ _ _ _ => rfl)
      (fun _ => le_rfl) (fun _ => le_rfl)
  case hW => omega

/-! ## Stage C: the seed's input table, the seed program, `base1` -/

set_option maxHeartbeats 2000000 in
theorem stC_twin {P : RecordColumn.Shape} {d : ℕ} (G : Plan P d) (wa wz aA aZ aR aT aL aRR aDR aCR hD hL : ℕ)
    {si es cl body : LProg} {t Bt Wb V : ℕ} {u : List ℤ} {Q : Mem → Prop} (hS : StableH Q)
    (hQP : ∀ m, Q m → PlanHeap G wa wz aA aZ aR aT aL aRR aDR aCR m) (hBt : 1 ≤ Bt)
    (hl1 : (encGtL (prepG G).1).length ≤ t)
    (hsi : IsTwin si 18 (fun xs m => xs = [(P.s : ℤ), (P.k : ℤ), (d : ℤ), (G.ea : ℤ), (G.ez : ℤ), (G.e : ℤ),
          (G.w : ℤ), (G.zp : ℤ), (G.op : ℤ), (wa : ℤ), (wz : ℤ), (aA : ℤ), (aZ : ℤ), (aR : ℤ),
          (G.reg.length : ℤ), (aRR : ℤ), (aDR : ℤ), (aCR : ℤ)] ∧ PlanHeap G wa wz aA aZ aR aT aL aRR aDR aCR m)
      (fun _ _ => inTab G) (fun _ => t) (fun _ => Bt))
    (hes : IsTwin es 4 (fun xs (_ : Mem) => xs = [(P.s : ℤ), (P.k : ℤ), (G.w : ℤ), (G.e : ℤ)] ∧ True)
      (fun _ _ => encS G) (fun _ => t) (fun _ => Bt))
    (hc1 : ∀ hIn hES : ℕ, IsTwin cl 8 (fun xs m => xs = [(G.w : ℤ), ((P.n + 1 : ℕ) : ℤ), (G.base : ℤ),
          (G.zp : ℤ), (G.op : ℤ), (hES : ℤ), ((encS G).length : ℤ), (hIn : ℤ)] ∧
          (HeapAt m hES (encS G) ∧ HeapAt m hIn (inTab G)))
      (fun _ _ => encGtL (prepG G).1) (fun _ => t) (fun _ => Bt))
    (hv : ∀ x : ℕ, x ≤ G.base + 2 * t + V → ∀ Z, Bt ≤ Z → ((x : ℤ)).natAbs < 2 ^ Z)
    (hbody : ∀ hIn hES : ℕ, IsTwin body 84
      (fun ys m => ys = envC G wa wz aA aZ aR aT aL aRR aDR aCR hD hL hIn hES ∧
        ((Q m ∧ HeapAt m hIn (inTab G)) ∧ HeapAt m hES (encS G)))
      (fun _ _ => u) (fun _ => Wb) (fun _ => Bt)) :
    IsTwin (stC si es cl body) 75 (fun xs m => xs = envB G wa wz aA aZ aR aT aL aRR aDR aCR hD hL ∧ Q m)
      (fun _ _ => u) (fun _ => 20 * t + 50 + Wb) (fun _ => Bt) := by
  rw [encGtL_length] at hl1
  have hlit := litS hBt
  apply mono_K (hB := le_refl _)
  case h =>
    unfold stC mt
    apply matK (xs₁ := _) (hnext := fun _ => rfl)
    case hk => rfl
    case hQ => exact hS
    case hR =>
      exact callP hsi rfl (by simp [Atom.WS]) (fun xs hx => by subst hx; ev_simp_as) hQP Bt le_rfl
        (hlit _ (by simp [Atom.lmax]))
    intro hIn
    apply matK (xs₁ := _) (hnext := fun _ => rfl)
    case hk => rfl
    case hQ => exact stableH_and hS (stableH_heapAt _ _)
    case hR =>
      exact callP hes rfl (by simp [Atom.WS]) (fun xs hx => by subst hx; ev_simp_as) (fun _ _ => trivial) Bt le_rfl
        (hlit _ (by simp [Atom.lmax]))
    intro hES
    apply count_K (stableH_and (stableH_and hS (stableH_heapAt _ _)) (stableH_heapAt _ _))
    · exact callP (hc1 hIn hES) rfl (by simp [Atom.WS]) (fun xs hx => by obtain ⟨t', rfl⟩ := hx; ev_simp_as)
        (fun _ hm => ⟨hm.2, hm.1.2⟩) Bt le_rfl (hlit _ (by simp [Atom.lmax]))
    · rfl
    apply bind_K .div (wsv 81 82 (by norm_num)) (wsl 3 82) (x := (((prepG G).1.length : ℕ) : ℤ))
      (hxB := fun Z hZ => hv _ (by omega) Z hZ) (hnext := rfl)
    · ev_simp_as; rw [encGtL_length]; push_cast; omega
    apply bind_K .add (wsv 17 83 (by norm_num)) (wsv 82 83 (by norm_num)) (x := (base1 G : ℤ))
      (hxB := fun Z hZ => hv _ (by unfold base1; omega) Z hZ) (hnext := rfl)
    · ev_simp_as; unfold base1; push_cast; ring
    exact (hbody hIn hES).mono (fun ys m _ h => ⟨by rw [h.1]; ev_simp_as, h.2⟩) (fun _ _ _ _ => rfl)
      (fun _ => le_rfl) (fun _ => le_rfl)
  case hW => omega

/-! ## Stage D: the seed program's results, the row-cache program, `base2` -/

set_option maxHeartbeats 2000000 in
theorem stD_twin {P : RecordColumn.Shape} {d : ℕ} (G : Plan P d)
    (wa wz aA aZ aR aT aL aRR aDR aCR hD hL hIn hES : ℕ)
    {cl co af ec body : LProg} {t Bt Wb V : ℕ} {u : List ℤ} {Q : Mem → Prop} (hS : StableH Q)
    (hQ1 : ∀ m, Q m → HeapAt m hES (encS G) ∧ HeapAt m hIn (inTab G)) (hBt : 1 ≤ Bt)
    (hl1 : (encGtL (prepG G).1).length ≤ t) (hl2 : (encGtL (planG G).1).length ≤ t)
    (haf : IsTwin af 3 (fun xs (_ : Mem) => xs = [((P.n + 1 : ℕ) : ℤ), ((1 : ℕ) : ℤ), (P.n : ℤ)] ∧ True)
      (fun _ _ => encL (us1 P)) (fun _ => t) (fun _ => Bt))
    (hco1 : ∀ hU1 : ℕ, IsTwin co 10 (fun xs m => xs = [(G.w : ℤ), ((P.n + 1 : ℕ) : ℤ), (G.base : ℤ),
          (G.zp : ℤ), (G.op : ℤ), (hES : ℤ), ((encS G).length : ℤ), (hIn : ℤ), (hU1 : ℤ), (P.n : ℤ)] ∧
          (HeapAt m hES (encS G) ∧ HeapAt m hIn (inTab G) ∧ HeapAt m hU1 (encL (us1 P))))
      (fun _ _ => encL ((us1 P).flatMap fun u => (prepG G).2 (letsReg (P.n + 1) (Seed.prog P G.w G.e) u)))
      (fun _ => t) (fun _ => Bt))
    (hec : IsTwin ec 5 (fun xs (_ : Mem) => xs = [(P.s : ℤ), (P.k : ℤ), (P.E : ℤ), (P.b : ℤ), (G.L : ℤ)] ∧ True)
      (fun _ _ => encC G) (fun _ => t) (fun _ => Bt))
    (hc2 : ∀ hP hEC : ℕ, IsTwin cl 8 (fun xs m => xs = [(G.w : ℤ), (P.n : ℤ), (base1 G : ℤ),
          (G.zp : ℤ), (G.op : ℤ), (hEC : ℤ), ((encC G).length : ℤ), (hP : ℤ)] ∧
          (HeapAt m hEC (encC G) ∧ HeapAt m hP (prefTab G)))
      (fun _ _ => encGtL (planG G).1) (fun _ => t) (fun _ => Bt))
    (hv : ∀ x : ℕ, x ≤ G.base + 2 * t + V → ∀ Z, Bt ≤ Z → ((x : ℤ)).natAbs < 2 ^ Z)
    (hbody : ∀ hU1 hP hEC : ℕ, IsTwin body 96
      (fun ys m => ys = envD G wa wz aA aZ aR aT aL aRR aDR aCR hD hL hIn hES hU1 hP hEC ∧
        (((Q m ∧ HeapAt m hU1 (encL (us1 P))) ∧ HeapAt m hP (prefTab G)) ∧ HeapAt m hEC (encC G)))
      (fun _ _ => u) (fun _ => Wb) (fun _ => Bt)) :
    IsTwin (stD cl co af ec body) 84
      (fun xs m => xs = envC G wa wz aA aZ aR aT aL aRR aDR aCR hD hL hIn hES ∧ Q m)
      (fun _ _ => u) (fun _ => 40 * t + 100 + Wb) (fun _ => Bt) := by
  rw [encGtL_length] at hl1 hl2
  have hs2 := seed_len G
  have hlit := litS hBt
  apply mono_K (hB := le_refl _)
  case h =>
    unfold stD mt
    apply matK (xs₁ := _) (hnext := fun _ => rfl)
    case hk => rfl
    case hQ => exact hS
    case hR =>
      exact callP haf rfl (by simp [Atom.WS]) (fun xs hx => by subst hx; ev_simp_as) (fun _ _ => trivial) Bt le_rfl
        (hlit _ (by simp [Atom.lmax]))
    intro hU1
    apply matK (v := prefTab G) (xs₁ := _) (hnext := fun _ => rfl)
    case hk => rfl
    case hQ => exact stableH_and hS (stableH_heapAt _ _)
    case hR =>
      refine seqP (w₂ := 4) (stableH_and hS (stableH_heapAt _ _)) (callP (hco1 hU1) rfl (by simp [Atom.WS])
        (fun xs hx => by subst hx; ev_simp_as) (fun _ hm => ⟨(hQ1 _ hm.1).1, (hQ1 _ hm.1).2, hm.2⟩) Bt le_rfl
        (hlit _ (by simp [Atom.lmax]))) ?_
      refine (isTwin_outs (B := fun _ => Bt) [av 18, av 19] (by simp [Atom.WS])
        (fun _ Z hZ => hlit _ (by simp [Atom.lmax]) Z hZ)).mono (fun _ _ _ h => h)
        (fun xs m _ hp => by rw [hp.1]; ev_simp_as) (fun _ => by simp) (fun _ => le_rfl)
    intro hP
    apply matK (xs₁ := _) (hnext := fun _ => rfl)
    case hk => rfl
    case hQ => exact stableH_and (stableH_and hS (stableH_heapAt _ _)) (stableH_heapAt _ _)
    case hR =>
      exact callP hec rfl (by simp [Atom.WS]) (fun xs hx => by subst hx; ev_simp_as) (fun _ _ => trivial) Bt le_rfl
        (hlit _ (by simp [Atom.lmax]))
    intro hEC
    apply count_K (by repeat (first | exact hS | exact stableH_heapAt _ _ | apply stableH_and))
    · exact callP (hc2 hP hEC) rfl (by simp [Atom.WS]) (fun xs hx => by obtain ⟨t', rfl⟩ := hx; ev_simp_as)
        (fun _ hm => ⟨hm.2, hm.1.2⟩) Bt le_rfl (hlit _ (by simp [Atom.lmax]))
    · rfl
    apply bind_K .div (wsv 93 94 (by norm_num)) (wsl 3 94) (x := (((planG G).1.length : ℕ) : ℤ))
      (hxB := fun Z hZ => hv _ (by omega) Z hZ) (hnext := rfl)
    · ev_simp_as; rw [encGtL_length]; push_cast; omega
    apply bind_K .add (wsv 83 95 (by norm_num)) (wsv 94 95 (by norm_num))
      (x := ((G.base + G.seed.length : ℕ) : ℤ))
      (hxB := fun Z hZ => hv _ (by omega) Z hZ) (hnext := rfl)
    · ev_simp_as; rw [hs2]; unfold base1; push_cast; ring
    exact (hbody hU1 hP hEC).mono (fun ys m _ h => ⟨by rw [h.1]; ev_simp_as, h.2⟩) (fun _ _ _ _ => rfl)
      (fun _ => le_rfl) (fun _ => le_rfl)
  case hW => omega

/-! ## Stage E: the seed-port registers and table, the floors' tables -/

set_option maxHeartbeats 2000000 in
theorem stE_twin {P : RecordColumn.Shape} {d : ℕ} (G : Plan P d)
    (wa wz aA aZ aR aT aL aRR aDR aCR hD hL hIn hES hU1 hP hEC : ℕ)
    {co ur me ee body : LProg} {t Bt Wb : ℕ} {u : List ℤ} {Q : Mem → Prop} (hS : StableH Q)
    (hQ2 : ∀ m, Q m → HeapAt m hEC (encC G) ∧ HeapAt m hP (prefTab G)) (hBt : 1 ≤ Bt)
    (hur : IsTwin ur 4 (fun xs (_ : Mem) => xs = [(P.s : ℤ), (P.k : ℤ), (G.L : ℤ), (P.n : ℤ)] ∧ True)
      (fun _ _ => encL (usR P G.L)) (fun _ => t) (fun _ => Bt))
    (hco2 : ∀ hUR : ℕ, IsTwin co 10 (fun xs m => xs = [(G.w : ℤ), (P.n : ℤ), (base1 G : ℤ),
          (G.zp : ℤ), (G.op : ℤ), (hEC : ℤ), ((encC G).length : ℤ), (hP : ℤ), (hUR : ℤ),
          ((encL (usR P G.L)).length : ℤ)] ∧
          (HeapAt m hEC (encC G) ∧ HeapAt m hP (prefTab G) ∧ HeapAt m hUR (encL (usR P G.L))))
      (fun _ _ => encR G) (fun _ => t) (fun _ => Bt))
    (hme : ∀ hRt : ℕ, IsTwin me 7 (fun xs m => xs = [(G.L : ℤ), (P.k : ℤ), (G.w : ℤ), (G.w' : ℤ), (G.zp : ℤ),
          (G.op : ℤ), (hRt : ℤ)] ∧ HeapAt m hRt (encR G))
      (fun _ _ => mIn G) (fun _ => t) (fun _ => Bt))
    (hee : IsTwin ee 4 (fun xs (_ : Mem) => xs = [(G.L : ℤ), (P.k : ℤ), (G.Q : ℤ), (P.b : ℤ)] ∧ True)
      (fun _ _ => encE G) (fun _ => t) (fun _ => Bt))
    (hbody : ∀ hUR hRt hMI hEE : ℕ, IsTwin body 108
      (fun ys m => ys = env108 G wa wz aA aZ aR aT aL aRR aDR aCR hD hL hIn hES hU1 hP hEC hUR hRt hMI hEE ∧
        ((((Q m ∧ HeapAt m hUR (encL (usR P G.L))) ∧ HeapAt m hRt (encR G)) ∧ HeapAt m hMI (mIn G)) ∧
          HeapAt m hEE (encE G)))
      (fun _ _ => u) (fun _ => Wb) (fun _ => Bt)) :
    IsTwin (stE co ur me ee body) 96
      (fun xs m => xs = envD G wa wz aA aZ aR aT aL aRR aDR aCR hD hL hIn hES hU1 hP hEC ∧ Q m)
      (fun _ _ => u) (fun _ => 40 * t + 50 + Wb) (fun _ => Bt) := by
  have hlit := litS hBt
  apply mono_K (hB := le_refl _)
  case h =>
    unfold stE mt
    apply matK (xs₁ := _) (hnext := fun _ => rfl)
    case hk => rfl
    case hQ => exact hS
    case hR =>
      exact callP hur rfl (by simp [Atom.WS]) (fun xs hx => by subst hx; ev_simp_as) (fun _ _ => trivial) Bt le_rfl
        (hlit _ (by simp [Atom.lmax]))
    intro hUR
    apply matK (xs₁ := _) (hnext := fun _ => rfl)
    case hk => rfl
    case hQ => exact stableH_and hS (stableH_heapAt _ _)
    case hR =>
      exact callP (hco2 hUR) rfl (by simp [Atom.WS]) (fun xs hx => by subst hx; ev_simp_as)
        (fun _ hm => ⟨(hQ2 _ hm.1).1, (hQ2 _ hm.1).2, hm.2⟩) Bt le_rfl (hlit _ (by simp [Atom.lmax]))
    intro hRt
    apply matK (xs₁ := _) (hnext := fun _ => rfl)
    case hk => rfl
    case hQ => exact stableH_and (stableH_and hS (stableH_heapAt _ _)) (stableH_heapAt _ _)
    case hR =>
      exact callP (hme hRt) rfl (by simp [Atom.WS]) (fun xs hx => by subst hx; ev_simp_as)
        (fun _ hm => hm.2) Bt le_rfl (hlit _ (by simp [Atom.lmax]))
    intro hMI
    apply matK (xs₁ := _) (hnext := fun _ => rfl)
    case hk => rfl
    case hQ => repeat (first | exact hS | exact stableH_heapAt _ _ | apply stableH_and)
    case hR =>
      exact callP hee rfl (by simp [Atom.WS]) (fun xs hx => by subst hx; ev_simp_as) (fun _ _ => trivial) Bt le_rfl
        (hlit _ (by simp [Atom.lmax]))
    intro hEE
    exact (hbody hUR hRt hMI hEE).mono (fun ys m _ h => ⟨by rw [h.1]; ev_simp_as, h.2⟩) (fun _ _ _ _ => rfl)
      (fun _ => le_rfl) (fun _ => le_rfl)
  case hW => omega

/-! ## The context -/

/-- **The context** (level 33 to level 108). -/
theorem ctx_twin {P : RecordColumn.Shape} {d : ℕ} (G : Plan P d) (wa wz aA aZ aR aT aL aRR aDR aCR : ℕ)
    {sz si es cl co af ec ur me ee body : LProg} {t Bt Wb V : ℕ} {u : List ℤ}
    (hBt : 1 ≤ Bt) (hl1 : (encGtL (prepG G).1).length ≤ t) (hl2 : (encGtL (planG G).1).length ≤ t)
    (hsD : IsTwin sz 2 (fun xs (_ : Mem) => xs = [(G.D : ℤ), (G.D : ℤ)] ∧ True)
      (fun _ _ => [(G.D.size : ℤ)]) (fun _ => t) (fun _ => Bt))
    (hsL : IsTwin sz 2 (fun xs (_ : Mem) => xs = [(G.L : ℤ), (G.L : ℤ)] ∧ True)
      (fun _ _ => [(G.L.size : ℤ)]) (fun _ => t) (fun _ => Bt))
    (hsi : IsTwin si 18 (fun xs m => xs = [(P.s : ℤ), (P.k : ℤ), (d : ℤ), (G.ea : ℤ), (G.ez : ℤ), (G.e : ℤ),
          (G.w : ℤ), (G.zp : ℤ), (G.op : ℤ), (wa : ℤ), (wz : ℤ), (aA : ℤ), (aZ : ℤ), (aR : ℤ),
          (G.reg.length : ℤ), (aRR : ℤ), (aDR : ℤ), (aCR : ℤ)] ∧ PlanHeap G wa wz aA aZ aR aT aL aRR aDR aCR m)
      (fun _ _ => inTab G) (fun _ => t) (fun _ => Bt))
    (hes : IsTwin es 4 (fun xs (_ : Mem) => xs = [(P.s : ℤ), (P.k : ℤ), (G.w : ℤ), (G.e : ℤ)] ∧ True)
      (fun _ _ => encS G) (fun _ => t) (fun _ => Bt))
    (hc1 : ∀ hIn hES : ℕ, IsTwin cl 8 (fun xs m => xs = [(G.w : ℤ), ((P.n + 1 : ℕ) : ℤ), (G.base : ℤ),
          (G.zp : ℤ), (G.op : ℤ), (hES : ℤ), ((encS G).length : ℤ), (hIn : ℤ)] ∧
          (HeapAt m hES (encS G) ∧ HeapAt m hIn (inTab G)))
      (fun _ _ => encGtL (prepG G).1) (fun _ => t) (fun _ => Bt))
    (haf : IsTwin af 3 (fun xs (_ : Mem) => xs = [((P.n + 1 : ℕ) : ℤ), ((1 : ℕ) : ℤ), (P.n : ℤ)] ∧ True)
      (fun _ _ => encL (us1 P)) (fun _ => t) (fun _ => Bt))
    (hco1 : ∀ hIn hES hU1 : ℕ, IsTwin co 10 (fun xs m => xs = [(G.w : ℤ), ((P.n + 1 : ℕ) : ℤ), (G.base : ℤ),
          (G.zp : ℤ), (G.op : ℤ), (hES : ℤ), ((encS G).length : ℤ), (hIn : ℤ), (hU1 : ℤ), (P.n : ℤ)] ∧
          (HeapAt m hES (encS G) ∧ HeapAt m hIn (inTab G) ∧ HeapAt m hU1 (encL (us1 P))))
      (fun _ _ => encL ((us1 P).flatMap fun u => (prepG G).2 (letsReg (P.n + 1) (Seed.prog P G.w G.e) u)))
      (fun _ => t) (fun _ => Bt))
    (hec : IsTwin ec 5 (fun xs (_ : Mem) => xs = [(P.s : ℤ), (P.k : ℤ), (P.E : ℤ), (P.b : ℤ), (G.L : ℤ)] ∧ True)
      (fun _ _ => encC G) (fun _ => t) (fun _ => Bt))
    (hc2 : ∀ hP hEC : ℕ, IsTwin cl 8 (fun xs m => xs = [(G.w : ℤ), (P.n : ℤ), (base1 G : ℤ),
          (G.zp : ℤ), (G.op : ℤ), (hEC : ℤ), ((encC G).length : ℤ), (hP : ℤ)] ∧
          (HeapAt m hEC (encC G) ∧ HeapAt m hP (prefTab G)))
      (fun _ _ => encGtL (planG G).1) (fun _ => t) (fun _ => Bt))
    (hur : IsTwin ur 4 (fun xs (_ : Mem) => xs = [(P.s : ℤ), (P.k : ℤ), (G.L : ℤ), (P.n : ℤ)] ∧ True)
      (fun _ _ => encL (usR P G.L)) (fun _ => t) (fun _ => Bt))
    (hco2 : ∀ hP hEC hUR : ℕ, IsTwin co 10 (fun xs m => xs = [(G.w : ℤ), (P.n : ℤ), (base1 G : ℤ),
          (G.zp : ℤ), (G.op : ℤ), (hEC : ℤ), ((encC G).length : ℤ), (hP : ℤ), (hUR : ℤ),
          ((encL (usR P G.L)).length : ℤ)] ∧
          (HeapAt m hEC (encC G) ∧ HeapAt m hP (prefTab G) ∧ HeapAt m hUR (encL (usR P G.L))))
      (fun _ _ => encR G) (fun _ => t) (fun _ => Bt))
    (hme : ∀ hRt : ℕ, IsTwin me 7 (fun xs m => xs = [(G.L : ℤ), (P.k : ℤ), (G.w : ℤ), (G.w' : ℤ), (G.zp : ℤ),
          (G.op : ℤ), (hRt : ℤ)] ∧ HeapAt m hRt (encR G))
      (fun _ _ => mIn G) (fun _ => t) (fun _ => Bt))
    (hee : IsTwin ee 4 (fun xs (_ : Mem) => xs = [(G.L : ℤ), (P.k : ℤ), (G.Q : ℤ), (P.b : ℤ)] ∧ True)
      (fun _ _ => encE G) (fun _ => t) (fun _ => Bt))
    (hsmall : SmallB G V)
    (hv : ∀ x : ℕ, x ≤ G.base + 2 * t + V → ∀ Z, Bt ≤ Z → ((x : ℤ)).natAbs < 2 ^ Z)
    (hbody : ∀ hD hL hIn hES hU1 hP hEC hUR hRt hMI hEE : ℕ, IsTwin body 108
      (fun ys m => ys = env108 G wa wz aA aZ aR aT aL aRR aDR aCR hD hL hIn hES hU1 hP hEC hUR hRt hMI hEE ∧
        Q108 G wa wz aA aZ aR aT aL aRR aDR aCR hD hL hIn hES hU1 hP hEC hUR hRt hMI hEE m)
      (fun _ _ => u) (fun _ => Wb) (fun _ => Bt)) :
    IsTwin (ctxP sz si es cl co af ec ur me ee body) 33
      (fun xs m => xs = planArgs G wa wz aA aZ aR aT aL aRR aDR aCR ∧ PlanHeap G wa wz aA aZ aR aT aL aRR aDR aCR m)
      (fun _ _ => u) (fun _ => 200 * t + 400 + Wb) (fun _ => Bt) := by
  have hS := stable_planHeap G wa wz aA aZ aR aT aL aRR aDR aCR
  have hv' : ∀ x : ℕ, x ≤ V → ∀ Z, Bt ≤ Z → ((x : ℤ)).natAbs < 2 ^ Z := fun x hx => hv x (by omega)
  refine mono_K (stA1_twin G wa wz aA aZ aR aT aL aRR aDR aCR hsmall hv' (stA2_twin G wa wz aA aZ aR aT aL aRR aDR aCR
    hsmall hv' (stB_twin G wa wz aA aZ aR aT aL aRR aDR aCR hS hBt hsmall hv' hsD hsL (fun hD hL =>
    stC_twin G wa wz aA aZ aR aT aL aRR aDR aCR hD hL
      (stableH_and (stableH_and hS (stableH_heapAt _ _)) (stableH_heapAt _ _)) (fun _ hm => hm.1.1) hBt hl1 hsi hes
      hc1 hv (fun hIn hES =>
    stD_twin G wa wz aA aZ aR aT aL aRR aDR aCR hD hL hIn hES
      (stableH_and (stableH_and (stableH_and (stableH_and hS (stableH_heapAt _ _)) (stableH_heapAt _ _))
        (stableH_heapAt _ _)) (stableH_heapAt _ _)) (fun _ hm => ⟨hm.2, hm.1.2⟩) hBt hl1 hl2 haf (hco1 hIn hES)
      hec hc2 hv (fun hU1 hP hEC =>
    stE_twin G wa wz aA aZ aR aT aL aRR aDR aCR hD hL hIn hES hU1 hP hEC (by
        repeat (first | exact hS | exact stableH_heapAt _ _ | apply stableH_and))
      (fun _ hm => ⟨hm.2, hm.1.2⟩) hBt hur (hco2 hP hEC) hme hee
      (fun hUR hRt hMI hEE => hbody hD hL hIn hES hU1 hP hEC hUR hRt hMI hEE))))))) (by omega) le_rfl


end B1

end PlanTwin

end RandomSubcubic

end LinearQuerySynthesis

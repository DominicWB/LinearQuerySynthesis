import LinearQuerySynthesis.Consistency.SubcubicWriter.W5aj.A1Pre

set_option autoImplicit false

/-!
* `bodyG`: copy the quotient gates from the heap to the output (`outH_twin`), then call
`phaseGates_twin_stmt` on the layout `phLay K L s P t (b + |qG|)` read through the low digits `qr`;
* `bodyR`: call `phaseRefs_twin_stmt` on the same layout.
Both are twins at the environment `L0 ++ extL` that `preP` leaves (`pre_pt`'s `hbody`).
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace ColTwin

namespace A1

open IBC IBC.LP IBC.LP.TW5 TwinRC HornerTwin

/-- The package's phase layout at offset `t`, base `base`, zero wire `0` (the pins are set by
`numbered`). -/
def phLay (K L s P t base : ℕ) : WiredPhase.Layout := ⟨K, L, s, P, t, base, 0, fun _ _ => 0⟩

/-- The gates body (depth 72). -/
def bodyG (Tph : LProg) : LProg :=
  .seq (outHP.call 2 72 [.var 66, .var 64])
    (Tph.call 9 72 [.var 4, .var 3, .var 13, .var 9, .var 59, .var 68, .lit 0, .var 71, .var 69])

/-- The refs body (depth 72). -/
def bodyR (Tphr : LProg) : LProg :=
  Tphr.call 9 72 [.var 4, .var 3, .var 13, .var 9, .var 59, .var 68, .lit 0, .var 71, .var 69]

/-- The quotient gates `qG` at the parameters. -/
def gQ (L K K₁ K₂ Q dI W cI b : ℕ) : List SLC.Gt :=
  WiredPhaseQuot.gates b (dval W K L (mval K₁ K₂ Q L dI cI)) (mval K₁ K₂ Q L dI cI) (regL W)

/-- The quotient's low digits `qr` at the parameters. -/
def rQ (L K K₁ K₂ Q dI W cI b : ℕ) : List ℕ :=
  WiredPhaseQuot.refs b (dval W K L (mval K₁ K₂ Q L dI cI)) (mval K₁ K₂ Q L dI cI) (K * (L + 1)) (regL W)

/-- The layout of the phase circuit at the parameters. -/
def lay (L K K₁ K₂ Q e s dI W cI b P : ℕ) : WiredPhase.Layout :=
  phLay K L s P (tval K e s) (b + (encGtL (gQ L K K₁ K₂ Q dI W cI b)).length / 3)

/-- The environment after `preP`. -/
def envF (x0 x1 x2 x8 x10 x11 x14 x16 x17 x18 x21 x23 x24 x25 : ℤ)
    (L K K₁ K₂ Q e s dI W D cI b P a1 a2 a3 aR aG aQ : ℕ) : List ℤ :=
  L0 x0 x1 x2 x8 (P : ℤ) x10 x11 x14 x16 x17 x18 x21 x23 x24 x25 L K K₁ K₂ Q e s dI W D cI b ++
    extL K₁ K₂ Q L dI cI D W K e s b a1 a2 a3 aR aG aQ

section Bodies

variable (x0 x1 x2 x8 x10 x11 x14 x16 x17 x18 x21 x23 x24 x25 : ℤ)
  (L K K₁ K₂ Q e s dI W D cI b P a1 a2 a3 aR aG aQ : ℕ)

theorem envF_args :
    argVals (envF x0 x1 x2 x8 x10 x11 x14 x16 x17 x18 x21 x23 x24 x25 L K K₁ K₂ Q e s dI W D cI b P a1 a2 a3
      aR aG aQ) [.var 4, .var 3, .var 13, .var 9, .var 59, .var 68, .lit 0, .var 71, .var 69] =
      FrontTwin.phArgs (lay L K K₁ K₂ Q e s dI W cI b P) aQ (rQ L K K₁ K₂ Q dI W cI b) := by
  simp only [argVals, List.map_cons, List.map_nil, Atom.ev, envF, L0, extL, List.cons_append,
    List.nil_append, List.getD_cons_succ, List.getD_cons_zero, FrontTwin.phArgs, lay, phLay, gQ, rQ, encL,
    List.length_map, mval, Nat.cast_zero]

theorem envF_len :
    (envF x0 x1 x2 x8 x10 x11 x14 x16 x17 x18 x21 x23 x24 x25 L K K₁ K₂ Q e s dI W D cI b P a1 a2 a3 aR aG
      aQ).length = 72 := by
  simp only [envF, L0, extL, List.length_append, List.length_cons, List.length_nil]

end Bodies

theorem bodyG_pt {Tph : LProg} {Cph : ℕ}
    (hph : ∀ (A : WiredPhase.Layout) (ws : List ℕ) (aW : ℕ),
      IsTwin Tph 9 (fun xs mm => xs = FrontTwin.phArgs A aW ws ∧ HeapAt mm aW (encL ws))
        (fun _ _ => encGtL (A.numbered ws).gates) (fun _ => Cph * FrontTwin.phWork A)
        (fun _ => (A.base + A.z₀ + A.P + A.t + Cph * FrontTwin.phWork A).size + Cph))
    (x0 x1 x2 x8 x10 x11 x14 x16 x17 x18 x21 x23 x24 x25 : ℤ)
    (L K K₁ K₂ Q e s dI W D cI b P a1 a2 a3 aR aG aQ Bf : ℕ)
    (hB : ((lay L K K₁ K₂ Q e s dI W cI b P).base + (lay L K K₁ K₂ Q e s dI W cI b P).z₀ +
      (lay L K K₁ K₂ Q e s dI W cI b P).P + (lay L K K₁ K₂ Q e s dI W cI b P).t +
      Cph * FrontTwin.phWork (lay L K K₁ K₂ Q e s dI W cI b P)).size + Cph ≤ Bf) :
    PT (bodyG Tph)
      (envF x0 x1 x2 x8 x10 x11 x14 x16 x17 x18 x21 x23 x24 x25 L K K₁ K₂ Q e s dI W D cI b P a1 a2 a3 aR aG aQ)
      (fun mm => HeapAt mm aG (encGtL (gQ L K K₁ K₂ Q dI W cI b)) ∧
        HeapAt mm aQ (encL (rQ L K K₁ K₂ Q dI W cI b)))
      (encGtL (gQ L K K₁ K₂ Q dI W cI b) ++
        encGtL ((lay L K K₁ K₂ Q e s dI W cI b P).numbered (rQ L K K₁ K₂ Q dI W cI b)).gates)
      (7 * (encGtL (gQ L K K₁ K₂ Q dI W cI b)).length + 2 +
        Cph * FrontTwin.phWork (lay L K K₁ K₂ Q e s dI W cI b P)) Bf := by
  have hS := HMono.stableM (hmono_and (hmono_heapAt aG (encGtL (gQ L K K₁ K₂ Q dI W cI b)))
    (hmono_heapAt aQ (encL (rQ L K K₁ K₂ Q dI W cI b))))
  have c1 := pt_call' (Q := fun mm => HeapAt mm aG (encGtL (gQ L K K₁ K₂ Q dI W cI b)) ∧
      HeapAt mm aQ (encL (rQ L K K₁ K₂ Q dI W cI b))) (d := 72)
    (envF_len x0 x1 x2 x8 x10 x11 x14 x16 x17 x18 x21 x23 x24 x25 L K K₁ K₂ Q e s dI W D cI b P a1 a2 a3 aR aG aQ)
    (outH_twin (encGtL (gQ L K K₁ K₂ Q dI W cI b)) aG) [.var 66, .var 64] rfl (by simp [Atom.WS])
    (fun mm hm => ⟨by simp only [argVals, List.map_cons, List.map_nil, Atom.ev, envF, L0, extL, List.cons_append,
      List.nil_append, List.getD_cons_succ, List.getD_cons_zero, gQ, mval], hm.1⟩) (fun _ _ => rfl)
  have c2 := pt_call' (Q := fun mm => HeapAt mm aG (encGtL (gQ L K K₁ K₂ Q dI W cI b)) ∧
      HeapAt mm aQ (encL (rQ L K K₁ K₂ Q dI W cI b))) (d := 72)
    (envF_len x0 x1 x2 x8 x10 x11 x14 x16 x17 x18 x21 x23 x24 x25 L K K₁ K₂ Q e s dI W D cI b P a1 a2 a3 aR aG aQ)
    (hph (lay L K K₁ K₂ Q e s dI W cI b P) (rQ L K K₁ K₂ Q dI W cI b) aQ)
    [.var 4, .var 3, .var 13, .var 9, .var 59, .var 68, .lit 0, .var 71, .var 69] rfl (by simp [Atom.WS])
    (fun mm hm => ⟨envF_args x0 x1 x2 x8 x10 x11 x14 x16 x17 x18 x21 x23 x24 x25 L K K₁ K₂ Q e s dI W D cI b P
      a1 a2 a3 aR aG aQ, hm.2⟩) (fun _ _ => rfl)
  refine pt_mono (pt_seq hS (pt_mono c1 le_rfl (B' := Bf) ?_) (pt_mono c2 le_rfl (B' := Bf) ?_)) le_rfl
    (max_self _).le
  · simp [argsLmax, Atom.lmax]
  · simp only [argsLmax, Atom.lmax, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
    simpa using hB

theorem bodyR_pt {Tphr : LProg} {Cphr : ℕ}
    (hphr : ∀ (A : WiredPhase.Layout) (ws : List ℕ) (aW : ℕ),
      IsTwin Tphr 9 (fun xs mm => xs = FrontTwin.phArgs A aW ws ∧ HeapAt mm aW (encL ws))
        (fun _ _ => encAP (fun i j a => (A.numbered ws).refs i j a)) (fun _ => Cphr * FrontTwin.phWork A)
        (fun _ => (A.base + A.z₀ + A.P + A.t + Cphr * FrontTwin.phWork A).size + Cphr))
    (x0 x1 x2 x8 x10 x11 x14 x16 x17 x18 x21 x23 x24 x25 : ℤ)
    (L K K₁ K₂ Q e s dI W D cI b P a1 a2 a3 aR aG aQ Bf : ℕ)
    (hB : ((lay L K K₁ K₂ Q e s dI W cI b P).base + (lay L K K₁ K₂ Q e s dI W cI b P).z₀ +
      (lay L K K₁ K₂ Q e s dI W cI b P).P + (lay L K K₁ K₂ Q e s dI W cI b P).t +
      Cphr * FrontTwin.phWork (lay L K K₁ K₂ Q e s dI W cI b P)).size + Cphr ≤ Bf) :
    PT (bodyR Tphr)
      (envF x0 x1 x2 x8 x10 x11 x14 x16 x17 x18 x21 x23 x24 x25 L K K₁ K₂ Q e s dI W D cI b P a1 a2 a3 aR aG aQ)
      (fun mm => HeapAt mm aG (encGtL (gQ L K K₁ K₂ Q dI W cI b)) ∧
        HeapAt mm aQ (encL (rQ L K K₁ K₂ Q dI W cI b)))
      (encAP (fun i j a => ((lay L K K₁ K₂ Q e s dI W cI b P).numbered (rQ L K K₁ K₂ Q dI W cI b)).refs i j a))
      (Cphr * FrontTwin.phWork (lay L K K₁ K₂ Q e s dI W cI b P)) Bf := by
  have c2 := pt_call' (Q := fun mm => HeapAt mm aG (encGtL (gQ L K K₁ K₂ Q dI W cI b)) ∧
      HeapAt mm aQ (encL (rQ L K K₁ K₂ Q dI W cI b))) (d := 72)
    (envF_len x0 x1 x2 x8 x10 x11 x14 x16 x17 x18 x21 x23 x24 x25 L K K₁ K₂ Q e s dI W D cI b P a1 a2 a3 aR aG aQ)
    (hphr (lay L K K₁ K₂ Q e s dI W cI b P) (rQ L K K₁ K₂ Q dI W cI b) aQ)
    [.var 4, .var 3, .var 13, .var 9, .var 59, .var 68, .lit 0, .var 71, .var 69] rfl (by simp [Atom.WS])
    (fun mm hm => ⟨envF_args x0 x1 x2 x8 x10 x11 x14 x16 x17 x18 x21 x23 x24 x25 L K K₁ K₂ Q e s dI W D cI b P
      a1 a2 a3 aR aG aQ, hm.2⟩) (fun _ _ => rfl)
  refine pt_mono c2 le_rfl ?_
  simp only [argsLmax, Atom.lmax, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
  simpa using hB

end A1

end ColTwin

end RandomSubcubic

end LinearQuerySynthesis

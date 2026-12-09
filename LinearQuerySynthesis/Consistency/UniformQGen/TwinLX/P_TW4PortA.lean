import LinearQuerySynthesis.Consistency.UniformQGen.TwinLX.P_TW4PermA

set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

/-!
* `pemb`: the enumeration index of a port wire, and its value on each block;
* `port0_index`: the port test numbered by its indices is a `lportC` on wire numbers (`lportC_map`),
  i.e. a phase circuit (`phaseC`) whose wire map `lwordPos` reads three index tables;
* `ptab_data`, `ptab_pad`, `ptab_work`: those tables are ranges;
* `encPt`: the program `lportProg n K D` written as a template over `[D, n, K]`.
-/

namespace LinearQuerySynthesis

namespace TwinLX

open IBC IBC.LP IBC.LP.TW4L Elem SLC Refined Refined.LX Refined.RS Refined.RS.GenA2
  Refined.RS.GenA2.NatW TwinRC

namespace TW4

variable (n K : ℕ)

/-- **The enumeration index** of a port wire. -/
def pemb : PortW n K ↪ ℕ :=
  ⟨fun w => ((Enum.equiv w : Fin (Enum.card (PortW n K))) : ℕ),
    fun _ _ h => Enum.equiv.injective (Fin.ext h)⟩

theorem pemb_z (i : Fin n) : pemb n K (.inl (.inl i)) = i := rfl

theorem pemb_b (j : Fin K) : pemb n K (.inl (.inr j)) = n + j := rfl

theorem pemb_pad (i : Fin 1) (j : Fin (n + K + 3 - (n + K))) :
    pemb n K (.inr (.inl (i, j))) = n + K + ((j : ℕ) + (n + K + 3 - (n + K)) * i) := rfl

set_option maxRecDepth 20000 in
theorem pemb_work (g : Fin (lptG n K)) :
    pemb n K (.inr (.inr (.inl g))) = n + K + (1 * (n + K + 3 - (n + K)) + g) := rfl

theorem pemb_tgt : pemb n K (.inr (.inr (.inr ()))) =
    n + K + (1 * (n + K + 3 - (n + K)) + (lptG n K + 0)) := rfl

/-- The wires of the port test, numbered. -/
def pzE : Fin n ↪ ℕ :=
  (⟨fun i => .inl (.inl i), fun a b h => by simpa using h⟩ : Fin n ↪ PortW n K).trans (pemb n K)

def pbE : Fin K ↪ ℕ :=
  (⟨fun j => .inl (.inr j), fun a b h => by simpa using h⟩ : Fin K ↪ PortW n K).trans (pemb n K)

theorem pzb (i : Fin n) (j : Fin K) : pzE n K i ≠ pbE n K j := fun h => by
  have h' : (i : ℕ) = n + j := h
  have := i.2
  omega

def paE : LX.LPtA n K ↪ ℕ := (⟨Sum.inr, Sum.inr_injective⟩ : LX.LPtA n K ↪ PortW n K).trans (pemb n K)

/-- **The port test numbered by its indices.** -/
theorem port0_index (D : ℕ) (neg : Bool) :
    ECirc.map (pemb n K) (port0 D n K neg) = LX.lportC D (pzE n K) (pbE n K) (pzb n K) (paE n K) neg := by
  unfold port0
  rw [lportC_map (pemb n K)]
  rfl

/-- The wire map of the port test on wire numbers. -/
def pF : Fin (1 * (n + K)) ⊕ ((Fin 1 × Fin (n + K + 3 - (n + K))) ⊕ Fin (lptG n K)) → ℕ :=
  Sum.elim (lappEmb1 (pzE n K) (pbE n K) (pzb n K))
    (Sum.elim (fun p => paE n K (Sum.inl p)) (fun g => paE n K (Sum.inr (Sum.inl g))))

/-- The phase target on wire numbers. -/
abbrev pT : ℕ := n + K + 3 + lptG n K

theorem paE_tgt : paE n K (Sum.inr (Sum.inr ())) = pT n K := by
  show pemb n K (.inr (.inr (.inr ()))) = _
  rw [pemb_tgt]; unfold pT; omega

theorem ptab_data :
    encL (List.ofFn fun d : Fin (1 * (n + K)) => pF n K (.inl d)) = encL (List.range' 0 (n + K)) := by
  rw [ofFn_add 0 (fun d : Fin (1 * (n + K)) => pF n K (.inl d)) fun d => ?_, Nat.one_mul]
  show lappEmb1 (pzE n K) (pbE n K) (pzb n K) d = 0 + d
  by_cases hd : (d : ℕ) < n
  · rw [lappEmb1_lo _ _ _ hd]; show (d : ℕ) = 0 + d; omega
  · rw [lappEmb1_hi _ _ _ hd]; show n + ((d : ℕ) - n) = 0 + d; omega

theorem ptab_pad :
    encL ((List.finRange 1).flatMap fun i =>
        (List.finRange (n + K + 3 - (n + K))).map fun j => pF n K (.inr (.inl (i, j)))) =
      encL (List.range' (n + K) 3) := by
  rw [rows_eq (n + K) (fun i j => pF n K (.inr (.inl (i, j)))) fun i j => ?_,
    show 1 * (n + K + 3 - (n + K)) = 3 by omega]
  show pemb n K (.inr (.inl (i, j))) = _
  rw [pemb_pad]; ring

theorem ptab_work :
    encL (List.ofFn fun g : Fin (lptG n K) => pF n K (.inr (.inr g))) =
      encL (List.range' (n + K + 3) (lptG n K)) := by
  congr 1
  refine ofFn_add _ _ fun g => ?_
  show pemb n K (.inr (.inr (.inl g))) = _
  rw [pemb_work]; omega

theorem egOK_port (D : ℕ) (neg : Bool) (ν : PortW n K → ℕ) :
    ∀ g ∈ LX.lportC D (pzE n K) (pbE n K) (pzb n K) (paE n K) neg,
      egOK ((Enum.labels (PortW n K)).map ν).length g := by
  rw [← port0_index]
  exact egOK_index ν _

theorem port0_map (D : ℕ) (neg : Bool) (ν : PortW n K → ℕ) :
    ECirc.map ν (port0 D n K neg) =
      ECirc.map (fun w => ((Enum.labels (PortW n K)).map ν).getD w 0)
        (LX.lportC D (pzE n K) (pbE n K) (pzb n K) (paE n K) neg) := by
  rw [map_labels ν (port0 D n K neg)]
  congr 1
  exact port0_index n K D neg

/-! ### The program of the port test as a template -/

/-- `encLEs (lportProg n K D)` as a template over `[D, n, K]`. -/
def encPt : List Atom :=
  [.lit 5, .lit 0, .var 1, .lit 0, .lit 6, .lit (-1), .lit 0, .lit 0,
    .lit 8, .lit 1, .var 1, .lit 0,
    .lit 3, .lit 0, .lit 2, .lit 0, .lit 6, .lit (-1), .lit 0, .lit 0,
    .lit 1, .lit 0, .lit 0, .lit 0, .lit 1, .lit 1, .lit 0, .lit 0, .lit 3, .lit 3, .lit (-1), .lit 0,
    .lit 5, .lit (-1), .var 1, .lit 0, .lit 3, .lit (-4), .lit (-1), .lit 0, .lit 6, .lit (-1),
    .lit 0, .lit 0,
    .lit 1, .lit 0, .lit 0, .lit 0, .lit 1, .var 0, .lit 0, .lit 0, .lit 3, .lit 1, .lit (-1), .lit 0,
    .lit 5, .lit (-1), .var 2, .lit 0, .lit 3, .lit (-4), .lit (-1), .lit 0, .lit 6, .lit (-1),
    .lit 0, .lit 0,
    .lit 2, .lit 4, .lit 5, .lit 0, .lit 5, .lit (-1), .lit 1, .lit 0, .lit 6, .lit (-1), .lit 0, .lit 0,
    .lit 1, .lit 1, .lit 0, .lit 0, .lit 3, .lit (-1), .lit 6, .lit 0, .lit 6, .lit (-1), .lit 0,
    .lit 0]

theorem encPt_ev (D n K : ℕ) :
    encPt.map (Atom.ev [(D : ℤ), (n : ℤ), (K : ℤ)]) = encLEs (lportProg n K D) := by
  simp [encPt, Atom.ev, encLEs, lportProg, encLE, encWE, opd, WExp.size]

theorem length_encLEs_lport (D n K : ℕ) : (encLEs (lportProg n K D)).length = 92 := by
  rw [← encPt_ev]; rfl

theorem encPtT (D n K : ℕ) :
    IsTwin (outsP encPt) 3 (fun xs _ => xs = [(D : ℤ), (n : ℤ), (K : ℤ)])
      (fun _ _ => encLEs (lportProg n K D)) (fun _ => 184) (fun _ => 8) := by
  refine TW4L.IsTwin.monoP (isTwin_outs (k := 3) (B := fun _ => 8) encPt
      (by simp [encPt, Atom.WS]) (fun _ Z h a ha => TW5.lit_lt_of_le ((?_ : a.lmax ≤ 8).trans h)))
    (fun _ _ _ h => h) (fun xs _ _ h => by subst h; exact encPt_ev D n K)
    (fun _ _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
  revert a
  decide

end TW4

end TwinLX

end LinearQuerySynthesis

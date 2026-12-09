import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ai.OnWires
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5l.Plan
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5l.Diag

set_option autoImplicit false

/-!
`cmP TP TX`: the plan's gates (`plan_twin'` program `TP`), then `cmRest TX`: seventeen binds
(the cost of a product, the top wire `base + (u + 1) K.cost`, `gramE e u`, `numBits e v c u`, `d + d`),
the width (copied to the heap and read back), the table of the plan's output port (`portOf` for
`u ≠ 0`, the identity for `u = 0`, as in `plan_out'`), the diagonal words (`diag_prog`) and the trace
test twin `TX` (`onWires` for the gates, `flag` for the flag) at the top wire.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace ScreenTwin

open IBC IBC.LP SLC TwinRC Exec ComplexWireChain GateTwin HornerTwin

/-- The table of the plan's output port (depth 35). -/
def tblP : LProg :=
  .ite (.var 3) (pofP.call 7 35 [.var 20, .var 17, .var 8, .var 9, .var 30, .var 30, .var 13])
    (idPortP.call 4 35 [.var 8, .var 1, .var 2, .var 7])

/-- After the binds (depth 31). -/
def cmBody (TX : LProg) : LProg :=
  matP 31 (shiftP (widthP.call 4 31 [.var 7, .var 23, .var 3, .var 29]) 31 1)
    (.hget (.var 33)
      (matP 35 (shiftP tblP 35 1)
        (matP 38 (shiftP (diagP.call 6 38 [.var 7, .var 8, .var 34, .var 1, .var 2, .var 37]) 38 1)
          (TX.call 8 41 [.var 7, .var 23, .var 3, .var 29, .var 21, .var 1, .var 2, .var 40]))))

/-- The screen after the plan (params `base z o u e v c d W kh |gs| aA aG aT`). -/
def cmRest (TX : LProg) : LProg :=
  .bind .mul (.var 9) (.var 9) (.bind .add (.var 14) (.var 14) (.bind .mul (.var 15) (.var 8)
  (.bind .add (.var 16) (.var 10) (.bind .add (.var 17) (.lit 1) (.bind .mul (.var 3) (.var 18)
  (.bind .add (.var 0) (.var 19) (.bind .add (.var 20) (.var 18) (.bind .mul (.var 3) (.var 4)
  (.bind .add (.var 22) (.var 22) (.bind .mul (.var 3) (.var 5) (.bind .mul (.var 3) (.var 6)
  (.bind .add (.var 24) (.var 24) (.bind .add (.var 26) (.var 25) (.bind .add (.var 27) (.var 25)
  (.bind .add (.var 28) (.var 23) (.bind .add (.var 7) (.var 7) (cmBody TX)))))))))))))))))

/-- The complete screen's gates: the plan, then the rest. -/
def cmP (TP TX : LProg) : LProg :=
  .seq (TP.call 11 14 [.var 0, .var 1, .var 2, .var 3, .var 7, .var 8, .var 9, .var 10, .var 11, .var 12,
    .var 13]) (cmRest TX)

section
variable (K : Kernel) (d base z o u e v c aA aG aT : ℕ)

/-- The parameters. -/
abbrev cmL14 : List ℤ :=
  [(base : ℤ), (z : ℤ), (o : ℤ), (u : ℤ), (e : ℤ), (v : ℤ), (c : ℤ), (d : ℤ), (K.W : ℤ),
    ((K.k ^ K.h : ℕ) : ℤ), (K.gs.length : ℤ), (aA : ℤ), (aG : ℤ), (aT : ℤ)]

/-- The parameters and the seventeen bound values. -/
abbrev cmL31 : List ℤ :=
  cmL14 K d base z o u e v c aA aG aT ++ [((K.k ^ K.h * K.k ^ K.h : ℕ) : ℤ)] ++
    [((K.k ^ K.h * K.k ^ K.h + K.k ^ K.h * K.k ^ K.h : ℕ) : ℤ)] ++
    [(((K.k ^ K.h * K.k ^ K.h + K.k ^ K.h * K.k ^ K.h) * K.W : ℕ) : ℤ)] ++
    [((K.p + K.gs.length : ℕ) : ℤ)] ++ [(K.cost : ℤ)] ++ [((u * K.cost : ℕ) : ℤ)] ++
    [((base + u * K.cost : ℕ) : ℤ)] ++ [((base + (u + 1) * K.cost : ℕ) : ℤ)] ++ [((u * e : ℕ) : ℤ)] ++
    [((WiredScreen.gramE e u : ℕ) : ℤ)] ++ [((u * v : ℕ) : ℤ)] ++ [((u * c : ℕ) : ℤ)] ++
    [((u * v + u * v : ℕ) : ℤ)] ++ [((u * v + u * v + u * c : ℕ) : ℤ)] ++
    [((WiredScreen.gramMag v c u : ℕ) : ℤ)] ++ [((WiredScreen.numBits e v c u : ℕ) : ℤ)] ++
    [((d + d : ℕ) : ℤ)]

end

theorem plan_len (K : Kernel) {d : ℕ} (base z o : ℕ) (H : d + d ≤ K.k ^ K.h) (A : Port (d + d) (d + d))
    (u : ℕ) : (ComplexGram.plan K base z o H A u).gs.length = (u + 1) * K.cost := by
  rw [plan_gs, List.length_append, gate_length, powers_len]
  ring

theorem kp_eq (K : Kernel) : K.p = (K.k ^ K.h * K.k ^ K.h + K.k ^ K.h * K.k ^ K.h) * K.W := by
  simp only [Kernel.p, BilinearEmit.cells]; ring

theorem tbl_bound (K : Kernel) (d : ℕ) (H : d + d ≤ K.k ^ K.h) :
    24 * ((d + d + 1) * (d + d + 1) * (K.W + 1)) ≤ 80 * ((K.k ^ K.h + 1) ^ 2 * (K.W + 1)) ∧
      80 * ((d + 1) ^ 2 * (K.W + 1)) ≤ 80 * ((K.k ^ K.h + 1) ^ 2 * (K.W + 1)) := by
  have h1 : (d + d + 1) * (d + d + 1) ≤ (K.k ^ K.h + 1) ^ 2 := by
    rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
  have h2 : (d + 1) ^ 2 ≤ (K.k ^ K.h + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  constructor
  · have := Nat.mul_le_mul_right (K.W + 1) h1; omega
  · have := Nat.mul_le_mul_right (K.W + 1) h2; omega

/-- **The table of the plan's output port** (depth 35, any values at the levels it does not read). -/
theorem tbl_prog (K : Kernel) (d base z o u e v c aA aG aT : ℕ) (H : d + d ≤ K.k ^ K.h)
    (A : Port (d + d) (d + d)) (Q' : Mem → Prop) (t : List ℤ) (ht : t.length = 3) (w : ℤ) :
    IsTwin tblP 35 (PE (cmL31 K d base z o u e v c aA aG aT ++ t ++ [w])
        (fun m => powQ K d A aA aG aT m ∧ Q' m))
      (fun _ _ => encPort K.W (ComplexGram.plan K base z o H A u).out)
      (fun _ => 1 + 80 * ((K.k ^ K.h + 1) ^ 2 * (K.W + 1)))
      (fun _ => (base + (u + 1) * K.cost).size) := by
  set L := cmL31 K d base z o u e v c aA aG aT ++ t ++ [w] with hL
  have hl : L.length = 35 := by simp [L, ht]
  have g3 : L.getD 3 0 = (u : ℤ) := by simp [L]
  obtain ⟨hb1, hb2⟩ := tbl_bound K d H
  have wsP := (TW5.call (portOf_prog (base + u * K.cost) (K.p + K.gs.length) K.W (K.k ^ K.h) (d + d) (d + d)
    (kOut K) aT H H) [.var 20, .var 17, .var 8, .var 9, .var 30, .var 30, .var 13] rfl (k := 35)
    (by simp [Atom.WS]) (fun _ _ => False) (fun _ _ _ h => h.elim)).ws
  have wsI := (TW5.call (idPort_prog K.W z o d) [.var 8, .var 1, .var 2, .var 7] rfl (k := 35)
    (by simp [Atom.WS]) (fun _ _ => False) (fun _ _ _ h => h.elim)).ws
  by_cases hu : u = 0
  · have hout : encPort K.W (ComplexGram.constP K.W z o
        (ComplexWire.block (ComplexWire.encode 0 (1 : Matrix (Fin d) (Fin d) QC)))) =
        encPort K.W (ComplexGram.plan K base z o H A u).out := by
      rw [plan_out']; simp [hu]
    refine (iteE_neg (o := encPort K.W (ComplexGram.plan K base z o H A u).out)
      (W2 := 80 * ((d + 1) ^ 2 * (K.W + 1))) (B2 := 0) (.var 3) (by simp [Atom.WS])
      (by show L.getD 3 0 = 0; rw [g3, hu]; rfl) wsP
      (callE (k := 35) (L := L) (Q' := fun _ => True)
        ((idPort_prog K.W z o d).mono (pre' := PE [(K.W : ℤ), (z : ℤ), (o : ℤ), (d : ℤ)] (fun _ => True))
          (fun _ _ _ h => h.1) (fun _ _ _ _ => hout) (fun _ => le_rfl) (fun _ => le_rfl))
        [.var 8, .var 1, .var 2, .var 7] rfl (by simp [Atom.WS]) (by simp [L, argVals, Atom.ev])
        (fun _ _ => trivial) (fun _ _ h => h.1) (by simp [TW5.argsLmax, Atom.lmax]))).mono
      (fun _ _ _ h => h) (fun _ _ _ _ => rfl) (fun _ => by omega) (fun _ => by simp)
  · have hout : (List.range (d + d)).flatMap (fun i => (List.range (d + d)).flatMap fun j =>
        (List.range K.W).flatMap fun t => [((WiredProduct.port (base + u * K.cost) (K.p + K.gs.length)
          (ppad (kOut K) 0 i j t) : ℕ) : ℤ)]) = encPort K.W (ComplexGram.plan K base z o H A u).out := by
      rw [plan_out']; simp only [hu, ↓reduceIte]; rw [portOf_eq]
    have hsz : (base + u * K.cost + (K.p + K.gs.length)).size ≤ (base + (u + 1) * K.cost).size :=
      Nat.size_le_size (by simp only [Kernel.cost]; nlinarith)
    refine (iteE_pos (o := encPort K.W (ComplexGram.plan K base z o H A u).out)
      (W1 := 24 * ((d + d + 1) * (d + d + 1) * (K.W + 1))) (B1 := (base + (u + 1) * K.cost).size)
      (.var 3) (by simp [Atom.WS]) (by show L.getD 3 0 ≠ 0; rw [g3]; exact_mod_cast hu)
      (callE (k := 35) (L := L)
        ((portOf_prog (base + u * K.cost) (K.p + K.gs.length) K.W (K.k ^ K.h) (d + d) (d + d) (kOut K) aT H H).mono
          (fun _ _ _ h => h) (fun _ _ _ _ => hout) (fun _ => le_rfl) (fun _ => hsz))
        [.var 20, .var 17, .var 8, .var 9, .var 30, .var 30, .var 13] rfl (by simp [Atom.WS])
        (by simp [L, argVals, Atom.ev]) (fun _ h => h.2.1.2.2) (fun _ _ h => h.1)
        (by simp [TW5.argsLmax, Atom.lmax])) wsI).mono
      (fun _ _ _ h => h) (fun _ _ _ _ => rfl) (fun _ => by omega) (fun _ => le_rfl)

section
variable (TX : LProg) (fX : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → List ℕ) → List ℤ) (wX : ℕ → ℕ → ℕ → ℕ → ℕ)
  (bX : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ)
  (hX : ∀ (s e u v base z₀ z₁ : ℕ) (pins : ℕ → List ℕ) (aR : ℕ),
    IsTwin TX 8 (PE [(s : ℤ), (e : ℤ), (u : ℤ), (v : ℤ), (base : ℤ), (z₀ : ℤ), (z₁ : ℤ), (aR : ℤ)]
        (owQ s e u v z₀ z₁ pins aR))
      (fun _ _ => fX s e u v base z₀ z₁ pins) (fun _ => wX s e u v) (fun _ => bX s e u v base))

include hX in
/-- **The screen after the binds** (depth 31), for a trace-test twin `TX`. -/
theorem cm_body (K : Kernel) (d base z o u e v c : ℕ) (H : d + d ≤ K.k ^ K.h) (A : Port (d + d) (d + d))
    (aA aG aT : ℕ) :
    IsTwin (cmBody TX) 31 (PE (cmL31 K d base z o u e v c aA aG aT) (powQ K d A aA aG aT))
      (fun _ _ => fX d (WiredScreen.gramE e u) u (WiredScreen.numBits e v c u) (base + (u + 1) * K.cost) z o
        (WiredScreen.diagPins (ComplexGram.plan K base z o H A u).out K.W
          (WiredScreen.width d (WiredScreen.gramE e u) u (WiredScreen.numBits e v c u))))
      (fun _ => 8 * (14 + 10 * d) + (2 + (8 * (1 + 80 * ((K.k ^ K.h + 1) ^ 2 * (K.W + 1))) +
        (8 * ((14 + 8) * ((d + 1) * (WiredScreen.width d (WiredScreen.gramE e u) u
          (WiredScreen.numBits e v c u) + 1)) + (2 + 2)) +
          wX d (WiredScreen.gramE e u) u (WiredScreen.numBits e v c u) + 10) + 10)) + 10)
      (fun _ => max ((WiredScreen.width d (WiredScreen.gramE e u) u (WiredScreen.numBits e v c u)).size + 6)
        (max ((base + (u + 1) * K.cost).size) (max (max 1 (max 0 0))
          (bX d (WiredScreen.gramE e u) u (WiredScreen.numBits e v c u) (base + (u + 1) * K.cost))))) := by
  set e' := WiredScreen.gramE e u with he'
  set v' := WiredScreen.numBits e v c u with hv'
  set Wd := WiredScreen.width d e' u v' with hWd
  set M := ComplexGram.plan K base z o H A u with hM
  set L := cmL31 K d base z o u e v c aA aG aT with hL
  set Q := powQ K d A aA aG aT with hQd
  have hQ : MS Q := MS_and MS_heapAt (MS_and MS_heapAt MS_heapAt)
  have hl : L.length = 31 := by simp [L]
  have h1 := callE (k := 31) (L := L) (pre := PE L Q) (Q' := fun _ => True) (width_prog d e' u v')
    [.var 7, .var 23, .var 3, .var 29] rfl (by simp [Atom.WS]) (by simp [L, argVals, Atom.ev, e', v'])
    (fun _ _ => trivial) (fun _ _ h => h.1) (by simp [TW5.argsLmax, Atom.lmax])
  refine (matE hQ hl h1 (fun a => ?_)).mono (fun _ _ _ h => h) (fun _ _ _ _ => rfl) (fun _ => le_rfl)
    (fun _ => le_rfl)
  set L34 := L ++ [(([(Wd : ℤ)] : List ℤ).length : ℤ), ((a + ([(Wd : ℤ)] : List ℤ).length : ℕ) : ℤ), (a : ℤ)]
  set Q34 : Mem → Prop := fun m => Q m ∧ HeapAt m a [(Wd : ℤ)]
  have hQ34 : MS Q34 := MS_and hQ MS_heapAt
  have hl34 : L34.length = 34 := by simp [L34, hl]
  have hl35 : (L34 ++ [(Wd : ℤ)]).length = 35 := by simp [hl34]
  have hT := tbl_prog K d base z o u e v c aA aG aT H A (fun m => HeapAt m a [(Wd : ℤ)])
    [(([(Wd : ℤ)] : List ℤ).length : ℤ), ((a + ([(Wd : ℤ)] : List ℤ).length : ℕ) : ℤ), (a : ℤ)] rfl (Wd : ℤ)
  have hc : ∀ aP : ℕ, IsTwin (matP 38 (shiftP (diagP.call 6 38 [.var 7, .var 8, .var 34, .var 1, .var 2, .var 37])
        38 1) (TX.call 8 41 [.var 7, .var 23, .var 3, .var 29, .var 21, .var 1, .var 2, .var 40])) (35 + 3)
      (PE (L34 ++ [(Wd : ℤ)] ++ [((encPort K.W M.out).length : ℤ), ((aP + (encPort K.W M.out).length : ℕ) : ℤ),
        (aP : ℤ)]) (fun m => Q34 m ∧ HeapAt m aP (encPort K.W M.out)))
      (fun _ _ => fX d e' u v' (base + (u + 1) * K.cost) z o (WiredScreen.diagPins M.out K.W Wd))
      (fun _ => 8 * ((14 + 8) * ((d + 1) * (Wd + 1)) + (2 + 2)) + wX d e' u v' + 10)
      (fun _ => max (max 1 (max 0 0)) (bX d e' u v' (base + (u + 1) * K.cost))) := by
    intro aP
    set L38 := L34 ++ [(Wd : ℤ)] ++ [((encPort K.W M.out).length : ℤ), ((aP + (encPort K.W M.out).length : ℕ) : ℤ),
      (aP : ℤ)]
    set Q38 : Mem → Prop := fun m => Q34 m ∧ HeapAt m aP (encPort K.W M.out)
    have hQ38 : MS Q38 := MS_and hQ34 MS_heapAt
    have hl38 : L38.length = 38 := by simp [L38, hl34]
    exact matE hQ38 hl38 (callE (k := 38) (L := L38) (diag_prog d K.W Wd z o M.out aP K.pos)
      [.var 7, .var 8, .var 34, .var 1, .var 2, .var 37] rfl (by simp [Atom.WS])
      (by simp [L38, L34, L, argVals, Atom.ev]) (fun _ h => h.2.2) (fun _ _ h => h.1)
      (by simp [TW5.argsLmax, Atom.lmax]))
      (fun aR => callE (k := 41) (hX d e' u v' (base + (u + 1) * K.cost) z o (WiredScreen.diagPins M.out K.W Wd) aR)
        [.var 7, .var 23, .var 3, .var 29, .var 21, .var 1, .var 2, .var 40] rfl (by simp [Atom.WS])
        (by simp [L38, L34, L, argVals, Atom.ev, e', v'])
        (fun _ h => ⟨h.2.2, fun i _ => WiredScreen.diagPins_length M.out K.W Wd i⟩) (fun _ _ h => h.1)
        (by simp [TW5.argsLmax, Atom.lmax]))
  refine hgetE (v := (Wd : ℤ)) (by simp [Atom.WS]) (fun m hm => ?_) (matE hQ34 hl35 hT hc)
  have e33 : ((Atom.var 33).ev L34).toNat = a := by simp [L34, L, Atom.ev]
  rw [e33]
  exact read_one hm.2

end

section
variable (TX : LProg) (fX : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → List ℕ) → List ℤ) (wX : ℕ → ℕ → ℕ → ℕ → ℕ)
  (bX : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ)
  (hX : ∀ (s e u v base z₀ z₁ : ℕ) (pins : ℕ → List ℕ) (aR : ℕ),
    IsTwin TX 8 (PE [(s : ℤ), (e : ℤ), (u : ℤ), (v : ℤ), (base : ℤ), (z₀ : ℤ), (z₁ : ℤ), (aR : ℤ)]
        (owQ s e u v z₀ z₁ pins aR))
      (fun _ _ => fX s e u v base z₀ z₁ pins) (fun _ => wX s e u v) (fun _ => bX s e u v base))

include hX in
/-- **The screen after the plan** (depth 14), for a trace-test twin `TX`: the binds, then `cm_body`. -/
theorem cm_rest (K : Kernel) (d base z o u e v c : ℕ) (H : d + d ≤ K.k ^ K.h) (A : Port (d + d) (d + d))
    (aA aG aT : ℕ) :
    IsTwin (cmRest TX) 14 (PE (cmL14 K d base z o u e v c aA aG aT) (powQ K d A aA aG aT))
      (fun _ _ => fX d (WiredScreen.gramE e u) u (WiredScreen.numBits e v c u) (base + (u + 1) * K.cost) z o
        (WiredScreen.diagPins (ComplexGram.plan K base z o H A u).out K.W
          (WiredScreen.width d (WiredScreen.gramE e u) u (WiredScreen.numBits e v c u))))
      (fun _ => 17 + (8 * (14 + 10 * d) + (2 + (8 * (1 + 80 * ((K.k ^ K.h + 1) ^ 2 * (K.W + 1))) +
        (8 * ((14 + 8) * ((d + 1) * (WiredScreen.width d (WiredScreen.gramE e u) u
          (WiredScreen.numBits e v c u) + 1)) + (2 + 2)) +
          wX d (WiredScreen.gramE e u) u (WiredScreen.numBits e v c u) + 10) + 10)) + 10))
      (fun _ => max (max ((WiredScreen.width d (WiredScreen.gramE e u) u (WiredScreen.numBits e v c u)).size + 6)
        (max ((base + (u + 1) * K.cost).size) (max (max 1 (max 0 0))
          (bX d (WiredScreen.gramE e u) u (WiredScreen.numBits e v c u) (base + (u + 1) * K.cost)))))
        (WiredScreen.gramE e u)) := by
  set Bc := max (max ((WiredScreen.width d (WiredScreen.gramE e u) u (WiredScreen.numBits e v c u)).size + 6)
        (max ((base + (u + 1) * K.cost).size) (max (max 1 (max 0 0))
          (bX d (WiredScreen.gramE e u) u (WiredScreen.numBits e v c u) (base + (u + 1) * K.cost)))))
        (WiredScreen.gramE e u) with hBc
  have hBody := (cm_body TX fX wX bX hX K d base z o u e v c H A aA aG aT).mono (B' := fun _ => Bc)
    (fun _ _ _ h => h) (fun _ _ _ _ => rfl) (fun _ => le_rfl) (fun _ => le_max_left _ _)
  have hTop : ∀ x, x ≤ base + (u + 1) * K.cost → x < 2 ^ Bc := fun x hx =>
    lt_pow_size_of_le hx (by simp only [hBc]; omega)
  have hE : ∀ x, x ≤ WiredScreen.gramE e u → x < 2 ^ Bc := fun x hx =>
    lt_of_le_of_lt hx (lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)))
  have hV : ∀ x, x ≤ WiredScreen.width d (WiredScreen.gramE e u) u (WiredScreen.numBits e v c u) → x < 2 ^ Bc :=
    fun x hx => lt_pow_size_of_le hx (by simp only [hBc]; omega)
  have hk1 : 1 ≤ K.k ^ K.h := Nat.one_le_pow _ _ K.hk
  have hW1 : 1 ≤ K.W := K.pos
  have hkk : K.k ^ K.h ≤ K.k ^ K.h * K.k ^ K.h := Nat.le_mul_of_pos_right _ hk1
  have hkw : K.k ^ K.h * K.k ^ K.h + K.k ^ K.h * K.k ^ K.h ≤
      (K.k ^ K.h * K.k ^ K.h + K.k ^ K.h * K.k ^ K.h) * K.W := Nat.le_mul_of_pos_right _ hW1
  have hp := kp_eq K
  have hc : K.cost = K.p + K.gs.length + 1 := rfl
  have hu1 : (u + 1) * K.cost = u * K.cost + K.cost := by ring
  have hgE : WiredScreen.gramE e u = u * e + u * e := by simp only [WiredScreen.gramE]; ring
  have hgM : WiredScreen.gramMag v c u = u * v + u * v + u * c + u * c := by
    simp only [WiredScreen.gramMag]; ring
  have hnB : WiredScreen.numBits e v c u = WiredScreen.gramMag v c u + WiredScreen.gramE e u := rfl
  have hWg := width_ge d (WiredScreen.gramE e u) u (WiredScreen.numBits e v c u)
  have b30 := bindE (o := .add) (a := .var 7) (b := .var 7) (k := 30) (L := (cmL14 K d base z o u e v c aA aG aT) ++ [((K.k ^ K.h * K.k ^ K.h : ℕ) : ℤ)] ++ [((K.k ^ K.h * K.k ^ K.h + K.k ^ K.h * K.k ^ K.h : ℕ) : ℤ)] ++ [(((K.k ^ K.h * K.k ^ K.h + K.k ^ K.h * K.k ^ K.h) * K.W : ℕ) : ℤ)] ++ [((K.p + K.gs.length : ℕ) : ℤ)] ++ [((K.cost : ℕ) : ℤ)] ++ [((u * K.cost : ℕ) : ℤ)] ++ [((base + u * K.cost : ℕ) : ℤ)] ++ [((base + (u + 1) * K.cost : ℕ) : ℤ)] ++ [((u * e : ℕ) : ℤ)] ++ [((WiredScreen.gramE e u : ℕ) : ℤ)] ++ [((u * v : ℕ) : ℤ)] ++ [((u * c : ℕ) : ℤ)] ++ [((u * v + u * v : ℕ) : ℤ)] ++ [((u * v + u * v + u * c : ℕ) : ℤ)] ++ [((WiredScreen.gramMag v c u : ℕ) : ℤ)] ++ [((WiredScreen.numBits e v c u : ℕ) : ℤ)]) (v := d + d) (by simp) (by simp [Atom.WS])
    (by simp [Atom.WS]) (by simp [Atom.ev, Op.app]) hBody (Or.inl (hTop _ (by omega)))
  have b29 := bindE (o := .add) (a := .var 28) (b := .var 23) (k := 29) (L := (cmL14 K d base z o u e v c aA aG aT) ++ [((K.k ^ K.h * K.k ^ K.h : ℕ) : ℤ)] ++ [((K.k ^ K.h * K.k ^ K.h + K.k ^ K.h * K.k ^ K.h : ℕ) : ℤ)] ++ [(((K.k ^ K.h * K.k ^ K.h + K.k ^ K.h * K.k ^ K.h) * K.W : ℕ) : ℤ)] ++ [((K.p + K.gs.length : ℕ) : ℤ)] ++ [((K.cost : ℕ) : ℤ)] ++ [((u * K.cost : ℕ) : ℤ)] ++ [((base + u * K.cost : ℕ) : ℤ)] ++ [((base + (u + 1) * K.cost : ℕ) : ℤ)] ++ [((u * e : ℕ) : ℤ)] ++ [((WiredScreen.gramE e u : ℕ) : ℤ)] ++ [((u * v : ℕ) : ℤ)] ++ [((u * c : ℕ) : ℤ)] ++ [((u * v + u * v : ℕ) : ℤ)] ++ [((u * v + u * v + u * c : ℕ) : ℤ)] ++ [((WiredScreen.gramMag v c u : ℕ) : ℤ)]) (v := WiredScreen.numBits e v c u) (by simp) (by simp [Atom.WS])
    (by simp [Atom.WS]) (by simp [Atom.ev, Op.app, hnB]) b30 (Or.inl (hV _ (by omega)))
  have b28 := bindE (o := .add) (a := .var 27) (b := .var 25) (k := 28) (L := (cmL14 K d base z o u e v c aA aG aT) ++ [((K.k ^ K.h * K.k ^ K.h : ℕ) : ℤ)] ++ [((K.k ^ K.h * K.k ^ K.h + K.k ^ K.h * K.k ^ K.h : ℕ) : ℤ)] ++ [(((K.k ^ K.h * K.k ^ K.h + K.k ^ K.h * K.k ^ K.h) * K.W : ℕ) : ℤ)] ++ [((K.p + K.gs.length : ℕ) : ℤ)] ++ [((K.cost : ℕ) : ℤ)] ++ [((u * K.cost : ℕ) : ℤ)] ++ [((base + u * K.cost : ℕ) : ℤ)] ++ [((base + (u + 1) * K.cost : ℕ) : ℤ)] ++ [((u * e : ℕ) : ℤ)] ++ [((WiredScreen.gramE e u : ℕ) : ℤ)] ++ [((u * v : ℕ) : ℤ)] ++ [((u * c : ℕ) : ℤ)] ++ [((u * v + u * v : ℕ) : ℤ)] ++ [((u * v + u * v + u * c : ℕ) : ℤ)]) (v := WiredScreen.gramMag v c u) (by simp) (by simp [Atom.WS])
    (by simp [Atom.WS]) (by simp [Atom.ev, Op.app, hgM]) b29 (Or.inl (hV _ (by omega)))
  have b27 := bindE (o := .add) (a := .var 26) (b := .var 25) (k := 27) (L := (cmL14 K d base z o u e v c aA aG aT) ++ [((K.k ^ K.h * K.k ^ K.h : ℕ) : ℤ)] ++ [((K.k ^ K.h * K.k ^ K.h + K.k ^ K.h * K.k ^ K.h : ℕ) : ℤ)] ++ [(((K.k ^ K.h * K.k ^ K.h + K.k ^ K.h * K.k ^ K.h) * K.W : ℕ) : ℤ)] ++ [((K.p + K.gs.length : ℕ) : ℤ)] ++ [((K.cost : ℕ) : ℤ)] ++ [((u * K.cost : ℕ) : ℤ)] ++ [((base + u * K.cost : ℕ) : ℤ)] ++ [((base + (u + 1) * K.cost : ℕ) : ℤ)] ++ [((u * e : ℕ) : ℤ)] ++ [((WiredScreen.gramE e u : ℕ) : ℤ)] ++ [((u * v : ℕ) : ℤ)] ++ [((u * c : ℕ) : ℤ)] ++ [((u * v + u * v : ℕ) : ℤ)]) (v := u * v + u * v + u * c) (by simp) (by simp [Atom.WS])
    (by simp [Atom.WS]) (by simp [Atom.ev, Op.app]) b28 (Or.inl (hV _ (by omega)))
  have b26 := bindE (o := .add) (a := .var 24) (b := .var 24) (k := 26) (L := (cmL14 K d base z o u e v c aA aG aT) ++ [((K.k ^ K.h * K.k ^ K.h : ℕ) : ℤ)] ++ [((K.k ^ K.h * K.k ^ K.h + K.k ^ K.h * K.k ^ K.h : ℕ) : ℤ)] ++ [(((K.k ^ K.h * K.k ^ K.h + K.k ^ K.h * K.k ^ K.h) * K.W : ℕ) : ℤ)] ++ [((K.p + K.gs.length : ℕ) : ℤ)] ++ [((K.cost : ℕ) : ℤ)] ++ [((u * K.cost : ℕ) : ℤ)] ++ [((base + u * K.cost : ℕ) : ℤ)] ++ [((base + (u + 1) * K.cost : ℕ) : ℤ)] ++ [((u * e : ℕ) : ℤ)] ++ [((WiredScreen.gramE e u : ℕ) : ℤ)] ++ [((u * v : ℕ) : ℤ)] ++ [((u * c : ℕ) : ℤ)]) (v := u * v + u * v) (by simp) (by simp [Atom.WS])
    (by simp [Atom.WS]) (by simp [Atom.ev, Op.app]) b27 (Or.inl (hV _ (by omega)))
  have b25 := bindE (o := .mul) (a := .var 3) (b := .var 6) (k := 25) (L := (cmL14 K d base z o u e v c aA aG aT) ++ [((K.k ^ K.h * K.k ^ K.h : ℕ) : ℤ)] ++ [((K.k ^ K.h * K.k ^ K.h + K.k ^ K.h * K.k ^ K.h : ℕ) : ℤ)] ++ [(((K.k ^ K.h * K.k ^ K.h + K.k ^ K.h * K.k ^ K.h) * K.W : ℕ) : ℤ)] ++ [((K.p + K.gs.length : ℕ) : ℤ)] ++ [((K.cost : ℕ) : ℤ)] ++ [((u * K.cost : ℕ) : ℤ)] ++ [((base + u * K.cost : ℕ) : ℤ)] ++ [((base + (u + 1) * K.cost : ℕ) : ℤ)] ++ [((u * e : ℕ) : ℤ)] ++ [((WiredScreen.gramE e u : ℕ) : ℤ)] ++ [((u * v : ℕ) : ℤ)]) (v := u * c) (by simp) (by simp [Atom.WS])
    (by simp [Atom.WS]) (by simp [Atom.ev, Op.app]) b26 (Or.inl (hV _ (by omega)))
  have b24 := bindE (o := .mul) (a := .var 3) (b := .var 5) (k := 24) (L := (cmL14 K d base z o u e v c aA aG aT) ++ [((K.k ^ K.h * K.k ^ K.h : ℕ) : ℤ)] ++ [((K.k ^ K.h * K.k ^ K.h + K.k ^ K.h * K.k ^ K.h : ℕ) : ℤ)] ++ [(((K.k ^ K.h * K.k ^ K.h + K.k ^ K.h * K.k ^ K.h) * K.W : ℕ) : ℤ)] ++ [((K.p + K.gs.length : ℕ) : ℤ)] ++ [((K.cost : ℕ) : ℤ)] ++ [((u * K.cost : ℕ) : ℤ)] ++ [((base + u * K.cost : ℕ) : ℤ)] ++ [((base + (u + 1) * K.cost : ℕ) : ℤ)] ++ [((u * e : ℕ) : ℤ)] ++ [((WiredScreen.gramE e u : ℕ) : ℤ)]) (v := u * v) (by simp) (by simp [Atom.WS])
    (by simp [Atom.WS]) (by simp [Atom.ev, Op.app]) b25 (Or.inl (hV _ (by omega)))
  have b23 := bindE (o := .add) (a := .var 22) (b := .var 22) (k := 23) (L := (cmL14 K d base z o u e v c aA aG aT) ++ [((K.k ^ K.h * K.k ^ K.h : ℕ) : ℤ)] ++ [((K.k ^ K.h * K.k ^ K.h + K.k ^ K.h * K.k ^ K.h : ℕ) : ℤ)] ++ [(((K.k ^ K.h * K.k ^ K.h + K.k ^ K.h * K.k ^ K.h) * K.W : ℕ) : ℤ)] ++ [((K.p + K.gs.length : ℕ) : ℤ)] ++ [((K.cost : ℕ) : ℤ)] ++ [((u * K.cost : ℕ) : ℤ)] ++ [((base + u * K.cost : ℕ) : ℤ)] ++ [((base + (u + 1) * K.cost : ℕ) : ℤ)] ++ [((u * e : ℕ) : ℤ)]) (v := WiredScreen.gramE e u) (by simp) (by simp [Atom.WS])
    (by simp [Atom.WS]) (by simp [Atom.ev, Op.app, hgE]) b24 (Or.inl (hE _ le_rfl))
  have b22 := bindE (o := .mul) (a := .var 3) (b := .var 4) (k := 22) (L := (cmL14 K d base z o u e v c aA aG aT) ++ [((K.k ^ K.h * K.k ^ K.h : ℕ) : ℤ)] ++ [((K.k ^ K.h * K.k ^ K.h + K.k ^ K.h * K.k ^ K.h : ℕ) : ℤ)] ++ [(((K.k ^ K.h * K.k ^ K.h + K.k ^ K.h * K.k ^ K.h) * K.W : ℕ) : ℤ)] ++ [((K.p + K.gs.length : ℕ) : ℤ)] ++ [((K.cost : ℕ) : ℤ)] ++ [((u * K.cost : ℕ) : ℤ)] ++ [((base + u * K.cost : ℕ) : ℤ)] ++ [((base + (u + 1) * K.cost : ℕ) : ℤ)]) (v := u * e) (by simp) (by simp [Atom.WS])
    (by simp [Atom.WS]) (by simp [Atom.ev, Op.app]) b23 (Or.inl (hE _ (by omega)))
  have b21 := bindE (o := .add) (a := .var 20) (b := .var 18) (k := 21) (L := (cmL14 K d base z o u e v c aA aG aT) ++ [((K.k ^ K.h * K.k ^ K.h : ℕ) : ℤ)] ++ [((K.k ^ K.h * K.k ^ K.h + K.k ^ K.h * K.k ^ K.h : ℕ) : ℤ)] ++ [(((K.k ^ K.h * K.k ^ K.h + K.k ^ K.h * K.k ^ K.h) * K.W : ℕ) : ℤ)] ++ [((K.p + K.gs.length : ℕ) : ℤ)] ++ [((K.cost : ℕ) : ℤ)] ++ [((u * K.cost : ℕ) : ℤ)] ++ [((base + u * K.cost : ℕ) : ℤ)]) (v := base + (u + 1) * K.cost) (by simp) (by simp [Atom.WS])
    (by simp [Atom.WS]) (by simp [Atom.ev, Op.app]; ring) b22 (Or.inl (hTop _ le_rfl))
  have b20 := bindE (o := .add) (a := .var 0) (b := .var 19) (k := 20) (L := (cmL14 K d base z o u e v c aA aG aT) ++ [((K.k ^ K.h * K.k ^ K.h : ℕ) : ℤ)] ++ [((K.k ^ K.h * K.k ^ K.h + K.k ^ K.h * K.k ^ K.h : ℕ) : ℤ)] ++ [(((K.k ^ K.h * K.k ^ K.h + K.k ^ K.h * K.k ^ K.h) * K.W : ℕ) : ℤ)] ++ [((K.p + K.gs.length : ℕ) : ℤ)] ++ [((K.cost : ℕ) : ℤ)] ++ [((u * K.cost : ℕ) : ℤ)]) (v := base + u * K.cost) (by simp) (by simp [Atom.WS])
    (by simp [Atom.WS]) (by simp [Atom.ev, Op.app]) b21 (Or.inl (hTop _ (by omega)))
  have b19 := bindE (o := .mul) (a := .var 3) (b := .var 18) (k := 19) (L := (cmL14 K d base z o u e v c aA aG aT) ++ [((K.k ^ K.h * K.k ^ K.h : ℕ) : ℤ)] ++ [((K.k ^ K.h * K.k ^ K.h + K.k ^ K.h * K.k ^ K.h : ℕ) : ℤ)] ++ [(((K.k ^ K.h * K.k ^ K.h + K.k ^ K.h * K.k ^ K.h) * K.W : ℕ) : ℤ)] ++ [((K.p + K.gs.length : ℕ) : ℤ)] ++ [((K.cost : ℕ) : ℤ)]) (v := u * K.cost) (by simp) (by simp [Atom.WS])
    (by simp [Atom.WS]) (by simp [Atom.ev, Op.app]) b20 (Or.inl (hTop _ (by omega)))
  have b18 := bindE (o := .add) (a := .var 17) (b := .lit 1) (k := 18) (L := (cmL14 K d base z o u e v c aA aG aT) ++ [((K.k ^ K.h * K.k ^ K.h : ℕ) : ℤ)] ++ [((K.k ^ K.h * K.k ^ K.h + K.k ^ K.h * K.k ^ K.h : ℕ) : ℤ)] ++ [(((K.k ^ K.h * K.k ^ K.h + K.k ^ K.h * K.k ^ K.h) * K.W : ℕ) : ℤ)] ++ [((K.p + K.gs.length : ℕ) : ℤ)]) (v := K.cost) (by simp) (by simp [Atom.WS])
    (by simp [Atom.WS]) (by simp [Atom.ev, Op.app, hc]) b19 (Or.inl (hTop _ (by omega)))
  have b17 := bindE (o := .add) (a := .var 16) (b := .var 10) (k := 17) (L := (cmL14 K d base z o u e v c aA aG aT) ++ [((K.k ^ K.h * K.k ^ K.h : ℕ) : ℤ)] ++ [((K.k ^ K.h * K.k ^ K.h + K.k ^ K.h * K.k ^ K.h : ℕ) : ℤ)] ++ [(((K.k ^ K.h * K.k ^ K.h + K.k ^ K.h * K.k ^ K.h) * K.W : ℕ) : ℤ)]) (v := K.p + K.gs.length) (by simp) (by simp [Atom.WS])
    (by simp [Atom.WS]) (by simp [Atom.ev, Op.app, hp]) b18 (Or.inl (hTop _ (by omega)))
  have b16 := bindE (o := .mul) (a := .var 15) (b := .var 8) (k := 16) (L := (cmL14 K d base z o u e v c aA aG aT) ++ [((K.k ^ K.h * K.k ^ K.h : ℕ) : ℤ)] ++ [((K.k ^ K.h * K.k ^ K.h + K.k ^ K.h * K.k ^ K.h : ℕ) : ℤ)]) (v := (K.k ^ K.h * K.k ^ K.h + K.k ^ K.h * K.k ^ K.h) * K.W) (by simp) (by simp [Atom.WS])
    (by simp [Atom.WS]) (by simp [Atom.ev, Op.app]) b17 (Or.inl (hTop _ (by omega)))
  have b15 := bindE (o := .add) (a := .var 14) (b := .var 14) (k := 15) (L := (cmL14 K d base z o u e v c aA aG aT) ++ [((K.k ^ K.h * K.k ^ K.h : ℕ) : ℤ)]) (v := K.k ^ K.h * K.k ^ K.h + K.k ^ K.h * K.k ^ K.h) (by simp) (by simp [Atom.WS])
    (by simp [Atom.WS]) (by simp [Atom.ev, Op.app]) b16 (Or.inl (hTop _ (by omega)))
  have b14 := bindE (o := .mul) (a := .var 9) (b := .var 9) (k := 14) (L := (cmL14 K d base z o u e v c aA aG aT)) (v := K.k ^ K.h * K.k ^ K.h) (by simp) (by simp [Atom.WS])
    (by simp [Atom.WS]) (by simp [Atom.ev, Op.app]) b15 (Or.inl (hTop _ (by omega)))
  exact b14.mono (fun _ _ _ h => h) (fun _ _ _ _ => rfl) (fun _ => le_of_eq (by ring)) (fun _ => le_rfl)

end

end ScreenTwin

end RandomSubcubic

end LinearQuerySynthesis

import LinearQuerySynthesis.Consistency.SubcubicWriter.W5l.PinsProof

set_option autoImplicit false

/-!
# One kernel product wired to two ports (`gate_twin'`)

`gate K base z A B = link base (pins K.W z A B) K.gs`: the pins are copied to the heap (`matS`), then
`link_twin` runs on them and the kernel's gate list.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace ScreenTwin

open IBC IBC.LP SLC TwinRC Exec ComplexWireChain GateTwin HornerTwin

/-- A twin for every value of a hidden parameter is a twin under the existential. -/
theorem twin_exists {α : Type} {T : LProg} {k : ℕ} {pre : α → List ℤ → Mem → Prop}
    {out : List ℤ → Mem → List ℤ} {W B : List ℤ → ℕ} (h : ∀ a, IsTwin T k (pre a) out W B) (a0 : α) :
    IsTwin T k (fun xs m => ∃ a, pre a xs m) out W B where
  ws := (h a0).ws
  run xs m hl := fun ⟨a, hp⟩ => (h a).run xs m hl hp
  work xs m hl := fun ⟨a, hp⟩ => (h a).work xs m hl hp
  fits Z xs m hl := fun ⟨a, hp⟩ => (h a).fits Z xs m hl hp

/-- Arguments of the pins call (level 11 to the 8 parameters of `pins_twin'`). -/
def gateArgs1 : List Atom := [.var 2, .var 1, .var 3, .var 4, .var 5, .var 6, .var 7, .var 8]

/-- Arguments of the link call (level 14: base, copy address, copy length, `aG`, `|gs|`). -/
def gateArgs2 : List Atom := [.var 0, .var 13, .var 11, .var 9, .var 10]

def gateP (TL : LProg) : LProg :=
  matP 11 (shiftP (pinsP.call 8 11 gateArgs1) 11 1) (TL.call 5 14 gateArgs2)

theorem argsLmax_vars (l : List ℕ) : TW5.argsLmax (l.map Atom.var) = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => simpa [TW5.argsLmax, Atom.lmax] using ih

theorem gate_core (TL : LProg) (CL : ℕ) (hL : ∀ (b top : ℕ) (pins : List ℕ) (gs : List Gt) (aP aG : ℕ),
      (∀ g ∈ gs, g.Reads top) →
      IsTwin TL 5 (fun xs m => xs = [(b : ℤ), (aP : ℤ), (pins.length : ℤ), (aG : ℤ), (gs.length : ℤ)] ∧
        HeapAt m aP (encL pins) ∧ HeapAt m aG (encGtL gs))
        (fun _ _ => encGtL (WiredProduct.link b pins gs))
        (fun _ => CL * (pins.length + gs.length + 1)) (fun _ => (b + top).size + CL))
    (K : Kernel) (a b c base z : ℕ) (A : Port a b) (B : Port b c) (aA aB aG : ℕ)
    (hR : ∀ g ∈ K.gs, g.Reads (K.p + K.gs.length)) :
    IsTwin (gateP TL) 11 (fun xs m => xs = [(base : ℤ), (z : ℤ), (K.W : ℤ), ((K.k ^ K.h : ℕ) : ℤ), (a : ℤ),
          (b : ℤ), (c : ℤ), (aA : ℤ), (aB : ℤ), (aG : ℤ), (K.gs.length : ℤ)] ∧
        HeapAt m aA (encPort K.W A) ∧ HeapAt m aB (encPort K.W B) ∧ HeapAt m aG (encGtL K.gs))
      (fun _ _ => encGtL (gate K base z A B))
      (fun _ => 8 * (72 * ((K.k ^ K.h + 1) ^ 2 * (K.W + 1))) +
        CL * ((pins (k := K.k) (h := K.h) K.W z A B).length + K.gs.length + 1) + 10)
      (fun _ => max (max 72 0) (max ((base + (K.p + K.gs.length)).size + CL) 0)) := by
  set pre : List ℤ → Mem → Prop := fun xs m => xs = [(base : ℤ), (z : ℤ), (K.W : ℤ), ((K.k ^ K.h : ℕ) : ℤ),
    (a : ℤ), (b : ℤ), (c : ℤ), (aA : ℤ), (aB : ℤ), (aG : ℤ), (K.gs.length : ℤ)] ∧
    HeapAt m aA (encPort K.W A) ∧ HeapAt m aB (encPort K.W B) ∧ HeapAt m aG (encGtL K.gs) with hpre
  have hS : TW5.Stable pre := fun _ _ P env h =>
    ⟨h.1, TW5.heapAt_run h.2.1 P env, TW5.heapAt_run h.2.2.1 P env, TW5.heapAt_run h.2.2.2 P env⟩
  let ps := pins (k := K.k) (h := K.h) K.W z A B
  have hT := TW5.call (k := 11) (pins_prog K.W z (K.k ^ K.h) A B aA aB) gateArgs1 rfl
    (by simp [gateArgs1, Atom.WS]) pre (by
      rintro xs m - ⟨rfl, h1, h2, -⟩
      exact ⟨by simp [gateArgs1, argVals, Atom.ev], h1, h2⟩)
  have hT' : IsTwin (pinsP.call 8 11 gateArgs1) 11 pre (fun _ _ => encL ps)
      (fun _ => 72 * ((K.k ^ K.h + 1) ^ 2 * (K.W + 1))) (fun _ => max 72 0) :=
    hT.mono (fun _ _ _ h => h) (fun _ _ _ _ => by simp only [ps]; rw [pins_eq]) (fun _ => le_rfl)
      (fun _ => by simp [gateArgs1, TW5.argsLmax, Atom.lmax])
  have hb0 := twin_exists (fun aP => hL base (K.p + K.gs.length) ps K.gs aP aG hR) 0
  have hb := TW5.call (k := 14) hb0 gateArgs2 rfl (by simp [gateArgs2, Atom.WS])
    (matPre 11 pre (fun _ => encL ps)) (by
      rintro ys m - ⟨xs, ad, -, rfl, ⟨rfl, -, -, hG⟩, hP⟩
      refine ⟨ad, ?_, hP, hG⟩
      simp [gateArgs2, argVals, Atom.ev, encL])
  have hb' : IsTwin (TL.call 5 14 gateArgs2) (11 + 3) (matPre 11 pre (fun _ => encL ps))
      (fun ys _ => (fun _ => encGtL (gate K base z A B)) (ys.take 11))
      (fun ys => (fun _ => CL * (ps.length + K.gs.length + 1)) (ys.take 11))
      (fun ys => (fun _ => max ((base + (K.p + K.gs.length)).size + CL) 0) (ys.take 11)) :=
    hb.mono (fun _ _ _ h => h) (fun _ _ _ _ => rfl) (fun _ => le_rfl)
      (fun _ => by simp [gateArgs2, TW5.argsLmax, Atom.lmax])
  exact (matS hS hT' hb').mono (fun _ _ _ h => h) (fun _ _ _ _ => rfl) (fun _ => le_rfl) (fun _ => le_rfl)

theorem gate_twin' : ∃ (T : LProg) (C : ℕ), ∀ (K : Kernel) (a b c base z : ℕ) (A : Port a b) (B : Port b c)
    (aA aB aG : ℕ), (∀ g ∈ K.gs, g.Reads (K.p + K.gs.length)) →
    IsTwin T 11 (fun xs m => xs = [(base : ℤ), (z : ℤ), (K.W : ℤ), ((K.k ^ K.h : ℕ) : ℤ), (a : ℤ), (b : ℤ),
          (c : ℤ), (aA : ℤ), (aB : ℤ), (aG : ℤ), (K.gs.length : ℤ)] ∧
        HeapAt m aA (encPort K.W A) ∧ HeapAt m aB (encPort K.W B) ∧ HeapAt m aG (encGtL K.gs))
      (fun _ _ => encGtL (gate K base z A B))
      (fun _ => C * ((K.k ^ K.h + 1) ^ 2 * (K.W + 1) + K.gs.length))
      (fun _ => (base + K.cost).size + C) := by
  obtain ⟨TL, CL, hL⟩ := link_twin
  refine ⟨gateP TL, 3 * CL + 600, fun K a b c base z A B aA aB aG hR =>
    (gate_core TL CL hL K a b c base z A B aA aB aG hR).mono (fun _ _ _ h => h) (fun _ _ _ _ => rfl)
      (fun _ => ?_) (fun _ => ?_)⟩
  · have hpl : (pins (k := K.k) (h := K.h) K.W z A B).length = 2 * (K.k ^ K.h * K.k ^ K.h) * K.W := by
      simp [pins, BilinearEmit.cells]
    rw [hpl]
    set X := (K.k ^ K.h + 1) ^ 2 * (K.W + 1)
    have hX : 1 ≤ X := Nat.one_le_iff_ne_zero.2 (by positivity)
    have hp : 2 * (K.k ^ K.h * K.k ^ K.h) * K.W ≤ 2 * X := by
      have e1 : K.k ^ K.h * K.k ^ K.h ≤ (K.k ^ K.h + 1) ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
      have e2 : K.k ^ K.h * K.k ^ K.h * K.W ≤ (K.k ^ K.h + 1) ^ 2 * (K.W + 1) :=
        Nat.mul_le_mul e1 (by omega)
      simp only [X]; rw [Nat.mul_assoc]; omega
    have h1 : CL * (2 * (K.k ^ K.h * K.k ^ K.h) * K.W + K.gs.length + 1) ≤ 3 * CL * (X + K.gs.length) := by
      have : 2 * (K.k ^ K.h * K.k ^ K.h) * K.W + K.gs.length + 1 ≤ 3 * (X + K.gs.length) := by omega
      calc _ ≤ CL * (3 * (X + K.gs.length)) := Nat.mul_le_mul_left _ this
        _ = _ := by ring
    have h2 : 8 * (72 * X) + 10 ≤ 600 * (X + K.gs.length) := by omega
    calc _ ≤ 3 * CL * (X + K.gs.length) + 600 * (X + K.gs.length) := by omega
      _ = _ := by ring
  · have : base + (K.p + K.gs.length) ≤ base + K.cost := by simp only [Kernel.cost]; omega
    have h3 := Nat.size_le_size this
    simp only [max_def]
    split_ifs <;> omega

end ScreenTwin

end RandomSubcubic

end LinearQuerySynthesis

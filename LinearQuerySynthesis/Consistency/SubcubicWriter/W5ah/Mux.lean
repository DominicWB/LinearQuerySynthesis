import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ah.MuxCand

set_option autoImplicit false

/-!
 # The selector gates (`mux_twin`)

`WiredChoice.gates t m ls = prefixG ++ SelectArray.gates (plan t m ls)`: write the two constant gates,
copy the candidate rows (`candP`) and the fallback word (`w` copies of `t`) to the heap, then call
`select_twin` at base `t + 2`.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace ScreenTwin

open IBC IBC.LP SLC TwinRC Exec ComplexWireChain GateTwin HornerTwin

/-- The fallback word (depth 10, `w` at level 9): `w` copies of `t`. -/
def fbP : LProg := .loop (.var 9) (.out (.var 0))

/-- Arguments of the select call (depth 14): `t + 2, w, aF, aC, n`. -/
def muxArgs : List Atom := [.var 13, .var 9, .var 12, .var 7, .var 4]

/-- The constant gates `const 0`, `const 1`. -/
def preAt : List Atom := [.lit 0, .lit 0, .lit 0, .lit 0, .lit 1, .lit 0]

def muxP (TS : LProg) : LProg :=
  .seq (outsP preAt)
    (matP 5 (shiftP candP 5 1) (.bind .add (.var 1) (.var 2) (.bind .add (.var 8) (.lit 1)
      (matP 10 (shiftP fbP 10 1) (.bind .add (.var 0) (.lit 2) (TS.call 5 14 muxArgs))))))

theorem gates_enc (t m : ℕ) {K : ℕ} (ls : List (WiredChoice.Lane K)) :
    encGtL (WiredChoice.gates t m ls) = [0, 0, 0, 0, 1, 0] ++
      encGtL (SelectArray.gates (SelectArray.select (t + 2) (List.replicate (K + m + 1) t)
        (ls.map (WiredChoice.row t)))) := by
  simp only [WiredChoice.gates, WiredChoice.plan, WiredChoice.width, encGtL, List.flatMap_append]
  rw [show 1 + K + m = K + m + 1 by omega]
  rfl

/--  The statement of `select_twin` for one program and constant. -/
def SelTwin (TS : LProg) (CS : ℕ) : Prop :=
  ∀ (base w : ℕ) (fb : List ℕ) (cs : List SelectArray.Candidate) (aF aC : ℕ), fb.length = w →
    (∀ c ∈ cs, c.bits.length = w) →
    IsTwin TS 5 (fun xs m => xs = [(base : ℤ), (w : ℤ), (aF : ℤ), (aC : ℤ), (cs.length : ℤ)] ∧
        HeapAt m aF (encL fb) ∧ HeapAt m aC (cs.flatMap encCand))
      (fun _ _ => encGtL (SelectArray.gates (SelectArray.select base fb cs)))
      (fun _ => CS * (cs.length * (w + 1) + w + 1)) (fun _ => (base + 3 * w * cs.length).size + CS)

/-- The work of `muxP`. -/
def muxW (CS K m n : ℕ) : ℕ :=
  2 * 6 + (8 * candW K m n + (1 + (1 + (8 * (2 + (K + m + 1) * (2 + 2)) +
    (1 + CS * (n * (K + m + 1 + 1) + (K + m + 1) + 1)) + 10))) + 10)

theorem mux_core (TS : LProg) (CS : ℕ) (hS : SelTwin TS CS) (K t m : ℕ) (ls : List (WiredChoice.Lane K))
    (aL : ℕ) (hp : ∀ l ∈ ls, l.payload.length = m) :
    IsTwin (muxP TS) 5 (PE [(t : ℤ), (K : ℤ), (m : ℤ), (aL : ℤ), (ls.length : ℤ)] (QL aL ls))
      (fun _ _ => encGtL (WiredChoice.gates t m ls)) (fun _ => muxW CS K m ls.length)
      (fun _ => muxB t K m ls.length + CS) := by
  set n := ls.length with hn
  set cs := ls.map (WiredChoice.row t) with hcs
  set Bm := muxB t K m n + CS with hBm
  set vC := cs.flatMap encCand with hvC
  set vF := encL (List.replicate (K + m + 1) t) with hvF
  have hcsl : cs.length = n := by simp [cs, n]
  have hbits : ∀ c ∈ cs, c.bits.length = K + m + 1 := by
    intro c hc
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hc
    simp [WiredChoice.row, hp l hl]
  have hfb : (List.replicate (K + m + 1) t).length = K + m + 1 := by simp
  have hBig : ∀ v, v ≤ t + 3 * (K + m + 1) * (n + 1) + 4 → v < 2 ^ Bm := fun v hv =>
    lt_of_lt_of_le (muxB_big hv) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hw3 : K + m + 1 ≤ 3 * (K + m + 1) * (n + 1) := by nlinarith
  have hm3 : 3 ≤ muxB t K m n := by unfold muxB; omega
  have hQ0 : MS (QL aL ls) := MS_heapAt
  have hQ1 : ∀ aC, MS (fun mem => QL aL ls mem ∧ HeapAt mem aC vC) := fun _ => MS_and hQ0 MS_heapAt
  -- the select call (depth 14)
  have hcall : ∀ aC aF : ℕ, IsTwin (TS.call 5 14 muxArgs) 14
      (PE ([(t : ℤ), (K : ℤ), (m : ℤ), (aL : ℤ), (n : ℤ)] ++ [(vC.length : ℤ), ((aC + vC.length : ℕ) : ℤ),
        (aC : ℤ)] ++ [((K + m : ℕ) : ℤ)] ++ [((K + m + 1 : ℕ) : ℤ)] ++ [(vF.length : ℤ),
        ((aF + vF.length : ℕ) : ℤ), (aF : ℤ)] ++ [((t + 2 : ℕ) : ℤ)])
        (fun mem => (QL aL ls mem ∧ HeapAt mem aC vC) ∧ HeapAt mem aF vF))
      (fun _ _ => encGtL (SelectArray.gates (SelectArray.select (t + 2) (List.replicate (K + m + 1) t) cs)))
      (fun _ => CS * (n * (K + m + 1 + 1) + (K + m + 1) + 1)) (fun _ => Bm) := by
    intro aC aF
    have h := hS (t + 2) (K + m + 1) (List.replicate (K + m + 1) t) cs aF aC hfb hbits
    have hT := TW5.call (k := 14) h muxArgs rfl (by simp [muxArgs, Atom.WS])
      (PE ([(t : ℤ), (K : ℤ), (m : ℤ), (aL : ℤ), (n : ℤ)] ++ [(vC.length : ℤ), ((aC + vC.length : ℕ) : ℤ),
        (aC : ℤ)] ++ [((K + m : ℕ) : ℤ)] ++ [((K + m + 1 : ℕ) : ℤ)] ++ [(vF.length : ℤ),
        ((aF + vF.length : ℕ) : ℤ), (aF : ℤ)] ++ [((t + 2 : ℕ) : ℤ)])
        (fun mem => (QL aL ls mem ∧ HeapAt mem aC vC) ∧ HeapAt mem aF vF))
      (by
        rintro xs mem - ⟨rfl, hq⟩
        exact ⟨by simp [muxArgs, argVals, Atom.ev, hcsl], hq.2, hq.1.2⟩)
    refine hT.mono (fun _ _ _ h => h) (fun _ _ _ _ => rfl) (fun _ => by rw [hcsl]) (fun _ => ?_)
    have h1 : t + 2 + 3 * (K + m + 1) * n ≤ t + 3 * (K + m + 1) * (n + 1) := by nlinarith
    have h2 := Nat.size_le_size h1
    simp only [hcsl, muxArgs, TW5.argsLmax, Atom.lmax, List.map_cons, List.map_nil, List.foldr_cons,
      List.foldr_nil, max_self, hBm, muxB]
    omega
  -- after the copy of the fallback word (depth 13)
  have hb2 : ∀ aC aF : ℕ, IsTwin (.bind .add (.var 0) (.lit 2) (TS.call 5 14 muxArgs)) 13
      (PE ([(t : ℤ), (K : ℤ), (m : ℤ), (aL : ℤ), (n : ℤ)] ++ [(vC.length : ℤ), ((aC + vC.length : ℕ) : ℤ),
        (aC : ℤ)] ++ [((K + m : ℕ) : ℤ)] ++ [((K + m + 1 : ℕ) : ℤ)] ++ [(vF.length : ℤ),
        ((aF + vF.length : ℕ) : ℤ), (aF : ℤ)])
        (fun mem => (QL aL ls mem ∧ HeapAt mem aC vC) ∧ HeapAt mem aF vF))
      (fun _ _ => encGtL (SelectArray.gates (SelectArray.select (t + 2) (List.replicate (K + m + 1) t) cs)))
      (fun _ => 1 + CS * (n * (K + m + 1 + 1) + (K + m + 1) + 1)) (fun _ => Bm) := fun aC aF =>
    bindE (by simp) (by simp [Atom.WS]) (by simp [Atom.WS]) (v := t + 2)
      (by show (t : ℤ) + 2 = _; push_cast; ring) (hcall aC aF) (Or.inl (hBig _ (by omega)))
  -- the fallback word (depth 10)
  have hfbT : ∀ aC : ℕ, IsTwin fbP 10
      (PE ([(t : ℤ), (K : ℤ), (m : ℤ), (aL : ℤ), (n : ℤ)] ++ [(vC.length : ℤ), ((aC + vC.length : ℕ) : ℤ),
        (aC : ℤ)] ++ [((K + m : ℕ) : ℤ)] ++ [((K + m + 1 : ℕ) : ℤ)])
        (fun mem => QL aL ls mem ∧ HeapAt mem aC vC))
      (fun _ _ => vF) (fun _ => 2 + (K + m + 1) * (2 + 2)) (fun _ => Bm) := by
    intro aC
    have := loopE (k := 10) (L := [(t : ℤ), (K : ℤ), (m : ℤ), (aL : ℤ), (n : ℤ)] ++ [(vC.length : ℤ),
      ((aC + vC.length : ℕ) : ℤ), (aC : ℤ)] ++ [((K + m : ℕ) : ℤ)] ++ [((K + m + 1 : ℕ) : ℤ)])
      (hQ1 aC) (.var 9) (by simp [Atom.WS]) (by simp) (K + m + 1)
      (by simp only [Atom.ev, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero,
        Int.toNat_natCast]) (f := fun _ => [(t : ℤ)]) (Wu := 2) (Bu := 0) (by simp [LProg.WS, Atom.WS])
      (fun i _ => (out_E (by simp) 0 (by omega)).mono (fun _ _ _ h => h) (fun _ _ _ _ => rfl)
        (fun _ => le_rfl) (fun _ => le_rfl))
    refine this.mono (fun _ _ _ h => h) (fun _ _ _ _ => ?_) (fun _ => le_rfl) (fun _ => Nat.zero_le _)
    rw [range_flatMap_const]; simp [vF, encL, List.map_replicate]
  -- after the copy of the candidate rows (depth 8)
  have hb1 : ∀ aC : ℕ, IsTwin (.bind .add (.var 1) (.var 2) (.bind .add (.var 8) (.lit 1)
      (matP 10 (shiftP fbP 10 1) (.bind .add (.var 0) (.lit 2) (TS.call 5 14 muxArgs))))) 8
      (PE ([(t : ℤ), (K : ℤ), (m : ℤ), (aL : ℤ), (n : ℤ)] ++ [(vC.length : ℤ), ((aC + vC.length : ℕ) : ℤ),
        (aC : ℤ)]) (fun mem => QL aL ls mem ∧ HeapAt mem aC vC))
      (fun _ _ => encGtL (SelectArray.gates (SelectArray.select (t + 2) (List.replicate (K + m + 1) t) cs)))
      (fun _ => 1 + (1 + (8 * (2 + (K + m + 1) * (2 + 2)) + (1 + CS * (n * (K + m + 1 + 1) + (K + m + 1) + 1)) +
        10))) (fun _ => Bm) := by
    intro aC
    have hm := matE (k := 10) (hQ1 aC) (by simp) (hfbT aC) (fun aF => hb2 aC aF)
    have hm' := hm.mono (fun _ _ _ h => h) (fun _ _ _ _ => rfl) (fun _ => le_rfl) (fun _ => (max_self Bm).le)
    exact bindE (by simp) (by simp [Atom.WS]) (by simp [Atom.WS]) (v := K + m)
      (by show (K : ℤ) + (m : ℤ) = _; push_cast; ring)
      (bindE (by simp) (by simp [Atom.WS]) (by simp [Atom.WS]) (v := K + m + 1)
        (by show ((K + m : ℕ) : ℤ) + 1 = _; push_cast; ring) hm' (Or.inl (hBig _ (by omega))))
      (Or.inl (hBig _ (by omega)))
  -- the candidate rows, then the rest (depth 5)
  have hc : IsTwin candP 5 (PE [(t : ℤ), (K : ℤ), (m : ℤ), (aL : ℤ), (n : ℤ)] (QL aL ls)) (fun _ _ => vC)
      (fun _ => candW K m n) (fun _ => Bm) :=
    (cand_twin t K m aL ls hp).mono (fun _ _ _ h => h) (fun _ _ _ _ => rfl) (fun _ => le_rfl)
      (fun _ => Nat.le_add_right _ _)
  have hm := matE (k := 5) hQ0 (by simp) hc hb1
  have hm' := hm.mono (fun _ _ _ h => h) (fun _ _ _ _ => rfl) (fun _ => le_rfl) (fun _ => (max_self Bm).le)
  have hO : IsTwin (outsP preAt) 5 (PE [(t : ℤ), (K : ℤ), (m : ℤ), (aL : ℤ), (n : ℤ)] (QL aL ls))
      (fun _ _ => [0, 0, 0, 0, 1, 0]) (fun _ => 2 * 6) (fun _ => Bm) :=
    (isTwin_outs (B := fun _ => Bm) preAt (by simp [preAt, Atom.WS]) (fun _ Z hZ a ha => by
      have hZ' : Bm ≤ Z := hZ
      have hZ1 : Z ≠ 0 := by omega
      have h3 : 1 < 2 ^ Z := Nat.one_lt_two_pow hZ1
      simp only [preAt, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [Atom.Lit, Int.natAbs_zero, Int.natAbs_one] <;> omega)).mono
      (fun _ _ _ _ => trivial) (fun _ _ _ _ => rfl) (fun _ => le_rfl) (fun _ => le_rfl)
  refine (seqE hQ0 hO hm').mono (fun _ _ _ h => h) (fun _ _ _ _ => (gates_enc t m ls).symm)
    (fun _ => le_rfl) (fun _ => (max_self Bm).le)

theorem muxW_le (CS K m n : ℕ) : muxW CS K m n ≤ (2 * CS + 300) * (n + 1) * (K + m + 1) := by
  simp only [muxW, candW, cWu]
  nlinarith [Nat.zero_le (n * K), Nat.zero_le (n * m), Nat.zero_le (CS * n), Nat.zero_le (CS * K),
    Nat.zero_le (CS * m), Nat.zero_le (CS * n * K), Nat.zero_le (CS * n * m)]

theorem mux_twin' : ∃ (T : LProg) (C : ℕ), ∀ (K t m : ℕ) (ls : List (WiredChoice.Lane K)) (aL : ℕ),
    (∀ l ∈ ls, l.payload.length = m) →
    IsTwin T 5 (fun xs mem => xs = [(t : ℤ), (K : ℤ), (m : ℤ), (aL : ℤ), (ls.length : ℤ)] ∧
        HeapAt mem aL (encL (ls.flatMap encLane)))
      (fun _ _ => encGtL (WiredChoice.gates t m ls))
      (fun _ => C * (ls.length + 1) * (K + m + 1))
      (fun _ => (t + 3 * (K + m + 1) * (ls.length + 1)).size + C) := by
  obtain ⟨TS, CS, hS⟩ := select_twin
  refine ⟨muxP TS, 2 * CS + 300, fun K t m ls aL hp => (mux_core TS CS hS K t m ls aL hp).mono
    (fun _ _ _ h => h) (fun _ _ _ _ => rfl) (fun _ => muxW_le CS K m ls.length) (fun _ => ?_)⟩
  simp only [muxB]; omega

end ScreenTwin

end RandomSubcubic

end LinearQuerySynthesis

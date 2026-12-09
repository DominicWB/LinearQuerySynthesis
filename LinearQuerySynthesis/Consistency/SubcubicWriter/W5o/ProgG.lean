import LinearQuerySynthesis.Consistency.SubcubicWriter.W5o.ProgF

set_option autoImplicit false

/-!
`outT r` over `[r, A₀, cnt, cb]`: the `r` terms `c_t · (A₀ + t cnt)` of an output line (`c_t` read at
`cb + t`), then `[1, 0, 0, 0] ++ addsEnc r 3 ++ endEnc`.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace KernelTwin

open IBC IBC.LP Bilinear BilinearEmit

/-- The closing of an output line. -/
def outTail (r : ℕ) : List ℤ := [1, 0, 0, 0] ++ addsEnc r 3 ++ endEnc

/-- One term of an output line at `[r, A₀, cnt, cb, t]`. -/
def outB : LProg :=
  chain [(.add, .var 3, .var 4), (.mul, .var 4, .var 2), (.add, .var 1, .var 6)] <|
  .hget (.var 5) <|
  outsP [.lit 1, .var 8, .lit 0, .lit 0, .lit 4, .lit (-1), .var 7, .lit 0]

/-- **An output line**, its coefficients at `cb`. -/
def outT (r : ℕ) : LProg := .seq (.loop (.var 0) outB) (litT (outTail r))

theorem outB_run (vals : List ℤ) (A0 cnt aC cbo t : ℕ) (m : Mem) (hT : HeapAt m aC vals) (ht : cbo + t < vals.length)
    (rv : ℤ) :
    (outB.run [rv, (A0 : ℤ), (cnt : ℤ), ((aC + cbo : ℕ) : ℤ), (t : ℤ)] m).buf =
      m.buf ++ termEnc (vals.getD (cbo + t) 0) (A0 + t * cnt) := by
  have hrd := hT.2 (cbo + t) ht
  have hA : (((aC + cbo : ℕ) : ℤ) + (t : ℤ)).toNat = aC + (cbo + t) := by omega
  simp only [outB, chain, LProg.run, Atom.ev, outsP_run, List.getD_cons_succ, List.getD_cons_zero,
    app_mul', app_add', List.map_cons, List.map_nil, List.cons_append, List.nil_append, hA, hrd]
  simp [termEnc]

set_option maxHeartbeats 1000000 in
theorem outB_fits (vals : List ℤ) (A0 cnt aC cbo t X0 : ℕ) (m : Mem) (Z : ℕ) (hT : HeapAt m aC vals)
    (ht : cbo + t < vals.length) (hX : A0 + t * cnt ≤ X0) (hXZ : X0 < 2 ^ Z) (hHZ : m.heap.length < 2 ^ Z)
    (hBZ : m.buf.length + 8 < 2 ^ Z) (rv : ℤ) :
    outB.Fits Z [rv, (A0 : ℤ), (cnt : ℤ), ((aC + cbo : ℕ) : ℤ), (t : ℤ)] m := by
  have hTl := hT.1
  simp only [outB, chain, LProg.Fits, Atom.ev, List.getD_cons_succ, List.getD_cons_zero,
    app_mul', app_add', List.cons_append, List.nil_append]
  have e1 : (((aC + cbo : ℕ) : ℤ) + (t : ℤ)) = ((aC + cbo + t : ℕ) : ℤ) := by push_cast; ring
  have e2 : (t : ℤ) * (cnt : ℤ) = ((t * cnt : ℕ) : ℤ) := by push_cast; ring
  have e3 : (A0 : ℤ) + ((t * cnt : ℕ) : ℤ) = ((A0 + t * cnt : ℕ) : ℤ) := by push_cast; ring
  rw [e1, e2, e3]
  simp only [Int.natAbs_natCast, Int.toNat_natCast]
  exact ⟨by omega, by omega, by omega, by omega, outsP_fits _ _ _ (by simp; omega)⟩

theorem outTail_abs (r : ℕ) : ∀ v ∈ outTail r, v.natAbs ≤ litMax r := by
  intro v hv
  simp only [outTail, endEnc, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with ((rfl | rfl | rfl | rfl) | hv) | (rfl | rfl | rfl | rfl)
  · simp [litMax]
  · simp
  · simp
  · simp
  · have := addsEnc_abs r 3 v hv; have := Nat.le_mul_self r; unfold litMax; omega
  · simp [litMax]
  · simp [litMax]
  · simp
  · simp

/-- The fit width of an output line. -/
def outTB (X0 r : ℕ) : ℕ := X0.size + litMax r

/-- **An output line.** -/
theorem outT_twin (vals : List ℤ) (r A0 cnt aC cbo X0 : ℕ) (hc : cbo + r ≤ vals.length)
    (hX : A0 + r * cnt ≤ X0) :
    IsTwin (outT r) 4 (fun xs m => xs = [(r : ℤ), (A0 : ℤ), (cnt : ℤ), ((aC + cbo : ℕ) : ℤ)] ∧ HeapAt m aC vals)
      (fun _ _ => dotEnc r (fun t => vals.getD (cbo + t) 0) (fun t => A0 + t * cnt) ++ endEnc)
      (fun _ => 2 + r * (24 + 2) + 2 * (outTail r).length) (fun _ => outTB X0 r) := by
  have hBZ : ∀ Z, outTB X0 r ≤ Z → X0 < 2 ^ Z := fun Z hZ =>
    lt_of_lt_of_le (Nat.lt_size_self _) (Nat.pow_le_pow_right (by norm_num) (by unfold outTB at hZ; omega))
  let f : ℕ → List ℤ := fun t => termEnc (vals.getD (cbo + t) 0) (A0 + t * cnt)
  have hb : IsTwin outB (4 + 1)
      (fun ys m => ∃ (xs : List ℤ) (i : ℕ), ys = xs ++ [(i : ℤ)] ∧ xs.length = 4 ∧ i < r ∧
        (xs = [(r : ℤ), (A0 : ℤ), (cnt : ℤ), ((aC + cbo : ℕ) : ℤ)] ∧ HeapAt m aC vals))
      (fun ys _ => f (ys.getD 4 0).toNat) (fun _ => 24) (fun _ => outTB X0 r) := by
    refine TW5.ofFits (by simp [outB, chain, LProg.WS, Atom.WS, outsP]) ?_ ?_ ?_ ?_
    · rintro ys m - ⟨xs, i, rfl, -, hi, rfl, hT⟩
      rw [List.cons_append, List.cons_append, List.cons_append, List.cons_append, List.nil_append,
        outB_run vals A0 cnt aC cbo i m hT (by omega)]
      simp [f]
    · rintro ys m - -
      simp [outB, chain, LProg.work, outsP_work]
    · rintro Z ys m - ⟨xs, i, rfl, -, hi, rfl, hT⟩ hB _ hM h1 _
      rw [List.cons_append, List.cons_append, List.cons_append, List.cons_append, List.nil_append]
      have : i * cnt ≤ r * cnt := Nat.mul_le_mul_right _ hi.le
      exact outB_fits vals A0 cnt aC cbo i X0 m Z hT (by omega) (by omega) (hBZ Z hB) hM.2.2.2 (by omega) _
    · intro _
      simp [outB, chain, LProg.lmax, Atom.lmax, outsP, outTB, litMax]
      omega
  have hl := loopG (k := 4)
    (pre := fun xs m => xs = [(r : ℤ), (A0 : ℤ), (cnt : ℤ), ((aC + cbo : ℕ) : ℤ)] ∧ HeapAt m aC vals)
    (fun _ _ P' env ⟨h1, h2⟩ => ⟨h1, TW5.heapAt_run h2 P' env⟩) r (.var 0) (by simp [Atom.WS]) rfl
    (by rintro xs m - ⟨rfl, -⟩; simp [Atom.ev]) f 24 (outTB X0 r) hb
  have ht := litT_twin (k := 4) (pre := fun xs m => xs = [(r : ℤ), (A0 : ℤ), (cnt : ℤ), ((aC + cbo : ℕ) : ℤ)] ∧
      HeapAt m aC vals) (B := fun _ => outTB X0 r)
    (outTail r) (fun _ v hv => (outTail_abs r v hv).trans (by unfold outTB; omega))
  have hs := TW5.seqS (fun _ _ P' env ⟨h1, h2⟩ => ⟨h1, TW5.heapAt_run h2 P' env⟩) hl ht
  exact hs.mono (fun _ _ _ hp => hp) (fun _ _ _ _ => by simp [f, dotEnc, outTail, endEnc])
    (fun _ => by simp) (fun _ => by simp)

end KernelTwin

end RandomSubcubic

end LinearQuerySynthesis

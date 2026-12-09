import LinearQuerySynthesis.Consistency.SubcubicWriter.W5as.B1Facts
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ae.Kit

set_option autoImplicit false

/-!
# The common context of the twins

At level 33 (`planArgs`, heap `PlanHeap`): the numbers `e`, `w`, `P.n`, `D`, `w'`, the bases of the
three compiled programs (by `count`), and the heap tables (the seed's input table, the three encoded
let-programs, the result words of the seed program, the seed-port registers and table, the floors'
input table); then a continuation at level 108 (`ctx_twin`). Pattern: `AsmPre.lean`.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace PlanTwin

namespace B1

open IBC IBC.LP IBC.LP.W5aeK IBC.LP.TW5 SLC TwinRC HornerTwin GateTwin RecordColumn RecordColumn.Arrays
  ColumnWords ComplexFeedbackInput

/-! ## The values -/

section Vals

variable {P : RecordColumn.Shape} {d : ℕ} (G : Plan P d)

/-- The seed program, encoded. -/
def encS : List ℤ := TwinLX.encLEs ((Seed.prog P G.w G.e).map Refined.LX.LE.e)
/-- The row-cache program, encoded. -/
def encC : List ℤ := TwinLX.encLEs ((P.code G.L).map Refined.LX.LE.e)
/-- The prefix-floor program. -/
def esF : List WExp := RecordColumnPrefix.es (RecordColumnMass.degree G.L P.k) (RecordColumnMass.dim G.L P.k) G.Q P.b
/-- The prefix-floor program, encoded. -/
def encE : List ℤ := TwinLX.encLEs ((esF G).map Refined.LX.LE.e)
/-- The seed's input table. -/
def inTab : List ℤ := encL (srcTab (P.n + 1) G.inPins G.zp G.op)
/-- The seed program compiled at `G.base`. -/
def prepG := SLC.comp G.w G.zp G.op G.base G.inPins (P.n + 1) (letsProg (P.n + 1) (Seed.prog P G.w G.e))
/-- The first free wire after the seed program. -/
def base1 : ℕ := G.base + (prepG G).1.length
/-- The let-variables of the seed program's results. -/
def us1 (P : RecordColumn.Shape) : List ℕ := (List.range P.n).map fun i => P.n + 1 + 1 * i
/-- The seed program's result words, then the constant wires (the row-cache program's input table). -/
def prefTab : List ℤ :=
  encL ((us1 P).flatMap fun u => (prepG G).2 (letsReg (P.n + 1) (Seed.prog P G.w G.e) u)) ++ [(G.zp : ℤ), (G.op : ℤ)]
/-- The row-cache program compiled at `base1`. -/
def planG := SLC.comp G.w G.zp G.op (base1 G) (Seed.pref P G.w G.e G.base G.zp G.op G.inPins) P.n
  (letsProg P.n (P.code G.L))
/-- The floors' input table. -/
def mIn : List ℤ := encL (srcTab (2 * G.D) (RecordColumnMass.inputs G.L P.k G.Q G.w G.zp G.r) G.zp G.op)
/-- The prefix-floor program compiled at `G.base + G.seed.length`. -/
def massC := SLC.comp G.w' G.zp G.op (G.base + G.seed.length) (RecordColumnMass.inputs G.L P.k G.Q G.w G.zp G.r)
  (2 * G.D) (letsProg (2 * G.D) (esF G))

/-- The middle part of the `w` formula. -/
def mB : ℕ := G.n + G.e + G.va + G.vz + 1 + G.n + G.e + 1

end Vals

/-! ## The program -/

/-- Copy a twin's output (called at level `d`) to the heap, then `body`. -/
def mt (T : LProg) (d : ℕ) (body : LProg) : LProg := matP d (shiftP T d 1) body

/-- Stage A1 (levels 33-47). -/
def stA1 (body : LProg) : LProg :=
  .bind .monus (av 10) (av 3) (.bind .add (av 3) (av 33) (.bind .monus (av 9) (av 34) (.bind .add (av 34) (av 35) (.bind .add (av 5) (av 36) (.bind .add (av 37) (av 11) (.bind .add (av 38) (av 12) (.bind .add (av 39) (al 1) (.bind .add (av 40) (av 5) (.bind .add (av 41) (av 36) (.bind .add (av 42) (al 1) (.bind .mul (al 17) (av 43) (.bind .add (av 5) (av 44) (.bind .add (av 45) (al 2) (.bind .mul (av 6) (av 46) (body)))))))))))))))

/-- Stage A2 (levels 48-61). -/
def stA2 (body : LProg) : LProg :=
  .bind .add (av 44) (av 47) (.bind .add (av 48) (al 3) (.bind .add (av 0) (av 1) (.bind .add (av 50) (av 50) (.bind .mul (av 0) (av 51) (.bind .add (av 0) (av 0) (.bind .add (av 53) (av 52) (.bind .add (av 54) (al 1) (.bind .add (av 6) (al 1) (.bind .mul (av 56) (av 1) (.bind .mul (al 2) (av 57) (.bind .add (av 58) (av 57) (.bind .add (av 59) (al 1) (.bind .add (av 57) (al 1) (body))))))))))))))

/-- Stage B (levels 62-74): the bit sizes and `w'`. -/
def stB (sz body : LProg) : LProg :=
  mt (sz.call 2 62 [av 57, av 57]) 62 (.hget (av 64) (mt (sz.call 2 66 [av 6, av 6]) 66 (.hget (av 68) (
  .bind .add (av 65) (av 8) (.bind .add (av 70) (av 69) (.bind .add (av 49) (av 49) (
  .bind .add (av 71) (av 72) (.bind .add (av 73) (al 8) body))))))))

/-- Stage C (levels 75-83): the seed's input table, the seed program, `base1`. -/
def stC (si es cl body : LProg) : LProg :=
  mt (si.call 18 75 [av 0, av 1, av 4, av 9, av 10, av 36, av 49, av 18, av 19, av 20, av 21, av 22, av 23,
    av 24, av 25, av 30, av 31, av 32]) 75 (
  mt (es.call 4 78 [av 0, av 1, av 49, av 36]) 78 (
  .count (cl.call 8 82 [av 49, av 55, av 17, av 18, av 19, av 80, av 78, av 77]) (
  .bind .div (av 81) (al 3) (.bind .add (av 17) (av 82) body))))

/-- Stage D (levels 84-95): the result words of the seed program, the row-cache program, `base2`. -/
def stD (cl co af ec body : LProg) : LProg :=
  mt (af.call 3 84 [av 55, al 1, av 54]) 84 (
  mt (.seq (co.call 10 87 [av 49, av 55, av 17, av 18, av 19, av 80, av 78, av 77, av 86, av 54])
    (outsP [av 18, av 19])) 87 (
  mt (ec.call 5 90 [av 0, av 1, av 2, av 3, av 6]) 90 (
  .count (cl.call 8 94 [av 49, av 54, av 83, av 18, av 19, av 92, av 90, av 89]) (
  .bind .div (av 93) (al 3) (.bind .add (av 83) (av 94) body)))))

/-- Stage E (levels 96-107): the seed-port registers and table, the floors' input table and program. -/
def stE (co ur me ee body : LProg) : LProg :=
  mt (ur.call 4 96 [av 0, av 1, av 6, av 54]) 96 (
  mt (co.call 10 99 [av 49, av 54, av 83, av 18, av 19, av 92, av 90, av 89, av 98, av 96]) 99 (
  mt (me.call 7 102 [av 6, av 1, av 49, av 74, av 18, av 19, av 101]) 102 (
  mt (ee.call 4 105 [av 6, av 1, av 7, av 3]) 105 body)))

/-- **The context** (level 33); the continuation `body` runs at level 108. -/
def ctxP (sz si es cl co af ec ur me ee body : LProg) : LProg :=
  stA1 (stA2 (stB sz (stC si es cl (stD cl co af ec (stE co ur me ee body)))))

/-! ## The environments -/

section Env

variable {P : RecordColumn.Shape} {d : ℕ} (G : Plan P d) (wa wz aA aZ aR aT aL aRR aDR aCR : ℕ)

/-- Levels 33-47. -/
def seg1a : List ℤ :=
  [((G.ez - P.b : ℕ) : ℤ), ((P.b + (G.ez - P.b) : ℕ) : ℤ), ((G.ea - (P.b + (G.ez - P.b)) : ℕ) : ℤ),
    (G.e : ℤ), ((G.n + G.e : ℕ) : ℤ), ((G.n + G.e + G.va : ℕ) : ℤ), ((G.n + G.e + G.va + G.vz : ℕ) : ℤ),
    ((G.n + G.e + G.va + G.vz + 1 : ℕ) : ℤ), ((G.n + G.e + G.va + G.vz + 1 + G.n : ℕ) : ℤ),
    ((G.n + G.e + G.va + G.vz + 1 + G.n + G.e : ℕ) : ℤ), (mB G : ℤ), ((17 * mB G : ℕ) : ℤ),
    ((G.n + 17 * mB G : ℕ) : ℤ), ((G.n + 17 * mB G + 2 : ℕ) : ℤ), ((G.L * (G.n + 17 * mB G + 2) : ℕ) : ℤ)]

/-- Levels 48-61. -/
def seg1b : List ℤ :=
  [((17 * mB G + G.L * (G.n + 17 * mB G + 2) : ℕ) : ℤ), (G.w : ℤ),
    ((P.s + P.k : ℕ) : ℤ), ((P.s + P.k + (P.s + P.k) : ℕ) : ℤ), ((P.s * (P.s + P.k + (P.s + P.k)) : ℕ) : ℤ),
    ((P.s + P.s : ℕ) : ℤ), (P.n : ℤ), ((P.n + 1 : ℕ) : ℤ), ((G.L + 1 : ℕ) : ℤ), (G.D : ℤ),
    ((2 * G.D : ℕ) : ℤ), ((2 * G.D + G.D : ℕ) : ℤ), ((2 * G.D + G.D + 1 : ℕ) : ℤ), ((G.D + 1 : ℕ) : ℤ)]

/-- Levels 62-74. -/
def seg2 (hD hL : ℕ) : List ℤ :=
  [(([(G.D.size : ℤ)]).length : ℤ), ((hD + ([(G.D.size : ℤ)]).length : ℕ) : ℤ), (hD : ℤ), (G.D.size : ℤ),
    (([(G.L.size : ℤ)]).length : ℤ), ((hL + ([(G.L.size : ℤ)]).length : ℕ) : ℤ), (hL : ℤ), (G.L.size : ℤ),
    ((G.D.size + G.Q.size : ℕ) : ℤ), ((G.D.size + G.Q.size + G.L.size : ℕ) : ℤ), ((G.w + G.w : ℕ) : ℤ),
    ((G.D.size + G.Q.size + G.L.size + (G.w + G.w) : ℕ) : ℤ), (G.w' : ℤ)]

/-- Levels 75-83. -/
def seg3 (hIn hES : ℕ) : List ℤ :=
  [((inTab G).length : ℤ), ((hIn + (inTab G).length : ℕ) : ℤ), (hIn : ℤ),
    ((encS G).length : ℤ), ((hES + (encS G).length : ℕ) : ℤ), (hES : ℤ),
    ((encGtL (prepG G).1).length : ℤ), (((prepG G).1.length : ℕ) : ℤ), (base1 G : ℤ)]

/-- Levels 84-95. -/
def seg4 (hU1 hP hEC : ℕ) : List ℤ :=
  [((encL (us1 P)).length : ℤ), ((hU1 + (encL (us1 P)).length : ℕ) : ℤ), (hU1 : ℤ),
    ((prefTab G).length : ℤ), ((hP + (prefTab G).length : ℕ) : ℤ), (hP : ℤ),
    ((encC G).length : ℤ), ((hEC + (encC G).length : ℕ) : ℤ), (hEC : ℤ),
    ((encGtL (planG G).1).length : ℤ), (((planG G).1.length : ℕ) : ℤ), ((G.base + G.seed.length : ℕ) : ℤ)]

/-- Levels 96-107. -/
def seg5 (hUR hRt hMI hEE : ℕ) : List ℤ :=
  [((encL (usR P G.L)).length : ℤ), ((hUR + (encL (usR P G.L)).length : ℕ) : ℤ), (hUR : ℤ),
    ((encR G).length : ℤ), ((hRt + (encR G).length : ℕ) : ℤ), (hRt : ℤ),
    ((mIn G).length : ℤ), ((hMI + (mIn G).length : ℕ) : ℤ), (hMI : ℤ),
    ((encE G).length : ℤ), ((hEE + (encE G).length : ℕ) : ℤ), (hEE : ℤ)]

def env48 : List ℤ := planArgs G wa wz aA aZ aR aT aL aRR aDR aCR ++ seg1a G
def envA : List ℤ := env48 G wa wz aA aZ aR aT aL aRR aDR aCR ++ seg1b G
def envB (hD hL : ℕ) : List ℤ := envA G wa wz aA aZ aR aT aL aRR aDR aCR ++ seg2 G hD hL
def envC (hD hL hIn hES : ℕ) : List ℤ := envB G wa wz aA aZ aR aT aL aRR aDR aCR hD hL ++ seg3 G hIn hES
def envD (hD hL hIn hES hU1 hP hEC : ℕ) : List ℤ :=
  envC G wa wz aA aZ aR aT aL aRR aDR aCR hD hL hIn hES ++ seg4 G hU1 hP hEC
/-- The environment at level 108. -/
def env108 (hD hL hIn hES hU1 hP hEC hUR hRt hMI hEE : ℕ) : List ℤ :=
  envD G wa wz aA aZ aR aT aL aRR aDR aCR hD hL hIn hES hU1 hP hEC ++ seg5 G hUR hRt hMI hEE

/-- The heap at level 108. -/
abbrev Q108 (hD hL hIn hES hU1 hP hEC hUR hRt hMI hEE : ℕ) (m : Mem) : Prop :=
  ((((((((((PlanHeap G wa wz aA aZ aR aT aL aRR aDR aCR m ∧ HeapAt m hD [(G.D.size : ℤ)]) ∧
    HeapAt m hL [(G.L.size : ℤ)]) ∧ HeapAt m hIn (inTab G)) ∧ HeapAt m hES (encS G)) ∧
    HeapAt m hU1 (encL (us1 P))) ∧ HeapAt m hP (prefTab G)) ∧ HeapAt m hEC (encC G)) ∧
    HeapAt m hUR (encL (usR P G.L))) ∧ HeapAt m hRt (encR G)) ∧ HeapAt m hMI (mIn G)) ∧
    HeapAt m hEE (encE G)

theorem stable_planHeap : StableH (PlanHeap G wa wz aA aZ aR aT aL aRR aDR aCR) := by
  unfold PlanHeap
  repeat (first | exact stableH_heapAt _ _ | exact stableH_const _ | apply stableH_and)

end Env

/-! ## Small facts -/

theorem wsv (j d : ℕ) (h : j < d) : (Atom.var j).WS d := h

theorem wsl (k : ℤ) (d : ℕ) : (Atom.lit k).WS d := trivial

theorem heap1 {m : Mem} {h : ℕ} {x : ℤ} (hH : HeapAt m h [x]) : h < m.heap.length ∧ m.heap.getD h 0 = x := by
  refine ⟨by have := hH.1; simp at this; omega, ?_⟩
  have := hH.2 0 (by simp)
  simpa using this

/-- Every atom of a list of variables and small literals fits. -/
theorem lit_small {Z : ℕ} (hZ : 1 ≤ Z) (l : List Atom) (h : ∀ a ∈ l, a.lmax ≤ 1) : ∀ a ∈ l, a.Lit Z := by
  intro a ha
  cases a with
  | var _ => trivial
  | lit k =>
    have := h _ ha
    show k.natAbs < 2 ^ Z
    have : 2 ≤ 2 ^ Z := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ Z := Nat.pow_le_pow_right (by norm_num) hZ
    simp only [Atom.lmax] at *; omega

theorem seed_len {P : RecordColumn.Shape} {d : ℕ} (G : Plan P d) :
    G.seed.length = (prepG G).1.length + (planG G).1.length := by
  unfold Plan.seed Seed.code; rw [List.length_append]; rfl

theorem mB_eq {P : RecordColumn.Shape} {d : ℕ} (G : Plan P d) :
    mB G = G.n + G.e + G.va + G.vz + 1 + G.n + G.e + 1 := rfl

/-- Unfold an environment lookup. -/
macro "ev_simp_as" : tactic => `(tactic| simp only [env108, envD, envC, envB, envA, env48, seg1a, seg1b, seg2, seg3,
  seg4, seg5, planArgs, List.append_assoc, List.cons_append, List.nil_append, List.singleton_append, Atom.ev,
  Op.app, List.getD_cons_succ, List.getD_cons_zero, argVals, List.map_cons, List.map_nil, Nat.cast_one,
  Nat.cast_ofNat])

/-- `mat_K` with the heap predicate bound before the length fact (so `apply` can infer it). -/
theorem matK {TR body : LProg} {k : ℕ} {xs₀ : List ℤ} {Q : Mem → Prop} {v u : List ℤ} {WR Wb B : ℕ}
    (xs₁ : ℕ → List ℤ) (hk : xs₀.length = k) (hQ : StableH Q)
    (hR : IsTwin TR k (fun xs m => xs = xs₀ ∧ Q m) (fun _ _ => v) (fun _ => WR) (fun _ => B))
    (hnext : ∀ h : ℕ, xs₀ ++ [(v.length : ℤ), ((h + v.length : ℕ) : ℤ), (h : ℤ)] = xs₁ h)
    (hb : ∀ h : ℕ, IsTwin body (k + 3)
      (fun ys m => ys = xs₁ h ∧ Q m ∧ HeapAt m h v) (fun _ _ => u) (fun _ => Wb) (fun _ => B)) :
    IsTwin (matP k (shiftP TR k 1) body) k (fun xs m => xs = xs₀ ∧ Q m) (fun _ _ => u)
      (fun _ => 8 * WR + Wb + 10) (fun _ => B) :=
  mat_K hk hQ xs₁ hR hnext hb

/-- `bind_K` with the two operands evaluated separately. -/
theorem bindE {body : LProg} {k : ℕ} {xs₀ xs₁ : List ℤ} {Q : Mem → Prop} {u : List ℤ}
    {Wb B : ℕ} (o : Op) {a b : Atom} (ha : a.WS k) (hb : b.WS k) (A Bv : ℤ) {x : ℤ}
    (hA : a.ev xs₀ = A) (hB : b.ev xs₀ = Bv) (hx : o.app A Bv = x)
    (hxB : ∀ Z, B ≤ Z → x.natAbs < 2 ^ Z) (hnext : xs₀ ++ [x] = xs₁)
    (hbody : IsTwin body (k + 1) (fun ys m => ys = xs₁ ∧ Q m) (fun _ _ => u) (fun _ => Wb)
      (fun _ => B)) :
    IsTwin (.bind o a b body) k (fun xs m => xs = xs₀ ∧ Q m) (fun _ _ => u) (fun _ => 1 + Wb)
      (fun _ => B) :=
  bind_K o ha hb (by rw [hA, hB, hx]) hxB hnext hbody

/-! ## Stage A -/

/-- The small numbers of the context are bounded by `V`. -/
def SmallB {P : RecordColumn.Shape} {d : ℕ} (G : Plan P d) (V : ℕ) : Prop :=
  2 * G.D + G.D + 1 + G.D.size + G.L.size + G.w' + 17 * mB G + G.L * (G.n + 17 * mB G + 2) +
      G.w + G.w + P.n + 1 + P.s * (P.s + P.k + (P.s + P.k)) + P.s + P.k + (P.s + P.k) + G.ea + G.ez + P.b +
      G.n + G.va + G.vz + G.Q.size + G.L + 1 + P.s + P.s ≤ V

set_option maxHeartbeats 2000000 in
theorem stA1_twin {P : RecordColumn.Shape} {d : ℕ} (G : Plan P d) (wa wz aA aZ aR aT aL aRR aDR aCR : ℕ)
    {body : LProg} {Bt Wb V : ℕ} {u : List ℤ} {Q : Mem → Prop} (hsmall : SmallB G V)
    (hv' : ∀ x : ℕ, x ≤ V → ∀ Z, Bt ≤ Z → ((x : ℤ)).natAbs < 2 ^ Z)
    (hbody : IsTwin body 48 (fun ys m => ys = env48 G wa wz aA aZ aR aT aL aRR aDR aCR ∧ Q m)
      (fun _ _ => u) (fun _ => Wb) (fun _ => Bt)) :
    IsTwin (stA1 body) 33 (fun xs m => xs = planArgs G wa wz aA aZ aR aT aL aRR aDR aCR ∧ Q m)
      (fun _ _ => u) (fun _ => 15 + Wb) (fun _ => Bt) := by
  unfold SmallB at hsmall
  have hmB := mB_eq G
  have he := e_eq G
  apply mono_K (hB := le_refl _)
  case h =>
    unfold stA1
    apply bind_K .monus (wsv 10 33 (by norm_num)) (wsv 3 33 (by norm_num)) (x := ((G.ez - P.b : ℕ) : ℤ))
      (hxB := hv' _ (by omega)) (hnext := rfl)
    · ev_simp_as; omega
    apply bind_K .add (wsv 3 34 (by norm_num)) (wsv 33 34 (by norm_num)) (x := ((P.b + (G.ez - P.b) : ℕ) : ℤ))
      (hxB := hv' _ (by omega)) (hnext := rfl)
    · ev_simp_as; push_cast; ring
    apply bind_K .monus (wsv 9 35 (by norm_num)) (wsv 34 35 (by norm_num)) (x := ((G.ea - (P.b + (G.ez - P.b)) : ℕ) : ℤ))
      (hxB := hv' _ (by omega)) (hnext := rfl)
    · ev_simp_as; omega
    apply bind_K .add (wsv 34 36 (by norm_num)) (wsv 35 36 (by norm_num)) (x := (G.e : ℤ))
      (hxB := hv' _ (by omega)) (hnext := rfl)
    · ev_simp_as; rw [he]; push_cast; ring
    apply bind_K .add (wsv 5 37 (by norm_num)) (wsv 36 37 (by norm_num)) (x := ((G.n + G.e : ℕ) : ℤ))
      (hxB := hv' _ (by omega)) (hnext := rfl)
    · ev_simp_as; push_cast; ring
    apply bind_K .add (wsv 37 38 (by norm_num)) (wsv 11 38 (by norm_num)) (x := ((G.n + G.e + G.va : ℕ) : ℤ))
      (hxB := hv' _ (by omega)) (hnext := rfl)
    · ev_simp_as; push_cast; ring
    apply bind_K .add (wsv 38 39 (by norm_num)) (wsv 12 39 (by norm_num)) (x := ((G.n + G.e + G.va + G.vz : ℕ) : ℤ))
      (hxB := hv' _ (by omega)) (hnext := rfl)
    · ev_simp_as; push_cast; ring
    apply bind_K .add (wsv 39 40 (by norm_num)) (wsl 1 40) (x := ((G.n + G.e + G.va + G.vz + 1 : ℕ) : ℤ))
      (hxB := hv' _ (by omega)) (hnext := rfl)
    · ev_simp_as; push_cast; ring
    apply bind_K .add (wsv 40 41 (by norm_num)) (wsv 5 41 (by norm_num)) (x := ((G.n + G.e + G.va + G.vz + 1 + G.n : ℕ) : ℤ))
      (hxB := hv' _ (by omega)) (hnext := rfl)
    · ev_simp_as; push_cast; ring
    apply bind_K .add (wsv 41 42 (by norm_num)) (wsv 36 42 (by norm_num)) (x := ((G.n + G.e + G.va + G.vz + 1 + G.n + G.e : ℕ) : ℤ))
      (hxB := hv' _ (by omega)) (hnext := rfl)
    · ev_simp_as; push_cast; ring
    apply bind_K .add (wsv 42 43 (by norm_num)) (wsl 1 43) (x := (mB G : ℤ))
      (hxB := hv' _ (by omega)) (hnext := rfl)
    · ev_simp_as; rw [hmB]; push_cast; ring
    apply bind_K .mul (wsl 17 44) (wsv 43 44 (by norm_num)) (x := ((17 * mB G : ℕ) : ℤ))
      (hxB := hv' _ (by omega)) (hnext := rfl)
    · ev_simp_as; push_cast; ring
    apply bind_K .add (wsv 5 45 (by norm_num)) (wsv 44 45 (by norm_num)) (x := ((G.n + 17 * mB G : ℕ) : ℤ))
      (hxB := hv' _ (by omega)) (hnext := rfl)
    · ev_simp_as; push_cast; ring
    apply bind_K .add (wsv 45 46 (by norm_num)) (wsl 2 46) (x := ((G.n + 17 * mB G + 2 : ℕ) : ℤ))
      (hxB := hv' _ (by omega)) (hnext := rfl)
    · ev_simp_as; push_cast; ring
    apply bind_K .mul (wsv 6 47 (by norm_num)) (wsv 46 47 (by norm_num)) (x := ((G.L * (G.n + 17 * mB G + 2) : ℕ) : ℤ))
      (hxB := hv' _ (by omega)) (hnext := rfl)
    · ev_simp_as; push_cast; ring
    exact hbody.mono (fun ys m _ h => ⟨by rw [h.1]; ev_simp_as, h.2⟩) (fun _ _ _ _ => rfl) (fun _ => le_rfl)
      (fun _ => le_rfl)
  case hW => omega

set_option maxHeartbeats 2000000 in
theorem stA2_twin {P : RecordColumn.Shape} {d : ℕ} (G : Plan P d) (wa wz aA aZ aR aT aL aRR aDR aCR : ℕ)
    {body : LProg} {Bt Wb V : ℕ} {u : List ℤ} {Q : Mem → Prop} (hsmall : SmallB G V)
    (hv' : ∀ x : ℕ, x ≤ V → ∀ Z, Bt ≤ Z → ((x : ℤ)).natAbs < 2 ^ Z)
    (hbody : IsTwin body 62 (fun ys m => ys = envA G wa wz aA aZ aR aT aL aRR aDR aCR ∧ Q m)
      (fun _ _ => u) (fun _ => Wb) (fun _ => Bt)) :
    IsTwin (stA2 body) 48 (fun xs m => xs = env48 G wa wz aA aZ aR aT aL aRR aDR aCR ∧ Q m)
      (fun _ _ => u) (fun _ => 14 + Wb) (fun _ => Bt) := by
  unfold SmallB at hsmall
  have hmB := mB_eq G
  have he := e_eq G
  apply mono_K (hB := le_refl _)
  case h =>
    unfold stA2
    apply bind_K .add (wsv 44 48 (by norm_num)) (wsv 47 48 (by norm_num)) (x := ((17 * mB G + G.L * (G.n + 17 * mB G + 2) : ℕ) : ℤ))
      (hxB := hv' _ (by omega)) (hnext := rfl)
    · ev_simp_as; push_cast; ring
    apply bind_K .add (wsv 48 49 (by norm_num)) (wsl 3 49) (x := (G.w : ℤ))
      (hxB := hv' _ (by omega)) (hnext := rfl)
    · ev_simp_as; rw [w_eq G, ← hmB]; push_cast; ring
    apply bind_K .add (wsv 0 50 (by norm_num)) (wsv 1 50 (by norm_num)) (x := ((P.s + P.k : ℕ) : ℤ))
      (hxB := hv' _ (by omega)) (hnext := rfl)
    · ev_simp_as; push_cast; ring
    apply bind_K .add (wsv 50 51 (by norm_num)) (wsv 50 51 (by norm_num)) (x := ((P.s + P.k + (P.s + P.k) : ℕ) : ℤ))
      (hxB := hv' _ (by omega)) (hnext := rfl)
    · ev_simp_as; push_cast; ring
    apply bind_K .mul (wsv 0 52 (by norm_num)) (wsv 51 52 (by norm_num)) (x := ((P.s * (P.s + P.k + (P.s + P.k)) : ℕ) : ℤ))
      (hxB := hv' _ (by omega)) (hnext := rfl)
    · ev_simp_as; push_cast; ring
    apply bind_K .add (wsv 0 53 (by norm_num)) (wsv 0 53 (by norm_num)) (x := ((P.s + P.s : ℕ) : ℤ))
      (hxB := hv' _ (by omega)) (hnext := rfl)
    · ev_simp_as; push_cast; ring
    apply bind_K .add (wsv 53 54 (by norm_num)) (wsv 52 54 (by norm_num)) (x := (P.n : ℤ))
      (hxB := hv' _ (by omega)) (hnext := rfl)
    · ev_simp_as; unfold Shape.n Shape.stride Shape.cols; push_cast; ring
    apply bind_K .add (wsv 54 55 (by norm_num)) (wsl 1 55) (x := ((P.n + 1 : ℕ) : ℤ))
      (hxB := hv' _ (by omega)) (hnext := rfl)
    · ev_simp_as; push_cast; ring
    apply bind_K .add (wsv 6 56 (by norm_num)) (wsl 1 56) (x := ((G.L + 1 : ℕ) : ℤ))
      (hxB := hv' _ (by omega)) (hnext := rfl)
    · ev_simp_as; push_cast; ring
    apply bind_K .mul (wsv 56 57 (by norm_num)) (wsv 1 57 (by norm_num)) (x := (G.D : ℤ))
      (hxB := hv' _ (by omega)) (hnext := rfl)
    · ev_simp_as; unfold Plan.D RecordColumnMass.dim; push_cast; ring
    apply bind_K .mul (wsl 2 58) (wsv 57 58 (by norm_num)) (x := ((2 * G.D : ℕ) : ℤ))
      (hxB := hv' _ (by omega)) (hnext := rfl)
    · ev_simp_as; push_cast; ring
    apply bind_K .add (wsv 58 59 (by norm_num)) (wsv 57 59 (by norm_num)) (x := ((2 * G.D + G.D : ℕ) : ℤ))
      (hxB := hv' _ (by omega)) (hnext := rfl)
    · ev_simp_as; push_cast; ring
    apply bind_K .add (wsv 59 60 (by norm_num)) (wsl 1 60) (x := ((2 * G.D + G.D + 1 : ℕ) : ℤ))
      (hxB := hv' _ (by omega)) (hnext := rfl)
    · ev_simp_as; push_cast; ring
    apply bind_K .add (wsv 57 61 (by norm_num)) (wsl 1 61) (x := ((G.D + 1 : ℕ) : ℤ))
      (hxB := hv' _ (by omega)) (hnext := rfl)
    · ev_simp_as; push_cast; ring
    exact hbody.mono (fun ys m _ h => ⟨by rw [h.1]; ev_simp_as, h.2⟩) (fun _ _ _ _ => rfl) (fun _ => le_rfl)
      (fun _ => le_rfl)
  case hW => omega

end B1

end PlanTwin

end RandomSubcubic

end LinearQuerySynthesis

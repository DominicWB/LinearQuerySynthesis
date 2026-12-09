import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ae.ColBase

set_option autoImplicit false

/-! # The programs of the column part and the shared steps -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace ColTwin

open IBC IBC.LP IBC.LP.W5aeK SLC TwinRC GateTwin HornerTwin OracleRecords RecordRoot RecordDispatchStage
open RecursiveSchedule RecordPayload BodyTwin ColumnKinds

attribute [-instance] Refined.instEnumPiFin

/-- The programs of the sub-units. -/
structure Progs where
  ph : LProg
  rd : LProg
  ctl : LProg
  w0 : LProg
  w0c1 : LProg
  w0c2 : LProg
  adj : LProg
  w1c1 : LProg
  w1c2 : LProg
  kp : LProg
  k0 : LProg
  k1 : LProg
  mux : LProg
  aff : LProg

namespace Progs

variable (P : Progs)

/-- Stages 1-5 (phase, reads and clamp, words, adjoint words) at level `d`. -/
def p4 (d : ℕ) : LProg :=
  .seq (P.ph.call 27 d (idArgs 27)) (.seq (P.rd.call 27 d (idArgs 27))
    (.seq (P.w0.call 29 d (idArgs 29)) (P.adj.call 29 d (idArgs 29))))

/-- A call at level `d` of a twin with the parameters `pubArgs ++ [q]`, `q` held at level `j`. -/
def kc (T : LProg) (d j : ℕ) : LProg := T.call 27 d (idArgs 26 ++ [.var j])

/-- Copy the output of a twin at level `d` to the heap, then `body`. -/
def mt (T : LProg) (d : ℕ) (body : LProg) : LProg := matP d (shiftP T d 1) body

/-- The four multiplexers (level 57 on). -/
def muxT : LProg :=
  .bind .mul (.lit 3) (.var 21)
  (.bind .add (.var 34) (.var 57)
  (.bind .add (.var 58) (.var 57)
  (.bind .add (.var 59) (.var 57)
  (.bind .monus (.var 39) (.var 42) (.bind .sub (.var 39) (.var 61)
  (.bind .monus (.var 45) (.var 48) (.bind .sub (.var 45) (.var 63)
  (.bind .monus (.var 51) (.var 42) (.bind .sub (.var 51) (.var 65)
  (.bind .monus (.var 54) (.var 48) (.bind .sub (.var 54) (.var 67)
  (.seq (P.mux.call 5 69 [.var 34, .var 38, .var 41, .var 44, .var 62])
  (.seq (P.mux.call 5 69 [.var 58, .var 38, .var 47, .var 50, .var 64])
  (.seq (P.mux.call 5 69 [.var 59, .var 38, .var 53, .var 44, .var 66])
    (P.mux.call 5 69 [.var 60, .var 38, .var 56, .var 50, .var 68])))))))))))))))

/-- The multiplexer stage (level 35): the control wire and the six pin words to the heap. -/
def muxS : LProg :=
  mt (P.ctl.call 27 35 (idArgs 27)) 35 (.hget (.var 37)
  (mt (P.w0c1.call 29 39 (idArgs 29)) 39
  (mt (kc P.k0 42 31) 42
  (mt (P.w0c2.call 29 45 (idArgs 29)) 45
  (mt (kc P.k1 48 31) 48
  (mt (P.w1c1.call 29 51 (idArgs 29)) 51
  (mt (P.w1c2.call 29 54 (idArgs 29)) 54 P.muxT)))))))

/-- **The gates twin of the column part** (level 29): the length of stages 1-5 and of the kept
block by `count`, then the part itself. -/
def gatesP : LProg :=
  .count (P.p4 30) (.bind .div (.var 29) (.lit 3) (.bind .add (.var 26) (.var 30)
  (.count (kc P.kp 33 31) (.bind .div (.var 32) (.lit 3) (.bind .add (.var 31) (.var 33)
  (.seq (P.p4 35) (.seq (kc P.kp 35 31) P.muxS)))))))

/-- One output word: `muxOut` of the words of lengths at levels `la`, `lb`, from the wire at `ka`. -/
def brP (d la lb : ℕ) (ka : Atom) : LProg :=
  .bind .monus (.var la) (.var lb) (.bind .sub (.var la) (.var d)
  (.bind .add ka (.lit 2) (P.aff.call 3 (d + 3) [.var (d + 2), .lit 3, .var (d + 1)])))

/-- **The pins twin of the column part** (level 30, the kind at level 29). -/
def pinsP : LProg :=
  .count (P.p4 31) (.bind .div (.var 30) (.lit 3) (.bind .add (.var 26) (.var 31)
  (.count (kc P.kp 34 32) (.bind .div (.var 33) (.lit 3) (.bind .add (.var 32) (.var 34)
  (.count (P.w0c1.call 29 37 (idArgs 29))
  (.count (kc P.k0 38 32)
  (.count (P.w0c2.call 29 39 (idArgs 29))
  (.count (kc P.k1 40 32)
  (.count (P.w1c1.call 29 41 (idArgs 29))
  (.count (P.w1c2.call 29 42 (idArgs 29))
  (.bind .mul (.lit 3) (.var 21)
  (.bind .eq (.var 29) (.lit 0)
  (.ite (.var 43) (P.brP 44 36 37 (.var 35))
  (.bind .eq (.var 29) (.lit 1)
  (.ite (.var 44) (.bind .add (.var 35) (.var 42) (P.brP 46 38 39 (.var 45)))
  (.bind .eq (.var 29) (.lit 4)
  (.ite (.var 45) (.bind .add (.var 42) (.var 42) (.bind .add (.var 35) (.var 46) (P.brP 48 40 37 (.var 47))))
    (.bind .mul (.lit 3) (.var 42) (.bind .add (.var 35) (.var 46) (P.brP 48 41 39 (.var 47))))))))))))))))))))))

end Progs

/--
 **The twin facts of the sub-units at one instance**, with the common work `t` and constant `c`;
`Cm`, `Ca` are the constants of `muxW_twin` and `affine_twin`.
-/
structure Good (P : Progs) (C₀ n p i : ℕ) (H : ChildFrame C₀ n p i (final C₀ n p)) (b aC aπ t c Cm Ca : ℕ) :
    Prop where
  ph : IsTwin P.ph 27 (fun xs (_ : Mem) => xs = partArgs C₀ n p i b ∧ True)
    (fun _ _ => encGtL (phS (final C₀ n p) (exponent C₀ n p) i b).full) (fun _ => t)
    (fun _ => (b + t).size + c * (tailSmall C₀ n p i + 1))
  rd : IsTwin P.rd 27 (fun xs (_ : Mem) => xs = partArgs C₀ n p i b ∧ True)
    (fun _ _ => encGtL (readsG (final C₀ n p) (exponent C₀ n p) i b)) (fun _ => t)
    (fun _ => (b + t).size + c * (tailSmall C₀ n p i + 1))
  ctl : IsTwin P.ctl 27 (fun xs (_ : Mem) => xs = partArgs C₀ n p i b ∧ True)
    (fun _ _ => [((ctl (final C₀ n p) (exponent C₀ n p) i b : ℕ) : ℤ)]) (fun _ => t)
    (fun _ => (b + t).size + c * (tailSmall C₀ n p i + 1))
  w0 : IsTwin P.w0 29 (fun xs m => xs = colArgs C₀ n p i b aC aπ ∧ ColHeap H aC aπ m)
    (fun _ _ => encGtL (plan0 H b).code) (fun _ => t) (fun _ => (b + t).size + c * (tailSmall C₀ n p i + 1))
  w0c1 : IsTwin P.w0c1 29 (fun xs m => xs = colArgs C₀ n p i b aC aπ ∧ ColHeap H aC aπ m)
    (fun _ _ => encL (plan0 H b).c₁.out) (fun _ => t) (fun _ => (b + t).size + c * (tailSmall C₀ n p i + 1))
  w0c2 : IsTwin P.w0c2 29 (fun xs m => xs = colArgs C₀ n p i b aC aπ ∧ ColHeap H aC aπ m)
    (fun _ _ => encL (plan0 H b).c₂.out) (fun _ => t) (fun _ => (b + t).size + c * (tailSmall C₀ n p i + 1))
  adj : IsTwin P.adj 29 (fun xs m => xs = colArgs C₀ n p i b aC aπ ∧ ColHeap H aC aπ m)
    (fun _ _ => encGtL (adjB H b)) (fun _ => t) (fun _ => (b + t).size + c * (tailSmall C₀ n p i + 1))
  w1c1 : IsTwin P.w1c1 29 (fun xs m => xs = colArgs C₀ n p i b aC aπ ∧ ColHeap H aC aπ m)
    (fun _ _ => encL (plan1 H b).c₁.out) (fun _ => t) (fun _ => (b + t).size + c * (tailSmall C₀ n p i + 1))
  w1c2 : IsTwin P.w1c2 29 (fun xs m => xs = colArgs C₀ n p i b aC aπ ∧ ColHeap H aC aπ m)
    (fun _ _ => encL (plan1 H b).c₂.out) (fun _ => t) (fun _ => (b + t).size + c * (tailSmall C₀ n p i + 1))
  kp : ∀ q : ℕ, IsTwin P.kp 27 (fun xs (_ : Mem) => xs = partArgs C₀ n p i q ∧ True)
    (fun _ _ => encGtL (kb C₀ n p i q)) (fun _ => t) (fun _ => (q + t).size + c * (tailSmall C₀ n p i + 1))
  k0 : ∀ q : ℕ, IsTwin P.k0 27 (fun xs (_ : Mem) => xs = partArgs C₀ n p i q ∧ True)
    (fun _ _ => encL (k0p C₀ n p i q)) (fun _ => t) (fun _ => (q + t).size + c * (tailSmall C₀ n p i + 1))
  k1 : ∀ q : ℕ, IsTwin P.k1 27 (fun xs (_ : Mem) => xs = partArgs C₀ n p i q ∧ True)
    (fun _ _ => encL (k1p C₀ n p i q)) (fun _ => t) (fun _ => (q + t).size + c * (tailSmall C₀ n p i + 1))
  mux : ∀ (k c' : ℕ) (xs ys : List ℕ) (ax ay : ℕ), xs.length = ys.length →
    IsTwin P.mux 5 (fun xs' m => xs' = [(k : ℤ), (c' : ℤ), (ax : ℤ), (ay : ℤ), (xs.length : ℤ)] ∧
        HeapAt m ax (encL xs) ∧ HeapAt m ay (encL ys))
      (fun _ _ => encGtL (muxW k c' xs ys)) (fun _ => Cm * (xs.length + 1)) (fun _ => (k + 3 * xs.length).size + Cm)
  aff : ∀ (a s m : ℕ), IsTwin P.aff 3 (fun xs _ => xs = [(a : ℤ), (s : ℤ), (m : ℤ)])
    (fun _ _ => encL ((List.range m).map fun i => a + s * i)) (fun _ => Ca * (m + 1)) (fun _ => (a + s * m).size + Ca)
  lw0 : (encGtL (plan0 H b).code).length ≤ t
  ladj : (encGtL (adjB H b)).length ≤ t
  lw0c1 : (encL (plan0 H b).c₁.out).length ≤ t
  lw0c2 : (encL (plan0 H b).c₂.out).length ≤ t
  lw1c1 : (encL (plan1 H b).c₁.out).length ≤ t
  lw1c2 : (encL (plan1 H b).c₂.out).length ≤ t

/-! ## Shared steps -/

section Steps

variable {P : Progs} {C₀ n p i : ℕ} {H : ChildFrame C₀ n p i (final C₀ n p)} {b aC aπ t c Cm Ca : ℕ}

/-- **Stages 1-5** at level `d`. -/
theorem p4_twin (G : Good P C₀ n p i H b aC aπ t c Cm Ca) {Bt : ℕ}
    (hB : (b + t).size + c * (tailSmall C₀ n p i + 1) ≤ Bt) {d : ℕ} (hd : 29 ≤ d)
    {Pr : List ℤ → Prop} (hv27 : ∀ xs, Pr xs → argVals xs (idArgs 27) = partArgs C₀ n p i b)
    (hv29 : ∀ xs, Pr xs → argVals xs (idArgs 29) = colArgs C₀ n p i b aC aπ)
    {R : Mem → Prop} (hR : StableH R) (hRC : ∀ m, R m → ColHeap H aC aπ m) :
    IsTwin (P.p4 d) d (fun xs m => Pr xs ∧ R m)
      (fun _ _ => encGtL (phS (final C₀ n p) (exponent C₀ n p) i b).full ++
        (encGtL (readsG (final C₀ n p) (exponent C₀ n p) i b) ++ (encGtL (plan0 H b).code ++ encGtL (adjB H b))))
      (fun _ => t + (t + (t + t))) (fun _ => Bt) := by
  refine seqP hR (callP G.ph (idArgs_length 27) (ws_id (by omega)) hv27 (fun _ _ => trivial) Bt hB
    (fun _ _ => lit_id)) ?_
  refine seqP hR (callP G.rd (idArgs_length 27) (ws_id (by omega)) hv27 (fun _ _ => trivial) Bt hB
    (fun _ _ => lit_id)) ?_
  refine seqP hR (callP G.w0 (idArgs_length 29) (ws_id hd) hv29 hRC Bt hB (fun _ _ => lit_id)) ?_
  exact callP G.adj (idArgs_length 29) (ws_id hd) hv29 hRC Bt hB (fun _ _ => lit_id)

/-- **A twin with parameters `pubArgs ++ [q]`**, called at level `d`. -/
theorem kc_twin {T : LProg} {v : ℕ → List ℤ}
    (hT : ∀ q : ℕ, IsTwin T 27 (fun xs (_ : Mem) => xs = partArgs C₀ n p i q ∧ True) (fun _ _ => v q)
      (fun _ => t) (fun _ => (q + t).size + c * (tailSmall C₀ n p i + 1)))
    {q Bt d j : ℕ} (hB : (q + t).size + c * (tailSmall C₀ n p i + 1) ≤ Bt) (hd : 26 ≤ d) (hj : j < d)
    {Pr : List ℤ → Prop} (hv : ∀ xs, Pr xs → argVals xs (idArgs 26 ++ [.var j]) = partArgs C₀ n p i q)
    {R : Mem → Prop} :
    IsTwin (Progs.kc T d j) d (fun xs m => Pr xs ∧ R m) (fun _ _ => v q) (fun _ => t) (fun _ => Bt) :=
  callP (hT q) (by simp [idArgs_length]) (ws_id_var hj hd) hv (fun _ _ => trivial) Bt hB
    (fun _ _ => lit_id_var)

/-- **One multiplexer**, on the two heap-held words truncated to the shorter one. -/
theorem mux_call (G : Good P C₀ n p i H b aC aπ t c Cm Ca) {d : ℕ} {xs₀ : List ℤ} {R : Mem → Prop}
    {k c' ax ay : ℕ} {as bs : List ℕ} {args : List Atom} (hargs : ∀ a ∈ args, a.WS d)
    (hlit : ∀ Z, ∀ a ∈ args, a.Lit Z) (hl : args.length = 5)
    (hvals : argVals xs₀ args = [(k : ℤ), (c' : ℤ), (ax : ℤ), (ay : ℤ), ((min as.length bs.length : ℕ) : ℤ)])
    (hR : ∀ m, R m → HeapAt m ax (encL as) ∧ HeapAt m ay (encL bs)) {Bt : ℕ}
    (hlen : min as.length bs.length ≤ t) (hB : (k + 3 * t).size + Cm ≤ Bt) :
    IsTwin (P.mux.call 5 d args) d (fun xs m => xs = xs₀ ∧ R m)
      (fun _ _ => encGtL (muxW k c' as bs)) (fun _ => Cm * (t + 1)) (fun _ => Bt) := by
  have e1 := take_min_length as bs
  have e2 := take_min_length' as bs
  have h := G.mux k c' (as.take (min as.length bs.length)) (bs.take (min as.length bs.length)) ax ay (e1.trans e2.symm)
  rw [e1] at h
  have hc := callP h hl hargs (P := fun xs => xs = xs₀) (fun xs hx => hx ▸ hvals)
    (R := R) (fun m hm => ⟨heapAt_encL_take (hR m hm).1 _, heapAt_encL_take (hR m hm).2 _⟩) Bt
    (by
      have := Nat.size_le_size (Nat.add_le_add_left (Nat.mul_le_mul_left 3 hlen) k)
      omega)
    (fun Z _ => hlit Z)
  refine hc.mono (fun _ _ _ h => h) (fun _ _ _ _ => by rw [← muxW_take]) (fun _ => ?_) (fun _ => le_refl _)
  exact Nat.mul_le_mul_left _ (by omega)

end Steps

end ColTwin

end RandomSubcubic

end LinearQuerySynthesis

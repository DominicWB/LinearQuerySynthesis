import LinearQuerySynthesis.Consistency.SubcubicWriter.W5as.B1Sub
import LinearQuerySynthesis.Consistency.TerminalRows.TW5.Point
import LinearQuerySynthesis.Consistency.UniformQGen.TW5.Point
import LinearQuerySynthesis.Gen.CompileCost

set_option autoImplicit false

/-! # Pure facts (widths of the compiled words, `r_length`, `F_length`, the seed-port register list and its twin) -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace PlanTwin

open IBC IBC.LP SLC TwinRC HornerTwin GateTwin RecordColumn RecordColumn.Arrays ColumnWords
  ComplexFeedbackInput

namespace B1

/-! ## Register widths of the word compiler -/

theorem comp_len {W z0 z1 : ℕ} : ∀ (prog : List WIns) (k : ℕ) (R : ℕ → List ℕ) (n : ℕ),
    (∀ i, (R i).length = W) → ∀ j, ((SLC.comp W z0 z1 k R n prog).2 j).length = W
  | [], k, R, n, hR, j => by simpa [SLC.comp] using hR j
  | ins :: is, k, R, n, hR, j => by
    simp only [SLC.comp]
    refine comp_len is _ _ (n + 1) (fun i => ?_) j
    by_cases h : i = n
    · subst h; simpa using Gen.compIns_snd_length hR ins
    · rw [Function.update_of_ne h]; exact hR i

theorem wout_len (W n : ℕ) (prog : List WIns) (j : ℕ) : (wout W n prog j).length = W :=
  comp_len prog _ _ n (fun i => by simp [inWords]) j

theorem lets_wwf {n : ℕ} {es : List WExp} (hok : LetsOK es n) : WWF n (letsProg n es) :=
  (letsComp_spec es id n n (fun _ => 0) (fun _ => 0) hok (fun _ hu => ⟨hu, rfl⟩)).1

theorem lets_reg {n : ℕ} {es : List WExp} (hok : LetsOK es n) {u : ℕ} (hu : u < n + es.length) :
    letsReg n es u < n + (letsProg n es).length :=
  ((letsComp_spec es id n n (fun _ => 0) (fun _ => 0) hok (fun _ hu => ⟨hu, rfl⟩)).2.2.1 u hu).1

/--
 **Register words of a compiled let-program have the program's width** (inputs of the width
below `n` only; `comp_eq_reloc`).
-/
theorem regLen {W n k z0 z1 : ℕ} {R : ℕ → List ℕ} {es : List WExp} (hok : LetsOK es n)
    (hR : ∀ i < n, (R i).length = W) {u : ℕ} (hu : u < n + es.length) :
    ((SLC.comp W z0 z1 k R n (letsProg n es)).2 (letsReg n es u)).length = W := by
  rw [(comp_eq_reloc hR (lets_wwf hok)).2 _ (lets_reg hok hu), List.length_map, wout_len]

/-! ## The plan's words -/

variable {P : RecordColumn.Shape} {d : ℕ}

theorem aligned_len {d' : ℕ} (e f V z : ℕ) (a : ArrayPins d') (i j : Fin d') (q : Fin 2) :
    (aligned e f V z a i j q).length = V := by
  simp only [aligned, WiredGridRound.output, WiredScreen.resize_length]

/-- The seed's input words have width `G.w`. -/
theorem inPins_len (G : Plan P d) : ∀ u < P.n + 1, (G.inPins u).length = G.w := by
  refine Seed.gather_property P (F := fun u => (G.inPins u).length = G.w) ?_ ?_ ?_ ?_
  · simp only [Plan.inPins, Route.portInputs, Route.pins, Seed.gather, ↓reduceIte,
      WiredScreen.resize_length]; rfl
  · intro l q; simp only [Plan.inPins, Route.portInputs, Route.pins]; rw [Seed.phase_at]
    exact aligned_len ..
  · intro l c q; simp only [Plan.inPins, Route.portInputs, Route.pins]; rw [Seed.d_at]
    exact aligned_len ..
  · intro l a q; simp only [Plan.inPins, Route.portInputs, Route.pins]; rw [Seed.c_at]
    exact aligned_len ..

theorem prog_len (W e : ℕ) : (Seed.prog P W e).length = P.n := List.length_ofFn

/-- The seed program's result words have width `G.w`. -/
theorem pref_len (G : Plan P d) {u : ℕ} (hu : u < P.n) :
    (Seed.pref P G.w G.e G.base G.zp G.op G.inPins u).length = G.w :=
  regLen (Seed.vars P G.w G.e).letsOK (inPins_len G) (by rw [prog_len]; omega)

theorem t_lt {j : ℕ} {L : ℕ} (hj : j < L) {c : ℕ} (hc : c < P.k) {q : ℕ} (hq : q < 2) :
    P.t j + (2 * (P.s + c) + q) < P.n + L * P.stride := by
  have h1 : (j + 1) * P.stride ≤ L * P.stride := Nat.mul_le_mul_right _ hj
  have h2 : (j + 1) * P.stride = j * P.stride + P.stride := Nat.succ_mul _ _
  unfold Shape.t
  unfold Shape.stride Shape.cols at h1 h2 ⊢
  omega

end B1

/--  **The seed ports have the plan's word width**. -/
theorem r_length {P : RecordColumn.Shape} {d : ℕ} (G : Plan P d) {j : ℕ} (hj : j < G.L) (c : Fin P.k) {q : ℕ}
    (hq : q < 2) : (G.r j c q).length = G.w :=
  B1.regLen (P.ok G.L) (fun _ hu => B1.pref_len G hu) (by rw [P.length]; exact B1.t_lt hj c.isLt hq)

/--  **The floor ports have the floors' word width**. -/
theorem F_length {P : RecordColumn.Shape} {d : ℕ} (G : Plan P d) {t : ℕ} (ht : t ≤ G.D) :
    (G.F t).length = G.w' :=
  B1.regLen (RecordColumnPrefix.ok _ _ _ _) (fun _ _ => WiredScreen.resize_length _ _)
    (by rw [RecordColumnPrefix.len]; unfold Plan.D at ht; omega)

namespace B1

/-! ## Widths -/

theorem clog_succ (x : ℕ) : Nat.clog 2 (x + 1) = x.size := by
  apply le_antisymm
  · exact Nat.clog_le_of_le_pow (Nat.lt_size_self x)
  · rw [Nat.size_le]
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self x) (Nat.le_pow_clog (by norm_num) _)

theorem w'_eq {P : RecordColumn.Shape} {d : ℕ} (G : Plan P d) :
    G.w' = G.D.size + G.Q.size + G.L.size + 2 * G.w + 8 := by
  unfold Plan.w' RecordColumnMass.wide RecordColumnPrefix.width Plan.D
  rw [clog_succ, clog_succ, clog_succ]

theorem e_eq {P : RecordColumn.Shape} {d : ℕ} (G : Plan P d) :
    G.e = P.b + (G.ez - P.b) + (G.ea - (P.b + (G.ez - P.b))) := by
  unfold Plan.e Route.E; omega

theorem w_eq {P : RecordColumn.Shape} {d : ℕ} (G : Plan P d) :
    G.w = 17 * (G.n + G.e + G.va + G.vz + 1 + G.n + G.e + 1) +
      G.L * (G.n + 17 * (G.n + G.e + G.va + G.vz + 1 + G.n + G.e + 1) + 2) + 3 := by
  unfold Plan.w Route.wide Shape.W Shape.expN Seed.outBits Route.M; ring

/-! ## The seed-port registers -/

/-- The let-variables of the seed ports, in the order of `encR`. -/
def usR (P : RecordColumn.Shape) (L : ℕ) : List ℕ :=
  (List.range L).flatMap fun j => (List.finRange P.k).flatMap fun (c : Fin P.k) =>
    (List.range 2).map fun q => P.t j + (2 * (P.s + c.val) + q)

theorem pairs (g : ℕ → ℕ) : ∀ k, (List.range k).flatMap (fun c => (List.range 2).map fun q => g (2 * c + q)) =
    (List.range (k + k)).map g
  | 0 => rfl
  | k + 1 => by
    have h2 : (List.range 2).map (fun q => g (2 * k + q)) = [g (k + k), g (k + k + 1)] := by
      simp [List.range_succ, two_mul]
    rw [List.range_succ (n := k), List.flatMap_append, pairs g k, show k + 1 + (k + 1) = k + k + 1 + 1 by omega,
      List.range_succ (n := k + k + 1), List.range_succ (n := k + k), List.map_append, List.map_append]
    simp [h2]

theorem finRange_flatMap {α : Type} (k : ℕ) (F : ℕ → List α) :
    (List.finRange k).flatMap (fun c : Fin k => F c.val) = (List.range k).flatMap F := by
  rw [← List.map_coe_finRange_eq_range, List.flatMap_map]

theorem usR_eq (P : RecordColumn.Shape) (L : ℕ) : usR P L = (List.range L).flatMap fun j =>
    (List.range (P.k + P.k)).map fun i => P.n + j * (P.s + P.k + (P.s + P.k)) + (P.s + P.s) + i := by
  unfold usR
  refine List.flatMap_congr fun j _ => ?_
  rw [finRange_flatMap P.k (fun c => (List.range 2).map fun q => P.t j + (2 * (P.s + c) + q))]
  rw [← pairs (fun i => P.n + j * (P.s + P.k + (P.s + P.k)) + (P.s + P.s) + i) P.k]
  refine List.flatMap_congr fun c _ => List.map_congr_left fun q _ => ?_
  unfold Shape.t Shape.stride Shape.cols; ring

theorem usR_length (P : RecordColumn.Shape) (L : ℕ) : (usR P L).length = L * (P.k + P.k) := by
  rw [usR_eq]; simp [List.length_flatMap, List.sum_replicate]

theorem usR_lt (P : RecordColumn.Shape) (L : ℕ) : ∀ u ∈ usR P L, u < P.n + (P.code L).length := by
  intro u hu
  simp only [usR, List.mem_flatMap, List.mem_map, List.mem_range] at hu
  obtain ⟨j, hj, c, -, q, hq, rfl⟩ := hu
  rw [P.length]; exact t_lt hj c.isLt hq

/-! ## The twin of the seed-port register list -/

open IBC.LP.TW5

/-- Levels `0 s`, `1 k`, `2 L`, `3 P.n`; `4 = 2k`, `5 = s + k`, `6 = stride`, `7 = 2s`; loop `j` at `8`,
`9 = j · stride`, `10`, `11 = P.n + j stride + 2s`; loop `i` at `12`, `13` the register. -/
def usRP : LProg :=
  .bind .add (av 1) (av 1) (.bind .add (av 0) (av 1) (.bind .add (av 5) (av 5) (.bind .add (av 0) (av 0)
    (.loop (av 2) (.bind .mul (av 8) (av 6) (.bind .add (av 3) (av 9) (.bind .add (av 10) (av 7)
      (.loop (av 4) (.bind .add (av 11) (av 12) (outs [av 13]))))))))))

theorem natAbs_lt_of_size {x N Z : ℕ} (hx : x ≤ N) (hZ : N.size ≤ Z) : ((x : ℕ) : ℤ).natAbs < 2 ^ Z := by
  rw [Int.natAbs_natCast]
  exact lt_of_le_of_lt hx (lt_of_lt_of_le (Nat.lt_size_self N) (Nat.pow_le_pow_right (by norm_num) hZ))

/-- **The seed-port register list** `usR P L` (from `s`, `k`, `L`, `P.n`). -/
theorem usR_twin (P : RecordColumn.Shape) (L : ℕ) :
    IsTwin usRP 4 (fun xs _ => xs = [(P.s : ℤ), (P.k : ℤ), (L : ℤ), (P.n : ℤ)] ∧ True)
      (fun _ _ => encL (usR P L)) (fun _ => 8 + L * (8 + (P.k + P.k) * 6))
      (fun _ => (P.n + (L + 1) * (P.s + P.k + 1) * 4).size) := by
  set N := P.n + (L + 1) * (P.s + P.k + 1) * 4 with hN
  set X : List ℤ := [(P.s : ℤ), (P.k : ℤ), (L : ℤ), (P.n : ℤ)]
  set st := P.s + P.k + (P.s + P.k) with hst
  have hS : StableM fun _ : Mem => True := fun _ _ _ _ => trivial
  have hLst : L * st + (P.s + P.s) + (P.k + P.k) ≤ (L + 1) * (P.s + P.k + 1) * 4 := by
    rw [hst]; nlinarith
  have e1 : encL (usR P L) = (List.range L).flatMap fun j => (List.range (P.k + P.k)).flatMap fun i =>
      [((P.n + j * st + (P.s + P.s) + i : ℕ) : ℤ)] := by
    rw [usR_eq]; unfold encL; rw [List.map_flatMap]
    refine List.flatMap_congr fun j _ => ?_
    rw [List.map_map, List.map_eq_flatMap]; rfl
  change PT usRP X (fun _ => True) _ _ _
  rw [e1]
  unfold usRP
  refine pt_mono (W := 1 + (1 + (1 + (1 + (2 + ∑ j ∈ Finset.range L, ((6 + (P.k + P.k) * 6) + 2))))))
    (B := N.size) ?_ ?_ le_rfl
  rotate_left
  · simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]; ring_nf; omega
  refine pt_bind .add (av 1) (av 1) (by simp [X, Atom.WS]) (by simp [X, Atom.WS])
    (x := ((P.k + P.k : ℕ) : ℤ)) (by simp [X, Atom.ev, Op.app]) ?_ ?_
  rotate_left
  · intro Z m hZ _ _ _ _; exact natAbs_lt_of_size (N := N) (by omega) hZ
  refine pt_bind .add (av 0) (av 1) (by simp [X, Atom.WS]) (by simp [X, Atom.WS])
    (x := ((P.s + P.k : ℕ) : ℤ)) (by simp [X, Atom.ev, Op.app]) ?_ ?_
  rotate_left
  · intro Z m hZ _ _ _ _; exact natAbs_lt_of_size (N := N) (by rw [hN]; nlinarith) hZ
  refine pt_bind .add (av 5) (av 5) (by simp [X, Atom.WS]) (by simp [X, Atom.WS])
    (x := ((st : ℕ) : ℤ)) (by simp [X, Atom.ev, Op.app, hst]) ?_ ?_
  rotate_left
  · intro Z m hZ _ _ _ _; exact natAbs_lt_of_size (N := N) (by rw [hN, hst]; nlinarith) hZ
  refine pt_bind .add (av 0) (av 0) (by simp [X, Atom.WS]) (by simp [X, Atom.WS])
    (x := ((P.s + P.s : ℕ) : ℤ)) (by simp [X, Atom.ev, Op.app]) ?_ ?_
  rotate_left
  · intro Z m hZ _ _ _ _; exact natAbs_lt_of_size (N := N) (by rw [hN]; nlinarith) hZ
  refine pt_loop (L := X ++ [((P.k + P.k : ℕ) : ℤ)] ++ [((P.s + P.k : ℕ) : ℤ)] ++
      [((st : ℕ) : ℤ)] ++ [((P.s + P.s : ℕ) : ℤ)]) (Q := fun _ => True) (av 2)
    (by simp [X, Atom.WS]) rfl (C := L) (by simp [X, Atom.ev]) hS (by simp [X, LProg.WS, Atom.WS, outs])
    _ (fun _ => 6 + (P.k + P.k) * 6) N.size (fun j hj => ?_)
  have hj' : j * st ≤ L * st := Nat.mul_le_mul_right _ hj.le
  have hj2 : j * st + st ≤ L * st := by
    have := Nat.mul_le_mul_right st (show j + 1 ≤ L from hj); rw [Nat.succ_mul] at this; exact this
  refine pt_mono (W := 1 + (1 + (1 + (2 + ∑ i ∈ Finset.range (P.k + P.k), (4 + 2))))) (B := N.size) ?_ ?_ le_rfl
  rotate_left
  · simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]; omega
  refine pt_bind .mul (av 8) (av 6) (by simp [X, Atom.WS]) (by simp [X, Atom.WS])
    (x := ((j * st : ℕ) : ℤ)) (by simp [X, Atom.ev, Op.app]) ?_ ?_
  rotate_left
  · intro Z m hZ _ _ _ _; exact natAbs_lt_of_size (N := N) (by rw [hN]; omega) hZ
  refine pt_bind .add (av 3) (av 9) (by simp [X, Atom.WS]) (by simp [X, Atom.WS])
    (x := ((P.n + j * st : ℕ) : ℤ)) (by simp [X, Atom.ev, Op.app]) ?_ ?_
  rotate_left
  · intro Z m hZ _ _ _ _; exact natAbs_lt_of_size (N := N) (by rw [hN]; omega) hZ
  refine pt_bind .add (av 10) (av 7) (by simp [X, Atom.WS]) (by simp [X, Atom.WS])
    (x := ((P.n + j * st + (P.s + P.s) : ℕ) : ℤ)) (by simp [X, Atom.ev, Op.app]) ?_ ?_
  rotate_left
  · intro Z m hZ _ _ _ _; exact natAbs_lt_of_size (N := N) (by rw [hN]; omega) hZ
  refine pt_loop (L := X ++ [((P.k + P.k : ℕ) : ℤ)] ++ [((P.s + P.k : ℕ) : ℤ)] ++
      [((st : ℕ) : ℤ)] ++ [((P.s + P.s : ℕ) : ℤ)] ++ [(j : ℤ)] ++
      [((j * st : ℕ) : ℤ)] ++ [((P.n + j * st : ℕ) : ℤ)] ++
      [((P.n + j * st + (P.s + P.s) : ℕ) : ℤ)]) (Q := fun _ => True) (av 4)
    (by simp [X, Atom.WS]) rfl (C := P.k + P.k) (by simp [X, Atom.ev]) hS (by simp [X, LProg.WS, Atom.WS, outs])
    (fun i => [((P.n + j * st + (P.s + P.s) + i : ℕ) : ℤ)]) (fun _ => 4) N.size (fun i hi => ?_)
  refine pt_mono (W := 1 + 2 * 1) (B := N.size) ?_ (by omega) le_rfl
  refine pt_bind .add (av 11) (av 12) (by simp [X, Atom.WS]) (by simp [X, Atom.WS])
    (x := ((P.n + j * st + (P.s + P.s) + i : ℕ) : ℤ)) (by simp [X, Atom.ev, Op.app]) ?_ ?_
  rotate_left
  · intro Z m hZ _ _ _ _; exact natAbs_lt_of_size (N := N) (by rw [hN]; omega) hZ
  refine pt_mono (pt_eq (pt_outs [av 13] (by simp [X, Atom.WS])) (by simp [X, Atom.ev])) le_rfl ?_
  simp [argsLmax, Atom.lmax]

end B1

end PlanTwin

end RandomSubcubic

end LinearQuerySynthesis


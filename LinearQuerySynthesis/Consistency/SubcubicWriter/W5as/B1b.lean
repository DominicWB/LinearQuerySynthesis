import LinearQuerySynthesis.Consistency.SubcubicWriter.W5as.B1LeafLib

set_option autoImplicit false

/-!
# B1b: `encSeed_twin` — encoding of `Seed.prog P w e`
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace PlanTwin

namespace B1

open IBC IBC.LP SLC TwinRC HornerTwin GateTwin RecordColumn RecordColumn.Arrays ColumnWords
  ComplexFeedbackInput W5at

namespace B1b

/-! ## `pow2_twin`: computing `2 ^ e` in `O(e + 1)` work -/

def TopIs (m : Mem) (v : ℕ) : Prop :=
  0 < m.heap.length ∧ m.heap.getD (m.heap.length - 1) 0 = (v : ℤ)

/-- At depth 1 (param `0 = e`), inside `.loop (.var 0)`, counter is at level `1`. -/
def doubleStep : LProg :=
  .hlen (.bind .sub (.var 2) (.lit 1) (.hget (.var 3)
    (.bind .add (.var 4) (.var 4) (.push (.var 5)))))

def pow2P : LProg :=
  .seq (.push (.lit 1)) (.seq (.loop (.var 0) doubleStep)
    (.hlen (.bind .sub (.var 1) (.lit 1) (.hget (.var 2) (.out (.var 3))))))

theorem doubleStep_run (a0 a1 : ℤ) (m : Mem) (h0 : 0 < m.heap.length) :
    doubleStep.run [a0, a1] m =
      ⟨m.buf, m.heap ++ [m.heap.getD (m.heap.length - 1) 0 + m.heap.getD (m.heap.length - 1) 0]⟩ := by
  have e1 : (((m.heap.length : ℤ) - 1).toNat) = m.heap.length - 1 := by omega
  simp only [doubleStep, LProg.run, Atom.ev, Op.app, List.getD_cons_succ, List.getD_cons_zero,
    List.cons_append, List.nil_append, e1]

theorem doubleStep_work (a0 a1 : ℤ) (m : Mem) : doubleStep.work [a0, a1] m ≤ 8 := by
  simp [doubleStep, LProg.work]

theorem doubleStep_twin (e : ℕ) :
    IsTwin doubleStep 2 (fun ys m => ∃ t : ℕ, t < e ∧ ys = [(e : ℤ), (t : ℤ)] ∧ TopIs m (2 ^ t))
      (fun _ _ => []) (fun _ => 8) (fun _ => (2 ^ e).size + 2) where
  ws := by simp [doubleStep, LProg.WS, Atom.WS]
  run ys m _ hp := by
    obtain ⟨t, -, rfl, h0, -⟩ := hp
    rw [doubleStep_run _ _ m h0]; simp
  work ys m _ hp := by
    obtain ⟨t, -, rfl, -⟩ := hp
    exact doubleStep_work _ _ m
  fits Z ys m _ hp hB hE hM hb hh := by
    obtain ⟨t, ht, rfl, h0, h1⟩ := hp
    have hZ2 : (2 : ℕ) < 2 ^ Z := by
      have h1s : 0 < (2 ^ e).size := Nat.size_pos.2 (by positivity)
      calc (2 : ℕ) < 2 ^ 2 := by norm_num
        _ ≤ 2 ^ Z := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hlenZ := hM.2.2.2
    have hpow : 2 ^ (t + 1) ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) ht
    have hlt : 2 ^ (t + 1) < 2 ^ Z :=
      lt_of_le_of_lt hpow (lt_of_lt_of_le (Nat.lt_size_self (2 ^ e))
        (Nat.pow_le_pow_right (by norm_num) (by omega)))
    have hF : doubleStep.Fits Z [(e : ℤ), (t : ℤ)] m := by
      have e1 : (((m.heap.length : ℤ) - 1).toNat) = m.heap.length - 1 := by omega
      simp only [doubleStep, LProg.Fits, Atom.ev, Op.app, List.getD_cons_succ,
        List.getD_cons_zero, List.cons_append, List.nil_append, e1, h1]
      refine ⟨by omega, by omega, ?_, by omega⟩
      have e2 : ((2 ^ t : ℕ) : ℤ) + ((2 ^ t : ℕ) : ℤ) = ((2 ^ (t + 1) : ℕ) : ℤ) := by
        rw [pow_succ]; push_cast; ring
      rw [e2, Int.natAbs_natCast]; exact hlt
    exact ⟨hF, memB_run _ _ m (lit_of_lmax _ (by rw [show doubleStep.lmax = 1 from rfl]; omega))
      hE hM hF⟩

theorem pow2_loop_twin (e : ℕ) :
    IsTwin (.loop (.var 0) doubleStep) 1 (fun ys m => ys = [(e : ℤ)] ∧ TopIs m 1)
      (fun _ _ => []) (fun _ => 2 + e * 10) (fun _ => (2 ^ e).size + 2) := by
  refine TW5.loop (.var 0) (by simp [Atom.WS]) (doubleStep_twin e)
    (fun _ _ i m' => TopIs m' (2 ^ i)) (fun _ _ => []) ?_ ?_ ?_ ?_ ?_ rfl
  · rintro xs m _ ⟨rfl, hT⟩; simpa using hT
  · rintro xs m i m' _ ⟨rfl, -⟩ hi hI
    have hie : i < e := by simpa [Atom.ev] using hi
    refine ⟨⟨i, hie, rfl, hI⟩, rfl, ?_⟩
    obtain ⟨h0, h1⟩ := hI
    show TopIs (doubleStep.run [(e : ℤ), (i : ℤ)] m') (2 ^ (i + 1))
    rw [doubleStep_run _ _ m' h0, h1]
    refine ⟨by simp, ?_⟩
    dsimp only
    rw [List.length_append, List.length_singleton, Nat.add_sub_cancel,
      List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self, List.getD_cons_zero]
    rw [pow_succ]; push_cast; ring
  · rintro xs m _ ⟨rfl, -⟩; simp [Atom.ev, List.flatMap_eq_nil_iff]
  · rintro xs m _ ⟨rfl, -⟩; simp [Atom.ev]
  · intro _ _ _ _ _ _; exact le_rfl

theorem pow2_tail_twin (e : ℕ) :
    IsTwin (.hlen (.bind .sub (.var 1) (.lit 1) (.hget (.var 2) (.out (.var 3))))) 1
      (fun ys m => ys = [(e : ℤ)] ∧ TopIs m (2 ^ e))
      (fun _ _ => [((2 ^ e : ℕ) : ℤ)]) (fun _ => 6) (fun _ => (2 ^ e).size + 2) where
  ws := by simp [LProg.WS, Atom.WS]
  run ys m _ hp := by
    obtain ⟨rfl, h0, h1⟩ := hp
    have e1 : (((m.heap.length : ℤ) - 1).toNat) = m.heap.length - 1 := by omega
    simp only [LProg.run, Atom.ev, Op.app, List.getD_cons_succ, List.getD_cons_zero,
      List.cons_append, List.nil_append, e1, h1]
  work ys m _ hp := by
    obtain ⟨rfl, -⟩ := hp
    simp [LProg.work]
  fits Z ys m _ hp hB hE hM hb hh := by
    obtain ⟨rfl, h0, h1⟩ := hp
    have hZ2 : (2 : ℕ) < 2 ^ Z := by
      calc (2 : ℕ) < 2 ^ 2 := by norm_num
        _ ≤ 2 ^ Z := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hlenZ := hM.2.2.2
    have hF : (LProg.hlen (.bind .sub (.var 1) (.lit 1) (.hget (.var 2) (.out (.var 3))))).Fits Z [(e : ℤ)] m := by
      have e1 : (((m.heap.length : ℤ) - 1).toNat) = m.heap.length - 1 := by omega
      simp only [LProg.Fits, Atom.ev, Op.app, List.getD_cons_succ, List.getD_cons_zero,
        List.cons_append, List.nil_append, e1]
      exact ⟨by omega, by omega, by omega⟩
    exact ⟨hF, memB_run _ _ m (lit_of_lmax _ (by
        rw [show (LProg.hlen (.bind .sub (.var 1) (.lit 1) (.hget (.var 2) (.out (.var 3))))).lmax = 1 from rfl]; omega))
      hE hM hF⟩

theorem pow2_twin (e : ℕ) :
    IsTwin pow2P 1 (fun xs _ => xs = [(e : ℤ)]) (fun _ _ => [((2 ^ e : ℕ) : ℤ)])
      (fun _ => 12 * (e + 1)) (fun _ => (2 ^ e).size + 2) := by
  have hpush : IsTwin (.push (.lit 1)) 1 (fun xs _ => xs = [(e : ℤ)]) (fun _ _ => [])
      (fun _ => 2) (fun _ => (2 ^ e).size + 2) :=
    { ws := by simp [LProg.WS, Atom.WS]
      run := fun _ _ _ _ => by simp [LProg.run]
      work := fun _ _ _ _ => by simp [LProg.work]
      fits := fun Z xs m _ _ hB hE hM hb hh => by
        have h1 : (1 : ℕ) < 2 ^ Z := by
          calc (1 : ℕ) < 2 ^ 2 := by norm_num
            _ ≤ 2 ^ Z := Nat.pow_le_pow_right (by norm_num) (by omega)
        have hF : (LProg.push (.lit 1)).Fits Z xs m := by
          simp [LProg.Fits]; omega
        exact ⟨hF, memB_run _ _ m (lit_of_lmax _ (by rw [show (LProg.push (.lit 1)).lmax = 1 from rfl]; exact h1))
          hE hM hF⟩ }
  have hloop_inv : ∀ xs m, xs = [(e : ℤ)] → TopIs m 1 →
      TopIs ((LProg.loop (.var 0) doubleStep).run xs m) (2 ^ e) := by
    rintro _ m rfl hT
    have hstep : ∀ k i m', TopIs m' (2 ^ i) →
        TopIs (iterM (fun t m'' => doubleStep.run [(e : ℤ), (t : ℤ)] m'') i k m') (2 ^ (i + k)) := by
      intro k
      induction k with
      | zero => intro i m' hm'; simpa [iterM] using hm'
      | succ k ih =>
        intro i m' hm'
        rw [iterM]
        obtain ⟨h0, h1⟩ := hm'
        have hnext : TopIs (doubleStep.run [(e : ℤ), (i : ℤ)] m') (2 ^ (i + 1)) := by
          rw [doubleStep_run _ _ _ h0, h1]
          refine ⟨by simp, ?_⟩
          dsimp only
          rw [List.length_append, List.length_singleton, Nat.add_sub_cancel,
            List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self, List.getD_cons_zero, pow_succ]
          push_cast; ring
        have hres := ih (i + 1) _ hnext
        simpa [Nat.add_assoc, Nat.add_comm 1 k] using hres
    simpa [LProg.run, Atom.ev] using hstep e 0 m hT
  have hmid : IsTwin (.seq (.loop (.var 0) doubleStep)
      (.hlen (.bind .sub (.var 1) (.lit 1) (.hget (.var 2) (.out (.var 3)))))) 1
      (fun ys m => ys = [(e : ℤ)] ∧ TopIs m 1)
      (fun _ _ => [((2 ^ e : ℕ) : ℤ)]) (fun _ => 8 + e * 10) (fun _ => (2 ^ e).size + 2) :=
    TW5.weaken (TW5.seq (pow2_loop_twin e) (pow2_tail_twin e)
      (fun xs m _ hp => ⟨hp, hp.1, hloop_inv xs m hp.1 hp.2⟩)
      (fun _ _ _ _ => rfl)) (fun _ _ _ h => h) (fun _ _ _ _ => by simp)
      (fun _ _ _ _ => by omega) (fun _ _ _ _ => by simp)
  refine TW5.weaken (TW5.seq hpush hmid (fun xs m _ hp => ⟨hp, hp, ?_⟩)
      (fun _ _ _ _ => rfl)) (fun _ _ _ h => h) (fun _ _ _ _ => by simp)
      (fun _ _ _ _ => by omega) (fun _ _ _ _ => by simp)
  refine ⟨by simp [LProg.run], ?_⟩
  simp only [LProg.run, Atom.ev, List.length_append, List.length_singleton, Nat.add_sub_cancel]
  rw [List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]
  rfl

/-! ## Pure decomposition of `Seed.prog P w e` -/

theorem encLE_seed (w e l q : ℕ) :
    TwinLX.encLE (.e (Seed.seed w e l q)) =
      [1, ((2 ^ e : ℕ) : ℤ), 0, 0,
       1, 1, 0, 0,
       1, 0, 0, 0,
       1, (l : ℤ), 0, 0,
       3, 0, -1, 0,
       1, (l : ℤ), 0, 0,
       3, 0, -1, 0,
       4, -3, -1, 0,
       3, -6, -1, 0,
       5, -1, ((w - 1 : ℕ) : ℤ), 0,
       2, -9, -1, 0,
       4, -1, ((1 + 2 * l + q : ℕ) : ℤ), 0,
       4, -12, -1, 0,
       6, -1, 0, 0] := by
  simp [Seed.seed, Seed.scale, Seed.delta, Seed.diag, WExp.geZ, TwinLX.encLE, TwinLX.encWE, TwinLX.opd, WExp.size]

theorem encLE_meas_lt (P : Shape) (e l c : ℕ) (hc : c < P.s) :
    TwinLX.encLE (.e (Seed.meas P e l c 0)) ++ TwinLX.encLE (.e (Seed.meas P e l c 1)) =
      [4, ((P.mat l c 0 + 1 : ℕ) : ℤ), ((1 + 2 * c : ℕ) : ℤ), 0,
       4, ((P.mat l c 1 + 1 : ℕ) : ℤ), ((1 + 2 * c + 1 : ℕ) : ℤ), 0,
       3, -2, -1, 0,
       6, -1, 0, 0,
       4, ((P.mat l c 0 + 1 : ℕ) : ℤ), ((1 + 2 * c + 1 : ℕ) : ℤ), 0,
       4, ((P.mat l c 1 + 1 : ℕ) : ℤ), ((1 + 2 * c : ℕ) : ℤ), 0,
       2, -2, -1, 0,
       6, -1, 0, 0] := by
  simp [Seed.meas, hc, SelC.Par.cmulE, Seed.diag, TwinLX.encLE, TwinLX.encWE, TwinLX.opd, WExp.size]

theorem encLE_meas_ge (P : Shape) (e l a : ℕ) :
    TwinLX.encLE (.e (Seed.meas P e l (P.s + a) 0)) ++ TwinLX.encLE (.e (Seed.meas P e l (P.s + a) 1)) =
      [1, ((2 ^ e : ℕ) : ℤ), 0, 0,
       4, -1, ((P.mat l (P.s + a) 0 + 1 : ℕ) : ℤ), 0,
       6, -1, 0, 0,
       1, ((2 ^ e : ℕ) : ℤ), 0, 0,
       4, -1, ((P.mat l (P.s + a) 1 + 1 : ℕ) : ℤ), 0,
       6, -1, 0, 0] := by
  have hge : ¬ (P.s + a < P.s) := by omega
  simp [Seed.meas, hge, Seed.scale, TwinLX.encLE, TwinLX.encWE, TwinLX.opd, WExp.size]

theorem range_mul_flatMap {α : Type} (m n : ℕ) (f : ℕ → List α) :
    (List.range (m * n)).flatMap f =
      (List.range m).flatMap fun i => (List.range n).flatMap fun j => f (i * n + j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, List.range_add, List.flatMap_append, ih, List.range_succ, List.flatMap_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.flatMap_map]

theorem encSeed_eq (P : Shape) (w e : ℕ) :
    TwinLX.encLEs ((Seed.prog P w e).map Refined.LX.LE.e) =
      ((List.range P.s).flatMap fun l =>
        TwinLX.encLE (.e (Seed.seed w e l 0)) ++ TwinLX.encLE (.e (Seed.seed w e l 1))) ++
      ((List.range P.s).flatMap fun l =>
        ((List.range P.s).flatMap fun c =>
          TwinLX.encLE (.e (Seed.meas P e l c 0)) ++ TwinLX.encLE (.e (Seed.meas P e l c 1))) ++
        ((List.range P.k).flatMap fun a =>
          TwinLX.encLE (.e (Seed.meas P e l (P.s + a) 0)) ++ TwinLX.encLE (.e (Seed.meas P e l (P.s + a) 1)))) := by
  unfold Seed.prog
  rw [encLEs_ofFn]
  have hn : P.n = 2 * P.s + P.s * P.stride := rfl
  rw [hn, List.range_add, List.flatMap_append]
  congr 1
  · rw [show 2 * P.s = P.s * 2 by ring, range_mul_flatMap]
    refine List.flatMap_congr fun l hl => ?_
    have hls : l < P.s := List.mem_range.1 hl
    rw [show List.range 2 = [0, 1] from rfl]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
      show l * 2 + 0 = 2 * l + 0 by omega, show l * 2 + 1 = 2 * l + 1 by omega,
      dite_eq_left (show 2 * l + 0 < P.s * 2 + P.s * P.stride by omega),
      dite_eq_left (show 2 * l + 1 < P.s * 2 + P.s * P.stride by omega),
      Seed.seed_ix P hls (by decide : 0 < 2), Seed.seed_ix P hls (by decide : 1 < 2)]
  · rw [List.flatMap_map, range_mul_flatMap]
    refine List.flatMap_congr fun l hl => ?_
    have hls : l < P.s := List.mem_range.1 hl
    have hst : P.stride = P.cols * 2 := by unfold Shape.stride; ring
    rw [hst, range_mul_flatMap]
    have hcols : P.cols = P.s + P.k := rfl
    rw [hcols, List.range_add, List.flatMap_append]
    congr 1
    · refine List.flatMap_congr fun c hc => ?_
      have hcs : c < P.s := List.mem_range.1 hc
      have hcc : c < P.cols := by unfold Shape.cols; omega
      rw [show List.range 2 = [0, 1] from rfl]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      have em0 : 2 * P.s + (l * ((P.s + P.k) * 2) + (c * 2 + 0)) = P.mat l c 0 := by
        unfold Shape.mat Shape.stride Shape.cols; ring
      have em1 : 2 * P.s + (l * ((P.s + P.k) * 2) + (c * 2 + 1)) = P.mat l c 1 := by
        unfold Shape.mat Shape.stride Shape.cols; ring
      have hlt0 : P.mat l c 0 < 2 * P.s + P.s * ((P.s + P.k) * 2) := by
        have := P.mat_lt hls hcc (by decide : 0 < 2); unfold Shape.n Shape.stride Shape.cols at this
        rw [mul_comm 2 (P.s + P.k)] at this; omega
      have hlt1 : P.mat l c 1 < 2 * P.s + P.s * ((P.s + P.k) * 2) := by
        have := P.mat_lt hls hcc (by decide : 1 < 2); unfold Shape.n Shape.stride Shape.cols at this
        rw [mul_comm 2 (P.s + P.k)] at this; omega
      rw [em0, em1, dite_eq_left hlt0, dite_eq_left hlt1,
        Seed.mat_ix P hcc (by decide : 0 < 2), Seed.mat_ix P hcc (by decide : 1 < 2)]
    · rw [List.flatMap_map]
      refine List.flatMap_congr fun a ha => ?_
      have hak : a < P.k := List.mem_range.1 ha
      have hcc : P.s + a < P.cols := by unfold Shape.cols; omega
      rw [show List.range 2 = [0, 1] from rfl]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      have em0 : 2 * P.s + (l * ((P.s + P.k) * 2) + ((P.s + a) * 2 + 0)) = P.mat l (P.s + a) 0 := by
        unfold Shape.mat Shape.stride Shape.cols; ring
      have em1 : 2 * P.s + (l * ((P.s + P.k) * 2) + ((P.s + a) * 2 + 1)) = P.mat l (P.s + a) 1 := by
        unfold Shape.mat Shape.stride Shape.cols; ring
      have hlt0 : P.mat l (P.s + a) 0 < 2 * P.s + P.s * ((P.s + P.k) * 2) := by
        have := P.mat_lt hls hcc (by decide : 0 < 2); unfold Shape.n Shape.stride Shape.cols at this
        rw [mul_comm 2 (P.s + P.k)] at this; omega
      have hlt1 : P.mat l (P.s + a) 1 < 2 * P.s + P.s * ((P.s + P.k) * 2) := by
        have := P.mat_lt hls hcc (by decide : 1 < 2); unfold Shape.n Shape.stride Shape.cols at this
        rw [mul_comm 2 (P.s + P.k)] at this; omega
      rw [em0, em1, dite_eq_left hlt0, dite_eq_left hlt1,
        Seed.mat_ix P hcc (by decide : 0 < 2), Seed.mat_ix P hcc (by decide : 1 < 2)]

/-! ## The program -/

/-- After `matP` of `pow2P`: `0=s, 1=k, 2=w, 3=e, 4=1, 5=h0, 6=a0`.
    `sdSS1` (6 steps → depth 13): `7=2^e, 8=w-1, 9=cols, 10=stride, 11=2s, 12=2s+1`. -/
def sdSS1 : List Stp :=
  [.hg (.var 6), .bd .monus (.var 2) (.lit 1), .bd .add (.var 0) (.var 1),
   .bd .mul (.lit 2) (.var 9), .bd .mul (.lit 2) (.var 0), .bd .add (.var 11) (.lit 1)]

/-- Seed loop `l < s` (counter `13=l`): `14=2l, 15=1+2l, 16=2+2l`. -/
def sdSS2 : List Stp :=
  [.bd .mul (.lit 2) (.var 13), .bd .add (.lit 1) (.var 14), .bd .add (.var 15) (.lit 1)]

def sdSeedOut (dA : Atom) : List Atom :=
  [.lit 1, .var 7, .lit 0, .lit 0,
   .lit 1, .lit 1, .lit 0, .lit 0,
   .lit 1, .lit 0, .lit 0, .lit 0,
   .lit 1, .var 13, .lit 0, .lit 0,
   .lit 3, .lit 0, .lit (-1), .lit 0,
   .lit 1, .var 13, .lit 0, .lit 0,
   .lit 3, .lit 0, .lit (-1), .lit 0,
   .lit 4, .lit (-3), .lit (-1), .lit 0,
   .lit 3, .lit (-6), .lit (-1), .lit 0,
   .lit 5, .lit (-1), .var 8, .lit 0,
   .lit 2, .lit (-9), .lit (-1), .lit 0,
   .lit 4, .lit (-1), dA, .lit 0,
   .lit 4, .lit (-12), .lit (-1), .lit 0,
   .lit 6, .lit (-1), .lit 0, .lit 0]

def sdSeedBody : LProg :=
  chain sdSS2 (.seq (outsP (sdSeedOut (.var 15))) (outsP (sdSeedOut (.var 16))))

/-- Matrix outer loop `l < s` (counter `13=l`): `14=l*stride, 15=2s+1+l*stride`. -/
def sdSS3 : List Stp :=
  [.bd .mul (.var 13) (.var 10), .bd .add (.var 12) (.var 14)]

/-- Inner `c < s` (counter `16=c`): `17=2c, 18=m0, 19=m1, 20=d0, 21=d1`. -/
def sdSS4 : List Stp :=
  [.bd .mul (.lit 2) (.var 16), .bd .add (.var 15) (.var 17), .bd .add (.var 18) (.lit 1),
   .bd .add (.lit 1) (.var 17), .bd .add (.var 20) (.lit 1)]

def sdMatOut1 : List Atom :=
  [.lit 4, .var 18, .var 20, .lit 0,
   .lit 4, .var 19, .var 21, .lit 0,
   .lit 3, .lit (-2), .lit (-1), .lit 0,
   .lit 6, .lit (-1), .lit 0, .lit 0,
   .lit 4, .var 18, .var 21, .lit 0,
   .lit 4, .var 19, .var 20, .lit 0,
   .lit 2, .lit (-2), .lit (-1), .lit 0,
   .lit 6, .lit (-1), .lit 0, .lit 0]

def sdMatBody1 : LProg := chain sdSS4 (outsP sdMatOut1)

/-- Inner `a < k` (counter `16=a`): `17=s+a, 18=2(s+a), 19=m0, 20=m1`. -/
def sdSS5 : List Stp :=
  [.bd .add (.var 0) (.var 16), .bd .mul (.lit 2) (.var 17),
   .bd .add (.var 15) (.var 18), .bd .add (.var 19) (.lit 1)]

def sdMatOut2 : List Atom :=
  [.lit 1, .var 7, .lit 0, .lit 0,
   .lit 4, .lit (-1), .var 19, .lit 0,
   .lit 6, .lit (-1), .lit 0, .lit 0,
   .lit 1, .var 7, .lit 0, .lit 0,
   .lit 4, .lit (-1), .var 20, .lit 0,
   .lit 6, .lit (-1), .lit 0, .lit 0]

def sdMatBody2 : LProg := chain sdSS5 (outsP sdMatOut2)

def sdMatBody : LProg :=
  chain sdSS3 (.seq (.loop (.var 0) sdMatBody1) (.loop (.var 1) sdMatBody2))

def encSeedP : LProg :=
  matP 4 (shiftP (pow2P.call 1 4 [.var 3]) 4 1)
    (chain sdSS1 (.seq (.loop (.var 0) sdSeedBody) (.loop (.var 0) sdMatBody)))

theorem sdSeedBody_ws : sdSeedBody.WS 14 :=
  chain_ws 14 sdSS2 _ (by simp [sdSS2, cWS, Stp.WS, Atom.WS])
    ⟨by simp [sdSS2, sdSeedOut, outsP, LProg.WS, Atom.WS],
     by simp [sdSS2, sdSeedOut, outsP, LProg.WS, Atom.WS]⟩

theorem sdMatBody1_ws : sdMatBody1.WS 17 :=
  chain_ws 17 sdSS4 _ (by simp [sdSS4, cWS, Stp.WS, Atom.WS])
    (by simp [sdSS4, sdMatOut1, outsP, LProg.WS, Atom.WS])

theorem sdMatBody2_ws : sdMatBody2.WS 17 :=
  chain_ws 17 sdSS5 _ (by simp [sdSS5, cWS, Stp.WS, Atom.WS])
    (by simp [sdSS5, sdMatOut2, outsP, LProg.WS, Atom.WS])

theorem sdMatBody_ws : sdMatBody.WS 14 :=
  chain_ws 14 sdSS3 _ (by simp [sdSS3, cWS, Stp.WS, Atom.WS])
    ⟨⟨by simp [sdSS3, Atom.WS], sdMatBody1_ws⟩, ⟨by simp [sdSS3, Atom.WS], sdMatBody2_ws⟩⟩

set_option maxHeartbeats 800000 in
theorem encSeed_PT (P : Shape) (w e : ℕ) :
    PT encSeedP 4 [(P.s : ℤ), (P.k : ℤ), (w : ℤ), (e : ℤ)] (fun _ => True)
      (TwinLX.encLEs ((Seed.prog P w e).map Refined.LX.LE.e))
      (12 * (e + 1) + 7 * 1 + (7 + ((2 + P.s * (227 + 2)) +
        (2 + P.s * ((2 + ((2 + P.s * (69 + 2)) + (2 + P.k * (52 + 2)))) + 2)))) + 10)
      (((P.s + P.k + 1) ^ 2 + w + 2 ^ e).size + 20) := by
  set M := (P.s + P.k + 1) ^ 2 + w + 2 ^ e with hM
  set BF := M.size + 20 with hBF
  have hBF20 : 20 ≤ BF := by omega
  have hfit : ∀ (v Z : ℕ), v ≤ 8 * M + 20 → BF ≤ Z → ((v : ℕ) : ℤ).natAbs < 2 ^ Z := by
    intro v Z hv hZ
    have hpow : 8 * M + 20 < 2 ^ (M.size + 5) := by
      have hm : M < 2 ^ M.size := Nat.lt_size_self M
      have h32 : 2 ^ (M.size + 5) = 2 ^ M.size * 32 := by rw [pow_add]; norm_num
      omega
    rw [Int.natAbs_natCast]
    exact lt_of_le_of_lt hv (lt_of_lt_of_le hpow (Nat.pow_le_pow_right (by norm_num) (by omega)))
  have hSK_sq : (P.s + P.k + 1) ^ 2 = (P.s + P.k + 1) * (P.s + P.k + 1) := sq _
  have hSK_le : P.s + P.k + 1 ≤ (P.s + P.k + 1) ^ 2 := by
    rw [hSK_sq]; exact Nat.le_mul_of_pos_left _ (by omega)
  have hSK_M : (P.s + P.k + 1) ^ 2 ≤ M := by
    rw [hM]; exact le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  have hW_M : w ≤ M := by
    rw [hM]; exact le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)
  have hpow_call : PT (pow2P.call 1 4 [.var 3]) 4 [(P.s : ℤ), (P.k : ℤ), (w : ℤ), (e : ℤ)]
      (fun _ => True) [((2 ^ e : ℕ) : ℤ)] (12 * (e + 1)) BF :=
    PT.call (pow2_twin e) [.var 3] rfl (by simp [Atom.WS])
      (fun _ _ => by simp [argVals, Atom.ev]) _ (fun _ _ => rfl) _ BF le_rfl
      (by
        have hs : (2 ^ e).size ≤ M.size := size_mono (by rw [hM]; omega)
        simp [TW5.argsLmax, Atom.lmax]; omega)
  refine PT.letB hmp_true hpow_call fun h0 a0 => ?_
  set P1 : Mem → Prop := fun m => True ∧ HeapAt m a0 [((2 ^ e : ℕ) : ℤ)] with hP1
  have hP1H : HMP P1 := hmp_and hmp_true (hmp_heapAt _ _)
  set X13 : List ℤ := [(P.s : ℤ), (P.k : ℤ), (w : ℤ), (e : ℤ), 1, (h0 : ℤ), (a0 : ℤ),
    ((2 ^ e : ℕ) : ℤ), ((w - 1 : ℕ) : ℤ), (P.cols : ℤ), (P.stride : ℤ),
    ((2 * P.s : ℕ) : ℤ), ((2 * P.s + 1 : ℕ) : ℤ)] with hX13
  have hloop1 : PT (.loop (.var 0) sdSeedBody) 13 X13 P1
      ((List.range P.s).flatMap fun l =>
        TwinLX.encLE (.e (Seed.seed w e l 0)) ++ TwinLX.encLE (.e (Seed.seed w e l 1)))
      (2 + P.s * (227 + 2)) BF := by
    refine PT.loop hP1H P.s (.var 0) (by simp [Atom.WS]) rfl (by simp [hX13]) (by simp [hX13, Atom.ev])
      sdSeedBody_ws _ 227 BF fun l hl => ?_
    set X17 := X13 ++ [(l : ℤ)] ++ [((2 * l : ℕ) : ℤ), ((1 + 2 * l : ℕ) : ℤ), ((1 + 2 * l + 1 : ℕ) : ℤ)]
    have ho0 : PT (outsP (sdSeedOut (.var 15))) (14 + sdSS2.length) X17 P1
        (TwinLX.encLE (.e (Seed.seed w e l 0))) (2 * 56) BF :=
      PT.outs _ (by simp [sdSeedOut, sdSS2, Atom.WS]) BF (by simp [sdSeedOut, Atom.lmax]; omega) _
        (by simp [sdSeedOut, Atom.ev, X17, hX13, encLE_seed])
    have ho1 : PT (outsP (sdSeedOut (.var 16))) (14 + sdSS2.length) X17 P1
        (TwinLX.encLE (.e (Seed.seed w e l 1))) (2 * 56) BF :=
      PT.outs _ (by simp [sdSeedOut, sdSS2, Atom.WS]) BF (by simp [sdSeedOut, Atom.lmax]; omega) _
        (by simp [sdSeedOut, Atom.ev, X17, hX13, encLE_seed])
    have hseq := PT.seq hP1H ho0 ho1
    rw [max_self] at hseq
    refine (PT.chain hseq (by simp [sdSS2, cWS, Stp.WS, Atom.WS]) (fun _ _ => ?_)
      (fun Z m _ hZ _ _ => ?_)).mono (fun _ h => h) rfl (by simp [cCost, sdSS2, Stp.cost]) le_rfl
    · simp [cEnv, sdSS2, Stp.val, Atom.ev, Op.app, X17, hX13]
    · refine cOK_of_env sdSS2 _ (by simp [sdSS2]) ?_
      have he : cEnv m sdSS2 (X13 ++ [(l : ℤ)]) = X17 := by
        simp [cEnv, sdSS2, Stp.val, Atom.ev, Op.app, X17, hX13]
      rw [he, List.drop_left]
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> exact hfit _ Z (by omega) hZ
  have hloop2 : PT (.loop (.var 0) sdMatBody) 13 X13 P1
      ((List.range P.s).flatMap fun l =>
        ((List.range P.s).flatMap fun c =>
          TwinLX.encLE (.e (Seed.meas P e l c 0)) ++ TwinLX.encLE (.e (Seed.meas P e l c 1))) ++
        ((List.range P.k).flatMap fun a =>
          TwinLX.encLE (.e (Seed.meas P e l (P.s + a) 0)) ++ TwinLX.encLE (.e (Seed.meas P e l (P.s + a) 1))))
      (2 + P.s * ((2 + ((2 + P.s * (69 + 2)) + (2 + P.k * (52 + 2)))) + 2)) BF := by
    refine PT.loop hP1H P.s (.var 0) (by simp [Atom.WS]) rfl (by simp [hX13]) (by simp [hX13, Atom.ev])
      sdMatBody_ws _ (2 + ((2 + P.s * (69 + 2)) + (2 + P.k * (52 + 2)))) BF fun l hl => ?_
    set rB := 2 * P.s + 1 + l * P.stride with hrB
    set X16 := X13 ++ [(l : ℤ)] ++ [((l * P.stride : ℕ) : ℤ), (rB : ℤ)] with hX16
    have hrB_le : rB + P.stride ≤ 4 * M := by
      have h1 : (l + 1) * P.stride ≤ 2 * (P.s + P.k + 1) ^ 2 := by
        rw [hSK_sq]; unfold Shape.stride Shape.cols; nlinarith
      rw [hrB]; unfold Shape.stride Shape.cols at *; nlinarith
    have hin1 : PT (.loop (.var 0) sdMatBody1) 16 X16 P1
        ((List.range P.s).flatMap fun c =>
          TwinLX.encLE (.e (Seed.meas P e l c 0)) ++ TwinLX.encLE (.e (Seed.meas P e l c 1)))
        (2 + P.s * (69 + 2)) BF := by
      refine PT.loop hP1H P.s (.var 0) (by simp [Atom.WS]) rfl (by simp [hX16, hX13])
        (by simp [hX16, hX13, Atom.ev]) sdMatBody1_ws _ 69 BF fun c hc => ?_
      have hm0 : rB + 2 * c = P.mat l c 0 + 1 := by rw [hrB]; unfold Shape.mat; omega
      have hm1 : rB + 2 * c + 1 = P.mat l c 1 + 1 := by rw [hrB]; unfold Shape.mat; omega
      set X22 := X16 ++ [(c : ℤ)] ++ [((2 * c : ℕ) : ℤ), ((P.mat l c 0 + 1 : ℕ) : ℤ),
        ((P.mat l c 1 + 1 : ℕ) : ℤ), ((1 + 2 * c : ℕ) : ℤ), ((1 + 2 * c + 1 : ℕ) : ℤ)]
      have hout : PT (outsP sdMatOut1) (17 + sdSS4.length) X22 P1
          (TwinLX.encLE (.e (Seed.meas P e l c 0)) ++ TwinLX.encLE (.e (Seed.meas P e l c 1))) (2 * 32) BF :=
        PT.outs _ (by simp [sdMatOut1, sdSS4, Atom.WS]) BF (by simp [sdMatOut1, Atom.lmax]; omega) _
          (by simp [sdMatOut1, Atom.ev, X22, hX16, hX13, encLE_meas_lt P e l c hc])
      refine (PT.chain hout (by simp [sdSS4, cWS, Stp.WS, Atom.WS]) (fun _ _ => ?_)
        (fun Z m _ hZ _ _ => ?_)).mono (fun _ h => h) rfl (by simp [cCost, sdSS4, Stp.cost]) le_rfl
      · simp [cEnv, sdSS4, Stp.val, Atom.ev, Op.app, X22, hX16, hX13]; omega
      · refine cOK_of_env sdSS4 _ (by simp [sdSS4]) ?_
        have he : cEnv m sdSS4 (X16 ++ [(c : ℤ)]) = X22 := by
          simp [cEnv, sdSS4, Stp.val, Atom.ev, Op.app, X22, hX16, hX13]; omega
        rw [he, List.drop_left]
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl
        · exact hfit _ Z (by omega) hZ
        · exact hfit _ Z (by unfold Shape.stride Shape.cols at hrB_le; omega) hZ
        · exact hfit _ Z (by unfold Shape.stride Shape.cols at hrB_le; omega) hZ
        · exact hfit _ Z (by omega) hZ
        · exact hfit _ Z (by omega) hZ
    have hin2 : PT (.loop (.var 1) sdMatBody2) 16 X16 P1
        ((List.range P.k).flatMap fun a =>
          TwinLX.encLE (.e (Seed.meas P e l (P.s + a) 0)) ++ TwinLX.encLE (.e (Seed.meas P e l (P.s + a) 1)))
        (2 + P.k * (52 + 2)) BF := by
      refine PT.loop hP1H P.k (.var 1) (by simp [Atom.WS]) rfl (by simp [hX16, hX13])
        (by simp [hX16, hX13, Atom.ev]) sdMatBody2_ws _ 52 BF fun a ha => ?_
      have hm0 : rB + 2 * (P.s + a) = P.mat l (P.s + a) 0 + 1 := by rw [hrB]; unfold Shape.mat; omega
      have hm1 : rB + 2 * (P.s + a) + 1 = P.mat l (P.s + a) 1 + 1 := by rw [hrB]; unfold Shape.mat; omega
      set X21 := X16 ++ [(a : ℤ)] ++ [((P.s + a : ℕ) : ℤ), ((2 * (P.s + a) : ℕ) : ℤ),
        ((P.mat l (P.s + a) 0 + 1 : ℕ) : ℤ), ((P.mat l (P.s + a) 1 + 1 : ℕ) : ℤ)]
      have hout : PT (outsP sdMatOut2) (17 + sdSS5.length) X21 P1
          (TwinLX.encLE (.e (Seed.meas P e l (P.s + a) 0)) ++ TwinLX.encLE (.e (Seed.meas P e l (P.s + a) 1)))
          (2 * 24) BF :=
        PT.outs _ (by simp [sdMatOut2, sdSS5, Atom.WS]) BF (by simp [sdMatOut2, Atom.lmax]; omega) _
          (by simp [sdMatOut2, Atom.ev, X21, hX16, hX13, encLE_meas_ge P e l a])
      refine (PT.chain hout (by simp [sdSS5, cWS, Stp.WS, Atom.WS]) (fun _ _ => ?_)
        (fun Z m _ hZ _ _ => ?_)).mono (fun _ h => h) rfl (by simp [cCost, sdSS5, Stp.cost]) le_rfl
      · simp [cEnv, sdSS5, Stp.val, Atom.ev, Op.app, X21, hX16, hX13]; omega
      · refine cOK_of_env sdSS5 _ (by simp [sdSS5]) ?_
        have he : cEnv m sdSS5 (X16 ++ [(a : ℤ)]) = X21 := by
          simp [cEnv, sdSS5, Stp.val, Atom.ev, Op.app, X21, hX16, hX13]; omega
        rw [he, List.drop_left]
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact hfit _ Z (by omega) hZ
        · exact hfit _ Z (by omega) hZ
        · exact hfit _ Z (by unfold Shape.stride Shape.cols at hrB_le; omega) hZ
        · exact hfit _ Z (by unfold Shape.stride Shape.cols at hrB_le; omega) hZ
    have hseq := PT.seq hP1H hin1 hin2
    rw [max_self] at hseq
    refine (PT.chain hseq (by simp [sdSS3, cWS, Stp.WS, Atom.WS]) (fun _ _ => ?_)
      (fun Z m _ hZ _ _ => ?_)).mono (fun _ h => h) rfl (by simp [cCost, sdSS3, Stp.cost]) le_rfl
    · simp [cEnv, sdSS3, Stp.val, Atom.ev, Op.app, hX16, hX13, hrB]
    · refine cOK_of_env sdSS3 _ (by simp [sdSS3]) ?_
      have he : cEnv m sdSS3 (X13 ++ [(l : ℤ)]) = X16 := by
        simp [cEnv, sdSS3, Stp.val, Atom.ev, Op.app, hX16, hX13, hrB]
      rw [he, List.drop_left]
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact hfit _ Z (by omega) hZ
      · exact hfit _ Z (by omega) hZ
  have hbody := PT.seq hP1H hloop1 hloop2
  rw [max_self] at hbody
  refine (PT.chain hbody (by simp [sdSS1, cWS, Stp.WS, Atom.WS]) (fun m hm => ?_)
    (fun Z m hm hZ _ _ => ?_)).mono (fun _ h => h) (encSeed_eq P w e).symm (by simp [cCost, sdSS1, Stp.cost]) le_rfl
  · have hget : m.heap.getD a0 0 = ((2 ^ e : ℕ) : ℤ) := by
      have := hm.2.2 0 (by simp)
      simpa using this
    simp only [cEnv, sdSS1, Stp.val, Atom.ev, Op.app, hX13,
      List.getD_cons_succ, List.getD_cons_zero, List.cons_append, List.nil_append, Int.toNat_natCast, hget,
      List.length_singleton, Nat.cast_one, Shape.cols, Shape.stride, List.cons.injEq, true_and, and_true]
    refine ⟨by omega, by push_cast; ring, by push_cast; ring, by push_cast; ring, by push_cast; ring⟩
  · have hget : m.heap.getD a0 0 = ((2 ^ e : ℕ) : ℤ) := by
      have := hm.2.2 0 (by simp)
      simpa using this
    have hlt : a0 < m.heap.length := by have := hm.2.1; simp at this; omega
    simp only [cOK, sdSS1, Stp.OK, Stp.val, Atom.ev, Op.app,
      List.getD_cons_succ, List.getD_cons_zero, List.cons_append, List.nil_append, Int.toNat_natCast, hget,
      and_true]
    refine ⟨hlt, ?_, ?_, ?_, ?_, ?_⟩
    · have : max ((w : ℤ) - 1) 0 = ((w - 1 : ℕ) : ℤ) := by omega
      rw [this]; exact hfit (w - 1) Z (by omega) hZ
    · have : ((P.s : ℤ) + (P.k : ℤ)) = ((P.s + P.k : ℕ) : ℤ) := by push_cast; ring
      rw [this]; exact hfit _ Z (by omega) hZ
    · have : (2 : ℤ) * ((P.s : ℤ) + (P.k : ℤ)) = ((2 * (P.s + P.k) : ℕ) : ℤ) := by push_cast; ring
      rw [this]; exact hfit _ Z (by omega) hZ
    · have : (2 : ℤ) * (P.s : ℤ) = ((2 * P.s : ℕ) : ℤ) := by push_cast; ring
      rw [this]; exact hfit _ Z (by omega) hZ
    · have : (2 : ℤ) * (P.s : ℤ) + 1 = ((2 * P.s + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [this]; exact hfit _ Z (by omega) hZ

end B1b

/-- **The seed program** `Seed.prog P w e`, encoded for the word compiler. -/
theorem encSeed_twin : ∃ (T : LProg) (c : ℕ), ∀ (P : RecordColumn.Shape) (w e : ℕ),
    IsTwin T 4 (fun xs _ => xs = [(P.s : ℤ), (P.k : ℤ), (w : ℤ), (e : ℤ)])
      (fun _ _ => TwinLX.encLEs ((Seed.prog P w e).map Refined.LX.LE.e))
      (fun _ => c * ((P.s + P.k + 1) ^ 2 + e))
      (fun _ => ((P.s + P.k + 1) ^ 2 + w + 2 ^ e).size + c) := by
  refine ⟨B1b.encSeedP, 400, fun P w e => ?_⟩
  refine TW5.weaken (B1b.encSeed_PT P w e) (fun _ _ _ h => ⟨h, trivial⟩) (fun _ _ _ _ => rfl)
    (fun _ _ _ _ => ?_) (fun _ _ _ _ => ?_)
  · have hsq : (P.s + P.k + 1) ^ 2 = (P.s + P.k + 1) * (P.s + P.k + 1) := sq _
    rw [hsq]; nlinarith
  · omega

end B1

end PlanTwin

end RandomSubcubic

end LinearQuerySynthesis

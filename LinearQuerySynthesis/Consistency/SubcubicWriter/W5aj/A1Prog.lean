import LinearQuerySynthesis.Consistency.SubcubicWriter.W5u.Kit
import LinearQuerySynthesis.Consistency.UniformQGen.TW7.CfGen

set_option autoImplicit false

/-!
The phase block `(phS b).full` of the column part is `qG ++ phase.gates` (`ZPhase.record`):
the public division of the register word (`WiredPhaseQuot.gates b d m reg`) and the phase circuit of
the layout `⟨K, L, s, P, zBits, b + |qG|, 0, numberPin K L qr⟩`. The program `preP` computes, from the
27 parameters `partArgs`, every number the two twins need and leaves on the heap the register word,
the quotient gates `qG` and the quotient's low digits `qr`:
* the divisor `m = card i · (2 S)² ((L+1) dim i)`, `S = 2^(2K₁+K₂) Q` (`mval`, one power twin);
* the quotient width `d = max (max W (K (L+1))) (size m) + 1` (`size m` by `clog_twin`);
* the Horner offset `t = zBits - (2K + 11 + clog 2 s)` (so that `phaseBits s K t = zBits`);
* the base `b + |qG|` of the phase circuit.
`pre_pt` is its twin at one argument list (`PT`), for any body; the work is charged per step
(`8 U + 20` per step, `U` a bound of every inner work and length).
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace ColTwin

namespace A1

open IBC IBC.LP IBC.LP.TW5 TwinRC

/-! ## The numbers -/

/-- The register word of the state of level `i + 1`: wires `2 + W + u`, `u < W`. -/
def regL (W : ℕ) : List ℕ := (List.range W).map fun u => 2 + W + u

/-- The divisor `card i · ((2S)(2S)((L+1) dim i))`, `S = 2^(2K₁+K₂) Q`. -/
def mval (K₁ K₂ Q L dI cI : ℕ) : ℕ :=
  cI * ((2 ^ (K₁ * 2 + K₂) * Q * 2) * (2 ^ (K₁ * 2 + K₂) * Q * 2) * ((L + 1) * dI))

/-- The quotient width `max (max W (K (L+1))) (size m) + 1`. -/
def dval (W K L m : ℕ) : ℕ := max (max W (K * (L + 1))) m.size + 1

/-- The Horner offset of the phase layout. -/
def tval (K e s : ℕ) : ℕ := e - (K * 2 + 11 + Nat.clog 2 s)

/-! ## The program -/

/-- The register word (at depth 61: `W` at level 19, `W + 2` at level 60). -/
def regP : LProg := .loop (.var 19) (.bind .add (.var 60) (.var 61) (outs [.var 62]))

/-- **The prefix.** Levels `27 … 71`, then `body` (see `ext`). -/
def preP (Tq Tqr body : LProg) : LProg :=
  .bind .mul (.var 5) (.lit 2) <|
  .bind .add (.var 27) (.var 6) <|
  matP 29 (shiftP (CfP.powP.call 2 29 [.lit 2, .var 28]) 29 1) <|
  .hget (.var 31) <|
  .bind .mul (.var 32) (.var 7) <|
  .bind .mul (.var 33) (.lit 2) <|
  .bind .mul (.var 34) (.var 34) <|
  .bind .add (.var 3) (.lit 1) <|
  .bind .mul (.var 36) (.var 15) <|
  .bind .mul (.var 35) (.var 37) <|
  .bind .mul (.var 22) (.var 38) <|
  .bind .add (.var 39) (.lit 1) <|
  .bind .add (.var 20) (.lit 1) <|
  matP 42 (shiftP (CfP.clogP.call 2 42 [.var 40, .var 41]) 42 1) <|
  .hget (.var 44) <|
  .bind .mul (.var 4) (.var 36) <|
  .bind .monus (.var 46) (.var 19) <|
  .bind .add (.var 19) (.var 47) <|
  .bind .monus (.var 45) (.var 48) <|
  .bind .add (.var 48) (.var 49) <|
  .bind .add (.var 50) (.lit 1) <|
  matP 52 (shiftP (CfP.clogP.call 2 52 [.var 13, .var 12]) 52 1) <|
  .hget (.var 54) <|
  .bind .mul (.var 4) (.lit 2) <|
  .bind .add (.var 56) (.lit 11) <|
  .bind .add (.var 57) (.var 55) <|
  .bind .sub (.var 12) (.var 58) <|
  .bind .add (.var 19) (.lit 2) <|
  matP 61 (shiftP regP 61 1) <|
  matP 64 (shiftP (Tq.call 5 64 [.var 26, .var 51, .var 39, .var 63, .var 19]) 64 1) <|
  .bind .div (.var 64) (.lit 3) <|
  .bind .add (.var 26) (.var 67) <|
  matP 69 (shiftP (Tqr.call 4 69 [.var 26, .var 51, .var 39, .var 46]) 69 1) <|
  body

/-! ## Helpers -/

theorem pt_congrL {P : LProg} {L L' : List ℤ} {Q : Mem → Prop} {o : List ℤ} {W B : ℕ}
    (h : PT P L Q o W B) (e : L = L') : PT P L' Q o W B := e ▸ h

theorem heap_read {m : Mem} {a : ℕ} {v : List ℤ} (h : HeapAt m a v) {j : ℕ} (hj : j < v.length) :
    m.heap.getD (a + j) 0 = v.getD j 0 ∧ a + j < m.heap.length :=
  ⟨h.2 j hj, by have := h.1; omega⟩

/--  The output of a twin is at most its work (`twin_out_len`). -/
theorem out_le_work {T : LProg} {k : ℕ} {pre : List ℤ → Mem → Prop} {out : List ℤ → Mem → List ℤ}
    {W B : List ℤ → ℕ} (h : IsTwin T k pre out W B) {xs : List ℤ} {m : Mem} (hk : xs.length = k)
    (hp : pre xs m) : (out xs m).length ≤ W xs := by
  have h1 := run_len_work T xs m
  have h2 := h.work xs m hk hp
  rw [h.run xs m hk hp, List.length_append] at h1
  omega

theorem flatMap_single_map (W : ℕ) (f : ℕ → ℤ) :
    (List.range W).flatMap (fun u => [f u]) = (List.range W).map f := by
  induction W with
  | zero => rfl
  | succ W ih => simp [List.range_succ, List.flatMap_append, ih]

theorem encL_regL (W : ℕ) :
    encL (regL W) = (List.range W).flatMap fun u => [((2 + W + u : ℕ) : ℤ)] := by
  rw [flatMap_single_map]
  simp [encL, regL, List.map_map, Function.comp_def]

theorem size_eq_clog (m : ℕ) : m.size = Nat.clog 2 (m + 1) := by
  apply le_antisymm
  · rw [Nat.size_le]
    have := Nat.le_pow_clog (by norm_num : 1 < 2) (m + 1)
    omega
  · rw [Nat.clog_le_iff_le_pow (by norm_num)]
    exact Nat.lt_size_self m

theorem vlt {V Bf : ℕ} (hVf : ∀ Z, Bf ≤ Z → V < 2 ^ Z) (Z : ℕ) (hZ : Bf ≤ Z) (n : ℕ) (hn : n ≤ V) :
    ((n : ℤ)).natAbs < 2 ^ Z := by
  rw [Int.natAbs_natCast]; exact lt_of_le_of_lt hn (hVf Z hZ)

/-- The values of levels `27 … 71` of `preP`. -/
def extL (K₁ K₂ Q L dI cI D W K e s b a1 a2 a3 aR aG aQ : ℕ) : List ℤ :=
  let y := K₁ * 2 + K₂
  let pw := 2 ^ y
  let S := pw * Q
  let S2 := S * 2
  let sq := S2 * S2
  let ld := (L + 1) * dI
  let low := sq * ld
  let m := cI * low
  let B := K * (L + 1)
  let cs := Nat.clog 2 s
  let g := (encGtL (WiredPhaseQuot.gates b (dval W K L m) m (regL W))).length
  let r := (encL (WiredPhaseQuot.refs b (dval W K L m) m B (regL W))).length
  [((K₁ * 2 : ℕ) : ℤ), ((y : ℕ) : ℤ), ((1 : ℕ) : ℤ), ((a1 + 1 : ℕ) : ℤ), ((a1 : ℕ) : ℤ),
   ((pw : ℕ) : ℤ), ((S : ℕ) : ℤ), ((S2 : ℕ) : ℤ), ((sq : ℕ) : ℤ), ((L + 1 : ℕ) : ℤ), ((ld : ℕ) : ℤ),
   ((low : ℕ) : ℤ), ((m : ℕ) : ℤ), ((m + 1 : ℕ) : ℤ), ((D + 1 : ℕ) : ℤ),
   ((2 : ℕ) : ℤ), ((a2 + 2 : ℕ) : ℤ), ((a2 : ℕ) : ℤ), ((m.size : ℕ) : ℤ), ((B : ℕ) : ℤ),
   ((B - W : ℕ) : ℤ), ((W + (B - W) : ℕ) : ℤ), ((m.size - (W + (B - W)) : ℕ) : ℤ),
   ((W + (B - W) + (m.size - (W + (B - W))) : ℕ) : ℤ), ((dval W K L m : ℕ) : ℤ),
   ((2 : ℕ) : ℤ), ((a3 + 2 : ℕ) : ℤ), ((a3 : ℕ) : ℤ), ((cs : ℕ) : ℤ), ((K * 2 : ℕ) : ℤ),
   ((K * 2 + 11 : ℕ) : ℤ), ((K * 2 + 11 + cs : ℕ) : ℤ), ((tval K e s : ℕ) : ℤ), ((W + 2 : ℕ) : ℤ),
   (((encL (regL W)).length : ℕ) : ℤ), ((aR + (encL (regL W)).length : ℕ) : ℤ), ((aR : ℕ) : ℤ), ((g : ℕ) : ℤ), ((aG + g : ℕ) : ℤ), ((aG : ℕ) : ℤ),
   ((g / 3 : ℕ) : ℤ), ((b + g / 3 : ℕ) : ℤ), ((r : ℕ) : ℤ), ((aQ + r : ℕ) : ℤ), ((aQ : ℕ) : ℤ)]

/-- The first 27 levels: the parameters (the ones `preP` reads are named). -/
def L0 (x0 x1 x2 x8 x9 x10 x11 x14 x16 x17 x18 x21 x23 x24 x25 : ℤ) (L K K₁ K₂ Q e s dI W D cI b : ℕ) :
    List ℤ :=
  [x0, x1, x2, (L : ℤ), (K : ℤ), (K₁ : ℤ), (K₂ : ℤ), (Q : ℤ), x8, x9, x10, x11, (e : ℤ), (s : ℤ), x14,
    (dI : ℤ), x16, x17, x18, (W : ℤ), (D : ℤ), x21, (cI : ℤ), x23, x24, x25, (b : ℤ)]

theorem extL_length (K₁ K₂ Q L dI cI D W K e s b a1 a2 a3 aR aG aQ : ℕ) :
    (extL K₁ K₂ Q L dI cI D W K e s b a1 a2 a3 aR aG aQ).length = 45 := rfl

/-- `pt_mat_w5u` with the depth as a numeral. -/
theorem pt_mat' {L : List ℤ} {Q : Mem → Prop} {T body : LProg} {v o : List ℤ} {WT BT WB BB k : ℕ}
    (hk : L.length = k) (hQ : HMono Q) (hT : PT T L Q v WT BT)
    (hb : ∀ a : ℕ, PT body (L ++ [(v.length : ℤ), ((a + v.length : ℕ) : ℤ), (a : ℤ)])
      (fun m => Q m ∧ HeapAt m a v) o WB BB) :
    PT (matP k (shiftP T k 1) body) L Q o (WT + 7 * v.length + WB + 10) (max BT BB) := by
  subst hk; exact pt_mat_w5u hQ hT hb

/-- `pt_call_w5u` with the depth as a numeral. -/
theorem pt_call' {L : List ℤ} {Q : Mem → Prop} {k' d : ℕ} {T : LProg} {preT : List ℤ → Mem → Prop}
    {outT : List ℤ → Mem → List ℤ} {WT BT : List ℤ → ℕ} {o : List ℤ} (hd : L.length = d)
    (h : IsTwin T k' preT outT WT BT) (args : List Atom) (hk : args.length = k')
    (hargs : ∀ a ∈ args, a.WS d) (hpre : ∀ m, Q m → preT (argVals L args) m)
    (hout : ∀ m, Q m → outT (argVals L args) m = o) :
    PT (T.call k' d args) L Q o (WT (argVals L args)) (max (BT (argVals L args)) (argsLmax args)) := by
  subst hd; exact pt_call_w5u h args hk hargs hpre hout

/-- `HMono` of a conjunction of heap facts after `True`. -/
syntax "hmono_tac" : tactic
macro_rules
  | `(tactic| hmono_tac) =>
    `(tactic| first | exact hmono_true | exact hmono_and (by hmono_tac) (hmono_heapAt _ _))

theorem ws_var {L : List ℤ} {k i : ℕ} (hL : L.length = k) (h : i < k) : (Atom.var i).WS L.length := by
  rw [hL]; exact h

end A1

end ColTwin

end RandomSubcubic

end LinearQuerySynthesis

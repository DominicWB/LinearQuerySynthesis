import LinearQuerySynthesis.Consistency.TerminalRows.TwinLX.P_TW19PassA
import LinearQuerySynthesis.Consistency.TerminalRows.TwinLX.P_TW19Rv
import LinearQuerySynthesis.Consistency.TerminalRows.TwinLX.P_TW9CircS
set_option autoImplicit false

/-!
* `sloopTwin`: a loop of a body whose steps read back what the loop wrote (an invariant `Inv` on the
  memory after `i` steps) is a twin, from the run, work and fits of one step.
* `encLIs_read`: the four numbers of instruction `j` on the heap.
* `kP_twin`: `kP` writes `kk 0, …, kk len`, every entry read back from the output to make the next
  (`K_{j+1} = K_j + lenF`), every value at most the bound `KB = nIn W + 2 + len · 6 W²` (`kk_le`).
-/

namespace LinearQuerySynthesis

namespace TwinLX

namespace TW9

open IBC IBC.LP Elem SLC Refined Refined.LX TwinRC

/-! ### Tools -/

/-- **A loop whose steps read back what it wrote**, over fixed parameters `ps`: the memory after `i`
steps satisfies `Inv m₀ i`. -/
theorem sloopTwin : type_of% @_root_.LinearQuerySynthesis.TwinLX.TW19.sloopT :=
  @_root_.LinearQuerySynthesis.TwinLX.TW19.sloopT

theorem length_encLI (ins : LIns) : (encLI ins).length = 4 := by
  rcases ins with (c | ⟨i, j⟩ | ⟨i, j⟩ | ⟨i, j⟩ | ⟨i, c⟩) | ⟨c, i, j⟩ | ⟨i, s⟩ <;> rfl

theorem length_encLIs (prog : List LIns) : (encLIs prog).length = 4 * prog.length :=
  length_flatMap_w encLI 4 length_encLI prog

/-- **The four numbers of instruction `j`** on the heap. -/
theorem encLIs_read {m : Mem} {a : ℕ} {prog : List LIns} (h : HeapAt m a (encLIs prog)) {j f : ℕ}
    (hj : j < prog.length) (hf : f < 4) :
    a + 4 * j + f < m.heap.length ∧ m.heap.getD (a + 4 * j + f) 0 = (encLI (prog.getD j dI)).getD f 0 := by
  have hr := HeapAt.read h (j := 4 * j + f) (by rw [length_encLIs]; omega)
  rw [encLIs, getD_flatMap_w encLI 4 length_encLI prog dI j f hj hf, ← Nat.add_assoc] at hr
  exact hr

theorem toNat_add_mul4 (a j : ℕ) : ((a : ℤ) + 4 * (j : ℤ)).toNat = a + 4 * j := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.TwinLX.TW19.toNat_a4, *]

attribute [local simp] LProg.run LProg.work LProg.Fits Atom.ev Op.app List.cons_append
  List.nil_append List.getD_cons_succ List.getD_cons_zero Int.natAbs_natCast outs toNat_add_cast toNat_add_mul4

/-! ### The first free wires -/

section KPass

variable (W nIn : ℕ) (prog : List LIns) (a : ℕ)

/-- The bound of every first free wire. -/
def KB : ℕ := nIn * W + 2 + prog.length * (6 * (W * W))

/-- The parameters of the loop of `kP` (`b` the output length before `K₀`). -/
def kEnv (b : ℕ) : List ℤ :=
  [(W : ℤ), (nIn : ℤ), (a : ℤ), (prog.length : ℤ), ((nIn * W : ℕ) : ℤ), ((nIn * W + 2 : ℕ) : ℤ),
    ((b + 1 : ℕ) : ℤ), (b : ℤ), ((W * W : ℕ) : ℤ), (W : ℤ) - 1, (W : ℤ) * ((W : ℤ) - 1),
    (W : ℤ) * ((W : ℤ) - 1) / 2, ((6 * (W * W) : ℕ) : ℤ), ((mst W 0 W : ℕ) : ℤ),
    ((prog.length * (6 * (W * W)) : ℕ) : ℤ), ((KB W nIn prog : ℕ) : ℤ)]

/-- The memory before step `j` of the loop of `kP`. -/
def KInv (b : ℕ) (m0 : Mem) (j : ℕ) (m : Mem) : Prop :=
  m.buf = m0.buf ++ (List.range j).map (fun i => ((kk W nIn prog (i + 1) : ℕ) : ℤ)) ∧
    HeapAt m a (encLIs prog) ∧ m0.buf.length = b + 1 ∧ m0.buf.getD b 0 = ((kk W nIn prog 0 : ℕ) : ℤ)

theorem kBody_spec (hW : 1 ≤ W) {b j : ℕ} (hj : j < prog.length) {m0 m : Mem} (hI : KInv W nIn prog a b m0 j m) :
    (kBody.run (kEnv W nIn prog a b ++ [(j : ℤ)]) m).buf = m.buf ++ [((kk W nIn prog (j + 1) : ℕ) : ℤ)] ∧
      kBody.work (kEnv W nIn prog a b ++ [(j : ℤ)]) m ≤ 50 ∧
      ∀ Z, KB W nIn prog < 2 ^ Z → m.buf.length + 1 < 2 ^ Z → m.heap.length < 2 ^ Z →
        kBody.Fits Z (kEnv W nIn prog a b ++ [(j : ℤ)]) m := by
  obtain ⟨hbuf, hH, hb0, hK0⟩ := hI
  obtain ⟨hr1, hr2⟩ := encLIs_read hH hj (f := 0) (by omega)
  simp only [Nat.add_zero] at hr1 hr2
  have hlen : m.buf.length = b + 1 + j := by rw [hbuf]; simp [hb0]
  have hKj : m.buf.getD (b + j) 0 = ((kk W nIn prog j : ℕ) : ℤ) := by
    rw [hbuf]
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · subst h0; simp only [Nat.add_zero]
      rw [List.getD_append _ _ _ _ (by omega), hK0]
    · rw [List.getD_append_right _ _ _ _ (by omega), hb0,
        show b + j - (b + 1) = j - 1 by omega, List.getD_eq_getElem?_getD,
        List.getElem?_map, List.getElem?_range (by omega)]
      simp [show j - 1 + 1 = j by omega]
  have hks := kk_succ' W nIn prog hj
  have hkl := kk_le W nIn prog (j + 1) (by omega)
  have hlf := lenF_le W (prog.getD j dI)
  have hm6 : 6 * W ≤ mst W 0 W := mst_W_ge W hW
  have hm7 := mst_sq W
  have hww : W ≤ W * W := Nat.le_mul_self W
  have e1 : ((b : ℤ) + (j : ℤ)).toNat = b + j := by omega
  have hKB : KB W nIn prog = nIn * W + 2 + prog.length * (6 * (W * W)) := rfl
  have hjl : (j + 1) * (6 * (W * W)) ≤ prog.length * (6 * (W * W)) := Nat.mul_le_mul_right _ hj
  generalize hins : prog.getD j dI = ins at hr2 hks hlf
  refine ⟨?_, ?_, fun Z hZ hB' hH' => ?_⟩
  · rcases ins with (c | ⟨i, i'⟩ | ⟨i, i'⟩ | ⟨i, i'⟩ | ⟨i, c⟩) | ⟨c, i, i'⟩ | ⟨i, s⟩ <;>
      simp [-List.getD_eq_getElem?_getD, kBody, kEnv, hr2, hKj, e1, hks, lenF, encLI, encWI]
  · simp [kBody, kEnv]
  · have hKB6 : 6 * (W * W) ≤ KB W nIn prog := by
      have : 1 * (6 * (W * W)) ≤ prog.length * (6 * (W * W)) := Nat.mul_le_mul_right _ (by omega)
      rw [hKB]; omega
    have hml : mst W 0 W ≤ 6 * (W * W) := by have := mst_le W W; rwa [Nat.mul_assoc] at this
    have hZ0 : Z ≠ 0 := by rintro rfl; simp at hB'
    have hv : (m.heap.getD (a + 4 * j) 0).natAbs ≤ 6 := by
      rw [hr2]; rcases ins with (c | ⟨i, i'⟩ | ⟨i, i'⟩ | ⟨i, i'⟩ | ⟨i, c⟩) | ⟨c, i, i'⟩ | ⟨i, s⟩ <;>
        simp [encLI, encWI]
    rcases ins with (c | ⟨i, i'⟩ | ⟨i, i'⟩ | ⟨i, i'⟩ | ⟨i, c⟩) | ⟨c, i, i'⟩ | ⟨i, s⟩ <;>
      simp only [lenF] at hks hlf <;>
      simp [-List.getD_eq_getElem?_getD, kBody, kEnv, hr2, hKj, e1, encLI, encWI] <;> fits_close

/-- The memory before the loop of `kP`. -/
def KPre (b : ℕ) (m : Mem) : Prop :=
  HeapAt m a (encLIs prog) ∧ m.buf.length = b + 1 ∧ m.buf.getD b 0 = ((kk W nIn prog 0 : ℕ) : ℤ)

theorem kLoop_twin (hW : 1 ≤ W) (b : ℕ) :
    IsTwin (.loop (V 3) kBody) 16 (fun ys m => ys = kEnv W nIn prog a b ∧ KPre W nIn prog a b m)
      (fun _ _ => (List.range prog.length).flatMap fun j => [((kk W nIn prog (j + 1) : ℕ) : ℤ)])
      (fun _ => 2 + prog.length * 52) (fun _ => 8) := by
  refine sloopTwin (k := 16) (kEnv W nIn prog a b) rfl (KPre W nIn prog a b) prog.length
    (fun j => [((kk W nIn prog (j + 1) : ℕ) : ℤ)]) (KInv W nIn prog a b) 50 8
    (by simp [kBody, LProg.WS, Atom.WS]) (by simp [kBody, LProg.lmax, Atom.lmax])
    (fun m hm => ⟨by simp, hm.1, hm.2.1, hm.2.2⟩) ?_ ?_ ?_ (V 3) (by simp [Atom.WS]) (by simp [kEnv])
    (by simp [Atom.lmax])
  · intro m0 m j hj hI
    refine ⟨(kBody_spec W nIn prog a hW hj hI).1, ?_, HeapAt.run' hI.2.1 _ _, hI.2.2⟩
    rw [(kBody_spec W nIn prog a hW hj hI).1, hI.1, List.range_succ, List.map_append, List.append_assoc]
    rfl
  · intro m0 m j hj hI
    exact (kBody_spec W nIn prog a hW hj hI).2.1
  · intro Z m0 m j hj hI _ hE _ h1 h2
    refine (kBody_spec W nIn prog a hW hj hI).2.2 Z ?_ (by omega) (by omega)
    have := hE ((KB W nIn prog : ℕ) : ℤ) (by simp [kEnv])
    simpa using this

/-- The work bound of `kP`. -/
def kWk : ℕ := 60 * (KB W nIn prog + 6 * (W * W) + 1)

theorem mst_W_val (W : ℕ) : 6 * ((W : ℤ) * W) - (W : ℤ) * ((W : ℤ) - 1) / 2 = (mst W 0 W : ℤ) := by
  have := mst_val W 0 W le_rfl
  simp only [Nat.cast_zero, zero_add] at this
  rw [← this]; ring

theorem kP_eq (hW : 1 ≤ W) (m : Mem) :
    kP.run [(W : ℤ), (nIn : ℤ), (a : ℤ), (prog.length : ℤ)] m =
        (LProg.loop (V 3) kBody).run (kEnv W nIn prog a m.buf.length)
          ⟨m.buf ++ [((nIn * W + 2 : ℕ) : ℤ)], m.heap⟩ ∧
      kP.work [(W : ℤ), (nIn : ℤ), (a : ℤ), (prog.length : ℤ)] m ≤ 20 +
        (LProg.loop (V 3) kBody).work (kEnv W nIn prog a m.buf.length) ⟨m.buf ++ [((nIn * W + 2 : ℕ) : ℤ)], m.heap⟩ ∧
      ∀ Z, kWk W nIn prog < 2 ^ Z → m.buf.length + kWk W nIn prog < 2 ^ Z →
        (LProg.loop (V 3) kBody).Fits Z (kEnv W nIn prog a m.buf.length)
          ⟨m.buf ++ [((nIn * W + 2 : ℕ) : ℤ)], m.heap⟩ →
        kP.Fits Z [(W : ℤ), (nIn : ℤ), (a : ℤ), (prog.length : ℤ)] m := by
  have e1 := mst_W_val W
  have hKB : KB W nIn prog = nIn * W + 2 + prog.length * (6 * (W * W)) := rfl
  have hw1 : (W : ℤ) * ((W : ℤ) - 1) ≤ (W : ℤ) * W := by nlinarith
  have hw0 : 0 ≤ (W : ℤ) * ((W : ℤ) - 1) := mul_nonneg (by omega) (by omega)
  have hml : mst W 0 W ≤ 6 * (W * W) := by have := mst_le W W; rwa [Nat.mul_assoc] at this
  have hWW : W ≤ W * W := Nat.le_mul_self W
  refine ⟨?_, ?_, fun Z hZ hB hF => ?_⟩
  · simp only [kP, LProg.run, Atom.ev, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ,
      List.getD_cons_zero, List.length_append, List.length_singleton]
    simp [kEnv, KB, e1]
  · simp only [kP, LProg.work, LProg.run, Atom.ev, Op.app, List.cons_append, List.nil_append,
      List.getD_cons_succ, List.getD_cons_zero, List.length_append, List.length_singleton]
    simp [kEnv, KB, e1]
    omega
  · have hZ0 : Z ≠ 0 := by rintro rfl; simp [kWk] at hB
    have hk : kWk W nIn prog = 60 * (KB W nIn prog + 6 * (W * W) + 1) := rfl
    simp only [kP, LProg.Fits, LProg.run, Atom.ev, Op.app, List.cons_append, List.nil_append,
      List.getD_cons_succ, List.getD_cons_zero, List.length_append, List.length_singleton]
    have c1 : ((nIn : ℤ) * W) = ((nIn * W : ℕ) : ℤ) := by push_cast; ring
    have c2 : ((W : ℤ) * W) = ((W * W : ℕ) : ℤ) := by push_cast; ring
    have c3 : ((prog.length : ℤ) * (6 * ((W : ℤ) * W))) = ((prog.length * (6 * (W * W)) : ℕ) : ℤ) := by
      push_cast; ring
    simp [kEnv, KB, e1] at hF ⊢
    (repeat' apply And.intro) <;> first | exact hF | fits_close

theorem flatMap_single : type_of% @_root_.LinearQuerySynthesis.TwinLX.TW19.flatMap_single' :=
  @_root_.LinearQuerySynthesis.TwinLX.TW19.flatMap_single'

/-- **The first free wires**, `kk 0, …, kk len`. -/
theorem kP_twin (hW : 1 ≤ W) :
    IsTwin kP 4 (fun ys m => ys = [(W : ℤ), (nIn : ℤ), (a : ℤ), (prog.length : ℤ)] ∧ HeapAt m a (encLIs prog))
      (fun _ _ => encL ((List.range (prog.length + 1)).map (kk W nIn prog))) (fun _ => kWk W nIn prog)
      (fun _ => 8) := by
  have hK0 : kk W nIn prog 0 = nIn * W + 2 := kk_zero W nIn prog
  have hk : kWk W nIn prog = 60 * (KB W nIn prog + 6 * (W * W) + 1) := rfl
  have hKB : KB W nIn prog = nIn * W + 2 + prog.length * (6 * (W * W)) := rfl
  have hl6 : prog.length ≤ prog.length * (6 * (W * W)) := Nat.le_mul_of_pos_right _ (by positivity)
  have hml : mst W 0 W ≤ 6 * (W * W) := by have := mst_le W W; rwa [Nat.mul_assoc] at this
  have hWW : W ≤ W * W := Nat.le_mul_self W
  have hpre : ∀ m : Mem, HeapAt m a (encLIs prog) →
      KPre W nIn prog a m.buf.length ⟨m.buf ++ [((nIn * W + 2 : ℕ) : ℤ)], m.heap⟩ :=
    fun m hH => ⟨hH, by simp, by rw [hK0, getD_snoc_len rfl]⟩
  refine isTwin_of (by simp [kP, kBody, LProg.WS, Atom.WS]) ?_ ?_ ?_
    (fun _ => by simp [kP, kBody, LProg.lmax, Atom.lmax])
  · rintro ys m - ⟨rfl, hH⟩
    rw [(kP_eq W nIn prog a hW m).1, (kLoop_twin W nIn prog a hW m.buf.length).run _ _ (by simp [kEnv])
      ⟨rfl, hpre m hH⟩]
    simp [encL, List.range_succ_eq_map, hK0, flatMap_single]
  · rintro ys m - ⟨rfl, hH⟩
    have := (kLoop_twin W nIn prog a hW m.buf.length).work _ _ (by simp [kEnv]) ⟨rfl, hpre m hH⟩
    have := (kP_eq W nIn prog a hW m).2.1
    omega
  · rintro Z ys m - ⟨rfl, hH⟩ hZ hE hM h1 h2
    have hZ0 : Z ≠ 0 := by rintro rfl; omega
    have hWk : kWk W nIn prog < 2 ^ Z := by omega
    have hw1 : (W : ℤ) * ((W : ℤ) - 1) ≤ (W : ℤ) * W := by nlinarith
    have hw0 : 0 ≤ (W : ℤ) * ((W : ℤ) - 1) := mul_nonneg (by omega) (by omega)
    have c2 : ((W : ℤ) * W) = ((W * W : ℕ) : ℤ) := by push_cast; ring
    have c1 : ((nIn : ℤ) * W) = ((nIn * W : ℕ) : ℤ) := by push_cast; ring
    have c3 : ((prog.length : ℤ) * (6 * ((W : ℤ) * W))) = ((prog.length * (6 * (W * W)) : ℕ) : ℤ) := by
      push_cast; ring
    have hnW : nIn ≤ nIn * W := Nat.le_mul_of_pos_right _ (by omega)
    have ha : a ≤ m.heap.length := by have := hH.1; omega
    have hEk : EnvB Z (kEnv W nIn prog a m.buf.length) := by
      intro x hx
      simp only [kEnv, List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | (simp only [Int.natAbs_natCast]; omega) | omega
    have hM1 : MemB Z ⟨m.buf ++ [((nIn * W + 2 : ℕ) : ℤ)], m.heap⟩ := by
      refine ⟨fun y hy => ?_, hM.2.1, by simp; omega, hM.2.2.2⟩
      rcases List.mem_append.1 hy with hy | hy
      · exact hM.1 y hy
      · simp at hy; subst hy; omega
    have hlw := (kLoop_twin W nIn prog a hW m.buf.length).work
    refine (kP_eq W nIn prog a hW m).2.2 Z hWk (by omega) ?_
    refine ((kLoop_twin W nIn prog a hW m.buf.length).fits Z _ _ (by simp [kEnv]) ⟨rfl, hpre m hH⟩ hZ hEk hM1
      (by simp; omega) (by simp; omega)).1

end KPass

end TW9

end TwinLX

end LinearQuerySynthesis

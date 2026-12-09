import LinearQuerySynthesis.Consistency.TerminalRows.TwinLX.P_TW9CircM
import LinearQuerySynthesis.Consistency.TerminalRows.W5j.G0Basic
import LinearQuerySynthesis.Consistency.TerminalRows.W5s.CLib
set_option autoImplicit false

/-!
* `pow_twin`: the powers `2^0, …, 2^e` (each read back from the output and doubled).
* `natG_twin`: the constant gates `natG W Q`, from a table of powers on the heap.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace ConnTwin

open IBC IBC.LP SLC TwinRC

/-! ## Powers of two -/

/-- One doubling (index `i` at level 1): read the last output and write its double. -/
def powB : LProg :=
  .blen (.bind .sub (.var 2) (.lit 1) (.bget (.var 3) (.bind .mul (.var 4) (.lit 2) (.out (.var 5)))))

/-- `[e]`: write `2^0, …, 2^e`. -/
def powP : LProg := .seq (.out (.lit 1)) (.loop (.var 0) powB)

theorem flatMap_single' : type_of% @_root_.LinearQuerySynthesis.RandomSubcubic.GateTwin.flatMap_single :=
  @_root_.LinearQuerySynthesis.RandomSubcubic.GateTwin.flatMap_single

theorem pow_range_succ (e : ℕ) :
    encL ((List.range (e + 1)).map (2 ^ ·)) =
      [1] ++ (List.range e).flatMap fun i => [((2 ^ (i + 1) : ℕ) : ℤ)] := by
  rw [List.range_succ_eq_map, flatMap_single' (fun i => ((2 ^ (i + 1) : ℕ) : ℤ))]
  simp [encL, List.map_map, Function.comp_def, pow_succ]

theorem pow_twin : ∃ (T : LProg) (C : ℕ), ∀ e : ℕ,
    IsTwin T 1 (fun xs _ => xs = [(e : ℤ)]) (fun _ _ => encL ((List.range (e + 1)).map (2 ^ ·)))
      (fun _ => C * (e + 1)) (fun _ => e + C) := by
  refine ⟨powP, 16, fun e => ?_⟩
  -- the body
  have hb : IsTwin powB 2 (fun ys m => ∃ i : ℕ, ys = [(e : ℤ), (i : ℤ)] ∧ i < e ∧
        ∃ b, m.buf = b ++ [((2 ^ i : ℕ) : ℤ)])
      (fun ys _ => [((2 ^ ((ys.getD 1 0).toNat + 1) : ℕ) : ℤ)]) (fun _ => 7) (fun _ => e + 16) := by
    refine TW5.ofFits (by simp [powB, LProg.WS, Atom.WS]) ?_ ?_ ?_
      (fun _ => by simp [powB, LProg.lmax, Atom.lmax])
    · rintro ys m - ⟨i, rfl, -, b, hb⟩
      have hg : m.buf.getD (((b.length + 1 : ℕ) : ℤ) - 1).toNat 0 = ((2 ^ i : ℕ) : ℤ) := by
        rw [hb, show (((b.length + 1 : ℕ) : ℤ) - 1).toNat = b.length by omega, getD_snoc_eq]
      simp only [powB, LProg.run, Atom.ev, Op.app, List.getD_cons_succ, List.getD_cons_zero,
        List.cons_append, List.nil_append, hb, List.length_append, List.length_singleton]
      rw [← hb, hg]
      simp [pow_succ]
    · rintro ys m - ⟨i, rfl, -, b, hb⟩
      simp [powB, LProg.work]
    · rintro Z ys m - ⟨i, rfl, hi, b, hb⟩ hB hE hM h1 -
      have hg : m.buf.getD (((b.length + 1 : ℕ) : ℤ) - 1).toNat 0 = ((2 ^ i : ℕ) : ℤ) := by
        rw [hb, show (((b.length + 1 : ℕ) : ℤ) - 1).toNat = b.length by omega, getD_snoc_eq]
      have hp : 2 ^ i * 2 < 2 ^ Z := by
        rw [← pow_succ]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
      have hl : m.buf.length = b.length + 1 := by rw [hb]; simp
      simp only [powB, LProg.Fits, Atom.ev, Op.app, List.getD_cons_succ, List.getD_cons_zero,
        List.cons_append, List.nil_append, hl]
      rw [hg]
      refine ⟨by omega, by omega, ?_, by omega⟩
      rw [show ((2 ^ i : ℕ) : ℤ) * 2 = ((2 ^ i * 2 : ℕ) : ℤ) by push_cast; ring, Int.natAbs_natCast]
      exact hp
  -- the loop, by its invariant on the output
  have hl : IsTwin (.loop (.var 0) powB) 1 (fun xs m => xs = [(e : ℤ)] ∧ ∃ b, m.buf = b ++ [1])
      (fun _ _ => (List.range e).flatMap fun i => [((2 ^ (i + 1) : ℕ) : ℤ)])
      (fun _ => 2 + e * 9) (fun _ => e + 16) := by
    refine TW5.loop (.var 0) (by simp [Atom.WS]) hb
      (fun _ m i m' => m'.buf = m.buf ++ (List.range i).flatMap fun j => [((2 ^ (j + 1) : ℕ) : ℤ)])
      (fun _ i => [((2 ^ (i + 1) : ℕ) : ℤ)]) (fun _ _ _ _ => by simp) ?_ ?_ ?_ ?_ rfl
    · rintro xs m i m' - ⟨rfl, b, hbuf⟩ hi hI
      simp only [Atom.ev, List.getD_cons_zero, Int.toNat_natCast] at hi
      refine ⟨⟨i, rfl, hi, ?_⟩, by simp, ?_⟩
      · rcases i with _ | j
        · exact ⟨b, by rw [hI, hbuf]; simp⟩
        · refine ⟨m.buf ++ (List.range j).flatMap fun j => [((2 ^ (j + 1) : ℕ) : ℤ)], ?_⟩
          rw [hI, List.range_succ, List.flatMap_append, List.append_assoc]; simp
      · rw [show ([(e : ℤ)] ++ [(i : ℤ)]) = [(e : ℤ), (i : ℤ)] from rfl, hb.run _ _ (by simp) ⟨i, rfl, hi, ?_⟩, hI, List.range_succ, List.flatMap_append,
          List.append_assoc]
        · simp
        · rcases i with _ | j
          · exact ⟨b, by rw [hI, hbuf]; simp⟩
          · refine ⟨m.buf ++ (List.range j).flatMap fun j => [((2 ^ (j + 1) : ℕ) : ℤ)], ?_⟩
            rw [hI, List.range_succ, List.flatMap_append, List.append_assoc]; simp
    · rintro xs m - ⟨rfl, -⟩; simp [Atom.ev]
    · rintro xs m - ⟨rfl, -⟩; simp [Atom.ev]
    · rintro xs m i - ⟨rfl, -⟩ -; exact le_refl _
  have h1 := TW5.out (k := 1) (.lit 1) trivial (fun xs _ => xs = [(e : ℤ)])
  have hs := TW5.seq h1 hl (fun xs m _ hp => ⟨hp, hp, m.buf, by simp [LProg.run, Atom.ev]⟩)
    (out := fun _ _ => encL ((List.range (e + 1)).map (2 ^ ·)))
    (fun _ _ _ _ => by rw [pow_range_succ]; rfl)
  refine TW5.weaken hs (fun _ _ _ hp => hp) (fun _ _ _ _ => rfl) (fun _ _ _ _ => ?_) (fun _ _ _ _ => ?_)
  · show 2 + (2 + e * 9) ≤ 16 * (e + 1); omega
  · show max (Atom.lmax (.lit 1)) (e + 16) ≤ e + 16; simp [Atom.lmax]

/-! ## Constant words -/

theorem natG_eq : ∀ (W Q : ℕ), natG W Q = (List.range W).map fun i => Gt.const ((Q / 2 ^ i % 2 : ℕ) : ZMod 2) := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.TwinLX.TW9.natG_eq, *]

theorem encGt_const_nat (n : ℕ) : encGt (Gt.const ((n % 2 : ℕ) : ZMod 2)) = [0, ((n % 2 : ℕ) : ℤ), 0] := by
  simp [encGt, ZMod.val_natCast]

/-- One gate (index `i` at level 3) over `[W, Q, aP]`. -/
def natB : LProg :=
  .bind .add (.var 2) (.var 3) (.hget (.var 4) (.bind .div (.var 1) (.var 5)
    (.bind .mod (.var 6) (.lit 2) (TW5.outs [.lit 0, .var 7, .lit 0]))))

def natP : LProg := .loop (.var 0) natB

theorem pow_getD {n i : ℕ} (hi : i < n) : ((List.range n).map (2 ^ ·)).getD i 0 = 2 ^ i := by
  simp [List.getD_eq_getElem?_getD, hi]

theorem natG_twin : ∃ (T : LProg) (C : ℕ), ∀ (W Q n aP : ℕ), W ≤ n →
    IsTwin T 3 (fun xs m => xs = [(W : ℤ), (Q : ℤ), (aP : ℤ)] ∧
        HeapAt m aP (encL ((List.range n).map (2 ^ ·))))
      (fun _ _ => encGtL (natG W Q)) (fun _ => C * (W + 1)) (fun _ => C) := by
  refine ⟨natP, 32, fun W Q n aP hWn => ?_⟩
  have hM : Mono (fun xs m => xs = [(W : ℤ), (Q : ℤ), (aP : ℤ)] ∧
      HeapAt m aP (encL ((List.range n).map (2 ^ ·)))) := by
    rintro xs m m' ht ⟨h1, h2⟩; exact ⟨h1, heapAt_mono ht h2⟩
  let f : ℕ → List ℤ := fun i => [0, ((Q / 2 ^ i % 2 : ℕ) : ℤ), 0]
  have hb : IsTwin natB 4 (LoopPre (fun xs m => xs = [(W : ℤ), (Q : ℤ), (aP : ℤ)] ∧
        HeapAt m aP (encL ((List.range n).map (2 ^ ·)))) 3 W)
      (fun ys _ => f (ys.getD 3 0).toNat) (fun _ => 13) (fun _ => 32) := by
    refine TW5.ofFits (by simp [natB, TW5.outs, LProg.WS, Atom.WS]) ?_ ?_ ?_
      (fun _ => by simp [natB, TW5.outs, LProg.lmax, Atom.lmax])
    all_goals
      first
      | (rintro ys m - ⟨xs, i, rfl, -, hi, rfl, hP⟩)
      | (rintro Z ys m - ⟨xs, i, rfl, -, hi, rfl, hP⟩ hB hE hM h1 -)
    all_goals
      have hin : i < ((List.range n).map (2 ^ ·)).length := by simp; omega
      have hh := TW5.heapAt_encL hP hin
      have hl := TW5.heapAt_encL_lt hP hin
      rw [pow_getD (by omega : i < n)] at hh
    · simp only [natB, LProg.run, Atom.ev, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ,
        List.getD_cons_zero, TW5.toNat_cast_add, hh, TW5.outs_run]
      simp [f, Atom.ev]
    · simp [natB, LProg.work, Atom.ev, Op.app, TW5.outs_work]
    · have hQ : ((Q : ℤ)).natAbs < 2 ^ Z := hE _ (by simp)
      simp only [natB, LProg.Fits, Atom.ev, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ,
        List.getD_cons_zero, TW5.toNat_cast_add, hh]
      have hd : ((Q : ℤ) / ((2 ^ i : ℕ) : ℤ)) = ((Q / 2 ^ i : ℕ) : ℤ) := by push_cast; rfl
      have hm : ((Q / 2 ^ i : ℕ) : ℤ) % 2 = ((Q / 2 ^ i % 2 : ℕ) : ℤ) := by push_cast; rfl
      have hQd : Q / 2 ^ i ≤ Q := Nat.div_le_self _ _
      have h2 : Q / 2 ^ i % 2 < 2 := Nat.mod_lt _ (by norm_num)
      have hZ : 2 ≤ 2 ^ Z := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ Z := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [hd, hm]
      refine ⟨by have := hM.2.2.2; omega, hl, by simp only [Int.natAbs_natCast] at hQ ⊢; omega,
        by simp only [Int.natAbs_natCast]; omega, TW5.outs_fits _ _ _ (by simp; omega)⟩
  have hl := loopC hM W (.var 0) (by simp [Atom.WS]) rfl (by rintro xs m - ⟨rfl, -⟩; simp [Atom.ev]) f 13 32 hb
  refine TW5.weaken hl (fun _ _ _ hp => hp) (fun _ _ _ _ => ?_) (fun _ _ _ _ => by omega)
    (fun _ _ _ _ => le_refl _)
  rw [natG_eq, encGtL, List.flatMap_map]
  apply List.flatMap_congr; intro i _
  exact (encGt_const_nat _).symm

end ConnTwin

end RandomSubcubic

end LinearQuerySynthesis


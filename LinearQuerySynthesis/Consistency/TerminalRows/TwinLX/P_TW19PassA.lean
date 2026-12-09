import LinearQuerySynthesis.Consistency.TerminalRows.TW5.Glue2
import LinearQuerySynthesis.Consistency.TerminalRows.TwinNum.Gadgets
import LinearQuerySynthesis.Consistency.TerminalRows.TwinLX.P_TW19Rv
set_option autoImplicit false

/-!
* `tok_read`: field `f` of token `p` on the heap.
* `passA_twin`: `passA` writes `cur 0, …, cur P` (`curL`), `cur 0 = nIn`, `cur (p + 1) = cur p + stp`,
  every entry read back from the output; every value at most `nIn + L` (a parameter of the loop).
-/

namespace LinearQuerySynthesis

namespace TwinLX

namespace TW19

open IBC IBC.LP Elem SLC Refined Refined.LX
open TW9 (V isTwin_of natAbs_lt')

/-! ### Reading tokens -/

theorem tok_read {m : Mem} {a : ℕ} {xs : List LE} (h : HeapAt m a (encLEs xs)) {p f : ℕ}
    (hp : p < (toks xs).length) (hf : f < 4) :
    a + 4 * p + f < m.heap.length ∧ m.heap.getD (a + 4 * p + f) 0 = (tokE ((toks xs).getD p dT)).getD f 0 := by
  have hr := TW9.HeapAt.read h (j := 4 * p + f) (by rw [length_encLEs]; omega)
  rw [encLEs_eq, TW9.getD_flatMap_w tokE 4 length_tokE (toks xs) dT p f hp hf, ← Nat.add_assoc] at hr
  exact hr

theorem toNat_a4 (a p : ℕ) : ((a : ℤ) + 4 * (p : ℤ)).toNat = a + 4 * p := by omega
theorem toNat_a41 (a p : ℕ) : ((a : ℤ) + 4 * (p : ℤ) + 1).toNat = a + 4 * p + 1 := by omega
theorem toNat_a42 (a p : ℕ) : ((a : ℤ) + 4 * (p : ℤ) + 2).toNat = a + 4 * p + 2 := by omega
theorem toNat_a43 (a p : ℕ) : ((a : ℤ) + 4 * (p : ℤ) + 3).toNat = a + 4 * p + 3 := by omega
theorem toNat_ab : type_of% @_root_.LinearQuerySynthesis.IBC.LP.TW5.toNat_cast_add :=
  @_root_.LinearQuerySynthesis.IBC.LP.TW5.toNat_cast_add

theorem div4_L (xs : List LE) : (((encLEs xs).length : ℕ) : ℤ) / 4 = ((toks xs).length : ℤ) := by
  rw [length_encLEs]; push_cast; omega

theorem natAbs_le_lt {x : ℤ} {n Z : ℕ} (h0 : 0 ≤ x) (h : x ≤ (n : ℤ)) (hn : n < 2 ^ Z) : x.natAbs < 2 ^ Z := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.IBC.LP.TN.natAbs_lt_of, *]

theorem curA_le (ts : List Tok) (n₀ p : ℕ) : curA ts n₀ p ≤ n₀ + p := by
  have := sstp_le (ts.take p); simp at this; unfold curA; omega

theorem curA_zero (ts : List Tok) (n₀ : ℕ) : curA ts n₀ 0 = n₀ := by simp [curA, sstp_nil]

theorem stp_cast (t : Tok) : (1 - (if t.1 = 6 then 1 else 0) : ℤ) = (stp t : ℤ) := by
  unfold stp; split_ifs <;> simp

section PassA

variable (nIn : ℕ) (xs : List LE) (a : ℕ)

/-- **The instruction counts** `cur 0, …, cur P`. -/
def curL : List ℕ := (List.range ((toks xs).length + 1)).map (curA (toks xs) nIn)

/-- The parameters of the loop of `passA` (`b` the output length before `cur 0`). -/
def psA (b : ℕ) : List ℤ :=
  [(nIn : ℤ), (a : ℤ), ((encLEs xs).length : ℤ), ((toks xs).length : ℤ),
    (nIn : ℤ) + ((encLEs xs).length : ℤ), (b : ℤ)]

/-- The memory before step `p` of the loop of `passA`. -/
def InvA (b : ℕ) (m0 : Mem) (p : ℕ) (m : Mem) : Prop :=
  m.buf = m0.buf ++ (List.range p).map (fun q => ((curA (toks xs) nIn (q + 1) : ℕ) : ℤ)) ∧
    HeapAt m a (encLEs xs) ∧ m0.buf.length = b + 1 ∧ m0.buf.getD b 0 = (nIn : ℤ)

attribute [local simp] LProg.run LProg.work LProg.Fits Atom.ev Op.app List.cons_append List.nil_append
  List.getD_cons_succ List.getD_cons_zero Int.natAbs_natCast toNat_a4 toNat_ab

theorem bodyA_spec {b p : ℕ} (hp : p < (toks xs).length) {m0 m : Mem} (hI : InvA nIn xs a b m0 p m) :
    (bodyA.run (psA nIn xs a b ++ [(p : ℤ)]) m).buf = m.buf ++ [((curA (toks xs) nIn (p + 1) : ℕ) : ℤ)] ∧
      bodyA.work (psA nIn xs a b ++ [(p : ℤ)]) m ≤ 12 ∧
      ∀ Z, 1 ≤ Z → nIn + (encLEs xs).length < 2 ^ Z → m.buf.length + 1 < 2 ^ Z → m.heap.length < 2 ^ Z →
        bodyA.Fits Z (psA nIn xs a b ++ [(p : ℤ)]) m := by
  obtain ⟨hbuf, hH, hb0, hK0⟩ := hI
  have hL := length_encLEs xs
  obtain ⟨hr1, hr2⟩ := tok_read hH hp (f := 0) (by omega)
  simp only [Nat.add_zero] at hr1 hr2
  have hlen : m.buf.length = b + 1 + p := by rw [hbuf]; simp [hb0]
  have hcur : m.buf.getD (b + p) 0 = ((curA (toks xs) nIn p : ℕ) : ℤ) := by
    rw [hbuf]
    rcases Nat.eq_zero_or_pos p with h0 | h0
    · subst h0; simp only [Nat.add_zero]
      rw [List.getD_append _ _ _ _ (by omega), hK0, curA_zero]
    · rw [List.getD_append_right _ _ _ _ (by omega), hb0,
        show b + p - (b + 1) = p - 1 by omega, List.getD_eq_getElem?_getD,
        List.getElem?_map, List.getElem?_range (by omega)]
      simp [show p - 1 + 1 = p by omega]
  have hst := curA_succ (toks xs) nIn hp
  have hcle := curA_le (toks xs) nIn p
  generalize (toks xs).getD p dT = t at hr2 hst
  simp only [tokE, List.getD_cons_zero] at hr2
  refine ⟨?_, ?_, fun Z hZ hNL hB hH' => ?_⟩
  · simp only [bodyA, psA, LProg.run, Atom.ev, Op.app, List.cons_append, List.nil_append,
      List.getD_cons_succ, List.getD_cons_zero, toNat_a4, toNat_ab, hr2, hcur]
    rw [stp_cast, hst]
    push_cast
    rfl
  · simp [bodyA, psA]
  · have h2 : 2 ≤ 2 ^ Z := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ Z := Nat.pow_le_pow_right (by norm_num) hZ
    have hs := stp_le t
    by_cases h6 : t.1 = 6
    · have hs0 : stp t = 0 := by simp [stp, h6]
      simp [-List.getD_eq_getElem?_getD, bodyA, psA, hr2, hcur, h6]
      fits_close
    · have hs1 : stp t = 1 := by simp [stp, h6]
      simp [-List.getD_eq_getElem?_getD, bodyA, psA, hr2, hcur, h6]
      fits_close

/-- The memory before the loop of `passA`. -/
def PreA (b : ℕ) (m : Mem) : Prop :=
  HeapAt m a (encLEs xs) ∧ m.buf.length = b + 1 ∧ m.buf.getD b 0 = (nIn : ℤ)

theorem loopA_twin (b : ℕ) :
    IsTwin (.loop (V 3) bodyA) 6 (fun ys m => ys = psA nIn xs a b ∧ PreA nIn xs a b m)
      (fun _ _ => (List.range (toks xs).length).flatMap fun p => [((curA (toks xs) nIn (p + 1) : ℕ) : ℤ)])
      (fun _ => 2 + (toks xs).length * 14) (fun _ => 8) := by
  refine sloopT (k := 6) (psA nIn xs a b) rfl (PreA nIn xs a b) (toks xs).length
    (fun p => [((curA (toks xs) nIn (p + 1) : ℕ) : ℤ)]) (InvA nIn xs a b) 12 8
    (by simp [bodyA, LProg.WS, Atom.WS]) (by simp [bodyA, LProg.lmax, Atom.lmax])
    (fun m hm => ⟨by simp, hm.1, hm.2.1, hm.2.2⟩) ?_ ?_ ?_ (V 3) (by simp [Atom.WS]) (by simp [psA])
    (by simp [Atom.lmax])
  · intro m0 m p hp hI
    refine ⟨(bodyA_spec nIn xs a hp hI).1, ?_, TW9.HeapAt.run' hI.2.1 _ _, hI.2.2⟩
    rw [(bodyA_spec nIn xs a hp hI).1, hI.1, List.range_succ, List.map_append, List.append_assoc]
    rfl
  · intro m0 m p hp hI
    exact (bodyA_spec nIn xs a hp hI).2.1
  · intro Z m0 m p hp hI hZ hE _ h1 h2
    refine (bodyA_spec nIn xs a hp hI).2.2 Z (by omega) ?_ (by omega) (by omega)
    have := hE ((nIn : ℤ) + ((encLEs xs).length : ℤ)) (by simp [psA])
    omega

/-- The work bound of `passA`. -/
def WA : ℕ := nIn + 18 * (toks xs).length + 10

theorem flatMap_single' {α : Type*} (l : List α) (f : α → ℤ) : l.flatMap (fun x => [f x]) = l.map f := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [ih]

/-- **The instruction counts**, `cur 0, …, cur P`. -/
theorem passA_twin :
    IsTwin passA 3 (fun ys m => ys = [(nIn : ℤ), (a : ℤ), ((encLEs xs).length : ℤ)] ∧ HeapAt m a (encLEs xs))
      (fun _ _ => encL (curL nIn xs)) (fun _ => WA nIn xs) (fun _ => 8) := by
  have hL := length_encLEs xs
  have hdiv := div4_L xs
  have hpre : ∀ m : Mem, HeapAt m a (encLEs xs) →
      PreA nIn xs a m.buf.length ⟨m.buf ++ [(nIn : ℤ)], m.heap⟩ :=
    fun m hH => ⟨hH, by simp, by rw [getD_snoc_len rfl]⟩
  have hrun : ∀ m : Mem, passA.run [(nIn : ℤ), (a : ℤ), ((encLEs xs).length : ℤ)] m =
      (LProg.loop (V 3) bodyA).run (psA nIn xs a m.buf.length) ⟨m.buf ++ [(nIn : ℤ)], m.heap⟩ := by
    intro m
    simp only [passA, LProg.run, Atom.ev, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ,
      List.getD_cons_zero, hdiv]
    rfl
  have hwork : ∀ m : Mem, passA.work [(nIn : ℤ), (a : ℤ), ((encLEs xs).length : ℤ)] m =
      5 + (LProg.loop (V 3) bodyA).work (psA nIn xs a m.buf.length) ⟨m.buf ++ [(nIn : ℤ)], m.heap⟩ := by
    intro m
    simp only [passA, psA, LProg.work, LProg.run, Atom.ev, Op.app, List.cons_append, List.nil_append,
      List.getD_cons_succ, List.getD_cons_zero, hdiv]
    omega
  refine isTwin_of (by simp [passA, bodyA, LProg.WS, Atom.WS]) ?_ ?_ ?_
    (fun _ => by simp [passA, bodyA, LProg.lmax, Atom.lmax])
  · rintro ys m - ⟨rfl, hH⟩
    rw [hrun, (loopA_twin nIn xs a m.buf.length).run _ _ (by simp [psA]) ⟨rfl, hpre m hH⟩]
    simp [curL, encL, List.range_succ_eq_map, curA_zero, flatMap_single']
  · rintro ys m - ⟨rfl, hH⟩
    have := (loopA_twin nIn xs a m.buf.length).work _ _ (by simp [psA]) ⟨rfl, hpre m hH⟩
    rw [hwork]; unfold WA; omega
  · rintro Z ys m - ⟨rfl, hH⟩ hZ hE hM h1 h2
    have hZ0 : 1 ≤ Z := by omega
    have hWA : WA nIn xs = nIn + 18 * (toks xs).length + 10 := rfl
    have hEk : EnvB Z (psA nIn xs a m.buf.length) := by
      have e0 := hE (nIn : ℤ) (by simp)
      have e1 := hE (a : ℤ) (by simp)
      have e2 := hE ((encLEs xs).length : ℤ) (by simp)
      simp only [Int.natAbs_natCast] at e0 e1 e2
      intro x hx
      simp only [psA, List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | (simp only [Int.natAbs_natCast]; omega) |
        exact natAbs_le_lt (n := nIn + (encLEs xs).length) (by omega) (by push_cast; omega) (by omega)
    have hM1 : MemB Z ⟨m.buf ++ [(nIn : ℤ)], m.heap⟩ := by
      refine ⟨fun y hy => ?_, hM.2.1, by simp; omega, hM.2.2.2⟩
      rcases List.mem_append.1 hy with hy | hy
      · exact hM.1 y hy
      · simp at hy; subst hy; exact hE _ (by simp)
    have hF := ((loopA_twin nIn xs a m.buf.length).fits Z _ _ (by simp [psA]) ⟨rfl, hpre m hH⟩ hZ hEk hM1
      (by simp; omega) (by simp; omega)).1
    have e0 := hE (nIn : ℤ) (by simp)
    have e2 := hE ((encLEs xs).length : ℤ) (by simp)
    simp only [Int.natAbs_natCast] at e0 e2
    simp only [passA, LProg.Fits, LProg.run, Atom.ev, Op.app, List.cons_append, List.nil_append,
      List.getD_cons_succ, List.getD_cons_zero, hdiv]
    refine ⟨by rw [Int.natAbs_natCast]; omega,
      natAbs_le_lt (n := nIn + (encLEs xs).length) (by omega) (by push_cast; omega) (by omega), by omega, hF⟩

end PassA

end TW19

end TwinLX

end LinearQuerySynthesis

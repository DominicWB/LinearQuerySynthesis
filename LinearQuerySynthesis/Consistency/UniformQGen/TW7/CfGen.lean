import LinearQuerySynthesis.Consistency.UniformQGen.TW7.CfComb
import LinearQuerySynthesis.Consistency.UniformQGen.TW7.CfMath

/-!
`pow_twin`, `clog_twin`, `sched_twin`, `isq_twin`, `cheb_twin`, `bisTail_twin`, `bis_twin`: the folds
of `CfProg` on exact parameters, with explicit work and a bit bound `B` under stated hypotheses.
-/

set_option autoImplicit false

namespace LinearQuerySynthesis

namespace IBC

namespace LP

namespace CfP

open Exec Gen Refined.RS.GenA2.CfT

theorem natAbs_lt_of_bounds {v : ℤ} {B : ℕ} (h1 : -(2 ^ B : ℤ) < v) (h2 : v < 2 ^ B) : v.natAbs < 2 ^ B := by
  have : (v.natAbs : ℤ) < 2 ^ B := by rw [Int.natCast_natAbs]; exact abs_lt.2 ⟨h1, h2⟩
  exact_mod_cast this

/-- A value in `[-N, N]` with `N < 2^B`. -/
theorem bnd {v N : ℤ} {B : ℕ} (h1 : -N ≤ v) (h2 : v ≤ N) (hN : N < 2 ^ B) : v.natAbs < 2 ^ B :=
  natAbs_lt_of_bounds (by linarith) (by linarith)

/-- Change a constant output along an equation. -/
theorem omono {T : LProg} {k : ℕ} {pre : List ℤ → Mem → Prop} {o o' : List ℤ} {W B : List ℤ → ℕ}
    (h : IsTwin T k pre (fun _ _ => o) W B) (e : o = o') : IsTwin T k pre (fun _ _ => o') W B :=
  e ▸ h

/-- The address after a heap list of two cells. -/
theorem addr_two {B : ℕ} {a : ℕ} {l : List ℤ} (hl : l.length = 2) :
    ∀ Z m, HeapAt m a l → B ≤ Z → MemB Z m → ((a : ℤ) + 1).natAbs < 2 ^ Z := by
  intro Z m h _ hM
  have h1 := h.1
  have h2 := hM.2.2.2
  rw [hl] at h1
  omega

/-- A heap read for `hgetE`: cell `j` of `l` at `a`. -/
theorem readE {m : Mem} {a : ℕ} {l : List ℤ} (h : HeapAt m a l) (j : ℕ) (hj : j < l.length) {at' : Atom}
    {L : List ℤ} (he : at'.ev L = ((a + j : ℕ) : ℤ)) {x : ℤ} (hx : l.getD j 0 = x) {Q : Prop} (hQ : Q) :
    (at'.ev L).toNat < m.heap.length ∧ m.heap.getD (at'.ev L).toNat 0 = x ∧ Q := by
  rw [he, Int.toNat_natCast]
  exact ⟨(heapAt_cell h hj).1, (heapAt_cell h hj).2.trans hx, hQ⟩

/-! ### Powers -/

/-- The work of `powP` at exponent `e`. -/
def powW (e : ℕ) : ℕ := 44 * e + 48

theorem pow_twin (base e B : ℕ) (hb : 1 ≤ base) (hB : 2 ≤ B) (he : base ^ e < 2 ^ B) :
    IsTwin powP 2 (fun ys _ => ys = [(base : ℤ), (e : ℤ)] ∧ True) (fun _ _ => [((base ^ e : ℕ) : ℤ)])
      (fun _ => powW e) (fun _ => B) := by
  have h : IsTwin powP 2 (fun ys _ => ys = [(base : ℤ), (e : ℤ)] ∧ True)
      (fun _ _ => [((base ^ e : ℕ) : ℤ)]) _ (fun _ => B) :=
    foldE (s := fun i => [((base ^ i : ℕ) : ℤ)]) 1 rfl (by simp [Atom.WS]) (by simp [Atom.ev])
      hB (by simp [Atom.lmax]) (fun i _ => by simp) (by simp [powStep, LProg.WS, Atom.WS, outsP])
      (outsE (by simp [Atom.WS]) (by simp [Atom.lmax]; omega) (by simp [Atom.ev]))
      (fun i a hi =>
        hgetE (x := ((base ^ i : ℕ) : ℤ)) (P' := fun _ => True) (by simp [Atom.WS])
          (fun m hm => readE hm 0 (by simp) (by simp [Atom.ev]) (by simp) trivial)
          (bindE (x := ((base ^ (i + 1) : ℕ) : ℤ)) (by simp) (by simp [Atom.WS]) (by simp [Atom.WS])
            (by simp [Atom.ev, Op.app, pow_succ])
            (xB (by rw [Int.natAbs_natCast]; exact lt_of_le_of_lt (Nat.pow_le_pow_right hb hi) he))
            (outsE (by simp [Atom.WS]) (by simp [Atom.lmax]) (by simp [Atom.ev]))))
  exact wmono h (by simp only [powW, List.length_cons, List.length_nil]; ring_nf; omega) le_rfl

/-! ### Counting powers of two -/

theorem clog_succ (x i : ℕ) :
    ((min i (Nat.clog 2 x) : ℕ) : ℤ) + (if ((2 ^ i : ℕ) : ℤ) < (x : ℤ) then 1 else 0) =
      ((min (i + 1) (Nat.clog 2 x) : ℕ) : ℤ) := by
  have h := clog_iter_aux x (i + 1)
  rw [Function.iterate_succ_apply', clog_iter_aux x i] at h
  exact (Prod.ext_iff.1 h).1

/-- The work of `clogP` at `K` steps. -/
def clogW (K : ℕ) : ℕ := 60 * K + 64

theorem clog_twin (x K B : ℕ) (hB : 2 ≤ B) (hK : K < B) :
    IsTwin clogP 2 (fun ys _ => ys = [(x : ℤ), (K : ℤ)] ∧ True)
      (fun _ _ => [((min K (Nat.clog 2 x) : ℕ) : ℤ), ((2 ^ K : ℕ) : ℤ)]) (fun _ => clogW K) (fun _ => B) := by
  have hK2 : 2 ^ K < 2 ^ B := Nat.pow_lt_pow_right (by norm_num) hK
  have hKB : K < 2 ^ B := lt_of_lt_of_le hK (Nat.lt_two_pow_self).le
  have h : IsTwin clogP 2 (fun ys _ => ys = [(x : ℤ), (K : ℤ)] ∧ True)
      (fun _ _ => [((min K (Nat.clog 2 x) : ℕ) : ℤ), ((2 ^ K : ℕ) : ℤ)]) _ (fun _ => B) :=
    foldE (s := fun i => [((min i (Nat.clog 2 x) : ℕ) : ℤ), ((2 ^ i : ℕ) : ℤ)]) 2 rfl (by simp [Atom.WS])
      (by simp [Atom.ev]) hB (by simp [Atom.lmax]) (fun i _ => by simp)
      (by simp [clogStepP, LProg.WS, Atom.WS, outsP])
      (outsE (by simp [Atom.WS]) (by simp [Atom.lmax]; omega) (by simp [Atom.ev]))
      (fun i a hi =>
        hgetE (x := ((min i (Nat.clog 2 x) : ℕ) : ℤ))
          (P' := fun m => HeapAt m a [((min i (Nat.clog 2 x) : ℕ) : ℤ), ((2 ^ i : ℕ) : ℤ)])
          (by simp [Atom.WS]) (fun m hm => readE hm 0 (by simp) (by simp [Atom.ev]) (by simp) hm)
          (bindE (x := (a : ℤ) + 1) (by simp) (by simp [Atom.WS]) (by simp [Atom.WS]) (by simp [Atom.ev, Op.app])
            (addr_two (by simp))
            (hgetE (x := ((2 ^ i : ℕ) : ℤ)) (P' := fun _ => True) (by simp [Atom.WS])
              (fun m hm => readE hm 1 (by simp) (by simp [Atom.ev]) (by simp) trivial)
              (bindE (x := if ((2 ^ i : ℕ) : ℤ) < (x : ℤ) then 1 else 0) (by simp) (by simp [Atom.WS])
                (by simp [Atom.WS]) (by simp [Atom.ev, Op.app])
                (xB (bnd (N := 1) (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)
                  (by exact_mod_cast Nat.one_lt_two_pow (by omega))))
                (bindE (x := ((min (i + 1) (Nat.clog 2 x) : ℕ) : ℤ)) (by simp) (by simp [Atom.WS])
                  (by simp [Atom.WS]) (by rw [← clog_succ x i]; simp [Atom.ev, Op.app])
                  (xB (by rw [Int.natAbs_natCast]; omega))
                  (bindE (x := ((2 ^ (i + 1) : ℕ) : ℤ)) (by simp) (by simp [Atom.WS]) (by simp [Atom.WS])
                    (by simp [Atom.ev, Op.app, pow_succ])
                    (xB (by rw [Int.natAbs_natCast]
                            exact lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) hi) hK2))
                    (outsE (by simp [Atom.WS]) (by simp [Atom.lmax]) (by simp [Atom.ev]))))))))
  exact wmono h (by simp only [clogW, List.length_cons, List.length_nil]; ring_nf; omega) le_rfl

/-! ### The schedule -/

theorem sch_range (d : ℤ) (hd : 0 ≤ d) : ∀ i : ℕ, 0 ≤ schStep^[i] d ∧ schStep^[i] d ≤ d
  | 0 => by simp [hd]
  | i + 1 => by
    obtain ⟨h0, h1⟩ := sch_range d hd i
    rw [Function.iterate_succ_apply']
    generalize schStep^[i] d = e at h0 h1
    unfold schStep
    split_ifs <;> omega

/-- The work of `schedP`. -/
def schedW (n K : ℕ) : ℕ := powW n + 50 * K + 50

theorem sched_twin (n K B : ℕ) (hB : 256 ≤ B) (hn : n < B) :
    IsTwin schedP 2 (fun ys _ => ys = [(n : ℤ), (K : ℤ)] ∧ True)
      (fun _ _ => [schStep^[K] ((2 ^ n : ℕ) : ℤ)]) (fun _ => schedW n K) (fun _ => B) := by
  have hn2 : 2 ^ n < 2 ^ B := Nat.pow_lt_pow_right (by norm_num) hn
  have hP : (((2 ^ n : ℕ) : ℤ)) < 2 ^ B := by exact_mod_cast hn2
  have h : IsTwin schedP 2 (fun ys _ => ys = [(n : ℤ), (K : ℤ)] ∧ True)
      (fun _ _ => [schStep^[K] ((2 ^ n : ℕ) : ℤ)]) _ (fun _ => B) :=
    foldE (s := fun i => [schStep^[i] ((2 ^ n : ℕ) : ℤ)]) 1 rfl (by simp [Atom.WS])
      (by simp [Atom.ev]) (by omega) (by simp [Atom.lmax]) (fun i _ => by simp)
      (by simp [schedStepP, LProg.WS, Atom.WS, outsP])
      (callE (pow_twin 2 n B (by norm_num) (by omega) hn2) (by rfl) (by simp [Atom.WS])
        (by simp [Atom.lmax]; omega) (by simp [argVals, Atom.ev]))
      (fun i a hi => by
        obtain ⟨g0, g1⟩ := sch_range ((2 ^ n : ℕ) : ℤ) (by positivity) i
        exact hgetE (x := schStep^[i] ((2 ^ n : ℕ) : ℤ)) (P' := fun _ => True) (by simp [Atom.WS])
          (fun m hm => readE hm 0 (by simp) (by simp [Atom.ev]) (by simp) trivial)
          (bindE (x := if 256 ≤ schStep^[i] ((2 ^ n : ℕ) : ℤ) then 1 else 0) (by simp) (by simp [Atom.WS])
            (by simp [Atom.WS]) (by simp [Atom.ev, Op.app])
            (xB (bnd (N := 1) (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)
              (by exact_mod_cast Nat.one_lt_two_pow (by omega))))
            (bindE (x := schStep^[i] ((2 ^ n : ℕ) : ℤ) / 128) (by simp) (by simp [Atom.WS])
              (by simp [Atom.WS]) (by simp [Atom.ev, Op.app])
              (xB (bnd (N := ((2 ^ n : ℕ) : ℤ)) (by omega) (by omega) hP))
              (bindE (x := (if 256 ≤ schStep^[i] ((2 ^ n : ℕ) : ℤ) then 1 else 0) *
                  (schStep^[i] ((2 ^ n : ℕ) : ℤ) / 128)) (by simp) (by simp [Atom.WS])
                (by simp [Atom.WS]) (by simp [Atom.ev, Op.app])
                (xB (bnd (N := ((2 ^ n : ℕ) : ℤ)) (by split_ifs <;> omega) (by split_ifs <;> omega) hP))
                (bindE (x := schStep^[i + 1] ((2 ^ n : ℕ) : ℤ)) (by simp) (by simp [Atom.WS])
                  (by simp [Atom.WS])
                  (by simp only [Atom.ev, Op.app]; simp [Function.iterate_succ_apply', schStep])
                  (xB (by
                    obtain ⟨k0, k1⟩ := sch_range ((2 ^ n : ℕ) : ℤ) (by positivity) (i + 1)
                    exact bnd (N := ((2 ^ n : ℕ) : ℤ)) (by omega) k1 hP))
                  (outsE (by simp [Atom.WS]) (by simp [Atom.lmax]) (by simp [Atom.ev])))))))
  exact wmono h (by simp only [schedW, List.length_cons, List.length_nil]; ring_nf; omega) le_rfl

end CfP

end LP

end IBC

end LinearQuerySynthesis


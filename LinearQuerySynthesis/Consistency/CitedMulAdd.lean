import LinearQuerySynthesis.Consistency.CitedSlc
import LinearQuerySynthesis.Consistency.CitedMulAddArith
import LinearQuerySynthesis.PaperRoute.S5.P_Spec_C_entry
import LinearQuerySynthesis.PaperRoute.S5.P_Spec_C_rec
import LinearQuerySynthesis.Elem.WordPerm
import LinearQuerySynthesis.Elem.Addr

/-! # Theorem F.1: the reversible complex multiply-accumulate -/

/-!
Both passes are instances of one generic statement, `exists_pass`.
-/

open scoped Matrix Matrix.Norms.L2Operator

namespace LinearQuerySynthesis

namespace Sec6

open Matrix Gates

namespace MulAddProof

/-! ### Two's complement words -/

/-- The bits of a number written as a sum of powers of two. -/
theorem bits_testBit : ∀ (m : ℕ) (v : Fin m → Bool) (i : Fin m),
    (∑ j : Fin m, if v j then 2 ^ (j : ℕ) else 0 : ℕ).testBit i = v i
  | 0, _, i => i.elim0
  | m + 1, v, i => by
    have hs : (∑ j : Fin m, if v j.succ then 2 ^ ((j.succ : Fin (m + 1)) : ℕ) else 0 : ℕ) =
        2 * ∑ j : Fin m, if v j.succ then 2 ^ (j : ℕ) else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Fin.val_succ, pow_succ]
      split_ifs <;> ring
    rw [Fin.sum_univ_succ, hs]
    obtain ⟨S, hS⟩ : ∃ S : ℕ, S = ∑ j : Fin m, if v j.succ then 2 ^ (j : ℕ) else 0 := ⟨_, rfl⟩
    rw [← hS]
    cases i using Fin.cases with
    | zero =>
      simp only [Fin.val_zero, Nat.testBit_zero, pow_zero]
      by_cases h0 : v 0 = true <;> simp [h0]
    | succ j =>
      rw [Fin.val_succ, Nat.testBit_add_one]
      have : ((if v 0 then 2 ^ ((0 : Fin (m + 1)) : ℕ) else 0) + 2 * S) / 2 = S := by
        rw [Fin.val_zero, pow_zero]
        split_ifs <;> omega
      rw [this, hS]
      exact bits_testBit m (fun j => v j.succ) j

/-- **Two's complement words are their own codes**: `intWord n (twos v) = v`. -/
theorem intWord_twos : ∀ {n : ℕ} (v : Fin n → Bool), intWord n (twos v) = v
  | 0, _ => funext fun i => i.elim0
  | m + 1, v => by
    funext i
    obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ∑ j : Fin (m + 1), if v j then 2 ^ (j : ℕ) else 0 :=
      ⟨_, rfl⟩
    have hS : (∑ j : Fin (m + 1), if v j then (2 : ℤ) ^ (j : ℕ) else 0) = (N : ℤ) := by
      rw [hN, Nat.cast_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> simp
    have hmod : twos v % 2 ^ (m + 1) = (N : ℤ) % 2 ^ (m + 1) := by
      rw [twos_eq, hS]
      split_ifs
      · rw [Int.sub_emod, Int.emod_self, sub_zero, Int.emod_emod_of_dvd _ (dvd_refl _)]
      · rw [sub_zero]
    have hcast : ((N : ℤ) % 2 ^ (m + 1)).toNat = N % 2 ^ (m + 1) := by
      rw [show ((2 : ℤ) ^ (m + 1)) = ((2 ^ (m + 1) : ℕ) : ℤ) by push_cast; rfl, ← Int.natCast_mod,
        Int.toNat_natCast]
    simp only [intWord]
    rw [hmod, hcast, Nat.testBit_mod_two_pow, decide_eq_true i.isLt, Bool.true_and, hN]
    exact bits_testBit (m + 1) v i

/-- `twos (intWord n z) ≡ z (mod 2^n)`. -/
theorem twos_intWord_emod : ∀ {n : ℕ} (z : ℤ), twos (intWord n z) % 2 ^ n = z % 2 ^ n
  | 0, z => by simp [twos]
  | m + 1, z => by
    have hp : (0 : ℤ) < 2 ^ (m + 1) := by positivity
    obtain ⟨N, hN⟩ : ∃ N : ℕ, N = (z % (2 ^ (m + 1) : ℤ)).toNat := ⟨_, rfl⟩
    have hN0 : (0 : ℤ) ≤ z % 2 ^ (m + 1) := Int.emod_nonneg _ hp.ne'
    have hNz : (N : ℤ) = z % 2 ^ (m + 1) := by rw [hN]; exact Int.toNat_of_nonneg hN0
    have hNlt : N < 2 ^ (m + 1) := by
      have : (N : ℤ) < 2 ^ (m + 1) := by rw [hNz]; exact Int.emod_lt_of_pos _ hp
      exact_mod_cast this
    have hsum : (∑ i : Fin (m + 1), if intWord (m + 1) z i then (2 : ℤ) ^ (i : ℕ) else 0) = N := by
      simp only [intWord, ← hN]; exact sum_testBit hNlt
    rw [twos_eq, hsum]
    split_ifs
    · rw [Int.sub_emod, Int.emod_self, sub_zero, Int.emod_emod_of_dvd _ (dvd_refl _), hNz,
        Int.emod_emod_of_dvd _ (dvd_refl _)]
    · rw [sub_zero, hNz, Int.emod_emod_of_dvd _ (dvd_refl _)]

theorem intWord_eq_of_emod {n : ℕ} {a b : ℤ} (h : a % 2 ^ n = b % 2 ^ n) :
    intWord n a = intWord n b := by
  funext i
  simp only [intWord, h]

/-- Subtracting what was added returns the accumulator (the bijection behind the in-place
update). -/
theorem cwAdd_cwAdd_neg (n : ℕ) (acc : CWord n → Bool) (u : ℤ × ℤ) :
    cwAdd n (cwAdd n acc u) (-u.1, -u.2) = acc := by
  have key : ∀ (a b : ℤ) (v : Fin n → Bool), a = twos v →
      intWord n (twos (intWord n (a + b)) + -b) = v := by
    intro a b v ha
    have h : (twos (intWord n (a + b)) + -b) % 2 ^ n = a % 2 ^ n := by
      rw [Int.add_emod, twos_intWord_emod, ← Int.add_emod, add_neg_cancel_right]
    rw [intWord_eq_of_emod h, ha, intWord_twos]
  funext p
  obtain ⟨b, i⟩ := p
  cases b
  · simp only [cwAdd, cwInt, Bool.false_eq_true, ite_false]
    exact congrFun (key _ _ (fun i => acc (false, i)) rfl) i
  · simp only [cwAdd, cwInt, ite_true]
    exact congrFun (key _ _ (fun i => acc (true, i)) rfl) i

/-- The bits of a sign-extended two's complement value. -/
theorem sext_bit {n' W : ℕ} (hW : n' + 1 ≤ W) (f : Fin (n' + 1) → Bool) {j : ℕ} (hj : j < W) :
    ((twos f % 2 ^ W).toNat).testBit j = f ⟨min j n', by omega⟩ := by
  obtain ⟨m, rfl⟩ : ∃ m, W = m + 1 := ⟨W - 1, by omega⟩
  rw [← Col.twos_sext f m (by omega)]
  have := congrFun (intWord_twos (fun i : Fin (m + 1) => f ⟨min (i : ℕ) n', by omega⟩)) ⟨j, hj⟩
  simpa only [intWord] using this

theorem cast_bit (N j : ℕ) : ((N / 2 ^ j % 2 : ℕ) : ZMod 2) = if N.testBit j then 1 else 0 := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (N / 2 ^ j) with h | h <;> simp [h]

theorem zmod2_eq_one_iff (r : ZMod 2) : r = 1 ↔ r.val = 1 := by revert r; decide

/-- **Reading a bit of a word**: if the wires `ws` hold `val` at word size `W ≥ n`, bit `i < n`
of the `n`-bit word of `val` is the wire `ws[i]`. -/
theorem holds_bit {w : ℕ → ZMod 2} {ws : List ℕ} {W n : ℕ} {val : ℤ}
    (h : SLC.Holds w ws W val) (hnW : n ≤ W) (i : Fin n) :
    decide (w (ws.getD i 0) = 1) = intWord n val i := by
  have hb := Elem.numW_testBit w ws i (by rw [h.1]; omega)
  have hnum : SLC.numW w ws = (val % 2 ^ W).toNat := by rw [← h.2, Int.toNat_natCast]
  have hi : intWord n val i = intWord W val (Fin.castLE hnW i) :=
    congrFun (Col.CEntry.intWord_castLE hnW val).symm i
  rw [hi]
  simp only [intWord, Fin.val_castLE]
  rw [Nat.testBit_eq_decide_div_mod_eq, ← hnum, ← hb]
  simp only [zmod2_eq_one_iff]

/-! ### One pass: a let-program on the six input components, written into a fresh word -/

/-- The input word of let-variable `u` (`0, 1`: `x`; `2, 3`: `y`; `4, 5`: `acc`). -/
def wordIn (n u : ℕ) (c : CWord n) : CWord n ⊕ CWord n ⊕ CWord n :=
  if u < 2 then Sum.inl c else if u < 4 then Sum.inr (Sum.inl c) else Sum.inr (Sum.inr c)

/-- The value of let-variable `u`: the real (`u` even) or imaginary (`u` odd) component of its
word. -/
def vIn (n : ℕ) (X : CWord n ⊕ CWord n ⊕ CWord n → Bool) (u : ℕ) : ℤ :=
  twos fun i : Fin n => X (wordIn n u (decide (u % 2 = 1), i))

/-- The `n`-bit output word of a pass: the low `n` bits of let-variables `6` (real) and `7`
(imaginary). -/
def outW (n : ℕ) (f : ℕ → ℤ) (p : CWord n) : Bool := intWord n (f (if p.1 then 7 else 6)) p.2

/-- **One pass, generic.** A let-program `es` of two expressions on the six components of
`x, y, acc`, with values in range at word size `2n + 2`, runs as a clean Appendix F circuit
writing `t ⊕ (low n bits of variables 6, 7)`. -/
theorem exists_pass (n : ℕ) (es : List SLC.WExp) (hok : SLC.LetsOK es 6) (hlen : es.length = 2)
    (hin : ∀ v : ℕ → ℤ, 1 ≤ n → (∀ u < 6, |v u| ≤ ((2 ^ (n - 1) : ℕ) : ℤ)) →
      SLC.LetsIn (2 * n + 2) es v 6)
    (hgates : (SLC.wcirc (2 * n + 2) 6 (SLC.letsProg 6 es)).length ≤ 2 + 240 * (n + 1) ^ 2) :
    ∃ (w : ℕ) (C : Circ ((CWord n ⊕ CWord n ⊕ CWord n) ⊕ CWord n ⊕ Fin w)),
      C.WF ∧ C.nonClifford ≤ 2 * (2 + 240 * (n + 1) ^ 2) ∧
      w ≤ 12 * (n + 1) + (2 + 240 * (n + 1) ^ 2) ∧
      ∀ x y acc t : CWord n → Bool,
        C.eval * ket (Sum.elim (Sum.elim x (Sum.elim y acc)) (Sum.elim t (zeros (Fin w)))) =
          ket (Sum.elim (Sum.elim x (Sum.elim y acc))
            (Sum.elim (fun p => xor (t p)
              (outW n (SLC.letsEval es (vIn n (Sum.elim x (Sum.elim y acc))) 6) p))
              (zeros (Fin w)))) := by
  rcases n with _ | n'
  · -- `CWord 0` is empty: the empty circuit
    refine ⟨0, [], fun g hg => by simp at hg, by simp [Circ.nonClifford], by omega,
      fun x y acc t => ?_⟩
    have ht : (fun p : CWord 0 => xor (t p)
        (outW 0 (SLC.letsEval es (vIn 0 (Sum.elim x (Sum.elim y acc))) 6) p)) = t :=
      funext fun p => p.2.elim0
    rw [ht]
    simp [Circ.eval]
  · -- the word size and the compiled let-program
    obtain ⟨W, hWdef⟩ : ∃ W, W = 2 * (n' + 1) + 2 := ⟨_, rfl⟩
    rw [← hWdef] at hin hgates
    have hW : 1 ≤ W := by omega
    have hnW : n' + 1 ≤ W := by omega
    have hpow : 2 ^ (n' + 1 - 1) < 2 ^ (W - 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    have h0in : ∀ i < 6, SLC.InRange W ((fun _ => (0 : ℤ)) i) := fun i _ =>
      SLC.WExp.inRange_of_abs (m := 0) (by simp) (by positivity)
    have h0lets : SLC.LetsIn W es (fun _ => 0) 6 := hin _ (by omega) fun u _ => by simp
    obtain ⟨hwfgs, hhold0, -⟩ := SLC.letCirc_spec hW hok (fun _ => 0) h0in h0lets
    have hbelow := Elem.letCirc_below hW hok (fun _ => 0) h0in h0lets
    -- inputs: wire `t < 6 W` is bit `min (t % W) n'` of the component `t / W` (fan-out)
    let src : Fin (6 * W) → Option (CWord (n' + 1) ⊕ CWord (n' + 1) ⊕ CWord (n' + 1)) :=
      fun t => some (wordIn (n' + 1) (t / W) (decide (t / W % 2 = 1),
        ⟨min (t % W) n', by omega⟩))
    -- outputs: bit `i` of let-variable `6` (real) or `7` (imaginary)
    let out : CWord (n' + 1) → ℕ := fun p =>
      (SLC.wout W 6 (SLC.letsProg 6 es) (SLC.letsReg 6 es (if p.1 then 7 else 6))).getD p.2 0
    have hu : ∀ p : CWord (n' + 1), (if p.1 then 7 else 6) < 6 + es.length := fun p => by
      rw [hlen]; split_ifs <;> omega
    have hout : ∀ p, out p < 6 * W + (SLC.wcirc W 6 (SLC.letsProg 6 es)).length := by
      intro p
      have hl := (hhold0 _ (hu p)).1
      have hlt : (p.2 : ℕ) < (SLC.wout W 6 (SLC.letsProg 6 es)
          (SLC.letsReg 6 es (if p.1 then 7 else 6))).length := by
        rw [hl]; have := p.2.2; omega
      simp only [out]
      rw [List.getD_eq_getElem _ _ hlt]
      exact hbelow _ (hu p) _ (List.getElem_mem hlt)
    obtain ⟨C, hCwf, hCnc, hCsem⟩ := exists_circ_of_slc hwfgs src out hout
    refine ⟨6 * W + (SLC.wcirc W 6 (SLC.letsProg 6 es)).length, C, hCwf,
      hCnc.trans (Nat.mul_le_mul_left 2 hgates), by rw [hWdef] at hgates ⊢; linarith,
      fun x y acc t => ?_⟩
    rw [hCsem]
    -- the run on the fanned-out qubits is the run on the input words of the let-program
    obtain ⟨X, hX⟩ : ∃ X, X = Sum.elim x (Sum.elim y acc) := ⟨_, rfl⟩
    rw [← hX]
    have hv : ∀ u < 6, |vIn (n' + 1) X u| ≤ ((2 ^ (n' + 1 - 1) : ℕ) : ℤ) := by
      intro u _
      obtain ⟨h1, h2⟩ := Col.CEntry.twos_bounds fun i : Fin (n' + 1) =>
        X (wordIn (n' + 1) u (decide (u % 2 = 1), i))
      simp only [vIn, Nat.add_sub_cancel, Nat.cast_pow, Nat.cast_ofNat]
      exact abs_le.2 ⟨h1, h2.le⟩
    have hinR : ∀ i < 6, SLC.InRange W (vIn (n' + 1) X i) := fun i hi =>
      SLC.WExp.inRange_of_abs (hv i hi) hpow
    obtain ⟨-, hhold, -⟩ := SLC.letCirc_spec hW hok _ hinR (hin _ (by omega) hv)
    have hin_eq : ∀ t < 6 * W, slcIn src X t = SLC.inBits W 6 (vIn (n' + 1) X) t := by
      intro t ht
      simp only [slcIn, ht, ↓reduceDIte, src, SLC.inBits, ↓reduceIte]
      rw [cast_bit, vIn, sext_bit hnW _ (Nat.mod_lt _ (by omega))]
    have hbit : ∀ p : CWord (n' + 1),
        decide (SLC.run (slcIn src X) (6 * W) (SLC.wcirc W 6 (SLC.letsProg 6 es)) (out p) = 1) =
          outW (n' + 1) (SLC.letsEval es (vIn (n' + 1) X) 6) p := by
      intro p
      rw [Elem.run_congr hwfgs (fun i hi => hin_eq i hi) (out p) (hout p)]
      exact holds_bit (hhold _ (hu p)) hnW p.2
    simp only [hbit]

end MulAddProof

end Sec6

end LinearQuerySynthesis

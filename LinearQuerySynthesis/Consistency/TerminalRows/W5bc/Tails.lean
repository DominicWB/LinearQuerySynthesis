import LinearQuerySynthesis.Consistency.TerminalRows.W5bc.Derive
set_option autoImplicit false

/-!
# The three tails and the generic twins

On the environment `e85` of the derivation:
* `numsT_twin`: `W, A, card i, low`, the read `j = 1` (`card i · low · 2^(K L)`, `2^K`), then the reads
  `j = 2, …, L + 1` (`powOut`: `card i · low · 2^(K u)` by one `powG`, then `2^K`); `encL rowNums`;
* `mgT_twin`: `(2^tD + u) / (u + 1)`, `u < L`; `encL mgL`;
* `preT_twin`: the block `L4`, then the 47 prefix numbers; `encL preList`.
`nums_twin`, `Ok.mgT_twin`, `pre_twin`: the generic twins on the twelve numbers (`der_twin` + tail).
-/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

namespace W5bc

open TN

/-- A constant output of atoms on a fixed environment. -/
theorem outsC {k : ℕ} (V : List ℤ) (as : List Atom) (B : ℕ) (hws : ∀ a ∈ as, a.WS k)
    (hl : ∀ a ∈ as, a.lmax ≤ B) {O : List ℤ} (hO : as.map (Atom.ev V) = O) :
    IsTwin (outsP as) k (fun xs _ => xs = V) (fun _ _ => O) (fun _ => 2 * as.length) (fun _ => B) :=
  (isTwin_outs (pre := fun xs _ => xs = V) (B := fun _ => B) as hws
    (fun _ _ hZ a ha => TW5.lit_lt_of_le (le_trans (hl a ha) hZ))).mono (fun _ _ _ hp => hp)
    (fun xs _ _ hp => by rw [hp, hO]) (fun _ => le_rfl) (fun _ => le_rfl)

/-- **`card i · low · 2^(K e)` and `2^K`** at depth `d` (`e` at level `d - 1`). -/
theorem powOut_twin {d : ℕ} (V : List ℤ) (hV : V.length = d) (hd : 86 ≤ d) {K e c M B : ℕ}
    (h1 : V.getD 1 0 = K) (he : V.getD (d - 1) 0 = e) (hc : V.getD 84 0 = c) (hM : V.getD 12 0 = M)
    (hKe : K * e < B) (hval : c * 2 ^ (K * e) < 2 ^ B) (hB2 : 2 ≤ B) :
    IsTwin (powOut d) d (fun xs _ => xs = V) (fun _ _ => [((c * 2 ^ (K * e) : ℕ) : ℤ), (M : ℤ)])
      (fun _ => 20 + 14 * (K * e)) (fun _ => B) := by
  have gl : ∀ (l : List ℤ) (j : ℕ), j < d → (V ++ l).getD j 0 = V.getD j 0 :=
    fun l j hj => List.getD_append _ _ _ _ (by omega)
  have t4 := outsC (k := d + 4) (V ++ [((K * e : ℕ) : ℤ)] ++ [((2 ^ (K * e) : ℕ) : ℤ), 0] ++
    [((c * 2 ^ (K * e) : ℕ) : ℤ)]) [av (d + 3), av 12] B (by simp [Atom.WS]; omega)
    (by simp [Atom.lmax]) (O := [((c * 2 ^ (K * e) : ℕ) : ℤ), (M : ℤ)]) (by
      simp only [List.map_cons, List.map_nil, Atom.ev, List.append_assoc, List.cons_append, List.nil_append]
      rw [getD_app hV 3, gl _ 12 (by omega), hM]; rfl)
  have t3 := lets_twin' [(.mul, av 84, av (d + 1))] (V ++ [((K * e : ℕ) : ℤ)] ++ [((2 ^ (K * e) : ℕ) : ℤ), 0])
    (k := d + 3) (by simp [hV]) (O := [((c * 2 ^ (K * e) : ℕ) : ℤ), (M : ℤ)]) (WB := 4) (BB := B) (by
      have e : letsEnv [(.mul, av 84, av (d + 1))] (V ++ [((K * e : ℕ) : ℤ)] ++ [((2 ^ (K * e) : ℕ) : ℤ), 0]) =
          V ++ [((K * e : ℕ) : ℤ)] ++ [((2 ^ (K * e) : ℕ) : ℤ), 0] ++ [((c * 2 ^ (K * e) : ℕ) : ℤ)] := by
        simp only [letsEnv, Atom.ev, Op.app]
        rw [show V ++ [((K * e : ℕ) : ℤ)] ++ [((2 ^ (K * e) : ℕ) : ℤ), 0] =
          V ++ [((K * e : ℕ) : ℤ), ((2 ^ (K * e) : ℕ) : ℤ), 0] by simp, getD_app hV 1, gl _ 84 (by omega), hc]
        push_cast; rfl
      rw [e]; exact t4) (by simp [LetsWS, Atom.WS]; omega) _ B le_rfl le_rfl (by
      intro v hv
      simp only [letsEnv, List.drop_left' (show (V ++ [((K * e : ℕ) : ℤ)] ++ [((2 ^ (K * e) : ℕ) : ℤ), 0]).length =
        d + 3 by simp [hV]), Atom.ev, Op.app, List.mem_singleton] at hv
      rw [hv, show V ++ [((K * e : ℕ) : ℤ)] ++ [((2 ^ (K * e) : ℕ) : ℤ), 0] =
          V ++ [((K * e : ℕ) : ℤ), ((2 ^ (K * e) : ℕ) : ℤ), 0] by simp, getD_app hV 1, gl _ 84 (by omega), hc]
      simpa only [List.getD_cons_succ, List.getD_cons_zero, ← Nat.cast_mul] using natAbs_cast_lt hval)
  have t2 := powG_twin (k := d + 1) (c := av d) (V ++ [((K * e : ℕ) : ℤ)]) (by simp [hV]) (K * e)
    (by rw [Atom.ev, List.getD_append_right _ _ _ _ (by omega), hV, Nat.sub_self]; rfl)
    (by simp [Atom.WS]) rfl t3 _ B le_rfl le_rfl hKe hB2
  have t1 := lets_twin' [(.mul, av 1, av (d - 1))] V (k := d) hV
    (O := [((c * 2 ^ (K * e) : ℕ) : ℤ), (M : ℤ)]) (WB := 13 + 14 * (K * e) + (1 + 2 * 2)) (BB := B)
    (by
      have e : letsEnv [(.mul, av 1, av (d - 1))] V = V ++ [((K * e : ℕ) : ℤ)] := by
        simp only [letsEnv, Atom.ev, Op.app, h1, he]; push_cast; rfl
      rw [e]; exact t2) (by simp [LetsWS, Atom.WS]; omega) _ B le_rfl le_rfl (by
      intro v hv
      simp only [letsEnv, List.drop_left' hV, Atom.ev, Op.app, h1, he, List.mem_singleton] at hv
      rw [hv, show (K : ℤ) * (e : ℤ) = ((K * e : ℕ) : ℤ) by push_cast; rfl]
      exact natAbs_cast_lt (lt_of_lt_of_le hKe Nat.lt_two_pow_self.le))
  exact t1.mono (fun _ _ _ hp => hp) (fun _ _ _ _ => rfl) (fun _ => by simp only [List.length_singleton]; omega)
    (fun _ => le_rfl)

namespace Inp

variable {I : Inp}

theorem Ok.B2 (h : I.Ok) {B : ℕ} (hB : I.Big < 2 ^ B) : 2 ≤ B := by
  obtain ⟨-, -, -, bD, -⟩ := h.big
  by_contra hc
  have : 2 ^ B ≤ 2 ^ 1 := two_pow_le_two_pow (by omega)
  omega

theorem e85_len : I.e85.length = 85 := rfl

theorem rowNums_eq : encL I.rowNums = [(I.W : ℤ), (I.A : ℤ), (I.ci : ℤ), (I.low : ℤ)] ++
    ([((I.ci * I.low * 2 ^ (I.K * I.L) : ℕ) : ℤ), ((2 ^ I.K : ℕ) : ℤ)] ++
      (List.range I.L).flatMap fun u => [((I.ci * I.low * 2 ^ (I.K * u) : ℕ) : ℤ), ((2 ^ I.K : ℕ) : ℤ)]) := by
  simp only [Inp.rowNums, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map, encL,
    List.map_cons, List.map_nil, List.map_flatMap, Inp.divs, Inp.inMod, ↓reduceIte, Nat.succ_ne_zero,
    Nat.succ.injEq, Nat.succ_sub_succ_eq_sub, Nat.sub_zero, mul_one, List.cons_append, List.nil_append, pow_mul,
    mul_assoc]

theorem Ok.powEntry (h : I.Ok) {B : ℕ} (hB : I.Big < 2 ^ B) :
    ∀ u ≤ I.L, IsTwin (powOut 86) 86 (fun ys _ => ys = I.e85 ++ [(u : ℤ)])
      (fun _ _ => [((I.ci * I.low * 2 ^ (I.K * u) : ℕ) : ℤ), ((2 ^ I.K : ℕ) : ℤ)])
      (fun _ => 20 + 14 * (I.K * I.L)) (fun _ => B) := by
  obtain ⟨-, -, -, bD, -⟩ := h.big
  obtain ⟨-, -, -, hcl⟩ := h.dom
  have B2 := h.B2 hB
  have l1 := (h.low1).2.2
  have pv : ∀ u ≤ I.L, I.ci * I.low * 2 ^ (I.K * u) < 2 ^ B := fun u hu => by
    rw [pow_mul]; exact lt_of_le_of_lt (hcl u hu) (by omega)
  have pK : ∀ u ≤ I.L, I.K * u < B := fun u hu => by
    have a := hcl u hu
    have b : (2 ^ I.K) ^ u ≤ I.ci * I.low * (2 ^ I.K) ^ u := le_one_mul (Nat.mul_pos h.c1 l1)
    rw [← pow_mul] at a b
    exact pow_lt_of (by omega)
  have hp : ∀ u ≤ I.L, IsTwin (powOut 86) 86 (fun ys _ => ys = I.e85 ++ [(u : ℤ)])
      (fun _ _ => [((I.ci * I.low * 2 ^ (I.K * u) : ℕ) : ℤ), ((2 ^ I.K : ℕ) : ℤ)])
      (fun _ => 20 + 14 * (I.K * I.L)) (fun _ => B) := fun u hu =>
    (powOut_twin (I.e85 ++ [(u : ℤ)]) (by simp [e85_len]) le_rfl (K := I.K) (e := u) (c := I.ci * I.low)
      (M := 2 ^ I.K) (by rw [List.getD_append _ _ _ _ (by simp [e85_len])]; rfl)
      (by rw [List.getD_append_right _ _ _ _ (by simp [e85_len]), e85_len]; rfl)
      (by rw [List.getD_append _ _ _ _ (by simp [e85_len])]; rfl)
      (by rw [List.getD_append _ _ _ _ (by simp [e85_len])]; rfl) (pK u hu) (pv u hu) B2).mono
      (fun _ _ _ hp => hp) (fun _ _ _ _ => rfl)
      (fun _ => by have := Nat.mul_le_mul_left I.K hu; omega) (fun _ => le_rfl)
  exact hp

theorem Ok.firstEntry (h : I.Ok) {B : ℕ} (hB : I.Big < 2 ^ B) :
    IsTwin (.bind .add (av 0) (al 0) (powOut 86)) 85 (fun xs _ => xs = I.e85)
      (fun _ _ => [((I.ci * I.low * 2 ^ (I.K * I.L) : ℕ) : ℤ), ((2 ^ I.K : ℕ) : ℤ)])
      (fun _ => 1+(20+14*(I.K*I.L))) (fun _ => B) := by
  exact lets_twin' [(.add, av 0, al 0)] I.e85 (k := 85) rfl (O := _) (WB := _) (BB := B)
    (by
      have e : letsEnv [(.add, av 0, al 0)] I.e85 = I.e85 ++ [(I.L : ℤ)] := by
        simp only [letsEnv, Atom.ev, Op.app, add_zero]; rfl
      rw [e]; exact h.powEntry hB I.L le_rfl) (by simp [LetsWS, Atom.WS]) _ B le_rfl le_rfl (by
      intro v hv
      simp only [letsEnv, List.drop_left' e85_len, Atom.ev, Op.app, List.mem_singleton, add_zero] at hv
      rw [hv, show I.e85.getD 0 0 = (I.L : ℤ) from rfl]
      have hK : 1 ≤ I.K := by
        by_contra! he
        have hP := h.pK
        have := h.p2
        rw [show I.K = 0 by omega, pow_zero] at hP
        omega
      have lK := Nat.le_mul_of_pos_left I.L hK
      have dom := h.dom.1
      have lb : I.L ≤ I.X := by unfold X; omega
      have bd := h.big.2.2.2.1
      exact natAbs_cast_lt (by omega))


theorem out83 (I : Inp) : I.e85.getD 83 0 = (I.W : ℤ) := rfl
theorem out58 (I : Inp) : I.e85.getD 58 0 = (I.A : ℤ) := rfl
theorem out10 (I : Inp) : I.e85.getD 10 0 = (I.ci : ℤ) := rfl
theorem out28 (I : Inp) : I.e85.getD 28 0 = (I.low : ℤ) := rfl
theorem out0 (I : Inp) : I.e85.getD 0 0 = (I.L : ℤ) := rfl

theorem header (I : Inp) (B : ℕ) :
    IsTwin (outsP [av 83,av 58,av 10,av 28]) 85 (fun xs _ => xs=I.e85)
      (fun _ _ => [(I.W:ℤ), (I.A:ℤ), (I.ci:ℤ), (I.low:ℤ)]) (fun _ => 8) (fun _=>B) := by
  apply outsC I.e85 _ B (by simp [Atom.WS]) (by simp [Atom.lmax])
  simp only [List.map_cons, List.map_nil, av, Atom.ev, out83, out58, out10, out28]

theorem Ok.loopEntries (h : I.Ok) {B : ℕ} (hB : I.Big < 2 ^ B) :
    IsTwin (.loop (av 0) (powOut 86)) 85 (fun xs _ => xs=I.e85)
      (fun _ _ => (List.range I.L).flatMap fun u =>
        [((I.ci * I.low * 2 ^ (I.K * u) : ℕ) : ℤ), ((2 ^ I.K : ℕ) : ℤ)])
      (fun _ => 2+I.L*(20+14*(I.K*I.L)+2)) (fun _ => B) :=
  loopG_twin (c := av 0) I.e85 e85_len I.L (out0 I) (by simp [Atom.WS]) rfl
    _ (h.powEntry hB 0 (Nat.zero_le _)).ws
    (fun u hu => h.powEntry hB u hu.le) _ B le_rfl le_rfl

/-- **The row numbers** on `e85`. -/
theorem Ok.numsT_twin (h : I.Ok) {B : ℕ} (hB : I.Big < 2 ^ B) :
    IsTwin numsT 85 (fun xs _ => xs = I.e85) (fun _ _ => encL I.rowNums)
      (fun _ => 8 + ((1 + (20 + 14 * (I.K * I.L))) + (2 + I.L * (20 + 14 * (I.K * I.L) + 2)))) (fun _ => B) := by
  have comb := (header I B).seq ((h.firstEntry hB).seq (h.loopEntries hB)
    (fun _ _ _ hp => hp)) (fun _ _ _ hp => hp)
  rw [rowNums_eq]
  exact comb

end Inp

end W5bc

end LP

end IBC

end LinearQuerySynthesis

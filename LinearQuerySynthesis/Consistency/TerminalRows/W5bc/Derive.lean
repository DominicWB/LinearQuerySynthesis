import LinearQuerySynthesis.Consistency.TerminalRows.W5bc.Facts
set_option autoImplicit false

/-!
# The derivation `derP` is a twin

`der_twin`: from the twelve numbers `I.V`, `derP T` builds the 85-entry environment `I.e85` (the
powers `2^K, 2^K₁, 2^K₂, 2^Bbits`, the numbers `E1n`, the sizes `Aq, A, cl`, `tD`, `2^tD`, the numbers
`E3n`) and runs `T` there, with work `Wd + WT` and every number below `2^B` once `Big < 2^B`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

namespace W5bc

open TN

theorem drop_encL {V : List ℤ} {k : ℕ} (hV : V.length = k) {l : List ℕ} {B : ℕ}
    (h : ∀ x ∈ l, x < 2 ^ B) : ∀ v ∈ (V ++ encL l).drop k, v.natAbs < 2 ^ B := by
  intro v hv
  rw [List.drop_left' hV] at hv
  simp only [encL, List.mem_map] at hv
  obtain ⟨x, hx, rfl⟩ := hv
  exact natAbs_cast_lt (h x hx)

namespace Inp

variable {I : Inp}

theorem Ok.env1 (h : I.Ok) : letsEnv L1 I.e18 = I.e55 := by
  have q := h.q
  have p1 : 1 ≤ I.P := by have := h.p2; omega
  simp only [L1, letsEnv, Inp.e55, Inp.e18, Inp.e16, Inp.e14, Inp.e12, Inp.V, Inp.E1n, encL, List.map_cons,
    List.map_nil, Atom.ev, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ,
    List.getD_cons_zero, List.cons.injEq, true_and]
  simp only [Inp.cS, Inp.cWB, Inp.cWc, Inp.cMA, Inp.low, Inp.X, Inp.bigQ, Inp.E, Inp.xA, Inp.EA, ← q]
  and_intros
  all_goals first | trivial | omega

theorem Ok.env3 (_ : I.Ok) : letsEnv L3 I.e64 = I.e85 := by
  simp only [L3, letsEnv, Inp.e85, Inp.e64, Inp.e62, Inp.e61, Inp.e59, Inp.e57, Inp.e55, Inp.e18, Inp.e16,
    Inp.e14, Inp.e12, Inp.V, Inp.E1n, Inp.E3n, encL, List.map_cons, List.map_nil, Atom.ev, Op.app,
    List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero,
    List.cons.injEq, true_and]
  simp only [Inp.A, Inp.cl, Inp.Aq, Inp.tD, Inp.W, Inp.w1, Inp.w2, Inp.w3, Inp.w4, Inp.w5]
  and_intros
  all_goals trivial

theorem env2 : letsEnv [(.mul, al 2, av 56)] I.e61 = I.e62 := by
  simp only [letsEnv, Inp.e62, Atom.ev, Op.app]
  rw [show I.e61.getD 56 0 = (Nat.size I.bigQ : ℤ) from rfl, Inp.tD, Inp.Aq]
  push_cast; ring_nf

theorem Ok.E1n_lt (h : I.Ok) {B : ℕ} (hB : I.Big < 2 ^ B) : ∀ x ∈ I.E1n, x < 2 ^ B := by
  obtain ⟨bq, bT, bxA, bD, -, bBb, bE, bEA, -⟩ := h.big
  obtain ⟨hX, hl, hM, -⟩ := h.dom
  obtain ⟨c1, m1, l1⟩ := h.low1
  have q1 := h.Q1
  have p2 := h.p2
  have k1 := h.k1
  have f1 : 2 ^ I.K₂ * 2 ^ I.K₁ ≤ 2 ^ I.K₁ * (2 ^ I.K₂ * 2 ^ I.K₁) := le_one_mul Nat.one_le_two_pow
  have f2 : 2 ^ I.K₁ * (2 ^ I.K₂ * 2 ^ I.K₁) ≤ I.cS := le_mul_one q1
  have eWB : I.cWB = I.cS * 2 := rfl
  have eWc : I.cWc = 2 * I.cS := rfl
  have f3 : I.cWB ≤ I.cWB * I.cWc := le_mul_one (by omega)
  have f4 : I.cWB * I.cWc ≤ I.low := le_mul_one m1
  have f5 : I.L + 1 ≤ I.cMA := le_mul_one k1
  have f6 : I.cMA ≤ I.low := le_one_mul (by omega)
  have eX : I.X = I.k + I.s + I.L := rfl
  have g1 : I.X + 1 ≤ I.Q * (I.X + 1) := le_one_mul q1
  have g2 : I.Q + 1 ≤ (I.Q + 1) * (I.Q + 1) := le_mul_one (by omega)
  have g3 : (I.Q + 1) * (I.Q + 1) ≤ 2 ^ I.Bb * ((I.Q + 1) * (I.Q + 1)) := le_one_mul Nat.one_le_two_pow
  have eB : I.bigQ = I.low + 2 ^ I.K + (I.Q * (I.X + 1) + I.X + I.L + I.s) +
      2 ^ I.Bb * ((I.Q + 1) * (I.Q + 1)) := by unfold Inp.bigQ; rw [h.q]
  have x1 : I.L + 2 ≤ (I.L + 2) * 2 ^ I.K := le_mul_one Nat.one_le_two_pow
  have x2 : 2 * I.L + 2 ≤ (2 * I.L + 2) * I.P := le_mul_one (by omega)
  have x3 : (2 * I.L + 2) * I.P ≤ (2 * I.L + 2) * I.P * I.P := le_mul_one (by omega)
  have eA : I.xA = (I.L + 2) * 2 ^ I.K + (2 * I.L + 2) * I.P * I.P := rfl
  have eE : I.E = I.Bb + I.D + I.D + 4 := rfl
  have b1 : I.Bb < 2 ^ I.Bb := Nat.lt_two_pow_self
  have b2 : I.D < 2 ^ I.D := Nat.lt_two_pow_self
  have n1 : 1 ≤ 2 ^ I.K := Nat.one_le_two_pow
  have n2 : 1 ≤ 2 ^ I.D := Nat.one_le_two_pow
  have n3 : 1 ≤ 2 ^ I.Bb := Nat.one_le_two_pow
  have n4 : 1 ≤ 2 ^ I.tD := Nat.one_le_two_pow
  have kK : I.K < 2 ^ I.K := Nat.lt_two_pow_self
  have pP := h.P1_lt
  suffices hs : ∀ x ∈ I.E1n, x ≤ I.Big from fun x hx => lt_of_le_of_lt (hs x hx) hB
  simp only [Inp.E1n, List.forall_mem_cons]
  and_intros
  all_goals first | omega | simp

theorem Ok.E3n_lt (h : I.Ok) {B : ℕ} (hB : I.Big < 2 ^ B) : ∀ x ∈ I.E3n, x < 2 ^ B := by
  obtain ⟨-, -, -, bD, bW, -, -, -, -⟩ := h.big
  obtain ⟨-, -, -, hcl⟩ := h.dom
  have c0 := hcl 0 (Nat.zero_le _)
  rw [pow_zero, mul_one] at c0
  have a1 := h.Aq_le.1
  have t1 : 11 * I.L + 26 ≤ I.tD * (11 * I.L + 26) := le_one_mul (by unfold Inp.tD; omega)
  have eW : I.W = I.w5 + I.K₁ + I.K₂ := by
    simp only [Inp.W, Inp.w5, Inp.w4, Inp.w3, Inp.w2, Inp.w1, Inp.tD]
  have e5 : I.w5 = I.w4 + I.tD * (11 * I.L + 26) := rfl
  have e4 : I.w4 = I.w3 + (3 * (I.qQ + 14) + 34 + 8) := rfl
  have e3 : I.w3 = I.w2 + (I.Aq + 4) := rfl
  have e2 : I.w2 = I.w1 + 25 * (I.A + I.cl) := rfl
  have e1 : I.w1 = 2 + (2 * I.A + I.cl + 4) := rfl
  suffices hs : ∀ x ∈ I.E3n, x ≤ I.Big from fun x hx => lt_of_le_of_lt (hs x hx) hB
  simp only [Inp.E3n, List.forall_mem_cons]
  and_intros
  all_goals first | omega | simp

/-- **The derivation.** -/
theorem Ok.der_twin (h : I.Ok) {B : ℕ} (hB : I.Big < 2 ^ B) {T : LProg} {O : List ℤ} {WT : ℕ}
    (hT : IsTwin T 85 (fun ys _ => ys = I.e85) (fun _ _ => O) (fun _ => WT) (fun _ => B)) :
    IsTwin (derP T) 12 (fun xs _ => xs = I.V) (fun _ _ => O) (fun _ => I.Wd + WT) (fun _ => B) := by
  obtain ⟨bq, bT, bxA, bD, -, bBb, -, -, btD⟩ := h.big
  obtain ⟨-, hl, hM, -⟩ := h.dom
  obtain ⟨c1, m1, l1⟩ := h.low1
  have lt : ∀ x, x ≤ I.Big → x < 2 ^ B := fun x hx => lt_of_le_of_lt hx hB
  have plt : ∀ x, 2 ^ x ≤ I.Big → x < B := fun x hx => pow_lt_of (lt _ hx)
  have hK1 : 2 ^ I.K₁ ≤ I.low := le_trans (le_trans (le_mul_one (Nat.mul_pos (Nat.two_pow_pos _)
    (Nat.two_pow_pos _))) (le_mul_one h.Q1)) (le_trans (le_mul_one (by norm_num)) (le_trans
    (le_mul_one (by unfold Inp.cWc; omega)) (le_mul_one m1)))
  have hK2 : 2 ^ I.K₂ ≤ I.low := le_trans (le_trans (le_trans (le_mul_one Nat.one_le_two_pow)
    (le_one_mul Nat.one_le_two_pow)) (le_mul_one h.Q1)) (le_trans (le_mul_one (by norm_num)) (le_trans
    (le_mul_one (by unfold Inp.cWc; omega)) (le_mul_one m1)))
  have B2 : 2 ≤ B := by
    have := plt 1 (by omega)
    have := plt (I.K) (by omega)
    omega
  have t11 : IsTwin (letsP L3 T) 64 (fun xs _ => xs = I.e64) (fun _ _ => O) (fun _ => 21 + WT) (fun _ => B) :=
    lets_twin' L3 I.e64 (show I.e64.length = 64 from rfl) (by rw [h.env3]; exact hT) (by simp [LetsWS, L3, Atom.WS]) _ _ le_rfl le_rfl
      (by rw [h.env3]; exact drop_encL (V := I.e64) (k := 64) rfl (h.E3n_lt hB))
  have t10 := powG_twin (k := 62) (c := av 61) I.e62 rfl I.tD rfl (by simp [Atom.WS]) rfl t11 _ B le_rfl le_rfl
    (plt _ bT) B2
  have t9 : IsTwin (letsP [(.mul, al 2, av 56)] (powG 62 (av 61) (letsP L3 T))) 61 (fun xs _ => xs = I.e61)
      (fun _ _ => O) (fun _ => 1 + (13 + 14 * I.tD + (21 + WT))) (fun _ => B) :=
    lets_twin' _ I.e61 (show I.e61.length = 61 from rfl) (by rw [env2]; exact t10) (by simp [LetsWS, Atom.WS])
      _ _ le_rfl le_rfl (by rw [env2]; exact drop_encL (V := I.e61) (k := 61) (l := [I.tD]) rfl (by simpa using lt _ btD))
  have t8 := sizeG_twin (k := 59) (x0 := av 54) (c := av 1) I.e59 rfl (I.P - 1) I.K rfl rfl h.P1_lt
    (by simp [Atom.WS]) rfl (by simp [Atom.WS]) rfl t9 _ B le_rfl le_rfl (lt _ (by have := h.P1_lt; omega)) B2
  have t7 := sizeG_twin (k := 57) (x0 := av 51) (c := av 53) I.e57 rfl I.xA I.EA rfl rfl h.xA_lt
    (by simp [Atom.WS]) rfl (by simp [Atom.WS]) rfl t8 _ B le_rfl le_rfl (lt _ bxA.le) B2
  have t6 := sizeG_twin (k := 55) (x0 := av 41) (c := av 44) I.e55 rfl I.bigQ I.E rfl rfl h.bigQ_lt
    (by simp [Atom.WS]) rfl (by simp [Atom.WS]) rfl t7 _ B le_rfl le_rfl (lt _ (by omega)) B2
  have t5 : IsTwin (letsP L1 (sizeG 55 (av 41) (av 44) (sizeG 57 (av 51) (av 53) (sizeG 59 (av 54) (av 1)
      (letsP [(.mul, al 2, av 56)] (powG 62 (av 61) (letsP L3 T))))))) 20 (fun xs _ => xs = I.e18) (fun _ _ => O)
      (fun _ => 35 + (13 + 16 * I.E + (13 + 16 * I.EA + (13 + 16 * I.K + (1 + (13 + 14 * I.tD + (21 + WT)))))))
      (fun _ => B) :=
    lets_twin' L1 I.e18 (show I.e18.length = 20 from rfl) (by rw [h.env1]; exact t6) (by simp [LetsWS, L1, Atom.WS]) _ _ le_rfl le_rfl
      (by rw [h.env1]; exact drop_encL (V := I.e18) (k := 20) rfl (h.E1n_lt hB))
  have t4 := powG_twin (k := 18) (c := av 5) I.e16 rfl I.Bb rfl (by simp [Atom.WS]) rfl t5 _ B le_rfl le_rfl
    (plt _ bBb) B2
  have t3 := powG_twin (k := 16) (c := av 3) I.e14 rfl I.K₂ rfl (by simp [Atom.WS]) rfl t4 _ B le_rfl le_rfl
    (plt _ (by omega)) B2
  have t2 := powG_twin (k := 14) (c := av 2) I.e12 rfl I.K₁ rfl (by simp [Atom.WS]) rfl t3 _ B le_rfl le_rfl
    (plt _ (by omega)) B2
  have t1 := powG_twin (k := 12) (c := av 1) I.V rfl I.K rfl (by simp [Atom.WS]) rfl t2 _ B le_rfl le_rfl
    (plt _ (by omega)) B2
  refine t1.mono (fun _ _ _ hp => hp) (fun _ _ _ _ => rfl) (fun _ => ?_) (fun _ => le_rfl)
  unfold Inp.Wd; omega

end Inp

end W5bc

end LP

end IBC

end LinearQuerySynthesis

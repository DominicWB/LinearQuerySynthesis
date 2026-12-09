import LinearQuerySynthesis.Consistency.UniformQGen.TW7.CfGen2
import LinearQuerySynthesis.Consistency.UniformQGen.TW7.CfVal

/-!
`gv3_twin`, `gv2_twin`, `gv_twin` (one pair), `loopE` (a loop on exact parameters), `gvL_twin` (the pairs
`k < d - 1`), `gvAll_twin` (with `4 ^ (r + 4)` computed first).
-/

set_option autoImplicit false

namespace LinearQuerySynthesis

namespace IBC

namespace LP

namespace CfP

open Exec Gen Refined.RS.GenA2.CfT

/-- A natural value below `2 ^ B`. -/
theorem xN {P : Mem → Prop} {y B : ℕ} (h : y < 2 ^ B) :
    ∀ Z m, P m → B ≤ Z → MemB Z m → ((y : ℕ) : ℤ).natAbs < 2 ^ Z :=
  xB (by rw [Int.natAbs_natCast]; exact h)

/-- **A loop on exact parameters**: the body at index `i < K` writes `o i`. -/
theorem loopE {body : LProg} {k : ℕ} {L : List ℤ} {c : Atom} {K : ℕ} {o : ℕ → List ℤ} {Wu B : ℕ}
    (hL : L.length = k) (hc : c.WS k) (hK : (c.ev L).toNat = K) (hws : body.WS (k + 1))
    (h : ∀ i, i < K → IsTwin body (k + 1) (fun ys _ => ys = L ++ [(i : ℤ)] ∧ True) (fun _ _ => o i)
      (fun _ => Wu) (fun _ => B)) :
    IsTwin (.loop c body) k (fun ys _ => ys = L ∧ True) (fun _ _ => (List.range K).flatMap o)
      (fun _ => 2 + K * (Wu + 2)) (fun _ => B) := by
  have hU : IsTwin body (k + 1) (fun ys _ => ∃ i : Fin K, ys = L ++ [((i : ℕ) : ℤ)] ∧ True)
      (fun ys _ => o ((ys.getD k 0).toNat)) (fun _ => Wu) (fun _ => B) :=
    unionE (o := fun i : Fin K => o i) hws (fun i => h i i.2) (fun i ys m hp => by
      rw [hp.1, ← hL, getD_append_len, Int.toNat_natCast])
  have hl := IsTwin.loop (pre := fun ys _ => ys = L ∧ True) hU c hc (fun _ => K) (fun _ => Wu)
    (fun xs m _ hp => by rw [hp.1, hK])
    (fun xs m i _ hp hi => ⟨⟨i, hi⟩, by rw [hp.1], trivial⟩)
    (fun xs m i _ hp _ => hp) (fun _ _ _ _ _ _ => le_rfl) (fun _ => B) (fun _ _ _ _ _ _ => le_rfl)
  refine hl.mono (fun _ _ _ hp => hp) (fun xs m _ hp => ?_) (fun _ => le_rfl) (fun _ => le_rfl)
  rw [hp.1]
  congr 1
  funext i
  rw [← hL, getD_append_len, Int.toNat_natCast]

/-- The rounding of a Givens entry. -/
theorem rnd16 (G : ℕ) : (((2 * G + 16) / 32 : ℕ) : ℤ) = (2 * (G : ℤ) + 2 ^ 4) / (2 * 2 ^ 4) := by
  push_cast
  norm_num

theorem gv3_twin (a : ℤ) (G B : ℕ) (hG : 2 * G + 16 < 2 ^ B) :
    IsTwin gv3P 2 (fun ys _ => ys = [a, (G : ℤ)] ∧ True)
      (fun _ _ => [a, (((2 * G + 16) / 32 : ℕ) : ℤ)]) (fun _ => 7) (fun _ => B) :=
  bindE (x := ((2 * G : ℕ) : ℤ)) (by simp) (by simp [Atom.WS]) (by simp [Atom.WS])
    (by simp [Atom.ev, Op.app]) (xN (by omega))
  (bindE (x := ((2 * G + 16 : ℕ) : ℤ)) (by simp) (by simp [Atom.WS]) (by simp [Atom.WS])
    (by simp [Atom.ev, Op.app]) (xN (by omega))
  (bindE (x := (((2 * G + 16) / 32 : ℕ) : ℤ)) (by simp) (by simp [Atom.WS]) (by simp [Atom.WS])
    (by simp [Atom.ev, Op.app]) (xN (by omega))
  (outsE (by simp [Atom.WS]) (by simp [Atom.lmax]) (by simp [Atom.ev]))))

/-- The work of `gv2P`. -/
def gv2W (K : ℕ) : ℕ := 70 * K + 109

theorem gv2_twin (R m K G B : ℕ) (hm : 1 ≤ m) (hmB : m < 2 ^ B) (hRB : m * R < 2 ^ B)
    (hy : (m - 1) * R / m + 1 ≤ 2 ^ K) (hKB : 2 * K + 2 ≤ B) (hG : 2 * G + 16 < 2 ^ B)
    (hG2 : 2 * Nat.sqrt ((m - 1) * R / m) + 16 < 2 ^ B) :
    IsTwin gv2P 4 (fun ys _ => ys = [(R : ℤ), (m : ℤ), (K : ℤ), (G : ℤ)] ∧ True)
      (fun _ _ => [(((2 * G + 16) / 32 : ℕ) : ℤ), (((2 * Nat.sqrt ((m - 1) * R / m) + 16) / 32 : ℕ) : ℤ)])
      (fun _ => gv2W K) (fun _ => B) := by
  have h1 : (m - 1) * R ≤ m * R := Nat.mul_le_mul_right _ (by omega)
  have h2 : (m - 1) * R / m ≤ (m - 1) * R := Nat.div_le_self _ _
  have h : IsTwin gv2P 4 (fun ys _ => ys = [(R : ℤ), (m : ℤ), (K : ℤ), (G : ℤ)] ∧ True)
      (fun _ _ => [(((2 * G + 16) / 32 : ℕ) : ℤ), (((2 * Nat.sqrt ((m - 1) * R / m) + 16) / 32 : ℕ) : ℤ)])
      _ (fun _ => B) :=
    bindE (x := ((2 * G : ℕ) : ℤ)) (by simp) (by simp [Atom.WS]) (by simp [Atom.WS])
      (by simp [Atom.ev, Op.app]) (xN (by omega))
    (bindE (x := ((2 * G + 16 : ℕ) : ℤ)) (by simp) (by simp [Atom.WS]) (by simp [Atom.WS])
      (by simp [Atom.ev, Op.app]) (xN (by omega))
    (bindE (x := (((2 * G + 16) / 32 : ℕ) : ℤ)) (by simp) (by simp [Atom.WS]) (by simp [Atom.WS])
      (by simp [Atom.ev, Op.app]) (xN (by omega))
    (bindE (x := ((m - 1 : ℕ) : ℤ)) (by simp) (by simp [Atom.WS]) (by simp [Atom.WS])
      (by simp [Atom.ev, Op.app]; omega) (xN (by omega))
    (bindE (x := (((m - 1) * R : ℕ) : ℤ)) (by simp) (by simp [Atom.WS]) (by simp [Atom.WS])
      (by simp [Atom.ev, Op.app]) (xN (by omega))
    (bindE (x := (((m - 1) * R / m : ℕ) : ℤ)) (by simp) (by simp [Atom.WS]) (by simp [Atom.WS])
      (by simp [Atom.ev, Op.app]) (xN (by omega))
    (letE (by simp)
      (callE (omono (isq_twin ((m - 1) * R / m) K B hy hKB) (by rw [isqS_fst _ _ hy]))
        (by rfl) (by simp [Atom.WS]) (by simp [Atom.lmax]) (by simp [argVals, Atom.ev]))
      (args := [.var 6, .var 13]) (by rfl) (by simp [Atom.WS]) (by simp [Atom.lmax])
      (fun j₁ j₂ j₃ => by simp [argVals, Atom.ev])
      (gv3_twin _ _ B hG2)))))))
  exact wmono h (by simp only [gv2W, isqW, List.length_cons, List.length_nil]; ring_nf; omega) le_rfl

/-- The work of one Givens pair (`K = 2 r + 9`). -/
def gvW (r : ℕ) : ℕ := 280 * r + 1467

theorem pow4 (r : ℕ) : 4 ^ (r + 4) = 2 ^ (2 * r + 8) := by
  rw [show 2 * r + 8 = 2 * (r + 4) by ring, pow_mul]
  norm_num

theorem gv_twin (r d k B : ℕ) (hk : k + 1 < d) (hd : d < 256) (hB : 4 * r + 40 ≤ B) :
    IsTwin gvP 4 (fun ys _ => ys = [((4 ^ (r + 4) : ℕ) : ℤ), (d : ℤ), (k : ℤ), ((2 * r + 9 : ℕ) : ℤ)] ∧ True)
      (fun _ _ => gvI r d k) (fun _ => gvW r) (fun _ => B) := by
  have hX : 4 ^ (r + 4) = 2 ^ (2 * r + 8) := pow4 r
  have hK : 2 ^ (2 * r + 9) = 2 * 2 ^ (2 * r + 8) := by rw [pow_succ]; ring
  have hB2 : 2 ^ (2 * r + 16) * 1 ≤ 2 ^ B := by
    rw [mul_one]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hB3 : 2 ^ (2 * r + 16) = 256 * 2 ^ (2 * r + 8) := by
    rw [show 2 * r + 16 = 2 * r + 8 + 8 by ring, pow_add]; ring
  have hX1 : 1 ≤ 2 ^ (2 * r + 8) := Nat.one_le_two_pow
  generalize 2 ^ (2 * r + 8) = X at hX hK hB3 hX1
  have hm1 : 1 ≤ d - k := by omega
  have hm2 : 2 ≤ d - k := by omega
  have hmd : d - k < 256 := by omega
  have hmR : (d - k) * 4 ^ (r + 4) < 256 * X := by
    rw [hX]; exact Nat.mul_lt_mul_of_pos_right hmd (by omega)
  have hq : 4 ^ (r + 4) / (d - k) ≤ 4 ^ (r + 4) := Nat.div_le_self _ _
  have hq2 : (d - k - 1) * 4 ^ (r + 4) / (d - k) ≤ 4 ^ (r + 4) := by
    rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
    have := Nat.mul_le_mul_right (4 ^ (r + 4)) (show d - k - 1 ≤ d - k by omega)
    nlinarith
  have hs1 := Nat.sqrt_le_self (4 ^ (r + 4) / (d - k))
  have hs2 := Nat.sqrt_le_self ((d - k - 1) * 4 ^ (r + 4) / (d - k))
  have h : IsTwin gvP 4 (fun ys _ => ys = [((4 ^ (r + 4) : ℕ) : ℤ), (d : ℤ), (k : ℤ), ((2 * r + 9 : ℕ) : ℤ)] ∧ True)
      (fun _ _ => [(((2 * Nat.sqrt (4 ^ (r + 4) / (d - k)) + 16) / 32 : ℕ) : ℤ),
        (((2 * Nat.sqrt ((d - k - 1) * 4 ^ (r + 4) / (d - k)) + 16) / 32 : ℕ) : ℤ)]) _ (fun _ => B) :=
    bindE (x := ((d - k : ℕ) : ℤ)) (by simp) (by simp [Atom.WS]) (by simp [Atom.WS])
      (by simp [Atom.ev, Op.app]; omega) (xN (by omega))
    (bindE (x := ((4 ^ (r + 4) / (d - k) : ℕ) : ℤ)) (by simp) (by simp [Atom.WS]) (by simp [Atom.WS])
      (by simp [Atom.ev, Op.app]) (xN (by omega))
    (letE (by simp)
      (callE (omono (isq_twin (4 ^ (r + 4) / (d - k)) (2 * r + 9) B (by omega) (by omega))
          (by rw [isqS_fst _ _ (by omega)]))
        (by rfl) (by simp [Atom.WS]) (by simp [Atom.lmax]) (by simp [argVals, Atom.ev]))
      (args := [.var 0, .var 4, .var 3, .var 9]) (by rfl) (by simp [Atom.WS]) (by simp [Atom.lmax])
      (fun j₁ j₂ j₃ => by simp [argVals, Atom.ev])
      (gv2_twin (4 ^ (r + 4)) (d - k) (2 * r + 9) _ B hm1 (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega))))
  refine wmono (omono h ?_) (by simp only [gvW, gv2W, isqW, List.length_cons, List.length_nil]; ring_nf; omega)
    le_rfl
  rw [gvI, rnd16, rnd16]

/-- The work of the pairs `k < d - 1`. -/
def gvLW (r : ℕ) : ℕ := 72000 * r + 400000

theorem gvL_twin (r d B : ℕ) (hd : d < 256) (hB : 4 * r + 40 ≤ B) :
    IsTwin gvLP 3 (fun ys _ => ys = [(r : ℤ), (d : ℤ), ((4 ^ (r + 4) : ℕ) : ℤ)] ∧ True)
      (fun _ _ => (List.range (d - 1)).flatMap (gvI r d)) (fun _ => gvLW r) (fun _ => B) := by
  have h8 : 256 ≤ 2 ^ B := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (show 8 ≤ B by omega))
  have h : IsTwin gvLP 3 (fun ys _ => ys = [(r : ℤ), (d : ℤ), ((4 ^ (r + 4) : ℕ) : ℤ)] ∧ True)
      (fun _ _ => (List.range (d - 1)).flatMap (gvI r d)) _ (fun _ => B) :=
    bindE (x := ((2 * r : ℕ) : ℤ)) (by simp) (by simp [Atom.WS]) (by simp [Atom.WS])
      (by simp [Atom.ev, Op.app]; omega) (xN (by have := Nat.lt_two_pow_self (n := B); omega))
    (bindE (x := ((2 * r + 9 : ℕ) : ℤ)) (by simp) (by simp [Atom.WS]) (by simp [Atom.WS])
      (by simp [Atom.ev, Op.app]) (xN (by have := Nat.lt_two_pow_self (n := B); omega))
    (bindE (x := ((d - 1 : ℕ) : ℤ)) (by simp) (by simp [Atom.WS]) (by simp [Atom.WS])
      (by simp [Atom.ev, Op.app]; omega) (xN (by omega))
    (loopE (by simp) (by simp [Atom.WS]) (by simp [Atom.ev])
      (ws_call (by rfl) (by simp [Atom.WS]) gvP 0 (gv_twin 0 2 0 40 (by norm_num) (by norm_num) le_rfl).ws)
      (fun i hi => callE (gv_twin r d i B (by omega) hd hB) (by rfl) (by simp [Atom.WS]) (by simp [Atom.lmax])
        (by simp [argVals, Atom.ev])))))
  refine wmono h ?_ le_rfl
  have := Nat.mul_le_mul_right (gvW r + 2) (show d - 1 ≤ 255 by omega)
  simp only [gvLW, gvW] at this ⊢
  omega

/-- The work of `gvAllP`. -/
def gvAllW (r : ℕ) : ℕ := 72100 * r + 400300

theorem gvAll_twin (r d B : ℕ) (hd : d < 256) (hB : 4 * r + 40 ≤ B) :
    IsTwin gvAllP 2 (fun ys _ => ys = [(r : ℤ), (d : ℤ)] ∧ True)
      (fun _ _ => (List.range (d - 1)).flatMap (gvI r d)) (fun _ => gvAllW r) (fun _ => B) := by
  have hR : 4 ^ (r + 4) < 2 ^ B := by
    rw [pow4]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  have h : IsTwin gvAllP 2 (fun ys _ => ys = [(r : ℤ), (d : ℤ)] ∧ True)
      (fun _ _ => (List.range (d - 1)).flatMap (gvI r d)) _ (fun _ => B) :=
    bindE (x := ((r + 4 : ℕ) : ℤ)) (by simp) (by simp [Atom.WS]) (by simp [Atom.WS])
      (by simp [Atom.ev, Op.app]) (xN (by have := Nat.lt_two_pow_self (n := B); omega))
    (letE (by simp)
      (callE (pow_twin 4 (r + 4) B (by norm_num) (by omega) hR)
        (by rfl) (by simp [Atom.WS]) (by simp [Atom.lmax]; omega) (by simp [argVals, Atom.ev]))
      (args := [.var 0, .var 1, .var 6]) (by rfl) (by simp [Atom.WS]) (by simp [Atom.lmax])
      (fun j₁ j₂ j₃ => by simp [argVals, Atom.ev])
      (gvL_twin r d B hd hB))
  exact wmono h (by simp only [gvAllW, gvLW, powW, List.length_nil]; ring_nf; omega) le_rfl

end CfP

end LP

end IBC

end LinearQuerySynthesis


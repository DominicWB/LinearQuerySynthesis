import LinearQuerySynthesis.Consistency.UniformQGen.TW7.CfGv

/-!
`cfS10_twin` … `cfS3_twin` on `[r, d, …]` (`r` the precision, `d < 256` the terminal dimension), with
every value below `2 ^ B` for `64 (r + 34) ≤ B` (`vlt`: below `(4 ^ (r + 20)) ^ 8`); `cfS2_twin` and
`cfTop_twin` on `[n, p]`: the twin writes `cfI n p` with work and bit bound `2^24 (n + p + 1)`.
-/

set_option autoImplicit false

namespace LinearQuerySynthesis

namespace IBC

namespace LP

namespace CfP

open Exec Gen Refined.RS.GenA2.CfT

/-- The first attenuation entry over the integers. -/
def cfAtt (r d : ℕ) : ℤ := (2 * (cfX r d : ℤ) + 2 ^ (r + 40)) / (2 * 2 ^ (r + 40))

/-- The written list at precision `r` and dimension `d`. -/
def cfO (r d : ℕ) : List ℤ :=
  [cfAtt r d, (2 * (Nat.sqrt (cfY2 r d) : ℤ) + 2 ^ 20) / (2 * 2 ^ 20)] ++ (List.range (d - 1)).flatMap (gvI r d)

theorem cfI_cfO (n p : ℕ) : cfI n p = cfO (Refined.RS.rCh n p) (Prm.d₀ n) := rfl

/-- List lookups and the operations only: the default simp set is very slow on casts of large powers
(`↑(4 ^ (r + 20))`), so the stage proofs evaluate parameters with this set and `push_cast`. -/
macro "vsimp" : tactic => `(tactic| (simp only [Atom.ev, Op.app, argVals, List.map_cons, List.map_nil,
  List.getD_cons_zero, List.getD_cons_succ, List.cons_append, List.nil_append, List.cons.injEq, and_true,
  true_and] <;> (try push_cast) <;> first | done | ring1 | omega))

/-! ### Value bounds -/

theorem q_eq (r : ℕ) : 4 ^ (r + 20) = 2 ^ (2 * r + 40) := by
  rw [show 2 * r + 40 = 2 * (r + 20) by ring, pow_mul]
  norm_num

theorem q40 (r : ℕ) : 2 ^ 40 ≤ 4 ^ (r + 20) := by
  rw [q_eq]; exact Nat.pow_le_pow_right (by norm_num) (by omega)

theorem q8_lt (r B : ℕ) (hB : 64 * (r + 34) ≤ B) : (4 ^ (r + 20)) ^ 8 < 2 ^ B := by
  rw [q_eq, ← pow_mul]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)

/-- **The common bound**: `c · (4^(r+20))^k` with `k ≤ 7`, `c ≤ 2^40` is below `2^B`. -/
theorem vlt {r B k c v : ℕ} (hB : 64 * (r + 34) ≤ B) (hk : k ≤ 7) (hc : c ≤ 2 ^ 40)
    (hv : v ≤ c * (4 ^ (r + 20)) ^ k) : v < 2 ^ B := by
  have h1 : 1 ≤ 4 ^ (r + 20) := Nat.one_le_pow _ _ (by norm_num)
  have h2 : (4 ^ (r + 20)) ^ k ≤ (4 ^ (r + 20)) ^ 7 := Nat.pow_le_pow_right h1 hk
  have h3 : c * (4 ^ (r + 20)) ^ k ≤ 4 ^ (r + 20) * (4 ^ (r + 20)) ^ 7 :=
    Nat.mul_le_mul (hc.trans (q40 r)) h2
  rw [← pow_succ'] at h3
  exact lt_of_le_of_lt (hv.trans h3) (q8_lt r B hB)

theorem vltZ {r B k c : ℕ} {v : ℤ} (hB : 64 * (r + 34) ≤ B) (hk : k ≤ 7) (hc : c ≤ 2 ^ 40)
    (h1 : -((c : ℤ) * ((4 : ℤ) ^ (r + 20)) ^ k) ≤ v) (h2 : v ≤ (c : ℤ) * ((4 : ℤ) ^ (r + 20)) ^ k) :
    v.natAbs < 2 ^ B := by
  have : v.natAbs ≤ c * (4 ^ (r + 20)) ^ k := by
    have h : ((v.natAbs : ℕ) : ℤ) ≤ ((c * (4 ^ (r + 20)) ^ k : ℕ) : ℤ) := by
      rw [Int.natCast_natAbs]; push_cast; exact abs_le.2 ⟨h1, h2⟩
    exact_mod_cast h
  exact vlt hB hk hc this

theorem xV {P : Mem → Prop} {r B k c v : ℕ} (hB : 64 * (r + 34) ≤ B) (hk : k ≤ 7) (hc : c ≤ 2 ^ 40)
    (hv : v ≤ c * (4 ^ (r + 20)) ^ k) : ∀ Z m, P m → B ≤ Z → MemB Z m → ((v : ℕ) : ℤ).natAbs < 2 ^ Z :=
  xN (vlt hB hk hc hv)

theorem xZ {P : Mem → Prop} {r B k c : ℕ} {v : ℤ} (hB : 64 * (r + 34) ≤ B) (hk : k ≤ 7) (hc : c ≤ 2 ^ 40)
    (h1 : -((c : ℤ) * ((4 : ℤ) ^ (r + 20)) ^ k) ≤ v) (h2 : v ≤ (c : ℤ) * ((4 : ℤ) ^ (r + 20)) ^ k) :
    ∀ Z m, P m → B ≤ Z → MemB Z m → v.natAbs < 2 ^ Z :=
  xB (vltZ hB hk hc h1 h2)

theorem xdiv {P : Mem → Prop} {a b : ℤ} {B : ℕ} (h : a.natAbs < 2 ^ B) :
    ∀ Z m, P m → B ≤ Z → MemB Z m → (a / b).natAbs < 2 ^ Z :=
  xB (lt_of_le_of_lt (Int.natAbs_ediv_le_natAbs a b) h)

/-- A small natural value (at most `B`). -/
theorem xS {P : Mem → Prop} {y B : ℕ} (h : y ≤ B) :
    ∀ Z m, P m → B ≤ Z → MemB Z m → ((y : ℕ) : ℤ).natAbs < 2 ^ Z :=
  xN (lt_of_le_of_lt h Nat.lt_two_pow_self)

theorem cfD_le (r : ℕ) : cfD (r + 20) ≤ 4 ^ (r + 20) := by
  rw [q_eq]
  unfold cfD
  rw [show 2 * r + 40 = (r + 20 + 1) + (r + 19) by ring, pow_add 2 (r + 20 + 1) (r + 19)]
  have : 2048 ≤ 2 ^ (r + 19) :=
    le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (show 11 ≤ r + 19 by omega))
  calc 2000 * 2 ^ (r + 20 + 1) ≤ 2 ^ (r + 20 + 1) * 2048 := by omega
    _ ≤ 2 ^ (r + 20 + 1) * 2 ^ (r + 19) := Nat.mul_le_mul_left _ this

theorem cfL_eq (b : ℕ) : cfL b = (bisS (cfD b) (1997 * 2 ^ (b + 1)) (b + 1)).1 := by
  unfold cfL bisS
  push_cast
  rfl

theorem cfL_range (b : ℕ) : 0 ≤ cfL b ∧ cfL b ≤ cfD b := by
  have h := bis_range (cfD b) (1997 * 2 ^ (b + 1)) (by unfold cfD; omega) (b + 1)
  rw [cfL_eq]
  exact ⟨le_trans (by positivity) h.1, h.2.1.trans h.2.2⟩

theorem y1_le (b : ℕ) : (cfN b / ((cfD b * cfD b : ℕ) : ℤ)).toNat ≤ 4 ^ b := by
  have hL := cfL_range b
  rw [Int.toNat_le]
  unfold cfN
  push_cast
  have hD : (0 : ℤ) < cfD b := by unfold cfD; positivity
  generalize (cfD b : ℤ) = D at hD hL ⊢
  generalize cfL b = L at hL ⊢
  have hQ : (0 : ℤ) < 4 ^ b := by positivity
  generalize (4 : ℤ) ^ b = Q at hQ ⊢
  have hDD : 0 < D * D := by positivity
  calc (D * D - L * L) * Q / (D * D) ≤ (D * D) * Q / (D * D) :=
        Int.ediv_le_ediv hDD (by nlinarith [mul_self_nonneg L])
    _ = Q := Int.mul_ediv_cancel_left _ hDD.ne'

theorem cfY2_le (r d : ℕ) : cfY2 r d ≤ 4 ^ (r + 20) := by
  unfold cfY2
  rw [Int.toNat_le]
  push_cast
  generalize (cfX r d : ℤ) = X
  have hQ : (0 : ℤ) < 4 ^ (r + 20) := by positivity
  generalize (4 : ℤ) ^ (r + 20) = Q at hQ ⊢
  calc (Q * Q - X * X) / Q ≤ (Q * Q) / Q := Int.ediv_le_ediv hQ (by nlinarith [mul_self_nonneg X])
    _ = Q := Int.mul_ediv_cancel _ hQ.ne'

theorem cfX_le (r d : ℕ) (hd : d < 256) : cfX r d ≤ 512 * (4 ^ (r + 20)) ^ 2 := by
  have hA : Nat.sqrt (d * 4 ^ (r + 20)) ≤ 256 * 4 ^ (r + 20) :=
    (Nat.sqrt_le_self _).trans (Nat.mul_le_mul_right _ (by omega))
  have hS : cfS (r + 20) ≤ 4 ^ (r + 20) := (Nat.sqrt_le_self _).trans (y1_le _)
  unfold cfX
  calc 2 * Nat.sqrt (d * 4 ^ (r + 20)) * cfS (r + 20) ≤ 2 * (256 * 4 ^ (r + 20)) * 4 ^ (r + 20) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 2 hA) hS
    _ = 512 * (4 ^ (r + 20)) ^ 2 := by ring

theorem r40_le (r : ℕ) : 2 ^ (r + 40) ≤ 4 ^ (r + 20) := by
  rw [q_eq]; exact Nat.pow_le_pow_right (by norm_num) (by omega)

theorem cheb_hU (r B : ℕ) (hB : 64 * (r + 34) ≤ B) : (3 * (cfD (r + 20) : ℤ)) ^ 54 < 2 ^ B := by
  have hle : (r + 34) * 54 ≤ B :=
    (Nat.mul_comm (r + 34) 54).trans_le ((Nat.mul_le_mul_right (r + 34) (by norm_num : 54 ≤ 64)).trans hB)
  have h1 : 3 * cfD (r + 20) < 2 ^ (r + 34) := by
    unfold cfD
    rw [show r + 34 = (r + 20 + 1) + 13 by ring, pow_add 2 (r + 20 + 1) 13]
    have : 0 < 2 ^ (r + 20 + 1) := by positivity
    have e : (2 : ℕ) ^ 13 = 8192 := by norm_num
    rw [e]
    omega
  generalize cfD (r + 20) = D at h1 ⊢
  have h1z : 3 * (D : ℤ) < 2 ^ (r + 34) := by exact_mod_cast h1
  have h2 : (3 * (D : ℤ)) ^ 54 < ((2 : ℤ) ^ (r + 34)) ^ 54 := pow_lt_pow_left₀ h1z (by positivity) (by norm_num)
  have h3 : ((2 : ℤ) ^ (r + 34)) ^ 54 ≤ 2 ^ B :=
    (pow_mul (2 : ℤ) (r + 34) 54).symm.trans_le (pow_le_pow_right₀ (by norm_num) hle)
  exact h2.trans_le h3

theorem schStep_iter' (d : ℕ) : ∀ j : ℕ, schStep^[j] (d : ℤ) = ((scheduleNext^[j] d : ℕ) : ℤ)
  | 0 => rfl
  | j + 1 => by
    rw [Function.iterate_succ_apply', schStep_iter' d j, schStep_natCast,
      ← Function.iterate_succ_apply' scheduleNext]

theorem sch_d0 (n : ℕ) : schStep^[180 * n] ((2 ^ n : ℕ) : ℤ) = ((Prm.d₀ n : ℕ) : ℤ) := by
  rw [schStep_iter', ← (d0_eq_iter n).1]

theorem rnd20 (s : ℕ) :
    (((2 * s + 1048576) / 2097152 : ℕ) : ℤ) = (2 * (s : ℤ) + 2 ^ 20) / (2 * 2 ^ 20) := by
  push_cast
  norm_num

/-! ### The stages -/

/-- The work of `cfS10`. -/
def s10W (r : ℕ) : ℕ := 72100 * r + 400400

theorem cfS10_twin (r d B : ℕ) (hd : d < 256) (hB : 64 * (r + 34) ≤ B) :
    IsTwin cfS10 4 (fun ys _ => ys = [(r : ℤ), (d : ℤ), cfAtt r d, ((Nat.sqrt (cfY2 r d) : ℕ) : ℤ)] ∧ True)
      (fun _ _ => cfO r d) (fun _ => s10W r) (fun _ => B) := by
  have hs : Nat.sqrt (cfY2 r d) ≤ 4 ^ (r + 20) := (Nat.sqrt_le_self _).trans (cfY2_le r d)
  have hq1 : 1 ≤ 4 ^ (r + 20) := Nat.one_le_pow _ _ (by norm_num)
  have h : IsTwin cfS10 4
      (fun ys _ => ys = [(r : ℤ), (d : ℤ), cfAtt r d, ((Nat.sqrt (cfY2 r d) : ℕ) : ℤ)] ∧ True)
      (fun _ _ => [cfAtt r d, (((2 * Nat.sqrt (cfY2 r d) + 1048576) / 2097152 : ℕ) : ℤ)] ++
        (List.range (d - 1)).flatMap (gvI r d)) _ (fun _ => B) :=
    bindE (x := ((2 * Nat.sqrt (cfY2 r d) : ℕ) : ℤ)) (by rfl) (by simp [Atom.WS]) (by simp [Atom.WS])
      (by vsimp) (xV hB (k := 1) (c := 2) (by norm_num) (by norm_num) (by rw [pow_one]; omega))
    (bindE (x := ((1048576 : ℕ) : ℤ)) (by rfl) (by simp [Atom.WS]) (by simp [Atom.WS])
      (by vsimp) (xV hB (k := 0) (c := 1048576) (by norm_num) (by norm_num) (by rw [pow_zero, mul_one]))
    (bindE (x := ((2 * Nat.sqrt (cfY2 r d) + 1048576 : ℕ) : ℤ)) (by rfl) (by simp [Atom.WS])
      (by simp [Atom.WS]) (by vsimp)
      (xV hB (k := 1) (c := 1048578) (by norm_num) (by norm_num) (by rw [pow_one]; omega))
    (bindE (x := ((2097152 : ℕ) : ℤ)) (by rfl) (by simp [Atom.WS]) (by simp [Atom.WS])
      (by vsimp) (xV hB (k := 0) (c := 2097152) (by norm_num) (by norm_num) (by rw [pow_zero, mul_one]))
    (bindE (x := (((2 * Nat.sqrt (cfY2 r d) + 1048576) / 2097152 : ℕ) : ℤ)) (by rfl) (by simp [Atom.WS])
      (by simp [Atom.WS]) (by vsimp)
      (xV hB (k := 1) (c := 1048578) (by norm_num) (by norm_num) (by rw [pow_one]; omega))
    (seqE (outsE (by simp [Atom.WS]) (by simp [Atom.lmax]) (by vsimp))
      (callE (gvAll_twin r d B hd (by omega)) (by rfl) (by simp [Atom.WS]) (by simp [Atom.lmax])
        (by vsimp)))))))
  refine wmono (omono h ?_) (by simp only [s10W, gvAllW, List.length_cons, List.length_nil]; ring_nf; omega)
    le_rfl
  rw [cfO, rnd20]

/-- The work of `cfS9`. -/
def s9W (r : ℕ) : ℕ := 72300 * r + 404000

theorem cfS9_twin (r d B : ℕ) (hd : d < 256) (hB : 64 * (r + 34) ≤ B) :
    IsTwin cfS9 5 (fun ys _ => ys = [(r : ℤ), (d : ℤ), ((4 ^ (r + 20) : ℕ) : ℤ), ((cfX r d : ℕ) : ℤ),
      ((2 ^ (r + 40) : ℕ) : ℤ)] ∧ True) (fun _ _ => cfO r d) (fun _ => s9W r) (fun _ => B) := by
  have hX := cfX_le r d hd
  have hR := r40_le r
  have hY := cfY2_le r d
  have hq2 : 4 ^ (r + 20) ≤ (4 ^ (r + 20)) ^ 2 := Nat.le_self_pow (by norm_num) _
  have hq24 : (4 ^ (r + 20)) ^ 2 ≤ (4 ^ (r + 20)) ^ 4 :=
    Nat.pow_le_pow_right (Nat.one_le_pow _ _ (by norm_num)) (by norm_num)
  have hXX : cfX r d * cfX r d ≤ 262144 * (4 ^ (r + 20)) ^ 4 := by
    calc cfX r d * cfX r d ≤ (512 * (4 ^ (r + 20)) ^ 2) * (512 * (4 ^ (r + 20)) ^ 2) := Nat.mul_le_mul hX hX
      _ = 262144 * (4 ^ (r + 20)) ^ 4 := by ring
  have hXz : ((cfX r d : ℕ) : ℤ) * (cfX r d : ℕ) ≤ 262144 * ((4 : ℤ) ^ (r + 20)) ^ 4 := by exact_mod_cast hXX
  have hXz0 : (0 : ℤ) ≤ ((cfX r d : ℕ) : ℤ) * (cfX r d : ℕ) := by positivity
  have hQz : (0 : ℤ) ≤ (4 : ℤ) ^ (r + 20) * 4 ^ (r + 20) := by positivity
  have hQz4 : (4 : ℤ) ^ (r + 20) * 4 ^ (r + 20) ≤ ((4 : ℤ) ^ (r + 20)) ^ 4 := by
    have := hq24
    rw [sq] at this
    exact_mod_cast this
  have hK : cfY2 r d + 1 ≤ 2 ^ (2 * r + 41) := by
    rw [q_eq] at hY
    rw [show 2 * r + 41 = (2 * r + 40) + 1 by ring, pow_succ]
    have := Nat.one_le_two_pow (n := 2 * r + 40)
    omega
  have h : IsTwin cfS9 5 (fun ys _ => ys = [(r : ℤ), (d : ℤ), ((4 ^ (r + 20) : ℕ) : ℤ), ((cfX r d : ℕ) : ℤ),
      ((2 ^ (r + 40) : ℕ) : ℤ)] ∧ True) (fun _ _ => cfO r d) _ (fun _ => B) :=
    bindE (x := ((2 * cfX r d : ℕ) : ℤ)) (by rfl) (by simp [Atom.WS]) (by simp [Atom.WS])
      (by vsimp) (xV hB (k := 2) (c := 1024) (by norm_num) (by norm_num) (by omega))
    (bindE (x := ((2 * cfX r d + 2 ^ (r + 40) : ℕ) : ℤ)) (by rfl) (by simp [Atom.WS]) (by simp [Atom.WS])
      (by vsimp) (xV hB (k := 2) (c := 1025) (by norm_num) (by norm_num) (by omega))
    (bindE (x := ((2 * 2 ^ (r + 40) : ℕ) : ℤ)) (by rfl) (by simp [Atom.WS]) (by simp [Atom.WS])
      (by vsimp) (xV hB (k := 1) (c := 2) (by norm_num) (by norm_num) (by rw [pow_one]; omega))
    (bindE (x := cfAtt r d) (by rfl) (by simp [Atom.WS]) (by simp [Atom.WS])
      (by simp only [cfAtt]; vsimp)
      (xdiv (by
        rw [show (2 * (cfX r d : ℤ) + 2 ^ (r + 40)) = ((2 * cfX r d + 2 ^ (r + 40) : ℕ) : ℤ) by push_cast; ring,
          Int.natAbs_natCast]
        exact vlt hB (k := 2) (c := 1025) (by norm_num) (by norm_num) (by omega)))
    (bindE (x := ((4 ^ (r + 20) * 4 ^ (r + 20) : ℕ) : ℤ)) (by rfl) (by simp [Atom.WS]) (by simp [Atom.WS])
      (by vsimp) (xV hB (k := 2) (c := 1) (by norm_num) (by norm_num) (by rw [one_mul, sq]))
    (bindE (x := ((cfX r d * cfX r d : ℕ) : ℤ)) (by rfl) (by simp [Atom.WS]) (by simp [Atom.WS])
      (by vsimp) (xV hB (k := 4) (c := 262144) (by norm_num) (by norm_num) hXX)
    (bindE (x := (4 : ℤ) ^ (r + 20) * 4 ^ (r + 20) - ((cfX r d : ℕ) : ℤ) * (cfX r d : ℕ)) (by rfl)
      (by simp [Atom.WS]) (by simp [Atom.WS]) (by vsimp)
      (xZ hB (k := 4) (c := 262145) (by norm_num) (by norm_num) (by push_cast; linarith)
        (by push_cast; linarith))
    (bindE (x := ((4 : ℤ) ^ (r + 20) * 4 ^ (r + 20) - ((cfX r d : ℕ) : ℤ) * (cfX r d : ℕ)) /
        ((4 ^ (r + 20) : ℕ) : ℤ)) (by rfl) (by simp [Atom.WS]) (by simp [Atom.WS])
      (by vsimp)
      (xdiv (vltZ hB (k := 4) (c := 262145) (by norm_num) (by norm_num) (by push_cast; linarith)
        (by push_cast; linarith)))
    (bindE (x := ((cfY2 r d : ℕ) : ℤ)) (by rfl) (by simp [Atom.WS]) (by simp [Atom.WS])
      (by simp only [Atom.ev, Op.app, List.getD_cons_zero, List.getD_cons_succ,
        List.cons_append, List.nil_append, cfY2, Int.toNat_eq_max, sub_zero])
      (xV hB (k := 1) (c := 1) (by norm_num) (by norm_num) (by rw [pow_one, one_mul]; exact hY))
    (bindE (x := ((r + 20 : ℕ) : ℤ)) (by rfl) (by simp [Atom.WS]) (by simp [Atom.WS])
      (by vsimp) (xS (by omega))
    (bindE (x := ((2 * r + 40 : ℕ) : ℤ)) (by rfl) (by simp [Atom.WS]) (by simp [Atom.WS])
      (by vsimp) (xS (by omega))
    (bindE (x := ((2 * r + 41 : ℕ) : ℤ)) (by rfl) (by simp [Atom.WS]) (by simp [Atom.WS])
      (by vsimp) (xS (by omega))
    (letE (by rfl)
      (callE (omono (isq_twin (cfY2 r d) (2 * r + 41) B hK (by omega)) (by rw [isqS_fst _ _ hK]))
        (by rfl) (by simp [Atom.WS]) (by simp [Atom.lmax]) (by vsimp))
      (args := [.var 0, .var 1, .var 8, .var 20]) (by rfl) (by simp [Atom.WS]) (by simp [Atom.lmax])
      (fun j₁ j₂ j₃ => by vsimp)
      (cfS10_twin r d B hd hB)))))))))))))
  exact wmono h (by simp only [s9W, s10W, isqW, List.length_cons, List.length_nil]; ring_nf; omega) le_rfl

/-- The work of `cfS8`. -/
def s8W (r : ℕ) : ℕ := 72400 * r + 406000

theorem cfS8_twin (r d B : ℕ) (hd : d < 256) (hB : 64 * (r + 34) ≤ B) :
    IsTwin cfS8 5 (fun ys _ => ys = [(r : ℤ), (d : ℤ), ((4 ^ (r + 20) : ℕ) : ℤ), ((cfS (r + 20) : ℕ) : ℤ),
      ((Nat.sqrt (d * 4 ^ (r + 20)) : ℕ) : ℤ)] ∧ True) (fun _ _ => cfO r d) (fun _ => s8W r) (fun _ => B) := by
  have hA : Nat.sqrt (d * 4 ^ (r + 20)) ≤ 256 * 4 ^ (r + 20) :=
    (Nat.sqrt_le_self _).trans (Nat.mul_le_mul_right _ (by omega))
  have h : IsTwin cfS8 5 (fun ys _ => ys = [(r : ℤ), (d : ℤ), ((4 ^ (r + 20) : ℕ) : ℤ),
      ((cfS (r + 20) : ℕ) : ℤ), ((Nat.sqrt (d * 4 ^ (r + 20)) : ℕ) : ℤ)] ∧ True) (fun _ _ => cfO r d) _
      (fun _ => B) :=
    bindE (x := ((2 * Nat.sqrt (d * 4 ^ (r + 20)) : ℕ) : ℤ)) (by rfl) (by simp [Atom.WS]) (by simp [Atom.WS])
      (by vsimp) (xV hB (k := 1) (c := 512) (by norm_num) (by norm_num) (by rw [pow_one]; omega))
    (bindE (x := ((cfX r d : ℕ) : ℤ)) (by rfl) (by simp [Atom.WS]) (by simp [Atom.WS])
      (by simp only [cfX]; vsimp) (xV hB (k := 2) (c := 512) (by norm_num) (by norm_num) (cfX_le r d hd))
    (bindE (x := ((r + 40 : ℕ) : ℤ)) (by rfl) (by simp [Atom.WS]) (by simp [Atom.WS])
      (by vsimp) (xS (by omega))
    (letE (by rfl)
      (callE (pow_twin 2 (r + 40) B (by norm_num) (by omega) (Nat.pow_lt_pow_right (by norm_num) (by omega)))
        (by rfl) (by simp [Atom.WS]) (by simp [Atom.lmax]; omega) (by vsimp))
      (args := [.var 0, .var 1, .var 2, .var 6, .var 11]) (by rfl) (by simp [Atom.WS]) (by simp [Atom.lmax])
      (fun j₁ j₂ j₃ => by vsimp)
      (cfS9_twin r d B hd hB))))
  exact wmono h (by simp only [s8W, s9W, powW, List.length_nil]; ring_nf; omega) le_rfl

/-- The work of `cfS7`. -/
def s7W (r : ℕ) : ℕ := 72600 * r + 410000

theorem cfS7_twin (r d B : ℕ) (hd : d < 256) (hB : 64 * (r + 34) ≤ B) :
    IsTwin cfS7 4 (fun ys _ => ys = [(r : ℤ), (d : ℤ), ((4 ^ (r + 20) : ℕ) : ℤ), ((cfS (r + 20) : ℕ) : ℤ)] ∧ True)
      (fun _ _ => cfO r d) (fun _ => s7W r) (fun _ => B) := by
  have hdQ : d * 4 ^ (r + 20) ≤ 256 * 4 ^ (r + 20) := Nat.mul_le_mul_right _ (by omega)
  have hK : d * 4 ^ (r + 20) + 1 ≤ 2 ^ (2 * r + 48) := by
    rw [q_eq, show 2 * r + 48 = 2 * r + 40 + 8 by ring, pow_add 2 (2 * r + 40) 8]
    have e : (2 : ℕ) ^ 8 = 256 := by norm_num
    rw [e]
    have := Nat.mul_le_mul_right (2 ^ (2 * r + 40)) (show d ≤ 255 by omega)
    have := Nat.one_le_two_pow (n := 2 * r + 40)
    omega
  have h : IsTwin cfS7 4 (fun ys _ => ys = [(r : ℤ), (d : ℤ), ((4 ^ (r + 20) : ℕ) : ℤ),
      ((cfS (r + 20) : ℕ) : ℤ)] ∧ True) (fun _ _ => cfO r d) _ (fun _ => B) :=
    bindE (x := ((d * 4 ^ (r + 20) : ℕ) : ℤ)) (by rfl) (by simp [Atom.WS]) (by simp [Atom.WS])
      (by vsimp) (xV hB (k := 1) (c := 256) (by norm_num) (by norm_num) (by rw [pow_one]; omega))
    (bindE (x := ((r + 20 : ℕ) : ℤ)) (by rfl) (by simp [Atom.WS]) (by simp [Atom.WS])
      (by vsimp) (xS (by omega))
    (bindE (x := ((2 * r + 40 : ℕ) : ℤ)) (by rfl) (by simp [Atom.WS]) (by simp [Atom.WS])
      (by vsimp) (xS (by omega))
    (bindE (x := ((2 * r + 48 : ℕ) : ℤ)) (by rfl) (by simp [Atom.WS]) (by simp [Atom.WS])
      (by vsimp) (xS (by omega))
    (letE (by rfl)
      (callE (omono (isq_twin (d * 4 ^ (r + 20)) (2 * r + 48) B hK (by omega)) (by rw [isqS_fst _ _ hK]))
        (by rfl) (by simp [Atom.WS]) (by simp [Atom.lmax]) (by vsimp))
      (args := [.var 0, .var 1, .var 2, .var 3, .var 11]) (by rfl) (by simp [Atom.WS]) (by simp [Atom.lmax])
      (fun j₁ j₂ j₃ => by vsimp)
      (cfS8_twin r d B hd hB)))))
  exact wmono h (by simp only [s7W, s8W, isqW, List.length_cons, List.length_nil]; ring_nf; omega) le_rfl

/-- The work of `cfS6`. -/
def s6W (r : ℕ) : ℕ := 72800 * r + 413000

theorem cfS6_twin (r d B : ℕ) (hd : d < 256) (hB : 64 * (r + 34) ≤ B) :
    IsTwin cfS6 5 (fun ys _ => ys = [(r : ℤ), (d : ℤ), ((cfD (r + 20) : ℕ) : ℤ) * ((cfD (r + 20) : ℕ) : ℤ),
      cfL (r + 20), ((4 ^ (r + 20) : ℕ) : ℤ)] ∧ True) (fun _ _ => cfO r d) (fun _ => s6W r) (fun _ => B) := by
  obtain ⟨hL0, hLD⟩ := cfL_range (r + 20)
  have hDQ : ((cfD (r + 20) : ℕ) : ℤ) ≤ (4 : ℤ) ^ (r + 20) := by exact_mod_cast cfD_le r
  have hD0 : (0 : ℤ) ≤ (cfD (r + 20) : ℕ) := by positivity
  have hLL : cfL (r + 20) * cfL (r + 20) ≤ ((cfD (r + 20) : ℕ) : ℤ) * (cfD (r + 20) : ℕ) :=
    mul_le_mul hLD hLD hL0 hD0
  have hLL0 : 0 ≤ cfL (r + 20) * cfL (r + 20) := mul_self_nonneg _
  have hDD : ((cfD (r + 20) : ℕ) : ℤ) * (cfD (r + 20) : ℕ) ≤ ((4 : ℤ) ^ (r + 20)) ^ 2 := by
    rw [sq]; exact mul_le_mul hDQ hDQ hD0 (by positivity)
  have hQ2 : (0 : ℤ) ≤ ((4 : ℤ) ^ (r + 20)) ^ 2 := by positivity
  have hQ3 : (0 : ℤ) ≤ ((4 : ℤ) ^ (r + 20)) ^ 3 := by positivity
  have hN0 : 0 ≤ cfN (r + 20) := by
    unfold cfN; exact mul_nonneg (by linarith) (by positivity)
  have hN : cfN (r + 20) ≤ ((4 : ℤ) ^ (r + 20)) ^ 3 := by
    unfold cfN
    calc _ ≤ ((4 : ℤ) ^ (r + 20)) ^ 2 * 4 ^ (r + 20) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = ((4 : ℤ) ^ (r + 20)) ^ 3 := by ring
  have hY := y1_le (r + 20)
  have hK : (cfN (r + 20) / ((cfD (r + 20) * cfD (r + 20) : ℕ) : ℤ)).toNat + 1 ≤ 2 ^ (2 * r + 41) := by
    rw [q_eq] at hY
    rw [show 2 * r + 41 = (2 * r + 40) + 1 by ring, pow_succ]
    have := Nat.one_le_two_pow (n := 2 * r + 40)
    omega
  have h : IsTwin cfS6 5 (fun ys _ => ys = [(r : ℤ), (d : ℤ),
      ((cfD (r + 20) : ℕ) : ℤ) * ((cfD (r + 20) : ℕ) : ℤ), cfL (r + 20), ((4 ^ (r + 20) : ℕ) : ℤ)] ∧ True)
      (fun _ _ => cfO r d) _ (fun _ => B) :=
    bindE (x := cfL (r + 20) * cfL (r + 20)) (by rfl) (by simp [Atom.WS]) (by simp [Atom.WS])
      (by vsimp)
      (xZ hB (k := 2) (c := 1) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith))
    (bindE (x := ((cfD (r + 20) : ℕ) : ℤ) * ((cfD (r + 20) : ℕ) : ℤ) - cfL (r + 20) * cfL (r + 20)) (by rfl)
      (by simp [Atom.WS]) (by simp [Atom.WS]) (by vsimp)
      (xZ hB (k := 2) (c := 1) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith))
    (bindE (x := cfN (r + 20)) (by rfl) (by simp [Atom.WS]) (by simp [Atom.WS])
      (by simp only [cfN]; vsimp)
      (xZ hB (k := 3) (c := 1) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith))
    (bindE (x := cfN (r + 20) / ((cfD (r + 20) * cfD (r + 20) : ℕ) : ℤ)) (by rfl) (by simp [Atom.WS])
      (by simp [Atom.WS]) (by vsimp)
      (xdiv (vltZ hB (k := 3) (c := 1) (by norm_num) (by norm_num) (by push_cast; linarith)
        (by push_cast; linarith)))
    (bindE (x := (((cfN (r + 20) / ((cfD (r + 20) * cfD (r + 20) : ℕ) : ℤ)).toNat : ℕ) : ℤ)) (by rfl)
      (by simp [Atom.WS]) (by simp [Atom.WS]) (by simp only [Atom.ev, Op.app, List.getD_cons_zero, List.getD_cons_succ,
        List.cons_append, List.nil_append, Int.toNat_eq_max, sub_zero])
      (xV hB (k := 1) (c := 1) (by norm_num) (by norm_num) (by rw [pow_one, one_mul]; exact y1_le _))
    (bindE (x := ((r + 20 : ℕ) : ℤ)) (by rfl) (by simp [Atom.WS]) (by simp [Atom.WS])
      (by vsimp) (xS (by omega))
    (bindE (x := ((2 * r + 40 : ℕ) : ℤ)) (by rfl) (by simp [Atom.WS]) (by simp [Atom.WS])
      (by vsimp) (xS (by omega))
    (bindE (x := ((2 * r + 41 : ℕ) : ℤ)) (by rfl) (by simp [Atom.WS]) (by simp [Atom.WS])
      (by vsimp) (xS (by omega))
    (letE (by rfl)
      (callE (omono (isq_twin _ (2 * r + 41) B hK (by omega)) (by rw [isqS_fst _ _ hK]))
        (by rfl) (by simp [Atom.WS]) (by simp [Atom.lmax]) (by vsimp))
      (args := [.var 0, .var 1, .var 4, .var 16]) (by rfl) (by simp [Atom.WS]) (by simp [Atom.lmax])
      (fun j₁ j₂ j₃ => by simp only [cfS]; vsimp)
      (cfS7_twin r d B hd hB)))))))))
  exact wmono h (by simp only [s6W, s7W, isqW, List.length_cons, List.length_nil]; ring_nf; omega) le_rfl

/-- The work of `cfS5`. -/
def s5W (r : ℕ) : ℕ := 72900 * r + 414000

theorem cfS5_twin (r d B : ℕ) (hd : d < 256) (hB : 64 * (r + 34) ≤ B) :
    IsTwin cfS5 4 (fun ys _ => ys = [(r : ℤ), (d : ℤ), ((cfD (r + 20) : ℕ) : ℤ) * ((cfD (r + 20) : ℕ) : ℤ),
      cfL (r + 20)] ∧ True) (fun _ _ => cfO r d) (fun _ => s5W r) (fun _ => B) := by
  have hQ : 4 ^ (r + 20) < 2 ^ B := vlt hB (k := 1) (c := 1) (by norm_num) (by norm_num) (by rw [pow_one, one_mul])
  have h : IsTwin cfS5 4 (fun ys _ => ys = [(r : ℤ), (d : ℤ),
      ((cfD (r + 20) : ℕ) : ℤ) * ((cfD (r + 20) : ℕ) : ℤ), cfL (r + 20)] ∧ True) (fun _ _ => cfO r d) _
      (fun _ => B) :=
    bindE (x := ((r + 20 : ℕ) : ℤ)) (by rfl) (by simp [Atom.WS]) (by simp [Atom.WS])
      (by vsimp) (xS (by omega))
    (letE (by rfl)
      (callE (pow_twin 4 (r + 20) B (by norm_num) (by omega) hQ)
        (by rfl) (by simp [Atom.WS]) (by simp [Atom.lmax]; omega) (by vsimp))
      (args := [.var 0, .var 1, .var 2, .var 3, .var 8]) (by rfl) (by simp [Atom.WS]) (by simp [Atom.lmax])
      (fun j₁ j₂ j₃ => by vsimp)
      (cfS6_twin r d B hd hB))
  exact wmono h (by simp only [s5W, s6W, powW, List.length_nil]; ring_nf; omega) le_rfl

/-- The work of `cfS4`. -/
def s4W (r : ℕ) : ℕ := 76200 * r + 484000

theorem cfS4_twin (r d B : ℕ) (hd : d < 256) (hB : 64 * (r + 34) ≤ B) :
    IsTwin cfS4 4 (fun ys _ => ys = [(r : ℤ), (d : ℤ), ((r + 20 + 1 : ℕ) : ℤ), ((2 ^ (r + 20 + 1) : ℕ) : ℤ)] ∧ True)
      (fun _ _ => cfO r d) (fun _ => s4W r) (fun _ => B) := by
  have hD := cfD_le r
  have hL0 : 1997 * 2 ^ (r + 20 + 1) ≤ cfD (r + 20) := by unfold cfD; omega
  have hD1 : 1 ≤ cfD (r + 20) := by unfold cfD; have := Nat.one_le_two_pow (n := r + 20 + 1); omega
  have h : IsTwin cfS4 4 (fun ys _ => ys = [(r : ℤ), (d : ℤ), ((r + 20 + 1 : ℕ) : ℤ),
      ((2 ^ (r + 20 + 1) : ℕ) : ℤ)] ∧ True) (fun _ _ => cfO r d) _ (fun _ => B) :=
    bindE (x := ((cfD (r + 20) : ℕ) : ℤ)) (by rfl) (by simp [Atom.WS]) (by simp [Atom.WS])
      (by simp only [cfD]; vsimp)
      (xV hB (k := 1) (c := 1) (by norm_num) (by norm_num) (by rw [pow_one, one_mul]; exact hD))
    (bindE (x := ((cfD (r + 20) * cfD (r + 20) : ℕ) : ℤ)) (by rfl) (by simp [Atom.WS]) (by simp [Atom.WS])
      (by vsimp)
      (xV hB (k := 2) (c := 1) (by norm_num) (by norm_num) (by rw [one_mul, sq]; exact Nat.mul_le_mul hD hD))
    (bindE (x := ((1997 * 2 ^ (r + 20 + 1) : ℕ) : ℤ)) (by rfl) (by simp [Atom.WS]) (by simp [Atom.WS])
      (by vsimp)
      (xV hB (k := 1) (c := 1) (by norm_num) (by norm_num) (by rw [pow_one, one_mul]; omega))
    (letE (by rfl)
      (callE (omono (bis_twin (cfD (r + 20)) (1997 * 2 ^ (r + 20 + 1)) (r + 20 + 1) B hD1 hL0 (by omega)
          (cheb_hU r B hB)) (by rw [← cfL_eq]))
        (by rfl) (by simp [Atom.WS]) (by simp [Atom.lmax]) (by vsimp))
      (args := [.var 0, .var 1, .var 5, .var 10]) (by rfl) (by simp [Atom.WS]) (by simp [Atom.lmax])
      (fun j₁ j₂ j₃ => by vsimp)
      (cfS5_twin r d B hd hB))))
  exact wmono h (by simp only [s4W, s5W, bisW, List.length_cons, List.length_nil]; ring_nf; omega) le_rfl

/-- The work of `cfS3`. -/
def s3W (r : ℕ) : ℕ := 76300 * r + 485000

theorem cfS3_twin (r d B : ℕ) (hd : d < 256) (hB : 64 * (r + 34) ≤ B) :
    IsTwin cfS3 2 (fun ys _ => ys = [(r : ℤ), (d : ℤ)] ∧ True) (fun _ _ => cfO r d) (fun _ => s3W r)
      (fun _ => B) := by
  have h : IsTwin cfS3 2 (fun ys _ => ys = [(r : ℤ), (d : ℤ)] ∧ True) (fun _ _ => cfO r d) _ (fun _ => B) :=
    bindE (x := ((r + 20 + 1 : ℕ) : ℤ)) (by rfl) (by simp [Atom.WS]) (by simp [Atom.WS])
      (by vsimp) (xS (by omega))
    (letE (by rfl)
      (callE (pow_twin 2 (r + 20 + 1) B (by norm_num) (by omega) (Nat.pow_lt_pow_right (by norm_num) (by omega)))
        (by rfl) (by simp [Atom.WS]) (by simp [Atom.lmax]; omega) (by vsimp))
      (args := [.var 0, .var 1, .var 2, .var 6]) (by rfl) (by simp [Atom.WS]) (by simp [Atom.lmax])
      (fun j₁ j₂ j₃ => by vsimp)
      (cfS4_twin r d B hd hB))
  exact wmono h (by simp only [s3W, s4W, powW, List.length_nil]; ring_nf; omega) le_rfl

/-- The work of `cfS2` (`n`, `p`). -/
def s2W (n p : ℕ) : ℕ := 161700 * n + 228900 * p + 10175300

theorem s2W_bound (n p R : ℕ) (hr : R ≤ 2 * n + 3 * p + 127) :
    1 + (1 + (1 + (1 + (schedW n (180 * n) + 7 * (([] : List ℤ).length + 1) + s3W R + 12)))) ≤ s2W n p := by
  simp only [s2W, s3W, schedW, powW, List.length_nil]
  omega

theorem cfS2_twin (n p B : ℕ) (hB : 16384 * (n + p + 1) ≤ B) :
    IsTwin cfS2 3 (fun ys _ => ys = [(n : ℤ), (p : ℤ), ((Nat.clog 2 (16384 * (n + p + 1)) : ℕ) : ℤ)] ∧ True)
      (fun _ _ => cfI n p) (fun _ => s2W n p) (fun _ => B) := by
  have hc : Nat.clog 2 (16384 * (n + p + 1)) ≤ n + p + 15 := Nat.clog_le_of_le_pow (clog_le_bound n p)
  have hr := rCh_le n p
  have hd := (d0_eq_iter n).2
  have h : IsTwin cfS2 3 (fun ys _ => ys = [(n : ℤ), (p : ℤ), ((Nat.clog 2 (16384 * (n + p + 1)) : ℕ) : ℤ)] ∧ True)
      (fun _ _ => cfI n p) _ (fun _ => B) :=
    bindE (x := ((2 * Nat.clog 2 (16384 * (n + p + 1)) : ℕ) : ℤ)) (by rfl) (by simp [Atom.WS])
      (by simp [Atom.WS]) (by vsimp) (xS (by omega))
    (bindE (x := ((p + 2 * Nat.clog 2 (16384 * (n + p + 1)) : ℕ) : ℤ)) (by rfl) (by simp [Atom.WS])
      (by simp [Atom.WS]) (by vsimp) (xS (by omega))
    (bindE (x := ((Refined.RS.rCh n p : ℕ) : ℤ)) (by rfl) (by simp [Atom.WS]) (by simp [Atom.WS])
      (by simp only [Refined.RS.rCh]; vsimp) (xS (by omega))
    (bindE (x := ((180 * n : ℕ) : ℤ)) (by rfl) (by simp [Atom.WS]) (by simp [Atom.WS])
      (by vsimp) (xS (by omega))
    (letE (by rfl)
      (callE (omono (sched_twin n (180 * n) B (by omega) (by omega)) (by rw [sch_d0]))
        (by rfl) (by simp [Atom.WS]) (by simp [Atom.lmax]) (by vsimp))
      (args := [.var 5, .var 10]) (by rfl) (by simp [Atom.WS]) (by simp [Atom.lmax])
      (fun j₁ j₂ j₃ => by vsimp)
      (omono (cfS3_twin (Refined.RS.rCh n p) (Prm.d₀ n) B hd (by omega)) (cfI_cfO n p).symm)))))
  exact wmono h (s2W_bound n p _ hr) le_rfl

/-- **The whole twin** on `[n, p]`: it writes `cfI n p` with work and bit bound `2^24 (n + p + 1)`. -/
theorem cfTop_twin (n p : ℕ) :
    IsTwin cfTwinP 2 (fun ys _ => ys = [(n : ℤ), (p : ℤ)] ∧ True) (fun _ _ => cfI n p)
      (fun _ => 16777216 * (n + p + 1)) (fun _ => 16777216 * (n + p + 1)) := by
  have hc : Nat.clog 2 (16384 * (n + p + 1)) ≤ n + p + 15 := Nat.clog_le_of_le_pow (clog_le_bound n p)
  have h : IsTwin cfTwinP 2 (fun ys _ => ys = [(n : ℤ), (p : ℤ)] ∧ True) (fun _ _ => cfI n p) _
      (fun _ => 16777216 * (n + p + 1)) :=
    bindE (x := ((n + p : ℕ) : ℤ)) (by rfl) (by simp [Atom.WS]) (by simp [Atom.WS])
      (by vsimp) (xS (by omega))
    (bindE (x := ((n + p + 1 : ℕ) : ℤ)) (by rfl) (by simp [Atom.WS]) (by simp [Atom.WS])
      (by vsimp) (xS (by omega))
    (bindE (x := ((16384 * (n + p + 1) : ℕ) : ℤ)) (by rfl) (by simp [Atom.WS]) (by simp [Atom.WS])
      (by vsimp) (xS (by omega))
    (bindE (x := ((n + p + 15 : ℕ) : ℤ)) (by rfl) (by simp [Atom.WS]) (by simp [Atom.WS])
      (by vsimp) (xS (by omega))
    (letE (by rfl)
      (callE (omono (clog_twin (16384 * (n + p + 1)) (n + p + 15) _ (by omega) (by omega))
          (by rw [min_eq_right hc]))
        (by rfl) (by simp [Atom.WS]) (by simp [Atom.lmax]) (by vsimp))
      (args := [.var 0, .var 1, .var 9]) (by rfl) (by simp [Atom.WS]) (by simp [Atom.lmax])
      (fun j₁ j₂ j₃ => by vsimp)
      (cfS2_twin n p _ (by omega))))))
  exact wmono h (by simp only [s2W, clogW, List.length_cons, List.length_nil]; ring_nf; omega) le_rfl

end CfP

end LP

end IBC

end LinearQuerySynthesis


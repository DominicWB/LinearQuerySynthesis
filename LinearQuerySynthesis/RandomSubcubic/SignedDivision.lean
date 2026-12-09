import LinearQuerySynthesis.SLBlock
import LinearQuerySynthesis.SLLen

/-! # Signed de-scaling by a public positive integer
The circuit uses the `WExp.divE` constant-division expression, with a proved
guard width. No sign bit is dropped. The floor quotient is valid for
negative operands as well as for nonnegative operands. -/
namespace LinearQuerySynthesis.RandomSubcubic.SignedDivision
open SLC

/-- If d bits bound the magnitude of the input and the positive public
divisor, all signed intermediate registers fit in this width. -/
def width (d : ℕ) := 11*d+1
def divExpr (d m i : ℕ) := WExp.divE (.var i) m (2^d) (5*d)

private theorem pow_scale (d i : ℕ) : (2:ℕ)^(i*d) = (2^d)^i := by rw [Nat.mul_comm i d,pow_mul]

theorem local_spec {d m : ℕ} (hd : 0 < d) (hm : 0 < m) (hmb : m ≤ 2^d)
    (v : ℕ → ℤ) (i : ℕ) (hv : (v i).natAbs ≤ 2^d) :
    (divExpr d m i).AllIn (width d) v ∧ (divExpr d m i).eval v = v i / (m : ℤ) := by
  let B := 2^d
  have bpos : 0 < B := by dsimp [B]; positivity
  have b2 : 2 ≤ B := by
    change 2^1 ≤ (2:ℕ)^d
    exact Nat.pow_le_pow_right (by decide) hd
  have pm (x y : ℕ) (h : x ≤ y) : B^x ≤ B^y := Nat.pow_le_pow_right bpos h
  have next_lt (x : ℕ) : B^x < B^(x+1) := by
    rw [pow_succ]
    simpa using (Nat.mul_lt_mul_of_pos_left (by omega : 1 < B) (Nat.pow_pos bpos (n := x)))
  have dbl (x : ℕ) : B^x+B^x ≤ B^(x+1) := by
    rw [pow_succ]; simpa [Nat.mul_comm, two_mul] using Nat.mul_le_mul_right (B^x) b2
  have o : B*m ≤ B^2 := by simpa [pow_two] using Nat.mul_le_mul_left B hmb
  have u : B ≤ B^2 := by simpa using pm 1 2 (by decide)
  have a : B+B*m ≤ B^3 := (Nat.add_le_add u o).trans (dbl 2)
  let K := ((2^(5*d)+m-1)/m : ℕ)
  have b5 : B ≤ B^5 := by simpa using pm 1 5 (by decide)
  have hk : K ≤ B^6 := by
    calc
      K ≤ 2^(5*d)+m := (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
      _ ≤ B^5+B^5 := Nat.add_le_add (le_of_eq (pow_scale d 5)) (hmb.trans b5)
      _ ≤ _ := dbl 5
  have prod : (B+B*m)*K ≤ B^9 := by
    calc
      _ ≤ B^3 * B^6 := Nat.mul_le_mul a hk
      _ = _ := (pow_add B 3 6).symm
  have final : (B+B*m)*K+B ≤ B^10 := (Nat.add_le_add prod
    (by simpa using pm 1 9 (by decide))).trans (dbl 9)
  have fits (j : ℕ) (hj : j ≤ 10) : B^j < 2^(width d-1) := by
    rw [width, Nat.add_sub_cancel, pow_scale]
    exact (pm j 10 hj).trans_lt (next_lt 10)
  have hB : B < 2^(width d-1) := by simpa using fits 1 (by decide)
  have hstat : (divExpr d m i).MagOK (fun _ => B) (width d) := by
    change (((B < _ ∧ (Int.ofNat (B*m)).natAbs < _ ∧ B+(Int.ofNat (B*m)).natAbs < _) ∧
      (Int.ofNat K).natAbs < _ ∧ (B+(Int.ofNat (B*m)).natAbs)*(Int.ofNat K).natAbs < _) ∧
      (Int.ofNat B).natAbs < _ ∧ (B+(Int.ofNat (B*m)).natAbs)*(Int.ofNat K).natAbs+(Int.ofNat B).natAbs < _)
    exact ⟨⟨⟨hB,o.trans_lt (fits 2 (by decide)),a.trans_lt (fits 3 (by decide))⟩,
      hk.trans_lt (fits 6 (by decide)),prod.trans_lt (fits 9 (by decide))⟩,
      hB,final.trans_lt (fits 10 (by decide))⟩
  have vabs : |v i| ≤ (B : ℤ) := by rw [Int.abs_eq_natAbs]; exact_mod_cast hv
  have hb0 : B ≤ B*m := Nat.le_mul_of_pos_right _ hm
  have vlo := (abs_le.mp vabs).1
  have vhi := (abs_le.mp vabs).2
  have h0 : 0 ≤ v i + ((B*m : ℕ) : ℤ) := by
    have hbound : (B : ℤ) ≤ ((B*m : ℕ) : ℤ) := by exact_mod_cast hb0
    linarith
  have h4 : B+B*m < 2^(4*d) := by rw [pow_scale]; exact a.trans_lt (next_lt 3)
  have hQ : v i + ((B*m : ℕ) : ℤ) < 2^(4*d) := by
    have hc : (B : ℤ) + ((B*m : ℕ) : ℤ) < 2^(4*d) := by exact_mod_cast h4
    linarith
  have ht : m*2^(4*d) ≤ 2^(5*d) := by
    rw [pow_scale d 4, pow_scale d 5]
    calc
      m*B^4 ≤ B*B^4 := Nat.mul_le_mul_right _ hmb
      _ = B^5 := by ring
  refine ⟨?_, WExp.eval_divE v (.var i) (Q := 4*d) hm h0 hQ ht⟩
  -- The variable i is the only input read. Use the genuine bound at that
  -- address while allowing arbitrary unused inputs in the semantic environment.
  let v' := Function.update (fun _ : ℕ => (0 : ℤ)) i (v i)
  have vv : v' i = v i := by simp [v']
  have hfun : ∀ u < i+1, |v' u| ≤ (B : ℤ) := by
    intro u _
    by_cases he : u=i
    · simpa [he,vv] using vabs
    · simp [v',Function.update_of_ne he]
  have hOk := WExp.allIn_of_magOK (t := i+1) hfun
    (WExp.varsLt_divE (e := .var i) (by change i < i+1; omega) m B (5*d)) hstat
  simpa [divExpr,WExp.divE,WExp.AllIn,WExp.eval,B,vv] using hOk

/-- The actual bounded-fan-in gate list for one public signed division. Its
second word (first computed let-variable) is the true integer quotient. -/
theorem circuit {d m : ℕ} (hd : 0 < d) (hm : 0 < m) (hmb : m ≤ 2^d)
    (x : ℤ) (hx : x.natAbs ≤ 2^d) :
    let W := width d
    let es := [divExpr d m 0]
    let p := letsProg 1 es
    WF W (wcirc W 1 p) ∧ (wcirc W 1 p).length ≤ 2+42*W^2 ∧
      Holds (run (inBits W 1 (fun _ => x)) W (wcirc W 1 p))
        (wout W 1 p (letsReg 1 es 1)) W (x/(m:ℤ)) := by
  let W := width d
  let es := [divExpr d m 0]
  have hx' : InRange W x := by
    apply WExp.inRange_of_abs (m := 2^d)
    · rw [Int.abs_eq_natAbs]; exact_mod_cast hx
    · apply Nat.pow_lt_pow_right (by decide)
      dsimp [W,width]; omega
  have h := local_spec hd hm hmb (fun _ => x) 0 hx
  have hOK : LetsOK es 1 := by
    intro j hj; have hj' : j = 0 := by simpa [es] using hj
    subst j
    exact WExp.varsLt_divE (e := .var 0) (by change 0 < 1+0; decide) _ _ _
  have hspec := letCirc_spec (by dsimp [W,width]; omega : 1 ≤ W) hOK (fun _ => x)
    (fun _ _ => hx') (by exact ⟨h.1,trivial⟩)
  refine ⟨by simpa [Nat.one_mul] using hspec.1, ?_, ?_⟩
  · have hsize : letsSize es = 7 := by simp [es, letsSize, divExpr, WExp.size_divE, WExp.size]
    have hh := hspec.2.2
    rw [hsize] at hh
    simpa [Nat.mul_right_comm] using hh
  · have hh := hspec.2.1 1 (by simp [es])
    simp only [es,letsEval,Function.update_self,Nat.one_mul] at hh
    rwa [h.2] at hh

end LinearQuerySynthesis.RandomSubcubic.SignedDivision

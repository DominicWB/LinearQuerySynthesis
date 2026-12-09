/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.SelCirc.Top

/-!
# Tools for composing let-programs, and the exact phase arithmetic of the evaluator

* `WExp.shift b`: every variable moved by `b`; a let-program shifted by `b` runs on the values
  `u ↦ V(u + b)` (`eval_shift`, `allIn_shift`, `magU_shift`).
* `IsFix es F t`: the values `F` satisfy the defining equations of `es` from position `t`; a
  fixed point of a concatenation is a fixed point of each part (`IsFix.left`, `IsFix.right`),
  and the values of a let-program are its fixed point (`isFix_letsEval`). **`letsEval_eq_self`**:
  a fixed point is reproduced by the let-program, so the theorems about a stage program
  (`SelC.Par.V`) apply to any fixed point of it (`SelC.Par.V_eq_of_fix`).
* `qpowTop`: binary powering processed from the top bit; **`qpow_eq_top`**: for `c < 2^m`, the
  evaluator's rounded powering `qpow` is `m` rounded steps from the top bit, as a circuit
  computes it.
* `rootQ_den`: the approximate root has denominators dividing `2^b`; `numQ`: the numerator at a
  dyadic scale.
* `pairing_freqVec_val`: the exponent of a phase is a nonnegative integer sum reduced mod `2^K`.
-/

open scoped Matrix Matrix.Norms.L2Operator

namespace LinearQuerySynthesis

namespace SLC

namespace WExp

/-- Every variable moved by `b`. -/
def shift (b : ℕ) : WExp → WExp
  | var u => var (u + b)
  | cst c => cst c
  | add x y => add (x.shift b) (y.shift b)
  | sub x y => sub (x.shift b) (y.shift b)
  | mul x y => mul (x.shift b) (y.shift b)
  | sar x c => sar (x.shift b) c

theorem eval_shift (b : ℕ) (v : ℕ → ℤ) : ∀ e : WExp,
    (e.shift b).eval v = e.eval (fun u => v (u + b))
  | var _ => rfl
  | cst _ => rfl
  | add x y => by simp only [shift, eval, eval_shift b v x, eval_shift b v y]
  | sub x y => by simp only [shift, eval, eval_shift b v x, eval_shift b v y]
  | mul x y => by simp only [shift, eval, eval_shift b v x, eval_shift b v y]
  | sar x c => by simp only [shift, eval, eval_shift b v x]

theorem varsLt_shift {b t : ℕ} : ∀ {e : WExp}, e.VarsLt t → (e.shift b).VarsLt (t + b)
  | var u, h => by simp only [shift, VarsLt] at h ⊢; omega
  | cst _, _ => trivial
  | add _ _, h => ⟨varsLt_shift h.1, varsLt_shift h.2⟩
  | sub _ _, h => ⟨varsLt_shift h.1, varsLt_shift h.2⟩
  | mul _ _, h => ⟨varsLt_shift h.1, varsLt_shift h.2⟩
  | sar x _, h => varsLt_shift (e := x) h

theorem size_shift (b : ℕ) : ∀ e : WExp, (e.shift b).size = e.size
  | var _ => rfl
  | cst _ => rfl
  | add x y => by simp only [shift, size, size_shift b x, size_shift b y]
  | sub x y => by simp only [shift, size, size_shift b x, size_shift b y]
  | mul x y => by simp only [shift, size, size_shift b x, size_shift b y]
  | sar x _ => by simp only [shift, size, size_shift b x]

theorem allIn_shift {W b : ℕ} {v : ℕ → ℤ} : ∀ {e : WExp},
    e.AllIn W (fun u => v (u + b)) → (e.shift b).AllIn W v
  | var _, h => h
  | cst _, h => h
  | add x y, h => by
    simp only [shift, AllIn, eval_shift] at h ⊢
    exact ⟨allIn_shift h.1, allIn_shift h.2.1, h.2.2⟩
  | sub x y, h => by
    simp only [shift, AllIn, eval_shift] at h ⊢
    exact ⟨allIn_shift h.1, allIn_shift h.2.1, h.2.2⟩
  | mul x y, h => by
    simp only [shift, AllIn, eval_shift] at h ⊢
    exact ⟨allIn_shift h.1, allIn_shift h.2.1, h.2.2⟩
  | sar x c, h => by
    simp only [shift, AllIn, eval_shift] at h ⊢
    exact ⟨allIn_shift h.1, h.2⟩

theorem magU_shift (g b : ℕ) : ∀ e : WExp, magU g (e.shift b) = magU g e
  | var _ => rfl
  | cst _ => rfl
  | add x y => by simp only [shift, magU, magU_shift g b x, magU_shift g b y]
  | sub x y => by simp only [shift, magU, magU_shift g b x, magU_shift g b y]
  | mul x y => by simp only [shift, magU, magU_shift g b x, magU_shift g b y]
  | sar x _ => by simp only [shift, magU, magU_shift g b x]

end WExp

/-! ### Fixed points of let-programs -/

/-- The values `F` satisfy the defining equations of `es` from position `t`. -/
def IsFix (es : List WExp) (F : ℕ → ℤ) (t : ℕ) : Prop :=
  ∀ (j : ℕ) (hj : j < es.length), F (t + j) = (es[j]).eval F

theorem isFix_letsEval {es : List WExp} {t : ℕ} (hok : LetsOK es t) (v : ℕ → ℤ) :
    IsFix es (letsEval es v t) t :=
  letsEval_fix es v t hok

theorem IsFix.left {l₁ l₂ : List WExp} {F : ℕ → ℤ} {t : ℕ} (h : IsFix (l₁ ++ l₂) F t) :
    IsFix l₁ F t := fun j hj => by
  have := h j (by simp; omega)
  rwa [List.getElem_append_left hj] at this

theorem IsFix.right {l₁ l₂ : List WExp} {F : ℕ → ℤ} {t : ℕ} (h : IsFix (l₁ ++ l₂) F t) :
    IsFix l₂ F (t + l₁.length) := fun j hj => by
  have := h (l₁.length + j) (by simp; omega)
  rw [List.getElem_append_right (by omega)] at this
  simpa [Nat.add_assoc] using this

theorem IsFix.ofFn {n : ℕ} {f : Fin n → WExp} {F : ℕ → ℤ} {t : ℕ} (h : IsFix (List.ofFn f) F t)
    (u : Fin n) : F (t + u) = (f u).eval F := by
  have := h u (by simp)
  simpa using this

/-- **A fixed point is reproduced by the let-program.** -/
theorem letsEval_eq_self : ∀ (es : List WExp) (F : ℕ → ℤ) (t : ℕ), IsFix es F t →
    letsEval es F t = F
  | [], _, _, _ => rfl
  | e :: es, F, t, h => by
    have h0 : F t = e.eval F := by
      have := h 0 (by simp)
      simpa only [List.getElem_cons_zero, Nat.add_zero] using this
    rw [letsEval, show Function.update F t (e.eval F) = F by rw [← h0, Function.update_eq_self]]
    exact letsEval_eq_self es F (t + 1) fun j hj => by
      have := h (j + 1) (by simp; omega)
      simpa [Nat.add_assoc, Nat.add_comm 1 j] using this

theorem isFix_map_shift {es : List WExp} {F : ℕ → ℤ} {t b : ℕ}
    (h : IsFix (es.map (WExp.shift b)) F (t + b)) : IsFix es (fun u => F (u + b)) t := by
  intro j hj
  have := h j (by simpa using hj)
  simp only [List.getElem_map, WExp.eval_shift] at this
  show F (t + j + b) = _
  rw [show t + j + b = t + b + j by omega]
  exact this

end SLC

namespace SelC

open SLC SLC.WExp Exec

namespace Par

variable (P : Par)

/-- **The stage theorems apply to every fixed point of the stage program.** -/
theorem V_eq_of_fix {F : ℕ → ℤ} (hF : IsFix P.prog F P.nIn) : P.V F = F :=
  letsEval_eq_self _ _ _ hF

variable {P} {ρ : Type*} [Fintype ρ] [DecidableEq ρ] {X : Matrix ρ (Fin P.s) QC} {rows : List ρ}
  {dflt : ρ} {x : ℕ → ℤ}

/-- Every expression of the stage program is in range on the values of the stage. -/
theorem allIn_exprAt (hv : P.Valid X rows) (hr : P.Ranges) (hx : P.FrameIn X rows dflt x) {j : ℕ}
    (hj : j < P.total) : (P.exprAt j).AllIn P.W (P.V x) := by
  have hK := hK_of hv
  obtain ⟨hg, -⟩ := g_facts (P := P)
  have hvars := P.exprAt_vars hK j hj
  have hbnd : ∀ u < P.nIn + j, |P.V x u| ≤ ((fun _ => P.g) u : ℕ) := fun u hu =>
    all_bounded hv hx u (by omega)
  exact allIn_of_magOK hbnd hvars (magOK_of_magU hg _ (magU_exprAt hr j hj))

end Par

end SelC

namespace Exec

/-! ### The exact phase arithmetic -/

theorem rndQ_intCast (b : ℕ) (z : ℤ) : rndQ b z = z := by
  unfold rndQ
  have : ((z : ℚ) * 2 ^ b) = ((z * 2 ^ b : ℤ) : ℚ) := by push_cast; ring
  rw [this, Int.floor_intCast]
  push_cast
  field_simp

theorem rndC_one (b : ℕ) : rndC b 1 = 1 := by
  ext
  · show rndQ b 1 = 1
    exact_mod_cast rndQ_intCast b 1
  · show rndQ b 0 = 0
    exact_mod_cast rndQ_intCast b 0

/-- Binary powering processed from the top bit: `m` rounded squarings with multiplication. -/
def qpowTop (b : ℕ) (w : QC) (c : ℕ) : ℕ → QC
  | 0 => 1
  | m + 1 => rndC b (qpowTop b w (c / 2) m * qpowTop b w (c / 2) m * (if c % 2 = 1 then w else 1))

/-- **The evaluator's rounded powering is the top-down iteration** for exponents below `2^m`. -/
theorem qpow_eq_top (b : ℕ) (w : QC) : ∀ (m c : ℕ), c < 2 ^ m → qpow b w c = qpowTop b w c m
  | 0, c, hc => by
    have : c = 0 := by simpa using hc
    subst this
    rw [qpow, dite_eq_left rfl]; rfl
  | m + 1, c, hc => by
    have ih := qpow_eq_top b w m (c / 2) (by rw [pow_succ] at hc; omega)
    rw [qpowTop, ← ih]
    rcases Nat.eq_zero_or_pos c with h0 | hpos
    · subst h0
      have e0 : qpow b w 0 = 1 := by rw [qpow, dite_eq_left rfl]
      simp only [Nat.zero_div, e0, Nat.zero_mod, zero_ne_one, ite_false, mul_one]
      exact (rndC_one b).symm
    · exact qpow_eq b w (by omega)

/-- The numerator of `q` at scale `2^b`. -/
def numQ (b : ℕ) (q : ℚ) : ℤ := ⌊q * 2 ^ b⌋

theorem numQ_eq {b : ℕ} {q : ℚ} (h : q.den ∣ 2 ^ b) : ((numQ b q : ℤ) : ℚ) = q * 2 ^ b := by
  unfold numQ
  have := SelC.floor_den_dvd (D := 2 ^ b) h
  push_cast at this
  rw [mul_comm q]; exact this

theorem den_rndQ (b : ℕ) (x : ℚ) : (rndQ b x).den ∣ 2 ^ b := (DenC.rnd b ⟨x, 0⟩).1

theorem den_qsqrt (b : ℕ) (x : ℚ) : (qsqrt b x).den ∣ 2 ^ b := by
  unfold qsqrt
  have h : ((Nat.sqrt ⌊x * 4 ^ b⌋₊ : ℕ) : ℚ) / 2 ^ b = rndQ b (((Nat.sqrt ⌊x * 4 ^ b⌋₊ : ℕ) : ℚ) / 2 ^ b) := by
    unfold rndQ
    have e : ((Nat.sqrt ⌊x * 4 ^ b⌋₊ : ℕ) : ℚ) / 2 ^ b * 2 ^ b =
        (((Nat.sqrt ⌊x * 4 ^ b⌋₊ : ℕ) : ℤ) : ℚ) := by push_cast; field_simp
    rw [e, Int.floor_intCast]; push_cast; rfl
  rw [h]; exact den_rndQ b _

theorem halfAngle_den (b : ℕ) : ∀ n, (halfAngle b n).1.den ∣ 2 ^ b ∧ (halfAngle b n).2.den ∣ 2 ^ b
  | 0 => by simp [halfAngle]
  | n + 1 => ⟨den_qsqrt b _, den_rndQ b _⟩

/-- **The approximate root has denominators dividing `2^b`.** -/
theorem rootQ_den (b K : ℕ) : DenC (2 ^ b) (rootQ b K) := by
  unfold rootQ
  split_ifs
  · exact DenC.one _
  · exact ⟨by simp, by simp⟩
  · exact halfAngle_den b (K - 2)

/-- **The exponent of a phase**: the pairing of the frequency vector of row `j` with a grid point
is the nonnegative integer `z₀ + ∑_l ((j+1)^{l+1} mod P) z_l` reduced mod `2^K`. -/
theorem pairing_freqVec_val {K L s : ℕ} (P : ℕ) (j : Fin s) (z : Grid (2 ^ K) L) :
    (pairing (freqVec (M := 2 ^ K) (L := L) P j) z).val =
      ((z.1.val + ∑ l : Fin L, ((j : ℕ) + 1) ^ ((l : ℕ) + 1) % P * (z.2 l).val) % 2 ^ K) := by
  have e : pairing (freqVec (M := 2 ^ K) (L := L) P j) z =
      ((z.1.val + ∑ l : Fin L, ((j : ℕ) + 1) ^ ((l : ℕ) + 1) % P * (z.2 l).val : ℕ) : ZMod (2 ^ K)) := by
    simp only [pairing, freqVec, one_mul]
    push_cast
    simp only [ZMod.natCast_val, ZMod.cast_id', id_eq]
  rw [e, ZMod.val_natCast]

end Exec

end LinearQuerySynthesis

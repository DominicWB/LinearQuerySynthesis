import LinearQuerySynthesis.Gen.QOracleC

/-!
# Equal-register synthesis: the Boolean oracle circuit on exactly `widthX` input wires

* `Prm.bitCircA_spec`: for any unitary `U` and dyadic input `U_in` with `‖(U_in i j).toC - U i j‖ ≤ 2^{-800(n+p+1)}`
  entrywise, the circuit `Prm.bitCircA U_in` (the padding prefixed to `Prm.bitCirc U_in`) is
  well formed on the `widthX` oracle-input bits, has `1 + widthX · W₄` more gates and computes
  `Prm.oracleBitX U_in a` for every address `a`: the Boolean circuit for `f` of the equal-register construction on the
  oracle-input bits themselves.
-/

/-!
`Prm.bitCirc U_in` has `widthX · W₄` input wires and is specified on the padded inputs `Prm.bitIn a`.
`Prm.bitCircA U_in` prefixes the padding (`SLC.qcomp` with no adapter: a zero wire, one copy gate
per input wire of `bitCirc`, then `bitCirc` relabelled): under the entrywise input promise
`‖(U_in i j).toC - U i j‖ ≤ 2^{-800(n+p+1)}` to a unitary `U`, it is a well-formed circuit whose input wire `u`
is the address bit `a_u`, with `1 + widthX · W₄` more gates, computing `Prm.oracleBitX U_in a` on
its wire `Prm.bitOutA U_in` for every address `a`.
-/

open scoped Matrix Matrix.Norms.L2Operator

set_option synthInstance.maxSize 1024

namespace LinearQuerySynthesis

open Matrix

namespace SLC

theorem Gt.reads_shift (b : ℕ) {k : ℕ} : ∀ {g : Gt}, g.Reads k → (g.shift b).Reads (b + k)
  | .const _, _ => trivial
  | .not _, h => Nat.add_lt_add_left h b
  | .and _ _, h => ⟨Nat.add_lt_add_left h.1 b, Nat.add_lt_add_left h.2 b⟩
  | .xor _ _, h => ⟨Nat.add_lt_add_left h.1 b, Nat.add_lt_add_left h.2 b⟩

/-- A relabelled well-formed circuit is well formed. -/
theorem WF_shift (b : ℕ) {k : ℕ} {gs : List Gt} (h : WF k gs) : WF (b + k) (gs.map (Gt.shift b)) := by
  intro j hj
  rw [List.getElem_map, Nat.add_assoc]
  exact Gt.reads_shift b (h j (by simpa using hj))

/-- **The padded circuit is well formed**: `qcomp` with no adapter, on `X` input wires. -/
theorem WF_qcomp_pad (X W : ℕ) {bc : List Gt} (h : WF (X * W) bc) :
    WF X (qcomp X 0 0 [] [] X W bc) := by
  have hz : qZ X 0 0 [] = X := by simp [qZ]
  have hB : qBase X 0 0 [] = X + 1 := by simp [qBase, hz]
  have h1 : WF X (([] : List Gt).map (Gt.shift X)) := fun j hj => by simp at hj
  have h2 : WF X [Gt.const 0] := fun j hj => by
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    trivial
  have h3 : WF (X + 1) (qCps X 0 0 [] [] X W) := by
    intro j hj
    simp only [qCps, List.getElem_ofFn, qCp, hz]
    split_ifs with h1 h2
    · exact ⟨by omega, by omega⟩
    · exact ⟨by simp; omega, by omega⟩
    · trivial
  have h4 : WF (X + 1 + X * W) (bc.map (Gt.shift (X + 1))) := by
    have := WF_shift (X + 1) h
    exact this
  unfold qcomp
  rw [hB]
  refine WF_append (WF_append h1 ?_) ?_
  · show WF (X + 0) ([Gt.const 0] ++ qCps X 0 0 [] [] X W)
    exact WF_append h2 h3
  · have e : X + (([] : List Gt).map (Gt.shift X) ++ Gt.const 0 :: qCps X 0 0 [] [] X W).length =
        X + 1 + X * W := by
      simp [length_qCps]; omega
    rw [e]
    exact h4

end SLC

namespace Prm

open SLC Elem

variable (n p : ℕ)

/-- **The oracle circuit on the address bits**: input wire `u < widthX` is the address bit `a_u`. -/
def bitCircA (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p))) : List Gt :=
  qcomp (widthX n p) 0 0 [] [] (widthX n p) (wJ4 n p) (bitCirc n p Uin)

/-- The output wire of `bitCircA`. -/
def bitOutA (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p))) : ℕ :=
  widthX n p + 1 + bitOut n p Uin

/-- Prefixing the padding preserves the circuit specification on the address bits. -/
theorem bitCircA_spec_of_run (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p)))
    (hwf : WF (widthX n p * wJ4 n p) (bitCirc n p Uin))
    (hlenB : (bitCirc n p Uin).length ≤ 2 ^ 35 * (2 ^ n) ^ 4 * Tb n p ^ 13)
    (hrun : ∀ a : Fin (widthX n p) → ZMod 2,
      run (bitIn n p a) (widthX n p * wJ4 n p) (bitCirc n p Uin) (bitOut n p Uin) =
        oracleBitX n p Uin a) :
    WF (widthX n p) (bitCircA n p Uin) ∧
      (bitCircA n p Uin).length = 1 + widthX n p * wJ4 n p + (bitCirc n p Uin).length ∧
      (bitCircA n p Uin).length ≤ 2 ^ 36 * (2 ^ n) ^ 4 * Tb n p ^ 13 ∧
      ∀ a : Fin (widthX n p) → ZMod 2,
        run (qMask a) (widthX n p) (bitCircA n p Uin) (bitOutA n p Uin) =
          oracleBitX n p Uin a := by
  have hlen : (bitCircA n p Uin).length = 1 + widthX n p * wJ4 n p + (bitCirc n p Uin).length := by
    unfold bitCircA
    rw [length_qcomp]
    simp
  refine ⟨WF_qcomp_pad _ _ hwf, hlen, ?_, fun a => ?_⟩
  · rw [hlen]
    have hX := widthX_le n p
    have hW := wJ4_le n p
    have hTb := Tb_ge n p
    have hT : 1 ≤ Tb n p := by omega
    have hM : 1 ≤ (2 ^ n) ^ 4 := Nat.one_le_pow _ _ (Nat.two_pow_pos n)
    have p13 : 1 ≤ Tb n p ^ 13 := Nat.one_le_pow _ _ hT
    have e7 : Tb n p ^ 7 ≤ Tb n p ^ 13 := Nat.pow_le_pow_right hT (by norm_num)
    have hu : Tb n p ^ 13 ≤ (2 ^ n) ^ 4 * Tb n p ^ 13 := Nat.le_mul_of_pos_left _ hM
    have hlen' : (bitCirc n p Uin).length ≤ 2 ^ 35 * ((2 ^ n) ^ 4 * Tb n p ^ 13) := by
      rw [← mul_assoc]; exact hlenB
    have hXW : widthX n p * wJ4 n p ≤ 282 * Tb n p ^ 7 := by
      calc widthX n p * wJ4 n p ≤ (2 * Tb n p ^ 3) * (141 * Tb n p ^ 4) := Nat.mul_le_mul hX hW
        _ = 282 * Tb n p ^ 7 := by ring
    rw [mul_assoc]
    omega
  · have hW : 0 < wJ4 n p := by unfold wJ4; omega
    have h := run_qcomp (widthX n p) 0 0 [] [] (widthX n p) (wJ4 n p) (bitCirc n p Uin)
      (qMask a) (fun _ => 0) (fun _ _ => rfl) (fun j hj => by omega) hW (bitIn n p a)
      (fun u t hu ht => by
        rw [bitIn, inBits_inOf_W n p _ a hu ht, ite_eq_left hu, qMask, dite_eq_left hu])
      (fun i hi => inBits_ge _ hi) (bitOut n p Uin)
    have hqin : qIn (widthX n p) 0 0 (qMask a) (fun _ => 0) = qMask a := by
      funext i
      by_cases hi : i < widthX n p
      · simp [qIn, hi]
      · simp [qIn, qMask, hi]
    rw [hqin, hrun a] at h
    rw [← h]
    rfl

/-- **The Boolean circuit of one oracle bit on exactly `widthX` input wires**: well formed, at most
`2^{36} N⁴ T^{13}` gates, and on the address bits `a` (wire `u` carries `a_u`) its output wire is
the oracle bit `oracleBitX U_in a`, for every address. -/
theorem bitCircA_spec (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p)))
    (U : unitaryGroup (Fin (2 ^ n)) ℂ)
    (hU : ∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
      (1 / 2 : ℝ) ^ (800 * (n + p + 1))) :
    WF (widthX n p) (bitCircA n p Uin) ∧
      (bitCircA n p Uin).length = 1 + widthX n p * wJ4 n p + (bitCirc n p Uin).length ∧
      (bitCircA n p Uin).length ≤ 2 ^ 36 * (2 ^ n) ^ 4 * Tb n p ^ 13 ∧
      ∀ a : Fin (widthX n p) → ZMod 2,
        run (qMask a) (widthX n p) (bitCircA n p Uin) (bitOutA n p Uin) =
          oracleBitX n p Uin a := by
  obtain ⟨hwf, hlen, _, hrun⟩ := bitCirc_spec n p Uin U hU
  exact bitCircA_spec_of_run n p Uin hwf hlen hrun

end Prm

end LinearQuerySynthesis

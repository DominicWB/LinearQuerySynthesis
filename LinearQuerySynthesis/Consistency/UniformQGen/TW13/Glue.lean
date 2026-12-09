import LinearQuerySynthesis.Consistency.UniformQGen.TW13.Val
import LinearQuerySynthesis.Consistency.UniformQGen.TwinNum.Gadgets
import LinearQuerySynthesis.Refined.ParamX
import LinearQuerySynthesis.Consistency.TerminalPrep.TW13.Glue

set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

/-! Supporting definitions and lemmas (`memB_heap_lt`, `IsTwin.of_imp`, `pairLoop_twin`, `ofFn_eq_range`, `npTwin_mono`). -/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

namespace TW13

open IBC IBC.LP Exec Gen Elem Elem.GenQ NumL SLC Refined.LX TwinRC TwinLX

-- StableH stableH_run stableH_and stableH_const stableH_heapAt heapAt_append_self getD_app_len IsTwin.exI seqK encC_len










-- heapAt_get memB_heap_lt mat_K bind_K hget_K mono_K

theorem memB_heap_lt {Z : ℕ} {m : Mem} (hM : MemB Z m) {a : ℕ} (ha : a < m.heap.length) : a < 2 ^ Z := by
  have := hM.2.2.2; omega





-- leaf_callM np_and IsTwin.of_imp mat_A bind_A hget_A call_A Atom.wsb Atom.litb atoms_ws atoms_lit pairLoop_twin


/-- **A twin under a hypothesis**, given its well-scopedness. -/
theorem IsTwin.of_imp {T : LProg} {k : ℕ} {ys₀ : List ℤ} {A : Prop} {R : Mem → Prop}
    {out : List ℤ → Mem → List ℤ} {W B : List ℤ → ℕ} (hws : T.WS k)
    (h : A → IsTwin T k (fun xs m => xs = ys₀ ∧ R m) out W B) :
    IsTwin T k (fun xs m => xs = ys₀ ∧ (A ∧ R m)) out W B where
  ws := hws
  run xs m hl hp := (h hp.2.1).run xs m hl ⟨hp.1, hp.2.2⟩
  work xs m hl hp := (h hp.2.1).work xs m hl ⟨hp.1, hp.2.2⟩
  fits Z xs m hl hp := (h hp.2.1).fits Z xs m hl ⟨hp.1, hp.2.2⟩









/-- One loop writing `[c, j]` for `j < K`, `K` the parameter at `v`. -/
theorem pairLoop_twin (c : ℤ) (hc : c.natAbs < 32) {v : ℕ} (hv : v < 2) (xs₀ : List ℤ) (hl : xs₀.length = 2)
    (K : ℕ) (hK : xs₀.getD v 0 = (K : ℤ)) (B : ℕ) (hB : 5 ≤ B) :
    IsTwin (.loop (.var v) (outsP [.lit c, .var 2])) 2 (fun xs _ => xs = xs₀ ∧ True)
      (fun _ _ => (List.range K).flatMap fun j : ℕ => [c, (j : ℤ)]) (fun _ => 2 + K * (4 + 2))
      (fun _ => B) := by
  have hb := isTwin_outs (k := 3) (pre := fun _ _ => True) (B := fun _ => B) [.lit c, .var 2]
    (atoms_ws (by simp [Atom.wsb]))
    (fun _ Z hZ => atoms_lit (by simp [Atom.litb, hc]) Z (le_trans hB hZ))
  refine (hb.loop (.var v) (by simp [Atom.WS]; omega) (fun _ => K) (fun _ => 4) ?_ (fun _ _ _ _ _ _ => trivial)
    ?_ (fun _ _ _ _ _ _ => by simp) (fun _ => B) (fun _ _ _ _ _ _ => le_refl _)).mono (fun _ _ _ h => h) ?_
    (fun _ => le_refl _) (fun _ => le_refl _)
  · rintro xs m - ⟨rfl, -⟩
    show (xs.getD v 0).toNat = K
    rw [hK]
    simp
  · rintro xs m i - ⟨rfl, -⟩ -
    exact ⟨rfl, trivial⟩
  · rintro xs m - ⟨rfl, -⟩
    congr 1
    funext j
    simp only [List.map_cons, List.map_nil, Atom.ev]
    rw [getD_snoc_len hl.symm]

-- LPT ws_var heapAt_read heapAt_addr val_lt stab

-- ofFn_eq_range encPr_append encCz_zero
theorem ofFn_eq_range {N : ℕ} (f : Fin N → ℕ × ℕ) (g : ℕ → ℕ × ℕ) (h : ∀ q : Fin N, f q = g q) :
    List.ofFn f = (List.range N).map g := by
  rw [List.ofFn_eq_map, ← List.map_coe_finRange_eq_range, List.map_map]
  exact List.map_congr_left fun q _ => h q




/-! ### Mine: concatenation of `NPTwin`s, powers of two, envelopes -/




/-- **A bigger envelope**: `C (n + p + 1)^j` and the width `C (n + p + 1)` raised to `C'`, `j'`. -/
theorem npTwin_mono {f : ℕ → ℕ → List ℤ} {T : LProg} {C j C' j' : ℕ} (hC : C ≤ C') (hj : j ≤ j')
    (h : ∀ n p : ℕ, IsTwin T 2 (fun xs _ => xs = [(n : ℤ), (p : ℤ)]) (fun _ _ => f n p)
      (fun _ => C * (n + p + 1) ^ j) (fun _ => C * (n + p + 1))) (n p : ℕ) :
    IsTwin T 2 (fun xs _ => xs = [(n : ℤ), (p : ℤ)]) (fun _ _ => f n p)
      (fun _ => C' * (n + p + 1) ^ j') (fun _ => C' * (n + p + 1)) :=
  (h n p).mono (fun _ _ _ h => h) (fun _ _ _ _ => rfl)
    (fun _ => Nat.mul_le_mul hC (Nat.pow_le_pow_right (by omega) hj))
    (fun _ => Nat.mul_le_mul_right _ hC)



end TW13

end GenA2

end RS

end Refined

end LinearQuerySynthesis

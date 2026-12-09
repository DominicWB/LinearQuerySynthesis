/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Elem.PrAsm

/-!
# Tools for the stages: binary exchanges and port tests

* `appEmb`: two disjoint blocks of wires as one.
* `binSwapC`, **`Impl.of_binSwap`**: the exchange program `decProg K D` on two blocks of `K`
  wires holding numbers `a` and `c` in binary, `(a, c) ↦ (c, a)` when `c < D`: any classical
  permutation of an encoded register that acts so implements it exactly.
* `portProg`, **`portProg_spec`**: the bit `[all z_i = 0 ∧ c < D]` (or its negation) of bits `z` and
  a binary number `c`.
* `portC`, **`Impl.of_portTest`**: its phase oracle, the diagonal of `(-1)^{[P y]}` (or
  `(-1)^{[¬ P y]}`) for a predicate `P` of that form on the codes, exactly; the reflections about
  the ports of a stage are of this form.
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 1024

namespace LinearQuerySynthesis

namespace Elem

open Matrix SLC

variable {W : Type*} [DecidableEq W] [Fintype W]

/-! ### Two blocks of wires -/

section App

/-- The function of two blocks of wires. -/
def appF {n K : ℕ} (ιa : Fin n ↪ W) (ιc : Fin K ↪ W) (q : Fin (n + K)) : W :=
  if h : (q : ℕ) < n then ιa ⟨q, h⟩ else ιc ⟨q - n, by omega⟩

omit [DecidableEq W] [Fintype W] in
theorem appF_lo {n K : ℕ} (ιa : Fin n ↪ W) (ιc : Fin K ↪ W) {q : Fin (n + K)} (h : (q : ℕ) < n) :
    appF ιa ιc q = ιa ⟨q, h⟩ := by rw [appF, dite_eq_left h]

omit [DecidableEq W] [Fintype W] in
theorem appF_hi {n K : ℕ} (ιa : Fin n ↪ W) (ιc : Fin K ↪ W) {q : Fin (n + K)}
    (h : ¬ (q : ℕ) < n) : appF ιa ιc q = ιc ⟨q - n, by omega⟩ := by rw [appF, dite_eq_right h]

omit [DecidableEq W] [Fintype W] in
theorem appF_inj {n K : ℕ} (ιa : Fin n ↪ W) (ιc : Fin K ↪ W) (hac : ∀ i j, ιa i ≠ ιc j) :
    Function.Injective (appF ιa ιc) := by
  intro q q' h
  have := q.2; have := q'.2
  by_cases h1 : (q : ℕ) < n <;> by_cases h2 : (q' : ℕ) < n
  · rw [appF_lo _ _ h1, appF_lo _ _ h2] at h
    have := ιa.injective h; ext; simpa using this
  · rw [appF_lo _ _ h1, appF_hi _ _ h2] at h; exact absurd h (hac _ _)
  · rw [appF_hi _ _ h1, appF_lo _ _ h2] at h; exact absurd h.symm (hac _ _)
  · rw [appF_hi _ _ h1, appF_hi _ _ h2] at h
    have := ιc.injective h; ext; simp at this; omega

/-- **Two disjoint blocks of wires as one.** -/
def appEmb {n K : ℕ} (ιa : Fin n ↪ W) (ιc : Fin K ↪ W) (hac : ∀ i j, ιa i ≠ ιc j) :
    Fin (n + K) ↪ W := ⟨appF ιa ιc, appF_inj ιa ιc hac⟩

end App

/-! ### The binary exchange -/

section BinSwap

variable (K : ℕ)

/-- The number of work wires of the binary exchange. -/
def bsG : ℕ := 2 + 6 * (K + 4) ^ 2 * (6 * K + 13)

theorem bsG_pos : 0 < bsG K := by unfold bsG; omega

/-- The ancillas of the binary exchange: copies, padding, work. -/
abbrev BsA := Fin (K + K) ⊕ ((Fin (K + K) × Fin (K + 4 - 1)) ⊕ Fin (bsG K))

variable {K} (D : ℕ) (ιa ιc : Fin K ↪ W) (hac : ∀ i j, ιa i ≠ ιc j) (pa : BsA K ↪ W)

/-- **The binary exchange circuit.** -/
def binSwapC : ECirc W :=
  RCirc.lower (wordPermRC (K + 4) (appEmb ιa ιc hac)
    ⟨fun j => pa (Sum.inl j), fun a b h => by simpa using h⟩
    (fun p => pa (Sum.inr (Sum.inl p))) (fun g => pa (Sum.inr (Sum.inr g)))
    (pa (Sum.inr (Sum.inr ⟨0, bsG_pos K⟩))) (decProg K D) (decProg K D) (decO K) (decO K))

variable {D ιa ιc hac pa}

variable {Y : Type*} [Fintype Y] [DecidableEq Y] {E : Enc Y W}

omit [Fintype W] [Fintype Y] [DecidableEq Y] [DecidableEq W] in
theorem binSwap_bits (fa fc : Y → ℕ)
    (ha : ∀ y j, E.enc y (ιa j) = natBits K (fa y) j)
    (hc : ∀ y j, E.enc y (ιc j) = natBits K (fc y) j) (y : Y) (u : ℕ) (hu : u < K + K) :
    bitsZ (fun i => E.enc y (appEmb ιa ιc hac i)) u =
      if h : u < K then ((natBits K (fa y) ⟨u, h⟩).val : ℤ)
      else ((natBits K (fc y) ⟨u - K, by omega⟩).val : ℤ) := by
  rw [bitsZ, dite_eq_left hu]
  show ((E.enc y (appF ιa ιc ⟨u, hu⟩)).val : ℤ) = _
  by_cases h : u < K
  · rw [dite_eq_left h, appF_lo _ _ (show ((⟨u, hu⟩ : Fin _) : ℕ) < K from h), ha]
  · rw [dite_eq_right h, appF_hi _ _ (show ¬ ((⟨u, hu⟩ : Fin _) : ℕ) < K from h), hc]

variable {τ : Equiv.Perm Y} (hD : D ≤ 2 ^ K) {fa fc : Y → ℕ} (hfa : ∀ y, fa y < 2 ^ K)
  (hfc : ∀ y, fc y < 2 ^ K)
  (ha : ∀ y j, E.enc y (ιa j) = natBits K (fa y) j)
  (hc : ∀ y j, E.enc y (ιc j) = natBits K (fc y) j)
  (hτa : ∀ y, fa (τ y) = if fc y < D then fc y else fa y)
  (hτc : ∀ y, fc (τ y) = if fc y < D then fa y else fc y)

include hD hfa hfc ha hc hτa hτc in
omit [Fintype W] [Fintype Y] [DecidableEq Y] [DecidableEq W] in
/-- **The exchange program computes the bits of the exchanged register.** -/
theorem binSwapBits (y : Y) :
    ProgBits (K + 4) (decProg K D) (decO K) (fun i => E.enc y (appEmb ιa ιc hac i))
      (fun i => E.enc (τ y) (appEmb ιa ιc hac i)) := by
  set b := fun i => E.enc y (appEmb ιa ιc hac i) with hb
  obtain ⟨hLets, h3, h4⟩ := decProg_spec hD (hfa y) (hfc y) (bitsZ_bounds b)
    (fun j => by rw [zero_add, binSwap_bits fa fc ha hc y j (by have := j.2; omega),
      dite_eq_left j.2])
    (fun j => by
      rw [binSwap_bits fa fc ha hc y (K + j) (by have := j.2; omega),
        dite_eq_right (show ¬ K + (j : ℕ) < K by omega)]
      congr 3; ext; simp)
  have hlen : (decProg K D).length = 5 := rfl
  refine ⟨hLets, fun q => ?_⟩
  have hq := q.2
  by_cases h1 : (q : ℕ) < K
  · have hO : decO K q = (K + K + 3, (q : ℕ)) := by rw [decO, ite_eq_left h1]
    rw [hO, h3]
    refine ⟨by rw [hlen]; omega, by omega, by positivity, ?_⟩
    rw [Int.toNat_natCast]
    show _ = (E.enc (τ y) (appF ιa ιc q)).val
    rw [appF_lo _ _ h1, ha, hτa, natBits_apply]
    have hlt : (if fc y < D then fc y else fa y) < 2 ^ K := by
      split_ifs; exacts [hfc y, hfa y]
    rw [Nat.mod_eq_of_lt hlt]
  · have hO : decO K q = (K + K + 4, (q : ℕ) - K) := by rw [decO, ite_eq_right h1]
    rw [hO, h4]
    refine ⟨by rw [hlen]; omega, by omega, by positivity, ?_⟩
    rw [Int.toNat_natCast]
    show _ = (E.enc (τ y) (appF ιa ιc q)).val
    rw [appF_hi _ _ h1, hc, hτc, natBits_apply]
    have hlt : (if fc y < D then fa y else fc y) < 2 ^ K := by
      split_ifs; exacts [hfa y, hfc y]
    rw [Nat.mod_eq_of_lt hlt]

include hD hfa hfc ha hc hτa hτc in
/-- **A binary exchange of two blocks of wires**: a permutation of an encoded register that
exchanges the binary numbers `a` and `c` on the blocks `ιa`, `ιc` when `c < D`, and changes
nothing else, is implemented exactly by the exchange circuit, for clean ancillas `pa` off the
blocks. -/
theorem Impl.of_binSwap (hpa : ∀ a i, pa a ≠ ιa i ∧ pa a ≠ ιc i)
    (h0 : ∀ y a, E.enc y (pa a) = 0)
    (hrest : ∀ y w, (∀ j, ιa j ≠ w) → (∀ j, ιc j ≠ w) → E.enc (τ y) w = E.enc y w)
    (hinv : ∀ y, τ (τ y) = y) :
    Impl E (ECirc.eval (binSwapC D ιa ιc hac pa)) (permMat τ) 0 := by
  have hpi : ∀ a q, pa a ≠ appEmb ιa ιc hac q := fun a q => by
    show pa a ≠ appF ιa ιc q
    by_cases h : (q : ℕ) < K
    · rw [appF_lo _ _ h]; exact (hpa a _).1
    · rw [appF_hi _ _ h]; exact (hpa a _).2
  have hinj : Function.Injective (Sum.elim (appEmb ιa ιc hac)
      (Sum.elim (⟨fun j => pa (Sum.inl j), fun a b h => by simpa using h⟩ : Fin (K + K) ↪ W)
        (Sum.elim (fun p => pa (Sum.inr (Sum.inl p))) (fun g => pa (Sum.inr (Sum.inr g)))))) := by
    rintro (i | i | i | i) (i' | i' | i' | i') h <;>
      simp only [Sum.elim_inl, Sum.elim_inr] at h
    · rw [(appEmb ιa ιc hac).injective h]
    all_goals first
      | exact absurd h.symm (hpi _ _)
      | exact absurd h (hpi _ _)
      | (have := pa.injective h; simp at this; try rw [this])
  have hG : 2 + 6 * (K + 4) ^ 2 * letsSize (decProg K D) ≤ bsG K := by
    rw [letsSize_decProg]; rfl
  unfold binSwapC
  refine Impl.of_wordPerm (by omega) hinj (decProg_ok _ _) (decProg_ok _ _) hG hG
    (fun y _ => h0 y _) (fun y _ => h0 y _) (fun y _ => h0 y _) (fun y w hw => ?_)
    (fun y => binSwapBits hD hfa hfc ha hc hτa hτc y) (fun y => ?_)
  · refine hrest y w (fun j e => ?_) (fun j e => ?_)
    · refine hw ⟨j, by omega⟩ ?_
      show appF ιa ιc ⟨j, _⟩ = w
      rw [appF_lo _ _ (show ((⟨j, _⟩ : Fin (K + K)) : ℕ) < K from j.2)]; exact e
    · refine hw ⟨K + j, by omega⟩ ?_
      show appF ιa ιc ⟨K + j, _⟩ = w
      rw [appF_hi _ _ (show ¬ ((⟨K + j, _⟩ : Fin (K + K)) : ℕ) < K by simp)]
      convert e using 2; ext; simp
  · have := binSwapBits (hac := hac) hD hfa hfc ha hc hτa hτc (τ y)
    rwa [hinv y] at this

end BinSwap

/-! ### Port tests -/

section PortProg

/-- **The port-test program** on bits `z` (variables `0, …, n - 1`) and the `K` bits of a number
`c` (`n, …`): with `N = n + K`, `N` is `s = ∑ z_i`, `N + 1` is `[s = 0]`, `N + 2` is `c`,
`N + 3` is `[c < D]`, `N + 4` the conjunction, `N + 5` its negation. -/
def portProg (n K m D : ℕ) : List WExp :=
  [linExp 0 (List.ofFn fun _ : Fin n => (1 : ℤ)) 0,
    .sub (.cst 0) (.sar (.sub (.var (n + K)) (.cst 1)) m),
    binExp K n,
    .sub (.cst 0) (.sar (.sub (.var (n + K + 2)) (.cst D)) K),
    .mul (.var (n + K + 1)) (.var (n + K + 3)),
    .sub (.cst 1) (.var (n + K + 4))]

theorem portProg_len (n K m D : ℕ) : (portProg n K m D).length = 6 := rfl

theorem portProg_ok (n K m D : ℕ) : LetsOK (portProg n K m D) (n + K) := by
  refine letsOK_cons (linExp_varsLt 0 _ 0 _ (by rw [List.length_ofFn]; omega))
    (letsOK_cons ?_ (letsOK_cons (binExp_varsLt (by omega)) (letsOK_cons ?_
      (letsOK_cons ?_ (letsOK_cons ?_ (letsOK_nil _))))))
  all_goals simp only [WExp.VarsLt, true_and, and_true]
  all_goals omega

theorem letsSize_portProg (n K m D : ℕ) : letsSize (portProg n K m D) = 3 * n + 3 * K + 15 := by
  simp only [letsSize, portProg, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    WExp.size, binExp_size, linExp_size, List.length_ofFn]
  ring

theorem inRange_port_iff {Wd : ℕ} {x : ℤ} : InRange Wd x ↔ -(2 ^ (Wd - 1)) ≤ x ∧ x < 2 ^ (Wd - 1) :=
  Iff.rfl

/-- **The port-test program is in range and computes the conjunction and its negation.** -/
theorem portProg_spec {n K m D Wd c : ℕ} (hnm : n < 2 ^ m) (hD : D ≤ 2 ^ K) (hm : m + 2 ≤ Wd)
    (hK : K + 2 ≤ Wd) (hc : c < 2 ^ K) {v : ℕ → ℤ} (h01 : ∀ j, 0 ≤ v j ∧ v j ≤ 1)
    (hcb : ∀ j : Fin K, v (n + j) = ((natBits K c j).val : ℤ)) :
    LetsIn Wd (portProg n K m D) v (n + K) ∧
      letsEval (portProg n K m D) v (n + K) (n + K + 4) =
        (if (∀ i : Fin n, v i = 0) ∧ c < D then 1 else 0) ∧
      letsEval (portProg n K m D) v (n + K) (n + K + 5) =
        (if (∀ i : Fin n, v i = 0) ∧ c < D then 0 else 1) := by
  set N := n + K with hN
  set F := letsEval (portProg n K m D) v N with hF
  have hok := portProg_ok n K m D
  have hlen := portProg_len n K m D
  have hlt : ∀ u < N, F u = v u := fun u hu => letsEval_lt _ _ _ hu
  have hfix : ∀ j (hj : j < 6), F (N + j) =
      ((portProg n K m D)[j]'(by rw [hlen]; exact hj)).eval F :=
    fun j hj => letsEval_fix _ _ _ hok j _
  have hm2 : (2 : ℤ) ^ m ≤ 2 ^ (Wd - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hK2 : (2 : ℤ) * 2 ^ K ≤ 2 ^ (Wd - 1) := by
    rw [← pow_succ']; exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hpm : (0 : ℤ) < 2 ^ m := by positivity
  have hpK : (0 : ℤ) < 2 ^ K := by positivity
  have hnz : (n : ℤ) < 2 ^ m := by exact_mod_cast hnm
  have hcz : (c : ℤ) < 2 ^ K := by exact_mod_cast hc
  have hDz : (D : ℤ) ≤ 2 ^ K := by exact_mod_cast hD
  -- the sum
  set s : ℤ := ∑ i : Fin n, v i with hs
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun i _ => (h01 i).1
  have hsn : s ≤ n := by
    calc s ≤ ∑ _i : Fin n, (1 : ℤ) := Finset.sum_le_sum fun i _ => (h01 i).2
      _ = n := by simp
  have hs_iff : s = 0 ↔ ∀ i : Fin n, v i = 0 := by
    rw [hs]
    constructor
    · intro h i
      exact (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ) (f := fun i : Fin n => v i)
        (fun i _ => (h01 i).1)).1 h i (Finset.mem_univ _)
    · intro h
      exact Finset.sum_eq_zero fun i _ => h i
  have e0 : F N = s := by
    have h := hfix 0 (by omega)
    simp only [add_zero] at h
    rw [h]
    show (linExp 0 (List.ofFn fun _ : Fin n => (1 : ℤ)) 0).eval F = s
    rw [linExp_eval, linSum_ofFn, zero_add, hs]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [one_mul, zero_add, hlt i (by have := i.2; omega)]
  have hdz : (s - 1) / 2 ^ m = if s = 0 then -1 else 0 := by
    split_ifs with h
    · rw [h]; exact ediv_pow_neg_one (by omega) (by omega)
    · exact Int.ediv_eq_zero_of_lt (by omega) (by omega)
  have e1 : F (N + 1) = if s = 0 then 1 else 0 := by
    rw [hfix 1 (by omega)]
    show 0 - (F N - 1) / 2 ^ m = _
    rw [e0, hdz]; split_ifs <;> simp
  have e2 : F (N + 2) = c := by
    rw [hfix 2 (by omega)]
    exact binExp_eval hc fun j => by rw [hlt (n + j) (by have := j.2; omega)]; exact hcb j
  have hdc : ((c : ℤ) - D) / 2 ^ K = if c < D then -1 else 0 := by
    split_ifs with h
    · exact ediv_pow_neg_one (by omega) (by omega)
    · exact Int.ediv_eq_zero_of_lt (by omega) (by omega)
  have e3 : F (N + 3) = if c < D then 1 else 0 := by
    rw [hfix 3 (by omega)]
    show 0 - (F (N + 2) - D) / 2 ^ K = _
    rw [e2, hdc]; split_ifs <;> simp
  have e4 : F (N + 4) = if (∀ i : Fin n, v i = 0) ∧ c < D then 1 else 0 := by
    rw [hfix 4 (by omega)]
    show F (N + 1) * F (N + 3) = _
    rw [e1, e3]
    by_cases h1 : s = 0 <;> by_cases h2 : c < D <;> simp [h1, h2, ← hs_iff]
  have e5 : F (N + 5) = if (∀ i : Fin n, v i = 0) ∧ c < D then 0 else 1 := by
    rw [hfix 5 (by omega)]
    show 1 - F (N + 4) = _
    rw [e4]; split_ifs <;> simp
  have a0 : ((portProg n K m D)[0]'(by rw [hlen]; omega)).AllIn Wd F := by
    refine WExp.allIn_congr (linExp_varsLt 0 _ 0 N (by rw [List.length_ofFn]; omega))
      (fun u hu => (hlt u hu).symm) (linExp_allIn (by omega) 0 le_rfl v h01 _ 0 ?_ ?_)
    · intro c hc
      obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hc
      have h1lt : (1 : ℤ) < 2 ^ (Wd - 1) := one_lt_pow₀ (by norm_num) (by omega)
      exact ⟨by norm_num, h1lt⟩
    · rw [linExp_eval, linSum_ofFn, zero_add]
      have : ∑ j : Fin n, (1 : ℤ) * v (0 + j) = s := by
        rw [hs]; refine Finset.sum_congr rfl fun i _ => ?_; rw [one_mul, zero_add]
      rw [this]; linarith
  have a2 : ((portProg n K m D)[2]'(by rw [hlen]; omega)).AllIn Wd F :=
    WExp.allIn_congr (binExp_varsLt (by omega : n + K ≤ N)) (fun u hu => (hlt u hu).symm)
      (binExp_allIn (by omega) hc h01 hcb)
  refine ⟨LetsIn_of_fix _ _ _ _ hok fun j hj => ?_, e4, e5⟩
  rw [← hF]
  rw [hlen] at hj
  interval_cases j
  · exact a0
  · simp only [portProg, List.getElem_cons_succ, List.getElem_cons_zero, WExp.AllIn, WExp.eval,
      inRange_port_iff, ← hN, e0, hdz]
    split_ifs <;> omega
  · exact a2
  · simp only [portProg, List.getElem_cons_succ, List.getElem_cons_zero, WExp.AllIn, WExp.eval,
      inRange_port_iff, ← hN, e2, hdc]
    split_ifs <;> omega
  · simp only [portProg, List.getElem_cons_succ, List.getElem_cons_zero, WExp.AllIn, WExp.eval,
      inRange_port_iff, ← hN, e1, e3]
    split_ifs <;> omega
  · simp only [portProg, List.getElem_cons_succ, List.getElem_cons_zero, WExp.AllIn, WExp.eval,
      inRange_port_iff, ← hN, e4]
    split_ifs <;> omega

end PortProg

/-! ### The port test -/

section PortGate

variable (n K Wd : ℕ)

/-- The number of work wires of a port test. -/
def ptG : ℕ := 2 + 6 * Wd ^ 2 * (3 * n + 3 * K + 15)

/-- The ancillas of a port test: padding, work, the phase target. -/
abbrev PtA := (Fin (n + K) × Fin (Wd - 1)) ⊕ (Fin (ptG n K Wd) ⊕ Unit)

variable {n K Wd} (m D : ℕ) (ιz : Fin n ↪ W) (ιb : Fin K ↪ W) (hzb : ∀ i j, ιz i ≠ ιb j)
  (pa : PtA n K Wd ↪ W)

/-- **The port test**: the phase oracle of output `o` of the port-test program. -/
def portC (o : ℕ) : ECirc W :=
  wordPhaseC Wd (appEmb ιz ιb hzb) (fun p => pa (Sum.inl p)) (fun g => pa (Sum.inr (Sum.inl g)))
    (pa (Sum.inr (Sum.inr ()))) (pa (Sum.inr (Sum.inr ()))) (portProg n K m D) (o, 0)

variable {m D ιz ιb hzb pa}

variable {Y : Type*} [Fintype Y] [DecidableEq Y] {E : Enc Y W}

omit [Fintype W] [Fintype Y] [DecidableEq Y] [DecidableEq W] in
theorem port_bits (fb : Y → ℕ) (hb : ∀ y j, E.enc y (ιb j) = natBits K (fb y) j) (y : Y) (u : ℕ)
    (hu : u < n + K) :
    bitsZ (fun i => E.enc y (appEmb ιz ιb hzb i)) u =
      if h : u < n then ((E.enc y (ιz ⟨u, h⟩)).val : ℤ)
      else ((natBits K (fb y) ⟨u - n, by omega⟩).val : ℤ) := by
  rw [bitsZ, dite_eq_left hu]
  show ((E.enc y (appF ιz ιb ⟨u, hu⟩)).val : ℤ) = _
  by_cases h : u < n
  · rw [dite_eq_left h, appF_lo _ _ (show ((⟨u, hu⟩ : Fin _) : ℕ) < n from h)]
  · rw [dite_eq_right h, appF_hi _ _ (show ¬ ((⟨u, hu⟩ : Fin _) : ℕ) < n from h), hb]

variable (y₀ : Y) (hnm : n < 2 ^ m) (hD : D ≤ 2 ^ K) (hm : m + 2 ≤ Wd) (hK : K + 2 ≤ Wd)
  (hpa : ∀ a, (∀ i, pa a ≠ ιz i) ∧ ∀ j, pa a ≠ ιb j) (h0 : ∀ y a, E.enc y (pa a) = 0)
  {fb : Y → ℕ} (hfb : ∀ y, fb y < 2 ^ K) (hb : ∀ y j, E.enc y (ιb j) = natBits K (fb y) j)
  (Pr : Y → Prop) [DecidablePred Pr]
  (hPr : ∀ y, Pr y ↔ (∀ i, E.enc y (ιz i) = 0) ∧ fb y < D)

include hnm hD hm hK hfb hb hPr in
omit [Fintype W] [Fintype Y] [DecidableEq Y] [DecidableEq W] in
/-- The port-test program computes the conjunction and its negation. -/
theorem portBits (y : Y) (neg : Bool) :
    ProgBits Wd (portProg n K m D) (fun _ : Fin 1 => (n + K + (if neg then 5 else 4), 0))
      (fun i => E.enc y (appEmb ιz ιb hzb i))
      (fun _ => if neg then (if Pr y then 0 else 1) else (if Pr y then 1 else 0)) := by
  set b := fun i => E.enc y (appEmb ιz ιb hzb i) with hbd
  obtain ⟨hLets, h4, h5⟩ := portProg_spec hnm hD hm hK (hfb y) (bitsZ_bounds b)
    (fun j => by
      rw [port_bits fb hb y (n + j) (by have := j.2; omega),
        dite_eq_right (show ¬ n + (j : ℕ) < n by omega)]
      congr 3; ext; simp)
  have hz : (∀ i : Fin n, bitsZ b i = 0) ↔ ∀ i, E.enc y (ιz i) = 0 := by
    refine forall_congr' fun i => ?_
    rw [port_bits fb hb y i (by have := i.2; omega), dite_eq_left i.2]
    constructor
    · intro h
      apply ZMod.val_injective
      exact_mod_cast h
    · intro h; rw [h]; rfl
  have hc : ((∀ i : Fin n, bitsZ b i = 0) ∧ fb y < D) ↔ Pr y := by rw [hz, hPr]
  refine ⟨hLets, fun _ => ⟨?_, ?_, ?_, ?_⟩⟩
  · show n + K + (if neg then 5 else 4) < n + K + (portProg n K m D).length
    rw [portProg_len]; split_ifs <;> omega
  · show 0 < Wd; omega
  · cases neg
    · simp only [Bool.false_eq_true, ite_false]; rw [h4]; split_ifs <;> norm_num
    · simp only [ite_true]; rw [h5]; split_ifs <;> norm_num
  · cases neg
    · simp only [Bool.false_eq_true, ite_false]
      rw [h4]
      by_cases hp : Pr y
      · rw [ite_eq_left (hc.2 hp), ite_eq_left hp]; rfl
      · rw [ite_eq_right (fun h => hp (hc.1 h)), ite_eq_right hp]; rfl
    · simp only [ite_true]
      rw [h5]
      by_cases hp : Pr y
      · rw [ite_eq_left (hc.2 hp), ite_eq_left hp]; rfl
      · rw [ite_eq_right (fun h => hp (hc.1 h)), ite_eq_right hp]; rfl

include y₀ hnm hD hm hK hpa h0 hfb hb hPr in
/-- **A port test**: for a predicate `P` of the codes that all the wires `ιz` are clean and the
number on `ιb` is below `D`, the phase oracle implements the diagonal of `(-1)^{[P y]}` (output
`n + K + 4`) or of `(-1)^{[¬ P y]}` (output `n + K + 5`), exactly. -/
theorem Impl.of_portTest (neg : Bool) :
    Impl E (ECirc.eval (portC m D ιz ιb hzb pa (n + K + if neg then 5 else 4)))
      (diagonal fun y => sgn (if neg then (if Pr y then 0 else 1) else (if Pr y then 1 else 0)))
      0 := by
  have hpi : ∀ a q, pa a ≠ appEmb ιz ιb hzb q := fun a q => by
    show pa a ≠ appF ιz ιb q
    by_cases h : (q : ℕ) < n
    · rw [appF_lo _ _ h]; exact (hpa a).1 _
    · rw [appF_hi _ _ h]; exact (hpa a).2 _
  have hinj : Function.Injective (Sum.elim (appEmb ιz ιb hzb)
      (Sum.elim (fun p => pa (Sum.inl p)) (fun g => pa (Sum.inr (Sum.inl g))))) := by
    rintro (i | i | i) (i' | i' | i') h <;> simp only [Sum.elim_inl, Sum.elim_inr] at h
    · rw [(appEmb ιz ιb hzb).injective h]
    all_goals first
      | exact absurd h.symm (hpi _ _)
      | exact absurd h (hpi _ _)
      | (have := pa.injective h; simp at this; try rw [this])
  have ha : ∀ x, Sum.elim (appEmb ιz ιb hzb)
      (Sum.elim (fun p => pa (Sum.inl p)) (fun g => pa (Sum.inr (Sum.inl g)))) x ≠
        pa (Sum.inr (Sum.inr ())) := by
    rintro (i | i | i) h <;> simp only [Sum.elim_inl, Sum.elim_inr] at h
    · exact hpi _ _ h.symm
    all_goals (have := pa.injective h; simp at this)
  have hG : 2 + 6 * Wd ^ 2 * letsSize (portProg n K m D) ≤ ptG n K Wd := by
    rw [letsSize_portProg]; rfl
  exact Impl.of_wordPhase y₀ (by omega) hinj ha (portProg_ok _ _ _ _) hG (fun y _ => h0 y _)
    (fun y _ => h0 y _) (fun y => h0 y _) _ (fun y => portBits hnm hD hm hK hfb hb Pr hPr y neg)

end PortGate

end Elem

end LinearQuerySynthesis

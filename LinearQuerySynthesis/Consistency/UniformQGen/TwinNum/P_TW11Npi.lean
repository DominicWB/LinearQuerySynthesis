import LinearQuerySynthesis.Consistency.UniformQGen.TwinNum.IfaceP
import LinearQuerySynthesis.Consistency.UniformQGen.W3i.TwinLibA
import LinearQuerySynthesis.Consistency.UniformQGen.TwinNum.P_TW11Run

set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

/-! Variables of the expressions (`σE`): level `0` `n`, `1` `p`, `2` `i`, `7 + 2 k` the scalar `k` of `prmV`. -/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

namespace TW11

open Exec Gen TN Refined Refined.RS Refined.RS.GenA2 Refined.RS.GenA2.TW11 Elem Elem.GenQ

/-! ### The scalars as natural numbers -/

/-- `prmV` as natural numbers. -/
noncomputable def prmVN (n p : ℕ) : List ℕ :=
  [Prm.J n, Prm.L n p, Prm.K₁ n p, Prm.D n p, Prm.qQ n p, Prm.Kh n p, rCh n p, KE n p,
    Prm.d₀ n, fieldDeg n, estar (Prm.L n p), Enum.card (EWXE n p), Enum.card (WRE n p 0),
    Enum.card (TPoolX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)),
    Enum.card (StPoolX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p)
      (fieldDeg n) (Prm.K₁ n p)),
    Enum.card (WPE n p), Enum.card (QA (rCh n p) (Prm.L n p)),
    nOutX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p) (fieldDeg n)
      (Prm.K₁ n p),
    nInX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p) (fieldDeg n)
      (Prm.K₁ n p),
    Nat.size (Prm.J n), (eusL (Prm.L n p)).sum] ++ stPoolParts n p

theorem prmV_eq (n p : ℕ) : prmV n p = encL (prmVN n p) := by
  simp [prmV, prmVN, encL]

theorem prmVN_length (n p : ℕ) : (prmVN n p).length = 28 := by
  simp [prmVN, stPoolParts]

theorem prmV_length (n p : ℕ) : (prmV n p).length = 28 := by
  rw [prmV_eq]; simp [encL, prmVN_length]

/-- **The variables of the expressions.** -/
noncomputable def σE (n p i : ℕ) (j : ℕ) : ℕ :=
  if j = 0 then n else if j = 1 then p else if j = 2 then i else (prmVN n p).getD ((j - 7) / 2) 0

/-- The admissible variables. -/
def LeafOK (j : ℕ) : Prop := j < 3 ∨ (7 ≤ j ∧ j % 2 = 1 ∧ j < 62)

instance instDecidableLeafOK (j : ℕ) : Decidable (LeafOK j) := by unfold LeafOK; infer_instance

/-- The scalar `k` of `prmV`. -/
def sv (k : ℕ) : Ex := .v (7 + 2 * k)

/-! ### The environment of the runs -/

/-- The environment after `matP`. -/
def env0 (n p i a : ℕ) : List ℤ :=
  [(n : ℤ), (p : ℤ), (i : ℤ), (28 : ℤ), ((a + 28 : ℕ) : ℤ), (a : ℤ)]

theorem env1_length (n p i a : ℕ) (H : List ℤ) : (env0 n p i a ++ loadEnv a H 0 28).length = 62 := by
  simp [env0, loadEnv_length]

theorem env1_leaf (n p i a : ℕ) (j : ℕ) (hj : LeafOK j) :
    j < (env0 n p i a ++ loadEnv a (prmV n p) 0 28).length ∧
      (env0 n p i a ++ loadEnv a (prmV n p) 0 28).getD j 0 = (σE n p i j : ℤ) := by
  rw [env1_length]
  rcases hj with h | ⟨h1, h2, h3⟩
  · refine ⟨by omega, ?_⟩
    interval_cases j <;> simp [env0, σE]
  · refine ⟨h3, ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k, j = 7 + 2 * k := ⟨(j - 7) / 2, by omega⟩
    have hk : k < 28 := by omega
    rw [show 7 + 2 * k = 6 + (2 * k + 1) by ring, getD_app (by simp [env0]),
      loadEnv_getD _ _ 0 28 k hk, Nat.zero_add, prmV_eq, getD_encL]
    simp only [σE]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    congr 2
    omega

/-! ### Auxiliary wire-table glue lemmas -/

theorem heapAt_self' (b H v : List ℤ) : HeapAt ⟨b, H ++ v⟩ H.length v := by
  refine ⟨by simp, fun j hj => ?_⟩
  show (H ++ v).getD (H.length + j) 0 = v.getD j 0
  rw [List.getD_append_right _ _ _ _ (by omega)]
  congr 1; omega

theorem IsTwin.exists' {T : LProg} {k : ℕ} {out : List ℤ → Mem → List ℤ} {W B : List ℤ → ℕ}
    {α : Type} [Nonempty α] {P : α → List ℤ → Mem → Prop}
    (h : ∀ x, IsTwin T k (P x) out W B) : IsTwin T k (fun xs m => ∃ x, P x xs m) out W B where
  ws := (h (Classical.arbitrary α)).ws
  run xs m hl hp := by obtain ⟨x, hx⟩ := hp; exact (h x).run xs m hl hx
  work xs m hl hp := by obtain ⟨x, hx⟩ := hp; exact (h x).work xs m hl hx
  fits Z xs m hl hp := by obtain ⟨x, hx⟩ := hp; exact (h x).fits Z xs m hl hx

theorem memB_nil' (Z : ℕ) : MemB Z ⟨[], []⟩ :=
  ⟨by simp, by simp, by simp, by simp⟩

theorem twin_vals' {T : LProg} {k : ℕ} {W B : List ℤ → ℕ} {ys0 v : List ℤ}
    (h : IsTwin T k (fun xs _ => xs = ys0) (fun _ _ => v) W B) (hl : ys0.length = k) :
    ∀ Z, B ys0 ≤ Z → EnvB Z ys0 → W ys0 < 2 ^ Z → ∀ x ∈ v, x.natAbs < 2 ^ Z := by
  intro Z hB hE hW x hx
  have hr := h.run ys0 ⟨[], []⟩ hl rfl
  simp only [List.nil_append] at hr
  obtain ⟨-, hM⟩ := h.fits Z ys0 ⟨[], []⟩ hl rfl hB hE (memB_nil' Z) (by simpa using hW)
    (by simpa using hW)
  exact hM.1 x (by rw [hr]; exact hx)

theorem mul_pow_lt' (C j N : ℕ) : C * N ^ j < 2 ^ (C + N * j) := by
  calc C * N ^ j ≤ C * 2 ^ (N * j) := by
        rw [pow_mul]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
    _ < 2 ^ C * 2 ^ (N * j) := Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (by positivity)
    _ = 2 ^ (C + N * j) := (pow_add _ _ _).symm

/-! ### The generic table twin -/

/-- The size of a run list. -/
def sizeR (R : List (Ex × Ex)) : ℕ := (R.map fun r => r.1.sz + r.2.sz).sum

theorem sz_le_sizeR {R : List (Ex × Ex)} {r : Ex × Ex} (hr : r ∈ R) : r.1.sz + r.2.sz ≤ sizeR R := by
  unfold sizeR
  exact List.le_sum_of_mem (List.mem_map.2 ⟨r, hr, rfl⟩)

theorem runsW_le (σ : ℕ → ℕ) (R : List (Ex × Ex)) (N : ℕ) (h : ∀ r ∈ R, r.2.ev σ ≤ N) :
    runsW σ R ≤ sizeR R + 2 * R.length + 5 * (R.length * N) := by
  induction R with
  | nil => simp [runsW, sizeR]
  | cons r R ih =>
    have h1 := h r (by simp)
    have h2 := ih (fun r' hr' => h r' (by simp [hr']))
    simp only [runsW, sizeR, List.map_cons, List.sum_cons, List.length_cons] at h2 ⊢
    nlinarith

/-- The program of a table of runs. -/
def tabP (Tp : LProg) (R : List (Ex × Ex)) : LProg :=
  matP 3 (shiftP (Tp.call 2 3 [.var 0, .var 1]) 3 1) (loadP 5 6 0 28 (runsE 62 R))

/--  **A table of runs over `[n, p, i]` is an `NPITwin`**, given a twin of the scalars `prmV`. -/
theorem npi_of_runs (hP : NPTwin prmV) (R : List (Ex × Ex)) (tab : ℕ → ℕ → ℕ → List ℕ)
    (hleaf : ∀ r ∈ R, ∀ j ∈ r.1.leaves ++ r.2.leaves, LeafOK j)
    (hlit : ∀ r ∈ R, r.1.lit ≤ 255 ∧ r.2.lit ≤ 255)
    (hv : ∀ n p i, i ≤ Prm.J n →
      tab n p i = runsN (R.map fun r => (r.1.ev (σE n p i), r.2.ev (σE n p i))))
    (N : ℕ → ℕ → ℕ → ℕ) (hN : ∀ n p i, i ≤ Prm.J n → ∀ x ∈ tab n p i, x < N n p i)
    (CN jN : ℕ) (hNp : ∀ n p i, i ≤ Prm.J n → N n p i ≤ CN * (n + p + 1) ^ jN) :
    NPITwin (fun n p i _ => encL (tab n p i)) := by
  obtain ⟨Tp, C0, j0, hTp⟩ := hP
  set S := sizeR R with hS
  set Cb := (C0 + j0 + 10) * (S + 1) + 1 + CN + jN + C0 with hCb
  set Cw := 8 * C0 + 300 + S + 2 * R.length + 5 * R.length * CN with hCw
  refine ⟨tabP Tp R, Cw + Cb, j0 + jN, fun n p i hi => ?_⟩
  set X := n + p + 1 with hX
  have hX1 : 1 ≤ X := by omega
  set b0 := (C0 + j0 + 2) * X with hb0d
  set b := b0 + 8 with hbd
  set B := Cb * X with hBd
  set Wt := Cw * X ^ (j0 + jN) with hWt
  have hXb0 : X ≤ b0 := by
    have : 1 * X ≤ (C0 + j0 + 2) * X := Nat.mul_le_mul_right _ (by omega)
    omega
  have hJ : i ≤ 180 * n := hi.trans (Prm.J_le n)
  -- the scalars
  have hcall : IsTwin (Tp.call 2 3 [.var 0, .var 1]) 3 (fun xs _ => xs = [(n : ℤ), (p : ℤ), (i : ℤ)])
      (fun _ _ => prmV n p) (fun _ => C0 * X ^ j0) (fun _ => C0 * X) :=
    (hTp n p).callT (by rfl)
      (fun a ha => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl <;> simp [Atom.WS]) _
      (fun ys _ _ hp => by rw [hp]; simp [argVals, Atom.ev]) _ _ (fun _ _ _ _ => le_rfl)
      (fun Z ys _ _ _ hZ => ⟨hZ, fun a ha => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl <;> trivial⟩)
  -- the values of the scalars
  have hvals : ∀ x ∈ prmVN n p, x < 2 ^ b0 := by
    intro x hx
    have hc : C0 + X * j0 ≤ b0 := by
      have h1 : C0 ≤ C0 * X := Nat.le_mul_of_pos_right _ hX1
      have h2 : X * j0 = j0 * X := Nat.mul_comm _ _
      have h3 : (C0 + j0 + 2) * X = C0 * X + j0 * X + 2 * X := by ring
      omega
    have h1 := twin_vals' (hTp n p) rfl b0 (Nat.mul_le_mul_right _ (by omega))
      (fun y hy => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl <;> simp only [Int.natAbs_natCast]
        · exact lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) (by omega))
        · exact lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) (by omega)))
      (lt_of_lt_of_le (mul_pow_lt' C0 j0 X) (Nat.pow_le_pow_right (by norm_num) hc))
      (x : ℤ) (by rw [prmV_eq]; exact List.mem_map.2 ⟨x, hx, rfl⟩)
    simpa using h1
  have hM2 : 2 ≤ 2 ^ b := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hσ : ∀ j, LeafOK j → σE n p i j ≤ 2 ^ b := by
    intro j hj
    have hb0 : 2 ^ b0 ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hn : n < 2 ^ b0 := lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hp' : p < 2 ^ b0 := lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) (by omega))
    unfold σE
    split_ifs
    · omega
    · omega
    · have e : 2 ^ b = 2 ^ b0 * 256 := by rw [pow_add]; norm_num
      have : n < 2 ^ b0 := hn
      omega
    · rw [List.getD_eq_getElem?_getD]
      cases h : (prmVN n p)[(j - 7) / 2]? with
      | none => simp
      | some v => simpa using (hvals v (List.mem_of_getElem? h)).le.trans hb0
  -- the run bounds
  have hNlt : N n p i < 2 ^ B := by
    have h1 := hNp n p i hi
    have h2 := mul_pow_lt' CN jN X
    have h3 : CN + X * jN ≤ B := by
      have h4 : CN ≤ CN * X := Nat.le_mul_of_pos_right _ hX1
      have h5 : X * jN = jN * X := Nat.mul_comm _ _
      have h6 : (CN + jN) * X = CN * X + jN * X := by ring
      have h7 : (CN + jN) * X ≤ Cb * X := Nat.mul_le_mul_right _ (by omega)
      omega
    exact lt_of_le_of_lt h1 (lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by norm_num) h3))
  have hrun : ∀ r ∈ R, 0 < r.2.ev (σE n p i) → r.1.ev (σE n p i) + r.2.ev (σE n p i) ≤ N n p i := by
    intro r hr hpos
    have hN' : ∀ x ∈ runsN (R.map fun r => (r.1.ev (σE n p i), r.2.ev (σE n p i))), x < N n p i := by
      rw [← hv n p i hi]; exact hN n p i hi
    exact runsN_bound hN' (r.1.ev (σE n p i), r.2.ev (σE n p i)) (List.mem_map.2 ⟨r, hr, rfl⟩) hpos
  have hlen : ∀ r ∈ R, r.2.ev (σE n p i) ≤ N n p i := by
    intro r hr
    rcases Nat.eq_zero_or_pos (r.2.ev (σE n p i)) with h | h
    · rw [h]; exact Nat.zero_le _
    · have := hrun r hr h; omega
  -- the trace bound
  have htr : ∀ r ∈ R, ∀ x ∈ r.1.tr (σE n p i) ++ r.2.tr (σE n p i), x < 2 ^ B := by
    intro r hr x hx
    have hl := hleaf r hr
    have hlt := hlit r hr
    have hS := sz_le_sizeR hr
    have h255 : 255 ≤ 2 ^ b := by
      calc 255 ≤ 2 ^ 8 := by norm_num
        _ ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hxle : x ≤ (2 ^ b) ^ S := by
      rcases List.mem_append.1 hx with hx | hx
      · exact (tr_le _ hM2 r.1 (fun j hj => hσ j (hl j (by simp [hj]))) (hlt.1.trans h255) x hx).trans
          (Nat.pow_le_pow_right (by omega) (by omega))
      · exact (tr_le _ hM2 r.2 (fun j hj => hσ j (hl j (by simp [hj]))) (hlt.2.trans h255) x hx).trans
          (Nat.pow_le_pow_right (by omega) (by omega))
    rw [← pow_mul] at hxle
    refine lt_of_le_of_lt hxle (Nat.pow_lt_pow_right (by norm_num) ?_)
    have : b * S + 1 ≤ ((C0 + j0 + 10) * (S + 1) + 1) * X := by
      have e1 : b * S = (C0 + j0 + 2) * X * S + 8 * S := by ring
      nlinarith
    have : ((C0 + j0 + 10) * (S + 1) + 1) * X ≤ B := Nat.mul_le_mul_right _ (by omega)
    omega
  -- the body
  have hbody : ∀ a : ℕ, IsTwin (loadP 5 6 0 28 (runsE 62 R)) 6
      (fun ys m => ys = env0 n p i a ∧ HeapAt m a (prmV n p)) (fun _ _ => encL (tab n p i))
      (fun _ => 3 * 28 + runsW (σE n p i) R) (fun _ => B) := by
    intro a
    have hr := runsE_twin (env0 n p i a ++ loadEnv a (prmV n p) 0 28) (σE n p i) B R
      (fun r hr j hj => env1_leaf n p i a j (hleaf r hr j hj)) htr
      (fun r hr hpos => (hrun r hr hpos).trans hNlt.le)
    rw [env1_length] at hr
    have hr' : IsTwin (runsE 62 R) ((env0 n p i a).length + 2 * 28)
        (fun ys m => ys = env0 n p i a ++ loadEnv a (prmV n p) 0 28 ∧ HeapAt m a (prmV n p))
        (fun _ _ => encL (tab n p i)) (fun _ => runsW (σE n p i) R) (fun _ => B) :=
      hr.mono (fun _ _ _ h => h.1) (fun _ _ _ _ => by rw [hv n p i hi]) (fun _ => le_rfl) (fun _ => le_rfl)
    exact loadP_twin 5 a (prmV n p) 28 0 (env0 n p i a) (by simp [env0]) (by simp [env0])
      (by simp [prmV_length]) hr'
  -- the copy
  have hrw := runsW_le (σE n p i) R (N n p i) hlen
  have hN1 := hNp n p i hi
  refine (IsTwin.mat hcall (IsTwin.exists' hbody) ?_ (fun _ => Wt) (fun _ => B) ?_ ?_).mono
    (fun _ _ _ h => h) (fun _ _ _ _ => rfl) (fun _ => ?_) (fun _ => ?_)
  · intro xs m _ hp
    refine ⟨((Tp.call 2 3 [.var 0, .var 1]).run xs m).heap.length, ?_, heapAt_self' _ _ _⟩
    rw [hp]
    simp [env0, matEnv, prmV_length]
  · intro xs m _ _
    show C0 * X ^ j0 + 7 * (prmV n p).length + (3 * 28 + runsW (σE n p i) R) + 10 ≤ Wt
    rw [prmV_length]
    have p0 : X ^ j0 ≤ X ^ (j0 + jN) := Nat.pow_le_pow_right hX1 (by omega)
    have p1 : X ^ jN ≤ X ^ (j0 + jN) := Nat.pow_le_pow_right hX1 (by omega)
    have p2 : 1 ≤ X ^ (j0 + jN) := Nat.one_le_pow _ _ hX1
    have q0 : C0 * X ^ j0 ≤ C0 * X ^ (j0 + jN) := Nat.mul_le_mul_left _ p0
    have q1 : R.length * N n p i ≤ R.length * CN * X ^ (j0 + jN) := by
      calc R.length * N n p i ≤ R.length * (CN * X ^ jN) := Nat.mul_le_mul_left _ hN1
        _ ≤ R.length * (CN * X ^ (j0 + jN)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ p1)
        _ = R.length * CN * X ^ (j0 + jN) := by ring
    have q2 : (300 + S + 2 * R.length) * 1 ≤ (300 + S + 2 * R.length) * X ^ (j0 + jN) :=
      Nat.mul_le_mul_left _ p2
    have e : Wt = 8 * (C0 * X ^ (j0 + jN)) + (300 + S + 2 * R.length) * X ^ (j0 + jN) +
        5 * (R.length * CN * X ^ (j0 + jN)) := by rw [hWt, hCw]; ring
    omega
  · intro xs m _ _
    exact ⟨Nat.mul_le_mul_right _ (by omega), le_rfl⟩
  · show Wt ≤ (Cw + Cb) * X ^ (j0 + jN)
    exact Nat.mul_le_mul_right _ (by omega)
  · show B ≤ (Cw + Cb) * X
    exact Nat.mul_le_mul_right _ (by omega)

end TW11

end LP

end IBC

end LinearQuerySynthesis


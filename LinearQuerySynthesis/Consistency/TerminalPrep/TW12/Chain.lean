import LinearQuerySynthesis.Consistency.TerminalPrep.TW12.VT
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000
set_option linter.unusedSectionVars false

/-!
`tabP Tp ps` (with `Tp` TwinNum's `prmV` program): copy `prmV` to the heap, read
`K₁, D, qQ, Kh, rCh, |TWrX|, |PrepA|`, write the table `vT` (`VT`) and copy it to the heap,
then write the runs `[vT[i], vT[i] + vT[j])` of the index pairs `ps` (`runsB`).

* `read_K`: one heap cell at an offset of a bound address (fixed parameters);
* `vT_le`: every entry of `vT` is at most `2^27 (KE + 1)^2` (`bLets` bounds; `2^Kh ≤ 2 qQ + 2`);
* **`runs_npTwin`**: for every literal `ps` into `vT`, the runs are an `NPTwin` (work
  `C (n + p + 1)^j`, width `C (n + p + 1)`), from TwinNum's `prmV_twin` (proved in `IfaceP`) and the
  explicit `KE_le`.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

namespace TW12

open IBC IBC.LP IBC.LP.TW12K Elem Elem.GenQ PrepGW

/-! ### Reading a cell at an offset -/

theorem read_K {body : LProg} {k : ℕ} {xs₀ : List ℤ} (hk : xs₀.length = k) {Q : Mem → Prop} {u : List ℤ}
    {Wb B : ℕ} {ia h : ℕ} (hia : ia < k) (hh : xs₀.getD ia 0 = (h : ℤ)) {v : List ℤ}
    (hQv : ∀ m, Q m → HeapAt m h v) {i : ℕ} (hi : i < v.length)
    (hbody : IsTwin body (k + 2) (fun ys m => ys = xs₀ ++ [((h + i : ℕ) : ℤ), v.getD i 0] ∧ Q m)
      (fun _ _ => u) (fun _ => Wb) (fun _ => B)) :
    IsTwin (.bind .add (.var ia) (.lit (i : ℤ)) (.hget (.var k) body)) k (fun xs m => xs = xs₀ ∧ Q m)
      (fun _ _ => u) (fun _ => 1 + (2 + Wb)) (fun _ => B) := by
  have hx : Op.app .add ((Atom.var ia).ev xs₀) ((Atom.lit (i : ℤ)).ev xs₀) = ((h + i : ℕ) : ℤ) := by
    simp only [Op.app, Atom.ev, hh]; push_cast; ring
  refine bind_K hk .add (show (Atom.var ia).WS k from hia) (show (Atom.lit (i : ℤ)).WS k from trivial) hx
    (fun Z m _ hq hM => ?_) ?_
  · rw [Int.natAbs_natCast]
    have := (heapAt_get (hQv m hq) hi).1
    have := hM.2.2.2
    omega
  · refine hget_K (by simp [hk]) (show (Atom.var k).WS (k + 1) by simp [Atom.WS]) (A := h + i)
      (by simp only [Atom.ev]; rw [getD_snoc_len hk.symm]; omega) (x := v.getD i 0)
      (fun m hq => heapAt_get (hQv m hq) hi) ?_
    have e : xs₀ ++ [((h + i : ℕ) : ℤ)] ++ [v.getD i 0] = xs₀ ++ [((h + i : ℕ) : ℤ), v.getD i 0] := by simp
    rw [e]
    exact hbody

/-! ### The program -/

/-- The table program `vT` over the seven base values. -/
def vtP : LProg := letsOutP Ltr 78

/-- **The run program**: `prmV` to the heap, seven reads, `vT` to the heap, the runs. -/
def tabP (Tp : LProg) (ps : List (ℕ × ℕ)) : LProg :=
  matP 2 (shiftP Tp 2 1) <|
  .bind .add (.var 4) (.lit 2) <| .hget (.var 5) <|
  .bind .add (.var 4) (.lit 3) <| .hget (.var 7) <|
  .bind .add (.var 4) (.lit 4) <| .hget (.var 9) <|
  .bind .add (.var 4) (.lit 5) <| .hget (.var 11) <|
  .bind .add (.var 4) (.lit 6) <| .hget (.var 13) <|
  .bind .add (.var 4) (.lit 12) <| .hget (.var 15) <|
  .bind .add (.var 4) (.lit 22) <| .hget (.var 17) <|
  matP 19 (shiftP (vtP.call 7 19 [.var 6, .var 8, .var 10, .var 12, .var 14, .var 16, .var 18]) 19 1) <|
  runsB 22 21 ps

/-! ### Values of `prmV` -/

theorem prmV_length (n p : ℕ) : (prmV n p).length = 28 := rfl

theorem prmV_vals (n p : ℕ) :
    [(prmV n p).getD 2 0, (prmV n p).getD 3 0, (prmV n p).getD 4 0, (prmV n p).getD 5 0,
      (prmV n p).getD 6 0, (prmV n p).getD 12 0, (prmV n p).getD 22 0] =
      (V0 n p).map (fun x : ℕ => (x : ℤ)) := rfl

theorem Ltr_ok : Ltr.all stpOK = true := by decide

theorem Ltr_ws : TN.LetsWS 7 Ltr := by simp [Ltr, TN.LetsWS, Atom.WS]

theorem Ltr_length : Ltr.length = 71 := rfl

/-! ### The chain -/

/-- **The run program's twin**, at fixed `n p`, for any width `B` that holds `prmV` and twice every
entry of `vT`. -/
theorem tab_chain {Tp : LProg} {Wp Bp : ℕ} (n p : ℕ)
    (hp : IsTwin Tp 2 (fun xs _ => xs = [(n : ℤ), (p : ℤ)]) (fun _ _ => prmV n p) (fun _ => Wp) (fun _ => Bp))
    (B : ℕ) (hBp : Bp ≤ B) (hvB : ∀ x ∈ vT n p, 2 * x < 2 ^ B)
    (ps : List (ℕ × ℕ)) (hps : ∀ ij ∈ ps, ij.1 < 78 ∧ ij.2 < 78) :
    IsTwin (tabP Tp ps) 2 (fun xs _ => xs = [(n : ℤ), (p : ℤ)] ∧ True) (fun _ _ => encL (runsOf (vT n p) ps))
      (fun _ => 8 * Wp + (1 + (2 + (1 + (2 + (1 + (2 + (1 + (2 + (1 + (2 + (1 + (2 + (1 + (2 +
        (8 * (Ltr.length + 2 * (7 + Ltr.length)) + runsW (vT n p) ps + 10))))))))))))))) + 10)
      (fun _ => B) := by
  have hR : IsTwin Tp 2 (fun xs m => xs = [(n : ℤ), (p : ℤ)] ∧ True) (fun _ _ => prmV n p) (fun _ => Wp)
      (fun _ => B) :=
    hp.mono (fun _ _ _ h => h.1) (fun _ _ _ _ => rfl) (fun _ => le_rfl) (fun _ => hBp)
  have hvT : ∀ x ∈ nLets Ltr (V0 n p), x < 2 ^ B := fun x hx => by
    have := hvB x hx; omega
  have hQ := (lets_out_twin Ltr (V0 n p) (k := 7) rfl Ltr_ok Ltr_ws B hvT).mono
    (pre' := fun xs _ => xs = (V0 n p).map (fun x : ℕ => (x : ℤ)) ∧ True) (fun _ _ _ h => h.1)
    (fun _ _ _ _ => rfl) (fun _ => le_rfl) (fun _ => le_rfl)
  have hl : (vT n p).length = 78 := vT_length n p
  have hws19 : ∀ a ∈ ([.var 6, .var 8, .var 10, .var 12, .var 14, .var 16, .var 18] : List Atom),
      a.WS 19 := by
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Atom.WS]
  have hlit19 : ∀ Z, B ≤ Z → ∀ a ∈ ([.var 6, .var 8, .var 10, .var 12, .var 14, .var 16, .var 18] : List Atom),
      a.Lit Z := by
    intro Z _ a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> trivial
  unfold tabP
  refine mat_K (xs₀ := [(n : ℤ), (p : ℤ)]) (k := 2) rfl (stableH_const True) hR fun h => ?_
  have hQ1 : StableH fun m => True ∧ HeapAt m h (prmV n p) :=
    stableH_and (stableH_const True) (stableH_heapAt h _)
  have hP : ∀ m, (True ∧ HeapAt m h (prmV n p)) → HeapAt m h (prmV n p) := fun _ hm => hm.2
  refine read_K (by simp) (by norm_num) (by simp) hP (by rw [prmV_length]; norm_num) ?_
  refine read_K (by simp) (by norm_num) (by simp) hP (by rw [prmV_length]; norm_num) ?_
  refine read_K (by simp) (by norm_num) (by simp) hP (by rw [prmV_length]; norm_num) ?_
  refine read_K (by simp) (by norm_num) (by simp) hP (by rw [prmV_length]; norm_num) ?_
  refine read_K (by simp) (by norm_num) (by simp) hP (by rw [prmV_length]; norm_num) ?_
  refine read_K (by simp) (by norm_num) (by simp) hP (by rw [prmV_length]; norm_num) ?_
  refine read_K (by simp) (by norm_num) (by simp) hP (by rw [prmV_length]; norm_num) ?_
  refine mat_K (by simp only [List.length_append, List.length_cons, List.length_nil]) hQ1
    (v := encL (vT n p))
    (leaf_call hQ rfl hws19 (by
      simp only [argVals, List.map_cons, List.map_nil, Atom.ev, List.cons_append,
        List.nil_append, List.getD_cons_succ, List.getD_cons_zero]
      exact prmV_vals n p) (fun _ _ => trivial) B le_rfl hlit19) fun h' => ?_
  exact runsB_twin (by simp only [List.length_append, List.length_cons, List.length_nil]) (by norm_num)
    (by simp only [List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero]) (stableH_and hQ1 (stableH_heapAt h' _))
    (fun _ hm => hm.2) hvB ps (fun ij hij => by rw [hl]; exact hps ij hij)

/-! ### Bounds -/

theorem qQ_ge (n p : ℕ) : 3 ≤ Prm.qQ n p := by unfold Prm.qQ; omega

theorem two_pow_Kh_le (n p : ℕ) : 2 ^ Prm.Kh n p ≤ 2 * Prm.qQ n p + 2 := by
  have h3 := qQ_ge n p
  unfold Prm.Kh
  have h1 : 1 < Prm.qQ n p + 1 := by omega
  have hpos := Nat.clog_pos (b := 2) (by norm_num) h1
  have h := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) h1
  have e : 2 ^ Nat.clog 2 (Prm.qQ n p + 1) = 2 * 2 ^ (Nat.clog 2 (Prm.qQ n p + 1)).pred := by
    rw [← pow_succ', Nat.pred_eq_sub_one, Nat.sub_add_cancel hpos]
  omega

/-- The base values are at most `1236 (KE + 1)`. -/
theorem V0_le (n p : ℕ) : ∀ i, (V0 n p).getD i 0 ≤ 1236 * (KE n p + 1) := by
  have hK := two_pow_Kh_le n p
  have cT : Enum.card (TWrX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)) =
      4 * Prm.K₁ n p + CoefW.KW (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) + Prm.qQ n p + rCh n p + 5 := by
    simp only [Enum.card_sum, Enum.card_fin]
    omega
  have cP : Enum.card (PrepA (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)) =
      1140 + 292 * rCh n p + 308 * Prm.qQ n p + 3 * Prm.Kh n p + 48 * 2 ^ Prm.Kh n p := by
    simp only [Enum.card_sum, Enum.card_fin, Enum.card_prod, Enum.card_unit]
    simp only [PrepGW.gPh, PrepGW.crWd, PrepGW.gCr, gNι, gNυ, LHh.lXG, sWd, sG]
    omega
  intro i
  simp only [KE, CoefW.KW, CoefW.KR, CoefR.KC, CoefR.KF, CoefR.SW] at cT ⊢
  rcases i with _ | _ | _ | _ | _ | _ | _ | i
  all_goals simp only [V0, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, cT, cP]
  all_goals omega

/-- The bounds of the base values. -/
def bs0 : List Bd := [(1236, 1, 0), (1236, 1, 0), (1236, 1, 0), (1236, 1, 0), (1236, 1, 0), (1236, 1, 0),
  (1236, 1, 0)]

theorem bs0_ok (n p : ℕ) : BdOK (KE n p + 1) 1 (V0 n p) bs0 := by
  refine ⟨rfl, fun i => ?_⟩
  have := V0_le n p i
  rcases i with _ | _ | _ | _ | _ | _ | _ | i
  all_goals simp only [bs0, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, bev]
  all_goals simp only [pow_one, pow_zero, mul_one] at this ⊢
  all_goals first | exact this | exact Nat.zero_le _

theorem bLets_bound : ∀ b ∈ bLets Ltr bs0, b.1 ≤ 2 ^ 27 ∧ b.2.1 ≤ 2 ∧ b.2.2 ≤ 0 := by decide

/-- **Every entry of `vT` is at most `2^27 (KE + 1)^2`.** -/
theorem vT_le (n p : ℕ) : ∀ x ∈ vT n p, x ≤ 2 ^ 27 * (KE n p + 1) ^ 2 := by
  intro x hx
  have h := bdOK_le (s := KE n p + 1) (t := 1) (by omega) le_rfl
    (bLets_ok (by omega) le_rfl Ltr (V0 n p) bs0 (bs0_ok n p)) bLets_bound x hx
  simpa using h

/-! ### Polynomial bounds -/

theorem clog2_le' (x : ℕ) : Nat.clog 2 x ≤ x := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le

/-- **The lookup width is linear**: `KE n p ≤ 2^20 (n + p + 1)` (explicit; replaces `KE_poly_pf` in `UniformQGen/TwinNum/IfaceP2.lean:23`). -/
theorem KE_le (n p : ℕ) : KE n p ≤ 2 ^ 20 * (n + p + 1) := by
  have hJ := Prm.J_le n
  have hcJ : Prm.cJ n ≤ Prm.J n + 1 := clog2_le' _
  have hL : Prm.L n p ≤ p + 10 + Prm.cJ n := by
    show (p + 10 + Prm.cJ n) / 2 ≤ _
    omega
  have hK : Prm.K₁ n p ≤ n + Prm.L n p + 2 := by
    show Nat.clog 2 (2 * (Prm.L n p + 1) * 2 ^ n + Prm.L n p) ≤ _
    apply Nat.clog_le_of_le_pow
    set L := Prm.L n p
    have h1 : L + 1 ≤ 2 ^ L := Nat.lt_two_pow_self
    have h2 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have h3 : (L + 1) * 2 ^ n ≤ 2 ^ L * 2 ^ n := Nat.mul_le_mul_right _ h1
    have h4 : 2 ^ L ≤ 2 ^ L * 2 ^ n := Nat.le_mul_of_pos_right _ h2
    have e : 2 ^ (n + L + 2) = 4 * (2 ^ L * 2 ^ n) := by rw [pow_add, pow_add]; ring
    have e2 : 2 * (L + 1) * 2 ^ n = 2 * ((L + 1) * 2 ^ n) := by ring
    omega
  have hDe : Prm.D n p = 85 + (p + 9 + Prm.cJ n) := rfl
  have hqe : Prm.qQ n p = Prm.K₁ n p + 2 * Prm.D n p + 3 := rfl
  have hh : Prm.Kh n p ≤ Prm.qQ n p + 1 := clog2_le' _
  have hr : rCh n p ≤ p + 97 + 2 * (16384 * (n + p + 1)) := by
    show p + 97 + 2 * Nat.clog 2 (16384 * (n + p + 1)) ≤ _
    have := clog2_le' (16384 * (n + p + 1))
    omega
  show Prm.K₁ n p + CoefW.KW (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) ≤ _
  simp only [CoefW.KW, CoefW.KR, CoefR.KC, CoefR.KF, CoefR.SW]
  omega

theorem mul_pow_lt' (C j N : ℕ) (hN : 1 ≤ N) : C * N ^ j < 2 ^ (C + N * j) := by
  have h1 : C < 2 ^ C := Nat.lt_two_pow_self
  have h2 : N ^ j ≤ (2 ^ N) ^ j := Nat.pow_le_pow_left (Nat.lt_two_pow_self).le j
  have h3 : 1 ≤ N ^ j := Nat.one_le_pow _ _ hN
  rw [pow_add, pow_mul]
  calc C * N ^ j < 2 ^ C * N ^ j := Nat.mul_lt_mul_of_pos_right h1 h3
    _ ≤ 2 ^ C * (2 ^ N) ^ j := Nat.mul_le_mul_left _ h2

theorem pow_le_pow_N {N a b : ℕ} (hN : 1 ≤ N) (h : a ≤ b) : N ^ a ≤ N ^ b := Nat.pow_le_pow_right hN h

theorem runsW_le (V : List ℕ) (M : ℕ) :
    ∀ ps : List (ℕ × ℕ), (∀ ij ∈ ps, 5 * V.getD ij.2 0 + 9 ≤ M) → runsW V ps ≤ ps.length * M
  | [], _ => by simp [runsW]
  | ij :: ps, h => by
    have h1 := h ij (by simp)
    have h2 := runsW_le V M ps (fun x hx => h x (by simp [hx]))
    simp only [runsW, List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul] at h2 ⊢
    omega

/-- **The runs of `vT` for literal index pairs, as an `NPTwin`.** -/
theorem runs_npTwin (ps : List (ℕ × ℕ)) (hps : ∀ ij ∈ ps, ij.1 < 78 ∧ ij.2 < 78) :
    NPTwin fun n p => encL (runsOf (vT n p) ps) := by
  obtain ⟨Tp, Cp, jp, hp⟩ := prmV_twin
  obtain ⟨CE, jE, hE⟩ : ∃ C j : ℕ, ∀ n p : ℕ, KE n p ≤ C * (n + p + 1) ^ j :=
    ⟨2 ^ 20, 1, fun n p => by rw [pow_one]; exact KE_le n p⟩
  set Cv := 2 ^ 27 * (CE + 1) ^ 2 with hCv
  set C := 8 * Cp + 8 * 227 + 41 + ps.length * (5 * Cv + 9) + Cp + 2 * Cv + 2 * jE with hC
  refine ⟨tabP Tp ps, C, max jp (2 * jE), fun n p => ?_⟩
  have hN : 1 ≤ n + p + 1 := by omega
  -- the entries of `vT`
  have hV : ∀ x ∈ vT n p, x ≤ Cv * (n + p + 1) ^ (2 * jE) := by
    intro x hx
    have h1 := vT_le n p x hx
    have h2 : KE n p + 1 ≤ (CE + 1) * (n + p + 1) ^ jE := by
      have := hE n p
      have : 1 ≤ (n + p + 1) ^ jE := Nat.one_le_pow _ _ hN
      nlinarith
    calc x ≤ 2 ^ 27 * (KE n p + 1) ^ 2 := h1
      _ ≤ 2 ^ 27 * ((CE + 1) * (n + p + 1) ^ jE) ^ 2 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 2)
      _ = Cv * (n + p + 1) ^ (2 * jE) := by rw [hCv]; ring
  have hB : ∀ x ∈ vT n p, 2 * x < 2 ^ (C * (n + p + 1)) := by
    intro x hx
    have h1 := hV x hx
    have h2 := mul_pow_lt' (2 * Cv) (2 * jE) (n + p + 1) hN
    have h3 : 2 * Cv + (n + p + 1) * (2 * jE) ≤ C * (n + p + 1) := by
      have h4 : 2 * Cv + 2 * jE ≤ C := by rw [hC]; omega
      have h5 : (2 * Cv + 2 * jE) * (n + p + 1) ≤ C * (n + p + 1) := Nat.mul_le_mul_right _ h4
      have h6 : 2 * Cv ≤ 2 * Cv * (n + p + 1) := Nat.le_mul_of_pos_right _ hN
      nlinarith [h5, h6]
    calc 2 * x ≤ 2 * Cv * (n + p + 1) ^ (2 * jE) := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ h1
      _ < 2 ^ (2 * Cv + (n + p + 1) * (2 * jE)) := h2
      _ ≤ 2 ^ (C * (n + p + 1)) := Nat.pow_le_pow_right (by norm_num) h3
  have hBp : Cp * (n + p + 1) ≤ C * (n + p + 1) := Nat.mul_le_mul_right _ (by rw [hC]; omega)
  have hch := tab_chain n p (hp n p) (C * (n + p + 1)) hBp hB ps hps
  refine hch.mono (fun _ _ _ h => ⟨h, trivial⟩) (fun _ _ _ _ => rfl) (fun _ => ?_) (fun _ => le_rfl)
  -- the work
  have hJ : ∀ a, a ≤ max jp (2 * jE) → (n + p + 1) ^ a ≤ (n + p + 1) ^ max jp (2 * jE) :=
    fun a ha => pow_le_pow_N hN ha
  have hP1 : 1 ≤ (n + p + 1) ^ max jp (2 * jE) := Nat.one_le_pow _ _ hN
  have hW1 : Cp * (n + p + 1) ^ jp ≤ Cp * (n + p + 1) ^ max jp (2 * jE) :=
    Nat.mul_le_mul_left _ (hJ _ (le_max_left _ _))
  set X := (n + p + 1) ^ max jp (2 * jE) with hX
  have hW2 : runsW (vT n p) ps ≤ ps.length * ((5 * Cv + 9) * X) := by
    refine runsW_le _ _ ps fun ij hij => ?_
    have hj := (hps ij hij).2
    have h1 := hV _ (List.getElem_mem (l := vT n p) (by rw [vT_length]; exact hj))
    rw [← List.getD_eq_getElem _ 0 (by rw [vT_length]; exact hj)] at h1
    have h3 : Cv * (n + p + 1) ^ (2 * jE) ≤ Cv * X := Nat.mul_le_mul_left _ (hJ _ (le_max_right _ _))
    nlinarith [h1, h3, hP1]
  have e : C * X = 8 * (Cp * X) + 1857 * X + ps.length * ((5 * Cv + 9) * X) + Cp * X + 2 * Cv * X +
      2 * jE * X := by rw [hC]; ring
  rw [e, Ltr_length]
  omega

end TW12

end GenA2

end RS

end Refined

end LinearQuerySynthesis

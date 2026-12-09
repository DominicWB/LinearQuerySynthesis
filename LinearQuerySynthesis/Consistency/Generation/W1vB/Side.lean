import LinearQuerySynthesis.Consistency.PromiseAddrLeafW
import LinearQuerySynthesis.Consistency.PromiseA2WireMainT
import LinearQuerySynthesis.Consistency.Generation.Camp.W12f.FirstCost
import LinearQuerySynthesis.Consistency.Generation.W1vB.Prelim
import LinearQuerySynthesis.Consistency.Generation.Camp.W1k.F1bZSide

set_option autoImplicit false

/-!
* **`good_at`**: for every decomposition `firstSteps = l₁ ++ st:: l₂` (the steps as the machine runs them,
 phase environment cut), under the input promise and `|wordCirc| + 3 stH₁ < 2^Z`, the state-dependent side
 conditions of `F1bStmtT'` (`Good`) hold at the state `foldS l₁` leaves (adapted from
`pw_side`, `pw_rows`, `pw_hypB_le`, with the decomposition of `firstSteps` in place of `pwSteps`);
* `Phi_fin`: the counters of the final state exceed the initial ones by at most `|wordCirc| + stH₁`;
* `lt_tmpl`, `TabOK_cut1`: the template bound `Lt` from `EnvB` and `TabOK` preservation under `cut1` (all ten templates have `cdA ≤ (431, 3)`);
* `Wh_lt`: `W_h < Z` once `6 Tb ≤ Z` (from the package's `Wh_le`).
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W1v

open Exec Gen SLC Refined Refined.XC RandomSubcubic Refined.GenS Refined.Bin
open W1k


/-- The final compile state of the machine's steps is `fin1`. -/
theorem foldS_firstSteps (n p : ℕ) (Uin : UM n p) :
    (foldS (PrmB.Wh n p) (WireP.nIn n p (RS.rCh n p) * PrmB.Wh n p) (WireP.nIn n p (RS.rCh n p) * PrmB.Wh n p + 1)
      (firstSteps n p Uin) (initS (PrmB.Wh n p) (WireP.nIn n p (RS.rCh n p)))).2 = fin1 n p (RS.rCh n p) Uin := by
  rw [firstSteps_fold]; rfl

/-- The gates of the machine's steps are those of the word circuit after the two constants. -/
theorem foldS_firstSteps_gates (n p : ℕ) (Uin : UM n p) :
    WireM.wordCirc n p (RS.rCh n p) Uin = Gt.const 0 :: Gt.const 1 ::
      (foldS (PrmB.Wh n p) (WireP.nIn n p (RS.rCh n p) * PrmB.Wh n p) (WireP.nIn n p (RS.rCh n p) * PrmB.Wh n p + 1)
        (firstSteps n p Uin) (initS (PrmB.Wh n p) (WireP.nIn n p (RS.rCh n p)))).1 := by
  rw [firstSteps_fold, wordCirc_steps]; rfl

/-- The counter of a fold never decreases. -/
theorem foldS_k_le (W z0 z1 : ℕ) (l : List Step) (σ : CSt) : σ.1 ≤ (foldS W z0 z1 l σ).2.1 := by
  obtain ⟨k, R, vm, t, nv⟩ := σ
  rw [foldS_eq]; dsimp only; omega

theorem foldS_nv_le (W z0 z1 : ℕ) (l : List Step) (σ : CSt) :
    σ.2.2.2.2 ≤ (foldS W z0 z1 l σ).2.2.2.2.2 := by
  obtain ⟨k, R, vm, t, nv⟩ := σ
  rw [foldS_eq]; dsimp only; omega

/-- The final counters: gate counter `|wordCirc| + n_in W_h`, instruction counter `n_in + |xletsProg|`. -/
theorem fin1_counters (n p : ℕ) (Uin : UM n p) :
    (fin1 n p (RS.rCh n p) Uin).1 = (WireM.wordCirc n p (RS.rCh n p) Uin).length +
        WireP.nIn n p (RS.rCh n p) * PrmB.Wh n p ∧
      (fin1 n p (RS.rCh n p) Uin).2.2.2.2 = WireP.nIn n p (RS.rCh n p) +
        (xletsProg (WireP.nIn n p (RS.rCh n p)) (WireP.prog n p (RS.rCh n p) (AddrP.Mtop n p Uin))).length := by
  refine ⟨?_, (fin1_eq n p (RS.rCh n p) Uin).2.1⟩
  rw [← gates1_length]
  have : (WireM.gates1 n p (RS.rCh n p) Uin).length = (WireM.wordCirc n p (RS.rCh n p) Uin).length := by
    rw [gates1_tab, List.length_map]
  rw [this]

/-- The counters of the final state exceed the initial ones by at most `|wordCirc| + stH₁`. -/
theorem Phi_fin (n p : ℕ) (Uin : UM n p) :
    Phi (PrmB.Wh n p) (fin1 n p (RS.rCh n p) Uin) ≤
      Phi (PrmB.Wh n p) (initS (PrmB.Wh n p) (WireP.nIn n p (RS.rCh n p))) +
        ((WireM.wordCirc n p (RS.rCh n p) Uin).length + stH₁ n p Uin) := by
  obtain ⟨h1, h2⟩ := fin1_counters n p Uin
  simp only [Phi, initS, h1, h2, stH₁, stH]
  generalize (WireM.wordCirc n p (RS.rCh n p) Uin).length = w
  generalize (xletsProg (WireP.nIn n p (RS.rCh n p)) (WireP.prog n p (RS.rCh n p) (AddrP.Mtop n p Uin))).length = X
  generalize (WireP.prog n p (RS.rCh n p) (AddrP.Mtop n p Uin)).length = Y
  generalize WireP.nIn n p (RS.rCh n p) = a
  generalize PrmB.Wh n p = W
  nlinarith

/-- **The side conditions of every step of the first stage** at the state its prefix leaves. -/
theorem good_at {n p : ℕ} {Uin : UM n p} (hA : AddrP.AdmW n p Uin) {Z : ℕ}
    (hZ : (WireM.wordCirc n p (RS.rCh n p) Uin).length + 3 * stH₁ n p Uin < 2 ^ Z) {l₁ l₂ : List Step}
    {st : Step} (hl : firstSteps n p Uin = l₁ ++ st :: l₂) :
    Good (PrmB.Wh n p) (WireP.nIn n p (RS.rCh n p) * PrmB.Wh n p) (WireP.nIn n p (RS.rCh n p) * PrmB.Wh n p + 1) Z
      (foldS (PrmB.Wh n p) (WireP.nIn n p (RS.rCh n p) * PrmB.Wh n p)
        (WireP.nIn n p (RS.rCh n p) * PrmB.Wh n p + 1) l₁
        (initS (PrmB.Wh n p) (WireP.nIn n p (RS.rCh n p)))).2 st := by
  unfold Good
  have hwhole : runSteps (l₁ ++ st :: l₂) = WireP.prog n p (RS.rCh n p) (AddrP.Mtop n p Uin) := by
    rw [← hl, _root_.LinearQuerySynthesis.IBC.W12f.first_run]
  have hsplit : WireP.prog n p (RS.rCh n p) (AddrP.Mtop n p Uin) = runSteps l₁ ++ runSteps (st :: l₂) := by
    rw [← hwhole, runSteps_append]
  have hall := WireP.prog_ok'_w (r := RS.rCh n p) hA
  have hall' : XLetsOK (runSteps (l₁ ++ st :: l₂)) (WireP.nIn n p (RS.rCh n p)) := by rw [hwhole]; exact hall
  rw [hsplit] at hall
  have hok : XLetsOK (runSteps l₁) (WireP.nIn n p (RS.rCh n p)) := (XLetsOK_split hall).1
  -- the rows (`pw_rows`)
  have hrows : ∀ l < (foldS (PrmB.Wh n p) ((WireP.nIn n p (RS.rCh n p)) * (PrmB.Wh n p)) ((WireP.nIn n p (RS.rCh n p)) * (PrmB.Wh n p) + 1) l₁ (initS (PrmB.Wh n p) (WireP.nIn n p (RS.rCh n p)))).2.2.2.2.2,
      ∀ x ∈ (foldS (PrmB.Wh n p) ((WireP.nIn n p (RS.rCh n p)) * (PrmB.Wh n p)) ((WireP.nIn n p (RS.rCh n p)) * (PrmB.Wh n p) + 1) l₁ (initS (PrmB.Wh n p) (WireP.nIn n p (RS.rCh n p)))).2.2.1 l,
        x < (foldS (PrmB.Wh n p) ((WireP.nIn n p (RS.rCh n p)) * (PrmB.Wh n p)) ((WireP.nIn n p (RS.rCh n p)) * (PrmB.Wh n p) + 1) l₁ (initS (PrmB.Wh n p) (WireP.nIn n p (RS.rCh n p)))).2.1 := by
    obtain ⟨a⟩ : Nonempty (Fin (OW.width n p (RS.rCh n p)) → ZMod 2) := ⟨fun _ => 0⟩
    have hW1 : 1 ≤ (PrmB.Wh n p) := WireM.Wh_pos
    have hfix := WireP.G_fix_w (r := RS.rCh n p) a hA
    rw [hsplit] at hfix
    have hpa := WireP.prog_allIn_w (r := RS.rCh n p) a hA
    rw [hsplit] at hpa
    simp only [initS]
    rw [foldS_eq]
    exact rows_below_of_fix hW1 hok (fun u hu => by rw [WireP.G_inp a hu]; exact WireP.inp_range a u)
      (XIsFix_prefix hfix) (fun j hj => hpa _ (List.mem_append_left _ (List.getElem_mem hj)))
  -- the final state
  set σ := (foldS (PrmB.Wh n p) ((WireP.nIn n p (RS.rCh n p)) * (PrmB.Wh n p)) ((WireP.nIn n p (RS.rCh n p)) * (PrmB.Wh n p) + 1) l₁ (initS (PrmB.Wh n p) (WireP.nIn n p (RS.rCh n p)))).2 with hσ
  set c := stepC st.2.1 st.2.2 st.1 (PrmB.Wh n p) ((WireP.nIn n p (RS.rCh n p)) * (PrmB.Wh n p)) ((WireP.nIn n p (RS.rCh n p)) * (PrmB.Wh n p) + 1) (2 ^ (PrmB.Wh n p)) σ.1 σ.2.1 σ.2.2.1 σ.2.2.2.1 σ.2.2.2.2
    with hc
  have hσ' : (foldS (PrmB.Wh n p) ((WireP.nIn n p (RS.rCh n p)) * (PrmB.Wh n p)) ((WireP.nIn n p (RS.rCh n p)) * (PrmB.Wh n p) + 1) [st] σ).2.1 = σ.1 + c.val.1.1.length ∧
      (foldS (PrmB.Wh n p) ((WireP.nIn n p (RS.rCh n p)) * (PrmB.Wh n p)) ((WireP.nIn n p (RS.rCh n p)) * (PrmB.Wh n p) + 1) [st] σ).2.2.2.2.2 = σ.2.2.2.2 + c.val.2.1.length := by
    rw [foldS_one, hc, stepC_val]; exact ⟨rfl, rfl⟩
  have hfin : (foldS (PrmB.Wh n p) ((WireP.nIn n p (RS.rCh n p)) * (PrmB.Wh n p)) ((WireP.nIn n p (RS.rCh n p)) * (PrmB.Wh n p) + 1) l₂ (foldS (PrmB.Wh n p) ((WireP.nIn n p (RS.rCh n p)) * (PrmB.Wh n p)) ((WireP.nIn n p (RS.rCh n p)) * (PrmB.Wh n p) + 1) [st] σ).2).2 =
      fin1 n p (RS.rCh n p) Uin := by
    rw [← foldS_firstSteps, hl, foldS_append (PrmB.Wh n p) _ _ l₁ (st :: l₂), foldS_cons (PrmB.Wh n p) _ _ st l₂]
  have hk1 := foldS_k_le (PrmB.Wh n p) ((WireP.nIn n p (RS.rCh n p)) * (PrmB.Wh n p)) ((WireP.nIn n p (RS.rCh n p)) * (PrmB.Wh n p) + 1) l₂ (foldS (PrmB.Wh n p) ((WireP.nIn n p (RS.rCh n p)) * (PrmB.Wh n p)) ((WireP.nIn n p (RS.rCh n p)) * (PrmB.Wh n p) + 1) [st] σ).2
  have hn1 := foldS_nv_le (PrmB.Wh n p) ((WireP.nIn n p (RS.rCh n p)) * (PrmB.Wh n p)) ((WireP.nIn n p (RS.rCh n p)) * (PrmB.Wh n p) + 1) l₂ (foldS (PrmB.Wh n p) ((WireP.nIn n p (RS.rCh n p)) * (PrmB.Wh n p)) ((WireP.nIn n p (RS.rCh n p)) * (PrmB.Wh n p) + 1) [st] σ).2
  rw [hfin] at hk1 hn1
  obtain ⟨f1, f2⟩ := fin1_counters n p Uin
  rw [hσ'.1, f1] at hk1
  rw [hσ'.2, f2] at hn1
  -- the counters of σ
  have hσe : σ.1 = (WireP.nIn n p (RS.rCh n p)) * (PrmB.Wh n p) + 2 + (cmpX (PrmB.Wh n p) ((WireP.nIn n p (RS.rCh n p)) * (PrmB.Wh n p)) ((WireP.nIn n p (RS.rCh n p)) * (PrmB.Wh n p) + 1) (runSteps l₁) ((WireP.nIn n p (RS.rCh n p)) * (PrmB.Wh n p) + 2) (inWords (PrmB.Wh n p)) id (WireP.nIn n p (RS.rCh n p))
      (WireP.nIn n p (RS.rCh n p))).1.1.length ∧ σ.2.2.2.1 = (WireP.nIn n p (RS.rCh n p)) + (runSteps l₁).length := by
    rw [hσ]; simp only [initS]; rw [foldS_eq]; exact ⟨rfl, rfl⟩
  have hst := stH_ge (PrmB.Wh n p) (WireP.nIn n p (RS.rCh n p)) (WireP.prog n p (RS.rCh n p) (AddrP.Mtop n p Uin))
  have hlen : (runSteps l₁).length + (st.1.eval st.2.1 []).length ≤
      (WireP.prog n p (RS.rCh n p) (AddrP.Mtop n p Uin)).length := by
    rw [hsplit, runSteps_cons]
    simp only [Step.xs, List.length_append, List.length_map]
    omega
  have hstH : stH₁ n p Uin = ((WireP.nIn n p (RS.rCh n p)) + (xletsProg (WireP.nIn n p (RS.rCh n p)) (WireP.prog n p (RS.rCh n p) (AddrP.Mtop n p Uin))).length +
      (WireP.prog n p (RS.rCh n p) (AddrP.Mtop n p Uin)).length + 1) * ((PrmB.Wh n p) + 1) := rfl
  refine ⟨?_, ?_, ?_, by omega, by omega, hrows, ?_⟩
  · have := step_ok hall'
    rw [hσe.2]; exact this
  · rw [hσ]; simp only [initS]; rw [foldS_eq]
    exact vm_lt_of_prefix hok
  · rw [hσe.2]
    have : (WireP.nIn n p (RS.rCh n p)) + (WireP.prog n p (RS.rCh n p) (AddrP.Mtop n p Uin)).length ≤ stH₁ n p Uin := hst
    omega
  · -- the frame of the step
    have e1 : (WireP.nIn n p (RS.rCh n p)) * (PrmB.Wh n p) ≤ stH₁ n p Uin := by
      rw [hstH]; exact Nat.mul_le_mul (by omega) (by omega)
    have e2 : ((WireP.nIn n p (RS.rCh n p)) + (xletsProg (WireP.nIn n p (RS.rCh n p)) (WireP.prog n p (RS.rCh n p) (AddrP.Mtop n p Uin))).length + 2) * ((PrmB.Wh n p) + 1) ≤
        2 * stH₁ n p Uin := by
      rw [hstH, ← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
    have e3 : (σ.2.2.2.2 + c.val.2.1.length + 2) * ((PrmB.Wh n p) + 1) ≤
        ((WireP.nIn n p (RS.rCh n p)) + (xletsProg (WireP.nIn n p (RS.rCh n p)) (WireP.prog n p (RS.rCh n p) (AddrP.Mtop n p Uin))).length + 2) * ((PrmB.Wh n p) + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    omega

/-! ### Template bounds -/

/-- `Lt` of a template with `cdA ≤ (431, 3)` from the environment bound. -/
theorem lt_tmpl {E : Env} {M Z c d : ℕ} {q : RT.XP} (hM : 1 ≤ M) (hE : EnvB E M) (hcd : q.cdA [] = (c, d))
    (hc : c ≤ 431) (hd : d ≤ 3) (h : 431 * M ^ 3 < 2 ^ Z) : RT.XP.Lt E Z [] q :=
  RT.XP.lt_of_cdA hM hE q [] [] (BndCD.nil M) (by
    rw [hcd]
    show c * M ^ d < 2 ^ Z
    calc c * M ^ d ≤ 431 * M ^ 3 := Nat.mul_le_mul hc (Nat.pow_le_pow_right hM hd)
      _ < 2 ^ Z := h)


theorem TabOK_cut1 {E : Env} (h : E.TabOK) : (cut1 E).TabOK := h

/-- **`W_h < Z`** once `6 Tb ≤ Z` (`Wh_le`: `W_h ≤ 11182 (n + p + 1)`). -/
theorem Wh_lt {n p Z : ℕ} (h : 6 * Prm.Tb n p ≤ Z) : PrmB.Wh n p < Z := by
  have h1 := PrmB.Wh_le n p
  have h2 : Prm.Tb n p = 2000 * (n + p + 1) := rfl
  omega

/-- `431 Mg³ < 2^Z` once `6001 Tb ≤ Z`. -/
theorem Mg_lt {n p Z : ℕ} (h : 6001 * Prm.Tb n p ≤ Z) : 431 * PrmC.Mg n p ^ 3 < 2 ^ Z := by
  have hT := Prm.Tb_ge n p
  have e : PrmC.Mg n p ^ 3 = 2 ^ (6000 * Prm.Tb n p) := by
    rw [PrmC.Mg, ← pow_mul]; ring_nf
  rw [e]
  calc 431 * 2 ^ (6000 * Prm.Tb n p) < 2 ^ 9 * 2 ^ (6000 * Prm.Tb n p) :=
        Nat.mul_lt_mul_of_pos_right (by norm_num) (by positivity)
    _ = 2 ^ (9 + 6000 * Prm.Tb n p) := by rw [pow_add]
    _ ≤ 2 ^ Z := Nat.pow_le_pow_right (by norm_num) (by omega)

/-- `2^Zg ≤ 2^Z` once `12001 Tb ≤ Z`. -/
theorem Zg_le {n p Z : ℕ} (h : 12001 * Prm.Tb n p ≤ Z) : 2 ^ PrmC.Zg n p ≤ 2 ^ Z := by
  have hT := Prm.Tb_ge n p
  exact Nat.pow_le_pow_right (by norm_num) (by unfold PrmC.Zg; omega)

/-- `431 (2^{c(n+p+1)})³ < 2^Z` once `(3c + 1) Tb ≤ Z`. -/
theorem envM_lt {n p Z c : ℕ} (h : (3 * c + 1) * Prm.Tb n p ≤ Z) : 431 * (2 ^ (c * (n + p + 1))) ^ 3 < 2 ^ Z := by
  have hT : Prm.Tb n p = 2000 * (n + p + 1) := rfl
  rw [← pow_mul]
  calc 431 * 2 ^ (c * (n + p + 1) * 3) < 2 ^ 9 * 2 ^ (c * (n + p + 1) * 3) :=
        Nat.mul_lt_mul_of_pos_right (by norm_num) (by positivity)
    _ = 2 ^ (9 + c * (n + p + 1) * 3) := by rw [pow_add]
    _ ≤ 2 ^ Z := Nat.pow_le_pow_right (by norm_num) (by rw [hT] at h; nlinarith)

end W1v

end IBC

end LinearQuerySynthesis

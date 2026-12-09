import LinearQuerySynthesis.Consistency.UniformQGen.TW21.HhChain
import LinearQuerySynthesis.Refined.ParamX

set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

/-! Supporting definitions and lemmas (`labels_getD`, `em_app`, `encC_app`, `hhNu`, `ptXor_eq`, `ptXor_off`, ...). -/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

open IBC IBC.LP Elem Elem.GenQ NumL SLC Refined.LX TwinRC TwinLX PrepGW

/-! ### Values -/

theorem labels_getD {α : Type} [Enum α] (f : α → ℕ) (x : α) :
    (encL ((Enum.labels α).map f)).getD (Enum.equiv x : ℕ) 0 = (f x : ℤ) := by
  simp [encL, Enum.labels, List.getD_eq_getElem?_getD]

theorem em_app {α β : Type*} (f : α → β) (a b : ECirc α) : ECirc.map f (a ++ b) = ECirc.map f a ++ ECirc.map f b :=
  List.map_append

theorem encC_app (a b : ECirc ℕ) : encC (a ++ b) = encC a ++ encC b := List.flatMap_append

section Val

variable (K₁ q Kh r β : ℕ) (WT : Type) [Fintype WT] [DecidableEq WT]
  (ν : XWg K₁ q Kh r β WT (PrepA K₁ q Kh r β) → ℕ)

/-- The numbering of the canonical wires of the mask exchange (the table `ptXor`). -/
noncomputable def hhNu : LocW 3 1 ((ppW K₁ q Kh r β).Kh + (ppW K₁ q Kh r β).q) (LHh.lXG (ppW K₁ q Kh r β)) → ℕ :=
  ν ∘ Sum.inl ∘ (Sum.elim (LHh.lpXIn (ppW K₁ q Kh r β) WT)
    (Sum.inr ∘ paX (Function.Embedding.refl (PrepA K₁ q Kh r β))) :
      LocW 3 1 ((ppW K₁ q Kh r β).Kh + (ppW K₁ q Kh r β).q) (LHh.lXG (ppW K₁ q Kh r β)) → _)

omit [Fintype WT] [DecidableEq WT] in
theorem ptXor_eq : ptXor K₁ q Kh r β WT ν = encL ((Enum.labels (LocW 3 1 ((ppW K₁ q Kh r β).Kh +
    (ppW K₁ q Kh r β).q) (LHh.lXG (ppW K₁ q Kh r β)))).map (hhNu K₁ q Kh r β WT ν)) := rfl

omit [Fintype WT] [DecidableEq WT] in
/-- **The offset wires' numbers** are the entries `Kh + j` of `ptXor`. -/
theorem ptXor_off (j : Fin q) :
    (ptXor K₁ q Kh r β WT ν).getD (Kh + j) 0 = ((ν (Sum.inl (pOffW WT (ppW K₁ q Kh r β) j)) : ℕ) : ℤ) := by
  have hj := j.2
  have h1 : ((Enum.equiv (Sum.inl ⟨Kh + j, show Kh + (j : ℕ) < (Kh + q) * 1 by omega⟩ : LocW 3 1 ((ppW K₁ q Kh r β).Kh +
      (ppW K₁ q Kh r β).q) (LHh.lXG (ppW K₁ q Kh r β))) : Fin _) : ℕ) = Kh + j := by
    simp [Enum.equiv]
  rw [← h1, ptXor_eq, labels_getD]
  congr 2
  simp only [hhNu, Function.comp_apply, Sum.elim_inl]
  congr 1
  simp only [LHh.lpXIn, Function.Embedding.coeFn_mk, Elem.pXIn, Elem.pXInF]
  split
  · next h => exact absurd h (by omega)
  · simp only [Nat.add_sub_cancel_left]
    rfl

/-- **`prtHh`, piece by piece.** -/
theorem prtHh_eq :
    prtHh K₁ q Kh r β WT ν =
      (List.range q).flatMap (fun j => hhWAv ((ptXor K₁ q Kh r β WT ν).getD (Kh + j) 0)) ++
        (encCz 0 (ECirc.map (hhNu K₁ q Kh r β WT ν) (lpermCan 3 1 ((ppW K₁ q Kh r β).Kh + (ppW K₁ q Kh r β).q)
          (LHh.lXG (ppW K₁ q Kh r β)) (hhDflt (ppW K₁ q Kh r β))
          (lxorProg Kh q) (lxorProg Kh q) (lxorO Kh q) (lxorO Kh q))) ++
        (List.range q).flatMap (fun j => hhWCv ((ptXor K₁ q Kh r β WT ν).getD (Kh + j) 0))) := by
  have hσ := ptXor_off K₁ q Kh r β WT ν
  rw [← hh_onWsA q (fun j => ν (Sum.inl (pOffW WT (ppW K₁ q Kh r β) j))) _ hσ,
    ← hh_onWsC q (fun j => ν (Sum.inl (pOffW WT (ppW K₁ q Kh r β) j))) _ hσ, tw3_encCz_zero]
  unfold prtHh CopyW.hhC0 CopyW.lpHhC0
  rw [TW10.lpXorC0_eq]
  simp only [em_app, encC_app, ecirc_map_map, List.append_assoc]
  rfl

end Val

/-! ### The parameters -/

theorem hh_pow_le (n p : ℕ) : 2 ^ Prm.Kh n p ≤ 2 * Prm.qQ n p + 2 := by
  have hq : 3 ≤ Prm.qQ n p := by unfold Prm.qQ; omega
  have h := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) (x := Prm.qQ n p + 1) (by omega)
  have hK : 1 ≤ Nat.clog 2 (Prm.qQ n p + 1) := Nat.clog_pos (by norm_num) (by omega)
  obtain ⟨k, hk⟩ : ∃ k, Nat.clog 2 (Prm.qQ n p + 1) = k + 1 := ⟨_, (Nat.sub_add_cancel hK).symm⟩
  simp only [hk, Nat.pred_eq_sub_one, Nat.add_sub_cancel] at h
  show 2 ^ Nat.clog 2 (Prm.qQ n p + 1) ≤ _
  rw [hk, pow_succ]
  omega

theorem hh_q_le (n p : ℕ) : Prm.qQ n p ≤ 2 ^ Prm.Kh n p := by
  have := Nat.le_pow_clog (b := 2) (by norm_num) (Prm.qQ n p + 1)
  unfold Prm.Kh
  omega

theorem hh_pw_getD {e t : ℕ} (ht : t ≤ e) :
    (encL ((List.range (e + 1)).map (2 ^ ·))).getD t 0 = ((2 ^ t : ℕ) : ℤ) := by
  simp [encL, List.getD_eq_getElem?_getD, show t < e + 1 by omega]

theorem hh_work_le {N Cp Cw Cx Cl jp jw jx jl j K q a Wch : ℕ} (hN : 1 ≤ N)
    (hj : jp + jw + jx + jl + 2 ≤ j) (hK : K + 1 + 1 ≤ 750 * N) (hKq : (K + 1) * (2 ^ K + 1) ≤ 2000000 * N ^ 2)
    (hq : q ≤ 748 * N) (ha : a ≤ 400000 * N)
    (hW : Wch ≤ 8 * (Cp * N ^ jp) + 8 * (Cw * (K + 1 + 1) ^ jw) + 8 * (Cx * N ^ jx) +
      2000 * ((K + 1) * (2 ^ K + 1)) + 1000 * q + Cl * a ^ jl + 2000) :
    Wch ≤ (8 * Cp + 8 * Cw * 750 ^ jw + 8 * Cx + Cl * 400000 ^ jl + 10000000000) * N ^ j := by
  have e1 : N ^ jp ≤ N ^ j := Nat.pow_le_pow_right hN (by omega)
  have e2 : N ^ jw ≤ N ^ j := Nat.pow_le_pow_right hN (by omega)
  have e3 : N ^ jx ≤ N ^ j := Nat.pow_le_pow_right hN (by omega)
  have e4 : N ^ jl ≤ N ^ j := Nat.pow_le_pow_right hN (by omega)
  have e5 : N ^ 2 ≤ N ^ j := Nat.pow_le_pow_right hN (by omega)
  have e6 : N ≤ N ^ j := by
    calc N = N ^ 1 := (pow_one N).symm
      _ ≤ N ^ j := Nat.pow_le_pow_right hN (by omega)
  have e7 : 1 ≤ N ^ j := Nat.one_le_pow _ _ hN
  have h1 : Cp * N ^ jp ≤ Cp * N ^ j := Nat.mul_le_mul_left _ e1
  have h2 : Cw * (K + 1 + 1) ^ jw ≤ Cw * 750 ^ jw * N ^ j := by
    calc Cw * (K + 1 + 1) ^ jw ≤ Cw * (750 * N) ^ jw := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hK _)
      _ = Cw * 750 ^ jw * N ^ jw := by rw [mul_pow, Nat.mul_assoc]
      _ ≤ Cw * 750 ^ jw * N ^ j := Nat.mul_le_mul_left _ e2
  have h3 : Cx * N ^ jx ≤ Cx * N ^ j := Nat.mul_le_mul_left _ e3
  have h4 : Cl * a ^ jl ≤ Cl * 400000 ^ jl * N ^ j := by
    calc Cl * a ^ jl ≤ Cl * (400000 * N) ^ jl := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ha _)
      _ = Cl * 400000 ^ jl * N ^ jl := by rw [mul_pow, Nat.mul_assoc]
      _ ≤ Cl * 400000 ^ jl * N ^ j := Nat.mul_le_mul_left _ e4
  have h5 : 2000 * ((K + 1) * (2 ^ K + 1)) ≤ 4000000000 * N ^ j := by
    have := Nat.mul_le_mul_left 2000 (le_trans hKq (Nat.mul_le_mul_left 2000000 e5))
    omega
  have e : (8 * Cp + 8 * Cw * 750 ^ jw + 8 * Cx + Cl * 400000 ^ jl + 10000000000) * N ^ j =
      8 * (Cp * N ^ j) + 8 * (Cw * 750 ^ jw * N ^ j) + 8 * (Cx * N ^ j) + Cl * 400000 ^ jl * N ^ j +
        10000000000 * N ^ j := by ring
  rw [e]
  omega

/-! ### The Householder component `prtHh` -/

/-- **Twin of the Householder component `prtHh`**, from the table twin of `ptXor` at any wire type and numbering. -/
theorem hh_part (WTf : ℕ → ℕ → Type) [∀ n p, Fintype (WTf n p)] [∀ n p, DecidableEq (WTf n p)]
    (νf : ∀ n p : ℕ, ℕ → XWg (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (WTf n p)
      (PrepA (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)) → ℕ)
    (htab : NPITwin fun n p i _ => ptXor (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)
      (WTf n p) (νf n p i)) :
    PartTwin (fun n p i => prtHh (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (WTf n p)
      (νf n p i)) := by
  obtain ⟨Tp, Cp, jp, hP⟩ := prmV_twin
  obtain ⟨Tw, Cw, jw, hW⟩ := pw2e_twin
  obtain ⟨Tx, Cx, jx, hX⟩ := htab
  obtain ⟨Tl, Cl, jl, hL⟩ := lpermCan_twin'
  refine ⟨hhP Tp Tw Tx Tl, 8 * Cp + 8 * Cw * 750 ^ jw + 8 * Cx + Cl * 400000 ^ jl + 10000000000 + Cp + Cw * 750 +
    Cx + Cl, jp + jw + jx + jl + 2, fun n p i => ?_⟩
  set C := 8 * Cp + 8 * Cw * 750 ^ jw + 8 * Cx + Cl * 400000 ^ jl + 10000000000 + Cp + Cw * 750 + Cx + Cl
    with hC
  have eK : (ppW (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)).Kh = Prm.Kh n p := rfl
  have eq : (ppW (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)).q = Prm.qQ n p := rfl
  have e2 : 2 ^ (ppW (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)).Kh = 2 ^ Prm.Kh n p := rfl
  have hN1 : 1 ≤ n + p + 1 := by omega
  have hKl := GateX.Kh_le n p
  have hql := GateX.qQ_le n p
  have hpw := hh_pow_le n p
  have hqK := hh_q_le n p
  have hB : ∀ X, X ≤ C → X * (n + p + 1) ≤ C * (n + p + 1) := fun X hX => Nat.mul_le_mul_right _ hX
  have hBig : 10000000000 * (n + p + 1) ≤ C * (n + p + 1) := hB _ (by omega)
  have hCl : Cl ≤ C * (n + p + 1) := le_trans (by omega) (Nat.le_mul_of_pos_right _ hN1)
  have hCw : Cw * (Prm.Kh n p + 1 + 1) ≤ C * (n + p + 1) := by
    have : Cw * (Prm.Kh n p + 1 + 1) ≤ Cw * 750 * (n + p + 1) := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (by omega)
    exact le_trans this (hB _ (by omega))
  obtain ⟨W, hWle, hT⟩ := hh_chainG (Tp := Tp) (Tw := Tw) (Tx := Tx) (Tl := Tl) (Cl := Cl) (jl := jl) n p i
    (i + 1 ≤ Prm.J n) (prmV n p) (encL ((List.range (Prm.Kh n p + 1 + 1)).map (2 ^ ·)))
    (ptXor (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (WTf n p) (νf n p i))
    (ppW (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3))
    (hhNu (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (WTf n p) (νf n p i))
    rfl rfl (by simp [prmV]) (fun s hs => hh_pw_getD hs) (by simp only [encL, List.length_map, List.length_range]; omega)
    (ptXor_eq _ _ _ _ _ _ _) hqK
    (mono_K (np_and (hP n p)) le_rfl (hB _ (by omega)))
    (mono_K (np_and (hW (Prm.Kh n p + 1))) le_rfl hCw)
    (hX 0 0 0 (Nat.zero_le _)).ws
    (fun hA => mono_K (np_and (hX n p i (by omega))) le_rfl (hB _ (by omega)))
    hL hCl (by omega)
  refine (mono_K hT ?_ le_rfl).mono (fun _ _ _ h => h) (fun _ _ _ _ => ?_) (fun _ => le_rfl)
    (fun _ => le_rfl)
  · refine le_trans (hh_work_le hN1 le_rfl (by omega) ?_ (by omega) ?_ hWle)
      (Nat.mul_le_mul_right _ (by omega))
    · have h1 : Prm.Kh n p + 1 ≤ 749 * (n + p + 1) := by omega
      have h2 : 2 ^ Prm.Kh n p + 1 ≤ 1500 * (n + p + 1) := by omega
      calc (Prm.Kh n p + 1) * (2 ^ Prm.Kh n p + 1) ≤ (749 * (n + p + 1)) * (1500 * (n + p + 1)) :=
            Nat.mul_le_mul h1 h2
        _ ≤ 2000000 * (n + p + 1) ^ 2 := by nlinarith
    · have hl := encLEs_lxorProg_len (Prm.Kh n p) (Prm.qQ n p)
      show (Prm.Kh n p + Prm.qQ n p) * (3 + 1) + 3 + (5 + 48 * 2 ^ Prm.Kh n p + 78 * Prm.qQ n p) +
        (encLEs (lxorProg (Prm.Kh n p) (Prm.qQ n p))).length +
        (encLEs (lxorProg (Prm.Kh n p) (Prm.qQ n p))).length + 0 + 1 ≤ 400000 * (n + p + 1)
      omega
  · exact (prtHh_eq _ _ _ _ _ _ _).symm

/--  **The Hadamards on the low offset bits, column and row**. -/
theorem prtHh_parts : partsOf prtHh :=
  ⟨hh_part (fun n p => MixW (Prm.K₁ n p) (Prm.K₁ n p)) νc TW11.ptXor_twin.1,
    hh_part (fun n p => Fin (Prm.K₁ n p)) νr TW11.ptXor_twin.2⟩

end GenA2

end RS

end Refined

end LinearQuerySynthesis


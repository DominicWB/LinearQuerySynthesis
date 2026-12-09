/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.GenCostR4

set_option autoImplicit false

/-!
# The cost of the assembly: generic facts and the length of the first stage

* `WSmall.mono`, `XSmall.mono`: smallness at a larger bound;
* `reads_lt_of_WF`, `headD_lt_of_Below`: the reads and outputs of a well-formed circuit;
* `XP.length_eval_le`, `PE.length_eval_le`: a template program has at most `nl (ob + 1)` entries, `nl` its number of
  leaves and `ob` its operation bound;
* `lvLen_le`, `chainLen_le`, `prog1_len_le`: the program of the first stage has at most `2²⁸ N³ T⁷` entries.
-/

namespace LinearQuerySynthesis

namespace Gen

theorem WSmall.mono {Z Z' : ℕ} (hZ : Z ≤ Z') : ∀ {e : SLC.WExp}, WSmall Z e → WSmall Z' e
  | .var _, _ => trivial
  | .cst _, h => lt_of_lt_of_le h (Nat.pow_le_pow_right (by norm_num) hZ)
  | .add _ _, h => ⟨WSmall.mono hZ h.1, WSmall.mono hZ h.2⟩
  | .sub _ _, h => ⟨WSmall.mono hZ h.1, WSmall.mono hZ h.2⟩
  | .mul _ _, h => ⟨WSmall.mono hZ h.1, WSmall.mono hZ h.2⟩
  | .sar _ _, h => ⟨WSmall.mono hZ h.1, lt_of_lt_of_le h.2 (Nat.pow_le_pow_right (by norm_num) hZ)⟩

namespace PE

/-- The number of leaves of a template program. -/
def nl : PE → ℕ
  | nil => 0
  | one _ => 1
  | app p q => p.nl + q.nl
  | ofFn _ _ => 1
  | letN _ q => q.nl

/-- **A template program has at most `nl (ob + 1)` entries.** -/
theorem length_eval_le {E : Env} (hT : E.TabOK) : ∀ (q : PE) {ctx bctx : List ℕ}, Bnd ctx bctx →
    (q.eval E ctx).length ≤ q.nl * (q.ob E bctx + 1)
  | nil, _, _, _ => by simp [eval]
  | one t, _, _, _ => by simp [eval, nl]
  | app p q, ctx, bctx, h => by
    have h1 := length_eval_le hT p h
    have h2 := length_eval_le hT q h
    simp only [eval, List.length_append, nl, ob]
    calc (p.eval E ctx).length + (q.eval E ctx).length ≤ p.nl * (p.ob E bctx + 1) + q.nl * (q.ob E bctx + 1) :=
          Nat.add_le_add h1 h2
      _ ≤ p.nl * (p.ob E bctx + q.ob E bctx + 1) + q.nl * (p.ob E bctx + q.ob E bctx + 1) :=
          Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul_left _ (by omega))
      _ = (p.nl + q.nl) * (p.ob E bctx + q.ob E bctx + 1) := by ring
  | ofFn m t, ctx, bctx, h => by
    have hm := NE.eval_le_vb hT h m
    simp only [eval, List.length_map, List.length_range, nl, ob, one_mul]
    have : m.vb E bctx ≤ m.vb E bctx * (t.ob E (bctx ++ [m.vb E bctx]) + 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  | letN a q, ctx, bctx, h => by
    have ha := NE.eval_le_vb hT h a
    have h1 := length_eval_le hT q (h.snoc ha)
    simp only [eval, nl, ob]
    exact h1.trans (Nat.mul_le_mul_left _ (by omega))

end PE

end Gen

namespace Refined

open Gen

theorem XSmall.mono {Z Z' : ℕ} (hZ : Z ≤ Z') : ∀ {x : XC.XE}, XSmall Z x → XSmall Z' x
  | .e _, h => Gen.WSmall.mono hZ h
  | .div _ _, _ => trivial
  | .sqrt _, _ => trivial

namespace RT

namespace XP

/-- The number of leaves of a template program. -/
def nl : XP → ℕ
  | nil => 0
  | one _ => 1
  | app p q => p.nl + q.nl
  | ofFn _ _ => 1
  | loop _ q => q.nl
  | letN _ q => q.nl

/-- **A template program has at most `nl (ob + 1)` entries.** -/
theorem length_eval_le {E : Env} (hT : E.TabOK) : ∀ (q : XP) {ctx bctx : List ℕ}, Bnd ctx bctx →
    (q.eval E ctx).length ≤ q.nl * (q.ob E bctx + 1)
  | nil, _, _, _ => by simp [eval]
  | one t, _, _, _ => by simp [eval, nl]
  | app p q, ctx, bctx, h => by
    have h1 := length_eval_le hT p h
    have h2 := length_eval_le hT q h
    simp only [eval, List.length_append, nl, ob]
    calc (p.eval E ctx).length + (q.eval E ctx).length ≤ p.nl * (p.ob E bctx + 1) + q.nl * (q.ob E bctx + 1) :=
          Nat.add_le_add h1 h2
      _ ≤ p.nl * (p.ob E bctx + q.ob E bctx + 1) + q.nl * (p.ob E bctx + q.ob E bctx + 1) :=
          Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul_left _ (by omega))
      _ = (p.nl + q.nl) * (p.ob E bctx + q.ob E bctx + 1) := by ring
  | ofFn m t, ctx, bctx, h => by
    have hm := NE.eval_le_vb hT h m
    simp only [eval, List.length_map, List.length_range, nl, ob, one_mul]
    have : m.vb E bctx ≤ m.vb E bctx * (t.ob E (bctx ++ [m.vb E bctx]) + 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  | loop m q, ctx, bctx, h => by
    have hm := NE.eval_le_vb hT h m
    have hb : ∀ u < m.eval E ctx, (q.eval E (ctx ++ [u])).length ≤
        q.nl * (q.ob E (bctx ++ [m.vb E bctx]) + 1) := fun u hu => length_eval_le hT q (h.snoc (by omega))
    simp only [eval, nl, ob]
    rw [List.length_flatten, List.map_map]
    have hs := List.sum_le_length_nsmul ((List.range (m.eval E ctx)).map (List.length ∘ fun u => q.eval E (ctx ++ [u])))
      (q.nl * (q.ob E (bctx ++ [m.vb E bctx]) + 1)) (by
        intro x hx
        obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hx
        exact hb u (List.mem_range.1 hu))
    rw [List.length_map, List.length_range, smul_eq_mul] at hs
    calc _ ≤ m.eval E ctx * (q.nl * (q.ob E (bctx ++ [m.vb E bctx]) + 1)) := hs
      _ ≤ m.vb E bctx * (q.nl * (q.ob E (bctx ++ [m.vb E bctx]) + 1)) := Nat.mul_le_mul_right _ hm
      _ = q.nl * (m.vb E bctx * (q.ob E (bctx ++ [m.vb E bctx]) + 1)) := by ring
      _ ≤ q.nl * (m.ob + m.vb E bctx * (q.ob E (bctx ++ [m.vb E bctx]) + 1) + 1) :=
          Nat.mul_le_mul_left _ (by omega)
  | letN a q, ctx, bctx, h => by
    have ha := NE.eval_le_vb hT h a
    have h1 := length_eval_le hT q (h.snoc ha)
    simp only [eval, nl, ob]
    exact h1.trans (Nat.mul_le_mul_left _ (by omega))

end XP

end RT

namespace GenX

open SLC

/-- **The reads of a well-formed circuit lie below its end.** -/
theorem reads_lt_of_WF {k : ℕ} {gs : List Gt} (h : WF k gs) :
    ∀ g ∈ gs, ∀ i, readsW i g → i < k + gs.length := by
  intro g hg i hi
  obtain ⟨j, hj, hgj⟩ := List.getElem_of_mem hg
  have hR := h j hj
  rw [hgj] at hR
  cases g with
  | const b => exact hi.elim
  | not a => simp only [readsW] at hi; simp only [Gt.Reads] at hR; omega
  | and a b => simp only [readsW] at hi; simp only [Gt.Reads] at hR; omega
  | xor a b => simp only [readsW] at hi; simp only [Gt.Reads] at hR; omega

theorem headD_lt_of_Below {k : ℕ} {ws : List ℕ} (h : Below k ws) (hk : 0 < k) : ws.headD 0 < k := by
  cases ws with
  | nil => exact hk
  | cons w ws => exact h w (List.mem_cons_self ..)

end GenX

end Refined

namespace Gen

namespace PrmC

open Exec SLC Prm AE Refined

variable (n p : ℕ)

/-! ### The length of the first stage -/

/-- **The entries of a level of the chain.** -/
theorem lvLen_le {i : ℕ} (hi : i < J n) : lvLen n p i ≤ 2 ^ 10 * ((2 ^ n) ^ 3 * Tb n p ^ 2) := by
  have hN := one_le_N n
  have hT := one_le_T n p
  have hL0 := L_le_T n p
  have h0 : lvLen n p i ≤ (SelC.oO (dimL n i) (s n (i + 1)) +
        2 * ((dimL n i + s n (i + 1)) * (dimL n i + s n (i + 1)))) +
      StageC.nIn0 (dimL n i) (s n (i + 1)) (1 + L n p * fieldDeg n) +
      (PhaseC.nPh (s n (i + 1)) (estar (L n p)) + ChildC.nI (dimL n i) (s n (i + 1)) +
        (ChildC.oF (dimL n i) (s n (i + 1)) + 2 * (dimL n i * dimL n i))) := by
    unfold lvLen
    exact Nat.add_le_add (Nat.add_le_add (Nat.sub_le _ _) le_rfl) (Nat.add_le_add le_rfl (Nat.sub_le _ _))
  have hk : PB (2 ^ n) (Tb n p) 1 1 0 (dimL n i) := pb_N (dimR_le_N n hi.le)
  have hs : PB (2 ^ n) (Tb n p) 1 1 0 (s n (i + 1)) := pb_N (s_le_N n _)
  have hK : PB (2 ^ n) (Tb n p) 1 0 1 (estar (L n p)) := pb_T (by have := estar_le (L n p); omega)
  have hLL : PB (2 ^ n) (Tb n p) 1 0 1 (L n p) := pb_T (by omega)
  have hm : PB (2 ^ n) (Tb n p) 1 0 1 (fieldDeg n) := pb_T (by have := m_le_T n p; omega)
  have c : ∀ k, PB (2 ^ n) (Tb n p) k 0 0 k := fun k => pb_const le_rfl
  have hx := pb_add hN hT hk hs
  have pnW : PB (2 ^ n) (Tb n p) _ _ _ (StageC.nW (dimL n i) (s n (i + 1))) := pb_mul (c 2) (pb_mul hx hx)
  have pR0 : PB (2 ^ n) (Tb n p) _ _ _ (SelC.oR0 (dimL n i) (s n (i + 1))) :=
    pb_add hN hT pnW (pb_mul (c 2) (pb_mul hx hs))
  have pS : PB (2 ^ n) (Tb n p) _ _ _ (SelC.oS (dimL n i) (s n (i + 1))) :=
    pb_add hN hT pR0 (pb_mul (c 2) (pb_mul hs hs))
  have pSS : PB (2 ^ n) (Tb n p) _ _ _ (SelC.SS (s n (i + 1))) :=
    pb_add hN hT (pb_add hN hT (pb_mul (c 4) hs) (c 6)) (pb_mul (c 8) (pb_mul hs hs))
  have pC : PB (2 ^ n) (Tb n p) _ _ _ (SelC.oC (dimL n i) (s n (i + 1))) := pb_add hN hT pS (pb_mul hx pSS)
  have pI : PB (2 ^ n) (Tb n p) _ _ _ (SelC.oI (dimL n i) (s n (i + 1))) := pb_add hN hT pC (pb_mul (c 5) hx)
  have pO : PB (2 ^ n) (Tb n p) _ _ _ (SelC.oO (dimL n i) (s n (i + 1))) := pb_add hN hT pI (pb_mul hx hx)
  have pIn0 : PB (2 ^ n) (Tb n p) _ _ _ (StageC.nIn0 (dimL n i) (s n (i + 1)) (1 + L n p * fieldDeg n)) :=
    pb_add hN hT pnW (pb_add hN hT (c 1) (pb_mul hLL hm))
  have pPh : PB (2 ^ n) (Tb n p) _ _ _ (PhaseC.nPh (s n (i + 1)) (estar (L n p))) :=
    pb_add hN hT (pb_add hN hT hs (pb_mul hs hK)) (pb_mul hs (pb_mul (c 2) (pb_add hN hT hK (c 1))))
  have pnI : PB (2 ^ n) (Tb n p) _ _ _ (ChildC.nI (dimL n i) (s n (i + 1))) :=
    pb_add hN hT (pb_mul (c 2) (pb_mul hx hx)) (pb_mul (c 2) (pb_mul hs hs))
  have pCc : PB (2 ^ n) (Tb n p) _ _ _ (ChildC.oC (dimL n i) (s n (i + 1))) :=
    pb_add hN hT pnI (pb_mul (c 2) (pb_mul hs hs))
  have pG : PB (2 ^ n) (Tb n p) _ _ _ (ChildC.oG (dimL n i) (s n (i + 1))) :=
    pb_add hN hT pCc (pb_mul (c 2) (pb_mul hs hk))
  have pChIn : PB (2 ^ n) (Tb n p) _ _ _ (CholC.nIn (s n (i + 1)) (dimL n i)) :=
    pb_add hN hT (pb_mul (c 2) (pb_mul hs hs)) (pb_mul (c 2) (pb_mul hs hk))
  have pEnt : PB (2 ^ n) (Tb n p) _ _ _ (CholC.nEnt (s n (i + 1)) (dimL n i)) :=
    pb_add hN hT (pb_mul hs (pb_add hN hT (c 2) (pb_mul (c 10) hs))) (pb_mul (c 20) (pb_mul hs hk))
  have pZ : PB (2 ^ n) (Tb n p) _ _ _ (ChildC.oZ (dimL n i) (s n (i + 1))) :=
    pb_add hN hT (pb_add hN hT pG pChIn) pEnt
  have pF : PB (2 ^ n) (Tb n p) _ _ _ (ChildC.oF (dimL n i) (s n (i + 1))) :=
    pb_add hN hT pZ (pb_mul (c 2) (pb_mul hk hs))
  exact h0.trans (pb_fin hN hT (pb_add hN hT (pb_add hN hT (pb_add hN hT pO (pb_mul (c 2) (pb_mul hx hx))) pIn0)
    (pb_add hN hT (pb_add hN hT pPh pnI) (pb_add hN hT pF (pb_mul (c 2) (pb_mul hk hk)))))
    (by norm_num) (by norm_num) (by norm_num))

/-- **The length of the chain.** -/
theorem chainLen_le : (AddrP.chainP n p).length ≤ 2 ^ 11 * ((2 ^ n) ^ 3 * Tb n p ^ 4) := by
  have hN := one_le_N n
  have hT := one_le_T n p
  have hJ := J_le_T n p
  have hL0 := L_le_T n p
  have c : ∀ k, PB (2 ^ n) (Tb n p) k 0 0 k := fun k => pb_const le_rfl
  have hLL : PB (2 ^ n) (Tb n p) 1 0 1 (L n p) := pb_T (by omega)
  have hm : PB (2 ^ n) (Tb n p) 1 0 1 (fieldDeg n) := pb_T (by have := m_le_T n p; omega)
  have hlv : ∀ l < J n, lvLen n p l + ChainC.inCh (L n p) (fieldDeg n) (d₀ n) (s n) l ≤
      2 ^ 11 * ((2 ^ n) ^ 3 * Tb n p ^ 3) := by
    intro l hlJ
    have h1 := lvLen_le n p hlJ
    have hlT : PB (2 ^ n) (Tb n p) 1 0 1 l := pb_T (by omega)
    have hd : PB (2 ^ n) (Tb n p) 1 1 0 (dimR (d₀ n) (s n) l) := pb_N (dimR_le_N n hlJ.le)
    have h2 : ChainC.inCh (L n p) (fieldDeg n) (d₀ n) (s n) l ≤ 2 ^ 10 * ((2 ^ n) ^ 3 * Tb n p ^ 3) :=
      pb_fin hN hT (pb_add hN hT (pb_mul hlT (pb_add hN hT (c 1) (pb_mul hLL hm))) (pb_mul (c 2) (pb_mul hd hd)))
        (by norm_num) (by norm_num) (by norm_num)
    have h3 : (2 ^ n) ^ 3 * Tb n p ^ 2 ≤ (2 ^ n) ^ 3 * Tb n p ^ 3 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hT (by norm_num))
    omega
  unfold AddrP.chainP
  rw [chP_length_eq n p (J n)]
  have hs := Finset.sum_le_card_nsmul (Finset.range (J n))
    (fun l => lvLen n p l + ChainC.inCh (L n p) (fieldDeg n) (d₀ n) (s n) l) (2 ^ 11 * ((2 ^ n) ^ 3 * Tb n p ^ 3))
    (fun l hl => hlv l (Finset.mem_range.1 hl))
  rw [Finset.card_range, smul_eq_mul] at hs
  refine hs.trans ?_
  calc J n * (2 ^ 11 * ((2 ^ n) ^ 3 * Tb n p ^ 3)) ≤ Tb n p * (2 ^ 11 * ((2 ^ n) ^ 3 * Tb n p ^ 3)) :=
        Nat.mul_le_mul_right _ hJ
    _ = 2 ^ 11 * ((2 ^ n) ^ 3 * Tb n p ^ 4) := by ring

/-- **The length of the program of the first stage.** -/
theorem prog1_len_le (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))) :
    (AddrP.prog n p (AddrP.Mtop n p Uin)).length ≤ 2 ^ 28 * ((2 ^ n) ^ 3 * Tb n p ^ 7) := by
  have hN := one_le_N n
  have hT := one_le_T n p
  have hJ := J_le_T n p
  have h := AddrM.prog_len n p Uin
  unfold AddrP.outPos AddrP.oR AddrP.oP AddrP.oA AddrP.oV at h
  have hlen : (AddrP.prog n p (AddrP.Mtop n p Uin)).length ≤ 3 * (AddrP.AN n p * AddrP.FD n p) + AddrP.AN n p +
      AddrP.nCh n p + (AddrP.chainP n p).length + J n * AddrP.Bsz n + J n + 11 := by
    have e : 3 * AddrP.AN n p * AddrP.FD n p = 3 * (AddrP.AN n p * AddrP.FD n p) := by ring
    rw [e] at h
    omega
  have c : ∀ k, PB (2 ^ n) (Tb n p) k 0 0 k := fun k => pb_const le_rfl
  have hU : PB (2 ^ n) (Tb n p) 9 0 1 (GateX.U n p) := pb_T (U_le9 n p)
  have hNN : PB (2 ^ n) (Tb n p) 1 1 0 (2 ^ n) := pb_N le_rfl
  have hJJ : PB (2 ^ n) (Tb n p) 1 0 1 (J n) := pb_T (by omega)
  have hAN := pb_le (pb_mul (c 3) (pb_pow hU 4)) (GateX.AN_le' n p)
  have hFD := pb_le (pb_mul (c 2) (pb_pow hU 3)) (GateX.FD_le n p)
  have hnC := pb_le (pb_add hN hT (pb_mul (c 2) (pb_pow hU 3)) (pb_mul (c 2) (pb_mul hNN hNN))) (GateX.nCh_le n p)
  have hch : PB (2 ^ n) (Tb n p) (2 ^ 11) 3 4 (AddrP.chainP n p).length := chainLen_le n p
  have hB : PB (2 ^ n) (Tb n p) _ _ _ (AddrP.Bsz n) := pb_add hN hT (pb_mul (c 2) hNN) (c 5)
  exact hlen.trans (pb_fin hN hT (pb_add hN hT (pb_add hN hT (pb_add hN hT (pb_add hN hT (pb_add hN hT
    (pb_add hN hT (pb_mul (c 3) (pb_mul hAN hFD)) hAN) hnC) hch) (pb_mul hJJ hB)) hJJ) (c 11))
    (by norm_num) (by norm_num) (by norm_num))

end PrmC

end Gen

end LinearQuerySynthesis

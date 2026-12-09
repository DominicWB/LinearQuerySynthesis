import LinearQuerySynthesis.Consistency.Generation.Camp.W1n.ObA1
import LinearQuerySynthesis.Consistency.Generation.Camp.W12h.C2All
import LinearQuerySynthesis.Consistency.Generation.Camp.W1k.A1
import LinearQuerySynthesis.Consistency.Generation.Camp.W1k.SharpC
import LinearQuerySynthesis.Refined.GenSmall
import LinearQuerySynthesis.Refined.GenAsm

set_option autoImplicit false

/-!
`hst_of`: for a later stage `S` whose program is the value of a constant template `q` in an environment
meeting `EnvOKA`, with `1 ≤ W ≤ c (n + p + 1)` and `|circ| + sz < 2^(c Tb)`, the counted cost of its one
compile step from `initS` is at most `K₂ ((|circ| + sz) cB Tb + Bd)` as soon as its traffic is
(`ob · cB Tb ≤ K₁ (…)`, `ST_traffic` …). This is the hypothesis `hst` of `tStage_cost_of`.

The three parts of `stepC`, all at `Z = cz · Tb`:
* the template evaluation: `RT.XP.cost_le_of_cdA` (`ob · cB Z`);
* the let-compile: `GenX.xletsCompC_cost_le` (`(|xletsProg| + |prog|) cB Z ≤ sz cB Z`);
* the gate compile: `xcompWC_cost_sharp` (SharpC; `21 G cB Z + |xletsProg| 62 (W + 1) cB Z`), with the
 smallness of the instructions from `XP.small_of_cdA` and `xletsProg_small`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W1k

open Exec Gen SLC Refined Refined.XC RandomSubcubic Refined.GenS Refined.Bin

theorem bd_lt_of {q : RT.XP} {cE m Z : ℕ} (hm : 1 ≤ m)
    (hZ : (cE * (q.cdA []).2 + (q.cdA []).1) * m ≤ Z) : bd (2 ^ (cE * m)) (q.cdA []) < 2 ^ Z := by
  generalize q.cdA [] = cd at hZ ⊢
  obtain ⟨C, D⟩ := cd
  show C * (2 ^ (cE * m)) ^ D < 2 ^ Z
  rw [← pow_mul]
  have hC : C < 2 ^ C := Nat.lt_two_pow_self
  have hle : C + cE * m * D ≤ Z := by
    dsimp only at hZ
    have : C ≤ C * m := Nat.le_mul_of_pos_right C hm
    nlinarith
  calc C * 2 ^ (cE * m * D) < 2 ^ C * 2 ^ (cE * m * D) :=
        Nat.mul_lt_mul_of_pos_right hC (Nat.two_pow_pos _)
    _ = 2 ^ (C + cE * m * D) := by rw [pow_add]
    _ ≤ 2 ^ Z := Nat.pow_le_pow_right (by norm_num) hle

/--  **The counted compile step of a one-template stage** (the `hst` of `tStage_cost_of`). -/
theorem hst_of {S : TStage} {q : RT.XP} {E : (n p : ℕ) → UM n p → Env} {T : ℕ} {Bd : ℕ → ℕ → ℕ} {K₁ : ℕ}
    (heval : ∀ n p Uin, AddrP.Adm n p Uin → q.eval (E n p Uin) [] = S.prog n p Uin)
    (hok : W1jB.EnvOKA E T)
    (hW : ∃ c : ℕ, ∀ n p Uin, AddrP.Adm n p Uin → 1 ≤ S.W n p Uin ∧ S.W n p Uin ≤ c * (n + p + 1))
    (hsz : ∃ c : ℕ, ∀ n p Uin, AddrP.Adm n p Uin →
      (S.circ n p Uin).length + S.sz n p Uin < 2 ^ (c * Prm.Tb n p))
    (htr : ∀ n p Uin, AddrP.Adm n p Uin →
      (q.ob (E n p Uin) [] + S.W n p Uin + 1) * cB (Prm.Tb n p) ≤
        K₁ * (((S.circ n p Uin).length + S.sz n p Uin) * cB (Prm.Tb n p) + Bd n p)) :
    ∃ K₂ : ℕ, ∀ n p Uin, AddrP.Adm n p Uin →
      (stepC (E n p Uin) 0 q (S.W n p Uin) (S.nIn n p Uin * S.W n p Uin) (S.nIn n p Uin * S.W n p Uin + 1)
        (2 ^ S.W n p Uin) (initS (S.W n p Uin) (S.nIn n p Uin)).1 (initS (S.W n p Uin) (S.nIn n p Uin)).2.1
        (initS (S.W n p Uin) (S.nIn n p Uin)).2.2.1 (initS (S.W n p Uin) (S.nIn n p Uin)).2.2.2.1
        (initS (S.W n p Uin) (S.nIn n p Uin)).2.2.2.2).cost ≤
        K₂ * (((S.circ n p Uin).length + S.sz n p Uin) * cB (Prm.Tb n p) + Bd n p) := by
  obtain ⟨cW, hcW⟩ := hW
  obtain ⟨cs, hcs⟩ := hsz
  obtain ⟨cE, hcE⟩ := hok
  obtain ⟨cz, hcz⟩ : ∃ c, c = cW + cs + (cE * (q.cdA []).2 + (q.cdA []).1) + 2 := ⟨_, rfl⟩
  refine ⟨63 * cz ^ 2 * (K₁ + 1), fun n p Uin hA => ?_⟩
  obtain ⟨hW1, hWc⟩ := hcW n p Uin hA
  obtain ⟨hEB, hT, -⟩ := hcE n p Uin hA.admW
  have hS := hcs n p Uin hA
  have htr' := htr n p Uin hA
  have hm : 1 ≤ n + p + 1 := by omega
  have hTb : Prm.Tb n p = 2000 * (n + p + 1) := rfl
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = cz * Prm.Tb n p := ⟨_, rfl⟩
  have hcz1 : 1 ≤ cz := by omega
  have hTbZ : Prm.Tb n p ≤ Z := by rw [hZ]; exact Nat.le_mul_of_pos_left _ hcz1
  have hZ' : ∀ c, c ≤ cz → c * (n + p + 1) ≤ Z := fun c h => by
    rw [hZ, hTb]; nlinarith
  have hbd : bd (2 ^ (cE * (n + p + 1))) (q.cdA []) < 2 ^ Z := bd_lt_of hm (hZ' _ (by omega))
  have hsZ : 2 ^ (cs * Prm.Tb n p) ≤ 2 ^ Z := by
    apply Nat.pow_le_pow_right (by norm_num); rw [hZ]; exact Nat.mul_le_mul_right _ (by omega)
  have hWZ : S.W n p Uin + 2 ≤ Z := by
    have := hZ' (cW + 2) (by omega)
    have e : (cW + 2) * (n + p + 1) = cW * (n + p + 1) + 2 * (n + p + 1) := by ring
    omega
  have h2Z : Z < 2 ^ Z := Nat.lt_two_pow_self
  have h16 : 16 < 2 ^ Z := by
    have : 2 ^ 5 ≤ 2 ^ Z := Nat.pow_le_pow_right (by norm_num) (by rw [hZ, hTb]; nlinarith)
    omega
  -- the compiled stage
  obtain ⟨c, hc⟩ : ∃ c, c = cmpX (S.W n p Uin) (S.nIn n p Uin * S.W n p Uin) (S.nIn n p Uin * S.W n p Uin + 1)
      (S.prog n p Uin) (S.nIn n p Uin * S.W n p Uin + 2) (inWords (S.W n p Uin)) id (S.nIn n p Uin)
      (S.nIn n p Uin) := ⟨_, rfl⟩
  have hcirc : (S.circ n p Uin).length = c.1.1.length + 2 := by
    show (xwcirc _ _ _).length = _
    rw [xwcirc_cmpX, hc]; simp
  have hsz : S.sz n p Uin = (S.nIn n p Uin + c.2.1.length + (S.prog n p Uin).length + 1) * (S.W n p Uin + 1) := by
    rw [hc]; rfl
  have hL : c.2.1.length * (S.W n p Uin + 1) ≤ S.sz n p Uin := by rw [hsz]; exact Nat.mul_le_mul_right _ (by omega)
  have hLP : c.2.1.length + (S.prog n p Uin).length + S.nIn n p Uin + 1 ≤ S.sz n p Uin := by
    rw [hsz]; exact le_trans (by omega) (Nat.le_mul_of_pos_right _ (by omega))
  have hkr : S.nIn n p Uin * S.W n p Uin ≤ S.sz n p Uin := by
    rw [hsz]; exact Nat.mul_le_mul (by omega) (by omega)
  -- the three parts
  have hev : (q.evalC (E n p Uin) 0 []).val = S.prog n p Uin := by
    rw [RT.XP.evalC_val, map_xshift_zero, heval n p Uin hA]
  have hlt : (GenX.xletsCompC (S.prog n p Uin) id (S.nIn n p Uin) (S.nIn n p Uin)).val = c.2 := by
    rw [GenX.xletsCompC_val, hc]; rfl
  have hcost : (stepC (E n p Uin) 0 q (S.W n p Uin) (S.nIn n p Uin * S.W n p Uin) (S.nIn n p Uin * S.W n p Uin + 1)
      (2 ^ S.W n p Uin) (initS (S.W n p Uin) (S.nIn n p Uin)).1 (initS (S.W n p Uin) (S.nIn n p Uin)).2.1
      (initS (S.W n p Uin) (S.nIn n p Uin)).2.2.1 (initS (S.W n p Uin) (S.nIn n p Uin)).2.2.2.1
      (initS (S.W n p Uin) (S.nIn n p Uin)).2.2.2.2).cost =
      (q.evalC (E n p Uin) 0 []).cost +
        ((GenX.xletsCompC (S.prog n p Uin) id (S.nIn n p Uin) (S.nIn n p Uin)).cost +
          (GenX.xcompWC (S.W n p Uin) (S.nIn n p Uin * S.W n p Uin) (S.nIn n p Uin * S.W n p Uin + 1)
            (2 ^ S.W n p Uin) (S.nIn n p Uin * S.W n p Uin + 2) (inWords (S.W n p Uin)) (S.nIn n p Uin)
            c.2.1).cost) := by
    simp only [stepC, cost_bind, cost_pure, add_zero, hev, initS]
    rw [hlt]
  have e1 : (q.evalC (E n p Uin) 0 []).cost ≤ q.ob (E n p Uin) [] * cB Z :=
    RT.XP.cost_le_of_cdA q Nat.one_le_two_pow hEB hT (by omega) (Nat.two_pow_pos Z) hbd
  have hxs : xletsSize (S.prog n p Uin) = c.2.1.length := by
    rw [← GenX.xletsProg_length, hc]; rfl
  have e2 : (GenX.xletsCompC (S.prog n p Uin) id (S.nIn n p Uin) (S.nIn n p Uin)).cost ≤
      (c.2.1.length + (S.prog n p Uin).length) * cB Z := by
    have := GenX.xletsCompC_cost_le (Z := Z) (S.prog n p Uin) id (S.nIn n p Uin) (S.nIn n p Uin)
      (by rw [hxs]; omega) (by omega)
    rwa [hxs] at this
  have hsmall : ∀ ins ∈ c.2.1, GenX.xinsSmall Z Z ins := by
    have h := xletsProg_small (Z := Z) (S.nIn n p Uin) (S.prog n p Uin)
      (fun x hx => RT.XP.small_of_cdA q 0 Nat.one_le_two_pow hEB hbd x (by rw [hev]; exact hx))
    rw [hc]; exact h
  have hR : ∀ i, (inWords (S.W n p Uin) i).length = S.W n p Uin := fun i => by simp [inWords]
  have hG : (xcomp (S.W n p Uin) (S.nIn n p Uin * S.W n p Uin) (S.nIn n p Uin * S.W n p Uin + 1)
      (S.nIn n p Uin * S.W n p Uin + 2) (inWords (S.W n p Uin)) (S.nIn n p Uin) c.2.1).1 = c.1.1 := by
    rw [hc]; rfl
  have e3 := GenX.W1kS.xcompWC_cost_sharp (Z := Z) (Zc := Z) (W := S.W n p Uin)
    (z0 := S.nIn n p Uin * S.W n p Uin) (z1 := S.nIn n p Uin * S.W n p Uin + 1) le_rfl hWZ (by omega) h16
    (S.nIn n p Uin * S.W n p Uin + 2) (inWords (S.W n p Uin)) (S.nIn n p Uin) c.2.1 hR hsmall
    (by rw [hG]; omega) (by omega)
  rw [hG] at e3
  -- collect
  have hcB : cB Z ≤ cz ^ 2 * cB (Prm.Tb n p) := by rw [hZ]; exact cB_mul_le hcz1
  have hob : q.ob (E n p Uin) [] * cB (Prm.Tb n p) ≤
      K₁ * (((S.circ n p Uin).length + S.sz n p Uin) * cB (Prm.Tb n p) + Bd n p) :=
    le_trans (Nat.mul_le_mul_right _ (by omega)) htr'
  rw [hcost]
  have hsum : q.ob (E n p Uin) [] * cB Z + (c.2.1.length + (S.prog n p Uin).length) * cB Z +
      (21 * (c.1.1.length * cB Z) + c.2.1.length * (62 * ((S.W n p Uin + 1) * cB Z))) ≤
      63 * ((q.ob (E n p Uin) [] + ((S.circ n p Uin).length + S.sz n p Uin)) * cB Z) := by
    have a1 : (c.2.1.length + (S.prog n p Uin).length) * cB Z ≤ S.sz n p Uin * cB Z :=
      Nat.mul_le_mul_right _ (by omega)
    have a2 : c.2.1.length * (62 * ((S.W n p Uin + 1) * cB Z)) ≤ 62 * (S.sz n p Uin * cB Z) := by
      calc c.2.1.length * (62 * ((S.W n p Uin + 1) * cB Z)) = 62 * (c.2.1.length * (S.W n p Uin + 1) * cB Z) := by
            ring
        _ ≤ 62 * (S.sz n p Uin * cB Z) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hL)
    have a3 : c.1.1.length * cB Z ≤ (S.circ n p Uin).length * cB Z := Nat.mul_le_mul_right _ (by omega)
    have e : 63 * ((q.ob (E n p Uin) [] + ((S.circ n p Uin).length + S.sz n p Uin)) * cB Z) =
        63 * (q.ob (E n p Uin) [] * cB Z) + 63 * ((S.circ n p Uin).length * cB Z) + 63 * (S.sz n p Uin * cB Z) := by
      ring
    omega
  have hfin : 63 * ((q.ob (E n p Uin) [] + ((S.circ n p Uin).length + S.sz n p Uin)) * cB Z) ≤
      63 * cz ^ 2 * (K₁ + 1) * (((S.circ n p Uin).length + S.sz n p Uin) * cB (Prm.Tb n p) + Bd n p) := by
    calc 63 * ((q.ob (E n p Uin) [] + ((S.circ n p Uin).length + S.sz n p Uin)) * cB Z)
        ≤ 63 * ((q.ob (E n p Uin) [] + ((S.circ n p Uin).length + S.sz n p Uin)) *
            (cz ^ 2 * cB (Prm.Tb n p))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hcB)
      _ = 63 * cz ^ 2 * (q.ob (E n p Uin) [] * cB (Prm.Tb n p) +
            ((S.circ n p Uin).length + S.sz n p Uin) * cB (Prm.Tb n p)) := by ring
      _ ≤ 63 * cz ^ 2 * (K₁ * (((S.circ n p Uin).length + S.sz n p Uin) * cB (Prm.Tb n p) + Bd n p) +
            (((S.circ n p Uin).length + S.sz n p Uin) * cB (Prm.Tb n p) + Bd n p)) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add hob (by omega))
      _ = 63 * cz ^ 2 * (K₁ + 1) * (((S.circ n p Uin).length + S.sz n p Uin) * cB (Prm.Tb n p) + Bd n p) := by
          ring
  omega


/--
 **`TStageInB` of a one-template stage from its inputs**: the template's value and environment
(generator, `EnvOKA`), its traffic (`*_traffic` form), the source map and numbers (`SrcInGB`, `NumsInB`),
`XLetsOK`, `srcLt`, `uoLt`, the width bound and the size bound. The counted compile step is `hst_of`.
-/
theorem tStageInB_of {Bd : ℕ → ℕ → ℕ} {S : TStage} {T : ℕ} (q : RT.XP) (E : (n p : ℕ) → UM n p → Env)
    (heval : ∀ n p Uin, AddrP.Adm n p Uin → q.eval (E n p Uin) [] = S.prog n p Uin)
    (hgen : ∀ g, 4 ≤ g → W1jB.EnvGenZAB Bd E g T) (hokE : W1jB.EnvOKA E T)
    (htr : ∃ K₁ : ℕ, ∀ n p Uin, AddrP.Adm n p Uin →
      (q.ob (E n p Uin) [] + S.W n p Uin + 1) * cB (Prm.Tb n p) ≤
        K₁ * (((S.circ n p Uin).length + S.sz n p Uin) * cB (Prm.Tb n p) + Bd n p))
    (hsrc : W1jB.SrcInGB Bd S.src S.nIn T)
    (hnums : W1jB.NumsInB Bd 3 (fun n p Uin j => [S.W n p Uin, S.nIn n p Uin, S.uo n p Uin].getD j 0) T)
    (hok : ∀ n p Uin, AddrP.Adm n p Uin → XLetsOK (S.prog n p Uin) (S.nIn n p Uin))
    (hsrcLt : ∀ n p Uin, AddrP.Adm n p Uin → ∀ k < S.nIn n p Uin,
      S.src n p Uin k < WireP.nIn n p (RS.rCh n p) + (WireP.prog n p (RS.rCh n p) (AddrP.Mtop n p Uin)).length)
    (huoLt : ∀ n p Uin, AddrP.Adm n p Uin → S.uo n p Uin < S.nIn n p Uin + (S.prog n p Uin).length)
    (hW : ∃ c : ℕ, ∀ n p Uin, AddrP.Adm n p Uin → 1 ≤ S.W n p Uin ∧ S.W n p Uin ≤ c * (n + p + 1))
    (hsz : ∃ c : ℕ, ∀ n p Uin, AddrP.Adm n p Uin →
      (S.circ n p Uin).length + S.sz n p Uin < 2 ^ (c * Prm.Tb n p)) :
    TStageInB Bd S T := by
  obtain ⟨K₁, hK₁⟩ := htr
  obtain ⟨K₂, hK₂⟩ := hst_of heval hokE hW hsz hK₁
  refine ⟨⟨q, E, heval, hgen, hokE, K₂ + K₁, fun n p Uin hA => ?_⟩, hsrc, hnums, hok, hsrcLt, huoLt, hW⟩
  rw [_root_.LinearQuerySynthesis.Refined.W1n.stepsCost_one]
  have h1 := hK₂ n p Uin hA
  have h2 := hK₁ n p Uin hA
  have e := Nat.add_mul K₂ K₁ (((S.circ n p Uin).length + S.sz n p Uin) * cB (Prm.Tb n p) + Bd n p)
  omega

/-- **The sizes of the four later stages of A1** are below `2^(c Tb)`. -/
theorem stages_size_A1 : ∃ c : ℕ, ∀ (n p : ℕ) (Uin : UM n p), AddrP.Adm n p Uin →
    (ST.circ n p Uin).length + ST.sz n p Uin < 2 ^ (c * Prm.Tb n p) ∧
    (SC.circ n p Uin).length + SC.sz n p Uin < 2 ^ (c * Prm.Tb n p) ∧
    (SR.circ n p Uin).length + SR.sz n p Uin < 2 ^ (c * Prm.Tb n p) ∧
    (SQ.circ n p Uin).length + SQ.sz n p Uin < 2 ^ (c * Prm.Tb n p) := by
  obtain ⟨c, hc⟩ := size_A1
  refine ⟨c, fun n p Uin hA => ?_⟩
  have h := hc n p Uin hA
  rw [Gw_eq, Hw_eq, _root_.LinearQuerySynthesis.IBC.W12h.gwG_length] at h
  have hH : HwG ST SC SR SQ n p Uin = (2 ^ n) ^ 2 + Aw n p + stH₁ n p Uin + ST.sz n p Uin + SC.sz n p Uin +
      SR.sz n p Uin + SQ.sz n p Uin := rfl
  rw [hH] at h
  omega

end W1k

end IBC

end LinearQuerySynthesis


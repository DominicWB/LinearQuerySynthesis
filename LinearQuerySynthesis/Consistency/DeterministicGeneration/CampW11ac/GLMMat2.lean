import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMMat
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMExpr
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMTool
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GStore
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.LoopM
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11w.GLDefs
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Machine

/-!
# `matP` on every wire-list expression

`matP_spec`: `matP n j d A Lr Q w` appends `(w.eval).take q` to array `A` (`q` the quota in `Q`), advancing
`Lr` by `min q |w|` and decreasing `Q` by it, at most at the charge `wmcP`.
-/

set_option autoImplicit false

namespace LinearQuerySynthesis

namespace IBC

namespace D11G

namespace GLM

open Exec Gen SLC Refined Refined.YGen RandomSubcubic

variable {Y : GLay} {G : GPar}

/-- The registers `matP` writes. -/
def WM (Y : GLay) (n d Lr Q : ℕ) (x : ℕ) : Prop :=
  x = Lr ∨ x = Q ∨ x = Y.S d 0 ∨ x = Y.S d 1 ∨ x = Y.S d 2 ∨ x = Y.S d 3 ∨ x = Y.S d 4 ∨ x = Y.S d 8 ∨
    x = Y.S d 9 ∨ x = Y.S d 10 ∨ x = Y.ns n ∨ (Y.tb Y.L0 ≤ x ∧ x < Y.tb (Y.L0 + Y.D)) ∨ Y.BB ≤ x

/-- **What `matP` does on `w`.** -/
def MatOk (Y : GLay) (G : GPar) (n j d A Lr Q : ℕ) (w : GlW) : Prop :=
  ∀ (c₀ ns : List ℕ) (ls : List (List ℕ)) (s : St) (q : ℕ) (acc : List ℕ),
    ns.length = n → ls.length = j → n + 1 ≤ Y.D → j ≤ Y.D → d ≤ Y.D → c₀.length = Y.L0 →
    (Lr = Y.OL d ∨ Lr = Y.LL j ∨ Lr = Y.S d 11 ∨ Lr = Y.S d 12) → (Q = Y.S d 13 ∨ Q = Y.S d 14) →
    (A = Y.OA d ∨ A = Y.XA d ∨ A = Y.YA d ∨ A = Y.LA j) →
    GCtx Y G c₀ ns ls s → wOk G c₀ ns w → w.sz ≤ Y.D → VB G.Z ns ls →
    s.reg Q = q → q < 2 ^ G.Z → s.reg Lr = acc.length → LStore s A 0 acc →
    acc.length + min q (w.eval G.E c₀ ns ls).length < 2 ^ G.Z →
    LStore ((Y.matP n j d A Lr Q w).run s).val A 0 (acc ++ (w.eval G.E c₀ ns ls).take q) ∧
      ((Y.matP n j d A Lr Q w).run s).val.reg Lr = (acc.length + min q (w.eval G.E c₀ ns ls).length : ℕ) ∧
      ((Y.matP n j d A Lr Q w).run s).val.reg Q = (q - min q (w.eval G.E c₀ ns ls).length : ℕ) ∧
      Only (WM Y n d Lr Q) (· = A) s ((Y.matP n j d A Lr Q w).run s).val ∧
      ((Y.matP n j d A Lr Q w).run s).cost ≤ wmcP G c₀ ns ls w q

theorem take_eq_map_getD (l : List ℕ) (q : ℕ) :
    l.take q = (List.range (min q l.length)).map (fun u => l.getD u 0) := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_take, List.getElem_map, List.getElem_range]
  simp only [List.length_map, List.length_range] at h2
  rw [List.getD_eq_getElem _ _ (by omega)]

theorem matP_var (H : GHyp Y G) (n j d A Lr Q jj : ℕ) : MatOk Y G n j d A Lr Q (.var jj) := by
  intro c₀ ns ls s q acc hn hj hnD hjD hdD hc0 hLr hQ hA hc _ _ hvb hq hqZ hLs hacc hfit
  have hev : (GlW.var jj).eval G.E c₀ ns ls = ls.getD jj [] := rfl
  rw [hev] at hfit ⊢
  by_cases hjj : jj < j
  · have hcode : Y.matP n j d A Lr Q (.var jj) = .seq (Y.takeP d Q (Y.LL jj)) (forM (Y.S d 8) (Y.ns n)
        (.seq (rdA (Y.S d 9) (Y.LA jj) (Y.ns n)) (pushA A Lr (Y.S d 9)))) := by
      simp only [GLay.matP, hjj, ↓reduceIte]
    rw [hcode]
    obtain ⟨l1, l2⟩ := hc.lsC jj (by omega)
    set l := ls.getD jj [] with hl
    have hlm : l ∈ ls := getD_mem (by omega)
    have hlZ : l.length < 2 ^ G.Z := (hvb.2 l hlm).1
    have hel : ∀ x ∈ l, x < 2 ^ G.Z := (hvb.2 l hlm).2
    have hfit2 := H.fit
    simp only [GLay.OL, GLay.LL, GLay.S, GLay.OA, GLay.XA, GLay.YA, GLay.LA, GLay.AA, GLay.BB] at hLr hQ hA hfit2
    obtain ⟨p1, p2, p3, p4, p5⟩ := takeLoop (Rb := fun r => r < 0) H (n := n) (d := d) (A := A) (Lr := Lr) (Q := Q)
      (L := Y.LL jj) (x := Y.S d 9) (body := rdA (Y.S d 9) (Y.LA jj) (Y.ns n)) (fun u => l.getD u 0) (4 * cB G.Z)
      (t := s) (q := q) (len := l.length) (acc := acc) hnD hdD
      (by simp only [GLay.BB]; omega) (by simp only [GLay.LL, GLay.BB]; omega) (by simp only [GLay.BB]; omega)
      (by simp only [GLay.S, GLay.BB]; omega) (by simp only [GLay.AA]; omega)
      (by simp only [GLay.S]; omega) (by simp only [GLay.S]; omega) (by omega) (by simp only [GLay.ns]; omega)
      (by simp only [GLay.S]; omega) (by simp only [GLay.S, GLay.ns]; omega) (by simp only [GLay.S, GLay.ns]; omega)
      (by simp only [GLay.S]; omega) (by simp only [GLay.ns]; omega) (Nat.not_lt_zero _) (Nat.not_lt_zero _) (Nat.not_lt_zero _) hq l1 hqZ hlZ hLs hacc hfit
      (fun u hu => by rw [List.getD_eq_getElem _ _ (by omega)]; exact hel _ (List.getElem_mem _))
      (fun u hu t' ho hru => by
        have hAt : t'.arr (Y.LA jj) = s.arr (Y.LA jj) := ho.2.1 _ (by simp only [GLay.LA]; omega)
        have hval : t'.arr (Y.LA jj) (t'.reg (Y.ns n)).toNat = (l.getD u 0 : ℤ) := by
          rw [hru, Int.toNat_natCast, hAt, List.getD_eq_getElem _ _ (by omega)]
          have := l2 u (by omega); rwa [Nat.zero_add] at this
        refine ⟨by rw [rdA_run]; simp only [sR_self]; exact hval,
          by rw [rdA_run]; exact (Only.setReg t' _ _).mono (fun x h => Or.inl h) (fun _ h => h), ?_⟩
        exact rdA_cost_le (lt_Z_of_BB H (S_lt_BB hdD (by omega)).le) (by simp only [GLay.LA]; omega)
          (lt_Z_of_BB H (ns_lt_BB (by omega)).le) (by rw [hru]; simp; omega)
          (by rw [hval]; simp only [Int.natAbs_natCast]; rw [List.getD_eq_getElem _ _ (by omega)];
              exact hel _ (List.getElem_mem _)))
    refine ⟨by rw [take_eq_map_getD]; exact p1, p2, p3, p4.mono (fun x hx => by
      simp only [WM, GLay.S, GLay.ns] at hx ⊢; omega) (fun _ h => h), ?_⟩
    simp only [wmcP]
    have e1 : min q l.length * (4 * cB G.Z + 13 * cB G.Z) = 17 * (cB G.Z * min q l.length) := by ring
    have e2 : 24 * cB G.Z * (min q l.length + 1) = 24 * (cB G.Z * min q l.length) + 24 * cB G.Z := by ring
    rw [e1] at p5; rw [e2]; omega
  · have hcode : Y.matP n j d A Lr Q (.var jj) = .skip := by simp only [GLay.matP, hjj, ↓reduceIte]
    rw [hcode, List.getD_eq_default _ _ (by omega)]
    simp only [List.take_nil, List.append_nil, List.length_nil, Nat.min_zero, Nat.add_zero, Nat.sub_zero, run_skip,
      val_pure, cost_pure]
    exact ⟨hacc, hLs, hq, Only.refl _ _ s, Nat.zero_le _⟩

end GLM

end D11G

end IBC

end LinearQuerySynthesis

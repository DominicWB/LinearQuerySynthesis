import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ag.BcY.HypB
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualCore
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Interfaces
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Machine
import LinearQuerySynthesis.Consistency.Generation.Camp.W12c.DefsV
import LinearQuerySynthesis.Consistency.Generation.Camp.W12g.A.B1aStep
import LinearQuerySynthesis.Consistency.Generation.Camp.W1l.Defs
import LinearQuerySynthesis.Consistency.Generation.Camp.W1l.Tool

set_option autoImplicit false

namespace LinearQuerySynthesis.IBC.D11G.GY.Block

open Exec Gen SLC Refined Refined.XC RandomSubcubic F1bW1i F1bW1l F1bW1l.TwoW Refined.YGen

theorem rows_after_write {W m : ℕ} {s s' : St} {R : ℕ → List ℕ}
    (hr : Rows s W m R) (hw : ∀ i, (i < m*W ∨ m*W+W ≤ i) → s'.arr 1 i = s.arr 1 i) :
    Rows s' W m R := by
  intro i hi
  obtain ⟨hl, word⟩ := hr i hi
  refine ⟨hl, fun j hj => ?_⟩
  have : (i+1)*W ≤ m*W := Nat.mul_le_mul_right _ hi
  rw [Nat.add_mul, one_mul] at this
  rw [hw _ (Or.inl (by omega))]
  exact word j hj

theorem rows_with_last {W m : ℕ} {s : St} {R : ℕ → List ℕ} {ws : List ℕ}
    (hr : Rows s W m R) (h : ws.length = W) (hw : Word s (m*W) ws) :
    Rows s W (m+1) (Function.update R m ws) := by
  intro i hi
  by_cases he : i = m
  · subst i; rw [Function.update_self]; exact ⟨h, hw⟩
  · rw [Function.update_of_ne he]; exact hr i (by omega)

theorem rel_after_write {Y : Lay} {F : Fx} {cs : CS} {s s' : St} {c a b : ℕ}
    (hb : Y.BB ≤ b) (hc : Y.g+2+2*Y.T ≤ c) (ha : c ≤ a) (hg : 3 ≤ Y.g) (hb8 : 8 ≤ Y.b)
    (h : RelV Y F cs s)
    (win : ∀ i, (i < cs.nv*F.W ∨ cs.nv*F.W+F.W ≤ i) → s'.arr 1 i = s.arr 1 i)
    (ar : ∀ A, A ≠ 1 → (A < c ∨ c+4 < A) → (A < a+5 ∨ a+9 < A) → s'.arr A = s.arr A)
    (rr : ∀ r, r ≠ b → (r < b+12 ∨ b+25 ≤ r) → s'.reg r = s.reg r) : RelV Y F cs s' := by
  have hB : Y.b + 8 ≤ Y.BB := by simp [Lay.BB]
  have reg (j : ℕ) (hj : j < Y.BB) : s'.reg j = s.reg j := rr j (by omega) (Or.inl (by omega))
  have arr (j : ℕ) (hj : j < Y.g+2+2*Y.T) (ne : j ≠ 1) : s'.arr j = s.arr j :=
    ar j ne (Or.inl (by omega)) (Or.inl (by omega))
  obtain ⟨ectx, env, k, w, z0, z1, w4, t, n, sh, rows, vm⟩ := h
  refine ⟨_root_.LinearQuerySynthesis.IBC.B1a.ECtx.frame ectx (fun j hj => reg _ (by omega)) (arr 0 (by omega) (by omega)), ?_,
    (reg _ (by omega)).trans k, (reg _ (by omega)).trans w, (reg _ (by omega)).trans z0,
    (reg _ (by omega)).trans z1, (reg _ (by omega)).trans w4, (reg _ (by omega)).trans t,
    (reg _ (by omega)).trans n, (reg _ (by omega)).trans sh, rows_after_write rows win,
    fun i => by rw [arr 2 (by omega) (by omega)]; exact vm i⟩
  obtain ⟨e₁, e₂, e₃, e₄⟩ := env
  refine ⟨fun i => by rw [arr _ (by omega) (by omega)]; exact e₁ i,
    fun i => by rw [arr _ (by omega) (by omega)]; exact e₂ i, fun j hj i => ?_, e₄⟩
  rw [arr (Y.g+2+2*j) (by omega) (by omega), arr (Y.g+3+2*j) (by omega) (by omega)]
  exact e₃ j hj i

theorem rel_set_k {Y : Lay} {F : Fx} {cs : CS} {s : St} (hb : 8 ≤ Y.b) (k : ℕ) (h : RelV Y F cs s) :
    RelV Y F {cs with k := k} (s.setReg Y.b k) := by
  refine ⟨_root_.LinearQuerySynthesis.IBC.B1a.ECtx.frame h.ectx (fun j hj => sR_ne _ _ (by omega)) rfl, h.env, sR_self ..,
      (sR_ne _ _ (by omega)).trans h.rW, (sR_ne _ _ (by omega)).trans h.rz0,
      (sR_ne _ _ (by omega)).trans h.rz1, (sR_ne _ _ (by omega)).trans h.r4,
      (sR_ne _ _ (by omega)).trans h.rt, (sR_ne _ _ (by omega)).trans h.rnv,
      (sR_ne _ _ (by omega)).trans h.rsh, h.rows, h.vm⟩

theorem rel_succ_nv {Y : Lay} {F : Fx} {cs : CS} {s : St} (hb : 8 ≤ Y.b) {ws : List ℕ}
    (h : RelV Y F cs s) (hl : ws.length = F.W) (hw : Word s (cs.nv*F.W) ws) :
    RelV Y F {cs with R := Function.update cs.R cs.nv ws, nv := cs.nv+1}
      (s.setReg (Y.b+6) ((cs.nv+1 : ℕ) : ℤ)) := by
  exact ⟨_root_.LinearQuerySynthesis.IBC.B1a.ECtx.frame h.ectx (fun j hj => sR_ne _ _ (by omega)) rfl, h.env,
    (sR_ne _ _ (by omega)).trans h.rk, (sR_ne _ _ (by omega)).trans h.rW,
    (sR_ne _ _ (by omega)).trans h.rz0, (sR_ne _ _ (by omega)).trans h.rz1,
    (sR_ne _ _ (by omega)).trans h.r4, (sR_ne _ _ (by omega)).trans h.rt, sR_self ..,
    (sR_ne _ _ (by omega)).trans h.rsh, rows_with_last h.rows hl hw, h.vm⟩

/-- Record the new wire count and variable-to-row map, then advance the row counter. -/
def commit (Y : Lay) (r tmp : ℕ) : Prog :=
  .seq (mv Y.b r) (.seq (Y.setVM (Y.b+6) tmp) (opi .add (Y.b+6) (Y.b+6) 1))

theorem commit_spec {Y : Lay} {F : Fx} {KN KZ r tmp k : ℕ} {cs : CS} {s : St} {ws : List ℕ}
    (H : HypB Y F KN KZ) (h : RelV Y F cs s) (hk : s.reg r = k)
    (hr : r < 2 ^ (F.Z+1)) (htmp : tmp < Y.BB) (htmp8 : Y.b+8 ≤ tmp)
    (hkZ : k < 2 ^ F.Z) (ht : cs.t+1 < 2 ^ F.Z) (hn : cs.nv+1 < 2 ^ F.Z)
    (hl : ws.length = F.W) (hw : Word s (cs.nv * F.W) ws) :
    let s' := ((commit Y r tmp).run s).val
    RelV Y F ⟨k, Function.update cs.R cs.nv ws, Function.update cs.vm cs.t cs.nv, cs.t+1, cs.nv+1⟩ s' ∧
      (∀ j < Y.BB, j ≠ Y.b → j ≠ Y.b+5 → j ≠ Y.b+6 → j ≠ tmp → s'.reg j = s.reg j) ∧
      (∀ A, A ≠ 2 → s'.arr A = s.arr A) ∧ s'.out = s.out ∧
      ((commit Y r tmp).run s).cost ≤ 40 * cB F.Z := by
  let s₁ := ((mv Y.b r).run s).val
  let s₂ := ((Y.setVM (Y.b+6) tmp).run s₁).val
  have eq₁ : s₁ = s.setReg Y.b k := by simp [s₁, mv_run, hk]
  have h₁ : RelV Y F {cs with k := k} s₁ := eq₁ ▸ rel_set_k H.b8 k h
  have hBB : Y.b+8 ≤ Y.BB := by simp [Lay.BB]
  obtain ⟨h₂, rr, aa, oo, cost⟩ := setVM_specB H (cs := {cs with k := k}) (s := s₁)
    (r := Y.b+6) (tmp := tmp) (x := cs.nv) h₁ h₁.rnv (by omega) ht (by omega) htmp htmp8
  have nv : s₂.reg (Y.b+6) = cs.nv := (rr _ (by omega) (by omega) (by omega)).trans h₁.rnv
  have eq₃ : ((commit Y r tmp).run s).val = s₂.setReg (Y.b+6) ((cs.nv+1 : ℕ) : ℤ) := by
    change ((opi .add (Y.b+6) (Y.b+6) 1).run s₂).val = _
    rw [opi_run]; simp [Op.app, nv]
  have hw₂ : Word s₂ (cs.nv * F.W) ws := by
    intro j hj
    change ((Y.setVM (Y.b+6) tmp).run s₁).val.arr 1 _ = _
    rw [aa 1 (by omega), eq₁, sR_arr]; exact hw j hj
  dsimp only
  rw [eq₃]
  refine ⟨rel_succ_nv H.b8 h₂ hl hw₂, fun j hj jb j5 j6 jt => ?_, fun A hA => ?_, ?_, ?_⟩
  · rw [sR_ne _ _ j6]; exact (rr j hj jt j5).trans (by rw [eq₁, sR_ne _ _ jb])
  · exact (aa A hA).trans (by rw [eq₁, sR_arr])
  · exact oo.trans (by rw [eq₁, sR_out])
  · have hp : 2 ^ (F.Z+1) = 2 ^ F.Z * 2 := pow_succ _ _
    have hf := H.fr
    have m := mv_cost_le (Z := F.Z) (d := Y.b) (x := r) (s := s) (by omega) hr
      (by rw [hk, Int.natAbs_natCast]; omega)
    have i := opi_cost_le (Z := F.Z) (o := .add) (d := Y.b+6) (x := Y.b+6) (k := 1) (s := s₂)
      H.Z1 (by omega) (by omega) (by norm_num) (by rw [nv, Int.natAbs_natCast]; omega)
      (by rw [nv]; simp only [Op.app]; omega)
    change ((mv Y.b r).run s).cost + (((Y.setVM (Y.b+6) tmp).run s₁).cost +
      ((opi .add (Y.b+6) (Y.b+6) 1).run s₂).cost) ≤ _
    omega

end LinearQuerySynthesis.IBC.D11G.GY.Block

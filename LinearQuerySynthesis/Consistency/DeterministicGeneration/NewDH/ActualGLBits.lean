import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMExpr
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMGate
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMNodeA
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMTool
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GStore
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11w.GLDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGLMapChild
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGLMapFrame
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Machine

set_option autoImplicit false

namespace LinearQuerySynthesis.IBC.D11G.GLM
open Exec Gen SLC Refined Refined.YGen RandomSubcubic

theorem glbit_rem (x u : ℕ) : x / 2^u % 2 = glBit x u := by
  have b : (x/2^u).testBit 0 = x.testBit u := by simpa using Nat.testBit_div_two_pow (n:=u) x 0
  unfold glBit; split
  case isTrue h => exact Nat.mod_two_eq_one_iff_testBit_zero.mpr (b.trans h)
  case isFalse h =>
    apply Nat.mod_two_eq_zero_iff_testBit_zero.mpr
    rw [b]; exact Bool.eq_false_iff.mpr h

def mapBits (Y : GLay) (n d : ℕ) : Prog :=
  .seq (opi .mod (Y.ns (n+1)) (Y.S d 9) 2) (opi .div (Y.S d 9) (Y.S d 9) 2)

set_option maxHeartbeats 800000 in
theorem map_bits {Y : GLay} {G : GPar} (H : GHyp Y G) {c₀ ns : List ℕ} {ls : List (List ℕ)}
    {n j d k x u : ℕ} {gs : List Gt} {s : St} (iv : GInv Y G c₀ ns ls k gs s)
    (hc : c₀.length=Y.L0) (hn : ns.length=n) (hj : ls.length=j) (hnd : n+2≤Y.D) (hjd : j≤Y.D) (hdd : d≤Y.D)
    (cnt : s.reg (Y.ns n)=u) (val : s.reg (Y.S d 9)=(x/2^u:ℕ)) (zx : x<2^G.Z) :
    let P := mapBits Y n d
    let t := (P.run s).val
    GInv Y G c₀ (ns++[u,glBit x u]) ls k gs t ∧ t.reg (Y.S d 9)=(x/2^(u+1):ℕ) ∧
      t.reg (Y.ns n)=u ∧ t.reg (Y.OL d)=s.reg (Y.OL d) ∧ t.arr (Y.OA d)=s.arr (Y.OA d) ∧
      GFr Y n j d s t ∧ (P.run s).cost≤8*cB G.Z := by
  let v := x/2^u
  let s₁ := s.setReg (Y.ns (n+1)) (glBit x u)
  let s₂ := s₁.setReg (Y.S d 9) (v/2:ℕ)
  have vZ : v<2^G.Z := (Nat.div_le_self ..).trans_lt zx
  have int_mod : ((v:ℤ)%2) = (glBit x u:ℕ) := by
    rw [←glbit_rem]; exact (Int.natCast_mod ..).symm
  have int_div : ((v:ℤ)/2) = ((v/2:ℕ):ℤ) := (Int.natCast_ediv ..).symm
  have h2 : (2:ℤ).natAbs < 2^G.Z := lit_lt H (by decide)
  have hnz := lt_Z_of_BB H (ns_lt_BB (Y:=Y) (i:=n+1) (by omega)).le
  have hsz := lt_Z_of_BB H (S_lt_BB (Y:=Y) (i:=9) hdd (by decide)).le
  have val₁ : s₁.reg (Y.S d 9)=v := (sR_ne _ _ (by simp only [GLay.S,GLay.ns]; omega)).trans val
  have m : ((opi .mod (Y.ns (n+1)) (Y.S d 9) 2).run s).val=s₁ := by
    rw [opi_run]; simp only [val,Op.app]; exact congrArg (s.setReg _) int_mod
  have d' : ((opi .div (Y.S d 9) (Y.S d 9) 2).run s₁).val=s₂ := by
    rw [opi_run]; simp only [val₁,Op.app]; exact congrArg (s₁.setReg _) int_div
  have c₁ := opi_cost_le (s:=s) (o:=.mod) hnz hsz h2 (by rw [val,Int.natAbs_natCast]; exact vZ)
    (by change ((s.reg _)%2).natAbs<_; rw [val,show ((x/2^u:ℕ):ℤ)%2=(glBit x u:ℕ) from int_mod,Int.natAbs_natCast]; unfold glBit; split <;> have := one_le_two_pow_Z H <;> omega)
  have c₂ := opi_cost_le (s:=s₁) (o:=.div) hsz hsz h2 (by rw [val₁,Int.natAbs_natCast]; exact vZ)
    (by change ((s₁.reg _)/2).natAbs<_; rw [val₁,int_div,Int.natAbs_natCast]; exact (Nat.div_le_self ..).trans_lt vZ)
  have f := (Only.setReg s (Y.ns (n+1)) (glBit x u)).trans (Only.setReg s₁ (Y.S d 9) ((v/2:ℕ):ℤ))
  have fr := f.mono (R':=mapR Y n d) (A':=fun a=>a=Y.OA d)
    (fun _ h=>h.elim (fun e=>Or.inr (Or.inl e)) (fun e=>Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e)))))) (fun _ h=>h.elim False.elim False.elim)
  have iv' := map_inv H iv hc hn hj (by omega) hjd hdd fr
  have cnt₂ := (f.1 (Y.ns n) (by simp only [GLay.ns,GLay.S]; omega)).trans cnt
  have iv₁' := iv'.push_ns' H hc (x:=u) (by omega) (by omega) (Only.refl _ _ s₂) (by rw [hn]; exact cnt₂)
  have iv₂' := iv₁'.push_ns' H hc (x:=glBit x u) (by simp [hn]; omega) (by omega) (Only.refl _ _ s₂)
    (by simp only [List.length_append,List.length_singleton,hn]; rw [sR_ne _ _ (by simp only [GLay.ns,GLay.S]; omega)]; exact sR_self ..)
  have e : ((mapBits Y n d).run s).val=s₂ := by change ((opi _ _ _ _).run ((opi _ _ _ _).run s).val).val=_; rw [m,d']
  dsimp only; rw [e]
  refine ⟨by simpa only [List.append_assoc,List.cons_append,List.nil_append] using iv₂',?_,cnt₂,
    f.1 _ (by simp only [GLay.ns,GLay.OL,GLay.S]; omega),rfl,map_gfr (by omega) hjd hdd fr,?_⟩
  · dsimp only [s₂]; rw [sR_self]
    rw [show v/2=x/2^(u+1) by simp [v,pow_succ,Nat.div_div_eq_div_mul]]
  · change ((opi .mod (Y.ns (n+1)) (Y.S d 9) 2).run s).cost +
      ((opi .div (Y.S d 9) (Y.S d 9) 2).run ((opi .mod (Y.ns (n+1)) (Y.S d 9) 2).run s).val).cost ≤ _
    rw [m]; omega

end LinearQuerySynthesis.IBC.D11G.GLM

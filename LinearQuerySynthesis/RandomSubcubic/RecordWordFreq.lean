import LinearQuerySynthesis.FbCirc.FreqRange
import LinearQuerySynthesis.Elem.WordPerm
import LinearQuerySynthesis.RandomSubcubic.RecordWordPerm

/-! Frequency decoder of the randomised row record. A canonical Boolean
gate list from the ordinary grid digits, with no assumed fixed point,
decoded multiset, membership, or precomputed acceptance bit. -/
namespace LinearQuerySynthesis.RandomSubcubic.RecordWordFreq
open SLC SLC.WExp Exec FqC
set_option maxHeartbeats 600000
private theorem geZ_01 {W : ℕ} {G : ℕ → ℤ} {e : WExp} (h : (geZ W e).AllIn W G) :
    (geZ W e).eval G = 0 ∨ (geZ W e).eval G = 1 := by
  have he : e.AllIn W G := h.2.1.1
  have val : InRange W (e.eval G) := by cases e <;> first | exact he | exact he.2.2 | exact he.2
  rw [eval_geZ G e val]
  split_ifs <;> simp

structure Layout where
  R : QPar
  pz : ℕ
  o : ℕ
  before : pz+R.L<o

namespace Layout
variable (L : Layout)
def gateList := wcirc L.R.W L.o (letsProg L.o (L.R.Dec L.pz L.o))
def loc (j : ℕ) := wout L.R.W L.o (letsProg L.o (L.R.Dec L.pz L.o)) (letsReg L.o (L.R.Dec L.pz L.o) j)
def base := L.o*L.R.W
def seed (v : ℕ → ℤ) := inBits L.R.W L.o v
def cost := 2+6*L.R.W^2*(L.R.nQ*(5*L.R.L+3*L.R.s+24))

theorem decoded (v : ℕ → ℤ) (w : Grid L.R.M L.R.L) (v₀ : v L.pz=w.1.val)
    (v₁ : ∀ j (hj : j<L.R.L),v (L.pz+1+j)=(w.2 ⟨j,hj⟩).val)
    (hin : ∀ j<L.o, InRange L.R.W (v j)) (hp : 2≤L.R.P) (hpm : L.R.P≤L.R.M)
    (hm : (L.R.L+2)*L.R.M≤2^L.R.A) (ha : (2*L.R.L+2)*L.R.P*L.R.P≤2^L.R.A)
    (hw : 2*L.R.A+Nat.clog 2 L.R.P+4<L.R.W-1) (hs : L.R.s≤L.R.P) (hw' : 25*L.R.tq<L.R.W-1) :
    let x := run (L.seed v) L.base L.gateList
    let dec := decodeQ (s:=L.R.s) L.R.P (-w)
    let b := L.o+L.R.oFin
    WF L.base L.gateList ∧ L.gateList.length≤L.cost ∧
      (∀ j<L.o+L.R.nQ, Below (L.base+L.gateList.length) (L.loc j)) ∧
      Holds x (L.loc L.o) L.R.W ((-w).1.val:ℤ) ∧
      Holds x (L.loc (b+L.R.s)) L.R.W (if dec.isSome then 1 else 0) ∧
      ∃ u : ℕ→ℕ, (∀ j<L.R.s, u j≤1 ∧ Holds x (L.loc (b+j)) L.R.W (u j:ℤ)) ∧
        ∀ μ, dec=some μ → ∀ j (hj:j<L.R.s), u j = if (⟨j,hj⟩ : Fin L.R.s)∈μ then 1 else 0 := by
  let R := L.R
  let H := R.Dec L.pz L.o
  let G := letsEval H v L.o
  have ok := R.Dec_ok L.before
  have deg : G L.pz=w.1.val := (letsEval_lt _ _ _ (by have := L.before;omega)).trans v₀
  have coords j (hj:j<R.L) : G (L.pz+1+j)=(w.2 ⟨j,hj⟩).val :=
    (letsEval_lt _ _ _ (by have hb : L.pz+R.L<L.o := L.before;omega)).trans (v₁ _ hj)
  have S : R.QIn L.pz L.o G := by
    refine ⟨isFix_letsEval ok v,?_,hp,hpm,hm,ha,hw⟩
    intro i hi
    cases i with
    | zero =>
      rw [Nat.add_zero,deg]
      exact ⟨by positivity,by exact_mod_cast ZMod.val_lt w.1⟩
    | succ i =>
      have h := coords i (by omega)
      rw [show L.pz+(i+1)=L.pz+1+i by omega,h]
      have hh : i<L.R.L := by change i+1≤L.R.L at hi;omega
      exact ⟨by positivity,by exact_mod_cast ZMod.val_lt (w.2 ⟨i,hh⟩)⟩
  have safe : LetsIn R.W H v L.o := LetsIn_of_fix _ _ _ _ ok
    (fun i hi => S.Dec_allIn hs hw' _ (List.getElem_mem hi))
  have wp : 1≤R.W := by change 1≤L.R.W;omega
  obtain ⟨wf,out,length⟩ := letCirc_spec wp ok v hin safe
  have sz := R.letsSize_Dec L.pz L.o
  have count : H.length=R.nQ := R.Dec_length ..
  have inR (j : ℕ) (hj : j<L.o+R.nQ) : j<L.o+H.length := count.symm ▸ hj
  have acc := S.dec_spec w deg coords
  let b := L.o+R.oFin
  have near (j : ℕ) (hj : j≤R.s) : b+j<L.o+R.nQ := by dsimp only [b,QPar.nQ,QPar.oFin];omega
  have head : L.o<L.o+R.nQ := by unfold QPar.nQ;omega
  have fit j (hj:j<R.s) : G (b+j)=0 ∨ G (b+j)=1 := by
    have pos : R.oFin+j<R.nQ := by dsimp only [QPar.nQ,QPar.oFin]; omega
    have a := S.Dec_allIn hs hw' _ (List.mem_ofFn.2 ⟨⟨R.oFin+j,pos⟩,rfl⟩)
    have g := S.atQ pos
    rw [←Nat.add_assoc] at g
    rw [show b+j=L.o+R.oFin+j from rfl,g]
    have e : R.qE L.pz L.o (R.oFin+j)=R.finE L.o j := by
      unfold QPar.qE; rw [ite_eq_right (by simp only [QPar.nS0,QPar.oFin];omega),ite_eq_right (by omega),Nat.add_sub_cancel_left]
    have f : R.finE L.o j = geZ R.W (.sub (sumE ((List.range R.L).map fun r =>
      .var (R.rb L.o r + R.oCd+j*R.nC+R.L+3))) (.cst 1)) := by unfold QPar.finE;rw [ite_eq_left hj]
    simp only at a
    rw [e,f] at a ⊢
    exact geZ_01 a
  refine ⟨wf,length.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ sz) _),
    fun j hj => Elem.letCirc_below wp ok v hin safe _ (inR _ hj),?_,?_,?_⟩
  · rw [←acc.1];exact out _ (inR _ head)
  · have h := acc.2.1
    have eq : G (b+R.s)=(if (decodeQ (s:=R.s) R.P (-w)).isSome then 1 else 0) := by
      rw [show b+R.s=L.o+R.oFin+R.s from rfl,h]; cases decodeQ (s:=R.s) R.P (-w) <;> rfl
    rw [←eq];exact out _ (inR _ (near _ le_rfl))
  · refine ⟨fun j => (G (b+j)).toNat,?_,?_⟩
    · intro j hj
      have vj := out _ (inR _ (near _ hj.le))
      rcases fit j hj with h|h
      · change (G (b+j)).toNat≤1 ∧ Holds _ _ _ ((G (b+j)).toNat:ℤ)
        rw [h];change G (b+j)=0 at h;change Holds _ _ _ (G (b+j)) at vj;rw [h] at vj;exact ⟨by decide,vj⟩
      · change (G (b+j)).toNat≤1 ∧ Holds _ _ _ ((G (b+j)).toNat:ℤ)
        rw [h];change Holds _ _ _ (G (b+j)) at vj;rw [h] at vj;exact ⟨by decide,vj⟩
    · intro μ h j hj
      have e := acc.2.2 μ h j hj
      change G (b+j)=_ at e
      change (G (b+j)).toNat=_
      rw [e];split <;> rfl

end Layout
end LinearQuerySynthesis.RandomSubcubic.RecordWordFreq

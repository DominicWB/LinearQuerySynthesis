import LinearQuerySynthesis.RandomSubcubic.RecordColumnSeed
import LinearQuerySynthesis.FbCirc.Crude
namespace LinearQuerySynthesis.RandomSubcubic.RecordColumn.Seed
open SLC SLC.WExp Exec FbC Matrix
open SelC.Par (cmulE)
variable (P : Shape)
structure Source (e : ℕ) (v : ℕ → ℤ) (Z : QArr P.s P.s) (D : Matrix (Fin P.s) (Fin P.s) QC)
    (C : QArr P.s P.k) (i : Fin P.s) : Prop where
  index : v 0=i.val
  diagonal : Z.get=Matrix.diagonal (fun l => Z.get l l)
  ph : ∀ l : Fin P.s,∀ q<2,((v (diag l.val q):ℤ):ℚ)=part q (Z.get l l)*2^e
  d : ∀ l c : Fin P.s,∀ q<2,((v (P.mat l.val c.val q+1):ℤ):ℚ)=part q (D l c)*2^e
  c : ∀ (l : Fin P.s) (a : Fin P.k),∀ q<2,
    ((v (P.mat l.val (P.s+a.val) q+1):ℤ):ℚ)=part q (C.get l a)*2^e

theorem bounded {m n e : ℕ} {v : ℕ → ℤ} (hs : P.s≤2^n) (hv : ∀ u<P.n+1,(v u).natAbs≤2^m)
    (W : ℕ) {u : ℕ} (hu : u<P.n) :
    (expr P W e u).CBd (fun j => (v j).natAbs) (m+n+e+1) := by
  let a := m+n+e+1
  have bm : 2^m≤(2:ℕ)^a := Nat.pow_le_pow_right (by decide) (by unfold a;omega)
  have bs : 2^n≤(2:ℕ)^a := Nat.pow_le_pow_right (by decide) (by unfold a;omega)
  have be : 2^e≤(2:ℕ)^a := Nat.pow_le_pow_right (by decide) (by unfold a;omega)
  have vi (j) (h : j<P.n+1) : (v j).natAbs≤2^a := (hv _ h).trans bm
  have sc : ((2:ℤ)^e).natAbs≤2^a := by simpa using be
  rcases cases_ix P hu with ⟨l,hl,q,hq,ix⟩|⟨l,hl,c,hc,q,hq,ix⟩
  · rw [ix,seed_ix P hl hq]
    refine ⟨sc,CBd_geZ ⟨by simp [CBd],?_,?_⟩,vi _ (diag_lt P hl hq)⟩
    all_goals exact ⟨vi _ (by omega),by simpa only [CBd,Int.natAbs_natCast] using (hl.le.trans hs).trans bs⟩
  · rw [ix,mat_ix P hc hq]; unfold meas
    have md (q) (h : q<2) : (v (P.mat l c q+1)).natAbs ≤2^a := vi _ (by have := P.mat_lt hl hc h;omega)
    split
    · rename_i hcs
      have v0 := vi _ (diag_lt P hcs (by decide : 0<2))
      have v1 := vi _ (diag_lt P hcs (by decide : 1<2))
      unfold cmulE;split <;> exact ⟨⟨md 0 (by decide),by assumption⟩,md 1 (by decide),by assumption⟩
    · exact ⟨sc,md q hq⟩

theorem guard {m n e : ℕ} {v : ℕ → ℤ} (hs : P.s≤2^n) (hv : ∀ u<P.n+1,(v u).natAbs≤2^m)
    {W : ℕ} (hw : outBits m n e<W-1) {u : ℕ} (hu : u<P.n) :
    (expr P W e u).AllIn W v ∧ ((expr P W e u).eval v).natAbs≤2^outBits m n e := by
  let a := m+n+e+1
  have cap : a*((expr P W e u).size+1)≤outBits m n e := by
    have t := expr_size P hu W e
    unfold outBits; rw [Nat.mul_comm 17];exact Nat.mul_le_mul_left a (by omega)
  have mo := MO_crude (W:=W) (by unfold a;omega : 1≤a) (bounded P hs hv W hu) (cap.trans_lt hw)
  have ab := (abs_eval_le' (v:=v) (by intro y; exact (Int.abs_eq_natAbs _).le) (expr P W e u)).trans
    (Int.ofNat_le.mpr (mo.2.trans (Nat.pow_le_pow_right (by decide) cap)))
  rw [Int.abs_eq_natAbs] at ab
  exact ⟨allIn_of_MO mo,by exact_mod_cast ab⟩

def output (W e : ℕ) (v : ℕ → ℤ) (u : ℕ) := (expr P W e u).eval v

theorem represents {m n e W : ℕ} {v : ℕ → ℤ} (hs : P.s≤2^n) (hv : ∀ u<P.n+1,(v u).natAbs≤2^m)
    (hW : outBits m n e<W-1) (hE : P.E=e+e) {Z : QArr P.s P.s} {D : Matrix (Fin P.s) (Fin P.s) QC}
    {C : QArr P.s P.k} {i : Fin P.s} (h : Source P e v Z D C i) :
    P.Input (output P W e v) Z (QArr.ofMat (D*Z.get)) C i := by
  constructor
  · intro l q hq
    unfold output;rw [seed_ix P l.isLt hq]
    have hu : 2*l.val+q<P.n := by unfold Shape.n;have := l.isLt;omega
    have ok := (guard P hs hv hW hu).1
    rw [seed_ix P l.isLt hq] at ok
    let x := sub (var 0) (cst (l.val:ℤ))
    have ar : InRange W ((sub (cst 0) (mul x x)).eval v) := ok.2.1.1.2.1.1.2.2
    change (((2^e*((geZ W (sub (cst 0) (mul x x))).eval v*v (diag l.val q)):ℤ):ℚ)) = _ 
    rw [eval_geZ _ _ ar];simp only [x,eval,h.index,zero_sub]
    by_cases eq : i=l
    · subst l;simp only [sub_self,zero_mul,neg_zero,le_refl,ite_true,one_mul]
      push_cast;rw [h.ph _ _ hq,hE,pow_add];ring
    · have nn : ((i.val:ℤ)-(l.val:ℤ))≠0 := by intro ex;exact eq (Fin.ext (by omega))
      have lt := sq_pos_of_ne_zero nn
      rw [pow_two] at lt
      rw [ite_eq_right (by linarith),zero_mul,mul_zero,Int.cast_zero]
      have hz := congrFun (congrFun h.diagonal i) l
      rw [Matrix.diagonal_apply_ne _ eq] at hz
      simp [hz,part]
  · intro l c q hq
    have hc : c.val<P.cols := by unfold Shape.cols;omega
    unfold output; rw [mat_ix P hc hq,meas,ite_eq_left c.isLt,QArr.get_ofMat]
    have hz : (D*Z.get) l c = D l c * Z.get c c := by
      conv_lhs => rw [h.diagonal,Matrix.mul_diagonal]
    rw [hz,hE,pow_add]
    exact cmul_part hq (h.d l c 0 (by decide)) (h.d l c 1 (by decide))
      (h.ph c 0 (by decide)) (h.ph c 1 (by decide))
  · intro l a q hq
    have hc : P.s+a.val<P.cols := by unfold Shape.cols;omega
    unfold output;rw [mat_ix P hc hq,meas,ite_eq_right (by omega : ¬P.s+a.val<P.s)]
    simp only [scale,eval,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,h.c l a q hq,hE,pow_add];ring
end LinearQuerySynthesis.RandomSubcubic.RecordColumn.Seed

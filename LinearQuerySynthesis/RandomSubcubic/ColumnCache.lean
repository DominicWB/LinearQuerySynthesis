import Mathlib.Data.List.GetD
import LinearQuerySynthesis.Exec.RecCost
import LinearQuerySynthesis.RandomSubcubic.StageWidths
/-! Shared column numerics on every tape. Form D times the phase diagonal by
s² scalar products, even when the selected entries are large. Each subsequent
rounded row is passed directly to the next iteration. The output list holds
each degree exactly once (in reverse order) for the record writer. -/
namespace LinearQuerySynthesis.RandomSubcubic.ColumnCache
open Matrix Exec StageWidths
set_option maxHeartbeats 1100000
variable {s k : ℕ}

def diagonalC (D : Matrix (Fin s) (Fin s) QC) (Z : QArr s s) : Cnt (QArr s s) :=
  ⟨QArr.ofMat (Matrix.of fun i j => D i j*Z.get j j),∑ i, ∑ j, cMul (D i j) (Z.get j j)⟩

theorem diagonal_val {K L : ℕ} (b P : ℕ) (z : Grid (2^K) L) (D : Matrix (Fin s) (Fin s) QC) :
    (diagonalC D (phaseQ b K P z)).val = QArr.ofMat (D*(phaseQ b K P z).get) := by
  apply congrArg QArr.ofMat
  apply Matrix.ext
  intro i j
  simp [phaseQ,QArr.get_ofMat,Matrix.mul_diagonal,Matrix.of_apply]

theorem diagonal_cost {e v e' v' : ℕ} {D : Matrix (Fin s) (Fin s) QC} {Z : QArr s s}
    (hd : Fits e v D) (hz : Fits e' v' Z.get) :
    (diagonalC D Z).cost ≤ s*(s*cU (max (2*(v+2*e+2)) (2*(v'+2*e'+2))) 0) := by
  let U := cU (max (2*(v+2*e+2)) (2*(v'+2*e'+2))) 0
  have one (i : Fin s) : ∑ j, cMul (D i j) (Z.get j j)≤s*U := by
    simpa only [Fintype.card_fin] using finset_sum_le _ U
      (fun j => cMul_le ((hd.bits i j).trans (Nat.le_max_left ..)) ((hz.bits j j).trans (Nat.le_max_right ..)))
  simpa only [diagonalC,Fintype.card_fin] using finset_sum_le _ (s*U) one

def rows (b : ℕ) (Z X : QArr s s) (Ct : QArr s k) (i : Fin s) :
    ℕ → Cnt (QArr 1 s × List (QArr 1 k))
  | 0 => ⟨(QArr.ofMat (Matrix.of fun _ j => Z.get i j),[]),0⟩
  | l+1 =>
    let r := rows b Z X Ct i l
    let v := pathOutC b r.val.1 Ct
    let prod := mulRC r.val.1.get X.get
    let next := rndRC b prod.val
    ⟨(QArr.ofMat next.val,v.val::r.val.2),r.cost+prod.cost+next.cost+v.cost⟩

theorem row_now (b : ℕ) (Z X : QArr s s) (Ct : QArr s k) (i : Fin s) (l : ℕ) :
    (rows b Z X Ct i l).val.1=pathRow b Z X i l := by
  induction l with
  | zero => rfl
  | succ l ih => simp only [rows,ih,mulRC_val,rndRC,pathRow]

theorem rows_val (b : ℕ) (Z X : QArr s s) (Ct : QArr s k) (i : Fin s) (l : ℕ) :
    (rows b Z X Ct i l).val.2 =
      ((List.range l).map fun j => colRow b Z X Ct i (j+1)).reverse := by
  induction l with
  | zero => rfl
  | succ l ih =>
    simp only [rows,ih,pathOutC_val,row_now,List.range_succ,List.map_append,List.map_cons,
      List.map_nil,List.reverse_append,List.reverse_singleton,List.cons_append,List.nil_append,colRow,Nat.add_sub_cancel]

theorem costs (b : ℕ) (Z X : QArr s s) (Ct : QArr s k) (i : Fin s) (l : ℕ) :
    (rows b Z X Ct i l).cost = (pathRowC b Z X i l).cost+
      ((List.range l).map fun j => (pathOutC b (pathRow b Z X i j) Ct).cost).sum := by
  induction l with
  | zero => rfl
  | succ l ih =>
    simp only [rows,ih,row_now,pathRowC,pathRowC_val,List.range_succ,List.map_append,List.map_cons,
      List.map_nil,List.sum_append,List.sum_cons,List.sum_nil]
    omega

theorem cost_bound {b DZ DX DC MX MC L : ℕ} {Z X : QArr s s} {Ct : QArr s k}
    (hz : ∀ a c, Bd DZ 2 (Z.get a c)) (hx : ∀ a c, Bd DX MX (X.get a c))
    (hc : ∀ a c, Bd DC MC (Ct.get a c)) (z : 0<DZ) (x : 0<DX) (c : 0<DC) (i : Fin s) :
    (rows b Z X Ct i L).cost ≤ L*((2*s*s+s+2*s*k+k)*cU (colZ s b DZ DX DC MX MC L) b) := by
  rw [costs]
  have r := pathRowC_cost (b:=b) (L:=L) (MC:=MC) hz hx z x c i L le_rfl
  have o := list_sum_map_le (List.range L) (fun h => (pathOutC b (pathRow b Z X i h) Ct).cost)
    ((2*s*k+k)*cU (colZ s b DZ DX DC MX MC L) b) fun j hj => by
      apply pathOutC_cost (DX:=DX) (MX:=MX) (L:=L) (by exact (List.mem_range.mp hj).le) _ hc z x c
      intro a t
      rw [show a=0 by exact Subsingleton.elim ..]
      exact pathRow_bd hz hx i j t
  rw [List.length_range] at o
  exact (Nat.add_le_add r o).trans_eq (by ring)

def data {K L : ℕ} (b bz P : ℕ) (V : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC)
    (z : Grid (2^K) L) (i : Fin s) : Cnt (List (QArr 1 k)) :=
  let ph := phaseQC (s:=s) bz K P z
  let D := diagonalC V.toBlocks₂₂ ph.val
  let out := rows b ph.val D.val (QArr.ofMat V.toBlocks₂₁) i L
  ⟨out.val.2,ph.cost+D.cost+out.cost⟩

theorem data_val {K L : ℕ} (b bz P : ℕ) (V : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC)
    (z : Grid (2^K) L) (i : Fin s) : (data b bz P V z i).val =
    ((List.range L).map fun j => colRow b (phaseQ bz K P z) (QArr.ofMat (V.toBlocks₂₂*(phaseQ bz K P z).get))
      (QArr.ofMat V.toBlocks₂₁) i (j+1)).reverse := by
  simp only [data,phaseQC_val,diagonal_val,rows_val]


def cached {k : ℕ} (cache : List (QArr 1 k)) (m : ℕ) (a : Fin k) :=
  (cache.getD (m-1) (QArr.ofMat 0)).get 0 a

def mass {L k : ℕ} (cache : List (QArr 1 k)) (ma : Fin (L+1) × Fin k) : ℚ :=
  if ma.1.val=0 then 0 else (ma.1.val:ℚ)/4 * QC.normSq (cached cache ma.1 ma.2)

def phase {L k : ℕ} (p t : ℕ) (cache : List (QArr 1 k)) (ma : Fin (L+1) × Fin k) :=
  if ma.1.val=0 then 0 else angleIdx p t (star (cached cache ma.1 ma.2))

/-- Every degree and every success/failure label of the internal column
matches the reference records, without an assumption on the sum of masses. -/
theorem recs {K L : ℕ} (Q p t b bz P : ℕ) (V : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC)
    (z : Grid (2^K) L) (i : Fin s) :
    let cache := (data b bz P V z i).val.reverse
    ampRecs Q (colLabels L k) (mass cache) (phase p t cache) =
      colRecsQ Q p t b bz K P V (.inl (.inr i)) z := by
  rw [data_val,List.reverse_reverse]
  let Z := phaseQ (s:=s) bz K P z
  let X := QArr.ofMat (V.toBlocks₂₂*Z.get)
  let T := QArr.ofMat V.toBlocks₂₁
  let cache := (List.range L).map (fun j => colRow b Z X T i (j+1))
  have entry (ma : Fin (L+1) × Fin k) (hh : ma.1.val≠0) :
      cached cache ma.1 ma.2=(colRow b Z X T i ma.1).get 0 ma.2 := by
    have h : ma.1.val-1<L := by have := ma.1.isLt; omega
    have h' : ma.1.val-1<cache.length := by simpa [cache] using h
    have eq : cache.getD (ma.1.val-1) (QArr.ofMat 0) = colRow b Z X T i ma.1 := by
      rw [List.getD_eq_getElem _ _ h']
      simp only [cache,List.getElem_map,List.getElem_range,show ma.1.val-1+1=ma.1.val by omega]
    exact congrArg (fun y : QArr 1 k => y.get 0 ma.2) eq
  change ampRecs Q _ (mass cache) (phase p t cache)=ampRecs Q _ (colMassQ b Z X T i) (colPhQ p t b Z X T i)
  congr 1
  · funext ma
    by_cases h : ma.1.val=0
    · simp [mass,colMassQ,h]
    · simp only [mass,colMassQ,h,ite_false,entry ma h]
  · funext ma
    by_cases h : ma.1.val=0
    · simp [phase,colPhQ,h]
    · simp only [phase,colPhQ,h,ite_false,entry ma h]

/-- All numerical work to produce one addressed column's cached rows.
The bound only needs encoded entries bounded by 2^v; no operator norm,
good-tape predicate, or successful previous calculation is assumed. -/
theorem data_cost {K L e v : ℕ} (b bz P : ℕ) (V : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC)
    (z : Grid (2^K) L) (i : Fin s) (hz : 9≤bz) (hp : (4:ℝ)^K*(30*(1/2:ℝ)^bz)≤1/8)
    (hv : ∀ a c, Bd (2^e) ((2^v:ℕ):ℝ) (V a c)) :
    (data b bz P V z i).cost ≤ K*cHA bz+s*(cPow bz K+cGrid L K P s)+
      s*(s*cU (max (2*(v+2*e+2)) (2*(1+2*bz+2))) 0)+
      L*((2*s*s+s+2*s*k+k)*cU (colZ s b (2^bz) (2^(e+bz)) (2^e) (2^(v+1)) (2^v) L) b) := by
  let Z := phaseQ (s:=s) bz K P z
  let D := diagonalC V.toBlocks₂₂ Z
  have zz (a j : Fin s) : Bd (2^bz) 2 (Z.get a j) :=
    (phaseQ_entry_bd hz hp P z a j).mono dvd_rfl (by norm_num)
  have vz : Fits bz 1 Z.get := by simpa [Fits] using zz
  have dd : Fits e v V.toBlocks₂₂ := by
    intro a c
    have h := hv (.inr a) (.inr c)
    push_cast at h
    exact h
  have cc : ∀ a c, Bd (2^e) ((2^v:ℕ):ℝ) ((QArr.ofMat V.toBlocks₂₁).get a c) := by
    intro a c; rw [QArr.get_ofMat]; exact hv _ _
  have dx (a j : Fin s) : Bd (2^(e+bz)) ((2^(v+1):ℕ):ℝ) (D.val.get a j) := by
    change Bd _ _ ((QArr.ofMat (Matrix.of fun x y => V.toBlocks₂₂ x y*Z.get y y)).get a j)
    rw [QArr.get_ofMat,Matrix.of_apply,pow_add]
    have m := (dd a j).mul (zz j j)
    push_cast; rw [pow_succ]; exact m
  have p := phaseQC_cost (s:=s) hz hp P z
  have q := diagonal_cost dd vz
  have r := cost_bound (b:=b) (L:=L) zz dx cc (by positivity) (by positivity) (by positivity) i
  simp only [data,phaseQC_val]
  exact Nat.add_le_add (Nat.add_le_add p q) r

/-- The apparent exponential in rowMag costs bits linear in L. Even on a
bad path this ledger introduces no power of the matrix dimension beyond
the explicit row products in data_cost. -/
theorem bits_bound {s n : ℕ} (hs : s≤2^n) (L b bz e v : ℕ) :
    colZ s b (2^bz) (2^(e+bz)) (2^e) (2^(v+1)) (2^v) L ≤
      2*(1+(n+v+2)*L+(n+v+4)+2*(bz+b+(e+bz)+e)+2) := by
  have mul {x y a c : ℕ} (hx : x≤2^a) (hy : y≤2^c) : x*y≤2^(a+c) :=
    (Nat.mul_le_mul hx hy).trans_eq (pow_add ..).symm
  have plus {x y a : ℕ} (hx : x≤2^a) (hy : y≤2^a) : x+y≤2^(a+1) := by
    rw [pow_succ]; omega
  have base : s*2^(v+1)+1 ≤ 2^(n+v+2) := by
    rw [show n+v+2=n+(v+1)+1 by omega]
    exact plus (mul hs le_rfl) Nat.one_le_two_pow
  have tail : (s+1)*(2^(v+1)+2^v)+1 ≤ 2^(n+v+4) := by
    rw [show n+v+4=(n+1)+(v+1+1)+1 by omega]
    exact plus (mul (plus hs Nat.one_le_two_pow) (plus le_rfl
      (Nat.pow_le_pow_right (by decide) (by omega : v≤v+1)))) Nat.one_le_two_pow
  have r : rowMag s (2^(v+1)) L ≤ 2^(1+(n+v+2)*L) := by
    unfold rowMag
    apply mul (by decide : 2≤2^1)
    rw [pow_mul]
    exact Nat.pow_le_pow_left base _
  have d : 2^bz*2^b*2^(e+bz)*2^e=2^(bz+b+(e+bz)+e) := by rw [←pow_add,←pow_add,←pow_add]
  unfold colZ Zof
  rw [d,Nat.size_pow]
  have h := Nat.size_le_size (mul (mul r tail) (le_refl (2^(bz+b+(e+bz)+e))))
  rw [Nat.size_pow] at h
  omega

end LinearQuerySynthesis.RandomSubcubic.ColumnCache

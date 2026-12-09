import LinearQuerySynthesis.RandomSubcubic.IndexCost

/-! A public upper bound for the arithmetic in the counted instruction decoder.
Working in bit lengths is useful: the moving base is only added to offsets
formed from static strides and the (nonincreasing) local instruction number. -/
namespace LinearQuerySynthesis.RandomSubcubic.IndexCost
open Bilinear BilinearEmit Exec Gen

set_option maxHeartbeats 3000000
private theorem szAdd (a b : Nat) : (a+b).size ≤ a.size+b.size+1 := by
  apply Nat.size_le.mpr
  have ha := Nat.lt_size_self a
  have hb := Nat.lt_size_self b
  have h₁ : 2^a.size ≤ 2^(a.size+b.size) := Nat.pow_le_pow_right (by decide) (by omega)
  have h₂ : 2^b.size ≤ 2^(a.size+b.size) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.pow_succ]; omega
private theorem szMul (a b : Nat) : (a*b).size ≤ a.size+b.size := by
  apply Nat.size_le.mpr
  rw [Nat.pow_add]
  exact Nat.mul_lt_mul'' (Nat.lt_size_self a) (Nat.lt_size_self b)
private theorem szSub (a b : Nat) : (a-b).size ≤ a.size := Nat.size_le_size (Nat.sub_le a b)
private theorem szDiv (a b : Nat) : (a/b).size ≤ a.size := Nat.size_le_size (Nat.div_le_self _ _)
private theorem szMod (a b : Nat) : (a%b).size ≤ a.size := Nat.size_le_size (Nat.mod_le _ _)

grind_pattern szAdd => (a+b).size
grind_pattern szMul => (a*b).size
grind_pattern szSub => (a-b).size
grind_pattern szDiv => (a/b).size
grind_pattern szMod => (a%b).size

private theorem peakBind {α β : Type} (x : Tr α) (f : α → Tr β) :
    (x >>= f).peak = max x.peak (f x.out.val).peak := rfl
private theorem peakRet {α : Type} (x : α) : (pure x : Tr α).peak = 0 := rfl
private theorem peakCalc (op : Arith) (a b : Nat) :
    (calcN op a b).peak = max a.size b.size := rfl
private theorem peakCmp (a b : Nat) : (ltC a b).peak = max a.size b.size := rfl

/-- Includes all eight public numeric fields and need not look at coefficients
(they are fixed table reads, not operands of the index arithmetic). -/
def strideBits (l : Stride) : Nat :=
  l.side.size + l.full.size + l.cells.size + l.pairSpan.size +
  l.forms.size + l.middleEnd.size + l.childLen.size + l.childOut.size

/-- Public upper bound on every per-level stride-table entry, in bits. -/
def layoutBits (ls : List Stride) : Nat :=
  ls.foldr (fun l x => max (strideBits l) x) 0

private theorem prePeak (o k s u v i j B M : Nat) (ho : o.size ≤ B)
    (hs : s.size ≤ M) (hk : k.size ≤ M) (hu : u.size ≤ M) (hv : v.size ≤ M)
    (hi : i.size ≤ M) (hj : j.size ≤ M) :
    (inputPred o k s u v i j).peak ≤ B + 12*(M+1) := by
  simp only [inputPred,peakBind,calcN,Gen.addN_val,Gen.mulN_val,max_le_iff]
  (repeat' apply And.intro) <;> grind only [szAdd,szMul]

private theorem outPeak (b f l c t s u v B M : Nat) (hb : b.size ≤ B)
    (hf : f.size ≤ M) (hl : l.size ≤ M) (hc : c.size ≤ M) (ht : t.size ≤ M)
    (hs : s.size ≤ M) (hu : u.size ≤ M) (hv : v.size ≤ M) :
    (outputPred b f l c t s u v).peak ≤ B + 12*(M+1) := by
  simp only [outputPred,peakBind,calcN,Gen.addN_val,Gen.mulN_val,max_le_iff]
  (repeat' apply And.intro) <;> grind only [szAdd,szMul]

private theorem calcAdd (a b : Nat) : (calcN .add a b).out.val = a+b := rfl
private theorem calcMul (a b : Nat) : (calcN .mul a b).out.val = a*b := rfl
private theorem calcSub (a b : Nat) : (calcN .sub a b).out.val = a-b := rfl
private theorem calcDiv (a b : Nat) : (calcN .div a b).out.val = a/b := rfl
private theorem calcMod (a b : Nat) : (calcN .rem a b).out.val = a%b := rfl
private theorem cmpVal (a b : Nat) : (ltC a b).out.val = decide (a<b) := rfl

/-- The scalar instruction query is allowed even on an invalid offset. Only
its initial offset bit count is needed. Each descent adds at most a constant
multiple of the public stride width to the largest moving origin. -/
theorem field_peak (k i j t : Nat) (b : Bool) (q : Coefs) (ls : List Stride)
    (z : Loc) (M B : Nat) (hls : layoutBits ls ≤ M) (hk : k.size ≤ M)
    (hi : i.size ≤ M) (hj : j.size ≤ M) (ht : t.size ≤ M) (hx : z.x.size ≤ M)
    (hb : z.base.size ≤ B) (hl : z.left.size ≤ B) (hr : z.right.size ≤ B) :
    (field k i j t b q ls z).peak ≤ B + (ls.length+1)*(12*(M+1)) := by
  induction ls generalizing z B with
  | nil => simp [field,peakRet]
  | cons l ls ih =>
    have hsl : strideBits l ≤ M := (Nat.le_max_left _ _).trans hls
    have hrest : layoutBits ls ≤ M := (Nat.le_max_right _ _).trans hls
    unfold strideBits at hsl
    have hs : l.side.size ≤ M := by omega
    have hf : l.forms.size ≤ M := by omega
    have hfull : l.full.size ≤ M := by omega
    have hce : l.cells.size ≤ M := by omega
    have hlen : l.childLen.size ≤ M := by omega
    have hco : l.childOut.size ≤ M := by omega
    have hme : l.middleEnd.size ≤ M := by omega
    have hps : l.pairSpan.size ≤ M := by omega
    have htot : B+12*(M+1) ≤ B+((l::ls).length+1)*(12*(M+1)) := by
      exact Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (by omega)) _
    by_cases hpre : z.x < l.forms
    · by_cases hleft : z.x%l.pairSpan < l.cells
      · simp only [field,peakBind,peakCmp,cmpVal,hpre,decide_true,ite_true,calcMod,hleft,
          calcDiv,Bool.not_true,Bool.false_eq_true,ite_false,pure_val,peakCalc,peakRet,max_le_iff]
        have hh := prePeak z.left k l.side ((z.x%l.pairSpan)/l.side)
          ((z.x%l.pairSpan)%l.side) i j B M hl hs hk
          ((szDiv _ _).trans ((szMod _ _).trans hx))
          ((szMod _ _).trans ((szMod _ _).trans hx)) hi hj
        (repeat' apply And.intro) <;> grind only [szMod,szDiv]
      · simp only [field,peakBind,peakCmp,cmpVal,hpre,decide_true,ite_true,calcMod,hleft,
          decide_false,calcDiv,calcSub,Bool.not_false,peakCalc,peakRet,max_le_iff]
        have hpos := (szSub (z.x%l.pairSpan) l.cells).trans ((szMod _ _).trans hx)
        have hh := prePeak z.right k l.side ((z.x%l.pairSpan-l.cells)/l.side)
          ((z.x%l.pairSpan-l.cells)%l.side) i j B M hr hs hk
          ((szDiv _ _).trans hpos) ((szMod _ _).trans hpos) hi hj
        (repeat' apply And.intro) <;> grind only [szSub,szMod,szDiv]
    · by_cases hmid : z.x < l.middleEnd
      · let g := (z.x-l.forms)/l.childLen
        let z' : Loc := ⟨z.base+l.forms+g*l.childLen,z.base+g*l.pairSpan,
          z.base+g*l.pairSpan+l.cells,(z.x-l.forms)%l.childLen⟩
        have hg : g.size ≤ M := (szDiv _ _).trans ((szSub _ _).trans hx)
        have hrec := ih z' (B+12*(M+1)) hrest
          ((szMod _ _).trans ((szSub _ _).trans hx))
          (by dsimp [z']; grind only [szAdd,szMul])
          (by dsimp [z']; grind only [szAdd,szMul])
          (by dsimp [z']; grind only [szAdd,szMul])
        have he : B + 12*(M+1)+(ls.length+1)*(12*(M+1)) =
            B + ((l::ls).length+1)*(12*(M+1)) := by
          simp only [List.length_cons,Nat.succ_mul]; omega
        rw [he] at hrec
        dsimp [z',g] at hrec
        simp only [field,peakBind,peakCalc,peakCmp,cmpVal,hpre,hmid,decide_true,decide_false,
          Bool.false_eq_true,ite_true,ite_false,calcAdd,calcSub,calcDiv,calcMod,calcMul,max_le_iff]
        (repeat' apply And.intro) <;> grind only [szSub,szDiv,szMul,szAdd]
      · have hx' := (szSub z.x l.middleEnd).trans hx
        have hh := outPeak z.base l.forms l.childLen l.childOut t l.side
          (((z.x-l.middleEnd)/l.full)%l.side) (((z.x-l.middleEnd)%l.full)%l.side)
          B M hb hf hlen hco ht hs
          ((szMod _ _).trans ((szDiv _ _).trans hx')) ((szMod _ _).trans ((szMod _ _).trans hx'))
        simp only [field,peakBind,peakCalc,peakCmp,cmpVal,hpre,hmid,decide_false,
          Bool.false_eq_true,ite_false,calcDiv,calcMod,calcSub,peakRet,max_le_iff]
        (repeat' apply And.intro) <;> grind only [szSub,szDiv,szMod]

/-- Concrete charged decoder bound requiring no assumption about any run.
B and M are read directly from the public layout and the input descriptor. -/
theorem field_cost_public (k i j t : Nat) (b : Bool) (q : Coefs) (ls : List Stride)
    (z : Loc) :
    let M := layoutBits ls+k.size+i.size+j.size+t.size+z.x.size
    let B := z.base.size+z.left.size+z.right.size
    (field k i j t b q ls z).out.cost ≤
      16*ls.length*cB (B + (ls.length+1)*(12*(M+1))) := by
  dsimp only
  apply field_cost
  apply field_peak <;> omega


/-- Simple geometric majorant for sizes of stride fields. Tight constants
are immaterial here, since the radix and the rank are fixed once. -/
def strideRate (k r : Nat) : Nat := 3*r+k*k+2

private theorem count_cells (k r h : Nat) : cells k h ≤ count k r h := by
  cases h with
  | zero => exact Nat.le_refl _
  | succ h => dsimp [count]; omega

private theorem count_growth (k r h : Nat) : count k r h ≤ strideRate k r ^ h := by
  induction h with
  | zero => simp [count]
  | succ h ih =>
    have hc := (count_cells k r h).trans ih
    have h₁ := Nat.mul_le_mul_left (2*r) hc
    have h₂ := Nat.mul_le_mul_left r ih
    have h₃ := Nat.mul_le_mul_left (k*k) hc
    have hcell : cells k (h+1) = k*k*cells k h := by
      simp only [cells,pow_succ]; ac_rfl
    rw [count,hcell,pow_succ]; unfold strideRate at h₁ h₂ h₃ ⊢
    nlinarith only [h₁,h₂,h₃,Nat.zero_le ((3*r+k*k+2)^h)]

private theorem szPow (a n : Nat) : (a^n).size ≤ 1+n*a.size := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,Nat.succ_mul]
    exact (szMul _ _).trans (by omega)

theorem stride_table_width (k r : Nat) (hk : 0 < k) (hr : 0 < r) (h : Nat) :
    layoutBits (table k r h) ≤ 8*(1+h*(strideRate k r).size) := by
  induction h with
  | zero => simp [table,layoutBits]
  | succ h ih =>
    change max _ _ ≤ _
    apply max_le
    · have hy := count_growth k r (h+1)
      let M := count k r (h+1)
      have hs : k^h ≤ cells k h := Nat.le_mul_of_pos_right _ (Nat.pow_pos hk)
      have hf : k^(h+1) ≤ cells k (h+1) := Nat.le_mul_of_pos_right _ (Nat.pow_pos hk)
      have ho : outBase k r h 0 ≤ count k r h := by
        cases h <;> simp [outBase,count]
      have H : count k r h ≤ r*count k r h := Nat.le_mul_of_pos_left _ hr
      have P : 2*cells k h ≤ 2*r*cells k h := by
        have e := Nat.mul_le_mul_left (2*cells k h) hr
        simpa [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using e
      have hh : M.size ≤ 1+(h+1)*(strideRate k r).size :=
        (Nat.size_le_size hy).trans (szPow _ _)
      have aux (v : Nat) (hv : v ≤ M) := (Nat.size_le_size hv).trans hh
      dsimp [M,count] at aux
      simp only [strideBits,stride]
      have w₁ := aux _ (show k^h ≤ _ by omega)
      have w₂ := aux _ (show k^(h+1) ≤ _ by omega)
      have w₃ := aux _ (show cells k h ≤ _ by omega)
      have w₄ := aux _ (show 2*cells k h ≤ _ by omega)
      have w₅ := aux _ (show 2*r*cells k h ≤ _ by omega)
      have w₆ := aux _ (show 2*r*cells k h+r*count k r h ≤ _ by omega)
      have w₇ := aux _ (show count k r h ≤ _ by omega)
      have w₈ := aux _ (show outBase k r h 0 ≤ _ by omega)
      omega
    · change layoutBits (table k r h) ≤ _
      exact ih.trans (by gcongr; omega)

/-- At the usual two consecutive input-array positions, no run-dependent
width hypothesis remains. For fixed k,r, Z is quadratic in h and the
per-field charge 16 h cB(Z) is a polynomial in h. -/
theorem root_field_cost {k r : Nat} (q : Scheme k r) (hk : 0<k) (hr : 0<r)
    (h : Nat) (i j : Fin k) (t : Fin r) (b : Bool) (x : Fin (count k r h)) :
    let z : Loc := ⟨2*cells k h, 0, cells k h, x.val⟩
    let W := 1+h*(strideRate k r).size
    let M := 9*W+3*k.size+r.size
    (field k i.val j.val t.val b (asCoefs q) (table k r h) z).out.cost ≤
      16*h*cB (2*W+2+(h+1)*(12*(M+1))) := by
  dsimp only
  have hc := (Nat.size_le_size (count_growth k r h)).trans (szPow _ _)
  have hs := (Nat.size_le_size (count_cells k r h)).trans hc
  have hx := (Nat.size_le_size x.isLt.le).trans hc
  have hpre := field_peak k i.val j.val t.val b (asCoefs q) (table k r h)
    ⟨2*cells k h, 0, cells k h, x.val⟩
    (9*(1+h*(strideRate k r).size)+3*k.size+r.size)
    (2*(1+h*(strideRate k r).size)+2)
  apply table_cost
  -- Use the actual length of the public table in the general width bound.
  simp only [table_len] at hpre
  apply (hpre (by have := stride_table_width k r hk hr h; omega) (by omega)
    (by have := Nat.size_le_size i.isLt.le; omega)
    (by have := Nat.size_le_size j.isLt.le; omega)
    (by have := Nat.size_le_size t.isLt.le; omega)
    (by exact le_trans hx (by omega)) (by
      have := szMul 2 (cells k h)
      have h₂ : Nat.size 2 = 2 := by decide
      omega)
    (by simp) (by omega))

end LinearQuerySynthesis.RandomSubcubic.IndexCost

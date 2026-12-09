import LinearQuerySynthesis.RandomSubcubic.FlattenColumnWords
import LinearQuerySynthesis.RandomSubcubic.LocalRecordWords
import LinearQuerySynthesis.RandomSubcubic.RecordTerminalIndex

/-!
* `mOf x`: the column masses of the target `x` when it is a kept index `inl (inl b)` (mass `1/4`
  at `(0, b)`, `keptMass b`) and zero otherwise; `colRecsQ` of a kept or padded target is
  `ampRecs` of `mOf x` with zero phases (`recs_mOf`), whatever the matrix and phase point.
* `cumF_mOf`: its cumulative floors depend only on the target number `T = Enum.equiv x`:
  `cumK Q k T l = if T < min l k then Q / 4 else 0`.
* `word0` … `word5`: the record words of kinds 0, 1, 4, 5 of a register whose target is kept or
  padded are `WiredTerminal.first` and `WiredTerminal.second` of the flattened masses `mOf`.
* `table`: one let-program (`SLC.letCirc_spec`) on the three inputs `T`, the offset `t` and the
  label number `N` computes the `d + 3` numerals and the `3 (d + 1)` field values that
  `RecordTerminalRead.complete` reads, in closed form (`numK`, `fldK`).
-/
namespace LinearQuerySynthesis.RandomSubcubic.RecordColumnKept
open Exec TermS FlattenRecord WiredTerminal OracleRecords
open scoped Matrix
set_option synthInstance.maxSize 8192

/-! ### Masses of kept and padded targets -/

section Masses
variable {L k s : ℕ}

/-- Column masses of the target `x`: `keptMass b` for a kept index `inl (inl b)`, zero otherwise. -/
def mOf : (Fin k ⊕ Fin s) ⊕ Fin L → (Fin (L+1) × Fin k) → ℚ
  | .inl (.inl b) => keptMass b
  | .inl (.inr _) => fun _ => 0
  | .inr _ => fun _ => 0

/-- Closed form of the cumulative floors of `mOf x` in terms of the target number `T`. -/
def cumK (Q k T l : ℕ) : ℕ := if T<min l k then Q/4 else 0

theorem mOf_nonneg (x : (Fin k ⊕ Fin s) ⊕ Fin L) (ma : Fin (L+1) × Fin k) : 0≤mOf x ma := by
  rcases x with (b|j)|l
  · change 0≤keptMass b ma
    unfold keptMass; split_ifs <;> norm_num
  · exact le_rfl
  · exact le_rfl

/-- The flattened kept masses: `1/4` at the number `b` of `(0, b)`, zero elsewhere. -/
theorem msN_kept (b : Fin k) (i : ℕ) :
    msN (flat (keptMass (L:=L) b)) i=if i=(b:ℕ) then 1/4 else 0 := by
  have bk := b.isLt
  unfold msN
  split_ifs with h1 h2 h2
  · let ma : Fin (L+1) × Fin k := Enum.equiv.symm ⟨i,h1⟩
    have em : ((Enum.equiv ma : Fin (Enum.card (Fin (L+1) × Fin k))) : ℕ)=i := by
      simp only [ma,Equiv.apply_symm_apply]
    obtain ⟨e1,e2⟩ := Enum.equiv_prod_of em
    change (ma.1 : ℕ)=i/k at e1
    change (ma.2 : ℕ)=i%k at e2
    change keptMass b ma=_
    unfold keptMass
    rw [ite_eq_left]
    refine ⟨?_,Fin.ext ?_⟩
    · rw [e1,h2,Nat.div_eq_of_lt bk]
    · rw [e2,h2,Nat.mod_eq_of_lt bk]
  · let ma : Fin (L+1) × Fin k := Enum.equiv.symm ⟨i,h1⟩
    have em : ((Enum.equiv ma : Fin (Enum.card (Fin (L+1) × Fin k))) : ℕ)=i := by
      simp only [ma,Equiv.apply_symm_apply]
    obtain ⟨e1,e2⟩ := Enum.equiv_prod_of em
    change (ma.1 : ℕ)=i/k at e1
    change (ma.2 : ℕ)=i%k at e2
    change keptMass b ma=_
    unfold keptMass
    rw [ite_eq_right]
    rintro ⟨h3,h4⟩
    have q0 : i/k=0 := by rw [←e1]; exact h3
    have ik : i<k := by
      rcases Nat.eq_zero_or_pos k with hk|hk
      · omega
      · exact (Nat.div_eq_zero_iff_lt hk).mp q0
    apply h2
    rw [←h4,e2,Nat.mod_eq_of_lt ik]
  · exfalso
    have : (b:ℕ)<(L+1)*k := lt_of_lt_of_le bk (Nat.le_mul_of_pos_left k (Nat.succ_pos L))
    exact h1 (h2 ▸ this)
  · rfl

theorem floor_quarter (Q : ℕ) : ⌊(Q:ℚ)*(1/4)⌋₊=Q/4 := by
  have h := Nat.floor_div_eq_div (K:=ℚ) Q 4
  push_cast at h
  rw [mul_one_div]; exact h

theorem cumF_kept (Q : ℕ) (b : Fin k) (l : ℕ) :
    cumF Q (flat (keptMass (L:=L) b)) l=if (b:ℕ)<l then Q/4 else 0 := by
  unfold cumF cumM
  simp_rw [msN_kept]
  rw [Finset.sum_ite_eq' (Finset.range l) (b:ℕ)]
  by_cases h : (b:ℕ)<l
  · rw [ite_eq_left (Finset.mem_range.mpr h),ite_eq_left h,floor_quarter]
  · rw [ite_eq_right (fun m => h (Finset.mem_range.mp m)),ite_eq_right h]; simp

theorem cumF_none (Q l : ℕ) : cumF Q (flat (fun _ : Fin (L+1) × Fin k => (0:ℚ))) l=0 := by
  simp [cumF,cumM,msN,flat]

/-- **The cumulative floors of `mOf x`** are `cumK` of its target number. -/
theorem cumF_mOf (Q : ℕ) (x : (Fin k ⊕ Fin s) ⊕ Fin L) (l : ℕ) :
    cumF Q (flat (mOf x)) l=cumK Q k (Enum.equiv x : ℕ) l := by
  unfold cumK
  rcases x with (b|j)|l'
  · have e : ((Enum.equiv (Sum.inl (Sum.inl b) : (Fin k ⊕ Fin s) ⊕ Fin L)) : ℕ)=b := rfl
    rw [e]
    change cumF Q (flat (keptMass (L:=L) b)) l=_
    rw [cumF_kept]
    have := b.isLt
    by_cases h : (b:ℕ)<l
    · rw [ite_eq_left h,ite_eq_left (lt_min h this)]
    · rw [ite_eq_right h,ite_eq_right (fun m => h (lt_of_lt_of_le m (min_le_left _ _)))]
  · have e : ((Enum.equiv (Sum.inl (Sum.inr j) : (Fin k ⊕ Fin s) ⊕ Fin L)) : ℕ)=k+j := rfl
    rw [e,ite_eq_right (fun m => by have := min_le_right l k; omega)]
    exact cumF_none Q l
  · have e : ((Enum.equiv (Sum.inr l' : (Fin k ⊕ Fin s) ⊕ Fin L)) : ℕ)=k+s+l' := rfl
    rw [e,ite_eq_right (fun m => by have := min_le_right l k; omega)]
    exact cumF_none Q l

/-- The column records of a kept or padded target, for every matrix and phase point. -/
theorem recs_mOf (Q prec bB bR bZ K P : ℕ) (Vq : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC)
    (x : (Fin k ⊕ Fin s) ⊕ Fin L) (hx : ∀ j, x≠.inl (.inr j)) (z : Grid (2^K) L) :
    colRecsQ Q prec bB bR bZ K P Vq x z=ampRecs Q (colLabels L k) (mOf x) (fun _ => 0) := by
  rcases x with (b|j)|l
  · rfl
  · exact absurd rfl (hx j)
  · rfl
end Masses

/-! ### The record words of kinds 0, 1, 4, 5 of a kept or padded target -/

section Words
variable {C : Config} (i : ℕ) [NeZero (dim C i)]
  (W : Matrix (Split C i) (Split C i) QC) (π : Equiv.Perm (Split C i))
  (y : LocalRecordWords.Reg C i)

theorem first_of (Vq : Matrix (Split C i) (Split C i) QC) (hy : ∀ j, y.1≠.inl (.inr j)) :
    (colWord₁C C.Q C.prec C.Bbits C.rowBits C.zBits C.K C.prime C.K₁ C.K₂ (2^C.Bbits) Vq y.1
      y.2.1.1.1 (codeColC (L:=C.L) (K₁:=C.K₁) (0:Fin (dim C i))) (lgC 0) y.2.1.2.2.2).val=
      first C.K₁ C.K₂ C.Q (2^C.Bbits) (flat (mOf y.1)) (flat (fun _ => 0)) y.2.1.2.2.2 := by
  rw [colWord₁C_val _ _ _ _ _ _ _ _ _ _ _ _ _ (fun _ => rfl),recs_mOf _ _ _ _ _ _ _ _ _ hy]
  exact (FlattenColumnWords.both (mOf y.1) (mOf_nonneg _) (fun _ => 0) y.2.1.2.2.2
    y.2.1.2.2.1.1).1

theorem second_of (Vq : Matrix (Split C i) (Split C i) QC) (hy : ∀ j, y.1≠.inl (.inr j)) :
    (colWord₂C C.Q C.prec C.Bbits C.rowBits C.zBits C.K C.prime C.K₁ C.K₂ (2^C.Bbits) Vq y.1
      y.2.1.1.1 (decColC (L:=C.L) (K₁:=C.K₁) (0:Fin (dim C i))) y.2.1.2.2.1.1).val=
      second C.K₁ C.K₂ C.Q (2^C.Bbits) (flat (mOf y.1)) (flat (fun _ => 0))
        (bitsNat y.2.1.2.2.1.1) := by
  rw [colWord₂C_val _ _ _ _ _ _ _ _ _ _ _ _ _ (fun _ => rfl),recs_mOf _ _ _ _ _ _ _ _ _ hy]
  exact (FlattenColumnWords.both (mOf y.1) (mOf_nonneg _) (fun _ => 0) y.2.1.2.2.2
    y.2.1.2.2.1.1).2

/-- Kind 0 (first column word) of a kept or padded target. -/
theorem word0 (hy : ∀ j, y.1≠.inl (.inr j)) :
    (LocalRecordWords.recWordC C W π (recordTag C (i+1) 0) y).val=
      first C.K₁ C.K₂ C.Q (2^C.Bbits) (flat (mOf y.1)) (flat (fun _ => 0)) y.2.1.2.2.2 := by
  have e : (LocalRecordWords.recWordC C W π (recordTag C (i+1) 0) y).val=
      (colWord₁C C.Q C.prec C.Bbits C.rowBits C.zBits C.K C.prime C.K₁ C.K₂ (2^C.Bbits) (permRowsQ π W) y.1
      y.2.1.1.1 (codeColC (L:=C.L) (K₁:=C.K₁) (0:Fin (dim C i))) (lgC 0) y.2.1.2.2.2).val := rfl
  rw [e]; exact first_of i y _ hy

/-- Kind 1 (second column word) of a kept or padded target. -/
theorem word1 (hy : ∀ j, y.1≠.inl (.inr j)) :
    (LocalRecordWords.recWordC C W π (recordTag C (i+1) 1) y).val=
      second C.K₁ C.K₂ C.Q (2^C.Bbits) (flat (mOf y.1)) (flat (fun _ => 0))
        (bitsNat y.2.1.2.2.1.1) := by
  have e : (LocalRecordWords.recWordC C W π (recordTag C (i+1) 1) y).val=
      (colWord₂C C.Q C.prec C.Bbits C.rowBits C.zBits C.K C.prime C.K₁ C.K₂ (2^C.Bbits) (permRowsQ π W) y.1
      y.2.1.1.1 (decColC (L:=C.L) (K₁:=C.K₁) (0:Fin (dim C i))) y.2.1.2.2.1.1).val := rfl
  rw [e]; exact second_of i y _ hy

/-- Kind 4 (first adjoint column word) of a kept or padded target: the same word as kind 0. -/
theorem word4 (hy : ∀ j, y.1≠.inl (.inr j)) :
    (LocalRecordWords.recWordC C W π (recordTag C (i+1) 4) y).val=
      first C.K₁ C.K₂ C.Q (2^C.Bbits) (flat (mOf y.1)) (flat (fun _ => 0)) y.2.1.2.2.2 := by
  have e : (LocalRecordWords.recWordC C W π (recordTag C (i+1) 4) y).val=
      (colWord₁C C.Q C.prec C.Bbits C.rowBits C.zBits C.K C.prime C.K₁ C.K₂ (2^C.Bbits) (permRowsQ π W)ᴴ y.1
      y.2.1.1.1 (codeColC (L:=C.L) (K₁:=C.K₁) (0:Fin (dim C i))) (lgC 0) y.2.1.2.2.2).val := rfl
  rw [e]; exact first_of i y _ hy

/-- Kind 5 (second adjoint column word) of a kept or padded target: the same word as kind 1. -/
theorem word5 (hy : ∀ j, y.1≠.inl (.inr j)) :
    (LocalRecordWords.recWordC C W π (recordTag C (i+1) 5) y).val=
      second C.K₁ C.K₂ C.Q (2^C.Bbits) (flat (mOf y.1)) (flat (fun _ => 0))
        (bitsNat y.2.1.2.2.1.1) := by
  have e : (LocalRecordWords.recWordC C W π (recordTag C (i+1) 5) y).val=
      (colWord₂C C.Q C.prec C.Bbits C.rowBits C.zBits C.K C.prime C.K₁ C.K₂ (2^C.Bbits) (permRowsQ π W)ᴴ y.1
      y.2.1.1.1 (decColC (L:=C.L) (K₁:=C.K₁) (0:Fin (dim C i))) y.2.1.2.2.1.1).val := rfl
  rw [e]; exact second_of i y _ hy
end Words

/-! ### The numerals and fields as one let-program -/

section Table
open SLC WExp
variable (Q k d W : ℕ)

/-- `cumK Q k T l` as an expression in the target number `T` (variable 0). -/
def cE (l : ℕ) : WExp :=
  if l=0 then .cst 0 else
    .mul (.cst ((Q/4 : ℕ) : ℤ)) (geZ W (.sub (.cst ((min l k-1 : ℕ) : ℤ)) (.var 0)))

/-- Numeral `j` of the record read: the offset (variable 1), the label number (variable 2),
then the cumulative floors. -/
def numE (j : ℕ) : WExp := if j=0 then .var 1 else if j=1 then .var 2 else cE Q k W (j-2)

/-- Field `u % 3` of label `u / 3`: left floor, right floor (`Q` after the last label), zero
phase. -/
def fldE (u : ℕ) : WExp :=
  if u%3=0 then cE Q k W (u/3)
  else if u%3=1 then (if u/3<d then cE Q k W (u/3+1) else .cst (Q:ℤ)) else .cst 0

/-- The let-program: `d + 3` numerals, then `3 (d + 1)` fields. -/
def prog : List WExp :=
  (List.range (d+3)).map (numE Q k W)++(List.range (3*(d+1))).map (fldE Q k d W)

/-- Its gates on three input words of width `W`. -/
def gatesT : List Gt := wcirc W 3 (letsProg 3 (prog Q k d W))
/-- Output word of expression `j`. -/
def regT (j : ℕ) : List ℕ := wout W 3 (letsProg 3 (prog Q k d W)) (letsReg 3 (prog Q k d W) (3+j))

/-- The values of the numerals. -/
def numK (T t N j : ℕ) : ℤ := if j=0 then t else if j=1 then N else (cumK Q k T (j-2) : ℤ)
/-- The values of the fields. -/
def fldK (T l j : ℕ) : ℕ :=
  if j=0 then cumK Q k T l else if j=1 then (if l<d then cumK Q k T (l+1) else Q) else 0
end Table

section TableProofs
open SLC WExp
variable {Q k d W a : ℕ}

theorem cE_ok {B : ℕ → ℕ} (hB : B 0≤2^a) (hQ : Q≤2^a) (hk : k≤2^a) (l : ℕ) :
    (cE Q k W l).CBd B a ∧ (cE Q k W l).size≤7 ∧ (cE Q k W l).VarsLt 3 := by
  unfold cE
  split_ifs
  · exact ⟨Nat.zero_le _,by simp [WExp.size],trivial⟩
  · refine ⟨⟨?_,CBd_geZ ⟨?_,hB⟩⟩,by simp [WExp.size,geZ],trivial,varsLt_geZ ⟨trivial,(show 0<3 from by norm_num)⟩⟩
    · show ((Q/4 : ℕ) : ℤ).natAbs≤2^a
      rw [Int.natAbs_natCast]; exact (Nat.div_le_self _ _).trans hQ
    · show ((min l k-1 : ℕ) : ℤ).natAbs≤2^a
      rw [Int.natAbs_natCast]; have := min_le_right l k; omega

theorem numE_ok {B : ℕ → ℕ} (hB : ∀ u<3, B u≤2^a) (hQ : Q≤2^a) (hk : k≤2^a) (j : ℕ) :
    (numE Q k W j).CBd B a ∧ (numE Q k W j).size≤7 ∧ (numE Q k W j).VarsLt 3 := by
  unfold numE
  split_ifs
  · exact ⟨hB 1 (by norm_num),Nat.zero_le _,show 1<3 by norm_num⟩
  · exact ⟨hB 2 (by norm_num),Nat.zero_le _,show 2<3 by norm_num⟩
  · exact cE_ok (hB 0 (by norm_num)) hQ hk _

theorem fldE_ok {B : ℕ → ℕ} (hB : B 0≤2^a) (hQ : Q≤2^a) (hk : k≤2^a) (u : ℕ) :
    (fldE Q k d W u).CBd B a ∧ (fldE Q k d W u).size≤7 ∧ (fldE Q k d W u).VarsLt 3 := by
  unfold fldE
  split_ifs
  · exact cE_ok hB hQ hk _
  · exact cE_ok hB hQ hk _
  · refine ⟨?_,by simp [WExp.size],trivial⟩
    show (Q:ℤ).natAbs≤2^a
    rw [Int.natAbs_natCast]; exact hQ
  · exact ⟨Nat.zero_le _,by simp [WExp.size],trivial⟩

theorem cE_eval {T : ℕ} (v : ℕ → ℤ) (h0 : v 0=T) (hk0 : 0<k) (hT : T≤2^a) (hk : k≤2^a)
    (hW : a+1<W) (l : ℕ) : (cE Q k W l).eval v=(cumK Q k T l : ℤ) := by
  have pw : (2:ℤ)^a<2^(W-1) := pow_lt_pow_right₀ (by norm_num) (by omega)
  unfold cE cumK
  split_ifs with hl hc hc
  · subst hl; simp at hc
  · rfl
  · have hr : InRange W ((WExp.sub (.cst ((min l k-1 : ℕ) : ℤ)) (.var 0)).eval v) := by
      simp only [WExp.eval,h0]
      have m1 : ((min l k-1 : ℕ) : ℤ)≤2^a := by
        have := min_le_right l k
        exact_mod_cast (show min l k-1≤2^a by omega)
      have m2 : (T:ℤ)≤2^a := by exact_mod_cast hT
      constructor <;> linarith [Int.natCast_nonneg T,Int.natCast_nonneg (min l k-1)]
    show ((Q/4 : ℕ) : ℤ)*(geZ W _).eval v=_
    rw [eval_geZ v _ hr]
    simp only [WExp.eval,h0]
    rw [ite_eq_left (by have := Nat.le_sub_one_of_lt hc; omega)]
    simp
  · have hr : InRange W ((WExp.sub (.cst ((min l k-1 : ℕ) : ℤ)) (.var 0)).eval v) := by
      simp only [WExp.eval,h0]
      have m1 : ((min l k-1 : ℕ) : ℤ)≤2^a := by
        have := min_le_right l k
        exact_mod_cast (show min l k-1≤2^a by omega)
      have m2 : (T:ℤ)≤2^a := by exact_mod_cast hT
      constructor <;> linarith [Int.natCast_nonneg T,Int.natCast_nonneg (min l k-1)]
    show ((Q/4 : ℕ) : ℤ)*(geZ W _).eval v=_
    rw [eval_geZ v _ hr]
    simp only [WExp.eval,h0]
    have hl' : 1≤min l k := le_min (by omega) hk0
    rw [ite_eq_right (by
      intro h
      apply hc
      omega)]
    simp

theorem numE_eval {T t N : ℕ} (v : ℕ → ℤ) (h0 : v 0=T) (h1 : v 1=t) (h2 : v 2=N) (hk0 : 0<k) (hT : T≤2^a)
    (hk : k≤2^a) (hW : a+1<W) (j : ℕ) : (numE Q k W j).eval v=numK Q k T t N j := by
  unfold numE numK
  split_ifs
  · exact h1
  · exact h2
  · exact cE_eval v h0 hk0 hT hk hW _

theorem fldE_eval {T : ℕ} (v : ℕ → ℤ) (h0 : v 0=T) (hk0 : 0<k) (hT : T≤2^a) (hk : k≤2^a) (hW : a+1<W)
    (u : ℕ) : (fldE Q k d W u).eval v=(fldK Q k d T (u/3) (u%3) : ℤ) := by
  unfold fldE fldK
  split_ifs
  · exact cE_eval v h0 hk0 hT hk hW _
  · exact cE_eval v h0 hk0 hT hk hW _
  · rfl
  · rfl

theorem prog_length : (prog Q k d W).length=4*d+6 := by
  simp [prog]; ring

/-- **The numerals and fields.** On the three input words `T`, `t`, `N`, the let-program puts
numeral `j` (`numK`) on output word `j` and field `j` of label `l` (`fldK`) on output word
`d + 3 + (3 l + j)`, with an explicit gate budget. -/
theorem table {T t N : ℕ} (hk0 : 0<k) (hk : k≤d) (ha : 1≤a) (hW : a*8<W-1) (hQ : Q≤2^a) (hd : d≤2^a)
    (hT : T≤2^a) (ht : t≤2^a) (hN : N≤2^a) :
    let v : ℕ → ℤ := fun u => if u=0 then (T:ℤ) else if u=1 then (t:ℤ) else (N:ℤ)
    let m := run (inBits W 3 v) (3*W) (gatesT Q k d W)
    WF (3*W) (gatesT Q k d W) ∧ (gatesT Q k d W).length≤2+6*W^2*(7*(4*d+6)) ∧
      (∀ j<d+3, Holds m (regT Q k d W j) W (numK Q k T t N j)) ∧
      ∀ l≤d, ∀ j<3, Holds m (regT Q k d W (d+3+(3*l+j))) W (fldK Q k d T l j : ℤ) := by
  intro v m
  have h0 : v 0=T := rfl
  have h1 : v 1=t := rfl
  have h2 : v 2=N := rfl
  have hka : k≤2^a := hk.trans hd
  have hv : ∀ u<3, (fun u => (v u).natAbs) u≤2^a := by
    intro u hu
    rcases (show u=0 ∨ u=1 ∨ u=2 by omega) with rfl|rfl|rfl
    · simp only [h0,Int.natAbs_natCast]; exact hT
    · simp only [h1,Int.natAbs_natCast]; exact ht
    · simp only [h2,Int.natAbs_natCast]; exact hN
  have ok (e : WExp) (he : e∈prog Q k d W) :
      e.CBd (fun u => (v u).natAbs) a ∧ e.size≤7 ∧ e.VarsLt 3 := by
    rcases List.mem_append.mp he with h|h <;> obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
    · exact numE_ok hv hQ hka j
    · exact fldE_ok (hv 0 (by norm_num)) hQ hka j
  have blk : BlkOK (prog Q k d W) 3 := fun e he => (ok e he).2.2
  have all (e : WExp) (he : e∈prog Q k d W) : e.AllIn W v := by
    obtain ⟨c,s,_⟩ := ok e he
    exact allIn_crude ha c (lt_of_le_of_lt (Nat.mul_le_mul_left a (by omega : e.size+1≤8)) hW)
  have pw : 2^a<2^(W-1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hin : ∀ u<3, InRange W (v u) := by
    intro u hu
    refine inRange_of_abs (m:=2^a) ?_ pw
    rw [Int.abs_eq_natAbs]; exact_mod_cast hv u hu
  obtain ⟨wf,vals,len⟩ := letCirc_spec (by omega : 1≤W) blk.letsOK v hin
    (LetsIn_block W _ v 3 blk all)
  have plen := prog_length (Q:=Q) (k:=k) (d:=d) (W:=W)
  have atJ (j : ℕ) (hj : j<(prog Q k d W).length) :
      Holds m (regT Q k d W j) W ((prog Q k d W)[j].eval v) := by
    have value := vals (3+j) (by omega)
    rw [letsEval_block _ _ _ blk,bEnv_at _ _ _ _ hj] at value
    exact value
  have size : letsSize (prog Q k d W)≤7*(4*d+6) := by
    rw [letsSize_eq,←plen]
    have := List.sum_le_length_nsmul ((prog Q k d W).map WExp.size) 7 (by
      intro x hx
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hx
      exact (ok e he).2.1)
    simpa [Nat.mul_comm] using this
  refine ⟨wf,len.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ size) _),?_,?_⟩
  · intro j hj
    have hj' : j<(prog Q k d W).length := by omega
    have e : (prog Q k d W)[j]=numE Q k W j := by
      have h2 : (prog Q k d W)[j]?=some (numE Q k W j) := by
        rw [prog,List.getElem?_append_left (by simp; omega)]
        simp [show j<d+3 by omega]
      rw [List.getElem?_eq_getElem hj'] at h2
      exact Option.some.inj h2
    have := atJ j hj'
    rw [e,numE_eval v h0 h1 h2 hk0 hT hka (by omega)] at this
    exact this
  · intro l hl j hj
    have hj' : d+3+(3*l+j)<(prog Q k d W).length := by omega
    have e : (prog Q k d W)[d+3+(3*l+j)]=fldE Q k d W (3*l+j) := by
      have h2 : (prog Q k d W)[d+3+(3*l+j)]?=some (fldE Q k d W (3*l+j)) := by
        rw [prog,List.getElem?_append_right (by simp)]
        simp [show 3*l+j<3*(d+1) by omega]
      rw [List.getElem?_eq_getElem hj'] at h2
      exact Option.some.inj h2
    have := atJ _ hj'
    rw [e,fldE_eval v h0 hk0 hT hka (by omega)] at this
    have q1 : (3*l+j)/3=l := by omega
    have q2 : (3*l+j)%3=j := by omega
    rw [q1,q2] at this
    exact this
end TableProofs

end LinearQuerySynthesis.RandomSubcubic.RecordColumnKept

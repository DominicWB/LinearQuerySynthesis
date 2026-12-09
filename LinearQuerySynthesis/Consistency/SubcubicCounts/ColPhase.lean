import LinearQuerySynthesis.RandomSubcubic.RecordColumnLiveFloors
import LinearQuerySynthesis.RandomSubcubic.RecordColumnRead
import LinearQuerySynthesis.RandomSubcubic.RecordTerminalStack

/-! Definitions and lemmas for `LinearQuerySynthesis.Consistency.SubcubicCounts.ColPhase` (`bisect_zero`, `angleFloor_zero`, `negE`, `negOp`, `neg_circuit`, `Wp`, ...). -/
namespace LinearQuerySynthesis.RandomSubcubic.ColumnWords
open SLC Exec FbC TermS WiredProduct RecordTerminalJobs RecordColumnMass

/-! ### The phase residue of zero -/

theorem bisect_zero (prec b : ℕ) : ∀ j, bisect prec b j 0 = 2^j-1
  | 0 => rfl
  | j+1 => by
    have h0 : (0:QC) * star (rootQ prec (b-j)) = 0 := QC.ext (by simp) (by simp)
    simp only [bisect,h0,bisect_zero prec b j]
    rw [ite_eq_left (show (0:ℚ) ≤ (0:QC).im from le_rfl)]
    have := Nat.one_le_two_pow (n:=j)
    rw [pow_succ]; omega

theorem angleFloor_zero (prec b : ℕ) (hb : 2 ≤ b) : angleFloor prec b 0 = 2^b-1 := by
  have q : quadrant (0:QC) = 3 := by simp [quadrant]
  have r : rotQuad 3 (0:QC) = 0 := QC.ext (by simp [rotQuad,rotNegI]) (by simp [rotQuad,rotNegI])
  rw [angleFloor,q,r,bisect_zero]
  obtain ⟨c,rfl⟩ : ∃ c, b=c+2 := ⟨b-2,by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [show (2:ℕ)^(c+2)=4*2^c by ring]
  have := Nat.one_le_two_pow (n:=c)
  omega


/-! ### Negation of a live word -/

def negE : List WExp := [.sub (.cst 0) (.var 0)]

/-- One-input module `v ↦ -v` at width `W`. -/
def negOp (W : ℕ) : Op :=
  ⟨W,1,wcirc W 1 (letsProg 1 negE),fun _ => wout W 1 (letsProg 1 negE) (letsReg 1 negE 1)⟩

theorem neg_circuit {W : ℕ} (hW : 1 ≤ W) (v : ℕ → ℤ) (h0 : InRange W (v 0)) (h1 : InRange W (-v 0)) :
    WF (1*W) (negOp W).code ∧ (negOp W).code.length ≤ 2+6*W^2*2 ∧
    Holds (run (inBits W 1 v) (1*W) (negOp W).code) ((negOp W).refs 0) W (-v 0) := by
  have ok : LetsOK negE 1 := by
    intro j hj
    have : j=0 := by simp [negE] at hj; omega
    subst this
    simp [negE,WExp.VarsLt]
  have zr : InRange W 0 := ⟨by have : (0:ℤ)<2^(W-1) := by positivity
                               omega,by positivity⟩
  have lin : LetsIn W negE v 1 := by
    simp only [negE,LetsIn,WExp.AllIn,and_true]
    exact ⟨zr,h0,by simpa [WExp.eval] using h1⟩
  obtain ⟨wf,val,len⟩ := letCirc_spec hW ok v (fun i hi => by rw [show i=0 by omega]; exact h0) lin
  refine ⟨wf,len.trans (by simp [letsSize,negE,WExp.size]),?_⟩
  have hv := val 1 (by simp [negE])
  have e : letsEval negE v 1 1 = -v 0 := by simp [letsEval,negE,WExp.eval]
  rw [e] at hv
  exact hv

/-! ### The column phases on live pins -/

/-- The working width of the angle module for inputs of width `w`. -/
abbrev Wp (w prec bB : ℕ) := WiredTerminalPhase.width w prec bB

section
variable (L k w prec bB base zp : ℕ) (r : ℕ → Fin k → ℕ → List ℕ)

/-- The live real/imaginary words of every label, widened to the angle width. -/
def inPins (u : ℕ) := WiredScreen.resize (ports L k w zp r u) (Wp w prec bB)
/-- Negate every imaginary part. -/
def negG := (negOp (Wp w prec bB)).jobs base (fun j _ => inPins L k w prec bB zp r (2*j+1)) (dim L k)
def mid := base+dim L k*(negOp (Wp w prec bB)).size
/-- Angle inputs: real part, negated imaginary part. -/
def phIn (u : ℕ) := if u%2=0 then inPins L k w prec bB zp r u
  else (negOp (Wp w prec bB)).out (base+(u/2)*(negOp (Wp w prec bB)).size) 0
def phG := (phases w prec bB).jobs (mid L k w prec bB base) (fun j q => phIn L k w prec bB base zp r (2*j+q)) (dim L k)
def gates := negG L k w prec bB base zp r ++ phG L k w prec bB base zp r
/-- The phase residue pins of label `t`. -/
def pins (t : ℕ) := (phases w prec bB).out (mid L k w prec bB base+t*(phases w prec bB).size) 0
def cost := dim L k*(Wp w prec bB+(2+6*(Wp w prec bB)^2*2)+1)+
  dim L k*(2*Wp w prec bB+(2+6*(Wp w prec bB)^2*(AngC.nA bB*(3*bB+20)))+1)
end

/-- The conjugate inputs: real parts kept, imaginary parts negated. -/
def conjV (v : ℕ → ℤ) (u : ℕ) : ℤ := if u%2=0 then v u else -v u

private theorem part_fraction {s k : ℕ} (b : ℕ) (Z X : QArr s s) (C : QArr s k) (i : Fin s)
    (j : ℕ) (a : Fin k) (q : ℕ) : ((partZ b Z X C i j a q:ℤ):ℚ)/2^b =
    part q ((colRow b Z X C i (j+1)).get 0 a) := by
  apply div_eq_iff (by positivity : (2:ℚ)^b≠0) |>.mpr
  apply Exec.numQ_eq
  unfold colRow pathOut
  rw [QArr.get_ofMat]
  unfold rndM part rndC
  split <;> exact den_rndQ_dvd _ _


/-- The angle of the conjugated live words of label `t` is the record phase `colPhQ`. -/
theorem phase_value {s k L b prec bB : ℕ} (hb : 1 ≤ bB) (Zt X : QArr s s) (C : QArr s k) (i : Fin s)
    (t : Fin (dim L k)) :
    angleIdx prec bB (Z (conjV (values L b Zt X C i)) b t.val) =
      colPhQ prec bB b Zt X C i (atLabel L k t) := by
  have c0 : conjV (values L b Zt X C i) (2*t.val) = values L b Zt X C i (2*t.val) := by
    simp [conjV]
  have c1 : conjV (values L b Zt X C i) (2*t.val+1) = -values L b Zt X C i (2*t.val+1) := by
    simp [conjV,Nat.add_mod]
  have v0 : values L b Zt X C i (2*t.val) = if (atLabel L k t).1.val=0 then 0
      else partZ b Zt X C i ((atLabel L k t).1.val-1) (atLabel L k t).2 0 :=
    select_at L k 0 (partZ b Zt X C i) t 0 (by decide)
  have v1 : values L b Zt X C i (2*t.val+1) = if (atLabel L k t).1.val=0 then 0
      else partZ b Zt X C i ((atLabel L k t).1.val-1) (atLabel L k t).2 1 :=
    select_at L k 0 (partZ b Zt X C i) t 1 (by decide)
  unfold Z colPhQ
  rw [c0,c1,v0,v1]
  by_cases hz : (atLabel L k t).1.val=0
  · simp only [ite_eq_left hz]
    convert _root_.LinearQuerySynthesis.RandomSubcubic.RecordTerminalColumn.zero_angle prec bB hb using 2
    exact QC.ext (by simp) (by simp)
  · simp only [ite_eq_right hz]
    have eq : (atLabel L k t).1.val-1+1=(atLabel L k t).1.val := by omega
    congr 1
    apply QC.ext
    · simp only [QC.star_re]
      rw [part_fraction,eq]
      simp [part]
    · simp only [QC.star_im]
      rw [Int.cast_neg,neg_div,part_fraction,eq]
      simp [part]

theorem phase_lt {s k L b prec bB : ℕ} (Zt X : QArr s s) (C : QArr s k) (i : Fin s)
    (ma : Fin (L+1) × Fin k) : colPhQ prec bB b Zt X C i ma < 2^bB := by
  unfold colPhQ angleIdx
  split
  · exact Nat.two_pow_pos _
  · exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem width_gt (w prec bB : ℕ) : w < Wp w prec bB - 1 ∧ bB < Wp w prec bB - 1 ∧ 1 ≤ Wp w prec bB := by
  unfold Wp WiredTerminalPhase.width
  have : bB+1 ≤ (prec+3)*(bB+1) := Nat.le_mul_of_pos_left _ (by omega)
  omega

/-- **Column phases on live pins (P4, phases).** From live ports of the path outputs (the same
hypothesis as `RecordColumnMass.floors`), one gate list leaves the phase residue
`colPhQ prec bB b Z X C i (atLabel L k t)` of every label `t` of the internal-column record. -/
theorem column_phases {s k L b w prec bB base zp : ℕ} {x : Mem} {Zt X : QArr s s}
    {C : QArr s k} {i : Fin s} (hw : 1≤w) (hp : 7≤prec) (hb : 1≤bB) (hz : zp<base) (zv : x zp=0)
    (r : ℕ → Fin k → ℕ → List ℕ)
    (H : ∀ j<L,∀ a q,q<2 → Holds x (r j a q) w (partZ b Zt X C i j a q) ∧
      Below base (r j a q) ∧ InRange w (partZ b Zt X C i j a q)) :
    let G := gates L k w prec bB base zp r
    WF base G ∧ G.length≤cost L k w prec bB ∧
      ∀ t : Fin (dim L k), let ps := pins L k w prec bB base t.val
        let v : ℤ := colPhQ prec bB b Zt X C i (atLabel L k t)
        Holds (run x base G) ps (Wp w prec bB) v ∧ Below (base+G.length) ps ∧ InRange (Wp w prec bB) v := by
  obtain ⟨wv,bv,hV⟩ := width_gt w prec bB
  have port := RecordColumnMass.spec (L:=L) hz zv r H
  have p1 : (2:ℤ)^(w-1) ≤ 2^w := by exact_mod_cast Nat.pow_le_pow_right (by decide) (by omega)
  -- every live word is small
  have small (u) (hu : u<2*dim L k) : (values L b Zt X C i u).natAbs≤2^w := by
    obtain ⟨lo,hi⟩ := (port u hu).2.2
    have a : |values L b Zt X C i u| ≤ (2:ℤ)^w := abs_le.mpr ⟨by linarith,by linarith⟩
    rw [Int.abs_eq_natAbs] at a
    exact_mod_cast a
  have inV (u : ℤ) (m : ℕ) (hu : u.natAbs≤2^m) (hm : m<Wp w prec bB-1) : InRange (Wp w prec bB) u :=
    WExp.inRange_of_abs (m:=2^m) (by rw [Int.abs_eq_natAbs]; exact_mod_cast hu)
      (Nat.pow_lt_pow_right (by decide) hm)
  have inp (u) (hu : u<2*dim L k) : Holds x (inPins L k w prec bB zp r u) (Wp w prec bB)
      (values L b Zt X C i u) ∧ Below base (inPins L k w prec bB zp r u) :=
    WiredScreen.resize_port x ⟨(port u hu).1,(port u hu).2.1⟩ hw (port u hu).2.2 _
  have nc (a : ℤ) (ha : a.natAbs≤2^w) := neg_circuit (W:=Wp w prec bB) hV (fun _ => a)
    (inV a w ha wv) (inV (-a) w (by rw [Int.natAbs_neg]; exact ha) wv)
  -- negations
  obtain ⟨nwf,nlen,nval⟩ := (negOp (Wp w prec bB)).exec base (dim L k) 1 x
    (fun j _ => inPins L k w prec bB zp r (2*j+1)) (fun j _ => values L b Zt X C i (2*j+1))
    (fun j _ => -values L b Zt X C i (2*j+1)) (by show 0<Wp w prec bB; omega)
    (nc 0 (by simp)).1
    (fun j hj q hq => inp _ (by omega))
    (fun j hj q hq => by
      obtain rfl : q=0 := by omega
      exact (nc _ (small _ (by omega))).2.2)
  change WF base (negG L k w prec bB base zp r) at nwf
  change (negG L k w prec bB base zp r).length=dim L k*(negOp (Wp w prec bB)).size at nlen
  have midEq : base+(negG L k w prec bB base zp r).length=mid L k w prec bB base := by rw [nlen]; rfl
  -- angle inputs
  have angIn (u) (hu : u<2*dim L k) : Holds (run x base (negG L k w prec bB base zp r))
      (phIn L k w prec bB base zp r u) (WiredTerminalPhase.width w prec bB)
      (conjV (values L b Zt X C i) u) ∧ Below (mid L k w prec bB base) (phIn L k w prec bB base zp r u) := by
    by_cases e : u%2=0
    · rw [phIn,conjV,ite_eq_left e,ite_eq_left e]
      obtain ⟨h,bd⟩ := inp u hu
      exact ⟨h.run bd _,bd.mono (by rw [←midEq]; exact Nat.le_add_right ..)⟩
    · rw [phIn,conjV,ite_eq_right e,ite_eq_right e]
      obtain ⟨h,bd⟩ := nval (u/2) (by omega) 0 (by decide)
      rw [show 2*(u/2)+1=u by omega] at h
      exact ⟨h,bd.mono midEq.le⟩
  have angSmall (u) (hu : u<2*dim L k) : (conjV (values L b Zt X C i) u).natAbs≤2^w := by
    unfold conjV; split
    · exact small u hu
    · rw [Int.natAbs_neg]; exact small u hu
  obtain ⟨pwf,plen,pval⟩ := terminal_phases (d:=dim L k) (E:=b) (base:=mid L k w prec bB base)
    (run x base (negG L k w prec bB base zp r)) (phIn L k w prec bB base zp r)
    (conjV (values L b Zt X C i)) hp hb angSmall angIn
  change WF (mid L k w prec bB base) (phG L k w prec bB base zp r) at pwf
  change (phG L k w prec bB base zp r).length≤_ at plen
  have glen : (gates L k w prec bB base zp r).length=(negG L k w prec bB base zp r).length+
      (phG L k w prec bB base zp r).length := List.length_append ..
  refine ⟨WF_append nwf (by rw [midEq]; exact pwf),?_,?_⟩
  · rw [glen,nlen]
    refine Nat.add_le_add (Nat.mul_le_mul_left _ ?_) plen
    have := (nc 0 (by simp)).2.1
    show 1*Wp w prec bB+(negOp (Wp w prec bB)).code.length+1 ≤ Wp w prec bB+(2+6*(Wp w prec bB)^2*2)+1
    omega
  · intro t ps v
    obtain ⟨h,bd⟩ := pval t.val t.isLt
    rw [phase_value hb] at h
    refine ⟨?_,?_,?_⟩
    · show Holds (run x base (negG L k w prec bB base zp r++phG L k w prec bB base zp r)) _ _ _
      rw [run_append,midEq]; exact h
    · show Below (base+(gates L k w prec bB base zp r).length) _
      rw [glen,←Nat.add_assoc,midEq]; exact bd
    · show InRange (Wp w prec bB) ((colPhQ prec bB b Zt X C i (atLabel L k t) : ℕ) : ℤ)
      exact inV _ bB (by rw [Int.natAbs_natCast]; exact (phase_lt (b:=b) Zt X C i (atLabel L k t)).le) bv

end LinearQuerySynthesis.RandomSubcubic.ColumnWords

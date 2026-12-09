import LinearQuerySynthesis.RandomSubcubic.WiredChain
import LinearQuerySynthesis.RandomSubcubic.RecordTerminalIndex

/-! Read a row of *live* binary words, including the terminal failure label,
by an actual binary selection tree. The size depends on the label count,
not on the offset-grid or label-register cardinalities. No table entry
or address value is consulted by the gate-list constructor. -/
namespace LinearQuerySynthesis.RandomSubcubic.RecordTerminalTable
open SLC WiredProduct WiredChain Refined.XC
set_option maxHeartbeats 1200000

def bits (v : Mem) (p : List ℕ) := p.map v

theorem same {x y : Mem} {u v : List ℕ} (len : u.length=v.length) (h : numW x u=numW y v) :
    bits x u=bits y v := by
  induction u generalizing v with
  | nil => cases v <;> simp_all [bits]
  | cons i is ih =>
    cases v with
    | nil => simp at len
    | cons j js =>
      have hi := ZMod.val_lt (x i)
      have hj := ZMod.val_lt (y j)
      simp only [numW] at h
      have hz : (x i).val=(y j).val := by omega
      exact List.cons_eq_cons.mpr ⟨ZMod.val_injective 2 hz,ih (by simpa using len) (by omega)⟩

def emit (b : ℕ) (row : ℕ → List ℕ) : List ℕ → Circuit
  | [] => ⟨[],row 0⟩
  | z::zs =>
    let e := emit b (fun i => row (2*i)) zs
    let n := b+e.code.length
    let o := emit n (fun i => row (2*i+1)) zs
    let m := n+o.code.length
    ⟨e.code++(o.code++muxW m z o.out e.out),muxOut m o.out e.out⟩

theorem preserved {v : Mem} {b : ℕ} (gs : List Gt) {pins : List ℕ} (h : Below b pins) :
    bits (run v b gs) pins=bits v pins := List.map_congr_left (fun i hi => run_lt v b gs (h i hi))

theorem circuit (v : Mem) (as : List ℕ) (b w : ℕ) (row : ℕ → List ℕ)
    (src : Below b as)
    (table : ∀ i<2^as.length, Below b (row i) ∧ (row i).length=w) :
    let c := emit b row as
    CircuitOK b w c ∧ c.code.length=3*w*(2^as.length-1) ∧
      evaluate b c v=bits v (row (numW v as)) := by
  induction as generalizing b v row with
  | nil =>
    obtain ⟨h,l⟩ := table 0 (by simp)
    exact ⟨⟨(fun i hi => by simp [emit] at hi),by simpa [emit] using h,l⟩,by simp [emit],rfl⟩
  | cons z zs ih =>
    have zb := src z (by simp)
    have bounds : Below b zs := fun i hi => src i (by simp [hi])
    have ar (i) (h:i<2^zs.length) : 2*i+1<2^(z::zs).length := by
      rw [List.length_cons,pow_succ];omega
    let e := emit b (fun i => row (2*i)) zs
    let n := b+e.code.length
    let u := run v b e.code
    let o := emit n (fun i => row (2*i+1)) zs
    let m := n+o.code.length
    have even := ih v b (fun i => row (2*i)) bounds (fun i hi => table _ (by have := ar i hi;omega))
    change CircuitOK b w e ∧ e.code.length=_ ∧ evaluate b e v=_ at even
    have bn : b≤n := Nat.le_add_right .. 
    have nm : n≤m := Nat.le_add_right ..
    have odd := ih u n (fun i => row (2*i+1)) (bounds.mono bn) (fun i hi =>
      ⟨(table _ (ar i hi)).1.mono bn,(table _ (ar i hi)).2⟩)
    change CircuitOK n w o ∧ o.code.length=_ ∧ evaluate n o u=_ at odd
    have lens := odd.1.width.trans even.1.width.symm
    have qlen := muxW_length m z o.out e.out lens
    have outlen := muxOut_length m o.out e.out lens
    have body : (e.code++(o.code++muxW m z o.out e.out)).length=e.code.length+o.code.length+3*w := by
      rw [List.length_append,List.length_append,qlen,odd.1.width];omega
    have wf := WF_append even.1.wf (WF_append odd.1.wf
      (muxW_WF _ _ _ _ lens odd.1.live (even.1.live.mono nm) (zb.trans_le (bn.trans nm))))
    refine ⟨⟨wf,?_,outlen.trans odd.1.width⟩,?_,?_⟩
    · intro j hj; have hh := (muxOut_bound m o.out e.out j hj).2
      change j<b+(e.code++(o.code++muxW m z o.out e.out)).length
      rw [body];rw [odd.1.width] at hh; dsimp only [m,n] at hh;omega
    · change (e.code++(o.code++muxW m z o.out e.out)).length=_
      rw [body,even.2.1,odd.2.1,List.length_cons,pow_succ]
      have p := Nat.one_le_two_pow (n:=zs.length)
      generalize 2^zs.length=t at p ⊢
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le p
      simp only [Nat.add_sub_cancel_left]; have eq : (1+j)*2-1=j+j+1 := by omega
      rw [eq];ring
    · let q := run u n o.code
      have mm := muxW_spec q m z o.out e.out lens odd.1.live (even.1.live.mono nm) (zb.trans_le (bn.trans nm))
      have ze : u z=v z := run_lt _ _ _ zb
      have zo : q z=u z := run_lt _ _ _ (zb.trans_le bn)
      change bits (run v b (e.code++(o.code++muxW m z o.out e.out))) (muxOut m o.out e.out)=_
      rw [run_append,run_append]
      have tz : numW u zs=numW v zs := numW_run v e.code bounds
      have oddV : bits q o.out=bits v (row (2*numW v zs+1)) := by
        change evaluate n o u=_
        rw [odd.2.2,tz]
        exact preserved e.code (table _ (ar _ (numW_lt v zs))).1
      have evenV : bits q e.out=bits v (row (2*numW v zs)) :=
        (preserved o.code even.1.live).trans even.2.2
      rw [zo,ze] at mm
      by_cases yes : v z=1
      · rw [ite_eq_left yes] at mm
        have ix : numW v (z::zs)=2*numW v zs+1 := by simp [numW,yes,Nat.add_comm];decide
        rw [ix];exact (same outlen mm).trans oddV
      · rw [ite_eq_right yes] at mm
        have zz : v z=0 := by
          have heq : (1:ZMod 2).val=1 := by decide
          have h:=ZMod.val_lt (v z)
          have ne : (v z).val≠1 := fun eq => yes (ZMod.val_injective 2 (eq.trans heq.symm))
          apply ZMod.val_injective 2
          change (v z).val=0;omega
        have ix : numW v (z::zs)=2*numW v zs := by simp [numW,zz]
        rw [ix];exact (same (outlen.trans lens) mm).trans evenV

/-- The two possible queried rows are at most d, so padded selection needs
fewer than 2(d+1) raw slots (also for the singleton table). -/
theorem pad (d : ℕ) : d<2^(Nat.clog 2 (d+1)) ∧ 2^(Nat.clog 2 (d+1))<2*(d+1) := by
  have lo := Nat.le_pow_clog (by decide : 1<2) (d+1)
  constructor
  · omega
  · by_cases h : Nat.clog 2 (d+1)=0
    · rw [h];simp;omega
    have under : 2^(Nat.clog 2 (d+1)-1)<d+1 :=
      Nat.pow_lt_of_lt_clog (by omega)
    have e : Nat.clog 2 (d+1)=(Nat.clog 2 (d+1)-1)+1 := by omega
    conv_lhs => rw [e,pow_succ]
    omega

end LinearQuerySynthesis.RandomSubcubic.RecordTerminalTable

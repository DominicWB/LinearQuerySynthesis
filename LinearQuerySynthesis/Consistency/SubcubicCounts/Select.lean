import LinearQuerySynthesis.RandomSubcubic.RecordTerminalTable
import LinearQuerySynthesis.RandomSubcubic.RecordTerminalJobs

/-!
* `mux_map`: the package's word multiplexer `SLC.muxW` in map form.
* `holds_flag`: the low pin of a word holding `0` or `1` is the flag.
* `clampOp`, `clamp`: one let-program on the target number `u` (one live word) computes the
  internal flag `[k ≤ u < k+s]` and the clamped internal index (`u - k` on internal targets,
  `0` otherwise), so that the internal-column block always receives an index in `Fin s`.
-/
namespace LinearQuerySynthesis.RandomSubcubic.ColumnSelect
open SLC SLC.WExp Exec WiredProduct RecordTerminalJobs

/-! ### Multiplexer and flags -/

/-- **The word multiplexer, map form**: `as` if the control wire is `1`, `bs` otherwise. -/
theorem mux_map (w : Mem) (k c : ℕ) (as bs : List ℕ) (hl : as.length=bs.length)
    (ha : Below k as) (hb : Below k bs) (hc : c<k) :
    (muxOut k as bs).map (run w k (muxW k c as bs)) = if w c=1 then as.map w else bs.map w := by
  have h := muxW_spec w k c as bs hl ha hb hc
  have len : (muxOut k as bs).length=as.length := Refined.XC.muxOut_length k as bs hl
  by_cases hc1 : w c=1
  · rw [ite_eq_left hc1] at h ⊢
    exact RecordTerminalTable.same len h
  · rw [ite_eq_right hc1] at h ⊢
    exact RecordTerminalTable.same (len.trans hl) h

/-- The low pin of a word holding `0` or `1`. -/
theorem holds_flag {w : Mem} {ws : List ℕ} {W : ℕ} {f : ℤ} (h : Holds w ws W f) (hW : 1≤W)
    (hf : f=0 ∨ f=1) : (w (ws.getD 0 0)=1 ↔ f=1) := by
  obtain ⟨len,num⟩ := h
  cases ws with
  | nil => simp at len; omega
  | cons a rest =>
    simp only [List.getD_cons_zero]
    simp only [numW] at num
    have hv := ZMod.val_lt (w a)
    have p2 : (2:ℤ)≤2^W := by
      have := pow_le_pow_right₀ (by norm_num : (1:ℤ)≤2) hW
      simpa using this
    have fm : f%2^W=f := Int.emod_eq_of_lt (by omega) (by omega)
    rw [fm] at num
    have key : ∀ z : ZMod 2, z=1 ↔ z.val=1 := by decide
    rw [key]
    push_cast at num
    omega

/-! ### The clamp program -/

section Clamp
variable (k s M : ℕ)

/-- `u - k` for the target number `u` (variable 0). -/
def aE : WExp := sub (var 0) (cst k)
/-- The internal flag `[0 ≤ u-k] [u-k < s]`. -/
def fE : WExp := mul (add (cst 1) (sar (aE k) M)) (sub (cst 0) (sar (sub (aE k) (cst s)) M))
/-- The clamped index `(u-k) [k ≤ u < k+s]`. -/
def rE : WExp := mul (aE k) (fE k s M)
/-- The program: variable 1 is the flag, variable 2 the clamped index. -/
def prog : List WExp := [fE k s M,rE k s M]

/-- The clamp module at width `W` (one input word). -/
def clampOp (W : ℕ) : Op :=
  ⟨W,1,wcirc W 1 (letsProg 1 (prog k s M)),fun j => wout W 1 (letsProg 1 (prog k s M)) (letsReg 1 (prog k s M) j)⟩
end Clamp

theorem sar_neg {a : ℤ} {P : ℤ} (hP : 0<P) (h1 : -P≤a) (h2 : a<0) : a/P=-1 := by
  have := (Int.ediv_emod_unique (a:=a) (b:=P) (r:=a+P) (q:=-1) hP).mpr ⟨by ring,by omega,by omega⟩
  exact this.1

theorem sar_nonneg {a : ℤ} {P : ℤ} (h1 : 0≤a) (h2 : a<P) : a/P=0 := Int.ediv_eq_zero_of_lt h1 h2

/-- The values of the clamp program. -/
theorem clamp_eval (k s M u : ℕ) (hu : u<2^M) (hks : k+s≤2^M) (v : ℕ → ℤ) (hv : v 0=u) :
    (fE k s M).eval v=(if k≤u ∧ u<k+s then 1 else 0) ∧
      (rE k s M).eval v=(if k≤u ∧ u<k+s then ((u-k : ℕ):ℤ) else 0) := by
  have hP : (0:ℤ)<2^M := by positivity
  have hu' : (u:ℤ)<2^M := by exact_mod_cast hu
  have hks' : (k:ℤ)+s≤2^M := by exact_mod_cast hks
  have s1 : ((u:ℤ)-k)/2^M=if u<k then -1 else 0 := by
    split_ifs with h
    · exact sar_neg hP (by omega) (by omega)
    · exact sar_nonneg (by omega) (by omega)
  have s2 : ((u:ℤ)-k-s)/2^M=if u<k+s then -1 else 0 := by
    split_ifs with h
    · exact sar_neg hP (by omega) (by omega)
    · exact sar_nonneg (by omega) (by omega)
  simp only [fE,rE,aE,WExp.eval,hv,s1,s2]
  by_cases h1 : u<k
  · simp only [ite_eq_left h1,ite_eq_left (show u<k+s by omega),show ¬(k≤u ∧ u<k+s) by omega,ite_false]
    norm_num
  · by_cases h2 : u<k+s
    · simp only [ite_eq_right h1,show (k≤u ∧ u<k+s) by omega,ite_true]
      push_cast [show k≤u by omega]
      norm_num
    · simp only [ite_eq_right h1,ite_eq_right h2,show ¬(k≤u ∧ u<k+s) by omega,ite_false]
      norm_num

/-- **The clamp module.** On one live word holding the target number `u < 2^M` (with
`k + s ≤ 2^M`), one gate list leaves the internal flag `[k ≤ u < k+s]` on `out base 1` and the
clamped internal index on `out base 2`, both at width `M+2`. -/
theorem clamp (k s M base : ℕ) (x : Mem) (ps : List ℕ) {u : ℕ} (hu : u<2^M) (hks : k+s≤2^M)
    (h : Holds x ps (M+2) (u:ℤ)) (hb : Below base ps) :
    let O := clampOp k s M (M+2)
    let G := O.jobs base (fun _ _ => ps) 1
    WF base G ∧ G.length=O.size ∧
      Holds (run x base G) (O.out base 1) (M+2) (if k≤u ∧ u<k+s then 1 else 0) ∧
      Below (base+G.length) (O.out base 1) ∧
      Holds (run x base G) (O.out base 2) (M+2) (((if k≤u ∧ u<k+s then u-k else 0 : ℕ)):ℤ) ∧
      Below (base+G.length) (O.out base 2) := by
  intro O G
  have hP : (0:ℤ)<2^M := by positivity
  have hu' : (u:ℤ)<2^M := by exact_mod_cast hu
  have hks' : (k:ℤ)+s≤2^M := by exact_mod_cast hks
  have hW : (2:ℤ)^(M+2-1)=2*2^M := by rw [show M+2-1=M+1 by omega,pow_succ]; ring
  have inR {y : ℤ} (lo : -(2^M)≤y) (hi : y<2^M) : InRange (M+2) y := by
    unfold InRange; rw [hW]; constructor <;> linarith
  let v : ℕ → ℤ := fun _ => (u:ℤ)
  have ok : LetsOK (prog k s M) 1 := by
    intro j hj
    have : j=0 ∨ j=1 := by simp [prog] at hj; omega
    rcases this with rfl|rfl <;> simp [prog,fE,rE,aE,WExp.VarsLt]
  have ev := clamp_eval k s M u hu hks v rfl
  have hin : LetsIn (M+2) (prog k s M) v 1 := by
    have s1 : ((u:ℤ)-k)/2^M=if u<k then -1 else 0 := by
      split_ifs with h
      · exact sar_neg hP (by omega) (by omega)
      · exact sar_nonneg (by omega) (by omega)
    have s2 : ((u:ℤ)-k-s)/2^M=if u<k+s then -1 else 0 := by
      split_ifs with h
      · exact sar_neg hP (by omega) (by omega)
      · exact sar_nonneg (by omega) (by omega)
    have up (y : ℤ) : Function.update v 1 y 0=(u:ℤ) := by
      rw [Function.update_of_ne (by omega)]
    have v0 : v 0=(u:ℤ) := rfl
    by_cases h1 : u<k <;> by_cases h2 : u<k+s <;>
      simp only [prog,LetsIn,fE,rE,aE,WExp.AllIn,WExp.eval,up,v0,and_true,s1,s2,h1,h2,ite_true,
        ite_false] <;> norm_num <;> (repeat' constructor) <;> (try rw [hW]) <;> omega
  obtain ⟨cwf,cval,clen⟩ := letCirc_spec (W:=M+2) (by omega) ok v
    (fun j hj => by
      obtain rfl : j=0 := by omega
      exact inR (show -(2:ℤ)^M≤(u:ℤ) by omega) hu') hin
  obtain ⟨gwf,glen,gval⟩ := O.exec base 1 3 x (fun _ _ => ps) (fun _ _ => (u:ℤ))
    (fun _ j => letsEval (prog k s M) v 1 j) (by show 0<M+2; omega) cwf
    (fun _ _ _ _ => ⟨h,hb⟩) (fun _ _ j hj => cval j (by simp [prog]; omega))
  have l1 : letsEval (prog k s M) v 1 1=if k≤u ∧ u<k+s then 1 else 0 := by
    rw [prog,letsEval_cons]; exact ev.1
  have l2 : letsEval (prog k s M) v 1 2=(((if k≤u ∧ u<k+s then u-k else 0 : ℕ)):ℤ) := by
    rw [prog,letsEval,letsEval_cons]
    have e : (rE k s M).eval (Function.update v 1 ((fE k s M).eval v))=(rE k s M).eval v := by
      simp only [rE,fE,aE,WExp.eval,Function.update_of_ne (show (0:ℕ)≠1 by omega)]
    rw [e,ev.2]
    split_ifs <;> rfl
  obtain ⟨o1,b1⟩ := gval 0 (by omega) 1 (by omega)
  obtain ⟨o2,b2⟩ := gval 0 (by omega) 2 (by omega)
  simp only [Nat.zero_mul,Nat.add_zero] at o1 b1 o2 b2
  rw [l1] at o1
  rw [l2] at o2
  exact ⟨gwf,glen.trans (by simp),o1,b1,o2,b2⟩

/-! ### Four multiplexers on one control wire -/

/-- One multiplexer inside a longer gate list: its outputs carry `as` or `bs` of the memory at the
start of the list, whatever comes before (`pre`, gates at or above `k`) or after (`post`). -/
theorem mux_at (w : Mem) (k c k' : ℕ) (pre post : List Gt) (as bs : List ℕ) (hk : k'=k+pre.length)
    (hl : as.length=bs.length) (ha : Below k as) (hb : Below k bs) (hc : c<k) :
    (muxOut k' as bs).map (run w k (pre++(muxW k' c as bs++post))) =
      if w c=1 then as.map w else bs.map w := by
  subst hk
  rw [run_append,run_append]
  have hbd : ∀ j ∈ muxOut (k+pre.length) as bs,
      j<k+pre.length+(muxW (k+pre.length) c as bs).length := by
    intro j hj
    rw [muxW_length _ _ _ _ hl]
    exact (Refined.XC.muxOut_bound _ _ _ j hj).2
  rw [List.map_congr_left (fun j hj => run_lt _ _ _ (hbd j hj))]
  rw [mux_map _ _ _ _ _ hl (ha.mono (Nat.le_add_right _ _)) (hb.mono (Nat.le_add_right _ _))
    (by omega)]
  have ea : as.map (run w k pre)=as.map w := List.map_congr_left (fun j hj => run_lt _ _ _ (ha j hj))
  have eb : bs.map (run w k pre)=bs.map w := List.map_congr_left (fun j hj => run_lt _ _ _ (hb j hj))
  rw [run_lt _ _ _ hc,ea,eb]

/-- Four word multiplexers on the control wire `c`, at `k`, `k+3K`, `k+6K`, `k+9K`. -/
def mux4 (k c K : ℕ) (a0 b0 a1 b1 a4 b4 a5 b5 : List ℕ) : List Gt :=
  muxW k c a0 b0++(muxW (k+3*K) c a1 b1++(muxW (k+6*K) c a4 b4++muxW (k+9*K) c a5 b5))

/-- **Four multiplexers.** -/
theorem mux4_spec (w : Mem) (k c K : ℕ) {a0 b0 a1 b1 a4 b4 a5 b5 : List ℕ} (hc : c<k)
    (la0 : a0.length=K) (lb0 : b0.length=K) (la1 : a1.length=K) (lb1 : b1.length=K)
    (la4 : a4.length=K) (lb4 : b4.length=K) (la5 : a5.length=K) (lb5 : b5.length=K)
    (ba0 : Below k a0) (bb0 : Below k b0) (ba1 : Below k a1) (bb1 : Below k b1)
    (ba4 : Below k a4) (bb4 : Below k b4) (ba5 : Below k a5) (bb5 : Below k b5) :
    let gs := mux4 k c K a0 b0 a1 b1 a4 b4 a5 b5
    WF k gs ∧ gs.length=12*K ∧
      (Below (k+gs.length) (muxOut k a0 b0) ∧ Below (k+gs.length) (muxOut (k+3*K) a1 b1) ∧
        Below (k+gs.length) (muxOut (k+6*K) a4 b4) ∧ Below (k+gs.length) (muxOut (k+9*K) a5 b5)) ∧
      ((muxOut k a0 b0).length=K ∧ (muxOut (k+3*K) a1 b1).length=K ∧
        (muxOut (k+6*K) a4 b4).length=K ∧ (muxOut (k+9*K) a5 b5).length=K) ∧
      (muxOut k a0 b0).map (run w k gs)=(if w c=1 then a0.map w else b0.map w) ∧
      (muxOut (k+3*K) a1 b1).map (run w k gs)=(if w c=1 then a1.map w else b1.map w) ∧
      (muxOut (k+6*K) a4 b4).map (run w k gs)=(if w c=1 then a4.map w else b4.map w) ∧
      (muxOut (k+9*K) a5 b5).map (run w k gs)=(if w c=1 then a5.map w else b5.map w) := by
  intro gs
  have l0 := muxW_length k c a0 b0 (la0.trans lb0.symm)
  have l1 := muxW_length (k+3*K) c a1 b1 (la1.trans lb1.symm)
  have l4 := muxW_length (k+6*K) c a4 b4 (la4.trans lb4.symm)
  have l5 := muxW_length (k+9*K) c a5 b5 (la5.trans lb5.symm)
  rw [la0] at l0
  rw [la1] at l1
  rw [la4] at l4
  rw [la5] at l5
  have glen : gs.length=12*K := by
    show (mux4 k c K a0 b0 a1 b1 a4 b4 a5 b5).length=_
    simp only [mux4,List.length_append,l0,l1,l4,l5]
    ring
  refine ⟨?_,glen,?_,?_,?_⟩
  · have w5 := Refined.XC.muxW_WF (k+9*K) c a5 b5 (la5.trans lb5.symm) (ba5.mono (by omega))
      (bb5.mono (by omega)) (by omega)
    have w4 := Refined.XC.muxW_WF (k+6*K) c a4 b4 (la4.trans lb4.symm) (ba4.mono (by omega))
      (bb4.mono (by omega)) (by omega)
    have w1 := Refined.XC.muxW_WF (k+3*K) c a1 b1 (la1.trans lb1.symm) (ba1.mono (by omega))
      (bb1.mono (by omega)) (by omega)
    have w0 := Refined.XC.muxW_WF k c a0 b0 (la0.trans lb0.symm) ba0 bb0 hc
    have w45 : WF (k+6*K) (muxW (k+6*K) c a4 b4++muxW (k+9*K) c a5 b5) :=
      WF_append w4 (by rw [l4,Nat.add_assoc,← Nat.add_mul]; exact w5)
    have w15 : WF (k+3*K) (muxW (k+3*K) c a1 b1++(muxW (k+6*K) c a4 b4++muxW (k+9*K) c a5 b5)) :=
      WF_append w1 (by rw [l1,Nat.add_assoc,← Nat.add_mul]; exact w45)
    exact WF_append w0 (by rw [l0]; exact w15)
  · have bd (k' : ℕ) (as bs : List ℕ) (hl : as.length=K) (hk : k'+3*K≤k+gs.length) :
        Below (k+gs.length) (muxOut k' as bs) := fun j hj => by
      have := (Refined.XC.muxOut_bound k' as bs j hj).2
      rw [hl] at this
      omega
    rw [glen] at bd ⊢
    exact ⟨bd _ _ _ la0 (by omega),bd _ _ _ la1 (by omega),bd _ _ _ la4 (by omega),
      bd _ _ _ la5 (by omega)⟩
  · exact ⟨(Refined.XC.muxOut_length _ _ _ (la0.trans lb0.symm)).trans la0,
      (Refined.XC.muxOut_length _ _ _ (la1.trans lb1.symm)).trans la1,
      (Refined.XC.muxOut_length _ _ _ (la4.trans lb4.symm)).trans la4,
      (Refined.XC.muxOut_length _ _ _ (la5.trans lb5.symm)).trans la5⟩
  · refine ⟨?_,?_,?_,?_⟩
    · exact mux_at w k c k [] _ a0 b0 (by simp) (la0.trans lb0.symm) ba0 bb0 hc
    · exact mux_at w k c (k+3*K) (muxW k c a0 b0) _ a1 b1 (by rw [l0]) (la1.trans lb1.symm)
        ba1 bb1 hc
    · have e : gs=(muxW k c a0 b0++muxW (k+3*K) c a1 b1)++(muxW (k+6*K) c a4 b4++
          (muxW (k+9*K) c a5 b5++[])) := by
        simp only [gs,mux4,List.append_assoc,List.append_nil]
      rw [e]
      exact mux_at w k c (k+6*K) _ _ a4 b4 (by simp only [List.length_append,l0,l1]; ring)
        (la4.trans lb4.symm) ba4 bb4 hc
    · have e : gs=(muxW k c a0 b0++(muxW (k+3*K) c a1 b1++muxW (k+6*K) c a4 b4))++
          (muxW (k+9*K) c a5 b5++[]) := by
        simp only [gs,mux4,List.append_assoc,List.append_nil]
      rw [e]
      exact mux_at w k c (k+9*K) _ _ a5 b5 (by simp only [List.length_append,l0,l1,l4]; ring)
        (la5.trans lb5.symm) ba5 bb5 hc

end LinearQuerySynthesis.RandomSubcubic.ColumnSelect

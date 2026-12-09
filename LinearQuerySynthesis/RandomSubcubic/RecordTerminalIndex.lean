import LinearQuerySynthesis.RandomSubcubic.WiredTerminalBounds
import LinearQuerySynthesis.FbCirc.Crude

/-! Both live terminal indices and the first-lookup enable. The first index
counts positive boundary boundaries at most the offset. This needs d comparisons,
not a table of Q offsets. The second index maps every padded bit pattern to
the failure label unless its value equals twice a valid row number. -/
namespace LinearQuerySynthesis.RandomSubcubic.RecordTerminalIndex
open SLC WExp Exec TermS WiredTerminal
set_option maxHeartbeats 1000000
def ind (P : Prop) [Decidable P] : ℤ := if P then 1 else 0
def sel {d : ℕ} (N : ℕ) := if N < 2*d ∧ N%2=0 then N/2 else d
def pop (f : ℕ → ℕ) (t : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => pop f t k + if f (k+1)≤t then 1 else 0

theorem pop_eq (f : ℕ → ℕ) (mono : Monotone f) (_hz : f 0=0) (t d : ℕ) :
    pop f t d = pick d t f := by
  induction d with
  | zero => simp [pick,pop,Nat.findGreatest]
  | succ k ih =>
    rw [pop,pick,Nat.findGreatest]
    by_cases h : f (k+1)≤t
    · have all (j : ℕ) (hj : j≤k) : f j≤t := (mono (by omega)).trans h
      have pk : pick k t f=k := Nat.findGreatest_eq_iff.mpr ⟨le_rfl,fun _ => all k le_rfl,by omega⟩
      rw [ih,pk,ite_eq_left h,ite_eq_left h]
    · rw [ih,ite_eq_right h,ite_eq_right h,Nat.add_zero]; rfl

-- Inputs: word 0 is t, word 1 is the encoded label, and words 2+k are F_k.
def source (d : ℕ) := d+3
def boundary (W k : ℕ) := geZ W (.sub (.var 0) (.var (2+k)))
def preCount (W : ℕ) : ℕ → WExp
  | 0 => .cst 0
  | k+1 => .add (preCount W k) (boundary W (k+1))
def enable (W d Q : ℕ) := geZ W (.sub (.cst Q) (.var (2+d)))
def half : WExp := .sar (.var 1) 1
def evenFlag (W : ℕ) := geZ W (.sub (.mul (.cst 2) half) (.var 1))
def small (W d : ℕ) := geZ W (.sub (.sub (.cst (2*d:ℕ)) (.cst 1)) (.var 1))
def secondIndex (W d : ℕ) :=
  let hit := WExp.mul (evenFlag W) (small W d)
  WExp.add (.mul hit half) (.mul (.sub (.cst 1) hit) (.cst d))
def es (W d Q : ℕ) := [preCount W d,enable W d Q,secondIndex W d]
/-- Signed width is independent of the number of labels: the prefix counts hits, not arbitrary arithmetic expressions. -/
def width (_d a : ℕ) := (a+2)*40+2
def gates (d a Q : ℕ) := wcirc (width d a) (source d) (letsProg (source d) (es (width d a) d Q))
def regs (d a Q i : ℕ) :=
  let l := es (width d a) d Q
  wout (width d a) (source d) (letsProg (source d) l) (letsReg (source d) l (source d+i))
def numerals (f : ℕ → ℕ) (t N i : ℕ) : ℤ := if i=0 then t else if i=1 then N else (f (i-2):ℕ)

private theorem pre_size (W k : ℕ) : (preCount W k).size=5*k+1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [preCount,boundary,size_geZ,size,ih];omega
private theorem pre_vars (W d : ℕ) {k : ℕ} (hk : k≤d) : (preCount W k).VarsLt (source d) := by
  induction k with
  | zero => trivial
  | succ k ih =>
    refine ⟨ih (by omega),varsLt_geZ ⟨?_,?_⟩⟩ <;> change _<d+3 <;> omega

private theorem pre_bound (a W k : ℕ) : (preCount W k).CBd (fun _=>2^a) a := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih => exact ⟨ih,CBd_geZ ⟨le_rfl,le_rfl⟩⟩

theorem index_circuit (d a Q t N : ℕ) (f : ℕ → ℕ) (hm : Monotone f) (hz : f 0=0)
    (hQ : Q≤2^a) (ht : t≤2^a) (hN : N≤2^a) (hd : 2*d≤2^a)
    (hF : ∀ k≤d,f k≤2^a) :
    let W := width d a
    let v := numerals f t N
    let m := run (inBits W (source d) v) (source d*W) (gates d a Q)
    WF (source d*W) (gates d a Q) ∧
    (gates d a Q).length≤2+6*W^2*(7*d+56) ∧
    Holds m (regs d a Q 0) W (pick d t f:ℤ) ∧
    Holds m (regs d a Q 1) W (ind (f d≤Q)) ∧
    Holds m (regs d a Q 2) W (sel (d:=d) N:ℤ) := by
  let W := width d a
  let v := numerals f t N
  let l := es W d Q
  have v0 : v 0=t := by simp [v,numerals]
  have v1 : v 1=N := by simp [v,numerals]
  have vk (k : ℕ) : v (2+k)=f k := by simp [v,numerals,show 2+k≠1 by omega]
  have vbd (i : ℕ) (hi : i<source d) : |v i|≤((2^a:ℕ):ℤ) := by
    rcases i with _|_ | k
    · simpa [v0] using (show (t:ℤ)≤(2^a:ℕ) by exact_mod_cast ht)
    · simpa [v1] using (show (N:ℤ)≤(2^a:ℕ) by exact_mod_cast hN)
    · rw [show k+1+1=2+k by omega,vk,abs_of_nonneg (by positivity)]
      exact_mod_cast hF k (by unfold source at hi; omega)
  have vs : BlkOK l (source d) := by
    intro e he
    rcases List.mem_cons.mp he with rfl|he
    · exact pre_vars _ _ le_rfl
    rcases List.mem_cons.mp he with rfl|he
    · exact varsLt_geZ ⟨trivial,by change 2+d<d+3; omega⟩
    have ev := List.mem_singleton.mp he
    subst e
    simp [secondIndex,evenFlag,small,half,geZ,VarsLt,source]
  have cOne : (1:ℤ).natAbs≤2^(a+2) := by simp [Nat.one_le_two_pow]
  have cTwo : (2:ℤ).natAbs≤2^(a+2) := by
    change 2^1≤(2:ℕ)^(a+2); exact Nat.pow_le_pow_right (by decide) (by omega)
  have up := Nat.pow_le_pow_right (by decide : 0<2) (show a≤a+2 by omega)
  have cb (e) (he:e∈l) : e.CBd (fun _=>2^a) (a+2) := by
    rcases List.mem_cons.mp he with rfl|he
    · exact CBd_mono (Nat.le_add_right ..) _ (pre_bound ..)
    rcases List.mem_cons.mp he with rfl|he
    · exact CBd_geZ ⟨hQ.trans up,up⟩
    have ev := List.mem_singleton.mp he;subst e
    simp only [secondIndex,evenFlag,small,geZ,half,CBd,Int.natAbs_natCast]
    repeat' apply And.intro
    all_goals first | exact cOne | exact cTwo | exact up | exact hd.trans up | exact (show d≤2*d by omega).trans (hd.trans up)
  have size2 : (secondIndex W d).size=37 := by rfl
  have signed : (2:ℤ)^(a+2)<2^(W-1) := by
    apply pow_lt_pow_right₀ (by norm_num)
    dsimp [W,width];nlinarith
  have loose {u : ℤ} (hl : -2^(a+2) ≤ u) (hr : u≤2^(a+2)) : InRange W u := by
    constructor <;> linarith
  have aa : (2:ℤ)^(a+2)=4*2^a := by rw [pow_add];ring
  have Ht : (t:ℤ)≤2^a := by exact_mod_cast ht
  have HN : (N:ℤ)≤2^a := by exact_mod_cast hN
  have HD : (2:ℤ)*d≤2^a := by exact_mod_cast hd
  have HQ : (Q:ℤ)≤2^a := by exact_mod_cast hQ
  have HF (k) (hk:k≤d) : (f k:ℤ)≤2^a := by exact_mod_cast hF k hk
  have pos : (1:ℤ)≤2^a := by exact_mod_cast Nat.one_le_two_pow (n:=a)
  have prefixV (k) (hk:k≤d) : (boundary W k).eval v=ind (f k≤t) := by
    have h : InRange W ((t:ℤ)-f k) := loose (by rw [aa];linarith [HF k hk, Nat.cast_nonneg (α:=ℤ) t]) (by rw [aa];linarith [Nat.cast_nonneg (α:=ℤ) (f k)])
    rw [boundary,eval_geZ]; · simp [eval,v0,vk,ind]
    simpa [eval,v0,vk] using h
  have pcount (k) (hk:k≤d) : (preCount W k).eval v=(pop f t k:ℤ) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [preCount,eval,ih (by omega),prefixV _ hk,pop]
      by_cases h : f (k+1)≤t <;> simp [ind,h]
  have ena : (enable W d Q).eval v=ind (f d≤Q) := by
    rw [enable,eval_geZ]; · simp [eval,vk,ind]
    simp only [eval,vk]; apply loose <;> rw [aa] <;> linarith [HF d le_rfl,Nat.cast_nonneg (α:=ℤ) Q,Nat.cast_nonneg (α:=ℤ) (f d)]
  have halfV : half.eval v=((N/2:ℕ):ℤ) := by simp [half,eval,v1]
  have HE : (evenFlag W).eval v=ind (N%2=0) := by
    have e : 0≤(2:ℤ)*(N/2:ℕ)-N ↔ N%2=0 := by omega
    rw [evenFlag,eval_geZ]; · simp only [eval,halfV,v1,e,ind]
    simp only [eval,halfV,v1];apply loose <;> rw [aa] <;> omega
  have HS : (small W d).eval v=ind (N<2*d) := by
    have e : 0≤((2*d:ℕ):ℤ)-1-N ↔ N<2*d := by omega
    rw [small,eval_geZ]; · simp only [eval,v1,e,ind]
    simp only [eval,v1]; push_cast;apply loose <;> rw [aa] <;> linarith [Nat.cast_nonneg (α:=ℤ) N,Nat.cast_nonneg (α:=ℤ) d]
  have SE : (secondIndex W d).eval v=(sel (d:=d) N:ℤ) := by
    change ((evenFlag W).eval v*(small W d).eval v)*half.eval v + (1-(evenFlag W).eval v*(small W d).eval v)*(d:ℤ)=_
    rw [HE,HS,halfV]
    by_cases h : N%2=0 <;> by_cases j : N<2*d <;> simp [sel,ind,h,j]
  have pop_le (k : ℕ) : pop f t k≤k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [pop]; split <;> omega
  have prefixSafe (k : ℕ) (hk : k≤d) : (preCount W k).AllIn W v := by
    induction k with
    | zero => exact loose (by rw [aa];linarith) (by rw [aa];linarith)
    | succ k ih =>
      have vars : (boundary W (k+1)).VarsLt (source d) := varsLt_geZ
        ⟨by change 0<d+3;omega,by change 2+(k+1)<d+3;omega⟩
      have cb' : (boundary W (k+1)).CBd (fun _=>2^a) (a+2) := CBd_geZ ⟨up,up⟩
      have sb : (boundary W (k+1)).size=4 := by rfl
      have bf : (boundary W (k+1)).AllIn W v := allIn_of_magOK vbd vars (magOK_crude (by omega) _ cb'
        (by rw [sb]; dsimp [W,width]; omega))
      refine ⟨ih (by omega),bf,?_⟩
      change InRange W ((preCount W (k+1)).eval v)
      rw [pcount _ hk]
      have z : ((pop f t (k+1):ℕ):ℤ) ≤ d := by exact_mod_cast (pop_le _).trans hk
      apply loose <;> rw [aa] <;> linarith [Nat.cast_nonneg (α:=ℤ) (pop f t (k+1))]
  have all (e) (he:e∈l) : e.AllIn W v := by
    by_cases eq : e=preCount W d
    · exact eq ▸ prefixSafe d le_rfl
    · have sz : e.size≤37 := by
        rcases List.mem_cons.mp he with h|h
        · exact (eq h).elim
        rcases List.mem_cons.mp h with rfl|h
        · change 5≤37; decide
        · rw [List.mem_singleton.mp h,size2]
      exact allIn_of_magOK vbd (vs e he) (magOK_crude (by omega) _ (cb e he)
        (by dsimp [W,width]; nlinarith [Nat.mul_le_mul_left (a+2) (Nat.succ_le_succ sz)]))
  have r0 : ∀ j<source d, InRange W (v j) := by
    intro j hj;apply inRange_of_abs (vbd j hj)
    have h:=show (2:ℕ)^a<2^(W-1) by exact_mod_cast (Nat.pow_le_pow_right (by decide : 0<2) (show a≤a+2 by omega)).trans_lt (show (2:ℕ)^(a+2)<2^(W-1) by exact_mod_cast signed)
    exact h
  obtain ⟨wf,vals,length⟩ := letCirc_spec (by dsimp [W,width];omega : 1≤W) vs.letsOK v r0
    (LetsIn_block _ _ _ _ vs all)
  have sz : letsSize l=5*d+1+5+37 := by simp [l,es,letsSize,pre_size,size2,enable,size_geZ,size]
  have atI (j : ℕ) (hj : j<l.length) :
      Holds (run (inBits W (source d) v) (source d*W) (gates d a Q)) (regs d a Q j) W (l[j].eval v) := by
    have value := vals (source d+j) (by omega)
    rw [letsEval_block _ _ _ vs,bEnv_at _ _ _ _ hj] at value
    exact value
  refine ⟨wf,length.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _),?_,?_,?_⟩
  · simpa only [show l[0]'(by simp [l,es])=preCount W d by rfl,pcount d le_rfl,pop_eq f hm hz] using atI 0 (by simp [l,es])
  · exact ena ▸ atI 1 (by simp [l,es])
  · exact SE ▸ atI 2 (by simp [l,es])

end LinearQuerySynthesis.RandomSubcubic.RecordTerminalIndex

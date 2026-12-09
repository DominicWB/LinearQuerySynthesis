import LinearQuerySynthesis.RandomSubcubic.RecordCostAddress
import LinearQuerySynthesis.Elem.Addr

/-! The actual raw-address frontend from unpadded inputs, including relocation
and cached output-pin generation. Scope note on private `read` / `read_cost`: on arbitrary
inputs `read_cost` bounds only the `Exec.Cnt` annotation and does not charge fallback
construction of `inWords w`; for tables produced by `RecordCostAddress.cache`,
`SubcubicFile.G6.recordCostFront_read_hits` (`Consistency/SubcubicWriter/W5w/G6Final.lean:270`)
proves that both indexed lookups hit (`some`) for all `i < 5` (including registers `1, 3, 4`)
so neither fallback is reached, and that both indices fit below `2^Z` under `fit Z K A d`. -/
namespace LinearQuerySynthesis.RandomSubcubic.RecordCostFront
open SLC Exec Gen WiredProduct RecordCostAddress WiredProductTables
set_option maxHeartbeats 450000

private theorem belowLocal {d span R tags : ℕ} (hd : 0<d) (hs : 0<span) (hr : 0<R)
    (_ht : 0<tags) (hsb : span≤2^d) (hrb : R≤2^d) (htb : tags≤2^d) :
    ∀ i<5, Below (W d+(AddressKernel.gates d span R tags).length) (AddressKernel.output d span R tags i) := by
  let p := AddressKernel.program d span R tags
  let w := W d
  let x : ℕ → ℤ := fun _ => 0
  let f := letsEval p x 1
  have plen : p.length=4 := rfl
  have ok : LetsOK p 1 := by
    intro j hj
    have lim : j<4 := hj
    interval_cases j
    · exact WExp.varsLt_divE (e:=.var 0) (by decide : 0<1) _ _ _
    · exact WExp.varsLt_divE (e:=.var 0) (by decide : 0<2) _ _ _
    · exact ⟨show 0<3 by decide,show 2<3 by decide,trivial⟩
    · exact WExp.varsLt_geZ ⟨trivial,show 1<4 by decide⟩
  have hw : 1≤w := by dsimp [w,W,SignedDivision.width]; omega
  have f0 : f 0=0 := letsEval_lt p x 1 (by decide : 0<1)
  have hab : (f 0).natAbs≤2^d := by simp [f0]
  have a := SignedDivision.local_spec hd hs hsb f 0 hab
  have b := SignedDivision.local_spec hd hr hrb f 0 hab
  have fx := letsEval_fix p x 1 ok
  have f1 : f 1=0 := by
    have h := fx 0 (by omega)
    change f 1=(SignedDivision.divExpr d span 0).eval f at h
    simpa only [a.2,f0,Int.zero_ediv] using h
  have f2 : f 2=0 := by
    have h := fx 1 (by omega)
    change f 2=(SignedDivision.divExpr d R 0).eval f at h
    simpa only [b.2,f0,Int.zero_ediv] using h
  have uf (j : ℕ) (hj : j≤2^d) : InRange w (j:ℤ) := by
    have h : (j:ℤ)<(2:ℤ)^(w-1) := (show (j:ℤ)≤2^d by exact_mod_cast hj).trans_lt
      (pow_lt_pow_right₀ (by norm_num) (by dsimp [w,W,SignedDivision.width]; omega))
    exact ⟨(neg_nonpos.mpr (by positivity)).trans (Nat.cast_nonneg _),h⟩
  have zero : InRange w (0:ℤ) := by simpa using uf 0 (by omega)
  have one : InRange w (1:ℤ) := by simpa using uf 1 Nat.one_le_two_pow
  let t := (tags-1:ℕ)
  let e : WExp := .sub (.cst t) (.var 1)
  have tr := uf t ((Nat.sub_le tags 1).trans htb)
  have ev : e.eval f=(t:ℤ) := by simp [e,WExp.eval,f1]
  have sd : e.eval f / 2^(w-1)=0 := by
    rw [ev]; exact Int.ediv_eq_zero_of_lt (Nat.cast_nonneg _) tr.2
  have il : LetsIn w p x 1 := LetsIn_of_fix w p x 1 ok (fun j hj => by
    have hj' : j<4 := hj
    change p[j].AllIn w f
    interval_cases j
    · exact a.1
    · exact b.1
    · change InRange w (f 0) ∧ (InRange w (f 2) ∧ InRange w (R:ℤ) ∧ InRange w (f 2*(R:ℤ))) ∧ InRange w (f 0 - f 2*(R:ℤ))
      simpa [f0,f2,zero] using uf R hrb
    · change InRange w (1:ℤ) ∧ ((InRange w (t:ℤ) ∧ InRange w (f 1) ∧ InRange w (e.eval f)) ∧ InRange w (e.eval f/2^(w-1))) ∧ InRange w (1+e.eval f/2^(w-1))
      simpa only [f1,ev,ev ▸ sd,add_zero] using
        (show InRange w (1:ℤ) ∧ ((InRange w (t:ℤ) ∧ InRange w 0 ∧ InRange w (t:ℤ)) ∧ InRange w 0) ∧ InRange w 1 from ⟨one,⟨⟨tr,zero,tr⟩,zero⟩,one⟩))
  obtain ⟨h1,_,h3,h4⟩ := letsComp_spec p id 1 1 x x ok (fun _ hi => ⟨hi,rfl⟩)
  have ran : ∀ m<1+(letsProg 1 p).length, InRange w (wexec x 1 (letsProg 1 p) m) := by
    intro m hm; by_cases h : m<1
    · rw [wexec_lt _ _ _ h]; exact zero
    · exact h4 w il m (by omega) hm
  intro i hi
  change Below (w+(wcirc w 1 (letsProg 1 p)).length) (wout w 1 (letsProg 1 p) (letsReg 1 p i))
  simpa only [Nat.one_mul,letsProg,letsReg] using Elem.wcirc_below hw h1 x ran _ (h3 i (by omega)).1


private def selectPins (K A : ℕ) : List ℕ → Cnt (List ℕ)
  | [] => pure []
  | j::js => do
    let b ← ltN j A
    let k ← addN K (if b then j else A)
    let t ← selectPins K A js
    (⟨k::t,1⟩ : Cnt _)

private theorem pval (K A : ℕ) (js : List ℕ) : (selectPins K A js).val =
    js.map (fun j => if j<A then K+j else K+A) := by
  induction js with
  | nil => rfl
  | cons j js ih => by_cases hj : j<A <;> simp [selectPins,ih,hj]

private theorem pcost {Z K A : ℕ} (hk : K<2^Z) (hA : A<2^Z) (js : List ℕ)
    (h : Below (2^Z) js) : (selectPins K A js).cost≤js.length*(2*cB Z+1) := by
  induction js with
  | nil => simp [selectPins]
  | cons j js ih =>
    have hj := h j List.mem_cons_self
    have t := ih (fun x hx => h x (List.mem_cons_of_mem j hx))
    have c := cN_le_cB hj hA
    have a := cN_le_cB hk (show (if (decide (j<A))=true then j else A)<2^Z by split <;> assumption)
    simp only [selectPins,cost_bind,ltN_val,ltN_cost,addN_cost,List.length_cons]
    rw [Nat.add_mul,Nat.one_mul]
    by_cases hja : j<A <;> simp [hja] at a ⊢ <;> omega

def genPins (K A Wd : ℕ) : Cnt (List ℕ) := do
  let r ← rangeC 0 Wd
  selectPins K A r

theorem genPins_value (K A Wd : ℕ) : (genPins K A Wd).val=RawFields.pins K A Wd := by
  simp only [genPins,val_bind,pval,rangeC_val,RawFields.pins]
  apply List.ext_getElem
  · simp
  · intro i hi hi'
    simp only [List.getElem_map,List.getElem_range',List.getElem_ofFn,Nat.zero_add,Nat.one_mul]

private theorem genPins_cost {Z K A Wd : ℕ} (hk : K<2^Z) (ha : A<2^Z) (hw : Wd<2^Z) :
    (genPins K A Wd).cost≤Wd*(3*cB Z+1) := by
  have rv := rangeC_cost_le (by simpa using hw : 0+Wd<2^Z)
  have pv := pcost hk ha (List.range' 0 Wd) (by
    intro j hj
    rw [←List.range_eq_range',List.mem_range] at hj
    omega)
  rw [List.length_range'] at pv
  simp only [genPins,cost_bind,rangeC_val]
  calc
    _ ≤ Wd*cB Z+Wd*(2*cB Z+1) := Nat.add_le_add rv pv
    _ = _ := by ring

structure Decoder where
  code : List Gt
  tag : List ℕ
  reg : List ℕ
  flag : List ℕ

private def read (Z w i : ℕ) (r : Result) : Cnt (List ℕ) := do
  let k ← (⟨view r.ids id i,cB Z⟩ : Cnt ℕ)
  (⟨view r.wires (inWords w) k,cB Z⟩ : Cnt _)

private theorem read_val (Z w i : ℕ) (r : Result) : (read Z w i r).val=
    view r.wires (inWords w) (view r.ids id i) := rfl

/-- **Accounting cost of private `read` (`cB Z + cB Z`)**: on arbitrary `r` (e.g., empty arrays at `Z = 1`),
this bounds only the `Exec.Cnt` annotation and does not charge fallback construction of `inWords w`. For tables
produced by `RecordCostAddress.cache` at `i < 5` (including registers `1, 3, 4`),
`SubcubicFile.G6.recordCostFront_read_hits` (`Consistency/SubcubicWriter/W5w/G6Final.lean:270`) proves both
indexed lookups hit (`some`) so neither fallback is reached, and proves `< 2^Z` fits under `fit Z K A d`. -/
private theorem read_cost (Z w i : ℕ) (r : Result) : (read Z w i r).cost=cB Z+cB Z := rfl

/-- Width, raw input order, and public moduli are the only inputs. Only the
three required registers are loaded, with two indexed reads apiece. -/
def generate (Z K A d span R tags : ℕ) : Cnt Decoder := do
  let loc ← RecordCostAddress.cache Z d span R tags
  let v ← mulN 11 d
  let w ← addN v 1
  let ps ← genPins K A w
  let n ← addN K A
  let b ← addN n 1
  let t ← lenC loc.code
  let l ← addN w t
  let gs ← linkC b ps loc.code []
  let a ← read Z w 1 loc
  let u ← read Z w 3 loc
  let f ← read Z w 4 loc
  let a' ← portsC b l a
  let u' ← portsC b l u
  let f' ← portsC b l f
  (⟨⟨Gt.const 0 :: gs,a',u',f'⟩,1⟩ : Cnt _)

def maxG (d : ℕ) := 2+132*(W d)^2
def fit (Z K A d : ℕ) := K+A+W d+maxG d+20 < 2^Z
def bill (Z _K _A d span R tags : ℕ) := localBill Z d span R tags +
  (12+3*maxG d+9*W d)*cB Z + maxG d+6*W d+1

theorem generated {Z K A d span R tags : ℕ} (hd : 0<d) (hs : 0<span) (hr : 0<R) (ht : 0<tags)
    (hsb : span≤2^d) (hrb : R≤2^d) (htb : tags≤2^d) (hz : fit Z K A d) :
    let s := generate Z K A d span R tags
    let f := RawFields.out K A d span R tags
    s.val=⟨RawFields.front K A d span R tags,f 1,f 3,f 4⟩ ∧ s.cost≤bill Z K A d span R tags := by
  dsimp only
  let c := RecordCostAddress.cache Z d span R tags
  let w := W d
  let a := AddressKernel.gates d span R tags
  let p := RawFields.pins K A w
  let b := K+A+1
  let l := w+a.length
  let us := AddressKernel.output d span R tags
  have hi : 11*d+1=w := rfl
  have M := cache_spec Z hd hsb hrb htb
  change c.val.code=a ∧ (∀ i, _=us i) ∧ c.cost≤_ at M
  have h := AddressKernel.spec hd hs hr ht hsb hrb htb (Nat.zero_le _)
  have wf : WF w a := h.1
  have sizes : a.length ≤ maxG d := h.2.1
  have wp : p.length=w := List.length_ofFn
  have w1 : (us 1).length=w := h.2.2.1.1
  have w3 : (us 3).length=w := h.2.2.2.1.1
  have w4 : (us 4).length=w := h.2.2.2.2.1
  change K+A+w+maxG d+20<2^Z at hz
  have db : d≤w := by dsimp [w,W,SignedDivision.width];omega
  have bp : b<2^Z := by dsimp [b]; omega
  have lp : l<2^Z := by dsimp [l]; omega
  have U := linkC_spec bp p a [] (wp ▸ wf) (by rw [wp]; dsimp [l] at lp; omega)
  have UR (i : ℕ) (hi' : i<5) : (portsC b l (us i)).cost ≤ (us i).length*(2*cB Z+1) := by
    apply portsC_cost bp lp
    have wh : Below l (us i) := belowLocal hd hs hr ht hsb hrb htb i hi'
    exact wh.mono lp.le
  have portVal (i : ℕ) : (read Z w i c.val).val = us i := by
    rw [read_val]
    exact M.2.1 i
  simp only [generate,val_bind,cost_bind,mulN_val,addN_val,lenC_val,mulN_cost,addN_cost]
  rw [←show c=RecordCostAddress.cache Z d span R tags from rfl]
  rw [hi,M.1,genPins_value]
  change _ ∧ c.cost + (_ + (_ + ((genPins K A w).cost+(_+(_+((lenC a).cost+(_+((linkC b p a []).cost+(_+(_+(_+((portsC b l _).cost+((portsC b l _).cost+((portsC b l _).cost+1))))))))))))))≤_
  rw [portVal 1,portVal 3,portVal 4]
  constructor
  · rw [U.1]
    simp only [List.append_nil,RawFields.front,RawFields.out,portsC_val]
    rfl
  · have rs := M.2.2
    have cm := cN_le_cB (by omega : 11<2^Z) (by omega : d<2^Z)
    have cb := cN_le_cB (by omega : 11*d<2^Z) (by omega : 1<2^Z)
    have cp := genPins_cost (by omega : K<2^Z) (by omega : A<2^Z) (by omega : w<2^Z)
    have ca := cN_le_cB (by omega : K<2^Z) (by omega : A<2^Z)
    have c1 := cN_le_cB (by omega : K+A<2^Z) (by omega : 1<2^Z)
    have ct := lenC_cost_le (l:=a) (by omega : a.length<2^Z)
    have cs := cN_le_cB (by omega : w<2^Z) (by omega : a.length<2^Z)
    have u := U.2
    rw [wp] at u
    have z1 := UR 1 (by decide); have z3 := UR 3 (by decide); have z4 := UR 4 (by decide)
    rw [w1] at z1; rw [w3] at z3; rw [w4] at z4
    have ma := Nat.mul_le_mul_right (cB Z) sizes
    simp only [read_cost]
    change _ ≤ localBill Z d span R tags + (12+3*maxG d+9*w)*cB Z+maxG d+6*w+1
    ring_nf at cp u z1 z3 z4 ma ct cb ⊢
    omega

end LinearQuerySynthesis.RandomSubcubic.RecordCostFront

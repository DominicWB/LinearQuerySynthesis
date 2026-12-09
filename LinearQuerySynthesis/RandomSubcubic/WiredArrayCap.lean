import LinearQuerySynthesis.RandomSubcubic.WiredOverflow
import LinearQuerySynthesis.RandomSubcubic.ComplexFeedbackInput

/-! Install the entry guard on the actual arbitrary noncontiguous selected
or feedback matrix. Its threshold is inclusive and the small range is a
conclusion on passing, never a requirement for correctness of the test. -/
namespace LinearQuerySynthesis.RandomSubcubic.WiredArrayCap
open Exec SLC OracleRecords ComplexFeedbackInput ComplexWireChain WiredProduct
def N (d : ℕ) := d*(d*2)
def enum (d : ℕ) : (Fin d × Fin d × Fin 2) ≃ Fin (N d) :=
  ((Equiv.refl (Fin d)).prodCongr finProdFinEquiv).trans finProdFinEquiv
def dimW (w e : ℕ) := w+e+5
def idx {d : ℕ} (e : ℕ) (X : QArr d d) (j : ℕ) : ℤ :=
  if h : j<N d then
    let a := (enum d).symm ⟨j,h⟩
    DyadicM10b.word e (coordQ (X.get a.1 a.2.1) a.2.2)
  else 0

private theorem cap_iff (e : ℕ) (q : ℚ) (eq : (DyadicM10b.word e q:ℚ)/2^e=q) :
    |DyadicM10b.word e q| ≤ (2^(e+1):ℕ) ↔ |q|≤2 := by
  have h : (0:ℚ)<2^e := by positivity
  calc
    _ ↔ |(DyadicM10b.word e q : ℚ)|≤2*(2:ℚ)^e := by
      rw [←Int.cast_abs]
      rw [pow_succ]
      norm_cast
      omega
    _ ↔ |(DyadicM10b.word e q:ℚ)/2^e|≤2 := by rw [abs_div,abs_of_pos h,div_le_iff₀ h]
    _ ↔ _ := by rw [eq]

theorem value {d e v : ℕ} (X : QArr d d) (hf : StageWidths.Fits e v X.get) :
    WiredOverflow.within (idx e X) (2^(e+1)) (N d) = fits X := by
  have eq := ComplexWire.decode_encode hf
  have cp (i j : Fin d) (k : Fin 2) :
      |DyadicM10b.word e (coordQ (X.get i j) k)| ≤ (2^(e+1):ℕ) ↔ |coordQ (X.get i j) k|≤2 := by
    apply cap_iff
    have h := congrFun (congrFun eq i) j
    fin_cases k
    · exact congrArg QC.re h
    · exact congrArg QC.im h
  apply Bool.eq_iff_iff.mpr
  rw [WiredOverflow.within_iff]
  change _ ↔ decide _=true
  rw [decide_eq_true_eq]
  constructor
  · intro h i j
    have coord (k : Fin 2) := h ((enum d) (i,j,k)).val ((enum d) (i,j,k)).isLt
    have use (k : Fin 2) : |coordQ (X.get i j) k|≤2 := by
      apply (cp i j k).mp
      simpa only [idx,dite_eq_left ((enum d) (i,j,k)).isLt,Fin.eta,Equiv.symm_apply_apply] using coord k
    exact ⟨use 0,use 1⟩
  · intro h i hi
    let a := (enum d).symm ⟨i,hi⟩
    change |idx e X i|≤_
    rw [idx,dite_eq_left hi]
    apply (cp a.1 a.2.1 a.2.2).mpr
    unfold coordQ
    split
    · exact (h a.1 a.2.1).1
    · exact (h a.1 a.2.1).2

def ref {d : ℕ} (w e : ℕ) (P : ArrayPins d) (j : Fin (N d*dimW w e)) : ℕ :=
  let W := dimW w e
  let a := (enum d).symm ⟨j.val/W, (Nat.div_lt_iff_lt_mul (by dsimp [W,dimW]; omega)).mpr j.isLt⟩
  (WiredScreen.resize (P a.1 a.2.1 a.2.2) W).getD (j.val%W) 0

def gates {d : ℕ} (base w e : ℕ) (P : ArrayPins d) :=
  link base (List.ofFn (ref w e P)) (WiredOverflow.gates (dimW w e) (2^(e+1)) (N d))
def flag (base d w e : ℕ) :=
  let W := dimW w e
  port base (N d*W+(WiredOverflow.gates W (2^(e+1)) (N d)).length)
    (WiredOverflow.flag W (2^(e+1)) (N d))

theorem physical {d w base e v : ℕ} (X : QArr d d) (P : ArrayPins d) (x : Mem)
    (H : ArrayAtPins w base e v X P x) :
    let W := dimW w e
    let n := N d
    let g := gates base w e P
    WF base g ∧ flag base d w e < base+g.length ∧
      g.length ≤ n*W+3+6*W^2*(12*n+1) ∧
      run x base g (flag base d w e)=if fits X then 1 else 0 := by
  let W := dimW w e
  let n := N d
  let ps := List.ofFn (ref w e P)
  let ls := WiredOverflow.gates W (2^(e+1)) n
  let z := idx e X
  have hW : 2≤W := by dsimp [W,dimW]; omega
  have pl : ps.length=n*W := List.length_ofFn
  have hpow : (2:ℤ)^(max w (e+1)+1)<2^(W-1) := by
    apply pow_lt_pow_right₀ (by norm_num)
    dsimp [W,dimW]; omega
  have xr (j : ℕ) (hj : j<n) : |z j|+((2^(e+1):ℕ):ℤ)<2^(W-1) := by
    let a := (enum d).symm ⟨j,hj⟩
    have hr := (H.words a.1 a.2.1 a.2.2).2.2
    have zz : z j = DyadicM10b.word e (coordQ (X.get a.1 a.2.1) a.2.2) := by
      change idx e X j = _
      rw [idx,dite_eq_left (show j<N d from hj)]
    rw [←zz] at hr
    unfold InRange at hr
    have ha : |z j|≤(2:ℤ)^(w-1) := abs_le.mpr ⟨hr.1,hr.2.le⟩
    have m₁ := pow_le_pow_right₀ (by norm_num : (1:ℤ)≤2) (show w-1≤max w (e+1) by omega)
    have m₂ := pow_le_pow_right₀ (by norm_num : (1:ℤ)≤2) (Nat.le_max_right w (e+1))
    rw [pow_succ] at hpow
    push_cast; omega
  have wires (j : Fin (n*W)) : ref w e P j<base ∧
      x (ref w e P j)=digit W (z (j.val/W)) (j.val%W) := by
    have hi : j.val/W<n := (Nat.div_lt_iff_lt_mul (by omega : 0<W)).mpr j.isLt
    let a := (enum d).symm ⟨j.val/W,hi⟩
    obtain ⟨ww,bb,ir⟩ := H.words a.1 a.2.1 a.2.2
    have rr := WiredScreen.resize_port x ⟨ww,bb⟩ H.pos ir W
    have modlt := Nat.mod_lt j.val (by omega : 0<W)
    have ha := word_digit rr.1 _ modlt
    have hlen := rr.1.1
    have lim : j.val%W<(WiredScreen.resize (P a.1 a.2.1 a.2.2) W).length := by rw [hlen]; exact modlt
    constructor
    · change (WiredScreen.resize (P a.1 a.2.1 a.2.2) W).getD _ 0<_
      rw [List.getD_eq_getElem _ _ lim]
      exact rr.2 _ (List.getElem_mem lim)
    · change _=digit W (idx e X (j.val/W)) _
      rw [idx,dite_eq_left hi]
      exact ha
  have below : Below base ps := by
    intro j hj; obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hj; exact (wires i).1
  have data : input x ps=inBits W n z := by
    funext j
    by_cases h : j<n*W
    · have h' := pl ▸ h
      rw [input,dite_eq_left h']
      rw [show ps[j] = ref w e P ⟨j,h⟩ from List.getElem_ofFn h']
      change x (ref w e P ⟨j,h⟩) = inBits W n z j
      rw [(wires ⟨j,h⟩).2]
      simp only [inBits,ite_eq_left h,digit]
    · simp [input,inBits,pl,h]
  obtain ⟨wf,len,ans⟩ := WiredOverflow.test hW z xr
  have wf' : WF ps.length ls := pl.symm ▸ wf
  have gl : (gates base w e P).length=ps.length+ls.length+1 := WiredProduct.length ..
  refine ⟨link_wf _ _ _ below wf',?_,?_,?_⟩
  · change port base (n*W+ls.length) _ < base+(gates base w e P).length
    rw [gl,pl]
    exact (port_lt _ _ _).trans_le (by omega)
  · change (gates base w e P).length≤n*W+3+6*W^2*(12*n+1)
    change ls.length≤2+6*W^2*(12*n+1) at len
    rw [gl,pl]; omega
  · change run x base (link base ps ls) (port base (n*W+ls.length) _) = _
    rw [←pl,link_spec _ _ _ _ below wf',data,pl]
    exact ans.trans (by rw [value X H.fits])

end LinearQuerySynthesis.RandomSubcubic.WiredArrayCap

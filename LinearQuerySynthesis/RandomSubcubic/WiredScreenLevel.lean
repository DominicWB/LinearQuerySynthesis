import LinearQuerySynthesis.RandomSubcubic.WiredScreenCandidate
import LinearQuerySynthesis.RandomSubcubic.WiredRowsInput

/-! Entry theorem on ordinary signed real/imaginary ports, plus zero-gate
extraction of those same two fields from the winning mux output. -/
namespace LinearQuerySynthesis.RandomSubcubic.WiredScreenCandidate
open SLC Exec OracleRecords WiredScreenBank ComplexWireChain WiredChoice

namespace Public
variable {C : Config} (S : Public C)

theorem from_complex_words (X : ArrayAt C (S.i+1)) (base inW mag : ℕ) (src : Mem)
    (R : Parts S.d) (sourceEq : S.source = WiredRowsInput.pins (S.w+2) S.z R)
    (ct : Certified S.K) (hz : S.z<base) (ho : S.o<base) (v0 : src S.z=0) (v1 : src S.o=1)
    (ht : S.e≤S.b) (hn : S.s≤2^S.c)
    (hw : ∀ u, (S.U+1)*((S.e+S.e)+((S.work u+S.work u+S.c)+S.c)) ≤ S.K.w)
    (fits : StageWidths.Fits S.E mag X.get) (numSize : S.E+mag≤S.w) (pos : 1 ≤ inW)
    (data : ∀ i j a, let n := WiredRowsInput.lane (ComplexWire.encode S.E X.get) i j a
      Holds src (R i j a) inW n ∧ Below base (R i j a) ∧ InRange inW n)
    (us : List (Code C)) :
    let m := matrixWidth S.d S.outW
    let F := WiredScreenBank.choose S.make base m us
    WF base F.gs ∧ Below (base+F.gs.length) F.pins ∧ F.pins.length=width (C.K₁+C.K₂) m ∧
      F.gs.length ≤ (us.map S.bound).sum+2+3*width (C.K₁+C.K₂) m*us.length ∧
      F.pins.map (SLC.run src base F.gs)=result S.b S.outW (chooseList S.bank S.i X us) := by
  apply S.selector X base src (WiredRowsInput.source S.E X) ct hz ho v0 v1 ht hn hw
    (WiredRowsInput.bounds X fits numSize) (WiredRowsInput.initial X fits)
  rw [sourceEq]
  exact WiredRowsInput.pins_spec X src R pos v0 hz data

end Public

def componentIndex {d : ℕ} (i j : Fin d) (a : Fin 2) := (i.val*d+j.val)*2+a.val

theorem index_lt {d : ℕ} (i j : Fin d) (a : Fin 2) : componentIndex i j a < 2*d*d := by
  have h0 := Nat.mul_le_mul_right d i.isLt
  rw [Nat.succ_mul] at h0
  have hj := j.isLt
  have h : i.val*d+j.val<d*d := by omega
  have ha := a.isLt
  unfold componentIndex
  rw [Nat.mul_assoc]
  omega

theorem scaled_component {d : ℕ} (e : ℕ) (A : QArr d d) (i j : Fin d) (a : Fin 2) :
    scaled e A (componentIndex i j a) = WiredRowsInput.lane (ComplexWire.encode e A.get) i j a := by
  have dp : 0<d := Nat.zero_lt_of_lt i.isLt
  have h : componentIndex i j a/2=i.val*d+j.val := by
    unfold componentIndex
    rw [Nat.mul_comm _ 2,Nat.mul_add_div (by decide),Nat.div_eq_of_lt a.isLt,Nat.add_zero]
  have hr : (i.val*d+j.val)/d=i.val := by rw [Nat.mul_comm i.val d,Nat.mul_add_div dp,Nat.div_eq_of_lt j.isLt,Nat.add_zero]
  have hc : (i.val*d+j.val)%d=j.val := by simp [Nat.mod_eq_of_lt j.isLt]
  have ha : componentIndex i j a%2=a.val := by simp [componentIndex,Nat.mod_eq_of_lt a.isLt]
  simp only [scaled,h,hr,hc,ha,dite_eq_left i.isLt,dite_eq_left j.isLt, Fin.eta]
  fin_cases a <;> rfl

def wordSlice (K W : ℕ) {d : ℕ} (pins : List ℕ) (i j : Fin d) (a : Fin 2) : List ℕ :=
  WiredScreen.wordPins W fun t => pins.getD (1+K+componentIndex i j a*W+t) 0

private theorem nth_matrix {d e W : ℕ} (A : QArr d d) (i j : Fin d) (a : Fin 2)
    (t : ℕ) (ht : t<W) :
    let n := componentIndex i j a
    (matrixBits e W A).getD (n*W+t) 0 = digit W (WiredRowsInput.lane (ComplexWire.encode e A.get) i j a) t := by
  let n := componentIndex i j a
  have h1 : n<2*d*d := index_lt i j a
  have hl : n*W+t<matrixWidth d W := by
    change n*W+t<(2*d*d)*W
    calc
      _ < (n+1)*W := by rw [Nat.add_mul,Nat.one_mul];omega
      _ ≤ _ := Nat.mul_le_mul_right W h1
  have hwpos := Nat.zero_lt_of_lt ht
  change (matrixBits e W A).getD (n*W+t) 0 = _
  have hin : n*W+t < (matrixBits e W A).length := by simpa using hl
  rw [List.getD_eq_getElem _ _ hin]
  simp only [matrixBits,List.getElem_ofFn]
  have hq : (n*W+t)/W=n := by rw [Nat.mul_comm n W,Nat.mul_add_div hwpos,Nat.div_eq_of_lt ht,Nat.add_zero]
  have hr : (n*W+t)%W=t := by simp [Nat.mod_eq_of_lt ht]
  simp only [inBits,ite_eq_left (show n*W+t<(2*d*d)*W from hl),hq,hr,n,scaled_component,digit]

private theorem getAppend {α : Type} (xs ys : List α) (n : ℕ) (z : α) :
    (xs++ys).getD (xs.length+n) z = ys.getD n z := by
  induction xs with
  | nil => simp
  | cons x xs ih => simpa only [List.cons_append,List.length_cons,Nat.succ_add,List.getD_cons_succ] using ih

/-- Actual earlier wire words (not a semantic matrix given to the next stage)
at the output of a winning mux. Missing candidates have the all-zero bit
vector by the separate selector equality. -/
theorem winner_ports {C : Config} {i e W base : ℕ} (A : ArrayAt C (i+1)) (u : Code C)
    (pins : List ℕ) (mem : Mem) (hb : Below base pins)
    (out : pins.map mem=result (C:=C) (i:=i) e W (some (u,A))) :
    ∀ j l a, let ws := wordSlice (C.K₁+C.K₂) W pins j l a
      Holds mem ws W (WiredRowsInput.lane (ComplexWire.encode e A.get) j l a) ∧ Below base ws := by
  intro j l a
  let k := C.K₁+C.K₂
  let n := componentIndex j l a
  have rep : pins.map mem = 1 :: (List.ofFn u ++ matrixBits e W A) := out
  have eqLen := congrArg List.length rep
  simp only [List.length_map,List.length_cons,List.length_append,List.length_ofFn,matrixBits_length] at eqLen
  have bound (t) (ht : t<W) : 1+k+n*W+t<pins.length := by
    have hn := index_lt j l a
    have max := Nat.mul_le_mul_right W (show n+1≤2*dim C (i+1)*dim C (i+1) from hn)
    rw [Nat.add_mul,Nat.one_mul] at max
    dsimp only [k] at *
    unfold matrixWidth at eqLen
    omega
  constructor
  · apply WiredScreen.holds_of_digits
    intro t ht
    have eq : (1+k+n*W+t)=(k+(n*W+t))+1 := by omega
    calc
      _ = (pins.map mem).getD (1+k+n*W+t) 0 := by
        rw [List.getD_eq_getElem (pins.map mem) _ (by rw [List.length_map];exact bound t ht),List.getElem_map,
          ←List.getD_eq_getElem pins _ (bound t ht)]
      _ = (List.ofFn u ++ matrixBits e W A).getD (k+(n*W+t)) 0 := by rw [rep,eq,List.getD_cons_succ]
      _ = (matrixBits e W A).getD (n*W+t) 0 := by
        simpa only [List.length_ofFn] using getAppend (List.ofFn u) (matrixBits e W A) (n*W+t) 0
      _ = _ := nth_matrix A j l a t ht
  · apply WiredScreen.wordPins_below
    intro t ht
    apply hb
    rw [List.getD_eq_getElem _ _ (bound t ht)]
    exact List.getElem_mem ..

end LinearQuerySynthesis.RandomSubcubic.WiredScreenCandidate

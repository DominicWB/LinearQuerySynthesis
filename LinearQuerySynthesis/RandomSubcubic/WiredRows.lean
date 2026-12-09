import LinearQuerySynthesis.RandomSubcubic.GateRows
import LinearQuerySynthesis.RandomSubcubic.PhysicalEmission

/-! Signed, shared four-coordinate arithmetic for a chronological sparse gate word.
Each layer increases the common dyadic denominator once, including on untouched
spectator rows. There are no temporary irrational numbers and no inner products
of length d. -/
namespace LinearQuerySynthesis.RandomSubcubic.WiredRows
open Exec WordNumerics SLC
set_option maxHeartbeats 1200000

/-- A signed one- or two-source entry; the output may be doubled. -/
inductive Atom (α : Type) where
  | one (x : α)
  | two (sub : Bool) (x y : α)
abbrev Form (α : Type) := Bool × Atom α

def form {d : ℕ} (r : Row d) (c : Fin 4) : Form (Fin d × Fin 4) :=
  match r with
  | .copy i => (true,.one (i,c))
  | .phase i adj =>
    ![(false,Atom.two (!adj) (i,2) (i,3)),
      (false,.two adj (i,3) (i,2)),
      (true,.two (!adj) (i,0) (i,1)),
      (true,.two adj (i,1) (i,0))] c
  | .butterfly i j sub =>
    ![(false,Atom.two sub (i,2) (j,2)),
      (false,.two sub (i,3) (j,3)),
      (true,.two sub (i,0) (j,0)),
      (true,.two sub (i,1) (j,1))] c

def applyZ {α : Type} (f : Form α) (get : α → ℤ) :=
  let x := match f.2 with
    | .one i => get i
    | .two s i j => if s then get i-get j else get i+get j
  if f.1 then x+x else x

def expr {α : Type} (f : Form α) (get : α → ℕ) : WExp :=
  let x := match f.2 with
    | .one i => WExp.var (get i)
    | .two s i j => if s then WExp.sub (.var (get i)) (.var (get j))
                     else WExp.add (.var (get i)) (.var (get j))
  if f.1 then .add x x else x

theorem expr_val {α : Type} (f : Form α) (get : α → ℕ) (v : ℕ → ℤ) :
    (expr f get).eval v = applyZ f (fun i => v (get i)) := by
  obtain ⟨b,m⟩ := f
  cases b <;> cases m with
  | one => rfl
  | two s i j => cases s <;> rfl

theorem expr_vars {α : Type} (f : Form α) (get : α → ℕ) (base : ℕ) (h : ∀ i, get i < base) :
    (expr f get).VarsLt base := by
  obtain ⟨b,m⟩ := f
  cases b <;> cases m with
  | one => simp [expr,WExp.VarsLt,h]
  | two s i j => cases s <;> simp [expr,WExp.VarsLt,h]

theorem expr_size {α : Type} (f : Form α) (get : α → ℕ) : (expr f get).size ≤ 3 := by
  obtain ⟨b,m⟩ := f
  cases b <;> cases m with
  | one => norm_num [expr,WExp.size]
  | two s i j => cases s <;> norm_num [expr,WExp.size]

theorem expr_mag {α : Type} (f : Form α) (get : α → ℕ) (B : ℕ) :
    (expr f get).mag (fun _ => B) ≤ 4*B := by
  obtain ⟨b,m⟩ := f
  cases b <;> cases m with
  | one => simp [expr,WExp.mag]; omega
  | two s i j => cases s <;> simp [expr,WExp.mag] <;> omega

theorem expr_safe {α : Type} (f : Form α) (get : α → ℕ) (B W : ℕ) (h : 4*B < 2^(W-1)) :
    (expr f get).MagOK (fun _ => B) W := by
  obtain ⟨b,m⟩ := f
  cases b <;> cases m with
  | one => simp [expr,WExp.MagOK,WExp.mag]; omega
  | two s i j => cases s <;> simp [expr,WExp.MagOK,WExp.mag] <;> omega

/-- Interpret four signed numerators at a common binary exponent. -/
def decode (b : ℕ) (x : Fin 4 → ℤ) : Coeff :=
  (⟨(x 0:ℚ)/2^b,(x 1:ℚ)/2^b⟩,⟨(x 2:ℚ)/2^b,(x 3:ℚ)/2^b⟩)

/-- Exact equality of the rational arrays, not just of the physical complex value. -/
theorem form_decodes {d : ℕ} (b : ℕ) (r : Row d) (get : Fin d → Fin 4 → ℤ) :
    decode (b+1) (fun c => applyZ (form r c) (fun x => get x.1 x.2)) =
    execRow (fun i => decode b (get i)) r := by
  cases r with
  | copy i =>
    ext <;> simp [form,decode,applyZ,execRow,pow_succ] <;> ring
  | phase i adj =>
    cases adj <;> ext <;>
      simp [form,decode,applyZ,execRow,pow_succ,sign,QC.ofQ] <;> ring
  | butterfly i j sub =>
    cases sub <;> ext <;> simp [form,decode,applyZ,execRow,pow_succ,QC.ofQ] <;> ring

abbrev cells (d k : ℕ) := d*(k*4)
abbrev Data (d k : ℕ) := Fin d → Fin k → Fin 4 → ℤ
def pos (d k : ℕ) : (Fin d × Fin k × Fin 4) ≃ Fin (cells d k) :=
  (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv

def read {d k : ℕ} (v : ℕ → ℤ) (o : ℕ) : Data d k :=
  fun i j c => v (o+(pos d k (i,j,c)).val)

def nextZ {d k : ℕ} (r : Fin d → Row d) (X : Data d k) : Data d k :=
  fun i j c => applyZ (form (r i) c) (fun x => X x.1 j x.2)

def runZ {d k : ℕ} : List (Fin d → Row d) → Data d k → Data d k
  | [], X => X
  | r::rs, X => runZ rs (nextZ r X)

def decoded {d k : ℕ} (b : ℕ) (X : Data d k) : ArrayPair d k :=
  (QArr.ofMat (Matrix.of fun i j => (decode b (X i j)).1), QArr.ofMat (Matrix.of fun i j => (decode b (X i j)).2))

theorem decoded_at {d k : ℕ} (b : ℕ) (X : Data d k) (i : Fin d) (j : Fin k) :
    atEntry (decoded b X) i j = decode b (X i j) := by simp only [atEntry,decoded,QArr.get_ofMat,Matrix.of_apply]

theorem step_at {d k : ℕ} (r : Fin d → Row d) (A : ArrayPair d k) (i : Fin d) (j : Fin k) :
    atEntry (step r A) i j = execRow (fun a => atEntry A a j) (r i) := by
  simp only [atEntry,step,QArr.get_ofMat_apply,Matrix.of_apply]

theorem next_decodes {d k : ℕ} (b : ℕ) (r : Fin d → Row d) (X : Data d k) (i : Fin d) (j : Fin k) :
    atEntry (decoded (b+1) (nextZ r X)) i j = atEntry (step r (decoded b X)) i j := by
  rw [decoded_at,step_at]
  simp only [decoded_at]
  exact form_decodes b (r i) (fun a => X a j)

theorem run_decodes {d k : ℕ} (b : ℕ) (rs : List (Fin d → Row d)) (X : Data d k)
    (i : Fin d) (j : Fin k) :
    atEntry (decoded (b+rs.length) (runZ rs X)) i j =
      atEntry (WordNumerics.run rs (decoded b X)) i j := by
  have aux (rs : List (Fin d → Row d)) (b : ℕ) (X : Data d k) (A : ArrayPair d k)
      (h : ∀ x y, atEntry (decoded b X) x y = atEntry A x y) :
      ∀ x y, atEntry (decoded (b+rs.length) (runZ rs X)) x y =
        atEntry (WordNumerics.run rs A) x y := by
    induction rs generalizing b X A with
    | nil => exact h
    | cons r rs ih =>
      have hh := ih (b+1) (nextZ r X) (step r A) (fun x y => by
        rw [next_decodes,step_at,step_at]
        simp_rw [h])
      simpa only [List.length_cons,runZ,WordNumerics.run,Nat.add_assoc,
        Nat.add_comm 1 rs.length] using hh
  exact aux rs b X _ (fun _ _ => rfl) i j


def node {d k : ℕ} (r : Fin d → Row d) (o : ℕ) (a : Fin (cells d k)) : WExp :=
  let (i,j,c) := (pos d k).symm a
  expr (form (r i) c) (fun x => o+(pos d k (x.1,j,x.2)).val)

def block {d : ℕ} (k : ℕ) (r : Fin d → Row d) (o : ℕ) :=
  List.ofFn (node (k:=k) r o)

@[simp] theorem block_length {d : ℕ} (k : ℕ) (r : Fin d → Row d) (o : ℕ) :
    (block k r o).length = cells d k := List.length_ofFn

theorem node_vars {d k : ℕ} (r : Fin d → Row d) (o : ℕ) (a : Fin (cells d k)) :
    (node r o a).VarsLt (o+cells d k) :=
  expr_vars _ _ _ (fun _ => Nat.add_lt_add_left (Fin.isLt _) _)

theorem block_ok {d : ℕ} (k : ℕ) (r : Fin d → Row d) (o : ℕ) :
    BlkOK (block k r o) (o+cells d k) := by
  intro e he
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp he
  exact node_vars r o i

theorem after_block {d k : ℕ} (r : Fin d → Row d) (o : ℕ) (v : ℕ → ℤ) :
    read (k:=k) (letsEval (block k r o) v (o+cells d k)) (o+cells d k) = nextZ r (read v o) := by
  funext i j c
  unfold read
  rw [letsEval_block _ _ _ (block_ok k r o), bEnv_at _ _ _ _ (by rw [block_length]; exact Fin.isLt _)]
  simp only [block,List.getElem_ofFn,node,Fin.eta,Equiv.symm_apply_apply,expr_val,nextZ]

/-- Full chronological program. Positions of the inputs and all intermediate
numerators are independent of the values of the input coefficients. -/
def program {d : ℕ} (k : ℕ) : List (Fin d → Row d) → ℕ → List WExp
  | [], _ => []
  | r::rs, o => block k r o ++ program k rs (o+cells d k)

@[simp] theorem program_length {d : ℕ} (k : ℕ) (rs : List (Fin d → Row d)) (o : ℕ) :
    (program k rs o).length = rs.length*cells d k := by
  induction rs generalizing o with
  | nil => simp [program]
  | cons r rs ih => simp only [program,List.length_append,block_length,ih,List.length_cons,Nat.succ_mul]; omega

theorem program_ok {d : ℕ} (k : ℕ) (rs : List (Fin d → Row d)) (o : ℕ) :
    LetsOK (program k rs o) (o+cells d k) := by
  induction rs generalizing o with
  | nil => intro i hi; simp [program] at hi
  | cons r rs ih =>
    exact LetsOK_append (block_ok k r o).letsOK (by simpa only [block_length] using ih (o+cells d k))

theorem after_program {d k : ℕ} (rs : List (Fin d → Row d)) (o : ℕ) (v : ℕ → ℤ) :
    read (k:=k) (letsEval (program k rs o) v (o+cells d k)) (o+rs.length*cells d k) = runZ rs (read v o) := by
  induction rs generalizing o v with
  | nil => simp [program,letsEval,runZ]
  | cons r rs ih =>
    simp only [program,letsEval_append,block_length,List.length_cons,runZ,Nat.succ_mul]
    rw [show o+(rs.length*cells d k+cells d k) = (o+cells d k)+rs.length*cells d k by omega,
      ih,after_block]

private theorem bounded_next {d k : ℕ} (r : Fin d → Row d) (o B : ℕ) (v : ℕ → ℤ)
    (hb : ∀ z < o+cells d k, |v z| ≤ B) :
    ∀ z < (o+cells d k)+cells d k, |letsEval (block k r o) v (o+cells d k) z| ≤ (4*B : ℕ) := by
  intro z hz
  by_cases h : z < o+cells d k
  · rw [letsEval_lt _ _ _ h]
    have H := hb _ h
    omega
  · let a : Fin (cells d k) := ⟨z-(o+cells d k),by omega⟩
    have hza : z = (o+cells d k)+a.val := by dsimp [a]; omega
    rw [hza,letsEval_block _ _ _ (block_ok k r o), bEnv_at _ _ _ _ (by rw [block_length]; exact a.isLt)]
    change |((List.ofFn (node (k:=k) r o))[a.val]).eval v| ≤ _
    rw [List.getElem_ofFn]
    have hv := WExp.abs_eval_le (B:=fun _ => B) hb (node_vars r o a)
    exact hv.trans (by exact_mod_cast expr_mag (form _ _) _ B)

/-- A bound on all physical scalar slots after the entire chronological prefix. -/
theorem after_bound {d k : ℕ} (rs : List (Fin d → Row d)) (o B : ℕ) (v : ℕ → ℤ)
    (hx : ∀ z < o+cells d k, |v z| ≤ B) :
    ∀ z < (o+rs.length*cells d k)+cells d k,
      |letsEval (program k rs o) v (o+cells d k) z| ≤ (4^rs.length*B : ℕ) := by
  induction rs generalizing o B v with
  | nil => simpa [program,letsEval] using hx
  | cons r rs ih =>
    rw [program,letsEval_append,block_length,List.length_cons,Nat.succ_mul,pow_succ,Nat.mul_assoc]
    rw [show o+(rs.length*cells d k+cells d k) = (o+cells d k)+rs.length*cells d k by omega]
    exact ih _ _ _ (bounded_next r o B v hx)

theorem program_safe {d k W : ℕ} (rs : List (Fin d → Row d)) (o B : ℕ) (v : ℕ → ℤ)
    (hb : ∀ z < o+cells d k, |v z| ≤ B) (hw : 4^rs.length*B < 2^(W-1)) :
    LetsIn W (program k rs o) v (o+cells d k) := by
  induction rs generalizing o B v with
  | nil => trivial
  | cons r rs ih =>
    have he : 4^(r::rs).length*B = 4^rs.length*(4*B) := by rw [List.length_cons,pow_succ,Nat.mul_assoc]
    have hs : 4*B < 2^(W-1) := (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide : 0<4))).trans_lt (he ▸ hw)
    apply (LetsIn_append ..).2
    constructor
    · apply LetsIn_block _ _ _ _ (block_ok k r o)
      intro e he'
      obtain ⟨a,rfl⟩ := List.mem_ofFn.mp he'
      exact WExp.allIn_of_magOK (B:=fun _ => B) hb (node_vars r o a) (expr_safe _ _ _ _ hs)
    · simpa only [block_length] using ih _ (4*B) _ (bounded_next r o B v hb) (he ▸ hw)

private theorem block_size {d : ℕ} (k : ℕ) (r : Fin d → Row d) (o : ℕ) :
    letsSize (block k r o) ≤ cells d k * 3 := by
  have aux (es : List WExp) (h : ∀ e∈es, e.size ≤ 3) : letsSize es ≤ es.length*3 := by
    induction es with
    | nil => simp [letsSize]
    | cons e es ih =>
      have h0 := h e (by simp)
      have hh := ih (fun x hx => h x (by simp [hx]))
      simp only [letsSize,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul] at *
      omega
  apply (aux _ ?_).trans_eq (by rw [block_length])
  intro e he
  obtain ⟨a,rfl⟩ := List.mem_ofFn.mp he
  exact expr_size _ _

theorem program_size {d : ℕ} (k : ℕ) (rs : List (Fin d → Row d)) (o : ℕ) :
    letsSize (program k rs o) ≤ rs.length*cells d k*3 := by
  induction rs generalizing o with
  | nil => simp [program,letsSize]
  | cons r rs ih =>
    rw [program,letsSize_append]
    exact (Nat.add_le_add (block_size k r o) (ih _)).trans_eq (by simp [Nat.succ_mul];ring)

def gates {d : ℕ} (k W : ℕ) (rs : List (Fin d → Row d)) :=
  wcirc W (cells d k) (letsProg (cells d k) (program k rs 0))

def output {d : ℕ} (k W : ℕ) (rs : List (Fin d → Row d)) (i : Fin d) (j : Fin k) (c : Fin 4) :=
  let es := program k rs 0
  wout W (cells d k) (letsProg (cells d k) es)
    (letsReg (cells d k) es (rs.length*cells d k+(pos d k (i,j,c)).val))

theorem gate_count {d : ℕ} (k W : ℕ) (rs : List (Fin d → Row d)) :
    (gates k W rs).length ≤ 2+6*W^2*(rs.length*cells d k*3) :=
  (length_letsCirc_le ..).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (program_size k rs 0)) _)

theorem circuit {d k W : ℕ} (rs : List (Fin d → Row d)) (v : ℕ → ℤ) (B : ℕ)
    (hW : 1 ≤ W) (hx : ∀ i < cells d k, |v i| ≤ B) (hfit : 4^rs.length*B < 2^(W-1)) :
    WF (cells d k*W) (gates k W rs) ∧ ∀ i j c,
    Holds (SLC.run (inBits W (cells d k) v) (cells d k*W) (gates k W rs)) (output k W rs i j c) W
      (runZ rs (read v 0) i j c) := by
  have hb : B < 2^(W-1) := (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide : 0<4))).trans_lt hfit
  have hok := program_ok k rs 0
  have hsafe := program_safe rs 0 B v (by simpa) hfit
  rw [Nat.zero_add] at hok hsafe
  obtain ⟨hw,vals,_⟩ := letCirc_spec hW hok v
    (fun i hi => WExp.inRange_of_abs (hx i hi) hb) hsafe
  refine ⟨hw,?_⟩
  intro i j c
  let idx := (pos d k (i,j,c)).val
  have hi : idx < cells d k := Fin.isLt _
  have he := congrFun (congrFun (congrFun (after_program (k:=k) rs 0 v) i) j) c
  simp only [Nat.zero_add,read] at he
  have hh := vals (rs.length*cells d k+idx) (by rw [program_length];omega)
  exact he ▸ hh

end LinearQuerySynthesis.RandomSubcubic.WiredRows

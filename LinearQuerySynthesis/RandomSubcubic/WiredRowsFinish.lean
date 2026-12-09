import LinearQuerySynthesis.RandomSubcubic.WiredRows
import LinearQuerySynthesis.RandomSubcubic.OracleRecords

/-! Emit the final conversion of the four exact signed coefficients to the
two dyadic numerators consumed by the actual randomised record reader. -/
namespace LinearQuerySynthesis.RandomSubcubic.WiredRowsFinish
open Exec SLC WiredRows WordNumerics OracleRecords
set_option maxHeartbeats 1000000

def rho (b : ℕ) := Nat.sqrt ⌊(1/2:ℚ) * 4^b⌋₊

theorem rho_eq (b : ℕ) : (rootQ b 3).re = (rho b : ℚ)/2^b := by
  simp [rootQ,halfAngle,qsqrt,rho]

theorem rho_le (b : ℕ) : rho b ≤ 2^b := by
  have h : ⌊(1/2:ℚ)*4^b⌋₊ ≤ 4^b := by
    apply Nat.floor_le_of_le
    push_cast
    linarith [show (0:ℚ)≤4^b by positivity]
  have he : (4:ℕ)^b=(2^b)^2 := by rw [←pow_mul, Nat.mul_comm, pow_mul]; norm_num
  have h2 := (Nat.sqrt_le' _).trans (h.trans_eq he)
  change (rho b)^2 ≤ (2^b)^2 at h2
  exact (Nat.pow_le_pow_iff_left (by decide : (2:ℕ)≠0)).1 h2

def numer (b E : ℕ) (x y : ℤ) : ℤ :=
  ((2^b:ℤ)*x+(rho b : ℤ)*y)/2^E

theorem numer_eq (b E : ℕ) (x y : ℤ) :
    (numer b E x y : ℚ)/2^b =
      rndQ b ((x:ℚ)/2^E + (rootQ b 3).re*((y:ℚ)/2^E)) := by
  have eq : ((x:ℚ)/2^E + (rootQ b 3).re*((y:ℚ)/2^E)) * 2^b =
      (((2^b:ℤ)*x+(rho b:ℤ)*y : ℤ):ℚ)/((2^E:ℕ):ℚ) := by
    rw [rho_eq];push_cast;field_simp
  rw [rndQ,eq,Rat.floor_intCast_div_natCast]
  simp [numer]

def component {d k : ℕ} (b E : ℕ) (X : Data d k) (i : Fin d) (j : Fin k) (part : Fin 2) : ℤ :=
  numer b E (X i j ⟨part,by omega⟩) (X i j ⟨part+2,by omega⟩)

theorem component_decodes {d k : ℕ} (b E : ℕ) (rs : List (Fin d → Row d)) (X : Data d k)
    {A : WordNumerics.ArrayPair d k}
    (h : ∀ i j, atEntry A i j = atEntry (decoded E X) i j) (i : Fin d) (j : Fin k) :
    let Y := runZ rs X
    (finish b (WordNumerics.run rs A)).get i j =
      ⟨(component b (E+rs.length) Y i j 0 : ℚ)/2^b,
       (component b (E+rs.length) Y i j 1 : ℚ)/2^b⟩ := by
  have congRun : ∀ (rs' : List (Fin d → Row d)) (src dst : ArrayPair d k),
      (∀ i j, atEntry src i j = atEntry dst i j) →
      ∀ i j, atEntry (WordNumerics.run rs' src) i j = atEntry (WordNumerics.run rs' dst) i j := by
    intro rs'
    induction rs' with
    | nil => exact fun _ _ h' => h'
    | cons r rs' ih =>
      intro src dst e x y
      exact ih _ _ (fun a l => by rw [step_at,step_at];simp_rw [e]) x y
  have hxy := (congRun rs _ _ h i j).trans (run_decodes E rs X i j).symm
  rw [decoded_at] at hxy
  have hr := congrArg Prod.fst hxy
  have hi := congrArg Prod.snd hxy
  dsimp only [atEntry] at hr hi
  dsimp only
  simp only [finish,QArr.get_ofMat_apply,rndM,hr,hi,component,numer_eq]
  apply QC.ext <;> simp [WiredRows.decode,rndC,QC.ofQ]

def index (d k : ℕ) : (Fin d × Fin k × Fin 2) ≃ Fin (d*(k*2)) :=
  (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv

def fExpr (b E x y : ℕ) : WExp :=
  .sar (.add (.mul (.cst (2^b)) (.var x)) (.mul (.cst (rho b)) (.var y))) E

theorem f_val (b E x y : ℕ) (v : ℕ → ℤ) :
    (fExpr b E x y).eval v = numer b E (v x) (v y) := rfl

def term {d k : ℕ} (b E o : ℕ) (z : Fin (d*(k*2))) : WExp :=
  let p := (index d k).symm z
  let atPos (c : Fin 4) := o+(pos d k (p.1,p.2.1,c)).val
  fExpr b E (atPos ⟨p.2.2,by omega⟩) (atPos ⟨p.2.2+2,by omega⟩)

def finBlock (d k b E o : ℕ) := List.ofFn (term (d:=d) (k:=k) b E o)

theorem term_vars {d k : ℕ} (b E o : ℕ) (a : Fin (d*(k*2))) : (term b E o a).VarsLt (o+cells d k) :=
  ⟨⟨trivial, Nat.add_lt_add_left (Fin.isLt _) _⟩,⟨trivial,Nat.add_lt_add_left (Fin.isLt _) _⟩⟩

theorem fin_ok (d k b E o : ℕ) : BlkOK (finBlock d k b E o) (o+cells d k) := by
  intro w hw; obtain ⟨a,rfl⟩ := List.mem_ofFn.mp hw; exact term_vars b E o a

theorem fin_at {d k : ℕ} (b E o : ℕ) (v : ℕ → ℤ) (i : Fin d) (j : Fin k) (part : Fin 2) :
    letsEval (finBlock d k b E o) v (o+cells d k) (o+cells d k+(index d k (i,j,part)).val) =
      component b E (read v o) i j part := by
  rw [letsEval_block _ _ _ (fin_ok d k b E o), bEnv_at _ _ _ _ (by simp only [finBlock,List.length_ofFn];exact Fin.isLt _)]
  simp only [finBlock,List.getElem_ofFn,Fin.eta,term,Equiv.symm_apply_apply,f_val]
  rfl

private theorem fSafe {b E x y B W : ℕ} (h : 2^(b+1)*(B+1) < 2^(W-1)) :
    (fExpr b E x y).MagOK (fun _ => B) W := by
  have hρ := rho_le b
  have hh := Nat.mul_le_mul_right B hρ
  have hp : 0<2^b := Nat.two_pow_pos _
  have hB : B≤2^b*B := Nat.le_mul_of_pos_left _ hp
  simp only [pow_succ,Nat.mul_add,Nat.mul_one,Nat.mul_assoc] at h
  have hprod : 2^b*(2*B)=2^b*B+2^b*B := by ring
  have hab : ((2:ℤ)^b).natAbs = 2^b := by simp
  simp only [fExpr,WExp.MagOK,WExp.mag,Int.natAbs_natCast,hab]
  omega

theorem fin_safe {d k W : ℕ} (b E o B : ℕ) (v : ℕ → ℤ)
    (hb : ∀ z < o+cells d k, |v z| ≤ B) (h : 2^(b+1)*(B+1)<2^(W-1)) :
    LetsIn W (finBlock d k b E o) v (o+cells d k) := by
  apply LetsIn_block _ _ _ _ (fin_ok d k b E o)
  intro z hz
  obtain ⟨a,rfl⟩ := List.mem_ofFn.mp hz
  exact WExp.allIn_of_magOK (B:=fun _ => B) hb (term_vars b E o a) (fSafe h)

def complete {d : ℕ} (k b E : ℕ) (rs : List (Fin d → Row d)) :=
  program k rs 0 ++ finBlock d k b (E+rs.length) (rs.length*cells d k)

def emitted {d : ℕ} (k W b E : ℕ) (rs : List (Fin d → Row d)) :=
  wcirc W (cells d k) (letsProg (cells d k) (complete k b E rs))

def out {d : ℕ} (k W b E : ℕ) (rs : List (Fin d → Row d)) (i : Fin d) (j : Fin k) (part : Fin 2) :=
  let es := complete k b E rs
  let slot := (rs.length*cells d k+cells d k)+(index d k (i,j,part)).val
  wout W (cells d k) (letsProg (cells d k) es) (letsReg (cells d k) es slot)

theorem append_at {d k : ℕ} (b E : ℕ) (v : ℕ → ℤ) (rs : List (Fin d → Row d))
    (i : Fin d) (j : Fin k) (a : Fin 2) :
    letsEval (complete k b E rs) v (cells d k) (rs.length*cells d k+cells d k+(index d k (i,j,a)).val) =
      component b (E+rs.length) (runZ rs (read v 0)) i j a := by
  rw [complete,letsEval_append,program_length, Nat.add_comm (cells d k),fin_at]
  have h := after_program (k:=k) rs 0 v
  simp only [Nat.zero_add] at h
  rw [h]

theorem fin_size (d k b E o : ℕ) :
    letsSize (finBlock d k b E o) = d*(k*2)*6 := by
  have hh (a : Fin (d*(k*2))) : (term b E o a).size=6 := by rfl
  simp [letsSize,finBlock, List.map_ofFn,Function.comp_def,hh]

theorem emission_count {d : ℕ} (k W b E : ℕ) (rs : List (Fin d → Row d)) :
    (emitted k W b E rs).length ≤ 2+6*W^2*(rs.length*cells d k*3+d*(k*2)*6) := by
  apply (length_letsCirc_le ..).trans
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_left
  rw [complete,letsSize_append,fin_size]
  exact Nat.add_le_add_right (program_size k rs 0) _

theorem ready {d k W : ℕ} (b E : ℕ) (rs : List (Fin d → Row d))
    (v : ℕ → ℤ) (B : ℕ) (hx : ∀ u<cells d k, |v u|≤B)
    (hf : 2^(b+1)*(4^rs.length*B+1)<2^(W-1)) :
    LetsOK (complete k b E rs) (cells d k) ∧ LetsIn W (complete k b E rs) v (cells d k) ∧
      ∀ u<cells d k, InRange W (v u) := by
  let m := cells d k
  let z := rs.length*m
  have h0 : 4^rs.length*B < 2^(W-1) :=
    (Nat.le_succ _).trans_lt ((Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)).trans_lt hf)
  have hB : B < 2^(W-1) := (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide : 0<4))).trans_lt h0
  have hok : LetsOK (complete k b E rs) m := by
    apply LetsOK_append
    · simpa using program_ok k rs 0
    · rw [program_length,Nat.add_comm m]
      exact (fin_ok d k b (E+rs.length) z).letsOK
  have hs : LetsIn W (complete k b E rs) v m := by
    apply (LetsIn_append ..).2
    constructor
    · simpa using program_safe (k:=k) rs 0 B v (by simpa using hx) h0
    · rw [program_length,Nat.add_comm m]
      apply fin_safe b (E+rs.length) z (4^rs.length*B) _ _ hf
      simpa [z,m] using after_bound (k:=k) rs 0 B v (by simpa using hx)
  exact ⟨hok,hs,fun i hi => WExp.inRange_of_abs (hx i hi) hB⟩

/-- One physical list: every signed numerator on its output represents
the computed Gaussian dyadic after the last rounding. -/
theorem emission_spec {d k W : ℕ} (b E : ℕ) (rs : List (Fin d → Row d))
    (v : ℕ → ℤ) (B : ℕ) (hW : 1≤W) (hx : ∀ u<cells d k, |v u|≤B)
    (hf : 2^(b+1)*(4^rs.length*B+1)<2^(W-1)) :
    WF (cells d k*W) (emitted k W b E rs) ∧ ∀ i j a,
      Holds (SLC.run (inBits W (cells d k) v) (cells d k*W) (emitted k W b E rs))
        (out k W b E rs i j a) W (component b (E+rs.length) (runZ rs (read v 0)) i j a) := by
  let m := cells d k
  obtain ⟨hok,hs,hin⟩ := ready b E rs v B hx hf
  obtain ⟨wf,vals,_⟩ := letCirc_spec hW hok v hin hs
  refine ⟨wf,?_⟩
  intro i j a
  rw [←append_at b E v rs i j a]
  apply vals
  simp only [complete,List.length_append,program_length,finBlock,List.length_ofFn]
  have := (index d k (i,j,a)).isLt
  omega

/-- A common input envelope 2^w gives a working width growing *additively*
in precision and word length, also on failing candidates. -/
def width (w b g : ℕ) := w+b+2*g+4

theorem width_safe {w B : ℕ} (b g : ℕ) (hB : B ≤ 2^w) :
    2^(b+1)*(4^g*B+1) < 2^(width w b g-1) := by
  have he : 4^g = 2^(2*g) := by rw [Nat.pow_mul]
  have bound : 4^g*B ≤ 2^(2*g+w) := by rw [he,Nat.pow_add]; exact Nat.mul_le_mul_left _ hB
  have h₁ := Nat.two_pow_pos (2*g+w)
  have hh : 4^g*B+1 ≤ 2^(2*g+w+1) := by rw [pow_succ];omega
  calc
    _ ≤ _ := Nat.mul_le_mul_left (2^(b+1)) hh
    _ = 2^(b+1+(2*g+w+1)) := (Nat.pow_add ..).symm
    _ < _ := Nat.pow_lt_pow_right (by decide) (by unfold width;omega)

/-- Specialisation to the exact public bank and its actual mixed full array.
There is no intermediate per-letter bound in this theorem. The initial four
words encode the supplied Gaussian dyadic using a zero irrational coefficient. -/
theorem mixed_bank {C : Config} (bank : Bank C) (i : ℕ) (c : Code C) (X : ArrayAt C (i+1))
    (E w : ℕ) (v : ℕ → ℤ)
    (hx : ∀ u<cells (dim C (i+1)) (dim C (i+1)), |v u| ≤ (2^w : ℕ))
    (initial : ∀ x y, atEntry (X, QArr.ofMat 0) x y =
      atEntry (decoded E (read (d:=dim C (i+1)) (k:=dim C (i+1)) v 0)) x y) :
    let d := dim C (i+1)
    let rs := bank.rows i c
    let b := C.mixBits i
    let W := width w b rs.length
    let gs := emitted d W b E rs
    let z := fun x y a => component b (E+rs.length) (runZ rs (read (k:=d) v 0)) x y a
    WF (cells d d*W) gs ∧
      (∀ x y a, Holds (SLC.run (inBits W (cells d d) v) (cells d d*W) gs)
        (out d W b E rs x y a) W (z x y a)) ∧
      (∀ x y, (mixed bank i X c).get x y = ⟨(z x y 0 : ℚ)/2^b,(z x y 1 : ℚ)/2^b⟩) ∧
      gs.length ≤ 2+6*W^2*(rs.length*cells d d*3+d*(d*2)*6) := by
  dsimp only
  obtain ⟨hw,hs⟩ := emission_spec (W:=width w (C.mixBits i) (bank.rows i c).length) (C.mixBits i) E (bank.rows i c) v (2^w)
      (by unfold width;omega) hx (width_safe (C.mixBits i) (bank.rows i c).length (B:=2^w) (w:=w) le_rfl)
  exact ⟨hw,hs,component_decodes _ _ _ _ initial, emission_count ..⟩

end LinearQuerySynthesis.RandomSubcubic.WiredRowsFinish

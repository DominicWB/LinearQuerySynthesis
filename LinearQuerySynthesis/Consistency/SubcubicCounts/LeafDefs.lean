import LinearQuerySynthesis.Consistency.SubcubicCounts.FieldRead
import LinearQuerySynthesis.RandomSubcubic.RecordTerminalStack
import LinearQuerySynthesis.RandomSubcubic.WiredArrayCap
import LinearQuerySynthesis.RandomSubcubic.RecordWordMask

/-! Definitions and lemmas for `LinearQuerySynthesis.Consistency.SubcubicCounts.LeafDefs` (`fexp`, `floorW`, `prm`, `idxW`, `colBits`, `colD`, ...). -/
namespace LinearQuerySynthesis.RandomSubcubic.RecordTerminalLeaf
open SLC Exec TermS WiredProduct WiredChain OracleRecords ComplexFeedbackInput RecordRoot
attribute [local instance 2000] Enum.instPi
set_option synthInstance.maxSize 8192

section Defs
variable (C : Config) (es : ℕ → ℕ)

/-- Field exponent of the record reader: dominates `K₁`, `K₂`, `Bbits` and `2(d+1)(Q+1)`. -/
def fexp : ℕ := C.K₁+C.K₂+C.Bbits+Nat.clog 2 (2*(C.d₀+1)*(C.Q+1))+1
/-- Signed width of the prefix-floor module. -/
def floorW : ℕ := fexp C+2*(es 0+3)+4
/-- Parameters of the terminal stack: column words of width `es 0 + 4`, magnitudes `≤ 2^(es 0+3)`. -/
def prm : RecordTerminalFront.Params := ⟨C.d₀,C.Q,es 0,es 0+3,C.prec,C.Bbits,floorW C es⟩
/-- Width of the offset and label words fed to the record reader. -/
def idxW : ℕ := RecordTerminalRead.Idx.W C.d₀ (fexp C)
/-- Number of column-index bits. -/
def colBits : ℕ := Nat.clog 2 (C.d₀+C.L)
/-- Radix below the column index of `TReg`. -/
def colD : ℕ := Enum.card (TW C.d₀ C.K₁ C.K₂ C.Q)
/-- Radix below the label word of the scratch `Scr`. -/
def labD : ℕ := C.Q*(2^C.K₂*2^C.K₁)
def tag₁ : ℕ := Enum.equiv (recordTag C 0 0)
def tag₂ : ℕ := Enum.equiv (recordTag C 0 1)

def base₀ : ℕ := cap (dim C 0) (AssembledBit.W C) (es 0)
def zP : ℕ := num (z (dim C 0) (AssembledBit.W C) (es 0))
def oP : ℕ := num (o (dim C 0) (AssembledBit.W C) (es 0))
def tagP : List ℕ := word (@tag (dim C 0) (AssembledBit.W C) (es 0))
def regP : List ℕ := word (@reg (dim C 0) (AssembledBit.W C) (es 0))
def mat : ArrayPins (dim C 0) := matrix (dim C 0) (AssembledBit.W C) (es 0)

def capG : List Gt := WiredArrayCap.gates (base₀ C es) (es 0+4) (es 0) (mat C es)
def flagP : ℕ := WiredArrayCap.flag (base₀ C es) (dim C 0) (es 0+4) (es 0)
def base₁ : ℕ := base₀ C es+(capG C es).length
def t1G : List Gt := RecordDispatchTags.test (base₁ C es) (tagP C es) (tag₁ C)
def q₁ : ℕ := base₁ C es+(t1G C es).length-1
def base₂ : ℕ := base₁ C es+(t1G C es).length
def t2G : List Gt := RecordDispatchTags.test (base₂ C es) (tagP C es) (tag₂ C)
def q₂ : ℕ := base₂ C es+(t2G C es).length-1
def base₃ : ℕ := base₂ C es+(t2G C es).length
def jG : List Gt := FieldRead.gates (base₃ C es) (AssembledBit.W C) (colD C) (C.d₀+C.L) (regP C es)
def jP : List ℕ :=
  FieldRead.pins (base₃ C es) (AssembledBit.W C) (colD C) (C.d₀+C.L) (colBits C) (regP C es)
def base₄ : ℕ := base₃ C es+(jG C es).length
def tG : List Gt := FieldRead.gates (base₄ C es) (AssembledBit.W C) 1 C.Q (regP C es)
def tP : List ℕ := FieldRead.pins (base₄ C es) (AssembledBit.W C) 1 C.Q (idxW C) (regP C es)
def base₅ : ℕ := base₄ C es+(tG C es).length
def nG : List Gt := FieldRead.gates (base₅ C es) (AssembledBit.W C) (labD C) (2^C.K₁) (regP C es)
def nP : List ℕ :=
  FieldRead.pins (base₅ C es) (AssembledBit.W C) (labD C) (2^C.K₁) (idxW C) (regP C es)
def base₆ : ℕ := base₅ C es+(nG C es).length
/-- Guard, tag tests and field reads. -/
def pre : List Gt := capG C es++(t1G C es++(t2G C es++(jG C es++(tG C es++nG C es))))
def sel : Circuit := RecordTerminalColumn.selection (mat C es) (es 0+4) (zP C es) (base₆ C es) (jP C es)
def base₇ : ℕ := base₆ C es+(sel C es).code.length
def cols (t : ℕ) : List ℕ := RecordTerminalColumn.coord (sel C es).out (es 0+4) t
def stack : Circuit := RecordTerminalStack.circuit (prm C es) (fexp C) C.K₁ C.K₂ (base₇ C es)
  (zP C es) (oP C es) (q₁ C es) (q₂ C es) (cols C es) (tP C es) (nP C es)
def base₈ : ℕ := base₇ C es+(stack C es).code.length
def maskG : List Gt := RecordWordMask.gates (flagP C es) (stack C es).out

/-- **The terminal circuit** on the level-0 state pins. -/
def circuit : Circuit :=
  ⟨pre C es++((sel C es).code++((stack C es).code++maskG C es)),
    RecordWordMask.pins (base₈ C es) (stack C es).out.length⟩

/-- Memories after each stage of the prefix, on the level-0 state of `x`. -/
def m₀ (x : WiredChainOracle.State C 0) : Mem := state C es 0 x
def m₁ (x : WiredChainOracle.State C 0) : Mem := run (m₀ C es x) (base₀ C es) (capG C es)
def m₂ (x : WiredChainOracle.State C 0) : Mem := run (m₁ C es x) (base₁ C es) (t1G C es)
def m₃ (x : WiredChainOracle.State C 0) : Mem := run (m₂ C es x) (base₂ C es) (t2G C es)
def m₄ (x : WiredChainOracle.State C 0) : Mem := run (m₃ C es x) (base₃ C es) (jG C es)
def m₅ (x : WiredChainOracle.State C 0) : Mem := run (m₄ C es x) (base₄ C es) (tG C es)
def m₆ (x : WiredChainOracle.State C 0) : Mem := run (m₅ C es x) (base₅ C es) (nG C es)
def m₇ (x : WiredChainOracle.State C 0) : Mem := run (m₆ C es x) (base₆ C es) (sel C es).code
def m₈ (x : WiredChainOracle.State C 0) : Mem := run (m₇ C es x) (base₇ C es) (stack C es).code

/-- Explicit gate budget of `circuit`, term by term in the order of the gate list. -/
def bound : ℕ :=
  let d := C.d₀
  let W := AssembledBit.W C
  let n := WiredArrayCap.N d
  let V := WiredArrayCap.dimW (es 0+4) (es 0)
  (n*V+3+6*V^2*(12*n+1))+(2*W+1)+(2*W+1)+
    FieldRead.cost W (colD C) (C.d₀+C.L)+FieldRead.cost W 1 C.Q+FieldRead.cost W (labD C) (2^C.K₁)+
    3*(2*d*(es 0+4))*(2^colBits C-1)+
    ((prm C es).cap+RecordTerminalPort.bound d (fexp C) C.K₁ C.K₂)+(C.K₁+C.K₂)
end Defs

/-! ### Arithmetic side conditions -/

theorem numW_of_lt {m : Mem} {ps : List ℕ} {W q : ℕ} (H : Holds m ps W (q:ℤ)) (hq : q<2^W) :
    numW m ps=q := by
  have e := H.2
  rw [Int.emod_eq_of_lt (Int.natCast_nonneg q) (by exact_mod_cast hq)] at e
  exact_mod_cast e

theorem tagNat_eq {C : Config} (t s : Tag C) : tagNat t=(Enum.equiv s : ℕ) ↔ t=s := by
  unfold tagNat
  constructor
  · intro h
    exact Enum.equiv.injective (Fin.ext h)
  · rintro rfl
    rfl

theorem natAbs_le {U : ℕ} {y : ℤ} (h : InRange U y) : y.natAbs≤2^(U-1) := by
  have a := h.1
  have b := h.2
  have c : |y|≤(2:ℤ)^(U-1) := abs_le.mpr ⟨a,b.le⟩
  have d : ((y.natAbs:ℕ):ℤ)≤((2^(U-1):ℕ):ℤ) := by
    rw [Int.natCast_natAbs]
    push_cast
    exact c
  exact_mod_cast d

theorem small_mass (q : QC) (hr : |q.re|≤2) (hi : |q.im|≤2) : QC.normSq q/4≤2 := by
  have re := abs_le.mp hr
  have im := abs_le.mp hi
  unfold QC.normSq
  nlinarith [mul_nonneg (show 0≤2-q.re by linarith) (show 0≤2+q.re by linarith),
    mul_nonneg (show 0≤2-q.im by linarith) (show 0≤2+q.im by linarith)]

theorem normSq_zero : QC.normSq (0:QC)/4=0 := by
  simp [QC.normSq]

section Bounds
variable (C : Config)

theorem fexp_facts : 0<fexp C ∧ C.Q+1≤2^fexp C ∧ 2^C.Bbits≤2^fexp C ∧ 2*C.d₀≤2^fexp C ∧
    2*C.d₀*C.Q≤2^fexp C ∧ 2*(C.d₀+1)*(C.Q+1)≤2^fexp C ∧ 2^C.K₁≤2^fexp C ∧ C.K₂≤fexp C ∧
    Nat.clog 2 (C.d₀+1)≤fexp C := by
  let c := Nat.clog 2 (2*(C.d₀+1)*(C.Q+1))
  have hc : 2*(C.d₀+1)*(C.Q+1)≤2^c := Nat.le_pow_clog (by decide) _
  have cf : c≤fexp C := by unfold fexp; omega
  have pc : 2^c≤2^fexp C := Nat.pow_le_pow_right (by decide) cf
  have big := hc.trans pc
  have q1 : C.Q+1≤2*(C.d₀+1)*(C.Q+1) := Nat.le_mul_of_pos_left _ (by omega)
  have d1 : 2*C.d₀≤2*(C.d₀+1)*(C.Q+1) := by nlinarith
  have dq : 2*C.d₀*C.Q≤2*(C.d₀+1)*(C.Q+1) := by nlinarith
  have cl : Nat.clog 2 (C.d₀+1)≤c := Nat.clog_mono_right 2 (by nlinarith)
  refine ⟨by unfold fexp;omega,q1.trans big,Nat.pow_le_pow_right (by decide) (by unfold fexp;omega),
    d1.trans big,dq.trans big,big,Nat.pow_le_pow_right (by decide) (by unfold fexp;omega),
    by unfold fexp;omega,cl.trans cf⟩

end Bounds



section Tags
variable (C : Config)

theorem card_zero [NeZero C.Q] : card C 0=(C.d₀+C.L)*colD C := rfl

theorem colD_pos [NeZero C.Q] : 0<colD C := by
  have h := AssembledBit.card_pos C 0
  rw [card_zero] at h
  exact Nat.pos_of_ne_zero (fun e => by rw [e,Nat.mul_zero] at h;exact lt_irrefl 0 h)

theorem labD_pos [NeZero C.Q] : 0<labD C := Nat.mul_pos (NeZero.pos _) (by positivity)

theorem tag_test {m : Mem} {ps : List ℕ} {t : Tag C}
    (H : Holds m ps (AssembledBit.W C) (tagNat t:ℤ)) (R : InRange (AssembledBit.W C) (tagNat t:ℤ))
    (s : Tag C) : ((if numW m ps=(Enum.equiv s : ℕ) then 1 else 0 : ZMod 2)=1 ↔ t=s) := by
  have lt : tagNat t<2^AssembledBit.W C := by
    have a : (tagNat t:ℤ)<2^AssembledBit.W C :=
      R.2.trans_le (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ 1))
    exact_mod_cast a
  rw [numW_of_lt H lt,←tagNat_eq t s]
  by_cases h : tagNat t=(Enum.equiv s : ℕ)
  · simp [h]
  · simp only [h,iff_false]
    decide

theorem tags_ne : recordTag C 0 0≠recordTag C 0 1 := by
  intro h
  have e : ((recordTag C 0 0).2 : Fin 8)=(recordTag C 0 1).2 := congrArg Prod.snd h
  exact absurd e (by simp [recordTag])
end Tags

end LinearQuerySynthesis.RandomSubcubic.RecordTerminalLeaf

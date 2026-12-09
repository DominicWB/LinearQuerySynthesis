import LinearQuerySynthesis.RandomSubcubic.PublishedBit
import LinearQuerySynthesis.RandomSubcubic.ComplexRootWords

/-! Canonical finite port ABI for a one-child classical oracle reader.
All tag/register bits are live. The root matrix is finite, signed input advice;
a child matrix occupies the identical layout with its own dimension and grid.
No gate is charged here for arithmetic that the caller has not implemented. -/
namespace LinearQuerySynthesis.RandomSubcubic.RecordRoot
open SLC WiredProduct OracleRecords ComplexWireChain ComplexFeedbackInput
set_option synthInstance.maxSize 8192

abbrev Slot (d W e : ℕ) := Bool ⊕ Fin W ⊕ Fin W ⊕ (Fin d × Fin d × Fin 2 × Fin (e+4))
abbrev cap (d W e : ℕ) := Enum.card (Slot d W e)
theorem length_formula (d W e : ℕ) : cap d W e = 2 + 2*W + 2*d*d*(e+4) := by
  change 2+(W+(W+d*(d*(2*(e+4)))))=_
  ring

abbrev z (d W e : ℕ) : Slot d W e := .inl false
abbrev o (d W e : ℕ) : Slot d W e := .inl true
abbrev tag {d W e : ℕ} (i : Fin W) : Slot d W e := .inr (.inl i)
abbrev reg {d W e : ℕ} (i : Fin W) : Slot d W e := .inr (.inr (.inl i))
abbrev valSlot {d W e : ℕ} (i j : Fin d) (k : Fin 2) (l : Fin (e+4)) : Slot d W e :=
  .inr (.inr (.inr (i,j,k,l)))

def slots {d W e : ℕ} {α : Type} (f : Slot d W e → α) :=
  List.ofFn fun j : Fin (cap d W e) => f (Enum.equiv.symm j)

def cell {d W e : ℕ} (X : Exec.QArr d d) (q v : ℕ) : Slot d W e → ZMod 2
  | .inl b => if b then 1 else 0
  | .inr (.inl j) => digit W (q:ℤ) j
  | .inr (.inr (.inl j)) => digit W (v:ℤ) j
  | .inr (.inr (.inr (i,j,k,l))) =>
      digit (e+4) (DyadicM10b.word e (coordQ (X.get i j) k)) l

def memory {d : ℕ} (W e : ℕ) (X : Exec.QArr d d) (q v : ℕ) : Mem :=
  fun j => if h : j<cap d W e then cell X q v (Enum.equiv.symm ⟨j,h⟩ : Slot d W e) else 0

theorem location {d W e : ℕ} (X : Exec.QArr d d) (q v : ℕ) (s : Slot d W e) :
    memory W e X q v (Enum.equiv s)=cell X q v s := by
  simp [memory,(Enum.equiv s).isLt]

def rootPin {d W e : ℕ} (X : Exec.QArr d d) : Slot d W e → RootPins.Pin W
  | .inl b => if b then .one else .zero
  | .inr (.inl j) => .tag j
  | .inr (.inr (.inl j)) => .reg j
  | .inr (.inr (.inr (i,j,k,l))) =>
      if digit (e+4) (DyadicM10b.word e (coordQ (X.get i j) k)) l=1 then .one else .zero

theorem root_val {d W e : ℕ} (X : Exec.QArr d d) (q r : ℕ) (s : Slot d W e) :
    RootPins.val q r (rootPin X s)=cell X q r s := by
  rcases s with b|j|l|⟨i,j,k,l⟩
  · cases b <;> rfl
  · rfl
  · rfl
  · rcases BF.zmod2_cases (digit (e+4) (DyadicM10b.word e (coordQ (X.get i j) k)) l) with h|h <;>
      simp [rootPin,cell,h,RootPins.val]

def rootPorts {d : ℕ} (W e : ℕ) (X : Exec.QArr d d) :=
  slots (d:=d) (W:=W) (e:=e) (rootPin X)

theorem root_length {d : ℕ} (W e : ℕ) (X : Exec.QArr d d) :
    (rootPorts W e X).length=cap d W e := by simp [rootPorts,slots]

theorem root_code {d : ℕ} (W e : ℕ) (X : Exec.QArr d d) (q r : ℕ) :
    RootPins.code (rootPorts W e X) q r=memory W e X q r := by
  funext j
  by_cases hj : j<cap d W e
  · simp only [RootPins.code,rootPorts,slots,List.length_ofFn,dite_eq_left hj,List.getElem_ofFn,
      memory,root_val]
  · have hx : ¬j<(rootPorts W e X).length := by rw [root_length]; exact hj
    simp only [RootPins.code,dite_eq_right hx,memory,dite_eq_right hj]

def tagNat {C : Config} (t : Tag C) : ℕ := Enum.equiv t

def state (C : Config) (es : ℕ→ℕ) (i : ℕ) (s : WiredChainOracle.State C i) :=
  memory (AssembledBit.W C) (es i) s.1 (tagNat s.2.1) s.2.2

def admissible (C : Config) (es : ℕ→ℕ) (i : ℕ) (s : WiredChainOracle.State C i) : Prop :=
  StageWidths.Fits (es i) 2 s.1.get ∧ s.2.2 < card C i

theorem root {C : Config} (es : ℕ→ℕ) (X : ArrayAt C C.J) (fits : StageWidths.Fits (es C.J) 2 X.get)
    (q : ℕ) (hq : q<(AssembledBit.Jt C+1)*8) (r : ℕ) (hr : r<AssembledBit.R C) :
    let s : WiredChainOracle.State C C.J := (X,Enum.equiv.symm ⟨q,hq⟩,r)
    admissible C es C.J s ∧ RootPins.code (rootPorts (AssembledBit.W C) (es C.J) X) q r=state C es C.J s := by
  refine ⟨⟨fits,hr⟩,?_⟩
  simpa only [state,tagNat,Equiv.apply_symm_apply] using root_code (AssembledBit.W C) (es C.J) X q r

/-- Local implementers no longer supply an encoding, a root pin list, its
length, or an all-address root correctness hypothesis. -/
def pieces {C : Config} [NeZero C.Q] {k rank : ℕ} (sch : Bilinear.Scheme k rank) (hk : 1<k)
    (b : Bank C) (es : ℕ→ℕ) (X : ArrayAt C C.J) (fits : StageWidths.Fits (es C.J) 2 X.get)
    (st : ℕ→WiredChain.Step) (t : WiredChain.Circuit)
    (terminal : WiredChain.CircuitOK (cap (dim C 0) (AssembledBit.W C) (es 0)) (AssembledBit.K C) t)
    (stages : ∀ i<C.J, WiredChain.StepOK (cap (dim C (i+1)) (AssembledBit.W C) (es (i+1)))
      (cap (dim C i) (AssembledBit.W C) (es i)) (AssembledBit.K C) (st i))
    (leaf : ∀ x, admissible C es 0 x → WiredChain.evaluate (cap (dim C 0) (AssembledBit.W C) (es 0)) t
      (state C es 0 x)=List.ofFn (WiredChainOracle.leaf b (engine b (ExactQArr.fastKernel sch hk)) x))
    (step : ∀ i<C.J, WiredChainOracle.Local b (engine b (ExactQArr.fastKernel sch hk)) i
      (fun j => cap (dim C j) (AssembledBit.W C) (es j)) (st i) (state C es) (admissible C es)) :
    PublishedBit.Pieces sch hk b X where
  n i := cap (dim C i) (AssembledBit.W C) (es i)
  st := st
  t := t
  enc := state C es
  adm := admissible C es
  ps := rootPorts (AssembledBit.W C) (es C.J) X
  len := root_length ..
  terminal := terminal
  stages := stages
  leaf := leaf
  step := step
  input := root es X fits

end LinearQuerySynthesis.RandomSubcubic.RecordRoot

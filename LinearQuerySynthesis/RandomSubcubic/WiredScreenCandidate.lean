import LinearQuerySynthesis.RandomSubcubic.WiredScreenJoin
import LinearQuerySynthesis.RandomSubcubic.WiredRowsCandidate

/-! From shared dyadic input words through **every** hardwired sparse
candidate, actual Gram products, exact strict comparison and first-passing
multiplexers. In particular neither a transformed matrix, a coarse block,
nor a success bit is supplied as an input; the full payload survives.
No requirement that two candidates have the same numbers of row layers. -/
namespace LinearQuerySynthesis.RandomSubcubic.WiredScreenCandidate
open SLC Exec OracleRecords WiredScreenBank ComplexWireChain WiredScreenJoin WiredRowsCandidate
open scoped Matrix
set_option maxHeartbeats 2000000

variable {C : Config}

structure Public (C : Config) where
  bank : Bank C
  i : ℕ
  E : ℕ
  w : ℕ
  outW : ℕ
  z : ℕ
  o : ℕ
  c : ℕ
  K : Kernel
  padded : C.drop (i+1)+C.drop (i+1) ≤ K.k^K.h
  source : ℕ → List ℕ

namespace Public
variable (S : Public C)
abbrev d := dim C (S.i+1)
abbrev s := C.drop (S.i+1)
abbrev e := C.testBits S.i
abbrev b := C.mixBits S.i
abbrev U := power C S.i
def work (u : Code C) := WiredRowsFinish.width S.w S.b (S.bank.rows S.i u).length
def layout (base : ℕ) (u : Code C) : Layout C :=
  ⟨S.bank,S.i,u,S.E,S.w,S.K.W,base,S.z,S.o,fun j => WiredScreen.resize (S.source j) (S.work u)⟩
def feed (base : ℕ) (u : Code C) : Feed S.d S.s :=
  let L := S.layout base u
  ⟨L.front,fun i j a => WiredScreen.resize (L.full i j a) S.outW, L.P⟩
def make : Builder C := fun base u =>
  piece S.K S.padded base S.z S.o S.outW S.U S.e (S.work u) S.c (S.feed base u)
def bound (u : Code C) :=
  (S.layout 0 u).cap+cost S.K S.s S.e (S.work u) S.c S.U

/-- Everything specific to the numerical input is a condition on the
original integer words and their bound. Kernel validity and all slot bounds
are public and hence uniform over every success/failure pattern. -/
theorem specification (X : ArrayAt C (S.i+1)) (front : ℕ) (src : Mem) (v : ℕ → ℤ)
    (ct : Certified S.K) (hz : S.z<front) (ho : S.o<front) (v0 : src S.z=0) (v1 : src S.o=1)
    (ht : S.e≤S.b) (hn : S.s≤2^S.c)
    (hw : ∀ u, (S.U+1)*((S.e+S.e)+((S.work u+S.work u+S.c)+S.c)) ≤ S.K.w)
    (hx : ∀ t<WiredRows.cells S.d S.d, |v t| ≤ (2^S.w:ℕ))
    (initial : ∀ i j, WordNumerics.atEntry (X,QArr.ofMat 0) i j=
      WordNumerics.atEntry (WiredRows.decoded S.E (WiredRows.read (k:=S.d) v 0)) i j)
    (hp : ∀ t<WiredRows.cells S.d S.d, Holds src (S.source t) (S.w+2) (v t) ∧ Below front (S.source t)) :
    Spec S.bank X S.b S.outW front src S.make S.bound := by
  constructor
  intro base hf mem older u
  let L := S.layout base u
  have h0 := hz.trans_le hf
  have h1 := ho.trans_le hf
  have zero := (older _ hz).trans v0
  have one := (older _ ho).trans v1
  have wsz : 1 ≤ L.W := by change 1≤WiredRowsFinish.width _ _ _; unfold WiredRowsFinish.width; omega
  have pp t (h : t<WiredRows.cells S.d S.d) : Holds mem (L.pins t) L.W (v t) ∧ Below base (L.pins t) := by
    obtain ⟨H,B⟩ := hp t h
    have hR : InRange (S.w+2) (v t) := WExp.inRange_of_abs (hx t h)
      (Nat.pow_lt_pow_right (by decide) (by omega))
    have hh := H.congr (fun j hj => (older j (B j hj)).symm)
    exact WiredScreen.resize_port mem ⟨hh,B.mono hf⟩ (by omega) hR L.W
  obtain ⟨wf,fc,bd,rx,fits,full,part⟩ := L.front_spec X mem v h0 h1 zero one ht hx initial pp
  have ep := piece_spec S.K ct S.bank X u S.padded (S.feed base u) mem wf h0 h1 zero one
    bd rx hn fits (hw u)
    ⟨L.zs v,full,fun j l a => WiredScreen.resize_port _ ⟨(part j l a).1,(part j l a).2.1⟩
      wsz (part j l a).2.2 S.outW⟩
  refine ⟨ep.1,ep.2.1.trans (Nat.add_le_add_right fc _),ep.2.2⟩

/-- A complete candidate-bank level as one bounded fan-in list, including
all rows, products, flags and fallback. At any application choose outW large
enough to represent the full matrix without overflow. -/
theorem selector (X : ArrayAt C (S.i+1)) (base : ℕ) (src : Mem) (v : ℕ → ℤ)
    (ct : Certified S.K) (hz : S.z<base) (ho : S.o<base) (v0 : src S.z=0) (v1 : src S.o=1)
    (ht : S.e≤S.b) (hn : S.s≤2^S.c)
    (hw : ∀ u, (S.U+1)*((S.e+S.e)+((S.work u+S.work u+S.c)+S.c)) ≤ S.K.w)
    (hx : ∀ t<WiredRows.cells S.d S.d, |v t| ≤ (2^S.w:ℕ))
    (initial : ∀ i j, WordNumerics.atEntry (X,QArr.ofMat 0) i j=
      WordNumerics.atEntry (WiredRows.decoded S.E (WiredRows.read (k:=S.d) v 0)) i j)
    (hp : ∀ t<WiredRows.cells S.d S.d, Holds src (S.source t) (S.w+2) (v t) ∧ Below base (S.source t))
    (us : List (Code C)) :
    let m := WiredChoice.matrixWidth S.d S.outW
    let F := WiredScreenBank.choose S.make base m us
    WF base F.gs ∧ Below (base+F.gs.length) F.pins ∧ F.pins.length=WiredChoice.width (C.K₁+C.K₂) m ∧
      F.gs.length ≤ (us.map S.bound).sum+2+3*WiredChoice.width (C.K₁+C.K₂) m*us.length ∧
      F.pins.map (SLC.run src base F.gs)=WiredChoice.result S.b S.outW (chooseList S.bank S.i X us) :=
  choose_spec src (S.specification X base src v ct hz ho v0 v1 ht hn hw hx initial hp) us

end Public
end LinearQuerySynthesis.RandomSubcubic.WiredScreenCandidate

import LinearQuerySynthesis.RandomSubcubic.ComplexFeedback

/-! Without any Boolean gates, wire the five input matrices and the two
public constant bits into all quadrants of the two expanded feedback factors.
Only coordinates and public grid bits select wires. -/
namespace LinearQuerySynthesis.RandomSubcubic.ComplexFeedbackRoute
open ComplexWire ComplexWireChain ComplexFeedback WiredProduct SLC Exec Matrix
open scoped Matrix
set_option maxHeartbeats 1500000

def part {d : ℕ} (r : Bool) (i : Fin d) : Fin (d+d) := finSumFinEquiv (if r then Sum.inr i else Sum.inl i)
def flag {d : ℕ} (i : Fin (d+d)) := ((finSumFinEquiv : (Fin d ⊕ Fin d) ≃ _).symm i).isRight
def ix {d : ℕ} (i : Fin (d+d)) := Sum.elim id id ((finSumFinEquiv : (Fin d ⊕ Fin d) ≃ _).symm i)
theorem split_index {d : ℕ} (i : Fin (d+d)) : ∃ r a, i=part r a := by
  obtain ⟨i,rfl⟩ := (finSumFinEquiv (m:=d) (n:=d)).surjective i
  cases i with | inl j => exact ⟨false,j,rfl⟩ | inr j => exact ⟨true,j,rfl⟩

theorem of_part {d : ℕ} (r : Bool) (i : Fin d) : flag (part r i)=r ∧ ix (part r i)=i := by
  cases r <;> simp only [flag,ix,part,Bool.false_eq_true,ite_false,ite_true,Equiv.symm_apply_apply]
  all_goals exact ⟨rfl,rfl⟩

def component (e : ℕ) (r c : Bool) (x : QC) : ℤ :=
  if r=c then DyadicM10b.word e x.re else if r then DyadicM10b.word e x.im else -(DyadicM10b.word e x.im)

theorem block_part {a b : ℕ} (e : ℕ) (X : Rect a b) (r c : Bool) (i : Fin a) (j : Fin b) :
    block (encode e X) (part r i) (part c j)=component e r c (X i j) := by
  cases r <;> cases c <;> simp only [block, encode,part,Matrix.submatrix_apply,Bool.false_eq_true,
    ite_false,ite_true,Equiv.symm_apply_apply,component] <;> rfl

inductive Entry (d s : ℕ)
 | A (i j : Fin d) | B (i : Fin d) (j : Fin s) | C (i : Fin s) (j : Fin d)
 | D (i j : Fin s) | Z (i j : Fin s) | const (v : Bool)

def gSite {d s : ℕ} : Idx d s → Idx d s → Entry d s
  | .inl (.inl _),.inl (.inl _) => .const false
  | .inl (.inl i),.inl (.inr j) => .B i j
  | .inl (.inl i),.inr j => .A i j
  | .inl (.inr _),.inl (.inl _) => .const false
  | .inl (.inr i),.inl (.inr j) => .D i j
  | .inl (.inr i),.inr j => .C i j
  | .inr _,.inl _ => .const false
  | .inr i,.inr j => .const (decide (i=j))

def pSite {d s : ℕ} : Idx d s → Idx d s → Entry d s
  | .inl (.inl i),.inl (.inl j) => .const (decide (i=j))
  | .inl (.inr i),.inl (.inr j) => .Z i j
  | .inr i,.inr j => .const (decide (i=j))
  | _,_ => .const false

structure Data (d s : ℕ) where
  A : Rect d d
  B : Rect d s
  C : Rect s d
  D : Rect s s
  Z : Rect s s

def value {d s} (V : Data d s) : Entry d s → QC
  | .A i j => V.A i j | .B i j => V.B i j | .C i j => V.C i j
  | .D i j => V.D i j | .Z i j => V.Z i j | .const b => if b then 1 else 0

theorem g_val {d s : ℕ} (V : Data d s) (i j : Idx d s) :
    value V (gSite i j) = G V.A V.B V.C V.D i j := by
  rcases i with (i|i)|i <;> rcases j with (j|j)|j <;> simp [gSite,value,G,UBlock, Matrix.one_apply]

theorem p_val {d s : ℕ} (V : Data d s) (i j : Idx d s) :
    value V (pSite i j) = P (d:=d) V.Z i j := by
  rcases i with (i|i)|i <;> rcases j with (j|j)|j <;> simp [pSite,value,P, Matrix.one_apply]

structure Ports (d s : ℕ) where
  A : Port (d+d) (d+d)
  B : Port (d+d) (s+s)
  C : Port (s+s) (d+d)
  D : Port (s+s) (s+s)
  Z : Port (s+s) (s+s)

structure SourceOK {d s : ℕ} (W base e v : ℕ) (x : Mem) (V : Data d s) (R : Ports d s) : Prop where
  a : StageWidths.Fits e v V.A ∧ Bounded W base R.A ∧ Reads W x R.A (block (encode e V.A))
  b : StageWidths.Fits e v V.B ∧ Bounded W base R.B ∧ Reads W x R.B (block (encode e V.B))
  c : StageWidths.Fits e v V.C ∧ Bounded W base R.C ∧ Reads W x R.C (block (encode e V.C))
  d' : StageWidths.Fits e v V.D ∧ Bounded W base R.D ∧ Reads W x R.D (block (encode e V.D))
  z : StageWidths.Fits e v V.Z ∧ Bounded W base R.Z ∧ Reads W x R.Z (block (encode e V.Z))

def wire {d s : ℕ} (R : Ports d s) (W e z o : ℕ) (r c : Bool) (t : ℕ) : Entry d s → ℕ
  | .A i j => R.A (part r i) (part c j) t
  | .B i j => R.B (part r i) (part c j) t
  | .C i j => R.C (part r i) (part c j) t
  | .D i j => R.D (part r i) (part c j) t
  | .Z i j => R.Z (part r i) (part c j) t
  | .const b => if digit W (component e r c (if b then 1 else 0)) t=0 then z else o

def route {d s : ℕ} (R : Ports d s) (W e z o : ℕ) (f : Idx d s → Idx d s → Entry d s) :
    Port (side d s+side d s) (side d s+side d s) :=
  fun i j t => wire R W e z o (flag i) (flag j) t (f ((coord d s).symm (ix i)) ((coord d s).symm (ix j)))

theorem route_spec {d s W base e v z o : ℕ} {V : Data d s} {R : Ports d s} {x : Mem}
    (src : SourceOK W base e v x V R) (hz : z<base) (ho : o<base) (v0 : x z=0) (v1 : x o=1)
    (f : Idx d s → Idx d s → Entry d s) (M : Matrix (Idx d s) (Idx d s) QC) (eq : ∀ i j, value V (f i j)=M i j) :
    let dst := route R W e z o f
    StageWidths.Fits e v (flatten M) ∧ Bounded W base dst ∧ Reads W x dst (block (encode e (flatten M))) := by
  have entryFits (E : Entry d s) : Bd (2^e) (2^v) (value V E) := by
    cases E with
    | A i j => exact src.a.1 i j
    | B i j => exact src.b.1 i j
    | C i j => exact src.c.1 i j
    | D i j => exact src.d'.1 i j
    | Z i j => exact src.z.1 i j
    | const b =>
      cases b
      · exact ⟨DenC.zero _, by simp [value,QC.toC_zero]⟩
      · exact ⟨by simp [value,DenC],by simp [value,QC.toC_one,one_le_pow₀]⟩
  have entryTop (E : Entry d s) (r c : Bool) (t : ℕ) (ht : t<W) :
      wire R W e z o r c t E < base := by
    cases E with
    | A i j => exact src.a.2.1 _ _ _ ht
    | B i j => exact src.b.2.1 _ _ _ ht
    | C i j => exact src.c.2.1 _ _ _ ht
    | D i j => exact src.d'.2.1 _ _ _ ht
    | Z i j => exact src.z.2.1 _ _ _ ht
    | const b => rw [wire]; split_ifs <;> assumption
  have entryRead (E : Entry d s) (r c : Bool) (t : ℕ) (ht : t<W) :
      x (wire R W e z o r c t E) = digit W (component e r c (value V E)) t := by
    cases E with
    | A i j => exact (src.a.2.2 (part r i) (part c j) t ht).trans (congrArg (digit W · t) (block_part ..))
    | B i j => exact (src.b.2.2 (part r i) (part c j) t ht).trans (congrArg (digit W · t) (block_part ..))
    | C i j => exact (src.c.2.2 (part r i) (part c j) t ht).trans (congrArg (digit W · t) (block_part ..))
    | D i j => exact (src.d'.2.2 (part r i) (part c j) t ht).trans (congrArg (digit W · t) (block_part ..))
    | Z i j => exact (src.z.2.2 (part r i) (part c j) t ht).trans (congrArg (digit W · t) (block_part ..))
    | const b =>
      have h : ∀ a : ZMod 2, a=0 ∨ a=1 := by decide
      change x (if _ then _ else _) = digit W (component e r c (if b then 1 else 0)) t
      rcases h (digit W (component e r c (if b then 1 else 0)) t) with H|H <;> simp [H,v0,v1]
  refine ⟨fun i j => ?_,fun i j t ht => entryTop _ _ _ _ ht,?_⟩
  · change Bd (2^e) (2^v) (M _ _)
    rw [←eq]
    exact entryFits _
  · intro i j t ht
    obtain ⟨r,i,rfl⟩ := split_index i
    obtain ⟨c,j,rfl⟩ := split_index j
    simp only [route,(of_part _ _).1,(of_part _ _).2,block_part,flatten, Matrix.submatrix_apply,←eq]
    exact entryRead _ _ _ _ ht

end LinearQuerySynthesis.RandomSubcubic.ComplexFeedbackRoute

import LinearQuerySynthesis.RandomSubcubic.RecordRootRemainder
import LinearQuerySynthesis.RandomSubcubic.RecordDispatchStage
import LinearQuerySynthesis.RandomSubcubic.RecordWordPermAddress
import LinearQuerySynthesis.RandomSubcubic.LocalRecordWords

/-!
* `spec`: from a register word `reg` holding a nonnegative `v` (`Holds x reg U v`, in range),
  the gates `gates base U D M reg` (one public division by `D`, then a remainder modulo `M`)
  put `(v / D) % M` on the `B` output pins `pins base U D M B reg`, for every `B`
  (`Holds` is modulo `2^B`, so the value is exact once `M ≤ 2^B`). Explicit gate budget `cost`.
* `Field v D x`: the component `x` of a mixed-radix register number has index `v / D % card α`.
  Closed under `.1`, `.2` and function application, so every field of a register is a `Field`.
* Instances: every field of `LocalRecordWords.Reg C i` decoded from the register number `v` of
  level `i+1` (target index, grid point and digits, degree, label, the column work `WcT` with its
  scratch parts, the row scratch `Scr` with its parts, offsets, flags), and every field of the
  terminal register `TReg` at level `0`.
* `read`, `live`: a `Field` of the register is put on live pins; `live` is the read at any level
  `j ≤ J` after arbitrary earlier gates `code` on the canonical state, using `RecordRoot.request`.
-/
namespace LinearQuerySynthesis.RandomSubcubic.FieldRead
open SLC WiredProduct ComplexWireChain OracleRecords
set_option synthInstance.maxSize 8192

/- `Refined.instEnumPiFin` (dependent functions, big-endian) is in scope through
`RecordRootRemainder` and would override `Enum.instPi` (little-endian), the enumeration the
package's registers (`OracleRecords.card`, `LocalRecordWords`, `readWord`) are built with.
It is erased here so that every statement below uses the package's enumeration. -/
attribute [-instance] Refined.instEnumPiFin

/-! ### The generic circuit -/

/-- Working exponent of one read: large enough for the register value, divisor and modulus. -/
def bits (U D M : ℕ) : ℕ := max U (max D.size M.size)

/-- Public division of the register word by `D` (all quotient bits kept). -/
def quotG (base U D M : ℕ) (reg : List ℕ) : List Gt :=
  WiredPhaseQuot.gates base (bits U D M) D reg
/-- The quotient word. -/
def quotPins (base U D M : ℕ) (reg : List ℕ) : List ℕ :=
  WiredPhaseQuot.refs base (bits U D M) D (SignedDivision.width (bits U D M)) reg
/-- The gates of one read: division by `D`, then the remainder modulo `M`. -/
def gates (base U D M : ℕ) (reg : List ℕ) : List Gt :=
  quotG base U D M reg ++
    RecordRoot.remG (base+(quotG base U D M reg).length) (bits U D M) M (quotPins base U D M reg)
/-- The `B` output pins of one read. -/
def pins (base U D M B : ℕ) (reg : List ℕ) : List ℕ :=
  WiredScreen.resize (RecordRoot.remPins (base+(quotG base U D M reg).length) (bits U D M) M
    (quotPins base U D M reg)) B
/-- Gate budget of one read. -/
def cost (U D M : ℕ) : ℕ :=
  2*SignedDivision.width (bits U D M)+6+174*(SignedDivision.width (bits U D M))^2

theorem bits_eq {U D M : ℕ} (hD : D<2^U) (hM : M<2^U) : bits U D M=U := by
  unfold bits
  have a := Nat.size_le.mpr hD
  have b := Nat.size_le.mpr hM
  omega

theorem cost_eq {U D M : ℕ} (hD : D<2^U) (hM : M<2^U) :
    cost U D M=2*SignedDivision.width U+6+174*(SignedDivision.width U)^2 := by
  rw [cost,bits_eq hD hM]

/-- **Generic live field read.** From a register word holding `v`, the read puts `(v / D) % M`
on its output pins, with explicit layout and gate budget. -/
theorem spec {U base v : ℕ} (D M B : ℕ) (mem : ℕ → ZMod 2) (reg : List ℕ) (hU : 0<U)
    (hs : InRange U (v:ℤ)) (H : Holds mem reg U (v:ℤ)) (hb : Below base reg)
    (hD : 0<D) (hM : 0<M) :
    let gs := gates base U D M reg
    let ps := pins base U D M B reg
    WF base gs ∧ gs.length≤cost U D M ∧ Below (base+gs.length) ps ∧
      Holds (run mem base gs) ps B ((v/D%M : ℕ):ℤ) := by
  intro gs ps
  let d := bits U D M
  let W := SignedDivision.width d
  have hUd : U≤d := le_max_left _ _
  have hDd : D.size≤d := (le_max_left _ _).trans (le_max_right _ _)
  have hMd : M.size≤d := (le_max_right _ _).trans (le_max_right _ _)
  have hd : 0<d := hU.trans_le hUd
  have p2 (k : ℕ) (hk : k.size≤d) : k≤2^d :=
    (Nat.lt_size_self k).le.trans (Nat.pow_le_pow_right (by decide) hk)
  have vlt : v<2^(U-1) := by exact_mod_cast hs.2
  have vsmall : v≤2^d := vlt.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have qsmall : v/D≤2^d := (Nat.div_le_self _ _).trans vsmall
  have dW : d≤W-1 := by change d≤SignedDivision.width d-1; unfold SignedDivision.width; omega
  have qlt : v/D<2^W :=
    qsmall.trans_lt (Nat.pow_lt_pow_right (by decide) (by change d<SignedDivision.width d; unfold SignedDivision.width; omega))
  obtain ⟨qW,qL,atQ,qB⟩ := WiredPhaseQuot.spec (B:=W) (m:=D) mem reg hU vsmall hs H hb hd hD
    (p2 D hDd) le_rfl
  rw [Nat.mod_eq_of_lt qlt] at atQ
  change WF base (quotG base U D M reg) at qW
  change (quotG base U D M reg).length≤W+(2+42*W^2)+1 at qL
  change Holds (run mem base (quotG base U D M reg)) (quotPins base U D M reg) W ((v/D:ℕ):ℤ) at atQ
  change Below (base+(quotG base U D M reg).length) (quotPins base U D M reg) at qB
  obtain ⟨rW,rL,rV,rB⟩ := RecordRoot.remainder (run mem base (quotG base U D M reg))
    (quotPins base U D M reg) hd hM (p2 M hMd) qsmall atQ qB
  have xr : InRange W ((v/D%M : ℕ):ℤ) := by
    have a : v/D%M<2^(W-1) :=
      (Nat.mod_lt _ hM).trans_le ((p2 M hMd).trans (Nat.pow_le_pow_right (by decide) dW))
    refine ⟨(neg_nonpos.mpr (by positivity)).trans (Int.natCast_nonneg _),?_⟩
    exact_mod_cast a
  obtain ⟨pH,pB⟩ := WiredScreen.resize_port _ ⟨rV,rB⟩
    (by unfold SignedDivision.width; omega) xr B
  have len : gs.length=(quotG base U D M reg).length+
      (RecordRoot.remG (base+(quotG base U D M reg).length) d M (quotPins base U D M reg)).length :=
    List.length_append
  refine ⟨WF_append qW rW,?_,?_,?_⟩
  · rw [len]
    change _≤2*W+6+174*W^2
    change _≤W+3+132*W^2 at rL
    omega
  · rw [len,←Nat.add_assoc];exact pB
  · change Holds (run mem base (quotG base U D M reg++_)) _ B _
    rw [run_append];exact pH

/-! ### Fields of a mixed-radix register number -/

/-- The component `x` of a register number `v`: its index is `v / D % card α`. -/
def Field {α : Type*} [Enum α] (v D : ℕ) (x : α) : Prop :=
  (Enum.equiv x : ℕ)=v/D%Enum.card α

namespace Field
/- Instances are implicit (fixed by unification), so the lemmas apply to a `Field` whatever
instances are in scope at the use site. -/
variable {α β : Type*} {ia : Enum α} {ib : Enum β} {v D : ℕ}

theorem of_eq {x : α} (h : (Enum.equiv x : ℕ)=v/D) : Field v D x := by
  unfold Field;rw [←h,Nat.mod_eq_of_lt (Enum.equiv x).isLt]

/-- The decoded register itself. -/
theorem root (h : v/D<Enum.card α) : Field v D (Enum.equiv.symm ⟨v/D,h⟩ : α) :=
  of_eq (by simp)

theorem fst {x : α × β} (h : Field v D x) : Field v (D*Enum.card β) x.1 := by
  have e := (Enum.equiv_prod_of h).1
  unfold Field
  rw [e,Enum.card_prod,Nat.mul_comm (Enum.card α),Nat.mod_mul_right_div_self,Nat.div_div_eq_div_mul]

theorem snd {x : α × β} (h : Field v D x) : Field v D x.2 := by
  have e := (Enum.equiv_prod_of h).2
  unfold Field
  rw [e,Enum.card_prod,Nat.mod_mod_of_dvd _ (Dvd.intro_left _ rfl)]

theorem app {n : ℕ} {w : Fin n → α} (h : Field v D w) (l : Fin n) :
    Field v (D*Enum.card α^(l:ℕ)) (w l) := by
  have key : ((Enum.equiv (w l) : Fin (Enum.card α)) : ℕ)=
      ((finFunctionFinEquiv (fun j => Enum.equiv (w j)) : Fin (Enum.card α^n)) : ℕ)/
        Enum.card α^(l:ℕ)%Enum.card α := by
    rw [←finFunctionFinEquiv_symm_apply_val,Equiv.symm_apply_apply]
  have h' : ((finFunctionFinEquiv (fun j => Enum.equiv (w j)) : Fin (Enum.card α^n)) : ℕ)=
      v/D%Enum.card α^n := h
  unfold Field
  rw [key,h']
  have hl : (l:ℕ)<n := l.isLt
  rw [show Enum.card α^n=Enum.card α^(l:ℕ)*Enum.card α^(n-l) by rw [←pow_add];congr 1;omega,
    Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd _ (dvd_pow_self _ (by omega)),Nat.div_div_eq_div_mul]

/-- Value form for `Fin n`. -/
theorem val {n : ℕ} {x : Fin n} (h : Field v D x) : x.val=v/D%n := h

/-- Value form for `ZMod M`. -/
theorem zval {M : ℕ} [NeZero M] {x : ZMod M} (h : Field v D x) : x.val=v/D%M :=
  (Enum.equiv_zmod_val M x).symm.trans h

/-- Value form for a binary word. -/
theorem bitsVal {K : ℕ} {w : Fin K → ZMod 2} (h : Field v D w) : bitsNat w=v/D%2^K := h

/-- Value form for a flag. -/
theorem flag {b : Bool} (h : Field v D b) : b.toNat=v/D%2 := by
  cases b <;> exact h

/-- Grid digits: the leading digit and digit `l` of a grid point. -/
theorem grid0 {M L : ℕ} [NeZero M] {g : Grid M L} (h : Field v D g) :
    Field v (D*M^L) g.1 := h.fst

theorem gridDigit {M L : ℕ} [NeZero M] {g : Grid M L} (h : Field v D g) (l : Fin L) :
    Field v (D*M^(l:ℕ)) (g.2 l) := h.snd.app l

/-! Parts of an interval-preparation scratch `Scr K₁ K₂ Q`: label word, record word,
padding word, offset. -/
section Scr
variable {K₁ K₂ Q : ℕ} {s : Scr K₁ K₂ Q}

theorem scrOffset (h : Field v D s) : Field v D s.2 := h.snd
theorem scrPad (h : Field v D s) : Field v (D*Q) s.1.2.2 := h.fst.snd.snd
theorem scrRecord (h : Field v D s) : Field v (D*Q*2^K₁) s.1.2.1 := h.fst.snd.fst
theorem scrLabel (h : Field v D s) : Field v (D*Q*(2^K₂*2^K₁)) s.1.1 := h.fst.fst
end Scr
end Field

/-! ### The circuit applied to a field -/

/-- **Read a field.** A `Field` of the number held by `reg` is put on `B` live output pins. -/
theorem read {α : Type*} {ia : Enum α} {U base v D : ℕ} {f : α} (hf : Field v D f) (B : ℕ)
    (mem : ℕ → ZMod 2) (reg : List ℕ) (hU : 0<U) (hs : InRange U (v:ℤ))
    (H : Holds mem reg U (v:ℤ)) (hb : Below base reg) (hD : 0<D) :
    let gs := gates base U D (Enum.card α) reg
    let ps := pins base U D (Enum.card α) B reg
    WF base gs ∧ gs.length≤cost U D (Enum.card α) ∧ Below (base+gs.length) ps ∧
      Holds (run mem base gs) ps B ((Enum.equiv f : ℕ):ℤ) := by
  have hM : 0<Enum.card α := (Nat.zero_le _).trans_lt (Enum.equiv f).isLt
  obtain ⟨a,b,c,e⟩ := spec D (Enum.card α) B mem reg hU hs H hb hD hM
  refine ⟨a,b,c,?_⟩
  rw [hf];exact e

/-- **Live field read on the canonical state.** At any level `j ≤ J`, after arbitrary earlier
gates `code`, a `Field` of the state's register number is put on `B` live pins. -/
theorem live {α : Type*} {ia : Enum α} {C : Config} [NeZero C.Q] (es : ℕ→ℕ) (j : ℕ) (hj : j≤C.J)
    (x : WiredChainOracle.State C j) (hx : RecordRoot.admissible C es j x) (code : List Gt)
    {D : ℕ} {f : α} (hf : Field x.2.2 D f) (hD : 0<D) (B : ℕ) :
    let n := RecordDispatchStage.width C es j
    let base := n+code.length
    let reg := RecordRoot.word (@RecordRoot.reg (dim C j) (AssembledBit.W C) (es j))
    let gs := gates base (AssembledBit.W C) D (Enum.card α) reg
    let ps := pins base (AssembledBit.W C) D (Enum.card α) B reg
    WF base gs ∧ gs.length≤cost (AssembledBit.W C) D (Enum.card α) ∧ Below (base+gs.length) ps ∧
      Holds (run (RecordRoot.state C es j x) n (code++gs)) ps B ((Enum.equiv f : ℕ):ℤ) := by
  intro n base reg gs ps
  obtain ⟨_,_,_,_,_,rv,rb,rr,_⟩ := RecordRoot.request C es j hj x hx
  have wpos : 0<AssembledBit.W C := by unfold AssembledBit.W SignedDivision.width; omega
  have rb' : Below base reg := rb.mono (Nat.le_add_right _ _)
  obtain ⟨a,b,c,e⟩ := read hf B (run (RecordRoot.state C es j x) n code) reg wpos rr
    (rv.run rb code) rb' hD
  refine ⟨a,b,c,?_⟩
  rw [run_append];exact e

/-- `live` at a read start `base` given by an equation (for example `base` written as
`H.base+H.front.length+…`): prove the equation from `H.base = width …` (`rfl`) rather than
unifying the two sums directly, which makes Lean evaluate `List.length`. -/
theorem liveAt {α : Type*} {ia : Enum α} {C : Config} [NeZero C.Q] (es : ℕ→ℕ) (j : ℕ) (hj : j≤C.J)
    (x : WiredChainOracle.State C j) (hx : RecordRoot.admissible C es j x) (code : List Gt)
    {D : ℕ} {f : α} (hf : Field x.2.2 D f) (hD : 0<D) (B base : ℕ)
    (hbase : base=RecordDispatchStage.width C es j+code.length) :
    let reg := RecordRoot.word (@RecordRoot.reg (dim C j) (AssembledBit.W C) (es j))
    let gs := gates base (AssembledBit.W C) D (Enum.card α) reg
    let ps := pins base (AssembledBit.W C) D (Enum.card α) B reg
    WF base gs ∧ gs.length≤cost (AssembledBit.W C) D (Enum.card α) ∧ Below (base+gs.length) ps ∧
      Holds (run (RecordRoot.state C es j x) (RecordDispatchStage.width C es j) (code++gs)) ps B
        ((Enum.equiv f : ℕ):ℤ) := by
  subst hbase
  exact live es j hj x hx code hf hD B

/-! ### Instances: the record register of level `i+1` (`LocalRecordWords.Reg C i`) -/

/-! Divisors of the fields of `LocalRecordWords.Reg C i` in the register number of level `i+1`. -/
namespace Div
variable (C : Config) (i : ℕ)
/-- Target index `z.1` (equal to `RecordWordPermAddress.divr`). -/
def target := card C i*Enum.card (RecordWordPermAddress.Rest C i)
/-- Column work `z.2.1.2`. -/
def wct := card C i*Enum.card (Scr C.K₁ C.K₂ C.Q × Bool)
/-- Label `z.2.1.1.2.2` (and the pair `z.2.1.1`). -/
def label := wct C i*Enum.card (WcT C.K₁ C.K₂ C.Q)
/-- Degree `z.2.1.1.2.1`. -/
def degree := label C i*dim C i
/-- Grid point `z.2.1.1.1` (equal to `WiredPhaseAddressIndex.divisor`). -/
def grid := label C i*Enum.card (Fin (C.L+1) × Fin (dim C i))
/-- Row scratch `z.2.2.1`. -/
def scr := card C i*2
end Div

theorem target_eq (C : Config) (i : ℕ) : Div.target C i=RecordWordPermAddress.divr C i := rfl

theorem grid_eq (C : Config) (i : ℕ) : Div.grid C i=WiredPhaseAddressIndex.divisor C i := by
  simp only [Div.grid,Div.label,Div.wct,WiredPhaseAddressIndex.divisor,WiredPhaseAddressIndex.low,
    Nat.mul_assoc]

/-- A nonempty enumerated type has positive cardinality. -/
theorem card_pos_of {α : Type*} [Enum α] (x : α) : 0<Enum.card α  := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.Exec.CEnum.card_pos_of, *]

section Pos
variable (C : Config) [NeZero C.Q] (i : ℕ)

theorem Div.scr_pos : 0<Div.scr C i := Nat.mul_pos (AssembledBit.card_pos C i) (by decide)

theorem Div.wct_pos : 0<Div.wct C i :=
  Nat.mul_pos (AssembledBit.card_pos C i)
    (card_pos_of ((((0,(0,0)),⟨0,NeZero.pos C.Q⟩),false) : Scr C.K₁ C.K₂ C.Q × Bool))

theorem Div.label_pos : 0<Div.label C i :=
  Nat.mul_pos (Div.wct_pos C i)
    (card_pos_of ((false,((0,(0,0)),⟨0,NeZero.pos C.Q⟩)) : WcT C.K₁ C.K₂ C.Q))

theorem Div.degree_pos : 0<Div.degree C i :=
  Nat.mul_pos (Div.label_pos C i) (dimR_pos C.drop C.positive i)

theorem Div.grid_pos : 0<Div.grid C i :=
  Nat.mul_pos (Div.label_pos C i)
    (card_pos_of ((0,⟨0,dimR_pos C.drop C.positive i⟩) : Fin (C.L+1) × Fin (dim C i)))

theorem Div.target_pos : 0<Div.target C i :=
  Nat.mul_pos (AssembledBit.card_pos C i)
    (card_pos_of ((((0,(0,⟨0,dimR_pos C.drop C.positive i⟩)),(false,((0,(0,0)),⟨0,NeZero.pos C.Q⟩))),
      (((0,(0,0)),⟨0,NeZero.pos C.Q⟩),false)) : RecordWordPermAddress.Rest C i))
end Pos

/-- The register number of an admissible state of level `i+1` decodes to a record register. -/
theorem regLt {C : Config} [NeZero C.Q] {es : ℕ→ℕ} {i : ℕ} {x : WiredChainOracle.State C (i+1)}
    (hx : RecordRoot.admissible C es (i+1) x) :
    x.2.2/card C i<Enum.card (LocalRecordWords.Reg C i) :=
  (Nat.div_lt_iff_lt_mul (AssembledBit.card_pos C i)).mpr hx.2

namespace Reg
variable {C : Config} {i v : ℕ} (h : v/card C i<Enum.card (LocalRecordWords.Reg C i))
include h

theorem root : Field v (card C i) (Enum.equiv.symm ⟨v/card C i,h⟩ : LocalRecordWords.Reg C i) :=
  Field.root h
/-- Target index. -/
theorem target : Field v (Div.target C i)
    (Enum.equiv.symm ⟨v/card C i,h⟩ : LocalRecordWords.Reg C i).1 := (root h).fst
/-- Record flag `z.2.2.2`. -/
theorem flag : Field v (card C i)
    (Enum.equiv.symm ⟨v/card C i,h⟩ : LocalRecordWords.Reg C i).2.2.2 := (root h).snd.snd.snd
/-- Row scratch `z.2.2.1`. -/
theorem scr : Field v (Div.scr C i)
    (Enum.equiv.symm ⟨v/card C i,h⟩ : LocalRecordWords.Reg C i).2.2.1 := (root h).snd.snd.fst
/-- Column work `z.2.1.2`. -/
theorem wct : Field v (Div.wct C i)
    (Enum.equiv.symm ⟨v/card C i,h⟩ : LocalRecordWords.Reg C i).2.1.2 := (root h).snd.fst.snd
/-- Column-work flag `z.2.1.2.1`. -/
theorem wctFlag : Field v (Div.wct C i*Enum.card (Scr C.K₁ C.K₂ C.Q))
    (Enum.equiv.symm ⟨v/card C i,h⟩ : LocalRecordWords.Reg C i).2.1.2.1 := (wct h).fst
/-- Column-work scratch `z.2.1.2.2`. -/
theorem wctScr : Field v (Div.wct C i)
    (Enum.equiv.symm ⟨v/card C i,h⟩ : LocalRecordWords.Reg C i).2.1.2.2 := (wct h).snd
/-- Grid point, degree and label `z.2.1.1`. -/
theorem point : Field v (Div.label C i)
    (Enum.equiv.symm ⟨v/card C i,h⟩ : LocalRecordWords.Reg C i).2.1.1 := (root h).snd.fst.fst
/-- Grid point `z.2.1.1.1`. -/
theorem grid : Field v (Div.grid C i)
    (Enum.equiv.symm ⟨v/card C i,h⟩ : LocalRecordWords.Reg C i).2.1.1.1 := (point h).fst
/-- Degree `z.2.1.1.2.1`. -/
theorem degree : Field v (Div.degree C i)
    (Enum.equiv.symm ⟨v/card C i,h⟩ : LocalRecordWords.Reg C i).2.1.1.2.1 := (point h).snd.fst
/-- Label `z.2.1.1.2.2`. -/
theorem label : Field v (Div.label C i)
    (Enum.equiv.symm ⟨v/card C i,h⟩ : LocalRecordWords.Reg C i).2.1.1.2.2 := (point h).snd.snd
/-- Leading grid digit. -/
theorem digit0 : Field v (Div.grid C i*(2^C.K)^C.L)
    (Enum.equiv.symm ⟨v/card C i,h⟩ : LocalRecordWords.Reg C i).2.1.1.1.1 := (grid h).grid0
/-- Grid digit `l`. -/
theorem digit (l : Fin C.L) : Field v (Div.grid C i*(2^C.K)^(l:ℕ))
    ((Enum.equiv.symm ⟨v/card C i,h⟩ : LocalRecordWords.Reg C i).2.1.1.1.2 l) :=
  (grid h).gridDigit l
end Reg

/-! ### Instances: the terminal register of level `0` (`TReg`) -/

/-- The register number of an admissible state of level `0` decodes to a terminal register. -/
theorem tregLt {C : Config} [NeZero C.Q] {es : ℕ→ℕ} {x : WiredChainOracle.State C 0}
    (hx : RecordRoot.admissible C es 0 x) : x.2.2<Enum.card (TReg C.d₀ C.L C.K₁ C.K₂ C.Q) := hx.2

theorem scr_card_pos {K₁ K₂ Q : ℕ} (hQ : 0<Q) : 0<Enum.card (Scr K₁ K₂ Q) :=
  card_pos_of (((0,(0,0)),⟨0,hQ⟩) : Scr K₁ K₂ Q)

theorem tw_card_pos {d K₁ K₂ Q : ℕ} (hd : 0<d) (hQ : 0<Q) : 0<Enum.card (TW d K₁ K₂ Q) :=
  card_pos_of ((((⟨0,hd⟩,false),false),((0,(0,0)),⟨0,hQ⟩)) : TW d K₁ K₂ Q)

namespace TRegF
variable {d L K₁ K₂ Q v : ℕ} (h : v<Enum.card (TReg d L K₁ K₂ Q))
include h

theorem root : Field v 1 (Enum.equiv.symm ⟨v,h⟩ : TReg d L K₁ K₂ Q) :=
  Field.of_eq (by simp)
/-- Column index `y.1`. -/
theorem column : Field v (Enum.card (TW d K₁ K₂ Q)) (Enum.equiv.symm ⟨v,h⟩ : TReg d L K₁ K₂ Q).1 := by
  have r := (root h).fst;rwa [Nat.one_mul] at r
/-- Terminal scratch `y.2.2`. -/
theorem scr : Field v 1 (Enum.equiv.symm ⟨v,h⟩ : TReg d L K₁ K₂ Q).2.2 := (root h).snd.snd
/-- Attenuation flag `y.2.1.2`. -/
theorem att : Field v (Enum.card (Scr K₁ K₂ Q)) (Enum.equiv.symm ⟨v,h⟩ : TReg d L K₁ K₂ Q).2.1.2 := by
  have r := (root h).snd.fst.snd;rwa [Nat.one_mul] at r
/-- Failure flag `y.2.1.1.2`. -/
theorem fail : Field v (Enum.card (Scr K₁ K₂ Q)*2) (Enum.equiv.symm ⟨v,h⟩ : TReg d L K₁ K₂ Q).2.1.1.2 := by
  have r := (root h).snd.fst.fst.snd;rwa [Nat.one_mul] at r
/-- Output index `y.2.1.1.1`. -/
theorem out : Field v (Enum.card (Scr K₁ K₂ Q)*2*2) (Enum.equiv.symm ⟨v,h⟩ : TReg d L K₁ K₂ Q).2.1.1.1 := by
  have r := (root h).snd.fst.fst.fst;rwa [Nat.one_mul] at r
end TRegF

/- The read's gate and pin lists are fully determined by their numeric arguments; at the
scheduled configuration a definitional check that unfolds them makes Lean evaluate
`final C₀ n p` and time out. They are irreducible from here on; use `spec`/`read`/`live`
(or `unfold`). -/
attribute [irreducible] quotG quotPins gates pins

end LinearQuerySynthesis.RandomSubcubic.FieldRead

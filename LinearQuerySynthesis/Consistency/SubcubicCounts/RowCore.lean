import LinearQuerySynthesis.RandomSubcubic.RecordWordRowJoined
import LinearQuerySynthesis.RandomSubcubic.LocalRecordWords
import LinearQuerySynthesis.RandomSubcubic.WiredPhaseAddressIndex

/-!
* `par`, `lay`: the row parameters (`K₁, K₂, Q, B, k, s, L, P, K` of `C`; the radices of the
  numbered register `Reg C i`; word width `W` and the internal widths `A, Aq, tD` chosen from the
  public sizes) and `widths`: `Layout.Widths` holds whenever the five public facts `Pub` hold;
* `decode`: the four decoding equations of `joined` (degree, retained index, offset, label) and
  the grid digits, for the register `z: Reg C i` with number `N`, read from
  `q = N mod low C i`, `N / (low M^L) mod M` and `N / (low M^l) mod M`;
* `linked`: the relocated circuit puts both row words `rowWord₁C`, `rowWord₂C` of `z` on live
  output pins, given pins holding the `L+2` input words.
-/
namespace LinearQuerySynthesis.RandomSubcubic.RecordRowKinds
open SLC Exec OracleRecords WiredProduct RwC
set_option synthInstance.maxSize 8192

/-! ### Parameters -/

section Params
variable (C : Config) (i qQ : ℕ)

/-- `X = k + s + L`, the number of row labels. -/
abbrev X : ℕ := dim C i+C.drop (i+1)+C.L

/-- Every quantity `joined` bounds by `2^Aq`. -/
def bigQ : ℕ := WiredPhaseAddressIndex.low C i+2^C.K+
  (2^qQ*(X C i+1)+X C i+C.L+C.drop (i+1))+2^C.Bbits*((2^qQ+1)*(2^qQ+1))
/-- Register-field exponent of the row circuit. -/
def Aq : ℕ := (bigQ C i qQ).size
/-- Exponent of the frequency decoder's reductions. -/
def A : ℕ := ((C.L+2)*2^C.K+(2*C.L+2)*C.prime*C.prime).size
/-- Word width of the row circuit: larger than each width condition of `Layout.Widths`. -/
def W : ℕ := 2+(2*A C+Nat.clog 2 C.prime+4)+25*(A C+Nat.clog 2 C.prime)+(Aq C i qQ+4)+
  (3*GtC.Ks qQ 1+(GtC.pF 1+3)*(1+1)+8)+(2*Aq C i qQ)*(11*C.L+26)+C.K₁+C.K₂

/-- Row parameters of level `i`. The radices are those of the numbered register `Reg C i`. -/
def par : RPar where
  W := W C i qQ
  k := dim C i
  s := C.drop (i+1)
  L := C.L
  qQ := qQ
  B := 2^C.Bbits
  K₁ := C.K₁
  K₂ := C.K₂
  Kh := 0
  bF := 1
  cWB := Enum.card (Scr C.K₁ C.K₂ C.Q × Bool)
  cWc := Enum.card (WcT C.K₁ C.K₂ C.Q)
  cMA := (C.L+1)*dim C i
  tD := 2*Aq C i qQ

/-- The joined row layout of level `i`. -/
def lay : RecordWordRowJoined.Layout := ⟨par C i qQ,C.prime,C.K,A C⟩
end Params

/-- The public facts of level `i` used by the row circuit; all follow from
`RecursiveError.StageBud` and `RecordPrecision.Values` (see `RecordRowKinds.pub_final`). -/
structure Pub (C : Config) (i qQ : ℕ) : Prop where
  q : C.Q=2^qQ
  p2 : 2≤C.prime
  pK : C.prime≤2^C.K
  sP : C.drop (i+1)≤C.prime
  LK : C.L<2^C.K

section Widths
variable {C : Config} {i qQ : ℕ}

theorem lt_size (x : ℕ) : x<2^x.size := Nat.lt_size_self x

theorem low_eq : WiredPhaseAddressIndex.low C i=Enum.card (Scr C.K₁ C.K₂ C.Q × Bool)*
    Enum.card (WcT C.K₁ C.K₂ C.Q)*((C.L+1)*dim C i) := rfl

theorem card_pos' {α : Type} [Enum α] (x : α) : 0<Enum.card α := (Nat.zero_le _).trans_lt (Enum.equiv x).isLt

theorem cards_pos [NeZero C.Q] : 0<Enum.card (Scr C.K₁ C.K₂ C.Q × Bool) ∧
    0<Enum.card (WcT C.K₁ C.K₂ C.Q) ∧ 0<(C.L+1)*dim C i := by
  have hq := NeZero.pos C.Q
  let sc : Scr C.K₁ C.K₂ C.Q := ((0,(0,0)),⟨0,hq⟩)
  exact ⟨card_pos' (sc,false),card_pos' (false,sc),Nat.mul_pos (by omega) (dimR_pos C.drop C.positive i)⟩

theorem q_le [NeZero C.Q] : WiredPhaseAddressIndex.low C i<2^Aq C i qQ := by
  have h := lt_size (bigQ C i qQ)
  have := Nat.two_pow_pos C.K
  have e : bigQ C i qQ=WiredPhaseAddressIndex.low C i+2^C.K+
    (2^qQ*(X C i+1)+X C i+C.L+C.drop (i+1))+2^C.Bbits*((2^qQ+1)*(2^qQ+1)) := rfl
  unfold Aq; omega

theorem K_le : 2^C.K<2^Aq C i qQ := by
  have h := lt_size (bigQ C i qQ)
  have e : bigQ C i qQ=WiredPhaseAddressIndex.low C i+2^C.K+
    (2^qQ*(X C i+1)+X C i+C.L+C.drop (i+1))+2^C.Bbits*((2^qQ+1)*(2^qQ+1)) := rfl
  unfold Aq; omega

theorem Aq_pos : 1≤Aq C i qQ := by
  have h : 0<bigQ C i qQ := by
    have := Nat.two_pow_pos C.K
    unfold bigQ; omega
  exact Nat.size_pos.mpr h

theorem Aq_le : Aq C i qQ+4<W C i qQ-1 := by unfold W; omega

theorem widths [NeZero C.Q] (H : Pub C i qQ) : (lay C i qQ).Widths (Aq C i qQ) := by
  have h := lt_size (bigQ C i qQ)
  have := Nat.two_pow_pos C.K
  have e : bigQ C i qQ=WiredPhaseAddressIndex.low C i+2^C.K+
    (2^qQ*(X C i+1)+X C i+C.L+C.drop (i+1))+2^C.Bbits*((2^qQ+1)*(2^qQ+1)) := rfl
  have hA := lt_size ((C.L+2)*2^C.K+(2*C.L+2)*C.prime*C.prime)
  obtain ⟨p1,p2,p3⟩ := cards_pos (C:=C) (i:=i)
  have lw := low_eq (C:=C) (i:=i)
  have le1 : Enum.card (Scr C.K₁ C.K₂ C.Q × Bool)≤WiredPhaseAddressIndex.low C i := by
    rw [lw,Nat.mul_assoc]; exact Nat.le_mul_of_pos_right _ (Nat.mul_pos p2 p3)
  have le2 : Enum.card (WcT C.K₁ C.K₂ C.Q)≤WiredPhaseAddressIndex.low C i := by
    rw [lw,Nat.mul_comm (Enum.card (Scr C.K₁ C.K₂ C.Q × Bool)),Nat.mul_assoc]
    exact Nat.le_mul_of_pos_right _ (Nat.mul_pos p1 p3)
  have le3 : (C.L+1)*dim C i≤WiredPhaseAddressIndex.low C i := by
    rw [lw]; exact Nat.le_mul_of_pos_left _ (Nat.mul_pos p1 p2)
  have ql := q_le (C:=C) (i:=i) (qQ:=qQ)
  have a1 := Aq_pos (C:=C) (i:=i) (qQ:=qQ)
  exact {
    hp := H.p2
    hpm := H.pK
    hm := (Nat.le_add_right _ _).trans hA.le
    ha := (Nat.le_add_left _ _).trans hA.le
    hw := by change 2*A C+Nat.clog 2 C.prime+4<W C i qQ-1; unfold W; omega
    hs := H.sP
    hw' := by change 25*(A C+Nat.clog 2 C.prime)<W C i qQ-1; unfold W; omega
    hL := H.LK
    hmcap := (K_le (C:=C) (i:=i) (qQ:=qQ)).le
    cWB := ⟨p1,by change Enum.card (Scr C.K₁ C.K₂ C.Q × Bool)≤2^Aq C i qQ; omega⟩
    cWc := ⟨p2,by change Enum.card (WcT C.K₁ C.K₂ C.Q)≤2^Aq C i qQ; omega⟩
    cMA := ⟨p3,by change (C.L+1)*dim C i≤2^Aq C i qQ; omega⟩
    rad := rfl
    k := dimR_pos C.drop C.positive i
    size := by
      change 2^qQ*(X C i+1)+X C i+C.L+C.drop (i+1)≤2^Aq C i qQ
      unfold Aq; omega
    tD := by change 2^Aq C i qQ*2^Aq C i qQ≤2^(2*Aq C i qQ); rw [two_mul,pow_add]
    width := Aq_le
    bF := le_rfl
    workspace := by
      change 3*GtC.Ks qQ 1+(GtC.pF 1+3)*(1+1)+8<W C i qQ-1; unfold W; omega
    ht := by change Aq C i qQ+1≤2*Aq C i qQ; omega
    wh := by change (2*Aq C i qQ)*(11*C.L+26)<W C i qQ-1; unfold W; omega
    hB := by
      change 2^C.Bbits*((2^qQ+1)*(2^qQ+1))≤2^Aq C i qQ
      unfold Aq; omega
    hk₁ := by change C.K₁≤W C i qQ; unfold W; omega
    hk₂ := by change C.K₂≤W C i qQ; unfold W; omega }
end Widths

/-! ### Decoding the numbered register -/

theorem mod_div_mod (x P D M : ℕ) (h : D*M ∣ P) : x%P/D%M=x/D%M := by
  obtain ⟨c,rfl⟩ := h
  rw [Nat.mul_assoc,Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd _ (Dvd.intro c rfl)]

/-- The `L+2` input words of the row circuit for register number `N`:
`N mod low`, the leading grid digit and the `L` grid digits. -/
def inVal (C : Config) (i N : ℕ) (j : ℕ) : ℤ :=
  if j=0 then ((N%WiredPhaseAddressIndex.low C i : ℕ) : ℤ)
  else if j=1 then ((N/(WiredPhaseAddressIndex.low C i*(2^C.K)^C.L)%2^C.K : ℕ) : ℤ)
  else ((N/(WiredPhaseAddressIndex.low C i*(2^C.K)^(j-2))%2^C.K : ℕ) : ℤ)

/-- Divisor and modulus of input word `j` (a field read of the register number). -/
def inDiv (C : Config) (i j : ℕ) : ℕ :=
  if j=0 then 1 else if j=1 then WiredPhaseAddressIndex.low C i*(2^C.K)^C.L
  else WiredPhaseAddressIndex.low C i*(2^C.K)^(j-2)
def inMod (C : Config) (i j : ℕ) : ℕ := if j=0 then WiredPhaseAddressIndex.low C i else 2^C.K

theorem inVal_eq (C : Config) (i N j : ℕ) : inVal C i N j=((N/inDiv C i j%inMod C i j : ℕ) : ℤ) := by
  unfold inVal inDiv inMod
  split_ifs <;> simp

theorem decode {C : Config} [NeZero C.Q] {i qQ : ℕ} (H : Pub C i qQ) (z : LocalRecordWords.Reg C i)
    (N : ℕ) (e : (Enum.equiv z : ℕ)=N) :
    let R := par C i qQ
    let q := N%WiredPhaseAddressIndex.low C i
    z.2.1.1.2.1.val=R.mN q ∧ z.2.1.1.2.2.val=R.aN q ∧ z.2.2.1.2.val=R.offN q ∧
      bitsNat z.2.2.1.1.1=R.NN q ∧
      z.2.1.1.1.1.val=N/(WiredPhaseAddressIndex.low C i*(2^C.K)^C.L)%2^C.K ∧
      ∀ l : Fin C.L, (z.2.1.1.1.2 l).val=N/(WiredPhaseAddressIndex.low C i*(2^C.K)^(l:ℕ))%2^C.K := by
  intro R q
  let cWB := Enum.card (Scr C.K₁ C.K₂ C.Q × Bool)
  let cWc := Enum.card (WcT C.K₁ C.K₂ C.Q)
  let cMA := (C.L+1)*dim C i
  let cG := Enum.card (Grid (2^C.K) C.L)
  have lw : WiredPhaseAddressIndex.low C i=cWB*cWc*cMA := rfl
  have hR : Enum.card (((Grid (2^C.K) C.L × (Fin (C.L+1) × Fin (dim C i))) × WcT C.K₁ C.K₂ C.Q) ×
      (Scr C.K₁ C.K₂ C.Q × Bool))=WiredPhaseAddressIndex.low C i*cG := by
    simp only [WiredPhaseAddressIndex.low,cG,Enum.card_prod]; ring
  have hG : cG=2^C.K*(2^C.K)^C.L := rfl
  obtain ⟨_,e1⟩ := Enum.equiv_prod_of e
  replace e1 : (Enum.equiv z.2 : ℕ)=N%(WiredPhaseAddressIndex.low C i*cG) := e1.trans (by rw [hR])
  obtain ⟨e2,e2'⟩ := Enum.equiv_prod_of e1
  obtain ⟨e3,_⟩ := Enum.equiv_prod_of e2
  obtain ⟨e4,e4'⟩ := Enum.equiv_prod_of e3
  obtain ⟨e5,e5'⟩ := Enum.equiv_prod_of e4'
  obtain ⟨e6,_⟩ := Enum.equiv_prod_of e2'
  obtain ⟨e7,e7'⟩ := Enum.equiv_prod_of e6
  obtain ⟨e8,_⟩ := Enum.equiv_prod_of e7
  obtain ⟨g0,gd⟩ := Enum.grid_digits (2^C.K) C.L e4
  -- the (degree, index) pair
  have dWBl : cWB ∣ WiredPhaseAddressIndex.low C i := (dvd_refl cWB).mul_right _ |>.mul_right _
  have dWB : cWB ∣ WiredPhaseAddressIndex.low C i*cG := dWBl.mul_right _
  have ma : N%(WiredPhaseAddressIndex.low C i*cG)/cWB/cWc%cMA=q/R.cWB/R.cWc%R.cMA := by
    change _=N%WiredPhaseAddressIndex.low C i/cWB/cWc%cMA
    rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,mod_div_mod _ _ _ _ (by rw [lw]; exact Dvd.intro cG rfl),
      mod_div_mod _ _ _ _ (by rw [lw])]
  -- the scratch word
  have sc : N%(WiredPhaseAddressIndex.low C i*cG)%cWB=q%R.cWB := by
    change _=N%WiredPhaseAddressIndex.low C i%cWB
    rw [Nat.mod_mod_of_dvd _ dWB,Nat.mod_mod_of_dvd _ dWBl]
  -- the grid point
  have gp : N%(WiredPhaseAddressIndex.low C i*cG)/cWB/cWc/cMA=N/WiredPhaseAddressIndex.low C i%cG := by
    rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,←Nat.mul_assoc,←lw,Nat.mod_mul_right_div_self]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · change (Enum.equiv z.2.1.1.2.1 : ℕ)=q/R.cWB/R.cWc%R.cMA/R.k
    rw [e5]
    show N%(WiredPhaseAddressIndex.low C i*cG)/cWB/cWc%cMA/dim C i=_
    rw [ma]; rfl
  · change (Enum.equiv z.2.1.1.2.2 : ℕ)=q/R.cWB/R.cWc%R.cMA%R.k
    rw [e5']
    show N%(WiredPhaseAddressIndex.low C i*cG)/cWB/cWc%cMA%dim C i=_
    rw [ma]; rfl
  · change (Enum.equiv z.2.2.1.2 : ℕ)=q%R.cWB/2%2^qQ
    rw [e7']
    show N%(WiredPhaseAddressIndex.low C i*cG)%cWB/2%C.Q=_
    rw [sc,←H.q]
  · change (Enum.equiv z.2.2.1.1.1 : ℕ)=q%R.cWB/2/2^qQ/2^(C.K₂+C.K₁)
    rw [e8]
    show N%(WiredPhaseAddressIndex.low C i*cG)%cWB/2/C.Q/(2^C.K₂*2^C.K₁)=_
    rw [sc,←H.q,pow_add]
  · rw [g0]
    show N%(WiredPhaseAddressIndex.low C i*cG)/cWB/cWc/cMA/(2^C.K)^C.L=_
    rw [gp,hG,Nat.mod_mul_left_div_self,Nat.div_div_eq_div_mul]
  · intro l
    rw [gd l]
    show N%(WiredPhaseAddressIndex.low C i*cG)/cWB/cWc/cMA/(2^C.K)^(l:ℕ)%2^C.K=_
    rw [gp,hG,mod_div_mod _ _ _ _ ?_,Nat.div_div_eq_div_mul]
    rw [←pow_succ,←pow_succ']
    exact pow_dvd_pow _ (by have := l.isLt; omega)

/-! ### The relocated circuit -/

section Linked
variable (C : Config) (i qQ : ℕ)

/-- Input pins of the relocated row circuit: the `W`-bit words `P 0, …, P (L+1)`. -/
def inPins (P : ℕ → List ℕ) : List ℕ := RecordTerminalBatch.flat (W C i qQ) (C.L+2) P
/-- The relocated row circuit at wire `b`. -/
def gates (b : ℕ) (P : ℕ → List ℕ) : List Gt := link b (inPins C i qQ P) (lay C i qQ).gs
/-- Its output pins: first row word (kind 2) and second row word (kind 3). -/
def outL (b : ℕ) (P : ℕ → List ℕ) : List ℕ :=
  ((lay C i qQ).output (lay C i qQ).D.leftPins).map
    (port b ((inPins C i qQ P).length+(lay C i qQ).gs.length))
def outR (b : ℕ) (P : ℕ → List ℕ) : List ℕ :=
  ((lay C i qQ).output (lay C i qQ).D.rightPins).map
    (port b ((inPins C i qQ P).length+(lay C i qQ).gs.length))
/-- Gate budget of the relocated row circuit. -/
def cost : ℕ := (C.L+2)*W C i qQ+((lay C i qQ).F.cost+((lay C i qQ).D.o*W C i qQ+
  ((lay C i qQ).D.cost+1)+1))+1
end Linked

theorem word1_cast {M L s : ℕ} [NeZero M] {κ : Type*} [Fintype κ] [DecidableEq κ] [Enum κ] [CEnum κ]
    (P K₁ K₂ B : ℕ) [NeZero B] (a₀ : κ) (t : Grid M L × (Fin (L+1) × κ)) {Q Q' : ℕ} (h : Q=Q')
    (off : Fin Q) : rowWord₁C (s:=s) P K₁ K₂ Q B a₀ t off=rowWord₁C (s:=s) P K₁ K₂ Q' B a₀ t (Fin.cast h off) := by
  subst h; rfl

theorem word2_eq {M L s : ℕ} [NeZero M] {κ : Type*} [Fintype κ] [DecidableEq κ] [Enum κ] [CEnum κ]
    (P K₁ K₂ B : ℕ) [NeZero B] (a₀ : κ) (t : Grid M L × (Fin (L+1) × κ)) {Q Q' : ℕ} (h : Q=Q')
    (lb : Fin K₁ → ZMod 2) : rowWord₂C (s:=s) P K₁ K₂ Q B a₀ t lb=rowWord₂C (s:=s) P K₁ K₂ Q' B a₀ t lb := by
  subst h; rfl

theorem inPins_length (C : Config) (i qQ : ℕ) (P : ℕ → List ℕ) :
    (inPins C i qQ P).length=(lay C i qQ).F.base := by
  simp only [inPins,RecordTerminalBatch.flat,List.length_ofFn]; rfl

/-- **Row words on live pins.** Given pins holding the `L+2` input words of the register
`z : Reg C i` (number `N`), the relocated row circuit puts the first row word (offset
`z.2.2.1.2`) and the second row word (label `z.2.2.1.1.1`) of `z` on its output pins. -/
theorem linked {C : Config} [NeZero C.Q] {i qQ : ℕ} [NeZero (dim C i)] (H : Pub C i qQ) (b : ℕ) (mem : Mem)
    (P : ℕ → List ℕ) (z : LocalRecordWords.Reg C i) (N : ℕ) (e : (Enum.equiv z : ℕ)=N)
    (hP : ∀ j<C.L+2, Holds mem (P j) (W C i qQ) (inVal C i N j) ∧ Below b (P j)) :
    let gs := gates C i qQ b P
    WF b gs ∧ gs.length≤cost C i qQ ∧
      Below (b+gs.length) (outL C i qQ b P) ∧ Below (b+gs.length) (outR C i qQ b P) ∧
      (outL C i qQ b P).map (run mem b gs)=List.ofFn (rowWord₁C (s:=C.drop (i+1)) C.prime C.K₁ C.K₂ C.Q
        (2^C.Bbits) (0:Fin (dim C i)) z.2.1.1 z.2.2.1.2).val ∧
      (outR C i qQ b P).map (run mem b gs)=List.ofFn (rowWord₂C (s:=C.drop (i+1)) C.prime C.K₁ C.K₂ C.Q
        (2^C.Bbits) (0:Fin (dim C i)) z.2.1.1 z.2.2.1.1.1).val := by
  intro gs
  let S := lay C i qQ
  have : NeZero S.R.k := ⟨Nat.ne_of_gt (dimR_pos C.drop C.positive i)⟩
  have : NeZero S.R.B := instNeZeroTwoPow C.Bbits
  obtain ⟨em,ea,eo,el,ed,eg⟩ := decode H z N e
  let q := N%WiredPhaseAddressIndex.low C i
  have lp : 0<WiredPhaseAddressIndex.low C i := by
    obtain ⟨p1,p2,p3⟩ := cards_pos (C:=C) (i:=i)
    rw [low_eq]; exact Nat.mul_pos (Nat.mul_pos p1 p2) p3
  have ql := q_le (C:=C) (i:=i) (qQ:=qQ)
  have qc : q<2^Aq C i qQ := (Nat.mod_lt _ lp).trans ql
  have Kc := K_le (C:=C) (i:=i) (qQ:=qQ)
  have wd := Aq_le (C:=C) (i:=i) (qQ:=qQ)
  have pw : 2^Aq C i qQ≤2^(W C i qQ-1) := Nat.pow_le_pow_right (by decide) (by omega)
  have rng (j : ℕ) : InRange (W C i qQ) (inVal C i N j) := by
    rw [inVal_eq]
    have m1 : 0 < inMod C i j ∧ inMod C i j < 2^Aq C i qQ := by
      unfold inMod; split_ifs
      exacts [⟨lp,ql⟩,⟨Nat.two_pow_pos _,Kc⟩]
    have lt : N/inDiv C i j%inMod C i j < 2^(W C i qQ-1) :=
      ((Nat.mod_lt _ m1.1).trans m1.2).trans_le pw
    exact ⟨(neg_nonpos.mpr (by positivity)).trans (Int.natCast_nonneg _),by exact_mod_cast lt⟩
  have wp : 0<W C i qQ := by omega
  obtain ⟨bp,inp⟩ := RecordTerminalBatch.pin_spec (base:=b) wp (inVal C i N) mem P hP
  have inp' : input mem (inPins C i qQ P)=S.F.seed (inVal C i N) := inp
  have bp' : Below b (inPins C i qQ P) := bp
  have J := RecordWordRowJoined.Layout.joined S (Aq:=Aq C i qQ) (q:=q) (widths H) (inVal C i N)
    z.2.1.1 (Fin.cast H.q z.2.2.1.2) z.2.2.1.1.1 em ea eo el
    (by show inVal C i N 0=((N%WiredPhaseAddressIndex.low C i : ℕ) : ℤ); simp [inVal]) qc
    (Eq.trans (by simp [inVal]) (congrArg (fun x : ℕ => (x:ℤ)) ed.symm))
    (fun j hj => Eq.trans (by rw [inVal,ite_eq_right (by omega),ite_eq_right (by omega),Nat.add_sub_cancel_left]) (congrArg (fun x : ℕ => (x:ℤ)) (eg ⟨j,hj⟩).symm))
    (fun j _ => rng j)
  obtain ⟨jw,jl,_,_,jL,jR⟩ := J
  have len := inPins_length C i qQ P
  have wf' : WF (inPins C i qQ P).length S.gs := by rw [len]; exact jw
  have map (p : List ℕ) : (p.map (port b ((inPins C i qQ P).length+S.gs.length))).map (run mem b gs)=
      p.map (run (S.F.seed (inVal C i N)) S.F.base S.gs) := by
    rw [List.map_map]
    apply List.map_congr_left; intro j _
    exact (link_spec b (inPins C i qQ P) S.gs mem bp' wf' j).trans (by rw [inp',len])
  have glen : gs.length=(inPins C i qQ P).length+S.gs.length+1 := WiredProduct.length ..
  have fb : S.F.base=(C.L+2)*W C i qQ := rfl
  have jl' : S.gs.length≤S.F.cost+(S.D.o*W C i qQ+(S.D.cost+1)+1) := jl
  have out (p : List ℕ) : Below (b+gs.length)
      (p.map (port b ((inPins C i qQ P).length+S.gs.length))) := by
    intro j hj; obtain ⟨k,_,rfl⟩ := List.mem_map.mp hj
    have := port_lt b ((inPins C i qQ P).length+S.gs.length) k
    omega
  refine ⟨link_wf b _ _ bp' wf',?_,out _,out _,?_,?_⟩
  · rw [glen,len,fb]; unfold cost
    show _≤(C.L+2)*W C i qQ+(S.F.cost+(S.D.o*W C i qQ+(S.D.cost+1)+1))+1
    omega
  · rw [word1_cast C.prime C.K₁ C.K₂ (2^C.Bbits) (0:Fin (dim C i)) z.2.1.1 H.q z.2.2.1.2]
    exact (map _).trans jL
  · rw [word2_eq C.prime C.K₁ C.K₂ (2^C.Bbits) (0:Fin (dim C i)) z.2.1.1 H.q z.2.2.1.1.1]
    exact (map _).trans jR

end LinearQuerySynthesis.RandomSubcubic.RecordRowKinds

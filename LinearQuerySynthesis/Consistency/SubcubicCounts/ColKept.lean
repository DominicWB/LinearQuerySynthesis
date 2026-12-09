import LinearQuerySynthesis.Consistency.SubcubicCounts.ColKeptCore
import LinearQuerySynthesis.Consistency.SubcubicCounts.RowWords
import LinearQuerySynthesis.RandomSubcubic.RecordTerminalRead

/-!
`kinds`: on every admissible state whose target is a kept or padded index, `pins0` carries the
record words of kinds 0 and 4 and `pins1` those of kinds 1 and 5, for every matrix and
permutation (`RecordColumnKept.word0` … `word5`).
-/
namespace LinearQuerySynthesis.RandomSubcubic.RecordColumnKept
open SLC Exec OracleRecords WiredProduct RecordDispatchStage TermS WiredTerminal FlattenRecord
open WiredChain
set_option synthInstance.maxSize 8192

/-  As in `FieldRead`: the package's registers use `Enum.instPi`. -/
attribute [-instance] Refined.instEnumPiFin
/- The three field reads are only used through `RecordRowKinds.reads_spec`. Unfolding them at a
literal count makes every elaboration against a `WF` goal evaluate the read circuits. -/
attribute [local irreducible] RecordRowKinds.reads

/-! ### The block -/

section Block
variable (C : Config) (es : ℕ→ℕ) (i : ℕ)

/-- Number of column labels `(L+1) k`. -/
abbrev dd : ℕ := FlattenRecord.N (Fin (C.L+1) × Fin (dim C i))
/-- A bound for every value the block handles. -/
def bigA : ℕ := C.Q+2^C.K₁+2^C.Bbits+2*dd C i+(dim C i+C.drop (i+1)+C.L)+1
/-- Working exponent of the record writer. -/
def aa : ℕ := (bigA C i).size+C.K₂
/-- Word width of the inputs and of the let-program (the writer's field width). -/
def WL : ℕ := RecordTerminalPayload.width (aa C i)

/-- Divisors of the three inputs in the register number: target index, column-work offset,
column-work label. -/
def divs (j : ℕ) : ℕ :=
  if j=0 then FieldRead.Div.target C i else if j=1 then FieldRead.Div.wct C i
  else FieldRead.Div.wct C i*C.Q*(2^C.K₂*2^C.K₁)
/-- Their moduli. -/
def mods (j : ℕ) : ℕ :=
  if j=0 then Enum.card ((Fin (dim C i) ⊕ Fin (C.drop (i+1))) ⊕ Fin C.L) else if j=1 then C.Q
  else 2^C.K₁

/-- The three reads. -/
def inReads (base : ℕ) : List Gt :=
  RecordRowKinds.reads (AssembledBit.W C) (divs C i) (mods C i) (RecordRowKinds.regPins C es i) base 3
/-- Start of the let-program. -/
def b1 (base : ℕ) : ℕ := base+(inReads C es i base).length
/-- The input pins of the let-program. -/
def inPins (base : ℕ) : List ℕ :=
  RecordTerminalBatch.flat (WL C i) 3
    (RecordRowKinds.readPins (AssembledBit.W C) (WL C i) (divs C i) (mods C i)
      (RecordRowKinds.regPins C es i) base)
/-- The let-program of the numerals and fields. -/
def tab : List Gt := gatesT C.Q (dim C i) (dd C i) (WL C i)
/-- The relocated let-program. -/
def tabGates (base : ℕ) : List Gt := link (b1 C es i base) (inPins C es i base) (tab C i)
/-- Start of the first writer. -/
def b2 (base : ℕ) : ℕ := b1 C es i base+(tabGates C es i base).length
/-- Output word `j` of the relocated let-program. -/
def tabOut (base j : ℕ) : List ℕ :=
  (regT C.Q (dim C i) (dd C i) (WL C i) j).map
    (port (b1 C es i base) ((inPins C es i base).length+(tab C i).length))
/-- Numeral pins of the writers. -/
def numPins (base j : ℕ) : List ℕ :=
  WiredScreen.resize (tabOut C es i base j) (RecordTerminalRead.Idx.W (dd C i) (aa C i))
/-- Field pins of the writers. -/
def fldPins (base l j : ℕ) : List ℕ := tabOut C es i base (dd C i+3+(3*l+j))
/-- The constant-zero and constant-one pins of the level-`i+1` state. -/
def zPin := RecordRoot.num (RecordRoot.z (dim C (i+1)) (AssembledBit.W C) (es (i+1)))
def oPin := RecordRoot.num (RecordRoot.o (dim C (i+1)) (AssembledBit.W C) (es (i+1)))
/-- The writer of the first lookup (kinds 0 and 4). -/
def pub1 (base : ℕ) : Circuit :=
  RecordTerminalRead.published (dd C i) (aa C i) C.Q (2^C.Bbits) C.K₁ C.K₂ (b2 C es i base)
    (zPin C es i) (oPin C es i) (oPin C es i) (zPin C es i) (numPins C es i base) (fldPins C es i base)
/-- Start of the second writer. -/
def b3 (base : ℕ) : ℕ := b2 C es i base+(pub1 C es i base).code.length
/-- The writer of the second lookup (kinds 1 and 5). -/
def pub2 (base : ℕ) : Circuit :=
  RecordTerminalRead.published (dd C i) (aa C i) C.Q (2^C.Bbits) C.K₁ C.K₂ (b3 C es i base)
    (zPin C es i) (oPin C es i) (zPin C es i) (oPin C es i) (numPins C es i base) (fldPins C es i base)
/-- The block at `base`. -/
def block (base : ℕ) : List Gt :=
  inReads C es i base++(tabGates C es i base++((pub1 C es i base).code++(pub2 C es i base).code))
/-- Output pins of kinds 0 and 4. -/
def pins0 (base : ℕ) : List ℕ := (pub1 C es i base).out
/-- Output pins of kinds 1 and 5. -/
def pins1 (base : ℕ) : List ℕ := (pub2 C es i base).out

/-- Gate budget of one writer (`RecordTerminalRead.complete`). -/
def pubCost (d a K : ℕ) : ℕ :=
  (RecordTerminalIndex.source d*RecordTerminalRead.Idx.W d a+
    (2+6*(RecordTerminalRead.Idx.W d a)^2*(7*d+56))+1)+1+
  (d+1)*(3*RecordTerminalPayload.width a+(2+6*(RecordTerminalPayload.width a)^2*120)+1)+12*K*(d+1)
/-- Gate budget of the block (independent of the position and of `es`). -/
def blockCost : ℕ :=
  RecordRowKinds.readCost (AssembledBit.W C) (divs C i) (mods C i) 3+
    (3*WL C i+(2+6*(WL C i)^2*(7*(4*dd C i+6)))+1)+2*pubCost (dd C i) (aa C i) (C.K₁+C.K₂)
end Block

/-! ### Values -/

theorem inR {W m : ℕ} (h : m<2^(W-1)) : InRange W (m:ℤ) :=
  ⟨(neg_nonpos.mpr (by positivity)).trans (Int.natCast_nonneg _),by exact_mod_cast h⟩

theorem cumK_le (Q k T l : ℕ) : cumK Q k T l≤Q := by
  unfold cumK; split_ifs
  · exact Nat.div_le_self _ _
  · exact Nat.zero_le _

theorem num_eq {L k s : ℕ} (Q t N : ℕ) (x : (Fin k ⊕ Fin s) ⊕ Fin L) (j : ℕ) :
    RecordTerminalIndex.numerals (cumF Q (flat (mOf x))) t N j=numK Q k (Enum.equiv x : ℕ) t N j := by
  unfold RecordTerminalIndex.numerals numK
  split_ifs
  · rfl
  · rfl
  · rw [cumF_mOf]

theorem fld_eq {L k s : ℕ} (Q : ℕ) (x : (Fin k ⊕ Fin s) ⊕ Fin L) (l j : ℕ) :
    RecordTerminalBatch.fields Q (flat (mOf x)) (flat (fun _ : Fin (L+1) × Fin k => (0:ℕ))) l j=
      fldK Q k (FlattenRecord.N (Fin (L+1) × Fin k)) (Enum.equiv x : ℕ) l j := by
  unfold RecordTerminalBatch.fields fldK
  split_ifs <;> first | rw [cumF_mOf] | rfl

theorem fldK_le (Q k d T l j : ℕ) : fldK Q k d T l j≤Q := by
  unfold fldK; split_ifs
  · exact cumK_le ..
  · exact cumK_le ..
  · exact le_rfl
  · exact Nat.zero_le _

/-- The block on one admissible state, after arbitrary earlier gates `code`. -/
theorem one {C : Config} [NeZero C.Q] (es : ℕ→ℕ) (i : ℕ) (hi : i+1≤C.J) (code : List Gt)
    (x : WiredChainOracle.State C (i+1)) (hx : RecordRoot.admissible C es (i+1) x) :
    let n := width C es (i+1)
    let base := n+code.length
    let gs := block C es i base
    let mem := run (RecordRoot.state C es (i+1) x) n code
    let z : LocalRecordWords.Reg C i := Enum.equiv.symm ⟨x.2.2/card C i,FieldRead.regLt hx⟩
    WF base gs ∧ gs.length≤blockCost C i ∧
      Below (base+gs.length) (pins0 C es i base) ∧ Below (base+gs.length) (pins1 C es i base) ∧
      (pins0 C es i base).length=C.K₁+C.K₂ ∧ (pins1 C es i base).length=C.K₁+C.K₂ ∧
      (pins0 C es i base).map (run mem base gs)=List.ofFn (first C.K₁ C.K₂ C.Q (2^C.Bbits)
        (flat (mOf z.1)) (flat (fun _ => 0)) z.2.1.2.2.2) ∧
      (pins1 C es i base).map (run mem base gs)=List.ofFn (second C.K₁ C.K₂ C.Q (2^C.Bbits)
        (flat (mOf z.1)) (flat (fun _ => 0)) (bitsNat z.2.1.2.2.1.1)) := by
  intro n base gs mem z
  -- sizes
  have p1 := Nat.two_pow_pos C.K₁
  have p2 := Nat.two_pow_pos C.Bbits
  have hk0 : 0<dim C i := dimR_pos C.drop C.positive i
  have hdd : dd C i=(C.L+1)*dim C i := rfl
  have hkd : dim C i≤dd C i := by rw [hdd]; exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hA : bigA C i<2^aa C i :=
    lt_of_lt_of_le (Nat.lt_size_self _) (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ _))
  have hA' := hA
  unfold bigA at hA'
  have ha1 : 1≤aa C i := by
    have : 0<(bigA C i).size := Nat.size_pos.mpr (by unfold bigA; omega)
    unfold aa; omega
  have hK2 : C.K₂≤aa C i := Nat.le_add_left _ _
  have hWL : WL C i=(5*aa C i+3)*200+4 := rfl
  have hWa : aa C i+1<WL C i := by rw [hWL]; omega
  have hpw : 2^aa C i<2^(WL C i-1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hIW : RecordTerminalRead.Idx.W (dd C i) (aa C i)=(aa C i+2)*40+2 := rfl
  have hpwI : 2^aa C i<2^(RecordTerminalRead.Idx.W (dd C i) (aa C i)-1) :=
    Nat.pow_lt_pow_right (by norm_num) (by omega)
  -- the register and the three fields
  obtain ⟨zz,oo,_,_,_,rv,rb,rr,_⟩ := RecordRoot.request C es (i+1) hi x hx
  have hb : Below base (RecordRowKinds.regPins C es i) := rb.mono (Nat.le_add_right _ _)
  have H0 : Holds mem (RecordRowKinds.regPins C es i) (AssembledBit.W C) (x.2.2:ℤ) := rv.run rb code
  have wpos : 0<AssembledBit.W C := by unfold AssembledBit.W SignedDivision.width; omega
  have h := FieldRead.regLt hx
  have fT := FieldRead.Reg.target h
  have fo := (FieldRead.Reg.wctScr h).scrOffset
  have fl := (FieldRead.Reg.wctScr h).scrLabel
  have qpos := NeZero.pos C.Q
  have hD : ∀ j, 0<divs C i j := by
    intro j; unfold divs; split_ifs
    · exact FieldRead.Div.target_pos C i
    · exact FieldRead.Div.wct_pos C i
    · exact Nat.mul_pos (Nat.mul_pos (FieldRead.Div.wct_pos C i) qpos)
        (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _))
  have hM : ∀ j, 0<mods C i j := by
    intro j; unfold mods; split_ifs
    · exact FieldRead.card_pos_of (Sum.inl (Sum.inl ⟨0,hk0⟩) :
        (Fin (dim C i) ⊕ Fin (C.drop (i+1))) ⊕ Fin C.L)
    · exact qpos
    · exact Nat.two_pow_pos _
  obtain ⟨-,rL,rV⟩ := RecordRowKinds.reads_spec (B:=WL C i) (divs C i) (mods C i) mem
    (RecordRowKinds.regPins C es i) wpos rr H0 hb hD hM 3
  let T : ℕ := (Enum.equiv z.1 : ℕ)
  let t : ℕ := (z.2.1.2.2.2 : ℕ)
  let N : ℕ := bitsNat z.2.1.2.2.1.1
  have eT : x.2.2/divs C i 0%mods C i 0=T := fT.symm
  have et : x.2.2/divs C i 1%mods C i 1=t := (FieldRead.Field.val fo).symm
  have eN : x.2.2/divs C i 2%mods C i 2=N := (FieldRead.Field.bitsVal fl).symm
  have hT : T≤2^aa C i := by
    have := (Enum.equiv z.1).isLt
    change T<dim C i+C.drop (i+1)+C.L at this
    omega
  have ht : t≤2^aa C i := by have := z.2.1.2.2.2.isLt; change t<C.Q at this; omega
  have hN : N≤2^aa C i := by
    have := bitsNat_lt z.2.1.2.2.1.1
    have : 2^C.K₁<2^aa C i := by omega
    omega
  -- the let-program
  let mem1 := run mem base (inReads C es i base)
  let vv : ℕ → ℤ := fun u => if u=0 then (T:ℤ) else if u=1 then (t:ℤ) else (N:ℤ)
  have hP : ∀ u<3, Holds mem1 (RecordRowKinds.readPins (AssembledBit.W C) (WL C i) (divs C i)
      (mods C i) (RecordRowKinds.regPins C es i) base u) (WL C i) (vv u) ∧
      Below (b1 C es i base) (RecordRowKinds.readPins (AssembledBit.W C) (WL C i) (divs C i)
        (mods C i) (RecordRowKinds.regPins C es i) base u) := by
    intro u hu
    obtain ⟨h1,h2⟩ := rV u hu
    rcases (show u=0 ∨ u=1 ∨ u=2 by omega) with rfl|rfl|rfl
    · rw [eT] at h1; exact ⟨h1,h2⟩
    · rw [et] at h1; exact ⟨h1,h2⟩
    · rw [eN] at h1; exact ⟨h1,h2⟩
  have wl0 : 0<WL C i := by omega
  obtain ⟨bp,inp⟩ := RecordTerminalBatch.pin_spec (base:=b1 C es i base) wl0 vv mem1 _ hP
  change Below (b1 C es i base) (inPins C es i base) at bp
  change input mem1 (inPins C es i base)=inBits (WL C i) 3 vv at inp
  have plen : (inPins C es i base).length=3*WL C i := List.length_ofFn
  have hd2 : 2*dd C i≤2^aa C i := by omega
  obtain ⟨tW,tL,tN,tF⟩ := table (Q:=C.Q) (k:=dim C i) (d:=dd C i) (W:=WL C i) (a:=aa C i)
    (T:=T) (t:=t) (N:=N) hk0 hkd ha1 (by omega) (by omega) (by omega) hT ht hN
  have wf' : WF (inPins C es i base).length (tab C i) := by rw [plen]; exact tW
  let mem2 := run mem1 (b1 C es i base) (tabGates C es i base)
  have lift (j : ℕ) {val : ℤ} (H : Holds (run (inBits (WL C i) 3 vv) (3*WL C i) (tab C i))
      (regT C.Q (dim C i) (dd C i) (WL C i) j) (WL C i) val) :
      Holds mem2 (tabOut C es i base j) (WL C i) val ∧
        Below (b2 C es i base) (tabOut C es i base j) := by
    have H' : Holds (run (input mem1 (inPins C es i base)) (inPins C es i base).length (tab C i))
        (regT C.Q (dim C i) (dd C i) (WL C i) j) (WL C i) val := by rw [inp,plen]; exact H
    exact WiredPhaseGrid.linked_word mem1 _ _ _ bp wf' H'
  -- the writers' inputs
  let ms : Fin (dd C i) → ℚ := flat (mOf z.1)
  let ph : Fin (dd C i) → ℕ := flat (fun _ : Fin (C.L+1) × Fin (dim C i) => (0:ℕ))
  have A : ∀ j<RecordTerminalIndex.source (dd C i), Holds mem2 (numPins C es i base j)
      (RecordTerminalRead.Idx.W (dd C i) (aa C i)) (RecordTerminalIndex.numerals (cumF C.Q ms) t N j) ∧
      Below (b2 C es i base) (numPins C es i base j) := by
    intro j hj
    have hj' : j<dd C i+3 := hj
    obtain ⟨H1,B1⟩ := lift j (tN j hj')
    have rng : InRange (WL C i) (numK C.Q (dim C i) T t N j) := by
      unfold numK; split_ifs
      · exact inR (by omega)
      · exact inR (by omega)
      · exact inR (by have := cumK_le C.Q (dim C i) T (j-2); omega)
    have R := WiredScreen.resize_port mem2 ⟨H1,B1⟩ (by omega) rng
      (RecordTerminalRead.Idx.W (dd C i) (aa C i))
    rw [show RecordTerminalIndex.numerals (cumF C.Q ms) t N j=numK C.Q (dim C i) T t N j from
      num_eq C.Q t N z.1 j]
    exact R
  have Hf : ∀ l≤dd C i, ∀ j<3, Holds mem2 (fldPins C es i base l j)
      (RecordTerminalPayload.width (aa C i)) (RecordTerminalBatch.fields C.Q ms ph l j : ℤ) ∧
      Below (b2 C es i base) (fldPins C es i base l j) := by
    intro l hl j hj
    rw [show RecordTerminalBatch.fields C.Q ms ph l j=fldK C.Q (dim C i) (dd C i) T l j from
      fld_eq C.Q z.1 l j]
    exact lift _ (tF l hl j hj)
  have hv : ∀ l≤dd C i, ∀ j<3, RecordTerminalBatch.fields C.Q ms ph l j≤2^aa C i := by
    intro l _ j _
    rw [show RecordTerminalBatch.fields C.Q ms ph l j=fldK C.Q (dim C i) (dd C i) T l j from
      fld_eq C.Q z.1 l j]
    have := fldK_le C.Q (dim C i) (dd C i) T l j; omega
  have hF : ∀ l≤dd C i, cumF C.Q ms l≤2^aa C i := by
    intro l _
    rw [show cumF C.Q ms l=cumK C.Q (dim C i) T l from cumF_mOf C.Q z.1 l]
    have := cumK_le C.Q (dim C i) T l; omega
  have hm : ∀ u, 0≤ms u := fun _ => mOf_nonneg _ _
  have hzW : RecordTerminalRead.Idx.h (dd C i)≤RecordTerminalRead.Idx.W (dd C i) (aa C i) := by
    have := Nat.clog_le_of_le_pow (b:=2) (show dd C i+1≤2^aa C i by omega)
    change Nat.clog 2 (dd C i+1)≤_; omega
  -- the constant pins
  have zlt : zPin C es i<n := (Enum.equiv _).isLt
  have olt : oPin C es i<n := (Enum.equiv _).isLt
  have b1ge : base≤b1 C es i base := Nat.le_add_right _ _
  have b2ge : b1 C es i base≤b2 C es i base := Nat.le_add_right _ _
  have nb : n≤base := Nat.le_add_right _ _
  have keep2 (p : ℕ) (hp : p<n) : mem2 p=RecordRoot.state C es (i+1) x p := by
    have e1 : mem2 p=mem1 p := run_lt _ _ _ (by omega)
    have e2 : mem1 p=mem p := run_lt _ _ _ (by omega)
    have e3 : mem p=RecordRoot.state C es (i+1) x p := run_lt _ _ _ hp
    rw [e1,e2,e3]
  have z2 : mem2 (zPin C es i)=0 := (keep2 _ zlt).trans zz
  have o2 : mem2 (oPin C es i)=1 := (keep2 _ olt).trans oo
  -- first writer
  obtain ⟨ok1,c1,ev1⟩ := RecordTerminalRead.complete (a:=aa C i) (d:=dd C i) (Q:=C.Q)
    (B:=2^C.Bbits) (K₁:=C.K₁) (K₂:=C.K₂) (base:=b2 C es i base) (z:=zPin C es i) (o:=oPin C es i)
    (q₁:=oPin C es i) (q₂:=zPin C es i) (t:=t) (N:=N) (tag:=1) mem2 ms ph (numPins C es i base)
    (fldPins C es i base) (by omega) (by omega) (Nat.two_pow_pos _) (by omega) (by show C.K₂≤WL C i; omega)
    (by rw [hIW]; omega) hzW hm ht hN hd2 hF A hv Hf (by omega) (by omega) z2 o2 (by omega) (by omega)
    (by simp [o2]) (by simp [z2])
  change CircuitOK (b2 C es i base) (C.K₁+C.K₂) (pub1 C es i base) at ok1
  change (pub1 C es i base).code.length≤pubCost (dd C i) (aa C i) (C.K₁+C.K₂) at c1
  change evaluate (b2 C es i base) (pub1 C es i base) mem2=_ at ev1
  -- second writer
  let mem3 := run mem2 (b2 C es i base) (pub1 C es i base).code
  have b3ge : b2 C es i base≤b3 C es i base := Nat.le_add_right _ _
  have A3 : ∀ j<RecordTerminalIndex.source (dd C i), Holds mem3 (numPins C es i base j)
      (RecordTerminalRead.Idx.W (dd C i) (aa C i)) (RecordTerminalIndex.numerals (cumF C.Q ms) t N j) ∧
      Below (b3 C es i base) (numPins C es i base j) := by
    intro j hj
    obtain ⟨H1,B1⟩ := A j hj
    exact ⟨H1.run B1 _,B1.mono b3ge⟩
  have Hf3 : ∀ l≤dd C i, ∀ j<3, Holds mem3 (fldPins C es i base l j)
      (RecordTerminalPayload.width (aa C i)) (RecordTerminalBatch.fields C.Q ms ph l j : ℤ) ∧
      Below (b3 C es i base) (fldPins C es i base l j) := by
    intro l hl j hj
    obtain ⟨H1,B1⟩ := Hf l hl j hj
    exact ⟨H1.run B1 _,B1.mono b3ge⟩
  have z3 : mem3 (zPin C es i)=0 := (run_lt _ _ _ (by omega)).trans z2
  have o3 : mem3 (oPin C es i)=1 := (run_lt _ _ _ (by omega)).trans o2
  obtain ⟨ok2,c2,ev2⟩ := RecordTerminalRead.complete (a:=aa C i) (d:=dd C i) (Q:=C.Q)
    (B:=2^C.Bbits) (K₁:=C.K₁) (K₂:=C.K₂) (base:=b3 C es i base) (z:=zPin C es i) (o:=oPin C es i)
    (q₁:=zPin C es i) (q₂:=oPin C es i) (t:=t) (N:=N) (tag:=2) mem3 ms ph (numPins C es i base)
    (fldPins C es i base) (by omega) (by omega) (Nat.two_pow_pos _) (by omega) (by show C.K₂≤WL C i; omega)
    (by rw [hIW]; omega) hzW hm ht hN hd2 hF A3 hv Hf3 (by omega) (by omega) z3 o3 (by omega) (by omega)
    (by simp [z3]) (by simp [o3])
  change CircuitOK (b3 C es i base) (C.K₁+C.K₂) (pub2 C es i base) at ok2
  change (pub2 C es i base).code.length≤pubCost (dd C i) (aa C i) (C.K₁+C.K₂) at c2
  change evaluate (b3 C es i base) (pub2 C es i base) mem3=_ at ev2
  -- assembly
  have tgl : (tabGates C es i base).length=(inPins C es i base).length+(tab C i).length+1 :=
    WiredProduct.length ..
  have hrun : run mem base gs=run mem3 (b3 C es i base) (pub2 C es i base).code := by
    change run mem base (inReads C es i base++(tabGates C es i base++((pub1 C es i base).code++(pub2 C es i base).code)))=_
    rw [run_append,run_append,run_append]
    rfl
  have glen : gs.length=(inReads C es i base).length+((tabGates C es i base).length+
      ((pub1 C es i base).code.length+(pub2 C es i base).code.length)) := by
    simp only [gs,block,List.length_append]
  have hend : base+gs.length=b3 C es i base+(pub2 C es i base).code.length := by
    rw [glen]; unfold b3 b2 b1; omega
  refine ⟨WF_append (And.left (RecordRowKinds.reads_spec (B:=WL C i) (divs C i) (mods C i) mem
      (RecordRowKinds.regPins C es i) wpos rr H0 hb hD hM 3))
      (WF_append (link_wf _ _ _ bp wf') (WF_append ok1.wf ok2.wf)),?_,?_,?_,ok1.width,ok2.width,?_,?_⟩
  · rw [glen]
    have rL' : (inReads C es i base).length≤
        RecordRowKinds.readCost (AssembledBit.W C) (divs C i) (mods C i) 3 := rL
    unfold blockCost
    rw [tgl,plen]
    have tl : (tab C i).length≤2+6*(WL C i)^2*(7*(4*dd C i+6)) := tL
    omega
  · rw [hend]
    have e3 : b3 C es i base=b2 C es i base+(pub1 C es i base).code.length := rfl
    exact ok1.live.mono (by omega)
  · rw [hend]; exact ok2.live
  · rw [hrun]
    have keep : (pins0 C es i base).map (run mem3 (b3 C es i base) (pub2 C es i base).code)=
        (pins0 C es i base).map mem3 :=
      List.map_congr_left (fun p hp => run_lt _ _ _ (ok1.live p hp))
    rw [keep]
    exact ev1.trans rfl
  · rw [hrun]
    exact ev2.trans rfl

/-! ### Kinds 0, 1, 4, 5 on kept and padded targets -/

/-- The clause `RecordLevelBody.KindWords … knd ps` restricted to the states whose target index is
kept or padded (not internal). The decoding of the register is that of `KindWords`. -/
def KeptWords {C : Config} [NeZero C.Q] (b : Bank C) (E : Engine C) (es : ℕ→ℕ) (i : ℕ)
    (code : List Gt) (knd : Fin 8) (ps : List ℕ) : Prop :=
  ∀ x (hx : RecordRoot.admissible C es (i+1) x) w A,
    RecordDispatchLocal.picked E i x=some (w,A) →
    let v := run (RecordRoot.state C es (i+1) x) (width C es (i+1)) code
    let h := (Nat.div_lt_iff_lt_mul (AssembledBit.card_pos C i)).mpr hx.2
    let z : LocalRecordWords.Reg C i := Enum.equiv.symm ⟨x.2.2/card C i,h⟩
    letI : NeZero (dim C i) := ⟨Nat.ne_of_gt (dimR_pos C.drop C.positive i)⟩
    (∀ j, z.1≠.inl (.inr j)) →
    ps.map v=List.ofFn
      (LocalRecordWords.recWordC C (OracleRecords.pre (C:=C) (i:=i) A) (b.perm i)
        (recordTag C (i+1) knd) z).val

/-- `KindWords` restricts to `KeptWords` (the two decode the register with the same instance). -/
theorem keptWords_of {C : Config} [NeZero C.Q] {b : Bank C} {E : Engine C} {es : ℕ→ℕ} {i : ℕ}
    {code : List Gt} {knd : Fin 8} {ps : List ℕ} (h : RecordLevelBody.KindWords b E es i code knd ps) :
    KeptWords b E es i code knd ps :=
  fun x hx w A pk _ => h x hx w A pk

/--
 After arbitrary earlier gates `code`, the block `block` carries on `pins0` the
record words of kinds 0 and 4 and on `pins1` those of kinds 1 and 5, on every admissible state
whose target index is kept or padded.
-/
theorem kinds {C : Config} [NeZero C.Q] (b : Bank C) (E : Engine C) (es : ℕ→ℕ) (i : ℕ)
    (hi : i+1≤C.J) (code : List Gt) :
    let base := width C es (i+1)+code.length
    let gs := block C es i base
    WF base gs ∧ gs.length≤blockCost C i ∧
      Below (base+gs.length) (pins0 C es i base) ∧ Below (base+gs.length) (pins1 C es i base) ∧
      (pins0 C es i base).length=AssembledBit.K C ∧ (pins1 C es i base).length=AssembledBit.K C ∧
      KeptWords b E es i (code++gs) 0 (pins0 C es i base) ∧
      KeptWords b E es i (code++gs) 4 (pins0 C es i base) ∧
      KeptWords b E es i (code++gs) 1 (pins1 C es i base) ∧
      KeptWords b E es i (code++gs) 5 (pins1 C es i base) := by
  intro base gs
  have : NeZero (dim C i) := ⟨Nat.ne_of_gt (dimR_pos C.drop C.positive i)⟩
  let n := width C es (i+1)
  obtain ⟨w,c,b0,b1,l0,l1,-,-⟩ := one es i hi code _ (RecordRowKinds.demo C es (i+1))
  have split (x : WiredChainOracle.State C (i+1)) :
      run (RecordRoot.state C es (i+1) x) n (code++gs)=
        run (run (RecordRoot.state C es (i+1) x) n code) base gs := run_append ..
  refine ⟨w,c,b0,b1,l0,l1,?_,?_,?_,?_⟩
  · intro x hx w A pk v h z hy
    obtain ⟨-,-,-,-,-,-,ex,-⟩ := one es i hi code x hx
    change (pins0 C es i base).map (run (RecordRoot.state C es (i+1) x) n (code++gs))=_
    rw [split,ex,word0 i _ _ z hy]
  · intro x hx w A pk v h z hy
    obtain ⟨-,-,-,-,-,-,ex,-⟩ := one es i hi code x hx
    change (pins0 C es i base).map (run (RecordRoot.state C es (i+1) x) n (code++gs))=_
    rw [split,ex,word4 i _ _ z hy]
  · intro x hx w A pk v h z hy
    obtain ⟨-,-,-,-,-,-,-,ex⟩ := one es i hi code x hx
    change (pins1 C es i base).map (run (RecordRoot.state C es (i+1) x) n (code++gs))=_
    rw [split,ex,word1 i _ _ z hy]
  · intro x hx w A pk v h z hy
    obtain ⟨-,-,-,-,-,-,-,ex⟩ := one es i hi code x hx
    change (pins1 C es i base).map (run (RecordRoot.state C es (i+1) x) n (code++gs))=_
    rw [split,ex,word5 i _ _ z hy]

end LinearQuerySynthesis.RandomSubcubic.RecordColumnKept

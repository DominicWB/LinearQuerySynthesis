import LinearQuerySynthesis.RandomSubcubic.RecordDispatchKinds

/-! # Theorem J.1: generic assembly of one level body of the record circuit -/

/-!
 D5, generic assembly of one level body for an arbitrary configuration:
front gates (active bit, winner pins, child flag and child pins), a payload block
with eight pin lists, and the eight-way read of `RecordDispatchKinds.install`.
`Body.Layout` and `Body.Words` follow from per-port facts; no dispatch tree is
re-proved (that stays in `Body.assembled`).
-/
namespace LinearQuerySynthesis.RandomSubcubic.RecordLevelBody
open SLC Exec WiredProduct WiredChain OracleRecords RecordDispatchStage
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 8192
variable {C : Config} [NeZero C.Q]

/-- Front and payload gates with the four front ports; the payload port is empty. -/
def pre (front pay : List Gt) (active flag : ℕ) (winner child : List ℕ) : Body :=
  ⟨front++pay,active,flag,winner,[],child⟩

/-- The level body: `pre` followed by the eight-way payload read on the tag pins. -/
def body (C : Config) (es : ℕ→ℕ) (i : ℕ) (front pay : List Gt) (active flag : ℕ)
    (winner child : List ℕ) (pins : Fin 8 → List ℕ) : Body :=
  RecordDispatchKinds.install (width C es (i+1)) (tagPins C es (i+1))
    (pre front pay active flag winner child) pins

/-- The payload interface: after `code` (front and payload gates), on every admissible
state with a selected candidate, pin list `knd` carries the record word of kind `knd`. -/
def PayloadWords (b : Bank C) (E : Engine C) (es : ℕ→ℕ) (i : ℕ) (code : List Gt)
    (pins : Fin 8 → List ℕ) : Prop :=
  ∀ x (hx : RecordRoot.admissible C es (i+1) x) w A,
    RecordDispatchLocal.picked E i x=some (w,A) → ∀ knd : Fin 8,
    let v := run (RecordRoot.state C es (i+1) x) (width C es (i+1)) code
    let h := (Nat.div_lt_iff_lt_mul (AssembledBit.card_pos C i)).mpr hx.2
    let z : LocalRecordWords.Reg C i := Enum.equiv.symm ⟨x.2.2/card C i,h⟩
    letI : NeZero (dim C i) := ⟨Nat.ne_of_gt (dimR_pos C.drop C.positive i)⟩
    (pins knd).map v=List.ofFn
      (LocalRecordWords.recWordC C (OracleRecords.pre (C:=C) (i:=i) A) (b.perm i)
        (recordTag C (i+1) knd) z).val

theorem tagNum (es : ℕ→ℕ) (i : ℕ) (x : WiredChainOracle.State C (i+1)) :
    numW (RecordRoot.state C es (i+1) x) (tagPins C es (i+1))=(Enum.equiv x.2.1).val ∧
      Below (width C es (i+1)) (tagPins C es (i+1)) := by
  let q := RecordRoot.tagNat x.2.1
  have f := (RecordRoot.fields (W:=AssembledBit.W C) (e:=es (i+1)) x.1 q x.2.2).2.2.1
  have qa : q < (AssembledBit.Jt C+1)*8 := (Enum.equiv x.2.1).isLt
  have bd := qa.trans_le (AssembledBit.caps C).2.2.2.2
  have wp : AssembledBit.D C≤AssembledBit.W C := by unfold AssembledBit.W SignedDivision.width;omega
  have qb := bd.trans_le (Nat.pow_le_pow_right (by decide : 0<2) wp)
  have int := f.1.2
  rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast qb)] at int
  exact ⟨by exact_mod_cast int,f.2⟩

section
variable (es : ℕ→ℕ) (i : ℕ) (front pay : List Gt) (active flag : ℕ) (winner child : List ℕ)
  (pins : Fin 8 → List ℕ)

theorem read (x : WiredChainOracle.State C (i+1))
    (wf : WF (width C es (i+1)) front) (wp : WF (width C es (i+1)+front.length) pay)
    (pb : ∀ j, Below (width C es (i+1)+front.length+pay.length) (pins j))
    (pl : ∀ j, (pins j).length=AssembledBit.K C) :
    let n := width C es (i+1)
    let B := body C es i front pay active flag winner child pins
    let v₀ := run (RecordRoot.state C es (i+1) x) n (front++pay)
    let v := run (RecordRoot.state C es (i+1) x) n B.code
    WF n B.code ∧ B.code.length≤front.length+pay.length+21*AssembledBit.K C ∧
      front.length+pay.length≤B.code.length ∧
      B.payload.length=AssembledBit.K C ∧ Below (n+B.code.length) B.payload ∧
      B.payload.map v=(pins x.2.1.2).map v₀ ∧
      (∀ j<n+front.length, v j=run (RecordRoot.state C es (i+1) x) n front j) := by
  intro n B v₀ v
  obtain ⟨tn,tb⟩ := tagNum es i x
  have len : (front++pay).length=front.length+pay.length := List.length_append
  have fit (j : Fin 8) : Below (n+(pre front pay active flag winner child).code.length) (pins j) ∧
      (pins j).length=AssembledBit.K C := by
    refine ⟨?_,pl j⟩
    change Below (n+(front++pay).length) (pins j)
    rw [len,←Nat.add_assoc];exact pb j
  obtain ⟨a,b,c,d,e,f⟩ := RecordDispatchKinds.output (C:=C) (base:=n) (K:=AssembledBit.K C)
    (tagPins C es (i+1)) (pre front pay active flag winner child) pins
    (RecordRoot.state C es (i+1) x) x.2.1 tb tn fit (WF_append wf wp)
  have b : B.code.length≤(front++pay).length+21*AssembledBit.K C := b
  have f : ∀ j<n+(front++pay).length, v j=v₀ j := f
  rw [len] at b f
  have grow : front.length+pay.length≤B.code.length := by
    change _≤((front++pay)++_).length
    rw [List.length_append,len];omega
  refine ⟨a,b,grow,c,d,e,?_⟩
  intro j hj
  refine (f j (by omega)).trans ?_
  change run _ n (front++pay) j=_
  rw [run_append];exact run_lt _ _ _ hj

/-- `Body.Layout` of the assembled body from the public shape of its parts. -/
theorem layout (wf : WF (width C es (i+1)) front) (wp : WF (width C es (i+1)+front.length) pay)
    (ha : active<width C es (i+1)+front.length) (hf : flag<width C es (i+1)+front.length)
    (hw : Below (width C es (i+1)+front.length) winner)
    (hc : Below (width C es (i+1)+front.length) child)
    (nw : winner.length=AssembledBit.K C) (nc : child.length=width C es i)
    (pb : ∀ j, Below (width C es (i+1)+front.length+pay.length) (pins j))
    (pl : ∀ j, (pins j).length=AssembledBit.K C) :
    Body.Layout C es i (body C es i front pay active flag winner child pins) := by
  let demo : WiredChainOracle.State C (i+1) := (QArr.ofMat 0,recordTag C (i+1) 0,0)
  obtain ⟨a,_,grow,c,d,_,_⟩ := read es i front pay active flag winner child pins demo wf wp pb pl
  have up : width C es (i+1)+front.length≤
      (body C es i front pay active flag winner child pins).base C es i := by
    change _≤width C es (i+1)+(body C es i front pay active flag winner child pins).code.length
    omega
  exact ⟨a,ha.trans_le up,hf.trans_le up,hw.mono up,d,hc.mono up,nw,c,nc⟩

/-- `Body.Words` of the assembled body from four facts about the front and the
payload interface. The record payload is needed only through `PayloadWords`. -/
theorem words (b : Bank C) (E : Engine C)
    (wf : WF (width C es (i+1)) front) (wp : WF (width C es (i+1)+front.length) pay)
    (ha : active<width C es (i+1)+front.length) (hf : flag<width C es (i+1)+front.length)
    (hw : Below (width C es (i+1)+front.length) winner)
    (hc : Below (width C es (i+1)+front.length) child)
    (pb : ∀ j, Below (width C es (i+1)+front.length+pay.length) (pins j))
    (pl : ∀ j, (pins j).length=AssembledBit.K C)
    (act : ∀ x, RecordRoot.admissible C es (i+1) x →
      (run (RecordRoot.state C es (i+1) x) (width C es (i+1)) front active=1 ↔
        (RecordDispatchLocal.picked E i x).isSome=true))
    (win : ∀ x, RecordRoot.admissible C es (i+1) x → ∀ w A,
      RecordDispatchLocal.picked E i x=some (w,A) →
      winner.map (run (RecordRoot.state C es (i+1) x) (width C es (i+1)) front)=List.ofFn w)
    (kid : ∀ x (hx : RecordRoot.admissible C es (i+1) x) w A,
      RecordDispatchLocal.picked E i x=some (w,A) →
      let v := run (RecordRoot.state C es (i+1) x) (width C es (i+1)) front
      let h := (Nat.div_lt_iff_lt_mul (AssembledBit.card_pos C i)).mpr hx.2
      let z : LocalRecordWords.Reg C i := Enum.equiv.symm ⟨x.2.2/card C i,h⟩
      let y := E.next i A z.2.1.1.1
      (v flag=1 ↔ fits y=true) ∧
      (fits y=true → input v child=RecordRoot.state C es i (y,x.2.1,x.2.2%card C i) ∧
        RecordRoot.admissible C es i (y,x.2.1,x.2.2%card C i)))
    (rec : PayloadWords b E es i (front++pay) pins) :
    Body.Words b E es i (body C es i front pay active flag winner child pins) := by
  intro x hx
  obtain ⟨_,_,_,_,_,pv,keep⟩ := read es i front pay active flag winner child pins x wf wp pb pl
  dsimp only at pv keep ⊢
  refine ⟨?_,?_⟩
  · change run _ _ _ active=1 ↔ _
    rw [keep active ha];exact act x hx
  intro w A pk
  obtain ⟨c1,c2⟩ := kid x hx w A pk
  refine ⟨fun _ => ?_,fun ht => ?_,?_,fun fy => ⟨?_,(c2 fy).2⟩⟩
  · change winner.map _=_
    exact (List.map_congr_left (fun j hj => keep j (hw j hj))).trans (win x hx w A pk)
  · have r := rec x hx w A pk x.2.1.2
    dsimp only at r
    rw [←ht] at r
    exact pv.trans r
  · change run _ _ _ flag=1 ↔ _
    rw [keep flag hf];exact c1
  · refine Eq.trans ?_ (c2 fy).1
    change input _ child=input _ child
    funext j
    unfold input
    by_cases hj : j<child.length
    · simp only [dite_eq_left hj];exact keep _ (hc _ (List.getElem_mem ..))
    · simp only [dite_eq_right hj]
end

end LinearQuerySynthesis.RandomSubcubic.RecordLevelBody

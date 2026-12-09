import LinearQuerySynthesis.Consistency.SubcubicWriter.W5w.MG6Size

/-!
* The side conditions of `generated` (`Scope`, `frontFits` and its three `2^Z` conditions) are
  discharged from the size majorant `lvl` (`lvl_bounds`, part 1).
* The allowance of `generated` is bounded term by term: `RecordCostOracle.publicBill ≤ pubB`
  (sizes of `A, N, R, Jt` from `AssembledBit.caps`), the decoder bill by `RecordCostPoly.polynomial`,
  the level bill by `bill_le` (each level: its body's cost, `localBill`, and the linking overhead of
  `RecordCostLedger.node`), the shell bill by `shellB`; the write cost adds `writeB`
  (`RecordCostGuarded.writing` through `generated`).
Every bound is the leaves' own costs plus `(lvl + 1)` times a polynomial in the small public sizes
`Z, W, K, A, D, Jt` (part 3 bounds these by the envelope).
-/
namespace LinearQuerySynthesis.RandomSubcubic.SubcubicFile
noncomputable section
open SLC Exec Gen WiredProduct WiredChain OracleRecords ComplexWireChain
open RecursiveSchedule RecordRoot RecordDispatchStage RecordLevelBody Exponent
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 8192

attribute [local instance] instQ

namespace G6

/-! ### Explicit bounds -/

/-- Bound of the two additions and two multiplications in `RecordCostOracle.publicBill`
(`addN`, `mulN`, `addN`, `mulN`). -/
def pubB (C : Config) : ℕ :=
  4*(AssembledBit.A C+2)^2+4*(2*AssembledBit.D C+3)^2+4*(AssembledBit.Jt C+2)^2+4*(AssembledBit.Jt C+6)^2

/-- Bound of one level of `RecordDispatchProgram.bill` beyond its body's cost. -/
def levB (C : Config) (Z L : ℕ) : ℕ :=
  (4*L+28*AssembledBit.W C+16*AssembledBit.K C+42)*(3*cB Z+3)

/-- Bound of `RecordCostShell.bill` (root pins, core link, parity). -/
def shellB (C : Config) (Z L : ℕ) : ℕ :=
  (L+1)*(AssembledBit.W C+6*AssembledBit.K C+20)*(3*cB Z+3)

/-- Bound of the writing overhead of `RecordCostGuarded.writing`. -/
def writeB (Z L : ℕ) : ℕ := (L+3*Z+6)*cB Z+L*ProductSerial.gateCharge (Z+3)

theorem size_le_of_le {a m : ℕ} (h : a ≤ 2^m) : a.size ≤ m+1 :=
  Nat.size_le.mpr (lt_of_le_of_lt h (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self m)))

theorem size_le_self (a : ℕ) : a.size ≤ a := Nat.size_le.mpr Nat.lt_two_pow_self

theorem publicBill_le (C : Config) [NeZero C.Q] :
    RecordCostOracle.publicBill (AssembledBit.K C) (AssembledBit.A C) (AssembledBit.N C)
      (AssembledBit.R C) (AssembledBit.Jt C) ≤ pubB C := by
  obtain ⟨-,hr,hs,hrb,-⟩ := AssembledBit.caps C
  have nb : AssembledBit.N C ≤ 2^(AssembledBit.D C) := (Nat.le_mul_of_pos_right _ hr).trans hs
  have a1 := size_le_self (AssembledBit.A C)
  have n1 := size_le_of_le nb
  have r1 := size_le_of_le hrb
  have j1 := size_le_self (AssembledBit.Jt C)
  have j2 := size_le_self (AssembledBit.Jt C+1)
  have s1 : (1:ℕ).size ≤ 1 := Nat.size_le.mpr (by norm_num)
  have s8 : (8:ℕ).size ≤ 4 := Nat.size_le.mpr (by norm_num)
  have t1 : 4*((AssembledBit.A C).size+(1:ℕ).size+1)^2 ≤ 4*(AssembledBit.A C+2)^2 :=
    Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (by omega) 2)
  have t2 : 4*((AssembledBit.N C).size+(AssembledBit.R C).size+1)^2 ≤ 4*(2*AssembledBit.D C+3)^2 :=
    Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (by omega) 2)
  have t3 : 4*((AssembledBit.Jt C).size+(1:ℕ).size+1)^2 ≤ 4*(AssembledBit.Jt C+2)^2 :=
    Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (by omega) 2)
  have t4 : 4*((AssembledBit.Jt C+1).size+(8:ℕ).size+1)^2 ≤ 4*(AssembledBit.Jt C+6)^2 :=
    Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (by omega) 2)
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add t1 t2) t3) t4

theorem shell_le (Z w K j m g L : ℕ) (hj : j ≤ L) (hm : m ≤ L) (hg : g ≤ L) :
    RecordCostShell.bill Z w K j m g ≤ (L+1)*(w+6*K+20)*(3*cB Z+3) := by
  have e1 : RecordCostShell.bill Z w K j m g ≤ RecordCostShell.bill Z w K L L L := by
    unfold RecordCostShell.bill RecordCostRootPins.overhead
    dsimp only
    gcongr
  refine e1.trans ?_
  unfold RecordCostShell.bill RecordCostRootPins.overhead
  dsimp only
  nlinarith [Nat.zero_le (L*w*cB Z), Nat.zero_le (L*K*cB Z), Nat.zero_le (L*cB Z), Nat.zero_le (L*w),
    Nat.zero_le (L*K), Nat.zero_le (w*cB Z), Nat.zero_le (K*cB Z), Nat.zero_le (cB Z), Nat.zero_le L,
    Nat.zero_le w, Nat.zero_le K]

theorem level_le (Z W K L Lj g m u : ℕ) (hL : Lj ≤ L) (hg : g ≤ L+4*W+11+6*K) (hm : m ≤ L) (hu : u ≤ L) :
    RecordDispatchProgram.localBill Z W K Lj + WiredChainEmit.overhead Z g m u K ≤
      (4*L+28*W+16*K+42)*(3*cB Z+3) := by
  have o := RecordCostLedger.node (Z:=Z) (g:=g) (m:=m) (u:=u) (w:=K)
  have o2 : (g+(m+u+1)+3*K+4)*(3*cB Z+3) ≤ (3*L+4*W+9*K+16)*(3*cB Z+3) :=
    Nat.mul_le_mul_right _ (by omega)
  have l1 : RecordDispatchProgram.localBill Z W K Lj ≤ (L+24*W+7*K+26)*(3*cB Z+3) := by
    unfold RecordDispatchProgram.localBill
    nlinarith [Nat.zero_le (cB Z), Nat.mul_le_mul_right (cB Z) hL]
  nlinarith

theorem gateCharge_mono {v v' : ℕ} (h : v ≤ v') :
    ProductSerial.gateCharge v ≤ ProductSerial.gateCharge v' := by
  unfold ProductSerial.gateCharge
  have c := cB_mono h
  have a : 2*v*(2*cB v+3) ≤ 2*v'*(2*cB v'+3) := Nat.mul_le_mul (by omega) (by omega)
  omega

/-- **The level bill** of `RecordDispatchProgram.generated`: the terminal's cost, each body's own
cost, and at most `levB` per level. -/
theorem bill_le {C : Config} [NeZero C.Q] (es : ℕ → ℕ) (body : ℕ → Cnt Body) (t : Cnt Circuit)
    (Z L : ℕ) : ∀ J' : ℕ,
    (∀ j<J', (body j).val.code.length ≤ L ∧
      (RecordDispatchProgram.gen C es body j).val.code.length ≤
        L+4*AssembledBit.W C+11+6*AssembledBit.K C ∧ width C es j ≤ L ∧
      count (width C es) (AssembledBit.K C) (fun i => (RecordDispatchProgram.gen C es body i).val) t.val j ≤ L) →
    RecordDispatchProgram.bill C Z es body t J' ≤
      t.cost+∑ i ∈ Finset.range J', (body i).cost+J'*levB C Z L := by
  intro J'
  induction J' with
  | zero => intro _; simp [RecordDispatchProgram.bill]
  | succ j ih =>
    intro h
    obtain ⟨h1,h2,h3,h4⟩ := h j (by omega)
    have prev := ih (fun i hi => h i (by omega))
    have lv := level_le Z (AssembledBit.W C) (AssembledBit.K C) L _ _ _ _ h1 h2 h3 h4
    change (body j).cost+RecordDispatchProgram.localBill Z (AssembledBit.W C) (AssembledBit.K C)
        (body j).val.code.length+RecordDispatchProgram.bill C Z es body t j+
      WiredChainEmit.overhead Z (RecordDispatchProgram.gen C es body j).val.code.length (width C es j)
        (count (width C es) (AssembledBit.K C) (fun i => (RecordDispatchProgram.gen C es body i).val) t.val j)
        (AssembledBit.K C) ≤ _
    have e : levB C Z L=(4*L+28*AssembledBit.W C+16*AssembledBit.K C+42)*(3*cB Z+3) := rfl
    rw [← e] at lv
    rw [Finset.sum_range_succ, Nat.succ_mul]
    omega

/-- The decoder front of the oracle generator has at most `4 + W + 132 W²` gates. -/
theorem front_length (C : Config) [NeZero C.Q] :
    (AssembledBit.front C).length ≤ 4+AssembledBit.W C+132*(AssembledBit.W C)^2 := by
  obtain ⟨hn,hr,hs,hrb,ht⟩ := AssembledBit.caps C
  have h := AddressKernel.spec (by unfold AssembledBit.D; omega : 0<AssembledBit.D C) (Nat.mul_pos hn hr) hr
    (by omega : 0<(AssembledBit.Jt C+1)*8) hs hrb ht (Nat.zero_le _)
  have sizes : (AddressKernel.gates (AssembledBit.D C) (AssembledBit.N C*AssembledBit.R C) (AssembledBit.R C)
      ((AssembledBit.Jt C+1)*8)).length ≤ RecordCostFront.maxG (AssembledBit.D C) := h.2.1
  unfold AssembledBit.front RawFields.front
  rw [List.length_cons, WiredProduct.length]
  have wp : (RawFields.pins (AssembledBit.K C) (AssembledBit.A C)
      (SignedDivision.width (AssembledBit.D C))).length = SignedDivision.width (AssembledBit.D C) := by
    simp [RawFields.pins]
  rw [wp]
  change _ ≤ 4+SignedDivision.width (AssembledBit.D C)+132*(SignedDivision.width (AssembledBit.D C))^2
  unfold RecordCostFront.maxG RecordCostAddress.W at sizes
  omega

/-! ### The core -/

section
variable {x : ℝ} (f : Fixed x) (cf S C₀ n p : ℕ)
  (X : ArrayAt (final C₀ n p) (final C₀ n p).J) (tape : Pipeline.SeedPrefix)

/-- **`generated` for the randomised file, with any counted leaves** (values: the level bodies,
the terminal circuit, the root pins), at any identifier width `Z` with `16 (lvl + 8) < 2^Z`: the
generated list is the gate list, the written file is its encoding, and the generation and writing
costs are the leaves' costs plus explicit polynomial overheads. -/
theorem core (fits : StageWidths.Fits (exponent C₀ n p (final C₀ n p).J) 2 X.get)
    (ct : ∀ i<(final C₀ n p).J, Certified (frame f cf S C₀ n p X tape i).F.K)
    (body : ℕ → Cnt Body) (hb : ∀ i, (body i).val=bodies (recipe f cf S C₀ n p X tape) i)
    (t : Cnt Circuit) (ht : t.val=terminal (recipe f cf S C₀ n p X tape))
    (rp : Cnt (List (RootPins.Pin (AssembledBit.W (final C₀ n p)))))
    (hr : rp.val=RecordRoot.rootPorts (AssembledBit.W (final C₀ n p)) (exponent C₀ n p (final C₀ n p).J) X)
    (Z : ℕ) (hZ : 16*(lvl f cf S C₀ n p X tape+8) < 2^Z) :
    let C := final C₀ n p
    let es := exponent C₀ n p
    let R := recipe f cf S C₀ n p X tape
    let L := lvl f cf S C₀ n p X tape
    let gs := RecordDispatchProgram.list C Z es body t rp
    let fl := RecordCostOracle.write (AssembledBit.K C) (AssembledBit.A C) gs
    let bnd := rp.cost+t.cost+∑ i ∈ Finset.range C.J, (body i).cost+pubB C+
      RecordCostPoly.work Z (AssembledBit.D C)+C.J*levB C Z L+shellB C Z L
    gs.val=gateList C es X (bodies R) (terminal R) ∧
    fl.val=(encoded C es X (bodies R) (terminal R)).val ∧
    gs.cost ≤ bnd ∧ fl.cost ≤ bnd+writeB Z L := by
  intro C es R L gs fl bnd
  have hB : (gateList C es X (bodies R) (terminal R)).length ≤ L ∧
      count (width C es) (AssembledBit.K C) (stages C es (bodies R)) (terminal R) C.J ≤ L ∧
      (∀ i<C.J, (bodies R i).code.length ≤ L) ∧
      (∀ i<C.J, (stages C es (bodies R) i).code.length ≤
        (bodies R i).code.length+4*(AssembledBit.W C)+2+(9+6*(AssembledBit.K C))) ∧
      (∀ i≤C.J, width C es i ≤ L) ∧
      4+AssembledBit.W C+132*(AssembledBit.W C)^2+2*AssembledBit.K C ≤ L ∧
      12*C.J ≤ L := lvl_bounds f cf S C₀ n p X tape fits ct
  obtain ⟨hG,hcnt,hbody,hstep,hwid,hsmall,hJ⟩ := hB
  have hb' : ∀ i, (body i).val=bodies R i := hb
  have ht' : t.val=terminal R := ht
  have hr' : rp.val=RecordRoot.rootPorts (AssembledBit.W C) (es C.J) X := hr
  have hZ' : 16*(L+8) < 2^Z := hZ
  clear hb ht hr hZ
  have hbs : (fun i => (body i).val)=bodies R := funext hb'
  have idn := GateCount.idn f
  obtain ⟨hl,hw⟩ := levels R ct idn rfl
  obtain ⟨htc,leaf⟩ := terminal_spec R
  have layout : ∀ i<C.J, Body.Layout C es i (body i).val := fun i hi => by rw [hb' i]; exact hl i hi
  have hz3 : 3 ≤ Z := by
    by_contra h
    have : 2^Z ≤ 2^2 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hAW : AssembledBit.A C < AssembledBit.W C := by
    unfold AssembledBit.W AssembledBit.D SignedDivision.width; omega
  have scope : RecordDispatchProgram.Scope C Z es body := by
    intro i hi
    rw [hb' i]
    have a := hbody i hi
    have b := hwid (i+1) (by omega)
    omega
  have frontFit : RecordCostFront.fit Z (AssembledBit.K C) (AssembledBit.A C) (AssembledBit.D C) := by
    unfold RecordCostFront.fit RecordCostFront.maxG
    change AssembledBit.K C+AssembledBit.A C+AssembledBit.W C+(2+132*(AssembledBit.W C)^2)+20<2^Z
    omega
  have genEq : ∀ j<C.J, (RecordDispatchProgram.gen C es body j).val=stages C es (bodies R) j := by
    intro j hj
    rw [(RecordDispatchProgram.gen_spec body es Z j hj (layout j hj) scope).1, hb' j]
    rfl
  have cntEq : ∀ i≤C.J, count (width C es) (AssembledBit.K C)
      (fun j => (RecordDispatchProgram.gen C es body j).val) t.val i=
      count (width C es) (AssembledBit.K C) (stages C es (bodies R)) (terminal R) i := by
    intro i hi
    rw [ht']
    exact count_congr _ _ _ i (fun j hj => genEq j (by omega))
  have cntLe : ∀ i≤C.J, count (width C es) (AssembledBit.K C)
      (fun j => (RecordDispatchProgram.gen C es body j).val) t.val i ≤ L := by
    intro i hi
    rw [cntEq i hi]
    exact (count_mono _ _ _ _ hi).trans hcnt
  have h1 : ∀ i≤C.J, width C es i+count (width C es) (AssembledBit.K C)
      (fun j => (RecordDispatchProgram.gen C es body j).val) t.val i<2^Z := by
    intro i hi
    have a := hwid i hi
    have b := cntLe i hi
    omega
  -- the core's length
  let b := GateBank.bank C (walk C₀ n p) R.lists R.perm
  let E := engine b (ExactQArr.fastKernel R.formula R.hk)
  have stepOK : ∀ i<C.J, StepOK (width C es (i+1)) (width C es i) (AssembledBit.K C)
      (RecordDispatchProgram.gen C es body i).val := by
    intro i hi
    rw [genEq i hi]
    exact ((bodies R i).assembled b E es i (hl i hi) (hw i hi)).1
  obtain ⟨-,-,coLen,-⟩ := WiredChainEmit.compile_spec (width C es) (RecordDispatchProgram.gen C es body) t
    (by have := Nat.pow_le_pow_right (by decide : 0<2) hz3; omega) (by rw [ht']; exact htc) stepOK h1
  have coLe : (RecordDispatchProgram.core C es body t).val.code.length ≤ L := by
    change (WiredChainEmit.compile (width C es) (RecordDispatchProgram.gen C es body) t C.J).val.code.length ≤ L
    rw [coLen]; exact cntLe C.J le_rfl
  have rpLen : rp.val.length=width C es C.J := by rw [hr']; exact RecordRoot.root_length ..
  have fl0 := front_length C
  have h2 : AssembledBit.K C+AssembledBit.A C+(AssembledBit.front C).length+AssembledBit.W C+rp.val.length+
      (RecordDispatchProgram.core C es body t).val.code.length+2*AssembledBit.K C+8<2^Z := by
    have a := hwid C.J le_rfl
    omega
  have hGL : (gateList C es X (fun i => (body i).val) t.val).length ≤ L := by
    rw [hbs, ht']; exact hG
  have h3 : AssembledBit.K C+AssembledBit.A C+(gateList C es X (fun i => (body i).val) t.val).length+1<2^Z := by
    omega
  have Gd := RecordDispatchProgram.generated (sch:=R.formula) (hk:=R.hk) b es X fits body t rp hr'
    (by rw [ht']; exact htc) layout Z hz3 scope frontFit h1 h2 h3 (by rw [ht']; exact leaf)
    (fun i hi => by
      show Body.Words b E es i (body i).val
      rw [hb' i]; exact hw i hi)
  obtain ⟨v1,c1,v2,c2,-⟩ := Gd
  rw [hbs, ht'] at v1 v2
  -- the allowance
  obtain ⟨-,-,hspan,hrb,htg⟩ := AssembledBit.caps C
  have pb := publicBill_le C
  have fb := RecordCostPoly.polynomial Z (AssembledBit.K C) (AssembledBit.A C) (AssembledBit.D C)
    (AssembledBit.N C*AssembledBit.R C) (AssembledBit.R C) ((AssembledBit.Jt C+1)*8) hspan hrb htg
  have bl := bill_le es body t Z L C.J (fun j hj => by
    refine ⟨(hb' j).symm ▸ hbody j hj, ?_, hwid j hj.le, cntLe j hj.le⟩
    rw [genEq j hj]
    have a := hstep j hj
    have c := hbody j hj
    omega)
  have sb := shell_le Z (AssembledBit.W C) (AssembledBit.K C) (AssembledBit.front C).length rp.val.length
    (RecordDispatchProgram.core C es body t).val.code.length L (by omega) (by rw [rpLen]; exact hwid C.J le_rfl) coLe
  have allow : RecordCostOracle.publicBill (AssembledBit.K C) (AssembledBit.A C) (AssembledBit.N C)
      (AssembledBit.R C) (AssembledBit.Jt C)+
      RecordCostFront.bill Z (AssembledBit.K C) (AssembledBit.A C) (AssembledBit.D C)
        (AssembledBit.N C*AssembledBit.R C) (AssembledBit.R C) ((AssembledBit.Jt C+1)*8)+rp.cost+
      RecordDispatchProgram.bill C Z es body t C.J+
      RecordCostShell.bill Z (AssembledBit.W C) (AssembledBit.K C) (AssembledBit.front C).length rp.val.length
        (RecordDispatchProgram.core C es body t).val.code.length ≤ bnd := by
    change _ ≤ rp.cost+t.cost+∑ i ∈ Finset.range C.J, (body i).cost+pubB C+
      RecordCostPoly.work Z (AssembledBit.D C)+C.J*levB C Z L+
      (L+1)*(AssembledBit.W C+6*AssembledBit.K C+20)*(3*cB Z+3)
    omega
  refine ⟨v1,v2,c1.trans allow,?_⟩
  -- the write cost
  have wid : EvaluateBit.width (AssembledBit.K C+AssembledBit.A C)
      (gateList C es X (fun i => (body i).val) t.val).length ≤ Z+3 := by
    unfold EvaluateBit.width
    have : Nat.clog 2 (AssembledBit.K C+AssembledBit.A C+(gateList C es X (fun i => (body i).val) t.val).length+1) ≤ Z :=
      Nat.clog_le_of_le_pow h3.le
    omega
  have gc := gateCharge_mono wid
  have w1 : ((gateList C es X (fun i => (body i).val) t.val).length+3*Z+6)*cB Z ≤ (L+3*Z+6)*cB Z :=
    Nat.mul_le_mul_right _ (by omega)
  have w2 : (gateList C es X (fun i => (body i).val) t.val).length*
      ProductSerial.gateCharge (EvaluateBit.width (AssembledBit.K C+AssembledBit.A C)
        (gateList C es X (fun i => (body i).val) t.val).length) ≤ L*ProductSerial.gateCharge (Z+3) :=
    Nat.mul_le_mul hGL gc
  change (RecordCostOracle.write (AssembledBit.K C) (AssembledBit.A C)
    (RecordDispatchProgram.list C Z es body t rp)).cost ≤ _
  unfold writeB
  omega

end
end G6
end
end LinearQuerySynthesis.RandomSubcubic.SubcubicFile


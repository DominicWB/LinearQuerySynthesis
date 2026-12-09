import LinearQuerySynthesis.Consistency.EmissionBound
import LinearQuerySynthesis.Consistency.SubcubicCounts.ColCountA
import LinearQuerySynthesis.Consistency.SubcubicSchedule

/-! Definitions and lemmas for `LinearQuerySynthesis.Consistency.SubcubicCounts.ColCount` (`leOfMul`, `cardSucc`, `cardMono`, `restEq`, `lowEq`, `scrEq`, ...). -/
namespace LinearQuerySynthesis.RandomSubcubic.ColCount
open SLC Exec OracleRecords WiredProduct RecordDispatchStage WiredChain ComplexFeedbackInput
open RecordColumn RecordColumn.Arrays ColumnWords ColumnSelect ColumnAdjoint RecordTerminalJobs
open ColumnKinds RecursiveSchedule RecordRoot RecordLevelBody ComplexWireChain
set_option synthInstance.maxSize 8192
attribute [-instance] Refined.instEnumPiFin
attribute [local instance] ColKinds.instQ

/-! ### Register counts and the address word -/

theorem leOfMul {a b : ℕ} (h : 0<a*b) : b ≤ a*b :=
  Nat.le_mul_of_pos_left b (Nat.pos_of_ne_zero (by rintro rfl; simp at h))

theorem cardSucc (C : Config) (i : ℕ) : card C (i+1)=
    ((dim C i+C.drop (i+1))+C.L)*Enum.card (RecordWordPermAddress.Rest C i)*card C i := rfl

theorem cardMono (C : Config) [NeZero C.Q] {i j : ℕ} (h : i ≤ j) : card C i ≤ card C j  := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.RandomSubcubic.RecordRoot.card_mono, *]

theorem restEq (C : Config) (i : ℕ) : Enum.card (RecordWordPermAddress.Rest C i)=
    (2^C.K*(2^C.K)^C.L)*((C.L+1)*dim C i)*Enum.card (WcT C.K₁ C.K₂ C.Q)*
      (Enum.card (Scr C.K₁ C.K₂ C.Q)*2) := rfl

theorem lowEq (C : Config) (i : ℕ) : WiredPhaseAddressIndex.low C i=
    Enum.card (Scr C.K₁ C.K₂ C.Q)*2*Enum.card (WcT C.K₁ C.K₂ C.Q)*((C.L+1)*dim C i) := rfl

theorem scrEq (K₁ K₂ Q : ℕ) : Enum.card (Scr K₁ K₂ Q)=
    Enum.card ((Fin K₁ → ZMod 2) × ((Fin K₂ → ZMod 2) × (Fin K₁ → ZMod 2)))*Q := rfl

/-- Below the top level, the divisors of the three field reads, the modulus `Q` and the divisor
of the phase quotient fit the address word `D`. -/
theorem caps (C : Config) [NeZero C.Q] {i : ℕ} (hJ : i+1 ≤ C.J) :
    FieldRead.Div.target C i ≤ 2^AssembledBit.D C ∧ FieldRead.Div.wct C i ≤ 2^AssembledBit.D C ∧
      C.Q ≤ 2^AssembledBit.D C ∧ WiredPhaseAddressIndex.divisor C i ≤ 2^AssembledBit.D C := by
  have hR : FieldRead.Div.target C i ≤ 2^AssembledBit.D C := by
    have h1 : card C i*Enum.card (RecordWordPermAddress.Rest C i) ≤ card C (i+1) := by
      rw [cardSucc]
      have hd : 1 ≤ (dim C i+C.drop (i+1))+C.L := by
        have : 1 ≤ dim C i := dimR_pos C.drop C.positive i
        omega
      calc card C i*Enum.card (RecordWordPermAddress.Rest C i)=
            1*Enum.card (RecordWordPermAddress.Rest C i)*card C i := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hd)
    exact h1.trans ((cardMono C hJ).trans (AssembledBit.caps C).2.2.2.1)
  have hc : 1 ≤ card C i := AssembledBit.card_pos C i
  have hQ : 1 ≤ C.Q := NeZero.pos C.Q
  have hpos : 0<card C (i+1) := AssembledBit.card_pos C (i+1)
  rw [cardSucc,restEq] at hpos
  have et : FieldRead.Div.target C i=card C i*((2^C.K*(2^C.K)^C.L)*((C.L+1)*dim C i)*
      Enum.card (WcT C.K₁ C.K₂ C.Q)*(Enum.card (Scr C.K₁ C.K₂ C.Q)*2)) := rfl
  have ew : FieldRead.Div.wct C i=card C i*(Enum.card (Scr C.K₁ C.K₂ C.Q)*2) := rfl
  have ed : WiredPhaseAddressIndex.divisor C i=card C i*WiredPhaseAddressIndex.low C i := rfl
  rw [lowEq] at ed
  have hR0 := hR
  rw [et] at hR
  rw [ew,ed]
  rw [scrEq] at hR hpos ⊢
  generalize card C i=c at hR hc hpos ⊢
  generalize Enum.card ((Fin C.K₁ → ZMod 2) × ((Fin C.K₂ → ZMod 2) × (Fin C.K₁ → ZMod 2)))=u at hR hpos ⊢
  generalize Enum.card (WcT C.K₁ C.K₂ C.Q)=w at hR hpos ⊢
  generalize 2^C.K*(2^C.K)^C.L=g at hR hpos ⊢
  generalize (C.L+1)*dim C i=l at hR hpos ⊢
  generalize ((dim C i+C.drop (i+1))+C.L)=t at hpos
  have hg : 1 ≤ g := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hpos
  have hl : 1 ≤ l := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hpos
  have hw : 1 ≤ w := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hpos
  have hu : 1 ≤ u := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hpos
  have hglw : 1 ≤ g*l*w := Nat.mul_le_mul (Nat.mul_le_mul hg hl) hw
  have a1 : c*(u*C.Q*2) ≤ c*(g*l*w*(u*C.Q*2)) :=
    Nat.mul_le_mul_left c (Nat.le_mul_of_pos_left _ hglw)
  have a3 : c*(u*C.Q*2*w*l) ≤ c*(g*l*w*(u*C.Q*2)) := by
    have e : g*l*w*(u*C.Q*2)=g*(u*C.Q*2*w*l) := by ring
    rw [e]; exact Nat.mul_le_mul_left c (Nat.le_mul_of_pos_left _ hg)
  have a2 : C.Q ≤ c*(u*C.Q*2) := by
    have b1 : C.Q ≤ u*C.Q := Nat.le_mul_of_pos_left _ hu
    have b2 : u*C.Q*2 ≤ c*(u*C.Q*2) := Nat.le_mul_of_pos_left _ hc
    omega
  exact ⟨hR0,a1.trans hR,a2.trans (a1.trans hR),a3.trans hR⟩

/-! ### Sizes and powers -/

theorem sizeLe {x a : ℕ} (h : x ≤ 2^a) : x.size ≤ a+1  := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.RandomSubcubic.EmissionBound.size_le2, *]

theorem clogLe (x : ℕ) : Nat.clog 2 (x+1) ≤ x.size := Nat.clog_le_of_le_pow (Nat.lt_size_self x)


theorem toS7 {S N a : ℕ} (hS : 1 ≤ S) (hN : 1 ≤ N) (ha : a ≤ 7) : S^a ≤ S^7*N^2 :=
  (Nat.pow_le_pow_right hS ha).trans (Nat.le_mul_of_pos_right _ (pow_pos hN 2))

theorem toS7N {S N a : ℕ} (hS : 1 ≤ S) (ha : a ≤ 7) : S^a*N ≤ S^7*N^2 :=
  Nat.mul_le_mul (Nat.pow_le_pow_right hS ha) sq_le

/-- The common majorant of the column part: index width, record fields, address and record word
widths, and the three word widths of the frame. -/
def maj (C : Config) (m ea va wa : ℕ) : ℕ :=
  m+C.L+C.K+C.K₁+C.K₂+C.Bbits+C.prec+C.zBits+C.rowBits+AssembledBit.D C+AssembledBit.W C+ea+va+wa+1

theorem tgt_le (C : Config) (i : ℕ) {m : ℕ} (hd : dim C (i+1) ≤ 2^m) :
    Enum.card (TgtT C i) ≤ 2^(m+C.L+1) := by
  have e : Enum.card (TgtT C i)=dim C (i+1)+C.L := rfl
  have h1 : 2^m ≤ 2^(m+C.L) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : C.L<2^C.L := Nat.lt_two_pow_self
  have h2 : 2^C.L ≤ 2^(m+C.L) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have e2 : 2^(m+C.L+1)=2*2^(m+C.L) := by rw [pow_succ]; ring
  omega

/-! ### The phase array -/

theorem arith_phase {S N W KL dv Wz L K s : ℕ} (hS : 1 ≤ S) (hN : 1 ≤ N) (hW : W ≤ S)
    (hKL : KL ≤ S^2) (hdv : dv ≤ S) (hWz : Wz ≤ 15*S) (hLK : L+K+2 ≤ 2*S) (hL1 : L+1 ≤ S)
    (hs : s ≤ N) :
    SignedDivision.width (max (max W KL) dv+1)+
        (2+42*(SignedDivision.width (max (max W KL) dv+1))^2)+1+
      ((L+1)*Wz+(2+32*Wz^2*(38*s*((L+1)+K+1)))+1) ≤ 600000*(S^7*N^2) := by
  have s2 : S ≤ S^2 := sq_le
  have h1 : 1 ≤ S^2 := Nat.one_le_pow _ _ hS
  have hd : max (max W KL) dv+1 ≤ 2*S^2 := by
    have := max_le (max_le (hW.trans s2) hKL) (hdv.trans s2)
    omega
  generalize max (max W KL) dv+1=d at hd ⊢
  have hw : SignedDivision.width d ≤ 23*S^2 := by unfold SignedDivision.width; omega
  generalize SignedDivision.width d=w at hw ⊢
  have a1 : 42*w^2 ≤ 42*(23*S^2)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hw 2)
  have e1 : 42*(23*S^2)^2=22218*S^4 := by ring
  have a2 : (L+1)*Wz ≤ S*(15*S) := Nat.mul_le_mul hL1 hWz
  have e2 : S*(15*S)=15*S^2 := by ring
  have a3 : 32*Wz^2*(38*s*((L+1)+K+1)) ≤ 32*(15*S)^2*(38*N*(2*S)) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 32 (Nat.pow_le_pow_left hWz 2))
      (Nat.mul_le_mul (Nat.mul_le_mul_left 38 hs) (by omega))
  have e3 : 32*(15*S)^2*(38*N*(2*S))=547200*(S^3*N) := by ring
  have m1 := toS7 (N:=N) hS hN (show 4 ≤ 7 by norm_num)
  have m2 := toS7N (N:=N) hS (show 3 ≤ 7 by norm_num)
  have m3 := toS7 (N:=N) hS hN (show 2 ≤ 7 by norm_num)
  omega

theorem phase_le (C : Config) [NeZero C.Q] (es : ℕ→ℕ) {i m ea va wa S : ℕ} (hJ : i+1 ≤ C.J)
    (hd : dim C (i+1) ≤ 2^m) (hS : maj C m ea va wa ≤ S) :
    (phS C es i 0).cap ≤ 600000*(S^7*(2^m)^2) := by
  have e : (phS C es i 0).cap=
      SignedDivision.width (max (max (AssembledBit.W C) (C.K*(C.L+1)))
          (WiredPhaseAddressIndex.divisor C i).size+1)+
        (2+42*(SignedDivision.width (max (max (AssembledBit.W C) (C.K*(C.L+1)))
          (WiredPhaseAddressIndex.divisor C i).size+1))^2)+1+
      ((C.L+1)*((C.L+2).size+2*C.K+3*C.zBits+10)+
        (2+32*((C.L+2).size+2*C.K+3*C.zBits+10)^2*(38*C.drop (i+1)*((C.L+1)+C.K+1)))+1) := rfl
  rw [e]
  unfold maj at hS
  have hdv := sizeLe (caps C hJ).2.2.2
  have hs : C.drop (i+1) ≤ 2^m := by
    have : dim C (i+1)=dim C i+C.drop (i+1) := rfl
    omega
  have hWz : (C.L+2).size+2*C.K+3*C.zBits+10 ≤ 15*S := by have := _root_.LinearQuerySynthesis.Exec.size_le_self' (C.L+2); omega
  have hKL : C.K*(C.L+1) ≤ S^2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
  exact arith_phase (by omega) Nat.one_le_two_pow (by omega) hKL (by omega) hWz (by omega) (by omega) hs

/-! ### The field reads and the clamp -/

theorem read_le {U D M S : ℕ} (hS : 1 ≤ S) (hU : U ≤ 2*S) (hD : D.size ≤ 2*S) (hM : M.size ≤ 2*S) :
    FieldRead.cost U D M ≤ 92100*S^2 := by
  have hb : FieldRead.bits U D M ≤ 2*S := max_le hU (max_le hD hM)
  unfold FieldRead.cost SignedDivision.width
  generalize FieldRead.bits U D M=b at hb ⊢
  have a : 174*(11*b+1)^2 ≤ 174*(23*S)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
  have e : 174*(23*S)^2=92046*S^2 := by ring
  have s2 : S ≤ S^2 := sq_le
  omega

theorem reads_le (C : Config) [NeZero C.Q] {i m ea va wa S : ℕ} (hJ : i+1 ≤ C.J)
    (hd : dim C (i+1) ≤ 2^m) (hS : maj C m ea va wa ≤ S) :
    FieldRead.cost (AssembledBit.W C) (FieldRead.Div.target C i) (Enum.card (TgtT C i)) ≤ 92100*S^2 ∧
    FieldRead.cost (AssembledBit.W C) (FieldRead.Div.wct C i) C.Q ≤ 92100*S^2 ∧
    FieldRead.cost (AssembledBit.W C) (lDiv C i) (2^C.K₁) ≤ 92100*S^2 := by
  unfold maj at hS
  obtain ⟨h1,h2,h3,-⟩ := caps C hJ
  have ht := sizeLe (tgt_le C i hd)
  have hl : lDiv C i ≤ 2^(AssembledBit.D C+AssembledBit.D C+C.K₂+C.K₁) :=
    calc lDiv C i=(FieldRead.Div.wct C i*C.Q)*(2^C.K₂*2^C.K₁) := rfl
      _ ≤ (2^AssembledBit.D C*2^AssembledBit.D C)*(2^C.K₂*2^C.K₁) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul h2 h3)
      _ = _ := by rw [pow_add,pow_add,pow_add]; ring
  have hk : (2^C.K₁).size ≤ C.K₁+1 := sizeLe le_rfl
  have s1 := sizeLe h1
  have s2 := sizeLe h2
  have s3 := sizeLe h3
  have s4 := sizeLe hl
  exact ⟨read_le (by omega) (by omega) (by omega) (by omega),read_le (by omega) (by omega) (by omega)
    (by omega),read_le (by omega) (by omega) (by omega) (by omega)⟩

theorem clamp_le (C : Config) [NeZero C.Q] {i m ea va wa S : ℕ} (hJ : i+1 ≤ C.J)
    (hd : dim C (i+1) ≤ 2^m) (hS : maj C m ea va wa ≤ S) : (clO C i).size ≤ 8700*S^2 := by
  unfold maj at hS
  have h3 := (caps C hJ).2.2.1
  have ht := tgt_le C i hd
  have hx : Enum.card (TgtT C i)+C.Q+2^C.K₁ ≤ 2^(S+2) := by
    have a1 : 2^(m+C.L+1) ≤ 2^S := Nat.pow_le_pow_right (by norm_num) (by omega)
    have a2 : 2^(AssembledBit.D C) ≤ 2^S := Nat.pow_le_pow_right (by norm_num) (by omega)
    have a3 : 2^C.K₁ ≤ 2^S := Nat.pow_le_pow_right (by norm_num) (by omega)
    have e : 2^(S+2)=4*2^S := by rw [pow_add]; ring
    omega
  have hM : selM C i ≤ S+3 := sizeLe hx
  have hks : dim C i+C.drop (i+1) ≤ 2^(selM C i) := by
    have h0 : Enum.card (TgtT C i)+C.Q+2^C.K₁<2^(selM C i) := Nat.lt_size_self _
    have e : Enum.card (TgtT C i)=dim C i+C.drop (i+1)+C.L := rfl
    have p1 : 1 ≤ 2^C.K₁ := Nat.one_le_two_pow
    omega
  have h := clamp_size (dim C i) (C.drop (i+1)) (selM C i) hks
  have a : (selM C i+2)^2 ≤ (6*S)^2 := Nat.pow_le_pow_left (by omega) 2
  have e : (6*S)^2=36*S^2 := by ring
  have s2 : S ≤ S^2 := sq_le
  show (clampOp (dim C i) (C.drop (i+1)) (selM C i) (selM C i+2)).size ≤ _
  omega

/-! ## Section definitions (`plan_le`) -/

theorem plan_le (C : Config) [NeZero C.Q] {i m ea va wa S d : ℕ} (hJ : i+1 ≤ C.J)
    (hd : dim C (i+1) ≤ 2^m) (hS : maj C m ea va wa ≤ S) (G : Plan (shp C i ea) d)
    (e1 : G.n=(C.drop (i+1)).size) (e2 : G.L=C.L) (e3 : G.Q=C.Q) (e4 : G.ea=ea)
    (e5 : G.ez=C.zBits) (e6 : G.va=va) (e7 : G.vz=1) (e8 : G.prec=C.prec) (e9 : G.bB=C.Bbits)
    (e10 : G.K₁=C.K₁) (e11 : G.K₂=C.K₂) :
    G.size ≤ 294400000000000000*(S^7*(2^m)^2) := by
  unfold maj at hS
  have h3 := (caps C hJ).2.2.1
  have hs : C.drop (i+1) ≤ 2^m := by
    have : dim C (i+1)=dim C i+C.drop (i+1) := rfl
    omega
  have hk : dim C i ≤ 2^m := by
    have : dim C (i+1)=dim C i+C.drop (i+1) := rfl
    omega
  have hq := sizeLe h3
  have hDk : RecordColumnMass.dim C.L (dim C i) ≤ 2^(C.L+m) := by
    show (C.L+1)*dim C i ≤ _
    rw [pow_add]; exact Nat.mul_le_mul Nat.lt_two_pow_self hk
  have c1 := sizeLe hDk
  have c2 := clogLe (RecordColumnMass.dim C.L (dim C i))
  have c3 := clogLe C.Q
  have c4 := sizeLe hs
  have h := size_le G (T:=2*S) (N:=2^m) (by omega) Nat.one_le_two_pow (by rw [e1]; omega)
    (by rw [e2]; omega) (by rw [e4]; omega) (by rw [e5]; omega) (show C.rowBits ≤ 2*S by omega)
    (by rw [e6]; omega) (by rw [e7]; omega) (by rw [e8]; omega) (by rw [e9]; omega)
    (by rw [e10]; omega) (by rw [e11]; omega) (by rw [e3]; omega) (by rw [e3]; omega)
    (by show Nat.clog 2 (RecordColumnMass.dim G.L (dim C i)+1) ≤ 2*S
        rw [e2]; omega)
    (by show (RecordColumnMass.dim G.L (dim C i)).size ≤ 2*S
        rw [e2]; omega) hs hk
  have e : (2*S)^7*(2^m)^2=128*(S^7*(2^m)^2) := by ring
  omega

/-!  ### The kept/padded block -/

theorem block_le (C : Config) [NeZero C.Q] {i m ea va wa S : ℕ} (hJ : i+1 ≤ C.J)
    (hd : dim C (i+1) ≤ 2^m) (hS : maj C m ea va wa ≤ S) :
    RecordColumnKept.blockCost C i ≤ 2300000000000000*(S^7*(2^m)^2) := by
  obtain ⟨r0,r1,r2⟩ := reads_le C hJ hd hS
  unfold maj at hS
  have h3 := (caps C hJ).2.2.1
  have hk : dim C i ≤ 2^m := by
    have : dim C (i+1)=dim C i+C.drop (i+1) := rfl
    omega
  have hN : 1 ≤ 2^m := Nat.one_le_two_pow
  have hdd : RecordColumnKept.dd C i ≤ S*2^m := by
    show (C.L+1)*dim C i ≤ _
    exact Nat.mul_le_mul (by omega) hk
  have hA : RecordColumnKept.bigA C i ≤ 2^(S+3) := by
    unfold RecordColumnKept.bigA
    have a1 : C.Q ≤ 2^S := h3.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    have a2 : 2^C.K₁ ≤ 2^S := Nat.pow_le_pow_right (by norm_num) (by omega)
    have a3 : 2^C.Bbits ≤ 2^S := Nat.pow_le_pow_right (by norm_num) (by omega)
    have a4 : RecordColumnKept.dd C i ≤ 2^S := by
      show (C.L+1)*dim C i ≤ _
      calc (C.L+1)*dim C i ≤ 2^C.L*2^m := Nat.mul_le_mul Nat.lt_two_pow_self hk
        _ = 2^(C.L+m) := by rw [pow_add]
        _ ≤ 2^S := Nat.pow_le_pow_right (by norm_num) (by omega)
    have a5 : dim C i+C.drop (i+1)+C.L ≤ 2^S := by
      have := tgt_le C i hd
      have e : Enum.card (TgtT C i)=dim C i+C.drop (i+1)+C.L := rfl
      have : 2^(m+C.L+1) ≤ 2^S := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have a6 : 1 ≤ 2^S := Nat.one_le_two_pow
    have e : 2^(S+3)=8*2^S := by rw [pow_add]; ring
    omega
  have haa : RecordColumnKept.aa C i ≤ 6*S := by
    unfold RecordColumnKept.aa
    have := sizeLe hA
    omega
  have hWL : RecordColumnKept.WL C i ≤ 6604*S := by
    unfold RecordColumnKept.WL RecordTerminalPayload.width
    omega
  have er : RecordRowKinds.readCost (AssembledBit.W C) (RecordColumnKept.divs C i)
      (RecordColumnKept.mods C i) 3=
      0+FieldRead.cost (AssembledBit.W C) (FieldRead.Div.target C i) (Enum.card (TgtT C i))+
        FieldRead.cost (AssembledBit.W C) (FieldRead.Div.wct C i) C.Q+
        FieldRead.cost (AssembledBit.W C) (lDiv C i) (2^C.K₁) := rfl
  have mid : 3*RecordColumnKept.WL C i+
      (2+6*(RecordColumnKept.WL C i)^2*(7*(4*RecordColumnKept.dd C i+6)))+1 ≤
      18317402535*(S^3*2^m) := by
    have hX : 7*(4*RecordColumnKept.dd C i+6) ≤ 70*(S*2^m) := by
      have : 1*1 ≤ S*2^m := Nat.mul_le_mul (by omega) hN
      omega
    have b : 6*(RecordColumnKept.WL C i)^2*(7*(4*RecordColumnKept.dd C i+6)) ≤
        6*(6604*S)^2*(70*(S*2^m)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 6 (Nat.pow_le_pow_left hWL 2)) hX
    have e : 6*(6604*S)^2*(70*(S*2^m))=18317382720*(S^3*2^m) := by ring
    have c : S ≤ S^3*2^m :=
      (Nat.le_self_pow (by norm_num) S).trans (Nat.le_mul_of_pos_right _ hN)
    omega
  have pub := (pub_le_port (RecordColumnKept.dd C i) (RecordColumnKept.aa C i) C.K₁ C.K₂).trans
    (port_le (T:=S) (N:=2^m) (by omega) hN (by have : S ≤ S^2 := sq_le; omega) (by omega)
      (by omega) (by omega))
  unfold RecordColumnKept.blockCost
  rw [er]
  have m1 := toS7 (N:=2^m) (show 1 ≤ S by omega) hN (show 2 ≤ 7 by norm_num)
  have m2 := toS7N (N:=2^m) (show 1 ≤ S by omega) (show 3 ≤ 7 by norm_num)
  have m3 := toS7N (N:=2^m) (show 1 ≤ S by omega) (show 5 ≤ 7 by norm_num)
  omega

/-! ### The column budget -/

/-- **The column budget is `N^2 poly`** at any level below the top, for any word widths. -/
theorem colCost_le (C : Config) [NeZero C.Q] (es : ℕ→ℕ) {i m ea va wa S : ℕ} (hJ : i+1 ≤ C.J)
    (hd : dim C (i+1) ≤ 2^m) (hS : maj C m ea va wa ≤ S) :
    colCost C es i ea va wa (RecordColumnKept.blockCost C i) ≤ 600000000000000000*(S^7*(2^m)^2) := by
  have a := phase_le C es hJ hd hS
  obtain ⟨r0,r1,r2⟩ := reads_le C hJ hd hS
  have c := clamp_le C hJ hd hS
  have p0 := plan_le C hJ hd hS (pl₀ C es i (Equiv.refl _) ea va (fun _ _ _ => []) 0)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have p1 := plan_le C hJ hd hS (pl₁ C es i (Equiv.refl _) ea va wa (fun _ _ _ => []) 0)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have b := block_le C hJ hd hS
  unfold maj at hS
  have ng := negCost_le (T:=S) (N:=2^m) (d:=dim C (i+1)) (W:=wa) (by omega) hd (by omega)
  have hN : 1 ≤ 2^m := Nat.one_le_two_pow
  have m1 := toS7 (N:=2^m) (show 1 ≤ S by omega) hN (show 2 ≤ 7 by norm_num)
  have m0 : S^2*(2^m)^2 ≤ S^7*(2^m)^2 :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (show 1 ≤ S by omega) (by norm_num))
  have m4 : S ≤ S^2 := sq_le
  have eK : AssembledBit.K C=C.K₁+C.K₂ := rfl
  unfold colCost
  omega

/-! ### Every frame of the scheduled configuration -/

/-- The polynomial majorant of the scheduled configuration (record fields, address and record word
widths, and the schedule constants `U`, `G` bounding the frame's word widths). -/
noncomputable def Sc (C₀ n p : ℕ) : ℕ :=
  1+n+(final C₀ n p).L+(final C₀ n p).K+(final C₀ n p).K₁+(final C₀ n p).K₂+(final C₀ n p).Bbits+
    (final C₀ n p).prec+(final C₀ n p).zBits+(final C₀ n p).rowBits+AssembledBit.D (final C₀ n p)+
    AssembledBit.W (final C₀ n p)+7*(ComplexStageSchedule.U n p+ComplexStageSchedule.G C₀ n)

/-- **The column budget of every frame is `N^2 poly`**: any recipe, any sampled lists, every level
`i < J`, no certificate. -/
theorem cost_le {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p)) (hi : i<H.C.J) :
    ColKinds.cost H ≤ 600000000000000000*(Sc C₀ n p^7*(2^n)^2) := by
  have hi' : i<PublicDepth.levels n := hi
  have B := (ComplexStageSchedule.scheduled C₀ n p i hi').1
  have hb : (final C₀ n p).mixBits i ≤ ComplexStageSchedule.U n p+ComplexStageSchedule.G C₀ n :=
    B.eMixed
  have hv : (ComplexStageSchedule.shape C₀ n p i).vSlot ≤
      3*ComplexStageSchedule.U n p+3*ComplexStageSchedule.G C₀ n := B.vSlot
  have hd : dim (final C₀ n p) (i+1) ≤ 2^n := SubcubicFile.dim_le (j:=i+1) hi
  have hS : maj (final C₀ n p) n ((final C₀ n p).mixBits i) (ComplexStageSchedule.shape C₀ n p i).vSlot
      (ComplexStageSchedule.shape C₀ n p i).vSlot ≤ Sc C₀ n p := by
    unfold maj Sc
    omega
  exact colCost_le (final C₀ n p) (RecordRoot.exponent C₀ n p) hi hd hS

theorem Sc_polyN (C₀ : ℕ) : SubcubicFile.PolyN (fun n p _ => Sc C₀ n p) := by
  obtain ⟨-,hK2,-,hD,hW,-⟩ := SubcubicFile.words_polyN C₀
  obtain ⟨hL,hK,hK1,hB,hP,hR,hZ⟩ := SubcubicFile.fields_polyN C₀
  exact ((((((((((((((SubcubicFile.PolyN.const 1).add SubcubicFile.PolyN.var_n).add hL).add hK).add
    hK1).add hK2).add hB).add hP).add hZ).add hR).add hD).add hW).add
    ((SubcubicFile.PolyN.const 7).mul (SubcubicFile.U_polyN.add (SubcubicFile.G_polyN C₀))))).mono
    fun _ _ _ => le_rfl

/--
 One constant pair for every frame
of `final C₀ n p` (any recipe and lists, hence every tape, legal or not) and every level `i < J`,
without the certificate: `(ColKinds.cost H: ℝ) ≤ K (2^n)^2 (1+n+p+r)^c`.
-/
theorem cost_quad (C₀ : ℕ) : ∃ (K : ℝ) (c : ℕ), ∀ (n p r i : ℕ)
    (H : ChildFrame C₀ n p i (final C₀ n p)), i<H.C.J →
    ((ColKinds.cost H : ℕ) : ℝ) ≤ K*((2:ℝ)^n)^2*(((1+n+p+r : ℕ):ℝ))^c := by
  obtain ⟨K,c,h⟩ := (SubcubicFile.PolyN.const 600000000000000000).mul ((Sc_polyN C₀).pow 7)
  refine ⟨K,c,fun n p r i H hi => ?_⟩
  have a := cost_le H hi
  have b : 600000000000000000*Sc C₀ n p^7 ≤ K*(1+n+p+r)^c := h n p r
  have c' : 600000000000000000*(Sc C₀ n p^7*(2^n)^2) ≤ K*(1+n+p+r)^c*(2^n)^2 := by
    rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ b
  have d := a.trans c'
  calc ((ColKinds.cost H : ℕ) : ℝ) ≤ ((K*(1+n+p+r)^c*(2^n)^2 : ℕ) : ℝ) := by exact_mod_cast d
    _ = (K:ℝ)*((2:ℝ)^n)^2*(((1+n+p+r : ℕ):ℝ))^c := by push_cast; ring

end LinearQuerySynthesis.RandomSubcubic.ColCount

import LinearQuerySynthesis.Consistency.SubcubicCounts.ColCount
import LinearQuerySynthesis.Consistency.SubcubicCounts.Payload
import LinearQuerySynthesis.Consistency.SubcubicSchedule

/-! Definitions and lemmas for `LinearQuerySynthesis.Consistency.SubcubicCounts.PayCount` (`pc_readCost`, `pc_fieldCost`, `pc_permCost`, `pc_rowArith`, `pc_rowCost`, `pc_permD`, ...). -/
namespace LinearQuerySynthesis.RandomSubcubic.SubcubicFile
noncomputable section
open SLC Exec Gen WiredProduct WiredChain OracleRecords ComplexWireChain
open RecursiveSchedule RecordRoot RecordDispatchStage RecordLevelBody Exponent RecordPayload
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 8192

attribute [local instance] instQ
/-  As in `FieldRead`: the package's registers use `Enum.instPi`. -/
attribute [-instance] Refined.instEnumPiFin

namespace PayCount

/-! ### Arithmetic -/



theorem pc_readCost (U : ℕ) (D M : ℕ → ℕ) (c : ℕ) :
    ∀ m, (∀ j<m, FieldRead.cost U (D j) (M j) ≤ c) → RecordRowKinds.readCost U D M m ≤ m*c
  | 0, _ => by simp [RecordRowKinds.readCost]
  | m+1, h => by
    have ih := pc_readCost U D M c m (fun j hj => h j (by omega))
    have hm := h m (by omega)
    have e : (m+1)*c=m*c+c := by ring
    show RecordRowKinds.readCost U D M m+FieldRead.cost U (D m) (M m) ≤ (m+1)*c
    omega

theorem pc_fieldCost (U D M β : ℕ) (h : FieldRead.bits U D M ≤ β) :
    FieldRead.cost U D M ≤ 2*(11*β+1)+6+174*(11*β+1)^2 := by
  unfold FieldRead.cost SignedDivision.width
  gcongr

theorem pc_permCost (C : Config) (es : ℕ→ℕ) (i δ : ℕ) (h : (PermKinds.layout C es i 0 false).d ≤ δ) :
    PermKinds.cost C es i ≤ 2*((11*δ+1)+(2+42*(11*δ+1)^2)+1+((2*δ+8)+(2+144*(2*δ+8)^2)+1)) := by
  unfold PermKinds.cost RecordWordPermAddress.Layout.cost SignedDivision.width FrontPermutation.width
  gcongr

/-- The row circuit's budget, as a polynomial in the word width `w`, the labels and the fields:
quadratic in the row labels `s, k ≤ x`, so at most `16000 b^5 x^2`. -/
theorem pc_rowArith (w L s k K1 K2 b x : ℕ) (hb : 1 ≤ b) (hx : 1 ≤ x) (hw : w ≤ b) (hL : L ≤ b)
    (h1 : K1 ≤ b) (h2 : K2 ≤ b) (hs : s ≤ x) (hk : k ≤ x) :
    (L+2)*w+((2+6*w^2*((L+2+L*(7*L+s*(L+4)+3)+s+1)*(5*L+3*s+24)))+((3+s+(K1+K2+0+1))*w+
      ((2+6*w^2*((15+L+2*(k+s+L+1)+2*(k+s+L)+9)*(11*L+3*(k+s+L)+s+30)))+1)+1))+1 ≤
    16000*(b^5*x^2) := by
  obtain ⟨y,hy⟩ : ∃ y, y=b*x := ⟨_,rfl⟩
  have hby : b ≤ y := hy ▸ Nat.le_mul_of_pos_right b hx
  have hxy : x ≤ y := hy ▸ Nat.le_mul_of_pos_left x hb
  have hyy : y ≤ b*y := Nat.le_mul_of_pos_left y hb
  have e1 : s*(L+4) ≤ 5*y := by
    have a := Nat.mul_le_mul hs (Nat.add_le_add_right hL 4)
    have e : x*(b+4)=y+4*x := by rw [hy]; ring
    omega
  have e2 : L*(7*L+s*(L+4)+3) ≤ b*(15*y) := Nat.mul_le_mul hL (by omega)
  have e2' : b*(15*y)=15*(b*y) := by ring
  have nQ : L+2+L*(7*L+s*(L+4)+3)+s+1 ≤ 20*(b*y) := by omega
  have f2 : 5*L+3*s+24 ≤ 32*y := by omega
  have ww : w^2 ≤ b^2 := Nat.pow_le_pow_left hw 2
  have pF : 6*w^2*((L+2+L*(7*L+s*(L+4)+3)+s+1)*(5*L+3*s+24)) ≤ 3840*(b^3*y^2) :=
    calc _ ≤ 6*b^2*((20*(b*y))*(32*y)) := Nat.mul_le_mul (Nat.mul_le_mul_left 6 ww) (Nat.mul_le_mul nQ f2)
      _ = 3840*(b^3*y^2) := by ring
  have nP : 15+L+2*(k+s+L+1)+2*(k+s+L)+9 ≤ 39*y := by omega
  have g2 : 11*L+3*(k+s+L)+s+30 ≤ 51*y := by omega
  have pD : 6*w^2*((15+L+2*(k+s+L+1)+2*(k+s+L)+9)*(11*L+3*(k+s+L)+s+30)) ≤ 11934*(b^2*y^2) :=
    calc _ ≤ 6*b^2*((39*y)*(51*y)) := Nat.mul_le_mul (Nat.mul_le_mul_left 6 ww) (Nat.mul_le_mul nP g2)
      _ = 11934*(b^2*y^2) := by ring
  have pO : (3+s+(K1+K2+0+1))*w ≤ 7*(b*y) :=
    calc _ ≤ (7*y)*b := Nat.mul_le_mul (by omega) hw
      _ = 7*(b*y) := by ring
  have pR : (L+2)*w ≤ 3*(b*b) :=
    calc _ ≤ (3*b)*b := Nat.mul_le_mul (by omega) hw
      _ = 3*(b*b) := by ring
  have b3 : b^2 ≤ b^3 := Nat.pow_le_pow_right hb (by norm_num)
  have y2 : 1 ≤ y^2 := Nat.one_le_pow _ _ (by omega)
  have m1 : b^2*y^2 ≤ b^3*y^2 := Nat.mul_le_mul_right _ b3
  have m2 : b*y ≤ b^3*y^2 := Nat.mul_le_mul ((Nat.le_self_pow (by norm_num) b).trans b3)
    (Nat.le_self_pow (by norm_num) y)
  have m3 : b*b ≤ b^3*y^2 := by
    have e : b*b=b^2 := (pow_two b).symm
    rw [e]; exact (Nat.le_mul_of_pos_right _ y2).trans m1
  have m4 : 1 ≤ b^3*y^2 := Nat.mul_le_mul (Nat.one_le_pow _ _ hb) y2
  have fin : b^3*y^2=b^5*x^2 := by rw [hy]; ring
  omega

/-- The budget of the row circuit of level `i`, through `pc_rowArith`. -/
theorem pc_rowCost (C : Config) (i qQ b x : ℕ) (hb : 1 ≤ b) (hx : 1 ≤ x)
    (hw : RecordRowKinds.W C i qQ ≤ b) (hL : C.L ≤ b) (h1 : C.K₁ ≤ b) (h2 : C.K₂ ≤ b)
    (hs : C.drop (i+1) ≤ x) (hk : dim C i ≤ x) :
    RecordRowKinds.cost C i qQ ≤ 16000*(b^5*x^2) :=
  pc_rowArith (RecordRowKinds.W C i qQ) C.L (C.drop (i+1)) (dim C i) C.K₁ C.K₂ b x hb hx hw hL h1 h2 hs hk

/-- The word width of a permutation read. -/
theorem pc_permD (C : Config) (es : ℕ→ℕ) (i : ℕ) : (PermKinds.layout C es i 0 false).d=
    max (max (AssembledBit.W C) (RecordWordPermAddress.divr C i).size)
      (max C.K₁ (dim C i+C.drop (i+1)).size)+1 := rfl

theorem pc_dArith (w dv k1 ds T D n : ℕ) (hw : w ≤ T) (hD : D ≤ T) (hK : k1 ≤ T) (hn : n ≤ T)
    (h1 : 1 ≤ T) (s1 : dv ≤ D+1) (s2 : ds ≤ n+1) : max (max w dv) (max k1 ds)+1 ≤ 6*T := by
  omega

/-! ### Register counts of a configuration -/


theorem pc_restCard (C : Config) (i : ℕ) :
    Enum.card (RecordWordPermAddress.Rest C i)=2^C.K*((2^C.K)^C.L*WiredPhaseAddressIndex.low C i) := by
  have e1 : Enum.card (RecordWordPermAddress.Rest C i)=(2^C.K*(2^C.K)^C.L)*((C.L+1)*dim C i)*
      Enum.card (WcT C.K₁ C.K₂ C.Q)*(Enum.card (Scr C.K₁ C.K₂ C.Q)*2) := rfl
  have e2 : WiredPhaseAddressIndex.low C i=Enum.card (Scr C.K₁ C.K₂ C.Q)*2*
      Enum.card (WcT C.K₁ C.K₂ C.Q)*((C.L+1)*dim C i) := rfl
  rw [e1,e2]; ring

theorem pc_restPos (C : Config) [NeZero C.Q] (i : ℕ) : 0<Enum.card (RecordWordPermAddress.Rest C i) := by
  have h := AssembledBit.card_pos C (i+1)
  rw [_root_.LinearQuerySynthesis.RandomSubcubic.ColCount.cardSucc] at h
  exact Nat.pos_of_ne_zero fun h0 => by rw [h0] at h; simp at h

theorem pc_cardLeSucc (C : Config) [NeZero C.Q] (j : ℕ) : card C j ≤ card C (j+1) := by
  have h := AssembledBit.card_pos C (j+1)
  rw [_root_.LinearQuerySynthesis.RandomSubcubic.ColCount.cardSucc] at h ⊢
  exact _root_.LinearQuerySynthesis.RandomSubcubic.ColCount.leOfMul h

theorem pc_cardMono (C : Config) [NeZero C.Q] {i j : ℕ} (h : i ≤ j) : card C i ≤ card C j  := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.RandomSubcubic.RecordRoot.card_mono, *]

theorem pc_divrLeCard (C : Config) (i : ℕ) : RecordWordPermAddress.divr C i ≤ card C (i+1) := by
  have hd : 1 ≤ dim C i := dimR_pos C.drop C.positive i
  rw [_root_.LinearQuerySynthesis.RandomSubcubic.ColCount.cardSucc]
  show card C i*Enum.card (RecordWordPermAddress.Rest C i) ≤ _
  calc card C i*Enum.card (RecordWordPermAddress.Rest C i)=
        1*Enum.card (RecordWordPermAddress.Rest C i)*card C i := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))

/-- Below the top level, the divisor of a permutation read fits the address word `D`. -/
theorem pc_divrLeD (C : Config) [NeZero C.Q] {i : ℕ} (hJ : i+1 ≤ C.J) :
    RecordWordPermAddress.divr C i ≤ 2^(AssembledBit.D C) :=
  (pc_divrLeCard C i).trans ((pc_cardMono C hJ).trans (AssembledBit.caps C).2.2.2.1)

theorem pc_lowLeDivr (C : Config) [NeZero C.Q] (i : ℕ) :
    WiredPhaseAddressIndex.low C i ≤ RecordWordPermAddress.divr C i := by
  rw [show RecordWordPermAddress.divr C i=card C i*Enum.card (RecordWordPermAddress.Rest C i) from rfl,
    pc_restCard]
  have h1 : 1 ≤ card C i := AssembledBit.card_pos C i
  have h2 : 1 ≤ 2^C.K*(2^C.K)^C.L := Nat.one_le_iff_ne_zero.mpr (by positivity)
  calc WiredPhaseAddressIndex.low C i=1*(1*WiredPhaseAddressIndex.low C i) := by ring
    _ ≤ card C i*((2^C.K*(2^C.K)^C.L)*WiredPhaseAddressIndex.low C i) :=
        Nat.mul_le_mul h1 (Nat.mul_le_mul_right _ h2)
    _ = _ := by ring

/-- Each divisor of a row-input read is at most the permutation divisor. -/
theorem pc_divsLe (C : Config) [NeZero C.Q] (i j : ℕ) (hj : j<C.L+2) :
    RecordRowKinds.divs C i j ≤ RecordWordPermAddress.divr C i := by
  show card C i*RecordRowKinds.inDiv C i j ≤ card C i*Enum.card (RecordWordPermAddress.Rest C i)
  apply Nat.mul_le_mul_left
  have hR := pc_restPos C i
  rw [pc_restCard] at hR ⊢
  have hK : 1 ≤ 2^C.K := Nat.one_le_two_pow
  unfold RecordRowKinds.inDiv
  split_ifs with h0 h1
  · omega
  · calc WiredPhaseAddressIndex.low C i*(2^C.K)^C.L=1*((2^C.K)^C.L*WiredPhaseAddressIndex.low C i) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hK
  · have hp : (2^C.K)^(j-2) ≤ (2^C.K)^C.L := Nat.pow_le_pow_right hK (by omega)
    calc WiredPhaseAddressIndex.low C i*(2^C.K)^(j-2) ≤ WiredPhaseAddressIndex.low C i*(2^C.K)^C.L :=
          Nat.mul_le_mul_left _ hp
      _ = 1*((2^C.K)^C.L*WiredPhaseAddressIndex.low C i) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hK

/-! ### Word widths of the row circuit -/

theorem pc_ALe (C : Config) (hP : C.prime ≤ 2^C.K) : RecordRowKinds.A C ≤ 3*C.L+5+2*C.K := by
  unfold RecordRowKinds.A
  refine (ColCount.sizeLe (a:=3*C.L+4+2*C.K) ?_).trans (by omega)
  have h1 : C.prime*C.prime ≤ 2^C.K*2^C.K := Nat.mul_le_mul hP hP
  have h2 : 2^C.K ≤ 2^C.K*2^C.K := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  have h3 : 3*C.L+4 ≤ 2^(3*C.L+4) := Nat.lt_two_pow_self.le
  have e : 2^(3*C.L+4+2*C.K)=2^(3*C.L+4)*(2^C.K*2^C.K) := by ring
  rw [e]
  calc (C.L+2)*2^C.K+(2*C.L+2)*C.prime*C.prime ≤
        (C.L+2)*(2^C.K*2^C.K)+(2*C.L+2)*(2^C.K*2^C.K) := by
        rw [Nat.mul_assoc (2*C.L+2)]
        exact Nat.add_le_add (Nat.mul_le_mul_left _ h2) (Nat.mul_le_mul_left _ h1)
    _ = (3*C.L+4)*(2^C.K*2^C.K) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ h3

theorem pc_AqLe (C : Config) (i qQ n D0 : ℕ) (hlow : WiredPhaseAddressIndex.low C i ≤ 2^D0)
    (hX : dim C i+C.drop (i+1) ≤ 2^n) (hL : C.L<2^C.K) :
    RecordRowKinds.Aq C i qQ ≤ D0+C.K+n+2*qQ+C.Bbits+6 := by
  unfold RecordRowKinds.Aq RecordRowKinds.bigQ
  have hXe : RecordRowKinds.X C i=dim C i+C.drop (i+1)+C.L := rfl
  obtain ⟨E,hE⟩ : ∃ E, E=D0+C.K+n+2*qQ+C.Bbits+2 := ⟨_,rfl⟩
  have pw {a : ℕ} (h : a ≤ E) : 2^a ≤ 2^E := Nat.pow_le_pow_right (by norm_num) h
  have f1 : WiredPhaseAddressIndex.low C i ≤ 2^E := hlow.trans (pw (by omega))
  have f2 : 2^C.K ≤ 2^E := pw (by omega)
  have g1 : 2^n ≤ 2^(n+C.K) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have g2 : 2^C.K ≤ 2^(n+C.K) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have g3 : 2^(n+C.K+1)=2*2^(n+C.K) := by ring
  have hX1 : RecordRowKinds.X C i+1 ≤ 2^(n+C.K+1) := by omega
  have g4 : 2^(n+C.K+1) ≤ 2^E := pw (by omega)
  have f3 : 2^qQ*(RecordRowKinds.X C i+1) ≤ 2^E :=
    calc 2^qQ*(RecordRowKinds.X C i+1) ≤ 2^qQ*2^(n+C.K+1) := Nat.mul_le_mul_left _ hX1
      _ = 2^(qQ+(n+C.K+1)) := (pow_add 2 qQ _).symm
      _ ≤ 2^E := pw (by omega)
  have q1 : 2^qQ+1 ≤ 2^(qQ+1) := by
    have := Nat.one_le_two_pow (n:=qQ)
    rw [pow_succ]; omega
  have f5 : 2^C.Bbits*((2^qQ+1)*(2^qQ+1)) ≤ 2^E :=
    calc 2^C.Bbits*((2^qQ+1)*(2^qQ+1)) ≤ 2^C.Bbits*(2^(qQ+1)*2^(qQ+1)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul q1 q1)
      _ = 2^(C.Bbits+(qQ+1)+(qQ+1)) := by ring
      _ ≤ 2^E := pw (by omega)
  have e8 : 2^(E+3)=8*2^E := by ring
  refine (ColCount.sizeLe (a:=E+3) ?_).trans (by omega)
  omega

theorem pc_WLe (C : Config) (i qQ T : ℕ) (hT : 1 ≤ T) (hA : RecordRowKinds.A C ≤ 10*T)
    (hc : Nat.clog 2 C.prime ≤ T) (hq : RecordRowKinds.Aq C i qQ ≤ 12*T) (hQ : qQ ≤ T)
    (hL : C.L ≤ T) (h1 : C.K₁ ≤ T) (h2 : C.K₂ ≤ T) : RecordRowKinds.W C i qQ ≤ 1300*T^2 := by
  have p : 2*RecordRowKinds.Aq C i qQ*(11*C.L+26) ≤ 2*(12*T)*(11*T+26) :=
    Nat.mul_le_mul (by omega) (by omega)
  have e : 2*(12*T)*(11*T+26)=264*T^2+624*T := by ring
  have hT2 : T ≤ T^2 := Nat.le_self_pow (by norm_num) T
  unfold RecordRowKinds.W GtC.Ks GtC.sF GtC.pF
  omega

/-! ### The bound at one level -/

/-- The polynomial size of the scheduled configuration's word widths and fields. -/
def Tb (C₀ n p : ℕ) : ℕ :=
  1+n+AssembledBit.W (final C₀ n p)+AssembledBit.D (final C₀ n p)+(final C₀ n p).K+(final C₀ n p).K₂+
    (final C₀ n p).L+(final C₀ n p).Bbits+rowQ n p

theorem pc_TbPoly (C₀ : ℕ) : PolyN (fun n p _ => Tb C₀ n p) := by
  obtain ⟨-,hK2,-,hD,hW,-⟩ := words_polyN C₀
  obtain ⟨hL,hK,-,hB,-,-,-⟩ := fields_polyN C₀
  have hq : PolyN (fun n p _ => rowQ n p) :=
    ((PolyN.const 2).mul (((PolyN.const 4).mul precision_polyN).add (PolyN.const 16))).mono
      fun _ _ _ => le_rfl
  exact (((((((((PolyN.const 1).add PolyN.var_n).add hW).add hD).add hK).add hK2).add hL).add hB).add
    hq).mono fun _ _ _ => le_rfl

theorem pc_num1 (T L : ℕ) (hT : 1 ≤ T) (hL : L ≤ T) :
    (L+2)*(2*(11*(4*T)+1)+6+174*(11*(4*T)+1)^2) ≤ 2000000*T^3 := by
  have hT2 : T ≤ T^2 := Nat.le_self_pow (by norm_num) T
  have a : 2*(11*(4*T)+1)+6+174*(11*(4*T)+1)^2 ≤ 352446*T^2 := by nlinarith
  calc (L+2)*(2*(11*(4*T)+1)+6+174*(11*(4*T)+1)^2) ≤ (3*T)*(352446*T^2) :=
        Nat.mul_le_mul (by omega) a
    _ = 1057338*T^3 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by norm_num)

theorem pc_num2 (T : ℕ) (hT : 1 ≤ T) :
    2*((11*(6*T)+1)+(2+42*(11*(6*T)+1)^2)+1+((2*(6*T)+8)+(2+144*(2*(6*T)+8)^2)+1)) ≤ 2000000*T^3 := by
  have hT2 : T ≤ T^2 := Nat.le_self_pow (by norm_num) T
  have hT3 : T^2 ≤ T^3 := Nat.pow_le_pow_right hT (by norm_num)
  nlinarith

/-- Auxiliary specification `pc_rest`. -/
theorem pc_rest (C₀ n p i : ℕ) (es : ℕ→ℕ) (hi : i<(final C₀ n p).J) :
    RecordRowKinds.blockCost (final C₀ n p) i (rowQ n p)+PermKinds.cost (final C₀ n p) es i ≤
      16002*((2000000*Tb C₀ n p^3)^5*(2^n)^2) := by
  have H := RecordRowKinds.pub_final C₀ n p i hi
  have hJ : i+1 ≤ (final C₀ n p).J := hi
  have hT1 : 1 ≤ Tb C₀ n p := by unfold Tb; omega
  have hTn : n ≤ Tb C₀ n p := by unfold Tb; omega
  have hTW : AssembledBit.W (final C₀ n p) ≤ Tb C₀ n p := by unfold Tb; omega
  have hTD : AssembledBit.D (final C₀ n p) ≤ Tb C₀ n p := by unfold Tb; omega
  have hTK : (final C₀ n p).K ≤ Tb C₀ n p := by unfold Tb; omega
  have hTK2 : (final C₀ n p).K₂ ≤ Tb C₀ n p := by unfold Tb; omega
  have hTL : (final C₀ n p).L ≤ Tb C₀ n p := by unfold Tb; omega
  have hTB : (final C₀ n p).Bbits ≤ Tb C₀ n p := by unfold Tb; omega
  have hTq : rowQ n p ≤ Tb C₀ n p := by unfold Tb; omega
  have hK1 : (final C₀ n p).K₁ ≤ (final C₀ n p).K := by
    rw [(fields_eq C₀ n p).2.2.1,(fields_eq C₀ n p).2.1]; omega
  have hd1 : dim (final C₀ n p) (i+1) ≤ 2^n := SubcubicFile.dim_le hJ
  have hde : dim (final C₀ n p) (i+1)=dim (final C₀ n p) i+(final C₀ n p).drop (i+1) := rfl
  have hX : dim (final C₀ n p) i+(final C₀ n p).drop (i+1) ≤ 2^n := hde ▸ hd1
  have hdv := pc_divrLeD (final C₀ n p) hJ
  have hlow := (pc_lowLeDivr (final C₀ n p) i).trans hdv
  -- the row word width
  have hA := pc_ALe (final C₀ n p) H.pK
  have hcl : Nat.clog 2 (final C₀ n p).prime ≤ (final C₀ n p).K := Nat.clog_le_of_le_pow H.pK
  have hAq := pc_AqLe (final C₀ n p) i (rowQ n p) n _ hlow hX H.LK
  have hW := pc_WLe (final C₀ n p) i (rowQ n p) (Tb C₀ n p) hT1 (by omega) (by omega) (by omega) hTq hTL
    (by omega) hTK2
  -- the reads of the row inputs
  have hrd : ∀ j<(final C₀ n p).L+2, FieldRead.cost (AssembledBit.W (final C₀ n p))
      (RecordRowKinds.divs (final C₀ n p) i j) (RecordRowKinds.inMod (final C₀ n p) i j) ≤
      2*(11*(4*Tb C₀ n p)+1)+6+174*(11*(4*Tb C₀ n p)+1)^2 := by
    intro j hj
    apply pc_fieldCost
    have pD : 2^(AssembledBit.D (final C₀ n p)) ≤ 2^(AssembledBit.D (final C₀ n p)+(final C₀ n p).K) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have h1 := ColCount.sizeLe ((pc_divsLe (final C₀ n p) i j hj).trans (hdv.trans pD))
    have h2 : RecordRowKinds.inMod (final C₀ n p) i j ≤
        2^(AssembledBit.D (final C₀ n p)+(final C₀ n p).K) := by
      unfold RecordRowKinds.inMod
      split_ifs
      · exact hlow.trans pD
      · exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 := ColCount.sizeLe h2
    unfold FieldRead.bits
    omega
  have hrc := pc_readCost _ _ _ _ _ hrd
  have n1 := pc_num1 (Tb C₀ n p) (final C₀ n p).L hT1 hTL
  -- the permutation reads
  have hpd : (PermKinds.layout (final C₀ n p) es i 0 false).d ≤ 6*Tb C₀ n p := by
    have s1 := ColCount.sizeLe hdv
    have s2 := ColCount.sizeLe hX
    rw [pc_permD]
    exact pc_dArith _ _ _ _ _ _ _ hTW hTD (hK1.trans hTK) hTn hT1 s1 s2
  have hpc := pc_permCost (final C₀ n p) es i _ hpd
  have n2 := pc_num2 (Tb C₀ n p) hT1
  -- the row circuit
  have hT3 : Tb C₀ n p ≤ Tb C₀ n p^3 := Nat.le_self_pow (by norm_num) _
  have hT23 : Tb C₀ n p^2 ≤ Tb C₀ n p^3 := Nat.pow_le_pow_right hT1 (by norm_num)
  have hx : 1 ≤ 2^n := Nat.one_le_two_pow
  have hrow := pc_rowCost (final C₀ n p) i (rowQ n p) (2000000*Tb C₀ n p^3) (2^n) (by omega) hx
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  -- together
  have hb5 : 2000000*Tb C₀ n p^3 ≤ (2000000*Tb C₀ n p^3)^5*(2^n)^2 :=
    (Nat.le_self_pow (by norm_num) _).trans (Nat.le_mul_of_pos_right _ (pow_pos hx 2))
  show RecordRowKinds.readCost (AssembledBit.W (final C₀ n p)) (RecordRowKinds.divs (final C₀ n p) i)
      (RecordRowKinds.inMod (final C₀ n p) i) ((final C₀ n p).L+2)+
      RecordRowKinds.cost (final C₀ n p) i (rowQ n p)+PermKinds.cost (final C₀ n p) es i ≤ _
  omega

/-- **Rows and permutations, `N^2 poly`**: uniformly in the level and the exponent
list. -/
theorem pc_restQuad (C₀ : ℕ) : ∃ (K : ℝ) (c : ℕ), ∀ (n p r i : ℕ) (es : ℕ→ℕ), i<(final C₀ n p).J →
    (((RecordRowKinds.blockCost (final C₀ n p) i (rowQ n p)+PermKinds.cost (final C₀ n p) es i : ℕ)) : ℝ) ≤
      K*((2:ℝ)^n)^2*(((1+n+p+r : ℕ):ℝ))^c := by
  obtain ⟨K,c,h⟩ := (PolyN.const 16002).mul (((PolyN.const 2000000).mul ((pc_TbPoly C₀).pow 3)).pow 5)
  refine ⟨K,c,fun n p r i es hi => ?_⟩
  have a := pc_rest C₀ n p i es hi
  have b : 16002*(2000000*Tb C₀ n p^3)^5 ≤ K*(1+n+p+r)^c := h n p r
  have c' : 16002*((2000000*Tb C₀ n p^3)^5*(2^n)^2) ≤ K*(1+n+p+r)^c*(2^n)^2 := by
    rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ b
  have d := a.trans c'
  calc _ ≤ ((K*(1+n+p+r)^c*(2^n)^2 : ℕ) : ℝ) := by exact_mod_cast d
    _ = (K:ℝ)*((2:ℝ)^n)^2*(((1+n+p+r : ℕ):ℝ))^c := by push_cast; ring

/-! ### The payload block -/

/-- Auxiliary specification `pc_restLength`. -/
theorem pc_restLength {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p)) (hi : i<H.C.J)
    (perm : H.recipe.perm=GateFactor.front (final C₀ n p)) :
    (payGates H).length ≤ (ColKinds.gates H (H.base+H.front.length)).length+
      (RecordRowKinds.blockCost H.C i (rowQ n p)+PermKinds.cost H.C (exponent C₀ n p) i) := by
  let Q := colPart H
  have hb : H.base=width H.C (exponent C₀ n p) (i+1) := rfl
  have h0 : H.base+H.front.length=width H.C (exponent C₀ n p) (i+1)+H.front.length := by rw [hb]
  have hp : H.F.bank.perm i=GateFactor.front H.C i := congrFun perm i
  have h1 : H.base+H.front.length+(Q.gates (H.base+H.front.length)).length=
      width H.C (exponent C₀ n p) (i+1)+(H.front++Q.gates (H.base+H.front.length)).length := by
    rw [List.length_append,←Nat.add_assoc,←h0]
  have h2 := p2_at H.F.bank (eng H) (exponent C₀ n p) i (rowQ n p) hi (RecordRowKinds.pub_final C₀ n p i hi)
    _ _ h1
  have h3 : H.base+H.front.length+(Q.gates (H.base+H.front.length)).length+
      ((p2 H.C (exponent C₀ n p) i (rowQ n p)).gates
        (H.base+H.front.length+(Q.gates (H.base+H.front.length)).length)).length=
      width H.C (exponent C₀ n p) (i+1)+
        (H.front++Q.gates (H.base+H.front.length)++
          (p2 H.C (exponent C₀ n p) i (rowQ n p)).gates
            (H.base+H.front.length+(Q.gates (H.base+H.front.length)).length)).length := by
    rw [List.length_append,←Nat.add_assoc,←h1]
  have h4 := p1_at H.F.bank (eng H) (exponent C₀ n p) i hi hp _ _ h3
  have hs := (seq_at h1 h2 h4).2.1
  have e : (payGates H).length=(Q.gates (H.base+H.front.length)).length+
      (((p2 H.C (exponent C₀ n p) i (rowQ n p)).seq (p1 H.C (exponent C₀ n p) i)).gates
        (H.base+H.front.length+(Q.gates (H.base+H.front.length)).length)).length := by
    show (Q.gates (H.base+H.front.length)++
      ((p2 H.C (exponent C₀ n p) i (rowQ n p)).seq (p1 H.C (exponent C₀ n p) i)).gates
        (H.base+H.front.length+(Q.gates (H.base+H.front.length)).length)).length=_
    exact List.length_append
  rw [e]
  exact Nat.add_le_add_left hs _

/-- Two `N^2 poly` bounds add up to one, with common constants. -/
theorem pc_combine {Lg col rest : ℕ} {K₁ K₂ : ℝ} {c₁ c₂ : ℕ} (n p r : ℕ) (hl : Lg ≤ col+rest)
    (h₁ : (col:ℝ) ≤ K₁*((2:ℝ)^n)^2*(((1+n+p+r : ℕ):ℝ))^c₁)
    (h₂ : (rest:ℝ) ≤ K₂*((2:ℝ)^n)^2*(((1+n+p+r : ℕ):ℝ))^c₂) :
    (Lg:ℝ) ≤ (max K₁ 0+max K₂ 0)*((2:ℝ)^n)^2*(((1+n+p+r : ℕ):ℝ))^(c₁+c₂) := by
  have s := sq_nonneg ((2:ℝ)^n)
  have a := scale_mono n p r s (le_max_right K₁ 0) (le_max_left K₁ 0) (Nat.le_add_right c₁ c₂)
  have b := scale_mono n p r s (le_max_right K₂ 0) (le_max_left K₂ 0) (Nat.le_add_left c₂ c₁)
  calc (Lg:ℝ) ≤ (col:ℝ)+(rest:ℝ) := by exact_mod_cast hl
    _ ≤ _ := add_le_add (h₁.trans a) (h₂.trans b)
    _ = _ := by ring

theorem pc_idn {x : ℝ} (f : Fixed x) : Bilinear.BaseIdentity (Rational.clear f.formula) :=
  Bilinear.base_of_certificate _ (Rational.certificate_clear _ f.coeffs)

end PayCount

open PayCount

/-- Auxiliary specification `ColCount`. -/
def ColCount {x : ℝ} (f : Fixed x) (cf S C₀ : ℕ) : Prop :=
  ∃ (K : ℝ) (c : ℕ), ∀ (n p r : ℕ) (X : ArrayAt (final C₀ n p) (final C₀ n p).J)
    (tape : Pipeline.SeedPrefix), LegalTape C₀ n p r tape → ∀ i<(final C₀ n p).J,
    (((ColKinds.gates (frame f cf S C₀ n p X tape i)
      ((frame f cf S C₀ n p X tape i).base+(frame f cf S C₀ n p X tape i).front.length)).length : ℕ):ℝ) ≤
      K*((2:ℝ)^n)^2*(((1+n+p+r : ℕ):ℝ))^c

/-- The P7 budget `ColKinds.cost` is `N^2 poly` on legal tapes. -/
def ColCost {x : ℝ} (f : Fixed x) (cf S C₀ : ℕ) : Prop :=
  ∃ (K : ℝ) (c : ℕ), ∀ (n p r : ℕ) (X : ArrayAt (final C₀ n p) (final C₀ n p).J)
    (tape : Pipeline.SeedPrefix), LegalTape C₀ n p r tape → ∀ i<(final C₀ n p).J,
    ((ColKinds.cost (frame f cf S C₀ n p X tape i) : ℕ):ℝ) ≤ K*((2:ℝ)^n)^2*(((1+n+p+r : ℕ):ℝ))^c

/-- Rows and permutations are `pc_restQuad`. -/
theorem payload_count_of_col {x : ℝ} (f : Fixed x) (cf S C₀ : ℕ) (hcol : ColCount f cf S C₀) :
    ∃ (K : ℝ) (c : ℕ),
    ∀ (n p r : ℕ) (X : ArrayAt (final C₀ n p) (final C₀ n p).J) (tape : Pipeline.SeedPrefix),
      LegalTape C₀ n p r tape → ∀ i<(final C₀ n p).J,
      (((payGates (frame f cf S C₀ n p X tape i)).length : ℕ):ℝ)≤K*((2:ℝ)^n)^2*(((1+n+p+r : ℕ):ℝ))^c := by
  obtain ⟨K₁,c₁,h₁⟩ := hcol
  obtain ⟨K₂,c₂,h₂⟩ := pc_restQuad C₀
  exact ⟨_,_,fun n p r X tape lt i hi => pc_combine n p r
    (pc_restLength (frame f cf S C₀ n p X tape i) hi rfl) (h₁ n p r X tape lt i hi)
    (h₂ n p r i (exponent C₀ n p) hi)⟩

/-- **COUNT-PAY with the certificate (corrected form).** `payload_count` with
`Certified (frame … i).F.K` added per level (the hypothesis `ct` of `payload_spec` and of the P7
interface `ColKinds.kinds`), from a bound on the P7 budget `ColKinds.cost`. -/
theorem payload_count_ct {x : ℝ} (f : Fixed x) (cf S C₀ : ℕ) (hcost : ColCost f cf S C₀) :
    ∃ (K : ℝ) (c : ℕ),
    ∀ (n p r : ℕ) (X : ArrayAt (final C₀ n p) (final C₀ n p).J) (tape : Pipeline.SeedPrefix),
      LegalTape C₀ n p r tape → ∀ i<(final C₀ n p).J, Certified (frame f cf S C₀ n p X tape i).F.K →
      (((payGates (frame f cf S C₀ n p X tape i)).length : ℕ):ℝ)≤K*((2:ℝ)^n)^2*(((1+n+p+r : ℕ):ℝ))^c := by
  obtain ⟨K₁,c₁,h₁⟩ := hcost
  obtain ⟨K₂,c₂,h₂⟩ := pc_restQuad C₀
  exact ⟨_,_,fun n p r X tape lt i hi ct => pc_combine n p r
    ((pc_restLength (frame f cf S C₀ n p X tape i) hi rfl).trans (Nat.add_le_add_right
      (ColKinds.kinds (frame f cf S C₀ n p X tape i) hi ct (pc_idn f) rfl rfl _ rfl).2.1 _))
    (h₁ n p r X tape lt i hi) (h₂ n p r i (exponent C₀ n p) hi)⟩

end
end LinearQuerySynthesis.RandomSubcubic.SubcubicFile

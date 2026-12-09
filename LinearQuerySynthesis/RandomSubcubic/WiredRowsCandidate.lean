import LinearQuerySynthesis.RandomSubcubic.WiredRowsGaussian
import LinearQuerySynthesis.RandomSubcubic.StageWidths

/-! The hardwired public word produces **both** its full unrounded-for-screen
payload and its permuted, coarsened block for the trace comparator.
The only numerical hypotheses concern the representation of the *initial*
matrix and public sizes. A failing candidate uses the same layout and width. -/
namespace LinearQuerySynthesis.RandomSubcubic.WiredRowsCandidate
open SLC Exec WiredRows WiredRowsPort WiredRowsFinish WordNumerics OracleRecords
open ComplexWire ComplexWireChain WiredProduct
set_option maxHeartbeats 1400000

theorem shr_range {W : ℕ} {z : ℤ} (h : InRange W z) (n : ℕ) : InRange W (z/2^n) := by
  have hl : 0 < (2:ℤ)^n := by positivity
  have hq : (2:ℤ)^(W-1) ≤ (2:ℤ)^(W-1)*2^n :=
    le_mul_of_one_le_right (by positivity) (by omega)
  constructor
  · apply (Int.le_ediv_iff_mul_le hl).2
    calc
      _ = -((2:ℤ)^(W-1)*2^n) := by ring
      _ ≤ -2^(W-1) := neg_le_neg hq
      _ ≤ _ := h.1
  · exact (Int.ediv_lt_iff_lt_mul hl).2 (h.2.trans_le hq)

theorem grid_fits {s e W : ℕ} (D : QArr s s) (z : Fin s → Fin s → Fin 2 → ℤ)
    (hW : 1≤W) (hq : ∀ i j, D.get i j=⟨(z i j 0:ℚ)/2^e,(z i j 1:ℚ)/2^e⟩)
    (hz : ∀ i j a, InRange W (z i j a)) : StageWidths.Fits e W D.get := by
  intro i j
  rw [hq]
  refine ⟨⟨?_,?_⟩,(Complex.norm_le_abs_re_add_abs_im _).trans ?_⟩
  · simpa using den_intDiv_dvd (z i j 0) (2^e)
  · simpa using den_intDiv_dvd (z i j 1) (2^e)
  have single (a : Fin 2) : |((z i j a : ℚ)/2^e:ℝ)|≤ (2:ℝ)^(W-1) := by
    have hr := hz i j a
    have ab : |z i j a| ≤ (2:ℤ)^(W-1) := abs_le.2 ⟨hr.1,hr.2.le⟩
    push_cast
    rw [abs_div,abs_of_pos (by positivity : (0:ℝ)<2^e)]
    apply (div_le_iff₀ (by positivity : (0:ℝ)<2^e)).2
    exact (show |(z i j a:ℝ)| ≤ (2:ℝ)^(W-1) by exact_mod_cast ab).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num)))
  have h := add_le_add (single 0) (single 1)
  have he : W=W-1+1 := by omega
  calc
    _ ≤ _ := by simpa [QC.toC] using h
    _ = (2:ℝ)^W := by
      conv_rhs => rw [he,pow_succ]
      ring
variable {C : Config}

/-- Public dimensions and predecessor wires for one candidate. -/
structure Layout (C : Config) where
  bank : Bank C
  level : ℕ
  code : Code C
  E : ℕ
  w : ℕ
  V : ℕ
  base : ℕ
  z₀ : ℕ
  z₁ : ℕ
  pins : ℕ → List ℕ

namespace Layout
variable (L : Layout C)
abbrev d := dim C (L.level+1)
abbrev s := C.drop (L.level+1)
abbrev b := C.mixBits L.level
abbrev e := C.testBits L.level
abbrev rs := L.bank.rows L.level L.code
abbrev W := WiredRowsFinish.width L.w L.b L.rs.length
def rowG := (portList L.d L.W L.b L.E L.base L.z₀ L.z₁ L.pins L.rs).1
def full := wires L.d L.W L.b L.E L.base L.z₀ L.z₁ L.pins L.rs
def corner (i j : Fin L.s) (a : Fin 2) :=
  sarW (L.full (row L.bank L.level i) (col C L.level j) a) (L.b-L.e)
def gaussG := WiredRowsGaussian.gates L.s L.V (L.base+L.rowG.length) L.z₀ L.z₁ L.corner
def front := L.rowG++L.gaussG
def P := WiredRowsGaussian.port L.s L.V (L.base+L.rowG.length) L.z₀ L.z₁ L.corner
def zs (v : ℕ → ℤ) := component L.b (L.E+L.rs.length) (runZ L.rs (read (k:=L.d) v 0))
def coarseD (X : ArrayAt C (L.level+1)) := coarse L.bank L.level (mixed L.bank L.level X L.code)
def cap := 6*L.W^2*(L.rs.length*cells L.d L.d*3+L.d*(L.d*2)*6)+L.s*L.s*(6*L.V)

/-- One gate list, on arbitrary previously emitted signed source words. -/
theorem front_spec (X : ArrayAt C (L.level+1)) (mem : Mem) (v : ℕ → ℤ)
    (h₀ : L.z₀<L.base) (h₁ : L.z₁<L.base) (hz : mem L.z₀=0) (ho : mem L.z₁=1)
    (ht : L.e≤L.b) (hx : ∀ u<cells L.d L.d, |v u| ≤ (2^L.w:ℕ))
    (initial : ∀ x y, atEntry (X,QArr.ofMat 0) x y=atEntry (decoded L.E (read (k:=L.d) v 0)) x y)
    (hp : ∀ j<cells L.d L.d, Holds mem (L.pins j) L.W (v j) ∧ Below L.base (L.pins j)) :
    let endPos := L.base+L.front.length
    let post := SLC.run mem L.base L.front
    WF L.base L.front ∧ L.front.length ≤ L.cap ∧ Bounded L.V endPos L.P ∧
      Reads L.V post L.P (ComplexWire.block (encode L.e (L.coarseD X).get)) ∧
      StageWidths.Fits L.e L.W (L.coarseD X).get ∧
      (∀ x y, (mixed L.bank L.level X L.code).get x y =
        ⟨(L.zs v x y 0:ℚ)/2^L.b,(L.zs v x y 1:ℚ)/2^L.b⟩) ∧
      (∀ x y a, Holds post (L.full x y a) L.W (L.zs v x y a) ∧
        Below endPos (L.full x y a) ∧ InRange L.W (L.zs v x y a)) := by
  have hW : 1≤L.W := by unfold W WiredRowsFinish.width;omega
  obtain ⟨wf,size,full⟩ := direct L.b L.E L.rs L.base L.z₀ L.z₁ L.pins mem v (2^L.w)
    h₀ h₁ hz ho hW hx (width_safe L.b L.rs.length (w:=L.w) le_rfl) hp
  let mem₁ := SLC.run mem L.base L.rowG
  let off := L.base+L.rowG.length
  have source (x y : Fin L.d) := component_decodes L.b L.E L.rs (read (k:=L.d) v 0) initial x y
  have good (x y a) : Holds mem₁ (L.full x y a) L.W (L.zs v x y a) ∧
      Below off (L.full x y a) ∧ InRange L.W (L.zs v x y a) := full x y a
  obtain ⟨hc,hp'⟩ := coarse_read L.bank L.level (mixed L.bank L.level X L.code)
    (L.zs v) mem₁ L.full L.W off hW ht source good
  let z := fun i j a => (L.zs v (row L.bank L.level i) (col C L.level j) a) / 2^(L.b-L.e)
  have hr (x y a) : InRange L.W (z x y a) := shr_range (good _ _ _).2.2 _
  have held x y a : Holds mem₁ (L.corner x y a) L.W (z x y a) ∧
      Below off (L.corner x y a) ∧ InRange L.W (z x y a) := ⟨(hp' x y a).1,(hp' x y a).2,hr x y a⟩
  have zeroAt : mem₁ L.z₀=0 := (run_lt _ _ _ h₀).trans hz
  have oneAt : mem₁ L.z₁=1 := (run_lt _ _ _ h₁).trans ho
  obtain ⟨wf₂,len,bd,reads⟩ := WiredRowsGaussian.to_block L.s L.W L.V off L.z₀ L.z₁
    L.corner mem₁ (L.coarseD X) L.e z hW (by dsimp [off];omega) (by dsimp [off];omega) zeroAt oneAt hc held
  have lend : L.base+L.front.length=off+L.gaussG.length := by simp [front,off,Nat.add_assoc]
  have after : SLC.run mem L.base L.front=SLC.run mem₁ off L.gaussG := run_append ..
  have tot : L.front.length≤L.cap := by
    rw [front,List.length_append] 
    exact Nat.add_le_add size len.le
  refine ⟨WF_append wf wf₂,tot,lend ▸ bd,after ▸ reads,grid_fits _ z hW hc hr,source,?_⟩
  intro x y a
  obtain ⟨hh,hb,hi⟩ := good x y a
  exact ⟨after ▸ hh.run hb L.gaussG,lend ▸ hb.mono (by omega),hi⟩
end Layout
end LinearQuerySynthesis.RandomSubcubic.WiredRowsCandidate

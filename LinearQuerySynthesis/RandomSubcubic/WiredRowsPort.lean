import LinearQuerySynthesis.RandomSubcubic.WiredRowsFinish

/-! Direct connection from earlier wire identifiers to mixed, permuted and
coarsened output ports. Permutation, block extraction and downward dyadic
rounding are realised by public wire indexing, not dense copying. -/
namespace LinearQuerySynthesis.RandomSubcubic.WiredRowsPort
open SLC Exec WiredRows WiredRowsFinish WordNumerics OracleRecords
set_option maxHeartbeats 1000000

def portList {d : ℕ} (k W b E base z₀ z₁ : ℕ) (pins : ℕ → List ℕ) (rs : List (Fin d → Row d)) :=
  SLC.comp W z₀ z₁ base pins (cells d k) (letsProg (cells d k) (complete k b E rs))

def wires {d : ℕ} (k W b E base z₀ z₁ : ℕ) (pins : ℕ → List ℕ) (rs : List (Fin d → Row d))
    (x : Fin d) (y : Fin k) (part : Fin 2) :=
  (portList k W b E base z₀ z₁ pins rs).2 (letsReg (cells d k) (complete k b E rs)
    (rs.length*cells d k+cells d k+(index d k (x,y,part)).val))

/-- Arbitrary preceding wire words, including repeated or noncontiguous
wires and shared zeros. The output references exist below the new end,
can be passed on to other circuits and are in signed range. -/
theorem direct {d k W : ℕ} (b E : ℕ) (rs : List (Fin d → Row d)) (base z₀ z₁ : ℕ)
    (pins : ℕ → List ℕ) (mem : ℕ → ZMod 2) (v : ℕ → ℤ) (B : ℕ)
    (h₀ : z₀ < base) (h₁ : z₁ < base) (hz : mem z₀=0) (ho : mem z₁=1)
    (hW : 1≤W) (hx : ∀ u<cells d k, |v u|≤B) (hf : 2^(b+1)*(4^rs.length*B+1)<2^(W-1))
    (hp : ∀ j<cells d k, Holds mem (pins j) W (v j) ∧ Below base (pins j)) :
    let gs := (portList k W b E base z₀ z₁ pins rs).1
    WF base gs ∧ gs.length ≤ 6*W^2*(rs.length*cells d k*3+d*(k*2)*6) ∧
      ∀ i j part, let ws := wires k W b E base z₀ z₁ pins rs i j part
                 let val := component b (E+rs.length) (runZ rs (read v 0)) i j part
                 Holds (SLC.run mem base gs) ws W val ∧ Below (base+gs.length) ws ∧ InRange W val := by
  let sz := cells d k
  let es := complete k b E rs
  let p := letsProg sz es
  have env : WExp.EnvOK id sz sz v v := fun _ hu => ⟨hu,rfl⟩
  obtain ⟨ok,safe,hin⟩ := ready b E rs v B hx hf
  obtain ⟨hpr,_,hwod,hi⟩ := letsComp_spec es id sz sz v v ok env
  have hr : ∀ m<sz+p.length, InRange W (wexec v sz p m) := by
    intro m hm
    by_cases ht : m < sz
    · rw [wexec_lt _ _ _ ht];exact hin _ ht
    · exact hi W safe _ (by omega) hm
  obtain ⟨wf,vals,count⟩ := comp_spec hW p mem base pins sz v hpr h₀ h₁ hz ho hp hr
  have hpSize : p.length ≤ rs.length*cells d k*3+d*(k*2)*6 := by
    rw [show p.length=letsSize es from length_letsComp ..,show letsSize es = _ from letsSize_append ..,
      fin_size]
    exact Nat.add_le_add_right (program_size k rs 0) _
  refine ⟨wf,count.trans (Nat.mul_le_mul_left _ hpSize),?_⟩
  intro i j part
  let h := (index d k (i,j,part)).isLt
  let slot := rs.length*cells d k+cells d k+(index d k (i,j,part)).val
  have hslot : slot<sz+es.length := by
    simp only [sz,es,slot,complete,List.length_append,program_length,finBlock,List.length_ofFn]
    omega
  have he := hwod slot hslot
  have eq := he.2.trans (append_at b E v rs i j part)
  obtain ⟨H,below⟩ := vals _ he.1
  exact ⟨eq ▸ H,below,eq ▸ hr _ he.1⟩

/-- Rounding a signed dyadic down to a coarser mesh is an arithmetic
right shift even for a negative numerator. -/
theorem down {p b : ℕ} (h : p≤b) (z : ℤ) :
    rndQ p ((z:ℚ)/2^b) = ((z/(2^(b-p):ℤ) : ℤ):ℚ)/2^p := by
  have e : b=b-p+p := by omega
  have hh : ((z:ℚ)/2^b)*2^p = (z:ℚ)/((2^(b-p):ℕ):ℚ) := by
    conv_lhs => rw [e,pow_add]
    push_cast
    field_simp
  rw [rndQ,hh,Rat.floor_intCast_div_natCast]
  push_cast
  rfl

def row {C : Config} (bank : Bank C) (i : ℕ) (x : Fin (C.drop (i+1))) : Fin (dim C (i+1)) :=
  finSumFinEquiv (bank.perm i (.inr x))

def col (C : Config) (i : ℕ) (y : Fin (C.drop (i+1))) : Fin (dim C (i+1)) :=
  finSumFinEquiv (.inr y : Split C i)

/-- These very references simultaneously provide the full word used by
feedback and the coarsened bottom-right block used by the pass test. -/
theorem coarse_read {C : Config} (bank : Bank C) (i : ℕ) (X : ArrayAt C (i+1))
    (z : Fin (dim C (i+1)) → Fin (dim C (i+1)) → Fin 2 → ℤ)
    (mem : ℕ → ZMod 2) (ptr : Fin (dim C (i+1)) → Fin (dim C (i+1)) → Fin 2 → List ℕ)
    (W base : ℕ) (hW : 1≤W) (ht : C.testBits i ≤ C.mixBits i)
    (source : ∀ x y, X.get x y = ⟨(z x y 0 : ℚ)/2^(C.mixBits i),(z x y 1 : ℚ)/2^(C.mixBits i)⟩)
    (ready : ∀ x y part, Holds mem (ptr x y part) W (z x y part) ∧ Below base (ptr x y part) ∧
      InRange W (z x y part)) :
    let n := C.mixBits i-C.testBits i
    let v := fun x y a => z (row bank i x) (col C i y) a/2^n
    let wire := fun x y a => sarW (ptr (row bank i x) (col C i y) a) n
    (∀ x y, (coarse bank i X).get x y = ⟨(v x y 0 : ℚ)/2^(C.testBits i),(v x y 1 : ℚ)/2^(C.testBits i)⟩) ∧
    ∀ x y a, Holds mem (wire x y a) W (v x y a) ∧ Below base (wire x y a) := by
  constructor
  · intro x y
    simp only [coarse,QArr.get_ofMat_apply,rndM]
    change rndC _ (X.get (row bank i x) (col C i y))=_
    rw [source]
    exact QC.ext (down ht _) (down ht _)
  · intro x y a
    let ws := ptr (row bank i x) (col C i y) a
    obtain ⟨H,below,hr⟩ := ready (row bank i x) (col C i y) a
    have nonempty : ws ≠ [] := by
      intro eq
      have hlen : ws.length=W := H.1
      rw [eq,List.length_nil] at hlen
      omega
    exact ⟨sarW_spec mem H hr hW _,sarW_below nonempty below _⟩

end LinearQuerySynthesis.RandomSubcubic.WiredRowsPort

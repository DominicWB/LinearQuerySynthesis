import LinearQuerySynthesis.RandomSubcubic.SampledCodeBank
import LinearQuerySynthesis.RandomSubcubic.RecordHistory
import LinearQuerySynthesis.RandomSubcubic.GateFactor

/-! # The exact comparison target at every sampled prefix
The classical selection is performed only on the numerical matrix. Replay
its decisions with a shadow exact unitary. Projecting away the exact field
recovers the original executable prefix state, even on failed tapes.
Consequently the coarse-matrix premise of the conditional probability
bound is a theorem about the actual evaluator. A missing prefix uses zero
for both the coarse block and the comparison target.
-/
namespace LinearQuerySynthesis.RandomSubcubic.PrefixComparator
noncomputable section
open Matrix Exec OracleRecords RecordHistory SampledRecords SampledCodeBank
open scoped Matrix Matrix.Norms.L2Operator
variable {C : Config}

def replay (S : Setup C) (F : Rot C) (U : Mat C C.J) :
    Pipeline.SeedPrefix → (i : ℕ) → List (Phase C) → Option (ArrayAt C i × Mat C i)
  | [], i, [] => if h : C.J = i then some (h ▸ S.root, h ▸ U) else none
  | seeds::p, i, z::zs => do
    let (X,V) ← replay S F U p (i+1) zs
    if fits X then
      let (w,A) ← chooseList S.bank i X (seeds.map (codeAt S p))
      return (child S.bank i A z, idealChild F i w V z)
    else none
  | _, _, _ => none

theorem numerical (S : Setup C) (F : Rot C) (U : Mat C C.J) (p : Pipeline.SeedPrefix) :
    ∀ i ys, (replay S F U p i ys).map Prod.fst = state S p i ys := by
  induction p with
  | nil =>
    intro i ys
    cases ys with
    | nil => by_cases h : C.J = i <;> simp [replay, state, h]
    | cons => rfl
  | cons seeds p ih =>
    intro i ys
    cases ys with
    | nil => rfl
    | cons z zs =>
      rw [replay, state, ← ih]
      cases h : replay S F U p (i+1) zs with
      | none => rfl
      | some xv =>
        obtain ⟨X,V⟩ := xv
        cases hc : fits X <;> simp [hc]

theorem reachable (S : Setup C) (F : Rot C) (U : Mat C C.J) (p : Pipeline.SeedPrefix) :
    ∀ i ys X V, p.length+i=C.J → replay S F U p i ys = some (X,V) →
    ∀ later, Reach (fill S (later++p)) F S.root U i X V := by
  induction p with
  | nil =>
    intro i ys X V ht h later
    have hi : i=C.J := by simpa using ht
    subst i
    cases ys with
    | nil =>
      simp [replay] at h
      obtain ⟨rfl,rfl⟩ := h
      exact .root
    | cons => simp [replay] at h
  | cons seeds p ih =>
    intro i ys X V ht h later
    cases ys with
    | nil => simp [replay] at h
    | cons z zs =>
      have len : p.length+(i+1)=C.J := by simp only [List.length_cons] at ht; omega
      have hp : p.length<C.J := by omega
      have idx : level C p=i := by unfold level; omega
      rw [replay] at h
      cases prev : replay S F U p (i+1) zs with
      | none => simp [prev] at h
      | some xv =>
        obtain ⟨old,exactV⟩ := xv
        have hprev := ih (i+1) zs old exactV len prev (later++[seeds])
        have hr : Reach (fill S (later++seeds::p)) F S.root U (i+1) old exactV := by
          simpa [List.append_assoc] using hprev
        cases hf : fits old with
        | false => simp [prev, hf] at h
        | true =>
          cases passed : chooseList S.bank i old (seeds.map (codeAt S p)) with
          | none => simp [prev,hf,passed] at h
          | some v =>
            obtain ⟨w,A⟩ := v
            simp [prev,hf,passed] at h
            obtain ⟨rfl,rfl⟩ := h
            have hc : choose (fill S (later++seeds::p)) i old = some (w,A) := by
              cases idx
              exact (bank_choose_eq S later seeds p hp old).trans passed
            exact hr.descend hc z

def exactAt (S : Setup C) (F : Rot C) (U : Mat C C.J) (p : Pipeline.SeedPrefix)
    (ys : List (Phase C)) : Mat C (level C p+1) :=
  match replay S F U p (level C p+1) ys with
  | none => 0
  | some (_,V) => V

def target (S : Setup C) (F : Rot C) (U : Mat C C.J) : Exact C :=
  fun p ys w => blkD (F (level C p) (S.encode p.length w) *
    split _ (exactAt S F U p ys))

theorem exact_contract (S : Setup C) (F : Rot C) (U : Mat C C.J) (B : ℕ → ℝ)
    (acc : ∀ p, Accuracy (fill S p) F S.root U B)
    {p : Pipeline.SeedPrefix} (hp : p.length<C.J) (ys : List (Phase C)) :
    ‖split (level C p) (exactAt S F U p ys)‖ ≤ 1 := by
  cases eq : replay S F U p (level C p+1) ys with
  | none =>
    have hh : exactAt S F U p ys = 0 := by simp [exactAt, eq]
    rw [hh]
    change ‖(0 : Matrix (Split C (level C p)) (Split C (level C p)) ℂ)‖ ≤ 1
    norm_num
  | some v =>
    obtain ⟨X,V⟩ := v
    have len : p.length+(level C p+1)=C.J := by unfold level; omega
    have hr := reachable S F U p _ _ _ _ len eq []
    have hx := (invariant (acc p) hr).1
    have hh : exactAt S F U p ys = V := by simp [exactAt,eq]
    rw [hh]
    unfold RecordHistory.split
    exact norm_le_one_of_mem_unitaryGroup
      (WCirc.submatrix_equiv_mem_unitaryGroup hx (finSumFinEquiv :
        Split C (level C p) ≃ Fin (dim C (level C p+1))))

/-- On every returned matrix, including an arbitrary prior sequence of
selected candidates, row-mixing accuracy comes from a public word bound
on bounded inputs. This hypothesis concerns arithmetic on one gate word;
it contains no condition on reached decoders, paths or coarse test arrays. -/
def WordBound (S : Setup C) (F : Rot C) : Prop :=
  ∀ i < C.J, ∀ w X, fits X = true →
    ‖cm (working S.bank i (mixed S.bank i X w)) - F i w * split i (cm X.get)‖ ≤
      (1/2:ℝ)^(C.tolerance i)/32

def testAt (S : Setup C) (p : Pipeline.SeedPrefix) (ys : List (Phase C)) (w : List ℕ) :
    QArr (C.drop (level C p + 1)) (C.drop (level C p + 1)) :=
  match state S p (level C p+1) ys with
  | none => QArr.ofMat 0
  | some X => coarse S.bank (level C p) (mixed S.bank (level C p) X (S.encode p.length w))

private theorem coarse_core (S : Setup C) (F : Rot C) (U : Mat C C.J) (B : ℕ → ℝ)
    (acc : ∀ p, Accuracy (fill S p) F S.root U B) (round : WordBound S F)
    {p : Pipeline.SeedPrefix} (hp : p.length<C.J) (ys : List (Phase C)) (w : List ℕ) :
    ‖cm (testAt S p ys w).get - target S F U p ys w‖ ≤ 1/64 := by
  let i := level C p
  let c := S.encode p.length w
  have len : p.length+(level C p+1)=C.J := by unfold level; omega
  have htop : i<C.J := by dsimp only [i]; omega
  have hproj := numerical S F U p (i+1) ys
  cases eq : replay S F U p (i+1) ys with
  | none =>
    have hs : state S p (i+1) ys = none := hproj.symm.trans (by rw [eq]; rfl)
    have hV : exactAt S F U p ys = 0 := by unfold exactAt; rw [eq]
    have hsplit : split i (0 : Mat C (i+1)) = 0 := rfl
    dsimp only [i] at hs hsplit
    simp only [testAt,hs,target,hV,hsplit,mul_zero,QArr.get_ofMat,cm_zero]
    change ‖(0 : Matrix (Fin (C.drop (i+1))) (Fin (C.drop (i+1))) ℂ) - 0‖ ≤ (1:ℝ)/64
    norm_num
  | some xv =>
    obtain ⟨X,V⟩ := xv
    have hs : state S p (i+1) ys = some X := hproj.symm.trans (by rw [eq]; rfl)
    have hr := reachable S F U p _ _ _ _ len eq []
    obtain ⟨_,hε,hfit⟩ := invariant (acc p) hr
    have hd : ‖split i (cm X.get) - split i V‖ ≤ B (i+1) :=
      (norm_submatrix_le (cm X.get - V) finSumFinEquiv.injective finSumFinEquiv.injective).trans hε
    have hrot := (acc p).rot i htop c
    have hmul : ‖F i c * split i (cm X.get) - F i c * split i V‖ ≤ B (i+1) := by
      rw [←Matrix.mul_sub]
      exact norm_mul_le_of_norm_le_one (norm_le_one_of_mem_unitaryGroup hrot) hd
    have hw := round i htop c X hfit
    have hadd := norm_add_le (cm (working S.bank i (mixed S.bank i X c)) - F i c * split i (cm X.get))
      (F i c * split i (cm X.get) - F i c * split i V)
    rw [sub_add_sub_cancel] at hadd
    have hfull : ‖cm (working S.bank i (mixed S.bank i X c)) - F i c * split i V‖ ≤
      B (i+1)+(1/2:ℝ)^(C.tolerance i)/32 := by
      exact hadd.trans ((add_le_add hw hmul).trans_eq (add_comm _ _))
    have hc := (coarse_error S.bank i (mixed S.bank i X c) (F i c * split i V)).trans
      ((add_le_add le_rfl hfull).trans ((acc p).test i htop))
    have hV : exactAt S F U p ys = V := by unfold exactAt; rw [eq]
    dsimp only [i] at hs
    simp only [testAt,hs,target,hV]
    exact hc

theorem coarse_close (S : Setup C) (F : Rot C) (U : Mat C C.J) (B : ℕ → ℝ)
    (acc : ∀ p, Accuracy (fill S p) F S.root U B) (round : WordBound S F)
    {p : Pipeline.SeedPrefix} (hp : p.length<C.J) (ys : List (Phase C)) (w : List ℕ) :
    let D := data S (target S F U)
    ‖cm (D.coarseBlock p ys w).get - D.exactBlock p ys w‖ ≤ 1/64 :=
  coarse_core S F U B acc round hp ys w

/-- The exact matrix in P Q Y is the actual comparator chosen at this
prefix; it is not an existentially replaced independent target. -/
theorem exact_factor (S : Setup C) (length : ℕ → ℕ) (U : Mat C C.J)
    (p : Pipeline.SeedPrefix) (ys : List (Phase C)) (w : List ℕ)
    (hs : C.drop (level C p+1) ≤ 2^(GateBank.wires C (level C p))) :
    let i := level C p
    let F := GateBank.mixer (C := C) length (GateFactor.front C)
    let v := split i (exactAt S F U p ys)
    let u := (wordEquiv (GateBank.wires C i)).symm
    target S F U p ys w =
      GateFactor.proj (fun j : Fin (C.drop (i+1)) => j.castLE hs) *
        (UndoBasis.eval Elem.EG.mat (GateBank.gates C length i (S.encode p.length w))).submatrix u u *
        (GateFactor.input (GateFactor.activeLayout C i) v).submatrix u id :=
  GateFactor.actual_target_fin length _ hs _ _

end
end LinearQuerySynthesis.RandomSubcubic.PrefixComparator

import LinearQuerySynthesis.RandomSubcubic.RecordColumn
/-! Static width for the single copy of the column loop. The left
operand grows at most by 2*s*2^m per iteration: the matrix on the right
is held on permanent primary inputs and never grows. This gives a width
linear in the number of iterations, including on rejected tapes. -/
namespace LinearQuerySynthesis.RandomSubcubic.RecordColumn.Shape
open SLC SLC.WExp Exec FbC
open SelC.Par (cmulE)
variable (P : Shape)

def expN (n m j : ℕ) := m+j*(n+m+2)
def W (n m L : ℕ) := expN n m L+3

theorem exp_mono {n m i j : ℕ} (h : i≤j) : expN n m i≤expN n m j :=
  Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _

theorem room {n m L j : ℕ} (h : j≤L) : 2^(expN n m j)<(2:ℕ)^(W n m L-1) :=
  Nat.pow_lt_pow_right (by decide) (by have := exp_mono (n:=n) (m:=m) h; unfold W;omega)

theorem input_room (n m L : ℕ) : 2^m<(2:ℕ)^(W n m L-1) := by simpa [expN] using room (n:=n) (m:=m) (Nat.zero_le L)

private theorem product_bounds {n m j : ℕ} (hs : P.s≤2^n) :
    let A := 2^expN n m j
    let B := 2^m
    (A*B+A*B≤2^expN n m (j+1)) ∧ P.s*(A*B+A*B)≤2^expN n m (j+1) := by
  dsimp only
  have eq : 2^(expN n m (j+1))=(2:ℕ)^n*(2^expN n m j*2^m)*4 := by
    have e : expN n m (j+1)=n+(expN n m j+m)+2 := by unfold expN;ring
    rw [e,pow_add,pow_add,pow_add];norm_num
  rw [eq]
  have hpos := Nat.one_le_two_pow (n:=n)
  let B := (2:ℕ)^expN n m j *2^m
  have a := Nat.mul_le_mul_right B hpos
  have c := Nat.mul_le_mul_right B hs
  dsimp [B] at a c
  simp only [Nat.one_mul] at a
  rw [Nat.mul_add]
  omega

private theorem atInput (v : ℕ → ℤ) {j u} (h : u<P.n) : P.env v j u=v u :=
  letsEval_lt _ _ _ h

theorem uniform {L n m : ℕ} (hs : P.s≤2^n) (v : ℕ → ℤ) (hv : ∀ u<P.n,(v u).natAbs≤2^m) :
    LetsIn (W n m L) (P.code L) v P.n := by
  let ww := W n m L
  have go : ∀ j≤L,LetsIn ww (P.code j) v P.n ∧
      ∀ l<P.s,∀ q<2,(P.env v j (P.row j l q)).natAbs≤2^expN n m j := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨trivial,?_⟩
      intro l hl q hq
      have h := P.row_lt (j:=0) hl hq
      change _<P.n+0*P.stride at h
      simpa [env,code,letsEval,expN] using hv _ (by simpa using h)
    | succ j ih =>
      intro hj
      obtain ⟨prev,rowBd⟩ := ih (Nat.le_of_succ_le hj)
      let G := P.env v j
      have matrixBd (l) (hl : l<P.s) (c) (hc : c<P.cols) (q) (hq : q<2) :
          (G (P.mat l c q)).natAbs≤2^m := by
        have hh := P.mat_lt hl hc hq
        change (P.env v j _).natAbs≤_
        rw [atInput P v hh];exact hv _ hh
      obtain ⟨bp,bs⟩ := P.product_bounds (m:=m) (j:=j) hs
      have top := room (n:=n) (m:=m) hj
      have mo (c) (hc : c<P.cols) (q : ℕ) : MO (fun u => (G u).natAbs) ww (P.term j c q) (2^expN n m (j+1)) := by
        apply MO.mono (MO.sar' (MO.sumE_range (fun l hl => MO_cmulE
          (q:=q) (rowBd l hl 0 (by decide)) (rowBd l hl 1 (by decide))
          (matrixBd l hl c hc 0 (by decide)) (matrixBd l hl c hc 1 (by decide))
          (room (by omega : j≤L)) (input_room n m L) (bp.trans_lt top)) (bs.trans_lt top)) _) bs
      have absval (u) : |G u|≤((G u).natAbs:ℤ) := (Int.abs_eq_natAbs _).le
      constructor
      · rw [code,LetsIn_append,P.length]
        refine ⟨prev,LetsIn_block _ _ _ _ (P.blockOK j) ?_⟩
        intro _ hh
        obtain ⟨u,rfl⟩ := List.mem_ofFn.mp hh
        exact allIn_of_magOK' absval (mo (u.val/2) (by have := u.isLt; unfold stride at this;omega) _).1
      · intro l hl q hq
        have lc : l<P.cols := by unfold cols;omega
        have val := P.save v j lc hq
        change (P.env v (j+1) ((if j+1=0 then 0 else P.t (j+1-1))+2*l+q)).natAbs≤_
        rw [ite_eq_right (by omega),Nat.add_one_sub_one,Nat.add_assoc,val]
        have h := (abs_eval_le' absval (P.term j l q)).trans (Int.ofNat_le.mpr (mo l lc q).2)
        rw [Int.abs_eq_natAbs] at h; exact_mod_cast h
  exact (go L le_rfl).1

theorem circuit {L n m : ℕ} (hs : P.s≤2^n) (v : ℕ → ℤ) (hv : ∀ u<P.n,(v u).natAbs≤2^m) :
    let w := W n m L
    WF (P.n*w) (P.gates w L) ∧
    (P.gates w L).length≤2+6*w^2*(L*P.stride*(4*P.s+2)) ∧
    ∀ u<P.t L,Holds (run (inBits w P.n v) (P.n*w) (P.gates w L)) (P.port w L u) w (P.env v L u) := by
  apply P.gates_spec v (by unfold W;omega) _ (P.uniform hs v hv)
  intro u hu
  exact inRange_of_abs (by rw [Int.abs_eq_natAbs];exact_mod_cast hv u hu) (input_room n m L)
end LinearQuerySynthesis.RandomSubcubic.RecordColumn.Shape

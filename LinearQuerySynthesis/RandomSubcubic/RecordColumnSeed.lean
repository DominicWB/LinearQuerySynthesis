import LinearQuerySynthesis.RandomSubcubic.RecordColumnPort
import LinearQuerySynthesis.RandomSubcubic.AddressKernel
/-! Public preparation block for the row-cache ports. Input 0 is the live
row index; remaining sources are the diagonal, D and C, all on grid e.
The program produces the row, DZ and C on a common grid 2e, without dense
diagonal multiplication or a separate cache for each possible live row. -/
namespace LinearQuerySynthesis.RandomSubcubic.RecordColumn.Seed
open SLC SLC.WExp Exec FbC
open SelC.Par (cmulE)
variable (P : Shape)
def outBits (m n e : ℕ) := 17*(m+n+e+1)
-- The phase diagonal occupies inputs 1 through 2s.
def diag (j q : ℕ) := 1+2*j+q
def scale (e : ℕ) (z : WExp) : WExp := mul (.cst (2^e)) z
def delta (W c : ℕ) : WExp :=
  let d := sub (var 0) (cst (c:ℕ))
  geZ W (sub (cst 0) (mul d d))
def seed (W e l q : ℕ) := scale e (mul (delta W l) (var (diag l q)))
def meas (e l c q : ℕ) : WExp :=
  if c<P.s then cmulE q (var (P.mat l c 0+1)) (var (P.mat l c 1+1))
    (var (diag c 0)) (var (diag c 1))
  else scale e (var (P.mat l c q+1))
def expr (W e u : ℕ) :=
  if u<2*P.s then seed W e (u/2) (u%2) else
  let a := u-2*P.s
  meas P e (a/2/P.cols) (a/2%P.cols) (a%2)
def prog (W e : ℕ) := List.ofFn fun u : Fin P.n => expr P W e u

theorem seed_ix {l q : ℕ} (hl : l<P.s) (hq : q<2) (W e : ℕ) :
    expr P W e (2*l+q)=seed W e l q := by
  simp only [expr,ite_eq_left (by omega : 2*l+q<2*P.s),
    show (2*l+q)/2=l by omega,show (2*l+q)%2=q by omega]

theorem mat_ix {c q : ℕ} (hc : c<P.cols) (hq : q<2) (l W e : ℕ) :
    expr P W e (P.mat l c q)=meas P e l c q := by
  have e0 : P.mat l c q=2*P.s+(2*(l*P.cols+c)+q) := by unfold Shape.mat Shape.stride;ring
  obtain ⟨h0,h1,h2⟩ := dec3 (a:=l) hc hq
  simp only [e0,expr,ite_eq_right (by omega : ¬ 2*P.s+(2*(l*P.cols+c)+q)<2*P.s),
    Nat.add_sub_cancel_left,h0,h1,h2]

theorem cases_ix {u : ℕ} (hu : u<P.n) :
    (∃ l<P.s, ∃ q<2,u=2*l+q) ∨ (∃ l<P.s, ∃ c<P.cols, ∃ q<2, u=P.mat l c q) := by
  by_cases h : u<2*P.s
  · exact Or.inl ⟨u/2,by omega,u%2,by omega,by omega⟩
  · let a := u-2*P.s
    have lim : a<2*(P.s*P.cols) := by dsimp [a];unfold Shape.n Shape.stride at hu; nlinarith [Nat.sub_add_cancel (le_of_not_gt h)]
    have h0 : a/2<P.s*P.cols := by omega
    have cpos : 0<P.cols := by by_contra hh; have z : P.cols=0 := by omega
                               rw [z,Nat.mul_zero] at h0;omega
    have li := (Nat.div_lt_iff_lt_mul cpos).mpr h0
    have ci := Nat.mod_lt (a/2) cpos
    have eq := Nat.div_add_mod (a/2) P.cols
    have x : a=2*(a/2)+a%2 := by omega
    refine Or.inr ⟨a/2/P.cols,li,a/2%P.cols,ci,a%2,by omega,?_⟩
    unfold Shape.mat Shape.stride
    rw [show a/2/P.cols*(2*P.cols)=2*(P.cols*(a/2/P.cols)) by ring]
    dsimp [a] at *;omega

theorem diag_lt {j q : ℕ} (hj : j<P.s) (hq : q<2) : diag j q<P.n+1 := by
  unfold diag Shape.n;omega

theorem vars (W e : ℕ) : BlkOK (prog P W e) (P.n+1) := by
  intro f hf
  obtain ⟨u,rfl⟩ := List.mem_ofFn.mp hf
  rcases cases_ix P u.isLt with ⟨l,hl,q,hq,ix⟩|⟨l,hl,c,hc,q,hq,ix⟩
  · rw [ix,seed_ix P hl hq]
    have a : 0<P.n+1 := by omega
    have z := diag_lt P hl hq
    simp [seed,scale,delta,geZ,VarsLt,a,z]
  · rw [ix,mat_ix P hc hq]
    have b (r) (hr : r<2) : P.mat l c r+1<P.n+1 := by have := P.mat_lt hl hc hr;omega
    unfold meas
    split
    · rename_i hcs
      have d := diag_lt P hcs (by decide : 0<2)
      have t := diag_lt P hcs (by decide : 1<2)
      unfold cmulE;split <;> exact ⟨⟨b 0 (by decide),by assumption⟩,b 1 (by decide),by assumption⟩
    · exact ⟨trivial,b q hq⟩

theorem expr_size {u : ℕ} (hu : u<P.n) (W e : ℕ) : (expr P W e u).size≤16 := by
  rcases cases_ix P hu with ⟨l,hl,q,hq,ix⟩|⟨l,hl,c,hc,q,hq,ix⟩
  · rw [ix,seed_ix P hl hq];simp [seed,scale,delta,size_geZ,size]
  · rw [ix,mat_ix P hc hq];unfold meas;split
    · rw [SelC.Par.size_cmulE];decide
    · simp [scale,size]
theorem size_bound (W e : ℕ) : letsSize (prog P W e) ≤ P.n*16 := by
  unfold letsSize
  have len : (prog P W e).length=P.n := List.length_ofFn
  have h : ((prog P W e).map size).sum ≤ ((prog P W e).map size).length*16 := by
    apply List.sum_le_length_nsmul
    intro x hx
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hx
    obtain ⟨u,rfl⟩ := List.mem_ofFn.mp hf
    exact expr_size P u.isLt W e
  simpa only [List.length_map,len] using h

end LinearQuerySynthesis.RandomSubcubic.RecordColumn.Seed

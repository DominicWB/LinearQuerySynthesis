import LinearQuerySynthesis.FbCirc.Ranges
import LinearQuerySynthesis.SelCirc.Size
import LinearQuerySynthesis.RandomSubcubic.WiredColumnIndex
/-! One row cache for a live column. The constant matrix on primary word
ports consists of [X | C]; an iteration produces [rnd(u X) | rnd(u C)].
Later iterations refer to the preceding row ports, rather than substituting
the expression for a row back into each product. -/
namespace LinearQuerySynthesis.RandomSubcubic.RecordColumn
open SLC SLC.WExp Exec FbC Matrix
open SelC.Par (cmulE)
set_option maxHeartbeats 450000
structure Shape where
  s : ℕ
  k : ℕ
  E : ℕ -- common dyadic scale of the inputs
  b : ℕ -- output scale
namespace Shape
variable (P : Shape)
def cols := P.s+P.k
def stride := 2*P.cols
def n := 2*P.s+P.s*P.stride
def t (j : ℕ) := P.n+j*P.stride
def row (j l q : ℕ) := (if j=0 then 0 else P.t (j-1))+2*l+q
def mat (l c q : ℕ) := 2*P.s+l*P.stride+2*c+q
def sc (j : ℕ) := if j=0 then P.E else P.b
def shift (j : ℕ) := P.sc j+P.E-P.b
def term (j c q : ℕ) := sar (sumE ((List.range P.s).map fun l =>
  cmulE q (var (P.row j l 0)) (var (P.row j l 1))
    (var (P.mat l c 0)) (var (P.mat l c 1)))) (P.shift j)
def chunk (j : ℕ) := List.ofFn (fun u : Fin P.stride => P.term j (u.val/2) (u.val%2))
def code : ℕ → List WExp
  | 0 => []
  | j+1 => code j ++ P.chunk j

theorem clen (j : ℕ) : (P.chunk j).length=P.stride := List.length_ofFn
theorem length (j : ℕ) : (P.code j).length=j*P.stride := by
  induction j with
  | zero => simp [code]
  | succ j ih => simp [code,ih,clen,Nat.succ_mul]

theorem row_lt {j l q : ℕ} (hl : l<P.s) (hq : q<2) : P.row j l q<P.t j := by
  cases j with
  | zero => simp only [row,t,ite_true,zero_add,Nat.zero_mul,Nat.add_zero,n];omega
  | succ j =>
    simp only [row,Nat.add_one_sub_one,Nat.succ_ne_zero,ite_false,t,Nat.succ_mul]
    dsimp [stride,cols];omega

theorem mat_lt {l c q : ℕ} (hl : l<P.s) (hc : c<P.cols) (hq : q<2) : P.mat l c q<P.n := by
  have h := Nat.mul_le_mul_right P.stride hl
  rw [Nat.succ_mul] at h
  unfold mat n; dsimp [stride] at *;omega

theorem term_vars {j c q : ℕ} (hc : c<P.cols) : (P.term j c q).VarsLt (P.t j) := by
  apply varsLt_sumE
  intro _ hx
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hx
  have h := List.mem_range.mp hl
  have h₀ := P.row_lt (j:=j) h (by decide : 0<2)
  have h₁ := P.row_lt (j:=j) h (by decide : 1<2)
  have m₀ := (P.mat_lt h hc (by decide : 0<2)).trans_le (Nat.le_add_right P.n (j*P.stride))
  have m₁ := (P.mat_lt h hc (by decide : 1<2)).trans_le (Nat.le_add_right P.n (j*P.stride))
  unfold cmulE; split <;> exact ⟨⟨h₀,by assumption⟩,h₁,by assumption⟩

theorem blockOK (j : ℕ) : BlkOK (P.chunk j) (P.t j) := by
  intro e he
  obtain ⟨u,rfl⟩ := List.mem_ofFn.mp he
  exact P.term_vars (by have := u.isLt; unfold stride at this; omega)

theorem ok (L : ℕ) : LetsOK (P.code L) P.n := by
  induction L with
  | zero => intro j hj; simp [code] at hj
  | succ L ih => apply LetsOK_append ih; rw [P.length]; exact (P.blockOK L).letsOK

theorem term_size (j c q : ℕ) : (P.term j c q).size≤4*P.s+2 := by
  obtain h := SelC.Par.size_sumE_range (m:=P.s) (c:=3) (f:=fun l =>
    cmulE q (var (P.row j l 0)) (var (P.row j l 1)) (var (P.mat l c 0)) (var (P.mat l c 1))) (fun _ _ => (SelC.Par.size_cmulE ..).le)
  change _+1≤_;omega

theorem code_size (L : ℕ) : letsSize (P.code L)≤L*P.stride*(4*P.s+2) := by
  induction L with
  | zero => simp [code,letsSize]
  | succ L ih =>
    rw [code,letsSize_append,Nat.succ_mul,Nat.add_mul]
    apply Nat.add_le_add ih
    unfold letsSize
    have h : ((P.chunk L).map size).sum ≤ ((P.chunk L).map size).length*(4*P.s+2) := by
      apply List.sum_le_length_nsmul
      intro x hx; obtain ⟨e,he,rfl⟩ := List.mem_map.mp hx
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp he
      exact P.term_size L _ _
    simpa only [List.length_map,clen] using h

def env (v : ℕ → ℤ) (L : ℕ) := letsEval (P.code L) v P.n

theorem old (v : ℕ → ℤ) {u j : ℕ} (hu : u<P.t j) : P.env v (j+1) u=P.env v j u := by
  unfold env; rw [code,letsEval_append,P.length];exact letsEval_lt _ _ _ hu

theorem save (v : ℕ → ℤ) (j : ℕ) {c q : ℕ} (hc : c<P.cols) (hq : q<2) :
    P.env v (j+1) (P.t j+(2*c+q))=(P.term j c q).eval (P.env v j) := by
  have ix : 2*c+q<P.stride := by unfold stride;omega
  unfold env
  rw [code,letsEval_append,P.length]
  change letsEval (P.chunk j) _ (P.t j) _=_
  rw [letsEval_block _ _ _ (P.blockOK j),bEnv_at _ _ _ _ (P.clen j ▸ ix)]
  simp only [chunk,List.getElem_ofFn]
  rw [show (2*c+q)/2=c by omega,show (2*c+q)%2=q by omega]

theorem persist (v : ℕ → ℤ) {i j u : ℕ} (hi : i≤j) (hu : u<P.t i) :
    P.env v j u=P.env v i u := by
  induction j,hi using Nat.le_induction with
  | base => rfl
  | succ j hj ih =>
    exact (P.old v (hu.trans_le (Nat.add_le_add_left (Nat.mul_le_mul_right P.stride hj) P.n))).trans ih

def gates (W L : ℕ) := wcirc W P.n (letsProg P.n (P.code L))
def port (W L u : ℕ) := wout W P.n (letsProg P.n (P.code L)) (letsReg P.n (P.code L) u)

theorem gates_spec {W L : ℕ} (v : ℕ → ℤ) (hW : 1≤W) (hin : ∀ u<P.n,InRange W (v u))
    (hguard : LetsIn W (P.code L) v P.n) :
    WF (P.n*W) (P.gates W L) ∧
    (P.gates W L).length≤2+6*W^2*(L*P.stride*(4*P.s+2)) ∧
    ∀ u<P.t L,Holds (run (inBits W P.n v) (P.n*W) (P.gates W L)) (P.port W L u) W (P.env v L u) := by
  obtain ⟨wf,val,h⟩ := letCirc_spec hW (P.ok L) v hin hguard
  exact ⟨wf,h.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (P.code_size L)) _),fun u hu => val u (by rw [P.length]; exact hu)⟩
end Shape
end LinearQuerySynthesis.RandomSubcubic.RecordColumn

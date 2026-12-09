import LinearQuerySynthesis.RandomSubcubic.RecordTerminalBatch
import LinearQuerySynthesis.RandomSubcubic.WiredTerminalFloor

/-! Install an indexed family of equal-shape arithmetic programs on live
word pins. This is used for one prefix-floor program and d phase programs;
the caller supplies the already proved standalone circuit on each job's
actual input, not a precomputed output. -/
namespace LinearQuerySynthesis.RandomSubcubic.RecordTerminalJobs
open SLC Exec TermS WiredProduct ComplexWireChain WiredTerminal
set_option maxHeartbeats 1000000
structure Op where
  w : ℕ
  arity : ℕ
  code : List Gt
  refs : ℕ → List ℕ

namespace Op
def size (A : Op) := A.arity*A.w+A.code.length+1
def one (A : Op) (base : ℕ) (p : ℕ→List ℕ) := link base (RecordTerminalBatch.flat A.w A.arity p) A.code
def out (A : Op) (base j : ℕ) := (A.refs j).map (port base (A.arity*A.w+A.code.length))
theorem size_one (A : Op) (base : ℕ) (p : ℕ→List ℕ) : (A.one base p).length=A.size := by
  simp [one,size,WiredProduct.length,RecordTerminalBatch.flat]
def jobs (A : Op) (base : ℕ) (p : ℕ→ℕ→List ℕ) : ℕ → List Gt
  | 0=>[]
  | k+1=>A.jobs base p k ++ A.one (base+k*A.size) (p k)
theorem size_jobs (A : Op) (base : ℕ) (p : ℕ→ℕ→List ℕ) (k : ℕ) : (A.jobs base p k).length=k*A.size := by
  induction k with
  | zero=>simp [jobs]
  | succ k ih=>rw [jobs,List.length_append,ih,size_one,Nat.succ_mul]

theorem exec (A : Op) (base m r : ℕ) (x : Mem) (p : ℕ→ℕ→List ℕ) (v ans : ℕ→ℕ→ℤ) (hw:0<A.w)
    (wf:WF (A.arity*A.w) A.code)
    (H:∀ k<m,∀ j<A.arity,Holds x (p k j) A.w (v k j) ∧ Below base (p k j))
    (raw:∀ k<m,∀ j<r,Holds (run (inBits A.w A.arity (v k)) (A.arity*A.w) A.code) (A.refs j) A.w (ans k j)) :
    let G:=A.jobs base p m
    WF base G ∧ G.length=m*A.size ∧ ∀ k<m,∀ j<r,let ps:=A.out (base+k*A.size) j;
      Holds (run x base G) ps A.w (ans k j) ∧ Below (base+G.length) ps := by
  have go (l) (hl:l≤m) : WF base (A.jobs base p l) ∧
      ∀ k<l,∀ j<r, let ps:=A.out (base+k*A.size) j;
        Holds (run x base (A.jobs base p l)) ps A.w (ans k j) ∧ Below (base+(A.jobs base p l).length) ps := by
    induction l with
    | zero=>exact ⟨(fun i h=>by simp [jobs] at h),fun k hk=>by omega⟩
    | succ l ih=>
      obtain ⟨before,prev⟩:=ih (by omega)
      let G:=A.jobs base p l
      let y:=run x base G
      let z:=base+l*A.size
      let ps:=RecordTerminalBatch.flat A.w A.arity (p l)
      have ll : G.length=l*A.size := size_jobs ..
      have pl : ps.length=A.arity*A.w := List.length_ofFn
      have bv (j) (hj:j<A.arity) : Holds y (p l j) A.w (v l j) ∧ Below z (p l j) := by
        obtain ⟨hh,bb⟩:=H l (by omega) j hj
        exact ⟨hh.run bb _,bb.mono (Nat.le_add_right ..)⟩
      obtain ⟨bb,dd⟩:=RecordTerminalBatch.pin_spec hw (v l) y (p l) bv
      have w' : WF ps.length A.code := pl.symm ▸ wf
      have wone : WF z (A.one z (p l)) := link_wf _ _ _ bb w'
      rw [jobs,run_append]
      refine ⟨WF_append before (ll.symm ▸ wone),?_⟩
      intro k hk j hj
      by_cases eq:k=l
      · subst k
        have hloc:Holds (run (input y ps) ps.length A.code) (A.refs j) A.w (ans l j):= by
          rw [show input y ps=inBits A.w A.arity (v l) from dd,pl]
          exact raw l (by omega) j hj
        obtain ⟨R,B⟩:=WiredPhaseGrid.linked_word y ps A.code _ bb w' hloc
        rw [pl] at R B
        change Holds (run y (base+G.length) (A.one z (p l))) (A.out z j) _ _ ∧ _
        rw [ll]
        refine ⟨R,?_⟩
        change Below (base+(G++A.one z (p l)).length) (A.out z j)
        rw [List.length_append,ll,←Nat.add_assoc];exact B
      · obtain ⟨hh,bbb⟩:=prev k (by omega) j hj
        refine ⟨hh.run bbb _,?_,⟩
        exact bbb.mono (by simp only [List.length_append];omega)
  exact ⟨(go m le_rfl).1,size_jobs ..,(go m le_rfl).2⟩
end Op

def floors (d Q E w : ℕ) : Op := ⟨w,2*d,WiredTerminalFloor.code d Q E w,WiredTerminalFloor.out d Q E w⟩
def phases (M prec b : ℕ) : Op := ⟨WiredTerminalPhase.width M prec b,2,WiredTerminalPhase.code M prec b,
  fun _=>WiredTerminalPhase.out M prec b⟩
def Z (v : ℕ→ℤ) (E i : ℕ) : QC := ⟨(v (2*i):ℚ)/2^E,(v (2*i+1):ℚ)/2^E⟩

theorem terminal_floors {d Q E w M base : ℕ} (x : Mem) (p : ℕ→List ℕ) (v : ℕ→ℤ)
    (hw:1≤w) (hv:∀ i<2*d, |v i|≤M) (hm:M<2^(w-1)) (hq:Q<2^(w-1))
    (cap:(Q+1)*((d+1)*(M*M+M*M))<2^(w-1)) (H:∀ j<2*d,Holds x (p j) w (v j) ∧ Below base (p j)) :
    let A:=floors d Q E w
    let G:=A.jobs base (fun _=>p) 1
    WF base G ∧ G.length≤2*d*w+(2+6*w^2*((d+1)*(4*d+4)))+1 ∧
      ∀ j≤d,let ps:=A.out base j; Holds (run x base G) ps w (cumF Q (WiredTerminalFloor.signal d E v) j:ℤ)
        ∧ Below (base+G.length) ps := by
  obtain ⟨wf,out,len⟩:=WiredTerminalFloor.circuit d Q E w M v hw hv hm hq cap
  let A:=floors d Q E w
  obtain ⟨wfg,sz,res⟩:=A.exec base 1 (d+1) x (fun _=>p) (fun _=>v)
    (fun _ j=>(cumF Q (WiredTerminalFloor.signal d E v) j:ℤ)) hw wf (fun _ _=>H) (fun _ _ j hj=>out j (by omega))
  refine ⟨wfg,?_,fun j hj=>by simpa [A,floors] using res 0 (by decide) j (by omega)⟩
  rw [sz,Nat.one_mul];exact Nat.add_le_add_right (Nat.add_le_add_left len _) _

theorem terminal_phases {d M E prec b base : ℕ} (x : Mem) (p : ℕ→List ℕ) (v : ℕ→ℤ)
    (hp:7≤prec) (hb:1≤b) (hv:∀ j<2*d,(v j).natAbs≤2^M)
    (H:∀ j<2*d,Holds x (p j) (WiredTerminalPhase.width M prec b) (v j) ∧ Below base (p j)) :
    let A:=phases M prec b
    let G:=A.jobs base (fun k j=>p (2*k+j)) d
    WF base G ∧ G.length≤d*(2*A.w+(2+6*A.w^2*(AngC.nA b*(3*b+20)))+1) ∧
    ∀ k<d, let ps:=A.out (base+k*A.size) 0; Holds (run x base G) ps A.w (angleIdx prec b (Z v E k):ℤ) ∧ Below (base+G.length) ps := by
  let A:=phases M prec b
  have hW : 0<A.w := by dsimp [A,phases,WiredTerminalPhase.width];omega
  have per (k) (hk:k<d) := WiredTerminalPhase.circuit M E prec b (fun j=>v (2*k+j)) hp hb
    (fun j hj=>hv _ (by omega))
  have wf : WF (2*A.w) A.code := by
    have inp (i:ℕ) (_:i<2) : (0:ℤ).natAbs≤2^M := by simp
    exact (WiredTerminalPhase.circuit M E prec b (fun _=>0) hp hb inp).1
  obtain ⟨wfg,sz,res⟩ := A.exec base d 1 x (fun k j=>p (2*k+j)) (fun k j=>v (2*k+j))
    (fun k _=>(angleIdx prec b (Z v E k):ℤ)) hW wf (fun k hk j hj=>H _ (by change j<2 at hj; omega)) (by
      intro k hk j _;dsimp only [A,phases];simpa only [Nat.add_zero,Z] using (per k hk).2.2)
  refine ⟨wfg,sz.trans_le (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.add_le_add_left
    (WiredTerminalPhase.count M prec b) _) _)),fun k hk=>res k hk 0 (by decide)⟩

end LinearQuerySynthesis.RandomSubcubic.RecordTerminalJobs

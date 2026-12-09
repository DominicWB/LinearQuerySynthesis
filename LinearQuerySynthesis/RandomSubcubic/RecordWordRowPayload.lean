import LinearQuerySynthesis.RandomSubcubic.RecordWordRow
import LinearQuerySynthesis.RandomSubcubic.RecordWordRowFloors

/-! The *two actual randomised row words* (fields 2 and 3) from the
frequency decoder's degree, distinct-memberships and acceptance, and the
address fields. Both output ports belong to one fixed gate list. -/
namespace LinearQuerySynthesis.RandomSubcubic.RecordWordRow.Layout
open SLC Exec WiredProduct RwC RwC.RPar
attribute [local instance 2000] Enum.instPi
set_option maxHeartbeats 1100000
variable (L : Layout)
def gateList := L.gs ++ [.const 0]
def leftPins := (L.loc 0).take L.R.K₁ ++ (L.loc 7).take L.R.K₂
def rightPins := List.replicate L.R.K₁ (L.base+L.gs.length) ++ (L.loc 8).take L.R.K₂

theorem payload {M : ℕ} [NeZero M] [NeZero L.R.k] [NeZero L.R.B] {q m Aq ok : ℕ} {u : ℕ → ℕ} {v : ℕ → ℤ}
    (S : L.R.RIn L.q L.m L.u L.ok L.o v q m Aq u ok)
    (t : Grid M L.R.L × (Fin (L.R.L+1) × Fin L.R.k))
    (P : ℕ) (off : Fin L.R.Q) (lb : Fin L.R.K₁ → ZMod 2)
    (em : t.2.1.val=L.R.mN q) (ea : t.2.2.val=L.R.aN q)
    (ofld : off.val=L.R.offN q) (label : bitsNat lb=L.R.NN q)
    (hm : m=((-t.1).1).val) (ha : ok=if (decodeQ (s:=L.R.s) P (-t.1)).isSome then 1 else 0)
    (members : ∀ μ, decodeQ (s:=L.R.s) P (-t.1)=some μ → ∀ j (hj : j<L.R.s),
      u j=if (⟨j,hj⟩ : Fin L.R.s)∈μ then 1 else 0)
    (hL : L.R.L<M) (ht : Aq+1≤L.R.tD) (hw : L.R.tD*(11*L.R.L+26)<L.R.W-1)
    (hin : ∀ i<L.o, InRange L.R.W (v i)) (hB : L.R.B*((L.R.Q+1)*(L.R.Q+1)) ≤ 2^Aq)
    (hk₁ : L.R.K₁≤L.R.W) (hk₂ : L.R.K₂≤L.R.W) :
    let x := run (L.memory v) L.base L.gateList
    WF L.base L.gateList ∧ L.gateList.length≤L.cost+1 ∧
      Below (L.base+L.gateList.length) L.leftPins ∧ Below (L.base+L.gateList.length) L.rightPins ∧
      L.leftPins.map x = List.ofFn (rowWord₁C (s:=L.R.s) P L.R.K₁ L.R.K₂ L.R.Q L.R.B (0:Fin L.R.k) t off).val ∧
      L.rightPins.map x = List.ofFn (rowWord₂C (s:=L.R.s) P L.R.K₁ L.R.K₂ L.R.Q L.R.B (0:Fin L.R.k) t lb).val := by
  let F := RowS.Fl (s:=L.R.s) P L.R.Q t
  have correct (j : ℕ) : L.R.FN q m ok u j=F j := RecordWordRowFloors.correct L.R P q m ok u t hL em ea hm ha members j
  have hzero : F 0 = 0 := RowS.flI_zero ..
  have last : F L.R.X=L.R.Q := RowS.flI_card P t _
  have mono : Monotone F := RowS.flI_mono _ (RowS.rowMass_nonneg P t)
  obtain ⟨j,jX,lo,hi⟩ := Prm.sel_exists hzero last off.isLt
  have all : L.R.Valid q m Aq u ok j := {
    hx₁ := jX
    hsel := by
      intro i _
      rw [correct,correct,←ofld]
      exact ⟨fun h => Prm.sel_unique mono h ⟨lo,hi⟩,fun h => h ▸ ⟨lo,hi⟩⟩
    hFQ := fun a h => (correct a).le.trans (RowS.flI_le P t _ h)
    hm2 := by rw [correct,correct];exact mono (Nat.le_succ _)
    hBQ := hB }
  obtain ⟨wf,sz,bounds,a,b,c⟩ := L.fields S all ht hw hin
  let orig := run (L.memory v) L.base L.gs
  let n := L.base+L.gs.length
  let x := run orig n [.const 0]
  have eqg : run (L.memory v) L.base L.gateList=x := run_append ..
  have eqn : L.base+L.gateList.length=n+1 := by simp [gateList,n,Nat.add_assoc]
  have old {ps : List ℕ} (hp : Below n ps) : ps.map x=ps.map orig :=
    List.map_congr_left (fun p m => run_lt _ _ _ (hp _ m))
  have bit0 : x n=0 := run_cons_self ..
  let data (z : ℕ) := TermS.recIdx L.R.Q L.R.B (F z) (F (z+1)-F z) 0
  have equiv (z : ℕ) : L.packed q m ok u z=data z := by simp only [packed,Layout.F,correct,data]
  have label' : L.R.x2N q=(if bitsNat lb<L.R.X then bitsNat lb else 0) := by
    unfold x2N;rw [←label];have h := S.x2_lt
    have pos := jX
    by_cases c : bitsNat lb<L.R.X
    · rw [ite_eq_left c,ite_eq_left (by omega)]
    · rw [ite_eq_right c,ite_eq_right (by omega)]
  have narrow {ps : List ℕ} {k : ℕ} (h : Below n ps) : Below n (ps.take k) := fun _ m => h _ (List.mem_of_mem_take m)
  have zB : Below (n+1) (List.replicate L.R.K₁ n) := fun _ m => (List.mem_replicate.mp m).2 ▸ (Nat.lt_succ_self _)
  have hold (i : ℕ) (hi' : i<9) (k d : ℕ) (hk : k≤L.R.W) (z : Holds orig (L.loc i) L.R.W d) :
      ((L.loc i).take k).map x=List.ofFn (natBits k d) :=
    (old (narrow (bounds _ hi'))).trans (RecordWordPerm.code_bits _ z hk)
  dsimp only
  rw [eqg,eqn]
  refine ⟨WF_append wf (fun i _ => by cases i <;> trivial),?_,?_,?_,?_,?_⟩
  · simpa [gateList] using Nat.succ_le_succ sz
  · exact fun _ m => ((List.mem_append.mp m).elim (narrow (bounds 0 (by decide)) _) (narrow (bounds 7 (by decide)) _)).trans_le (Nat.le_succ _)
  · intro i m
    exact (List.mem_append.mp m).elim (zB i) (fun h => (narrow (bounds 8 (by decide)) i h).trans_le (Nat.le_succ _))
  · let y : TgR L.R.L L.R.s (Fin L.R.k) := Enum.equiv.symm ⟨j,jX⟩
    have num : (Enum.equiv y).val=j := by simp [y]
    simp only [leftPins,List.map_append,hold 0 (by decide) _ _ hk₁ a,hold 7 (by decide) _ _ hk₂ b,
      rowWord₁C_val,RowS.wordR₁_row P t off y (num ▸ lo) (num ▸ hi),List.ofFn_fin_append,num,equiv]
    rfl
  · simp only [rightPins,List.map_append,List.map_replicate,show L.base+L.gs.length=n from rfl,bit0,
      hold 8 (by decide) _ _ hk₂ c,rowWord₂C_val,RowS.wordR₂_row,List.ofFn_fin_append,equiv,label']
    exact congrArg (· ++ _) (List.ofFn_const _ _).symm
end LinearQuerySynthesis.RandomSubcubic.RecordWordRow.Layout

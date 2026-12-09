import LinearQuerySynthesis.FbCirc.RowRange
import LinearQuerySynthesis.Elem.WordPerm
import LinearQuerySynthesis.RandomSubcubic.RecordWordPerm

/-! Direct post-decoder row-record circuit. The frequency row program (`RwC`)
already obtains the selected label and both packed data integers *before*
its angle/parity suffix. We compile only that prefix, a single time, and
extract both raw payloads, not K separately probed parities. -/
namespace LinearQuerySynthesis.RandomSubcubic.RecordWordRow
open SLC WExp Exec WiredProduct RwC RwC.RPar
set_option maxHeartbeats 600000

structure Layout where
  R : RPar
  q : ℕ
  m : ℕ
  u : ℕ
  ok : ℕ
  o : ℕ
  earlier : q<o ∧ m<o ∧ u+R.s≤o ∧ ok<o

namespace Layout
variable (L : Layout)
def es := List.ofFn (fun j : Fin L.R.nPre => L.R.preE L.q L.m L.u L.ok L.o j)
def gs := wcirc L.R.W L.o (letsProg L.o L.es)
def loc (j : ℕ) := wout L.R.W L.o (letsProg L.o L.es) (letsReg L.o L.es (L.o+L.R.oD+j))
def base := L.o*L.R.W
def memory (v : ℕ → ℤ) := inBits L.R.W L.o v

def F (q m ok : ℕ) (u : ℕ → ℕ) (j : ℕ) := FN L.R q m ok u j
def packed (q m ok : ℕ) (u : ℕ → ℕ) (j : ℕ) :=
  TermS.recIdx L.R.Q L.R.B (L.F q m ok u j) (L.F q m ok u (j+1)-L.F q m ok u j) 0

def cost := 2+6*L.R.W^2*(L.R.nPre*(11*L.R.L+3*L.R.X+L.R.s+30))

/-- Expose the three live output registers. The `RIn` fixed point can be
computed without installing the omitted gate/angle suffix; only its initial
o words occur on the input pins. -/
theorem fields {q m Aq ok j : ℕ} {u : ℕ → ℕ} {v : ℕ → ℤ}
    (S : L.R.RIn L.q L.m L.u L.ok L.o v q m Aq u ok)
    (V : L.R.Valid q m Aq u ok j) (htA : Aq+1≤L.R.tD) (hw : L.R.tD*(11*L.R.L+26)<L.R.W-1)
    (hin : ∀ i<L.o, InRange L.R.W (v i)) :
    let x := run (L.memory v) L.base L.gs
    WF L.base L.gs ∧ L.gs.length≤L.cost ∧
    (∀ a, a<9 → Below (L.base+L.gs.length) (L.loc a)) ∧
    Holds x (L.loc 0) L.R.W (j:ℤ) ∧
    Holds x (L.loc 7) L.R.W (L.packed q m ok u j:ℤ) ∧
    Holds x (L.loc 8) L.R.W (L.packed q m ok u (x2N L.R q):ℤ) := by
  have hok : LetsOK L.es L.o := FbC.letsOK_ofFn (fun j =>
    L.R.preE_vars L.earlier.1 L.earlier.2.1 L.earlier.2.2.1 L.earlier.2.2.2 j.isLt)
  have fix : letsEval L.es v L.o=v := letsEval_eq_self _ _ _ S.fixPre
  have safe : LetsIn L.R.W L.es v L.o := by
    apply LetsIn_of_fix _ _ _ _ hok
    intro t ht
    rw [fix]
    rw [show L.es[t]=L.R.preE L.q L.m L.u L.ok L.o t from List.getElem_ofFn ..]
    exact S.pre_allIn V htA hw (by simpa only [es,List.length_ofFn] using ht)
  have positive : 1≤L.R.W := by omega
  obtain ⟨wf,vals,sz⟩ := letCirc_spec positive hok v hin safe
  have cap := FbC.letsSize_ofFn_le (fun j : Fin L.R.nPre => L.R.size_preE L.q L.m L.u L.ok L.o j)
  have index (a : ℕ) (ha : a<9) : L.o+L.R.oD+a<L.o+L.es.length := by simp [es,RPar.nPre];omega
  have wval (a : ℕ) (ha : a<9) := vals _ (index a ha)
  have sizes : L.gs.length ≤ L.cost := sz.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ cap) _)
  have h1 := S.agg1 V.hx₁ V.hsel
  have h2 := S.agg2
  have mono : FN L.R q m ok u j≤FN L.R q m ok u (j+1) := by
    have h := (V.hsel j V.hx₁).2 rfl
    omega
  have rec₁ : v (L.o+L.R.oD+7)=(L.packed q m ok u j:ℤ) := by
    rw [S.rec1_val,S.len1_val,h1.2.1,h1.2.2];unfold packed TermS.recIdx F;push_cast [mono];ring
  have rec₂ : v (L.o+L.R.oD+8)=(L.packed q m ok u (x2N L.R q):ℤ) := by
    rw [S.rec2_val,S.len2_val,h2.1,h2.2];unfold packed TermS.recIdx F;push_cast [V.hm2];ring
  dsimp only
  refine ⟨wf,sizes,fun a ha => Elem.letCirc_below positive hok v hin safe _ (index a ha),?_,?_,?_⟩
  · simpa only [gs,loc,memory,base,fix,h1.1] using wval 0 (by decide)
  · simpa only [gs,loc,memory,base,fix,rec₁] using wval 7 (by decide)
  · simpa only [gs,loc,memory,base,fix,rec₂] using wval 8 (by decide)

end Layout
end LinearQuerySynthesis.RandomSubcubic.RecordWordRow

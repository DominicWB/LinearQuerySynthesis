import LinearQuerySynthesis.RandomSubcubic.RecordWordRowPayload

/-! Removing the fixed-point interface from the row-record proof. The
omitted suffix is used only to identify the unique let-program values: its
outputs are never input bits or emitted Boolean gates. -/
namespace LinearQuerySynthesis.RandomSubcubic.RecordWordRow.Layout
open SLC Exec RwC RwC.RPar
set_option maxHeartbeats 600000
variable (L : Layout)

structure Raw (v : ℕ→ℤ) (q m Aq ok : ℕ) (u : ℕ→ℕ) : Prop where
  tagWidth : L.R.K₁+L.R.K₂+L.R.Kh+L.R.bF≤L.o
  qread : v L.q=q
  qcap : q<2^Aq
  mread : v L.m=m
  mcap : m<2^Aq
  uread : ∀ j<L.R.s, v (L.u+j)=(u j:ℤ) ∧ u j≤1
  okread : v L.ok=ok ∧ ok≤1
  cWB : 0<L.R.cWB ∧ L.R.cWB≤2^Aq
  cWc : 0<L.R.cWc ∧ L.R.cWc≤2^Aq
  cMA : 0<L.R.cMA ∧ L.R.cMA≤2^Aq
  rad : L.R.cMA=(L.R.L+1)*L.R.k
  k : 0<L.R.k
  size : L.R.Q*(L.R.X+1)+L.R.X+L.R.L+L.R.s ≤ 2^Aq
  tD : 2^Aq*2^Aq ≤ 2^L.R.tD
  width : Aq+4<L.R.W-1
  bF : 1≤L.R.bF
  workspace : 3*GtC.Ks L.R.qQ L.R.bF+(GtC.pF L.R.bF+3)*(L.R.bF+1)+8<L.R.W-1

def vals (v : ℕ→ℤ) := letsEval (L.R.Row L.q L.m L.u L.ok L.o) v L.o

theorem Raw.fixed {v : ℕ→ℤ} {q m Aq ok : ℕ} {u : ℕ→ℕ} (H : L.Raw v q m Aq ok u) :
    L.R.RIn L.q L.m L.u L.ok L.o (L.vals v) q m Aq u ok := by
  have h := L.earlier
  have pre (j : ℕ) (hj:j<L.o) : L.vals v j=v j := letsEval_lt _ _ _ hj
  have wf := L.R.Row_ok h.1 h.2.1 h.2.2.1 h.2.2.2 H.tagWidth H.bF
  refine ⟨isFix_letsEval wf v,(pre _ h.1).trans H.qread,H.qcap,(pre _ h.2.1).trans H.mread,H.mcap,?_,
    (pre _ h.2.2.2) ▸ H.okread,H.cWB,H.cWc,H.cMA,H.rad,H.k,H.size,H.tD,H.width,H.bF,H.workspace⟩
  intro j hj
  have bl := h.2.2.1
  rw [pre _ (by omega)];exact H.uread j hj

theorem source {v : ℕ→ℤ} (wp : 0<L.R.W) : L.memory (L.vals v)=L.memory v := by
  funext j
  unfold memory inBits
  by_cases h : j<L.o*L.R.W
  · rw [ite_eq_left h,ite_eq_left h,show L.vals v (j/L.R.W)=v (j/L.R.W) from
      letsEval_lt _ _ _ ((Nat.div_lt_iff_lt_mul wp).mpr h)]
  · rw [ite_eq_right h,ite_eq_right h]

theorem actual {M : ℕ} [NeZero M] [NeZero L.R.k] [NeZero L.R.B] {q m Aq ok : ℕ} {u : ℕ→ℕ} (v : ℕ→ℤ)
    (H : L.Raw v q m Aq ok u) (t : Grid M L.R.L × (Fin (L.R.L+1) × Fin L.R.k))
    (P : ℕ) (off : Fin L.R.Q) (lb : Fin L.R.K₁ → ZMod 2)
    (em : t.2.1.val=L.R.mN q) (ea : t.2.2.val=L.R.aN q) (ofld : off.val=L.R.offN q) (label : bitsNat lb=L.R.NN q)
    (hm : m=((-t.1).1).val) (ha : ok=if (decodeQ (s:=L.R.s) P (-t.1)).isSome then 1 else 0)
    (members : ∀ μ, decodeQ (s:=L.R.s) P (-t.1)=some μ → ∀ j (hj:j<L.R.s),u j=if (⟨j,hj⟩ : Fin L.R.s)∈μ then 1 else 0)
    (hL : L.R.L<M) (ht : Aq+1≤L.R.tD) (hw : L.R.tD*(11*L.R.L+26)<L.R.W-1)
    (hin : ∀ i<L.o, InRange L.R.W (v i)) (hB : L.R.B*((L.R.Q+1)*(L.R.Q+1))≤2^Aq)
    (hk₁ : L.R.K₁≤L.R.W) (hk₂ : L.R.K₂≤L.R.W) :
    let x := run (L.memory v) L.base L.gateList
    WF L.base L.gateList ∧ L.gateList.length≤L.cost+1 ∧
    Below (L.base+L.gateList.length) L.leftPins ∧ Below (L.base+L.gateList.length) L.rightPins ∧
    L.leftPins.map x=List.ofFn (rowWord₁C (s:=L.R.s) P L.R.K₁ L.R.K₂ L.R.Q L.R.B (0:Fin L.R.k) t off).val ∧
    L.rightPins.map x=List.ofFn (rowWord₂C (s:=L.R.s) P L.R.K₁ L.R.K₂ L.R.Q L.R.B (0:Fin L.R.k) t lb).val := by
  have hv j (hj:j<L.o) : L.vals v j=v j := letsEval_lt _ _ _ hj
  have good := L.payload (H.fixed L) t P off lb em ea ofld label hm ha members hL ht hw
    (fun i h => (hv i h) ▸ hin i h) hB hk₁ hk₂
  have pos : 0<L.R.W := by have := H.width;omega
  simpa only [L.source pos] using good

end LinearQuerySynthesis.RandomSubcubic.RecordWordRow.Layout

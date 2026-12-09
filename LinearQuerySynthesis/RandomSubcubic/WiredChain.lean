import LinearQuerySynthesis.RandomSubcubic.WiredProduct
import LinearQuerySynthesis.RandomSubcubic.SinglePath
import LinearQuerySynthesis.Refined.ArithCirc

/-! A single bounded-fan-in circuit following a history. Per-level circuits
are ordinary lists of gates and explicit pin lists. At level i only *one*
child circuit is installed; its result is discarded on an early answer.
No tree of phase histories, success cases or missed candidates is expanded.
This is a composition theorem: constructing the stage circuits with the
required semantics and cost is a separate hypothesis. -/
namespace LinearQuerySynthesis.RandomSubcubic.WiredChain
open SLC WiredProduct Refined.XC

structure Circuit where
  code : List Gt
  out : List ℕ

structure Step where
  code : List Gt
  flag : ℕ
  answer : List ℕ
  child : List ℕ

structure CircuitOK (n w : ℕ) (c : Circuit) : Prop where
  wf : WF n c.code
  live : Below (n+c.code.length) c.out
  width : c.out.length = w

structure StepOK (n m w : ℕ) (s : Step) : Prop where
  wf : WF n s.code
  flag : s.flag < n+s.code.length
  answer : Below (n+s.code.length) s.answer
  width : s.answer.length = w
  child : Below (n+s.code.length) s.child
  next : s.child.length = m

/-- Compile a node around an already generated child. Child wires are
copied once, relocated once and selected with three primitive gates per
answer bit. The emitted list never branches on a run-time bit. -/
def node (n : ℕ) (s : Step) (c : Circuit) : Circuit :=
  let b := n+s.code.length
  let body := link b s.child c.code
  let childOut := c.out.map (port b (s.child.length+c.code.length))
  let k := b+body.length
  ⟨s.code ++ (body ++ muxW k s.flag s.answer childOut), muxOut k s.answer childOut⟩

theorem node_layout {n m w : ℕ} {s : Step} {c : Circuit}
    (hs : StepOK n m w s) (hc : CircuitOK m w c) :
    CircuitOK n w (node n s c) ∧ (node n s c).code.length =
      s.code.length+(m+c.code.length+1)+3*w := by
  let b := n+s.code.length
  let body := link b s.child c.code
  let out := c.out.map (port b (s.child.length+c.code.length))
  let k := b+body.length
  have hb : body.length=m+c.code.length+1 := (length ..).trans (by rw [hs.next])
  have hw := link_wf b s.child c.code hs.child (hs.next.symm ▸ hc.wf)
  have hlen : s.answer.length=out.length := hs.width.trans (by simp [out,hc.width])
  have haddr : Below k out := by
    intro j hj
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hj
    have hp := port_lt b (s.child.length+c.code.length) v
    change _ < b+body.length
    rw [hb,←hs.next]; omega
  have hbase : b≤k := Nat.le_add_right .. 
  have hsize := muxW_length k s.flag s.answer out hlen
  have hout := muxOut_length k s.answer out hlen
  have htop : (node n s c).code.length = s.code.length+(m+c.code.length+1)+3*w := by
    change (s.code ++ (body ++ muxW k s.flag s.answer out)).length=_
    simp only [List.length_append,hsize,hb,hs.width]; omega
  refine ⟨⟨?_,?_,hout.trans hs.width⟩,htop⟩
  · exact WF_append hs.wf (WF_append hw (muxW_WF _ _ _ _ hlen (hs.answer.mono hbase) haddr
      (hs.flag.trans_le hbase)))
  · intro q hq
    have ht := (muxOut_bound k s.answer out q hq).2
    rw [htop]; dsimp only [k,b] at ht
    rw [hb,hs.width] at ht; omega

def evaluate (n : ℕ) (c : Circuit) (v : Mem) := c.out.map (run v n c.code)

/-- Bitwise equality, not merely equality after dropping leading zeros. -/
private theorem word_eq {v w : Mem} {as bs : List ℕ}
    (len : as.length=bs.length) (eq : numW v as = numW w bs) : as.map v=bs.map w := by
  induction as generalizing bs with
  | nil => cases bs <;> simp_all
  | cons i is ih =>
    cases bs with
    | nil => simp at len
    | cons j js =>
      have a := ZMod.val_lt (v i)
      have b := ZMod.val_lt (w j)
      simp only [numW] at eq
      have e : (v i).val=(w j).val := by omega
      exact List.cons_eq_cons.mpr ⟨ZMod.val_injective 2 e,ih (by simpa using len) (by omega)⟩

theorem node_value {n m w : ℕ} {s : Step} {c : Circuit} (hs : StepOK n m w s)
    (hc : CircuitOK m w c) (v : Mem) :
    let a := run v n s.code
    evaluate n (node n s c) v =
      if a s.flag=1 then s.answer.map a else evaluate m c (input a s.child) := by
  let b := n+s.code.length
  let a := run v n s.code
  let body := link b s.child c.code
  let done := run a b body
  let out := c.out.map (port b (s.child.length+c.code.length))
  let k := b+body.length
  have hbase : b≤k := Nat.le_add_right .. 
  have hw : WF s.child.length c.code := hs.next.symm ▸ hc.wf
  have hlen : s.answer.length=out.length := hs.width.trans (by simp [out,hc.width])
  have haddr : Below k out := by
    intro j hj
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hj
    have hp := port_lt b (s.child.length+c.code.length) v
    change _ < b+(link b s.child c.code).length
    rw [length]; omega
  have h := muxW_spec done k s.flag s.answer out hlen (hs.answer.mono hbase) haddr (hs.flag.trans_le hbase)
  have kept : done s.flag = a s.flag := run_lt _ _ _ hs.flag
  rw [kept] at h
  have hearly : numW done s.answer = numW a s.answer := numW_run a body hs.answer
  have hchild : numW done out = numW (run (input a s.child) m c.code) c.out := by
    rw [←hs.next]; exact port_word b s.child c.code a hs.child hw c.out
  rw [hearly,hchild] at h
  dsimp only
  change (muxOut k s.answer out).map (run v n (s.code++(body++muxW k s.flag s.answer out)))=_
  rw [run_append,run_append]
  by_cases hflag : a s.flag=1
  · rw [ite_eq_left hflag] at h ⊢
    exact word_eq (muxOut_length k _ _ hlen) h
  · rw [ite_eq_right hflag] at h ⊢
    exact word_eq ((muxOut_length k _ _ hlen).trans (hs.width.trans hc.width.symm)) h

/-- Concrete primitive circuit with one instance of each nonterminal and
one instance of the terminal. Input widths may change at every level. -/
def build (n : ℕ → ℕ) (st : ℕ → Step) (terminal : Circuit) : ℕ → Circuit
  | 0 => terminal
  | i+1 => node (n (i+1)) (st i) (build n st terminal i)

def count (n : ℕ → ℕ) (w : ℕ) (st : ℕ → Step) (terminal : Circuit) : ℕ → ℕ
  | 0 => terminal.code.length
  | i+1 => (st i).code.length + (n i + count n w st terminal i +1) + 3*w

theorem build_layout (n : ℕ → ℕ) (w : ℕ) (st : ℕ → Step) (t : Circuit)
    (ht : CircuitOK (n 0) w t) (hs : ∀ i, StepOK (n (i+1)) (n i) w (st i)) (i : ℕ) :
    CircuitOK (n i) w (build n st t i) ∧ (build n st t i).code.length=count n w st t i := by
  induction i with
  | zero => exact ⟨ht,rfl⟩
  | succ i ih =>
    obtain ⟨h,l⟩ := node_layout (hs i) ih.1
    exact ⟨h, l.trans (by rw [ih.2]; rfl)⟩

/-- A stage's *local* specification. On a stopping case the child pins
are unconstrained values. On descent no property of the early answer bits
is imposed. Bounds on pin identifiers are supplied independently by StepOK. -/
def StepSem {A B Y : Type} (n : ℕ) (s : Step) (enc : A → Mem) (enc' : B → Mem)
    (code : Y → List (ZMod 2)) (step : A → Y ⊕ B) : Prop :=
  ∀ x, let a := run (enc x) n s.code
       match step x with
       | .inl y => a s.flag=1 ∧ s.answer.map a=code y
       | .inr z => a s.flag≠1 ∧ input a s.child=enc' z

def solve {A : ℕ → Type} {Y : Type} (step : ∀ i, A (i+1) → Y ⊕ A i)
    (leaf : A 0 → Y) : (i : ℕ) → A i → Y
  | 0,x => leaf x
  | i+1,x => (step i x).elim id (solve step leaf i)

theorem build_value {A : ℕ → Type} {Y : Type} (n : ℕ → ℕ) (w : ℕ) (enc : ∀ i, A i → Mem)
    (code : Y → List (ZMod 2)) (step : ∀ i, A (i+1) → Y ⊕ A i) (leaf : A 0 → Y)
    (st : ℕ → Step) (t : Circuit) (ht : CircuitOK (n 0) w t)
    (hs : ∀ i, StepOK (n (i+1)) (n i) w (st i))
    (h₀ : ∀ x, evaluate (n 0) t (enc 0 x) = code (leaf x))
    (localOK : ∀ i, StepSem (n (i+1)) (st i) (enc (i+1)) (enc i) code (step i))
    (i : ℕ) (x : A i) :
    evaluate (n i) (build n st t i) (enc i x) = code (solve step leaf i x) := by
  induction i with
  | zero => exact h₀ x
  | succ i ih =>
    rw [build,node_value (hs i) (build_layout n w st t ht hs i).1]
    have h := localOK i x
    cases he : step i x with
    | inl y =>
      simp only [he] at h
      rw [ite_eq_left h.1,h.2]; simp [solve,he]
    | inr z =>
      simp only [he] at h
      rw [ite_eq_right h.1,h.2,ih]; simp [solve,he]

end LinearQuerySynthesis.RandomSubcubic.WiredChain

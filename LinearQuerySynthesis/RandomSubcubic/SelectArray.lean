import LinearQuerySynthesis.Refined.ArithCirc

/-!
# First accepted candidate: packed Boolean array, explicit fixed fallback

The circuit computes tail choices before the head multiplexer, so the first
true flag wins. The output may include all matrix entries, the word, and a
success bit if desired. Exactly 3·R·w straight-line gates are emitted for
R already-tested width-w candidates. This is a *selection* count; producing
the flags and the candidate data is charged separately. Chunks are built by
consing and are flattened once, not by repeatedly appending growing prefixes.
-/
namespace LinearQuerySynthesis.RandomSubcubic.SelectArray
open SLC

structure Candidate where
  flag : ℕ
  bits : List ℕ

structure Plan where
  chunksRev : List (List Gt)
  next : ℕ
  out : List ℕ

def gates (p : Plan) := p.chunksRev.reverse.flatten

def extend (c : Candidate) (p : Plan) : Plan :=
  ⟨muxW p.next c.flag c.bits p.out :: p.chunksRev, p.next + 3*c.bits.length,
    muxOut p.next c.bits p.out⟩

def select (base : ℕ) (fallback : List ℕ) : List Candidate → Plan
  | [] => ⟨[],base,fallback⟩
  | c :: cs => extend c (select base fallback cs)

theorem gates_extend (c : Candidate) (p : Plan) :
    gates (extend c p) = gates p ++ muxW p.next c.flag c.bits p.out := by
  simp [gates, extend]

/-- The row read by the mathematical reference, in original program order. -/
def first (v : ℕ → ZMod 2) (fallback : List ℕ) : List Candidate → List ℕ
  | [] => fallback
  | c :: cs => if v c.flag = 1 then c.bits else first v fallback cs

def Fits (base width : ℕ) (c : Candidate) : Prop :=
  c.flag < base ∧ Below base c.bits ∧ c.bits.length = width

structure Correct (base width count : ℕ) (p : Plan) : Prop where
  next : p.next = base + (gates p).length
  size : (gates p).length = 3*width*count
  wf : WF base (gates p)
  width_out : p.out.length = width
  below : Below p.next p.out

private theorem extend_ok {base width count : ℕ} {c : Candidate} {p : Plan}
    (hp : Correct base width count p) (hc : Fits base width c) :
    Correct base width (count+1) (extend c p) := by
  obtain ⟨hflag,hbits,hwidth⟩ := hc
  have eqw : c.bits.length = p.out.length := hwidth.trans hp.width_out.symm
  have hbase : base ≤ p.next := by rw [hp.next]; omega
  have hlen := muxW_length p.next c.flag c.bits p.out eqw
  constructor
  · change p.next + 3*c.bits.length = _
    rw [gates_extend, List.length_append, hlen, hp.next]; omega
  · rw [gates_extend, List.length_append, hlen, hp.size, hwidth, Nat.mul_succ]
  · rw [gates_extend]
    apply WF_append hp.wf
    rw [← hp.next]
    exact Refined.XC.muxW_WF _ _ _ _ eqw (hbits.mono hbase) hp.below (Nat.lt_of_lt_of_le hflag hbase)
  · exact (Refined.XC.muxOut_length _ _ _ eqw).trans hwidth
  · intro i hi
    exact (Refined.XC.muxOut_bound _ _ _ i hi).2

theorem select_spec {base width : ℕ} (v : ℕ → ZMod 2) (fallback : List ℕ)
    (hlen : fallback.length = width) (hf : Below base fallback) (cs : List Candidate)
    (hfit : ∀ c ∈ cs, Fits base width c) :
    let p := select base fallback cs
    Correct base width cs.length p ∧
      numW (run v base (gates p)) p.out = numW v (first v fallback cs) := by
  induction cs with
  | nil =>
    refine ⟨⟨by simp [select,gates], by simp [select,gates], ?_, hlen, hf⟩, rfl⟩
    exact fun j hj => by simp [select,gates] at hj
  | cons c cs ih =>
    let p := select base fallback cs
    obtain ⟨hp,hval⟩ := ih (fun a ha => hfit a (List.mem_cons_of_mem _ ha))
    have hc := hfit c List.mem_cons_self
    refine ⟨extend_ok hp hc, ?_⟩
    change numW (run v base (gates (extend c p))) (muxOut p.next c.bits p.out) =
      numW v (if v c.flag = 1 then c.bits else first v fallback cs)
    rw [gates_extend, run_append, ← hp.next]
    have hbase : base ≤ p.next := by rw [hp.next]; omega
    have hm := muxW_spec (run v base (gates p)) p.next c.flag c.bits p.out
      (hc.2.2.trans hp.width_out.symm) (hc.2.1.mono hbase) hp.below (Nat.lt_of_lt_of_le hc.1 hbase)
    rw [hm, run_lt v base (gates p) hc.1, numW_run v (gates p) hc.2.1]
    by_cases h : v c.flag = 1 <;> simp only [h, ite_true, ite_false, hval, p]

end LinearQuerySynthesis.RandomSubcubic.SelectArray

import LinearQuerySynthesis.RandomSubcubic.SelectArray
import LinearQuerySynthesis.RandomSubcubic.OracleRecords
import LinearQuerySynthesis.RandomSubcubic.ProductSerial

/-! A physical bounded-fan-in selector for the output of a list of tested
candidate circuits. A lane supplies the compiled flag and the full-precision
matrix output wires. The sampled code itself is hardwired in the selector.
Outputs are success, code, and the selected matrix. All outputs are zero on
a miss, including when there are no candidates. -/
namespace LinearQuerySynthesis.RandomSubcubic.WiredChoice
open SLC OracleRecords Exec
set_option maxHeartbeats 1000000

/-- Match the low-bit-first signed words of the existing matrix-product compiler.
Components are interleaved real,imaginary within row-major matrix entries. -/
def scaled {d : ℕ} (e : ℕ) (A : QArr d d) (z : ℕ) : ℤ :=
  let i := z/2/d
  let j := z/2%d
  if hi : i<d then if hj : j<d then
    let a := A.get ⟨i,hi⟩ ⟨j,hj⟩
    ⌊(if z%2=0 then a.re else a.im) * (2:ℚ)^e⌋
  else 0 else 0

def matrixWidth (d W : ℕ) := (2*d*d)*W

def matrixBits {d : ℕ} (e W : ℕ) (A : QArr d d) : List (ZMod 2) :=
  List.ofFn (fun j : Fin (matrixWidth d W) => inBits W (2*d*d) (scaled e A) j)

@[simp] theorem matrixBits_length {d : ℕ} (e W : ℕ) (A : QArr d d) :
    (matrixBits e W A).length = matrixWidth d W := List.length_ofFn

/-- Earlier wire numbers can be arbitrary, e.g. the outputs of a previously
linked row kernel. Different occurrences of the same word may have different ports. -/
structure Lane (K : ℕ) where
  word : Fin K → ZMod 2
  flag : ℕ
  payload : List ℕ

def fits {K : ℕ} (base m : ℕ) (t : Lane K) : Prop :=
  t.flag < base ∧ Below base t.payload ∧ t.payload.length=m

def width (K m : ℕ) := 1+K+m

def row {K : ℕ} (base : ℕ) (t : Lane K) : SelectArray.Candidate :=
  ⟨t.flag,(base+1)::((List.ofFn t.word).map (fun b => if b=1 then base+1 else base) ++ t.payload)⟩

def prefixG : List Gt := [.const 0, .const 1]

def plan {K : ℕ} (base m : ℕ) (ls : List (Lane K)) :=
  SelectArray.select (base+2) (List.replicate (width K m) base) (ls.map (row base))

def gates {K : ℕ} (base m : ℕ) (ls : List (Lane K)) : List Gt :=
  prefixG ++ SelectArray.gates (plan base m ls)

theorem row_fits {K base m : ℕ} {t : Lane K} (h : fits base m t) :
    SelectArray.Fits (base+2) (width K m) (row base t) := by
  refine ⟨by have := h.1; change t.flag < base+2; omega, ?_, ?_⟩
  · intro j hj
    change j ∈ (base+1)::(_ ++ t.payload) at hj
    rcases List.mem_cons.mp hj with e|e
    · omega
    · rcases List.mem_append.mp e with l|r
      · obtain ⟨b,_,rfl⟩ := List.mem_map.mp l
        split <;> omega
      · have := h.2.1 j r; omega
  · simp [row,width,h.2.2]; omega

theorem filler_below (base m : ℕ) : Below (base+2) (List.replicate m base) := by
  intro j hj
  have h := (List.mem_replicate.mp hj).2
  omega

private theorem pre_wf (base : ℕ) : WF base prefixG := by
  intro j hj
  change j < 2 at hj
  interval_cases j <;> trivial

def init (v : ℕ → ZMod 2) (base : ℕ) : ℕ → ZMod 2 := run v base prefixG
private theorem initial (v : ℕ → ZMod 2) (base : ℕ) :
    init v base base = 0 ∧ init v base (base+1)=1 := by
  exact ⟨run_cons_self .., by simp [init,prefixG,run,Gt.val]⟩

/-- Equality of same-width compact binary integers implies equality at *all*
their live wires, even across distinct valuation maps/register locations. -/
private theorem map_eq_of_num {v w : ℕ → ZMod 2} {xs ys : List ℕ}
    (hl : xs.length=ys.length) (hn : numW v xs=numW w ys) : xs.map v=ys.map w := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons i xs ih =>
    cases ys with
    | nil => simp at hl
    | cons j ys =>
      have hi := ZMod.val_lt (v i)
      have hj := ZMod.val_lt (w j)
      simp only [numW] at hn
      have he : (v i).val=(w j).val := by omega
      have e : v i=w j := ZMod.val_injective 2 he
      exact List.cons_eq_cons.mpr ⟨e,ih (by simpa using hl) (by omega)⟩

private theorem first_width (v : ℕ → ZMod 2) (fb : List ℕ) (cs : List SelectArray.Candidate)
    (h : ∀ t∈cs, t.bits.length=fb.length) : (SelectArray.first v fb cs).length = fb.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [SelectArray.first]
    split
    · exact h c (.head _)
    · exact ih (fun t ht => h t (List.mem_cons_of_mem _ ht))

/-- The length counts the two shared constant gates, and all multiplexers,
including the success bit. No extra code or matrix value input for a miss. -/
theorem structure_spec {K base m : ℕ} (ls : List (Lane K)) (h : ∀ t∈ls, fits base m t) :
    WF base (gates base m ls) ∧ (gates base m ls).length = 2+3*width K m*ls.length ∧
    (plan base m ls).out.length=width K m ∧
    Below (base+(gates base m ls).length) (plan base m ls).out := by
  have ch (t) (ht : t ∈ ls.map (row base)) : SelectArray.Fits (base+2) (width K m) t := by
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ht; exact row_fits (h a ha)
  have ss := (SelectArray.select_spec (fun _ => 0) _ (List.length_replicate ..)
    (filler_below base (width K m)) _ ch).1
  change SelectArray.Correct (base+2) (width K m) (ls.map (row base)).length (plan base m ls) at ss
  have sz := ss.size
  rw [List.length_map] at sz
  refine ⟨WF_append (pre_wf base) ss.wf, by simp [gates,prefixG,sz]; omega, ss.width_out, ?_⟩
  have hb := ss.below
  rw [ss.next] at hb
  rw [show base+(gates base m ls).length=base+2+(SelectArray.gates (plan base m ls)).length by
    simp only [gates,List.length_append,show prefixG.length=2 from rfl]; omega]
  exact hb

private theorem value_first {K base m : ℕ} (v : ℕ → ZMod 2) (ls : List (Lane K))
    (h : ∀ t∈ls, fits base m t) :
    (plan base m ls).out.map (run v base (gates base m ls)) =
      (SelectArray.first (init v base) (List.replicate (width K m) base) (ls.map (row base))).map
        (init v base) := by
  have ch (t) (ht : t ∈ ls.map (row base)) : SelectArray.Fits (base+2) (width K m) t := by
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ht; exact row_fits (h a ha)
  obtain ⟨sp,n⟩ := SelectArray.select_spec (init v base) _ (List.length_replicate ..)
    (filler_below base (width K m)) _ ch
  apply map_eq_of_num
  · exact sp.width_out.trans ((first_width _ _ _ (fun t ht => (ch t ht).2.2.trans
      (List.length_replicate ..).symm)).trans (List.length_replicate ..)).symm
  · simpa only [gates,plan,run_append,init, show prefixG.length=2 from rfl] using n

private theorem row_read {K base m : ℕ} (v : ℕ → ZMod 2) (t : Lane K) (ht : fits base m t) :
    (row base t).bits.map (init v base) = 1::(List.ofFn t.word ++ t.payload.map v) := by
  obtain ⟨hz,ho⟩ := initial v base
  simp only [row,List.map_cons,ho,List.map_append,List.map_map]
  congr 2
  · have he : (init v base ∘ (fun b : ZMod 2 => if b=1 then base+1 else base)) = id := by
      funext b
      change init v base (if b=1 then base+1 else base)=b
      fin_cases b <;> first | exact hz | exact ho
    rw [he, List.map_id]
  · exact List.map_congr_left (fun x hx => run_lt _ _ _ (ht.2.1 x hx))

section Record
variable {C : Config} {i : ℕ}

def result (e W : ℕ) (opt : Option (Code C × ArrayAt C (i+1))) : List (ZMod 2) :=
  match opt with
  | none => List.replicate (width (C.K₁+C.K₂) (matrixWidth (dim C (i+1)) W)) 0
  | some (u,A) => 1 :: (List.ofFn u ++ matrixBits e W A)

/-- The explicit, bit-by-bit comparison with the evaluator on *all* lists,
including all-false tests and repeated words. Only the interfaces to the
already-emitted upstream candidate blocks are hypotheses. The same array
as in chooseList is selected (its full-precision value, not its coarse test). -/
theorem chooseList_value (b : Bank C) (X : ArrayAt C (i+1)) (e W base : ℕ)
    (v : ℕ → ZMod 2) (ls : List (Lane (C.K₁+C.K₂)))
    (layout : ∀ t∈ls, fits base (matrixWidth (dim C (i+1)) W) t)
    (test : ∀ t∈ls, v t.flag=1 ↔ passed b i (mixed b i X t.word)=true)
    (value : ∀ t∈ls, t.payload.map v = matrixBits e W (mixed b i X t.word)) :
    let m := matrixWidth (dim C (i+1)) W
    (plan base m ls).out.map (run v base (gates base m ls)) =
      result e W (chooseList b i X (ls.map Lane.word)) := by
  dsimp only
  rw [value_first v ls layout]
  induction ls with
  | nil => simp [SelectArray.first,result,chooseList,(initial v base).1]
  | cons t ls ih =>
    have lt := layout t (.head _)
    have old : init v base t.flag = v t.flag := run_lt _ _ _ lt.1
    simp only [List.map_cons, SelectArray.first, row, chooseList]
    change (if init v base t.flag = 1 then (row base t).bits else _).map _ = _
    by_cases hit : passed b i (mixed b i X t.word)=true
    · rw [ite_eq_left (old.trans ((test t (.head _)).2 hit)), ite_eq_left hit, row_read v t lt,
        value t (.head _)]
      rfl
    · rw [ite_eq_right (by rw [old]; exact fun h => hit ((test t (.head _)).1 h)), ite_eq_right hit]
      exact ih (fun a ha => layout a (List.mem_cons_of_mem _ ha))
        (fun a ha => test a (List.mem_cons_of_mem _ ha)) (fun a ha => value a (List.mem_cons_of_mem _ ha))

end Record
end LinearQuerySynthesis.RandomSubcubic.WiredChoice

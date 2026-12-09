import LinearQuerySynthesis.RandomSubcubic.WiredChoice

/-! Counted generation of the simultaneous word/array selector. Unlike an
opaque function giving the value of each code digit, the sampled codes are
input as explicit lists of K bits. Each is traversed once in building its
mux. No lookup in the growing circuit or search for a target-dependent wire.
Counting convention for arithmetic and structural list operations: Gen.Basic. -/
namespace LinearQuerySynthesis.RandomSubcubic.WiredChoiceEmit
open SLC Exec Gen WiredChoice
set_option maxHeartbeats 1200000

structure Stored (K : ℕ) where
  literals : List (ZMod 2)
  length_eq : literals.length = K
  flag : ℕ
  payload : List ℕ

def lane {K : ℕ} (s : Stored K) : Lane K :=
  ⟨fun i => s.literals[i.val]'(by rw [s.length_eq]; exact i.isLt), s.flag, s.payload⟩

theorem stored_word {K : ℕ} (s : Stored K) : List.ofFn (lane s).word=s.literals := by
  apply List.ext_getElem
  · simp [s.length_eq]
  · intro i hi hj; simp [lane]

/-- The comparison of each stored bit costs one Boolean operation. The two
wire numbers for 0 and 1 have already been computed once. -/
def literalsC (z o : ℕ) : List (ZMod 2) → Cnt (List ℕ)
  | [] => pure []
  | b::bs => do
    let pick ← (⟨if b=1 then o else z,1⟩ : Cnt ℕ)
    let rest ← literalsC z o bs
    pure (pick::rest)

theorem literals_val (z o : ℕ) (bits : List (ZMod 2)) :
    (literalsC z o bits).val = bits.map (fun b => if b=1 then o else z) := by
  induction bits with
  | nil => rfl
  | cons b bs ih => simp [literalsC,ih]

theorem literals_cost (z o : ℕ) (bits : List (ZMod 2)) :
    (literalsC z o bits).cost = bits.length := by
  induction bits with
  | nil => rfl
  | cons b bs ih => simp [literalsC,ih]; omega

structure Chunk where
  gs : List Gt
  out : List ℕ
  next : ℕ

/-- Three distinct additions compute every new wire identifier. Pattern
matching on the lists does not recompute their lengths. -/
def mux (c : ℕ) : ℕ → List ℕ → List ℕ → Cnt Chunk
  | k,a::as,b::bs => do
    let u ← addN k 1
    let v ← addN k 2
    let n ← addN k 3
    let t ← mux c n as bs
    pure ⟨.xor a b :: .and c k :: .xor b u :: t.gs,v::t.out,t.next⟩
  | k,_,_ => pure ⟨[],[],k⟩

theorem mux_val (c k : ℕ) (xs ys : List ℕ) (h : xs.length=ys.length) :
    (mux c k xs ys).val = ⟨muxW k c xs ys,muxOut k xs ys,k+3*xs.length⟩ := by
  induction xs generalizing k ys with
  | nil => cases ys <;> simp_all [mux,muxW,muxOut]
  | cons a as ih =>
    cases ys with
    | nil => simp at h
    | cons b bs =>
      simp only [List.length_cons,Nat.add_left_inj] at h
      simp [mux, ih (k+3) bs h, muxW,muxOut,Nat.mul_succ]
      omega

theorem mux_cost {Z : ℕ} (hz : 3<2^Z) (c k : ℕ) (xs ys : List ℕ)
    (h : xs.length=ys.length) (hk : k+3*xs.length≤2^Z) :
    (mux c k xs ys).cost ≤ xs.length*(3*cB Z) := by
  induction xs generalizing k ys with
  | nil => cases ys <;> simp_all [mux]
  | cons a as ih =>
    cases ys with
    | nil => simp at h
    | cons b bs =>
      simp only [List.length_cons,Nat.add_left_inj] at h
      rw [List.length_cons,Nat.mul_succ] at hk
      have h₁ := cN_le_cB (by omega : k<2^Z) (by omega : 1<2^Z)
      have h₂ := cN_le_cB (by omega : k<2^Z) (by omega : 2<2^Z)
      have h₃ := cN_le_cB (by omega : k<2^Z) hz
      have h4 := ih (k+3) bs h (by omega)
      simp only [mux,cost_bind,addN_val,addN_cost,cost_pure,Nat.add_zero,
        List.length_cons]
      rw [Nat.succ_mul as.length]
      omega

/-- Accumulate chunks tail-to-head, shuffle no part of an existing prefix. -/
def stages {K : ℕ} (base z o m : ℕ) (fb : List ℕ) : List (Stored K) → Cnt SelectArray.Plan
  | [] => pure ⟨[],base,fb⟩
  | s::ss => do
    let prev ← stages base z o m fb ss
    let bits ← literalsC z o s.literals
    let ch ← mux s.flag prev.next (o::(bits++s.payload)) prev.out
    pure ⟨ch.gs::prev.chunksRev,ch.next,ch.out⟩

private def candidates {K : ℕ} (base : ℕ) (ss : List (Stored K)) :=
  ss.map (fun s => row base (lane s))

private theorem candfit {K n m : ℕ} (ss : List (Stored K)) (h : ∀ s∈ss, fits n m (lane s)) :
    ∀ c ∈ candidates n ss, SelectArray.Fits (n+2) (width K m) c := by
  intro c hc
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hc
  exact WiredChoice.row_fits (h s hs)

private theorem stepval {K n m : ℕ} (ss : List (Stored K)) (h : ∀ s∈ss, fits n m (lane s)) :
    let fb := List.replicate (width K m) n
    (stages (n+2) n (n+1) m fb ss).val = SelectArray.select (n+2) fb (candidates n ss) := by
  dsimp only
  let fb := List.replicate (width K m) n
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    have hs := h s (.head _)
    have ht := fun t (h' : t∈ss) => h t (List.mem_cons_of_mem _ h')
    let p := SelectArray.select (n+2) fb (candidates n ss)
    have hp : SelectArray.Correct (n+2) (width K m) (candidates n ss).length p :=
      (SelectArray.select_spec (fun _ => 0) fb (List.length_replicate ..)
        (WiredChoice.filler_below n _) _ (candfit ss ht)).1
    have hw := (WiredChoice.row_fits hs).2.2.trans hp.width_out.symm
    have bits : (n+1)::(s.literals.map (fun b => if b=1 then n+1 else n) ++ s.payload) =
      (row n (lane s)).bits := by unfold row; rw [stored_word]; rfl
    change (stages (n+2) n (n+1) m fb (s::ss)).val = _
    simp only [stages,val_bind,val_pure,literals_val]
    have prev : (stages (n+2) n (n+1) m fb ss).val = p := ih ht
    rw [prev]
    change (⟨_,_,_⟩ : SelectArray.Plan) = SelectArray.extend (row n (lane s)) p
    rw [bits,mux_val _ _ _ _ hw]
    rfl

private theorem steps_cost {K n m Z : ℕ} (ss : List (Stored K))
    (fit : ∀ s∈ss, fits n m (lane s)) (hz : 3<2^Z)
    (bound : n+2+3*width K m*ss.length≤2^Z) :
    (stages (n+2) n (n+1) m (List.replicate (width K m) n) ss).cost
      ≤ ss.length*(K+width K m*(3*cB Z)) := by
  let fb := List.replicate (width K m) n
  induction ss with
  | nil => simp [stages]
  | cons s ss ih =>
    have hs := fit s (.head _)
    have ht := fun t (h' : t∈ss) => fit t (List.mem_cons_of_mem _ h')
    let p := SelectArray.select (n+2) fb (candidates n ss)
    have hp : SelectArray.Correct (n+2) (width K m) (candidates n ss).length p :=
      (SelectArray.select_spec (fun _ => 0) fb (List.length_replicate ..)
        (WiredChoice.filler_below n _) _ (candfit ss ht)).1
    have hw := (WiredChoice.row_fits hs).2.2
    let xs := (n+1)::(s.literals.map (fun b => if b=1 then n+1 else n) ++ s.payload)
    have eq : xs = (row n (lane s)).bits := by unfold xs row; rw [stored_word]; rfl
    have lx : xs.length=width K m := eq ▸ hw
    have nx := hp.next
    rw [hp.size] at nx
    simp only [candidates,List.length_map] at nx
    rw [List.length_cons,Nat.mul_succ] at bound
    have M := mux_cost hz s.flag p.next xs p.out (lx.trans hp.width_out.symm) (by rw [lx]; omega)
    rw [lx] at M
    have rest := ih ht (by omega)
    change (stages (n+2) n (n+1) m fb (s::ss)).cost ≤ _
    simp only [stages,cost_bind,cost_pure,Nat.add_zero,literals_val,literals_cost,s.length_eq,List.length_cons]
    have prev : (stages (n+2) n (n+1) m fb ss).val = p := stepval ss ht
    rw [prev,Nat.succ_mul ss.length]
    change _ + (K + (mux s.flag p.next xs p.out).cost) ≤ _
    change (stages (n+2) n (n+1) m fb ss).cost ≤ _ at rest
    omega

def setup {K : ℕ} (n m : ℕ) (ss : List (Stored K)) : Cnt (List Gt × List ℕ) := do
  let o ← addN n 1
  let b ← addN n 2
  let q ← addN 1 K
  let a ← addN q m
  let fb ← repC a n
  let p ← stages b n o m fb ss
  pure (prefixG ++ SelectArray.gates p,p.out)

theorem setup_val {K n m : ℕ} (ss : List (Stored K)) (h : ∀ s∈ss, fits n m (lane s)) :
    (setup n m ss).val = (gates n m (ss.map lane),(plan n m (ss.map lane)).out) := by
  simp only [setup,val_bind,addN_val,repC_val,val_pure]
  rw [show 1+K+m=width K m from rfl]
  rw [stepval ss h]
  simp only [gates,plan,List.map_map,candidates,Function.comp_def]

theorem setup_cost {K n m Z : ℕ} (ss : List (Stored K)) (h : ∀ s∈ss, fits n m (lane s))
    (hz : 3<2^Z) (hw : width K m<2^Z) (bound : n+2+3*width K m*ss.length≤2^Z) :
    (setup n m ss).cost ≤ (4+width K m)*cB Z + ss.length*(K+width K m*(3*cB Z)) := by
  have hk : K<2^Z := by dsimp [width] at hw; omega
  have hm : m<2^Z := by dsimp [width] at hw; omega
  have hq : 1+K<2^Z := by dsimp [width] at hw; omega
  have hn : n<2^Z := by omega
  have h1 := cN_le_cB hn (by omega : 1<2^Z)
  have h2 := cN_le_cB hn (by omega : 2<2^Z)
  have h3 := cN_le_cB (by omega : 1<2^Z) hk
  have h4 := cN_le_cB hq hm
  have h5 := Nat.mul_le_mul_left (width K m) (cN_le_cB hw (by omega : 1<2^Z))
  have hc := steps_cost ss h hz bound
  change cN n 1+(cN n 2+(cN 1 K+(cN (1+K) m+(width K m*cN (width K m) 1+((stages (n+2) n (n+1) m (List.replicate (width K m) n) ss).cost + 0))))) ≤ _
  rw [Nat.add_mul]
  omega

/-- Serialize the very same gates whose run is compared to chooseList.
The output-wire list is part of the typed boundary for the next block. -/
def write {K : ℕ} (n m Z : ℕ) (ss : List (Stored K)) : Cnt (List Bool) := do
  let gs ← setup n m ss
  ProductSerial.emit Z gs.1

theorem serialised {K n m Z : ℕ} (ss : List (Stored K))
    (fit : ∀ s∈ss, fits n m (lane s)) (hz : 3<2^Z) (hw : width K m<2^Z)
    (bound : n+2+3*width K m*ss.length≤2^Z) :
    let G := 2+3*width K m*ss.length
    let L := gates n m (ss.map lane)
    ProductSerial.parse Z G (write n m Z ss).val = (L,[]) ∧
    (write n m Z ss).val.length=G*(3+2*Z) ∧
    (write n m Z ss).cost ≤ (4+width K m)*cB Z + ss.length*(K+width K m*(3*cB Z)) +
      G*ProductSerial.gateCharge Z := by
  dsimp only
  obtain ⟨wf,len,_,_⟩ := structure_spec (ss.map lane) (by
    intro t ht
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ht
    exact fit s hs)
  rw [List.length_map] at len
  have good (g) (hg : g ∈ gates n m (ss.map lane)) : g.Reads (2^Z) := by
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hg
    have hh := wf i hi
    have hi' : n+i ≤ 2^Z := by rw [len] at hi; omega
    generalize hg' : (gates n m (ss.map lane))[i] = a at *
    cases a <;> simp only [Gt.Reads] at * <;> omega
  obtain ⟨hp,hl,hc⟩ := ProductSerial.serialises Z _ (by omega) good
  rw [len] at hp hl hc
  have c := setup_cost ss fit hz hw bound
  simp only [write,val_bind,cost_bind,setup_val ss fit]
  exact ⟨hp,hl,Nat.add_le_add c hc⟩

end LinearQuerySynthesis.RandomSubcubic.WiredChoiceEmit

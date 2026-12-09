import LinearQuerySynthesis.RandomSubcubic.BilinearWidth
import LinearQuerySynthesis.SLBlock
import LinearQuerySynthesis.SLLen

/-! # Lowering the actual bilinear instruction list to Boolean gates
Each scalar destination is a shared let-variable. An occurrence of a
predecessor is a wire reference. Arithmetic uses the signed-word
compiler (`SLBlock` / `SLLen`), its explicit bounded-fan-in gate list and its running semantics.
The correctness theorem states its finite-width preconditions explicitly. -/

namespace LinearQuerySynthesis.RandomSubcubic.BooleanLower
open Bilinear BilinearEmit SLC

def sumExpr {α : Type} : List α → (α → WExp) → WExp
  | [], _ => .cst 0
  | i :: is, f => .add (f i) (sumExpr is f)

def term (w : ℤ) (x : ℕ) : WExp := .mul (.cst w) (.var x)

def expr : Op → WExp
  | .mul i j => .mul (.var i) (.var j)
  | .dot a w x => sumExpr (List.finRange a) fun i => term (w i) (x i)
  | .form a w x => sumExpr (List.finRange a) fun i =>
      sumExpr (List.finRange a) fun j => term (w i j) (x i j)

def expressions (ls : List Line) : List WExp := ls.map fun l => expr l.op

def gates (W base : ℕ) (ls : List Line) : List Gt := wcirc W base (letsProg base (expressions ls))

theorem sumExpr_eval {α : Type} (is : List α) (f : α → WExp) (v : ℕ → ℤ) :
    (sumExpr is f).eval v = isum is fun i => (f i).eval v := by
  induction is with
  | nil => rfl
  | cons i is ih => simp [sumExpr, isum, WExp.eval, ih]

theorem expr_eval (op : Op) (v : ℕ → ℤ) : (expr op).eval v = op.eval v := by
  cases op <;> simp [expr, Op.eval, term, lin, fsum, sumExpr_eval, WExp.eval]

theorem sumExpr_vars {α : Type} (is : List α) (f : α → WExp) (t : ℕ)
    (ht : ∀ i ∈ is, (f i).VarsLt t) : (sumExpr is f).VarsLt t := by
  induction is with
  | nil => trivial
  | cons i is ih => exact ⟨ht _ (by simp), ih (fun j hj => ht _ (by simp [hj]))⟩

theorem expr_vars (op : Op) {t : ℕ} (ht : ∀ i ∈ op.preds, i < t) : (expr op).VarsLt t := by
  cases op with
  | mul i j => exact ⟨ht i (by simp [Op.preds]), ht j (by simp [Op.preds])⟩
  | dot a w x => exact sumExpr_vars _ _ _ fun i hi =>
      ⟨trivial, ht _ (List.mem_map.mpr ⟨i,hi,rfl⟩)⟩
  | form a w x => exact sumExpr_vars _ _ _ fun i hi => sumExpr_vars _ _ _ fun j hj =>
      ⟨trivial, ht _ (List.mem_flatMap.mpr ⟨i,hi,List.mem_map.mpr ⟨j,hj,rfl⟩⟩)⟩

theorem expressions_ok (ls : List Line) (base : ℕ)
    (hc : ls.map Line.dst = List.range' base ls.length) (ht : ∀ l ∈ ls, Earlier l) :
    LetsOK (expressions ls) base := by
  intro j hj
  have hj' : j < ls.length := by simpa [expressions] using hj
  have hidx : (ls[j]).dst = base+j := by
    have he := congrArg (fun l : List ℕ => l[j]?) hc
    simpa [List.getElem?_eq_getElem, hj'] using he
  rw [← hidx]
  simp only [expressions, List.getElem_map]
  exact expr_vars _ (ht _ (List.getElem_mem _))

theorem lets_eq_execute (ls : List Line) (base : ℕ) (v : ℕ → ℤ)
    (hc : ls.map Line.dst = List.range' base ls.length) :
    letsEval (expressions ls) v base = execute ls v := by
  induction ls generalizing base v with
  | nil => rfl
  | cons l ls ih =>
    change l.dst :: ls.map Line.dst = base :: List.range' (base+1) ls.length at hc
    obtain ⟨hl,hrest⟩ := List.cons.inj hc
    simp only [expressions, List.map_cons, letsEval, execute, expr_eval]
    rw [← ih _ _ hrest]
    apply congrArg (fun f => letsEval (expressions ls) f (base+1))
    funext i
    rw [hl]
    by_cases hi : i=base <;> simp [hi]

theorem sumExpr_size {α : Type} (is : List α) (f : α → WExp) (m : ℕ)
    (hf : ∀ i ∈ is, (f i).size = m) : (sumExpr is f).size = is.length*(m+1)+1 := by
  induction is with
  | nil => simp [sumExpr, WExp.size]
  | cons i is ih =>
    simp only [sumExpr, WExp.size, hf i (by simp), ih (fun j hj => hf j (by simp [hj])),
      List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

def weight : Op → ℕ
  | .mul _ _ => 1
  | .dot a _ _ => 3*a+1
  | .form a _ _ => a*(3*a+2)+1

theorem expr_size (op : Op) : (expr op).size = weight op := by
  cases op with
  | mul => rfl
  | dot a w x =>
    rw [expr, sumExpr_size _ _ 2 (by intro _ _; rfl), List.length_finRange]
    simp [weight, Nat.mul_comm]
  | form a w x =>
    have inn (i : Fin a) : (sumExpr (List.finRange a) (fun j => term (w i j) (x i j))).size =
        3*a+1 := by
      rw [sumExpr_size _ _ 2 (by intro _ _; rfl), List.length_finRange]; omega
    rw [expr, sumExpr_size _ _ (3*a+1) (fun i _ => inn i), List.length_finRange]; rfl

theorem gates_bound (W base : ℕ) (ls : List Line) (K : ℕ) (h : ∀ l ∈ ls, weight l.op ≤ K) :
    (gates W base ls).length ≤ 2+6*W^2*(ls.length*K) := by
  apply (length_letsCirc_le _ _ _).trans
  have hsize : letsSize (expressions ls) ≤ ls.length*K := by
    induction ls with
    | nil => simp [expressions, letsSize]
    | cons l ls ih =>
      have hg := h l (by simp)
      have hr := ih (fun z hz => h _ (by simp [hz]))
      simp only [expressions, letsSize,List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,
        Nat.one_mul,expr_size] at *
      omega
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hsize) _

/-- A lowering for *every* emitted instruction, with identifiers and circuit
semantics; widths are hypotheses on the precise compiled subexpressions. -/
theorem lines_spec (ls : List Line) {W base : ℕ} (hW : 1 ≤ W)
    (hc : ls.map Line.dst = List.range' base ls.length) (ht : ∀ l ∈ ls, Earlier l)
    (v : ℕ → ℤ) (hin : ∀ i < base, InRange W (v i))
    (hs : LetsIn W (expressions ls) v base) :
    WF (base*W) (gates W base ls) ∧ ∀ u < base+ls.length,
      Holds (run (inBits W base v) (base*W) (gates W base ls))
        (wout W base (letsProg base (expressions ls)) (letsReg base (expressions ls) u)) W
        (execute ls v u) := by
  obtain ⟨hw,hv,_⟩ := letCirc_spec hW (expressions_ok ls base hc ht) v hin hs
  refine ⟨hw, fun u hu => ?_⟩
  rw [← lets_eq_execute ls base v hc]
  exact hv _ (by simpa [expressions] using hu)

/-- Fixed schemes have fixed instruction arities and coefficient bounds. -/
def shape (k r C : ℕ) : Op → Prop
  | .mul _ _ => True
  | .dot a w _ => a = r ∧ ∀ i, (w i).natAbs ≤ C
  | .form a w _ => a = k ∧ ∀ i j, (w i j).natAbs ≤ C

private theorem square_all {α β : Type} (xs : List α) (f : α → α → β) (P : β → Prop)
    (hf : ∀ i j, P (f i j)) : ∀ g ∈ square xs f, P g := by
  intro g hg
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hg
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
  exact hf i j

theorem generate_shape {k r C m : ℕ} (q : Scheme k r) (hc : CoeffBound q C m)
    (h base : ℕ) (a b : Refs k h) : ∀ l ∈ generate q h base a b, shape k r C l.op := by
  induction h generalizing base with
  | zero => intro l hl; obtain rfl := List.mem_singleton.mp hl; trivial
  | succ h ih =>
    intro l hl
    rcases List.mem_append.mp hl with hl | hl
    · rcases List.mem_append.mp hl with hl | hl
      · obtain ⟨t,_,ht⟩ := List.mem_flatMap.mp hl
        rcases List.mem_append.mp ht with ht | ht
        · apply square_all _ _ (fun g : Line => shape k r C g.op) _ l ht
          exact fun _ _ => ⟨rfl,hc.left t⟩
        · apply square_all _ _ (fun g : Line => shape k r C g.op) _ l ht
          exact fun _ _ => ⟨rfl,hc.right t⟩
      · obtain ⟨t,_,ht⟩ := List.mem_flatMap.mp hl
        exact ih _ _ _ l ht
    · exact square_all _ (outputLine q h base) (fun g : Line => shape k r C g.op)
        (fun i j => ⟨rfl,hc.out i.1 j.1⟩) l hl

def schemeWeight (k r : ℕ) := 1 + 3*r + k*(3*k+2)

theorem generated_gate_count {k r C m : ℕ} (q : Scheme k r) (hc : CoeffBound q C m)
    (W h base : ℕ) (a b : Refs k h) :
    (gates W base (generate q h base a b)).length ≤ 2+6*W^2*(count k r h*schemeWeight k r) := by
  rw [← generate_length q h base a b]
  apply gates_bound
  intro l hl
  have hx := generate_shape q hc h base a b l hl
  cases e : l.op with
  | mul => dsimp [weight, schemeWeight]; omega
  | dot d w x => rw [e] at hx; obtain ⟨rfl,_⟩ := hx; dsimp [weight,schemeWeight]; omega
  | form d w x => rw [e] at hx; obtain ⟨rfl,_⟩ := hx; dsimp [weight,schemeWeight]; omega

/-- Bound all partial sums, including suffixes, of the expression used for
a linear form. The induction controls the intermediate gates, not just
the final sum (which could have cancellations). -/
private theorem sum_mag {α : Type} (is : List α) (f : α → WExp) (U B W : ℕ)
    (hf : ∀ i ∈ is, (f i).mag (fun _ => U) ≤ B ∧ (f i).MagOK (fun _ => U) W)
    (h : is.length*B < 2^(W-1)) :
    (sumExpr is f).mag (fun _ => U) ≤ is.length*B ∧ (sumExpr is f).MagOK (fun _ => U) W := by
  induction is with
  | nil => exact ⟨by simp [sumExpr, WExp.mag], by simp [sumExpr,WExp.MagOK]⟩
  | cons i is ih =>
    have hlen : is.length*B + B < 2^(W-1) := by simpa [Nat.add_mul] using h
    obtain ⟨hv,hi⟩ := hf i (by simp)
    obtain ⟨ht,hm⟩ := ih (fun j hj => hf j (by simp [hj])) (by omega)
    change _ + _ ≤ (is.length+1)*B ∧ _ ∧ _ ∧ _ + _ < _
    rw [Nat.add_mul,Nat.one_mul]
    exact ⟨by omega,hi,hm,by omega⟩

private theorem term_mag (c : ℤ) (x U C W : ℕ) (hc : c.natAbs ≤ C)
    (hC : C < 2^(W-1)) (hU : U < 2^(W-1)) (hprod : C*U < 2^(W-1)) :
    (term c x).mag (fun _ => U) ≤ C*U ∧ (term c x).MagOK (fun _ => U) W := by
  have h := Nat.mul_le_mul_right U hc
  exact ⟨h, hc.trans_lt hC,hU,h.trans_lt hprod⟩

theorem expr_mag {k r C U W : ℕ} (op : Op) (hs : shape k r C op)
    (hC : C < 2^(W-1)) (hU : U < 2^(W-1)) (hUU : U*U < 2^(W-1))
    (hCU : C*U < 2^(W-1)) (hr : r*(C*U) < 2^(W-1))
    (hk₁ : k*(C*U) < 2^(W-1)) (hk₂ : k*(k*(C*U)) < 2^(W-1)) :
    (expr op).MagOK (fun _ => U) W := by
  cases op with
  | mul => exact ⟨hU,hU,hUU⟩
  | dot d w x =>
    obtain ⟨rfl,hw⟩ := hs
    exact (sum_mag _ _ U (C*U) W (fun i _ => term_mag _ _ _ _ _ (hw i) hC hU hCU)
      (by simpa using hr)).2
  | form d w x =>
    obtain ⟨rfl,hw⟩ := hs
    have inner (i : Fin d) := sum_mag (List.finRange d) (fun j => term (w i j) (x i j))
      U (C*U) W (fun j _ => term_mag _ _ _ _ _ (hw i j) hC hU hCU) (by simpa using hk₁)
    exact (sum_mag _ _ U (d*(C*U)) W (fun i _ => by simpa using inner i)
      (by simpa using hk₂)).2

/-- A deliberately generous constant guard suffices for every partial linear
form at every height; it depends on the fixed scheme, not the input side. -/
def guard (k r C : ℕ) := 1+C+r*C+k*C+k*k*C

def bitWidth (k r C w s h : ℕ) := 2*(2*w+3*s*h)+guard k r C+2

private theorem guard_ineq (k r C t : ℕ) (A : ℕ)
    (hA : A ≤ guard k r C) (y : ℕ) (hy : y ≤ 2^t*2^t) :
    A*y < 2^(2*t+guard k r C+2-1) := by
  have hz := (Nat.lt_two_pow_self (n := guard k r C)).trans_le
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ _))
  have hp : 0 < 2^t*2^t := by positivity
  have he : 2^(2*t+guard k r C+2-1) = (2^(guard k r C+1))*(2^t*2^t) := by
    rw [show 2*t+guard k r C+2-1 = (guard k r C+1)+(t+t) by omega, pow_add, pow_add (2 : ℕ) t t]
  rw [he]
  exact (Nat.mul_le_mul hA hy).trans_lt (Nat.mul_lt_mul_of_pos_right hz hp)

theorem op_safe {k r C t : ℕ} (op : Op) (h : shape k r C op) :
    (expr op).MagOK (fun _ => 2^t) (2*t+guard k r C+2) := by
  have hu : 0 < 2^t := by positivity
  have hu' : 2^t ≤ 2^t*2^t := Nat.le_mul_of_pos_left _ hu
  have hOne : 1 ≤ 2^t*2^t := hu.trans_le hu'
  have hg := guard_ineq k r C t
  apply expr_mag op h
  · simpa using hg C (by dsimp [guard]; omega) 1 hOne
  · simpa using hg 1 (by dsimp [guard]; omega) _ hu'
  · simpa using hg 1 (by dsimp [guard]; omega) _ (le_refl _)
  · exact hg C (by dsimp [guard]; omega) _ hu'
  · simpa [Nat.mul_assoc] using hg (r*C) (by dsimp [guard]; omega) _ hu'
  · simpa [Nat.mul_assoc] using hg (k*C) (by dsimp [guard]; omega) _ hu'
  · simpa [Nat.mul_assoc] using hg (k*k*C) (by dsimp [guard]; omega) _ hu'

/-- Kernel-level resource and semantic endpoint: input magnitude alone determines
a sufficient word width. Outputs are the scaled integers; exact division by
the fixed denominator here is a mathematical decoding of their value. -/
theorem product_circuit {k r : ℕ} (q : Scheme k r) (cert : TensorCertificate q)
    (h base w C m s : ℕ) (hc : CoeffBound q C m) (hm : 1 ≤ m) (hs : m ≤ 2^s)
    (a b : Refs k h) (ha : Smaller a base) (hb : Smaller b base)
    (v : ℕ → ℤ) (hin : ∀ u < base, (v u).natAbs ≤ 2^w) :
    let ls := generate q h base a b
    let W := bitWidth k r C w s h
    WF (base*W) (gates W base ls) ∧
    (gates W base ls).length ≤ 2+6*W^2*(count k r h*schemeWeight k r) ∧
    ∀ i j, ∃ z : ℤ,
      Holds (run (inBits W base v) (base*W) (gates W base ls))
        (wout W base (letsProg base (expressions ls)) (letsReg base (expressions ls)
          (outWire k r h base i j))) W z ∧ z / q.factor^h =
        mul k h (fun u z => v (a u z)) (fun u z => v (b u z)) i j := by
  let ls := generate q h base a b
  let t := 2*w+3*s*h
  let W := bitWidth k r C w s h
  have hW : 1 ≤ W := by dsimp [W,bitWidth]; omega
  have hcodes : ls.map Line.dst = List.range' base ls.length := by
    dsimp [ls]; rw [generate_length,generate_codes]
  have htop : ∀ l ∈ ls, Earlier l := fun l hl => (generate_topological q h base a b ha hb l hl).1
  have hok := expressions_ok ls base hcodes htop
  have hbits := execute_bits_total q h base w C m s hc hm hs a b ha hb v hin
  have hU : 2^t < 2^(W-1) := by
    apply Nat.pow_lt_pow_right (by decide : 1 < 2)
    dsimp [W, t,bitWidth]; omega
  have hlet : LetsIn W (expressions ls) v base := by
    apply LetsIn_of_fix _ _ _ _ hok
    intro j hj
    have hj' : j < ls.length := by simpa [expressions] using hj
    have hsub := hok j hj
    refine WExp.allIn_of_magOK (t := base+j) (B := fun _ => 2^t) ?_ hsub ?_
    · intro u hu
      rw [Int.abs_eq_natAbs, lets_eq_execute ls base v hcodes]
      apply Int.ofNat_le.mpr
      apply hbits
      have := generate_length q h base a b
      dsimp [ls] at hj'
      omega
    · simp only [expressions,List.getElem_map]
      exact op_safe _ (generate_shape q hc h base a b _ (List.getElem_mem _))
  have hin' : ∀ u < base, InRange W (v u) := by
    intro u hu
    apply WExp.inRange_of_abs (m := 2^t) _ hU
    rw [Int.abs_eq_natAbs]
    apply Int.ofNat_le.mpr
    exact (hin u hu).trans (Nat.pow_le_pow_right (by decide) (by dsimp [t]; omega))
  obtain ⟨hwel,hvals⟩ := lines_spec ls hW hcodes htop v hin' hlet
  refine ⟨hwel,generated_gate_count q hc W h base a b,?_⟩
  intro i j
  refine ⟨execute ls v (outWire k r h base i j), hvals _ ?_,
    execute_unscale q cert h base a b ha hb v i j⟩
  dsimp [ls]; rw [generate_length]
  exact (out_in k r h base i j).2

end LinearQuerySynthesis.RandomSubcubic.BooleanLower

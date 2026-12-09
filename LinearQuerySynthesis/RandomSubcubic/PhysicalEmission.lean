import LinearQuerySynthesis.RandomSubcubic.ExactProduct
import LinearQuerySynthesis.Gen.CompileCost

/-! # Counted physical lowering once the exact-product expression list is available
Indexed cost model for the actual register- and wire-number
arithmetic in its two compilation passes. The construction of the expression
list, the cost of reading input tables, and serialisation to disk are separate. -/

namespace LinearQuerySynthesis.RandomSubcubic.PhysicalEmission
open Bilinear BilinearEmit BooleanLower ExactProduct LinearQuerySynthesis.SLC
open LinearQuerySynthesis.Gen LinearQuerySynthesis.Exec

/-- The counted gate list actually produced from preconstructed expressions. -/
def emit (W base : ℕ) (es : List WExp) : Cnt (List Gt) := do
  let p ← letsProgC base es
  wcircC W base p

theorem emit_val (W base : ℕ) (es : List WExp) :
    (emit W base es).val = wcirc W base (letsProg base es) := by
  simp [emit, val_bind, letsProgC_val, wcircC_val]

/-- The mixed-width version of `Gen.comp_small`: explicit integers
and fixed shifts may be bounded independently. -/
private theorem comp_literals {Z Zc : ℕ} (env : ℕ → ℕ) :
    ∀ (e : WExp) (m : ℕ), expSmall Z Zc e → ∀ ins ∈ (e.comp env m).1, insSmall Z Zc ins
  | .var _, _, _, ins, h => by simp [WExp.comp] at h
  | .cst _, _, hc, ins, h => by
      simp only [WExp.comp,List.mem_singleton] at h; subst ins; exact hc
  | .add a b, _, hs, ins, h | .sub a b, _, hs, ins, h | .mul a b, _, hs, ins, h => by
      simp only [WExp.comp,List.mem_append,List.mem_singleton] at h
      rcases h with (h|h)|h
      · exact comp_literals env a _ hs.1 ins h
      · exact comp_literals env b _ hs.2 ins h
      · subst ins; trivial
  | .sar a _, _, hs, ins, h => by
      simp only [WExp.comp,List.mem_append,List.mem_singleton] at h
      rcases h with h|h
      · exact comp_literals env a _ hs.1 ins h
      · subst ins; exact hs.2

private theorem lets_literals {Z Zc : ℕ} : ∀ (es : List WExp) (env : ℕ → ℕ) (t m : ℕ),
    (∀ e ∈ es, expSmall Z Zc e) → ∀ ins ∈ (letsComp es env t m).1, insSmall Z Zc ins
  | [], _, _, _, _, ins, h => by simp [letsComp] at h
  | e :: es, env,t,m,hs,ins,h => by
    simp only [letsComp,List.mem_append] at h
    rcases h with h | h
    · exact comp_literals env e m (hs _ (by simp)) ins h
    · exact lets_literals es _ _ _ (fun x hx => hs _ (by simp [hx])) ins h

def addressCap (W base S : ℕ) := W+base+S+base*W+6*W^2*S+5

def idBits (W base S : ℕ) := (addressCap W base S).log2+1

/-- For S bounding both nodes and destination words, the finite identifier
budget is automatic. The only remaining condition here is on literal sizes. -/
theorem emit_cost (W base S : ℕ) (es : List WExp) (hs : letsSize es ≤ S) (hn : es.length ≤ S)
    (hlit : ∀ e ∈ es, expSmall (idBits W base S) (idBits W base S + W+2) e) :
    (emit W base es).cost ≤
    (2*S + W+1 + base*(W+1) + S*(25*(W+1)^2)+4) * cB (idBits W base S+W+2) := by
  let Z := idBits W base S
  let Zc := Z+W+2
  let cap := addressCap W base S
  have hcap : cap < 2^Z := Nat.lt_log2_self
  have h₁ : base+letsSize es < 2^Z := by dsimp [cap,addressCap] at hcap; omega
  have h₂ : base+es.length < 2^Z := by dsimp [cap,addressCap] at hcap; omega
  let p := letsProg base es
  have hlen : p.length = letsSize es := length_letsComp es id base base
  have hn' : base+p.length < 2^Z := by rwa [hlen]
  have hW : W+1 < 2^Z := by dsimp [cap,addressCap] at hcap; omega
  have hk := length_wcirc_le W base p
  simp only [wcirc,List.length_cons] at hk
  have hsteps : 6*W^2*p.length ≤ 6*W^2*S := Nat.mul_le_mul_left _ (hlen ▸ hs)
  have hwire : base*W+2+(SLC.comp W (base*W) (base*W+1) (base*W+2) (inWords W) base p).1.length < 2^Z := by
    dsimp [cap,addressCap] at hcap; omega
  have hp := letsProgC_cost_le es h₁ h₂
  have hZc : Z ≤ Zc := by dsimp [Zc]; omega
  have hg := wcircC_cost_le p hZc (by dsimp [Zc]; omega) hW hwire hn'
    (lets_literals es id base base hlit)
  have hcost : (emit W base es).cost = (letsProgC base es).cost + (wcircC W base p).cost := by
    simp [emit,cost_bind,letsProgC_val,p]
  rw [hcost]
  have hpre : (letsSize es+es.length)*cB Z ≤ (2*S)*cB Zc := Nat.mul_le_mul (by omega) (cB_mono hZc)
  have hpost : p.length*(25*(W+1)^2) ≤ S*(25*(W+1)^2) := Nat.mul_le_mul_right _ (hlen ▸ hs)
  calc
    _ ≤ (2*S)*cB Zc + (W+1 + base*(W+1) + S*(25*(W+1)^2)+4)*cB Zc :=
      Nat.add_le_add (hp.trans hpre) (hg.trans (Nat.mul_le_mul_right _ (by omega)))
    _ = _ := by dsimp [Zc,Z]; ring

private theorem sumSmall {α : Type} (xs : List α) (f : α → WExp) (Z Zc : ℕ)
    (h : ∀ i ∈ xs, expSmall Z Zc (f i)) : expSmall Z Zc (sumExpr xs f) := by
  induction xs with
  | nil => change (0:ℤ).natAbs < 2^Zc; simp
  | cons i xs ih => exact ⟨h _ (by simp), ih (fun j hj => h _ (by simp [hj]))⟩

private theorem opSmall (op : Op) {k r C Z Zc : ℕ} (h : shape k r C op) (hc : C < 2^Zc) :
    expSmall Z Zc (expr op) := by
  cases op with
  | mul => exact ⟨trivial,trivial⟩
  | dot a w x => exact sumSmall _ _ _ _ (fun i _ => ⟨(h.2 i).trans_lt hc,trivial⟩)
  | form a w x => exact sumSmall _ _ _ _ (fun i _ => sumSmall _ _ _ _ fun j _ =>
      ⟨(h.2 i j).trans_lt hc,trivial⟩)

private theorem divSmall {d m Z Zc : ℕ} (hd : 0 < d) (hm : m ≤ 2^d)
    (hshift : 5*d < 2^Z) (hc : 6*d+1 ≤ Zc) (i : ℕ) :
    expSmall Z Zc (SignedDivision.divExpr d m i) := by
  let B := 2^d
  have hmono (j : ℕ) (hj : j ≤ 6*d) : 2^j < (2:ℕ)^Zc :=
    Nat.pow_lt_pow_right (by decide) (by omega)
  have hmul : B*m < 2^Zc := by
    calc
      B*m ≤ B*B := Nat.mul_le_mul_left _ hm
      _ = 2^(d+d) := (pow_add 2 d d).symm
      _ < _ := hmono _ (by omega)
  have hd5 : 2^d ≤ (2:ℕ)^(5*d) := Nat.pow_le_pow_right (by decide) (by omega)
  have hcoef : (2^(5*d)+m-1)/m < 2^Zc := by
    calc
      _ ≤ 2^(5*d)+m := (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
      _ ≤ 2^(5*d)+2^(5*d) := Nat.add_le_add_left (hm.trans hd5) _
      _ = 2^(5*d+1) := by rw [pow_succ]; omega
      _ < _ := hmono _ (by omega)
  exact ⟨⟨⟨⟨trivial,hmul⟩,hcoef⟩,hshift⟩,hmono _ (by omega)⟩

def sites (k r h : ℕ) := count k r h * schemeWeight k r + 7*cells k h

/-- Actual counted register- and wire-arithmetic passes on the expression
list of the unscaled exact product. Width is O_q(w+h+1); the address width
is one plus the base-two logarithm of the explicit polynomial address cap.
No target-dependent coefficient search is costed here. -/
theorem product_emission {k r C m : ℕ} (q : Scheme k r) (hc : CoeffBound q C m)
    (h base w s : ℕ) (a b : Refs k h) :
    let es := program q h base w C s a b
    let W := SignedDivision.width (divideBits q C w s h)
    let S := sites k r h
    (emit W base es).val = wcirc W base (letsProg base es) ∧
    (emit W base es).cost ≤ (2*S+W+1+base*(W+1)+S*(25*(W+1)^2)+4)*cB (idBits W base S+W+2) := by
  let d := divideBits q C w s h
  let W := SignedDivision.width d
  let S := sites k r h
  let Z := idBits W base S
  let es := program q h base w C s a b
  have hd : 0 < d := by dsimp [d,divideBits]; omega
  have hb : denominator q h ≤ 2^d := by
    calc
      _ ≤ (2^q.den)^(3*h) := Nat.pow_le_pow_left (Nat.lt_two_pow_self.le) _
      _ = 2^(3*h*q.den) := by rw [← pow_mul,Nat.mul_comm q.den]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by dsimp [d,divideBits]; omega)
  have hsize : letsSize es ≤ S := by
    dsimp [es,program]; rw [letsSize_append,divs_size]
    simpa [S,sites,Nat.mul_comm 7] using Nat.add_le_add_right (boundPrefix q hc a b) (cells k h*7)
  have hct : count k r h ≤ count k r h*schemeWeight k r :=
    Nat.le_mul_of_pos_right _ (by dsimp [schemeWeight]; omega)
  have hlen : es.length ≤ S := by
    simp only [es,program,List.length_append,expressions,List.length_map,generate_length,
      divs,List.length_ofFn,S,sites]; omega
  have hcap : addressCap W base S < 2^Z := Nat.lt_log2_self
  have hW : W < 2^Z := by dsimp [addressCap] at hcap; omega
  have hC : C ≤ W := by dsimp [W,d,divideBits,bitWidth,BooleanLower.guard,SignedDivision.width]; omega
  have hZ : Z ≤ Z+W+2 := by omega
  have hconst : C < 2^(Z+W+2) :=
    (hC.trans_lt hW).trans_le (Nat.pow_le_pow_right (by decide) hZ)
  refine ⟨emit_val _ _ _,emit_cost W base S es hsize hlen ?_⟩
  intro e he
  rcases List.mem_append.mp he with hp | ht
  · obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hp
    exact opSmall _ (generate_shape q hc h base a b l hl) hconst
  · obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ht
    exact divSmall (Z := Z) (Zc := Z+W+2) hd hb (by dsimp [W,SignedDivision.width] at hW; omega)
      (by dsimp [W,SignedDivision.width]; omega) _

end LinearQuerySynthesis.RandomSubcubic.PhysicalEmission

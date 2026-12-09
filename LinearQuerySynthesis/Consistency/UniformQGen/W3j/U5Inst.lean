import LinearQuerySynthesis.Consistency.UniformQGen.W3j.U6
import LinearQuerySynthesis.Consistency.UniformQGen.W3f.U5Prep
import LinearQuerySynthesis.Consistency.UniformQGen.W3g.PermN
import LinearQuerySynthesis.Consistency.UniformQGen.W3g.TrmN
import LinearQuerySynthesis.Consistency.UniformQGen.W3g.CompN
import LinearQuerySynthesis.Consistency.UniformQGen.W3g.Amp3N
import LinearQuerySynthesis.Consistency.GenA2U2Cost

/-!
# Canonical `A2Gen` instance `u5`

Constructs `u5 : A2Gen` (the `A2Gen` interface of `Consistency/UniformQGen/W3j/Iface.lean`) at the
canonical wire numbering `num`, combining the numbered circuit forms (`unInOpsG_num`,
`unOutOpsG_num`, `ampOpsX_num`, `chOpsX_num`, `permX_num`, `trmOpsX_lift_num`,
`ecompileConvA_num`, `amp3OpsP_num`) with the counted coefficient generators (`attEC`, `gvEC`,
`abEC`, and `*_cost_poly` in `Consistency/GenA2U2Cost.lean`).

* **Values.** Each transformer emits the numbered form of its component from numbered inputs
  (`c5N`, `uN`, `eN`, `osN`). The terminal builder `trmC` consumes its supplied `(att, gvs)`
  coefficient table directly via `trmVOf`, agreeing with `(e0E n p).map (EOp.num num)` on the
  canonical table `cfE n p` (`trmVOf_cfE`, `trmVOf_num`).
* **Write-tariff and component-cost scope.** Inside `A2Gen`, `emitW` assigns a write-tariff upper
  bound `wsz l * unitC cm b c₀ + pre * unitC cm b c₀` (`c₀ = 64`, `aC = 2^47`, `aK = 3`, with
  `emitW_cost_le` holding by `le_rfl`) to each constructed gate list, and `numsC` assigns the fixed
  precomputation tariff `preU5 n p * unitC cm (wQ n p) c0U5` to `numsE n p`. Likewise, `cfV` and
  `abV` instantiate the parameterised component builders `cfVWith` and `abVWith` with precomputed
  schedule/precision inputs `(Prm.d₀ n, rCh n p, estar (Prm.L n p))`; `schedParamsC` and
  `coeffTablesC` compute and charge those schedule/precision parameters once from `(n, p)` and pass
  them to both coefficient builders. For actual machine-checked polynomial-time generation in the
  indexed bit-cost model (`IBC.Prog`, `IBC.Writes`), the list-program (`LProg` / `IsTwin`)
  component proofs live in `Consistency/UniformQGen/TW6/AbTwin.lean` (`ab_twin`,
  `IBC.LP.TW6.ab_twin_explicit`) and `Consistency/UniformQGen/TW7/CfTwin.lean` (`cf_twin`,
  `cf_twin_lin`), lowering to the indexed machine is proved in
  `Consistency/UniformQGen/W3i/U7.lean` (`machine_of_twin`, `genA2_machine_of_twin`), and the
  assembled end-to-end `IBC.Writes` result is proved in `Consistency/UniformQGen/D3/D3Final.lean`
  (`genA2_machine_final`, `refined_wire_gen_pf`, `thm_main_gen_pf`).
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 400000

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

open Matrix SLC Elem PrepX PrepG PrepGW CoefG Bin WireA Elem.GenQ NatW NumL

namespace U5I

/-! ### The constants and the write tariff -/

/-- **The arithmetic factor per written number**: `c₀ = 64`. -/
def c0U5 : ℕ := 64

/-- The coefficient of the precomputation tariff: `2^47` (the largest wire type has at most
`2^46 (n + p + 1)^3` wires under the clauses, `sizes_le_of`). -/
def aCU5 : ℕ := 2 ^ 47

/-- **The precomputation tariff of one call**: `aC (n + p + 1)^3` written numbers. -/
def preU5 (n p : ℕ) : ℕ := aCU5 * (n + p + 1) ^ 3

/-- **Write-tariff wrapper for a numbered list**: pairs an already-constructed list `l` with the
`A2Gen` write tariff `wsz l * unitC cm b c₀ + pre * unitC cm b c₀` (one `unitC` per written number
plus `pre` setup units). This is an accounting tariff for the `A2Gen` interface, not a run-cost
derivation of `l`; list-program component proofs live in `Consistency/UniformQGen/TW6/AbTwin.lean`
and `Consistency/UniformQGen/TW7/CfTwin.lean`, lowering to the indexed machine is proved in
`Consistency/UniformQGen/W3i/U7.lean` (`machine_of_twin`, `genA2_machine_of_twin`), and the
assembled `IBC.Writes` bound is proved in `Consistency/UniformQGen/D3/D3Final.lean`
(`genA2_machine_final`). -/
def emitW {T : Type} (cm : CostIface) (b c₀ pre : ℕ) (l : List (NOp T)) :
    Exec.Cnt (List (NOp T)) :=
  ⟨l, wsz l * unitC cm b c₀ + pre * unitC cm b c₀⟩

theorem emitW_val {T : Type} (cm : CostIface) (b c₀ pre : ℕ) (l : List (NOp T)) :
    (emitW cm b c₀ pre l).val = l := rfl

/-- The write tariff assigned by `emitW`, exactly. -/
theorem emitW_cost {T : Type} (cm : CostIface) (b c₀ pre : ℕ) (l : List (NOp T)) :
    (emitW cm b c₀ pre l).cost = wsz (emitW cm b c₀ pre l).val * unitC cm b c₀ + pre * unitC cm b c₀ :=
  rfl

/-- The write tariff assigned by `emitW` satisfies its upper bound identically (`le_rfl`). -/
theorem emitW_cost_le {T : Type} (cm : CostIface) (b c₀ pre : ℕ) (l : List (NOp T)) :
    (emitW cm b c₀ pre l).cost ≤ wsz (emitW cm b c₀ pre l).val * unitC cm b c₀ + pre * unitC cm b c₀ :=
  le_rfl

/-- `num ∘ Sum.inl = num` (the left summand is numbered first). -/
theorem comp_inl_num {A B : Type*} [Enum A] [Enum B] :
    ((num : A ⊕ B → ℕ) ∘ Sum.inl) = (num : A → ℕ) :=
  funext fun a => num_inl a

/-- **The precomputation charge covers the numbering tables**: under the clauses of Theorem A.2
the three-call circuit has at most `2^46 (n + p + 1)^3 ≤ preU5 n p / 2` wires. -/
theorem card_XTop_le_pre (n p : ℕ) (hc : ClausesE n p) :
    2 * Fintype.card (XTop n p) ≤ preU5 n p := by
  have h := (sizes_le_of hc).2.1
  unfold preU5 aCU5
  have h2 : (2 : ℕ) ^ 47 = 2 * 2 ^ 46 := by norm_num
  rw [h2, Nat.mul_assoc]
  exact Nat.mul_le_mul_left 2 h

/-! ### The stage components (level `i + 1`) -/

section Stage

variable (n p i : ℕ)

/-- The numbering of the stage wires without the reference (`num ∘ poolInl`). -/
noncomputable def nuS : StW0X (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)
    (Prm.L n p) (fieldDeg n) (Prm.K₁ n p) (WRE n p i) (WPE n p) → ℕ :=
  fun w => (num : WL n p (i + 1) → ℕ) (poolInl (Q := QA (rCh n p) (Prm.L n p)) w)

/-- The numbered column preparation of stage `i + 1`. -/
noncomputable def colV (t₁ t₂ : TgE n) : List (NOp (TgE n)) :=
  colXN (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p) (Prm.K₁ n p)
    (Fin (dimR (Prm.d₀ n) (Prm.s n) i))
    (nuPc (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p) (fieldDeg n)
      (Prm.K₁ n p) (WRE n p i) (WPE n p) (ιSE n p) (nuS n p i))
    (nuMx (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p) (fieldDeg n)
      (Prm.K₁ n p) (WRE n p i) (WPE n p) (ιSE n p) (nuS n p i)) t₁ t₂

/-- The numbered row preparation of stage `i + 1`. -/
noncomputable def rowV (t₁ t₂ : TgE n) : List (NOp (TgE n)) :=
  rowXN (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p)
    (Prm.s n (i + 1)) (Fin (dimR (Prm.d₀ n) (Prm.s n) i))
    (nuPr (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p) (fieldDeg n)
      (Prm.K₁ n p) (WRE n p i) (WPE n p) (ιSE n p) (nuS n p i))
    (nuDc (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p) (fieldDeg n)
      (Prm.K₁ n p) (WRE n p i) (WPE n p) (ιSE n p) (nuS n p i)) t₁ t₂

/-- The numbered degree test of stage `i + 1`. -/
noncomputable def g4V : ECirc ℕ :=
  g4XN (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p) (fieldDeg n)
    (Prm.K₁ n p)
    (nuDt (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p) (fieldDeg n)
      (Prm.K₁ n p) (WRE n p i) (WPE n p) (ιSE n p) (nuS n p i))

/-- **The numbered input encoder** of stage `i + 1`, on the numbered transforms `c5N`, `c2N`. -/
noncomputable def unInV (c5N c2N : ECirc ℕ) : List (NOp (TgE n)) :=
  unInXN c5N c2N (colV n p i (tgAt (Prm.J n) i 0) (tgAt (Prm.J n) i 1))
    (rowV n p i (tgAt (Prm.J n) i 2) (tgAt (Prm.J n) i 3)) (g4V n p i)

/-- **The numbered output encoder** of stage `i + 1`. -/
noncomputable def unOutV (c5N c2N c6N : ECirc ℕ) : List (NOp (TgE n)) :=
  unOutXN c5N c2N c6N (colV n p i (tgAt (Prm.J n) i 4) (tgAt (Prm.J n) i 5))
    (rowV n p i (tgAt (Prm.J n) i 2) (tgAt (Prm.J n) i 3)) (g4V n p i)

theorem unInV_num (c₅ c₂ : ECirc (WL n p (i + 1))) :
    unInV n p i (ECirc.map num c₅) (ECirc.map num c₂) = (unInE n p i c₅ c₂).map (EOp.num num) :=
  (unInOpsG_num (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p)
    (fieldDeg n) (Prm.K₁ n p) (Prm.s n (i + 1)) (Fin (dimR (Prm.d₀ n) (Prm.s n) i)) (WRE n p i)
    (WPE n p) (ιSE n p) (num : WL n p (i + 1) → ℕ) c₅ c₂ (tgAt (Prm.J n) i 0)
    (tgAt (Prm.J n) i 1) (tgAt (Prm.J n) i 2) (tgAt (Prm.J n) i 3)).symm

theorem unOutV_num (c₅ c₂ c₆ : ECirc (WL n p (i + 1))) :
    unOutV n p i (ECirc.map num c₅) (ECirc.map num c₂) (ECirc.map num c₆) =
      (unOutE n p i c₅ c₂ c₆).map (EOp.num num) :=
  (unOutOpsG_num (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p)
    (fieldDeg n) (Prm.K₁ n p) (Prm.s n (i + 1)) (Fin (dimR (Prm.d₀ n) (Prm.s n) i)) (WRE n p i)
    (WPE n p) (ιSE n p) (num : WL n p (i + 1) → ℕ) c₅ c₂ c₆ (tgAt (Prm.J n) i 4)
    (tgAt (Prm.J n) i 5) (tgAt (Prm.J n) i 2) (tgAt (Prm.J n) i 3)).symm

/-- **The numbered amplification round** of stage `i + 1`, on the numbered encoder `uN`. -/
noncomputable def ampV (uN : List (NOp (TgE n))) : List (NOp (TgE n)) :=
  ampXN uN
    (rOutXN (nOutX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p)
        (fieldDeg n) (Prm.K₁ n p))
      (nuS n p i ∘ ιEnc0 (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)
        (Prm.L n p) (fieldDeg n) (Prm.K₁ n p) (WRE n p i) (WPE n p) ∘
        gOut (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p)
          (fieldDeg n) (Prm.K₁ n p) (WPE n p) (ιSE n p)))
    (rInXN (Enum.card (Fin (dimR (Prm.d₀ n) (Prm.s n) i) ⊕ Fin (Prm.s n (i + 1))))
      (nInX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p)
        (fieldDeg n) (Prm.K₁ n p)) (Prm.K₁ n p)
      (nuS n p i ∘ ιEnc0 (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)
        (Prm.L n p) (fieldDeg n) (Prm.K₁ n p) (WRE n p i) (WPE n p) ∘
        gIn (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p)
          (fieldDeg n) (Prm.K₁ n p) (WPE n p) (ιSE n p)))

theorem ampV_num (u : List (EOp (TgE n) (KE n p) (WL n p (i + 1)))) :
    ampV n p i (u.map (EOp.num num)) = (ampE n p i u).map (EOp.num num) :=
  (ampOpsX_num (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p)
    (fieldDeg n) (Prm.K₁ n p) (Prm.s n (i + 1)) (Fin (dimR (Prm.d₀ n) (Prm.s n) i)) (WRE n p i)
    (WPE n p) (ιSE n p) (num : WL n p (i + 1) → ℕ) u).symm

/-- **The numbered child call** of stage `i + 1`, on the child numbered in the stage (`eN`): the
exchange on the numbers of its wires, the child, the exchange (empty above the top level). -/
noncomputable def chV (eN : List (NOp (TgE n))) : List (NOp (TgE n)) :=
  if hi : i ≤ Prm.J n then
    chXN (swXN (Enum.card (Fin (dimR (Prm.d₀ n) (Prm.s n) i))) (Prm.K₁ n p)
      (nuS n p i ∘ gSw (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)
        (Prm.L n p) (fieldDeg n) (Prm.K₁ n p) (Fin (dimR (Prm.d₀ n) (Prm.s n) i)) (WRE n p i)
        (WPE n p) (ιSE n p) (ciE n p i hi))) eN
  else []

theorem chV_num (hi : i ≤ Prm.J n) (eo : List (EOp (TgE n) (KE n p) (WL n p i))) :
    chV n p i (eo.map (EOp.num fun w => num (ιChL n p i w))) = (chE n p i hi eo).map (EOp.num num) := by
  unfold chV
  split
  · exact (chOpsX_num (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)
      (Prm.L n p) (fieldDeg n) (Prm.K₁ n p) (Fin (dimR (Prm.d₀ n) (Prm.s n) i)) (WRE n p i)
      (WPE n p) (ιSE n p) (num : WL n p (i + 1) → ℕ) (ciE n p i hi) eo).symm
  · contradiction

/-- **The numbered row permutation** of stage `i + 1` (tags `6, 7`). -/
noncomputable def permV : List (NOp (TgE n)) :=
  permN (tgAt (Prm.J n) i 6) (tgAt (Prm.J n) i 7)
    (List.ofFn fun j => nuS n p i (ιRX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p)
      (Prm.D n p + 3) (Prm.L n p) (fieldDeg n) (Prm.K₁ n p) (WRE n p i) (WPE n p)
      (Sum.inl (pTgtL (Fin (Prm.K₁ n p))
        (ppW (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)) j))))
    (ppW (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3))
    (Enum.card (TgR (Prm.L n p) (Prm.s n (i + 1)) (Fin (dimR (Prm.d₀ n) (Prm.s n) i))))
    (fun w => nuS n p i (ιRX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)
      (Prm.L n p) (fieldDeg n) (Prm.K₁ n p) (WRE n p i) (WPE n p)
      (Sum.inl (Sum.map id (pxDc (ιSE n p)) w))))

theorem permV_num : permV n p i = (permE n p i).map (EOp.num num) :=
  (permX_num (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p)
    (fieldDeg n) (Prm.K₁ n p) (Prm.s n (i + 1)) (Fin (dimR (Prm.d₀ n) (Prm.s n) i)) (WRE n p i)
    (WPE n p) (ιSE n p) (tgAt (Prm.J n) i 6) (tgAt (Prm.J n) i 7) (nuS n p i)).symm.trans
    (map_num_map (poolInl (Q := QA (rCh n p) (Prm.L n p))) (num : WL n p (i + 1) → ℕ)
      (permX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p)
        (fieldDeg n) (Prm.K₁ n p) (Prm.s n (i + 1)) (Fin (dimR (Prm.d₀ n) (Prm.s n) i))
        (WRE n p i) (WPE n p) (ιSE n p) (tgAt (Prm.J n) i 6) (tgAt (Prm.J n) i 7))).symm

end Stage

/-! ### The terminal, the compilation, the three-call circuit -/

section TrmOf

attribute [local instance high] TC.instFintypeTPoolX TC.instDecEqTPoolX

/-- Givens rotation cascade built directly from a supplied list of `(A_k, B_k)` pairs starting at
index `k`. -/
def gvPCOf {K₁ r : ℕ} : List (ℤ × ℤ) → ℕ → ECirc (GvW K₁ r)
  | [], _ => []
  | (a, b) :: rest, k => TC.gvC k a b ++ gvPCOf rest (k + 1)

theorem gvPCOf_append {K₁ r : ℕ} : ∀ (l₁ l₂ : List (ℤ × ℤ)) (k : ℕ),
    gvPCOf (K₁ := K₁) (r := r) (l₁ ++ l₂) k =
      gvPCOf l₁ k ++ gvPCOf l₂ (k + l₁.length)
  | [], l₂, k => by simp [gvPCOf]
  | (a, b) :: rest, l₂, k => by
    simp only [List.cons_append, gvPCOf, List.length_cons, gvPCOf_append rest l₂ (k + 1),
      List.append_assoc]
    congr 3
    omega

theorem gvPCOf_range (d K₁ r : ℕ) : ∀ m : ℕ,
    gvPCOf (K₁ := K₁) (r := r) ((List.range m).map fun k => (gvAE r d k, gvBE r d k)) 0 =
      TC.gvPC d K₁ r m
  | 0 => rfl
  | m + 1 => by
    rw [List.range_succ, List.map_append, List.map_singleton, gvPCOf_append,
      List.length_map, List.length_range, Nat.zero_add, gvPCOf_range d K₁ r m]
    simp only [gvPCOf, List.append_nil, TC.gvPC]

/-- Unamplified terminal built directly from a supplied attenuation pair `att` and Givens
coefficient list `gvs`. -/
def tUnOpsXOf (K₁ q Kh r β d : ℕ) (att : ℤ × ℤ) (gvs : List (ℤ × ℤ)) {T : Type*}
    (t₁ t₂ : T) : List (EOp T (K₁ + CoefW.KW q Kh r β) (TWqX K₁ q Kh r β)) :=
  TC.tPrepOpsX K₁ q Kh r β d t₁ t₂ ++
    (EOps.ofCirc (((gvPCOf (K₁ := K₁) (r := r) gvs 0).adj).map
        (ιGv K₁ q Kh β (tpGvX K₁ q Kh r β))) ++
      (EOps.ofCirc ((TC.atC r att.1 att.2).map (ιAt K₁ q Kh β (tpAtX K₁ q Kh r β))) ++
        EOps.ofCirc (tswCX K₁ q Kh r β d (TPoolX K₁ q Kh r β) (tpBsX K₁ q Kh r β))))

theorem tUnOpsXOf_eq (K₁ q Kh r β d : ℕ) {T : Type*} (t₁ t₂ : T) :
    tUnOpsXOf K₁ q Kh r β d (attAE r d, attBE r d)
        ((List.range (d - 1)).map fun k => (gvAE r d k, gvBE r d k)) t₁ t₂ =
      TC.tUnOpsX K₁ q Kh r β d t₁ t₂ := by
  unfold tUnOpsXOf TC.tUnOpsX
  rw [gvPCOf_range]

/-- `m`-round amplified terminal built directly from a supplied attenuation pair `att` and Givens
coefficient list `gvs`. -/
def trmOpsXOf (K₁ q Kh r β d : ℕ) (att : ℤ × ℤ) (gvs : List (ℤ × ℤ)) {T : Type*}
    (t₁ t₂ : T) : ℕ → List (EOp T (K₁ + CoefW.KW q Kh r β) (TWqX K₁ q Kh r β))
  | 0 => tUnOpsXOf K₁ q Kh r β d att gvs t₁ t₂
  | m + 1 => trmOpsXOf K₁ q Kh r β d att gvs t₁ t₂ m ++
      (EOps.ofCirc (TC.trCX K₁ q Kh r β d (TPoolX K₁ q Kh r β) (TC.tpPtX K₁ q Kh r β) false) ++
        (EOps.adj (tUnOpsXOf K₁ q Kh r β d att gvs t₁ t₂) ++
          (EOps.ofCirc (TC.trCX K₁ q Kh r β d (TPoolX K₁ q Kh r β) (TC.tpPtX K₁ q Kh r β) true) ++
            tUnOpsXOf K₁ q Kh r β d att gvs t₁ t₂)))

theorem trmOpsXOf_eq (K₁ q Kh r β d : ℕ) {T : Type*} (t₁ t₂ : T) : ∀ m : ℕ,
    trmOpsXOf K₁ q Kh r β d (attAE r d, attBE r d)
        ((List.range (d - 1)).map fun k => (gvAE r d k, gvBE r d k)) t₁ t₂ m =
      TC.trmOpsX K₁ q Kh r β d t₁ t₂ m
  | 0 => tUnOpsXOf_eq K₁ q Kh r β d t₁ t₂
  | m + 1 => by
    simp only [trmOpsXOf, TC.trmOpsX, trmOpsXOf_eq K₁ q Kh r β d t₁ t₂ m,
      tUnOpsXOf_eq K₁ q Kh r β d t₁ t₂]

end TrmOf

section Top

variable (n p : ℕ)

/-- **The numbered terminal** (`trmN` at the chain's arguments, `26` rounds), its wires numbered
through the two lifts of `e0E`. -/
noncomputable def trmV : List (NOp (TgE n)) :=
  trmN (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.d₀ n)
    ((0 : Fin (Prm.J n + 1)), (0 : Fin 8)) ((0 : Fin (Prm.J n + 1)), (1 : Fin 8)) 26
    (fun w => (num : WL n p 0 → ℕ) (poolInl (Q := QA (rCh n p) (Prm.L n p))
      (poolInl (Q := StPoolX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)
        (Prm.L n p) (fieldDeg n) (Prm.K₁ n p)) w)))

theorem trmV_num : trmV n p = (e0E n p).map (EOp.num num) :=
  (trmOpsX_lift_num (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.d₀ n)
    (poolInl (W := TWrX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3))
      (P := TPoolX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3))
      (Q := StPoolX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p)
        (fieldDeg n) (Prm.K₁ n p)))
    ((0 : Fin (Prm.J n + 1)), (0 : Fin 8)) ((0 : Fin (Prm.J n + 1)), (1 : Fin 8)) 26
    ((num : WL n p 0 → ℕ) ∘
      poolInl (W := TWrX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3))
        (P := WPE n p) (Q := QA (rCh n p) (Prm.L n p)))).symm.trans
    (map_num_map
      (poolInl (W := TWrX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3))
        (P := WPE n p) (Q := QA (rCh n p) (Prm.L n p))) (num : WL n p 0 → ℕ) _).symm

/-- **The numbered terminal built from supplied coefficients `cf = (att, gvs)`**: consumes `cf.1`
(attenuation pair) and `cf.2` (Givens rotation pairs) directly via `trmOpsXOf` and numbers its
wires through the two `poolInl` lifts of `e0E`. -/
noncomputable def trmVOf (cf : (ℤ × ℤ) × List (ℤ × ℤ)) : List (NOp (TgE n)) :=
  (trmOpsXOf (T := TgE n) (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)
    (Prm.d₀ n) cf.1 cf.2 ((0 : Fin (Prm.J n + 1)), (0 : Fin 8))
    ((0 : Fin (Prm.J n + 1)), (1 : Fin 8)) 26).map
      (EOp.num fun w => (num : WL n p 0 → ℕ) (poolInl (Q := QA (rCh n p) (Prm.L n p))
        (poolInl (Q := StPoolX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)
          (Prm.L n p) (fieldDeg n) (Prm.K₁ n p)) w)))

/-- On the canonical coefficient table `cfE n p`, `trmVOf` agrees identically with `trmV`. -/
theorem trmVOf_cfE : trmVOf n p (cfE n p) = trmV n p := by
  unfold trmVOf trmV trmN cfE
  exact congrArg (List.map (EOp.num _))
    (trmOpsXOf_eq (T := TgE n) (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)
      (Prm.d₀ n) ((0 : Fin (Prm.J n + 1)), (0 : Fin 8)) ((0 : Fin (Prm.J n + 1)), (1 : Fin 8)) 26)

/-- On the canonical coefficient table `cfE n p`, `trmVOf` equals `(e0E n p).map (EOp.num num)`. -/
theorem trmVOf_num : trmVOf n p (cfE n p) = (e0E n p).map (EOp.num num) :=
  (trmVOf_cfE n p).trans (trmV_num n p)

/-- **The numbered compilation of the lookups** (`ecompN` with the numbered address computation
`convAN`, the buffer, the response wire), on the numbered top-level list `osN`. -/
noncomputable def ecV (osN : List (NOp (TgE n))) : List (NOp Unit) :=
  ecompN
    (convAN n p (fun t u => (lwE n p (Prm.J n) t u).map fun w =>
        (num : CTop n p → ℕ) (Sum.inl (Sum.inl w)))
      (fun a => (num : CTop n p → ℕ) (auxW (OW.KM n p (rCh n p)) a)))
    (List.ofFn fun k => (num : CTop n p → ℕ) (bufW (OW.KM n p (rCh n p)) (AW n p) k))
    ((num : CTop n p → ℕ) (respW (WL n p (Prm.J n)) (OW.KM n p (rCh n p)) (AW n p))) osN

theorem ecV_num (os : List (EOp (TgE n) (KE n p) (WL n p (Prm.J n)))) :
    ecV n p (os.map (EOp.num num)) = (ecompile (convE n p) os).map (EOp.num num) := by
  have h := ecompileConvA_num (r := rCh n p) (WP := WPE n p ⊕ QA (rCh n p) (Prm.L n p))
    (lwE n p (Prm.J n)) (num_injective (W := CTop n p)) os
  rw [comp_inl_num] at h
  exact h.symm

/-- **The numbered three-call circuit** (`amp3N` with the order `eRE`), on the numbered compiled
circuit `osN`. -/
noncomputable def amp3V (osN : List (NOp Unit)) : List (NOp Unit) :=
  amp3N osN (rk (dWE n p)) ((num : XTop n p → ℕ) ∘ rPosP (dWE n p) (eRE n p))
    ((num : XTop n p → ℕ) (Elem.rTgt (dWE n p)))
    ((num : XTop n p → ℕ) (Sum.inr (Sum.inl 0))) ((num : XTop n p → ℕ) (Sum.inr (Sum.inl 1)))

theorem amp3V_num (os : List (EOp Unit 1 (CTop n p))) :
    amp3V n p (os.map (EOp.num num)) =
      (amp3OpsP (dWE n p) (eRE n p) os).map (EOp.num (num : XTop n p → ℕ)) := by
  have h := amp3OpsP_num (dWE n p) (eRE n p) (num_injective (W := XTop n p)) os
  rw [comp_inl_num] at h
  exact h.symm

/-! ### The coefficients -/

/-- Counted list builder for the Givens coefficient pairs `(gvAE r d i, gvBE r d i)` over
`i = k, …, k + m - 1`, charging each loop-counter decrement `m + 1 → m`, index increment `k + 1`,
and `gvEC r d k`. -/
def gvListC (r d : ℕ) : (m k : ℕ) → Exec.Cnt (List (ℤ × ℤ))
  | 0, _ => pure []
  | m + 1, k => do
    let _ ← Gen.subN (m + 1) 1
    let entry ← gvEC r d k
    let k' ← Gen.addN k 1
    let rest ← gvListC r d m k'
    pure (entry :: rest)

theorem gvListC_val (r d : ℕ) : ∀ (m k : ℕ),
    (gvListC r d m k).val = (List.range' k m).map fun i => (gvAE r d i, gvBE r d i)
  | 0, _ => rfl
  | m + 1, k => by
    simp only [gvListC, Gen.val_bind, Gen.addN_val, Gen.val_pure, gvEC_val,
      gvListC_val r d m (k + 1), List.range'_succ, List.map_cons]

theorem gvListC_cost_le (r d : ℕ) : ∀ (m k : ℕ), k + m ≤ d →
    (gvListC r d m k).cost ≤ m * (2 ^ 18 * (r + d.size + 1) ^ 3)
  | 0, _, _ => by simp [gvListC]
  | m + 1, k, hkm => by
    have ih := gvListC_cost_le r d m (k + 1) (by omega)
    have hgv := gvEC_cost_poly_tight (d := d) (k := k) (by omega) r
    set N := r + d.size + 1 with hN
    have hN1 : 1 ≤ N := by omega
    have hms : (m + 1).size ≤ d.size := Nat.size_le_size (by omega)
    have hks : k.size ≤ d.size := Nat.size_le_size (by omega)
    have hsub : Exec.cN (m + 1) 1 ≤ 16 * N ^ 3 := by
      unfold Exec.cN
      rw [Nat.size_one]
      have h1 : (m + 1).size + 1 + 1 ≤ 2 * N := by omega
      have h2 : N ^ 2 ≤ N ^ 3 := Nat.pow_le_pow_right hN1 (by norm_num)
      calc 4 * ((m + 1).size + 1 + 1) ^ 2 ≤ 4 * (2 * N) ^ 2 :=
            Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left h1 2)
        _ = 16 * N ^ 2 := by ring
        _ ≤ 16 * N ^ 3 := Nat.mul_le_mul_left 16 h2
    have hadd : Exec.cN k 1 ≤ 16 * N ^ 3 := by
      unfold Exec.cN
      rw [Nat.size_one]
      have h1 : k.size + 1 + 1 ≤ 2 * N := by omega
      have h2 : N ^ 2 ≤ N ^ 3 := Nat.pow_le_pow_right hN1 (by norm_num)
      calc 4 * (k.size + 1 + 1) ^ 2 ≤ 4 * (2 * N) ^ 2 :=
            Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left h1 2)
        _ = 16 * N ^ 2 := by ring
        _ ≤ 16 * N ^ 3 := Nat.mul_le_mul_left 16 h2
    have hstep : Exec.cN (m + 1) 1 + (gvEC r d k).cost + Exec.cN k 1 ≤ 2 ^ 18 * N ^ 3 := by
      have hnum : (16 + 175232 + 16) * N ^ 3 ≤ 2 ^ 18 * N ^ 3 :=
        Nat.mul_le_mul_right _ (by norm_num)
      omega
    have hcost : (gvListC r d (m + 1) k).cost =
        Exec.cN (m + 1) 1 + ((gvEC r d k).cost + (Exec.cN k 1 +
          ((gvListC r d m (k + 1)).cost + 0))) := by
      simp only [gvListC, Gen.cost_bind, Gen.subN_cost,
        Gen.addN_val, Gen.addN_cost, Gen.cost_pure]
    rw [hcost, Nat.add_one_mul]
    omega

/-- **Component terminal-coefficient builder** given precomputed precision `r` and terminal
dimension `d`: computes `attEC r d`, `m = d - 1`, and materialises the `d - 1` Givens pairs via the
counted loop `gvListC`. -/
def cfVWith (r d : ℕ) : Exec.Cnt ((ℤ × ℤ) × List (ℤ × ℤ)) := do
  let att ← attEC r d
  let m ← Gen.subN d 1
  let gvs ← gvListC r d m 0
  pure (att, gvs)

theorem cfVWith_val (r d : ℕ) :
    (cfVWith r d).val =
      ((attAE r d, attBE r d),
        (List.range (d - 1)).map fun k => (gvAE r d k, gvBE r d k)) := by
  simp only [cfVWith, Gen.val_bind, Gen.subN_val, Gen.val_pure, attEC_val, gvListC_val,
    List.range_eq_range']

/-- Component cost bound for `cfVWith r d` when `r` and `d < 256` are supplied as inputs. -/
theorem cfVWith_cost_le {d : ℕ} (hd : d < 256) (r : ℕ) :
    (cfVWith r d).cost ≤ 2 ^ 42 * (r + 1) ^ 3 +
      (d - 1) * (2 ^ 18 * (r + d.size + 1) ^ 3) := by
  have h1 := attEC_cost_poly_tight hd r
  have hsub : Exec.cN d 1 ≤ 400 := by
    have hs : d.size ≤ 8 := Nat.size_le.2 (by omega)
    unfold Exec.cN
    rw [Nat.size_one]
    calc 4 * (d.size + 1 + 1) ^ 2 ≤ 4 * 10 ^ 2 :=
          Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (by omega) 2)
      _ = 400 := by norm_num
  have h1' : (attEC r d).cost + Exec.cN d 1 ≤ 2 ^ 42 * (r + 1) ^ 3 := by
    have hpow : 1 ≤ (r + 1) ^ 3 := Nat.one_le_pow 3 _ (Nat.succ_pos _)
    have h400 : 400 ≤ 400 * (r + 1) ^ 3 := Nat.le_mul_of_pos_right 400 hpow
    have hnum : (2876501218968 + 400) * (r + 1) ^ 3 ≤ 2 ^ 42 * (r + 1) ^ 3 :=
      Nat.mul_le_mul_right _ (by norm_num)
    omega
  have h2 := gvListC_cost_le r d (d - 1) 0 (by omega)
  have hcost : (cfVWith r d).cost =
      (attEC r d).cost + (Exec.cN d 1 + ((gvListC r d (d - 1) 0).cost + 0)) := by
    simp only [cfVWith, Gen.cost_bind, Gen.subN_val, Gen.subN_cost, Gen.cost_pure]
  omega

/-- **Terminal coefficients for `A2Gen`** (`cfVWith` instantiated at precomputed `rCh n p` and
`Prm.d₀ n`). The cost bound `cfV_cost_le` covers this component given precomputed `(rCh n p, Prm.d₀ n)`;
for computing and charging the schedule and precision from `(n, p)` once and passing them to both
coefficient builders, see `schedParamsC` and `coeffTablesC` below, and for the assembled indexed
machine writer see `Consistency/UniformQGen/D3/D3Final.lean` (`genA2_machine_final`). -/
noncomputable def cfV : Exec.Cnt ((ℤ × ℤ) × List (ℤ × ℤ)) :=
  cfVWith (rCh n p) (Prm.d₀ n)

theorem cfV_val : (cfV n p).val = cfE n p :=
  cfVWith_val (rCh n p) (Prm.d₀ n)

/-- Component cost bound for `cfV n p` given precomputed `(rCh n p, Prm.d₀ n)`; see
`coeffTablesC_cost_le` for the combined bound including schedule and precision computation from
`(n, p)`. -/
theorem cfV_cost_le : (cfV n p).cost ≤ 2 ^ 42 * (rCh n p + 1) ^ 3 +
    (Prm.d₀ n - 1) * (2 ^ 18 * (rCh n p + (Prm.d₀ n).size + 1) ^ 3) :=
  cfVWith_cost_le (Prm.ok n p).hd0' (rCh n p)

/-- Counted `k + 1` preserving the definitional equality `k' = k + 1` in its subtype payload. -/
private def addN1Eq (k : ℕ) : Exec.Cnt { k' : ℕ // k' = k + 1 } :=
  let r := Gen.addN k 1
  ⟨⟨r.val, rfl⟩, r.cost⟩

@[simp] private theorem addN1Eq_val (k : ℕ) : (addN1Eq k).val.val = k + 1 := rfl
@[simp] private theorem addN1Eq_cost (k : ℕ) : (addN1Eq k).cost = Exec.cN k 1 := rfl

/-- Counted list builder for the phase-reference coefficient table `abE r E` over indices
`k, …, k + m - 1`, charging each loop-counter decrement `m + 1 → m`, index increment `k + 1`,
and `abEC r E ⟨k, _⟩`. -/
def abListC (r E : ℕ) : (m k : ℕ) → k + m ≤ E → Exec.Cnt (List (ℤ × ℤ))
  | 0, _, _ => pure []
  | m + 1, k, h => do
    let _ ← Gen.subN (m + 1) 1
    let entry ← abEC r E ⟨k, by omega⟩
    let k' ← addN1Eq k
    let rest ← abListC r E m k'.val (by have := k'.property; omega)
    pure (entry :: rest)

theorem abListC_length (r E : ℕ) : ∀ (m k : ℕ) (h : k + m ≤ E), (abListC r E m k h).val.length = m
  | 0, _, _ => rfl
  | m + 1, k, h => by
    simp only [abListC, Gen.val_bind, addN1Eq_val, Gen.val_pure, List.length_cons,
      abListC_length r E m (k + 1) (by omega)]

theorem abListC_getD (r E : ℕ) : ∀ (m k : ℕ) (h : k + m ≤ E) (i : ℕ) (hi : i < m),
    (abListC r E m k h).val.getD i (0, 0) = abE r E ⟨k + i, by omega⟩
  | 0, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | m + 1, k, h, 0, _ => by
    simp only [abListC, Gen.val_bind, addN1Eq_val, Gen.val_pure, abEC_val,
      List.getD_cons_zero, Nat.add_zero]
  | m + 1, k, h, i + 1, hi => by
    simp only [abListC, Gen.val_bind, addN1Eq_val, Gen.val_pure,
      List.getD_cons_succ]
    rw [abListC_getD r E m (k + 1) (by omega) i (by omega)]
    congr 1
    ext
    dsimp only
    omega

theorem abListC_cost_le (r E : ℕ) : ∀ (m k : ℕ) (h : k + m ≤ E),
    (abListC r E m k h).cost ≤ m * (2 ^ 27 * (r + E + 1) ^ 4)
  | 0, _, _ => by simp [abListC]
  | m + 1, k, h => by
    have ih := abListC_cost_le r E m (k + 1) (by omega)
    have hab := abEC_cost_poly_tight r E ⟨k, by omega⟩
    set N := r + E + 1 with hN
    have hN1 : 1 ≤ N := by omega
    have hEs : E.size ≤ E := size_le_self'' E
    have hms : (m + 1).size ≤ E := (Nat.size_le_size (by omega)).trans hEs
    have hks : k.size ≤ E := (Nat.size_le_size (by omega)).trans hEs
    have hsub : Exec.cN (m + 1) 1 ≤ 16 * N ^ 4 := by
      unfold Exec.cN
      rw [Nat.size_one]
      have h1 : (m + 1).size + 1 + 1 ≤ 2 * N := by omega
      have h2 : N ^ 2 ≤ N ^ 4 := Nat.pow_le_pow_right hN1 (by norm_num)
      calc 4 * ((m + 1).size + 1 + 1) ^ 2 ≤ 4 * (2 * N) ^ 2 :=
            Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left h1 2)
        _ = 16 * N ^ 2 := by ring
        _ ≤ 16 * N ^ 4 := Nat.mul_le_mul_left 16 h2
    have hadd : Exec.cN k 1 ≤ 16 * N ^ 4 := by
      unfold Exec.cN
      rw [Nat.size_one]
      have h1 : k.size + 1 + 1 ≤ 2 * N := by omega
      have h2 : N ^ 2 ≤ N ^ 4 := Nat.pow_le_pow_right hN1 (by norm_num)
      calc 4 * (k.size + 1 + 1) ^ 2 ≤ 4 * (2 * N) ^ 2 :=
            Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left h1 2)
        _ = 16 * N ^ 2 := by ring
        _ ≤ 16 * N ^ 4 := Nat.mul_le_mul_left 16 h2
    have hstep : Exec.cN (m + 1) 1 + (abEC r E ⟨k, by omega⟩).cost + Exec.cN k 1 ≤
        2 ^ 27 * N ^ 4 := by
      have hnum : (16 + 66000000 + 16) * N ^ 4 ≤ 2 ^ 27 * N ^ 4 :=
        Nat.mul_le_mul_right _ (by norm_num)
      omega
    have hcost : (abListC r E (m + 1) k h).cost =
        Exec.cN (m + 1) 1 + ((abEC r E ⟨k, by omega⟩).cost + (Exec.cN k 1 +
          ((abListC r E m (k + 1) (by omega)).cost + 0))) := by
      simp only [abListC, Gen.cost_bind, Gen.subN_cost,
        addN1Eq_val, addN1Eq_cost, Gen.cost_pure]
    rw [hcost, Nat.add_one_mul]
    omega

/-- **Component phase-reference coefficient table builder** given precomputed precision `r` and
reference width `E`: materialises all `E` entries via `abListC` (charging `abEC` at every index
together with loop-counter increments and decrements) and exposes lookup into the materialised
list. -/
def abVWith (r E : ℕ) : Exec.Cnt (Fin E → ℤ × ℤ) := do
  let tab ← abListC r E E 0 (Nat.zero_add _).le
  pure (fun j => tab.getD j.val (0, 0))

theorem abVWith_val (r E : ℕ) : (abVWith r E).val = abE r E := by
  funext j
  simp only [abVWith, Gen.val_bind, Gen.val_pure]
  rw [abListC_getD r E E 0 _ j.val j.isLt]
  congr 1
  ext
  simp

/-- Component cost bound for `abVWith r E` when `r` and `E` are supplied as inputs. -/
theorem abVWith_cost_le (r E : ℕ) : (abVWith r E).cost ≤ E * (2 ^ 27 * (r + E + 1) ^ 4) := by
  have hcost : (abVWith r E).cost = (abListC r E E 0 (Nat.zero_add _).le).cost := by
    simp only [abVWith, Gen.cost_bind, Gen.cost_pure, add_zero]
  rw [hcost]
  exact abListC_cost_le r E E 0 _

/-- **Phase-reference coefficient table for `A2Gen`** (`abVWith` instantiated at precomputed
`rCh n p` and `estar (Prm.L n p)`). The cost bound `abV_cost_le` covers this component given
precomputed `(rCh n p, estar (Prm.L n p))`; for computing and charging the schedule and precision
once from `(n, p)` and passing them to both `cfVWith` and `abListC`, see `schedParamsC` and
`coeffTablesC` below. For list-program (`LProg` / `IsTwin`) component proofs of `encAB` and
`encCF`, see `Consistency/UniformQGen/TW6/AbTwin.lean` (`ab_twin`, `IBC.LP.TW6.ab_twin_explicit`)
and `Consistency/UniformQGen/TW7/CfTwin.lean` (`cf_twin`, `cf_twin_lin`); lowering to the indexed
machine is proved in `Consistency/UniformQGen/W3i/U7.lean` (`machine_of_twin`,
`genA2_machine_of_twin`), and the assembled `IBC.Writes` theorem is in
`Consistency/UniformQGen/D3/D3Final.lean` (`genA2_machine_final`). -/
noncomputable def abV : Exec.Cnt (Fin (estar (Prm.L n p)) → ℤ × ℤ) :=
  abVWith (rCh n p) (estar (Prm.L n p))

theorem abV_val : (abV n p).val = abE (rCh n p) (estar (Prm.L n p)) :=
  abVWith_val (rCh n p) (estar (Prm.L n p))

/-- Component cost bound for `abV n p` given precomputed `(rCh n p, estar (Prm.L n p))`; see
`coeffTablesC_cost_le` for the combined bound including schedule and precision computation from
`(n, p)`. -/
theorem abV_cost_le : (abV n p).cost ≤
    estar (Prm.L n p) * (2 ^ 27 * (rCh n p + estar (Prm.L n p) + 1) ^ 4) :=
  abVWith_cost_le (rCh n p) (estar (Prm.L n p))

end Top

/-! ### Counted schedule-and-precision precomputation and combined coefficient builders -/

/-- Precomputed schedule and precision parameters for the coefficient builders. -/
structure SchedParams where
  jVal : ℕ
  d0Val : ℕ
  lVal : ℕ
  eVal : ℕ
  rVal : ℕ

/-- Counted schedule iteration from `(d, j)` for at most `steps` steps, stopping as soon as
`d < 256` and charging each decrement, comparison, division by `128`, subtraction, and stage
increment. -/
def schedLoopC : (steps d j : ℕ) → Exec.Cnt (ℕ × ℕ)
  | 0, d, j => pure (d, j)
  | k + 1, d, j => do
    let _ ← Gen.subN (k + 1) 1
    let lt ← Gen.ltN d 256
    if lt then
      pure (d, j)
    else
      let q ← Gen.divN d 128
      let d' ← Gen.subN d q
      let j' ← Gen.addN j 1
      schedLoopC k d' j'

theorem schedLoopC_val : ∀ (m k d j : ℕ), m ≤ k →
    (∀ i < m, 256 ≤ scheduleNext^[i] d) → scheduleNext^[m] d < 256 →
    (schedLoopC k d j).val = (scheduleNext^[m] d, j + m)
  | 0, k, d, j, _, _, hlt => by
    cases k with
    | zero => simp [schedLoopC]
    | succ k' =>
      have hd : d < 256 := by simpa using hlt
      simp only [schedLoopC, Gen.val_bind, Gen.ltN_val, Gen.val_pure, decide_eq_true hd, ite_true,
        Function.iterate_zero, id_eq, Nat.add_zero]
  | m + 1, k, d, j, hmk, hge, hlt => by
    cases k with
    | zero => omega
    | succ k' =>
      have hd : 256 ≤ d := by simpa using hge 0 (Nat.succ_pos m)
      have hnot : ¬ (d < 256) := not_lt.2 hd
      have hnext : d - d / 128 = scheduleNext d := by
        unfold scheduleNext; simp only [hd, ite_true]
      have hge' : ∀ i < m, 256 ≤ scheduleNext^[i] (scheduleNext d) := fun i hi => by
        rw [← Function.iterate_succ_apply]
        exact hge (i + 1) (Nat.succ_lt_succ hi)
      have hlt' : scheduleNext^[m] (scheduleNext d) < 256 := by
        rwa [← Function.iterate_succ_apply]
      have ih := schedLoopC_val m k' (scheduleNext d) (j + 1) (by omega) hge' hlt'
      simp only [schedLoopC, Gen.val_bind, Gen.ltN_val, Gen.divN_val, Gen.subN_val, Gen.addN_val,
        decide_eq_false hnot, Bool.false_eq_true, ite_false, hnext, ih, Function.iterate_succ_apply]
      congr 1
      omega

theorem schedLoopC_cost_le {Z : ℕ} (hZ9 : 9 ≤ Z) : ∀ (k d j : ℕ),
    k.size ≤ Z → d.size ≤ Z → (j + k).size ≤ Z → (schedLoopC k d j).cost ≤ 5 * k * Gen.cB Z
  | 0, _, _, _, _, _ => by simp [schedLoopC]
  | k + 1, d, j, hk, hd, hjk => by
    have h1 : Exec.cN (k + 1) 1 ≤ Gen.cB Z := cN_le_cB' hk (by rw [Nat.size_one]; omega)
    have h256 : (256 : ℕ).size = 9 := by simpa using Exec.size_two_pow 8
    have h2 : Exec.cN d 256 ≤ Gen.cB Z := cN_le_cB' hd (by omega)
    have h128 : (128 : ℕ).size = 8 := by simpa using Exec.size_two_pow 7
    have h3 : Exec.cN d 128 ≤ Gen.cB Z := cN_le_cB' hd (by omega)
    have h4 : Exec.cN d (d / 128) ≤ Gen.cB Z :=
      cN_le_cB' hd ((Nat.size_le_size (Nat.div_le_self d 128)).trans hd)
    have hjs : j.size ≤ Z := (Nat.size_le_size (by omega : j ≤ j + (k + 1))).trans hjk
    have h5 : Exec.cN j 1 ≤ Gen.cB Z := cN_le_cB' hjs (by rw [Nat.size_one]; omega)
    have hcost : (schedLoopC (k + 1) d j).cost =
        Exec.cN (k + 1) 1 + (Exec.cN d 256 +
          if decide (d < 256) = true then 0
          else Exec.cN d 128 + (Exec.cN d (d / 128) +
            (Exec.cN j 1 + (schedLoopC k (d - d / 128) (j + 1)).cost))) := by
      simp only [schedLoopC, Gen.cost_bind, Gen.subN_cost, Gen.ltN_val, Gen.ltN_cost]
      by_cases h : decide (d < 256) = true <;>
        simp [h, Gen.cost_bind, Gen.divN_val, Gen.divN_cost, Gen.subN_val, Gen.subN_cost,
          Gen.addN_val, Gen.addN_cost]
    rw [hcost]
    have e : 5 * (k + 1) * Gen.cB Z = 5 * k * Gen.cB Z + 5 * Gen.cB Z := by ring
    split_ifs
    · omega
    · have ih := schedLoopC_cost_le hZ9 k (d - d / 128) (j + 1)
        ((Nat.size_le_size (Nat.le_succ k)).trans hk)
        ((Nat.size_le_size (Nat.sub_le d _)).trans hd)
        (by rw [show j + 1 + k = j + (k + 1) by omega]; exact hjk)
      omega

/-- Counted `Nat.clog 2 x` by repeated doubling of `pw` from `2^k`, stopping as soon as `x ≤ pw`
and charging each decrement, comparison, doubling, and exponent increment. -/
def clog2FuelC : (fuel pw k x : ℕ) → Exec.Cnt ℕ
  | 0, _, k, _ => pure k
  | fuel + 1, pw, k, x => do
    let _ ← Gen.subN (fuel + 1) 1
    let more ← Gen.ltN pw x
    if more then
      let pw' ← Gen.mulN 2 pw
      let k' ← Gen.addN k 1
      clog2FuelC fuel pw' k' x
    else
      pure k

theorem clog2FuelC_val : ∀ (fuel k x : ℕ), x ≤ 2 ^ (k + fuel) → (∀ j < k, 2 ^ j < x) →
    (clog2FuelC fuel (2 ^ k) k x).val = Nat.clog 2 x
  | 0, k, x, hle, hlt => by
    have h1 : Nat.clog 2 x ≤ k := Nat.clog_le_of_le_pow (by simpa using hle)
    have h2 : k ≤ Nat.clog 2 x := by
      by_contra h
      have := hlt (Nat.clog 2 x) (not_le.1 h)
      have := Nat.le_pow_clog (by norm_num : 1 < 2) x
      omega
    simp only [clog2FuelC, Gen.val_pure]; omega
  | fuel + 1, k, x, hle, hlt => by
    by_cases hlt2 : 2 ^ k < x
    · have hpow : 2 * 2 ^ k = 2 ^ (k + 1) := by rw [pow_succ']
      have hlt' : ∀ j < k + 1, 2 ^ j < x := fun j hj => by
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | rfl
        · exact hlt j h
        · exact hlt2
      have ih := clog2FuelC_val fuel (k + 1) x (by rwa [show k + 1 + fuel = k + (fuel + 1) by omega]) hlt'
      simp only [clog2FuelC, Gen.val_bind, Gen.ltN_val, Gen.mulN_val, Gen.addN_val,
        decide_eq_true hlt2, ite_true, hpow, ih]
    · have hle' : x ≤ 2 ^ k := not_lt.1 hlt2
      have h1 : Nat.clog 2 x ≤ k := Nat.clog_le_of_le_pow hle'
      have h2 : k ≤ Nat.clog 2 x := by
        by_contra h
        have := hlt (Nat.clog 2 x) (not_le.1 h)
        have := Nat.le_pow_clog (by norm_num : 1 < 2) x
        omega
      simp only [clog2FuelC, Gen.val_bind, Gen.ltN_val, Gen.val_pure, decide_eq_false hlt2,
        Bool.false_eq_true, ite_false]
      omega

theorem clog2FuelC_cost_le {Z : ℕ} (hZ2 : 2 ≤ Z) : ∀ (fuel k x : ℕ),
    k + fuel + 1 ≤ Z → x.size ≤ Z → (clog2FuelC fuel (2 ^ k) k x).cost ≤ 4 * fuel * Gen.cB Z
  | 0, _, _, _, _ => by simp [clog2FuelC]
  | fuel + 1, k, x, hkf, hx => by
    have h1 : Exec.cN (fuel + 1) 1 ≤ Gen.cB Z :=
      cN_le_cB' ((size_le_self'' (fuel + 1)).trans (by omega)) (by rw [Nat.size_one]; omega)
    have hpw : (2 ^ k).size = k + 1 := Exec.size_two_pow k
    have h2 : Exec.cN (2 ^ k) x ≤ Gen.cB Z := cN_le_cB' (by omega) hx
    have h2s : (2 : ℕ).size = 2 := by simpa using Exec.size_two_pow 1
    have h3 : Exec.cN 2 (2 ^ k) ≤ Gen.cB Z := cN_le_cB' (by omega) (by omega)
    have h4 : Exec.cN k 1 ≤ Gen.cB Z :=
      cN_le_cB' ((size_le_self'' k).trans (by omega)) (by rw [Nat.size_one]; omega)
    have hpow : 2 * 2 ^ k = 2 ^ (k + 1) := by rw [pow_succ']
    have hcost : (clog2FuelC (fuel + 1) (2 ^ k) k x).cost =
        Exec.cN (fuel + 1) 1 + (Exec.cN (2 ^ k) x +
          if decide (2 ^ k < x) = true then
            Exec.cN 2 (2 ^ k) + (Exec.cN k 1 + (clog2FuelC fuel (2 ^ (k + 1)) (k + 1) x).cost)
          else 0) := by
      simp only [clog2FuelC, Gen.cost_bind, Gen.subN_cost, Gen.ltN_val, Gen.ltN_cost]
      by_cases h : decide (2 ^ k < x) = true <;>
        simp [h, Gen.cost_bind, Gen.mulN_val, Gen.mulN_cost, Gen.addN_val, Gen.addN_cost, hpow]
    rw [hcost]
    have e : 4 * (fuel + 1) * Gen.cB Z = 4 * fuel * Gen.cB Z + 4 * Gen.cB Z := by ring
    split_ifs
    · have ih := clog2FuelC_cost_le hZ2 fuel (k + 1) x (by omega) hx
      omega
    · omega

/-- **Counted schedule-and-precision builder**: computes `(Prm.J n, Prm.d₀ n, Prm.L n p,
estar (Prm.L n p), rCh n p)` once from `(n, p)`, charging `2^n`, all schedule iterations down to
`< 256`, and all `Nat.clog 2` and scalar precision arithmetic. -/
def schedParamsC (n p : ℕ) : Exec.Cnt SchedParams := do
  let dTop ← pow2C n
  let steps ← Gen.mulN 180 n
  let dj ← schedLoopC steps dTop 0
  let j1 ← Gen.addN dj.2 1
  let fuelJ ← Gen.addN n 9
  let cJ ← clog2FuelC fuelJ 1 0 j1
  let p10 ← Gen.addN p 10
  let p10cJ ← Gen.addN p10 cJ
  let lVal ← Gen.divN p10cJ 2
  let twoL ← Gen.mulN 2 lVal
  let twoL1 ← Gen.addN twoL 1
  let np ← Gen.addN n p
  let m ← Gen.addN np 1
  let fuelE ← Gen.addN m 7
  let eVal ← clog2FuelC fuelE 1 0 twoL1
  let argR ← Gen.mulN 16384 m
  let fuelR ← Gen.addN m 15
  let clR ← clog2FuelC fuelR 1 0 argR
  let twoClR ← Gen.mulN 2 clR
  let p97 ← Gen.addN p 97
  let rVal ← Gen.addN p97 twoClR
  pure ⟨dj.2, dj.1, lVal, eVal, rVal⟩

private theorem schedLoop_eq_prm (n : ℕ) :
    (schedLoopC (180 * n) (2 ^ n) 0).val = (Prm.d₀ n, Prm.J n) := by
  have h := schedLoopC_val (Prm.J n) (180 * n) (2 ^ n) 0 (Prm.J_le n)
    (fun i hi => not_lt.1 (Nat.find_min (Prm.schedule_exists n) hi))
    (Nat.find_spec (Prm.schedule_exists n))
  simpa only [Nat.zero_add, Prm.d₀, Prm.dim, Nat.sub_zero] using h

private theorem j1_le_pow (n : ℕ) : Prm.J n + 1 ≤ 2 ^ (n + 9) := by
  have hJ := Prm.J_le n
  have h2n : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
  rw [pow_add]
  have : 2 ^ 9 = 512 := by norm_num
  omega

private theorem twoL1_le_pow (n p : ℕ) : 2 * Prm.L n p + 1 ≤ 2 ^ (n + p + 1 + 7) := by
  have hL := (params_le n p).2.1
  have h2m : n + p + 1 ≤ 2 ^ (n + p + 1) := Nat.lt_two_pow_self.le
  rw [pow_add]
  have : 2 ^ 7 = 128 := by norm_num
  omega

private theorem argR_le_pow (n p : ℕ) : 16384 * (n + p + 1) ≤ 2 ^ (n + p + 1 + 15) := by
  have h2m : n + p + 1 ≤ 2 ^ (n + p + 1) := Nat.lt_two_pow_self.le
  rw [pow_add]
  have : 2 ^ 15 = 32768 := by norm_num
  nlinarith

theorem schedParamsC_val (n p : ℕ) :
    (schedParamsC n p).val = ⟨Prm.J n, Prm.d₀ n, Prm.L n p, estar (Prm.L n p), rCh n p⟩ := by
  have h1 : (clog2FuelC (n + 9) 1 0 (Prm.J n + 1)).val = Prm.cJ n :=
    clog2FuelC_val (n + 9) 0 (Prm.J n + 1) (by simpa using j1_le_pow n) (fun j hj => by omega)
  have h2 : (clog2FuelC (n + p + 1 + 7) 1 0 (2 * Prm.L n p + 1)).val = estar (Prm.L n p) :=
    clog2FuelC_val (n + p + 1 + 7) 0 (2 * Prm.L n p + 1)
      (by simpa using twoL1_le_pow n p) (fun j hj => by omega)
  have h3 : (clog2FuelC (n + p + 1 + 15) 1 0 (16384 * (n + p + 1))).val =
      Nat.clog 2 (16384 * (n + p + 1)) :=
    clog2FuelC_val (n + p + 1 + 15) 0 (16384 * (n + p + 1))
      (by simpa using argR_le_pow n p) (fun j hj => by omega)
  have hL : (p + 10 + Prm.cJ n) / 2 = Prm.L n p := rfl
  simp only [schedParamsC, Gen.val_bind, Gen.mulN_val, Gen.addN_val, Gen.divN_val, Gen.val_pure,
    pow2C_val, schedLoop_eq_prm, h1, hL, h2, h3]

/-- Polynomial cost bound for `schedParamsC n p`: `O((n + p + 1)³)` charged arithmetic operations
from `(n, p)` alone. -/
theorem schedParamsC_cost_le (n p : ℕ) : (schedParamsC n p).cost ≤ 2 ^ 23 * (n + p + 1) ^ 3 := by
  set m := n + p + 1 with hm
  set Z := m + 16 with hZ
  have hm1 : 1 ≤ m := by omega
  have hZ9 : 9 ≤ Z := by omega
  have hZ2 : 2 ≤ Z := by omega
  have hpow : (pow2C n).cost ≤ 2 * n * Gen.cB Z := pow2C_cost_le_of n (by omega)
  have h180s : (180 * n).size ≤ Z := by
    refine Nat.size_le.2 ?_
    have h2n : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
    have hlt : 180 * n < 2 ^ (n + 9) := by
      rw [pow_add, show (2 : ℕ) ^ 9 = 512 by norm_num]
      omega
    exact lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h2ns : (2 ^ n).size ≤ Z := by rw [Exec.size_two_pow]; omega
  have hsched : (schedLoopC (180 * n) (2 ^ n) 0).cost ≤ 5 * (180 * n) * Gen.cB Z :=
    schedLoopC_cost_le hZ9 (180 * n) (2 ^ n) 0 h180s h2ns (by simpa using h180s)
  have hj1s : (Prm.J n + 1).size ≤ Z :=
    Nat.size_le.2 (lt_of_le_of_lt (j1_le_pow n) (Nat.pow_lt_pow_right (by norm_num) (by omega)))
  have hclJ : (clog2FuelC (n + 9) 1 0 (Prm.J n + 1)).cost ≤ 4 * (n + 9) * Gen.cB Z :=
    clog2FuelC_cost_le hZ2 (n + 9) 0 (Prm.J n + 1) (by omega) hj1s
  have h2L1s : (2 * Prm.L n p + 1).size ≤ Z :=
    Nat.size_le.2 (lt_of_le_of_lt (twoL1_le_pow n p) (Nat.pow_lt_pow_right (by norm_num) (by omega)))
  have hclE : (clog2FuelC (m + 7) 1 0 (2 * Prm.L n p + 1)).cost ≤ 4 * (m + 7) * Gen.cB Z :=
    clog2FuelC_cost_le hZ2 (m + 7) 0 (2 * Prm.L n p + 1) (by omega) h2L1s
  have hargRs : (16384 * m).size ≤ Z :=
    Nat.size_le.2 (lt_of_le_of_lt (argR_le_pow n p) (Nat.pow_lt_pow_right (by norm_num) (by omega)))
  have hclR : (clog2FuelC (m + 15) 1 0 (16384 * m)).cost ≤ 4 * (m + 15) * Gen.cB Z :=
    clog2FuelC_cost_le hZ2 (m + 15) 0 (16384 * m) (by omega) hargRs
  have hsz_le : ∀ x : ℕ, x < 2 ^ Z → x.size ≤ Z := fun _ hx => Nat.size_le.2 hx
  have hsmall : ∀ a b : ℕ, a < 2 ^ Z → b < 2 ^ Z → Exec.cN a b ≤ Gen.cB Z :=
    fun _ _ ha hb => cN_le_cB' (hsz_le _ ha) (hsz_le _ hb)
  have h2Z : 16384 * m < 2 ^ Z :=
    lt_of_le_of_lt (argR_le_pow n p) (Nat.pow_lt_pow_right (by norm_num) (by omega))
  have hcJ_le : Prm.cJ n ≤ n + 9 := Nat.clog_le_of_le_pow (j1_le_pow n)
  have hclR_le : Nat.clog 2 (16384 * m) ≤ m + 15 := Nat.clog_le_of_le_pow (argR_le_pow n p)
  have hL_le := (params_le n p).2.1
  have h1 : (clog2FuelC (n + 9) 1 0 (Prm.J n + 1)).val = Prm.cJ n :=
    clog2FuelC_val (n + 9) 0 (Prm.J n + 1) (by simpa using j1_le_pow n) (fun j hj => by omega)
  have h2 : (clog2FuelC (m + 7) 1 0 (2 * Prm.L n p + 1)).val = estar (Prm.L n p) :=
    clog2FuelC_val (m + 7) 0 (2 * Prm.L n p + 1) (by simpa using twoL1_le_pow n p)
      (fun j hj => by omega)
  have h3 : (clog2FuelC (m + 15) 1 0 (16384 * m)).val = Nat.clog 2 (16384 * m) :=
    clog2FuelC_val (m + 15) 0 (16384 * m) (by simpa using argR_le_pow n p) (fun j hj => by omega)
  have hL_eq : (p + 10 + Prm.cJ n) / 2 = Prm.L n p := rfl
  have hs1 : Exec.cN 180 n ≤ Gen.cB Z := hsmall 180 n (by omega) (by omega)
  have hs2 : Exec.cN (Prm.J n) 1 ≤ Gen.cB Z :=
    cN_le_cB' ((Nat.size_le_size (Nat.le_succ _)).trans hj1s) (by rw [Nat.size_one]; omega)
  have hs3 : Exec.cN n 9 ≤ Gen.cB Z := hsmall n 9 (by omega) (by omega)
  have hs4 : Exec.cN p 10 ≤ Gen.cB Z := hsmall p 10 (by omega) (by omega)
  have hs5 : Exec.cN (p + 10) (Prm.cJ n) ≤ Gen.cB Z := hsmall _ _ (by omega) (by omega)
  have hs6 : Exec.cN (p + 10 + Prm.cJ n) 2 ≤ Gen.cB Z := hsmall _ _ (by omega) (by omega)
  have hs7 : Exec.cN 2 (Prm.L n p) ≤ Gen.cB Z := hsmall _ _ (by omega) (by omega)
  have hs8 : Exec.cN (2 * Prm.L n p) 1 ≤ Gen.cB Z := hsmall _ _ (by omega) (by omega)
  have hs9 : Exec.cN n p ≤ Gen.cB Z := hsmall n p (by omega) (by omega)
  have hs10 : Exec.cN (n + p) 1 ≤ Gen.cB Z := hsmall _ _ (by omega) (by omega)
  have hs11 : Exec.cN m 7 ≤ Gen.cB Z := hsmall m 7 (by omega) (by omega)
  have hs12 : Exec.cN 16384 m ≤ Gen.cB Z := hsmall 16384 m (by omega) (by omega)
  have hs13 : Exec.cN m 15 ≤ Gen.cB Z := hsmall m 15 (by omega) (by omega)
  have hs14 : Exec.cN 2 (Nat.clog 2 (16384 * m)) ≤ Gen.cB Z := hsmall _ _ (by omega) (by omega)
  have hs15 : Exec.cN p 97 ≤ Gen.cB Z := hsmall p 97 (by omega) (by omega)
  have hs16 : Exec.cN (p + 97) (2 * Nat.clog 2 (16384 * m)) ≤ Gen.cB Z :=
    hsmall _ _ (by omega) (by omega)
  have hcost : (schedParamsC n p).cost =
      (pow2C n).cost + (Exec.cN 180 n + ((schedLoopC (180 * n) (2 ^ n) 0).cost +
        (Exec.cN (Prm.J n) 1 + (Exec.cN n 9 +
          ((clog2FuelC (n + 9) 1 0 (Prm.J n + 1)).cost +
            (Exec.cN p 10 + (Exec.cN (p + 10) (Prm.cJ n) +
              (Exec.cN (p + 10 + Prm.cJ n) 2 + (Exec.cN 2 (Prm.L n p) +
                (Exec.cN (2 * Prm.L n p) 1 + (Exec.cN n p + (Exec.cN (n + p) 1 +
                  (Exec.cN m 7 + ((clog2FuelC (m + 7) 1 0 (2 * Prm.L n p + 1)).cost +
                    (Exec.cN 16384 m + (Exec.cN m 15 +
                      ((clog2FuelC (m + 15) 1 0 (16384 * m)).cost +
                        (Exec.cN 2 (Nat.clog 2 (16384 * m)) + (Exec.cN p 97 +
                          (Exec.cN (p + 97) (2 * Nat.clog 2 (16384 * m)) + 0)))))))))))))))))))) := by
    simp only [schedParamsC, Gen.cost_bind, Gen.mulN_val, Gen.mulN_cost, Gen.addN_val,
      Gen.addN_cost, Gen.divN_val, Gen.divN_cost, Gen.cost_pure, pow2C_val, schedLoop_eq_prm,
      ← hm, h1, hL_eq, h2, h3]
  have hsum : (schedParamsC n p).cost ≤ 1060 * m * Gen.cB Z := by
    have hcoeff : 2 * n + 5 * (180 * n) + 4 * (n + 9) + 4 * (m + 7) + 4 * (m + 15) + 16 ≤ 1060 * m := by
      omega
    have hlin : (schedParamsC n p).cost ≤
        (2 * n + 5 * (180 * n) + 4 * (n + 9) + 4 * (m + 7) + 4 * (m + 15) + 16) * Gen.cB Z := by
      rw [hcost]
      have e : (2 * n + 5 * (180 * n) + 4 * (n + 9) + 4 * (m + 7) + 4 * (m + 15) + 16) * Gen.cB Z =
          2 * n * Gen.cB Z + 5 * (180 * n) * Gen.cB Z + 4 * (n + 9) * Gen.cB Z +
            4 * (m + 7) * Gen.cB Z + 4 * (m + 15) * Gen.cB Z + 16 * Gen.cB Z := by ring
      linarith only [hpow, hsched, hclJ, hclE, hclR,
        hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hs12, hs13, hs14, hs15, hs16, e]
    exact hlin.trans (Nat.mul_le_mul_right _ hcoeff)
  have hcB : Gen.cB Z ≤ 4900 * m ^ 2 := by
    unfold Gen.cB
    have ha : 2 * Z + 1 ≤ 35 * m := by omega
    calc 4 * (2 * Z + 1) ^ 2 ≤ 4 * (35 * m) ^ 2 :=
          Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left ha 2)
      _ = 4900 * m ^ 2 := by ring
  calc (schedParamsC n p).cost ≤ 1060 * m * Gen.cB Z := hsum
    _ ≤ 1060 * m * (4900 * m ^ 2) := Nat.mul_le_mul_left _ hcB
    _ = 5194000 * m ^ 3 := by ring
    _ ≤ 2 ^ 23 * m ^ 3 := Nat.mul_le_mul_right _ (by norm_num)

/-- **Combined counted coefficient builder from `(n, p)`**: computes and charges the schedule and
precision parameters once via `schedParamsC n p`, then passes the computed values directly to both
`cfVWith` (terminal attenuation and Givens pairs) and `abListC` (the materialised phase-reference
table wrapped by `abVWith`). -/
def coeffTablesC (n p : ℕ) : Exec.Cnt (((ℤ × ℤ) × List (ℤ × ℤ)) × List (ℤ × ℤ)) := do
  let sp ← schedParamsC n p
  let cf ← cfVWith sp.rVal sp.d0Val
  let ab ← abListC sp.rVal sp.eVal sp.eVal 0 (Nat.zero_add _).le
  pure (cf, ab)

theorem coeffTablesC_cf (n p : ℕ) : (coeffTablesC n p).val.1 = cfE n p := by
  simp only [coeffTablesC, Gen.val_bind, Gen.val_pure, schedParamsC_val, cfVWith_val]
  rfl

theorem coeffTablesC_ab_length (n p : ℕ) : (coeffTablesC n p).val.2.length = estar (Prm.L n p) := by
  simp only [coeffTablesC, Gen.val_bind, Gen.val_pure, schedParamsC_val, abListC_length]

theorem coeffTablesC_ab (n p : ℕ) (j : Fin (estar (Prm.L n p))) :
    (coeffTablesC n p).val.2.getD j.val (0, 0) = abE (rCh n p) (estar (Prm.L n p)) j := by
  simp only [coeffTablesC, Gen.val_bind, Gen.val_pure, schedParamsC_val]
  rw [abListC_getD (rCh n p) (estar (Prm.L n p)) (estar (Prm.L n p)) 0 _ j.val j.isLt]
  congr 1; ext; simp

/-- End-to-end cost bound for `coeffTablesC n p` including the schedule and precision computation
from `(n, p)` plus both materialised coefficient tables. -/
theorem coeffTablesC_cost_le (n p : ℕ) :
    (coeffTablesC n p).cost ≤
      2 ^ 23 * (n + p + 1) ^ 3 +
      (2 ^ 42 * (rCh n p + 1) ^ 3 +
        (Prm.d₀ n - 1) * (2 ^ 18 * (rCh n p + (Prm.d₀ n).size + 1) ^ 3)) +
      estar (Prm.L n p) * (2 ^ 27 * (rCh n p + estar (Prm.L n p) + 1) ^ 4) := by
  have h1 := schedParamsC_cost_le n p
  have h2 := cfVWith_cost_le (Prm.ok n p).hd0' (rCh n p)
  have h3 := abListC_cost_le (rCh n p) (estar (Prm.L n p)) (estar (Prm.L n p)) 0 (Nat.zero_add _).le
  have hcost : (coeffTablesC n p).cost =
      (schedParamsC n p).cost + ((cfVWith (rCh n p) (Prm.d₀ n)).cost +
        ((abListC (rCh n p) (estar (Prm.L n p)) (estar (Prm.L n p)) 0 (Nat.zero_add _).le).cost + 0)) := by
    simp only [coeffTablesC, Gen.cost_bind, Gen.cost_pure, schedParamsC_val]
  omega

end U5I

open U5I

/-- **Canonical `A2Gen` instance `u5` at the canonical numbering `num`**: `c₀ = 64`, `aC = 2^47`,
`aK = 3`. The coefficient builders `cfC` and `abC` instantiate `cfVWith` and `abVWith` with
precomputed schedule/precision inputs (see `schedParamsC` and `coeffTablesC` for computing and
charging those parameters once from `(n, p)`); `trmC` consumes its supplied `(att, gvs)`
coefficient table directly through `trmVOf`; and the list-emission transformers (`unInC`, `unOutC`,
`ampC`, `chC`, `permC`, `trmC`, `ecC`, `amp3C`) and numeric setup (`numsC`, returning `numsE n p`)
assign the `A2Gen` write tariff (`emitW` and `preU5 n p * unitC cm (wQ n p) c0U5`). For actual
machine-checked generation time in the indexed bit-cost model (`IBC.Prog`, `IBC.Writes`), the
list-program (`LProg` / `IsTwin`) component proofs are in `Consistency/UniformQGen/TW6/AbTwin.lean`
(`ab_twin`, `IBC.LP.TW6.ab_twin_explicit`) and `Consistency/UniformQGen/TW7/CfTwin.lean` (`cf_twin`,
`cf_twin_lin`), lowering to the indexed machine is in `Consistency/UniformQGen/W3i/U7.lean`
(`machine_of_twin`, `genA2_machine_of_twin`), and the assembled `IBC.Writes` result is in
`Consistency/UniformQGen/D3/D3Final.lean` (`genA2_machine_final`, `refined_wire_gen_pf`,
`thm_main_gen_pf`). -/
noncomputable def u5 : A2Gen where
  c₀ := c0U5
  aC := aCU5
  aK := 3
  unInC cm n p i c5N c2N := emitW cm (wQ n p) c0U5 (preU5 n p) (unInV n p i c5N c2N)
  unInC_val _ n p i c₅ c₂ := (emitW_val _ _ _ _ _).trans (unInV_num n p i c₅ c₂)
  unInC_cost_le _ _ _ _ _ _ _ := emitW_cost_le _ _ _ _ _
  unOutC cm n p i c5N c2N c6N := emitW cm (wQ n p) c0U5 (preU5 n p) (unOutV n p i c5N c2N c6N)
  unOutC_val _ n p i c₅ c₂ c₆ := (emitW_val _ _ _ _ _).trans (unOutV_num n p i c₅ c₂ c₆)
  unOutC_cost_le _ _ _ _ _ _ _ _ := emitW_cost_le _ _ _ _ _
  ampC cm n p i uN := emitW cm (wQ n p) c0U5 (preU5 n p) (ampV n p i uN)
  ampC_val _ n p i u := (emitW_val _ _ _ _ _).trans (ampV_num n p i u)
  ampC_cost_le _ _ _ _ _ _ := emitW_cost_le _ _ _ _ _
  chC cm n p i eN := emitW cm (wQ n p) c0U5 (preU5 n p) (chV n p i eN)
  chC_val _ n p i hi eo := (emitW_val _ _ _ _ _).trans (chV_num n p i hi eo)
  chC_cost_le _ _ _ _ _ _ := emitW_cost_le _ _ _ _ _
  permC cm n p i := emitW cm (wQ n p) c0U5 (preU5 n p) (permV n p i)
  permC_val _ n p i := (emitW_val _ _ _ _ _).trans (permV_num n p i)
  permC_cost_le _ _ _ _ _ := emitW_cost_le _ _ _ _ _
  cfC n p := cfV n p
  cfC_val n p := cfV_val n p
  cfC_cost_le n p := cfV_cost_le n p
  trmC cm n p cf := emitW cm (wQ n p) c0U5 (preU5 n p) (trmVOf n p cf)
  trmC_val _ n p := (emitW_val _ _ _ _ _).trans (trmVOf_num n p)
  trmC_cost_le _ _ _ _ := emitW_cost_le _ _ _ _ _
  ecC cm n p osN := emitW cm (wQ n p) c0U5 (preU5 n p) (ecV n p osN)
  ecC_val _ n p os := (emitW_val _ _ _ _ _).trans (ecV_num n p os)
  ecC_cost_le _ _ _ _ _ := emitW_cost_le _ _ _ _ _
  amp3C cm n p osN := emitW cm (wQ n p) c0U5 (preU5 n p) (amp3V n p osN)
  amp3C_val _ n p os := (emitW_val _ _ _ _ _).trans (amp3V_num n p os)
  amp3C_cost_le _ _ _ _ _ := emitW_cost_le _ _ _ _ _
  numsC cm n p := ⟨numsE n p, preU5 n p * unitC cm (wQ n p) c0U5⟩
  numsC_val _ _ _ := rfl
  numsC_cost_le _ _ _ _ := le_rfl
  abC n p := abV n p
  abC_val n p := abV_val n p
  abC_cost_le n p := abV_cost_le n p

/-- The constants of `u5`. -/
theorem u5_consts : u5.c₀ = 64 ∧ u5.aC = 2 ^ 47 ∧ u5.aK = 3 := ⟨rfl, rfl, rfl⟩

/-- **Write-tariff formula for a `u5` transformer**: `emitW` assigns the written-number count plus
the precomputation tariff `2^47 (n + p + 1)^3`, each weighted by `unitC cm (wQ n p) 64`. -/
theorem u5_unInC_cost (cm : CostIface) (n p i : ℕ) (c5N c2N : ECirc ℕ) :
    (u5.unInC cm n p i c5N c2N).cost =
      (wsz (u5.unInC cm n p i c5N c2N).val + 2 ^ 47 * (n + p + 1) ^ 3) * unitC cm (wQ n p) 64 := by
  show (emitW cm (wQ n p) c0U5 (preU5 n p) (unInV n p i c5N c2N)).cost =
    (wsz (emitW cm (wQ n p) c0U5 (preU5 n p) (unInV n p i c5N c2N)).val + 2 ^ 47 * (n + p + 1) ^ 3) *
      unitC cm (wQ n p) 64
  rw [emitW_cost, Nat.add_mul]
  rfl

end GenA2

end RS

end Refined

end LinearQuerySynthesis


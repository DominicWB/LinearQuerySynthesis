import LinearQuerySynthesis.Consistency.TerminalRows.W3i.TwinDefs
import LinearQuerySynthesis.Consistency.TerminalPrep.TwinNum.Base
set_option autoImplicit false

/-!
A list of binders (`letsP L`) without `sub` and with nonnegative literals runs on a natural
environment `V` as its mirror `nLets L V` over `ℕ` (`letsEnv_cast`), so a table is a twin as soon as
its values fit (`tbl_twin`). The values are bounded by `c s^d t^e` (`s, t ≥ 1`), the triples computed
from the binders alone (`bLets`, `bLets_ok`). Also the halving-sum gadget `hsumG`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

namespace TN

open Exec Gen

/-! ### The mirror over the naturals -/

def nOp : Op → ℕ → ℕ → ℕ
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .mul, a, b => a * b
  | .div, a, b => a / b
  | .mod, a, b => a % b
  | .monus, a, b => a - b
  | .lt, a, b => if a < b then 1 else 0
  | .le, a, b => if a ≤ b then 1 else 0
  | .eq, a, b => if a = b then 1 else 0

def aN (V : List ℕ) : Atom → ℕ
  | .lit k => k.toNat
  | .var i => V.getD i 0

def nLets : List Stp → List ℕ → List ℕ
  | [], V => V
  | (o, a, b) :: L, V => nLets L (V ++ [nOp o (aN V a) (aN V b)])

def aOK : Atom → Bool
  | .lit k => decide (0 ≤ k)
  | .var _ => true

def opOK : Op → Bool
  | .sub => false
  | _ => true

def stpOK (s : Stp) : Bool := opOK s.1 && aOK s.2.1 && aOK s.2.2

theorem nOp_cast (o : Op) (ho : opOK o = true) (x y : ℕ) :
    o.app (x : ℤ) (y : ℤ) = ((nOp o x y : ℕ) : ℤ) := by
  cases o <;> simp only [Op.app, nOp, opOK] at ho ⊢
  · push_cast; rfl
  · exact absurd ho (by decide)
  · push_cast; rfl
  · push_cast; rfl
  · push_cast; rfl
  · omega
  · split_ifs <;> simp_all
  · split_ifs <;> simp_all
  · split_ifs <;> simp_all

theorem getD_map_cast (V : List ℕ) (i : ℕ) : (V.map (fun x : ℕ => (x : ℤ))).getD i 0 = ((V.getD i 0 : ℕ) : ℤ) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases V[i]? <;> rfl

theorem aN_cast (V : List ℕ) (a : Atom) (ha : aOK a = true) :
    a.ev (V.map (fun x : ℕ => (x : ℤ))) = ((aN V a : ℕ) : ℤ) := by
  cases a with
  | lit k =>
    simp only [aOK, decide_eq_true_eq] at ha
    simp only [Atom.ev, aN]
    omega
  | var i => exact getD_map_cast V i

theorem letsEnv_cast : ∀ (L : List Stp) (V : List ℕ), L.all stpOK = true →
    letsEnv L (V.map (fun x : ℕ => (x : ℤ))) = (nLets L V).map (fun x : ℕ => (x : ℤ))
  | [], _, _ => rfl
  | (o, a, b) :: L, V, h => by
    simp only [List.all_cons, Bool.and_eq_true, stpOK] at h
    obtain ⟨⟨⟨ho, ha⟩, hb⟩, hL⟩ := h
    simp only [letsEnv, nLets]
    rw [aN_cast V a ha, aN_cast V b hb, nOp_cast o ho]
    have e : V.map (fun x : ℕ => (x : ℤ)) ++ [((nOp o (aN V a) (aN V b) : ℕ) : ℤ)] =
        (V ++ [nOp o (aN V a) (aN V b)]).map (fun x : ℕ => (x : ℤ)) := by simp
    rw [e, letsEnv_cast L _ hL]

theorem nLets_prefix : ∀ (L : List Stp) (V : List ℕ), ∃ t, nLets L V = V ++ t
  | [], V => ⟨[], by simp [nLets]⟩
  | (o, a, b) :: L, V => by
    obtain ⟨t, ht⟩ := nLets_prefix L (V ++ [nOp o (aN V a) (aN V b)])
    exact ⟨nOp o (aN V a) (aN V b) :: t, by simp [nLets, ht]⟩

/-- **A table is a twin**: its environment is the natural mirror. -/
theorem tbl_twin (L : List Stp) (V : List ℕ) {k : ℕ} (hV : V.length = k) (hok : L.all stpOK = true)
    (hws : LetsWS k L) {T : LProg} {O : List ℤ} {WT BT : ℕ}
    (hT : IsTwin T (k + L.length) (fun ys _ => ys = (nLets L V).map (fun x : ℕ => (x : ℤ)))
      (fun _ _ => O) (fun _ => WT) (fun _ => BT))
    (W B : ℕ) (hW : L.length + WT ≤ W) (hB : BT ≤ B) (hv : ∀ x ∈ nLets L V, x < 2 ^ B) :
    IsTwin (letsP L T) k (fun xs _ => xs = V.map (fun x : ℕ => (x : ℤ))) (fun _ _ => O) (fun _ => W)
      (fun _ => B) := by
  refine lets_twin' L (V.map (fun x : ℕ => (x : ℤ))) (by simp [hV])
    (by rw [letsEnv_cast L V hok]; exact hT) hws W B hW hB ?_
  rw [letsEnv_cast L V hok]
  intro v hv'
  have hm : v ∈ (nLets L V).map (fun x : ℕ => (x : ℤ)) := List.mem_of_mem_drop hv'
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hm
  simpa using hv x hx

/-! ### Reading a table -/

theorem nLets_length : ∀ (L : List Stp) (V : List ℕ), (nLets L V).length = V.length + L.length
  | [], V => by simp [nLets]
  | (o, a, b) :: L, V => by
    rw [nLets, nLets_length L]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

theorem getD_of_prefix {l₁ l₂ : List ℕ} (h : l₁ <+: l₂) {i : ℕ} (hi : i < l₁.length) :
    l₂.getD i 0 = l₁.getD i 0 := by
  obtain ⟨t, rfl⟩ := h
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem atom_WS_mono {d d' : ℕ} (h : d ≤ d') : ∀ {a : Atom}, a.WS d → a.WS d' := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.IBC.LP.atom_ws_mono, *]

theorem letsWS_get : ∀ (L : List Stp) (k : ℕ), LetsWS k L → ∀ (i : ℕ) (hi : i < L.length),
    L[i].2.1.WS (k + L.length) ∧ L[i].2.2.WS (k + L.length)
  | [], _, _, i, hi => by simp at hi
  | (o, a, b) :: L, k, ⟨ha, hb, hL⟩, i, hi => by
    rcases i with _ | i
    · exact ⟨atom_WS_mono (by simp) ha, atom_WS_mono (by simp) hb⟩
    · have := letsWS_get L (k + 1) hL i (by simpa using hi)
      simp only [List.getElem_cons_succ, List.length_cons]
      rw [show k + (L.length + 1) = k + 1 + L.length by omega]
      exact this

theorem aN_prefix {V W : List ℕ} (h : V <+: W) {a : Atom} (ha : a.WS V.length) : aN W a = aN V a := by
  cases a with
  | lit k => rfl
  | var i => exact getD_of_prefix h ha

theorem nLets_getD_step : ∀ (L : List Stp) (V : List ℕ), LetsWS V.length L → ∀ (i : ℕ) (hi : i < L.length),
    (nLets L V).getD (V.length + i) 0 = nOp L[i].1 (aN (nLets L V) L[i].2.1) (aN (nLets L V) L[i].2.2)
  | [], _, _, i, hi => by simp at hi
  | (o, a, b) :: L, V, ⟨ha, hb, hL⟩, i, hi => by
    have hpre : V ++ [nOp o (aN V a) (aN V b)] <+: nLets L (V ++ [nOp o (aN V a) (aN V b)]) := by
      obtain ⟨t, ht⟩ := nLets_prefix L (V ++ [nOp o (aN V a) (aN V b)])
      exact ⟨t, ht.symm⟩
    have hpre' : V <+: nLets L (V ++ [nOp o (aN V a) (aN V b)]) := (List.prefix_append _ _).trans hpre
    rcases i with _ | i
    · simp only [nLets, Nat.add_zero, List.getElem_cons_zero]
      rw [getD_of_prefix hpre (by simp), aN_prefix hpre' ha, aN_prefix hpre' hb]
      simp
    · have hL' : LetsWS (V ++ [nOp o (aN V a) (aN V b)]).length L := by simpa using hL
      have := nLets_getD_step L _ hL' i (by simpa using hi)
      simp only [List.length_append, List.length_cons, List.length_nil] at this
      simp only [nLets, List.getElem_cons_succ]
      rw [show V.length + (i + 1) = V.length + (0 + 1) + i by omega]
      exact this

/-! ### Bounds `c s^d t^e` -/

/-- A bound `(c, d, e)` stands for `c s^d t^e`. -/
abbrev Bd : Type := ℕ × ℕ × ℕ

def bev (s t : ℕ) (b : Bd) : ℕ := b.1 * s ^ b.2.1 * t ^ b.2.2

def bOp : Op → Bd → Bd → Bd
  | .add, a, b => (a.1 + b.1, max a.2.1 b.2.1, max a.2.2 b.2.2)
  | .mul, a, b => (a.1 * b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)
  | .lt, _, _ => (1, 0, 0)
  | .le, _, _ => (1, 0, 0)
  | .eq, _, _ => (1, 0, 0)
  | _, a, _ => a

def bA (bs : List Bd) : Atom → Bd
  | .lit k => (k.toNat, 0, 0)
  | .var i => bs.getD i (0, 0, 0)

def bLets : List Stp → List Bd → List Bd
  | [], bs => bs
  | (o, a, b) :: L, bs => bLets L (bs ++ [bOp o (bA bs a) (bA bs b)])

variable {s t : ℕ}

theorem bev_mono (hs : 1 ≤ s) (ht : 1 ≤ t) {c d e d' e' : ℕ} (hd : d ≤ d') (he : e ≤ e') :
    bev s t (c, d, e) ≤ bev s t (c, d', e') := by
  unfold bev
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hs hd)) (Nat.pow_le_pow_right ht he)

theorem nOp_le (hs : 1 ≤ s) (ht : 1 ≤ t) (o : Op) {x y : ℕ} {a b : Bd} (hx : x ≤ bev s t a)
    (hy : y ≤ bev s t b) : nOp o x y ≤ bev s t (bOp o a b) := by
  obtain ⟨ca, da, ea⟩ := a
  obtain ⟨cb, db, eb⟩ := b
  cases o
  · simp only [nOp, bOp]
    have h1 := bev_mono hs ht (c := ca) (le_max_left da db) (le_max_left ea eb)
    have h2 := bev_mono hs ht (c := cb) (le_max_right da db) (le_max_right ea eb)
    have h3 : bev s t (ca + cb, max da db, max ea eb) =
        bev s t (ca, max da db, max ea eb) + bev s t (cb, max da db, max ea eb) := by
      unfold bev; ring
    omega
  · exact le_trans (Nat.sub_le _ _) hx
  · simp only [nOp, bOp]
    have h3 : bev s t (ca * cb, da + db, ea + eb) = bev s t (ca, da, ea) * bev s t (cb, db, eb) := by
      unfold bev; ring
    rw [h3]
    exact Nat.mul_le_mul hx hy
  · exact le_trans (Nat.div_le_self _ _) hx
  · exact le_trans (Nat.mod_le _ _) hx
  · exact le_trans (Nat.sub_le _ _) hx
  · simp only [nOp, bOp, bev]; split_ifs <;> simp
  · simp only [nOp, bOp, bev]; split_ifs <;> simp
  · simp only [nOp, bOp, bev]; split_ifs <;> simp

/-- The values are below their bounds. -/
def BdOK (s t : ℕ) (V : List ℕ) (bs : List Bd) : Prop :=
  V.length = bs.length ∧ ∀ i, V.getD i 0 ≤ bev s t (bs.getD i (0, 0, 0))

theorem bdOK_append {V : List ℕ} {bs : List Bd} (h : BdOK s t V bs) {x : ℕ} {b : Bd}
    (hx : x ≤ bev s t b) : BdOK s t (V ++ [x]) (bs ++ [b]) := by
  obtain ⟨hl, hi⟩ := h
  refine ⟨by simp [hl], fun i => ?_⟩
  simp only [List.getD_eq_getElem?_getD]
  by_cases h1 : i < V.length
  · rw [List.getElem?_append_left h1, List.getElem?_append_left (by omega)]
    have := hi i
    simpa [List.getD_eq_getElem?_getD] using this
  · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), hl]
    by_cases h2 : i - bs.length = 0
    · rw [h2]; simpa using hx
    · have h3 : 1 ≤ i - bs.length := by omega
      rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
      simp [bev]

theorem bdOK_aN {V : List ℕ} {bs : List Bd} (h : BdOK s t V bs) (a : Atom) :
    aN V a ≤ bev s t (bA bs a) := by
  cases a with
  | lit k => simp [aN, bA, bev]
  | var i => exact h.2 i

theorem bLets_ok (hs : 1 ≤ s) (ht : 1 ≤ t) :
    ∀ (L : List Stp) (V : List ℕ) (bs : List Bd), BdOK s t V bs → BdOK s t (nLets L V) (bLets L bs)
  | [], _, _, h => h
  | (o, a, b) :: L, _, _, h =>
    bLets_ok hs ht L _ _ (bdOK_append h (nOp_le hs ht o (bdOK_aN h a) (bdOK_aN h b)))

theorem bdOK_lt (hs : 1 ≤ s) (ht : 1 ≤ t) {V : List ℕ} {bs : List Bd} (h : BdOK s t V bs) {c d e B : ℕ}
    (hb : ∀ b ∈ bs, b.1 ≤ c ∧ b.2.1 ≤ d ∧ b.2.2 ≤ e) (hB : c * s ^ d * t ^ e < 2 ^ B) :
    ∀ x ∈ V, x < 2 ^ B := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have h1 := h.2 i
  have hi' : i < bs.length := by rw [← h.1]; exact hi
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hi'] at h1
  obtain ⟨hc, hd, he⟩ := hb _ (List.getElem_mem hi')
  refine lt_of_le_of_lt (le_trans h1 ?_) hB
  unfold bev
  exact Nat.mul_le_mul (Nat.mul_le_mul hc (Nat.pow_le_pow_right hs hd)) (Nat.pow_le_pow_right ht he)

/-! ### The halving sum -/

def hsumL (k : ℕ) : List Stp := [(.div, .var (k + 3), .lit 2), (.add, .var (k + 5), .var (k + 3))]

/-- `(x / 2^K, ∑_{j < K} x / 2^j)` for `x = x0`, `K = c`. -/
def hsumG (k : ℕ) (x0 c : Atom) (T : LProg) : LProg :=
  stageP k x0 (.lit 0) c (hsumL k) (.var (k + 6)) (.var (k + 7)) T

theorem hsumL_env {k : ℕ} {V : List ℤ} (hV : V.length = k) (i : ℕ) (h u v : ℤ) :
    letsEnv (hsumL k) (stepEnv V i h u v) = V ++ [(i : ℤ), h, h - 2, u, h - 2 + 1, v, u / 2, v + u] := by
  simp only [hsumL, letsEnv, stepEnv, Atom.ev, Op.app, List.append_assoc, List.cons_append,
    List.nil_append, getD_app hV, List.getD_cons_succ, List.getD_cons_zero]

theorem hsumG_twin {k : ℕ} {x0 c : Atom} {T : LProg} (V : List ℤ) (hV : V.length = k) (x K : ℕ)
    (hxv : x0.ev V = x) (hcv : c.ev V = K) (hx0 : x0.WS k) (hx0l : x0.lmax = 0)
    (hc : c.WS k) (hcl : c.lmax = 0) {O : List ℤ} {WT BT : ℕ}
    (hT : IsTwin T (k + 2) (fun ys _ => ys = V ++ [((x / 2 ^ K : ℕ) : ℤ),
      ((∑ j ∈ Finset.range K, x / 2 ^ j : ℕ) : ℤ)]) (fun _ _ => O) (fun _ => WT) (fun _ => BT))
    (W B : ℕ) (hW : 13 + 15 * K + WT ≤ W) (hB : BT ≤ B) (hxB : 2 * x < 2 ^ B) (hB2 : 2 ≤ B) :
    IsTwin (hsumG k x0 c T) k (fun xs _ => xs = V) (fun _ _ => O) (fun _ => W) (fun _ => B) := by
  refine stage_twin (x0 := x0) (y0 := .lit 0) (c := c) (L := hsumL k) (fA := .var (k + 6))
    (gA := .var (k + 7)) V hV K
    (fun j => (((x / 2 ^ j : ℕ) : ℤ), ((∑ i ∈ Finset.range j, x / 2 ^ i : ℕ) : ℤ))) B
    hT hx0 trivial hc hcl
    ⟨show k + 3 < k + 6 by omega, trivial, show k + 5 < k + 6 + 1 by omega,
      show k + 3 < k + 6 + 1 by omega, trivial⟩
    (show k + 6 < k + 6 + 2 by omega) (show k + 7 < k + 6 + 2 by omega)
    (by rw [hcv]; simp) (by rw [hxv]; simp [Atom.ev]) (fun i _ h => ?_) (fun i hi h w hw => ?_) ?_ W B
    (by simp only [hsumL, List.length_cons, List.length_nil]; omega) ⟨le_rfl, hB⟩
  · rw [hsumL_env hV]
    simp only [Atom.ev, getD_app hV, List.getD_cons_succ, List.getD_cons_zero, Prod.mk.injEq]
    refine ⟨?_, ?_⟩
    · rw [pow_succ, ← Nat.div_div_eq_div_mul, Int.natCast_div]; rfl
    · rw [Finset.sum_range_succ]; push_cast; ring
  · rw [hsumL_env hV, drop_app hV 6] at hw
    simp only [List.drop_succ_cons, List.drop_zero, List.mem_cons, List.not_mem_nil, or_false] at hw
    have hs := TNA.halv_sum_le x (i + 1)
    have d1 : x / 2 ^ i / 2 ≤ x := le_trans (Nat.div_le_self _ _) (Nat.div_le_self _ _)
    rcases hw with rfl | rfl
    · have e : ((x / 2 ^ i : ℕ) : ℤ) / 2 = ((x / 2 ^ i / 2 : ℕ) : ℤ) := by push_cast; rfl
      rw [e]
      exact natAbs_lt_of (by positivity) (by exact_mod_cast d1) (by omega)
    · have e : ((∑ j ∈ Finset.range i, x / 2 ^ j : ℕ) : ℤ) + ((x / 2 ^ i : ℕ) : ℤ) =
          ((∑ j ∈ Finset.range (i + 1), x / 2 ^ j : ℕ) : ℤ) := by
        rw [Finset.sum_range_succ]; push_cast; ring
      rw [e]
      exact natAbs_lt_of (by positivity) (by exact_mod_cast (show _ ≤ 2 * x by omega)) hxB
  · refine ⟨by simp [hx0l], by simp [Atom.lmax], ?_⟩
    have : (stepP k (hsumL k) (.var (k + 6)) (.var (k + 7))).lmax = 2 := by
      simp [stepP, hsumL, letsP, LProg.lmax, Atom.lmax]
    rw [this]
    have : 2 ^ 1 < 2 ^ B := Nat.pow_lt_pow_right (by norm_num) (by omega)
    simpa using this

end TN

end LP

end IBC

end LinearQuerySynthesis


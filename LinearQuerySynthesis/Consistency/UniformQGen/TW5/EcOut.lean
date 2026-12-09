import LinearQuerySynthesis.Consistency.UniformQGen.TW5.EcBridge

set_option autoImplicit false
set_option synthInstance.maxSize 8192

/-!
* `ec_num`: the numbered compilation of the chain is `ecompN` at the full rows `rowsE` (tag code
  `tgN t = 8 t.1 + t.2`), the buffer `cW + k`, the response `respE`.
* `ecV_flat`: `encNL _ 1` of an `ecompN` at a row table is the flat map of `entOut` (the output of
  `ecCore`).
* `wEnt_le`: the work of one entry is at most `64` per written number of its compiled entries plus
  `124 A` (`A` the row length).
-/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

open Matrix SLC Elem PrepX PrepG PrepGW CoefG Bin WireA Elem.GenQ NumL IBC IBC.LP IBC.LP.TW5

/-- **The tag code**: `8 j + k`. -/
def tgN {a : ℕ} (t : Fin a × Fin 8) : ℕ := 8 * (t.1 : ℕ) + t.2

theorem encT_tgN {a : ℕ} : encT (tgN (a := a)) = tgP := by
  funext t
  simp only [encT, tgN, tgP]
  push_cast
  ring

/-- The row length: the address wires. -/
noncomputable def AE (n p : ℕ) : ℕ := OW.jW n + 3 + OW.locW n p

/-- The first buffer wire: the wires of level `J`. -/
noncomputable def cWE (n p : ℕ) : ℕ := Enum.card (WL n p (Prm.J n))

/-- The response wire. -/
noncomputable def respE (n p : ℕ) : ℕ := cWE n p + KE n p + AE n p

/-- **The row table**: the full row of the tag of code `c`. -/
noncomputable def rowsE (n p : ℕ) (c : ℕ) : List (ℕ × ℕ) := rowN (apE n p) (AE n p) (c / 8) (c % 8)

theorem rowsE_tgN (n p : ℕ) {a : ℕ} (t : Fin a × Fin 8) :
    rowsE n p (tgN t) = rowN (apE n p) (AE n p) t.1 t.2 := by
  have h := t.2.2
  simp only [rowsE, tgN]
  congr 1 <;> omega

theorem length_rowsE (n p c : ℕ) : (rowsE n p c).length = AE n p := by
  simp [rowsE, rowN]

theorem ecompN_congr {T : Type} {c c' : T → RCirc ℕ} {b b' : List ℕ} {r r' : ℕ} {l l' : List (NOp T)}
    (h1 : c = c') (h2 : b = b') (h3 : r = r') (h4 : l = l') : ecompN c b r l = ecompN c' b' r' l' := by
  subst h1 h2 h3 h4; rfl

theorem bufN_eq (n p : ℕ) :
    (List.ofFn fun k : Fin (OW.KM n p (rCh n p)) =>
      (num : CTop n p → ℕ) (bufW (W := WL n p (Prm.J n)) (OW.KM n p (rCh n p)) (AW n p) k)) =
      (List.range (KE n p)).map (cWE n p + ·) := by
  rw [List.ofFn_eq_map, ← List.map_coe_finRange_eq_range, List.map_map]
  exact List.map_congr_left fun k _ => num_bufW n p k

/-- **The numbered compilation of the chain.** -/
theorem ec_num (n p : ℕ) (os : List (EOp (TgE n) (KE n p) (WL n p (Prm.J n)))) :
    (ecompile (convE n p) os).map (EOp.num num) =
      ecompN (fun t => convR (cWE n p + KE n p) (rowsE n p (tgN t)))
        ((List.range (KE n p)).map (cWE n p + ·)) (respE n p) (os.map (EOp.num num)) := by
  have h := ecompileConvA_num (n := n) (p := p) (r := rCh n p)
    (WP := WPE n p ⊕ QA (rCh n p) (Prm.L n p)) (lwE n p (Prm.J n)) (ν := (num : CTop n p → ℕ))
    num_injective os
  refine h.trans (ecompN_congr ?_ (bufN_eq n p) (num_respW n p) ?_)
  · funext t
    rw [rowsE_tgN]
    exact convAN_eq n p t
  · have e1 : ((num : CTop n p → ℕ) ∘ Sum.inl) = (num : WL n p (Prm.J n) → ℕ) :=
      funext fun w => num_inl w
    rw [e1]

/-- **The flat form of the encoded compilation** at a row table. -/
theorem ecV_flat {T : Type} (tg : T → ℕ) (K cW resp : ℕ) (rows : ℕ → List (ℕ × ℕ)) (nos : List (NOp T))
    (hl : ∀ t tgt, NOp.look t tgt ∈ nos → tgt.length = K) :
    encNL (fun _ => 0) 1 (ecompN (fun t => convR (cW + K) (rows (tg t))) ((List.range K).map (cW + ·))
      resp nos) = nos.flatMap (entOut tg K cW resp rows) := by
  rw [ecompN_eq, encNL, List.flatMap_assoc]
  refine List.flatMap_congr fun o ho => ?_
  cases o with
  | g e => simp [entryN, entOut, encN]
  | look t tgt =>
    exact lookV_eq K cW resp (rows (tg t)) _ t tgt (hl t tgt ho) rfl

/-! ### Work -/

theorem wszT_nofCirc {T : Type} (c : ECirc ℕ) : wszT (nofCirc c : List (NOp T)) = 3 * c.length := by
  induction c with
  | nil => rfl
  | cons e c ih =>
    simp only [nofCirc, List.map_cons, wszT, List.sum_cons, nopSz] at ih ⊢
    rw [ih, List.length_cons]; ring

theorem wszT_append {T : Type} (a b : List (NOp T)) : wszT (a ++ b) = wszT a + wszT b := by
  simp [wszT]

theorem wszT_cons {T : Type} (x : NOp T) (l : List (NOp T)) : wszT (x :: l) = nopSz x + wszT l := by
  simp [wszT]

theorem wszT_flatMap {T U : Type} (f : U → List (NOp T)) (l : List U) :
    wszT (l.flatMap f) = (l.map fun u => wszT (f u)).sum := by
  induction l with
  | nil => rfl
  | cons u l ih => rw [List.flatMap_cons, wszT_append, ih, List.map_cons, List.sum_cons]

theorem wEnt_le {T : Type} (tg : T → ℕ) (K cW resp A : ℕ) (rows : ℕ → List (ℕ × ℕ))
    (hA : ∀ c, (rows c).length = A) (o : NOp T) :
    wEnt tg K rows o ≤
      64 * wszT (entryN (fun t => convR (cW + K) (rows (tg t))) ((List.range K).map (cW + ·)) resp o) +
        124 * A := by
  cases o with
  | g e => simp [wEnt, entryN, wszT, nopSz]; omega
  | look t tgt =>
    have hin : K ≤ (siteInN (convR (cW + K) (rows (tg t))) ((List.range K).map (cW + ·)) tgt resp).length := by
      simp [siteInN, hLayer]; omega
    have hout : K ≤ (siteOutN (convR (cW + K) (rows (tg t))) ((List.range K).map (cW + ·)) tgt resp).length := by
      simp [siteOutN, hLayer]
    have hw : wszT (entryN (fun t => convR (cW + K) (rows (tg t))) ((List.range K).map (cW + ·)) resp
        (.look t tgt)) = 3 * (siteInN (convR (cW + K) (rows (tg t))) ((List.range K).map (cW + ·)) tgt resp).length +
          3 + 3 * (siteOutN (convR (cW + K) (rows (tg t))) ((List.range K).map (cW + ·)) tgt resp).length := by
      rw [entryN, wszT_append, wszT_cons, wszT_nofCirc, wszT_nofCirc]
      simp only [nopSz, List.length_singleton]
      ring
    rw [hw]
    simp only [wEnt, wLook, hA]
    omega

end GenA2

end RS

end Refined

end LinearQuerySynthesis


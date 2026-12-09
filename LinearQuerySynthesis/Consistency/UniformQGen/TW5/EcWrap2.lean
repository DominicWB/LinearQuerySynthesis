import LinearQuerySynthesis.Consistency.UniformQGen.TW5.EcWrap1

set_option autoImplicit false
set_option synthInstance.maxSize 8192

/-!
Over `[n, p, a, Lin, 28, hl + 28, hl]` (the parameters and the copy of `prmV n p` at `hl`), `ecBody`
reads ten entries of `prmV`, computes the numbers of the chain (`KW`, `S`, the grid card `G`, the row
length `AE`, `nT = 8 (J + 1)`, the first buffer wire `cWE`, `cWE + KE`, the response `respE`) and runs the
builder followed by `ecCore`. `ecBody_pt`: it writes the encoded numbered compilation.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

open Matrix SLC Elem PrepX PrepG PrepGW CoefG Bin WireA Elem.GenQ NumL IBC IBC.LP IBC.LP.TW5

/-- Read the entry `i` of the copy at level `6` (depth `d`): its address at `d`, its value at `d + 1`. -/
def rdP (i d : ℕ) (k : LProg) : LProg := .bind .add (v 6) (c (i : ℤ)) (.hget (v d) k)

/-- **The body** (depth `7`). -/
def ecBody : LProg :=
  rdP 0 7 (rdP 2 9 (rdP 4 11 (rdP 6 13 (rdP 7 15 (rdP 11 17 (rdP 12 19 (rdP 15 21 (rdP 16 23 (rdP 19 25
  (.bind .sub (v 16) (v 10) (.bind .mul (v 10) (c 2) (.bind .add (v 28) (v 27) (.bind .add (v 29) (v 12)
  (.bind .add (v 30) (v 14) (.bind .add (v 31) (c 3) (.bind .mul (v 10) (c 3) (.bind .add (v 33) (c 2)
  (.bind .mul (v 32) (c 2) (.bind .add (v 34) (v 35) (.bind .sub (v 18) (v 36) (.bind .mul (v 10) (c 4)
  (.bind .add (v 26) (c 3) (.bind .add (v 39) (v 38) (.bind .add (v 40) (v 12) (.bind .add (v 8) (c 1)
  (.bind .mul (v 42) (c 8) (.bind .mul (v 8) (v 18) (.bind .add (v 20) (v 44) (.bind .add (v 45) (v 22)
  (.bind .add (v 46) (v 24) (.bind .add (v 47) (v 16) (.bind .add (v 48) (v 41)
  ((buildP ecP).call 15 50 [v 8, v 26, v 18, v 10, v 12, v 27, v 37, v 32, v 41, v 43, v 2, v 3, v 47, v 48,
    v 49])))))))))))))))))))))))))))))))))

theorem castEq {x y : ℕ} (h : x = y) : ((x : ℕ) : ℤ) = ((y : ℕ) : ℤ) := by rw [h]

theorem pt_bindP' {L : List ℤ} {Q : Mem → Prop} (o : Op) (a b : Atom) (ha : a.WS L.length)
    (hb : b.WS L.length) {body : LProg} {x : ℕ} {ob : List ℤ} {Wb Bb : ℕ}
    (hx : o.app (a.ev L) (b.ev L) = (x : ℤ)) (hxP : ∀ m, Q m → x < m.heap.length)
    (h : PT body (L ++ [(x : ℤ)]) Q ob Wb Bb) : PT (.bind o a b body) L Q ob (1 + Wb) Bb :=
  pt_bind o a b ha hb hx h (fun _ m _ _ hM hq _ => natLt hM (hxP m hq))

theorem look_len (n p : ℕ) (os : List (EOp (TgE n) (KE n p) (WL n p (Prm.J n)))) :
    ∀ t tgt, NOp.look t tgt ∈ os.map (EOp.num num) → tgt.length = KE n p := by
  intro t tgt h
  obtain ⟨o, _, ho⟩ := List.mem_map.1 h
  cases o with
  | g e => simp [EOp.num] at ho
  | look t' tgt' =>
    simp only [EOp.num, NOp.look.injEq] at ho
    rw [← ho.2, List.length_ofFn]

theorem tgN_lt {J : ℕ} (t : Fin (J + 1) × Fin 8) : tgN t < 8 * (J + 1) := by
  have h1 := t.1.2; have h2 := t.2.2
  unfold tgN; omega

/-- The value of the twin. -/
noncomputable def ecVal (n p : ℕ) (os : List (EOp (TgE n) (KE n p) (WL n p (Prm.J n)))) : List ℤ :=
  encNL (fun _ => 0) 1 ((ecompile (convE n p) os).map (EOp.num num))

theorem ecVal_eq (n p : ℕ) (os : List (EOp (TgE n) (KE n p) (WL n p (Prm.J n)))) :
    ecVal n p os = (os.map (EOp.num num)).flatMap (entOut tgN (KE n p) (cWE n p) (respE n p) (rowsE n p)) := by
  rw [ecVal, ec_num]
  exact ecV_flat tgN (KE n p) (cWE n p) (respE n p) (rowsE n p) _ (look_len n p os)

end GenA2

end RS

end Refined

end LinearQuerySynthesis


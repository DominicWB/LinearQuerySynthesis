import LinearQuerySynthesis.Consistency.UniformQGen.TW5.EcCode

set_option autoImplicit false

/-!
* `ph_call`: a call of a point twin with its heap effect.
* `rowP_ph`: over `rArgs`, `rowP` pushes the full row `encRow (rowZ … c)` and writes nothing.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

namespace TW5

open Exec Gen


theorem ph_call {T : LProg} {k d : ℕ} {args : List Atom} {L L' : List ℤ} {Q : Mem → Prop} {o : List ℤ}
    {W B : ℕ} {hs : List ℤ} (hd : L.length = d) (hk : args.length = k) (hargs : ∀ a ∈ args, a.WS d)
    (hv : argVals L args = L') (hB : argsLmax args = 0) (h : PH T L' Q o W B hs) :
    PH (T.call k d args) L Q o W B hs := by
  subst hd
  have hk' : L'.length = k := by rw [← hv]; simp [argVals, hk]
  constructor
  · have h1 := h.1
    unfold PT at h1
    rw [hk'] at h1
    have := call h1 args hk hargs (fun xs m => xs = L ∧ Q m) (fun xs m _ hp => ⟨by rw [hp.1, hv], hp.2⟩)
    exact weaken this (fun _ _ _ hp => hp) (fun _ _ _ _ => rfl) (fun _ _ _ _ => le_rfl)
      (fun _ _ _ _ => by rw [hB]; simp)
  · intro m hm
    rw [run_call rfl hk hargs, hv]
    exact h.2 m hm

theorem mul_le_of_le_one' {z x : ℕ} (h : z ≤ 1) : z * x ≤ x :=
  (Nat.mul_le_mul_right x h).trans (by rw [Nat.one_mul])

theorem e0Z_le (j : ℕ) : e0Z j ≤ 1 := by unfold e0Z; split_ifs <;> omega

theorem fZ_le (S k : ℕ) : fZ S k ≤ 2 * S := by
  unfold fZ
  apply Nat.mul_le_mul_right
  split_ifs <;> omega

theorem codeP_ws : codeP.WS 15 := by simp [codeP, LProg.WS, Atom.WS]

theorem cellP_ws : cellP.WS 43 := by
  unfold cellP
  have h := ws_call (k := 15) (d := 43)
    (args := [v 11, v 2, v 10, v 12, v 13, v 14, v 16, v 17, v 20, v 26, v 27, v 34, v 39, v 41, v 42]) rfl
    (allWS_spec (by decide)) codeP 0 codeP_ws
  exact ⟨show 42 < 43 by norm_num, h⟩

/-- The parameters of one row. -/
def rArgs (J cE K q KW G S A g1 g2 h0 jW jW3 K3 K3q c : ℕ) : List ℤ :=
  [(J : ℤ), (cE : ℤ), (K : ℤ), (q : ℤ), (KW : ℤ), (G : ℤ), (S : ℤ), (A : ℤ), (g1 : ℤ), (g2 : ℤ), (h0 : ℤ),
    (jW : ℤ), (jW3 : ℤ), (K3 : ℤ), (K3q : ℤ), (c : ℤ)]

/-- An atom bound below the depth of a row's level list. -/
macro "wsr" : tactic => `(tactic| first | trivial | exact Nat.le_of_ble_eq_true rfl)

/-- Flatten the level list of the goal into one list literal. -/
macro "flat" : tactic => `(tactic| simp only [List.cons_append, List.nil_append])

/-- The work of one row. -/
def wRow (A : ℕ) : ℕ := 28 + 24 * A

theorem encRow_rowZ (J jW cE K q KW G S A c : ℕ) :
    encRow (rowZ J jW cE K q KW G S A c) =
      (List.range A).flatMap fun a : ℕ => [((a : ℕ) : ℤ)] ++ [(codeZ J jW cE K q KW G S (c / 8) (c % 8) a : ℤ)] := by
  simp [encRow, rowZ, List.flatMap_map]

set_option maxHeartbeats 1000000 in
theorem rowP_ph {Q : Mem → Prop} (hS : StableM Q) {J cE K q KW G S A g1 g2 h0 jW tc Bb : ℕ}
    (hpw : ∀ m, Q m → HeapAt m h0 (pwL jW)) (hg1 : g1 = K * 2 + G + 1) (hg2 : g2 = G + 1)
    (hc : tc / 8 ≤ J) (hV : 8 * (J * cE + J + cE + K + q + KW + G + S + A + tc + 16) < 2 ^ Bb) :
    PH rowP (rArgs J cE K q KW G S A g1 g2 h0 jW (jW + 3) (K * 3) (K * 3 + q) tc) Q [] (wRow A) Bb
      (encRow (rowZ J jW cE K q KW G S A tc)) := by
  subst hg1 hg2
  set j := tc / 8 with hj
  set k := tc % 8 with hk
  have hk8 : k < 8 := Nat.mod_lt _ (by norm_num)
  have hjc : j ≤ tc := Nat.div_le_self _ _
  have hJc : (J - j) * cE ≤ J * cE := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have he0 := e0Z_le j
  have hf := fZ_le S k
  have hz : 1 - e0Z j ≤ 1 := Nat.sub_le _ _
  have hb : ∀ x, x ≤ 8 * (J * cE + J + cE + K + q + KW + G + S + A + tc + 16) → x < 2 ^ Bb :=
    fun x hx => lt_of_le_of_lt hx hV
  have m1 := mul_le_of_le_one' (x := K * 2 + G + 1 + fZ S k) hz
  have m2 := mul_le_of_le_one' (x := K + 2) he0
  have m3 := mul_le_of_le_one' (x := G + 1 + fZ S k) hz
  have m4 := mul_le_of_le_one' (x := 2) he0
  have m5 := mul_le_of_le_one' (x := K) he0
  unfold rowP rArgs
  refine ph_mono (W := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (2 + A * (22 + 2)))))))))))))))))))))))))))) ?_ (le_of_eq (by unfold wRow; ring)) le_rfl
  refine ph_bindN .div (v 15) (c 8) (by wsr) (by wsr) (x := j) (app_div' tc 8) (hb _ (by omega)) ?_
  flat
  refine ph_bindN .mod (v 15) (c 8) (by wsr) (by wsr) (x := k) (app_mod' tc 8) (hb _ (by omega)) ?_
  flat
  refine ph_bindN .sub (v 0) (v 16) (by wsr) (by wsr) (x := J - j) (app_sub' hc) (hb _ (by omega)) ?_
  flat
  refine ph_bindN .mul (v 18) (v 1) (by wsr) (by wsr) (x := (J - j) * cE) (app_mul' _ _)
    (hb _ (by omega)) ?_
  flat
  refine ph_bindN .add (v 19) (c 2) (by wsr) (by wsr) (x := offZ J cE j) (app_add' _ 2)
    (hb _ (by unfold offZ; omega)) ?_
  flat
  refine ph_bindN .eq (v 17) (c 2) (by wsr) (by wsr) (x := if k = 2 then 1 else 0) (app_eq' k 2)
    (hb _ (by split_ifs <;> omega)) ?_
  flat
  refine ph_bindN .eq (v 17) (c 3) (by wsr) (by wsr) (x := if k = 3 then 1 else 0) (app_eq' k 3)
    (hb _ (by split_ifs <;> omega)) ?_
  flat
  refine ph_bindN .add (v 21) (v 22) (by wsr) (by wsr)
    (x := (if k = 2 then 1 else 0) + (if k = 3 then 1 else 0)) (app_add' _ _) (hb _ (by split_ifs <;> omega)) ?_
  flat
  refine ph_bindN .mul (v 23) (v 6) (by wsr) (by wsr) (x := fZ S k) (app_mul' _ _)
    (hb _ (by omega)) ?_
  flat
  refine ph_bindN .eq (v 16) (c 0) (by wsr) (by wsr) (x := e0Z j) (app_eq' j 0) (hb _ (by omega)) ?_
  flat
  refine ph_bindN .sub (c 1) (v 25) (by wsr) (by wsr) (x := 1 - e0Z j) (app_sub' he0)
    (hb _ (by omega)) ?_
  flat
  refine ph_bindN .add (v 5) (v 20) (by wsr) (by wsr) (x := G + offZ J cE j) (app_add' _ _)
    (hb _ (by unfold offZ; omega)) ?_
  flat
  refine ph_bindN .add (v 8) (v 24) (by wsr) (by wsr) (x := K * 2 + G + 1 + fZ S k) (app_add' _ _)
    (hb _ (by omega)) ?_
  flat
  refine ph_bindN .mul (v 26) (v 28) (by wsr) (by wsr) (x := (1 - e0Z j) * (K * 2 + G + 1 + fZ S k))
    (app_mul' _ _) (hb _ (by omega)) ?_
  flat
  refine ph_bindN .add (v 2) (c 2) (by wsr) (by wsr) (x := K + 2) (app_add' _ 2) (hb _ (by omega)) ?_
  flat
  refine ph_bindN .mul (v 25) (v 30) (by wsr) (by wsr) (x := e0Z j * (K + 2)) (app_mul' _ _)
    (hb _ (by omega)) ?_
  flat
  refine ph_bindN .add (v 4) (v 20) (by wsr) (by wsr) (x := KW + offZ J cE j) (app_add' _ _)
    (hb _ (by unfold offZ; omega)) ?_
  flat
  refine ph_bindN .add (v 32) (v 29) (by wsr) (by wsr)
    (x := KW + offZ J cE j + (1 - e0Z j) * (K * 2 + G + 1 + fZ S k)) (app_add' _ _)
    (hb _ (by unfold offZ; omega)) ?_
  flat
  refine ph_bindN .add (v 33) (v 31) (by wsr) (by wsr)
    (x := KW + offZ J cE j + (1 - e0Z j) * (K * 2 + G + 1 + fZ S k) + e0Z j * (K + 2)) (app_add' _ _)
    (hb _ (by unfold offZ; omega)) ?_
  flat
  refine ph_bindN .add (v 9) (v 24) (by wsr) (by wsr) (x := G + 1 + fZ S k) (app_add' _ _)
    (hb _ (by omega)) ?_
  flat
  refine ph_bindN .mul (v 26) (v 35) (by wsr) (by wsr) (x := (1 - e0Z j) * (G + 1 + fZ S k))
    (app_mul' _ _) (hb _ (by omega)) ?_
  flat
  refine ph_bindN .mul (v 25) (c 2) (by wsr) (by wsr) (x := e0Z j * 2) (app_mul' _ 2)
    (hb _ (by omega)) ?_
  flat
  refine ph_bindN .add (v 36) (v 37) (by wsr) (by wsr)
    (x := (1 - e0Z j) * (G + 1 + fZ S k) + e0Z j * 2) (app_add' _ _) (hb _ (by omega)) ?_
  flat
  refine ph_bindN .add (v 38) (v 20) (by wsr) (by wsr)
    (x := (1 - e0Z j) * (G + 1 + fZ S k) + e0Z j * 2 + offZ J cE j) (app_add' _ _)
    (hb _ (by unfold offZ; omega)) ?_
  flat
  refine ph_bindN .mul (v 25) (v 2) (by wsr) (by wsr) (x := e0Z j * K) (app_mul' _ _)
    (hb _ (by omega)) ?_
  flat
  refine ph_bindN .add (v 40) (v 3) (by wsr) (by wsr) (x := e0Z j * K + q) (app_add' _ _)
    (hb _ (by omega)) ?_
  flat
  rw [encRow_rowZ]
  have hl : (List.range A).flatMap (fun _ => ([] : List ℤ)) = [] := by simp
  refine ph_eq (ph_loopC (v 7) (by wsr) rfl (C := A) ?hC hS ?hws (fun _ => []) 22 Bb _ (fun a ha => ?hT)) hl rfl
  case hC => exact Int.toNat_natCast A
  case hws => exact cellP_ws
  case hT =>
    refine ph_eq (ph_mono (ph_seq (ph_push (v 42) (by wsr) rfl) (fun m hm => hS m _ _ hm)
      (ph_call (o := []) (W := 20) (B := Bb) (by rfl) (by rfl) ?hargs (by rfl) (by rfl) ?hcode)) ?hW ?hB) rfl rfl
    case hargs => exact allWS_spec (by decide)
    case hW => norm_num
    case hB => simp [Atom.lmax]
    case hcode =>
      exact codeP_ph (Q := Q) (jW := jW) (K := K) (q := q) (h0 := h0) (j := j) (k := k)
        (off := offZ J cE j) (z := 1 - e0Z j) (c2 := G + offZ J cE j)
        (c3 := KW + offZ J cE j + (1 - e0Z j) * (K * 2 + G + 1 + fZ S k) + e0Z j * (K + 2))
        (c4 := (1 - e0Z j) * (G + 1 + fZ S k) + e0Z j * 2 + offZ J cE j) (s4 := e0Z j * K + q)
        (a := a) (Bb := Bb) hpw hz (by omega) (by unfold offZ at *; omega)

end TW5

end LP

end IBC

end LinearQuerySynthesis


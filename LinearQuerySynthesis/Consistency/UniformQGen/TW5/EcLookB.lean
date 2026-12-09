import LinearQuerySynthesis.Consistency.UniformQGen.TW5.EcLook

set_option autoImplicit false

/-!
**`lookB_pt`**: at the levels of a lookup (depth `29`: `2` `K`, `3` `cW`, `4` `cW + K`, `5` `resp`,
`25` the row start, `27` the row length, `28` the address of the targets), `lookB` writes
`lookV K cW (cW + K) resp row tgt` with work `wLook K |row|`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

namespace TW5

open Exec Gen Refined.RS.GenA2 Elem NumL

/-- Every atom of the list is bound below `d` (a decidable check). -/
def allWS (as : List Atom) (d : ℕ) : Bool :=
  as.all fun a => match a with
    | .lit _ => true
    | .var i => decide (i < d)

theorem allWS_spec {as : List Atom} {d : ℕ} (h : allWS as d = true) : ∀ a ∈ as, a.WS d := by
  intro a ha
  have := List.all_eq_true.1 h a ha
  cases a with
  | lit _ => trivial
  | var i => show i < d; simpa using this

theorem getD_mem' {α : Type} {l : List α} {j : ℕ} {d : α} (h : j < l.length) : l.getD j d ∈ l := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  exact List.getElem_mem h

section LB

variable {Q : Mem → Prop} {L : List ℤ}

theorem pt_seqB {P P' : LProg} {o₁ o₂ : List ℤ} {W₁ W₂ B : ℕ} (hS : StableM Q)
    (h₁ : PT P L Q o₁ W₁ B) (h₂ : PT P' L Q o₂ W₂ B) : PT (.seq P P') L Q (o₁ ++ o₂) (W₁ + W₂) B :=
  pt_mono (pt_seq hS h₁ h₂) le_rfl (by simp)

theorem pt_loopC (cA : Atom) (hc : cA.WS L.length) (hcB : cA.lmax = 0) {C : ℕ}
    (hC : (cA.ev L).toNat = C) (hS : StableM Q) {body : LProg} (hws : body.WS (L.length + 1))
    (g : ℕ → List ℤ) (w Bb : ℕ) (hT : ∀ i < C, PT body (L ++ [(i : ℤ)]) Q (g i) w Bb) :
    PT (.loop cA body) L Q ((List.range C).flatMap g) (2 + C * (w + 2)) Bb :=
  pt_mono (pt_loop cA hc hcB hC hS hws g (fun _ => w) Bb hT) (le_of_eq (by simp [Finset.sum_const])) le_rfl

theorem pt_outsD {d : ℕ} (hL : L.length = d) (as : List Atom) (h : allWS as d = true) :
    PT (outs as) L Q (as.map (Atom.ev L)) (2 * as.length) (argsLmax as) :=
  pt_outs as (hL ▸ allWS_spec h)

/-- The work of `lookB`. -/
def wLook (K r : ℕ) : ℕ :=
  (2 + K * (28 + 2)) + ((2 + r * (59 + 2)) + (56 + ((2 + K * (9 + 2)) + (8 + ((2 + K * (9 + 2)) +
    (56 + ((2 + r * (1 + (1 + 59) + 2)) + (2 + K * (1 + (1 + 28) + 2)))))))))

theorem lookB_pt (hL : L.length = 29) {K cW resp st tb : ℕ} {row : List (ℕ × ℕ)} {tgt : List ℕ}
    (h2 : L.getD 2 0 = K) (h3 : L.getD 3 0 = cW) (h4 : L.getD 4 0 = ((cW + K : ℕ) : ℤ))
    (h5 : L.getD 5 0 = resp) (h25 : L.getD 25 0 = st) (h27 : L.getD 27 0 = row.length)
    (h28 : L.getD 28 0 = tb) (htl : tgt.length = K) (hKr : cW + K ≤ resp)
    (hrow : ∀ q ∈ row, cW + K + q.1 < resp) (hS : StableM Q)
    (hQ1 : ∀ m, Q m → HeapAt m tb (encL tgt)) (hQ2 : ∀ m, Q m → HeapAt m st (encRow row)) :
    PT lookB L Q (lookV K cW (cW + K) resp row tgt) (wLook K row.length) 4 := by
  have r1 : ∀ (y : ℤ) {j : ℕ}, j < 29 → (L ++ [y]).getD j 0 = L.getD j 0 := fun y j h => g1 hL h
  have l1 : ∀ y : ℤ, (L ++ [y]).length = 30 := fun y => by simp [hL]
  have r3 : ∀ (y₁ y₂ y₃ : ℤ) {j : ℕ}, j < 29 → (L ++ [y₁] ++ [y₂] ++ [y₃]).getD j 0 = L.getD j 0 :=
    fun y₁ y₂ y₃ j h => by
      rw [g1 (by simp [hL] : (L ++ [y₁] ++ [y₂]).length = 31) (by omega),
        g1 (l1 y₁) (by omega), g1 hL h]
  have l3 : ∀ y₁ y₂ y₃ : ℤ, (L ++ [y₁] ++ [y₂] ++ [y₃]).length = 32 := fun _ _ _ => by simp [hL]
  have rd3 : ∀ y₁ y₂ y₃ : ℤ, (L ++ [y₁] ++ [y₂] ++ [y₃]).getD 31 0 = y₃ := fun _ _ _ =>
    g0 (by simp [hL])
  have hKr' : ∀ k < K, cW + k < resp := fun k hk => by omega
  unfold lookB lookV wLook
  refine pt_seqB hS ?SW (pt_seqB hS ?CV (pt_seqB hS ?XH (pt_seqB hS ?HL
    (pt_seqB hS ?LK (pt_seqB hS ?HL2 (pt_seqB hS ?HX (pt_seqB hS ?RCV ?RSW)))))))
  case SW =>
    exact pt_loopC (v 2) (by show _ < _; omega) rfl (by simp only [Atom.ev, h2, Int.toNat_natCast]) hS
      (by rw [hL]; simp [swB, swT, outs, LProg.WS, Atom.WS]) _ 28 4 fun k hk =>
        swB_pt (l1 _) (by norm_num) (by norm_num) (by rw [r1 _ (by norm_num), h28])
          (by rw [r1 _ (by norm_num), h3]) (g0 hL) (by rw [r1 _ (by norm_num), h5]) (by omega)
          (hKr' k hk) hQ1
  case CV =>
    exact pt_loopC (v 27) (by show _ < _; omega) rfl (by simp only [Atom.ev, h27, Int.toNat_natCast]) hS
      (by rw [hL]; simp [cvB, xT, outs, LProg.WS, Atom.WS]) _ 59 4 fun j hj =>
        cvB_pt (Or.inl ⟨rfl, rfl⟩) (l1 _) (g0 hL) (by rw [r1 _ (by norm_num), h25])
          (by rw [r1 _ (by norm_num), h4]) (by rw [r1 _ (by norm_num), h5]) hj
          (hrow _ (getD_mem' hj)) hQ2
  case XH =>
    exact pt_mono (pt_eq (pt_outsD hL _ (by decide)) (by simp only [xT, xE, List.map_append, List.map_cons, List.map_nil, Atom.ev, h5])) (by simp [xT])
      (by simp [xT, argsLmax, Atom.lmax])
  case HL =>
    exact pt_loopC (v 2) (by show _ < _; omega) rfl (by simp only [Atom.ev, h2, Int.toNat_natCast]) hS
      (by rw [hL]; simp [hlB, outs, LProg.WS, Atom.WS]) _ 9 4 fun k hk =>
        hlB_pt (l1 _) (by rw [r1 _ (by norm_num), h3]) (g0 hL) (by rw [r1 _ (by norm_num), h5]) (hKr' k hk)
  case LK =>
    exact pt_mono (pt_eq (pt_outsD hL _ (by decide)) (by simp only [List.map_cons, List.map_nil, Atom.ev, h5])) (by simp)
      (by simp [argsLmax, Atom.lmax])
  case HL2 =>
    exact pt_loopC (v 2) (by show _ < _; omega) rfl (by simp only [Atom.ev, h2, Int.toNat_natCast]) hS
      (by rw [hL]; simp [hlB, outs, LProg.WS, Atom.WS]) _ 9 4 fun k hk =>
        hlB_pt (l1 _) (by rw [r1 _ (by norm_num), h3]) (g0 hL) (by rw [r1 _ (by norm_num), h5]) (hKr' k hk)
  case HX =>
    exact pt_mono (pt_eq (pt_outsD hL _ (by decide)) (by simp only [xT, xE, List.map_append, List.map_cons, List.map_nil, Atom.ev, h5])) (by simp [xT])
      (by simp [xT, argsLmax, Atom.lmax])
  case RCV =>
    exact pt_loopC (v 27) (by show _ < _; omega) rfl (by simp only [Atom.ev, h27, Int.toNat_natCast]) hS
      (by rw [hL]; simp [revIdx, cvB, xT, outs, LProg.WS, Atom.WS]) _ (1 + (1 + 59)) 4 fun j hj =>
        revIdx_pt (l1 _) (by norm_num) (g0 hL) (by rw [r1 _ (by norm_num), h27]) hj
          (cvB_pt (Or.inr ⟨rfl, rfl⟩) (l3 _ _ _) (rd3 _ _ _) (by rw [r3 _ _ _ (by norm_num), h25])
            (by rw [r3 _ _ _ (by norm_num), h4]) (by rw [r3 _ _ _ (by norm_num), h5]) (by omega)
            (hrow _ (getD_mem' (by omega))) hQ2)
  case RSW =>
    exact pt_loopC (v 2) (by show _ < _; omega) rfl (by simp only [Atom.ev, h2, Int.toNat_natCast]) hS
      (by rw [hL]; simp [revIdx, swB, swT, outs, LProg.WS, Atom.WS]) _ (1 + (1 + 28)) 4 fun j hj =>
        revIdx_pt (l1 _) (by norm_num) (g0 hL) (by rw [r1 _ (by norm_num), h2]) hj
          (swB_pt (l3 _ _ _) (by norm_num) (by norm_num) (by rw [r3 _ _ _ (by norm_num), h28])
            (by rw [r3 _ _ _ (by norm_num), h3]) (rd3 _ _ _) (by rw [r3 _ _ _ (by norm_num), h5])
            (by omega) (hKr' _ (by omega)) hQ1)

end LB

end TW5

end LP

end IBC

end LinearQuerySynthesis


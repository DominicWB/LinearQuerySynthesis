import LinearQuerySynthesis.Consistency.UniformQGen.TW5.EcLookB

set_option autoImplicit false

/-!
* `gateP_pt`, `lookP_pt`: a gate entry and a lookup entry (depth `21`, the pointer at level `10`).
* `recP_gate_pt`, `recP_look_pt`, and the heap effects `recP_gate_he`, `recP_look_he`: one entry
  (depth `13`): it pushes the pointer past the entry, then writes the compiled entry.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

namespace TW5

open Exec Gen Refined.RS.GenA2 Elem NumL

/-! ### Gates as three numbers -/

/-- The kind of a gate (its first number). -/
def gk : EG ℕ → ℕ
  | .H _ => 0
  | .T _ => 1
  | .Tdg _ => 2
  | .CNOT _ _ => 3

/-- The second number of a gate. -/
def gx : EG ℕ → ℕ
  | .H i => i
  | .T i => i
  | .Tdg i => i
  | .CNOT c _ => c

/-- The third number of a gate. -/
def gy : EG ℕ → ℕ
  | .H _ => 0
  | .T _ => 0
  | .Tdg _ => 0
  | .CNOT _ t => t

theorem encG_eq (e : EG ℕ) : encG e = [(gk e : ℤ), (gx e : ℤ), (gy e : ℤ)] := by
  cases e <;> rfl

theorem gk_lt (e : EG ℕ) : gk e < 4 := by cases e <;> simp [gk]

/-! ### The table index as a compressed row -/

theorem encIdx_eq (nT : ℕ) (st : ℕ → ℕ) (rows : ℕ → List (ℕ × ℕ)) :
    encIdx nT st rows = encRow ((List.range nT).map fun c => (st c, (rows c).length)) := by
  unfold encIdx encRow
  rw [List.flatMap_map]

theorem idx_getD {nT c : ℕ} (st : ℕ → ℕ) (rows : ℕ → List (ℕ × ℕ)) (hc : c < nT) :
    ((List.range nT).map fun c => (st c, (rows c).length)).getD c (0, 0) = (st c, (rows c).length) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hc]
  rfl

/-! ### Combinators -/

section Comb

variable {L : List ℤ} {Q : Mem → Prop}

theorem pt_push (a : Atom) (ha : a.WS L.length) : PT (.push a) L Q [] 2 a.lmax := push a ha _

theorem pt_seqP {Q' : Mem → Prop} {P P' : LProg} {o₁ o₂ : List ℤ} {W₁ W₂ B₁ B₂ : ℕ}
    (h₁ : PT P L Q o₁ W₁ B₁) (hpost : ∀ m, Q m → Q' (P.run L m)) (h₂ : PT P' L Q' o₂ W₂ B₂) :
    PT (.seq P P') L Q (o₁ ++ o₂) (W₁ + W₂) (max B₁ B₂) :=
  seq h₁ h₂ (fun xs m _ hp => ⟨hp, hp.1, by rw [hp.1]; exact hpost m hp.2⟩) (fun _ _ _ _ => rfl)

theorem he_eq {P : LProg} {hs hs' : List ℤ} (h : HE P L Q hs) (e : hs = hs') : HE P L Q hs' := e ▸ h

theorem he_iteT (cA : Atom) {p q : LProg} {hs : List ℤ} (h0 : cA.ev L ≠ 0) (h : HE p L Q hs) :
    HE (.ite cA p q) L Q hs := fun m hm => by
  show (if cA.ev L ≠ 0 then p.run L m else q.run L m).heap = _
  rw [ite_eq_left h0]; exact h m hm

theorem he_iteF (cA : Atom) {p q : LProg} {hs : List ℤ} (h0 : cA.ev L = 0) (h : HE q L Q hs) :
    HE (.ite cA p q) L Q hs := fun m hm => by
  show (if cA.ev L ≠ 0 then p.run L m else q.run L m).heap = _
  rw [ite_eq_right (not_not.2 h0)]; exact h m hm

end Comb

theorem two_pow_ge_16 {Z : ℕ} (h : 4 ≤ Z) : 16 ≤ 2 ^ Z :=
  le_trans (by norm_num : 16 ≤ 2 ^ 4) (Nat.pow_le_pow_right (by norm_num) h)

theorem zero_natAbs_lt (Z : ℕ) : (0 : ℤ).natAbs < 2 ^ Z := by simp

theorem one_natAbs_lt {Z : ℕ} (h : 4 ≤ Z) : (1 : ℤ).natAbs < 2 ^ Z := by
  have := two_pow_ge_16 h; simp; omega

/-! ### A gate entry and a lookup entry -/

section Entry

variable {Q : Mem → Prop} {L : List ℤ}

theorem gateP_pt (hL : L.length = 21) {p : ℕ} {e : EG ℕ} (h10 : L.getD 10 0 = p)
    (h13 : L.getD 13 0 = (gk e : ℤ)) (h15 : L.getD 15 0 = (gy e : ℤ))
    (hE : ∀ m, Q m → HeapAt m p (encG e)) :
    PT gateP L Q (encG e ++ [0]) 11 4 := by
  have hl : (encG e).length = 3 := by rw [encG_eq]; rfl
  unfold gateP
  refine pt_mono (W := 1 + (2 + 8)) (B := 4) ?_ (by norm_num) le_rfl
  refine pt_bind .add (v 10) (c 1) (by show _ < _; omega) trivial (x := ((p + 1 : ℕ) : ℤ))
    (by simp only [Op.app, Atom.ev, h10]; push_cast; rfl) ?_ ?hv
  case hv =>
    intro Z m _ _ hM hq _
    exact natLt hM (heapAt_lt (hE m hq) (j := 1) (by omega))
  refine pt_hget (v 21) (by show _ < _; simp [hL]) (x := (gx e : ℤ)) (fun m hm => ?_) (fun m hm => ?_) ?_
  · simp only [Atom.ev, g0 hL, Int.toNat_natCast]
    rw [heapAt_read (hE m hm) (j := 1) (by omega), encG_eq]; rfl
  · simp only [Atom.ev, g0 hL, Int.toNat_natCast]
    exact heapAt_lt (hE m hm) (j := 1) (by omega)
  have l22 : (L ++ [((p + 1 : ℕ) : ℤ)] ++ [(gx e : ℤ)]).length = 23 := by simp [hL]
  refine pt_mono (pt_eq (pt_outsD l22 _ (by decide)) ?_) (by simp) (by simp [argsLmax, Atom.lmax])
  simp only [List.map_cons, List.map_nil, Atom.ev, getD_snoc, hL, List.length_append,
    List.length_singleton]
  simp only [reduceIte, h13, h15, encG_eq]
  rfl

theorem lookP_pt (hL : L.length = 21) {K cW resp aI p nT tc : ℕ} {st : ℕ → ℕ}
    {rows : ℕ → List (ℕ × ℕ)} {tgt : List ℕ}
    (h2 : L.getD 2 0 = K) (h3 : L.getD 3 0 = cW) (h4 : L.getD 4 0 = ((cW + K : ℕ) : ℤ))
    (h5 : L.getD 5 0 = resp) (h6 : L.getD 6 0 = aI) (h10 : L.getD 10 0 = p)
    (hE : ∀ m, Q m → HeapAt m p ([4, (tc : ℤ), (tgt.length : ℤ)] ++ encL tgt))
    (htl : tgt.length = K) (hc : tc < nT) (hKr : cW + K ≤ resp)
    (hrow : ∀ q ∈ rows tc, cW + K + q.1 < resp) (hS : StableM Q)
    (hI : ∀ m, Q m → HeapAt m aI (encIdx nT st rows))
    (hR : ∀ m, Q m → HeapAt m (st tc) (encRow (rows tc))) :
    PT lookP L Q (lookV K cW (cW + K) resp (rows tc) tgt) (11 + wLook K (rows tc).length) 4 := by
  have hl : ([4, (tc : ℤ), (tgt.length : ℤ)] ++ encL tgt).length = 3 + tgt.length := by
    simp [encL]; omega
  have RI := fun m (hm : Q m) => heapAt_row (by rw [← encIdx_eq]; exact hI m hm) (by simpa using hc)
  simp only [idx_getD st rows hc] at RI
  unfold lookP
  refine pt_mono (W := 1 + (2 + (1 + (1 + (2 + (1 + (2 + (1 + wLook K (rows tc).length)))))))) (B := 4) ?_
    (by omega) le_rfl
  refine pt_bind .add (v 10) (c 1) (by show _ < _; omega) trivial (x := ((p + 1 : ℕ) : ℤ))
    (by simp only [Op.app, Atom.ev, h10]; push_cast; rfl) ?_ ?hv1
  case hv1 =>
    intro Z m _ _ hM hq _
    exact natLt hM (heapAt_lt (hE m hq) (j := 1) (by omega))
  refine pt_hget (v 21) (by show _ < _; simp [hL]) (x := (tc : ℤ)) (fun m hm => ?_) (fun m hm => ?_) ?_
  · simp only [Atom.ev, g0 hL, Int.toNat_natCast]
    rw [heapAt_read (hE m hm) (j := 1) (by omega)]; rfl
  · simp only [Atom.ev, g0 hL, Int.toNat_natCast]
    exact heapAt_lt (hE m hm) (j := 1) (by omega)
  refine pt_bind .mul (v 22) (c 2) (by show _ < _; simp [hL]) trivial (x := ((2 * tc : ℕ) : ℤ))
    (by simp only [Op.app, Atom.ev, getD_snoc, hL, List.length_append, List.length_singleton]
        simp only [reduceIte]; push_cast; ring) ?_ ?hv3
  case hv3 =>
    intro Z m _ _ hM hq _
    exact natLt hM (by have := (RI m hq).2.2; omega)
  refine pt_bind .add (v 6) (v 23) (by show _ < _; simp [hL]) (by show _ < _; simp [hL])
    (x := ((aI + 2 * tc : ℕ) : ℤ))
    (by simp only [Op.app, Atom.ev, getD_snoc, hL, List.length_append, List.length_singleton]
        simp only [reduceIte, h6]; push_cast; ring) ?_ ?hv4
  case hv4 =>
    intro Z m _ _ hM hq _
    exact natLt hM (by have := (RI m hq).2.2; omega)
  refine pt_hget (v 24) (by show _ < _; simp [hL]) (x := (st tc : ℤ)) (fun m hm => ?_) (fun m hm => ?_) ?_
  · simp only [Atom.ev, getD_snoc, hL, List.length_append, List.length_singleton]
    simp only [reduceIte, Int.toNat_natCast]
    exact (RI m hm).1
  · simp only [Atom.ev, getD_snoc, hL, List.length_append, List.length_singleton]
    simp only [reduceIte, Int.toNat_natCast]
    have := (RI m hm).2.2; omega
  refine pt_bind .add (v 24) (c 1) (by show _ < _; simp [hL]) trivial (x := ((aI + 2 * tc + 1 : ℕ) : ℤ))
    (by simp only [Op.app, Atom.ev, getD_snoc, hL, List.length_append, List.length_singleton]
        simp only [reduceIte]; push_cast; ring) ?_ ?hv6
  case hv6 =>
    intro Z m _ _ hM hq _
    exact natLt hM (RI m hq).2.2
  refine pt_hget (v 26) (by show _ < _; simp [hL]) (x := ((rows tc).length : ℤ)) (fun m hm => ?_)
    (fun m hm => ?_) ?_
  · simp only [Atom.ev, getD_snoc, hL, List.length_append, List.length_singleton]
    simp only [reduceIte, Int.toNat_natCast]
    exact (RI m hm).2.1
  · simp only [Atom.ev, getD_snoc, hL, List.length_append, List.length_singleton]
    simp only [reduceIte, Int.toNat_natCast]
    exact (RI m hm).2.2
  refine pt_bind .add (v 10) (c 3) (by show _ < _; simp [hL]) trivial (x := ((p + 3 : ℕ) : ℤ))
    (by simp only [Op.app, Atom.ev, getD_snoc, hL, List.length_append, List.length_singleton]
        simp only [h10]; push_cast; rfl) ?_ ?hv8
  case hv8 =>
    intro Z m _ _ hM hq _
    exact natLe hM (by have := (hE m hq).1; omega)
  refine lookB_pt (tb := p + 3) (by simp [hL]) ?_ ?_ ?_ ?_ ?_ ?_ ?_ htl hKr hrow hS
    (fun m hm => by simpa using heapAt_drop (l₁ := [4, (tc : ℤ), (tgt.length : ℤ)]) (hE m hm)) hR
  all_goals
    simp only [getD_snoc, hL, List.length_append, List.length_singleton]
    simp only [Nat.reduceAdd, Nat.reduceEqDiff, reduceIte, h2, h3, h4, h5]

/-- The reads of the levels below `13` at a deeper level. -/
theorem envR {L R : List ℤ} (hL : L.length = 13) {j : ℕ} (hj : j < 13) : (L ++ R).getD j 0 = L.getD j 0 :=
  getD_append_lt (by omega)

theorem natAbs_gk_sub (e : EG ℕ) {Z : ℕ} (h : 4 ≤ Z) : ((gk e : ℤ) - 4).natAbs < 2 ^ Z := by
  have := two_pow_ge_16 h
  cases e <;> simp [gk] <;> omega

theorem recP_gate_pt (hL : L.length = 13) {p : ℕ} {e : EG ℕ} (h10 : L.getD 10 0 = p)
    (hE : ∀ m, Q m → HeapAt m p (encG e)) (hS : StableM Q) :
    PT recP L Q (encG e ++ [0]) 24 4 := by
  have hl : (encG e).length = 3 := by rw [encG_eq]; rfl
  have rd : ∀ m, Q m → ∀ j < 3, m.heap.getD (p + j) 0 = (encG e).getD j 0 := fun m hm j hj =>
    heapAt_read (hE m hm) (by omega)
  have hk := gk_lt e
  unfold recP
  refine pt_mono (W := 2 + (1 + (2 + (1 + (1 + (1 + (1 + (2 + (1 + (1 + 11)))))))))) (B := 4) ?_
    (by norm_num) le_rfl
  refine pt_hget (v 10) (by show _ < _; omega) (x := (gk e : ℤ)) (fun m hm => ?_) (fun m hm => ?_) ?_
  · simp only [Atom.ev, h10, Int.toNat_natCast]
    have := rd m hm 0 (by norm_num); rw [Nat.add_zero, encG_eq] at this; exact this
  · simp only [Atom.ev, h10, Int.toNat_natCast]
    have := heapAt_lt (hE m hm) (j := 0) (by omega); omega
  refine pt_bind .add (v 10) (c 2) (by show _ < _; simp [hL]) trivial (x := ((p + 2 : ℕ) : ℤ))
    (by simp only [Op.app, Atom.ev, envR hL (by norm_num : 10 < 13), h10]; push_cast; rfl) ?_ ?hv14
  case hv14 =>
    intro Z m _ _ hM hq _
    exact natLt hM (heapAt_lt (hE m hq) (j := 2) (by omega))
  refine pt_hget (v 14) (by show _ < _; simp [hL]) (x := (gy e : ℤ)) (fun m hm => ?_) (fun m hm => ?_) ?_
  · simp only [Atom.ev, getD_snoc, hL, List.length_append, List.length_singleton]
    simp only [Nat.reduceEqDiff, reduceIte, Int.toNat_natCast]
    have := rd m hm 2 (by norm_num); rw [encG_eq] at this; exact this
  · simp only [Atom.ev, getD_snoc, hL, List.length_append, List.length_singleton]
    simp only [Nat.reduceEqDiff, reduceIte, Int.toNat_natCast]
    exact heapAt_lt (hE m hm) (j := 2) (by omega)
  refine pt_bind .eq (v 13) (c 4) (by show _ < _; simp [hL]) trivial (x := 0)
    (by simp only [Op.app, Atom.ev, getD_snoc, hL, List.length_append, List.length_singleton]
        simp only [Nat.reduceAdd, Nat.reduceEqDiff, reduceIte]
        rw [ite_eq_right_iff]; omega) ?_ (fun Z _ _ _ _ _ _ => zero_natAbs_lt Z)
  refine pt_bind .mul (v 16) (v 15) (by show _ < _; simp [hL]) (by show _ < _; simp [hL]) (x := 0)
    (by simp only [Op.app, Atom.ev, getD_snoc, hL, List.length_append, List.length_singleton]
        simp only [Nat.reduceAdd, Nat.reduceEqDiff, reduceIte, zero_mul]) ?_
    (fun Z _ _ _ _ _ _ => zero_natAbs_lt Z)
  refine pt_bind .add (v 10) (c 3) (by show _ < _; simp [hL]) trivial (x := ((p + 3 : ℕ) : ℤ))
    (by simp only [Op.app, Atom.ev, getD_snoc, hL, List.length_append, List.length_singleton]
        simp only [Nat.reduceAdd, Nat.reduceEqDiff, reduceIte, h10]; push_cast; rfl) ?_ ?hv18
  case hv18 =>
    intro Z m _ _ hM hq _
    exact natLe hM (by have := (hE m hq).1; omega)
  refine pt_bind .add (v 18) (v 17) (by show _ < _; simp [hL]) (by show _ < _; simp [hL])
    (x := ((p + 3 : ℕ) : ℤ))
    (by simp only [Op.app, Atom.ev, getD_snoc, hL, List.length_append, List.length_singleton]
        simp only [Nat.reduceAdd, Nat.reduceEqDiff, reduceIte, add_zero]) ?_ ?hv19
  case hv19 =>
    intro Z m _ _ hM hq _
    exact natLe hM (by have := (hE m hq).1; omega)
  refine pt_mono (pt_eq (pt_seq (B₂ := 4) hS (pt_push (v 19) (by show _ < _; simp [hL])) ?_) (List.nil_append _))
    le_rfl (by simp [Atom.lmax])
  refine pt_bind .sub (v 13) (c 4) (by show _ < _; simp [hL]) trivial (x := (gk e : ℤ) - 4)
    (by simp only [Op.app, Atom.ev, getD_snoc, hL, List.length_append, List.length_singleton]
        simp only [Nat.reduceAdd, Nat.reduceEqDiff, reduceIte]) ?_
    (fun _ _ hB _ _ _ _ => natAbs_gk_sub e hB)
  refine pt_iteT (v 20) (by show _ < _; simp [hL])
    (by simp only [Atom.ev, getD_snoc, hL, List.length_append, List.length_singleton]
        simp only [Nat.reduceAdd, Nat.reduceEqDiff, reduceIte]; omega) ?_
    (by simp [lookP, lookB, swB, cvB, hlB, revIdx, outs, swT, xT, LProg.WS, Atom.WS, hL])
  refine gateP_pt (by simp [hL]) ?_ ?_ ?_ hE
  all_goals
    simp only [getD_snoc, hL, List.length_append, List.length_singleton]
    simp only [Nat.reduceAdd, Nat.reduceEqDiff, reduceIte, h10]

theorem recP_gate_he (hL : L.length = 13) {p : ℕ} {e : EG ℕ} (h10 : L.getD 10 0 = p)
    (hE : ∀ m, Q m → HeapAt m p (encG e)) (hS : StableM Q) :
    HE recP L Q [((p + 3 : ℕ) : ℤ)] := by
  have hl : (encG e).length = 3 := by rw [encG_eq]; rfl
  have rd : ∀ m, Q m → ∀ j < 3, m.heap.getD (p + j) 0 = (encG e).getD j 0 := fun m hm j hj =>
    heapAt_read (hE m hm) (by omega)
  have hk := gk_lt e
  unfold recP
  refine he_hget (v 10) (x := (gk e : ℤ)) (fun m hm => ?_) ?_
  · simp only [Atom.ev, h10, Int.toNat_natCast]
    have := rd m hm 0 (by norm_num); rw [Nat.add_zero, encG_eq] at this; exact this
  refine he_bind .add (v 10) (c 2) (x := ((p + 2 : ℕ) : ℤ))
    (by simp only [Op.app, Atom.ev, envR hL (by norm_num : 10 < 13), h10]; push_cast; rfl) ?_
  refine he_hget (v 14) (x := (gy e : ℤ)) (fun m hm => ?_) ?_
  · simp only [Atom.ev, getD_snoc, hL, List.length_append, List.length_singleton]
    simp only [Nat.reduceEqDiff, reduceIte, Int.toNat_natCast]
    have := rd m hm 2 (by norm_num); rw [encG_eq] at this; exact this
  refine he_bind .eq (v 13) (c 4) (x := 0)
    (by simp only [Op.app, Atom.ev, getD_snoc, hL, List.length_append, List.length_singleton]
        simp only [Nat.reduceAdd, Nat.reduceEqDiff, reduceIte]
        rw [ite_eq_right_iff]; omega) ?_
  refine he_bind .mul (v 16) (v 15) (x := 0)
    (by simp only [Op.app, Atom.ev, getD_snoc, hL, List.length_append, List.length_singleton]
        simp only [Nat.reduceAdd, Nat.reduceEqDiff, reduceIte, zero_mul]) ?_
  refine he_bind .add (v 10) (c 3) (x := ((p + 3 : ℕ) : ℤ))
    (by simp only [Op.app, Atom.ev, getD_snoc, hL, List.length_append, List.length_singleton]
        simp only [Nat.reduceAdd, Nat.reduceEqDiff, reduceIte, h10]; push_cast; rfl) ?_
  refine he_bind .add (v 18) (v 17) (x := ((p + 3 : ℕ) : ℤ))
    (by simp only [Op.app, Atom.ev, getD_snoc, hL, List.length_append, List.length_singleton]
        simp only [Nat.reduceAdd, Nat.reduceEqDiff, reduceIte, add_zero]) ?_
  refine he_eq (he_seq hS (he_push (v 19)) (he_noPush (by decide))) ?_
  simp only [Atom.ev, getD_snoc, hL, List.length_append, List.length_singleton]
  simp only [Nat.reduceAdd, Nat.reduceEqDiff, reduceIte, List.append_nil]

theorem recP_look_pt (hL : L.length = 13) {K cW resp aI p nT tc : ℕ} {st : ℕ → ℕ}
    {rows : ℕ → List (ℕ × ℕ)} {tgt : List ℕ}
    (h2 : L.getD 2 0 = K) (h3 : L.getD 3 0 = cW) (h4 : L.getD 4 0 = ((cW + K : ℕ) : ℤ))
    (h5 : L.getD 5 0 = resp) (h6 : L.getD 6 0 = aI) (h10 : L.getD 10 0 = p)
    (hE : ∀ m, Q m → HeapAt m p ([4, (tc : ℤ), (tgt.length : ℤ)] ++ encL tgt))
    (htl : tgt.length = K) (hc : tc < nT) (hKr : cW + K ≤ resp)
    (hrow : ∀ q ∈ rows tc, cW + K + q.1 < resp) (hS : StableM Q)
    (hI : ∀ m, Q m → HeapAt m aI (encIdx nT st rows))
    (hR : ∀ m, Q m → HeapAt m (st tc) (encRow (rows tc))) :
    PT recP L Q (lookV K cW (cW + K) resp (rows tc) tgt) (24 + wLook K (rows tc).length) 4 := by
  have hl : ([4, (tc : ℤ), (tgt.length : ℤ)] ++ encL tgt).length = 3 + tgt.length := by
    simp [encL]; omega
  have rd : ∀ m, Q m → ∀ j < 3, m.heap.getD (p + j) 0 = ([4, (tc : ℤ), (tgt.length : ℤ)] ++ encL tgt).getD j 0 :=
    fun m hm j hj => heapAt_read (hE m hm) (by omega)
  unfold recP
  refine pt_mono (W := 2 + (1 + (2 + (1 + (1 + (1 + (1 + (2 + (1 + (1 + (11 + wLook K (rows tc).length))))))))))) (B := 4) ?_
    (by omega) le_rfl
  refine pt_hget (v 10) (by show _ < _; omega) (x := 4) (fun m hm => ?_) (fun m hm => ?_) ?_
  · simp only [Atom.ev, h10, Int.toNat_natCast]
    have := rd m hm 0 (by norm_num); rw [Nat.add_zero] at this; exact this
  · simp only [Atom.ev, h10, Int.toNat_natCast]
    have := heapAt_lt (hE m hm) (j := 0) (by omega); omega
  refine pt_bind .add (v 10) (c 2) (by show _ < _; simp [hL]) trivial (x := ((p + 2 : ℕ) : ℤ))
    (by simp only [Op.app, Atom.ev, envR hL (by norm_num : 10 < 13), h10]; push_cast; rfl) ?_ ?hv14
  case hv14 =>
    intro Z m _ _ hM hq _
    exact natLt hM (heapAt_lt (hE m hq) (j := 2) (by omega))
  refine pt_hget (v 14) (by show _ < _; simp [hL]) (x := (tgt.length : ℤ)) (fun m hm => ?_) (fun m hm => ?_) ?_
  · simp only [Atom.ev, getD_snoc, hL, List.length_append, List.length_singleton]
    simp only [Nat.reduceEqDiff, reduceIte, Int.toNat_natCast]
    exact rd m hm 2 (by norm_num)
  · simp only [Atom.ev, getD_snoc, hL, List.length_append, List.length_singleton]
    simp only [Nat.reduceEqDiff, reduceIte, Int.toNat_natCast]
    exact heapAt_lt (hE m hm) (j := 2) (by omega)
  refine pt_bind .eq (v 13) (c 4) (by show _ < _; simp [hL]) trivial (x := 1)
    (by simp only [Op.app, Atom.ev, getD_snoc, hL, List.length_append, List.length_singleton]
        simp only [Nat.reduceAdd, Nat.reduceEqDiff, reduceIte]) ?_ (fun _ _ hB _ _ _ _ => one_natAbs_lt hB)
  refine pt_bind .mul (v 16) (v 15) (by show _ < _; simp [hL]) (by show _ < _; simp [hL])
    (x := (tgt.length : ℤ))
    (by simp only [Op.app, Atom.ev, getD_snoc, hL, List.length_append, List.length_singleton]
        simp only [Nat.reduceAdd, Nat.reduceEqDiff, reduceIte, one_mul]) ?_ ?hv17
  case hv17 =>
    intro Z m _ _ hM hq _
    exact natLe hM (by have := (hE m hq).1; omega)
  refine pt_bind .add (v 10) (c 3) (by show _ < _; simp [hL]) trivial (x := ((p + 3 : ℕ) : ℤ))
    (by simp only [Op.app, Atom.ev, getD_snoc, hL, List.length_append, List.length_singleton]
        simp only [Nat.reduceAdd, Nat.reduceEqDiff, reduceIte, h10]; push_cast; rfl) ?_ ?hv18
  case hv18 =>
    intro Z m _ _ hM hq _
    exact natLe hM (by have := (hE m hq).1; omega)
  refine pt_bind .add (v 18) (v 17) (by show _ < _; simp [hL]) (by show _ < _; simp [hL])
    (x := ((p + 3 + tgt.length : ℕ) : ℤ))
    (by simp only [Op.app, Atom.ev, getD_snoc, hL, List.length_append, List.length_singleton]
        simp only [Nat.reduceAdd, Nat.reduceEqDiff, reduceIte]; push_cast; rfl) ?_ ?hv19
  case hv19 =>
    intro Z m _ _ hM hq _
    exact natLe hM (by have := (hE m hq).1; omega)
  refine pt_mono (pt_eq (pt_seq (B₂ := 4) hS (pt_push (v 19) (by show _ < _; simp [hL])) ?_) (List.nil_append _))
    le_rfl (by simp [Atom.lmax])
  refine pt_bind .sub (v 13) (c 4) (by show _ < _; simp [hL]) trivial (x := 0)
    (by simp only [Op.app, Atom.ev, getD_snoc, hL, List.length_append, List.length_singleton]
        simp only [Nat.reduceAdd, Nat.reduceEqDiff, reduceIte, sub_self]) ?_
    (fun Z _ _ _ _ _ _ => zero_natAbs_lt Z)
  refine pt_iteF (v 20) (by show _ < _; simp [hL])
    (by simp only [Atom.ev, getD_snoc, hL, List.length_append, List.length_singleton]
        simp only [Nat.reduceAdd, Nat.reduceEqDiff, reduceIte]) ?_
    (by simp [gateP, outs, LProg.WS, Atom.WS, hL])
  refine lookP_pt (by simp [hL]) ?_ ?_ ?_ ?_ ?_ ?_ hE htl hc hKr hrow hS hI hR
  all_goals
    simp only [getD_snoc, hL, List.length_append, List.length_singleton]
    simp only [Nat.reduceAdd, Nat.reduceEqDiff, reduceIte, h2, h3, h4, h5, h6, h10]

theorem recP_look_he (hL : L.length = 13) {p tc : ℕ} {tgt : List ℕ} (h10 : L.getD 10 0 = p)
    (hE : ∀ m, Q m → HeapAt m p ([4, (tc : ℤ), (tgt.length : ℤ)] ++ encL tgt)) (hS : StableM Q) :
    HE recP L Q [((p + 3 + tgt.length : ℕ) : ℤ)] := by
  have hl : ([4, (tc : ℤ), (tgt.length : ℤ)] ++ encL tgt).length = 3 + tgt.length := by
    simp [encL]; omega
  have rd : ∀ m, Q m → ∀ j < 3, m.heap.getD (p + j) 0 = ([4, (tc : ℤ), (tgt.length : ℤ)] ++ encL tgt).getD j 0 :=
    fun m hm j hj => heapAt_read (hE m hm) (by omega)
  unfold recP
  refine he_hget (v 10) (x := 4) (fun m hm => ?_) ?_
  · simp only [Atom.ev, h10, Int.toNat_natCast]
    have := rd m hm 0 (by norm_num); rw [Nat.add_zero] at this; exact this
  refine he_bind .add (v 10) (c 2) (x := ((p + 2 : ℕ) : ℤ))
    (by simp only [Op.app, Atom.ev, envR hL (by norm_num : 10 < 13), h10]; push_cast; rfl) ?_
  refine he_hget (v 14) (x := (tgt.length : ℤ)) (fun m hm => ?_) ?_
  · simp only [Atom.ev, getD_snoc, hL, List.length_append, List.length_singleton]
    simp only [Nat.reduceEqDiff, reduceIte, Int.toNat_natCast]
    exact rd m hm 2 (by norm_num)
  refine he_bind .eq (v 13) (c 4) (x := 1)
    (by simp only [Op.app, Atom.ev, getD_snoc, hL, List.length_append, List.length_singleton]
        simp only [Nat.reduceAdd, Nat.reduceEqDiff, reduceIte]) ?_
  refine he_bind .mul (v 16) (v 15) (x := (tgt.length : ℤ))
    (by simp only [Op.app, Atom.ev, getD_snoc, hL, List.length_append, List.length_singleton]
        simp only [Nat.reduceAdd, Nat.reduceEqDiff, reduceIte, one_mul]) ?_
  refine he_bind .add (v 10) (c 3) (x := ((p + 3 : ℕ) : ℤ))
    (by simp only [Op.app, Atom.ev, getD_snoc, hL, List.length_append, List.length_singleton]
        simp only [Nat.reduceAdd, Nat.reduceEqDiff, reduceIte, h10]; push_cast; rfl) ?_
  refine he_bind .add (v 18) (v 17) (x := ((p + 3 + tgt.length : ℕ) : ℤ))
    (by simp only [Op.app, Atom.ev, getD_snoc, hL, List.length_append, List.length_singleton]
        simp only [Nat.reduceAdd, Nat.reduceEqDiff, reduceIte]; push_cast; rfl) ?_
  refine he_eq (he_seq hS (he_push (v 19)) (he_noPush (by decide))) ?_
  simp only [Atom.ev, getD_snoc, hL, List.length_append, List.length_singleton]
  simp only [Nat.reduceAdd, Nat.reduceEqDiff, reduceIte, List.append_nil]

end Entry

end TW5

end LP

end IBC

end LinearQuerySynthesis


import LinearQuerySynthesis.Consistency.UniformQGen.TwinLX.P_TW4Perm

set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

/-!
The binary exchange `swp0 D K` is the canonical permutation circuit `lpermCan` (width `K + 2`, two
words, the program `ldecProg K D` both ways) relabelled by `swpR K` (`swp0_eq`), and `swpR K` keeps
enumeration indices (`swpR_idx`), so the table of `ν` serves for `ν ∘ swpR K` (`swp_labels`).
`swpP` computes the sizes, writes the program (`encP`, a fixed template in `D` and `K`) and the output
pairs (`pairP`, two loops), and calls the program of `lpermCan_twin`.
-/

namespace LinearQuerySynthesis

namespace TwinLX

open IBC IBC.LP IBC.LP.TW4L Elem SLC Refined Refined.LX Refined.RS Refined.RS.GenA2
  Refined.RS.GenA2.NatW TwinRC

namespace TW4

/-! ### The binary exchange as the canonical circuit -/

/-- The data wires of the binary exchange. -/
def swpIn (K : ℕ) : Fin (2 * K) ↪ SwpW K :=
  lappEmb ⟨fun i => .inl (.inl i), fun a b h => by simpa using h⟩
    ⟨fun j => .inl (.inr j), fun a b h => by simpa using h⟩ (fun _ _ h => by cases h)

/-- **The relabelling** of the canonical circuit onto the wires of the binary exchange. -/
def swpR (K : ℕ) : LocW (K + 2) K 2 (lbsG K) → SwpW K := Sum.elim (swpIn K) Sum.inr

theorem swpR_inj (K : ℕ) : Function.Injective (swpR K) := by
  refine Function.Injective.sumElim (swpIn K).injective Sum.inr_injective ?_
  intro d b h
  by_cases hd : (d : ℕ) < K
  · rw [swpIn, lappEmb_lo _ _ _ hd] at h; cases h
  · rw [swpIn, lappEmb_hi _ _ _ hd] at h; cases h

/-- **The binary exchange is the canonical circuit relabelled.** -/
theorem swp0_eq (D K : ℕ) : swp0 D K = ECirc.map (swpR K)
    (lpermCan (K + 2) K 2 (lbsG K) (.inr (.inr (.inr ⟨0, lbsG_pos K⟩))) (ldecProg K D)
      (ldecProg K D) (ldecO K) (ldecO K)) := by
  unfold lpermCan swp0 lbinSwapC
  rw [show swpR K = ⇑(⟨swpR K, swpR_inj K⟩ : LocW (K + 2) K 2 (lbsG K) ↪ SwpW K) from rfl,
    RS.GenA2.NatW.lowerPerm_map]
  rfl

/-- **`swpR` keeps enumeration indices.** -/
theorem swpR_idx (K : ℕ) (w : LocW (K + 2) K 2 (lbsG K)) :
    ((Enum.equiv (swpR K w) : Fin (Enum.card (SwpW K))) : ℕ) = lix (K + 2) K 2 (lbsG K) w := by
  rcases w with d | x
  · rw [lix_data]
    by_cases hd : (d : ℕ) < K
    · show ((Enum.equiv (swpIn K d) : Fin (Enum.card (SwpW K))) : ℕ) = d
      rw [swpIn, lappEmb_lo _ _ _ hd]
      rfl
    · show ((Enum.equiv (swpIn K d) : Fin (Enum.card (SwpW K))) : ℕ) = d
      rw [swpIn, lappEmb_hi _ _ _ hd]
      show K + ((d : ℕ) - K) = d
      omega
  · show K + K + ((Enum.equiv x : Fin (Enum.card (LBsA K))) : ℕ) =
      2 * K + ((Enum.equiv x : Fin (Enum.card (LBsA K))) : ℕ)
    omega

/-- **The table of `ν` is the table of `ν ∘ swpR K`.** -/
theorem swp_labels (K : ℕ) (ν : SwpW K → ℕ) :
    (Enum.labels (LocW (K + 2) K 2 (lbsG K))).map (ν ∘ swpR K) = (Enum.labels (SwpW K)).map ν := by
  have hc : Enum.card (LocW (K + 2) K 2 (lbsG K)) = Enum.card (SwpW K) := by
    rw [card_locW]
    show _ = K + K + (2 * K + (2 * (K + 2 - K) + lbsG K))
    omega
  apply List.ext_getElem (by simp [Enum.labels, hc])
  intro i h1 h2
  simp only [Enum.labels, List.getElem_map, List.getElem_finRange, Function.comp_apply]
  congr 1
  apply Enum.equiv.injective
  apply Fin.ext
  rw [swpR_idx]
  simp [lix]

/-- The index of the default wire. -/
theorem swp_dflt (K : ℕ) :
    ((Enum.equiv (.inr (.inr (.inr ⟨0, lbsG_pos K⟩)) : LocW (K + 2) K 2 (lbsG K)) :
      Fin (Enum.card (LocW (K + 2) K 2 (lbsG K)))) : ℕ) = 4 * K + 4 := by
  show lix (K + 2) K 2 (lbsG K) (.inr (.inr (.inr ⟨0, lbsG_pos K⟩))) = 4 * K + 4
  rw [lix_work]
  exact (by omega : 2 * K + (2 * K + (2 * (K + 2 - K) + 0)) = 4 * K + 4)

theorem ldecO_ok (K D : ℕ) (q : Fin (2 * K)) :
    (ldecO K q).1 < 2 + (ldecProg K D).length ∧ (ldecO K q).2 < K + 2 := by
  have := q.2
  unfold ldecO
  split_ifs <;> simp [ldecProg] <;> omega

/-! ### The program and the output pairs -/

/-- `encLEs (ldecProg K D)` as a template over `[D, K]`. -/
def encAt : List Atom :=
  [.lit 1, .lit 0, .lit 0, .lit 0, .lit 1, .var 0, .lit 0, .lit 0, .lit 3, .lit 1, .lit (-1), .lit 0,
    .lit 5, .lit (-1), .var 1, .lit 0, .lit 3, .lit (-4), .lit (-1), .lit 0, .lit 6, .lit (-1),
    .lit 0, .lit 0, .lit 7, .lit 2, .lit 1, .lit 0, .lit 7, .lit 2, .lit 0, .lit 1]

theorem encAt_ev (D K : ℕ) :
    encAt.map (Atom.ev [(D : ℤ), (K : ℤ)]) = encLEs (ldecProg K D) := by
  simp [encAt, Atom.ev, encLEs, ldecProg, encLE, encWE, opd, WExp.size]

theorem length_encLEs_ldec (K D : ℕ) : (encLEs (ldecProg K D)).length = 32 := by
  rw [← encAt_ev]; rfl

theorem encT (D K : ℕ) :
    IsTwin (outsP encAt) 2 (fun xs _ => xs = [(D : ℤ), (K : ℤ)])
      (fun _ _ => encLEs (ldecProg K D)) (fun _ => 64) (fun _ => 7) := by
  refine TW4L.IsTwin.monoP (isTwin_outs (k := 2) (B := fun _ => 7) encAt
      (by simp [encAt, Atom.WS]) (fun _ Z h a ha => TW5.lit_lt_of_le ((?_ : a.lmax ≤ 7).trans h)))
    (fun _ _ _ h => h) (fun xs _ _ h => by subst h; exact encAt_ev D K)
    (fun _ _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
  revert a
  decide

/-- The output pairs `(c, i)`, `i < K`. -/
def pairL (c : ℕ) : LProg := .loop (.var 0) (.seq (.out (.lit c)) (.out (.var 1)))

def pairP : LProg := .seq (pairL 3) (pairL 4)

theorem pairL_twin (c K : ℕ) (hc : c ≤ 4) :
    IsTwin (pairL c) 1 (fun xs _ => xs = [(K : ℤ)])
      (fun _ _ => (List.range K).flatMap fun i : ℕ => [(c : ℤ), (i : ℤ)]) (fun _ => 6 * K + 2)
      (fun _ => 4) := by
  have hb : IsTwin (.seq (.out (.lit c)) (.out (.var 1))) 2
      (fun ys _ => ∃ i, i < K ∧ ys = [(K : ℤ), (i : ℤ)]) (fun ys _ => [(c : ℤ), ys.getD 1 0])
      (fun _ => 2 + 2) (fun _ => max (Atom.lit c).lmax (Atom.var 1).lmax) :=
    TW5.seq (TW5.out (.lit c) (by simp [Atom.WS]) (fun _ _ => True))
      (TW5.out (.var 1) (by simp [Atom.WS]) (fun _ _ => True))
      (fun _ _ _ _ => ⟨trivial, trivial⟩) (fun _ _ _ _ => rfl)
  refine TW5.loop (.var 0) (by simp [Atom.WS]) hb (fun _ _ _ _ => True)
    (fun _ (i : ℕ) => [(c : ℤ), (i : ℤ)]) (fun _ _ _ _ => trivial) ?_ ?_ ?_ ?_ rfl
  · rintro xs m i m' - rfl hi -
    simp only [Atom.ev, List.getD_cons_zero, Int.toNat_natCast] at hi
    exact ⟨⟨i, hi, rfl⟩, by simp, trivial⟩
  · rintro xs m - rfl
    simp only [Atom.ev, List.getD_cons_zero, Int.toNat_natCast]
  · rintro xs m - rfl
    simp only [Atom.ev, List.getD_cons_zero, Int.toNat_natCast, Finset.sum_const,
      Finset.card_range, smul_eq_mul]
    omega
  · intro _ _ _ _ _ _
    simp only [Atom.lmax, Int.natAbs_natCast]
    omega

theorem encPr_ldecO (K : ℕ) : encPr (List.ofFn (ldecO K)) =
    (List.range K).flatMap (fun i : ℕ => [(3 : ℤ), (i : ℤ)]) ++
      (List.range K).flatMap (fun i : ℕ => [(4 : ℤ), (i : ℤ)]) := by
  have h1 : List.ofFn (ldecO K) =
      (List.range (2 * K)).map (fun q => if q < K then (3, q) else (4, q - K)) :=
    List.ext_getElem (by simp) fun i _ _ => by simp [ldecO]
  have hA : (List.range K).map (fun q => if q < K then (3, q) else (4, q - K)) =
      (List.range K).map (fun q => (3, q)) :=
    List.map_congr_left fun q hq => by rw [List.mem_range] at hq; simp [hq]
  have hB : ((List.range K).map (K + ·)).map (fun q => if q < K then (3, q) else (4, q - K)) =
      (List.range K).map (fun q => (4, q)) := by
    rw [List.map_map]; exact List.map_congr_left fun q _ => by simp
  rw [h1, two_mul, List.range_add, List.map_append, hA, hB]
  simp only [TwinRC.encPr, List.flatMap_append, List.flatMap_map]
  rfl

theorem length_pairs (c : ℤ) (K : ℕ) :
    ((List.range K).flatMap fun i : ℕ => [c, (i : ℤ)]).length = 2 * K := by
  induction K with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_cons,
      List.length_nil]
    ring

theorem length_encPr_ldecO (K : ℕ) : (encPr (List.ofFn (ldecO K))).length = 4 * K := by
  rw [encPr_ldecO, List.length_append, length_pairs, length_pairs]
  ring

theorem pairT (K : ℕ) :
    IsTwin pairP 1 (fun xs _ => xs = [(K : ℤ)]) (fun _ _ => encPr (List.ofFn (ldecO K)))
      (fun _ => 12 * K + 4) (fun _ => 4) := by
  refine TW4L.IsTwin.monoP (TW5.seq (pairL_twin 3 K (by norm_num)) (pairL_twin 4 K le_rfl)
      (pre := fun xs _ => xs = [(K : ℤ)])
      (out := fun _ _ => encPr (List.ofFn (ldecO K)))
      (fun _ _ _ h => ⟨h, h⟩) (fun _ _ _ _ => by rw [encPr_ldecO]; push_cast; rfl))
    (fun _ _ _ h => h) (fun _ _ _ _ => rfl) (fun _ _ _ _ => by omega) (fun _ _ _ _ => by simp)

/-! ### The program of `swp0_twin` -/

/-- **The 15 bound values of `swpP`.** -/
def swpS (D K z aν : ℕ) (ν : SwpW K → ℕ) : List Slot :=
  [.val D, .val K, .val z, .adr aν (encL ((Enum.labels (SwpW K)).map ν)),
    .val ((K + 2 : ℕ) : ℤ), .val ((20 * (K + 2) : ℕ) : ℤ), .val ((lbsG K : ℕ) : ℤ),
    .val ((4 * K : ℕ) : ℤ), .val ((4 * K + 4 : ℕ) : ℤ),
    .val (encLEs (ldecProg K D)).length, .any, .tab (encLEs (ldecProg K D)) 0,
    .val (encPr (List.ofFn (ldecO K))).length, .any, .tab (encPr (List.ofFn (ldecO K))) 0]

/-- **The program of `swp0_twin`** over `[D, K, z, aν]`, calling `TP` (the program of
`lpermCan_twin`). -/
def swpP (TP : LProg) : LProg :=
  .bind .add (.var 1) (.lit 2) <| .bind .mul (.var 4) (.lit 20) <| .bind .add (.var 5) (.lit 2) <|
  .bind .mul (.var 1) (.lit 4) <| .bind .add (.var 7) (.lit 4) <|
  matP 9 (shiftP ((outsP encAt).call 2 9 [.var 0, .var 1]) 9 1) <|
  matP 12 (shiftP (pairP.call 1 12 [.var 1]) 12 1) <|
  TP.call 13 15 [.var 4, .var 1, .lit 2, .var 6, .var 8, .var 2, .var 3, .var 11, .var 9, .var 11,
    .var 9, .var 14, .var 14]

theorem fit_nat {Z W : ℕ} {x : ℤ} (v : ℕ) (hx : x = v) (hv : v ≤ W) (hW : 1 + W < 2 ^ Z) :
    x.natAbs < 2 ^ Z := by
  rw [hx]; exact fit_of_le hv hW

/-- **`swp0_twin`**, relative to the target component twins (through `lpermCan_twin`). -/
theorem swp0_twin : ∃ (T : LProg) (C j : ℕ), ∀ (D K : ℕ) (ν : SwpW K → ℕ) (z aν : ℕ),
    IsTwin T 4 (fun ys m => ys = [(D : ℤ), (K : ℤ), (z : ℤ), (aν : ℤ)] ∧
        HeapAt m aν (encL ((Enum.labels (SwpW K)).map ν)))
      (fun _ _ => encCz z (ECirc.map ν (swp0 D K)))
      (fun _ => C * (K + z + 1) ^ j) (fun _ => C) := by
  obtain ⟨TP, CP, jP, hP⟩ := TW4.lpermCan_twin
  refine ⟨swpP TP, CP * 113 ^ jP + 400 + CP, jP + 1, fun D K ν z aν => ?_⟩
  set S := swpS D K z aν ν with hS
  have hav : ∀ (ys : List ℤ) (args : List Atom), argVals ys args = args.map (Atom.ev ys) :=
    fun _ _ => rfl
  have hlE := length_encLEs_ldec K D
  have hlP := length_encPr_ldecO K
  have hG : lbsG K = 2 + 20 * (K + 2) := rfl
  have hBc : 5 ≤ CP + 7 := by omega
  -- 15: the canonical circuit
  have c15 := twin_call_slot (Q := True) (S := S.take 15) (d := 15)
    (args := [.var 4, .var 1, .lit 2, .var 6, .var 8, .var 2, .var 3, .var 11, .var 9, .var 11,
      .var 9, .var 14, .var 14])
    (TW4L.IsTwin.exists (α := ℕ × ℕ) fun t =>
      hP (K + 2) K 2 (lbsG K) (.inr (.inr (.inr ⟨0, lbsG_pos K⟩))) (ldecProg K D) (ldecProg K D)
        (ldecO K) (ldecO K) (ν ∘ swpR K) z aν t.1 t.1 t.2 t.2)
    rfl (by simp [Atom.WS])
    (fun ys m _ _ h => by
      have e1 := slot_val h (j := 1) rfl
      have e2 := slot_val h (j := 2) rfl
      obtain ⟨e3, h3⟩ := slot_adr h (j := 3) rfl
      have e4 := slot_val h (j := 4) rfl
      have e6 := slot_val h (j := 6) rfl
      have e8 := slot_val h (j := 8) rfl
      have e9 := slot_val h (j := 9) rfl
      obtain ⟨a11, e11, h11⟩ := slot_tab h (j := 11) rfl
      obtain ⟨a14, e14, h14⟩ := slot_tab h (j := 14) rfl
      refine ⟨(a11, a14), ?_, ?_, h11, h11, h14, h14, ldecProg_ok K D, ldecProg_ok K D,
        by omega, ldecO_ok K D, ldecO_ok K D⟩
      · simp only [hav, List.map_cons, List.map_nil, Atom.ev, e1, e2, e3, e4, e6, e8, e9, e11, e14,
          Nat.add_zero, swp_dflt, Nat.cast_ofNat]
      · rw [swp_labels]; exact h3)
    (by omega) (by simp [Atom.lmax]) hBc
  -- 12, 9: the output pairs and the program
  have m12 := twin_mat_slotV (k := 12) (Q := True) (S := S.take 12)
    (twin_call_slot (Q := True) (S := S.take 12) (d := 12) (args := [.var 1]) (pairT K) rfl
      (by simp [Atom.WS])
      (fun ys m _ _ h => by
        have e1 := slot_val h (j := 1) rfl
        simp only [hav, List.map_cons, List.map_nil, Atom.ev, e1])
      (by omega) (by simp [Atom.lmax]) (by omega)) c15
  have m9 := twin_mat_slotV (k := 9) (Q := True) (S := S.take 9)
    (twin_call_slot (Q := True) (S := S.take 9) (d := 9) (args := [.var 0, .var 1]) (encT D K) rfl
      (by simp [Atom.WS])
      (fun ys m _ _ h => by
        have e0 := slot_val h (j := 0) rfl
        have e1 := slot_val h (j := 1) rfl
        simp only [hav, List.map_cons, List.map_nil, Atom.ev, e0, e1])
      (by omega) (by simp [Atom.lmax]) (by omega)) m12
  -- 8 .. 4: the sizes
  have b8 := twin_bind_slotW (Q := True) (S := S.take 8) (s := .val ((4 * K + 4 : ℕ) : ℤ))
    .add (a := .var 7) (b := .lit 4) (by simp [Atom.WS]) (by simp [Atom.WS]) m9
    (fun ys m _ _ h => by
      have e7 := slot_val h (j := 7) rfl
      simp only [Slot.ok, Atom.ev, e7, Op.app]; push_cast; ring)
    (fun Z ys m _ _ h _ _ hW1 => by
      have e7 := slot_val h (j := 7) rfl
      exact fit_nat (4 * K + 4) (by simp only [Atom.ev, e7, Op.app]; push_cast; ring)
        (by omega) hW1)
  have b7 := twin_bind_slotW (Q := True) (S := S.take 7) (s := .val ((4 * K : ℕ) : ℤ))
    .mul (a := .var 1) (b := .lit 4) (by simp [Atom.WS]) (by simp [Atom.WS]) b8
    (fun ys m _ _ h => by
      have e1 := slot_val h (j := 1) rfl
      simp only [Slot.ok, Atom.ev, e1, Op.app]; push_cast; ring)
    (fun Z ys m _ _ h _ _ hW1 => by
      have e1 := slot_val h (j := 1) rfl
      exact fit_nat (4 * K) (by simp only [Atom.ev, e1, Op.app]; push_cast; ring) (by omega) hW1)
  have b6 := twin_bind_slotW (Q := True) (S := S.take 6) (s := .val ((lbsG K : ℕ) : ℤ))
    .add (a := .var 5) (b := .lit 2) (by simp [Atom.WS]) (by simp [Atom.WS]) b7
    (fun ys m _ _ h => by
      have e5 := slot_val h (j := 5) rfl
      simp only [Slot.ok, Atom.ev, e5, Op.app, hG]; push_cast; ring)
    (fun Z ys m _ _ h _ _ hW1 => by
      have e5 := slot_val h (j := 5) rfl
      exact fit_nat (lbsG K) (by simp only [Atom.ev, e5, Op.app, hG]; push_cast; ring) (by omega)
        hW1)
  have b5 := twin_bind_slotW (Q := True) (S := S.take 5) (s := .val ((20 * (K + 2) : ℕ) : ℤ))
    .mul (a := .var 4) (b := .lit 20) (by simp [Atom.WS]) (by simp [Atom.WS]) b6
    (fun ys m _ _ h => by
      have e4 := slot_val h (j := 4) rfl
      simp only [Slot.ok, Atom.ev, e4, Op.app]; push_cast; ring)
    (fun Z ys m _ _ h _ _ hW1 => by
      have e4 := slot_val h (j := 4) rfl
      exact fit_nat (20 * (K + 2)) (by simp only [Atom.ev, e4, Op.app]; push_cast; ring) (by omega)
        hW1)
  have b4 := twin_bind_slotW (Q := True) (S := S.take 4) (s := .val ((K + 2 : ℕ) : ℤ))
    .add (a := .var 1) (b := .lit 2) (by simp [Atom.WS]) (by simp [Atom.WS]) b5
    (fun ys m _ _ h => by
      have e1 := slot_val h (j := 1) rfl
      simp only [Slot.ok, Atom.ev, e1, Op.app]; push_cast; ring)
    (fun Z ys m _ _ h _ _ hW1 => by
      have e1 := slot_val h (j := 1) rfl
      exact fit_nat (K + 2) (by simp only [Atom.ev, e1, Op.app]; push_cast; ring) (by omega) hW1)
  refine TW4L.IsTwin.monoP b4 (fun ys m _ hp => ⟨trivial, ?_⟩) (fun _ _ _ _ => ?_)
    (fun _ _ _ _ => ?_) (fun _ _ _ _ => by omega)
  · obtain ⟨hys, hν⟩ := hp
    subst hys
    exact ⟨rfl, rfl, rfl, ⟨rfl, hν⟩, trivial⟩
  · show encCz z (ECirc.map (ν ∘ swpR K) _) = _
    rw [swp0_eq, ecirc_map_map]
  · clear c15 m12 m9 b8 b7 b6 b5 b4 hav
    have hF1 : CP * (2 * (K + 2 + K) + (K + 2) + lbsG K + (encLEs (ldecProg K D)).length +
        (encLEs (ldecProg K D)).length + z + 1) ^ jP ≤ CP * 113 ^ jP * (K + z + 1) ^ (jP + 1) := by
      rw [hlE]
      calc _ ≤ CP * (113 * (K + z + 1)) ^ jP := by
            gcongr
            rw [hG]; omega
        _ = CP * 113 ^ jP * (K + z + 1) ^ jP := by rw [mul_pow]; ring
        _ ≤ CP * 113 ^ jP * (K + z + 1) ^ (jP + 1) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
    have hM : K + z + 1 ≤ (K + z + 1) ^ (jP + 1) := Nat.le_self_pow (by omega) _
    rw [Nat.add_mul, Nat.add_mul]
    omega

end TW4

end TwinLX

end LinearQuerySynthesis

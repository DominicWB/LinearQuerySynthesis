import LinearQuerySynthesis.Consistency.UniformQGen.TW17.Blk

set_option autoImplicit false

/-!
* **`mats_twin`**: at `m + 1 ≤ E`, the eight copies and the adder write `encC (lower (permN E O w m))`.
* **`blk_twin`**: `blkP` over `[E, O, w, m]` writes `encC (blkN E O w m)` with work at most
  `20000 (m + 1)`.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

namespace TW17

open IBC IBC.LP IBC.LP.TW17 IBC.LP.TW17S Elem SLC TwinRC

section Mats

variable (E O w m Bc : ℕ)

theorem len_vIn : (vIn E O m).length = m + 1 := by simp [vIn, encL]
theorem len_vOut : (vOut E O m).length = m + 1 := by simp [vOut, encL]
theorem len_vPF : (vPF E O w m).length = 8 * m + 9 := length_tbl _ _
theorem len_vGF : (vGF m).length = 3 * (6 * m + 7) := by rw [vGF, length_encGtL, GradG.length_fwdG]
theorem len_vOF : (vOF m).length = m + 1 := by simp [vOF, encL]
theorem len_vPI : (vPI E O w m).length = 9 * m + 10 := length_tbl _ _
theorem len_vGI : (vGI m).length = 3 * (7 * m + 8) := by rw [vGI, length_encGtL, GradG.length_invG]
theorem len_vOI : (vOI m).length = m + 1 := by simp [vOI, encL]

/-- The work of the copies and the adder. -/
def Wmats (m : ℕ) : ℕ :=
  segsW (7 * m + 8) tIn + 7 * (m + 1) + (segsW (7 * m + 8) tOut + 7 * (m + 1) +
  (segsW (7 * m + 8) tPF + 7 * (8 * m + 9) + (segsW (7 * m + 8) tGF + 7 * (3 * (6 * m + 7)) +
  (segsW (7 * m + 8) tOF + 7 * (m + 1) + (segsW (7 * m + 8) tPI + 7 * (9 * m + 10) +
  (segsW (7 * m + 8) tGI + 7 * (3 * (7 * m + 8)) + (segsW (7 * m + 8) tOI + 7 * (m + 1) + Wp m + 10) + 10) +
  10) + 10) + 10) + 10) + 10) + 10

theorem cnt_le (ss : List (Atom × List Cell))
    (h : ∀ s ∈ ss, s.1 = .var 3 ∨ s.1 = .var 4 ∨ s.1 = .var 8 ∨ s.1 = .var 10 ∨ s.1 = .lit 1) :
    ∀ s ∈ ss, (s.1.ev (envG E O w m)).toNat ≤ 7 * m + 8 := by
  intro s hs
  rcases h s hs with e | e | e | e | e <;> rw [e]
  · rw [c3]; omega
  · rw [c4]; omega
  · rw [c8]; omega
  · rw [c10]
  · rw [c1]; omega

theorem mats_twin (hE : m + 1 ≤ E) (hB9 : 900 ≤ Bc) (hBc : 64 * (Vb E O w m + 1) ≤ 2 ^ Bc) :
    IsTwin matsP 23 (fun ys mem => True ∧ SlotsOK (S0 E O w m) ys mem)
      (fun _ _ => encC (RCirc.lower (permN E O w m))) (fun _ => Wmats m) (fun _ => Bc) := by
  have h16 : 16 ≤ Bc := by omega
  have p0 : Pref (envG E O w m) (S0 E O w m) := pref_vals _
  have p1 : Pref (envG E O w m) (S1 E O w m) := pref_snoc p0 _
  have p2 : Pref (envG E O w m) (S2 E O w m) := pref_snoc p1 _
  have p3 : Pref (envG E O w m) (S3 E O w m) := pref_snoc p2 _
  have p4 : Pref (envG E O w m) (S4 E O w m) := pref_snoc p3 _
  have p5 : Pref (envG E O w m) (S5 E O w m) := pref_snoc p4 _
  have p6 : Pref (envG E O w m) (S6 E O w m) := pref_snoc p5 _
  have p7 : Pref (envG E O w m) (S7 E O w m) := pref_snoc p6 _
  have hP := perm_call_twin E O w m Bc hB9
  have h8 := twin_mat_slot (tab_twin E O w m Bc tOI (by simp [SegsOK, tOI, Cell.OK, Atom.WS])
    (cnt_le E O w m _ (by simp [tOI])) _ (tOI_val E O w m) hBc h16 44 (by omega) _ p7) hP
  have h7 := twin_mat_slot (tab_twin E O w m Bc tGI (by simp [SegsOK, tGI, addC, Cell.OK, Atom.WS])
    (cnt_le E O w m _ (by simp [tGI])) _ (tGI_val E O w m) hBc h16 41 (by omega) _ p6) h8
  have h6 := twin_mat_slot (tab_twin E O w m Bc tPI (by simp [SegsOK, tPI, Cell.OK, Atom.WS])
    (cnt_le E O w m _ (by simp [tPI])) _ (tPI_val E O w m hE) hBc h16 38 (by omega) _ p5) h7
  have h5 := twin_mat_slot (tab_twin E O w m Bc tOF (by simp [SegsOK, tOF, Cell.OK, Atom.WS])
    (cnt_le E O w m _ (by simp [tOF])) _ (tOF_val E O w m) hBc h16 35 (by omega) _ p4) h6
  have h4 := twin_mat_slot (tab_twin E O w m Bc tGF (by simp [SegsOK, tGF, addC, Cell.OK, Atom.WS])
    (cnt_le E O w m _ (by simp [tGF])) _ (tGF_val E O w m) hBc h16 32 (by omega) _ p3) h5
  have h3 := twin_mat_slot (tab_twin E O w m Bc tPF (by simp [SegsOK, tPF, Cell.OK, Atom.WS])
    (cnt_le E O w m _ (by simp [tPF])) _ (tPF_val E O w m hE) hBc h16 29 (by omega) _ p2) h4
  have h2 := twin_mat_slot (tab_twin E O w m Bc tOut (by simp [SegsOK, tOut, Cell.OK, Atom.WS])
    (cnt_le E O w m _ (by simp [tOut])) _ (tOut_val E O w m) hBc h16 26 (by omega) _ p1) h3
  have h1 := twin_mat_slot (tab_twin E O w m Bc tIn (by simp [SegsOK, tIn, Cell.OK, Atom.WS])
    (cnt_le E O w m _ (by simp [tIn])) _ (tIn_val E O w m hE) hBc h16 23 (by omega) _ p0) h2
  refine h1.mono (fun _ _ _ h => h) (fun _ _ _ _ => rfl) (fun _ => ?_) (fun _ => le_rfl)
  simp only [len_vIn, len_vOut, len_vPF, len_vGF, len_vOF, len_vPI, len_vGI, len_vOI, Wmats]
  exact le_rfl

end Mats

/-! ### The step -/

/-- **One Hadamard step** over `[E, O, w, m]`. -/
def blkP : LProg := .seq (bindsP preBs (.ite (.var 5) matsP .skip)) (outsP [.lit 0, .var 2, .lit 0])

set_option exponentiation.threshold 1024 in
theorem matsP_ws : matsP.WS 23 :=
  (mats_twin 1 0 0 0 1000 le_rfl (by norm_num) (by
    unfold Vb
    exact (lt_of_lt_of_le (by norm_num : 64 * (0 + 2 * 1 + 0 + 8 * 0 + 16 + 1) < 2 ^ 11)
      (Nat.pow_le_pow_right (by norm_num) (by norm_num))).le)).ws

theorem bindVals_prefix : ∀ (bs : List (Op × Atom × Atom)) (env : List ℤ), ∃ t, bindVals bs env = env ++ t
  | [], env => ⟨[], by simp [bindVals]⟩
  | (o, a, b) :: bs, env => by
    obtain ⟨t, ht⟩ := bindVals_prefix bs (env ++ [o.app (a.ev env) (b.ev env)])
    exact ⟨[o.app (a.ev env) (b.ev env)] ++ t, by rw [bindVals, ht, List.append_assoc]⟩

theorem bindsFit_of {Z : ℕ} : ∀ (bs : List (Op × Atom × Atom)) (env : List ℤ),
    (∀ x ∈ bindVals bs env, x.natAbs < 2 ^ Z) → BindsFit Z bs env
  | [], _, _ => trivial
  | (o, a, b) :: bs, env, h => by
    refine ⟨h _ ?_, bindsFit_of bs _ h⟩
    obtain ⟨t, ht⟩ := bindVals_prefix bs (env ++ [o.app (a.ev env) (b.ev env)])
    rw [bindVals, ht]
    simp

section Step

variable (E O w m Bc : ℕ)

theorem ite_twin (hB9 : 900 ≤ Bc) (hBc : 64 * (Vb E O w m + 1) ≤ 2 ^ Bc) :
    IsTwin (.ite (.var 5) matsP .skip) 23 (fun ys mem => True ∧ SlotsOK (S0 E O w m) ys mem)
      (fun _ _ => if m + 1 ≤ E then encC (RCirc.lower (permN E O w m)) else []) (fun _ => 1 + Wmats m)
      (fun _ => Bc) := by
  by_cases hE : m + 1 ≤ E
  · refine (ite_pos (q := .skip) (mats_twin E O w m Bc hE hB9 hBc) trivial (by show 5 < 23; omega) ?_).mono
      (fun _ _ _ h => h) (fun _ _ _ _ => by simp only [hE, ↓reduceIte]) (fun _ => le_rfl) (fun _ => le_rfl)
    intro ys mem _ hp
    have h5 := slot_val hp.2 (j := 5) rfl
    simp only [Atom.ev, h5]
    have : (m : ℤ) + 1 ≤ E := by exact_mod_cast hE
    simp [this]
  · refine (ite_neg (isTwin_skip (fun _ => Wmats m)) matsP_ws (by show 5 < 23; omega) ?_).mono
      (fun _ _ _ h => h) (fun _ _ _ _ => by simp only [hE, ↓reduceIte]) (fun _ => le_rfl) (fun _ => le_rfl)
    intro ys mem _ hp
    have h5 := slot_val hp.2 (j := 5) rfl
    simp only [Atom.ev, h5]
    have : ¬ ((m : ℤ) + 1 ≤ E) := by exact_mod_cast hE
    simp [this]

/-- **One Hadamard step of the transform, a twin.** -/
theorem blk_twin (hB9 : 900 ≤ Bc) (hBc : 64 * (Vb E O w m + 1) ≤ 2 ^ Bc) :
    IsTwin blkP 4 (fun xs _ => xs = [(E : ℤ), (O : ℤ), (w : ℤ), (m : ℤ)]) (fun _ _ => encC (blkN E O w m))
      (fun _ => 26 + Wmats m) (fun _ => Bc) := by
  have hb := binds_twin (k := 4) preBs (pre := fun xs _ => xs = [(E : ℤ), (O : ℤ), (w : ℤ), (m : ℤ)])
    (ite_twin E O w m Bc hB9 hBc) (by simp [BindsWS, preBs, Atom.WS])
    (fun xs mem _ hx => by subst hx; rw [bindVals_pre]; exact ⟨trivial, slotsOK_vals _ _⟩)
    (fun Z xs mem _ hx hZ => by
      subst hx
      apply bindsFit_of
      rw [bindVals_pre]
      intro x hx
      have h1 := envG_le E O w m x hx
      have h2 : 2 ^ Bc ≤ 2 ^ Z := Nat.pow_le_pow_right (by norm_num) hZ
      omega)
  have ho := isTwin_outs (k := 4) (pre := fun xs _ => xs = [(E : ℤ), (O : ℤ), (w : ℤ), (m : ℤ)])
    (B := fun _ => Bc) [.lit 0, .var 2, .lit 0] (by simp [Atom.WS])
    (fun _ Z hZ a ha => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl <;> simp [Atom.Lit])
  refine (hb.seq ho fun _ _ _ h => h).mono (fun _ _ _ h => h) ?_ (fun _ => ?_) (fun _ => le_rfl)
  · rintro xs mem _ rfl
    simp only [blkN, encC_append]
    congr 1
    · split_ifs <;> rfl
  · show preBs.length + (1 + Wmats m) + 2 * 3 ≤ 26 + Wmats m
    simp [preBs]
    omega

end Step

end TW17

end GenA2

end RS

end Refined

end LinearQuerySynthesis

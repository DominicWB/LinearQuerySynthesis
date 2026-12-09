import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11aa.GcdT

set_option autoImplicit false

/-!
# The search of the modulus on the machine (`findT_spec`)

`findT` scans the `2^d` candidates `2^d + t` in order and keeps the first one passing the gcd test; its result
is `findIrrG d`, the package's `GF2.findIrr d` (`gres_full`). Per candidate at most
`400 (d + 2)² + 7` instructions, so `O(2^d d²)` in all (`findIrr_window`: the window is `2^d` candidates).
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W11aa

open Exec Gen W1jB W1y Refined GF2 Refined.GenS.FieldC

theorem gres_lt {d i : ℕ} (hi : i ≤ 2 ^ d) : gres d i < 2 ^ (d + 1) := by
  unfold gres
  split
  · rename_i t ht
    have ht' : t < i := by have := List.mem_of_find?_eq_some ht; simpa using this
    rw [pow_succ]; omega
  · rw [pow_succ]; have := Nat.one_le_two_pow (n := d); omega

theorem sBody_spec {Z XA pk P P2 T2 F1 F2 H Bd c K d i : ℕ} (t : St) (hZ : 2 ≤ Z) (hXA : XA < 2 ^ Z)
    (hpk : pk < 2 ^ Z) (hP : P < 2 ^ Z) (hP2 : P2 < 2 ^ Z) (hT2 : T2 < 2 ^ Z) (hF1 : F1 < 2 ^ Z)
    (hF2 : F2 < 2 ^ Z) (hH : H < 2 ^ Z) (hBd : Bd < 2 ^ Z) (hc : c + 66 < 2 ^ Z)
    (w1 : pk < c ∨ c + 66 ≤ pk) (w3 : P2 < c ∨ c + 66 ≤ P2)
    (w4 : T2 < c ∨ c + 66 ≤ T2) (w5 : F1 < c ∨ c + 66 ≤ F1) (w6 : F2 < c ∨ c + 66 ≤ F2)
    (w7 : Bd < c ∨ c + 66 ≤ Bd) (w8 : H < c ∨ c + 66 ≤ H) (hK : 1 ≤ K) (hT : XT XA K t)
    (hpkv : t.reg pk = ((2 ^ K : ℕ) : ℤ)) (hPv : t.reg P = ((2 ^ d : ℕ) : ℤ))
    (hP2v : t.reg P2 = ((2 ^ (d + 1) : ℕ) : ℤ)) (hT2v : t.reg T2 = ((2 ^ (d + 1) * 2 ^ (d + 1) : ℕ) : ℤ))
    (hF1v : t.reg F1 = ((d + 2 : ℕ) : ℤ)) (hF2v : t.reg F2 = ((2 * d + 3 : ℕ) : ℤ)) (hBdv : t.reg Bd = (d : ℤ))
    (hHv : t.reg H = ((d / 2 : ℕ) : ℤ)) (hd : 1 ≤ d) (hdK : 2 * (d + 1) ≤ 4 * K) (hKZ : 4 * K + 1 ≤ Z)
    (hdZ : 2 ^ (d + 1) < 2 ^ Z) (hi : i < 2 ^ d)
    (h0 : t.reg c = (gres d i : ℤ)) (h1 : t.reg (c + 1) = ((if gfound d i = true then 1 else 0 : ℕ) : ℤ))
    (h2 : t.reg (c + 2) = (i : ℤ)) :
    let t' := ((sBody XA pk P P2 T2 F1 F2 H Bd c).run t).val
    t'.reg c = (gres d (i + 1) : ℤ) ∧ t'.reg (c + 1) = ((if gfound d (i + 1) = true then 1 else 0 : ℕ) : ℤ) ∧
      t'.reg (c + 2) = ((i + 1 : ℕ) : ℤ) ∧ Frm c (c + 66) t t' ∧
      ((sBody XA pk P P2 T2 F1 F2 H Bd c).run t).cost ≤ (400 * (d + 2) * (d + 2) + 6) * uC Z := by
  intro t'
  have hdd : 2 ^ d < 2 ^ (d + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have h1Z : 1 < 2 ^ Z := Nat.one_lt_two_pow (by omega)
  have hiZ : i + 1 < 2 ^ Z := by omega
  have hgr := gres_lt (d := d) (i := i) hi.le
  -- the counter, after either branch
  obtain ⟨t2, E2, t2c, t21, t22, F2'⟩ : ∃ t2, Ev t (.ite (.reg (c + 1)) .skip (Prog.seqs [
      .ins (.op .add (.reg (c + 3)) (.reg P) (.reg (c + 2))),
      gcdTestT XA pk (c + 3) P2 T2 F1 F2 H Bd (c + 10),
      .ite (.reg (c + 12)) (.seq (.ins (.mov (.reg c) (.reg (c + 3)))) (.ins (.mov (.reg (c + 1)) (.imm 1))))
        .skip])) t2 ((400 * (d + 2) * (d + 2) + 5) * uC Z) ∧
      t2.reg c = (gres d (i + 1) : ℤ) ∧ t2.reg (c + 1) = ((if gfound d (i + 1) = true then 1 else 0 : ℕ) : ℤ) ∧
      t2.reg (c + 2) = (i : ℤ) ∧ Frm c (c + 66) t t2 := by
    by_cases hf : gfound d i = true
    · refine ⟨t, (evIfT (Z := Z) (P := .skip) (by omega) (by omega) h1 hf (Ev.skip t)).mono
        (le_trans (by omega : uC Z + 0 ≤ 1 * uC Z) (Nat.mul_le_mul_right _ (by omega))),
        ?_, ?_, h2, Frm.refl _ _ _⟩
      · rw [h0, gres_succ_found hf]
      · rw [h1, gfound_succ, hf, Bool.true_or]
    · have hf' : gfound d i = false := by simpa using hf
      have E3 := evAdd (Z := Z) (X := 2 ^ d) (Y := i) (d := c + 3) (s := t) (by omega) (AV.reg hP hPv (by omega))
        (AV.reg (r := c + 2) (by omega) h2 (by omega)) (by omega)
      obtain ⟨t3, ht3⟩ : ∃ t3, t3 = t.setReg (c + 3) ((2 ^ d + i : ℕ) : ℤ) := ⟨_, rfl⟩
      have F3 : Frm c (c + 66) t t3 := by rw [ht3]; exact Frm.set (by omega) (by omega)
      have hs : (2 ^ d + i).size = d + 1 := size_two_pow_add hi
      obtain ⟨q1, q2, q3⟩ := gcdTestT_spec (Z := Z) (XA := XA) (pk := pk) (F := c + 3) (P2 := P2) (T2 := T2)
        (F1 := F1) (F2 := F2) (H := H) (Bd := Bd) (c := c + 10) (K := K) (d := d) (Fv := 2 ^ d + i) t3 hZ hXA
        hpk (by omega) hP2 hT2 hF1 hF2 hH hBd (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) hK (hT.of_arr (by rw [F3.2.1]))
        ⟨by rw [F3.1 pk w1]; exact hpkv, by rw [ht3]; rg, by rw [F3.1 P2 w3]; exact hP2v,
          by rw [F3.1 T2 w4]; exact hT2v, by rw [F3.1 F1 w5]; exact hF1v, by rw [F3.1 F2 w6]; exact hF2v,
          by rw [F3.1 Bd w7]; exact hBdv⟩ (by rw [F3.1 H w8]; exact hHv) hd hs hdK hKZ
      obtain ⟨t4, ht4⟩ : ∃ t4, t4 = ((gcdTestT XA pk (c + 3) P2 T2 F1 F2 H Bd (c + 10)).run t3).val := ⟨_, rfl⟩
      rw [← ht4] at q1 q2
      have F4 : Frm c (c + 66) t t4 := F3.trans (q2.mono (by omega) (by omega))
      have t4r : ∀ j, j < c + 10 → t4.reg j = t3.reg j := fun j hj => q2.1 j (by omega)
      have t4c : t4.reg c = (gres d i : ℤ) := by rw [t4r c (by omega), ht3]; rg; exact h0
      have t41 : t4.reg (c + 1) = ((0 : ℕ) : ℤ) := by rw [t4r (c + 1) (by omega), ht3]; rg; rw [h1, hf']; rfl
      have t42 : t4.reg (c + 2) = (i : ℤ) := by rw [t4r (c + 2) (by omega), ht3]; rg; exact h2
      have t43 : t4.reg (c + 3) = ((2 ^ d + i : ℕ) : ℤ) := by rw [t4r (c + 3) (by omega), ht3]; rg
      have E3' := Ev.congr_st E3 ht3.symm
      have E4' := Ev.mk' ht4.symm q3
      have hcB : (400 * (d + 2) * (d + 2)) * uC Z + 5 * uC Z ≤ (400 * (d + 2) * (d + 2) + 5) * uC Z := by
        rw [Nat.add_mul]
      by_cases hg : gcdTest (2 ^ d + i) = true
      · have Ea := evMov (Z := Z) (X := 2 ^ d + i) (d := c) (s := t4) (by omega)
          (AV.reg (r := c + 3) (by omega) t43 (by omega))
        have Eb := evMov (Z := Z) (X := 1) (d := c + 1) (s := t4.setReg c ((2 ^ d + i : ℕ) : ℤ)) (by omega)
          (AV.imm h1Z)
        refine ⟨_, (evIfF (Z := Z) (by omega) h1 hf (E3'.seq (E4'.seq ((evIfT (Z := Z) (by omega) (by omega) q1 hg
          (Ea.seq Eb)).seq (Ev.skip _))))).mono (by omega), ?_, ?_, ?_, ?_⟩
        · rg; rw [gres_succ_not hf']; simp only [tG, hg, ↓reduceIte]
        · rg; rw [gfound_succ, hf']; simp [tG, hg]
        · rg; exact t42
        · exact (F4.set' (by omega) (by omega)).set' (by omega) (by omega)
      · have hg' : gcdTest (2 ^ d + i) = false := by simpa using hg
        refine ⟨_, (evIfF (Z := Z) (by omega) h1 hf (E3'.seq (E4'.seq ((evIfF (Z := Z) (P := .seq (.ins (.mov (.reg c)
          (.reg (c + 3)))) (.ins (.mov (.reg (c + 1)) (.imm 1)))) (by omega) q1 hg (Ev.skip _)).seq
          (Ev.skip _))))).mono (by omega), ?_, ?_, t42, F4⟩
        · rw [t4c, gres_succ_not hf', gres_not hf']; simp only [tG, hg', Bool.false_eq_true, ↓reduceIte]
        · rw [t41, gfound_succ, hf']; simp [tG, hg']
  have E3 := evAdd (Z := Z) (X := i) (Y := 1) (d := c + 2) (s := t2) (by omega) (AV.reg (r := c + 2) (by omega) t22
    (by omega)) (AV.imm h1Z) hiZ
  have E : Ev t (sBody XA pk P P2 T2 F1 F2 H Bd c) _ _ := E2.seq (E3.seq (Ev.skip _))
  rw [show t' = _ from E.1]
  refine ⟨by rg; exact t2c, by rg; exact t21, by rg, F2'.set' (by omega) (by omega), E.2.trans ?_⟩
  have : (400 * (d + 2) * (d + 2) + 5) * uC Z + (uC Z + 0) = (400 * (d + 2) * (d + 2) + 6) * uC Z := by ring
  omega

theorem cost_findT (d u : ℕ) :
    u + (u + (u + 0)) + (u + 2 ^ d * (u + (400 * (d + 2) * (d + 2) + 6) * u)) ≤
      (2 ^ d * (400 * (d + 2) * (d + 2) + 7) + 4) * u := by
  have e : u + (u + (u + 0)) + (u + 2 ^ d * (u + (400 * (d + 2) * (d + 2) + 6) * u)) =
      (2 ^ d * (400 * (d + 2) * (d + 2) + 7) + 4) * u := by ring
  rw [e]

/-- **The search of the modulus meets its specification**: `c := findIrr d`. -/
theorem findT_spec {Z XA pk P P2 T2 F1 F2 H Bd c K d : ℕ} (s : St) (hZ : 2 ≤ Z) (hXA : XA < 2 ^ Z)
    (hpk : pk < 2 ^ Z) (hP : P < 2 ^ Z) (hP2 : P2 < 2 ^ Z) (hT2 : T2 < 2 ^ Z) (hF1 : F1 < 2 ^ Z)
    (hF2 : F2 < 2 ^ Z) (hH : H < 2 ^ Z) (hBd : Bd < 2 ^ Z) (hc : c + 66 < 2 ^ Z)
    (w0 : P < c ∨ c + 66 ≤ P) (w1 : pk < c ∨ c + 66 ≤ pk) (w3 : P2 < c ∨ c + 66 ≤ P2)
    (w4 : T2 < c ∨ c + 66 ≤ T2) (w5 : F1 < c ∨ c + 66 ≤ F1) (w6 : F2 < c ∨ c + 66 ≤ F2)
    (w7 : Bd < c ∨ c + 66 ≤ Bd) (w8 : H < c ∨ c + 66 ≤ H) (hK : 1 ≤ K) (hT : XT XA K s)
    (hpkv : s.reg pk = ((2 ^ K : ℕ) : ℤ)) (hPv : s.reg P = ((2 ^ d : ℕ) : ℤ))
    (hP2v : s.reg P2 = ((2 ^ (d + 1) : ℕ) : ℤ)) (hT2v : s.reg T2 = ((2 ^ (d + 1) * 2 ^ (d + 1) : ℕ) : ℤ))
    (hF1v : s.reg F1 = ((d + 2 : ℕ) : ℤ)) (hF2v : s.reg F2 = ((2 * d + 3 : ℕ) : ℤ)) (hBdv : s.reg Bd = (d : ℤ))
    (hHv : s.reg H = ((d / 2 : ℕ) : ℤ)) (hd : 1 ≤ d) (hdK : 2 * (d + 1) ≤ 4 * K) (hKZ : 4 * K + 1 ≤ Z)
    (hdZ : 2 ^ (d + 1) < 2 ^ Z) :
    ((findT XA pk P P2 T2 F1 F2 H Bd c).run s).val.reg c = (findIrr d : ℤ) ∧
      Frm c (c + 66) s ((findT XA pk P P2 T2 F1 F2 H Bd c).run s).val ∧
      ((findT XA pk P P2 T2 F1 F2 H Bd c).run s).cost ≤ (2 ^ d * (400 * (d + 2) * (d + 2) + 7) + 4) * uC Z := by
  have hdd : 2 ^ d < 2 ^ (d + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have E1 : Ev s (Prog.block [.mov (.reg c) (.reg P), .mov (.reg (c + 1)) (.imm 0), .mov (.reg (c + 2)) (.imm 0)])
      _ _ :=
    (evMov (Z := Z) (X := 2 ^ d) (by omega) (AV.reg hP hPv (by omega))).blk_cons <|
    (evMov (Z := Z) (X := 0) (by omega) (AV.imm (by positivity))).blk_cons <|
    (evMov (Z := Z) (X := 0) (by omega) (AV.imm (by positivity))).blk_cons <|
    Ev.blk_nil _
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = ((Prog.block [.mov (.reg c) (.reg P), .mov (.reg (c + 1)) (.imm 0),
      .mov (.reg (c + 2)) (.imm 0)]).run s).val := ⟨_, rfl⟩
  have F1' : Frm c (c + 66) s s1 := by rw [hs1, E1.1]; exact ⟨fun r hr => by rg, rfl, rfl⟩
  let I : ℕ → St → Prop := fun m t => Frm c (c + 66) s t ∧ t.reg c = (gres d (2 ^ d - m) : ℤ) ∧
    t.reg (c + 1) = ((if gfound d (2 ^ d - m) = true then 1 else 0 : ℕ) : ℤ) ∧
    t.reg (c + 2) = ((2 ^ d - m : ℕ) : ℤ)
  have hst : ∀ m t, m < 2 ^ d → I (m + 1) t →
      I m ((sBody XA pk P P2 T2 F1 F2 H Bd c).run t).val ∧
        ((sBody XA pk P P2 T2 F1 F2 H Bd c).run t).cost ≤ (400 * (d + 2) * (d + 2) + 6) * uC Z := by
    intro m t hm ⟨hF, h0, h1, h2⟩
    obtain ⟨i, hi⟩ : ∃ i, i = 2 ^ d - (m + 1) := ⟨_, rfl⟩
    rw [← hi] at h0 h1 h2
    obtain ⟨b0, b1, b2, b3, b4⟩ := sBody_spec (Z := Z) (i := i) t hZ hXA hpk hP hP2 hT2 hF1 hF2 hH hBd hc w1 w3
      w4 w5 w6 w7 w8 hK (hT.of_arr (by rw [hF.2.1])) (by rw [hF.1 pk w1]; exact hpkv) (by rw [hF.1 P w0]; exact hPv)
      (by rw [hF.1 P2 w3]; exact hP2v) (by rw [hF.1 T2 w4]; exact hT2v) (by rw [hF.1 F1 w5]; exact hF1v)
      (by rw [hF.1 F2 w6]; exact hF2v) (by rw [hF.1 Bd w7]; exact hBdv) (by rw [hF.1 H w8]; exact hHv) hd hdK hKZ
      hdZ (by omega) h0 h1 h2
    have e : 2 ^ d - m = i + 1 := by omega
    refine ⟨⟨hF.trans b3, by rw [e]; exact b0, by rw [e]; exact b1, by rw [e]; exact b2⟩, b4⟩
  have hI : I (2 ^ d) s1 := by
    refine ⟨F1', ?_, ?_, ?_⟩ <;> rw [Nat.sub_self, hs1, E1.1] <;> rg
    · rfl
    · rfl
  have s1P : s1.reg P = ((2 ^ d : ℕ) : ℤ) := by rw [F1'.1 P w0]; exact hPv
  obtain ⟨⟨hF, h0, -, -⟩, hcost⟩ := rep_spec (Z := Z) I s1 (by omega) hP s1P (by omega) hst hI
  have E : Ev s (findT XA pk P P2 T2 F1 F2 H Bd c) _ _ := Ev.seq (s1 := s1) ⟨hs1.symm, E1.2⟩ (Ev.of hcost)
  rw [E.1]
  refine ⟨by rw [h0, Nat.sub_zero, gres_full], hF, E.2.trans (cost_findT d (uC Z))⟩

end W11aa

end IBC

end LinearQuerySynthesis

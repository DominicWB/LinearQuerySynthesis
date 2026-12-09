import LinearQuerySynthesis.Consistency.UniformQGen.TW5.PmHead
import LinearQuerySynthesis.Consistency.UniformQGen.TW5.PmPoly
import LinearQuerySynthesis.Consistency.UniformQGen.TwinNum.IfaceP
import LinearQuerySynthesis.Consistency.UniformQGen.TwinNum.IfaceP2
import LinearQuerySynthesis.Consistency.UniformQGen.TwinLX.P_TW4Perm

set_option autoImplicit false
set_option synthInstance.maxSize 8192

/-!
# Permutation-stage twin `perm_twin`

`perm_twin` proves the target `perm_twin` statement: one list program over `[n, p, i]`
(`i + 1 ≤ Prm.J n`) writes `encNLU tgP ((permE n p i).map (EOp.num num))` with work at most
`64 * wszT ... + C * (n + p + 1) ^ j` and intermediate bit-width at most `C * (n + p + 1)`.

The program (`headP … (tailP …)`) calls the proved twins of `prmV`, `s (i + 1)`, `dimR i`
(`UniformQGen/TwinNum/IfaceP.lean`), `pTgtT`, `gNT` (`UniformQGen/TwinNum/IfaceP2.lean`), copies each to the heap,
builds the local-wire table, the let-program template, and the output pairs, emits the first lookup,
calls `TwinLX.TW4.lpermCan_twin` on the canonical permutation circuit of the label exchange, and
emits the second lookup.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

open IBC IBC.LP IBC.LP.TW5 Elem Elem.GenQ Bin

theorem J8 : 1 ≤ Prm.J 8 := by
  by_contra h
  have h0 : Prm.J 8 = 0 := by omega
  have := Prm.J_spec 8
  rw [h0] at this
  simp at this

theorem pow_le_pow' {x a b : ℕ} (hx : 1 ≤ x) (h : a ≤ b) : x ^ a ≤ x ^ b := Nat.pow_le_pow_right hx h

theorem add_lt_pow {a b Za Zb : ℕ} (ha : a < 2 ^ Za) (hb : b < 2 ^ Zb) : a + b < 2 ^ (Za + Zb + 1) := by
  have h1 : 1 ≤ 2 ^ Za := Nat.one_le_two_pow
  have h2 : 1 ≤ 2 ^ Zb := Nat.one_le_two_pow
  have : 2 ^ (Za + Zb + 1) = 2 * (2 ^ Za * 2 ^ Zb) := by rw [pow_succ, pow_add]; ring
  rw [this]; nlinarith

theorem mul32_pow (A : ℕ) : 32 * 2 ^ A = 2 ^ (A + 5) := by
  rw [pow_add]; norm_num; ring

theorem bnd_hV {dR sv rest Z₁ M Bv : ℕ} (hdR : dR < 2 ^ Z₁) (hsv : sv < 2 ^ Z₁) (hR : rest < 2 ^ M)
    (hBv : Z₁ + Z₁ + 1 + M + 1 + 5 ≤ Bv) : 32 * (dR + sv + rest) < 2 ^ Bv := by
  have h1 := add_lt_pow (add_lt_pow hdR hsv) hR
  calc 32 * (dR + sv + rest) < 32 * 2 ^ (Z₁ + Z₁ + 1 + M + 1) := Nat.mul_lt_mul_of_pos_left h1 (by norm_num)
    _ = 2 ^ (Z₁ + Z₁ + 1 + M + 1 + 5) := mul32_pow _
    _ ≤ 2 ^ Bv := Nat.pow_le_pow_right two_pos hBv

theorem perm_w_arith {W₀ Ws Wd Wt Wg WL K KE qQ nLP gL c0 cs cd ct cg cl5 X m pC : ℕ}
    (hW0 : W₀ ≤ c0 * X) (hWs : Ws ≤ cs * X) (hWd : Wd ≤ cd * X)
    (hWt : Wt ≤ ct * X) (hWg : Wg ≤ cg * X) (hWL : WL ≤ cl5 * X)
    (hK : K ≤ 195 * m) (hKE : KE ≤ 140000 * m) (hq : qQ ≤ 748 * m) (hKK : K ≤ KE)
    (hnLP : nLP = 2 * K + 4 + (20 * (K + 2) + 2))
    (hgl : 3 * K + (KE - K) + qQ + 1 + nLP = gL)
    (hm1 : 1 ≤ m) (hXm : m ≤ X) (hpC : c0 + cs + cd + ct + cg + cl5 + 10000000 ≤ pC) :
    1 + (W₀ + 7 * 28 + (1 + (2 + (1 + (2 + (1 + (2 + (1 + (2 + (Ws + 7 * 1 + (2 + (Wd + 7 * 1 +
      (2 + (Wt + 7 * KE + (Wg + 7 * gL + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 +
      (1 + (1 + (1 + (1 + (1 + (1 + (1 + (120 + 14 * K + 7 * nLP + 12 * K + 14 * KE + WL)))))))))))))))))))
      + 10) + 10)) + 10)) + 10))))))))) + 10) ≤ pC * X := by
  have hlin : 10000000 * m ≤ 10000000 * X := Nat.mul_le_mul_left _ hXm
  have h1 : (c0 + cs + cd + ct + cg + cl5 + 10000000) * X ≤ pC * X := Nat.mul_le_mul_right _ hpC
  have h2 : (c0 + cs + cd + ct + cg + cl5 + 10000000) * X =
      c0 * X + cs * X + cd * X + ct * X + cg * X + cl5 * X + 10000000 * X := by ring
  simp only [← Nat.add_assoc, Nat.reduceAdd]
  omega

set_option maxHeartbeats 1000000 in
set_option linter.unusedVariables false in
/-- **T-perm, parameterized by the two permutation-numbering twins `gNT` and `pTgtT`.** -/
theorem perm_twin_of (hgN : NPITwin fun n p i _ => gNT n p i) (hpT : NPITwin fun n p i _ => pTgtT n p i) :
    ∃ (T : LProg) (C j : ℕ), ∀ (n p : ℕ) (i : ℕ),
    IsTwin T 3 (fun xs m => xs = [(n : ℤ), (p : ℤ), (i : ℤ)] ∧ (i + 1 ≤ Prm.J n))
      (fun _ _ => encNLU tgP ((permE n p i).map (EOp.num num)))
      (fun _ => 64 * wszT ((permE n p i).map (EOp.num num)) + C * (n + p + 1) ^ j) (fun _ => C * (n + p + 1)) := by
  obtain ⟨T₀, C₀, j₀, h0⟩ := prmV_twin
  obtain ⟨Ts, Cs, js, hs⟩ := s_twin
  obtain ⟨Td, Cd, jd, hd⟩ := dimR_twin
  obtain ⟨Tt, Ct, jt, ht⟩ := hpT
  obtain ⟨Tg, Cg, jg, hg⟩ := hgN
  obtain ⟨TL, CL, jL, hL⟩ := TwinLX.TW4.lpermCan_twin
  let pj := j₀ + js + jd + jt + jg + jL + 1
  let pC := C₀ + Cs + Cd + Ct + Cg + CL * 5000 ^ jL + 2 * (Cs + Cd + js + jd + 181) + 10000000 + CL
  have core : ∀ n p i : ℕ, i + 1 ≤ Prm.J n → PT (headP T₀ Ts Td Tt Tg (tailP TL)) [(n : ℤ), (p : ℤ), (i : ℤ)]
      (fun _ => True) (encNLU tgP ((permE n p i).map (EOp.num num))) (pC * (n + p + 1) ^ pj)
      (pC * (n + p + 1)) := by
    intro n p i hi
    have hX1 : 1 ≤ n + p + 1 := by omega
    have hJ := GateX.J_le n p
    have hK := GateX.K₁_le n p
    have hq := GateX.qQ_le n p
    have hLL := GateX.L_le n p
    have hKE := KE_le n p
    have hKK : Prm.K₁ n p ≤ KE n p := by show _ ≤ Prm.K₁ n p + _; omega
    have hG : LX.lpDecG (ppE n p) = 20 * (Prm.K₁ n p + 2) + 2 := by
      show 2 + 20 * (Prm.K₁ n p + 2) = _; omega
    have hnLP : Enum.card (LX.LPDecA (ppE n p)) = 2 * Prm.K₁ n p + 4 + (20 * (Prm.K₁ n p + 2) + 2) := by
      rw [card_LPDecA, hG]
    have hgl : (3 * Prm.K₁ n p + (KE n p - Prm.K₁ n p) + Prm.qQ n p + 1) + Enum.card (LX.LPDecA (ppE n p)) = (gNT n p i).length := by
      rw [length_gNT, card_PW_eq]
    have hTK : (pTgtT n p i).length = KE n p := by rw [pTgtT_eq, encL, List.length_map, length_tgtL]
    -- the values of the twins of `s` and `dimR`
    let Z₁ := (Cs + Cd + js + jd + 181) * (n + p + 1)
    have hZ181 : 181 * (n + p + 1) ≤ Z₁ := Nat.mul_le_mul_right _ (by omega)
    have hEnv : ∀ x ∈ [(n : ℤ), (p : ℤ), ((i + 1 : ℕ) : ℤ)], x.natAbs < 2 ^ Z₁ := by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> simp only [Int.natAbs_natCast] <;>
        exact lt_of_le_of_lt (by omega) (Nat.lt_two_pow_self (n := Z₁))
    have hEnv' : ∀ x ∈ [(n : ℤ), (p : ℤ), (i : ℤ)], x.natAbs < 2 ^ Z₁ := by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> simp only [Int.natAbs_natCast] <;>
        exact lt_of_le_of_lt (by omega) (Nat.lt_two_pow_self (n := Z₁))
    have hWs : Cs * (n + p + 1) ^ js < 2 ^ Z₁ := lt_of_lt_of_le (poly_lt_pow Cs js _ hX1)
      (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_right _ (by omega)))
    have hWd : Cd * (n + p + 1) ^ jd < 2 ^ Z₁ := lt_of_lt_of_le (poly_lt_pow Cd jd _ hX1)
      (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_right _ (by omega)))
    have hsv : Prm.s n (i + 1) < 2 ^ Z₁ := by
      have := twin_bound (hs n p (i + 1) hi) rfl (Nat.mul_le_mul_right _ (by omega)) hWs hEnv _ (List.mem_singleton_self _)
      simpa using this
    have hdR : dimR (Prm.d₀ n) (Prm.s n) i < 2 ^ Z₁ := by
      have := twin_bound (hd n p i (by omega)) rfl (Nat.mul_le_mul_right _ (by omega)) hWd hEnv' _ (List.mem_singleton_self _)
      simpa using this
    -- the value bound
    let Bv := 2 * Z₁ + 300000 * (n + p + 1) + CL + 40
    have hR : Prm.L n p + Prm.K₁ n p + KE n p + Prm.qQ n p + (gNT n p i).length + i + 2 < 2 ^ (300000 * (n + p + 1)) :=
      lt_of_le_of_lt (by rw [← hgl, hnLP]; omega) Nat.lt_two_pow_self
    have hV : 32 * (dimR (Prm.d₀ n) (Prm.s n) i + Prm.s n (i + 1) + Prm.L n p + Prm.K₁ n p + KE n p + Prm.qQ n p +
        (gNT n p i).length + i + 2) < 2 ^ Bv := by
      have e1 : dimR (Prm.d₀ n) (Prm.s n) i + Prm.s n (i + 1) + Prm.L n p + Prm.K₁ n p + KE n p + Prm.qQ n p +
          (gNT n p i).length + i + 2 = dimR (Prm.d₀ n) (Prm.s n) i + Prm.s n (i + 1) +
          (Prm.L n p + Prm.K₁ n p + KE n p + Prm.qQ n p + (gNT n p i).length + i + 2) := by ring
      rw [e1]
      exact bnd_hV hdR hsv hR (by dsimp [Bv]; omega)
    -- instantiate the canonical permutation twin `TL`
    let WL := CL * (2 * (Prm.K₁ n p + 2 + Prm.K₁ n p) + (Prm.K₁ n p + 2) + LX.lpDecG (ppE n p) +
        (TwinLX.encLEs (LX.ldecProg (Prm.K₁ n p) (DE n p i))).length +
        (TwinLX.encLEs (LX.ldecProg (Prm.K₁ n p) (DE n p i))).length + 0 + 1) ^ jL
    have hTL : ∀ aν aF ao : ℕ, PT TL
        [((Prm.K₁ n p + 2 : ℕ) : ℤ), (Prm.K₁ n p : ℤ), 2, ((20 * (Prm.K₁ n p + 2) + 2 : ℕ) : ℤ),
          ((4 * Prm.K₁ n p + 4 : ℕ) : ℤ), 0, (aν : ℤ), (aF : ℤ), 32, (aF : ℤ), 32, (ao : ℤ), (ao : ℤ)]
        (fun m => HeapAt m aν ((gNT n p i).take (2 * Prm.K₁ n p) ++
            (gNT n p i).drop (Enum.card (PW (Fin (Prm.K₁ n p)) (ppE n p)))) ∧
          HeapAt m aF (tmplV (Prm.K₁ n p) (dimR (Prm.d₀ n) (Prm.s n) i + Prm.s n (i + 1) + Prm.L n p)) ∧
          HeapAt m ao (prsV (Prm.K₁ n p)))
        (TwinLX.encCz 0 (ECirc.map (nuP n p i) (lpcE n p i))) WL CL := by
      intro aν aF ao
      have h1 := hL (Prm.K₁ n p + 2) (Prm.K₁ n p) 2 (LX.lpDecG (ppE n p))
        (.inr (.inr (.inr ⟨0, LX.lpDecG_pos (ppE n p)⟩)))
        (LX.ldecProg (Prm.K₁ n p) (DE n p i)) (LX.ldecProg (Prm.K₁ n p) (DE n p i))
        (LX.ldecO (Prm.K₁ n p)) (LX.ldecO (Prm.K₁ n p)) (nuP n p i) 0 aν aF aF ao ao
      refine weaken h1 (fun xs m _ hp => ?_) (fun _ _ _ _ => rfl) (fun _ _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
      obtain ⟨rfl, hν, hF, hao⟩ := hp
      have hν' : encL ((Enum.labels (TwinLX.LocW (Prm.K₁ n p + 2) (Prm.K₁ n p) 2 (LX.lpDecG (ppE n p)))).map (nuP n p i)) =
          (gNT n p i).take (2 * Prm.K₁ n p) ++ (gNT n p i).drop (Enum.card (PW (Fin (Prm.K₁ n p)) (ppE n p))) := by
        rw [nu_table, gNT_eq, encL, List.map_append, List.map_take, List.map_drop]; rfl
      have hF' : TwinLX.encLEs (LX.ldecProg (Prm.K₁ n p) (DE n p i)) =
          tmplV (Prm.K₁ n p) (dimR (Prm.d₀ n) (Prm.s n) i + Prm.s n (i + 1) + Prm.L n p) := by
        rw [DE_eq, encLEs_ldec]; rfl
      have hao' : TwinRC.encPr (List.ofFn (LX.ldecO (Prm.K₁ n p))) = prsV (Prm.K₁ n p) := encPr_ldecO _
      have hdfl : ((Enum.equiv (Sum.inr (Sum.inr (Sum.inr ⟨0, LX.lpDecG_pos (ppE n p)⟩)) :
            TwinLX.LocW (Prm.K₁ n p + 2) (Prm.K₁ n p) 2 (LX.lpDecG (ppE n p))) : Fin _) : ℕ) = 4 * Prm.K₁ n p + 4 :=
        dflt_idx (ppE n p)
      refine ⟨?_, by rwa [hν'], by rwa [hF'], by rwa [hF'], by rwa [hao'], by rwa [hao'],
        LX.ldecProg_ok _ _, LX.ldecProg_ok _ _, by omega,
        fun q => by simpa [LX.ldecProg] using ldecO_bd (Prm.K₁ n p) q,
        fun q => by simpa [LX.ldecProg] using ldecO_bd (Prm.K₁ n p) q⟩
      rw [hdfl, hG, length_encLEs_ldec]; rfl
    have hh := head_pt n p i (h0 n p) (hs n p (i + 1) hi) (hd n p i (by omega))
      (ht n p i (by omega)) (hg n p i (by omega)) hTL (by dsimp [Bv]; omega) (by dsimp [Bv]; omega)
      hV (by rw [length_gNT]) (card_PW_eq n p) (card_PW_ge (ppE n p)) hKK hTK (by rw [hnLP]; omega)
    refine pt_eq (pt_mono hh ?hW ?hB) ?hOut
    case hOut =>
      rw [perm_val n p i hi]
      push_cast
      rfl
    case hB =>
      have ha0 : argsLmax [v 0, v 1] = 0 := rfl
      have ha1 : argsLmax [v 0, v 1, v 3] = 0 := rfl
      have ha2 : argsLmax [v 0, v 1, v 2] = 0 := rfl
      rw [ha0, ha1, ha2]
      have hBv_le : Bv ≤ pC * (n + p + 1) := by
        have h1 : CL + 40 ≤ (CL + 40) * (n + p + 1) := Nat.le_mul_of_pos_right _ hX1
        have h2 : 2 * Z₁ + 300000 * (n + p + 1) + (CL + 40) * (n + p + 1) =
            (2 * (Cs + Cd + js + jd + 181) + 300000 + CL + 40) * (n + p + 1) := by dsimp [Z₁]; ring
        have h3 : (2 * (Cs + Cd + js + jd + 181) + 300000 + CL + 40) * (n + p + 1) ≤ pC * (n + p + 1) :=
          Nat.mul_le_mul_right _ (by dsimp [pC]; omega)
        dsimp [Bv]
        omega
      have hB0 : C₀ * (n + p + 1) ≤ pC * (n + p + 1) := Nat.mul_le_mul_right _ (by dsimp [pC]; omega)
      have hBs : Cs * (n + p + 1) ≤ pC * (n + p + 1) := Nat.mul_le_mul_right _ (by dsimp [pC]; omega)
      have hBd : Cd * (n + p + 1) ≤ pC * (n + p + 1) := Nat.mul_le_mul_right _ (by dsimp [pC]; omega)
      have hBt : Ct * (n + p + 1) ≤ pC * (n + p + 1) := Nat.mul_le_mul_right _ (by dsimp [pC]; omega)
      have hBg : Cg * (n + p + 1) ≤ pC * (n + p + 1) := Nat.mul_le_mul_right _ (by dsimp [pC]; omega)
      have h0le : 0 ≤ pC * (n + p + 1) := Nat.zero_le _
      exact max_le (max_le hB0 h0le) (max_le (max_le hBs h0le) (max_le (max_le hBd h0le)
        (max_le (max_le hBt h0le) (max_le (max_le hBg h0le) hBv_le))))
    case hW =>
      let X := (n + p + 1) ^ pj
      have hXlin : n + p + 1 ≤ X := by
        simpa [X] using pow_le_pow' hX1 (show 1 ≤ pj by dsimp [pj]; omega)
      have hWL : WL ≤ CL * 5000 ^ jL * X := by
        dsimp only [WL]
        rw [hG, length_encLEs_ldec]
        have hbase : 2 * (Prm.K₁ n p + 2 + Prm.K₁ n p) + (Prm.K₁ n p + 2) + (20 * (Prm.K₁ n p + 2) + 2) + 32 + 32 + 0 + 1 ≤
            5000 * (n + p + 1) := by omega
        calc CL * _ ^ jL ≤ CL * (5000 * (n + p + 1)) ^ jL := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbase jL)
          _ = CL * 5000 ^ jL * (n + p + 1) ^ jL := by rw [Nat.mul_pow, Nat.mul_assoc]
          _ ≤ CL * 5000 ^ jL * X := Nat.mul_le_mul_left _ (pow_le_pow' hX1 (by dsimp [pj]; omega))
      have hW0 : C₀ * (n + p + 1) ^ j₀ ≤ C₀ * X := Nat.mul_le_mul_left _ (pow_le_pow' hX1 (by dsimp [pj]; omega))
      have hWs' : Cs * (n + p + 1) ^ js ≤ Cs * X := Nat.mul_le_mul_left _ (pow_le_pow' hX1 (by dsimp [pj]; omega))
      have hWd' : Cd * (n + p + 1) ^ jd ≤ Cd * X := Nat.mul_le_mul_left _ (pow_le_pow' hX1 (by dsimp [pj]; omega))
      have hWt' : Ct * (n + p + 1) ^ jt ≤ Ct * X := Nat.mul_le_mul_left _ (pow_le_pow' hX1 (by dsimp [pj]; omega))
      have hWg' : Cg * (n + p + 1) ^ jg ≤ Cg * X := Nat.mul_le_mul_left _ (pow_le_pow' hX1 (by dsimp [pj]; omega))
      unfold wTail
      rw [length_prmV, hTK]
      simp only [List.length_singleton]
      exact perm_w_arith hW0 hWs' hWd' hWt' hWg' hWL hK hKE hq hKK hnLP hgl hX1 hXlin (by dsimp [pC]; omega)
  refine ⟨headP T₀ Ts Td Tt Tg (tailP TL), pC, pj, fun n p i => ?_⟩
  exact {
    ws := (core 8 0 0 J8).ws
    run := fun xs m _ hp => by obtain ⟨rfl, hi⟩ := hp; exact (core n p i hi).run _ m rfl ⟨rfl, trivial⟩
    work := fun xs m _ hp => by
      obtain ⟨rfl, hi⟩ := hp
      exact ((core n p i hi).work _ m rfl ⟨rfl, trivial⟩).trans (Nat.le_add_left _ _)
    fits := fun Z xs m _ hp hB hE hM hb hh => by
      obtain ⟨rfl, hi⟩ := hp
      have hle : pC * (n + p + 1) ^ pj ≤ 64 * wszT ((permE n p i).map (EOp.num num)) + pC * (n + p + 1) ^ pj :=
        Nat.le_add_left _ _
      exact (core n p i hi).fits Z _ m rfl ⟨rfl, trivial⟩ hB hE hM (by omega) (by omega)
  }

set_option linter.unusedVariables false in
/-- **Permutation-circuit twin (`perm_twin`)** assembled via `perm_twin_of` from `gNT_twin_pf`,
`pTgtT_twin_pf`, `prmV_twin`, `s_twin`, `dimR_twin`, and `lpermCan_twin`. -/
theorem perm_twin : ∃ (T : LProg) (C j : ℕ), ∀ (n p : ℕ) (i : ℕ),
    IsTwin T 3 (fun xs m => xs = [(n : ℤ), (p : ℤ), (i : ℤ)] ∧ (i + 1 ≤ Prm.J n))
      (fun _ _ => encNLU tgP ((permE n p i).map (EOp.num num)))
      (fun _ => 64 * wszT ((permE n p i).map (EOp.num num)) + C * (n + p + 1) ^ j) (fun _ => C * (n + p + 1)) :=
  perm_twin_of gNT_twin_pf pTgtT_twin_pf

end GenA2

end RS

end Refined

end LinearQuerySynthesis


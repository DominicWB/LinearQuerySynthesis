import LinearQuerySynthesis.Consistency.UniformQGen.TW3.PrepLeaf

set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

/-!
**`colLeaf_of`**, **`rowLeaf_of`**: `PrepParts → ColLeaf` and `PrepParts → RowLeaf`. The column (row)
preparation is `prep_twinG` on the parts' twins at `ν = νc` (`νr`) and the lookup tables `ptTgL`,
`ptTgP` (TwinNum Iface4), followed by `mixTwin` (`decTwin`); its output is `encNLU tgP (colE …)`
(`col_out`, `prep_split`, `udC0_split`, `adj_map`, `tag_eq`).
-/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

open IBC IBC.LP Elem Elem.GenQ NumL SLC Refined.LX TwinRC TwinLX PrepGW

/-- **Weaken the work under the precondition.** -/
theorem IsTwin.monoC {T : LProg} {k : ℕ} {pre : List ℤ → Mem → Prop} {out : List ℤ → Mem → List ℤ}
    {W W' B : List ℤ → ℕ} (h : IsTwin T k pre out W B)
    (hW : ∀ xs m, xs.length = k → pre xs m → W xs ≤ W' xs) : IsTwin T k pre out W' B where
  ws := h.ws
  run := h.run
  work xs m hl hp := (h.work xs m hl hp).trans (hW xs m hl hp)
  fits Z xs m hl hp hB hE hM h1 h2 := by
    have := hW xs m hl hp
    exact h.fits Z xs m hl hp hB hE hM (by omega) (by omega)

/-- A twin's output is at most its work. -/
theorem out_le_work {T : LProg} {k : ℕ} {xs₀ : List ℤ} {Q : Mem → Prop} {v : List ℤ} {W B : ℕ}
    (h : IsTwin T k (fun xs m => xs = xs₀ ∧ Q m) (fun _ _ => v) (fun _ => W) (fun _ => B))
    (hk : xs₀.length = k) {m : Mem} (hq : Q m) : v.length ≤ W := by
  have e := h.run xs₀ m hk ⟨rfl, hq⟩
  have w := h.work xs₀ m hk ⟨rfl, hq⟩
  have l := run_len_work T xs₀ m
  rw [e, List.length_append] at l
  omega

theorem tag_eq {J i : ℕ} (k : Fin 8) (hi : i + 1 ≤ J) :
    tgP (tgAt J i k) = ((8 * (i + 1) + (k : ℕ) : ℕ) : ℤ) := by
  simp only [tgP, tgAt, Fin.val_ofNat, Nat.mod_eq_of_lt (show i + 1 < J + 1 by omega)]
  push_cast
  ring

/-- A part's twin over `[n, p, i]`, widened to `C (n + p + 1)`. -/
theorem part_mono {T : LProg} {Cx jx C n p i : ℕ} {v : List ℤ} (hC : Cx ≤ C)
    (h : IsTwin T 3 (fun xs _ => xs = [(n : ℤ), (p : ℤ), (i : ℤ)] ∧ i + 1 ≤ Prm.J n) (fun _ _ => v)
      (fun _ => Cx * (n + p + 1) ^ jx) (fun _ => Cx * (n + p + 1))) :
    IsTwin T 3 (fun xs _ => xs = [(n : ℤ), (p : ℤ), (i : ℤ)] ∧ i + 1 ≤ Prm.J n) (fun _ _ => v)
      (fun _ => Cx * (n + p + 1) ^ jx) (fun _ => C * (n + p + 1)) :=
  mono_K h le_rfl (Nat.mul_le_mul_right _ hC)

/-- A table's twin (`NPITwin`), at the levels `i + 1 ≤ J`, widened. -/
theorem tab_mono {T : LProg} {Cx jx C n p i : ℕ} {v : List ℤ} (hC : Cx ≤ C)
    (h : i ≤ Prm.J n → IsTwin T 3 (fun xs _ => xs = [(n : ℤ), (p : ℤ), (i : ℤ)]) (fun _ _ => v)
      (fun _ => Cx * (n + p + 1) ^ jx) (fun _ => Cx * (n + p + 1))) (hws : T.WS 3) :
    IsTwin T 3 (fun xs _ => xs = [(n : ℤ), (p : ℤ), (i : ℤ)] ∧ i + 1 ≤ Prm.J n) (fun _ _ => v)
      (fun _ => Cx * (n + p + 1) ^ jx) (fun _ => C * (n + p + 1)) :=
  (IsTwin.of_imp hws (fun (hA : i + 1 ≤ Prm.J n) => mono_K (np_and (h (by omega))) le_rfl
    (Nat.mul_le_mul_right _ hC))).mono (fun _ _ _ hp => ⟨hp.1, hp.2, trivial⟩) (fun _ _ _ _ => rfl)
    (fun _ => le_rfl) (fun _ => le_rfl)

theorem five_le (Cs N : ℕ) (hN : 1 ≤ N) : 5 ≤ (200 * Cs + 2000) * N := by nlinarith

theorem hBJ_le (Cs n p J : ℕ) (hJ : J ≤ 180 * n) : 8 * J + 8 ≤ (200 * Cs + 2000) * (n + p + 1) := by
  nlinarith

theorem pow_mono_le {N a b : ℕ} (hN : 1 ≤ N) (h : a ≤ b) : N ^ a ≤ N ^ b := Nat.pow_le_pow_right hN h

/-! ### The column leaf -/

theorem col_out (n p i : ℕ) (t₁ t₂ : TgE n) :
    encNLU tgP (colE n p i t₁ t₂) =
      encNLU tgP ((CopyW.pOpsW0 (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)
        (MixW (Prm.K₁ n p) (Prm.K₁ n p))
        (Function.Embedding.refl (PrepA (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)))
        ([] : ECirc (PW (MixW (Prm.K₁ n p) (Prm.K₁ n p)) (ppW (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p)
          (Prm.D n p + 3)) ⊕ PrepA (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)))
        t₁ t₂).map (EOp.num (νc n p i))) ++ encC (mixEx n p i) := by
  unfold colE colXN prepN
  rw [tw3_encNLU_append, encNLU_nofCirc]
  rfl

theorem colLeaf_of (hPP : PrepParts) : ColLeaf := by
  obtain ⟨⟨hoff, -⟩, ⟨hsub, -⟩, ⟨hflip, -⟩, ⟨hcr, -⟩, ⟨hhh, -⟩, ⟨hni, -⟩, ⟨hru, -⟩, ⟨hph, -⟩⟩ := hPP
  obtain ⟨Toff, Coff, joff, hOff⟩ := hoff
  obtain ⟨Tsub, Csub, jsub, hSub⟩ := hsub
  obtain ⟨Tflip, Cflip, jflip, hFlip⟩ := hflip
  obtain ⟨Tcr, Ccr, jcr, hCr⟩ := hcr
  obtain ⟨Thh, Chh, jhh, hHh⟩ := hhh
  obtain ⟨Tni, Cni, jni, hNi⟩ := hni
  obtain ⟨Tru, Cru, jru, hRu⟩ := hru
  obtain ⟨Tph, Cph, jph, hPh⟩ := hph
  obtain ⟨⟨TtL, CtL, jtL, hTL⟩, -⟩ := TW11.ptTgL_twin
  obtain ⟨⟨TtP, CtP, jtP, hTP⟩, -⟩ := TW11.ptTgP_twin
  obtain ⟨Tm, Cm, jm, hM⟩ := mixTwin
  set Cs := Coff + Csub + Cflip + Ccr + Chh + Cni + Cru + Cph + CtL + CtP + Cm with hCs
  set js := joff + jsub + jflip + jcr + jhh + jni + jru + jph + jtL + jtP + jm with hjs
  refine ⟨.seq (prepP Toff Tsub Tflip Tcr Thh Tni Tru Tph TtL TtP) (Tm.call 3 5 [.var 0, .var 1, .var 2]),
    200 * Cs + 2000, js, fun n p i ta tb => ?_⟩
  have hN1 : 1 ≤ n + p + 1 := by omega
  have hJ := Prm.J_le n
  obtain ⟨W, hW, hT⟩ := prep_twinG (n := n) (p := p) (i := i) (ta := (ta : ℕ)) (tb := (tb : ℕ)) (J := Prm.J n)
    (B := (200 * Cs + 2000) * (n + p + 1)) ta.2 tb.2 (hBJ_le Cs n p _ hJ)
    (part_mono (by omega) (hOff n p i)) (part_mono (by omega) (hSub n p i)) (part_mono (by omega) (hFlip n p i))
    (part_mono (by omega) (hCr n p i)) (part_mono (by omega) (hHh n p i)) (part_mono (by omega) (hNi n p i))
    (part_mono (by omega) (hRu n p i)) (part_mono (by omega) (hPh n p i))
    (tab_mono (by omega) (hTL n p i) (hTL 0 0 0 (Nat.zero_le _)).ws)
    (tab_mono (by omega) (hTP n p i) (hTP 0 0 0 (Nat.zero_le _)).ws)
  have hMc := call_A (part_mono (C := 200 * Cs + 2000) (by omega) (hM n p i)) (d := 5)
    (args := [.var 0, .var 1, .var 2]) (xs₀ := [(n : ℤ), (p : ℤ),
    (i : ℤ), ((ta : ℕ) : ℤ), ((tb : ℕ) : ℤ)]) (R := fun _ => i + 1 ≤ Prm.J n) (atoms_ws (by rfl))
    (fun _ hq => hq) _ le_rfl (fun Z hZ => atoms_lit (by rfl) Z (le_trans (five_le Cs _ hN1) hZ))
  refine (IsTwin.monoC (seqK (stableH_const _) hT hMc) ?_).mono (fun _ _ _ h => h) ?_ (fun _ => le_rfl)
    (fun _ => le_rfl)
  · rintro xs m - ⟨-, hi⟩
    have hc := out_le_work (hCr n p i) rfl (m := m) hi
    simp only [prtCr, tw3_length_encC] at hc
    have p1 : (n + p + 1) ^ joff ≤ (n + p + 1) ^ js := pow_mono_le hN1 (by omega)
    have p2 : (n + p + 1) ^ jsub ≤ (n + p + 1) ^ js := pow_mono_le hN1 (by omega)
    have p3 : (n + p + 1) ^ jflip ≤ (n + p + 1) ^ js := pow_mono_le hN1 (by omega)
    have p4 : (n + p + 1) ^ jcr ≤ (n + p + 1) ^ js := pow_mono_le hN1 (by omega)
    have p5 : (n + p + 1) ^ jhh ≤ (n + p + 1) ^ js := pow_mono_le hN1 (by omega)
    have p6 : (n + p + 1) ^ jni ≤ (n + p + 1) ^ js := pow_mono_le hN1 (by omega)
    have p7 : (n + p + 1) ^ jru ≤ (n + p + 1) ^ js := pow_mono_le hN1 (by omega)
    have p8 : (n + p + 1) ^ jph ≤ (n + p + 1) ^ js := pow_mono_le hN1 (by omega)
    have p9 : (n + p + 1) ^ jtL ≤ (n + p + 1) ^ js := pow_mono_le hN1 (by omega)
    have p10 : (n + p + 1) ^ jtP ≤ (n + p + 1) ^ js := pow_mono_le hN1 (by omega)
    have p11 : (n + p + 1) ^ jm ≤ (n + p + 1) ^ js := pow_mono_le hN1 (by omega)
    have p0 : 1 ≤ (n + p + 1) ^ js := Nat.one_le_pow _ _ hN1
    have q1 := Nat.mul_le_mul_left Coff p1
    have q2 := Nat.mul_le_mul_left Csub p2
    have q3 := Nat.mul_le_mul_left Cflip p3
    have q4 := Nat.mul_le_mul_left Ccr p4
    have q5 := Nat.mul_le_mul_left Chh p5
    have q6 := Nat.mul_le_mul_left Cni p6
    have q7 := Nat.mul_le_mul_left Cru p7
    have q8 := Nat.mul_le_mul_left Cph p8
    have q9 := Nat.mul_le_mul_left CtL p9
    have q10 := Nat.mul_le_mul_left CtP p10
    have q11 := Nat.mul_le_mul_left Cm p11
    have e : (200 * Cs + 2000) * (n + p + 1) ^ js = 200 * (Coff * (n + p + 1) ^ js) + 200 * (Csub * (n + p + 1) ^ js) +
        200 * (Cflip * (n + p + 1) ^ js) + 200 * (Ccr * (n + p + 1) ^ js) + 200 * (Chh * (n + p + 1) ^ js) + 200 * (Cni * (n + p + 1) ^ js) +
        200 * (Cru * (n + p + 1) ^ js) + 200 * (Cph * (n + p + 1) ^ js) + 200 * (CtL * (n + p + 1) ^ js) + 200 * (CtP * (n + p + 1) ^ js) +
        200 * (Cm * (n + p + 1) ^ js) + 2000 * (n + p + 1) ^ js := by rw [hCs]; ring
    show W + Cm * (n + p + 1) ^ jm ≤ (200 * Cs + 2000) * (n + p + 1) ^ js
    rw [e]
    clear hOff hSub hFlip hCr hHh hNi hRu hPh hTL hTP hM hT hMc
    omega
  · rintro xs m - ⟨-, hi⟩
    rw [col_out, prep_split, udC0_split]
    simp only [encNU, encL, List.length_map, tag_eq ta hi, tag_eq tb hi, List.append_assoc,
      List.cons_append, List.nil_append, prtOff, prtSub, prtFlip, prtHh, prtNi, prtRu, prtPh, ECirc.map,
      adj_map, List.length_ofFn]

/-! ### The row leaf -/

theorem row_out (n p i : ℕ) (t₁ t₂ : TgE n) :
    encNLU tgP (rowE n p i t₁ t₂) =
      encNLU tgP ((CopyW.pOpsW0 (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)
        (Fin (Prm.K₁ n p))
        (Function.Embedding.refl (PrepA (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)))
        ([] : ECirc (PW (Fin (Prm.K₁ n p)) (ppW (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p)
          (Prm.D n p + 3)) ⊕ PrepA (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)))
        t₁ t₂).map (EOp.num (νr n p i))) ++ encC (decEx n p i) := by
  unfold rowE rowXN prepN
  rw [tw3_encNLU_append, encNLU_nofCirc]
  rfl

theorem rowLeaf_of (hPP : PrepParts) : RowLeaf := by
  obtain ⟨⟨-, hoff⟩, ⟨-, hsub⟩, ⟨-, hflip⟩, ⟨-, hcr⟩, ⟨-, hhh⟩, ⟨-, hni⟩, ⟨-, hru⟩, ⟨-, hph⟩⟩ := hPP
  obtain ⟨Toff, Coff, joff, hOff⟩ := hoff
  obtain ⟨Tsub, Csub, jsub, hSub⟩ := hsub
  obtain ⟨Tflip, Cflip, jflip, hFlip⟩ := hflip
  obtain ⟨Tcr, Ccr, jcr, hCr⟩ := hcr
  obtain ⟨Thh, Chh, jhh, hHh⟩ := hhh
  obtain ⟨Tni, Cni, jni, hNi⟩ := hni
  obtain ⟨Tru, Cru, jru, hRu⟩ := hru
  obtain ⟨Tph, Cph, jph, hPh⟩ := hph
  obtain ⟨-, ⟨TtL, CtL, jtL, hTL⟩⟩ := TW11.ptTgL_twin
  obtain ⟨-, ⟨TtP, CtP, jtP, hTP⟩⟩ := TW11.ptTgP_twin
  obtain ⟨Tm, Cm, jm, hM⟩ := decTwin
  set Cs := Coff + Csub + Cflip + Ccr + Chh + Cni + Cru + Cph + CtL + CtP + Cm with hCs
  set js := joff + jsub + jflip + jcr + jhh + jni + jru + jph + jtL + jtP + jm with hjs
  refine ⟨.seq (prepP Toff Tsub Tflip Tcr Thh Tni Tru Tph TtL TtP) (Tm.call 3 5 [.var 0, .var 1, .var 2]),
    200 * Cs + 2000, js, fun n p i ta tb => ?_⟩
  have hN1 : 1 ≤ n + p + 1 := by omega
  have hJ := Prm.J_le n
  obtain ⟨W, hW, hT⟩ := prep_twinG (n := n) (p := p) (i := i) (ta := (ta : ℕ)) (tb := (tb : ℕ)) (J := Prm.J n)
    (B := (200 * Cs + 2000) * (n + p + 1)) ta.2 tb.2 (hBJ_le Cs n p _ hJ)
    (part_mono (by omega) (hOff n p i)) (part_mono (by omega) (hSub n p i)) (part_mono (by omega) (hFlip n p i))
    (part_mono (by omega) (hCr n p i)) (part_mono (by omega) (hHh n p i)) (part_mono (by omega) (hNi n p i))
    (part_mono (by omega) (hRu n p i)) (part_mono (by omega) (hPh n p i))
    (tab_mono (by omega) (hTL n p i) (hTL 0 0 0 (Nat.zero_le _)).ws)
    (tab_mono (by omega) (hTP n p i) (hTP 0 0 0 (Nat.zero_le _)).ws)
  have hMc := call_A (part_mono (C := 200 * Cs + 2000) (by omega) (hM n p i)) (d := 5)
    (args := [.var 0, .var 1, .var 2]) (xs₀ := [(n : ℤ), (p : ℤ),
    (i : ℤ), ((ta : ℕ) : ℤ), ((tb : ℕ) : ℤ)]) (R := fun _ => i + 1 ≤ Prm.J n) (atoms_ws (by rfl))
    (fun _ hq => hq) _ le_rfl (fun Z hZ => atoms_lit (by rfl) Z (le_trans (five_le Cs _ hN1) hZ))
  refine (IsTwin.monoC (seqK (stableH_const _) hT hMc) ?_).mono (fun _ _ _ h => h) ?_ (fun _ => le_rfl)
    (fun _ => le_rfl)
  · rintro xs m - ⟨-, hi⟩
    have hc := out_le_work (hCr n p i) rfl (m := m) hi
    simp only [prtCr, tw3_length_encC] at hc
    have p1 : (n + p + 1) ^ joff ≤ (n + p + 1) ^ js := pow_mono_le hN1 (by omega)
    have p2 : (n + p + 1) ^ jsub ≤ (n + p + 1) ^ js := pow_mono_le hN1 (by omega)
    have p3 : (n + p + 1) ^ jflip ≤ (n + p + 1) ^ js := pow_mono_le hN1 (by omega)
    have p4 : (n + p + 1) ^ jcr ≤ (n + p + 1) ^ js := pow_mono_le hN1 (by omega)
    have p5 : (n + p + 1) ^ jhh ≤ (n + p + 1) ^ js := pow_mono_le hN1 (by omega)
    have p6 : (n + p + 1) ^ jni ≤ (n + p + 1) ^ js := pow_mono_le hN1 (by omega)
    have p7 : (n + p + 1) ^ jru ≤ (n + p + 1) ^ js := pow_mono_le hN1 (by omega)
    have p8 : (n + p + 1) ^ jph ≤ (n + p + 1) ^ js := pow_mono_le hN1 (by omega)
    have p9 : (n + p + 1) ^ jtL ≤ (n + p + 1) ^ js := pow_mono_le hN1 (by omega)
    have p10 : (n + p + 1) ^ jtP ≤ (n + p + 1) ^ js := pow_mono_le hN1 (by omega)
    have p11 : (n + p + 1) ^ jm ≤ (n + p + 1) ^ js := pow_mono_le hN1 (by omega)
    have p0 : 1 ≤ (n + p + 1) ^ js := Nat.one_le_pow _ _ hN1
    have q1 := Nat.mul_le_mul_left Coff p1
    have q2 := Nat.mul_le_mul_left Csub p2
    have q3 := Nat.mul_le_mul_left Cflip p3
    have q4 := Nat.mul_le_mul_left Ccr p4
    have q5 := Nat.mul_le_mul_left Chh p5
    have q6 := Nat.mul_le_mul_left Cni p6
    have q7 := Nat.mul_le_mul_left Cru p7
    have q8 := Nat.mul_le_mul_left Cph p8
    have q9 := Nat.mul_le_mul_left CtL p9
    have q10 := Nat.mul_le_mul_left CtP p10
    have q11 := Nat.mul_le_mul_left Cm p11
    have e : (200 * Cs + 2000) * (n + p + 1) ^ js = 200 * (Coff * (n + p + 1) ^ js) + 200 * (Csub * (n + p + 1) ^ js) +
        200 * (Cflip * (n + p + 1) ^ js) + 200 * (Ccr * (n + p + 1) ^ js) + 200 * (Chh * (n + p + 1) ^ js) + 200 * (Cni * (n + p + 1) ^ js) +
        200 * (Cru * (n + p + 1) ^ js) + 200 * (Cph * (n + p + 1) ^ js) + 200 * (CtL * (n + p + 1) ^ js) + 200 * (CtP * (n + p + 1) ^ js) +
        200 * (Cm * (n + p + 1) ^ js) + 2000 * (n + p + 1) ^ js := by rw [hCs]; ring
    show W + Cm * (n + p + 1) ^ jm ≤ (200 * Cs + 2000) * (n + p + 1) ^ js
    rw [e]
    clear hOff hSub hFlip hCr hHh hNi hRu hPh hTL hTP hM hT hMc
    omega
  · rintro xs m - ⟨-, hi⟩
    rw [row_out, prep_split, udC0_split]
    simp only [encNU, encL, List.length_map, tag_eq ta hi, tag_eq tb hi, List.append_assoc,
      List.cons_append, List.nil_append, prtOff, prtSub, prtFlip, prtHh, prtNi, prtRu, prtPh, ECirc.map,
      adj_map, List.length_ofFn]

end GenA2

end RS

end Refined

end LinearQuerySynthesis

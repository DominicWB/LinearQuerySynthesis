import LinearQuerySynthesis.Consistency.UniformQGen.TW8.Amp3Main

/-!
`fwdM`, `revM`: the ascending loop of forward triples and the descending loop of reversed triples;
`benM`: Bennett's construction; `phM`: a phase oracle; **`mainM`**: the main body writes
`encNL _ 1 (amp3V W D osN)` (with `Q = qL W D`) at work `≤ 100 |osN| + 1744 |Q| + 800`.
-/

set_option autoImplicit false

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

namespace Amp3T

open SLC Elem Elem.GenQ NumL IBC IBC.LP

theorem map_fwdT (σ : ℕ → ℕ) :
    fwdT.map (EG.map σ) = [EG.CNOT (σ 23) (σ 26)] ++ xW (σ 26) ++ ccxW (σ 25) (σ 26) (σ 27) := rfl

theorem map_revT (σ : ℕ → ℕ) :
    revT.map (EG.map σ) = ccxW (σ 25) (σ 26) (σ 27) ++ xW (σ 26) ++ [EG.CNOT (σ 23) (σ 26)] := rfl

theorem map_xW (σ : ℕ → ℕ) (i : ℕ) : List.map (EG.map σ) (xW i) = xW (σ i) := rfl

theorem map_zW (σ : ℕ → ℕ) (i : ℕ) : List.map (EG.map σ) (zW i) = zW (σ i) := rfl

theorem map_copy0 (σ : ℕ → ℕ) : copy0.map (EG.map σ) = [EG.CNOT (σ 17) (σ 19)] := rfl

theorem map_copy1 (σ : ℕ → ℕ) :
    copy1.map (EG.map σ) = [EG.CNOT (σ 17) (σ 18)] ++ xW (σ 18) ++ [EG.CNOT (σ 18) (σ 19)] ++
      xW (σ 18) ++ [EG.CNOT (σ 17) (σ 18)] := rfl

theorem encE_flatMap (l : List ℕ) (f : ℕ → ECirc ℕ) : encE (l.flatMap f) = l.flatMap (fun j => encE (f j)) := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.flatMap_cons, encE_append, ih, List.flatMap_cons]

section Body

variable (W : ℕ) (Q : List ℕ) (osN : List (NOp Unit)) (a Bc : ℕ)

theorem TM.out_eq {P : LProg} {o o' : List ℤ} {w : ℕ} (h : TM W Q osN a Bc P o w) (e : o = o') :
    TM W Q osN a Bc P o' w := e ▸ h

theorem TM.wmono {P : LProg} {o : List ℤ} {w w' : ℕ} (h : TM W Q osN a Bc P o w) (hw : w ≤ w') :
    TM W Q osN a Bc P o w' :=
  h.mono (fun _ _ _ h => h) (fun _ _ _ _ => rfl) (fun _ => hw) (fun _ => le_rfl)

theorem sigT {L : List ℕ} (hL : L.length = 21) (j : ℕ) :
    (L ++ j :: tlT W Q (L.getD 14 0) j).getD 23 0 = Q.getD j 0 ∧
    (L ++ j :: tlT W Q (L.getD 14 0) j).getD 25 0 = W + 2 + j * 2 ∧
    (L ++ j :: tlT W Q (L.getD 14 0) j).getD 26 0 = W + 2 + j * 2 + 1 ∧
    (L ++ j :: tlT W Q (L.getD 14 0) j).getD 27 0 = W + 2 + j * 2 + 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [getD_L hL] <;> rfl

theorem ws28 (tm : List (EG ℕ)) (h : tm = fwdT ∨ tm = revT) : ∀ x ∈ gsA tm, x.WS 28 := by
  rcases h with rfl | rfl <;>
    simp [gsA, gA, fwdT, revT, xW, ccxW, cczW, pairW, tripW, Atom.WS]

/-- **The ascending loop of forward triples.** -/
theorem fwdM (hBc : 2 ≤ Bc) (hV : W + 2 + Q.length * 2 + 2 < 2 ^ Bc) :
    TM W Q osN a Bc (.loop (v 12) (triB fwdT))
      ((List.range Q.length).flatMap (fun j => encE (trF W Q j))) (2 + Q.length * (215 + 2)) := by
  have hT := triT W Q osN a Bc fwdT (fun j => encE (trF W Q j)) (ws28 fwdT (Or.inl rfl)) hBc hV
    (fun L j hL _ => by
      obtain ⟨h23, h25, h26, h27⟩ := sigT W Q hL.len j
      rw [map_fwdT, h23, h25, h26, h27]; rfl)
  refine (hT.loop (outB := fun ys => encE (trF W Q (ys.getD 21 0).toNat)) (v 12) (ws_var (by omega))
    (fun _ => Q.length) (fun _ => 215) ?_ ?_ ?_ (fun _ _ _ _ _ _ => le_rfl) (fun _ => Bc)
    (fun _ _ _ _ _ _ => le_rfl)).mono (fun _ _ _ h => h) ?_ (fun _ => le_rfl) (fun _ => le_rfl)
  · rintro xs m - ⟨L, rfl, hL, -⟩
    rw [v, ev_var, hL.e12, Int.toNat_natCast]
  · rintro xs m i - ⟨L, rfl, hL, hE, hQ⟩ hi
    exact ⟨L, i, by simp, hL, hi, hE, hQ⟩
  · rintro xs m i - hp -
    exact PM_run W Q osN a hp _ _
  · rintro xs m hl -
    apply List.flatMap_congr
    intro i _
    rw [getD_app_ge (by omega), hl]
    simp

/-- **The descending loop of reversed triples.** -/
theorem revM (hBc : 2 ≤ Bc) (hV : W + 2 + Q.length * 2 + 2 < 2 ^ Bc) :
    TM W Q osN a Bc (revLoopP (v 12) 21 (triB revT))
      ((List.range Q.length).flatMap (fun i => encE (trR W Q (Q.length - 1 - i))))
      (2 + Q.length * (215 + 4)) := by
  have hT := triT W Q osN a Bc revT (fun j => encE (trR W Q j)) (ws28 revT (Or.inr rfl)) hBc hV
    (fun L j hL _ => by
      obtain ⟨h23, h25, h26, h27⟩ := sigT W Q hL.len j
      rw [map_revT, h23, h25, h26, h27]; rfl)
  refine (IsTwin.revLoop (pre := PM W Q osN a) (outB := fun ys => encE (trR W Q (ys.getD 21 0).toNat)) hT
    (c := v 12) (ws_var (by omega)) (fun _ => Q.length) (fun _ => 215) (fun _ => Bc) ?_ ?_ ?_
    (fun _ _ _ _ _ _ => le_rfl) (fun _ _ _ _ _ _ => le_rfl) (fun _ _ _ _ => trivial)).mono
    (fun _ _ _ h => h) ?_ (fun _ => le_rfl) (fun _ => le_rfl)
  · rintro xs m - ⟨L, rfl, hL, -⟩
    rw [v, ev_var, hL.e12, Int.toNat_natCast]
  · rintro xs m i - ⟨L, rfl, hL, hE, hQ⟩ hi
    exact ⟨L, i, by simp, hL, hi, hE, hQ⟩
  · rintro xs m i - hp -
    exact PM_run W Q osN a hp _ _
  · rintro xs m hl -
    apply List.flatMap_congr
    intro i _
    rw [getD_app_ge (by omega), hl]
    simp

/-- **Bennett's construction**, lowered, with the copy template `cp`. -/
theorem benM (cp : List (EG ℕ)) (cpN : ECirc ℕ) (hws : ∀ x ∈ gsA cp, x.WS 21) (hBc : 2 ≤ Bc)
    (hV : W + 2 + Q.length * 2 + 2 < 2 ^ Bc)
    (hcp : ∀ L, MF W Q osN.length a L → cp.map (EG.map (fun i => L.getD i 0)) = cpN) :
    TM W Q osN a Bc (benP cp) (encE (benC W Q cpN)) (100 + 436 * Q.length + 8 * cp.length) := by
  have hx : TM W Q osN a Bc (gP (xW 15)) (encE (xW (W + 2))) (8 * 6) :=
    gM W Q osN a Bc (xW 15) _ (by simp [gsA, gA, xW, Atom.WS]) hBc
      (fun L hL => by rw [map_xW, hL.e15])
  have h := TM.seq' W Q osN a Bc hx (TM.seq' W Q osN a Bc (fwdM W Q osN a Bc hBc hV)
    (TM.seq' W Q osN a Bc (gM W Q osN a Bc cp cpN hws hBc hcp)
      (TM.seq' W Q osN a Bc (revM W Q osN a Bc hBc hV) hx)))
  refine TM.wmono W Q osN a Bc (TM.out_eq W Q osN a Bc h ?_) (by ring_nf; omega)
  simp only [benC, encE_append, encE_flatMap, List.append_assoc]

/-- **A phase oracle.** -/
theorem phM (cp : List (EG ℕ)) (cpN : ECirc ℕ) (hws : ∀ x ∈ gsA cp, x.WS 21) (hBc : 2 ≤ Bc)
    (hV : W + 2 + Q.length * 2 + 2 < 2 ^ Bc)
    (hcp : ∀ L, MF W Q osN.length a L → cp.map (EG.map (fun i => L.getD i 0)) = cpN) :
    TM W Q osN a Bc (phP cp) (encE (phC W Q cpN)) (232 + 872 * Q.length + 16 * cp.length) := by
  have hb := benM W Q osN a Bc cp cpN hws hBc hV hcp
  have hz : TM W Q osN a Bc (gP (zW 19)) (encE (zW (W + 2 + Q.length * 2 + 2))) (8 * 4) :=
    gM W Q osN a Bc (zW 19) _ (by simp [gsA, gA, zW, Atom.WS]) hBc
      (fun L hL => by rw [map_zW, hL.e19])
  have h := TM.seq' W Q osN a Bc hb (TM.seq' W Q osN a Bc hz hb)
  refine TM.wmono W Q osN a Bc (TM.out_eq W Q osN a Bc h ?_) (by omega)
  simp only [phC, encE_append, List.append_assoc]

/-- **The main body.** -/
theorem mainM (hK : ∀ o ∈ osN, nopTlen o ≤ 1) (hBc : 4 ≤ Bc) (hV : W + 2 + Q.length * 2 + 2 < 2 ^ Bc) :
    TM W Q osN a Bc mainP
      ((encNL (fun _ : Unit => (0 : ℤ)) 1 osN ++ encE [EG.H W, EG.H (W + 1)]) ++
        (encE (phC W Q (cp0 W Q.length)) ++
          ((encE [EG.H (W + 1), EG.H W] ++ encNL (fun _ : Unit => (0 : ℤ)) 1 (nopAdjL osN)) ++
            (encE (phC W Q (cp1 W Q.length)) ++
              (encNL (fun _ : Unit => (0 : ℤ)) 1 osN ++ encE [EG.H W, EG.H (W + 1)])))))
      (100 * osN.length + 1744 * Q.length + 800) := by
  have hc := callM W Q osN a Bc hK hBc
  have h0 := phM W Q osN a Bc copy0 (cp0 W Q.length) (by simp [gsA, gA, copy0, Atom.WS]) (by omega) hV
    (fun L hL => by rw [map_copy0, hL.e17, hL.e19]; rfl)
  have h1 := phM W Q osN a Bc copy1 (cp1 W Q.length) (by simp [gsA, gA, copy1, xW, Atom.WS]) (by omega) hV
    (fun L hL => by rw [map_copy1, hL.e17, hL.e18, hL.e19]; rfl)
  have hd := adjM W Q osN a Bc hK hBc
  have h := TM.seq' W Q osN a Bc hc (TM.seq' W Q osN a Bc h0 (TM.seq' W Q osN a Bc hd
    (TM.seq' W Q osN a Bc h1 hc)))
  refine TM.wmono W Q osN a Bc h ?_
  simp only [copy0, copy1, xW, List.length_append, List.length_cons, List.length_nil]
  omega

end Body

/-- **The value of the main body** at `Q = qL W D`. -/
theorem mainM_val (W : ℕ) (D : List ℕ) (osN : List (NOp Unit)) :
    encNL (fun _ : Unit => (0 : ℤ)) 1 (amp3V W D osN) =
      (encNL (fun _ : Unit => (0 : ℤ)) 1 osN ++ encE [EG.H W, EG.H (W + 1)]) ++
        (encE (phC W (qL W D) (cp0 W (qL W D).length)) ++
          ((encE [EG.H (W + 1), EG.H W] ++ encNL (fun _ : Unit => (0 : ℤ)) 1 (nopAdjL osN)) ++
            (encE (phC W (qL W D) (cp1 W (qL W D).length)) ++
              (encNL (fun _ : Unit => (0 : ℤ)) 1 osN ++ encE [EG.H W, EG.H (W + 1)])))) := by
  rw [amp3V_eq]
  simp only [encNL, List.flatMap_append, List.append_assoc]

end Amp3T

end GenA2

end RS

end Refined

end LinearQuerySynthesis


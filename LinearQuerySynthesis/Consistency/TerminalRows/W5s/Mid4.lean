import LinearQuerySynthesis.Consistency.TerminalRows.W5s.Mid3
set_option autoImplicit false

/-! Supporting definitions and lemmas (`iteT`, `iteF`, `dataPinsP`, `rep_loop`, `dataPins_twin`). -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace ConnTwin

open IBC IBC.LP SLC TwinRC TW5 TermTwin

section Branch

variable {E : List ℤ} {H : Mem → Prop} {k : ℕ}

/-- The taken branch of a pinned `ite`. -/
theorem iteT {c : Atom} (hc : c.WS k) (h : c.ev E ≠ 0) {p q : LProg} {u : List ℤ} {wp bp : ℕ}
    (hp : IsTwin p k (Pin E H) (fun _ _ => u) (fun _ => wp) (fun _ => bp)) (hq : q.WS k) :
    IsTwin (.ite c p q) k (Pin E H) (fun _ _ => u) (fun _ => wp + 1) (fun _ => bp) :=
  weakC (iteP c hc (fun _ => hp) (fun h0 => absurd h0 h) (v := []) (wq := 0) (bq := 0) hp.ws hq)
    (fun _ _ _ hp => hp) (by simp [h]) (by omega) (by simp)

/-- The other branch of a pinned `ite`. -/
theorem iteF {c : Atom} (hc : c.WS k) (h : c.ev E = 0) {p q : LProg} {v : List ℤ} {wq bq : ℕ}
    (hq : IsTwin q k (Pin E H) (fun _ _ => v) (fun _ => wq) (fun _ => bq)) (hp : p.WS k) :
    IsTwin (.ite c p q) k (Pin E H) (fun _ _ => v) (fun _ => wq + 1) (fun _ => bq) :=
  weakC (iteP c hc (fun h0 => absurd h h0) (fun _ => hq) (u := []) (wp := 0) (bp := 0) hp hq.ws)
    (fun _ _ _ hp => hp) (by simp [h]) (by omega) (by simp)

end Branch

/-! ## The payload pins of one job -/

def dataPinsP (TR TA : LProg) : LProg :=
  .bind .mul (av 2) (av 6) <| .bind .add (av 5) (av 9) <| .bind .add (av 10) (av 6) <|
  .bind .mul (av 2) (av 8) <| .bind .add (av 7) (av 12) <| .bind .lt (av 2) (av 1) <|
  .seq (TR.call 3 15 [av 0, av 10, av 6])
    (.seq (.ite (av 14) (TR.call 3 15 [av 0, av 11, av 6]) (TA.call 3 15 [av 3, al 1, av 0]))
      (.ite (av 14) (TR.call 3 15 [av 0, av 13, av 8]) (.loop (av 0) (outs [av 4]))))

theorem rep_loop (z V : ℕ) :
    (List.range V).flatMap (fun _ => [(z : ℤ)]) = encL ((List.range V).map fun i => z + 0 * i) := by
  induction V with
  | zero => rfl
  | succ n ih => simp [List.range_succ, List.flatMap_append, ih, encL]

theorem dataPins_twin : ∃ (T : LProg) (C : ℕ), ∀ (V d k base z aF wF aA wA : ℕ) (F A : ℕ → List ℕ),
    k ≤ d → (∀ j < d + 1, (F j).length = wF) → (∀ j < d, (A j).length = wA) →
    IsTwin T 9 (fun xs m => xs = [(V : ℤ), (d : ℤ), (k : ℤ), (base : ℤ), (z : ℤ), (aF : ℤ), (wF : ℤ), (aA : ℤ),
        (wA : ℤ)] ∧ (HeapAt m aF (encWords (d + 1) F) ∧ HeapAt m aA (encWords d A)))
      (fun _ _ => encL (WiredScreen.resize (F k) V) ++
        ((if k < d then encL (WiredScreen.resize (F (k + 1)) V)
          else encL ((List.range V).map fun i => base + 1 * i)) ++
        (if k < d then encL (WiredScreen.resize (A k) V) else encL ((List.range V).map fun i => z + 0 * i))))
      (fun _ => C * (V + 1)) (fun _ => (base + V).size + C) := by
  obtain ⟨TR, CR, hR⟩ := resizeRow_twin
  obtain ⟨TA, CA, hA⟩ := GateTwin.affine_twin
  refine ⟨dataPinsP TR TA, 4 * CR + 4 * CA + 64, fun V d k base z aF wF aA wA F A hkd hF hA' => ?_⟩
  let H : Mem → Prop := fun m => HeapAt m aF (encWords (d + 1) F) ∧ HeapAt m aA (encWords d A)
  have hH : HM H := fun m m' ht h => ⟨heapAt_mono ht h.1, heapAt_mono ht h.2⟩
  have hendF : ∀ m, H m → aF + (d + 1) * wF ≤ m.heap.length := fun m hm => heapAt_words_end hm.1 hF
  have hendA : ∀ m, H m → aA + d * wA ≤ m.heap.length := fun m hm => heapAt_words_end hm.2 hA'
  have h1w : (k + 1) * wF ≤ (d + 1) * wF := Nat.mul_le_mul_right _ (by omega)
  have h2w : k * wA ≤ d * wA := Nat.mul_le_mul_right _ hkd
  have e1 : (k + 1) * wF = k * wF + wF := by ring
  have e2 : (d + 1) * wF = d * wF + wF := by ring
  have h3w : k * wF ≤ d * wF := Nat.mul_le_mul_right _ hkd
  let E15 : List ℤ := [(V : ℤ), (d : ℤ), (k : ℤ), (base : ℤ), (z : ℤ), (aF : ℤ), (wF : ℤ), (aA : ℤ), (wA : ℤ),
    ((k * wF : ℕ) : ℤ), ((aF + k * wF : ℕ) : ℤ), ((aF + k * wF + wF : ℕ) : ℤ), ((k * wA : ℕ) : ℤ),
    ((aA + k * wA : ℕ) : ℤ), ((if k < d then 1 else 0 : ℕ) : ℤ)]
  have wsR : ∀ args : List Atom, args.length = 3 → (∀ a ∈ args, a.WS 15) → (TR.call 3 15 args).WS 15 :=
    fun args hl ha => by simpa using ws_call hl ha TR 0 (by simpa using (hR 0 0 []).ws)
  have wsA : ∀ args : List Atom, args.length = 3 → (∀ a ∈ args, a.WS 15) → (TA.call 3 15 args).WS 15 :=
    fun args hl ha => by simpa using ws_call hl ha TA 0 (by simpa using (hA 0 0 0).ws)
  have c0 := callP (k := 15) (E := E15) (H := H) (pin_of (hR V (aF + k * wF) (F k))) [av 0, av 10, av 6] rfl
    (by simp [Atom.WS]) (fun m hm => ⟨by simp [argVals, Atom.ev, E15, hF k (by omega)],
      by simpa using heapAt_word hm.1 hF (show k < d + 1 by omega)⟩)
  have wsL : (LProg.loop (av 0) (outs [av 4])).WS 15 := by simp [outs, LProg.WS, Atom.WS]
  have hrest : IsTwin (.seq (.ite (av 14) (TR.call 3 15 [av 0, av 11, av 6]) (TA.call 3 15 [av 3, al 1, av 0]))
      (.ite (av 14) (TR.call 3 15 [av 0, av 13, av 8]) (.loop (av 0) (outs [av 4])))) 15 (Pin E15 H)
      (fun _ _ => (if k < d then encL (WiredScreen.resize (F (k + 1)) V)
          else encL ((List.range V).map fun i => base + 1 * i)) ++
        (if k < d then encL (WiredScreen.resize (A k) V) else encL ((List.range V).map fun i => z + 0 * i)))
      (fun _ => 2 * (CR + CA + 4) * (V + 1) + 2) (fun _ => (base + V).size + CR + CA + 1) := by
    by_cases hk : k < d
    · have c1 := callP (k := 15) (E := E15) (H := H) (pin_of (hR V (aF + k * wF + wF) (F (k + 1))))
        [av 0, av 11, av 6] rfl (by simp [Atom.WS]) (fun m hm => ⟨by simp [argVals, Atom.ev, E15, hF (k + 1) (by omega)],
          by simpa [Nat.succ_mul, Nat.add_assoc] using heapAt_word hm.1 hF (show k + 1 < d + 1 by omega)⟩)
      have c2 := callP (k := 15) (E := E15) (H := H) (pin_of (hR V (aA + k * wA) (A k)))
        [av 0, av 13, av 8] rfl (by simp [Atom.WS]) (fun m hm => ⟨by simp [argVals, Atom.ev, E15, hA' k hk],
          heapAt_word hm.2 hA' hk⟩)
      refine weakC (seqC (hH.pin E15) (iteT (by simp [Atom.WS]) (by simp [Atom.ev, E15, hk]) c1
        (wsA _ rfl (by simp [Atom.WS]))) (iteT (by simp [Atom.WS]) (by simp [Atom.ev, E15, hk]) c2
        wsL)) (fun _ _ _ hp => hp) (by simp [hk]) ?_ ?_
      · nlinarith
      · simp [TW5.argsLmax, Atom.lmax]; omega
    · have c1 := callP (k := 15) (E := E15) (H := H) (pinEq (H := fun _ => True) (hA base 1 V)) [av 3, al 1, av 0] rfl
        (by simp [Atom.WS]) (fun _ _ => ⟨by simp [argVals, Atom.ev, E15], trivial⟩)
      have c2 : IsTwin (.loop (av 0) (outs [av 4])) 15 (Pin E15 H)
          (fun _ _ => encL ((List.range V).map fun i => z + 0 * i)) (fun _ => 2 + V * (2 + 2)) (fun _ => 0) :=
        weakC (loopP (hH := hH) (E := E15) V (av 0) (by simp [Atom.WS]) rfl (by rfl)
          (by exact Int.toNat_natCast _) (fun _ => [(z : ℤ)]) 2 0 (by simp [outs, LProg.WS, Atom.WS])
          (fun i _ => weakC (outsP [av 4] (by simp [Atom.WS])) (fun _ _ _ hp => hp) (by rfl) (by simp)
            (by simp [TW5.argsLmax, Atom.lmax])))
          (fun _ _ _ hp => hp) (rep_loop z V) le_rfl le_rfl
      refine weakC (seqC (hH.pin E15) (iteF (by simp [Atom.WS]) (by simp [Atom.ev, E15, hk]) c1
        (wsR _ rfl (by simp [Atom.WS]))) (iteF (by simp [Atom.WS]) (by simp [Atom.ev, E15, hk]) c2
        (wsR _ rfl (by simp [Atom.WS])))) (fun _ _ _ hp => hp) (by simp [hk]) ?_ ?_
      · nlinarith
      · have s1 : (base + 1 * V).size ≤ (base + V).size := size_mono (by omega)
        simp only [max_le_iff, TW5.argsLmax, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
          Atom.lmax]
        omega
  refine weakC (bindP (E := [(V : ℤ), (d : ℤ), (k : ℤ), (base : ℤ), (z : ℤ), (aF : ℤ), (wF : ℤ), (aA : ℤ),
      (wA : ℤ)]) (H := H) .mul (av 2) (av 6) (by simp [Atom.WS]) (by simp [Atom.WS]) (by rfl)
    (s := ((k * wF : ℕ) : ℤ)) (by exact op_mul k wF) (fit_addr' (fun m hm => by have := hendF m hm; omega))
    (bindP .add (av 5) (av 9) (by simp [Atom.WS]) (by simp [Atom.WS]) (by rfl)
      (s := ((aF + k * wF : ℕ) : ℤ)) (by exact op_add aF _) (fit_addr' (fun m hm => by have := hendF m hm; omega))
    (bindP .add (av 10) (av 6) (by simp [Atom.WS]) (by simp [Atom.WS]) (by rfl)
      (s := ((aF + k * wF + wF : ℕ) : ℤ)) (by exact op_add _ wF)
      (fit_addr' (fun m hm => by have := hendF m hm; nlinarith))
    (bindP .mul (av 2) (av 8) (by simp [Atom.WS]) (by simp [Atom.WS]) (by rfl)
      (s := ((k * wA : ℕ) : ℤ)) (by exact op_mul k wA) (fit_addr' (fun m hm => by have := hendA m hm; omega))
    (bindP .add (av 7) (av 12) (by simp [Atom.WS]) (by simp [Atom.WS]) (by rfl)
      (s := ((aA + k * wA : ℕ) : ℤ)) (by exact op_add aA _) (fit_addr' (fun m hm => by have := hendA m hm; omega))
    (bindP .lt (av 2) (av 1) (by simp [Atom.WS]) (by simp [Atom.WS]) (by rfl)
      (s := ((if k < d then 1 else 0 : ℕ) : ℤ)) (by exact op_lt k d)
      (fit_sz (y := 1) (c := 0) (by split <;> omega))
      (seqC (hH.pin E15) c0 hrest)))))))
    (fun _ _ _ hp => hp) rfl ?_ ?_
  · nlinarith
  · simp only [max_le_iff, Nat.size_one, TW5.argsLmax, List.map_cons, List.map_nil, List.foldr_cons,
      List.foldr_nil, Atom.lmax]
    omega

end ConnTwin

end RandomSubcubic

end LinearQuerySynthesis


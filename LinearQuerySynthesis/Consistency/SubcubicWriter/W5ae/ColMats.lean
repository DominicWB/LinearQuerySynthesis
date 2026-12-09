import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ae.ColMux

set_option autoImplicit false

/-!
# The control wire and the six pin words to the heap (level 35), then the multiplexers

`mats_twin`: over an abstract environment of length 35 whose relevant entries are hypotheses.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace ColTwin

open IBC IBC.LP IBC.LP.W5aeK SLC TwinRC GateTwin HornerTwin OracleRecords RecordRoot RecordDispatchStage
open RecursiveSchedule RecordPayload BodyTwin ColumnKinds

attribute [-instance] Refined.instEnumPiFin

/-- `mat_K` on a flat environment `xs₀ ++ r`. -/
theorem mat_F {TR body : LProg} {d : ℕ} {xs₀ r : List ℤ} (hk : (xs₀ ++ r).length = d) {Q : Mem → Prop}
    (hQ : StableH Q) {v u : List ℤ} {WR Wb B : ℕ}
    (hR : IsTwin TR d (fun xs m => xs = xs₀ ++ r ∧ Q m) (fun _ _ => v) (fun _ => WR) (fun _ => B))
    (hb : ∀ h : ℕ, IsTwin body (d + 3)
      (fun ys m => ys = xs₀ ++ (r ++ [(v.length : ℤ), ((h + v.length : ℕ) : ℤ), (h : ℤ)]) ∧ Q m ∧ HeapAt m h v)
      (fun _ _ => u) (fun _ => Wb) (fun _ => B)) :
    IsTwin (matP d (shiftP TR d 1) body) d (fun xs m => xs = xs₀ ++ r ∧ Q m) (fun _ _ => u)
      (fun _ => 8 * WR + Wb + 10) (fun _ => B) :=
  mat_K hk hQ _ hR (fun _ => by simp) hb

/-- `hget_K` on a flat environment `xs₀ ++ r`. -/
theorem hget_F {body : LProg} {k : ℕ} {xs₀ r : List ℤ} {Q : Mem → Prop} {u : List ℤ}
    {Wb B : ℕ} {a : Atom} (ha : a.WS k) {A : ℕ} (hA : (a.ev (xs₀ ++ r)).toNat = A) {x : ℤ}
    (hQx : ∀ m, Q m → A < m.heap.length ∧ m.heap.getD A 0 = x)
    (hbody : IsTwin body (k + 1) (fun ys m => ys = xs₀ ++ (r ++ [x]) ∧ Q m) (fun _ _ => u) (fun _ => Wb)
      (fun _ => B)) :
    IsTwin (.hget a body) k (fun xs m => xs = xs₀ ++ r ∧ Q m) (fun _ _ => u) (fun _ => 2 + Wb)
      (fun _ => B) :=
  hget_K ha hA hQx (by simp) hbody

section Mats

variable {P : Progs} {C₀ n p i : ℕ} {H : ChildFrame C₀ n p i (final C₀ n p)} {b aC aπ t c Cm Ca : ℕ}

/-- **The multiplexer stage** (level 35). -/
theorem mats_twin (G : Good P C₀ n p i H b aC aπ t c Cm Ca) {xs₀ : List ℤ} (hl : xs₀.length = 35)
    {Bt K q7 q8 : ℕ}
    (e21 : (Atom.var 21).ev xs₀ = (K : ℤ)) (e34 : (Atom.var 34).ev xs₀ = (q8 : ℤ))
    (hv27 : argVals xs₀ (idArgs 27) = partArgs C₀ n p i b)
    (hv29 : argVals xs₀ (idArgs 29) = colArgs C₀ n p i b aC aπ)
    (hvk : argVals xs₀ (idArgs 26 ++ [.var 31]) = partArgs C₀ n p i q7)
    (hBA : (b + t).size + c * (tailSmall C₀ n p i + 1) ≤ Bt)
    (hBK : (q7 + t).size + c * (tailSmall C₀ n p i + 1) ≤ Bt)
    (hval : ∀ N : ℕ, N ≤ q8 + 9 * K + t → ∀ Z, Bt ≤ Z → ((N : ℕ) : ℤ).natAbs < 2 ^ Z)
    (hBM : ∀ k : ℕ, k ≤ q8 + 9 * K → (k + 3 * t).size + Cm ≤ Bt) :
    IsTwin P.muxS 35 (fun xs m => xs = xs₀ ∧ ColHeap H aC aπ m)
      (fun _ _ =>
        encGtL (muxW q8 (ctl (final C₀ n p) (exponent C₀ n p) i b) (plan0 H b).c₁.out (k0p C₀ n p i q7)) ++
          (encGtL (muxW (q8 + 3 * K) (ctl (final C₀ n p) (exponent C₀ n p) i b) (plan0 H b).c₂.out
              (k1p C₀ n p i q7)) ++
            (encGtL (muxW (q8 + 6 * K) (ctl (final C₀ n p) (exponent C₀ n p) i b) (plan1 H b).c₁.out
                (k0p C₀ n p i q7)) ++
              encGtL (muxW (q8 + 9 * K) (ctl (final C₀ n p) (exponent C₀ n p) i b) (plan1 H b).c₂.out
                (k1p C₀ n p i q7)))))
      (fun _ => 8 * t + (2 + (8 * t + (8 * t + (8 * t + (8 * t + (8 * t + (8 * t + (12 + 4 * (Cm * (t + 1))) + 10) + 10) + 10) + 10) + 10) + 10)) + 10) (fun _ => Bt) := by
  have gctl := G.ctl
  have g0c1 := G.w0c1
  have g0c2 := G.w0c2
  have g1c1 := G.w1c1
  have g1c2 := G.w1c2
  have gk0 := G.k0 q7
  have gk1 := G.k1 q7
  have l0 := G.lw0c1
  have l1 := G.lw0c2
  have l4 := G.lw1c1
  have l5 := G.lw1c2
  rw [encL_len] at l0 l1 l4 l5
  generalize ctl (final C₀ n p) (exponent C₀ n p) i b = cv at gctl ⊢
  generalize (plan0 H b).c₁.out = a0 at g0c1 l0 ⊢
  generalize (plan0 H b).c₂.out = a1 at g0c2 l1 ⊢
  generalize (plan1 H b).c₁.out = a4 at g1c1 l4 ⊢
  generalize (plan1 H b).c₂.out = a5 at g1c2 l5 ⊢
  generalize k0p C₀ n p i q7 = b0 at gk0 ⊢
  generalize k1p C₀ n p i q7 = b1 at gk1 ⊢
  have h29 : ∀ r : List ℤ, ∀ xs, xs = xs₀ ++ r → argVals xs (idArgs 29) = colArgs C₀ n p i b aC aπ := by
    rintro r _ rfl; rw [argVals_app hl (ws_id (by norm_num))]; exact hv29
  have hk : ∀ r : List ℤ, ∀ xs, xs = xs₀ ++ r → argVals xs (idArgs 26 ++ [.var 31]) = partArgs C₀ n p i q7 := by
    rintro r _ rfl; rw [argVals_app hl (ws_id_var (by norm_num) (by norm_num))]; exact hvk
  unfold Progs.muxS Progs.mt
  -- the control wire
  apply mat_K hl (stable_colHeap H aC aπ) (xs₁ := _) (hnext := fun _ => rfl)
  · exact callP gctl (idArgs_length 27) (ws_id (by norm_num))
      (fun _ h => by subst h; exact hv27) (fun _ _ => trivial) _ hBA (fun _ _ => lit_id)
  intro h1
  apply hget_F (wsv 37 38 (by norm_num)) (A := h1) (x := (cv : ℤ))
  · rw [ev_hi' (j := 37) hl (by norm_num)]
    show ((h1 : ℕ) : ℤ).toNat = h1
    simp
  · intro m hm
    refine ⟨by have := hm.2.1; simp only [List.length_singleton] at this; omega, ?_⟩
    have := hm.2.2 0 (by simp)
    rw [Nat.add_zero] at this
    exact this
  -- the six words
  apply mat_F (by simp [hl]) (by stab_cm)
  · exact callP g0c1 (idArgs_length 29) (ws_id (by norm_num)) (h29 _) (fun _ h => h.1) _ hBA (fun _ _ => lit_id)
  intro h2
  apply mat_F (by simp [hl]) (by stab_cm)
  · exact callP gk0 (by simp [idArgs_length]) (ws_id_var (by norm_num) (by norm_num)) (hk _) (fun _ _ => trivial) _
      hBK (fun _ _ => lit_id_var)
  intro h3
  apply mat_F (by simp [hl]) (by stab_cm)
  · exact callP g0c2 (idArgs_length 29) (ws_id (by norm_num)) (h29 _) (fun _ h => h.1.1.1) _ hBA
      (fun _ _ => lit_id)
  intro h4
  apply mat_F (by simp [hl]) (by stab_cm)
  · exact callP gk1 (by simp [idArgs_length]) (ws_id_var (by norm_num) (by norm_num)) (hk _) (fun _ _ => trivial) _
      hBK (fun _ _ => lit_id_var)
  intro h5
  apply mat_F (by simp [hl]) (by stab_cm)
  · exact callP g1c1 (idArgs_length 29) (ws_id (by norm_num)) (h29 _) (fun _ h => h.1.1.1.1.1) _ hBA
      (fun _ _ => lit_id)
  intro h6
  apply mat_F (by simp [hl]) (by stab_cm)
  · exact callP g1c2 (idArgs_length 29) (ws_id (by norm_num)) (h29 _) (fun _ h => h.1.1.1.1.1.1) _ hBA
      (fun _ _ => lit_id)
  intro h7
  exact muxT_twin G (by simp [hl]) (by stab_cm)
    (by rw [ev_lo' (j := 21) hl (by norm_num)]; exact e21) (by rw [ev_lo' (j := 34) hl (by norm_num)]; exact e34)
    (by rw [ev_hi' (j := 38) hl (by norm_num)]; rfl) (by rw [ev_hi' (j := 39) hl (by norm_num)]; rfl)
    (by rw [ev_hi' (j := 41) hl (by norm_num)]; rfl) (by rw [ev_hi' (j := 42) hl (by norm_num)]; rfl)
    (by rw [ev_hi' (j := 44) hl (by norm_num)]; rfl) (by rw [ev_hi' (j := 45) hl (by norm_num)]; rfl)
    (by rw [ev_hi' (j := 47) hl (by norm_num)]; rfl) (by rw [ev_hi' (j := 48) hl (by norm_num)]; rfl)
    (by rw [ev_hi' (j := 50) hl (by norm_num)]; rfl) (by rw [ev_hi' (j := 51) hl (by norm_num)]; rfl)
    (by rw [ev_hi' (j := 53) hl (by norm_num)]; rfl) (by rw [ev_hi' (j := 54) hl (by norm_num)]; rfl)
    (by rw [ev_hi' (j := 56) hl (by norm_num)]; rfl)
    (fun m hm => ⟨hm.1.1.1.1.1.2, hm.1.1.1.1.2, hm.1.1.1.2, hm.1.1.2, hm.1.2, hm.2⟩)
    l0 l1 l4 l5 hval hBM

end Mats

end ColTwin

end RandomSubcubic

end LinearQuerySynthesis

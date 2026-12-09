import LinearQuerySynthesis.Consistency.TerminalPrep.TwinRC.E3
import LinearQuerySynthesis.Consistency.TerminalPrep.W3i.TwinLibD
import LinearQuerySynthesis.Consistency.GenA2KillArith
set_option autoImplicit false

/-!
* `IsTwin.ex`: a family of twins with one output, merged over an existential parameter (heap
  addresses chosen at run time).
* `posTw`: `posP` over `[r, aC, aG]` writes the table `tbl (12r + 14) (ρ ∘ cmpPos cw)`.
* `flipTw`: `flP` over `[r, aC, aG]` materialises the comparator and the table on the heap and runs
  one Bennett block into the failure bit: `encC (ECirc.map ρ (flipC cw))` for injective `ρ`.
-/

namespace LinearQuerySynthesis

namespace TwinRC

open IBC IBC.LP Elem SLC Refined.CoefG

/-! ### Tools -/

/-- **A family of twins with one output is a twin** for the existential precondition. -/
theorem IsTwin.ex {ι : Type*} {T : LProg} {k : ℕ} {pre : ι → List ℤ → Mem → Prop}
    {out : List ℤ → Mem → List ℤ} {W B : List ℤ → ℕ} (hws : T.WS k) (h : ∀ p, IsTwin T k (pre p) out W B) :
    IsTwin T k (fun xs m => ∃ p, pre p xs m) out W B where
  ws := hws
  run xs m hl := fun ⟨p, hp⟩ => (h p).run xs m hl hp
  work xs m hl := fun ⟨p, hp⟩ => (h p).work xs m hl hp
  fits Z xs m hl := fun ⟨p, hp⟩ => (h p).fits Z xs m hl hp

theorem heapAt_matOld {T : LProg} {xs : List ℤ} {m : Mem} {a : ℕ} {l : List ℤ} (h : HeapAt m a l)
    (v : List ℤ) : HeapAt (matMem m (T.run xs m) v) a l := by
  obtain ⟨t, ht⟩ := run_hprefix T xs m
  exact HeapAt.mono h ⟨t ++ v, by simp [matMem, ht]⟩

theorem heapAt_matNew (m m₁ : Mem) (v : List ℤ) : HeapAt (matMem m m₁ v) m₁.heap.length v := by
  refine ⟨by simp [matMem], fun j hj => ?_⟩
  simp only [matMem]
  rw [List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left]

theorem tbl_eq_flatMap (f : ℕ → ℕ) : ∀ N, tbl N f = (List.range N).flatMap fun n => [(f n : ℤ)]
  | 0 => rfl
  | N + 1 => by
    rw [List.range_succ, List.flatMap_append, ← tbl_eq_flatMap f N]
    simp [tbl, encL, List.range_succ]

/-! ### The position table of the comparator -/

/-- Entry `n`, over `[r, aC, aG, 12r, N, n]`. -/
def posB : LProg :=
  .bind .le (V 5) (V 0) (.ite (V 6)
    (.bind .add (V 2) (V 5) (.hget (V 7) (.out (V 8))))
    (.bind .mul (L 3) (V 0) (.bind .add (V 7) (L 2) (.bind .le (V 5) (V 8) (.ite (V 9)
      (.bind .add (V 0) (L 1) (.bind .sub (V 5) (V 10) (.bind .add (V 1) (V 11) (.hget (V 12) (.out (V 13))))))
      (.bind .mul (L 2) (V 0) (.bind .add (V 10) (L 1) (.bind .sub (V 5) (V 11) (.bind .add (V 2) (V 12)
        (.hget (V 13) (.out (V 14))))))))))))

/-- **The table of `ρ ∘ cmpPos cw`**, over `[r, aC, aG]`. -/
def posP : LProg := .bind .mul (L 12) (V 0) (.bind .add (V 3) (L 14) (.loop (V 4) posB))

section Pos

variable {X : Type} [Fintype X] [DecidableEq X] (r : ℕ) (cw : Fin (2 * r + 5) ↪ X) (ρ : Wg X r → ℕ)
  (aC aG : ℕ)

theorem posB_spec {m : Mem} {n : ℕ} (hn : n < 12 * r + 14) (hC : HeapAt m aC (tblC cw ρ))
    (hG : HeapAt m aG (tblG ρ)) :
    posB.run [(r : ℤ), aC, aG, 12 * (r : ℤ), 12 * (r : ℤ) + 14, n] m =
      ⟨m.buf ++ [(ρ (cmpPos cw n) : ℤ)], m.heap⟩ ∧
    posB.work [(r : ℤ), aC, aG, 12 * (r : ℤ), 12 * (r : ℤ) + 14, n] m ≤ 22 ∧
    ∀ Z : ℕ, m.heap.length < 2 ^ Z → m.buf.length + 1 < 2 ^ Z →
      posB.Fits Z [(r : ℤ), aC, aG, 12 * (r : ℤ), 12 * (r : ℤ) + 14, n] m := by
  have lG := hG.1
  rw [length_tblG] at lG
  unfold nW at lG
  by_cases h1 : n ≤ r
  · obtain ⟨a1, g1⟩ := readT hG (j := n) (by rw [length_tblG]; unfold nW; omega)
      (getD_tblG ρ (by unfold nW; omega))
    have t : ((aG : ℤ) + (n : ℤ)).toNat = aG + n := by omega
    have c1 : (n : ℤ) ≤ r := by omega
    rw [cmpPos_le h1]
    simp only [posB, LProg.run, LProg.work, LProg.Fits, ev_V, ev_L, Op.app, List.cons_append,
      List.nil_append, List.getD_cons_succ, List.getD_cons_zero, c1, ite_true, t, g1]
    refine ⟨by simp, by simp, fun Z hH hb => ?_⟩
    have hZ0 : Z ≠ 0 := by rintro rfl; simp at hH; omega
    simp
    omega
  · by_cases h2 : n ≤ 3 * r + 2
    · obtain ⟨a1, g1⟩ := readT hC (j := n - (r + 1)) (by rw [length_tblC]; omega)
        (getD_tblC cw ρ (by omega))
      have t : ((aC : ℤ) + ((n : ℤ) - ((r : ℤ) + 1))).toNat = aC + (n - (r + 1)) := by omega
      have c1 : ¬ (n : ℤ) ≤ r := by omega
      have c2 : (n : ℤ) ≤ 3 * (r : ℤ) + 2 := by omega
      rw [cmpPos_mid (by omega) h2]
      simp only [posB, LProg.run, LProg.work, LProg.Fits, ev_V, ev_L, Op.app, List.cons_append,
        List.nil_append, List.getD_cons_succ, List.getD_cons_zero, c1, c2, ite_true, ite_false, t, g1]
      refine ⟨by simp, by simp, fun Z hH hb => ?_⟩
      have hZ0 : Z ≠ 0 := by rintro rfl; simp at hH; omega
      simp
      omega
    · obtain ⟨a1, g1⟩ := readT hG (j := n - (2 * r + 1)) (by rw [length_tblG]; unfold nW; omega)
        (getD_tblG ρ (by unfold nW; omega))
      have t : ((aG : ℤ) + ((n : ℤ) - (2 * (r : ℤ) + 1))).toNat = aG + (n - (2 * r + 1)) := by omega
      have c1 : ¬ (n : ℤ) ≤ r := by omega
      have c2 : ¬ (n : ℤ) ≤ 3 * (r : ℤ) + 2 := by omega
      rw [cmpPos_hi (by omega) hn]
      simp only [posB, LProg.run, LProg.work, LProg.Fits, ev_V, ev_L, Op.app, List.cons_append,
        List.nil_append, List.getD_cons_succ, List.getD_cons_zero, c1, c2, ite_false, t, g1]
      refine ⟨by simp, by simp, fun Z hH hb => ?_⟩
      have hZ0 : Z ≠ 0 := by rintro rfl; simp at hH; omega
      simp
      omega

theorem posBTw : IsTwin posB 6
    (fun ys m => ∃ n < 12 * r + 14, ys = [(r : ℤ), aC, aG, 12 * (r : ℤ), 12 * (r : ℤ) + 14, n] ∧
      HeapAt m aC (tblC cw ρ) ∧ HeapAt m aG (tblG ρ))
    (fun ys _ => [(ρ (cmpPos cw (ys.getD 5 0).toNat) : ℤ)]) (fun _ => 22) (fun _ => 14) := by
  refine isTwin_of (by simp [posB, LProg.WS, Atom.WS]) ?_ ?_ ?_ (fun _ => by simp [posB, LProg.lmax, Atom.lmax])
  · rintro _ m - ⟨n, hn, rfl, hC, hG⟩
    simp [(posB_spec r cw ρ aC aG hn hC hG).1]
  · rintro _ m - ⟨n, hn, rfl, hC, hG⟩
    exact (posB_spec r cw ρ aC aG hn hC hG).2.1
  · rintro Z _ m - ⟨n, hn, rfl, hC, hG⟩ - - hM hb -
    exact (posB_spec r cw ρ aC aG hn hC hG).2.2 Z hM.2.2.2 (by omega)

theorem posTw : IsTwin posP 3 (fun xs m => xs = [(r : ℤ), aC, aG] ∧ HeapAt m aC (tblC cw ρ) ∧
      HeapAt m aG (tblG ρ))
    (fun _ _ => tbl (12 * r + 14) (ρ ∘ cmpPos cw)) (fun _ => 340 * (r + 1)) (fun _ => 14) := by
  have hL := (IsTwin.loop (posBTw r cw ρ aC aG) (V 4) (show 4 < 5 by omega) (fun _ => 12 * r + 14)
    (fun _ => 22) (pre := fun xs m => xs = [(r : ℤ), aC, aG, 12 * (r : ℤ), 12 * (r : ℤ) + 14] ∧
      HeapAt m aC (tblC cw ρ) ∧ HeapAt m aG (tblG ρ))
    (fun xs _ _ hp => by rw [hp.1]; simp; omega)
    (fun xs _ n _ hp hn => ⟨n, hn, by rw [hp.1]; simp, hp.2⟩)
    (fun _ _ _ _ hp _ => ⟨hp.1, HeapAt.run hp.2.1 _ _, HeapAt.run hp.2.2 _ _⟩)
    (fun _ _ _ _ _ _ => le_refl _) (fun _ => 14) (fun _ _ _ _ _ _ => le_refl _))
  have h2 := hL.bind .add (a := V 3) (b := L 14) (ws_V (by norm_num)) ws_L
    (pre := fun xs m => xs = [(r : ℤ), aC, aG, 12 * (r : ℤ)] ∧ HeapAt m aC (tblC cw ρ) ∧
      HeapAt m aG (tblG ρ))
    (fun xs _ _ hp => ⟨by rw [hp.1]; simp [Op.app], hp.2⟩) (fun _ => 1 + (2 + (12 * r + 14) * 24))
    (fun _ => 14) (fun _ _ _ _ => le_refl _)
    (fun Z xs _ _ hp hB _ _ hb _ => ⟨by rw [hp.1]; simp [Op.app]; omega, hB⟩)
  refine (h2.bind .mul (a := L 12) (b := V 0) ws_L (ws_V (by norm_num))
    (fun xs _ _ hp => ⟨by rw [hp.1]; simp [Op.app], hp.2⟩) (fun _ => 340 * (r + 1)) (fun _ => 14)
    (fun _ _ _ _ => by omega)
    (fun Z xs _ _ hp hB _ _ hb _ => ⟨by rw [hp.1]; simp [Op.app]; omega, hB⟩)).mono (fun _ _ _ h => h)
    ?_ (fun _ => le_refl _) (fun _ => le_refl _)
  rintro _ m - ⟨rfl, -⟩
  rw [tbl_eq_flatMap]
  apply List.flatMap_congr
  intro n _
  simp [Op.app]

end Pos

end TwinRC

end LinearQuerySynthesis

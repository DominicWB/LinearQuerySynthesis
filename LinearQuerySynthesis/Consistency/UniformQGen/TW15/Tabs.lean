import LinearQuerySynthesis.Consistency.UniformQGen.TW15.Vals2
import LinearQuerySynthesis.Consistency.UniformQGen.TW15.Gen
import LinearQuerySynthesis.Consistency.UniformQGen.TW15.Chain
import LinearQuerySynthesis.Consistency.UniformQGen.TwinNum.IfaceP

set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

/-!
* `atS_twin`: the scalars `[νA flag, base, r]` (from TwinNum's `prmV_twin`, proved in `IfaceP`: `K₁`,
  `rCh`, `card (WRE n p 0)`, `card TPoolX`).
* `tC_twin`, `tG_twin`, `tW_twin`: TwinRC's `tblC`, `tblG` of the round at `ρ = νA ∘ gψ`, and the work
  wires of the Bennett circuit, each a run `List.range'` read off the scalars.
-/

namespace LinearQuerySynthesis.Refined.RS.GenA2

namespace TW15

open IBC IBC.LP Elem Elem.GenQ PrepG CoefG
open TwinRC hiding V L emit run_emit work_emit fits_emit_iff isTwin_of ev_V ev_L length_encPr ws_emit lmaxL lmax_emit HeapAt.mono HeapAt.run
open IBC.LP.TW15 (emit run_emit work_emit fits_emit_iff isTwin_of V L ev_V ev_L ws_emit lmaxL lmax_emit
  chainP chainEnv chainOK chainCost ChainWS chain_tw stepV Stq IsTwin.exP heapAt_new heapAt_old HeapAt.run
  HeapAt.mono rangeP range_tw)

noncomputable section

/-! ### The scalars -/

/-- `[νA flag, base, r]`. -/
def atSv (n p : ℕ) : List ℤ := [((2 * Prm.K₁ n p + 1 : ℕ) : ℤ), (baseN n p : ℤ), (rCh n p : ℤ)]

theorem prmV_length (n p : ℕ) : (prmV n p).length = 28 := by
  simp [prmV, encL, stPoolParts]

theorem prmV_get (n p : ℕ) : (prmV n p).getD 2 0 = (Prm.K₁ n p : ℤ) ∧ (prmV n p).getD 6 0 = (rCh n p : ℤ) ∧
    (prmV n p).getD 12 0 = (cWn n p : ℤ) ∧ (prmV n p).getD 13 0 = (cTn n p : ℤ) := ⟨rfl, rfl, rfl, rfl⟩

/-- The steps over `[n, p, 28, a + 28, a]`: read `K₁, r, card WRE, card TPool`; `2 K₁ + 1`; the base. -/
def sL : List Stq :=
  [(some .add, V 4, L 2), (none, V 5, L 0), (some .add, V 4, L 6), (none, V 7, L 0),
    (some .add, V 4, L 12), (none, V 9, L 0), (some .add, V 4, L 13), (none, V 11, L 0),
    (some .mul, L 2, V 6), (some .add, V 13, L 1),
    (some .mul, L 207, V 8), (some .mul, L 179, V 6), (some .add, V 15, V 16), (some .add, V 17, L 778),
    (some .add, V 10, V 12), (some .sub, V 19, V 18)]

/-- The body after the copy of `prmV`. -/
def atSB : LProg := chainP sL (emit [V 14, V 20, V 8])

section S

variable (n p : ℕ)

theorem sL_env (m : Mem) (a : ℕ) (h : HeapAt m a (prmV n p)) :
    chainEnv m sL [(n : ℤ), (p : ℤ), 28, ((a + 28 : ℕ) : ℤ), (a : ℤ)] =
      [(n : ℤ), (p : ℤ), 28, ((a + 28 : ℕ) : ℤ), (a : ℤ), (a : ℤ) + 2, (Prm.K₁ n p : ℤ), (a : ℤ) + 6,
        (rCh n p : ℤ), (a : ℤ) + 12, (cWn n p : ℤ), (a : ℤ) + 13, (cTn n p : ℤ),
        2 * (Prm.K₁ n p : ℤ), 2 * (Prm.K₁ n p : ℤ) + 1, 207 * (rCh n p : ℤ), 179 * (Prm.K₁ n p : ℤ),
        207 * (rCh n p : ℤ) + 179 * (Prm.K₁ n p : ℤ), 207 * (rCh n p : ℤ) + 179 * (Prm.K₁ n p : ℤ) + 778,
        (cWn n p : ℤ) + (cTn n p : ℤ),
        (cWn n p : ℤ) + (cTn n p : ℤ) - (207 * (rCh n p : ℤ) + 179 * (Prm.K₁ n p : ℤ) + 778)] := by
  obtain ⟨g2, g6, g12, g13⟩ := prmV_get n p
  have hl := prmV_length n p
  have r2 : m.heap.getD (((a : ℤ) + 2).toNat) 0 = (Prm.K₁ n p : ℤ) := by
    rw [show ((a : ℤ) + 2).toNat = a + 2 by omega, h.2 2 (by omega), g2]
  have r6 : m.heap.getD (((a : ℤ) + 6).toNat) 0 = (rCh n p : ℤ) := by
    rw [show ((a : ℤ) + 6).toNat = a + 6 by omega, h.2 6 (by omega), g6]
  have r12 : m.heap.getD (((a : ℤ) + 12).toNat) 0 = (cWn n p : ℤ) := by
    rw [show ((a : ℤ) + 12).toNat = a + 12 by omega, h.2 12 (by omega), g12]
  have r13 : m.heap.getD (((a : ℤ) + 13).toNat) 0 = (cTn n p : ℤ) := by
    rw [show ((a : ℤ) + 13).toNat = a + 13 by omega, h.2 13 (by omega), g13]
  simp only [sL, chainEnv, stepV, ev_V, ev_L, Op.app, List.cons_append, List.nil_append,
    List.getD_cons_succ, List.getD_cons_zero, r2, r6, r12, r13]

theorem base_int : (cWn n p : ℤ) + (cTn n p : ℤ) - (207 * (rCh n p : ℤ) + 179 * (Prm.K₁ n p : ℤ) + 778) =
    (baseN n p : ℤ) := by
  have := base_add n p
  omega

theorem atSB_tw (a : ℕ) : IsTwin atSB 5
    (fun ys m => ys = [(n : ℤ), (p : ℤ), 28, ((a + 28 : ℕ) : ℤ), (a : ℤ)] ∧ HeapAt m a (prmV n p))
    (fun _ _ => atSv n p) (fun _ => 60) (fun _ => 1048576 * (n + p + 1)) := by
  have hE := emit_tw (k := 21) (pre := fun _ _ => True) [V 14, V 20, V 8] (by simp [Atom.WS])
    (1048576 * (n + p + 1)) (by simp [lmaxL, Atom.lmax])
  have hc := chain_tw sL (k := 5) (pre := fun ys m => ys = [(n : ℤ), (p : ℤ), 28, ((a + 28 : ℕ) : ℤ), (a : ℤ)] ∧
      HeapAt m a (prmV n p)) hE (by simp [ChainWS, sL, Atom.WS]) (fun _ _ _ _ => trivial)
    (fun _ => 60) (fun _ => 1048576 * (n + p + 1)) (fun xs m _ _ => by simp [sL, chainCost])
    (fun Z xs m _ ⟨hx, h⟩ hB _ hM _ _ => ?_)
  · refine hc.mono (fun _ _ _ h => h) (fun xs m _ ⟨hx, h⟩ => ?_) (fun _ => le_refl _) (fun _ => le_refl _)
    rw [hx, sL_env n p m a h]
    simp only [List.map_cons, List.map_nil, ev_V, List.getD_cons_succ, List.getD_cons_zero, atSv]
    rw [base_int]
    push_cast
    rfl
  · subst hx
    have hl := prmV_length n p
    obtain ⟨g2, g6, g12, g13⟩ := prmV_get n p
    have hH := h.1
    have hM4 := hM.2.2.2
    have hb := cWT_le n p
    have hg := cTn_ge n p
    have hf := flag_lt n p
    have hz : cWn n p + cTn n p < 2 ^ Z := lt_of_le_of_lt (hb.trans hB) Nat.lt_two_pow_self
    rw [sL_env n p m a h]
    refine ⟨?_, ?_, hB⟩
    · have r2 : m.heap.getD (((a : ℤ) + 2).toNat) 0 = (Prm.K₁ n p : ℤ) := by
        rw [show ((a : ℤ) + 2).toNat = a + 2 by omega, h.2 2 (by omega), g2]
      have r6 : m.heap.getD (((a : ℤ) + 6).toNat) 0 = (rCh n p : ℤ) := by
        rw [show ((a : ℤ) + 6).toNat = a + 6 by omega, h.2 6 (by omega), g6]
      have r12 : m.heap.getD (((a : ℤ) + 12).toNat) 0 = (cWn n p : ℤ) := by
        rw [show ((a : ℤ) + 12).toNat = a + 12 by omega, h.2 12 (by omega), g12]
      have r13 : m.heap.getD (((a : ℤ) + 13).toNat) 0 = (cTn n p : ℤ) := by
        rw [show ((a : ℤ) + 13).toNat = a + 13 by omega, h.2 13 (by omega), g13]
      simp only [sL, chainOK, ev_V, ev_L, Op.app, List.cons_append, List.nil_append,
        List.getD_cons_succ, List.getD_cons_zero, r2, r6, r12, r13]
      rw [hl] at hH
      simp only [and_true]
      refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
        by omega, by omega, by omega, by omega, by omega, by omega⟩
    · intro v hv
      simp only [List.drop, List.mem_cons, List.mem_nil_iff, or_false] at hv
      omega

end S

/-! ### The scalars twin -/

theorem poly_le (C₀ K j m c : ℕ) (hm : 1 ≤ m) (hc : c ≤ K * m) :
    C₀ * m ^ j + c ≤ (C₀ + K) * m ^ (j + 1) := by
  have h1 : m ^ j ≤ m ^ (j + 1) := Nat.pow_le_pow_right hm (by omega)
  have h2 : m ≤ m ^ (j + 1) := by
    calc m = m ^ 1 := (pow_one m).symm
      _ ≤ m ^ (j + 1) := Nat.pow_le_pow_right hm (by omega)
  have h3 : C₀ * m ^ j ≤ C₀ * m ^ (j + 1) := Nat.mul_le_mul_left _ h1
  have h4 : K * m ≤ K * m ^ (j + 1) := Nat.mul_le_mul_left _ h2
  rw [Nat.add_mul]; omega

/-- The scalars program, from a twin `T₀` of `prmV`. -/
def atSP (T₀ : LProg) : LProg := matP 2 (shiftP T₀ 2 1) atSB

/-- The twin facts of `prmV` (the shape of TwinNum's `prmV_twin`). -/
def PrmTw (T₀ : LProg) (C₀ j₀ : ℕ) : Prop :=
  ∀ n p : ℕ, IsTwin T₀ 2 (fun xs _ => xs = [(n : ℤ), (p : ℤ)]) (fun _ _ => prmV n p)
    (fun _ => C₀ * (n + p + 1) ^ j₀) (fun _ => C₀ * (n + p + 1))

theorem atS_tw {T₀ : LProg} {C₀ j₀ : ℕ} (h₀ : PrmTw T₀ C₀ j₀) (n p : ℕ) :
    IsTwin (atSP T₀) 2 (fun xs _ => xs = [(n : ℤ), (p : ℤ)]) (fun _ _ => atSv n p)
      (fun _ => (C₀ + 1048576) * (n + p + 1) ^ (j₀ + 1)) (fun _ => (C₀ + 1048576) * (n + p + 1)) := by
  have hb := IsTwin.exP (pre := fun (a : ℕ) ys m => ys = [(n : ℤ), (p : ℤ), 28, ((a + 28 : ℕ) : ℤ), (a : ℤ)] ∧
    HeapAt m a (prmV n p)) (atSB_tw n p 0).ws (fun a => atSB_tw n p a)
  refine (IsTwin.mat (h₀ n p) hb ?_ _ _ ?_ ?_).mono (fun _ _ _ h => h) (fun _ _ _ _ => rfl)
    (fun _ => le_refl _) (fun _ => le_refl _)
  · rintro xs m - rfl
    refine ⟨(T₀.run [(n : ℤ), (p : ℤ)] m).heap.length, ?_, heapAt_new _ _ _⟩
    simp [matEnv, prmV_length]
  · rintro xs m - -
    rw [prmV_length]
    have := poly_le C₀ 1048576 j₀ (n + p + 1) (7 * 28 + 60 + 10) (by omega) (by omega)
    omega
  · rintro xs m - -
    exact ⟨Nat.mul_le_mul_right _ (by omega), Nat.mul_le_mul_right _ (by omega)⟩

/-- **The scalars `[νA flag, base, r]`**, in `NPTwin` form (from TwinNum's proved `prmV_twin`). -/
theorem atS_twin : NPTwin atSv := by
  obtain ⟨T₀, C₀, j₀, h₀⟩ := prmV_twin
  exact ⟨atSP T₀, C₀ + 1048576, j₀ + 1, atS_tw h₀⟩

/-! ### Reading the scalars -/

/-- Read `[flag, base, r]` at the address held at level `al`, from depth `d`. -/
def rdL (al d : ℕ) : List Stq :=
  [(none, V al, L 0), (some .add, V al, L 1), (none, V (d + 1), L 0), (some .add, V al, L 2),
    (none, V (d + 3), L 0)]

theorem rd_facts (n p : ℕ) (m : Mem) (a : ℕ) (h : HeapAt m a (atSv n p)) :
    m.heap.getD ((a : ℤ).toNat) 0 = ((2 * Prm.K₁ n p + 1 : ℕ) : ℤ) ∧
    m.heap.getD (((a : ℤ) + 1).toNat) 0 = (baseN n p : ℤ) ∧
    m.heap.getD (((a : ℤ) + 2).toNat) 0 = (rCh n p : ℤ) ∧ a + 3 ≤ m.heap.length := by
  have hl : (atSv n p).length = 3 := rfl
  refine ⟨?_, ?_, ?_, by have := h.1; omega⟩
  · rw [show ((a : ℤ)).toNat = a + 0 by omega, h.2 0 (by omega)]; rfl
  · rw [show ((a : ℤ) + 1).toNat = a + 1 by omega, h.2 1 (by omega)]; rfl
  · rw [show ((a : ℤ) + 2).toNat = a + 2 by omega, h.2 2 (by omega)]; rfl

/-- The environment of a table body before its runs. -/
def E5 (n p a : ℕ) : List ℤ :=
  [(n : ℤ), (p : ℤ), 3, ((a + 3 : ℕ) : ℤ), (a : ℤ), ((2 * Prm.K₁ n p + 1 : ℕ) : ℤ), (a : ℤ) + 1,
    (baseN n p : ℤ), (a : ℤ) + 2, (rCh n p : ℤ)]

theorem rd5_env (n p : ℕ) (m : Mem) (a : ℕ) (h : HeapAt m a (atSv n p)) (L' : List Stq) :
    chainEnv m (rdL 4 5 ++ L') [(n : ℤ), (p : ℤ), 3, ((a + 3 : ℕ) : ℤ), (a : ℤ)] = chainEnv m L' (E5 n p a) := by
  obtain ⟨r0, r1, r2, -⟩ := rd_facts n p m a h
  rw [IBC.LP.TW15.chainEnv_append]
  congr 1
  simp only [rdL, chainEnv, stepV, ev_V, ev_L, Op.app, List.cons_append, List.nil_append,
    List.getD_cons_succ, List.getD_cons_zero, r0, r1, r2, E5]

theorem rd5_ok (n p : ℕ) (m : Mem) (a Z : ℕ) (h : HeapAt m a (atSv n p)) (hZ : m.heap.length < 2 ^ Z)
    (L' : List Stq) (hL : chainOK Z m L' (E5 n p a)) :
    chainOK Z m (rdL 4 5 ++ L') [(n : ℤ), (p : ℤ), 3, ((a + 3 : ℕ) : ℤ), (a : ℤ)] := by
  obtain ⟨r0, r1, r2, hh⟩ := rd_facts n p m a h
  refine IBC.LP.TW15.chainOK_append m _ _ _ ?_ ?_
  · simp only [rdL, chainOK, ev_V, ev_L, Op.app, List.cons_append, List.nil_append,
      List.getD_cons_succ, List.getD_cons_zero, r0, r1, and_true]
    refine ⟨by omega, by omega, by omega, by omega, by omega⟩
  · have e : chainEnv m (rdL 4 5) [(n : ℤ), (p : ℤ), 3, ((a + 3 : ℕ) : ℤ), (a : ℤ)] = E5 n p a := by
      have := rd5_env n p m a h []
      simpa [chainEnv] using this
    rw [e]; exact hL


/-! ### The tables -/

theorem pow_ge (m j : ℕ) (hm : 1 ≤ m) : m ≤ m ^ (j + 1) := by
  calc m = m ^ 1 := (pow_one m).symm
    _ ≤ m ^ (j + 1) := Nat.pow_le_pow_right hm (by omega)

/-- A table body after the copy of the scalars, merged over the address. -/
theorem tab_mat {T₀ body : LProg} {C₀ j₀ : ℕ} (h₀ : PrmTw T₀ C₀ j₀) (n p : ℕ) (v : List ℤ)
    (hb : ∀ a : ℕ, IsTwin body 5 (fun ys m => ys = [(n : ℤ), (p : ℤ), 3, ((a + 3 : ℕ) : ℤ), (a : ℤ)] ∧
      HeapAt m a (atSv n p)) (fun _ _ => v) (fun _ => 8000 * (n + p + 1)) (fun _ => 1048576 * (n + p + 1))) :
    IsTwin (matP 2 (shiftP (atSP T₀) 2 1) body) 2 (fun xs _ => xs = [(n : ℤ), (p : ℤ)]) (fun _ _ => v)
      (fun _ => (C₀ + 2097152) * (n + p + 1) ^ (j₀ + 1)) (fun _ => (C₀ + 2097152) * (n + p + 1)) := by
  have hb' := IsTwin.exP (pre := fun (a : ℕ) ys m => ys = [(n : ℤ), (p : ℤ), 3, ((a + 3 : ℕ) : ℤ), (a : ℤ)] ∧
    HeapAt m a (atSv n p)) (hb 0).ws hb
  refine (IsTwin.mat (atS_tw h₀ n p) hb' ?_ _ _ ?_ ?_).mono (fun _ _ _ h => h) (fun _ _ _ _ => rfl)
    (fun _ => le_refl _) (fun _ => le_refl _)
  · rintro xs m - rfl
    exact ⟨((atSP T₀).run [(n : ℤ), (p : ℤ)] m).heap.length, rfl, heapAt_new _ _ _⟩
  · rintro xs m - -
    have h1 := pow_ge (n + p + 1) j₀ (by omega)
    simp only [atSv, List.length_cons, List.length_nil]
    have e : (C₀ + 2097152) * (n + p + 1) ^ (j₀ + 1) =
        (C₀ + 1048576) * (n + p + 1) ^ (j₀ + 1) + 1048576 * (n + p + 1) ^ (j₀ + 1) := by ring
    rw [e]
    omega
  · rintro xs m - -
    exact ⟨Nat.mul_le_mul_right _ (by omega), Nat.mul_le_mul_right _ (by omega)⟩

/-- Steps after the read: `10 r`, `10 r + 13`. -/
def gL' : List Stq := [(some .mul, L 10, V 9), (some .add, V 10, L 13)]

/-- The workspace table: `base, …, base + 10 r + 12`. -/
def tGB : LProg := chainP (rdL 4 5 ++ gL') (rangeP.call 2 12 [V 7, V 11])

theorem tGB_tw (n p a : ℕ) : IsTwin tGB 5 (fun ys m => ys = [(n : ℤ), (p : ℤ), 3, ((a + 3 : ℕ) : ℤ), (a : ℤ)] ∧
      HeapAt m a (atSv n p)) (fun _ _ => tblG (νA n p ∘ ⇑(PrepG.gψ (atGw (rCh n p)))))
      (fun _ => 8000 * (n + p + 1)) (fun _ => 1048576 * (n + p + 1)) := by
  have hr := (prm_le n p).2.2.2.2.2
  have hb := cWT_le n p
  have hba := base_add n p
  have hR := range_tw (baseN n p) (10 * rCh n p + 13) (1048576 * (n + p + 1)) (by omega)
  have hC := hR.callT (d := 12) (args := [V 7, V 11]) rfl (by simp [Atom.WS])
    (fun ys _ => ys = E5 n p a ++ [10 * (rCh n p : ℤ), 10 * (rCh n p : ℤ) + 13])
    (fun ys _ _ hy => by
      subst hy
      simp only [argVals, E5, List.map_cons, List.map_nil, ev_V, List.cons_append, List.nil_append,
        List.getD_cons_succ, List.getD_cons_zero, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat])
    (fun _ => 5 * (10 * rCh n p + 13) + 2)
    (fun _ => 1048576 * (n + p + 1)) (fun _ _ _ _ => le_refl _)
    (fun Z _ _ _ _ hB => ⟨hB, by simp [Atom.Lit]⟩)
  refine (chain_tw (rdL 4 5 ++ gL') hC (by simp [ChainWS, rdL, gL', Atom.WS]) ?_ _ _ ?_ ?_).mono
    (fun _ _ _ h => h) (fun _ _ _ _ => (tG_eq n p).symm) (fun _ => le_refl _) (fun _ => le_refl _)
  · rintro xs m - ⟨rfl, h⟩
    rw [rd5_env n p m a h]
    simp only [gL', chainEnv, stepV, Op.app, E5, ev_V, ev_L, List.cons_append, List.nil_append,
      List.getD_cons_succ, List.getD_cons_zero]
  · rintro xs m - -
    simp only [rdL, gL', chainCost, List.cons_append, List.nil_append]
    omega
  · rintro Z xs m - ⟨rfl, h⟩ hB - hM - -
    have hz : 1048576 * (n + p + 1) < 2 ^ Z := lt_of_le_of_lt hB Nat.lt_two_pow_self
    have hh := (rd_facts n p m a h).2.2.2
    have hM4 := hM.2.2.2
    refine ⟨rd5_ok n p m a Z h hM4 _ ?_, ?_, hB⟩
    · simp only [gL', chainOK, ev_V, ev_L, Op.app, E5, List.cons_append, List.nil_append,
        List.getD_cons_succ, List.getD_cons_zero, and_true]
      refine ⟨by omega, by omega⟩
    · rw [rd5_env n p m a h]
      intro v hv
      simp only [gL', chainEnv, stepV, Op.app, E5, ev_V, ev_L, List.cons_append, List.nil_append,
        List.getD_cons_succ, List.getD_cons_zero, List.drop, List.mem_cons, List.mem_nil_iff, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

/-- **The round's workspace table** `tblG (νA ∘ gψ)`, in `NPTwin` form. -/
theorem tG_twin : NPTwin fun n p => tblG (νA n p ∘ ⇑(PrepG.gψ (atGw (rCh n p)))) := by
  obtain ⟨T₀, C₀, j₀, h₀⟩ := prmV_twin
  exact ⟨matP 2 (shiftP (atSP T₀) 2 1) tGB, C₀ + 2097152, j₀ + 1,
    fun n p => tab_mat h₀ n p _ (fun a => tGB_tw n p a)⟩

/-- Steps after the read: `12 r`, `base + 12 r`, `base + 12 r + 18`, `4 r`, `4 r + 18`. -/
def wL' : List Stq :=
  [(some .mul, L 12, V 9), (some .add, V 7, V 10), (some .add, V 11, L 18), (some .mul, L 4, V 9),
    (some .add, V 13, L 18)]

/-- The work wires of the Bennett circuit: `base + 12 r + 18, …`. -/
def tWB : LProg := chainP (rdL 4 5 ++ wL') (rangeP.call 2 15 [V 12, V 14])

theorem tWB_tw (n p a : ℕ) : IsTwin tWB 5 (fun ys m => ys = [(n : ℤ), (p : ℤ), 3, ((a + 3 : ℕ) : ℤ), (a : ℤ)] ∧
      HeapAt m a (atSv n p)) (fun _ _ => encL (List.ofFn fun g : Fin (gAt (rCh n p)) => νA n p (atWork (rCh n p) g)))
      (fun _ => 8000 * (n + p + 1)) (fun _ => 1048576 * (n + p + 1)) := by
  have hr := (prm_le n p).2.2.2.2.2
  have hb := cWT_le n p
  have hba := base_add n p
  have hR := range_tw (baseN n p + 12 * rCh n p + 18) (4 * rCh n p + 18) (1048576 * (n + p + 1)) (by omega)
  have hC := hR.callT (d := 15) (args := [V 12, V 14]) rfl (by simp [Atom.WS])
    (fun ys _ => ys = E5 n p a ++ [12 * (rCh n p : ℤ), (baseN n p : ℤ) + 12 * (rCh n p : ℤ),
      (baseN n p : ℤ) + 12 * (rCh n p : ℤ) + 18, 4 * (rCh n p : ℤ), 4 * (rCh n p : ℤ) + 18])
    (fun ys _ _ hy => by
      subst hy
      simp only [argVals, E5, List.map_cons, List.map_nil, ev_V, List.cons_append, List.nil_append,
        List.getD_cons_succ, List.getD_cons_zero, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat])
    (fun _ => 5 * (4 * rCh n p + 18) + 2) (fun _ => 1048576 * (n + p + 1)) (fun _ _ _ _ => le_refl _)
    (fun Z _ _ _ _ hB => ⟨hB, by simp [Atom.Lit]⟩)
  refine (chain_tw (rdL 4 5 ++ wL') hC (by simp [ChainWS, rdL, wL', Atom.WS]) ?_ _ _ ?_ ?_).mono
    (fun _ _ _ h => h) (fun _ _ _ _ => ?_) (fun _ => le_refl _) (fun _ => le_refl _)
  · rintro xs m - ⟨rfl, h⟩
    rw [rd5_env n p m a h]
    simp only [wL', chainEnv, stepV, Op.app, E5, ev_V, ev_L, List.cons_append, List.nil_append,
      List.getD_cons_succ, List.getD_cons_zero]
  · rintro xs m - -
    simp only [rdL, wL', chainCost, List.cons_append, List.nil_append]
    omega
  · rintro Z xs m - ⟨rfl, h⟩ hB - hM - -
    have hz : 1048576 * (n + p + 1) < 2 ^ Z := lt_of_le_of_lt hB Nat.lt_two_pow_self
    have hh := (rd_facts n p m a h).2.2.2
    have hM4 := hM.2.2.2
    refine ⟨rd5_ok n p m a Z h hM4 _ ?_, ?_, hB⟩
    · simp only [wL', chainOK, ev_V, ev_L, Op.app, E5, List.cons_append, List.nil_append,
        List.getD_cons_succ, List.getD_cons_zero, and_true]
      refine ⟨by omega, by omega, by omega, by omega, by omega⟩
    · rw [rd5_env n p m a h]
      intro v hv
      simp only [wL', chainEnv, stepV, Op.app, E5, ev_V, ev_L, List.cons_append, List.nil_append,
        List.getD_cons_succ, List.getD_cons_zero, List.drop, List.mem_cons, List.mem_nil_iff, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · rw [tW_eq, Nat.add_assoc]

/-- **The work wires of the Bennett circuit**, in `NPTwin` form. -/
theorem tW_twin : NPTwin fun n p => encL (List.ofFn fun g : Fin (gAt (rCh n p)) => νA n p (atWork (rCh n p) g)) := by
  obtain ⟨T₀, C₀, j₀, h₀⟩ := prmV_twin
  exact ⟨matP 2 (shiftP (atSP T₀) 2 1) tWB, C₀ + 2097152, j₀ + 1,
    fun n p => tab_mat h₀ n p _ (fun a => tWB_tw n p a)⟩

/-- Steps after the read: `10 r`, `base + 10 r`, `base + 10 r + 14`, `2 r`, `2 r + 4`, `base + 10 r + 13`. -/
def cL' : List Stq :=
  [(some .mul, L 10, V 9), (some .add, V 7, V 10), (some .add, V 11, L 14), (some .mul, L 2, V 9),
    (some .add, V 13, L 4), (some .add, V 11, L 13)]

/-- The record wires of the round: the outputs `base + 10 r + 14, …`, then the target. -/
def tCB : LProg := chainP (rdL 4 5 ++ cL') (.seq (rangeP.call 2 16 [V 12, V 14]) (.out (V 15)))

theorem tCB_tw (n p a : ℕ) : IsTwin tCB 5 (fun ys m => ys = [(n : ℤ), (p : ℤ), 3, ((a + 3 : ℕ) : ℤ), (a : ℤ)] ∧
      HeapAt m a (atSv n p))
      (fun _ _ => tblC (gcw (atGw (rCh n p)) (atOut (rCh n p)) (atTgt (rCh n p)) (at_hout (rCh n p))
        (at_ht (rCh n p)) (at_hot (rCh n p))) (νA n p ∘ ⇑(PrepG.gψ (atGw (rCh n p)))))
      (fun _ => 8000 * (n + p + 1)) (fun _ => 1048576 * (n + p + 1)) := by
  have hr := (prm_le n p).2.2.2.2.2
  have hb := cWT_le n p
  have hba := base_add n p
  set E16 := E5 n p a ++ [10 * (rCh n p : ℤ), (baseN n p : ℤ) + 10 * (rCh n p : ℤ),
      (baseN n p : ℤ) + 10 * (rCh n p : ℤ) + 14, 2 * (rCh n p : ℤ), 2 * (rCh n p : ℤ) + 4,
      (baseN n p : ℤ) + 10 * (rCh n p : ℤ) + 13] with hE16
  have hR := range_tw (baseN n p + 10 * rCh n p + 14) (2 * rCh n p + 4) (1048576 * (n + p + 1)) (by omega)
  have hC := hR.callT (d := 16) (args := [V 12, V 14]) rfl (by simp [Atom.WS]) (fun ys _ => ys = E16)
    (fun ys _ _ hy => by
      subst hy
      simp only [hE16, argVals, E5, List.map_cons, List.map_nil, ev_V, List.cons_append, List.nil_append,
        List.getD_cons_succ, List.getD_cons_zero, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat])
    (fun _ => 5 * (2 * rCh n p + 4) + 2) (fun _ => 1048576 * (n + p + 1)) (fun _ _ _ _ => le_refl _)
    (fun Z _ _ _ _ hB => ⟨hB, by simp [Atom.Lit]⟩)
  have hO := isTwin_out (k := 16) (pre := fun ys _ => ys = E16) (B := fun _ => 1048576 * (n + p + 1))
    (a := V 15) (show 15 < 16 by omega) (fun _ _ _ => trivial)
  have hS := hC.seq hO (fun _ _ _ h => h)
  refine (chain_tw (rdL 4 5 ++ cL') hS (by simp [ChainWS, rdL, cL', Atom.WS]) ?_ _ _ ?_ ?_).mono
    (fun _ _ _ h => h) (fun xs m _ ⟨hx, h⟩ => ?_) (fun _ => le_refl _) (fun _ => le_refl _)
  · rintro xs m - ⟨rfl, h⟩
    rw [rd5_env n p m a h, hE16]
    simp only [cL', chainEnv, stepV, Op.app, E5, ev_V, ev_L, List.cons_append, List.nil_append,
      List.getD_cons_succ, List.getD_cons_zero]
  · rintro xs m - -
    simp only [rdL, cL', chainCost, List.cons_append, List.nil_append]
    omega
  · rintro Z xs m - ⟨rfl, h⟩ hB - hM - -
    have hz : 1048576 * (n + p + 1) < 2 ^ Z := lt_of_le_of_lt hB Nat.lt_two_pow_self
    have hh := (rd_facts n p m a h).2.2.2
    have hM4 := hM.2.2.2
    refine ⟨rd5_ok n p m a Z h hM4 _ ?_, ?_, hB⟩
    · simp only [cL', chainOK, ev_V, ev_L, Op.app, E5, List.cons_append, List.nil_append,
        List.getD_cons_succ, List.getD_cons_zero, and_true]
      refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
    · rw [rd5_env n p m a h]
      intro v hv
      simp only [cL', chainEnv, stepV, Op.app, E5, ev_V, ev_L, List.cons_append, List.nil_append,
        List.getD_cons_succ, List.getD_cons_zero, List.drop, List.mem_cons, List.mem_nil_iff, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · subst hx
    rw [rd5_env n p m a h, tC_eq]
    simp only [cL', chainEnv, stepV, Op.app, E5, ev_V, ev_L, List.cons_append, List.nil_append,
      List.getD_cons_succ, List.getD_cons_zero, encL, List.map_append, List.map_cons, List.map_nil,
      Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, add_assoc]

/-- **The round's record table** `tblC (gcw …) (νA ∘ gψ)`, in `NPTwin` form. -/
theorem tC_twin : NPTwin fun n p => tblC (gcw (atGw (rCh n p)) (atOut (rCh n p)) (atTgt (rCh n p))
    (at_hout (rCh n p)) (at_ht (rCh n p)) (at_hot (rCh n p))) (νA n p ∘ ⇑(PrepG.gψ (atGw (rCh n p)))) := by
  obtain ⟨T₀, C₀, j₀, h₀⟩ := prmV_twin
  exact ⟨matP 2 (shiftP (atSP T₀) 2 1) tCB, C₀ + 2097152, j₀ + 1,
    fun n p => tab_mat h₀ n p _ (fun a => tCB_tw n p a)⟩

end

end TW15

end LinearQuerySynthesis.Refined.RS.GenA2

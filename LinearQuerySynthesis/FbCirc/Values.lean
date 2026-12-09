/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.FbCirc.Vars

/-!
# The values of the program of two stages, I: the blocks, the first selector, the masked scan

* `Fixes`: a fixed point of the program is a fixed point of each block (`fixes_of`).
* `stage1_fix`: the words of the first selector are the values of the stage program on its frame
  inputs (`SelC.Par.V`), so the stage theorems apply to them.
* `frameIn1`: the frame inputs are the numerators `16·V_{r, k+a}` (`FrameIn` for `D_X = 17·2^{e_V}`).
* `eq_val`, `w_val`: the masked scan; `scan_val`: entry `(p, c)` of the scanned matrix is the
  numerator of row `π(p)` of `V`, where `π = execPerm V` is the evaluator's permutation and the
  source row of every destination is read from the selector's destination words.
-/

open scoped Matrix Matrix.Norms.L2Operator

namespace LinearQuerySynthesis

namespace FbC

open SLC SLC.WExp Exec SelC
open SelC.Par (cmulE)

/-! ### General facts -/

theorem allRows_getD {k s : ℕ} (dflt : Fin k ⊕ Fin s) {r : ℕ} (hr : r < k + s) :
    (allRows k s).getD r dflt = finSumFinEquiv.symm ⟨r, hr⟩ := by
  have hl : r < (allRows k s).length := by simpa [allRows] using hr
  rw [List.getD_eq_getElem _ _ hl]
  by_cases hk : r < k
  · have : (allRows k s)[r] = Sum.inl ⟨r, hk⟩ := by
      simp only [allRows]
      rw [List.getElem_append_left (by simpa using hk)]
      simp
    rw [this]
    have e : (⟨r, hr⟩ : Fin (k + s)) = Fin.castAdd s ⟨r, hk⟩ := rfl
    rw [e, finSumFinEquiv_symm_apply_castAdd]
  · have : (allRows k s)[r] = Sum.inr ⟨r - k, by omega⟩ := by
      simp only [allRows]
      rw [List.getElem_append_right (by simpa using hk)]
      simp
    rw [this]
    have e : (⟨r, hr⟩ : Fin (k + s)) = Fin.natAdd k ⟨r - k, by omega⟩ := by ext; simp; omega
    rw [e, finSumFinEquiv_symm_apply_natAdd]

theorem fs_symm_natAdd {k s : ℕ} (a : Fin s) (h : k + a < k + s) :
    finSumFinEquiv.symm (⟨k + a, h⟩ : Fin (k + s)) = Sum.inr a := by
  have : (⟨k + a, h⟩ : Fin (k + s)) = Fin.natAdd k a := rfl
  rw [this, finSumFinEquiv_symm_apply_natAdd]

/-- The executable permutation on the position `p` is entry `p` of the stage list. -/
theorem permOfList_apply {k s : ℕ} {I : List (Fin k ⊕ Fin s)} (hI : I.Nodup)
    (dflt : Fin k ⊕ Fin s) (p : Fin (k + s)) :
    permOfList I (finSumFinEquiv.symm p) = (permList I).getD p dflt := by
  have h := permList_props hI
  unfold permOfList
  rw [dite_eq_left h]
  simp only [Equiv.trans_apply, Equiv.apply_symm_apply, List.Nodup.getEquivOfForallMemList_apply,
    finCongr_apply]
  rw [List.getD_eq_getElem _ _ (by rw [h.2.2]; exact p.2)]
  rfl

theorem IsFix.congr_t {es : List WExp} {G : ℕ → ℤ} {t t' : ℕ} (h : IsFix es G t) (e : t = t') :
    IsFix es G t' := e ▸ h

namespace FPar

variable (F : FPar)

/-! ### The blocks -/

/-- A fixed point of the program restricted to each block. -/
structure Fixes (G : ℕ → ℤ) : Prop where
  s1 : IsFix F.S1 G F.nIn0
  meq : IsFix F.Meq G F.oM
  mw : IsFix F.Mw G (F.oM + F.d * F.d)
  phi : IsFix F.Phi G F.oP
  xb : IsFix F.Xb G F.oN
  bzb : IsFix F.BZb G (F.oN + 2 * (F.s * F.s))
  hb : IsFix F.Hb G F.oH
  fb : IsFix F.Fb G F.oF

theorem tprog_end : F.nIn0 + F.tprog.length = F.o2 := by
  simp only [tprog, List.length_append, S1_length, Meq_length, Mw_length, Phi_length, Xb_length,
    BZb_length, Hb_length, Fb_length]
  unfold o2 oF oH oN oP oM
  ring

/-- A fixed point of the transition program is a fixed point of each of its blocks. -/
theorem fixes_of_t {G : ℕ → ℤ} (h8 : IsFix F.tprog G F.nIn0) : F.Fixes G := by
  unfold tprog at h8
  have h7 := h8.left
  have h6 := h7.left
  have h5 := h6.left
  have h4 := h5.left
  have h3 := h4.left
  have h2 := h3.left
  have h1 := h2.left
  refine ⟨h1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact IsFix.congr_t (IsFix.right h2) (by rw [S1_length]; rfl)
  · exact IsFix.congr_t (IsFix.right h3) (by simp only [List.length_append, S1_length, Meq_length]; unfold oM; ring)
  · exact IsFix.congr_t (IsFix.right h4) (by
      simp only [List.length_append, S1_length, Meq_length, Mw_length]; unfold oP oM; ring)
  · exact IsFix.congr_t (IsFix.right h5) (by
      simp only [List.length_append, S1_length, Meq_length, Mw_length, Phi_length]
      unfold oN oP oM; ring)
  · exact IsFix.congr_t (IsFix.right h6) (by
      simp only [List.length_append, S1_length, Meq_length, Mw_length, Phi_length, Xb_length]
      unfold oN oP oM; ring)
  · exact IsFix.congr_t (IsFix.right h7) (by
      simp only [List.length_append, S1_length, Meq_length, Mw_length, Phi_length, Xb_length,
        BZb_length]
      unfold oH oN oP oM; ring)
  · exact IsFix.congr_t (IsFix.right h8) (by
      simp only [List.length_append, S1_length, Meq_length, Mw_length, Phi_length, Xb_length,
        BZb_length, Hb_length]
      unfold oF oH oN oP oM; ring)

/-- A fixed point of the program of two stages: the blocks of the transition and the second
selector. -/
theorem fixes_of {G : ℕ → ℤ} (h : IsFix F.prog G F.nIn0) : F.Fixes G ∧ IsFix F.S2 G F.o2 := by
  rw [prog_eq] at h
  exact ⟨F.fixes_of_t h.left, IsFix.congr_t (IsFix.right h) F.tprog_end⟩

/-! ### The first selector -/

/-- The inputs of the first selector, seen from the stage. -/
def x1 (G : ℕ → ℤ) (u : ℕ) : ℤ := G (u + F.nIn0)

theorem stage1_fix {G : ℕ → ℤ} (hf : F.Fixes G) : F.P1.V (F.x1 G) = F.x1 G := by
  have h := hf.s1.right
  simp only [List.length_ofFn] at h
  have h' : IsFix (F.P1.prog.map (shift F.nIn0)) G (F.P1.nIn + F.nIn0) :=
    IsFix.congr_t h (Nat.add_comm _ _)
  exact F.P1.V_eq_of_fix (isFix_map_shift h')

theorem in1_val {G : ℕ → ℤ} (hf : F.Fixes G) {u : ℕ} (hu : u < F.P1.nIn) :
    F.x1 G u = 16 * G (F.vI (u / (2 * F.s)) (F.k + u / 2 % F.s) (u % 2)) := by
  have := (hf.s1.left (l₂ := F.P1.prog.map (shift F.nIn0))).ofFn ⟨u, hu⟩
  simp only [x1, Nat.add_comm u]
  rw [this]
  rfl

/-- The inputs: the numerators of `V` at scale `2^{e_V}` and the grid point. -/
def InV (x : ℕ → ℤ) (V : Matrix (Fin F.k ⊕ Fin F.s) (Fin F.k ⊕ Fin F.s) QC) : Prop :=
  ∀ i j : Fin (F.k + F.s),
    ((x (F.vI i j 0) : ℤ) : ℚ) = (V (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)).re * 2 ^ F.eV ∧
    ((x (F.vI i j 1) : ℤ) : ℚ) = (V (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)).im * 2 ^ F.eV

/-- **The frame inputs of the first selector**: `16·V_{r, k+a}`, the frame `(16/17) V_{:,S}` at
denominator `17·2^{e_V}`. -/
theorem frameIn1 {G : ℕ → ℤ} (hf : F.Fixes G) {V : Matrix (Fin F.k ⊕ Fin F.s) (Fin F.k ⊕ Fin F.s) QC}
    (hV : F.InV G V) (dflt : Fin F.k ⊕ Fin F.s) :
    F.P1.FrameIn (execFrame V) (allRows F.k F.s) dflt (F.x1 G) := by
  intro r hr a
  have hs : 0 < F.s := Nat.pos_of_ne_zero fun h => by have := a.2; simp [P1, h] at this
  have key : ∀ a : Fin F.s, ∀ p < 2, F.x1 G (mI F.s r a p) =
      16 * G (F.vI r (F.k + a) p) := by
    intro a p hp
    have hu : mI F.s r a p < F.P1.nIn := by
      have := mI_lt (n := F.d) hr a.2 hp
      exact this
    rw [F.in1_val hf hu]
    obtain ⟨d1, d2, d3⟩ := dec_mI (s := F.s) (a := r) (p := p) a.2 hp
    rw [d1, d2, d3]
  have hrd : r < F.k + F.s := hr
  have hrow : (allRows F.k F.s).getD r dflt = finSumFinEquiv.symm ⟨r, hrd⟩ := allRows_getD dflt hrd
  have main : ∀ a₀ : Fin F.s,
      ((F.x1 G (mI F.s r a₀ 0) : ℤ) : ℚ) =
        (execFrame V (finSumFinEquiv.symm ⟨r, hrd⟩) a₀).re * ((17 * 2 ^ F.eV : ℕ) : ℚ) ∧
      ((F.x1 G (mI F.s r a₀ 1) : ℤ) : ℚ) =
        (execFrame V (finSumFinEquiv.symm ⟨r, hrd⟩) a₀).im * ((17 * 2 ^ F.eV : ℕ) : ℚ) := by
    intro a₀
    have ha : (a₀ : ℕ) < F.s := a₀.2
    have hkd : F.k + a₀ < F.k + F.s := by omega
    obtain ⟨h0, h1⟩ := hV ⟨r, hrd⟩ ⟨F.k + a₀, hkd⟩
    rw [fs_symm_natAdd a₀ hkd] at h0 h1
    rw [key a₀ 0 (by norm_num), key a₀ 1 (by norm_num)]
    simp only [execFrame, QC.ofQ_mul]
    push_cast
    rw [h0, h1]
    constructor <;> ring
  have := main a
  rw [← hrow] at this
  exact this

/-! ### The masked scan -/

theorem dest_val {G : ℕ → ℤ} (r : ℕ) : G (F.dest r) = F.x1 G (F.P1.dI r) := by
  simp only [x1, dest, Nat.add_comm]

theorem eq_val {G : ℕ → ℤ} (hf : F.Fixes G) {r p : ℕ} (hr : r < F.d) (hp : p < F.d)
    (h1 : InRange F.W (G (F.dest r) - p)) (h2 : InRange F.W (p - G (F.dest r))) :
    G (F.eqI r p) = if G (F.dest r) = p then 1 else 0 := by
  have hd : 0 < F.d := by omega
  have hu : r * F.d + p < F.d * F.d := idx_lt hr hp
  have := hf.meq.ofFn ⟨r * F.d + p, hu⟩
  simp only at this
  have e1 : (r * F.d + p) / F.d = r := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt hp, zero_add]
  have e2 : (r * F.d + p) % F.d = p := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp]
  rw [e1, e2] at this
  rw [eqI, this, eqE]
  simp only [eval]
  rw [eval_geZ _ _ (by simpa [eval] using h1), eval_geZ _ _ (by simpa [eval] using h2)]
  split_ifs <;> (try simp only [eval] at *) <;> omega

theorem w_val {G : ℕ → ℤ} (hf : F.Fixes G) {p c q : ℕ} (hp : p < F.d) (hc : c < F.d) (hq : q < 2) :
    G (F.wI p c q) = ∑ r ∈ Finset.range F.d, G (F.eqI r p) * G (F.vI r c q) := by
  have hd : 0 < F.d := by omega
  have hu : 2 * (p * F.d + c) + q < 2 * (F.d * F.d) := by
    have := idx_lt hp hc; omega
  have := hf.mw.ofFn ⟨2 * (p * F.d + c) + q, hu⟩
  simp only at this
  have e0 : (2 * (p * F.d + c) + q) / 2 = p * F.d + c := by omega
  have e1 : (p * F.d + c) / F.d = p := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt hc, zero_add]
  have e2 : (p * F.d + c) % F.d = c := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc]
  have e3 : (2 * (p * F.d + c) + q) % 2 = q := by omega
  rw [e0, e1, e2, e3] at this
  rw [wI, show F.oM + F.d * F.d + (2 * (p * F.d + c) + q) =
    F.oM + F.d * F.d + ↑(⟨2 * (p * F.d + c) + q, hu⟩ : Fin (2 * (F.d * F.d))) from rfl, this, wE,
    eval_sumE, List.map_map, SelC.listSum_range]
  rfl

/-- Part `q` of the scanned matrix at the rows and columns `p, c` of `Fin (k + s)`. -/
def RepW (G : ℕ → ℤ) (Wm : Matrix (Fin F.k ⊕ Fin F.s) (Fin F.k ⊕ Fin F.s) QC) : Prop :=
  ∀ p c : Fin (F.k + F.s),
    ((G (F.wI p c 0) : ℤ) : ℚ) = (Wm (finSumFinEquiv.symm p) (finSumFinEquiv.symm c)).re * 2 ^ F.eV ∧
    ((G (F.wI p c 1) : ℤ) : ℚ) = (Wm (finSumFinEquiv.symm p) (finSumFinEquiv.symm c)).im * 2 ^ F.eV

/-- **The masked scan reads the source row of every destination**: the scanned matrix is the
evaluator's `P_π⁻¹ V` (`permRowsQ π V`, `π = execPerm V`). -/
theorem scan_val {G : ℕ → ℤ} (hf : F.Fixes G) {V : Matrix (Fin F.k ⊕ Fin F.s) (Fin F.k ⊕ Fin F.s) QC}
    (hV : F.InV G V) (dflt : Fin F.k ⊕ Fin F.s) (hv : F.P1.Valid (execFrame V) (allRows F.k F.s))
    (hWd : F.d < 2 ^ (F.W - 1)) :
    F.RepW G (permRowsQ (execPerm V dflt) V) := by
  have hx := F.frameIn1 hf hV dflt
  have hfix := F.stage1_fix hf
  set I := execRows V dflt with hI
  -- the destinations
  have hdest : ∀ r < F.d, 0 ≤ G (F.dest r) ∧ (G (F.dest r)).toNat < F.d ∧
      (permList I).getD (G (F.dest r)).toNat dflt = (allRows F.k F.s).getD r dflt := by
    intro r hr
    have h := Par.dest_spec hv hx (r := r) hr
    rw [hfix, ← F.dest_val] at h
    have e : permRows (allRows F.k F.s) (selRows (execFrame V) (allRows F.k F.s) dflt F.P1.n F.P1.s) =
        permList I := by
      unfold permRows permList
      rw [hI]
      unfold execRows
      congr 1
      apply List.filter_congr
      intro y _
      simp only [List.contains_eq_mem]
      congr 1
      exact decide_eq_decide.2 Iff.rfl
    exact ⟨h.1, h.2.1, (congrArg (fun l => List.getD l (G (F.dest r)).toNat dflt) e).symm.trans h.2.2⟩
  -- the destination map is a bijection of `[0, d)`
  have hinj : Set.InjOn (fun r => (G (F.dest r)).toNat) (Finset.range F.d : Set ℕ) := by
    intro r hr r' hr' h
    simp only [Finset.coe_range, Set.mem_Iio] at hr hr'
    have h1 := (hdest r hr).2.2
    have h2 := (hdest r' hr').2.2
    simp only at h
    rw [h] at h1
    have h3 := h2.symm.trans h1
    rw [allRows_getD dflt hr, allRows_getD dflt hr'] at h3
    have := finSumFinEquiv.symm.injective h3
    exact (Fin.ext_iff.1 this).symm
  have himg : (Finset.range F.d).image (fun r => (G (F.dest r)).toNat) = Finset.range F.d := by
    refine Finset.eq_of_subset_of_card_le (fun y hy => ?_) ?_
    · simp only [Finset.mem_image, Finset.mem_range] at hy ⊢
      obtain ⟨r, hr, rfl⟩ := hy
      exact (hdest r hr).2.1
    · rw [Finset.card_image_of_injOn hinj]
  -- the values
  have hI_nd : I.Nodup := by
    have hspec := selRows_spec hv.hX hv.hs1 (by rw [hv.hcard]; exact hv.h128) hv.hall dflt F.P1.s le_rfl
    rw [hv.hcard] at hspec
    exact hspec.1
  intro p c
  have hpd : (p : ℕ) < F.d := p.2
  have hcd : (c : ℕ) < F.d := c.2
  have hp_mem : (p : ℕ) ∈ (Finset.range F.d).image (fun r => (G (F.dest r)).toNat) := by
    rw [himg]; simpa using hpd
  obtain ⟨r₀, hr₀, hr₀p⟩ := Finset.mem_image.1 hp_mem
  simp only [Finset.mem_range] at hr₀
  have hd₀ := hdest r₀ hr₀
  have hGr₀ : G (F.dest r₀) = p := by
    have := hd₀.1
    rw [← hr₀p]; omega
  -- the rows read
  have hrange : ∀ r < F.d, InRange F.W (G (F.dest r) - p) ∧ InRange F.W (p - G (F.dest r)) := by
    intro r hr
    have := hdest r hr
    have hw : (F.d : ℤ) < 2 ^ (F.W - 1) := by exact_mod_cast hWd
    constructor <;> constructor <;> omega
  have hsum : ∀ q < 2, G (F.wI p c q) = G (F.vI r₀ c q) := by
    intro q hq
    rw [F.w_val hf hpd hcd hq, Finset.sum_eq_single r₀]
    · rw [F.eq_val hf hr₀ hpd (hrange r₀ hr₀).1 (hrange r₀ hr₀).2, ite_eq_left hGr₀, one_mul]
    · intro r hr hne
      simp only [Finset.mem_range] at hr
      have hne' : G (F.dest r) ≠ p := by
        intro he
        apply hne
        apply hinj (by simpa using hr) (by simpa using hr₀)
        simp only
        rw [he, hGr₀]
      rw [F.eq_val hf hr hpd (hrange r hr).1 (hrange r hr).2, ite_eq_right hne', zero_mul]
    · intro h; exact absurd (Finset.mem_range.2 hr₀) h
  have hπ : execPerm V dflt (finSumFinEquiv.symm p) = finSumFinEquiv.symm ⟨r₀, hr₀⟩ := by
    unfold execPerm
    rw [permOfList_apply hI_nd dflt p, ← hr₀p, hd₀.2.2, allRows_getD dflt hr₀]
  obtain ⟨v0, v1⟩ := hV ⟨r₀, hr₀⟩ c
  rw [hsum 0 (by norm_num), hsum 1 (by norm_num)]
  simp only [permRowsQ, hπ]
  exact ⟨v0, v1⟩

end FPar

end FbC

end LinearQuerySynthesis

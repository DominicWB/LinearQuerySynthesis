import LinearQuerySynthesis.Consistency.Generation.CampD10.Statements
import LinearQuerySynthesis.Refined.DecOK

/-!
# The bit-level decoder has the layout of `Lev` and is a let-program

* `LevB_length`: `(D.LevB pg o).length = D.nLev`;
* `LevB_ok`: every word reads earlier words only.
-/

set_option autoImplicit false

namespace LinearQuerySynthesis

namespace Refined

namespace DecC

open SLC SLC.WExp XC FbC

theorem mpos {k a m : ℕ} (h : k < a * m) : 0 < m  := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.Refined.LX.pos_of_lt_mul, *]

theorem andB_varsLt {x y : WExp} {t : ℕ} (hx : x.VarsLt t) (hy : y.VarsLt t) : (andB x y).VarsLt t :=
  ⟨hx, hy⟩

theorem parB_varsLt {x : WExp} {t : ℕ} (hx : x.VarsLt t) : (parB x).VarsLt t := ⟨hx, hx, hx⟩

theorem selB_varsLt {f a b : WExp} {t : ℕ} (hf : f.VarsLt t) (ha : a.VarsLt t) (hb : b.VarsLt t) :
    (selB f a b).VarsLt t := ⟨⟨hf, ha⟩, ⟨⟨trivial, hf⟩, hb⟩⟩

namespace DPar

variable (D : DPar)

theorem mulEB_varsLt {pa pb : ℕ → ℕ} {h t : ℕ} (ha : ∀ u < D.m, pa u < t)
    (hb : ∀ v < D.m, pb v < t) : (D.mulEB pa pb h).VarsLt t := by
  unfold mulEB
  exact parB_varsLt (sumF_varsLt _ _ fun u hu => sumF_varsLt _ _ fun v hv =>
    andB_varsLt (andB_varsLt trivial (vlt (ha u hu))) (vlt (hb v hv)))

theorem addMulEB_varsLt {pa : ℕ} {pb pc : ℕ → ℕ} {h t : ℕ} (hpa : pa < t)
    (hb : ∀ u < D.m, pb u < t) (hc : ∀ v < D.m, pc v < t) : (D.addMulEB pa pb pc h).VarsLt t := by
  unfold addMulEB
  exact parB_varsLt ⟨vlt hpa, sumF_varsLt _ _ fun u hu => sumF_varsLt _ _ fun v hv =>
    andB_varsLt (andB_varsLt trivial (vlt (hb u hu))) (vlt (hc v hv))⟩

/-! ### Lengths of the new blocks -/

section LengthsB

variable (t : ℕ) (pM : ℕ → ℕ → ℕ → ℕ) (pr c o : ℕ)

@[simp] theorem prBB_length : (D.prBB t pM o).length = D.nM t := by simp [prBB]
@[simp] theorem rrBB_length : (D.rrBB t pM o).length = D.nM t := by simp [rrBB]
@[simp] theorem ivBB_length : (D.ivBB t c o).length = 2 * (D.m * D.m) := by simp [ivBB]
@[simp] theorem nrBB_length : (D.nrBB t o).length = D.nM t := by simp [nrBB]
@[simp] theorem srBB_length : (D.srBB t pM o).length = D.nX t := by simp [srBB]
@[simp] theorem elBB_length : (D.elBB t c o).length = D.nX t := by simp [elBB]
@[simp] theorem nwBB_length : (D.nwBB t pM o).length = D.nX t := by simp [nwBB]

theorem colBB_length : (D.colBB t pM pr c o).length = D.nCol t := by
  simp [colBB, isrB, geB, candB, npB, fsB, prBB, rrBB, ivBB, nrBB, srBB, elBB, nwBB]
  ring

end LengthsB

section RoundLengthsB

variable (j : ℕ)

theorem colsBB_length (o : ℕ) : ∀ c, (D.colsBB j o c).length = c * D.nCol (D.tt j)
  | 0 => by simp [colsBB]
  | c + 1 => by rw [colsBB, List.length_append, colsBB_length o c, colBB_length]; ring

theorem rdBB_length (pw pd o : ℕ) : (D.rdBB j pw pd o).length = D.nRd j := by
  simp only [rdBB, List.length_append, colsBB_length, List.length_singleton]
  simp [sBB, apB, fnB, e2BB, zB, hB, dB]
  ring

end RoundLengthsB

theorem rdsBB_length (o : ℕ) : ∀ j, (D.rdsBB o j).length = D.oRd j
  | 0 => by simp [rdsBB, oRd]
  | j + 1 => by rw [rdsBB, List.length_append, rdsBB_length o j, rdBB_length, oRd]

/-! ### The column block -/

section Col

variable {D} {t : ℕ} {pM : ℕ → ℕ → ℕ → ℕ} {pr c o : ℕ}

/-- **The column block is a let-program.** -/
theorem colBB_ok (hc : c < t + 1) (hpM : ∀ x y h, x < t → y < t + 1 → h < D.m → pM x y h < o)
    (hpr : pr < o) : LetsOK (D.colBB t pM pr c o) o := by
  have hnM : D.nM t = (t + 1) * D.m := rfl
  have hnX : D.nX t = t * ((t + 1) * D.m) := rfl
  have p1 : LetsOK (D.isrB t pr) o := letsOK_ofFn fun x => eqE_varsLt (vlt (by omega)) trivial
  have p2 : LetsOK (geB t o) (o + t) := letsOK_ofFn fun x =>
    sumF_varsLt _ _ fun x' hx' => vlt (by have := x.2; omega)
  have p3 : LetsOK (D.candB t pM c o) (o + 2 * t) := letsOK_ofFn fun x => by
    simp only [oGe]
    exact ⟨⟨trivial, eqE_varsLt (sumF_varsLt _ _ fun h hh => vlt
      (by have := hpM x c h x.2 hc hh; omega)) trivial⟩, vlt (by have := x.2; omega)⟩
  have p4 : LetsOK (npB t o) (o + 3 * t) := letsOK_ofFn fun x => by
    simp only [oNp, oCa]
    split_ifs with h0
    · trivial
    · exact ⟨vlt (by omega), ⟨trivial, vlt (by omega)⟩⟩
  have p5 : LetsOK (fsB t o) (o + 4 * t + 1) := letsOK_ofFn fun x => by
    simp only [oNp, oCa]
    exact ⟨vlt (by have := x.2; omega), vlt (by have := x.2; omega)⟩
  have p6 : LetsOK [fdE t o] (o + 5 * t + 1) := fun j hj => by
    simp at hj; subst hj
    simp only [List.getElem_singleton, fdE, oNp]
    exact ⟨trivial, vlt (by omega)⟩
  have p7 : LetsOK (D.prBB t pM o) (o + 5 * t + 2) := letsOK_ofFn fun w => by
    simp only [oFs]
    have hw : (w : ℕ) < (t + 1) * D.m := w.2
    have hm : 0 < D.m := by
      rcases Nat.eq_zero_or_pos D.m with h | h
      · rw [h] at hw; simp at hw
      · exact h
    have h1 : (w : ℕ) / D.m < t + 1 := Nat.div_lt_of_lt_mul (by linarith)
    have h2 : (w : ℕ) % D.m < D.m := Nat.mod_lt _ hm
    exact sumF_varsLt _ _ fun x hx => ⟨vlt (by omega), vlt (by
      have := hpM x _ _ hx h1 h2; omega)⟩
  have p8 : LetsOK (D.rrBB t pM o) (o + 5 * t + 2 + D.nM t) := letsOK_ofFn fun w => by
    have hw : (w : ℕ) < (t + 1) * D.m := w.2
    have hm : 0 < D.m := by
      rcases Nat.eq_zero_or_pos D.m with h | h
      · rw [h] at hw; simp at hw
      · exact h
    have h1 : (w : ℕ) / D.m < t + 1 := Nat.div_lt_of_lt_mul (by linarith)
    have h2 : (w : ℕ) % D.m < D.m := Nat.mod_lt _ hm
    exact sumF_varsLt _ _ fun x hx => ⟨vlt (by omega), vlt (by
      have := hpM x _ _ hx h1 h2; omega)⟩
  have p9 : LetsOK (D.ivBB t c o) (o + 5 * t + 2 + D.nM t + D.nM t) := letsOK_ofFn fun w => by
    simp only [oIv, oRR, oPR]
    by_cases h0 : (w : ℕ) / D.m = 0
    · rw [ite_eq_left h0]; trivial
    · rw [ite_eq_right h0]
      have hk : 1 ≤ (w : ℕ) / D.m := Nat.pos_of_ne_zero h0
      by_cases h1 : (w : ℕ) / D.m % 2 = 1
      · rw [ite_eq_left h1]
        exact D.mulEB_varsLt (fun v hv => by have := prev_lt hk hv; omega)
          (fun v hv => by have := prev_lt hk hv; omega)
      · rw [ite_eq_right h1]
        exact D.mulEB_varsLt (fun v hv => by have := prev_lt hk hv; omega)
          (fun v hv => by have := idx2 hc hv; omega)
  have p10 : LetsOK (D.nrBB t o) (o + 5 * t + 2 + D.nM t + D.nM t + 2 * (D.m * D.m)) :=
      letsOK_ofFn fun w => by
    simp only [oIv, oRR, oPR]
    have hw : (w : ℕ) < (t + 1) * D.m := w.2
    have hm : 0 < D.m := by
      rcases Nat.eq_zero_or_pos D.m with h | h
      · rw [h] at hw; simp at hw
      · exact h
    have h1 : (w : ℕ) / D.m < t + 1 := Nat.div_lt_of_lt_mul (by linarith)
    refine D.mulEB_varsLt (fun v hv => by have := idx2 h1 hv; omega) (fun v hv => ?_)
    have : (2 * D.m - 1) * D.m + v < 2 * D.m * D.m := idx2 (show 2 * D.m - 1 < 2 * D.m by omega) hv
    have e : 2 * D.m * D.m = 2 * (D.m * D.m) := by ring
    omega
  have p11 : LetsOK (D.srBB t pM o)
      (o + 5 * t + 2 + D.nM t + D.nM t + 2 * (D.m * D.m) + D.nM t) := letsOK_ofFn fun w => by
    simp only [oFs, oRR, oPR]
    have hw : (w : ℕ) < t * ((t + 1) * D.m) := w.2
    have hm : 0 < D.m := by
      rcases Nat.eq_zero_or_pos D.m with h | h
      · rw [h] at hw; simp at hw
      · exact h
    have h1 : (w : ℕ) / D.nM t < t := Nat.div_lt_of_lt_mul (by rw [hnM]; linarith)
    have h2 : (w : ℕ) / D.m % (t + 1) < t + 1 := Nat.mod_lt _ (by omega)
    have h3 : (w : ℕ) % D.m < D.m := Nat.mod_lt _ hm
    have h4 : (w : ℕ) % D.nM t < D.nM t := Nat.mod_lt _ (by rw [hnM]; positivity)
    exact selB_varsLt (vlt (by omega)) (vlt (by omega))
      (vlt (by have := hpM _ _ _ h1 h2 h3; omega))
  have p12 : LetsOK (D.elBB t c o)
      (o + 5 * t + 2 + D.nM t + D.nM t + 2 * (D.m * D.m) + D.nM t + D.nX t) :=
      letsOK_ofFn fun w => by
    simp only [oSr, oNR, oIv, oRR, oPR]
    have hw : (w : ℕ) < t * ((t + 1) * D.m) := w.2
    have hm : 0 < D.m := by
      rcases Nat.eq_zero_or_pos D.m with h | h
      · rw [h] at hw; simp at hw
      · exact h
    have h1 : (w : ℕ) / D.nM t < t := Nat.div_lt_of_lt_mul (by rw [hnM]; linarith)
    have h2 : (w : ℕ) / D.m % (t + 1) < t + 1 := Nat.mod_lt _ (by omega)
    refine D.addMulEB_varsLt (vlt (by omega)) (fun u hu => ?_) (fun v hv => ?_)
    · have e1 : c * D.m + u < D.nM t := idx2 hc hu
      have e2 := idx2 h1 e1
      have e3 : t * D.nM t = D.nX t := rfl
      omega
    · have := idx2 h2 hv; omega
  have p13 : LetsOK (D.nwBB t pM o)
      (o + 5 * t + 2 + D.nM t + D.nM t + 2 * (D.m * D.m) + D.nM t + D.nX t + D.nX t) :=
      letsOK_ofFn fun w => by
    simp only [oEl, oSr, oNR, oIv, oRR, oPR, oFd]
    have hw : (w : ℕ) < t * ((t + 1) * D.m) := w.2
    have hm : 0 < D.m := by
      rcases Nat.eq_zero_or_pos D.m with h | h
      · rw [h] at hw; simp at hw
      · exact h
    have h1 : (w : ℕ) / D.nM t < t := Nat.div_lt_of_lt_mul (by rw [hnM]; linarith)
    have h2 : (w : ℕ) / D.m % (t + 1) < t + 1 := Nat.mod_lt _ (by omega)
    have h3 : (w : ℕ) % D.m < D.m := Nat.mod_lt _ hm
    have h4 : (w : ℕ) % D.nM t < D.nM t := Nat.mod_lt _ (by rw [hnM]; positivity)
    exact selB_varsLt (vlt (by omega))
      (selB_varsLt (vlt (by omega)) (vlt (by omega)) (vlt (by omega)))
      (vlt (by have := hpM _ _ _ h1 h2 h3; omega))
  have p14 : LetsOK [add (var pr) (var (oFd t o))]
      (o + 5 * t + 2 + D.nM t + D.nM t + 2 * (D.m * D.m) + D.nM t + D.nX t + D.nX t + D.nX t) :=
      fun j hj => by
    simp at hj; subst hj
    simp only [List.getElem_singleton, oFd]
    exact ⟨vlt (by omega), vlt (by omega)⟩
  unfold colBB
  refine LetsOK_append (LetsOK_append (LetsOK_append (LetsOK_append (LetsOK_append
    (LetsOK_append (LetsOK_append (LetsOK_append (LetsOK_append (LetsOK_append (LetsOK_append
    (LetsOK_append (LetsOK_append p1 (okBase p2 (by simp))) (okBase p3 (by simp; ring)))
    (okBase p4 (by simp; ring))) (okBase p5 (by simp; ring))) (okBase p6 (by simp; ring)))
    (okBase p7 (by simp; ring))) (okBase p8 (by simp; ring))) (okBase p9 (by simp; ring)))
    (okBase p10 (by simp; ring))) (okBase p11 (by simp; ring))) (okBase p12 (by simp; ring)))
    (okBase p13 (by simp; ring))) (okBase p14 (by simp; ring))

end Col

/-! ### A round -/

section Round

variable {D} (j : ℕ)

theorem colsBB_ok (o : ℕ) : ∀ c, c ≤ D.tt j + 1 → LetsOK (D.colsBB j o c) (o + D.nS j + 1)
  | 0, _ => fun k hk => by simp [colsBB] at hk
  | c + 1, hc => by
    rw [colsBB]
    refine LetsOK_append (colsBB_ok o c (by omega)) (okBase (colBB_ok (by omega)
      (fun x y h hx hy hh => pMc_lt j hx hy hh) (prc_lt j)) ?_)
    rw [colsBB_length]

/-- **A round is a let-program.** -/
theorem rdBB_ok {pw pd o : ℕ}
    (hpw : ∀ u h, u < D.L → h < D.m → pw + u * D.m + h < o) (hpd : ∀ i < D.s, pd + i < o) :
    LetsOK (D.rdBB j pw pd o) o := by
  have htL : D.tt j ≤ D.L := (min_le_right _ _).trans (Nat.div_le_self _ _)
  have p1 : LetsOK (D.sBB j pw pd o) o := letsOK_ofFn fun w => by
    have hw : (w : ℕ) < 2 * D.tt j * D.m := w.2
    have hm : 0 < D.m := mpos hw
    have h1 : (w : ℕ) / D.m < 2 * D.tt j := Nat.div_lt_of_lt_mul (by linarith)
    have h3 : (w : ℕ) % D.m < D.m := Nat.mod_lt _ hm
    by_cases h0 : (w : ℕ) / D.m % 2 = 0
    · rw [ite_eq_left h0]
      apply bitE_varsLt
      refine ⟨vlt ?_, sumF_varsLt _ _ fun i hi => ⟨trivial, vlt ?_⟩⟩
      · have hu : (w : ℕ) / D.m / 2 < D.tt j := Nat.div_lt_of_lt_mul (by linarith)
        have := hpw ((w : ℕ) / D.m / 2) ((w : ℕ) % D.m) (lt_of_lt_of_le hu htL) h3
        exact lt_of_lt_of_le this (Nat.le_add_right _ _)
      · have := hpd i hi; omega
    · rw [ite_eq_right h0]
      have hk : 1 ≤ (w : ℕ) / D.m := Nat.pos_of_ne_zero (fun h => h0 (by rw [h]))
      refine D.mulEB_varsLt (fun v hv => ?_) (fun v hv => ?_) <;>
      · have := half_prev_lt hk hv
        omega
  have p2 : LetsOK [cst 0] (o + D.nS j) := fun k hk => by simp at hk; subst hk; trivial
  have p3 := colsBB_ok j o (D.tt j + 1) le_rfl
  have hcl : ∀ k ≤ D.tt j, oFd (D.tt j) (D.oCl j o k) < D.oT j o := fun k hk => by
    have : k * D.nCol (D.tt j) + D.nCol (D.tt j) ≤ (D.tt j + 1) * D.nCol (D.tt j) := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
    simp only [oFd, oT, oCl] at this ⊢
    simp only [nCol] at this ⊢
    omega
  have p4 : LetsOK (D.apB j o) (D.oT j o) := letsOK_ofFn fun k => by
    split_ifs with h0
    · trivial
    · exact ⟨vlt (by omega), vlt (by have := hcl ((k : ℕ) - 1) (by have := k.2; omega); omega)⟩
  have p5 : LetsOK (D.fnB j o) (D.oFn j o) := letsOK_ofFn fun k =>
    ⟨vlt (by simp only [oFn]; omega), ⟨trivial, vlt (by
      have := hcl k (by have := k.2; omega); simp only [oFn]; omega)⟩⟩
  have hfin : ∀ b k v, b < D.tt j → k < D.tt j + 1 → v < D.m →
      D.pMc j o (D.tt j + 1) b k v < D.oT j o := fun b k v hb hk hv => by
    have := pMc_lt (D := D) j (o := o) (c := D.tt j + 1) hb hk hv
    simp only [oT]; omega
  have p6 : LetsOK (D.e2BB j o) (D.oE2 j o) := letsOK_ofFn fun w => by
    have hw : (w : ℕ) < D.s * ((D.tt j + 1) * D.m) := w.2
    have h2 : (w : ℕ) / D.m % (D.tt j + 1) < D.tt j + 1 := Nat.mod_lt _ (by omega)
    apply parB_varsLt
    refine ⟨trivial, sumF_varsLt _ _ fun b hb => sumF_varsLt _ _ fun v hv => ⟨trivial, vlt ?_⟩⟩
    have := hfin b _ v (by omega) h2 hv
    simp only [oE2, oFn]; omega
  have p7 : LetsOK (D.zB j o) (D.oZ j o) := letsOK_ofFn fun w => by
    have hw : (w : ℕ) < D.s * (D.tt j + 1) := w.2
    refine eqE_varsLt (sumF_varsLt _ _ fun h hh => vlt ?_) trivial
    have e1 := idx2 hw hh
    have e2 : D.s * (D.tt j + 1) * D.m = D.s * D.nM (D.tt j) := by simp only [nM]; ring
    simp only [oZ]; omega
  have p8 : LetsOK (D.hB j o) (D.oH j o) := letsOK_ofFn fun i =>
    sumF_varsLt _ _ fun k hk => ⟨vlt (by simp only [oH, oZ, oE2]; omega), vlt (by
      have := idx2 i.2 hk; simp only [oH]; omega)⟩
  have p9 : LetsOK (D.dB j pd o) (D.oD j o) := letsOK_ofFn fun i =>
    ⟨vlt (by have := hpd i i.2; simp only [oD, oH, oZ, oE2, oFn, oT, oCl]; omega),
      ⟨trivial, vlt (by simp only [oD]; omega)⟩⟩
  unfold rdBB
  refine LetsOK_append (LetsOK_append (LetsOK_append (LetsOK_append (LetsOK_append
    (LetsOK_append (LetsOK_append (LetsOK_append p1 (okBase p2 (by simp [sBB])))
    (okBase p3 (by simp [sBB]; ring))) (okBase p4 (by simp [sBB, colsBB_length]; ring)))
    (okBase p5 (by simp [sBB, colsBB_length, apB]; ring)))
    (okBase p6 (by simp [sBB, colsBB_length, apB, fnB]; ring)))
    (okBase p7 (by simp [sBB, colsBB_length, apB, fnB, e2BB]; ring)))
    (okBase p8 (by simp [sBB, colsBB_length, apB, fnB, e2BB, zB]; ring)))
    (okBase p9 (by simp [sBB, colsBB_length, apB, fnB, e2BB, zB, hB]; ring))

end Round

/-! ### The decoder of a grid point -/

section LevB

variable {D}

theorem rdsBB_ok (o : ℕ) : ∀ j, LetsOK (D.rdsBB o j) (D.oR0 o)
  | 0 => fun k hk => by simp [rdsBB] at hk
  | j + 1 => by
    rw [rdsBB]
    refine LetsOK_append (rdsBB_ok o j)
      (okBase (rdBB_ok j (fun u h hu hh => ?_) (fun i hi => ?_)) ?_)
    · have := idx2 hu hh; simp only [oR0, nW]; omega
    · have := pdR_lt o j i hi; omega
    · rw [rdsBB_length]

/-- The bit-level decoder is a let-program (implicit `D`, as the package's `Lev_ok`). -/
theorem LevB_okI {pg o : ℕ} (hpg : pg + 1 + D.nW ≤ o) : LetsOK (D.LevB pg o) o := by
  have hd : ∀ i < D.s, D.pdR o (D.L + 1) + i < D.oFi o := fun i hi => pdR_lt o (D.L + 1) i hi
  have hoF : o + D.nW + D.s ≤ D.oFi o := by simp only [oFi, oR0]; omega
  have p1 : LetsOK (D.wvB pg) o := letsOK_ofFn fun w =>
    ⟨⟨trivial, eqE_varsLt (vlt (by have := w.2; omega)) trivial⟩,
      ⟨trivial, vlt (by have := w.2; omega)⟩⟩
  have p2 : LetsOK D.d0B (o + D.nW) := letsOK_ofFn fun _ => trivial
  have p3 := rdsBB_ok (D := D) o (D.L + 1)
  have q1 : LetsOK [sumF D.s fun i => var (D.pdR o (D.L + 1) + i),
      sumF (D.L + 1) fun v => eqE D.W (var (D.pSd o)) (cst (v : ℕ)),
      D.dvE (add (var pg) (var (D.pSd o))) D.es] (D.oFi o) := by
    intro k hk
    simp only [List.length_cons, List.length_nil] at hk
    interval_cases k
    · exact sumF_varsLt _ _ fun i hi => vlt (by have := hd i hi; omega)
    · exact sumF_varsLt _ _ fun v hv => eqE_varsLt (vlt (by simp only [pSd]; omega)) trivial
    · exact D.dvE_varsLt ⟨vlt (by omega), vlt (by simp only [pSd]; omega)⟩
  have q2 : LetsOK (D.cuB pg o) (D.oCu o) := letsOK_ofFn fun w =>
    D.dvE_varsLt ⟨vlt (by have := w.2; simp only [oCu]; omega),
      sumF_varsLt _ _ fun i hi => ⟨trivial, vlt (by have := hd i hi; simp only [oCu]; omega)⟩⟩
  have q3 : LetsOK [eqE D.W (add (add (sub (cst 1) (var (D.pLe o))) (sub (cst 1) (var (D.pC0 o))))
      (sumF D.nW fun w => sub (cst 1) (var (D.oCu o + w)))) (cst 0)] (D.pOk o) := by
    intro k hk
    simp only [List.length_cons, List.length_nil] at hk
    interval_cases k
    exact eqE_varsLt ⟨⟨⟨trivial, vlt (by simp only [pLe, pOk, oCu]; omega)⟩,
      ⟨trivial, vlt (by simp only [pC0, pOk, oCu]; omega)⟩⟩,
      sumF_varsLt _ _ fun w hw => ⟨trivial, vlt (by simp only [pOk]; omega)⟩⟩ trivial
  have q4 : LetsOK (List.ofFn fun i : Fin D.s =>
      sub (cst 1) (eqE D.W (var (D.pdR o (D.L + 1) + i)) (cst 0))) (D.oU o) := letsOK_ofFn fun i =>
    ⟨trivial, eqE_varsLt (vlt (by have := hd i i.2; simp only [oU, pOk, oCu]; omega)) trivial⟩
  have p4 : LetsOK (D.finB pg o) (D.oFi o) := by
    unfold finB
    exact LetsOK_append (LetsOK_append (LetsOK_append q1 (okBase q2 (by simp)))
      (okBase q3 (by simp [cuB]; ring))) (okBase q4 (by simp [cuB]; ring))
  unfold LevB
  exact LetsOK_append (LetsOK_append (LetsOK_append p1 (okBase p2 (by simp [wvB])))
    (okBase p3 (by simp [wvB, d0B]; ring))) (okBase p4 (by simp [wvB, d0B, rdsBB_length]; ring))

end LevB

/-! ## Section definitions (`LevB_length`, `LevB_okW`, `LevB_ok`) -/

section Frozen

variable (D : DPar)

/--  INTERFACE: the same length as `Lev`. -/
theorem LevB_length (pg o : ℕ) : (D.LevB pg o).length = D.nLev := by
  simp only [LevB, finB, List.length_append, rdsBB_length, List.length_cons]
  simp [wvB, d0B, cuB]
  ring

/-- **Stronger form of `LevB_ok`, without the hypothesis `0 < D.m`**: every block derives it from a word
index `w < a m` (the package's `Lev_ok` and the target `LevB_ok` assume it). -/
theorem LevB_okW {pg o : ℕ} (hpg : pg + 1 + D.nW ≤ o) : LetsOK (D.LevB pg o) o  := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.Refined.DecC.DPar.LevB_okI, *]

/--
 INTERFACE: the variables of every word are earlier words (as `Lev_ok`; the new blocks
read the same variables as the old ones).
-/
theorem LevB_ok {pg o : ℕ} (hm : 0 < D.m) (hpg : pg + 1 + D.nW ≤ o) : LetsOK (D.LevB pg o) o := by
  have _ := hm  -- not needed (`LevB_okW`); kept in the interface statement
  exact D.LevB_okW hpg

end Frozen

end DPar

end DecC

end Refined

end LinearQuerySynthesis


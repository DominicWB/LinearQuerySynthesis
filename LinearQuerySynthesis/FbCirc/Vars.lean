/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.FbCirc.Layout

/-!
# The program of two stages is a let-program

**`FPar.prog_ok`**: every word of the program of two consecutive stages reads only earlier words
(`LetsOK`), so its values are the fixed point of its defining equations.
-/

namespace LinearQuerySynthesis

namespace FbC

open SLC SLC.WExp Exec SelC
open SelC.Par (cmulE varsLt_cmulE)

theorem letsOK_ofFn {n t : ℕ} {f : Fin n → WExp} (h : ∀ u : Fin n, (f u).VarsLt (t + u)) :
    LetsOK (List.ofFn f) t := fun j hj => by
  have hj' : j < n := by simpa using hj
  simpa using h ⟨j, hj'⟩

theorem letsOK_map_shift {es : List WExp} {t b : ℕ} (h : LetsOK es t) :
    LetsOK (es.map (shift b)) (b + t) := fun j hj => by
  simp only [List.getElem_map]
  have := varsLt_shift (b := b) (h j (by simpa using hj))
  rwa [show t + j + b = b + t + j by omega] at this

theorem varsLt_sumE_of {t : ℕ} {l : List WExp} (h : ∀ e ∈ l, e.VarsLt t) : (sumE l).VarsLt t :=
  varsLt_sumE l h

theorem idx_lt {r p m n : ℕ} (hr : r < m) (hp : p < n) : r * n + p < m * n := by
  have : (r + 1) * n ≤ m * n := Nat.mul_le_mul_right _ hr
  rw [Nat.succ_mul] at this; omega

theorem dec2 {u m n : ℕ} (hu : u < 2 * (m * n)) (hn : 0 < n) :
    u / 2 / n < m ∧ u / 2 % n < n ∧ u % 2 < 2 := by
  refine ⟨?_, Nat.mod_lt _ hn, Nat.mod_lt _ (by norm_num)⟩
  rw [Nat.div_lt_iff_lt_mul hn, Nat.div_lt_iff_lt_mul (by norm_num)]
  calc u < 2 * (m * n) := hu
    _ = m * n * 2 := by ring

namespace FPar

variable (F : FPar)

theorem vI_lt {i j q : ℕ} (hi : i < F.d) (hj : j < F.d) (hq : q < 2) : F.vI i j q < F.nIn0 := by
  have := idx_lt hi hj
  unfold vI nIn0; omega

theorem S1_ok (hK : 1 ≤ F.P1.K) : LetsOK F.S1 F.nIn0 := by
  refine LetsOK_append (letsOK_ofFn fun u => ?_) ?_
  · simp only [in1E]
    refine ⟨trivial, ?_⟩
    show F.vI _ _ _ < F.nIn0 + u
    rcases Nat.eq_zero_or_pos F.s with hs | hs
    · exfalso
      have := u.2
      simp [Par.nIn, P1, hs] at this
    have hu : (u : ℕ) < 2 * (F.d * F.s) := u.2
    have h1 : (u : ℕ) / (2 * F.s) < F.d := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]
      calc (u : ℕ) < 2 * (F.d * F.s) := hu
        _ = F.d * (2 * F.s) := by ring
    have h2 : F.k + (u : ℕ) / 2 % F.s < F.d := by
      have := Nat.mod_lt ((u : ℕ) / 2) hs
      unfold d; omega
    have := F.vI_lt h1 h2 (q := (u : ℕ) % 2) (Nat.mod_lt (u : ℕ) (by norm_num))
    omega
  · simp only [List.length_ofFn]
    exact letsOK_map_shift (F.P1.prog_ok hK)

theorem dest_lt {r : ℕ} (hr : r < F.d) : F.dest r < F.oM := by
  have := dI_lt F.P1 (r := r) hr
  unfold dest oM; omega

theorem Meq_ok : LetsOK F.Meq F.oM := letsOK_ofFn fun u => by
  have hd : 0 < F.d := Nat.pos_of_ne_zero fun h => by have := u.2; simp [h] at this
  have h1 : (u : ℕ) / F.d < F.d := by rw [Nat.div_lt_iff_lt_mul hd]; exact u.2
  have := F.dest_lt h1
  have hdest : F.dest ((u : ℕ) / F.d) < F.oM + u := by omega
  exact ⟨varsLt_geZ ⟨hdest, trivial⟩, varsLt_geZ ⟨trivial, hdest⟩⟩

theorem eqI_lt {r p : ℕ} (hr : r < F.d) (hp : p < F.d) : F.eqI r p < F.oM + F.d * F.d := by
  have := idx_lt hr hp
  unfold eqI; omega

theorem nIn0_le_oM : F.nIn0 ≤ F.oM := by unfold oM; omega

theorem Mw_ok : LetsOK F.Mw (F.oM + F.d * F.d) := letsOK_ofFn fun u => by
  have hd : 0 < F.d := Nat.pos_of_ne_zero fun h => by have := u.2; simp [h] at this
  obtain ⟨h1, h2, h3⟩ := dec2 u.2 hd
  refine varsLt_sumE_of fun e he => ?_
  simp only [List.mem_map, List.mem_range] at he
  obtain ⟨r, hr, rfl⟩ := he
  have a1 := F.eqI_lt hr h1
  have a2 := F.vI_lt hr h2 h3
  have a3 := F.nIn0_le_oM
  exact ⟨show _ < _ by omega, show _ < _ by omega⟩

theorem oM_le_oP : F.oM + 3 * (F.d * F.d) = F.oP := rfl

theorem zI_lt {l : ℕ} (hl : l < F.L) : F.zI0 < F.nIn0 ∧ F.zIl l < F.nIn0 := by
  unfold zI0 zIl nIn0; omega

theorem phE_vars {j ℓ : ℕ} (hℓ : ℓ < F.Phs) :
    (F.phE j ℓ).VarsLt (F.oP + (j * F.Phs + ℓ)) := by
  have hnO : F.nIn0 ≤ F.oP := by have := F.nIn0_le_oM; unfold oP; omega
  have hz0 : F.zI0 < F.nIn0 := by unfold zI0 nIn0; omega
  unfold phE
  split_ifs with h0 h1 h2 h3 h4
  · refine varsLt_sumE_of fun e he => ?_
    simp only [List.mem_cons, List.mem_map, List.mem_range] at he
    rcases he with rfl | ⟨l, hl, rfl⟩
    · show F.zI0 < _; omega
    · refine ⟨trivial, ?_⟩
      show F.zIl l < _
      have := (F.zI_lt hl).2; omega
  · refine ⟨show F.sI j < _ by unfold sI; omega, trivial, show F.sI j < _ by unfold sI; omega⟩
  · refine ⟨show F.cI j < _ by unfold cI sI; omega, trivial, show F.cI j < _ by unfold cI sI; omega⟩
  · trivial
  · trivial
  · -- the steps
    simp only
    have hK : 4 + F.K ≤ ℓ := by omega
    set m := (ℓ - (4 + F.K)) / 6 with hm
    set f := (ℓ - (4 + F.K)) % 6 with hf
    have hdec : ℓ = 4 + F.K + 6 * m + f := by
      have := Nat.div_add_mod (ℓ - (4 + F.K)) 6; rw [← hm, ← hf] at this; omega
    have hf6 : f < 6 := Nat.mod_lt _ (by norm_num)
    have hmK : m < F.K := by unfold Phs at hℓ; omega
    have hpos : F.oP + (j * F.Phs + ℓ) = F.sI j + ℓ := by unfold sI; omega
    rw [hpos]
    have hbit : F.bitI j (F.K - 1 - m) < F.sI j + ℓ := by unfold bitI; omega
    have hv : ∀ q < 2, F.vpI j m q < F.sI j + ℓ := fun q hq => by unfold vpI; omega
    have hst : ∀ g < f, F.stI j m g < F.sI j + ℓ := fun g hg => by unfold stI; omega
    split_ifs with e0 e1 e2 e3 e4
    · exact ⟨trivial, hbit, trivial⟩
    · exact ⟨hbit, trivial⟩
    · exact ⟨⟨hv 0 (by norm_num), hv 0 (by norm_num)⟩, ⟨hv 1 (by norm_num), hv 1 (by norm_num)⟩⟩
    · exact ⟨trivial, hv 0 (by norm_num), hv 1 (by norm_num)⟩
    · exact ⟨⟨hst 2 (by omega), hst 0 (by omega)⟩, ⟨hst 3 (by omega), hst 1 (by omega)⟩⟩
    · exact ⟨⟨hst 2 (by omega), hst 1 (by omega)⟩, ⟨hst 3 (by omega), hst 0 (by omega)⟩⟩

theorem Phi_ok : LetsOK F.Phi F.oP := letsOK_ofFn fun u => by
  have hP : 0 < F.Phs := by unfold Phs; omega
  have h1 : (u : ℕ) / F.Phs < F.s := by rw [Nat.div_lt_iff_lt_mul hP]; exact u.2
  have h2 := Nat.mod_lt (u : ℕ) hP
  have := F.phE_vars (j := (u : ℕ) / F.Phs) h2
  rwa [show (u : ℕ) / F.Phs * F.Phs + (u : ℕ) % F.Phs = u by
    rw [Nat.mul_comm]; exact Nat.div_add_mod _ _] at this

theorem wI_lt {p c q : ℕ} (hp : p < F.d) (hc : c < F.d) (hq : q < 2) : F.wI p c q < F.oP := by
  have := idx_lt hp hc
  unfold wI oP; omega

theorem zeI_lt {j q : ℕ} (hj : j < F.s) (hq : q < 2) : F.zeI j q < F.oN := by
  have : (j + 1) * F.Phs ≤ F.s * F.Phs := Nat.mul_le_mul_right _ hj
  rw [Nat.succ_mul] at this
  unfold zeI vpI sI oN; unfold Phs at this ⊢; omega

theorem oP_le_oN : F.oP ≤ F.oN := by unfold oN; omega

theorem Xb_ok : LetsOK F.Xb F.oN := letsOK_ofFn fun u => by
  have hs : 0 < F.s := Nat.pos_of_ne_zero fun h => by have := u.2; simp [h] at this
  obtain ⟨h1, h2, -⟩ := dec2 u.2 hs
  have hd1 : F.k + u / 2 / F.s < F.d := by unfold d; omega
  have hd2 : F.k + u / 2 % F.s < F.d := by unfold d; omega
  have a1 := F.wI_lt hd1 hd2 (q := 0) (by norm_num)
  have a2 := F.wI_lt hd1 hd2 (q := 1) (by norm_num)
  have a3 := F.zeI_lt h2 (q := 0) (by norm_num)
  have a4 := F.zeI_lt h2 (q := 1) (by norm_num)
  have a5 := F.oP_le_oN
  exact varsLt_cmulE (by omega) (by omega) (by omega) (by omega)

theorem BZb_ok : LetsOK F.BZb (F.oN + 2 * (F.s * F.s)) := letsOK_ofFn fun u => by
  have hs : 0 < F.s := Nat.pos_of_ne_zero fun h => by have := u.2; simp [h] at this
  obtain ⟨h1, h2, -⟩ := dec2 u.2 hs
  have hd1 : u / 2 / F.s < F.d := by unfold d; omega
  have hd2 : F.k + u / 2 % F.s < F.d := by unfold d; omega
  have a1 := F.wI_lt hd1 hd2 (q := 0) (by norm_num)
  have a2 := F.wI_lt hd1 hd2 (q := 1) (by norm_num)
  have a3 := F.zeI_lt h2 (q := 0) (by norm_num)
  have a4 := F.zeI_lt h2 (q := 1) (by norm_num)
  have a5 := F.oP_le_oN
  exact varsLt_cmulE (by omega) (by omega) (by omega) (by omega)

theorem xI_lt {i j q : ℕ} (hi : i < F.s) (hj : j < F.s) (hq : q < 2) :
    F.xI i j q < F.oN + 2 * (F.s * F.s) := by
  have := idx_lt hi hj
  unfold xI; omega

theorem bzI_lt {i j q : ℕ} (hi : i < F.k) (hj : j < F.s) (hq : q < 2) :
    F.bzI i j q < F.oH := by
  have := idx_lt hi hj
  unfold bzI oH; omega

theorem hI_lt {m i j q : ℕ} (hi : i < F.s) (hj : j < F.k) (hq : q < 2) :
    F.hI m i j q < F.oH + (m + 1) * F.hsz := by
  have h := idx_lt hi hj
  have e : F.hsz = 2 * (F.s * F.k) := rfl
  have e2 : (m + 1) * F.hsz = m * F.hsz + F.hsz := Nat.succ_mul _ _
  unfold hI; rw [e2]; omega

theorem Hb_ok : LetsOK F.Hb F.oH := letsOK_ofFn fun ⟨u, hu⟩ => by
  simp only [hAt]
  split_ifs with h0
  · trivial
  have hsz0 : 0 < F.hsz := Nat.pos_of_ne_zero fun h => by rw [h, Nat.mul_zero] at hu; omega
  have hk : 0 < F.k := Nat.pos_of_ne_zero fun h => by
    have e : F.hsz = 2 * (F.s * F.k) := rfl
    rw [h] at e; omega
  set m := u / F.hsz - 1 with hm
  set r := u % F.hsz with hr
  have hu' : u = (m + 1) * F.hsz + r := by
    have := Nat.div_add_mod u F.hsz
    have h1 : 1 ≤ u / F.hsz := (Nat.le_div_iff_mul_le hsz0).2 (by omega)
    rw [hm, Nat.sub_add_cancel h1, Nat.mul_comm]; omega
  have hr2 : r < 2 * (F.s * F.k) := Nat.mod_lt _ hsz0
  obtain ⟨h1, h2, -⟩ := dec2 hr2 hk
  unfold hE
  have hnO : F.oP ≤ F.oH := by have := F.oP_le_oN; unfold oH; omega
  have hwi := F.wI_lt (p := F.k + r / 2 / F.k) (c := r / 2 % F.k) (q := r % 2)
    (by unfold d; omega) (by unfold d; omega) (Nat.mod_lt _ (by norm_num))
  refine ⟨⟨trivial, show _ < _ by omega⟩, varsLt_sumE_of fun e he => ?_⟩
  simp only [List.mem_map, List.mem_range] at he
  obtain ⟨l, hl, rfl⟩ := he
  have x0 := F.xI_lt h1 hl (q := 0) (by norm_num)
  have x1 := F.xI_lt h1 hl (q := 1) (by norm_num)
  have g0 := F.hI_lt (m := m) hl h2 (q := 0) (by norm_num)
  have g1 := F.hI_lt (m := m) hl h2 (q := 1) (by norm_num)
  have hxo : F.oN + 2 * (F.s * F.s) ≤ F.oH := by unfold oH; omega
  exact varsLt_cmulE (by omega) (by omega) (by omega) (by omega)

theorem Fb_ok : LetsOK F.Fb F.oF := letsOK_ofFn fun u => by
  have hk : 0 < F.k := Nat.pos_of_ne_zero fun h => by have := u.2; simp [h] at this
  obtain ⟨h1, h2, h3⟩ := dec2 u.2 hk
  unfold fE
  have hnO : F.oP ≤ F.oF := by have := F.oP_le_oN; unfold oF oH; omega
  have hwi := F.wI_lt (p := u / 2 / F.k) (c := u / 2 % F.k) (q := u % 2)
    (by unfold d; omega) (by unfold d; omega) h3
  refine ⟨⟨trivial, show _ < _ by omega⟩, varsLt_sumE_of fun e he => ?_⟩
  simp only [List.mem_map, List.mem_range] at he
  obtain ⟨l, hl, rfl⟩ := he
  have x0 := F.bzI_lt h1 hl (q := 0) (by norm_num)
  have x1 := F.bzI_lt h1 hl (q := 1) (by norm_num)
  have g0 := F.hI_lt (m := F.nI) hl h2 (q := 0) (by norm_num)
  have g1 := F.hI_lt (m := F.nI) hl h2 (q := 1) (by norm_num)
  have hfo : F.oH ≤ F.oF := by unfold oF; omega
  exact varsLt_cmulE (by unfold oF at *; omega) (by unfold oF at *; omega) (by unfold oF; omega)
    (by unfold oF; omega)

theorem fI_lt {i j q : ℕ} (hi : i < F.k) (hj : j < F.k) (hq : q < 2) : F.fI i j q < F.o2 := by
  have := idx_lt hi hj
  unfold fI o2; omega

theorem S2_ok (hK : 1 ≤ F.P2.K) : LetsOK F.S2 F.o2 := by
  refine LetsOK_append (letsOK_ofFn fun u => ?_) ?_
  · simp only [in2E]
    refine ⟨trivial, ?_⟩
    show F.fI _ _ _ < F.o2 + u
    rcases Nat.eq_zero_or_pos F.s2 with hs | hs
    · exfalso
      have := u.2
      simp [Par.nIn, P2, hs] at this
    have hu : (u : ℕ) < 2 * (F.k * F.s2) := u.2
    have h1 : (u : ℕ) / (2 * F.s2) < F.k := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]
      calc (u : ℕ) < 2 * (F.k * F.s2) := hu
        _ = F.k * (2 * F.s2) := by ring
    have h2 : F.k2 + (u : ℕ) / 2 % F.s2 < F.k := by
      have := Nat.mod_lt ((u : ℕ) / 2) hs
      unfold k; omega
    have := F.fI_lt h1 h2 (q := (u : ℕ) % 2) (Nat.mod_lt (u : ℕ) (by norm_num))
    omega
  · simp only [List.length_ofFn]
    exact letsOK_map_shift (F.P2.prog_ok hK)

theorem letsOK_eq {es : List WExp} {t t' : ℕ} (h : LetsOK es t) (e : t = t') : LetsOK es t' :=
  e ▸ h

/-- **The program of two stages is a let-program.** -/
theorem prog_ok (hK1 : 1 ≤ F.P1.K) (hK2 : 1 ≤ F.P2.K) :
    LetsOK F.prog F.nIn0 := by
  unfold prog
  refine LetsOK_append (LetsOK_append (LetsOK_append (LetsOK_append (LetsOK_append
    (LetsOK_append (LetsOK_append (LetsOK_append (F.S1_ok hK1) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_ <;>
    simp only [List.length_append, S1_length, Meq_length, Mw_length, Phi_length, Xb_length,
      BZb_length, Hb_length, Fb_length]
  · exact letsOK_eq F.Meq_ok (by unfold oM; ring)
  · exact letsOK_eq F.Mw_ok (by unfold oM; ring)
  · exact letsOK_eq F.Phi_ok (by unfold oP oM; ring)
  · exact letsOK_eq F.Xb_ok (by unfold oN oP oM; ring)
  · exact letsOK_eq F.BZb_ok (by unfold oN oP oM; ring)
  · exact letsOK_eq F.Hb_ok (by unfold oH oN oP oM; ring)
  · exact letsOK_eq F.Fb_ok (by unfold oF oH oN oP oM; ring)
  · exact letsOK_eq (F.S2_ok hK2) (by unfold o2 oF oH oN oP oM; ring)

end FPar

end FbC

end LinearQuerySynthesis

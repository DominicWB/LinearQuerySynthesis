import LinearQuerySynthesis.Consistency.Generation.Camp.W1b.EnvR
import LinearQuerySynthesis.Consistency.Generation.Camp.W10d.EnvRB

set_option autoImplicit false

/-!
# The environment of the row stage with the bit-level decoder, cut to the ranges `ROKB` reads

`envWRB n p r` has tables that are functions (table `0` is `2^y` at every `y`, the default branch of
`tzR` repeats the last table at every `t ≥ 8`, `tnB = 0`), so it meets neither `TabOK` nor the zero clause
of `EnvOK`. `envWRBb` keeps every table on the range `ROKB` reads and is zero elsewhere, with `tnB t` the
largest entry of table `t`:

* **`rOK_envWRBb`**: `ROKB n p r (envWRBb n p r)`, so **`progRBX_eval_envWRBb`**:
 `progRBX.eval (envWRBb n p r) [] = WireRB.progRB n p r`;
* **`envWRBb_tabOK`**, **`envWRBb_zero`** (every table of index `≥ 98` is zero).
-/

namespace LinearQuerySynthesis

namespace Refined

namespace WRowBT

open SLC SLC.WExp Gen RT XC

section Cut

variable (n p r : ℕ)

/-- The integer tables, cut to the ranges read by the stage. -/
def tzRb (t y : ℕ) : ℤ :=
  if t = 0 then (if y ≤ bdR n p r then 2 ^ y else 0)
  else if t ≤ 3 then tzR n p r t y
  else if t = 4 then (if y < Prm.L n p then tzR n p r 4 y else 0)
  else if t = 5 then (if y < fieldDeg n * fieldDeg n * fieldDeg n then tzR n p r 5 y else 0)
  else if t = 6 then (if y < Prm.J n * S6 n p then tzR n p r 6 y else 0)
  else if t = 7 then (if y < Prm.J n * S7 n then tzR n p r 7 y else 0)
  else if t = 8 then (if y < Prm.J n * S8 n then tzR n p r 8 y else 0)
  else 0

/-- The length of the natural table `t` read by the stage. -/
def tnRng (t : ℕ) : ℕ :=
  if t = 0 then (RowT.mgL (Rl n p r 0)).length
  else if t = 1 then Prm.L n p
  else if t ≤ 4 then Prm.J n * (Prm.L n p + 2)
  else if 10 ≤ t ∧ t < 98 then Prm.J n
  else 0

/-- The natural tables, cut to the ranges read by the stage. -/
def tnRb (t y : ℕ) : ℕ := if y < tnRng n p r t then tnR n p r t y else 0

/-- **The environment of the row stage, cut**, with the bounds `tnB` of its natural tables. -/
def envWRBb : Env :=
  { en := fun j => (prmsR n p r).getD j 0,
    ez := fun j => [WireT.wrR n p r, WireT.wiR n p r].getD j 0,
    tz := tzRb n p r,
    tn := tnRb n p r,
    tnB := fun t => lmax ((List.range (tnRng n p r t)).map (tnRb n p r t)) }

theorem tzRb_eq {t y : ℕ} (h1 : 1 ≤ t) (h3 : t ≤ 3) : tzRb n p r t y = tzR n p r t y := by
  unfold tzRb
  rw [ite_eq_right (show ¬t = 0 by omega), ite_eq_left h3]

theorem tnRb_eq {t y : ℕ} (hy : y < tnRng n p r t) : tnRb n p r t y = tnR n p r t y := by
  unfold tnRb
  rw [ite_eq_left hy]

theorem tnRng_lv {t : ℕ} (h1 : 10 ≤ t) (h2 : t < 98) : tnRng n p r t = Prm.J n := by
  unfold tnRng
  rw [ite_eq_right (show ¬t = 0 by omega), ite_eq_right (show ¬t = 1 by omega),
    ite_eq_right (show ¬t ≤ 4 by omega), ite_eq_left ⟨h1, h2⟩]

theorem tnRng_rd {t : ℕ} (h1 : 2 ≤ t) (h2 : t ≤ 4) : tnRng n p r t = Prm.J n * (Prm.L n p + 2) := by
  unfold tnRng
  rw [ite_eq_right (show ¬t = 0 by omega), ite_eq_right (show ¬t = 1 by omega), ite_eq_left h2]

theorem rd_lt {i j : ℕ} (hi : i < Prm.J n) (hj : j < Prm.L n p + 2) :
    i * (Prm.L n p + 2) + j < tnRng n p r 2 ∧ i * (Prm.L n p + 2) + j < tnRng n p r 3 ∧
      i * (Prm.L n p + 2) + j < tnRng n p r 4 := by
  rw [tnRng_rd n p r (by norm_num) (by norm_num), tnRng_rd n p r (by norm_num) (by norm_num),
    tnRng_rd n p r (by norm_num) (by norm_num)]
  exact ⟨_root_.LinearQuerySynthesis.Refined.WRowT.idx_lt hi hj, _root_.LinearQuerySynthesis.Refined.WRowT.idx_lt hi hj, _root_.LinearQuerySynthesis.Refined.WRowT.idx_lt hi hj⟩

/-- **The cut environment fits the row stage.** -/
theorem rOK_envWRBb : ROKB n p r (envWRBb n p r) where
  h0 := rfl
  hJ := rfl
  hL := rfl
  hK := rfl
  hKM := rfl
  hnIn := rfl
  hcW := rfl
  hqe := rfl
  hq := rfl
  hb := rfl
  hwr := rfl
  hwi := rfl
  hpw := fun x hx => by
    show tzRb n p r 0 x = 2 ^ x
    unfold tzRb
    rw [ite_eq_left rfl, ite_eq_left hx]
  hrow := fun i =>
    { pw := fun x hx => (tzRb_eq n p r (t := 1) (y := x) le_rfl (by norm_num)).trans
        (((rOK_envWRB n p r).hrow i).pw x hx)
      re := fun s hs => (tzRb_eq n p r (t := 2) (y := s) (by norm_num) (by norm_num)).trans
        (((rOK_envWRB n p r).hrow i).re s hs)
      im := fun s hs => (tzRb_eq n p r (t := 3) (y := s) (by norm_num) (by norm_num)).trans
        (((rOK_envWRB n p r).hrow i).im s hs) }
  hpeu := fun u hu => by
    show tzRb n p r 4 u = _
    unfold tzRb
    rw [ite_eq_right (show ¬(4 : ℕ) = 0 by norm_num), ite_eq_right (show ¬(4 : ℕ) ≤ 3 by norm_num),
      ite_eq_left rfl, ite_eq_left hu]
    exact (rOK_envWRB n p r).hpeu u hu
  hrt := fun u hu v hv h hh => by
    have hz : (u * fieldDeg n + v) * fieldDeg n + h < fieldDeg n * fieldDeg n * fieldDeg n :=
      _root_.LinearQuerySynthesis.Refined.WRowT.idx_lt (_root_.LinearQuerySynthesis.Refined.WRowT.idx_lt hu hv) hh
    show tzRb n p r 5 _ = _
    unfold tzRb
    rw [ite_eq_right (show ¬(5 : ℕ) = 0 by norm_num), ite_eq_right (show ¬(5 : ℕ) ≤ 3 by norm_num),
      ite_eq_right (show ¬(5 : ℕ) = 4 by norm_num), ite_eq_left rfl, ite_eq_left hz]
    exact (rOK_envWRB n p r).hrt u hu v hv h hh
  hbn := fun i hi u hu h hh j hj => by
    have hz : (u * fieldDeg n + h) * (Dl n p r i).s + j < S6 n p :=
      lt_of_lt_of_le (_root_.LinearQuerySynthesis.Refined.WRowT.idx_lt (_root_.LinearQuerySynthesis.Refined.WRowT.idx_lt hu hh) hj) (Nat.mul_le_mul_left _ (s_le_sB n p r hi))
    show tzRb n p r 6 (i * S6 n p + _) = _
    unfold tzRb
    rw [ite_eq_right (show ¬(6 : ℕ) = 0 by norm_num), ite_eq_right (show ¬(6 : ℕ) ≤ 3 by norm_num),
      ite_eq_right (show ¬(6 : ℕ) = 4 by norm_num), ite_eq_right (show ¬(6 : ℕ) = 5 by norm_num),
      ite_eq_left rfl, ite_eq_left (_root_.LinearQuerySynthesis.Refined.WRowT.idx_lt hi hz)]
    exact (rOK_envWRB n p r).hbn i hi u hu h hh j hj
  hca := fun i hi j hj k hk h hh => by
    have hs := s_le_sB n p r hi
    have hz : (j * ((Dl n p r i).s + 1) + k) * fieldDeg n + h < S7 n :=
      lt_of_lt_of_le (_root_.LinearQuerySynthesis.Refined.WRowT.idx_lt (_root_.LinearQuerySynthesis.Refined.WRowT.idx_lt hj hk) hh)
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul hs (by omega)))
    show tzRb n p r 7 (i * S7 n + _) = _
    unfold tzRb
    rw [ite_eq_right (show ¬(7 : ℕ) = 0 by norm_num), ite_eq_right (show ¬(7 : ℕ) ≤ 3 by norm_num),
      ite_eq_right (show ¬(7 : ℕ) = 4 by norm_num), ite_eq_right (show ¬(7 : ℕ) = 5 by norm_num),
      ite_eq_right (show ¬(7 : ℕ) = 6 by norm_num), ite_eq_left rfl, ite_eq_left (_root_.LinearQuerySynthesis.Refined.WRowT.idx_lt hi hz)]
    exact (rOK_envWRB n p r).hca i hi j hj k hk h hh
  hcm := fun i hi j hj b hb v hv h hh => by
    have hs := s_le_sB n p r hi
    have hz : ((j * ((Dl n p r i).s + 1) + b) * fieldDeg n + v) * fieldDeg n + h < S8 n :=
      lt_of_lt_of_le (_root_.LinearQuerySynthesis.Refined.WRowT.idx_lt (_root_.LinearQuerySynthesis.Refined.WRowT.idx_lt (_root_.LinearQuerySynthesis.Refined.WRowT.idx_lt hj hb) hv) hh)
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul hs (by omega))))
    show tzRb n p r 8 (i * S8 n + _) = _
    unfold tzRb
    rw [ite_eq_right (show ¬(8 : ℕ) = 0 by norm_num), ite_eq_right (show ¬(8 : ℕ) ≤ 3 by norm_num),
      ite_eq_right (show ¬(8 : ℕ) = 4 by norm_num), ite_eq_right (show ¬(8 : ℕ) = 5 by norm_num),
      ite_eq_right (show ¬(8 : ℕ) = 6 by norm_num), ite_eq_right (show ¬(8 : ℕ) = 7 by norm_num),
      ite_eq_left rfl, ite_eq_left (_root_.LinearQuerySynthesis.Refined.WRowT.idx_lt hi hz)]
    exact (rOK_envWRB n p r).hcm i hi j hj b hb v hv h hh
  hmg := fun x => by
    show tnRb n p r 0 x = _
    unfold tnRb tnRng
    rw [ite_eq_left rfl]
    split_ifs with hx
    · exact (rOK_envWRB n p r).hmg x
    · exact (List.getD_eq_default _ _ (by omega)).symm
  heu := fun u hu => by
    show tnRb n p r 1 u = _
    rw [tnRb_eq n p r (by unfold tnRng; rw [ite_eq_right (by norm_num), ite_eq_left rfl]; exact hu)]
    exact (rOK_envWRB n p r).heu u hu
  hoRd := fun i hi j hj => by
    show tnRb n p r 2 _ = _
    rw [tnRb_eq n p r (rd_lt n p r hi (by omega)).1]
    exact (rOK_envWRB n p r).hoRd i hi j hj
  htt := fun i hi j hj => by
    show tnRb n p r 3 _ = _
    rw [tnRb_eq n p r (rd_lt n p r hi (by omega)).2.1]
    exact (rOK_envWRB n p r).htt i hi j hj
  hpdR := fun i hi j hj => by
    show tnRb n p r 4 _ = _
    rw [tnRb_eq n p r (rd_lt n p r hi (by omega)).2.2]
    exact (rOK_envWRB n p r).hpdR i hi j hj
  hdec := fun i hi j hj => by
    show tnRb n p r (10 + j) i = _
    rw [tnRb_eq n p r (by rw [tnRng_lv n p r (by omega) (by omega)]; exact hi)]
    exact (rOK_envWRB n p r).hdec i hi j hj
  hrn := fun i hi j hj => by
    show tnRb n p r (20 + j) i = _
    rw [tnRb_eq n p r (by rw [tnRng_lv n p r (by omega) (by omega)]; exact hi)]
    exact (rOK_envWRB n p r).hrn i hi j hj
  hc1 := fun i hi j hj => by
    show tnRb n p r (70 + j) i = _
    rw [tnRb_eq n p r (by rw [tnRng_lv n p r (by omega) (by omega)]; exact hi)]
    exact (rOK_envWRB n p r).hc1 i hi j hj
  hc2 := fun i hi j hj => by
    show tnRb n p r (80 + j) i = _
    rw [tnRb_eq n p r (by rw [tnRng_lv n p r (by omega) (by omega)]; exact hi)]
    exact (rOK_envWRB n p r).hc2 i hi j hj
  hbk := fun i hi j hj => by
    show tnRb n p r (90 + j) i = _
    rw [tnRb_eq n p r (by rw [tnRng_lv n p r (by omega) (by omega)]; exact hi)]
    exact (rOK_envWRB n p r).hbk i hi j hj

/-- **The template of the row stage in the cut environment is `WireRB.progRB n p r`.** -/
theorem progRBX_eval_envWRBb : progRBX.eval (envWRBb n p r) [] = WireRB.progRB n p r :=
  progRBX_eval (rOK_envWRBb n p r)

/-- The counted evaluation in the cut environment, shifted by `c`. -/
theorem progRBX_evalC_envWRBb (c : ℕ) :
    (progRBX.evalC (envWRBb n p r) c []).val = (WireRB.progRB n p r).map (XE.shift c) :=
  progRBX_evalC_val (rOK_envWRBb n p r) c

theorem envWRBb_tabOK : (envWRBb n p r).TabOK := by
  intro t y
  show tnRb n p r t y ≤ lmax ((List.range (tnRng n p r t)).map (tnRb n p r t))
  by_cases hy : y < tnRng n p r t
  · have h := getD_le_lmax ((List.range (tnRng n p r t)).map (tnRb n p r t)) y
    rwa [getD_map_range _ _ hy] at h
  · have h : tnRb n p r t y = 0 := by unfold tnRb; rw [ite_eq_right hy]
    rw [h]; exact Nat.zero_le _

/-- **Every table of the cut environment of index `≥ 98` is zero.** -/
theorem envWRBb_zero : ∀ t, 98 ≤ t → ∀ y, (envWRBb n p r).tz t y = 0 ∧ (envWRBb n p r).tn t y = 0 := by
  intro t ht y
  refine ⟨?_, ?_⟩
  · show tzRb n p r t y = 0
    unfold tzRb
    rw [ite_eq_right (show ¬t = 0 by omega), ite_eq_right (show ¬t ≤ 3 by omega),
      ite_eq_right (show ¬t = 4 by omega), ite_eq_right (show ¬t = 5 by omega),
      ite_eq_right (show ¬t = 6 by omega), ite_eq_right (show ¬t = 7 by omega),
      ite_eq_right (show ¬t = 8 by omega)]
  · show tnRb n p r t y = 0
    have h : tnRng n p r t = 0 := by
      unfold tnRng
      rw [ite_eq_right (show ¬t = 0 by omega), ite_eq_right (show ¬t = 1 by omega),
        ite_eq_right (show ¬t ≤ 4 by omega), ite_eq_right (show ¬(10 ≤ t ∧ t < 98) by omega)]
    unfold tnRb
    rw [h, ite_eq_right (Nat.not_lt_zero y)]

end Cut

end WRowBT

end Refined

end LinearQuerySynthesis


import LinearQuerySynthesis.Consistency.Generation.Camp.W1b.EnvR
import LinearQuerySynthesis.Consistency.Generation.Camp.W10d.RowBX
import LinearQuerySynthesis.Gen.Asm

set_option autoImplicit false

/-!
# An environment of the template of `WireRB.progRB`

The environment tables are represented as functions; the corresponding machine-table generators and
`tnB` bounds for the cost layer are constructed in the downstream environment-generation modules.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace WRowBT

open SLC SLC.WExp Gen RT XC



section Params

variable (n p r : ℕ)

/-- A bound of the numbers `s` of the levels. -/
def sB : ℕ := ∑ i ∈ Finset.range (Prm.J n), Prm.s n (i + 1)

/-- The strides of the decoder tables `bn`, `ca`, `cm`. -/
abbrev S6 : ℕ := Prm.L n p * fieldDeg n * sB n
abbrev S7 : ℕ := sB n * (sB n + 1) * fieldDeg n
abbrev S8 : ℕ := sB n * (sB n + 1) * fieldDeg n * fieldDeg n

/-- The numbers of the stage. -/
def prmsR : List ℕ :=
  [WireRS.WWrS n p r - 1, Prm.J n, Prm.L n p, Prm.K₁ n p, WireR.KMr n p r, WireR.nIn n p r,
    WireR.cWBw n p r, Prm.qQ n p + WireR.K2r n p r + Prm.K₁ n p, Prm.qQ n p, Prm.bB n p, S6 n p,
    S7 n, S8 n]

/-- The table `bn` of level `i + 1`, read at `(u m + h) s + j`. -/
def bnF (i z : ℕ) : ℤ :=
  (Dl n p r i).bn (z / (Dl n p r i).s / fieldDeg n) (z / (Dl n p r i).s % fieldDeg n)
    (z % (Dl n p r i).s)

/-- The table `ca` of level `i + 1`, read at `(j (s + 1) + k) m + h`. -/
def caF (i z : ℕ) : ℤ :=
  (Dl n p r i).ca (z / fieldDeg n / ((Dl n p r i).s + 1)) (z / fieldDeg n % ((Dl n p r i).s + 1))
    (z % fieldDeg n)

/-- The table `cm` of level `i + 1`, read at `((j (s + 1) + b) m + v) m + h`. -/
def cmF (i z : ℕ) : ℤ :=
  (Dl n p r i).cm (z / fieldDeg n / fieldDeg n / ((Dl n p r i).s + 1))
    (z / fieldDeg n / fieldDeg n % ((Dl n p r i).s + 1)) (z / fieldDeg n % fieldDeg n)
    (z % fieldDeg n)

/-- The integer tables of the stage. -/
def tzR : ℕ → ℕ → ℤ
  | 0, y => 2 ^ y
  | 1, y => AsmT.rowTabs (Rl n p r 0) 0 y
  | 2, y => AsmT.rowTabs (Rl n p r 0) 1 y
  | 3, y => AsmT.rowTabs (Rl n p r 0) 2 y
  | 4, y => 2 ^ Refined.eu (Prm.L n p) (y + 1)
  | 5, y => GFB.rt n (y / fieldDeg n / fieldDeg n) (y / fieldDeg n % fieldDeg n) (y % fieldDeg n)
  | 6, y => bnF n p r (y / S6 n p) (y % S6 n p)
  | 7, y => caF n p r (y / S7 n) (y % S7 n)
  | _, y => cmF n p r (y / S8 n) (y % S8 n)

/-- The number tables of the levels (number `t - 10`, `t - 20`, … of a level). -/
def tnN (t y : ℕ) : ℕ :=
  if t < 20 then (decNums n p r y).getD (t - 10) 0
  else if t < 70 then (rowNums n p r y).getD (t - 20) 0
  else if t < 80 then (c1Nums n p r y).getD (t - 70) 0
  else if t < 90 then (c2Nums n p r y).getD (t - 80) 0
  else (blkNums n p r y).getD (t - 90) 0

/-- The number tables of the stage. -/
def tnR (t y : ℕ) : ℕ :=
  if t = 0 then (RowT.mgL (Rl n p r 0)).getD y 0
  else if t = 1 then Refined.eu (Prm.L n p) (y + 1)
  else if t = 2 then (Dl n p r (y / (Prm.L n p + 2))).oRd (y % (Prm.L n p + 2))
  else if t = 3 then (Dl n p r (y / (Prm.L n p + 2))).tt (y % (Prm.L n p + 2))
  else if t = 4 then
    (Dl n p r (y / (Prm.L n p + 2))).pdR (WireR.oDe n p r (y / (Prm.L n p + 2))) (y % (Prm.L n p + 2))
  else tnN n p r t y

/-- **The environment of the row stage** from `(n, p, r)`. -/
def envWRB : Env :=
  { en := fun j => (prmsR n p r).getD j 0,
    ez := fun j => [WireT.wrR n p r, WireT.wiR n p r].getD j 0,
    tz := tzR n p r,
    tn := tnR n p r }

theorem s_le_sB {i : ℕ} (hi : i < Prm.J n) : (Dl n p r i).s ≤ sB n :=
  Finset.single_le_sum (f := fun i => Prm.s n (i + 1)) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.2 hi)

theorem bnF_eq {i u h j : ℕ} (hh : h < fieldDeg n) (hj : j < (Dl n p r i).s) :
    bnF n p r i ((u * fieldDeg n + h) * (Dl n p r i).s + j) = (Dl n p r i).bn u h j := by
  unfold bnF
  rw [(_root_.LinearQuerySynthesis.Refined.WRowT.dm (u * fieldDeg n + h) hj).1, (_root_.LinearQuerySynthesis.Refined.WRowT.dm (u * fieldDeg n + h) hj).2, (_root_.LinearQuerySynthesis.Refined.WRowT.dm u hh).1, (_root_.LinearQuerySynthesis.Refined.WRowT.dm u hh).2]

theorem caF_eq {i j k h : ℕ} (hk : k < (Dl n p r i).s + 1) (hh : h < fieldDeg n) :
    caF n p r i ((j * ((Dl n p r i).s + 1) + k) * fieldDeg n + h) = (Dl n p r i).ca j k h := by
  unfold caF
  rw [(_root_.LinearQuerySynthesis.Refined.WRowT.dm (j * ((Dl n p r i).s + 1) + k) hh).1, (_root_.LinearQuerySynthesis.Refined.WRowT.dm (j * ((Dl n p r i).s + 1) + k) hh).2,
    (_root_.LinearQuerySynthesis.Refined.WRowT.dm j hk).1, (_root_.LinearQuerySynthesis.Refined.WRowT.dm j hk).2]

theorem cmF_eq {i j b v h : ℕ} (hb : b < (Dl n p r i).s + 1) (hv : v < fieldDeg n)
    (hh : h < fieldDeg n) :
    cmF n p r i (((j * ((Dl n p r i).s + 1) + b) * fieldDeg n + v) * fieldDeg n + h) =
      (Dl n p r i).cm j b v h := by
  unfold cmF
  rw [(_root_.LinearQuerySynthesis.Refined.WRowT.dm ((j * ((Dl n p r i).s + 1) + b) * fieldDeg n + v) hh).1,
    (_root_.LinearQuerySynthesis.Refined.WRowT.dm ((j * ((Dl n p r i).s + 1) + b) * fieldDeg n + v) hh).2,
    (_root_.LinearQuerySynthesis.Refined.WRowT.dm (j * ((Dl n p r i).s + 1) + b) hv).1, (_root_.LinearQuerySynthesis.Refined.WRowT.dm (j * ((Dl n p r i).s + 1) + b) hv).2,
    (_root_.LinearQuerySynthesis.Refined.WRowT.dm j hb).1, (_root_.LinearQuerySynthesis.Refined.WRowT.dm j hb).2]

theorem tnR_hi {t : ℕ} (ht : 5 ≤ t) (y : ℕ) : tnR n p r t y = tnN n p r t y := by
  unfold tnR
  rw [ite_eq_right (show ¬t = 0 by omega), ite_eq_right (show ¬t = 1 by omega),
    ite_eq_right (show ¬t = 2 by omega), ite_eq_right (show ¬t = 3 by omega),
    ite_eq_right (show ¬t = 4 by omega)]


/-- **The environment fits the row stage.** -/
theorem rOK_envWRB : ROKB n p r (envWRB n p r) where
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
  hpw := fun _ _ => rfl
  hrow := fun i =>
    { pw := fun x hx => (AsmT.rowTabs_ok (Rl n p r i)).pw x hx
      re := fun s hs => (AsmT.rowTabs_ok (Rl n p r i)).re s hs
      im := fun s hs => (AsmT.rowTabs_ok (Rl n p r i)).im s hs }
  hpeu := fun _ _ => rfl
  hrt := fun u _ v hv h hh => by
    show GFB.rt n (((u * fieldDeg n + v) * fieldDeg n + h) / fieldDeg n / fieldDeg n)
      (((u * fieldDeg n + v) * fieldDeg n + h) / fieldDeg n % fieldDeg n)
      (((u * fieldDeg n + v) * fieldDeg n + h) % fieldDeg n) = _
    rw [(_root_.LinearQuerySynthesis.Refined.WRowT.dm (u * fieldDeg n + v) hh).1, (_root_.LinearQuerySynthesis.Refined.WRowT.dm (u * fieldDeg n + v) hh).2, (_root_.LinearQuerySynthesis.Refined.WRowT.dm u hv).1, (_root_.LinearQuerySynthesis.Refined.WRowT.dm u hv).2]
  hbn := fun i hi u hu h hh j hj => by
    have hz : (u * fieldDeg n + h) * (Dl n p r i).s + j < S6 n p :=
      lt_of_lt_of_le (_root_.LinearQuerySynthesis.Refined.WRowT.idx_lt (_root_.LinearQuerySynthesis.Refined.WRowT.idx_lt hu hh) hj) (Nat.mul_le_mul_left _ (s_le_sB n p r hi))
    show bnF n p r ((i * S6 n p + ((u * fieldDeg n + h) * (Dl n p r i).s + j)) / S6 n p)
      ((i * S6 n p + ((u * fieldDeg n + h) * (Dl n p r i).s + j)) % S6 n p) = _
    rw [(_root_.LinearQuerySynthesis.Refined.WRowT.dm i hz).1, (_root_.LinearQuerySynthesis.Refined.WRowT.dm i hz).2, bnF_eq n p r hh hj]
  hca := fun i hi j hj k hk h hh => by
    have hs := s_le_sB n p r hi
    have hz : (j * ((Dl n p r i).s + 1) + k) * fieldDeg n + h < S7 n :=
      lt_of_lt_of_le (_root_.LinearQuerySynthesis.Refined.WRowT.idx_lt (_root_.LinearQuerySynthesis.Refined.WRowT.idx_lt hj hk) hh)
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul hs (by omega)))
    show caF n p r ((i * S7 n + ((j * ((Dl n p r i).s + 1) + k) * fieldDeg n + h)) / S7 n)
      ((i * S7 n + ((j * ((Dl n p r i).s + 1) + k) * fieldDeg n + h)) % S7 n) = _
    rw [(_root_.LinearQuerySynthesis.Refined.WRowT.dm i hz).1, (_root_.LinearQuerySynthesis.Refined.WRowT.dm i hz).2, caF_eq n p r hk hh]
  hcm := fun i hi j hj b hb v hv h hh => by
    have hs := s_le_sB n p r hi
    have hz : ((j * ((Dl n p r i).s + 1) + b) * fieldDeg n + v) * fieldDeg n + h < S8 n :=
      lt_of_lt_of_le (_root_.LinearQuerySynthesis.Refined.WRowT.idx_lt (_root_.LinearQuerySynthesis.Refined.WRowT.idx_lt (_root_.LinearQuerySynthesis.Refined.WRowT.idx_lt hj hb) hv) hh)
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul hs (by omega))))
    show cmF n p r ((i * S8 n + (((j * ((Dl n p r i).s + 1) + b) * fieldDeg n + v) * fieldDeg n + h)) /
      S8 n) ((i * S8 n + (((j * ((Dl n p r i).s + 1) + b) * fieldDeg n + v) * fieldDeg n + h)) %
      S8 n) = _
    rw [(_root_.LinearQuerySynthesis.Refined.WRowT.dm i hz).1, (_root_.LinearQuerySynthesis.Refined.WRowT.dm i hz).2, cmF_eq n p r hb hv hh]
  hmg := fun _ => rfl
  heu := fun _ _ => rfl
  hoRd := fun i _ j hj => by
    show (Dl n p r ((i * (Prm.L n p + 2) + j) / (Prm.L n p + 2))).oRd
      ((i * (Prm.L n p + 2) + j) % (Prm.L n p + 2)) = _
    rw [(_root_.LinearQuerySynthesis.Refined.WRowT.rd_eq n p (i := i) (by omega : j < Prm.L n p + 2)).1,
      (_root_.LinearQuerySynthesis.Refined.WRowT.rd_eq n p (i := i) (by omega : j < Prm.L n p + 2)).2]
  htt := fun i _ j hj => by
    show (Dl n p r ((i * (Prm.L n p + 2) + j) / (Prm.L n p + 2))).tt
      ((i * (Prm.L n p + 2) + j) % (Prm.L n p + 2)) = _
    rw [(_root_.LinearQuerySynthesis.Refined.WRowT.rd_eq n p (i := i) (by omega : j < Prm.L n p + 2)).1,
      (_root_.LinearQuerySynthesis.Refined.WRowT.rd_eq n p (i := i) (by omega : j < Prm.L n p + 2)).2]
  hpdR := fun i _ j hj => by
    show (Dl n p r ((i * (Prm.L n p + 2) + j) / (Prm.L n p + 2))).pdR
      (WireR.oDe n p r ((i * (Prm.L n p + 2) + j) / (Prm.L n p + 2)))
      ((i * (Prm.L n p + 2) + j) % (Prm.L n p + 2)) = _
    rw [(_root_.LinearQuerySynthesis.Refined.WRowT.rd_eq n p (i := i) (by omega : j < Prm.L n p + 2)).1,
      (_root_.LinearQuerySynthesis.Refined.WRowT.rd_eq n p (i := i) (by omega : j < Prm.L n p + 2)).2]
  hdec := fun i _ j hj => by
    show tnR n p r (10 + j) i = _
    rw [tnR_hi n p r (by omega), tnN, ite_eq_left (show 10 + j < 20 by omega),
      Nat.add_sub_cancel_left]
  hrn := fun i _ j hj => by
    show tnR n p r (20 + j) i = _
    rw [tnR_hi n p r (by omega), tnN, ite_eq_right (show ¬20 + j < 20 by omega),
      ite_eq_left (show 20 + j < 70 by omega), Nat.add_sub_cancel_left]
  hc1 := fun i _ j hj => by
    show tnR n p r (70 + j) i = _
    rw [tnR_hi n p r (by omega), tnN, ite_eq_right (show ¬70 + j < 20 by omega),
      ite_eq_right (show ¬70 + j < 70 by omega), ite_eq_left (show 70 + j < 80 by omega),
      Nat.add_sub_cancel_left]
  hc2 := fun i _ j hj => by
    show tnR n p r (80 + j) i = _
    rw [tnR_hi n p r (by omega), tnN, ite_eq_right (show ¬80 + j < 20 by omega),
      ite_eq_right (show ¬80 + j < 70 by omega), ite_eq_right (show ¬80 + j < 80 by omega),
      ite_eq_left (show 80 + j < 90 by omega), Nat.add_sub_cancel_left]
  hbk := fun i _ j _ => by
    show tnR n p r (90 + j) i = _
    rw [tnR_hi n p r (by omega), tnN, ite_eq_right (show ¬90 + j < 20 by omega),
      ite_eq_right (show ¬90 + j < 70 by omega), ite_eq_right (show ¬90 + j < 80 by omega),
      ite_eq_right (show ¬90 + j < 90 by omega), Nat.add_sub_cancel_left]

/-- **The template of the row stage, in the environment from `(n, p, r)`, is `WireRB.progRB n p r`.** -/
theorem progRBX_eval_envWRB : progRBX.eval (envWRB n p r) [] = WireRB.progRB n p r :=
  progRBX_eval (rOK_envWRB n p r)

/-- The counted evaluation in the environment from `(n, p, r)`, shifted by `c`. -/
theorem progRBX_evalC_envWRB (c : ℕ) :
    (progRBX.evalC (envWRB n p r) c []).val = (WireRB.progRB n p r).map (XE.shift c) :=
  progRBX_evalC_val (rOK_envWRB n p r) c

end Params

end WRowBT

end Refined

end LinearQuerySynthesis


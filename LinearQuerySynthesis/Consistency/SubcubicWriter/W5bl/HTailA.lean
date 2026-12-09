import LinearQuerySynthesis.Consistency.SubcubicWriter.W5m.RoutesPublic
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5aw.HSplit
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5bl.TailProg

set_option autoImplicit false

/-!
The feedback plan's gates `((hlay H b grid).tail padded).gs` are, by `plan_split_concrete`, one kernel
product of the two routed factors at `offZ` (`gate_twin'`) followed by `m + 1` kernel powers from
the product's output port (`portOf_twin'`, `powers_twin'`). The program `Tail.tailP`
(`TailProg.lean`) splits the five ports `portsEnc` at `aR` into their addresses (`encPort_length`),
copies the two routed factors (`routeG_twin_concrete`, `routeP_twin_concrete` in `W5m/RoutesPublic.lean`)
and the output port to the heap, and
calls the product and the powers. The kernel's gate list sits at `aK` and its output table at
`aK + 3 |gs|` (`heapAt_take`, `heapAt_drop`); the kernel's gates read below `p + |gs|` by
`kernel_reads` from `FrontOK.cert`.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace FrontTwin

namespace HorG

noncomputable section

open IBC IBC.LP SLC TwinRC HornerTwin OracleRecords RecursiveSchedule RecordRoot
open IBC.LP.HorE Exec Gen ComplexWireChain ComplexFeedback ComplexFeedbackRoute ComplexFeedbackInput
open ComplexFeedbackFull HorW

namespace Tail

/-! ## Shapes of the target twins used -/

/-- Routed-factor twin contract at site map `f` (discharged by `routeG_twin_concrete` / `routeP_twin_concrete` in `W5m/RoutesPublic.lean`). -/
abbrev RtTwin (T : LProg) (C : ℕ) (f : ∀ {d s : ℕ}, Idx d s → Idx d s → Entry d s) : Prop :=
  ∀ (d s W e z o : ℕ) (R : Ports d s) (aA aB aC aD aZ : ℕ),
    IsTwin T 11 (fun xs m => xs = [(d : ℤ), (s : ℤ), (W : ℤ), (e : ℤ), (z : ℤ), (o : ℤ), (aA : ℤ),
          (aB : ℤ), (aC : ℤ), (aD : ℤ), (aZ : ℤ)] ∧ PortsAt m W R aA aB aC aD aZ)
      (fun _ _ => encPort W (route R W e z o f))
      (fun _ => C * ((d + s + 1) * (d + s + 1) * (W + 1)))
      (fun _ => (16 * (d + s + 1) * (d + s + 1) * (W + 1) + e).size + C)

/-- Interface predicate for `gate_twin'`. -/
abbrev GtTwin (T : LProg) (C : ℕ) : Prop :=
  ∀ (K : Kernel) (a b c base z : ℕ) (A : Port a b) (B : Port b c)
    (aA aB aG : ℕ), (∀ g ∈ K.gs, g.Reads (K.p + K.gs.length)) →
    IsTwin T 11 (fun xs m => xs = [(base : ℤ), (z : ℤ), (K.W : ℤ), ((K.k ^ K.h : ℕ) : ℤ), (a : ℤ), (b : ℤ),
          (c : ℤ), (aA : ℤ), (aB : ℤ), (aG : ℤ), (K.gs.length : ℤ)] ∧
        HeapAt m aA (encPort K.W A) ∧ HeapAt m aB (encPort K.W B) ∧ HeapAt m aG (encGtL K.gs))
      (fun _ _ => encGtL (gate K base z A B))
      (fun _ => C * ((K.k ^ K.h + 1) ^ 2 * (K.W + 1) + K.gs.length))
      (fun _ => (base + K.cost).size + C)

/-- Interface predicate for `portOf_twin'`. -/
abbrev POTwin (T : LProg) (C : ℕ) : Prop :=
  ∀ (K : Kernel) (a c base : ℕ) (ha : a ≤ K.k ^ K.h)
    (hc : c ≤ K.k ^ K.h) (aT : ℕ),
    IsTwin T 7 (fun xs m => xs = [(base : ℤ), ((K.p + K.gs.length : ℕ) : ℤ), (K.W : ℤ), ((K.k ^ K.h : ℕ) : ℤ),
          (a : ℤ), (c : ℤ), (aT : ℤ)] ∧ HeapAt m aT (encPort K.W (kOut K)))
      (fun _ _ => encPort K.W (portOf K base ha hc))
      (fun _ => C * ((a + 1) * (c + 1) * (K.W + 1)))
      (fun _ => (base + K.cost).size + C)

/-- Interface predicate for `powers_twin'`. -/
abbrev PwTwin (T : LProg) (C : ℕ) : Prop :=
  ∀ (K : Kernel) (d base z o u : ℕ) (H : d + d ≤ K.k ^ K.h)
    (A : Port (d + d) (d + d)) (aA aG aT : ℕ), (∀ g ∈ K.gs, g.Reads (K.p + K.gs.length)) →
    IsTwin T 11 (fun xs m => xs = [(base : ℤ), (z : ℤ), (o : ℤ), (u : ℤ), (d : ℤ), (K.W : ℤ),
          ((K.k ^ K.h : ℕ) : ℤ), (K.gs.length : ℤ), (aA : ℤ), (aG : ℤ), (aT : ℤ)] ∧
        HeapAt m aA (encPort K.W A) ∧ HeapAt m aG (encGtL K.gs) ∧ HeapAt m aT (encPort K.W (kOut K)))
      (fun _ _ => encGtL (ComplexGram.powers K base z o H A u).gs)
      (fun _ => C * (u + 1) * ((K.k ^ K.h + 1) ^ 2 * (K.W + 1) + K.gs.length))
      (fun _ => (base + (u + 1) * K.cost).size + C)

/-! ## Small helpers -/

/-- `bind` on a growing suffix of a fixed parameter list. -/
theorem bindA {body : LProg} {k : ℕ} {L l : List ℤ} {P : Mem → Prop} {o : Op} {a b : Atom} {x : ℤ}
    {out : List ℤ} {WB B : ℕ} (ha : a.WS k) (hb : b.WS k)
    (hv : o.app (a.ev (L ++ l)) (b.ev (L ++ l)) = x) (hx : ∀ Z m, P m → B ≤ Z → MemB Z m → x.natAbs < 2 ^ Z)
    (h : IsTwin body (k + 1) (fun ys m => ys = L ++ (l ++ [x]) ∧ P m) (fun _ _ => out) (fun _ => WB)
      (fun _ => B)) :
    IsTwin (.bind o a b body) k (fun ys m => ys = L ++ l ∧ P m) (fun _ _ => out) (fun _ => 1 + WB)
      (fun _ => B) :=
  bindE ha hb hv hx (by simpa only [List.append_assoc] using h)

theorem heapAt_eq {m : Mem} {a a' : ℕ} {l : List ℤ} (h : HeapAt m a l) (e : a = a') : HeapAt m a' l := e ▸ h

theorem small_le {t w x : ℕ} (ht : 1 ≤ t) (hw : 1 ≤ w) (hx : x ≤ t) : x ≤ t * t * w :=
  calc x ≤ t * 1 * 1 := by simpa using hx
    _ ≤ t * t * w := Nat.mul_le_mul (Nat.mul_le_mul_left _ ht) hw

theorem lin_le {t w x W : ℕ} (ht : 1 ≤ t) (hx : x ≤ t) (hW : W ≤ w) : x * W ≤ t * t * w :=
  calc x * W ≤ t * w := Nat.mul_le_mul hx hW
    _ = t * 1 * w := by ring
    _ ≤ t * t * w := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ht)

theorem quad_le {t w d s W : ℕ} (hd : d ≤ t) (hs : s ≤ t) (hW : W ≤ w) : d * (s * W) ≤ t * t * w :=
  calc d * (s * W) = d * s * W := by ring
    _ ≤ t * t * w := Nat.mul_le_mul (Nat.mul_le_mul hd hs) hW

/-! ## The numbers of the program -/

section Defs

variable {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p)) (b : ℕ) (grid : List ℕ)

/-- `d + d` (`d = dim i`). -/
def dd : ℕ := dim H.C i + dim H.C i

/-- `s + s` (`s = drop (i+1)`). -/
def ss : ℕ := H.C.drop (i + 1) + H.C.drop (i + 1)

/-- The length of the port `A`. -/
def nA : ℕ := dd H * (dd H * H.F.K.W)

/-- The length of the ports `B` and `C`. -/
def nB : ℕ := dd H * (ss H * H.F.K.W)

/-- The length of the ports `D` and `Z`. -/
def nD : ℕ := ss H * (ss H * H.F.K.W)

/-- The values of levels `31`–`41`. -/
def V1 (aR : ℕ) : List ℤ :=
  [((dd H : ℕ) : ℤ), ((ss H : ℕ) : ℤ), ((dd H * H.F.K.W : ℕ) : ℤ), ((ss H * H.F.K.W : ℕ) : ℤ),
    ((nA H : ℕ) : ℤ), ((nB H : ℕ) : ℤ), ((nD H : ℕ) : ℤ), ((aR + nA H : ℕ) : ℤ),
    ((aR + nA H + nB H : ℕ) : ℤ), ((aR + nA H + nB H + nB H : ℕ) : ℤ),
    ((aR + nA H + nB H + nB H + nD H : ℕ) : ℤ)]

theorem pad : side (hlay H b grid).d (hlay H b grid).s + side (hlay H b grid).d (hlay H b grid).s ≤
    (hlay H b grid).kernel.k ^ (hlay H b grid).kernel.h := (H.F.stage.hor b grid).padded

/-- The first routed factor, read at the kernel's width. -/
def gE : List ℤ := encPort (hlay H b grid).kernel.W (route (hlay H b grid).ports (hlay H b grid).kernel.W
  (hlay H b grid).e (hlay H b grid).z (hlay H b grid).o gSite)

/-- The second routed factor. -/
def pE : List ℤ := encPort (hlay H b grid).kernel.W (route (hlay H b grid).ports (hlay H b grid).kernel.W
  (hlay H b grid).e (hlay H b grid).z (hlay H b grid).o pSite)

/-- The output port of the first product. -/
def oE : List ℤ := encPort (hlay H b grid).kernel.W (portOf (hlay H b grid).kernel (hlay H b grid).offZ
  (pad H b grid) (pad H b grid))

/-- The first product's gates. -/
def gOut : List ℤ := encGtL (gate (hlay H b grid).kernel (hlay H b grid).offZ (hlay H b grid).z
  (route (hlay H b grid).ports (hlay H b grid).kernel.W (hlay H b grid).e (hlay H b grid).z (hlay H b grid).o gSite)
  (route (hlay H b grid).ports (hlay H b grid).kernel.W (hlay H b grid).e (hlay H b grid).z (hlay H b grid).o pSite))

/-- The kernel powers' gates. -/
def wOut : List ℤ := encGtL (ComplexGram.powers (hlay H b grid).kernel
  ((hlay H b grid).offZ + (hlay H b grid).kernel.cost) (hlay H b grid).z (hlay H b grid).o
  (pad H b grid) (portOf (hlay H b grid).kernel (hlay H b grid).offZ (pad H b grid) (pad H b grid))
  ((hlay H b grid).m + 1)).gs

variable (aK aP aG aR : ℕ)

/-- Level `42`. -/
def L1 : List ℤ := hgArgs H b aK aP aG grid ++ [(aR : ℤ)] ++ V1 H aR

/-- Level `45`. -/
def L2 (a1 : ℕ) : List ℤ :=
  L1 H b grid aK aP aG aR ++ [((gE H b grid).length : ℤ), ((a1 + (gE H b grid).length : ℕ) : ℤ), (a1 : ℤ)]

/-- Level `48`. -/
def L3 (a1 a2 : ℕ) : List ℤ :=
  L2 H b grid aK aP aG aR a1 ++ [((pE H b grid).length : ℤ), ((a2 + (pE H b grid).length : ℕ) : ℤ), (a2 : ℤ)]

/-- Level `51`. -/
def L4 (a1 a2 : ℕ) : List ℤ :=
  L3 H b grid aK aP aG aR a1 a2 ++ [((dim H.C i + H.C.drop (i + 1) : ℕ) : ℤ),
    ((side (dim H.C i) (H.C.drop (i + 1)) : ℕ) : ℤ),
    ((side (dim H.C i) (H.C.drop (i + 1)) + side (dim H.C i) (H.C.drop (i + 1)) : ℕ) : ℤ)]

/--
 The heap the part reads: the kernel emission at `aK` and the five ports at `aR` (the selector
pins and the grid word of `HgHeap` are not read).
-/
def P0 (m : Mem) : Prop :=
  HeapAt m aK (encGtL H.F.K.gs ++ encPort H.F.K.W (kOut H.F.K)) ∧ HeapAt m aR (portsEnc H b grid)

theorem hp0 : HP (P0 H b grid aK aR) := (hp_heapAt _ _).and (hp_heapAt _ _)

end Defs

/-! ## Facts -/

section Facts

variable {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p)) (b : ℕ) (grid : List ℕ)

theorem tail_gs : encGtL ((hlay H b grid).tail (H.F.stage.hor b grid).padded).gs =
    gOut H b grid ++ wOut H b grid := by
  rw [gOut, wOut, ← encGtL_append]
  exact congrArg encGtL (plan_split_concrete _ _ _ _ _ _ _ _).1

theorem t_le : dim H.C i + H.C.drop (i + 1) + 1 ≤ frontDim H := by have := dimi_le H; unfold frontDim; omega

theorem w_le : H.F.K.W + 1 ≤ frontWid H := by unfold frontWid; omega

/-- The routing scale. -/
theorem tw_le : (dim H.C i + H.C.drop (i + 1) + 1) * (dim H.C i + H.C.drop (i + 1) + 1) * (H.F.K.W + 1) ≤
    frontWork H :=
  (ddw_le H (t_le H) (w_le H)).trans (X_le_work H)

/-- The routing scale at the layout's fields. -/
theorem tw_lay : ((hlay H b grid).d + (hlay H b grid).s + 1) * ((hlay H b grid).d + (hlay H b grid).s + 1) *
    ((hlay H b grid).kernel.W + 1) ≤ frontWork H := by
  rw [lay_d, lay_s, lay_kernel]; exact tw_le H

/-- The routing calls' bit bound. -/
theorem rt_bnd : 16 * ((hlay H b grid).d + (hlay H b grid).s + 1) * ((hlay H b grid).d + (hlay H b grid).s + 1) *
    ((hlay H b grid).kernel.W + 1) + (hlay H b grid).e ≤ 17 * frontWork H := by
  have h1 := tw_lay H b grid
  have h2 := e_le H b grid
  have e : 16 * ((hlay H b grid).d + (hlay H b grid).s + 1) * ((hlay H b grid).d + (hlay H b grid).s + 1) *
      ((hlay H b grid).kernel.W + 1) = 16 * (((hlay H b grid).d + (hlay H b grid).s + 1) *
      ((hlay H b grid).d + (hlay H b grid).s + 1) * ((hlay H b grid).kernel.W + 1)) := by ring
  omega

theorem vals_le : dd H ≤ 2 * frontWork H ∧ ss H ≤ 2 * frontWork H ∧ dd H * H.F.K.W ≤ 2 * frontWork H ∧
    ss H * H.F.K.W ≤ 2 * frontWork H ∧ nA H ≤ 4 * frontWork H ∧ nB H ≤ 4 * frontWork H ∧
    nD H ≤ 4 * frontWork H ∧ dim H.C i + H.C.drop (i + 1) ≤ frontWork H ∧
    side (dim H.C i) (H.C.drop (i + 1)) ≤ 2 * frontWork H ∧
    side (dim H.C i) (H.C.drop (i + 1)) + side (dim H.C i) (H.C.drop (i + 1)) ≤ 4 * frontWork H := by
  have hF := tw_le H
  set t := dim H.C i + H.C.drop (i + 1) + 1 with ht
  set w := H.F.K.W + 1 with hw
  have h1 : 1 ≤ t := by omega
  have h2 : 1 ≤ w := by omega
  have hd : dim H.C i ≤ t := by omega
  have hs : H.C.drop (i + 1) ≤ t := by omega
  have hW : H.F.K.W ≤ w := by omega
  have a1 := small_le h1 h2 hd
  have a2 := small_le h1 h2 hs
  have a3 := lin_le h1 hd hW
  have a4 := lin_le h1 hs hW
  have a5 := quad_le hd hd hW
  have a6 := quad_le hd hs hW
  have a7 := quad_le hs hs hW
  have a8 := small_le h1 h2 (show dim H.C i + H.C.drop (i + 1) ≤ t by omega)
  have e1 : dd H * H.F.K.W = dim H.C i * H.F.K.W + dim H.C i * H.F.K.W := by unfold dd; ring
  have e2 : ss H * H.F.K.W = H.C.drop (i + 1) * H.F.K.W + H.C.drop (i + 1) * H.F.K.W := by unfold ss; ring
  have e3 : nA H = 4 * (dim H.C i * (dim H.C i * H.F.K.W)) := by unfold nA dd; ring
  have e4 : nB H = 4 * (dim H.C i * (H.C.drop (i + 1) * H.F.K.W)) := by unfold nB dd ss; ring
  have e5 : nD H = 4 * (H.C.drop (i + 1) * (H.C.drop (i + 1) * H.F.K.W)) := by unfold nD ss; ring
  unfold side
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold dd; omega
  · unfold ss; omega
  · rw [e1]; omega
  · rw [e2]; omega
  · rw [e3]; omega
  · rw [e4]; omega
  · rw [e5]; omega
  · omega
  · omega
  · omega

theorem portsEnc_len : (portsEnc H b grid).length = nA H + nB H + nB H + nD H + nD H := by
  simp only [portsEnc, List.length_append, encPort_length, lay_d, lay_s, nA, nB, nD, dd, ss]
  ring

/-- **The five ports at their addresses.** -/
theorem portsAt_of {m : Mem} {aR : ℕ} (h : HeapAt m aR (portsEnc H b grid)) :
    PortsAt m (hlay H b grid).kernel.W (hlay H b grid).ports aR (aR + nA H) (aR + nA H + nB H)
      (aR + nA H + nB H + nB H) (aR + nA H + nB H + nB H + nD H) := by
  unfold portsEnc at h
  have hZ := TW5.heapAt_drop h
  have h4 := TW5.heapAt_take h
  have hD := TW5.heapAt_drop h4
  have h3 := TW5.heapAt_take h4
  have hC := TW5.heapAt_drop h3
  have h2 := TW5.heapAt_take h3
  have hB := TW5.heapAt_drop h2
  have hA := TW5.heapAt_take h2
  simp only [List.length_append, encPort_length, lay_d, lay_s] at hZ hD hC hB
  refine ⟨hA, heapAt_eq hB ?_, heapAt_eq hC ?_, heapAt_eq hD ?_, heapAt_eq hZ ?_⟩ <;>
    · simp only [nA, nB, nD, dd, ss]; ring

theorem ker_le : ((hlay H b grid).kernel.k ^ (hlay H b grid).kernel.h + 1) ^ 2 *
    ((hlay H b grid).kernel.W + 1) + (hlay H b grid).kernel.gs.length ≤ frontX H := by
  rw [lay_kernel]
  have : H.F.K.gs.length ≤ H.F.K.cost := by unfold Kernel.cost; omega
  have := ker_le_X H
  unfold frontKer at *
  omega

theorem kk_le : ((hlay H b grid).kernel.k ^ (hlay H b grid).kernel.h + 1) *
    ((hlay H b grid).kernel.k ^ (hlay H b grid).kernel.h + 1) * ((hlay H b grid).kernel.W + 1) ≤
    frontWork H := by
  have := ker_le H b grid
  have := X_le_work H
  rw [← sq]; omega

/-- The output port's scale. -/
theorem side_le : (side (hlay H b grid).d (hlay H b grid).s + side (hlay H b grid).d (hlay H b grid).s + 1) *
    (side (hlay H b grid).d (hlay H b grid).s + side (hlay H b grid).d (hlay H b grid).s + 1) *
    ((hlay H b grid).kernel.W + 1) ≤ frontWork H := by
  have h := pad H b grid
  have h1 := Nat.add_le_add_right h 1
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul h1 h1)).trans (kk_le H b grid)

/-- A port read at sides at most the kernel's radix fits the work. -/
theorem port_len_le {a c : ℕ} (ha : a ≤ (hlay H b grid).kernel.k ^ (hlay H b grid).kernel.h)
    (hc : c ≤ (hlay H b grid).kernel.k ^ (hlay H b grid).kernel.h) (P : Port a c) :
    (encPort (hlay H b grid).kernel.W P).length ≤ frontWork H := by
  rw [encPort_length]
  have := kk_le H b grid
  have := Nat.mul_le_mul (Nat.mul_le_mul
    (show a ≤ (hlay H b grid).kernel.k ^ (hlay H b grid).kernel.h + 1 by omega)
    (show c ≤ (hlay H b grid).kernel.k ^ (hlay H b grid).kernel.h + 1 by omega))
    (show (hlay H b grid).kernel.W ≤ (hlay H b grid).kernel.W + 1 by omega)
  omega

theorem gE_le : (gE H b grid).length ≤ frontWork H := port_len_le H b grid (pad H b grid) (pad H b grid) _

theorem pE_le : (pE H b grid).length ≤ frontWork H := port_len_le H b grid (pad H b grid) (pad H b grid) _

theorem oE_le : (oE H b grid).length ≤ frontWork H := port_len_le H b grid (pad H b grid) (pad H b grid) _

theorem cost_le' : (hlay H b grid).kernel.cost ≤ frontWork H := by rw [lay_kernel]; exact cost_le H

/-- `(m + 2)` kernel products fit the work. -/
theorem mcost_le : ((hlay H b grid).m + 1 + 1) * (hlay H b grid).kernel.cost ≤ frontWork H ∧
    ((hlay H b grid).m + 1 + 1) * (((hlay H b grid).kernel.k ^ (hlay H b grid).kernel.h + 1) ^ 2 *
      ((hlay H b grid).kernel.W + 1) + (hlay H b grid).kernel.gs.length) ≤ frontWork H := by
  have h1 : (hlay H b grid).m + 1 + 1 ≤ frontCnt H := by rw [lay_m]; unfold frontCnt; omega
  have h2 : (hlay H b grid).kernel.cost ≤ frontX H := by
    rw [lay_kernel]
    have : H.F.K.cost ≤ frontKer H := by unfold frontKer; omega
    have := ker_le_X H; omega
  have h3 := cntX_le_work H
  exact ⟨(Nat.mul_le_mul h1 h2).trans h3, (Nat.mul_le_mul h1 (ker_le H b grid)).trans h3⟩

theorem m_le : (hlay H b grid).m + 1 + 1 ≤ frontWork H := by
  have h1 : (hlay H b grid).m + 1 + 1 ≤ frontCnt H := by rw [lay_m]; unfold frontCnt; omega
  have h2 := cntX_le_work H
  have h3 := Nat.mul_le_mul_left (frontCnt H) (frontX_pos H)
  omega

/-- A number below `offZ + k · frontWork` fits the bit bound. -/
theorem bnd {P : Mem → Prop} (C k x : ℕ) (hk : k ≤ C) (hx : x ≤ (hlay H b grid).offZ + k * frontWork H) :
    ∀ Z m, P m → hgB H b grid C ≤ Z → MemB Z m → ((x : ℤ)).natAbs < 2 ^ Z :=
  natB (N := frontNum H + (hlay H b grid).offZ + C * frontWork H)
    (by have := Nat.mul_le_mul_right (frontWork H) hk; omega) (by unfold hgB; omega)

theorem size_le_hgB (C x c : ℕ) (hx : x ≤ (hlay H b grid).offZ + C * frontWork H) (hc : c ≤ C) :
    x.size + c ≤ hgB H b grid C := by
  unfold hgB
  have := Nat.size_le_size (show x ≤ frontNum H + (hlay H b grid).offZ + C * frontWork H by omega)
  omega

theorem C_le_hgB (C : ℕ) : C ≤ hgB H b grid C := by unfold hgB; omega

end Facts

end Tail

end

end HorG

end FrontTwin

end RandomSubcubic

end LinearQuerySynthesis

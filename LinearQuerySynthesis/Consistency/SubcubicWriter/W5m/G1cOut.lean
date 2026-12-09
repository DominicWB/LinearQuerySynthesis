import LinearQuerySynthesis.Consistency.SubcubicWriter.W5m.G1cOutProg
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5m.G1cPort
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5m.G1cAligned

set_option autoImplicit false

/-! Supporting definitions and lemmas (`envB_append`, `heapAt_append_self`, `iterM_push`, `topV`, `Iv`, `Jv`, ...). -/

namespace LinearQuerySynthesis.RandomSubcubic.HornerTwin

open IBC IBC.LP IBC.LP.TW5 SLC ComplexWireChain ComplexFeedback ComplexFeedbackRoute ComplexFeedbackInput
  ComplexFeedbackFull

theorem envB_append {Z : ℕ} {xs : List ℤ} {l : List ℕ} (h : EnvB Z xs) (hl : ∀ n ∈ l, n < 2 ^ Z) :
    EnvB Z (xs ++ encL l) := by
  intro x hx
  rcases List.mem_append.1 hx with hx | hx
  · exact h x hx
  · simp only [encL, List.mem_map] at hx
    obtain ⟨n, hn, rfl⟩ := hx
    simpa using hl n hn

theorem heapAt_append_self (b h : List ℤ) (l : List ℤ) : HeapAt ⟨b, h ++ l⟩ h.length l := by
  refine ⟨by simp, fun j hj => ?_⟩
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right]

/-- Iterating steps that each append one heap cell. -/
theorem iterM_push {Q : Mem → Prop} (f : ℕ → Mem → Mem) (g : ℕ → ℤ) (n : ℕ)
    (hf : ∀ i m, i < n → Q m → f i m = ⟨m.buf, m.heap ++ [g i]⟩) (hQ : ∀ m x, Q m → Q ⟨m.buf, m.heap ++ [x]⟩) :
    ∀ r i m, i + r ≤ n → Q m → iterM f i r m = ⟨m.buf, m.heap ++ (List.range' i r).map g⟩
  | 0, i, m, _, _ => by simp [iterM]
  | r + 1, i, m, hr, hm => by
    rw [iterM, hf i m (by omega) hm, iterM_push f g n hf hQ r (i + 1) _ (by omega) (hQ m _ hm)]
    simp [List.range'_succ]

section Num

variable (Wd N cost Pn d s base z e m grid target : ℕ) (imag : Bool) (i j aK : ℕ)

/-- The top identifier of the last kernel product. -/
def topV : ℕ := base + (m + 1) * cost

/-- Row and column of the read kernel output. -/
def Iv : ℕ := (if imag then d + s + d else 0) + i
def Jv : ℕ := d + s + j

/-- The parameters (numbers). -/
def L16 : List ℤ := [(Wd : ℤ), (N : ℤ), (cost : ℤ), (Pn : ℤ), (d : ℤ), (s : ℤ), (base : ℤ), (e : ℤ), (m : ℤ),
  (grid : ℤ), (target : ℤ), (z : ℤ), (if imag then 1 else 0), (i : ℤ), (j : ℤ), (aK : ℤ)]

/-- The values bound by the prefix (levels `17 … 28`). -/
def V12 : List ℕ :=
  [m + 1, (m + 1) * cost, topV cost base m, d + s, d + s + d, (if imag then d + s + d else 0), Iv d s imag i,
    Jv d s j, Iv d s imag i * N, Iv d s imag i * N + Jv d s j, (Iv d s imag i * N + Jv d s j) * Wd,
    aK + (Iv d s imag i * N + Jv d s j) * Wd]

/-- The parameters of the wire loop. -/
def FLx (L : ℕ) : List ℤ :=
  L16 Wd N cost Pn d s base z e m grid target imag i j aK ++ [(L : ℤ)] ++ encL (V12 Wd N cost d s base m imag i j aK)

def ops12 : List (Op × Atom × Atom) :=
  [(.add, av 8, al 1), (.mul, av 17, av 2), (.add, av 6, av 18), (.add, av 4, av 5),
    (.add, av 20, av 4), (.mul, av 12, av 21), (.add, av 22, av 13), (.add, av 20, av 14), (.mul, av 23, av 1),
    (.add, av 25, av 24), (.mul, av 26, av 0), (.add, av 15, av 27)]

theorem chain_ops12 (L : ℕ) :
    chain (L16 Wd N cost Pn d s base z e m grid target imag i j aK ++ [(L : ℤ)]) ops12 =
      FLx Wd N cost Pn d s base z e m grid target imag i j aK L := by
  simp only [chain, ops12, L16, FLx, Atom.ev, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ,
    List.getD_cons_zero]
  cases imag <;> simp [V12, encL, topV, Iv, Jv]

end Num

section Twin

variable (Wd N cost Pn d s base z e m grid target : ℕ) (imag : Bool) (i j aK : ℕ) (T : Port N N)
  (hI : Iv d s imag i < N) (hJ : Jv d s j < N) (hc : 1 ≤ cost) (Bc : ℕ)
  (hv : ∀ Z, Bc ≤ Z → 8 * ((N + 1) * (N + 1) * (Wd + 1) + base + (m + 1) * cost + Pn + (m + 1) * (e + e) + grid +
    target + d + s) + 8 ≤ 2 ^ Z)
  (hBc : ((m + 1) * (e + e) + grid + target).size + 3 ≤ Bc)

/-- Wire `t` of the word before rounding. -/
def gW (t : ℕ) : ℕ := topV cost base m + min (extPort T (Iv d s imag i) (Jv d s j) t) Pn

/-- The word before rounding. -/
def wsW : List ℕ := (List.range Wd).map (gW N cost Pn d s base m imag i j T)

include hI hJ in
theorem pinB_run (L t : ℕ) (ht : t < Wd) (mm : Mem) (hT : HeapAt mm aK (encPort Wd T)) :
    pinB.run (FLx Wd N cost Pn d s base z e m grid target imag i j aK L ++ [(t : ℤ)]) mm =
      ⟨mm.buf, mm.heap ++ [((gW N cost Pn d s base m imag i j T t : ℕ) : ℤ)]⟩ := by
  have hr := port_read T hT (Iv d s imag i) (Jv d s j) t hI hJ ht
  simp only [pinB, LProg.run, FLx, L16, V12, encL, List.map_cons, List.map_nil, Atom.ev, Op.app, List.cons_append,
    List.nil_append, List.getD_cons_succ, List.getD_cons_zero]
  have e1 : ((((aK + (Iv d s imag i * N + Jv d s j) * Wd : ℕ) : ℤ) + (t : ℤ))).toNat =
      aK + (Iv d s imag i * N + Jv d s j) * Wd + t := by omega
  rw [e1, hr]
  simp only [gW, Mem.mk.injEq, true_and, List.append_cancel_left_eq, List.cons.injEq, and_true]
  push_cast
  omega

theorem pinB_work (ys : List ℤ) (mm : Mem) : pinB.work ys mm = 8 := by
  simp [pinB, LProg.work]

include hI hJ hv in
theorem pinB_fits (L t : ℕ) (ht : t < Wd) (mm : Mem) (hT : HeapAt mm aK (encPort Wd T)) (Z : ℕ) (hB : Bc ≤ Z)
    (hM : MemB Z mm) (h2 : mm.heap.length + 8 < 2 ^ Z) :
    pinB.Fits Z (FLx Wd N cost Pn d s base z e m grid target imag i j aK L ++ [(t : ℤ)]) mm := by
  have hr := port_read T hT (Iv d s imag i) (Jv d s j) t hI hJ ht
  have hl := hT.1
  rw [encPort_length] at hl
  have hZ := hv Z hB
  have hu := getD_lt_of hM.2.1 (aK + (Iv d s imag i * N + Jv d s j) * Wd + t)
  rw [hr] at hu
  simp only [Int.natAbs_natCast] at hu
  have hh := hM.2.2.2
  have hIN : (Iv d s imag i * N + Jv d s j + 1) * Wd ≤ N * (N * Wd) := by
    have : Iv d s imag i * N + Jv d s j + 1 ≤ N * N := by
      have := Nat.mul_le_mul_right N (show Iv d s imag i + 1 ≤ N by omega)
      rw [Nat.succ_mul] at this; omega
    calc (Iv d s imag i * N + Jv d s j + 1) * Wd ≤ N * N * Wd := Nat.mul_le_mul_right _ this
      _ = N * (N * Wd) := by ring
  rw [Nat.succ_mul] at hIN
  have hP : topV cost base m + Pn ≤ (N + 1) * (N + 1) * (Wd + 1) + base + (m + 1) * cost + Pn + (m + 1) * (e + e) +
      grid + target + d + s := by simp only [topV]; omega
  simp only [pinB, LProg.Fits, FLx, L16, V12, encL, List.map_cons, List.map_nil, Atom.ev, Op.app,
    List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero]
  have e1 : ((((aK + (Iv d s imag i * N + Jv d s j) * Wd : ℕ) : ℤ) + (t : ℤ))).toNat =
      aK + (Iv d s imag i * N + Jv d s j) * Wd + t := by omega
  rw [e1, hr]
  refine ⟨by omega, by omega, ?_, ?_, ?_, ?_⟩ <;> omega

include hI hJ hv in
theorem pinB_twin : IsTwin pinB 30
    (fun ys mm => (∃ L t : ℕ, t < Wd ∧ ys = FLx Wd N cost Pn d s base z e m grid target imag i j aK L ++ [(t : ℤ)]) ∧
      HeapAt mm aK (encPort Wd T))
    (fun _ _ => []) (fun _ => 8) (fun _ => Bc) := by
  refine ofFits ?_ ?_ ?_ ?_ ?_
  · simp [pinB, LProg.WS, Atom.WS]
  · intro ys mm _ hp
    obtain ⟨⟨L, t, ht, rfl⟩, hT⟩ := hp
    rw [pinB_run Wd N cost Pn d s base z e m grid target imag i j aK T hI hJ L t ht mm hT]
    simp
  · intro ys mm _ _
    rw [pinB_work]
  · intro Z ys mm _ hp hB _ hM _ h2
    obtain ⟨⟨L, t, ht, rfl⟩, hT⟩ := hp
    exact pinB_fits Wd N cost Pn d s base z e m grid target imag i j aK T hI hJ Bc hv L t ht mm hT Z hB hM h2
  · intro _
    simp [pinB, LProg.lmax, Atom.lmax]

theorem ev0_FLx (L : ℕ) : ((Atom.var 0).ev (FLx Wd N cost Pn d s base z e m grid target imag i j aK L)).toNat = Wd := by
  simp [FLx, L16, Atom.ev]

include hI hJ hv in
theorem wireLoop_twin : IsTwin (.loop (av 0) pinB) 29
    (fun xs mm => (∃ L : ℕ, xs = FLx Wd N cost Pn d s base z e m grid target imag i j aK L) ∧
      HeapAt mm aK (encPort Wd T))
    (fun _ _ => []) (fun _ => 2 + Wd * 10) (fun _ => Bc) := by
  have hS : Stable (fun xs mm => (∃ L : ℕ, xs = FLx Wd N cost Pn d s base z e m grid target imag i j aK L) ∧
      HeapAt mm aK (encPort Wd T)) := fun _ _ P env hp => ⟨hp.1, heapAt_run hp.2 P env⟩
  refine weaken (loopS (B := fun _ => Bc) (av 0) (by show 0 < 29; omega) rfl hS
    (pinB_twin Wd N cost Pn d s base z e m grid target imag i j aK T hI hJ Bc hv) ?_ (fun _ _ _ _ _ _ => le_refl _))
    (fun _ _ _ h => h) ?_ ?_ (fun _ _ _ _ => le_refl _)
  · intro xs mm t _ hp ht
    obtain ⟨⟨L, rfl⟩, hT⟩ := hp
    rw [ev0_FLx] at ht
    exact ⟨⟨L, t, ht, rfl⟩, hT⟩
  · intro _ _ _ _
    simp
  · intro xs mm _ hp
    obtain ⟨⟨L, rfl⟩, -⟩ := hp
    rw [ev0_FLx, Finset.sum_const, Finset.card_range, smul_eq_mul]

include hI hJ in
theorem wireLoop_run (L : ℕ) (mm : Mem) (hT : HeapAt mm aK (encPort Wd T)) :
    (LProg.loop (av 0) pinB).run (FLx Wd N cost Pn d s base z e m grid target imag i j aK L) mm =
      ⟨mm.buf, mm.heap ++ encL (wsW Wd N cost Pn d s base m imag i j T)⟩ := by
  show iterM _ 0 _ mm = _
  rw [ev0_FLx]
  rw [iterM_push (Q := fun mm => HeapAt mm aK (encPort Wd T)) _ (fun t => ((gW N cost Pn d s base m imag i j T t : ℕ) : ℤ))
    Wd (fun t mm ht hT => pinB_run Wd N cost Pn d s base z e m grid target imag i j aK T hI hJ L t ht mm hT)
    (fun mm x hT => heapAt_run hT (.push (.lit x)) []) Wd 0 mm (by omega) hT]
  simp [wsW, encL, List.range_eq_range']

/-- The parameters of the grid-reset call. -/
def FL31 (L : ℕ) : List ℤ :=
  FLx Wd N cost Pn d s base z e m grid target imag i j aK L ++ encL [e + e, (m + 1) * (e + e)]

theorem chain_ops2 (L : ℕ) :
    chain (FLx Wd N cost Pn d s base z e m grid target imag i j aK L) [(.add, av 7, av 7), (.mul, av 17, av 29)] =
      FL31 Wd N cost Pn d s base z e m grid target imag i j aK L := by
  simp only [chain, FL31, FLx, L16, V12, encL, List.map_cons, List.map_nil, Atom.ev, Op.app, List.cons_append,
    List.nil_append, List.getD_cons_succ, List.getD_cons_zero]
  push_cast
  ring_nf

include hBc in
theorem callO_twin : IsTwin (gridP.call 6 31 [av 30, av 9, av 10, av 11, av 16, av 0]) 31
    (fun ys mm => ∃ L : ℕ, ys = FL31 Wd N cost Pn d s base z e m grid target imag i j aK L ∧
      HeapAt mm L (encL (wsW Wd N cost Pn d s base m imag i j T)))
    (fun _ _ => encL (WiredGridRound.output ((m + 1) * (e + e)) grid target z (wsW Wd N cost Pn d s base m imag i j T)))
    (fun _ => 8 + target * 12) (fun _ => Bc) := by
  have hlen : (wsW Wd N cost Pn d s base m imag i j T).length = Wd := by simp [wsW]
  have hargs : argVals (FL31 Wd N cost Pn d s base z e m grid target imag i j aK 0) [av 30, av 9, av 10, av 11, av 16, av 0]
      = [(((m + 1) * (e + e) : ℕ) : ℤ), (grid : ℤ), (target : ℤ), (z : ℤ), (0 : ℤ), (Wd : ℤ)] := by
    simp [argVals, FL31, FLx, L16, V12, encL, Atom.ev]
  have hA : ∀ L : ℕ, argVals (FL31 Wd N cost Pn d s base z e m grid target imag i j aK L)
      [av 30, av 9, av 10, av 11, av 16, av 0] =
      [(((m + 1) * (e + e) : ℕ) : ℤ), (grid : ℤ), (target : ℤ), (z : ℤ), (L : ℤ), (Wd : ℤ)] := by
    intro L
    simp [argVals, FL31, FLx, L16, V12, encL, Atom.ev]
  clear hargs
  refine weaken (call grid_twin_u [av 30, av 9, av 10, av 11, av 16, av 0] rfl (by simp [Atom.WS]) _ ?_)
    (fun _ _ _ h => h) ?_ ?_ ?_
  · intro ys mm _ hp
    obtain ⟨L, rfl, hW⟩ := hp
    rw [hA]
    exact ⟨(m + 1) * (e + e), grid, target, z, L, wsW Wd N cost Pn d s base m imag i j T, by rw [hlen], hW⟩
  · intro ys mm _ hp
    obtain ⟨L, rfl, hW⟩ := hp
    have hr := readWord_eq hW
    rw [hlen] at hr
    rw [hA]
    simp only [px, List.getD_cons_succ, List.getD_cons_zero, Int.toNat_natCast, hr]
  · intro ys mm _ hp
    obtain ⟨L, rfl, -⟩ := hp
    rw [hA]
    simp [px]
  · intro ys mm _ hp
    obtain ⟨L, rfl, -⟩ := hp
    rw [hA]
    simp only [px, List.getD_cons_succ, List.getD_cons_zero, Int.toNat_natCast]
    simp only [argsLmax, Atom.lmax, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, max_self,
      Nat.max_zero]
    omega

include hv hBc in
theorem tailO_twin : IsTwin (bindsP [(.add, av 7, av 7), (.mul, av 17, av 29)]
      (gridP.call 6 31 [av 30, av 9, av 10, av 11, av 16, av 0])) 29
    (fun xs mm => ∃ L : ℕ, xs = FLx Wd N cost Pn d s base z e m grid target imag i j aK L ∧
      HeapAt mm L (encL (wsW Wd N cost Pn d s base m imag i j T)))
    (fun _ _ => encL (WiredGridRound.output ((m + 1) * (e + e)) grid target z (wsW Wd N cost Pn d s base m imag i j T)))
    (fun _ => 2 + (8 + target * 12)) (fun _ => Bc) := by
  refine binds_twin _ (by simp [ChainWS, Atom.WS]) (callO_twin Wd N cost Pn d s base z e m grid target imag i j aK T Bc hBc)
    ?_ ?_
  · intro xs mm _ hp
    obtain ⟨L, rfl, hW⟩ := hp
    rw [chain_ops2]
    exact ⟨⟨L, rfl, hW⟩, rfl, by simp, le_refl _⟩
  · intro Z xs mm _ hp hB hE _
    obtain ⟨L, rfl, -⟩ := hp
    rw [chain_ops2, FL31]
    refine envB_append hE ?_
    have hZ := hv Z hB
    have h1 : e + e ≤ (m + 1) * (e + e) := Nat.le_mul_of_pos_left _ (by omega)
    intro n hn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl <;> omega

include hI hJ hv hBc in
theorem seqO_twin : IsTwin (.seq (.loop (av 0) pinB) (bindsP [(.add, av 7, av 7), (.mul, av 17, av 29)]
      (gridP.call 6 31 [av 30, av 9, av 10, av 11, av 16, av 0]))) 29
    (fun xs mm => (∃ L : ℕ, xs = FLx Wd N cost Pn d s base z e m grid target imag i j aK L ∧ L = mm.heap.length) ∧
      HeapAt mm aK (encPort Wd T))
    (fun _ _ => encL (WiredGridRound.output ((m + 1) * (e + e)) grid target z (wsW Wd N cost Pn d s base m imag i j T)))
    (fun _ => 2 + Wd * 10 + (2 + (8 + target * 12))) (fun _ => max Bc Bc) :=
  seq (wireLoop_twin Wd N cost Pn d s base z e m grid target imag i j aK T hI hJ Bc hv)
    (tailO_twin Wd N cost Pn d s base z e m grid target imag i j aK T Bc hv hBc)
    (fun xs mm _ hp => by
      obtain ⟨⟨L, rfl, hL⟩, hT⟩ := hp
      refine ⟨⟨⟨L, rfl⟩, hT⟩, L, rfl, ?_⟩
      rw [wireLoop_run Wd N cost Pn d s base z e m grid target imag i j aK T hI hJ L mm hT, hL]
      exact heapAt_append_self _ _ _)
    (fun _ _ _ _ => by simp)

include hI hJ hc hv hBc in
theorem prefixO_twin : IsTwin (bindsP ops12 (.seq (.loop (av 0) pinB) (bindsP [(.add, av 7, av 7), (.mul, av 17, av 29)]
      (gridP.call 6 31 [av 30, av 9, av 10, av 11, av 16, av 0])))) 17
    (fun xs mm => (∃ L : ℕ, xs = L16 Wd N cost Pn d s base z e m grid target imag i j aK ++ [(L : ℤ)] ∧
      L = mm.heap.length) ∧ HeapAt mm aK (encPort Wd T))
    (fun _ _ => encL (WiredGridRound.output ((m + 1) * (e + e)) grid target z (wsW Wd N cost Pn d s base m imag i j T)))
    (fun _ => 12 + (2 + Wd * 10 + (2 + (8 + target * 12)))) (fun _ => Bc) := by
  refine binds_twin ops12 (by simp [ops12, ChainWS, Atom.WS])
    (seqO_twin Wd N cost Pn d s base z e m grid target imag i j aK T hI hJ Bc hv hBc) ?_ ?_
  · intro xs mm _ hp
    obtain ⟨⟨L, rfl, hL⟩, hT⟩ := hp
    rw [chain_ops12]
    exact ⟨⟨⟨L, rfl, hL⟩, hT⟩, rfl, by simp [ops12], by simp⟩
  · intro Z xs mm _ hp hB hE hM
    obtain ⟨⟨L, rfl, -⟩, hT⟩ := hp
    rw [chain_ops12, FLx]
    refine envB_append hE ?_
    have hZ := hv Z hB
    have hl := hT.1
    rw [encPort_length] at hl
    have hh := hM.2.2.2
    have f1 : m + 1 ≤ (m + 1) * cost := Nat.le_mul_of_pos_right _ hc
    have f3 : Iv d s imag i * N + Jv d s j + 1 ≤ N * N := by
      have := Nat.mul_le_mul_right N (show Iv d s imag i + 1 ≤ N by omega)
      rw [Nat.succ_mul] at this; omega
    have f4 : (Iv d s imag i * N + Jv d s j) * Wd + Wd ≤ N * (N * Wd) := by
      have := Nat.mul_le_mul_right Wd f3
      rw [Nat.succ_mul] at this
      calc _ ≤ N * N * Wd := this
        _ = N * (N * Wd) := by ring
    have f5 : N * N ≤ (N + 1) * (N + 1) * (Wd + 1) := by
      calc N * N ≤ (N + 1) * (N + 1) := Nat.mul_le_mul (by omega) (by omega)
        _ ≤ (N + 1) * (N + 1) * (Wd + 1) := Nat.le_mul_of_pos_right _ (by omega)
    have ht : topV cost base m = base + (m + 1) * cost := rfl
    have f6 : N ≤ N * N := Nat.le_mul_self N
    have hIv : Iv d s imag i ≤ d + s + d + i := by unfold Iv; split_ifs <;> omega
    intro n hn
    simp only [V12, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | omega | (split_ifs <;> omega)

include hI hJ hc hv hBc in
/-- **One child word, abstract twin**: `outWordP` with the kernel's numbers and output table abstracted. -/
theorem outWordN_twin : IsTwin outWordP 16
    (fun xs mm => xs = L16 Wd N cost Pn d s base z e m grid target imag i j aK ∧ HeapAt mm aK (encPort Wd T))
    (fun _ _ => encL (WiredGridRound.output ((m + 1) * (e + e)) grid target z (wsW Wd N cost Pn d s base m imag i j T)))
    (fun _ => 1 + (12 + (2 + Wd * 10 + (2 + (8 + target * 12))))) (fun _ => Bc) :=
  hlen (prefixO_twin Wd N cost Pn d s base z e m grid target imag i j aK T hI hJ hc Bc hv hBc)
    (fun xs mm _ hp => ⟨⟨mm.heap.length, by rw [hp.1], rfl⟩, hp.2⟩) (fun _ _ _ _ => rfl)
    (fun _ _ _ _ => le_refl _) (fun _ _ _ _ => le_refl _)

end Twin

/-- **One rounded child word, explicit twin (`outWord_twin_explicit`)**: work `25 + 10 W + 12 target`,
width bound `B.size + 3` (`B` the local width bound `outB`). -/
theorem outWord_twin_explicit (K : Kernel) (d s base z o e m grid target : ℕ) (R : Ports d s)
    (H : side d s + side d s ≤ K.k ^ K.h) (imag : Bool) (i j : Fin d) (aK : ℕ) :
    IsTwin outWordP 16 (fun xs mm => xs = [(K.W : ℤ), ((K.k ^ K.h : ℕ) : ℤ), (K.cost : ℤ),
          ((K.p + K.gs.length : ℕ) : ℤ), (d : ℤ), (s : ℤ), (base : ℤ), (e : ℤ), (m : ℤ), (grid : ℤ),
          (target : ℤ), (z : ℤ), (if imag then 1 else 0), ((i : ℕ) : ℤ), ((j : ℕ) : ℤ), (aK : ℤ)] ∧
        HeapAt mm aK (encPort K.W (kOut K)))
      (fun _ _ => encL (outWord K base z o e m grid target R H imag i j))
      (fun _ => 25 + 10 * K.W + 12 * target)
      (fun _ => ((K.k ^ K.h + 1) * (K.k ^ K.h + 1) * (K.W + 1) + base + (m + 1) * K.cost + K.p +
        K.gs.length + (m + 1) * (e + e) + grid + target + d + s).size + 3) := by
  have hI : Iv d s imag i < K.k ^ K.h := by
    unfold Iv; have := i.isLt; simp only [side] at H; split_ifs <;> omega
  have hJ : Jv d s j < K.k ^ K.h := by
    unfold Jv; have := j.isLt; simp only [side] at H; omega
  have hc : 1 ≤ K.cost := by unfold Kernel.cost; omega
  refine weaken (outWordN_twin K.W (K.k ^ K.h) K.cost (K.p + K.gs.length) d s base z e m grid target imag i j aK
    (kOut K) hI hJ hc _ (fun Z hZ => by have := pow_bound _ 3 Z (le_refl _) hZ; omega)
    (by have := Nat.size_le_size (show (m + 1) * (e + e) + grid + target ≤ (K.k ^ K.h + 1) * (K.k ^ K.h + 1) *
      (K.W + 1) + base + (m + 1) * K.cost + K.p + K.gs.length + (m + 1) * (e + e) + grid + target + d + s by omega)
        omega))
    (fun _ _ _ h => h) ?_ ?_ (fun _ _ _ _ => le_refl _)
  · intro _ _ _ _
    rw [outWord_eq]
    rfl
  · intro _ _ _ _
    omega

end LinearQuerySynthesis.RandomSubcubic.HornerTwin

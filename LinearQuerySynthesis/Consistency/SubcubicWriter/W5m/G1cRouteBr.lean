import LinearQuerySynthesis.Consistency.SubcubicWriter.W5m.G1cRouteVal
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5m.G1cGather

set_option autoImplicit false

/-! Supporting definitions and lemmas (`gd_app_lt`, `gd_app_ge`, `PF`, `PV`, `portSt`, `sched_port`, ...). -/

namespace LinearQuerySynthesis.RandomSubcubic.HornerTwin

open IBC IBC.LP IBC.LP.TW5 SLC ComplexWireChain ComplexFeedbackRoute

theorem gd_app_lt {xs l : List ℤ} {i : ℕ} (h : i < xs.length) : (xs ++ l).getD i 0 = xs.getD i 0 :=
  List.getD_append _ _ _ _ h

theorem gd_app_ge {xs l : List ℤ} {i : ℕ} (h : xs.length ≤ i) : (xs ++ l).getD i 0 = l.getD (i - xs.length) 0 :=
  List.getD_append_right _ _ _ _ h

section Port

variable (n m W ax : ℕ) (X : Port (n + n) (m + m)) (na ma xa : ℕ)

/-- The facts a port entry reads. -/
def PF (xs : List ℤ) (r c ii jj : ℕ) : Prop :=
  xs.length = 47 ∧ xs.getD 2 0 = W ∧ xs.getD 15 0 = r ∧ xs.getD 25 0 = ii ∧ xs.getD 27 0 = c ∧ xs.getD 37 0 = jj ∧
    xs.getD na 0 = n ∧ xs.getD ma 0 = m ∧ xs.getD xa 0 = ax

/-- The values a port entry binds (levels `47 … 55`). -/
def PV (r c ii jj : ℕ) : List ℕ :=
  [r * n, r * n + ii, c * m, c * m + jj, m + m, (r * n + ii) * (m + m), (r * n + ii) * (m + m) + (c * m + jj),
    ((r * n + ii) * (m + m) + (c * m + jj)) * W, ax + ((r * n + ii) * (m + m) + (c * m + jj)) * W]

def portSt (an am aX : Atom) : List Step :=
  [.b .mul (av 15) an, .b .add (av 47) (av 25), .b .mul (av 27) am, .b .add (av 49) (av 37), .b .add am am,
    .b .mul (av 48) (av 51), .b .add (av 52) (av 50), .b .mul (av 53) (av 2), .b .add aX (av 54)]

theorem sched_port (xs : List ℤ) (mm : Mem) (r c ii jj : ℕ) (hma : ma < 47) (hxa : xa < 47)
    (h : PF n m W ax na ma xa xs r c ii jj) :
    sched mm xs (portSt (av na) (av ma) (av xa)) = xs ++ encL (PV n m W ax r c ii jj) := by
  obtain ⟨hk, h2, h15, h25, h27, h37, hn, hm, hx⟩ := h
  simp only [sched, Step.val, portSt, Atom.ev, Op.app, List.append_assoc, List.cons_append,
    List.nil_append, gd_app_lt (show 25 < xs.length by omega),
    gd_app_lt (show 27 < xs.length by omega), gd_app_lt (show 37 < xs.length by omega),
    gd_app_lt (show 2 < xs.length by omega), gd_app_lt (show ma < xs.length by omega), gd_app_lt (show xa < xs.length by omega),
    gd_app_ge (show xs.length ≤ 47 by omega), gd_app_ge (show xs.length ≤ 48 by omega),
    gd_app_ge (show xs.length ≤ 49 by omega), gd_app_ge (show xs.length ≤ 50 by omega),
    gd_app_ge (show xs.length ≤ 51 by omega), gd_app_ge (show xs.length ≤ 52 by omega),
    gd_app_ge (show xs.length ≤ 53 by omega), gd_app_ge (show xs.length ≤ 54 by omega), hk,
    h2, h15, h25, h27, h37, hn, hm, hx]
  simp only [PV, encL, List.map_cons, List.map_nil]
  push_cast
  simp

theorem PF_read {xs l : List ℤ} {r c ii jj : ℕ} (h : PF n m W ax na ma xa xs r c ii jj) :
    px (xs ++ l) 15 = r ∧ px (xs ++ l) 25 = ii ∧ px (xs ++ l) 27 = c ∧ px (xs ++ l) 37 = jj ∧
      (xs ++ l).getD 2 0 = W := by
  obtain ⟨hk, h2, h15, h25, h27, h37, -⟩ := h
  simp only [px, gd_app_lt (show 15 < xs.length by omega), gd_app_lt (show 25 < xs.length by omega),
    gd_app_lt (show 27 < xs.length by omega), gd_app_lt (show 37 < xs.length by omega),
    gd_app_lt (show 2 < xs.length by omega), h2, h15, h25, h27, h37, Int.toNat_natCast, and_self]

theorem row_col_bound (r c ii jj t : ℕ) (hr : r ≤ 1) (hc : c ≤ 1) (hi : ii < n) (hj : jj < m) (ht : t < W) :
    ((r * n + ii) * (m + m) + (c * m + jj)) * W + t < (n + n) * ((m + m) * W) := by
  have h1 : r * n + ii < n + n := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hr with rfl | rfl <;> omega
  have h2 : c * m + jj < m + m := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hc with rfl | rfl <;> omega
  have h3 : (r * n + ii) * (m + m) + (c * m + jj) + 1 ≤ (n + n) * (m + m) := by
    have := Nat.mul_le_mul_right (m + m) (show r * n + ii + 1 ≤ n + n by omega)
    rw [Nat.succ_mul] at this; omega
  have h4 := Nat.mul_le_mul_right W h3
  rw [Nat.succ_mul] at h4
  have : (n + n) * (m + m) * W = (n + n) * ((m + m) * W) := by ring
  omega

/-- The output of a port entry. -/
def portOut (ys : List ℤ) (t : ℕ) : ℤ :=
  ((extPort X (px ys 15 * n + px ys 25) (px ys 27 * m + px ys 37) t : ℕ) : ℤ)

variable (Bc : ℕ)

theorem copyB_twin : IsTwin copyB 57
    (fun ys mm => ∃ (xs : List ℤ) (r c ii jj t : ℕ), PF n m W ax na ma xa xs r c ii jj ∧ r ≤ 1 ∧ c ≤ 1 ∧ ii < n ∧
      jj < m ∧ t < W ∧ ys = xs ++ encL (PV n m W ax r c ii jj) ++ [(t : ℤ)] ∧ HeapAt mm ax (encPort W X))
    (fun ys _ => [portOut n m X ys (px ys 56)]) (fun _ => 5) (fun _ => Bc) := by
  have hst : StepsWS 57 [.b .add (av 55) (av 56), .h (av 57)] := by simp [StepsWS, Atom.WS]
  have key : ∀ (xs : List ℤ) (r c ii jj t : ℕ) (mm : Mem), PF n m W ax na ma xa xs r c ii jj → r ≤ 1 → c ≤ 1 →
      ii < n → jj < m → t < W → HeapAt mm ax (encPort W X) →
      sched mm (xs ++ encL (PV n m W ax r c ii jj) ++ [(t : ℤ)]) [.b .add (av 55) (av 56), .h (av 57)] =
        xs ++ encL (PV n m W ax r c ii jj) ++ [(t : ℤ)] ++
          [((ax + ((r * n + ii) * (m + m) + (c * m + jj)) * W + t : ℕ) : ℤ),
            ((extPort X (r * n + ii) (c * m + jj) t : ℕ) : ℤ)] := by
    intro xs r c ii jj t mm h hr hc hi hj ht hX
    have hk := h.1
    have hrd := port_read X hX (r * n + ii) (c * m + jj) t
      (by rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hr with rfl | rfl <;> omega)
      (by rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hc with rfl | rfl <;> omega) ht
    simp only [sched, Step.val, Atom.ev, Op.app, List.append_assoc, List.cons_append, List.nil_append,
      gd_app_ge (show xs.length ≤ 55 by omega), gd_app_ge (show xs.length ≤ 56 by omega),
      gd_app_ge (show xs.length ≤ 57 by omega), hk, PV, encL, List.map_cons, List.map_nil]
    simp only [show 55 - 47 = 8 from rfl, show 56 - 47 = 9 from rfl, show 57 - 47 = 10 from rfl,
      List.getD_cons_succ, List.getD_cons_zero]
    have e : (((ax + ((r * n + ii) * (m + m) + (c * m + jj)) * W : ℕ) : ℤ) + (t : ℤ)).toNat =
        ax + ((r * n + ii) * (m + m) + (c * m + jj)) * W + t := by omega
    rw [e, hrd]
    push_cast
    rfl
  refine steps_twin [.b .add (av 55) (av 56), .h (av 57)] hst (TW5.out (av 58) (by show 58 < 59; omega)
    (fun _ _ => True)) ?_ ?_
  · intro ys mm _ hp
    obtain ⟨xs, r, c, ii, jj, t, h, hr, hc, hi, hj, ht, rfl, hX⟩ := hp
    rw [key xs r c ii jj t mm h hr hc hi hj ht hX]
    have hk := h.1
    obtain ⟨p15, p25, p27, p37, -⟩ := PF_read n m W ax na ma xa (l := encL (PV n m W ax r c ii jj) ++ [(t : ℤ)]) h
    rw [← List.append_assoc] at p15 p25 p27 p37
    have p56 : px (xs ++ encL (PV n m W ax r c ii jj) ++ [(t : ℤ)]) 56 = t := by
      simp only [px, List.append_assoc, gd_app_ge (show xs.length ≤ 56 by omega), hk, PV, encL, List.map_cons,
        List.map_nil, List.cons_append, List.nil_append]
      simp
    refine ⟨trivial, ?_, by simp [stepsW], by simp [Atom.lmax], ?_⟩
    · simp only [portOut, p15, p25, p27, p37, p56]
      simp only [Atom.ev, List.append_assoc, gd_app_ge (show xs.length ≤ 58 by omega), hk, PV, encL, List.map_cons,
        List.map_nil, List.cons_append, List.nil_append]
      simp
    · refine stepsAdr_of mm _ 57 _ hst (by simp [hk, PV, encL]) ?_
      intro x hx
      simp only [hreads, List.mem_cons, List.not_mem_nil, or_false] at hx
      subst hx
      rw [key xs r c ii jj t mm h hr hc hi hj ht hX]
      have hl := hX.1
      rw [encPort_length] at hl
      have := row_col_bound n m W r c ii jj t hr hc hi hj ht
      have e57 : ((av 57).ev (xs ++ encL (PV n m W ax r c ii jj) ++ [(t : ℤ)] ++
          [((ax + ((r * n + ii) * (m + m) + (c * m + jj)) * W + t : ℕ) : ℤ),
            ((extPort X (r * n + ii) (c * m + jj) t : ℕ) : ℤ)])).toNat =
          ax + ((r * n + ii) * (m + m) + (c * m + jj)) * W + t := by
        simp only [Atom.ev, List.append_assoc, gd_app_ge (show xs.length ≤ 57 by omega), hk, PV, encL,
          List.map_cons, List.map_nil, List.cons_append, List.nil_append, show 57 - 47 = 10 from rfl,
          List.getD_cons_succ, List.getD_cons_zero, Int.toNat_natCast]
      rw [e57]; omega
  · intro Z ys mm _ hp _ hE hM
    obtain ⟨xs, r, c, ii, jj, t, h, hr, hc, hi, hj, ht, rfl, hX⟩ := hp
    rw [key xs r c ii jj t mm h hr hc hi hj ht hX]
    have hl := hX.1
    rw [encPort_length] at hl
    have := row_col_bound n m W r c ii jj t hr hc hi hj ht
    have hh := hM.2.2.2
    have hu := getD_lt_of hM.2.1 (ax + ((r * n + ii) * (m + m) + (c * m + jj)) * W + t)
    rw [port_read X hX (r * n + ii) (c * m + jj) t
      (by rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hr with rfl | rfl <;> omega)
      (by rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hc with rfl | rfl <;> omega) ht] at hu
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact hE x hx
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · simp only [Int.natAbs_natCast]; omega
      · exact hu

theorem portLoop_twin : IsTwin (.loop (av 2) copyB) 56
    (fun ys mm => ∃ (xs : List ℤ) (r c ii jj : ℕ), PF n m W ax na ma xa xs r c ii jj ∧ r ≤ 1 ∧ c ≤ 1 ∧ ii < n ∧
      jj < m ∧ ys = xs ++ encL (PV n m W ax r c ii jj) ∧ HeapAt mm ax (encPort W X))
    (fun ys _ => encL ((List.range W).map (extPort X (px ys 15 * n + px ys 25) (px ys 27 * m + px ys 37))))
    (fun _ => 2 + W * 7) (fun _ => Bc) := by
  have hS : Stable (fun ys mm => ∃ (xs : List ℤ) (r c ii jj : ℕ), PF n m W ax na ma xa xs r c ii jj ∧ r ≤ 1 ∧
      c ≤ 1 ∧ ii < n ∧ jj < m ∧ ys = xs ++ encL (PV n m W ax r c ii jj) ∧ HeapAt mm ax (encPort W X)) := by
    intro _ _ Q env hp
    obtain ⟨xs, r, c, ii, jj, h, hr, hc, hi, hj, hy, hX⟩ := hp
    exact ⟨xs, r, c, ii, jj, h, hr, hc, hi, hj, hy, heapAt_run hX Q env⟩
  have e2 : ∀ (xs : List ℤ) (r c ii jj : ℕ), PF n m W ax na ma xa xs r c ii jj →
      ((av 2).ev (xs ++ encL (PV n m W ax r c ii jj))).toNat = W := by
    intro xs r c ii jj h
    rw [show (av 2).ev (xs ++ encL (PV n m W ax r c ii jj)) = (xs ++ encL (PV n m W ax r c ii jj)).getD 2 0 from rfl,
      (PF_read n m W ax na ma xa h).2.2.2.2]
    simp
  refine weaken (loopS (B := fun _ => Bc) (av 2) (by show 2 < 56; omega) rfl hS
    (copyB_twin n m W ax X na ma xa Bc) ?_ (fun _ _ _ _ _ _ => le_refl _)) (fun _ _ _ h => h) ?_ ?_
    (fun _ _ _ _ => le_refl _)
  · intro ys mm t _ hp ht
    obtain ⟨xs, r, c, ii, jj, h, hr, hc, hi, hj, rfl, hX⟩ := hp
    rw [e2 xs r c ii jj h] at ht
    exact ⟨xs, r, c, ii, jj, t, h, hr, hc, hi, hj, ht, rfl, hX⟩
  · intro ys mm _ hp
    obtain ⟨xs, r, c, ii, jj, h, hr, hc, hi, hj, rfl, hX⟩ := hp
    have hE : ∀ (l : List ℕ) (f : ℕ → ℕ), encL (l.map f) = l.flatMap (fun t => [((f t : ℕ) : ℤ)]) := by
      intro l f; rw [encL, List.map_map, List.map_eq_flatMap]; rfl
    rw [e2 xs r c ii jj h, hE]
    apply List.flatMap_congr
    intro t _
    have hk := h.1
    obtain ⟨p15, p25, p27, p37, -⟩ := PF_read n m W ax na ma xa (l := encL (PV n m W ax r c ii jj) ++ [(t : ℤ)]) h
    obtain ⟨q15, q25, q27, q37, -⟩ := PF_read n m W ax na ma xa (l := encL (PV n m W ax r c ii jj)) h
    rw [← List.append_assoc] at p15 p25 p27 p37
    have p56 : px (xs ++ encL (PV n m W ax r c ii jj) ++ [(t : ℤ)]) 56 = t := by
      simp only [px, List.append_assoc, gd_app_ge (show xs.length ≤ 56 by omega), hk, PV, encL, List.map_cons,
        List.map_nil, List.cons_append, List.nil_append]
      simp
    simp only [portOut, p15, p25, p27, p37, p56, q15, q25, q27, q37]
  · intro ys mm _ hp
    obtain ⟨xs, r, c, ii, jj, h, hr, hc, hi, hj, rfl, hX⟩ := hp
    rw [e2 xs r c ii jj h, Finset.sum_const, Finset.card_range, smul_eq_mul]

/-- **A port entry** (port `X` with blocks `n × m` at `ax`, its numbers at levels `na, ma, xa`). -/
theorem portB_twin (hna : na < 47) (hma : ma < 47) (hxa : xa < 47) (hb : ∀ Z, Bc ≤ Z → (n + n) * ((m + m) * (W + 1)) < 2 ^ Z) :
    IsTwin (portB (av na) (av ma) (av xa)) 47
    (fun xs mm => (∃ r c ii jj : ℕ, PF n m W ax na ma xa xs r c ii jj ∧ r ≤ 1 ∧ c ≤ 1 ∧ ii < n ∧ jj < m) ∧
      HeapAt mm ax (encPort W X))
    (fun xs _ => encL ((List.range W).map (extPort X (px xs 15 * n + px xs 25) (px xs 27 * m + px xs 37))))
    (fun _ => 9 + (2 + W * 7)) (fun _ => Bc) := by
  have hst : StepsWS 47 (portSt (av na) (av ma) (av xa)) := by
    simp only [portSt, StepsWS, Atom.WS, and_true]
    exact ⟨by omega, hna, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  refine steps_twin (portSt (av na) (av ma) (av xa)) hst (portLoop_twin n m W ax X na ma xa Bc) ?_ ?_
  · intro xs mm _ hp
    obtain ⟨⟨r, c, ii, jj, h, hr, hc, hi, hj⟩, hX⟩ := hp
    rw [sched_port n m W ax na ma xa xs mm r c ii jj hma hxa h]
    obtain ⟨q15, q25, q27, q37, -⟩ := PF_read n m W ax na ma xa (l := encL (PV n m W ax r c ii jj)) h
    obtain ⟨hk, h2, h15, h25, h27, h37, hn, hm, hx⟩ := h
    have r15 : px xs 15 = r := by simp only [px, h15, Int.toNat_natCast]
    have r25 : px xs 25 = ii := by simp only [px, h25, Int.toNat_natCast]
    have r27 : px xs 27 = c := by simp only [px, h27, Int.toNat_natCast]
    have r37 : px xs 37 = jj := by simp only [px, h37, Int.toNat_natCast]
    refine ⟨⟨xs, r, c, ii, jj, ⟨hk, h2, h15, h25, h27, h37, hn, hm, hx⟩, hr, hc, hi, hj, rfl, hX⟩, ?_,
      by simp [stepsW, portSt], le_refl _, ?_⟩
    · rw [q15, q25, q27, q37, r15, r25, r27, r37]
    · exact stepsAdr_of mm _ 47 _ hst hk (by simp [hreads, portSt])
  · intro Z xs mm _ hp hB hE hM
    obtain ⟨⟨r, c, ii, jj, h, hr, hc, hi, hj⟩, hX⟩ := hp
    rw [sched_port n m W ax na ma xa xs mm r c ii jj hma hxa h]
    refine envB_append hE ?_
    have hZ := hb Z hB
    have hl := hX.1
    rw [encPort_length] at hl
    have hh := hM.2.2.2
    have h1 : r * n + ii < n + n := by rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hr with rfl | rfl <;> omega
    have h2 : c * m + jj < m + m := by rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hc with rfl | rfl <;> omega
    have h3 : (r * n + ii) * (m + m) + (c * m + jj) + 1 ≤ (n + n) * (m + m) := by
      have := Nat.mul_le_mul_right (m + m) (show r * n + ii + 1 ≤ n + n by omega)
      rw [Nat.succ_mul] at this; omega
    have h4 : ((r * n + ii) * (m + m) + (c * m + jj)) * W ≤ (n + n) * ((m + m) * W) := by
      calc _ ≤ (n + n) * (m + m) * W := Nat.mul_le_mul_right _ (by omega)
        _ = _ := by ring
    have h5 : (n + n) * (m + m) ≤ (n + n) * ((m + m) * (W + 1)) := by
      calc (n + n) * (m + m) ≤ (n + n) * (m + m) * (W + 1) := Nat.le_mul_of_pos_right _ (by omega)
        _ = _ := by ring
    have h6 : m + m ≤ (n + n) * (m + m) := Nat.le_mul_of_pos_left _ (by omega)
    have h9 : n + n ≤ (n + n) * (m + m) := Nat.le_mul_of_pos_right _ (by omega)
    have h7 : r * n ≤ n := by rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hr with rfl | rfl <;> omega
    have h8 : c * m ≤ m := by rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hc with rfl | rfl <;> omega
    intro v hv
    simp only [PV, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

end Port

theorem natAbs_sub_lt {o z N : ℕ} (ho : o < N) (hz : z < N) : ((o : ℤ) - z).natAbs < N := by
  rcases le_total z o with h | h
  · have : ((o : ℤ) - z) = ((o - z : ℕ) : ℤ) := by push_cast [h]; ring
    rw [this, Int.natAbs_natCast]; omega
  · have : ((o : ℤ) - z) = -((z - o : ℕ) : ℤ) := by push_cast [h]; ring
    rw [this, Int.natAbs_neg, Int.natAbs_natCast]; omega

section Const

variable (W e z o : ℕ) (Bc : ℕ)

/-- The facts a constant entry reads. -/
def CF (xs : List ℤ) (bit : ℕ) : Prop :=
  xs.length = 47 ∧ xs.getD 2 0 = W ∧ xs.getD 3 0 = e ∧ xs.getD 4 0 = z ∧ xs.getD 5 0 = o ∧ xs.getD 46 0 = bit

/-- Wire `t` of a constant entry. -/
def constOut (xs : List ℤ) (t : ℕ) : ℕ := if px xs 46 = 1 ∧ t = px xs 3 then px xs 5 else px xs 4

def constSt : List Step :=
  [.b .eq (av 47) (av 3), .b .mul (av 46) (av 48), .b .sub (av 5) (av 4), .b .mul (av 49) (av 50),
    .b .add (av 4) (av 51)]

theorem CF_read {xs l : List ℤ} {bit : ℕ} (h : CF W e z o xs bit) :
    px (xs ++ l) 46 = bit ∧ px (xs ++ l) 3 = e ∧ px (xs ++ l) 5 = o ∧ px (xs ++ l) 4 = z ∧
      (xs ++ l).getD 2 0 = W := by
  obtain ⟨hk, h2, h3, h4, h5, h46⟩ := h
  simp only [px, gd_app_lt (show 46 < xs.length by omega), gd_app_lt (show 3 < xs.length by omega),
    gd_app_lt (show 5 < xs.length by omega), gd_app_lt (show 4 < xs.length by omega),
    gd_app_lt (show 2 < xs.length by omega), h2, h3, h4, h5, h46, Int.toNat_natCast, and_self]

theorem sched_const (xs : List ℤ) (bit t : ℕ) (mm : Mem) (h : CF W e z o xs bit) :
    sched mm (xs ++ [(t : ℤ)]) constSt = xs ++ [(t : ℤ)] ++
      [if (t : ℤ) = e then 1 else 0, (bit : ℤ) * (if (t : ℤ) = e then 1 else 0), (o : ℤ) - z,
        (bit : ℤ) * (if (t : ℤ) = e then 1 else 0) * ((o : ℤ) - z),
        (z : ℤ) + (bit : ℤ) * (if (t : ℤ) = e then 1 else 0) * ((o : ℤ) - z)] := by
  obtain ⟨hk, h2, h3, h4, h5, h46⟩ := h
  simp only [sched, Step.val, constSt, Atom.ev, Op.app, List.append_assoc, List.cons_append, List.nil_append,
    gd_app_lt (show 3 < xs.length by omega), gd_app_lt (show 46 < xs.length by omega),
    gd_app_lt (show 5 < xs.length by omega), gd_app_lt (show 4 < xs.length by omega),
    gd_app_ge (show xs.length ≤ 47 by omega), gd_app_ge (show xs.length ≤ 48 by omega),
    gd_app_ge (show xs.length ≤ 49 by omega), gd_app_ge (show xs.length ≤ 50 by omega),
    gd_app_ge (show xs.length ≤ 51 by omega), hk, h3, h46, h5, h4]
  simp

theorem constW_twin (hB1 : 1 ≤ Bc) : IsTwin constW 48
    (fun ys _ => ∃ (xs : List ℤ) (bit t : ℕ), CF W e z o xs bit ∧ bit ≤ 1 ∧ ys = xs ++ [(t : ℤ)])
    (fun ys _ => [((constOut ys (px ys 47) : ℕ) : ℤ)]) (fun _ => 7) (fun _ => Bc) := by
  have hst : StepsWS 48 constSt := by
    simp only [constSt, StepsWS, Atom.WS, and_true]
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  refine steps_twin constSt hst (TW5.out (av 52) (by show 52 < 53; omega) (fun _ _ => True)) ?_ ?_
  · intro ys mm _ hp
    obtain ⟨xs, bit, t, h, hb, rfl⟩ := hp
    rw [sched_const W e z o xs bit t mm h]
    obtain ⟨p46, p3, p5, p4, -⟩ := CF_read W e z o (l := [(t : ℤ)]) h
    have hk := h.1
    have p47 : px (xs ++ [(t : ℤ)]) 47 = t := by
      simp only [px, gd_app_ge (show xs.length ≤ 47 by omega), hk]; simp
    refine ⟨trivial, ?_, by simp [stepsW, constSt], by simp [Atom.lmax], ?_⟩
    · simp only [constOut, p46, p3, p5, p4, p47]
      simp only [Atom.ev, List.append_assoc, gd_app_ge (show xs.length ≤ 52 by omega), hk, List.cons_append,
        List.nil_append, show 52 - 47 = 5 from rfl, List.getD_cons_succ, List.getD_cons_zero]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hb with rfl | rfl <;> by_cases hte : t = e <;> simp [hte]
    · exact stepsAdr_of mm _ 48 _ hst (by simp [hk]) (by simp [hreads, constSt])
  · intro Z ys mm _ hp hBZ hE _
    obtain ⟨xs, bit, t, h, hb, rfl⟩ := hp
    rw [sched_const W e z o xs bit t mm h]
    obtain ⟨hk, h2, h3, h4, h5, h46⟩ := h
    have mz : (z : ℤ) ∈ xs ++ [(t : ℤ)] := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show 4 < xs.length by omega),
        Option.getD_some] at h4
      rw [← h4]; exact List.mem_append_left _ (List.getElem_mem _)
    have mo : (o : ℤ) ∈ xs ++ [(t : ℤ)] := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show 5 < xs.length by omega),
        Option.getD_some] at h5
      rw [← h5]; exact List.mem_append_left _ (List.getElem_mem _)
    have hz := hE _ mz
    have ho := hE _ mo
    simp only [Int.natAbs_natCast] at hz ho
    have h1 : 1 < 2 ^ Z := Nat.one_lt_two_pow (by omega)
    have hd := natAbs_sub_lt ho hz
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact hE x hx
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hb with rfl | rfl <;> by_cases hte : (t : ℤ) = e <;>
        rcases hx with rfl | rfl | rfl | rfl | rfl
      all_goals (try simp only [hte, ite_true, ite_false, Nat.cast_zero, Nat.cast_one, zero_mul, one_mul, mul_zero,
        mul_one, add_zero, Int.natAbs_zero, Int.natAbs_one, Int.natAbs_natCast, add_sub_cancel])
      all_goals omega

theorem constB_twin (hB1 : 1 ≤ Bc) : IsTwin constB 47
    (fun xs _ => ∃ bit : ℕ, CF W e z o xs bit ∧ bit ≤ 1)
    (fun xs _ => encL ((List.range W).map (constOut xs))) (fun _ => 2 + W * 9) (fun _ => Bc) := by
  have hS : Stable (fun xs (_ : Mem) => ∃ bit : ℕ, CF W e z o xs bit ∧ bit ≤ 1) := fun _ _ _ _ hp => hp
  have e2 : ∀ (xs : List ℤ) (bit : ℕ), CF W e z o xs bit → ((av 2).ev xs).toNat = W := by
    intro xs bit h
    rw [show (av 2).ev xs = xs.getD 2 0 from rfl, h.2.1]; simp
  refine weaken (loopS (B := fun _ => Bc) (av 2) (by show 2 < 47; omega) rfl hS (constW_twin W e z o Bc hB1) ?_
    (fun _ _ _ _ _ _ => le_refl _)) (fun _ _ _ h => h) ?_ ?_ (fun _ _ _ _ => le_refl _)
  · intro xs mm t _ hp _
    obtain ⟨bit, h, hb⟩ := hp
    exact ⟨xs, bit, t, h, hb, rfl⟩
  · intro xs mm _ hp
    obtain ⟨bit, h, hb⟩ := hp
    have hE : ∀ (l : List ℕ) (f : ℕ → ℕ), encL (l.map f) = l.flatMap (fun t => [((f t : ℕ) : ℤ)]) := by
      intro l f; rw [encL, List.map_map, List.map_eq_flatMap]; rfl
    rw [e2 xs bit h, hE]
    apply List.flatMap_congr
    intro t _
    obtain ⟨p46, p3, p5, p4, -⟩ := CF_read W e z o (l := [(t : ℤ)]) h
    obtain ⟨q46, q3, q5, q4, -⟩ := CF_read W e z o (l := []) h
    rw [List.append_nil] at q46 q3 q5 q4
    have hk := h.1
    have p47 : px (xs ++ [(t : ℤ)]) 47 = t := by
      simp only [px, gd_app_ge (show xs.length ≤ 47 by omega), hk]; simp
    simp only [constOut, p46, p3, p5, p4, p47, q46, q3, q5, q4]
  · intro xs mm _ hp
    obtain ⟨bit, h, hb⟩ := hp
    rw [e2 xs bit h, Finset.sum_const, Finset.card_range, smul_eq_mul]

end Const

end LinearQuerySynthesis.RandomSubcubic.HornerTwin

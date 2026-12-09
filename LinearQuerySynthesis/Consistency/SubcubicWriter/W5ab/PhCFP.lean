import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ab.PhCF0

set_option autoImplicit false

/-!
At `P > 0` the coefficient `cf j t` (`t ≥ 1`) is `(m^t mod P) mod 2^K` (`m = j + 1`). `cfpP` (parameters
`[m, P, K, W, L, aT, U]`) keeps `m^t mod P` on the heap, each power from the previous one by `m` additions
modulo `P` (`accC_step`, all numbers below `2P`), and writes the bits `u < K` of every `t ≤ L` by the
capped powers at `aT` (`tab_bit`).
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace FrontTwin

namespace PhT

open IBC IBC.LP IBC.LP.TW5

def cpBody : LProg :=
  .bind .mod (.var 10) (.var 0) (.bind .div (.var 10) (.var 0) (.bind .mul (.var 12) (.var 0)
  (.bind .add (.var 9) (.var 13) (.hget (.var 14) (.bind .add (.var 9) (.var 10) (.hget (.var 16)
  (.bind .eq (.var 11) (.lit 0) (.bind .sub (.lit 1) (.var 18) (.bind .mul (.var 19) (.var 17)
  (.bind .add (.var 20) (.var 15) (.bind .mod (.var 21) (.var 1) (.push (.var 22)))))))))))))

def cpL (m P K W L aT U h0 i : ℕ) : List ℤ :=
  [(m : ℤ), (P : ℤ), (K : ℤ), (W : ℤ), (L : ℤ), (aT : ℤ), (U : ℤ), ((L * m : ℕ) : ℤ), ((1 % P : ℕ) : ℤ),
    (h0 : ℤ), (i : ℤ)]

def cpQ (Q : Mem → Prop) (m P : ℕ) (H0 : List ℤ) (i : ℕ) (mm : Mem) : Prop :=
  Q mm ∧ mm.heap = H0 ++ [((1 % P : ℕ) : ℤ)] ++ (List.range i).flatMap (fun j => [((accC m P j : ℕ) : ℤ)])

/-- The bound of the numbers of `cfpP`. -/
def nP (m P L : ℕ) : ℕ := 2 * P + L * m + m + 4

theorem acc_cells (m P i : ℕ) :
    ((1 % P : ℕ) : ℤ) :: (List.range i).flatMap (fun j => [((accC m P j : ℕ) : ℤ)]) =
      (List.range (i + 1)).map fun j => ((accT m P j : ℕ) : ℤ) := by
  rw [flatMap_single_eq, List.range_succ_eq_map, List.map_cons, List.map_map]
  simp [Function.comp_def, accT]

theorem accT_lt (m P j : ℕ) (hP : 0 < P) : accT m P j < P := by
  unfold accT accC; split_ifs <;> exact Nat.mod_lt _ hP

theorem cp_facts {Q : Mem → Prop} {m P : ℕ} {H0 : List ℤ} {i : ℕ} :
    ∀ mm, cpQ Q m P H0 i mm →
      HeapAt mm H0.length ((List.range (i + 1)).map fun j => ((accT m P j : ℕ) : ℤ)) ∧
        mm.heap.length = H0.length + 1 + i := by
  intro mm hm
  refine ⟨?_, by rw [hm.2]; simp [flatMap_single_eq]; omega⟩
  have := heapAt_of_eq (m := mm) (H := H0)
    (l := ((1 % P : ℕ) : ℤ) :: (List.range i).flatMap (fun j => [((accC m P j : ℕ) : ℤ)])) (by rw [hm.2]; simp)
  rwa [acc_cells] at this

theorem op_mul_ite (c : Prop) [Decidable c] (a : ℕ) :
    Op.app .mul (((if c then 0 else 1 : ℕ)) : ℤ) (a : ℤ) = ((if c then 0 else a : ℕ) : ℤ) := by
  simp only [Op.app]; split_ifs <;> simp

set_option maxHeartbeats 1200000 in
theorem cpBody_pt {Q : Mem → Prop} (m P K W L aT U : ℕ) (hm : 0 < m) (hP : 0 < P) (H0 : List ℤ) (i : ℕ)
    (hi : i < L * m) :
    PT cpBody (cpL m P K W L aT U H0.length i) (cpQ Q m P H0 i) []
      (1 + (1 + (1 + (1 + (2 + (1 + (2 + (1 + (1 + (1 + (1 + (1 + 2)))))))))))) (nP m P L).size := by
  have hN : (nP m P L).size ≤ (nP m P L).size := le_rfl
  have hRd := cp_facts (Q := Q) (m := m) (P := P) (H0 := H0) (i := i)
  have hk := Nat.mod_lt i hm
  have htm : i / m * m ≤ i := Nat.div_mul_le_self i m
  have hy := accT_lt m P (i / m * m) hP
  have hpv := accT_lt m P i hP
  have hstep := accC_step m P i hm
  have hLm : m ≤ L * m := Nat.le_mul_of_pos_left _ (by rcases L with _ | L <;> simp_all)
  unfold cpBody
  refine pt_bindN .mod (.var 10) (.var 0) (by simp [cpL, Atom.WS]) (by simp [cpL, Atom.WS]) (x := i % m)
    (N := nP m P L) (by simp [cpL, Atom.ev, Op.app]) hN (by unfold nP; omega) ?_
  refine pt_bindN .div (.var 10) (.var 0) (by simp [cpL, Atom.WS]) (by simp [cpL, Atom.WS]) (x := i / m)
    (N := nP m P L) (by simp [cpL, Atom.ev, Op.app]) hN
    (by unfold nP; have := Nat.div_le_self i m; omega) ?_
  refine pt_bindN .mul (.var 12) (.var 0) (by simp [cpL, Atom.WS]) (by simp [cpL, Atom.WS]) (x := i / m * m)
    (N := nP m P L) (by simp [cpL, Atom.ev, Op.app]) hN (by unfold nP; omega) ?_
  refine pt_bindH .add (.var 9) (.var 13) (by simp [cpL, Atom.WS]) (by simp [cpL, Atom.WS])
    (x := H0.length + i / m * m) (by simp [cpL, Atom.ev, Op.app]) (fun mm hm' => by rw [(hRd mm hm').2]; omega) ?_
  refine pt_hgetH (.var 14) (by simp [cpL, Atom.WS]) (a := H0.length) (j := i / m * m) (fun mm hm' => (hRd mm hm').1)
    (by show ((H0.length + i / m * m : ℕ) : ℤ).toNat = _; exact Int.toNat_natCast _) (by simp; omega) ?_
  rw [getD_range_map _ (by omega)]
  refine pt_bindH .add (.var 9) (.var 10) (by simp [cpL, Atom.WS]) (by simp [cpL, Atom.WS])
    (x := H0.length + i) (by simp [cpL, Atom.ev, Op.app]) (fun mm hm' => by rw [(hRd mm hm').2]; omega) ?_
  refine pt_hgetH (.var 16) (by simp [cpL, Atom.WS]) (a := H0.length) (j := i) (fun mm hm' => (hRd mm hm').1)
    (by simp [cpL, Atom.ev]) (by simp) ?_
  rw [getD_range_map _ (by omega)]
  refine pt_bindN .eq (.var 11) (.lit 0) (by simp [cpL, Atom.WS]) (by simp [Atom.WS]) (x := if i % m = 0 then 1 else 0)
    (N := nP m P L) (by show Op.app .eq ((i % m : ℕ) : ℤ) ((0 : ℕ) : ℤ) = _; exact op_eq_nat _ 0) hN
    (by unfold nP; split_ifs <;> omega) ?_
  refine pt_bindN .sub (.lit 1) (.var 18) (by simp [Atom.WS]) (by simp [cpL, Atom.WS])
    (x := if i % m = 0 then 0 else 1) (N := nP m P L)
    (by show Op.app .sub (1 : ℤ) (((if i % m = 0 then 1 else 0 : ℕ)) : ℤ) = _
        rw [op_sub1 _ (by split_ifs <;> omega)]; split_ifs <;> rfl) hN (by unfold nP; split_ifs <;> omega) ?_
  refine pt_bindN .mul (.var 19) (.var 17) (by simp [cpL, Atom.WS]) (by simp [cpL, Atom.WS])
    (x := if i % m = 0 then 0 else accT m P i) (N := nP m P L) (op_mul_ite _ _) hN
    (by unfold nP; split_ifs <;> omega) ?_
  refine pt_bindN .add (.var 20) (.var 15) (by simp [cpL, Atom.WS]) (by simp [cpL, Atom.WS])
    (x := (if i % m = 0 then 0 else accT m P i) + accT m P (i / m * m)) (N := nP m P L)
    (by simp [cpL, Atom.ev, Op.app]) hN (by unfold nP; split_ifs <;> omega) ?_
  refine pt_bindN .mod (.var 21) (.var 1) (by simp [cpL, Atom.WS]) (by simp [cpL, Atom.WS])
    (x := accC m P i) (N := nP m P L) (by rw [hstep]; simp [cpL, Atom.ev, Op.app]) hN
    (by unfold nP; have := Nat.mod_lt ((if i % m = 0 then 0 else accT m P i) + accT m P (i / m * m)) hP
        rw [hstep]; omega) ?_
  exact pt_mono (pt_push (.var 22) (by simp [cpL, Atom.WS])) le_rfl (by simp [Atom.lmax])

set_option maxHeartbeats 1200000 in
theorem cpBody_he {Q : Mem → Prop} (m P K W L aT U : ℕ) (hm : 0 < m) (H0 : List ℤ) (i : ℕ) :
    HE cpBody (cpL m P K W L aT U H0.length i) (cpQ Q m P H0 i) [((accC m P (i) : ℕ) : ℤ)] := by
  have hRd := cp_facts (Q := Q) (m := m) (P := P) (H0 := H0) (i := i)
  have htm : i / m * m ≤ i := Nat.div_mul_le_self i m
  have hstep := accC_step m P i hm
  unfold cpBody
  refine he_bind .mod (.var 10) (.var 0) (x := ((i % m : ℕ) : ℤ)) (by simp [cpL, Atom.ev, Op.app]) ?_
  refine he_bind .div (.var 10) (.var 0) (x := ((i / m : ℕ) : ℤ)) (by simp [cpL, Atom.ev, Op.app]) ?_
  refine he_bind .mul (.var 12) (.var 0) (x := ((i / m * m : ℕ) : ℤ)) (by simp [cpL, Atom.ev, Op.app]) ?_
  refine he_bind .add (.var 9) (.var 13) (x := ((H0.length + i / m * m : ℕ) : ℤ)) (by simp [cpL, Atom.ev, Op.app]) ?_
  refine he_hgetH (.var 14) (a := H0.length) (j := i / m * m) (fun mm hm' => (hRd mm hm').1)
    (by show ((H0.length + i / m * m : ℕ) : ℤ).toNat = _; exact Int.toNat_natCast _) (by simp; omega) ?_
  rw [getD_range_map _ (by omega)]
  refine he_bind .add (.var 9) (.var 10) (x := ((H0.length + i : ℕ) : ℤ)) (by simp [cpL, Atom.ev, Op.app]) ?_
  refine he_hgetH (.var 16) (a := H0.length) (j := i) (fun mm hm' => (hRd mm hm').1)
    (by simp [cpL, Atom.ev]) (by simp) ?_
  rw [getD_range_map _ (by omega)]
  refine he_bind .eq (.var 11) (.lit 0) (x := ((if i % m = 0 then 1 else 0 : ℕ) : ℤ))
    (by show Op.app .eq ((i % m : ℕ) : ℤ) ((0 : ℕ) : ℤ) = _; exact op_eq_nat _ 0) ?_
  refine he_bind .sub (.lit 1) (.var 18) (x := ((if i % m = 0 then 0 else 1 : ℕ) : ℤ))
    (by show Op.app .sub (1 : ℤ) (((if i % m = 0 then 1 else 0 : ℕ)) : ℤ) = _
        rw [op_sub1 _ (by split_ifs <;> omega)]; split_ifs <;> rfl) ?_
  refine he_bind .mul (.var 19) (.var 17) (x := ((if i % m = 0 then 0 else accT m P i : ℕ) : ℤ)) (op_mul_ite _ _) ?_
  refine he_bind .add (.var 20) (.var 15)
    (x := (((if i % m = 0 then 0 else accT m P i) + accT m P (i / m * m) : ℕ) : ℤ)) (by simp [cpL, Atom.ev, Op.app]) ?_
  refine he_bind .mod (.var 21) (.var 1) (x := ((accC m P i : ℕ) : ℤ)) (by rw [hstep]; simp [cpL, Atom.ev, Op.app]) ?_
  exact he_eq (he_push (.var 22)) (by simp [cpL, Atom.ev])

/-- The output bit `(t, u)` at `P > 0`. -/
def cfbP (m P K t u : ℕ) : ℕ :=
  if u < K then (if t = 0 then (if u = 0 then 1 else 0) else m ^ t % P / 2 ^ u % 2) else 0

def cpB2 : LProg :=
  .bind .mul (.var 11) (.var 0) (.bind .add (.var 9) (.var 15) (.hget (.var 16) (.bind .add (.var 5) (.var 12)
    (.hget (.var 18) (.bind .le (.var 19) (.var 17) (.ite (.var 20)
      (.bind .div (.var 17) (.var 19) (.bind .mod (.var 21) (.lit 2) (.out (.var 22)))) (.out (.lit 0))))))))

def cpB1 : LProg :=
  .bind .eq (.var 11) (.lit 0) (.ite (.var 14) (.bind .eq (.var 12) (.lit 0) (.out (.var 15))) cpB2)

def cpBit : LProg := .bind .lt (.var 12) (.var 2) (.ite (.var 13) cpB1 (.out (.lit 0)))

def cpOut : LProg := .bind .add (.var 4) (.lit 1) (.loop (.var 10) (.loop (.var 3) cpBit))

/-- **The coefficient bits at `P > 0`** (parameters `[m, P, K, W, L, aT, U]`). -/
def cfpP : LProg :=
  .bind .mul (.var 4) (.var 0) (.bind .mod (.lit 1) (.var 1)
    (.hlen (.seq (.push (.var 8)) (.seq (.loop (.var 7) cpBody) cpOut))))

/-- The memory of the output phase. -/
def cpO (Q : Mem → Prop) (m P L h0 aT M U : ℕ) (mm : Mem) : Prop :=
  Q mm ∧ HeapAt mm h0 ((List.range (L * m + 1)).map fun j => ((accT m P j : ℕ) : ℤ)) ∧ HeapAt mm aT (tabL M U)

def wB2 : ℕ := 1 + (1 + (2 + (1 + (2 + (1 + (1 + (1 + (1 + 2))))))))

set_option maxHeartbeats 1200000 in
theorem cpB2_pt {Q : Mem → Prop} (m P K W L aT U h0 M t u : ℕ) (hm : 0 < m) (hP : 0 < P) (hPM : P < M)
    (hKU : K ≤ U + 1) (ht : t ≤ L) (ht0 : t ≠ 0) (hu : u < K) :
    PT cpB2 ([(m : ℤ), (P : ℤ), (K : ℤ), (W : ℤ), (L : ℤ), (aT : ℤ), (U : ℤ)] ++ [((L * m : ℕ) : ℤ)] ++
      [((1 % P : ℕ) : ℤ)] ++ [(h0 : ℤ)] ++ [((L + 1 : ℕ) : ℤ)] ++ [(t : ℤ)] ++ [(u : ℤ)] ++
      [((if u < K then 1 else 0 : ℕ) : ℤ)] ++ [((if t = 0 then 1 else 0 : ℕ) : ℤ)])
      (cpO Q m P L h0 aT M U) [((cfbP m P K t u : ℕ) : ℤ)] wB2 (nP m P L).size := by
  have hN : (nP m P L).size ≤ (nP m P L).size := le_rfl
  have htm : t * m ≤ L * m := Nat.mul_le_mul_right _ ht
  have hy : accT m P (t * m) = m ^ t % P := accT_base m P t hm
  have hyP : m ^ t % P < P := Nat.mod_lt _ hP
  have hT := tabL_length M U
  have hc : 1 ≤ tabv M u := by unfold tabv; have := Nat.one_le_two_pow (n := u); omega
  have hbit : (if tabv M u ≤ m ^ t % P then m ^ t % P / tabv M u % 2 else 0) = m ^ t % P / 2 ^ u % 2 :=
    tab_bit (M := M) (y := m ^ t % P) (by omega) u
  have hout : m ^ t % P / 2 ^ u % 2 = cfbP m P K t u := by simp [cfbP, hu, ht0]
  unfold cpB2 wB2
  refine pt_bindN .mul (.var 11) (.var 0) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := t * m) (N := nP m P L)
    (by simp [Atom.ev, Op.app]) hN (by unfold nP; omega) ?_
  refine pt_bindH .add (.var 9) (.var 15) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := h0 + t * m)
    (by simp [Atom.ev, Op.app]) (fun mm hm' => by have := hm'.2.1.1; simp at this; omega) ?_
  refine pt_hgetH (.var 16) (by simp [Atom.WS]) (a := h0) (j := t * m) (fun mm hm' => hm'.2.1)
    (by show ((h0 + t * m : ℕ) : ℤ).toNat = _; exact Int.toNat_natCast _) (by simp; omega) ?_
  rw [getD_range_map _ (by omega), hy]
  refine pt_bindH .add (.var 5) (.var 12) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := aT + u)
    (by simp [Atom.ev, Op.app]) (fun mm hm' => by have := hm'.2.2.1; omega) ?_
  refine pt_hgetH (.var 18) (by simp [Atom.WS]) (a := aT) (j := u) (fun mm hm' => hm'.2.2)
    (by simp [Atom.ev]) (by omega) ?_
  rw [tabL_getD M U u (by omega)]
  refine pt_bindN .le (.var 19) (.var 17) (by simp [Atom.WS]) (by simp [Atom.WS])
    (x := if tabv M u ≤ m ^ t % P then 1 else 0) (N := nP m P L)
    (by show Op.app .le ((tabv M u : ℕ) : ℤ) ((m ^ t % P : ℕ) : ℤ) = _; exact op_le_nat _ _) hN
    (by unfold nP; split_ifs <;> omega) ?_
  by_cases hle : tabv M u ≤ m ^ t % P
  · rw [ite_eq_left hle] at hbit
    apply pt_iteT (.var 20)
    · simp [Atom.WS]
    · simp [Atom.ev, hle]
    swap
    · simp [LProg.WS, Atom.WS]
    refine pt_bindN .div (.var 17) (.var 19) (by simp [Atom.WS]) (by simp [Atom.WS])
      (x := m ^ t % P / tabv M u) (N := nP m P L) (by simp [Atom.ev, Op.app]) hN
      (by unfold nP; have := Nat.div_le_self (m ^ t % P) (tabv M u); omega) ?_
    refine pt_bindN .mod (.var 21) (.lit 2) (by simp [Atom.WS]) (by simp [Atom.WS])
      (x := cfbP m P K t u) (N := nP m P L) (by simp [Atom.ev, Op.app]; rw [← hout, ← hbit]; push_cast; rfl) hN
      (by unfold nP; rw [← hout]; omega) ?_
    exact pt_mono (pt_eq (pt_out (.var 22) (by simp [Atom.WS])) (by simp [Atom.ev])) le_rfl (by simp [Atom.lmax])
  · rw [ite_eq_right hle] at hbit
    apply pt_iteF (.var 20)
    · simp [Atom.WS]
    · simp [Atom.ev, hle]
    · exact pt_mono (pt_eq (pt_out (.lit 0) (by simp [Atom.WS])) (by simp [Atom.ev]; rw [← hout, ← hbit]; rfl))
        (by norm_num) (by simp [Atom.lmax])
    · simp [LProg.WS, Atom.WS]

theorem cpBit_pt {Q : Mem → Prop} (m P K W L aT U h0 M t u : ℕ) (hm : 0 < m) (hP : 0 < P) (hPM : P < M)
    (hKU : K ≤ U + 1) (ht : t ≤ L) :
    PT cpBit ([(m : ℤ), (P : ℤ), (K : ℤ), (W : ℤ), (L : ℤ), (aT : ℤ), (U : ℤ)] ++ [((L * m : ℕ) : ℤ)] ++
      [((1 % P : ℕ) : ℤ)] ++ [(h0 : ℤ)] ++ [((L + 1 : ℕ) : ℤ)] ++ [(t : ℤ)] ++ [(u : ℤ)])
      (cpO Q m P L h0 aT M U) [((cfbP m P K t u : ℕ) : ℤ)] (1 + (1 + (1 + (1 + wB2)))) (nP m P L).size := by
  have hN : (nP m P L).size ≤ (nP m P L).size := le_rfl
  have hw : 3 ≤ wB2 := by unfold wB2; omega
  unfold cpBit
  refine pt_bindN .lt (.var 12) (.var 2) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := if u < K then 1 else 0)
    (N := nP m P L) (by show Op.app .lt (u : ℤ) (K : ℤ) = _; exact op_lt_nat u K) hN
    (by unfold nP; split_ifs <;> omega) ?_
  by_cases hu : u < K
  · apply pt_iteT (.var 13)
    · simp [Atom.WS]
    · simp [Atom.ev, hu]
    swap
    · simp [LProg.WS, Atom.WS]
    unfold cpB1
    refine pt_bindN .eq (.var 11) (.lit 0) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := if t = 0 then 1 else 0)
      (N := nP m P L) (by show Op.app .eq (t : ℤ) ((0 : ℕ) : ℤ) = _; exact op_eq_nat t 0) hN
      (by unfold nP; split_ifs <;> omega) ?_
    by_cases ht0 : t = 0
    · apply pt_iteT (.var 14)
      · simp [Atom.WS]
      · simp [Atom.ev, ht0]
      · refine pt_mono ?_ (W := 1 + 2) (by omega) le_rfl
        refine pt_bindN .eq (.var 12) (.lit 0) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := cfbP m P K t u)
          (N := nP m P L) (by show Op.app .eq (u : ℤ) ((0 : ℕ) : ℤ) = _; rw [op_eq_nat u 0]; simp [cfbP, hu, ht0])
          hN (by unfold nP cfbP; split_ifs <;> omega) ?_
        exact pt_mono (pt_eq (pt_out (.var 15) (by simp [Atom.WS])) (by simp [Atom.ev])) le_rfl (by simp [Atom.lmax])
      · simp [cpB2, LProg.WS, Atom.WS]
    · apply pt_iteF (.var 14)
      · simp [Atom.WS]
      · simp [Atom.ev, ht0]
      · exact cpB2_pt m P K W L aT U h0 M t u hm hP hPM hKU ht ht0 hu
      · simp [LProg.WS, Atom.WS]
  · apply pt_iteF (.var 13)
    · simp [Atom.WS]
    · simp [Atom.ev, hu]
    · exact pt_mono (pt_eq (pt_out (.lit 0) (by simp [Atom.WS])) (by simp [Atom.ev, cfbP, hu])) (by omega)
        (by simp [Atom.lmax])
    · simp [cpB1, cpB2, LProg.WS, Atom.WS]

theorem cpOut_pt {Q : Mem → Prop} (hQ : HMono Q) (m P K W L aT U h0 M : ℕ) (hm : 0 < m) (hP : 0 < P) (hPM : P < M)
    (hKU : K ≤ U + 1) :
    PT cpOut ([(m : ℤ), (P : ℤ), (K : ℤ), (W : ℤ), (L : ℤ), (aT : ℤ), (U : ℤ)] ++ [((L * m : ℕ) : ℤ)] ++
      [((1 % P : ℕ) : ℤ)] ++ [(h0 : ℤ)]) (cpO Q m P L h0 aT M U)
      ((List.range (L + 1)).flatMap fun t => (List.range W).flatMap fun u => [((cfbP m P K t u : ℕ) : ℤ)])
      (1 + (2 + ∑ _t ∈ Finset.range (L + 1), ((2 + ∑ _u ∈ Finset.range W, ((1 + (1 + (1 + (1 + wB2)))) + 2)) + 2)))
      (nP m P L).size := by
  have hS : StableM (cpO Q m P L h0 aT M U) :=
    (hmono_and hQ (hmono_and (hmono_heapAt _ _) (hmono_heapAt _ _))).stableM
  unfold cpOut
  refine pt_bindN .add (.var 4) (.lit 1) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := L + 1) (N := nP m P L)
    (by simp [Atom.ev, Op.app]) le_rfl (by unfold nP; have := Nat.le_mul_of_pos_right L hm; omega) ?_
  refine pt_loop (.var 10) (by simp [Atom.WS]) rfl (C := L + 1) (by simp [Atom.ev]) hS
    (by simp [cpBit, cpB1, cpB2, LProg.WS, Atom.WS]) _ _ _ (fun t ht => ?_)
  exact pt_loop (.var 3) (by simp [Atom.WS]) rfl (C := W) (by simp [Atom.ev]) hS
    (by simp [cpBit, cpB1, cpB2, LProg.WS, Atom.WS]) _ _ _
    (fun u _ => cpBit_pt m P K W L aT U h0 M t u hm hP hPM hKU (by omega))

/-- The work of `cfpP`. -/
def wCFP (m W L : ℕ) : ℕ := 40 * (L + 1) * (m + W + 1) + 40

theorem cfp_pt {Q : Mem → Prop} (hQ : HMono Q) (m P K W L aT U M : ℕ) (hm : 0 < m) (hP : 0 < P) (hPM : P < M)
    (hKU : K ≤ U + 1) (hQT : ∀ mm, Q mm → HeapAt mm aT (tabL M U)) :
    PT cfpP [(m : ℤ), (P : ℤ), (K : ℤ), (W : ℤ), (L : ℤ), (aT : ℤ), (U : ℤ)] Q
      ((List.range (L + 1)).flatMap fun t => (List.range W).flatMap fun u => [((cfbP m P K t u : ℕ) : ℤ)])
      (wCFP m W L) (nP m P L).size := by
  have hN : (nP m P L).size ≤ (nP m P L).size := le_rfl
  set WO := 1 + (2 + ∑ _t ∈ Finset.range (L + 1), ((2 + ∑ _u ∈ Finset.range W, ((1 + (1 + (1 + (1 + wB2)))) + 2)) + 2))
  unfold cfpP
  refine pt_mono (W := 1 + (1 + (1 + (2 + ((2 + ∑ _i ∈ Finset.range (L * m),
    ((1 + (1 + (1 + (1 + (2 + (1 + (2 + (1 + (1 + (1 + (1 + (1 + 2)))))))))))) + 2)) + WO)))))
    (B := max (Atom.var 8).lmax (max (nP m P L).size (nP m P L).size)) ?_ ?_ (by simp [Atom.lmax])
  · refine pt_bindN .mul (.var 4) (.var 0) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := L * m) (N := nP m P L)
      (by simp [Atom.ev, Op.app]) (le_max_of_le_right (le_max_left _ _)) (by unfold nP; omega) ?_
    refine pt_bindN .mod (.lit 1) (.var 1) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := 1 % P) (N := nP m P L)
      (by simp [Atom.ev, Op.app]) (le_max_of_le_right (le_max_left _ _))
      (by unfold nP; have := Nat.mod_lt 1 hP; omega) ?_
    have e : ∀ (h i : ℕ), [(m : ℤ), (P : ℤ), (K : ℤ), (W : ℤ), (L : ℤ), (aT : ℤ), (U : ℤ)] ++ [((L * m : ℕ) : ℤ)] ++
        [((1 % P : ℕ) : ℤ)] ++ [(h : ℤ)] ++ [(i : ℤ)] = cpL m P K W L aT U h i := fun h i => by simp [cpL]
    refine pt_eq (pt_tab (L := [(m : ℤ), (P : ℤ), (K : ℤ), (W : ℤ), (L : ℤ), (aT : ℤ), (U : ℤ)] ++ [((L * m : ℕ) : ℤ)] ++
        [((1 % P : ℕ) : ℤ)]) hQ (.var 8) (by simp [Atom.WS]) (.var 7) (by simp [Atom.WS]) rfl (C := L * m)
      (fun h0 => by show ((L * m : ℕ) : ℤ).toNat = _; exact Int.toNat_natCast _) (body := cpBody) (out := cpOut)
      (by simp [cpBody, LProg.WS, Atom.WS]) ((1 % P : ℕ) : ℤ) (fun h0 => rfl)
      (fun j => [((accC m P j : ℕ) : ℤ)]) (fun _ => [])
      (fun _ => 1 + (1 + (1 + (1 + (2 + (1 + (2 + (1 + (1 + (1 + (1 + (1 + 2)))))))))))) (nP m P L).size
      (fun H0 i hi => by rw [e]; exact cpBody_pt m P K W L aT U hm hP H0 i hi)
      (fun H0 i _ => by rw [e]; exact cpBody_he m P K W L aT U hm H0 i)
      (fun h0 => pt_weak (cpOut_pt hQ m P K W L aT U h0 M hm hP hPM hKU)
        (fun mm hm' => ⟨hm'.1, by rw [← acc_cells]; exact hm'.2, hQT mm hm'.1⟩))) (by simp)
  · simp only [WO, Finset.sum_const, Finset.card_range, smul_eq_mul, wB2, wCFP]
    nlinarith [Nat.zero_le (L * m), Nat.zero_le (L * W)]

/-- **The coefficient bits of row `j`** (parameters `[m, P, K, W, L, aT, U]`, `m = j + 1`). -/
def cftP : LProg := .ite (.var 1) cfpP cf0P

/-- The coefficient table of row `j`: the bits `u < W` of `cf K L s P j t`, `t ≤ L`. -/
def cfTab (W K L s P j : ℕ) : List ℤ :=
  (List.range (L + 1)).flatMap fun t => encL (cbits W (WiredPhaseGrid.cf K L s P j t))

theorem cfb_eq (W K L s P j t : ℕ) (hj : j < s) (ht : t < L + 1) (hK : K < W) :
    (List.range W).flatMap (fun u => [((if P = 0 then cfb0 (j + 1) K t u else cfbP (j + 1) P K t u : ℕ) : ℤ)]) =
      encL (cbits W (WiredPhaseGrid.cf K L s P j t)) := by
  rw [flatMap_single_eq, cbits_cf W K L s P j t hK, cf_eq K L s P j t hj ht]
  simp only [encL, List.map_map]
  refine List.map_congr_left fun u _ => ?_
  simp only [Function.comp_apply]
  congr 1
  by_cases hu : u < K
  · rw [ite_eq_left hu]
    by_cases hP : P = 0
    · rw [ite_eq_left hP, cfb0, ite_eq_left hu, vW]
      by_cases ht0 : t = 0
      · rw [ite_eq_left ht0, ht0, pow_zero]
      · rw [ite_eq_right ht0, hP, Nat.mod_zero]
    · rw [ite_eq_right hP, cfbP, ite_eq_left hu]
      by_cases ht0 : t = 0
      · rw [ite_eq_left ht0, ite_eq_left ht0, one_bit hu]
      · rw [ite_eq_right ht0, ite_eq_right ht0, bit_mod _ hu]
  · rw [ite_eq_right hu]; split_ifs <;> simp [cfb0, cfbP, hu]

/-- The work and fit of `cftP`. -/
def wCFT (m W L K : ℕ) : ℕ := 1 + (wCFP m W L + wCF0 K W L)

def nCFT (m P K L : ℕ) : ℕ := max (nP m P L).size (n0 m K L).size

theorem cft_pt {Q : Mem → Prop} (hQ : HMono Q) (W K L s P j aT U M : ℕ) (hj : j < s) (hK : K < W) (hPM : P < M)
    (hKU : K ≤ U + 1) (hQT : ∀ mm, Q mm → HeapAt mm aT (tabL M U)) :
    PT cftP [((j + 1 : ℕ) : ℤ), (P : ℤ), (K : ℤ), (W : ℤ), (L : ℤ), (aT : ℤ), (U : ℤ)] Q (cfTab W K L s P j)
      (wCFT (j + 1) W L K) (nCFT (j + 1) P K L) := by
  have e : ∀ c : ℕ → ℕ → ℕ, (∀ t < L + 1, (List.range W).flatMap (fun u => [((c t u : ℕ) : ℤ)]) =
      encL (cbits W (WiredPhaseGrid.cf K L s P j t))) →
      ((List.range (L + 1)).flatMap fun t => (List.range W).flatMap fun u => [((c t u : ℕ) : ℤ)]) =
        cfTab W K L s P j := fun c hc => List.flatMap_congr (fun t ht => hc t (List.mem_range.mp ht))
  unfold cftP
  by_cases hP : P = 0
  · apply pt_iteF (.var 1)
    · simp [Atom.WS]
    · simp [Atom.ev, hP]
    · refine pt_mono (pt_eq (cf0_pt hQ (j + 1) P K W L aT U (by omega)) (e _ fun t ht => ?_))
        (by omega) (le_max_right _ _)
      have := cfb_eq W K L s P j t hj ht hK
      rwa [show (fun u => [((if P = 0 then cfb0 (j + 1) K t u else cfbP (j + 1) P K t u : ℕ) : ℤ)]) =
        fun u => [((cfb0 (j + 1) K t u : ℕ) : ℤ)] from by funext u; rw [ite_eq_left hP]] at this
    · simp [cfpP, cpBody, cpOut, cpBit, cpB1, cpB2, LProg.WS, Atom.WS]
  · apply pt_iteT (.var 1)
    · simp [Atom.WS]
    · simp [Atom.ev, hP]
    · refine pt_mono (pt_eq (cfp_pt hQ (j + 1) P K W L aT U M (by omega) (by omega) hPM hKU hQT)
        (e _ fun t ht => ?_)) (by omega) (le_max_left _ _)
      have := cfb_eq W K L s P j t hj ht hK
      rwa [show (fun u => [((if P = 0 then cfb0 (j + 1) K t u else cfbP (j + 1) P K t u : ℕ) : ℤ)]) =
        fun u => [((cfbP (j + 1) P K t u : ℕ) : ℤ)] from by funext u; rw [ite_eq_right hP]] at this
    · simp [cf0P, c0Body, c0Init, c0Step, c0Out, LProg.WS, Atom.WS]

end PhT

end FrontTwin

end RandomSubcubic

end LinearQuerySynthesis

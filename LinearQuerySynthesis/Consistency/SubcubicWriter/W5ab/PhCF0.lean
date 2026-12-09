import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ab.PhSub

set_option autoImplicit false

/-!
At `P = 0` the coefficient `cf j t` is `m^t mod 2^K` (`m = j + 1`), which need not fit a machine word:
`cf0P` (parameters `[m, P, K, W, L, aT, U]`) keeps the bits of `m^t mod 2^K` on the heap, one block of `K`
cells `[bit, carry]` per `t`, each block the previous one times `m` with a carry (`carry_cell`), and writes
the bits `u < W` of every `t ≤ L` (`cfb0`).
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace FrontTwin

namespace PhT

open IBC IBC.LP IBC.LP.TW5

/-- Cell `i = t K + u` of the table: bit `u` of `m^t mod 2^K` and the carry into bit `u + 1` of the next block. -/
def c0Cell (m K i : ℕ) : List ℤ :=
  [((vW m K (i / K) / 2 ^ (i % K) % 2 : ℕ) : ℤ), ((if i / K = 0 then 0 else cyW m K (i / K - 1) (i % K + 1) : ℕ) : ℤ)]

/-- The output bit `(t, u)`. -/
def cfb0 (m K t u : ℕ) : ℕ := if u < K then vW m K t / 2 ^ u % 2 else 0

def c0Step : LProg :=
  .bind .monus (.var 10) (.var 2) (.bind .mod (.var 10) (.var 2) (.bind .mul (.lit 2) (.var 12)
  (.bind .add (.var 9) (.var 14) (.bind .add (.var 15) (.lit 1) (.hget (.var 16) (.bind .mul (.lit 2) (.var 10)
  (.bind .add (.var 9) (.var 18) (.hget (.var 19) (.bind .eq (.var 13) (.lit 0) (.bind .sub (.lit 1) (.var 21)
  (.bind .mul (.var 22) (.var 20) (.bind .mul (.var 0) (.var 17) (.bind .add (.var 24) (.var 23)
  (.bind .mod (.var 25) (.lit 2) (.bind .div (.var 25) (.lit 2) (.seq (.push (.var 26)) (.push (.var 27))))))))))))))))))

def c0Init : LProg := .bind .eq (.var 10) (.lit 0) (.seq (.push (.var 12)) (.push (.lit 0)))

def c0Body : LProg := .bind .lt (.var 10) (.var 2) (.ite (.var 11) c0Init c0Step)

def c0Out : LProg :=
  .loop (.var 7) (.loop (.var 3) (.bind .lt (.var 11) (.var 2) (.ite (.var 12)
    (.bind .mul (.var 10) (.var 2) (.bind .add (.var 13) (.var 11) (.bind .mul (.lit 2) (.var 14)
      (.bind .add (.var 9) (.var 15) (.bind .add (.var 16) (.lit 1) (.hget (.var 17) (.out (.var 18))))))))
    (.out (.lit 0)))))

/-- **The coefficient bits at `P = 0`** (parameters `[m, P, K, W, L, aT, U]`). -/
def cf0P : LProg :=
  .bind .add (.var 4) (.lit 1) (.bind .mul (.var 7) (.var 2)
    (.hlen (.seq (.push (.lit 0)) (.seq (.loop (.var 8) c0Body) c0Out))))

theorem c0Cell_length (m K i : ℕ) : (c0Cell m K i).length = 2 := rfl

theorem flatMap_two_getD (f : ℕ → List ℤ) (hf : ∀ i, (f i).length = 2) :
    ∀ (n j : ℕ), j < n → ∀ c < 2, ((List.range n).flatMap f).getD (2 * j + c) 0 = (f j).getD c 0 := by
  intro n
  induction n with
  | zero => intro j hj; omega
  | succ n ih =>
    intro j hj c hc
    have hl : ((List.range n).flatMap f).length = 2 * n := by
      rw [List.length_flatMap]; simp [hf]; ring
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rcases Nat.lt_or_ge j n with h | h
    · rw [List.getD_append _ _ _ _ (by rw [hl]; omega), ih j h c hc]
    · have : j = n := by omega
      subst this
      rw [List.getD_append_right _ _ _ _ (by rw [hl]; omega), hl, show 2 * j + c - 2 * j = c by omega]

theorem flatMap_two_length (f : ℕ → List ℤ) (hf : ∀ i, (f i).length = 2) (n : ℕ) :
    ((List.range n).flatMap f).length = 2 * n := by
  rw [List.length_flatMap]; simp [hf]; ring

theorem vW_bit_le (m K t u : ℕ) : vW m K t / 2 ^ u % 2 ≤ 1 := by
  have := Nat.mod_lt (vW m K t / 2 ^ u) (show 0 < 2 by norm_num); omega

theorem cyW_lt (m K t u : ℕ) (hm : 0 < m) : cyW m K t u < m := by
  unfold cyW
  have h1 : vW m K t % 2 ^ u < 2 ^ u := Nat.mod_lt _ (by positivity)
  rw [Nat.div_lt_iff_lt_mul (by positivity)]
  exact Nat.mul_lt_mul_of_pos_left h1 hm

theorem he_eq {L : List ℤ} {Q : Mem → Prop} {P : LProg} {hs hs' : List ℤ} (h : HE P L Q hs) (e : hs = hs') :
    HE P L Q hs' := e ▸ h

theorem pt_pushPush {L : List ℤ} {Q : Mem → Prop} (x y : Atom) (hx : x.WS L.length) (hy : y.WS L.length) :
    PT (.seq (.push x) (.push y)) L Q [] (2 + 2) (max x.lmax y.lmax) ∧
      HE (.seq (.push x) (.push y)) L Q [x.ev L, y.ev L] := by
  refine ⟨pt_seqH (Q' := fun _ => True) (pt_push x hx) (pt_push y hy) (fun _ _ => trivial), ?_⟩
  have := he_seqH (Q' := fun _ => True) (he_push (L := L) (Q := Q) x) (he_push (L := L) (Q := fun _ => True) y)
    (fun _ _ => trivial)
  simpa using this

/-- The arguments of the step. -/
def c0L (m P K W L aT U h0 i : ℕ) : List ℤ :=
  [(m : ℤ), (P : ℤ), (K : ℤ), (W : ℤ), (L : ℤ), (aT : ℤ), (U : ℤ), ((L + 1 : ℕ) : ℤ), (((L + 1) * K : ℕ) : ℤ),
    (h0 : ℤ), (i : ℤ), ((if i < K then 1 else 0 : ℕ) : ℤ)]

/-- The heap before step `i`. -/
def c0Q (Q : Mem → Prop) (m K : ℕ) (H0 : List ℤ) (i : ℕ) (mm : Mem) : Prop :=
  Q mm ∧ mm.heap = H0 ++ [0] ++ (List.range i).flatMap (c0Cell m K)

/-- The bound of the numbers of `cf0P`. -/
def n0 (m K L : ℕ) : ℕ := 2 * m + (L + 1) * K + L + 4

theorem c0_read {Q : Mem → Prop} {m K : ℕ} {H0 : List ℤ} {i : ℕ} :
    ∀ mm, c0Q Q m K H0 i mm → HeapAt mm (H0.length + 1) ((List.range i).flatMap (c0Cell m K)) := by
  intro mm hm
  have := heapAt_of_eq (m := mm) (H := H0 ++ [0]) (l := (List.range i).flatMap (c0Cell m K)) (by rw [hm.2])
  simpa using this

theorem c0_len {Q : Mem → Prop} {m K : ℕ} {H0 : List ℤ} {i : ℕ} :
    ∀ mm, c0Q Q m K H0 i mm → mm.heap.length = H0.length + 1 + 2 * i := by
  intro mm hm; rw [hm.2]; simp [flatMap_two_length _ (c0Cell_length m K)]; ring

theorem c0_bit (m K j : ℕ) : ((c0Cell m K j).getD 0 0) = ((vW m K (j / K) / 2 ^ (j % K) % 2 : ℕ) : ℤ) := rfl

theorem c0_cy (m K j : ℕ) :
    ((c0Cell m K j).getD 1 0) = ((if j / K = 0 then 0 else cyW m K (j / K - 1) (j % K + 1) : ℕ) : ℤ) := rfl

set_option maxHeartbeats 1200000 in
theorem c0Step_pt {Q : Mem → Prop} (hQ : HMono Q) (m P K W L aT U : ℕ) (hm : 0 < m) (H0 : List ℤ) (i : ℕ)
    (hi : i < (L + 1) * K) (hiK : K ≤ i) :
    PT c0Step (c0L m P K W L aT U H0.length i) (c0Q Q m K H0 i) []
      (1 + (1 + (1 + (1 + (1 + (2 + (1 + (1 + (2 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (2 + 2)))))))))))))))))
      (n0 m K L).size := by
  have hK : 0 < K := Nat.pos_of_ne_zero (by rintro rfl; simp at hi)
  have hN : (n0 m K L).size ≤ (n0 m K L).size := le_rfl
  have hn0 : n0 m K L = 2 * m + (L + 1) * K + L + 4 := rfl
  have hdm := Nat.div_add_mod i K
  have huK : i % K < K := Nat.mod_lt _ hK
  have ht1 : 1 ≤ i / K := (Nat.le_div_iff_mul_le hK).2 (by omega)
  generalize ht : i / K = t at hdm ht1
  generalize hu : i % K = u at hdm huK
  rw [Nat.mul_comm] at hdm
  have htK : (t - 1) * K + K = t * K := by rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel ht1]
  have hiK' : i - K = (t - 1) * K + u := by omega
  have hjd := divmod_add (m := K) (t := t - 1) huK
  have hb : (c0Cell m K (i - K)).getD 0 0 = ((vW m K (t - 1) / 2 ^ u % 2 : ℕ) : ℤ) := by
    rw [c0_bit, hiK', hjd.1, hjd.2]
  have hcin : (if u = 0 then 0 else 1) * ((c0Cell m K (i - 1)).getD 1 0) = ((cyW m K (t - 1) u : ℕ) : ℤ) := by
    by_cases hu0 : u = 0
    · rw [ite_eq_left hu0, hu0, cyW_zero]; simp
    · rw [ite_eq_right hu0, c0_cy]
      have hi1 : i - 1 = t * K + (u - 1) := by omega
      have hd1 := divmod_add (m := K) (t := t) (show u - 1 < K by omega)
      rw [hi1, hd1.1, hd1.2, ite_eq_right (by omega), Nat.sub_add_cancel (by omega)]; simp
  have hcc := carry_cell (m := m) (K := K) (t := t - 1) huK
  rw [Nat.sub_add_cancel ht1] at hcc
  have hcell : c0Cell m K i = [((vW m K t / 2 ^ u % 2 : ℕ) : ℤ), ((cyW m K (t - 1) (u + 1) : ℕ) : ℤ)] := by
    simp only [c0Cell, ht, hu, ite_eq_right (show t ≠ 0 by omega)]
  have hbit := vW_bit_le m K (t - 1) u
  have hcy := cyW_lt m K (t - 1) u hm
  have hcl := c0Cell_length m K
  have hRd := c0_read (Q := Q) (m := m) (K := K) (H0 := H0) (i := i)
  have hLn := c0_len (Q := Q) (m := m) (K := K) (H0 := H0) (i := i)
  have hgb : ((List.range i).flatMap (c0Cell m K)).getD (2 * (i - K) + 0) 0 = (c0Cell m K (i - K)).getD 0 0 :=
    flatMap_two_getD _ hcl i (i - K) (by omega) 0 (by omega)
  have hgc : ((List.range i).flatMap (c0Cell m K)).getD (2 * (i - 1) + 1) 0 = (c0Cell m K (i - 1)).getD 1 0 :=
    flatMap_two_getD _ hcl i (i - 1) (by omega) 1 (by omega)
  have hfl : ((List.range i).flatMap (c0Cell m K)).length = 2 * i := flatMap_two_length _ hcl i
  have hcp : ∃ c : ℕ, (c0Cell m K (i - 1)).getD 1 0 = (c : ℤ) := ⟨_, c0_cy m K (i - 1)⟩
  obtain ⟨cp, hcp⟩ := hcp
  have hcin' : (if u = 0 then 0 else cp) = cyW m K (t - 1) u := by
    have h := hcin; rw [hcp] at h
    have h' : (((if u = 0 then 0 else 1) * cp : ℕ) : ℤ) = ((cyW m K (t - 1) u : ℕ) : ℤ) := by push_cast; exact h
    have h'' := Nat.cast_injective h'
    rw [← h'']; split_ifs <;> simp
  have hQh : HeapOnly (c0Q Q m K H0 i) := heapOnly_and hQ.heapOnly (heapOnly_eq _)
  have hKL : K ≤ (L + 1) * K := Nat.le_mul_of_pos_left _ (by omega)
  have hv26 : ((((m * (vW m K (t - 1) / 2 ^ u % 2) + cyW m K (t - 1) u) % 2 : ℕ) : ℤ)) =
      ((vW m K t / 2 ^ u % 2 : ℕ) : ℤ) := by rw [hcc.1]
  have hv27 : ((((m * (vW m K (t - 1) / 2 ^ u % 2) + cyW m K (t - 1) u) / 2 : ℕ) : ℤ)) =
      ((cyW m K (t - 1) (u + 1) : ℕ) : ℤ) := by rw [hcc.2]
  have hmb : m * (vW m K (t - 1) / 2 ^ u % 2) ≤ m := by
    have := Nat.mul_le_mul_left m hbit; omega
  have hsplit : ∀ (x y : Atom) (Lf : List ℤ), x.WS Lf.length → y.WS Lf.length →
      PT (.seq (.push x) (.push y)) Lf (c0Q Q m K H0 i) [] (2 + 2) (max x.lmax y.lmax) ∧
      HE (.seq (.push x) (.push y)) Lf (c0Q Q m K H0 i) [x.ev Lf, y.ev Lf] := fun x y Lf hx hy =>
    pt_pushPush x y hx hy
  unfold c0Step
  refine pt_bindN .monus (.var 10) (.var 2) (by simp [c0L, Atom.WS]) (by simp [c0L, Atom.WS]) (x := i - K)
    (N := n0 m K L) (by show Op.app .monus (i : ℤ) (K : ℤ) = _; exact op_monus_nat i K) hN (by omega) ?_
  refine pt_bindN .mod (.var 10) (.var 2) (by simp [c0L, Atom.WS]) (by simp [c0L, Atom.WS]) (x := u)
    (N := n0 m K L) (by simp [c0L, Atom.ev, Op.app]; exact_mod_cast hu) hN (by omega) ?_
  refine pt_bindH .mul (.lit 2) (.var 12) (by simp [Atom.WS]) (by simp [c0L, Atom.WS]) (x := 2 * (i - K))
    (by simp [c0L, Atom.ev, Op.app]) (fun mm hm => by rw [hLn mm hm]; omega) ?_
  refine pt_bindH .add (.var 9) (.var 14) (by simp [c0L, Atom.WS]) (by simp [c0L, Atom.WS])
    (x := H0.length + 2 * (i - K)) (by simp [c0L, Atom.ev, Op.app]) (fun mm hm => by rw [hLn mm hm]; omega) ?_
  refine pt_bindH .add (.var 15) (.lit 1) (by simp [c0L, Atom.WS]) (by simp [Atom.WS])
    (x := H0.length + 2 * (i - K) + 1) (by simp [c0L, Atom.ev, Op.app]) (fun mm hm => by rw [hLn mm hm]; omega) ?_
  refine pt_hgetH (.var 16) (by simp [c0L, Atom.WS]) (a := H0.length + 1) (j := 2 * (i - K) + 0) hRd
    (by simp [c0L, Atom.ev]; omega) (by omega) ?_
  rw [hgb, hb]
  refine pt_bindH .mul (.lit 2) (.var 10) (by simp [Atom.WS]) (by simp [c0L, Atom.WS]) (x := 2 * i)
    (by simp [c0L, Atom.ev, Op.app]) (fun mm hm => by rw [hLn mm hm]; omega) ?_
  refine pt_bindH .add (.var 9) (.var 18) (by simp [c0L, Atom.WS]) (by simp [c0L, Atom.WS])
    (x := H0.length + 2 * i) (by simp [c0L, Atom.ev, Op.app]) (fun mm hm => by rw [hLn mm hm]; omega) ?_
  refine pt_hgetH (.var 19) (by simp [c0L, Atom.WS]) (a := H0.length + 1) (j := 2 * (i - 1) + 1) hRd
    (by simp [c0L, Atom.ev]; omega) (by omega) ?_
  rw [hgc, hcp]
  refine pt_bindN .eq (.var 13) (.lit 0) (by simp [c0L, Atom.WS]) (by simp [Atom.WS])
    (x := if u = 0 then 1 else 0) (N := n0 m K L) (by show Op.app .eq (u : ℤ) ((0 : ℕ) : ℤ) = _; exact op_eq_nat u 0)
    hN (by split_ifs <;> omega) ?_
  refine pt_bindN .sub (.lit 1) (.var 21) (by simp [Atom.WS]) (by simp [c0L, Atom.WS])
    (x := if u = 0 then 0 else 1) (N := n0 m K L)
    (by show Op.app .sub (1 : ℤ) (((if u = 0 then 1 else 0 : ℕ)) : ℤ) = _
        rw [op_sub1 _ (by split_ifs <;> omega)]; split_ifs <;> rfl) hN (by split_ifs <;> omega) ?_
  refine pt_bindN .mul (.var 22) (.var 20) (by simp [c0L, Atom.WS]) (by simp [c0L, Atom.WS])
    (x := cyW m K (t - 1) u) (N := n0 m K L) (by simp [c0L, Atom.ev, Op.app]; exact_mod_cast hcin') hN
    (by omega) ?_
  refine pt_bindN .mul (.var 0) (.var 17) (by simp [c0L, Atom.WS]) (by simp [c0L, Atom.WS])
    (x := m * (vW m K (t - 1) / 2 ^ u % 2)) (N := n0 m K L) (by simp [c0L, Atom.ev, Op.app]) hN (by omega) ?_
  refine pt_bindN .add (.var 24) (.var 23) (by simp [c0L, Atom.WS]) (by simp [c0L, Atom.WS])
    (x := m * (vW m K (t - 1) / 2 ^ u % 2) + cyW m K (t - 1) u) (N := n0 m K L) (by simp [c0L, Atom.ev, Op.app])
    hN (by omega) ?_
  refine pt_bindN .mod (.var 25) (.lit 2) (by simp [c0L, Atom.WS]) (by simp [Atom.WS])
    (x := (m * (vW m K (t - 1) / 2 ^ u % 2) + cyW m K (t - 1) u) % 2) (N := n0 m K L)
    (by simp [c0L, Atom.ev, Op.app]) hN (by omega) ?_
  refine pt_bindN .div (.var 25) (.lit 2) (by simp [c0L, Atom.WS]) (by simp [Atom.WS])
    (x := (m * (vW m K (t - 1) / 2 ^ u % 2) + cyW m K (t - 1) u) / 2) (N := n0 m K L)
    (by simp [c0L, Atom.ev, Op.app]) hN (by omega) ?_
  exact pt_mono (hsplit (.var 26) (.var 27) _ (by simp [c0L, Atom.WS]) (by simp [c0L, Atom.WS])).1 le_rfl
    (by simp [Atom.lmax])

set_option maxHeartbeats 1200000 in
theorem c0Step_he {Q : Mem → Prop} (hQ : HMono Q) (m P K W L aT U : ℕ) (hm : 0 < m) (H0 : List ℤ) (i : ℕ)
    (hi : i < (L + 1) * K) (hiK : K ≤ i) :
    HE c0Step (c0L m P K W L aT U H0.length i) (c0Q Q m K H0 i) (c0Cell m K i) := by
  have hK : 0 < K := Nat.pos_of_ne_zero (by rintro rfl; simp at hi)
  have hN : (n0 m K L).size ≤ (n0 m K L).size := le_rfl
  have hn0 : n0 m K L = 2 * m + (L + 1) * K + L + 4 := rfl
  have hdm := Nat.div_add_mod i K
  have huK : i % K < K := Nat.mod_lt _ hK
  have ht1 : 1 ≤ i / K := (Nat.le_div_iff_mul_le hK).2 (by omega)
  generalize ht : i / K = t at hdm ht1
  generalize hu : i % K = u at hdm huK
  rw [Nat.mul_comm] at hdm
  have htK : (t - 1) * K + K = t * K := by rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel ht1]
  have hiK' : i - K = (t - 1) * K + u := by omega
  have hjd := divmod_add (m := K) (t := t - 1) huK
  have hb : (c0Cell m K (i - K)).getD 0 0 = ((vW m K (t - 1) / 2 ^ u % 2 : ℕ) : ℤ) := by
    rw [c0_bit, hiK', hjd.1, hjd.2]
  have hcin : (if u = 0 then 0 else 1) * ((c0Cell m K (i - 1)).getD 1 0) = ((cyW m K (t - 1) u : ℕ) : ℤ) := by
    by_cases hu0 : u = 0
    · rw [ite_eq_left hu0, hu0, cyW_zero]; simp
    · rw [ite_eq_right hu0, c0_cy]
      have hi1 : i - 1 = t * K + (u - 1) := by omega
      have hd1 := divmod_add (m := K) (t := t) (show u - 1 < K by omega)
      rw [hi1, hd1.1, hd1.2, ite_eq_right (by omega), Nat.sub_add_cancel (by omega)]; simp
  have hcc := carry_cell (m := m) (K := K) (t := t - 1) huK
  rw [Nat.sub_add_cancel ht1] at hcc
  have hcell : c0Cell m K i = [((vW m K t / 2 ^ u % 2 : ℕ) : ℤ), ((cyW m K (t - 1) (u + 1) : ℕ) : ℤ)] := by
    simp only [c0Cell, ht, hu, ite_eq_right (show t ≠ 0 by omega)]
  have hbit := vW_bit_le m K (t - 1) u
  have hcy := cyW_lt m K (t - 1) u hm
  have hcl := c0Cell_length m K
  have hRd := c0_read (Q := Q) (m := m) (K := K) (H0 := H0) (i := i)
  have hLn := c0_len (Q := Q) (m := m) (K := K) (H0 := H0) (i := i)
  have hgb : ((List.range i).flatMap (c0Cell m K)).getD (2 * (i - K) + 0) 0 = (c0Cell m K (i - K)).getD 0 0 :=
    flatMap_two_getD _ hcl i (i - K) (by omega) 0 (by omega)
  have hgc : ((List.range i).flatMap (c0Cell m K)).getD (2 * (i - 1) + 1) 0 = (c0Cell m K (i - 1)).getD 1 0 :=
    flatMap_two_getD _ hcl i (i - 1) (by omega) 1 (by omega)
  have hfl : ((List.range i).flatMap (c0Cell m K)).length = 2 * i := flatMap_two_length _ hcl i
  have hcp : ∃ c : ℕ, (c0Cell m K (i - 1)).getD 1 0 = (c : ℤ) := ⟨_, c0_cy m K (i - 1)⟩
  obtain ⟨cp, hcp⟩ := hcp
  have hcin' : (if u = 0 then 0 else cp) = cyW m K (t - 1) u := by
    have h := hcin; rw [hcp] at h
    have h' : (((if u = 0 then 0 else 1) * cp : ℕ) : ℤ) = ((cyW m K (t - 1) u : ℕ) : ℤ) := by push_cast; exact h
    have h'' := Nat.cast_injective h'
    rw [← h'']; split_ifs <;> simp
  have hQh : HeapOnly (c0Q Q m K H0 i) := heapOnly_and hQ.heapOnly (heapOnly_eq _)
  have hKL : K ≤ (L + 1) * K := Nat.le_mul_of_pos_left _ (by omega)
  have hv26 : ((((m * (vW m K (t - 1) / 2 ^ u % 2) + cyW m K (t - 1) u) % 2 : ℕ) : ℤ)) =
      ((vW m K t / 2 ^ u % 2 : ℕ) : ℤ) := by rw [hcc.1]
  have hv27 : ((((m * (vW m K (t - 1) / 2 ^ u % 2) + cyW m K (t - 1) u) / 2 : ℕ) : ℤ)) =
      ((cyW m K (t - 1) (u + 1) : ℕ) : ℤ) := by rw [hcc.2]
  have hmb : m * (vW m K (t - 1) / 2 ^ u % 2) ≤ m := by
    have := Nat.mul_le_mul_left m hbit; omega
  have hsplit : ∀ (x y : Atom) (Lf : List ℤ), x.WS Lf.length → y.WS Lf.length →
      PT (.seq (.push x) (.push y)) Lf (c0Q Q m K H0 i) [] (2 + 2) (max x.lmax y.lmax) ∧
      HE (.seq (.push x) (.push y)) Lf (c0Q Q m K H0 i) [x.ev Lf, y.ev Lf] := fun x y Lf hx hy =>
    pt_pushPush x y hx hy
  unfold c0Step
  refine he_bind .monus (.var 10) (.var 2) (x := ((i - K : ℕ) : ℤ))
    (by show Op.app .monus (i : ℤ) (K : ℤ) = _; exact op_monus_nat i K) ?_
  refine he_bind .mod (.var 10) (.var 2) (x := (u : ℤ)) (by simp [c0L, Atom.ev, Op.app]; exact_mod_cast hu) ?_
  refine he_bind .mul (.lit 2) (.var 12) (x := ((2 * (i - K) : ℕ) : ℤ)) (by simp [c0L, Atom.ev, Op.app]) ?_
  refine he_bind .add (.var 9) (.var 14) (x := ((H0.length + 2 * (i - K) : ℕ) : ℤ)) (by simp [c0L, Atom.ev, Op.app]) ?_
  refine he_bind .add (.var 15) (.lit 1) (x := ((H0.length + 2 * (i - K) + 1 : ℕ) : ℤ))
    (by simp [c0L, Atom.ev, Op.app]) ?_
  refine he_hgetH (.var 16) (a := H0.length + 1) (j := 2 * (i - K) + 0) hRd (by simp [c0L, Atom.ev]; omega)
    (by omega) ?_
  rw [hgb, hb]
  refine he_bind .mul (.lit 2) (.var 10) (x := ((2 * i : ℕ) : ℤ)) (by simp [c0L, Atom.ev, Op.app]) ?_
  refine he_bind .add (.var 9) (.var 18) (x := ((H0.length + 2 * i : ℕ) : ℤ)) (by simp [c0L, Atom.ev, Op.app]) ?_
  refine he_hgetH (.var 19) (a := H0.length + 1) (j := 2 * (i - 1) + 1) hRd (by simp [c0L, Atom.ev]; omega)
    (by omega) ?_
  rw [hgc, hcp]
  refine he_bind .eq (.var 13) (.lit 0) (x := ((if u = 0 then 1 else 0 : ℕ) : ℤ))
    (by show Op.app .eq (u : ℤ) ((0 : ℕ) : ℤ) = _; exact op_eq_nat u 0) ?_
  refine he_bind .sub (.lit 1) (.var 21) (x := ((if u = 0 then 0 else 1 : ℕ) : ℤ))
    (by show Op.app .sub (1 : ℤ) (((if u = 0 then 1 else 0 : ℕ)) : ℤ) = _
        rw [op_sub1 _ (by split_ifs <;> omega)]; split_ifs <;> rfl) ?_
  refine he_bind .mul (.var 22) (.var 20) (x := ((cyW m K (t - 1) u : ℕ) : ℤ))
    (by simp [c0L, Atom.ev, Op.app]; exact_mod_cast hcin') ?_
  refine he_bind .mul (.var 0) (.var 17) (x := ((m * (vW m K (t - 1) / 2 ^ u % 2) : ℕ) : ℤ))
    (by simp [c0L, Atom.ev, Op.app]) ?_
  refine he_bind .add (.var 24) (.var 23) (x := ((m * (vW m K (t - 1) / 2 ^ u % 2) + cyW m K (t - 1) u : ℕ) : ℤ))
    (by simp [c0L, Atom.ev, Op.app]) ?_
  refine he_bind .mod (.var 25) (.lit 2) (x := ((vW m K t / 2 ^ u % 2 : ℕ) : ℤ))
    (by rw [← hv26]; simp [c0L, Atom.ev, Op.app]) ?_
  refine he_bind .div (.var 25) (.lit 2) (x := ((cyW m K (t - 1) (u + 1) : ℕ) : ℤ))
    (by rw [← hv27]; simp [c0L, Atom.ev, Op.app]) ?_
  refine he_eq (hsplit (.var 26) (.var 27) _ (by simp [c0L, Atom.WS]) (by simp [c0L, Atom.WS])).2 ?_
  rw [hcell]; simp [c0L, Atom.ev]

theorem c0Init_pt {Q : Mem → Prop} (m P K W L aT U : ℕ) (H0 : List ℤ) (i : ℕ) (hiK : i < K) :
    PT c0Init (c0L m P K W L aT U H0.length i) (c0Q Q m K H0 i) [] (1 + (2 + 2)) (n0 m K L).size ∧
    HE c0Init (c0L m P K W L aT U H0.length i) (c0Q Q m K H0 i) (c0Cell m K i) := by
  have hc : c0Cell m K i = [((if i = 0 then 1 else 0 : ℕ) : ℤ), ((0 : ℕ) : ℤ)] := by
    simp only [c0Cell, Nat.div_eq_of_lt hiK, Nat.mod_eq_of_lt hiK, ite_true]
    rw [vW_zero_bit hiK]
  have h1 : (1 : ℕ).size ≤ (n0 m K L).size := Nat.size_le_size (by unfold n0; omega)
  unfold c0Init
  constructor
  · refine pt_bindN .eq (.var 10) (.lit 0) (by simp [c0L, Atom.WS]) (by simp [Atom.WS]) (x := if i = 0 then 1 else 0)
      (N := 1) (by show Op.app .eq (i : ℤ) ((0 : ℕ) : ℤ) = _; exact op_eq_nat i 0) h1 (by split_ifs <;> omega) ?_
    exact pt_mono (pt_pushPush (.var 12) (.lit 0) (by simp [c0L, Atom.WS]) (by simp [Atom.WS])).1 le_rfl
      (by simp [Atom.lmax])
  · refine he_bind .eq (.var 10) (.lit 0) (x := ((if i = 0 then 1 else 0 : ℕ) : ℤ))
      (by show Op.app .eq (i : ℤ) ((0 : ℕ) : ℤ) = _; exact op_eq_nat i 0) ?_
    refine he_eq (pt_pushPush (.var 12) (.lit 0) (by simp [c0L, Atom.WS]) (by simp [Atom.WS])).2 ?_
    rw [hc]; simp [c0L, Atom.ev]

theorem c0Body_pt {Q : Mem → Prop} (hQ : HMono Q) (m P K W L aT U : ℕ) (hm : 0 < m) (H0 : List ℤ) (i : ℕ)
    (hi : i < (L + 1) * K) :
    PT c0Body ([(m : ℤ), (P : ℤ), (K : ℤ), (W : ℤ), (L : ℤ), (aT : ℤ), (U : ℤ)] ++ [((L + 1 : ℕ) : ℤ)] ++
      [(((L + 1) * K : ℕ) : ℤ)] ++ [(H0.length : ℤ)] ++ [(i : ℤ)])
      (fun mm => Q mm ∧ mm.heap = H0 ++ [0] ++ (List.range i).flatMap (c0Cell m K)) [] 24 (n0 m K L).size ∧
    HE c0Body ([(m : ℤ), (P : ℤ), (K : ℤ), (W : ℤ), (L : ℤ), (aT : ℤ), (U : ℤ)] ++ [((L + 1 : ℕ) : ℤ)] ++
      [(((L + 1) * K : ℕ) : ℤ)] ++ [(H0.length : ℤ)] ++ [(i : ℤ)])
      (fun mm => Q mm ∧ mm.heap = H0 ++ [0] ++ (List.range i).flatMap (c0Cell m K)) (c0Cell m K i) := by
  have h1 : (1 : ℕ).size ≤ (n0 m K L).size := Nat.size_le_size (by unfold n0; omega)
  have e : [(m : ℤ), (P : ℤ), (K : ℤ), (W : ℤ), (L : ℤ), (aT : ℤ), (U : ℤ)] ++ [((L + 1 : ℕ) : ℤ)] ++
      [(((L + 1) * K : ℕ) : ℤ)] ++ [(H0.length : ℤ)] ++ [(i : ℤ)] ++ [((if i < K then 1 else 0 : ℕ) : ℤ)] =
      c0L m P K W L aT U H0.length i := by simp [c0L]
  unfold c0Body
  constructor
  · refine pt_mono (W := 1 + (1 + 22)) ?_ (by norm_num) le_rfl
    refine pt_bindN .lt (.var 10) (.var 2) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := if i < K then 1 else 0)
      (N := 1) (by show Op.app .lt (i : ℤ) (K : ℤ) = _; exact op_lt_nat i K) h1 (by split_ifs <;> omega) ?_
    rw [e]
    by_cases hiK : i < K
    · exact pt_iteT (.var 11) (by simp [c0L, Atom.WS]) (by simp [c0L, Atom.ev, hiK])
        (pt_mono (c0Init_pt m P K W L aT U H0 i hiK).1 (by norm_num) le_rfl)
        (by simpa [c0L] using (c0Step_pt (Q := Q) hQ 1 0 1 0 1 0 0 (by norm_num) [] 1 (by norm_num) le_rfl).ws)
    · exact pt_iteF (.var 11) (by simp [c0L, Atom.WS]) (by simp [c0L, Atom.ev, hiK])
        (pt_mono (c0Step_pt hQ m P K W L aT U hm H0 i hi (by omega)) (by norm_num) le_rfl)
        (by simpa [c0L] using (c0Init_pt (Q := Q) 1 0 1 0 0 0 0 [] 0 (by norm_num)).1.ws)
  · refine he_bind .lt (.var 10) (.var 2) (x := ((if i < K then 1 else 0 : ℕ) : ℤ))
      (by show Op.app .lt (i : ℤ) (K : ℤ) = _; exact op_lt_nat i K) ?_
    rw [e]
    by_cases hiK : i < K
    · exact he_iteT (.var 11) (by simp [c0L, Atom.ev, hiK]) (c0Init_pt m P K W L aT U H0 i hiK).2
    · exact he_iteF (.var 11) (by simp [c0L, Atom.ev, hiK]) (c0Step_he hQ m P K W L aT U hm H0 i hi (by omega))

theorem c0Out_pt {Q : Mem → Prop} (hQ : HMono Q) (m P K W L aT U h0 : ℕ) :
    PT c0Out ([(m : ℤ), (P : ℤ), (K : ℤ), (W : ℤ), (L : ℤ), (aT : ℤ), (U : ℤ)] ++ [((L + 1 : ℕ) : ℤ)] ++
      [(((L + 1) * K : ℕ) : ℤ)] ++ [(h0 : ℤ)])
      (fun mm => Q mm ∧ HeapAt mm h0 (0 :: (List.range ((L + 1) * K)).flatMap (c0Cell m K)))
      ((List.range (L + 1)).flatMap fun t => (List.range W).flatMap fun u => [((cfb0 m K t u : ℕ) : ℤ)])
      (2 + ∑ _t ∈ Finset.range (L + 1), ((2 + ∑ _u ∈ Finset.range W, ((1 + (1 + (1 + (1 + (1 + (1 + (1 + (2 + 2)))))))) + 2)) + 2)) (n0 m K L).size := by
  have hS : StableM (fun mm => Q mm ∧ HeapAt mm h0 (0 :: (List.range ((L + 1) * K)).flatMap (c0Cell m K))) :=
    (hmono_and hQ (hmono_heapAt _ _)).stableM
  have hcl := c0Cell_length m K
  have h1 : (1 : ℕ).size ≤ (n0 m K L).size := Nat.size_le_size (by unfold n0; omega)
  unfold c0Out
  refine pt_loop (.var 7) (by simp [Atom.WS]) rfl (C := L + 1) (by simp [Atom.ev]) hS
    (by simp [LProg.WS, Atom.WS]) _ _ _ (fun t ht => ?_)
  refine pt_loop (.var 3) (by simp [Atom.WS]) rfl (C := W) (by simp [Atom.ev]) hS
    (by simp [LProg.WS, Atom.WS]) _ _ _ (fun u hu => ?_)
  have hRd : ∀ mm, (Q mm ∧ HeapAt mm h0 (0 :: (List.range ((L + 1) * K)).flatMap (c0Cell m K))) →
      HeapAt mm (h0 + 1) ((List.range ((L + 1) * K)).flatMap (c0Cell m K)) := fun mm hm => by
    exact heapAt_drop (l₁ := [0]) (l₂ := (List.range ((L + 1) * K)).flatMap (c0Cell m K)) hm.2
  have hfl := flatMap_two_length _ hcl ((L + 1) * K)
  refine pt_mono (W := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (2 + 2)))))))) ?_ (by norm_num) le_rfl
  refine pt_bindN .lt (.var 11) (.var 2) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := if u < K then 1 else 0)
    (N := 1) (by show Op.app .lt (u : ℤ) (K : ℤ) = _; exact op_lt_nat u K) h1 (by split_ifs <;> omega) ?_
  by_cases huK : u < K
  · have hidx : t * K + u < (L + 1) * K := by
      have : t * K + K ≤ (L + 1) * K := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ ht
      omega
    have hdm := divmod_add (m := K) (t := t) huK
    have hval : ((List.range ((L + 1) * K)).flatMap (c0Cell m K)).getD (2 * (t * K + u) + 0) 0 =
        ((cfb0 m K t u : ℕ) : ℤ) := by
      rw [flatMap_two_getD _ hcl _ _ hidx 0 (by norm_num), c0_bit, hdm.1, hdm.2, cfb0, ite_eq_left huK]
    apply pt_iteT (.var 12)
    · simp [Atom.WS]
    · simp [Atom.ev, huK]
    swap
    · simp [LProg.WS, Atom.WS]
    refine pt_bindN .mul (.var 10) (.var 2) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := t * K) (N := n0 m K L)
      (by simp [Atom.ev, Op.app]) le_rfl (by unfold n0; omega) ?_
    refine pt_bindN .add (.var 13) (.var 11) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := t * K + u)
      (N := n0 m K L) (by simp [Atom.ev, Op.app]) le_rfl (by unfold n0; omega) ?_
    refine pt_bindH .mul (.lit 2) (.var 14) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := 2 * (t * K + u))
      (by simp [Atom.ev, Op.app]) (fun mm hm => by have := (hRd mm hm).1; omega) ?_
    refine pt_bindH .add (.var 9) (.var 15) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := h0 + 2 * (t * K + u))
      (by simp [Atom.ev, Op.app]) (fun mm hm => by have := (hRd mm hm).1; omega) ?_
    refine pt_bindH .add (.var 16) (.lit 1) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := h0 + 2 * (t * K + u) + 1)
      (by simp [Atom.ev, Op.app]) (fun mm hm => by have := (hRd mm hm).1; omega) ?_
    refine pt_hgetH (.var 17) (by simp [Atom.WS]) (a := h0 + 1) (j := 2 * (t * K + u) + 0) hRd
      (by simp [Atom.ev]; omega) (by omega) ?_
    rw [hval]
    exact pt_mono (pt_eq (pt_out (.var 18) (by simp [Atom.WS])) (by simp [Atom.ev])) le_rfl
      (by simp [Atom.lmax])
  · apply pt_iteF (.var 12)
    · simp [Atom.WS]
    · simp [Atom.ev, huK]
    · exact pt_mono (pt_eq (pt_out (.lit 0) (by simp [Atom.WS])) (by simp [Atom.ev, cfb0, huK])) (by norm_num)
        (by simp [Atom.lmax])
    · simp [LProg.WS, Atom.WS]

/-- The work of `cf0P`. -/
def wCF0 (K W L : ℕ) : ℕ := 30 * (L + 1) * (K + W + 1) + 20

theorem cf0_pt {Q : Mem → Prop} (hQ : HMono Q) (m P K W L aT U : ℕ) (hm : 0 < m) :
    PT cf0P [(m : ℤ), (P : ℤ), (K : ℤ), (W : ℤ), (L : ℤ), (aT : ℤ), (U : ℤ)] Q
      ((List.range (L + 1)).flatMap fun t => (List.range W).flatMap fun u => [((cfb0 m K t u : ℕ) : ℤ)])
      (wCF0 K W L) (n0 m K L).size := by
  have hN : (n0 m K L).size ≤ (n0 m K L).size := le_rfl
  unfold cf0P
  refine pt_mono (W := 1 + (1 + (1 + (2 + ((2 + ∑ i ∈ Finset.range ((L + 1) * K), (24 + 2)) +
    (2 + ∑ t ∈ Finset.range (L + 1), ((2 + ∑ u ∈ Finset.range W, ((1 + (1 + (1 + (1 + (1 + (1 + (1 + (2 + 2)))))))) + 2)) + 2)))))))
    (B := max (Atom.lit 0).lmax (max (n0 m K L).size (n0 m K L).size)) ?_ ?_ (by simp [Atom.lmax])
  refine pt_bindN .add (.var 4) (.lit 1) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := L + 1) (N := n0 m K L)
    (by simp [Atom.ev, Op.app]) (le_max_of_le_right (le_max_left _ _)) (by unfold n0; omega) ?_
  refine pt_bindN .mul (.var 7) (.var 2) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := (L + 1) * K) (N := n0 m K L)
    (by simp [Atom.ev, Op.app]) (le_max_of_le_right (le_max_left _ _)) (by unfold n0; omega) ?_
  have h := pt_tab (L := [(m : ℤ), (P : ℤ), (K : ℤ), (W : ℤ), (L : ℤ), (aT : ℤ), (U : ℤ)] ++ [((L + 1 : ℕ) : ℤ)] ++
      [(((L + 1) * K : ℕ) : ℤ)]) hQ (.lit 0) (by simp [Atom.WS]) (.var 8) (by simp [Atom.WS]) rfl
    (C := (L + 1) * K) (fun h0 => by show (((L + 1) * K : ℕ) : ℤ).toNat = _; exact Int.toNat_natCast _) (body := c0Body) (out := c0Out)
    (by simp [c0Body, c0Init, c0Step, LProg.WS, Atom.WS]) 0 (fun _ => rfl) (c0Cell m K) (fun _ => []) (fun _ => 24)
    (n0 m K L).size (fun H0 i hi => (c0Body_pt hQ m P K W L aT U hm H0 i hi).1)
    (fun H0 i hi => (c0Body_pt hQ m P K W L aT U hm H0 i hi).2) (fun h0 => c0Out_pt hQ m P K W L aT U h0)
  · exact pt_eq h (by simp)
  · simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, wCF0]
    nlinarith [Nat.zero_le (L * K), Nat.zero_le (L * W)]

end PhT

end FrontTwin

end RandomSubcubic

end LinearQuerySynthesis

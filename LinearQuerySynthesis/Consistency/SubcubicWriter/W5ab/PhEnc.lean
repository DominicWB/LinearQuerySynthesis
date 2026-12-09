import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ab.PhTab

set_option autoImplicit false

/-!
`encP` (parameters `[nZ, s, K, b]`) writes `encPh nZ s K b`, the encoding `TwinLX.encLEs` of the phase
program with its constants zeroed (`encLEs_zero`), which `wcircLets_twin` compiles.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace FrontTwin

namespace PhT

open IBC IBC.LP IBC.LP.TW5 Refined.PhaseC

/-- Literal atoms. -/
def lits (l : List ℤ) : List Atom := l.map Atom.lit

theorem lits_ev (L l : List ℤ) : (lits l).map (Atom.ev L) = l := by
  induction l with
  | nil => rfl
  | cons x l ih => exact congrArg (x :: ·) ih

theorem lits_ws (d : ℕ) (l : List ℤ) : ∀ a ∈ lits l, a.WS d := by
  intro a ha; simp [lits] at ha; obtain ⟨x, -, rfl⟩ := ha; trivial

theorem argsLmax_le (as : List Atom) (B : ℕ) (h : ∀ a ∈ as, a.lmax ≤ B) : argsLmax as ≤ B := by
  induction as with
  | nil => simp [argsLmax]
  | cons x l ih =>
    simp only [argsLmax, List.map_cons, List.foldr_cons] at ih ⊢
    exact max_le (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

theorem argsLmax_lits (l : List ℤ) (B : ℕ) (h : ∀ x ∈ l, x.natAbs ≤ B) : argsLmax (lits l) ≤ B :=
  argsLmax_le _ B (fun a ha => by simp [lits] at ha; obtain ⟨x, hx, rfl⟩ := ha; exact h x hx)

/-- The largest literal of the encoding templates. -/
def litB : ℕ := 9

/-! ## The exponent entries -/

/-- `encS nZ` at depth `d` (`nZ` at level `0`). -/
def sP (d : ℕ) : LProg :=
  .seq (outs [al 1, al 0, al 0, al 0])
    (.loop (.var 0) (outs [al 1, al 0, al 0, al 0, al 4, al (-1), av d, al 0, al 2, al (-3), al (-1), al 0]))

section E

variable {Q : Mem → Prop}

theorem sP_pt (hS : StableM Q) (L : List ℤ) (nZ : ℕ) (hL : L.getD 0 0 = nZ) (h0 : 0 < L.length) :
    PT (sP L.length) L Q (encS nZ) (2 * 4 + (2 + nZ * (2 * 12 + 2))) litB := by
  unfold sP
  refine pt_mono (W := 2 * 4 + (2 + nZ * (2 * 12 + 2))) (B := max litB litB) ?_ le_rfl (by simp)
  refine pt_seq hS (pt_mono (pt_eq (pt_outs _ (by simp [Atom.WS])) (by simp [Atom.ev])) le_rfl
    (by simp [argsLmax, Atom.lmax, litB])) ?_
  have := pt_loop (L := L) (Q := Q) (.var 0) (by simp [Atom.WS]; omega) rfl (C := nZ) (by simp only [Atom.ev]; rw [hL]; simp) hS
    (body := outs [al 1, al 0, al 0, al 0, al 4, al (-1), av L.length, al 0, al 2, al (-3), al (-1), al 0])
    (outs_ws _ (by simp [Atom.WS])) encT (fun _ => 2 * 12) litB (fun i _ => ?_)
  · exact pt_mono this (by simp) le_rfl
  · exact pt_mono (pt_eq (pt_outs _ (by simp [Atom.WS])) (by simp [Atom.ev, encT])) (by simp)
      (by simp [argsLmax, Atom.lmax, litB])

theorem pt_bindI {L : List ℤ} (o : Op) (a b : Atom) (ha : a.WS L.length) (hb : b.WS L.length) {body : LProg}
    {x : ℤ} {N : ℕ} {ob : List ℤ} {Wb Bb : ℕ} (hx : o.app (a.ev L) (b.ev L) = x) (hN : N.size ≤ Bb)
    (hxN : x.natAbs ≤ N) (hT : PT body (L ++ [x]) Q ob Wb Bb) : PT (.bind o a b body) L Q ob (1 + Wb) Bb :=
  pt_bind o a b ha hb hx hT (fun Z m hB _ _ _ _ => lt_of_le_of_lt hxN
    (lt_of_lt_of_le (Nat.lt_size_self N) (Nat.pow_le_pow_right (by norm_num) (hN.trans hB))))

/-- The bound on the numbers of the encoding. -/
def nEnc (nZ s K b : ℕ) : ℕ := 4 * nZ + 4 * (s + 1) * (K + 2) + 2 * b + 520

theorem litB_le (nZ s K b : ℕ) : litB ≤ (nEnc nZ s K b).size := by
  have : 9 < (nEnc nZ s K b).size := Nat.lt_size.2 (by unfold nEnc; norm_num)
  unfold litB; omega

/-- One exponent entry at depth `d` (`[nZ, s, K, b, …]`). -/
def e1P (d : ℕ) : LProg :=
  .seq (sP d) (.seq (outs [al 1, al 0, al 0, al 0]) (.seq (sP d)
    (.bind .mul (.lit 3) (.var 0) (.bind .add (.var d) (.lit 3) (.bind .add (.var d) (.lit 5)
      (.bind .sub (.lit 0) (.var (d + 1)) (.bind .sub (.lit 0) (.var (d + 2))
        (outs [al 5, al (-1), av 2, al 0, al 4, av (d + 3), al (-1), al 0, al 3, av (d + 4), al (-1), al 0,
          al 6, al (-1), al 0, al 0]))))))))

theorem e1P_pt (hS : StableM Q) (nZ s K b j : ℕ) :
    PT (e1P 5) ([(nZ : ℤ), (s : ℤ), (K : ℤ), (b : ℤ)] ++ [(j : ℤ)]) Q (encE1 nZ K)
      (2 * 4 + (2 + nZ * (2 * 12 + 2)) + (2 * 4 + (2 * 4 + (2 + nZ * (2 * 12 + 2)) +
        (1 + (1 + (1 + (1 + (1 + 2 * 16))))))))
      (max litB (max litB (max litB (nEnc nZ s K b).size))) := by
  set NE := nEnc nZ s K b
  have hN : NE.size ≤ NE.size := le_rfl
  have hlit : litB ≤ NE.size := litB_le nZ s K b
  have hL : ([(nZ : ℤ), (s : ℤ), (K : ℤ), (b : ℤ)] ++ [(j : ℤ)]).getD 0 0 = nZ := rfl
  have hs := sP_pt hS ([(nZ : ℤ), (s : ℤ), (K : ℤ), (b : ℤ)] ++ [(j : ℤ)]) nZ hL (by simp)
  have htail : PT (.bind .mul (.lit 3) (.var 0) (.bind .add (.var 5) (.lit 3) (.bind .add (.var 5) (.lit 5)
      (.bind .sub (.lit 0) (.var (5 + 1)) (.bind .sub (.lit 0) (.var (5 + 2))
        (outs [al 5, al (-1), av 2, al 0, al 4, av (5 + 3), al (-1), al 0, al 3, av (5 + 4), al (-1), al 0,
          al 6, al (-1), al 0, al 0]))))))
      ([(nZ : ℤ), (s : ℤ), (K : ℤ), (b : ℤ)] ++ [(j : ℤ)]) Q
      [5, -1, (K : ℤ), 0, 4, -((3 * nZ + 3 : ℕ) : ℤ), -1, 0, 3, -((3 * nZ + 5 : ℕ) : ℤ), -1, 0, 6, -1, 0, 0]
      (1 + (1 + (1 + (1 + (1 + 2 * 16))))) NE.size := by
    refine pt_bindN .mul (.lit 3) (.var 0) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := 3 * nZ) (N := NE)
      (by simp [Atom.ev, Op.app]) hN (by simp only [NE, nEnc]; omega) ?_
    refine pt_bindN .add (.var 5) (.lit 3) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := 3 * nZ + 3) (N := NE)
      (by simp [Atom.ev, Op.app]) hN (by simp only [NE, nEnc]; omega) ?_
    refine pt_bindN .add (.var 5) (.lit 5) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := 3 * nZ + 5) (N := NE)
      (by simp [Atom.ev, Op.app]) hN (by simp only [NE, nEnc]; omega) ?_
    refine pt_bindI .sub (.lit 0) (.var 6) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := -((3 * nZ + 3 : ℕ) : ℤ))
      (N := NE) (by simp [Atom.ev, Op.app]) hN (by simp only [NE, nEnc]; omega) ?_
    refine pt_bindI .sub (.lit 0) (.var 7) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := -((3 * nZ + 5 : ℕ) : ℤ))
      (N := NE) (by simp [Atom.ev, Op.app]) hN (by simp only [NE, nEnc]; omega) ?_
    exact pt_mono (pt_eq (pt_outs _ (by simp [Atom.WS])) (by simp [Atom.ev])) le_rfl
      (by simp [argsLmax, Atom.lmax]; simp only [litB] at hlit; omega)
  have hfour : PT (outs [al 1, al 0, al 0, al 0]) ([(nZ : ℤ), (s : ℤ), (K : ℤ), (b : ℤ)] ++ [(j : ℤ)]) Q
      [1, 0, 0, 0] (2 * 4) litB :=
    pt_mono (pt_eq (pt_outs _ (by simp [Atom.WS])) (by simp [Atom.ev])) le_rfl (by simp [argsLmax, Atom.lmax, litB])
  unfold e1P
  exact pt_eq (pt_seq hS hs (pt_seq hS hfour (pt_seq hS hs htail))) (by simp [encE1])

/-! ## The bit entries -/

def e2P : LProg :=
  .bind .div (.var 5) (.var 2) (.bind .add (.var 0) (.var 6) (.bind .mod (.var 5) (.var 2) (.bind .add (.var 8) (.lit 1)
    (outs [al 5, av 7, av 8, al 0, al 1, al 0, al 0, al 0, al 5, av 7, av 9, al 0, al 4, al (-2), al (-1), al 0,
      al 3, al (-4), al (-1), al 0, al 6, al (-1), al 0, al 0]))))

theorem e2P_pt (nZ s K b p : ℕ) (hp : p < s * K) :
    PT e2P ([(nZ : ℤ), (s : ℤ), (K : ℤ), (b : ℤ)] ++ [((s * K : ℕ) : ℤ)] ++ [(p : ℤ)]) Q
      (encE2 (nZ + p / K) (p % K)) (1 + (1 + (1 + (1 + 2 * 24)))) (nEnc nZ s K b).size := by
  set NE := nEnc nZ s K b
  have hN : NE.size ≤ NE.size := le_rfl
  have hlit : litB ≤ NE.size := litB_le nZ s K b
  have hK : 0 < K := Nat.pos_of_ne_zero (by rintro rfl; simp at hp)
  have hpK : p / K < s := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hp)
  have hmK : p % K < K := Nat.mod_lt _ hK
  have hNE : nZ + s + K + 1 ≤ NE := by
    have : K + 2 ≤ (s + 1) * (K + 2) := Nat.le_mul_of_pos_left _ (by omega)
    simp only [NE, nEnc]; nlinarith
  unfold e2P
  refine pt_bindN .div (.var 5) (.var 2) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := p / K) (N := NE)
    (by simp [Atom.ev, Op.app]) hN (by omega) ?_
  refine pt_bindN .add (.var 0) (.var 6) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := nZ + p / K) (N := NE)
    (by simp [Atom.ev, Op.app]) hN (by omega) ?_
  refine pt_bindN .mod (.var 5) (.var 2) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := p % K) (N := NE)
    (by simp [Atom.ev, Op.app]) hN (by omega) ?_
  refine pt_bindN .add (.var 8) (.lit 1) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := p % K + 1) (N := NE)
    (by simp [Atom.ev, Op.app]) hN (by omega) ?_
  exact pt_mono (pt_eq (pt_outs _ (by simp [Atom.WS])) (by simp [Atom.ev, encE2])) le_rfl
    (by simp [argsLmax, Atom.lmax]; simp only [litB] at hlit; omega)

/-! ## The chain entries -/

/-- A chain step, part `0`, as atoms. -/
def t30 (x0 x1 bv sh : ℕ) : List Atom :=
  [al 4, av x0, av x0, al 0, al 4, av x1, av x1, al 0, al 3, al (-2), al (-1), al 0, al 1, al 0, al 0, al 0,
    al 1, al 0, al 0, al 0, al 4, av bv, al (-1), al 0, al 2, al (-3), al (-1), al 0, al 4, al (-5), al (-1),
    al 0, al 1, al 0, al 0, al 0, al 4, av x0, av x1, al 0, al 4, al (-2), al (-1), al 0, al 1, al 0, al 0,
    al 0, al 4, av bv, al (-1), al 0, al 4, al (-3), al (-1), al 0, al 3, al (-7), al (-1), al 0, al 5,
    al (-1), av sh, al 0, al 6, al (-1), al 0, al 0]

/-- A chain step, part `1`, as atoms. -/
def t31 (x0 x1 bv sh : ℕ) : List Atom :=
  [al 4, av x0, av x0, al 0, al 4, av x1, av x1, al 0, al 3, al (-2), al (-1), al 0, al 1, al 0, al 0, al 0,
    al 4, av bv, al (-1), al 0, al 4, al (-3), al (-1), al 0, al 1, al 0, al 0, al 0, al 4, av x0, av x1,
    al 0, al 4, al (-2), al (-1), al 0, al 1, al 0, al 0, al 0, al 1, al 0, al 0, al 0, al 4, av bv, al (-1),
    al 0, al 2, al (-3), al (-1), al 0, al 4, al (-5), al (-1), al 0, al 2, al (-9), al (-1), al 0, al 5,
    al (-1), av sh, al 0, al 6, al (-1), al 0, al 0]

def e3S : LProg :=
  .bind .monus (.var 10) (.lit 1) (.bind .mul (.var 1) (.var 2) (.bind .add (.var 0) (.var 1)
  (.bind .add (.var 14) (.var 13) (.bind .mul (.var 9) (.var 5) (.bind .mul (.lit 2) (.var 12)
  (.bind .add (.var 16) (.var 17) (.bind .add (.var 15) (.var 18) (.bind .add (.var 19) (.lit 1)
  (.bind .mul (.var 9) (.var 2) (.bind .monus (.var 2) (.lit 1) (.bind .monus (.var 22) (.var 12)
  (.bind .add (.var 21) (.var 23) (.bind .add (.var 14) (.var 24) (.bind .mul (.lit 2) (.var 3)
  (.ite (.var 11) (outs (t31 19 20 25 26)) (outs (t30 19 20 25 26)))))))))))))))))

def e3P : LProg :=
  .bind .mod (.var 7) (.var 5) (.bind .div (.var 7) (.var 5) (.bind .div (.var 8) (.lit 2)
    (.bind .mod (.var 8) (.lit 2) (.ite (.var 10) e3S (outs [al 1, al 0, al 0, al 0, al 6, al (-1), al 0, al 0])))))

/-- The arguments of `e3S`. -/
def e3L (nZ s K b p : ℕ) : List ℤ :=
  [(nZ : ℤ), (s : ℤ), (K : ℤ), (b : ℤ), ((K + 1 : ℕ) : ℤ), ((2 * (K + 1) : ℕ) : ℤ), ((s * (2 * (K + 1)) : ℕ) : ℤ),
    (p : ℤ), ((p % (2 * (K + 1)) : ℕ) : ℤ), ((p / (2 * (K + 1)) : ℕ) : ℤ), ((p % (2 * (K + 1)) / 2 : ℕ) : ℤ),
    ((p % (2 * (K + 1)) % 2 : ℕ) : ℤ)]

set_option maxHeartbeats 800000 in
theorem e3S_pt (nZ s K b p : ℕ) (hp : p < s * (2 * (K + 1))) (hh : p % (2 * (K + 1)) / 2 ≠ 0) :
    PT e3S (e3L nZ s K b p) Q (encE3 nZ s K b p)
      (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 2 * 68))))))))))))))))
      (nEnc nZ s K b).size := by
  have hN : (nEnc nZ s K b).size ≤ (nEnc nZ s K b).size := le_rfl
  have hlit : 9 ≤ (nEnc nZ s K b).size := litB_le nZ s K b
  have hT0 : 0 < 2 * (K + 1) := by omega
  have hqT : p % (2 * (K + 1)) < 2 * (K + 1) := Nat.mod_lt _ hT0
  have hjs : p / (2 * (K + 1)) < s := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hp)
  generalize hq : p % (2 * (K + 1)) = q at hh hqT
  generalize hj : p / (2 * (K + 1)) = j at hjs
  have hhK : q / 2 - 1 < K := by omega
  have hjT : j * (2 * (K + 1)) + 2 * (K + 1) ≤ s * (2 * (K + 1)) := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hjs
  have hjK : j * K ≤ s * K := Nat.mul_le_mul_right _ hjs.le
  have hsT : s * (2 * (K + 1)) = 2 * (s * K) + 2 * s := by ring
  have hjT' : j * (2 * (K + 1)) = 2 * (j * K) + 2 * j := by ring
  have hNE : nEnc nZ s K b = 4 * nZ + 4 * (s * K) + 8 * s + 4 * K + 2 * b + 528 := by simp only [nEnc]; ring
  have hx0 : xI nZ s K j (q / 2 - 1) 0 = nZ + s + s * K + (j * (2 * (K + 1)) + 2 * (q / 2 - 1)) := by simp [xI]
  have hx1 : xI nZ s K j (q / 2 - 1) 1 = nZ + s + s * K + (j * (2 * (K + 1)) + 2 * (q / 2 - 1)) + 1 := by
    simp [xI]; ring
  have hbv : bI nZ s K j (K - 1 - (q / 2 - 1)) = nZ + s + (j * K + (K - 1 - (q / 2 - 1))) := by simp [bI]
  have hx1N : xI nZ s K j (q / 2 - 1) 1 ≤ nEnc nZ s K b := by rw [hx1, hNE]; omega
  have hx0N : xI nZ s K j (q / 2 - 1) 0 ≤ nEnc nZ s K b := by rw [hx0, hNE]; omega
  have hbvN : bI nZ s K j (K - 1 - (q / 2 - 1)) ≤ nEnc nZ s K b := by rw [hbv, hNE]; omega
  have hL : e3L nZ s K b p = [(nZ : ℤ), (s : ℤ), (K : ℤ), (b : ℤ), ((K + 1 : ℕ) : ℤ), ((2 * (K + 1) : ℕ) : ℤ),
      ((s * (2 * (K + 1)) : ℕ) : ℤ), (p : ℤ), (q : ℤ), (j : ℤ), ((q / 2 : ℕ) : ℤ), ((q % 2 : ℕ) : ℤ)] := by
    simp [e3L, hq, hj]
  have hE : encE3 nZ s K b p = if q % 2 = 0 then encE30 (xI nZ s K j (q / 2 - 1) 0) (xI nZ s K j (q / 2 - 1) 1)
      (bI nZ s K j (K - 1 - (q / 2 - 1))) (2 * b) else encE31 (xI nZ s K j (q / 2 - 1) 0)
      (xI nZ s K j (q / 2 - 1) 1) (bI nZ s K j (K - 1 - (q / 2 - 1))) (2 * b) := by
    rw [encE3, hq, hj, ite_eq_right hh]
  rw [hL, hE]
  unfold e3S
  refine pt_bindN .monus (.var 10) (.lit 1) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := q / 2 - 1)
    (N := nEnc nZ s K b) (by simp [Atom.ev, Op.app]; omega) hN (by rw [hNE]; omega) ?_
  refine pt_bindN .mul (.var 1) (.var 2) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := s * K)
    (N := nEnc nZ s K b) (by simp [Atom.ev, Op.app]) hN (by rw [hNE]; omega) ?_
  refine pt_bindN .add (.var 0) (.var 1) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := nZ + s)
    (N := nEnc nZ s K b) (by simp [Atom.ev, Op.app]) hN (by rw [hNE]; omega) ?_
  refine pt_bindN .add (.var 14) (.var 13) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := nZ + s + s * K)
    (N := nEnc nZ s K b) (by simp [Atom.ev, Op.app]) hN (by rw [hNE]; omega) ?_
  refine pt_bindN .mul (.var 9) (.var 5) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := j * (2 * (K + 1)))
    (N := nEnc nZ s K b) (by simp [Atom.ev, Op.app]) hN (by rw [hNE]; omega) ?_
  refine pt_bindN .mul (.lit 2) (.var 12) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := 2 * (q / 2 - 1))
    (N := nEnc nZ s K b) (by simp [Atom.ev, Op.app]) hN (by rw [hNE]; omega) ?_
  refine pt_bindN .add (.var 16) (.var 17) (by simp [Atom.WS]) (by simp [Atom.WS])
    (x := j * (2 * (K + 1)) + 2 * (q / 2 - 1)) (N := nEnc nZ s K b) (by simp [Atom.ev, Op.app]) hN
    (by rw [hNE]; omega) ?_
  refine pt_bindN .add (.var 15) (.var 18) (by simp [Atom.WS]) (by simp [Atom.WS])
    (x := xI nZ s K j (q / 2 - 1) 0) (N := nEnc nZ s K b) (by rw [hx0]; simp [Atom.ev, Op.app]) hN hx0N ?_
  refine pt_bindN .add (.var 19) (.lit 1) (by simp [Atom.WS]) (by simp [Atom.WS])
    (x := xI nZ s K j (q / 2 - 1) 1) (N := nEnc nZ s K b) (by rw [hx0, hx1]; simp [Atom.ev, Op.app]) hN hx1N ?_
  refine pt_bindN .mul (.var 9) (.var 2) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := j * K)
    (N := nEnc nZ s K b) (by simp [Atom.ev, Op.app]) hN (by rw [hNE]; omega) ?_
  refine pt_bindN .monus (.var 2) (.lit 1) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := K - 1)
    (N := nEnc nZ s K b) (by simp [Atom.ev, Op.app]; omega) hN (by rw [hNE]; omega) ?_
  refine pt_bindN .monus (.var 22) (.var 12) (by simp [Atom.WS]) (by simp [Atom.WS])
    (x := K - 1 - (q / 2 - 1)) (N := nEnc nZ s K b) (by simp [Atom.ev, Op.app]; omega) hN (by rw [hNE]; omega) ?_
  refine pt_bindN .add (.var 21) (.var 23) (by simp [Atom.WS]) (by simp [Atom.WS])
    (x := j * K + (K - 1 - (q / 2 - 1))) (N := nEnc nZ s K b) (by simp [Atom.ev, Op.app]) hN
    (by rw [hNE]; omega) ?_
  refine pt_bindN .add (.var 14) (.var 24) (by simp [Atom.WS]) (by simp [Atom.WS])
    (x := bI nZ s K j (K - 1 - (q / 2 - 1))) (N := nEnc nZ s K b) (by rw [hbv]; simp [Atom.ev, Op.app]) hN
    hbvN ?_
  refine pt_bindN .mul (.lit 2) (.var 3) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := 2 * b)
    (N := nEnc nZ s K b) (by simp [Atom.ev, Op.app]) hN (by rw [hNE]; omega) ?_
  have hlm : ∀ x0 x1 bv sh : ℕ, argsLmax (t30 x0 x1 bv sh) ≤ (nEnc nZ s K b).size ∧
      argsLmax (t31 x0 x1 bv sh) ≤ (nEnc nZ s K b).size := by
    intro x0 x1 bv sh
    constructor <;> refine argsLmax_le _ _ (fun a ha => ?_) <;> simp only [t30, t31, List.mem_cons,
      List.not_mem_nil, or_false] at ha <;> rcases ha with ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha |
      ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha |
      ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha |
      ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha <;> subst ha <;> simp [Atom.lmax] <;> omega
  by_cases hr : q % 2 = 0
  · rw [ite_eq_left hr]
    refine pt_iteF (.var 11) (by simp [Atom.WS]) (by simp [Atom.ev, hr]) ?_ (outs_ws _ (by simp [t31, Atom.WS]))
    exact pt_mono (pt_eq (pt_outs _ (by simp [t30, Atom.WS])) (by simp [t30, Atom.ev, encE30]))
      (by simp [t30]) (hlm _ _ _ _).1
  · rw [ite_eq_right hr]
    refine pt_iteT (.var 11) (by simp [Atom.WS]) (by simp [Atom.ev]; omega) ?_ (outs_ws _ (by simp [t30, Atom.WS]))
    exact pt_mono (pt_eq (pt_outs _ (by simp [t31, Atom.WS])) (by simp [t31, Atom.ev, encE31]))
      (by simp [t31]) (hlm _ _ _ _).2

/-- The work of `e3S`. -/
def wE3 : ℕ := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 2 * 68)))))))))))))))

theorem e3P_pt (nZ s K b p : ℕ) (hp : p < s * (2 * (K + 1))) :
    PT e3P ([(nZ : ℤ), (s : ℤ), (K : ℤ), (b : ℤ)] ++ [((K + 1 : ℕ) : ℤ)] ++ [((2 * (K + 1) : ℕ) : ℤ)] ++
      [((s * (2 * (K + 1)) : ℕ) : ℤ)] ++ [(p : ℤ)]) Q (encE3 nZ s K b p)
      (1 + (1 + (1 + (1 + (1 + wE3))))) (nEnc nZ s K b).size := by
  have hN : (nEnc nZ s K b).size ≤ (nEnc nZ s K b).size := le_rfl
  have hlit : 9 ≤ (nEnc nZ s K b).size := litB_le nZ s K b
  have hT0 : 0 < 2 * (K + 1) := by omega
  have hqT : p % (2 * (K + 1)) < 2 * (K + 1) := Nat.mod_lt _ hT0
  have hjs : p / (2 * (K + 1)) < s := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hp)
  have hNE : nEnc nZ s K b = 4 * nZ + 4 * (s * K) + 8 * s + 4 * K + 2 * b + 528 := by simp only [nEnc]; ring
  have hsK : s * (2 * (K + 1)) = 2 * (s * K) + 2 * s := by ring
  unfold e3P
  refine pt_bindN .mod (.var 7) (.var 5) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := p % (2 * (K + 1)))
    (N := nEnc nZ s K b) (by simp [Atom.ev, Op.app]) hN (by rw [hNE]; omega) ?_
  refine pt_bindN .div (.var 7) (.var 5) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := p / (2 * (K + 1)))
    (N := nEnc nZ s K b) (by simp [Atom.ev, Op.app]) hN (by rw [hNE]; omega) ?_
  refine pt_bindN .div (.var 8) (.lit 2) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := p % (2 * (K + 1)) / 2)
    (N := nEnc nZ s K b) (by simp [Atom.ev, Op.app]) hN (by rw [hNE]; omega) ?_
  refine pt_bindN .mod (.var 8) (.lit 2) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := p % (2 * (K + 1)) % 2)
    (N := nEnc nZ s K b) (by simp [Atom.ev, Op.app]) hN (by rw [hNE]; omega) ?_
  by_cases hh : p % (2 * (K + 1)) / 2 = 0
  · refine pt_iteF (.var 10) (by simp [Atom.WS]) (by simp [Atom.ev, hh]) ?_
      (by simpa [e3L] using (e3S_pt (Q := Q) 0 1 1 0 2 (by norm_num) (by norm_num)).ws)
    refine pt_mono (pt_eq (pt_outs _ (by simp [Atom.WS])) ?_) (by simp [wE3]) (by simp [argsLmax, Atom.lmax]; omega)
    rw [encE3, ite_eq_left hh]; simp [Atom.ev, encEc]
  · refine pt_iteT (.var 10) (by simp [Atom.WS])
      (by show ((p % (2 * (K + 1)) / 2 : ℕ) : ℤ) ≠ 0; exact_mod_cast hh) ?_ (outs_ws _ (by simp [Atom.WS]))
    exact e3S_pt nZ s K b p hp hh

/-- **The encoding program** (parameters `[nZ, s, K, b]`). -/
def encP : LProg :=
  .seq (.loop (.var 1) (e1P 5)) (.seq (.bind .mul (.var 1) (.var 2) (.loop (.var 4) e2P))
    (.bind .add (.var 2) (.lit 1) (.bind .mul (.lit 2) (.var 4) (.bind .mul (.var 1) (.var 5) (.loop (.var 6) e3P)))))

/-- The work of `encP`. -/
def wEnc (nZ s K : ℕ) : ℕ := 400 * (s + 1) * (nZ + K + 2)

theorem encP_pt (hS : StableM Q) (nZ s K b : ℕ) :
    PT encP [(nZ : ℤ), (s : ℤ), (K : ℤ), (b : ℤ)] Q (encPh nZ s K b) (wEnc nZ s K) (nEnc nZ s K b).size := by
  have hN : (nEnc nZ s K b).size ≤ (nEnc nZ s K b).size := le_rfl
  have hlit : 9 ≤ (nEnc nZ s K b).size := litB_le nZ s K b
  have hNE : nEnc nZ s K b = 4 * nZ + 4 * (s * K) + 8 * s + 4 * K + 2 * b + 528 := by simp only [nEnc]; ring
  have hsK : s * (2 * (K + 1)) = 2 * (s * K) + 2 * s := by ring
  have h1 := pt_loop (L := [(nZ : ℤ), (s : ℤ), (K : ℤ), (b : ℤ)]) (Q := Q) (.var 1) (by simp [Atom.WS]) rfl (C := s)
    (by simp [Atom.ev]) hS (body := e1P 5) (by simpa using (e1P_pt (Q := Q) hS 0 0 0 0 0).ws)
    (fun _ => encE1 nZ K) (fun _ => 65 + 52 * nZ) (nEnc nZ s K b).size
    (fun j _ => pt_mono (e1P_pt hS nZ s K b j) (by ring_nf; omega) (by simp [litB]; omega))
  have h2 : PT (.bind .mul (.var 1) (.var 2) (.loop (.var 4) e2P)) [(nZ : ℤ), (s : ℤ), (K : ℤ), (b : ℤ)] Q
      ((List.range (s * K)).flatMap fun p => encE2 (nZ + p / K) (p % K))
      (1 + (2 + ∑ i ∈ Finset.range (s * K), (52 + 2))) (nEnc nZ s K b).size := by
    refine pt_bindN .mul (.var 1) (.var 2) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := s * K)
      (N := nEnc nZ s K b) (by simp [Atom.ev, Op.app]) hN (by rw [hNE]; omega) ?_
    exact pt_loop (.var 4) (by simp [Atom.WS]) rfl (C := s * K) (by simp [Atom.ev]) hS
      (by simpa using (e2P_pt (Q := Q) 0 1 1 0 0 (by norm_num)).ws) _ (fun _ => 52) _
      (fun p hp => e2P_pt nZ s K b p hp)
  have h3 : PT (.bind .add (.var 2) (.lit 1) (.bind .mul (.lit 2) (.var 4) (.bind .mul (.var 1) (.var 5)
      (.loop (.var 6) e3P)))) [(nZ : ℤ), (s : ℤ), (K : ℤ), (b : ℤ)] Q
      ((List.range (s * (2 * (K + 1)))).flatMap (encE3 nZ s K b))
      (1 + (1 + (1 + (2 + ∑ i ∈ Finset.range (s * (2 * (K + 1))), (1 + (1 + (1 + (1 + (1 + wE3)))) + 2)))))
      (nEnc nZ s K b).size := by
    refine pt_bindN .add (.var 2) (.lit 1) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := K + 1)
      (N := nEnc nZ s K b) (by simp [Atom.ev, Op.app]) hN (by rw [hNE]; omega) ?_
    refine pt_bindN .mul (.lit 2) (.var 4) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := 2 * (K + 1))
      (N := nEnc nZ s K b) (by simp [Atom.ev, Op.app]) hN (by rw [hNE]; omega) ?_
    refine pt_bindN .mul (.var 1) (.var 5) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := s * (2 * (K + 1)))
      (N := nEnc nZ s K b) (by simp [Atom.ev, Op.app]) hN (by rw [hNE]; omega) ?_
    exact pt_loop (.var 6) (by simp [Atom.WS]) rfl (C := s * (2 * (K + 1)))
      (by show (((s * (2 * (K + 1)) : ℕ) : ℤ)).toNat = _; exact Int.toNat_natCast _) hS
      (by simpa using (e3P_pt (Q := Q) 0 1 0 0 0 (by norm_num)).ws) _ _ _
      (fun p hp => e3P_pt nZ s K b p hp)
  unfold encP
  refine pt_mono (pt_eq (pt_seq hS h1 (pt_seq hS h2 h3)) (by simp [encPh])) ?_ (by simp)
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, wE3, wEnc]
  nlinarith [Nat.zero_le (s * nZ), Nat.zero_le (s * K)]

end E


end PhT

end FrontTwin

end RandomSubcubic

end LinearQuerySynthesis

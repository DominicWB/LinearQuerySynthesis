import LinearQuerySynthesis.Consistency.TerminalRows.W5ap.P2
set_option autoImplicit false

/-!
The three arithmetic phases `p1a` (9 arguments: `termArgs`), `p1b` (16), `p1c` (19), each proved at its
argument list from the phase it calls:

* `mk1` (with `p1a_pt` proved in `TerminalRows/W5ap/P1a.lean`): `b0 = W + W + 2 + (d * d * (e + 4) + d * d * (e + 4))`,
  the tables `2^i` for `2^K₁`, `2^K₂`, `colD = d * 2 * 2 * (2^K₁ * (2^K₂ * 2^K₁) * Q)`, `d + L`,
  `labD = Q * (2^K₂ * 2^K₁)`;
* `p1b_pt`: the working exponents of the three field reads, `FieldRead.bits` (sizes in unary by `sizeP`,
  under `Q = 2^prec`);
* `p1c_pt`: `size (d + L - 1)` and the offset width `(I.k1 + I.k2 + I.Bb + I.cl + 1 + 2) * 40 + 2`
  (`In1.to2`, with `I.cl` defined at `In1.cl`).
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace PreTwin

open IBC IBC.LP IBC.LP.TW5 GuardTwin TermTwin.FR TwinRC

/-- The numbers of phase 1. -/
structure In1 where
  d : ℕ
  L : ℕ
  Q : ℕ
  k1 : ℕ
  k2 : ℕ
  pr : ℕ
  Bb : ℕ
  e : ℕ
  W : ℕ
  b0 : ℕ
  p1 : ℕ
  colD : ℕ
  dL : ℕ
  labD : ℕ

/-- The numbers of phase 1 from the nine arguments. -/
def mk1 (d L Q k1 k2 pr Bb e W : ℕ) : In1 :=
  ⟨d, L, Q, k1, k2, pr, Bb, e, W, W + W + 2 + (d * d * (e + 4) + d * d * (e + 4)), 2 ^ k1,
    d * 2 * 2 * (2 ^ k1 * (2 ^ k2 * 2 ^ k1) * Q), d + L, Q * (2 ^ k2 * 2 ^ k1)⟩

namespace In1

variable (I : In1)

/-- The arguments of `p1b`. -/
def L1b : List ℤ :=
  [(I.d : ℤ), (I.L : ℤ), (I.Q : ℤ), (I.k1 : ℤ), (I.k2 : ℤ), (I.pr : ℤ), (I.Bb : ℤ), (I.e : ℤ), (I.W : ℤ),
    ((I.e + 4 : ℕ) : ℤ), ((I.W + I.W : ℕ) : ℤ), (I.b0 : ℤ), (I.p1 : ℤ), (I.colD : ℤ), (I.dL : ℤ),
    (I.labD : ℤ)]

/-- The arguments of `p1c`. -/
def L1c : List ℤ :=
  I.L1b ++ [(FieldRead.bits I.W I.colD I.dL : ℤ), (FieldRead.bits I.W 1 I.Q : ℤ),
    (FieldRead.bits I.W I.labD I.p1 : ℤ)]

/-- The unary size count of `p1c` for `fexp`. -/
def cl : ℕ := (sizeOut ((I.d + 1) * (I.Q + 1) + (I.d + 1) * (I.Q + 1) - 1) (I.d + I.pr + 3)).length

/-- The numbers of phase 2. -/
def to2 : In2 :=
  ⟨I.d, I.Q, I.e, I.W, I.b0, I.p1, I.colD, I.dL, I.labD, (sizeOut (I.dL - 1) I.dL).length,
    (I.k1 + I.k2 + I.Bb + I.cl + 1 + 2) * 40 + 2⟩

end In1

macro "lenT1" : tactic => `(tactic| simp only [In1.L1b, In1.L1c, List.length_append, List.length_cons,
  List.length_nil])

macro "ev1" : tactic => `(tactic| simp only [Atom.ev, List.cons_append, List.nil_append,
  List.getD_cons_succ, List.getD_cons_zero, Op.app, In1.L1b, In1.L1c, monus_nat, monus_one,
  List.append_assoc, List.singleton_append])

macro "avT1" : tactic => `(tactic| (simp only [argVals, List.map_cons, List.map_nil, Atom.ev,
  List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero, In1.L1b, In1.L1c, In1.to2,
  In2.L2, In2.bJ, In2.bT, In2.bN, List.append_assoc, List.singleton_append, Nat.cast_ofNat] <;> rfl))

theorem pt_hgetK {L : List ℤ} {Q : Mem → Prop} (n : ℕ) (hn : L.length = n) (a : Atom) (ha : a.WS n)
    {body : LProg} {x : ℤ} {ob : List ℤ} {Wb Bb : ℕ}
    (hx : ∀ m, Q m → m.heap.getD (a.ev L).toNat 0 = x)
    (hadr : ∀ m, Q m → (a.ev L).toNat < m.heap.length)
    (hT : PT body (L ++ [x]) Q ob Wb Bb) : PT (.hget a body) L Q ob (2 + Wb) Bb := by
  subst hn; exact pt_hget a ha hx hadr hT

theorem tab_get {m : Mem} {h K i : ℕ} {s : ℕ → ℤ} (H : HeapAt m h ((List.range (K + 1)).map s))
    (hi : i ≤ K) : m.heap.getD (h + i) 0 = s i := by
  rw [H.2 i (by simp; omega)]; simp [List.getD_eq_getElem?_getD, show i < K + 1 by omega]

theorem tab_lt {m : Mem} {h K i : ℕ} {s : ℕ → ℤ} (H : HeapAt m h ((List.range (K + 1)).map s))
    (hi : i ≤ K) : h + i < m.heap.length := by
  have := H.1; simp only [List.length_map, List.length_range] at this; omega

theorem natAbs_le_lt {x V Z BF : ℕ} (hx : x ≤ V) (hV : V < 2 ^ BF) (hZ : BF ≤ Z) :
    ((x : ℕ) : ℤ).natAbs < 2 ^ Z := by
  simp only [Int.natAbs_natCast]
  exact lt_of_le_of_lt hx (lt_of_lt_of_le hV (Nat.pow_le_pow_right (by norm_num) hZ))

/-! ## Phase 1c -/

theorem p1c_pt (TM : LProg) (S : Subs) (I : In1) (BF : ℕ) {o : List ℤ} {Wn : ℕ}
    (h2 : PT (p2 TM S) I.to2.L2 (fun _ => True) o Wn BF) (hdL : I.dL = I.d + I.L)
    (hV : (I.d + 1) * (I.Q + 1) + (I.d + 1) * (I.Q + 1) + (I.d + I.L + I.pr + I.k1 + I.k2 + I.Bb + 6) * 41
      < 2 ^ BF) :
    PT (p1c TM S) I.L1c (fun _ => True) o (Wn + 100 + 16 * I.dL + 16 * (I.d + I.pr + 3)) BF := by
  obtain ⟨y, hy⟩ : ∃ y, y = (I.d + 1) * (I.Q + 1) := ⟨_, rfl⟩
  have hyd : I.d + 1 ≤ y := by rw [hy]; exact Nat.le_mul_of_pos_right _ (by omega)
  have hyQ : I.Q + 1 ≤ y := by rw [hy]; exact Nat.le_mul_of_pos_left _ (by omega)
  have hcl : I.cl ≤ I.d + I.pr + 3 := sizeOut_le _ _
  have hcb : (sizeOut (I.dL - 1) I.dL).length ≤ I.dL := sizeOut_le _ _
  have hvB : ∀ x : ℕ, x ≤ y + y + (I.d + I.L + I.pr + I.k1 + I.k2 + I.Bb + 6) * 41 → ∀ Z, BF ≤ Z →
      ((x : ℕ) : ℤ).natAbs < 2 ^ Z := fun x hx Z hZ => natAbs_le_lt hx (by rw [hy]; exact hV) hZ
  unfold p1c
  apply pt_of_ex
  apply Exists.intro
  refine ⟨?_, ?_⟩
  · exact
    pt_bindK 19 (by lenT1) .monus (.var 14) (.lit 1) (by wsT) (by wsT) (x := ((I.dL - 1 : ℕ) : ℤ))
      (by ev1) (fun Z m hB _ _ _ => hvB _ (by omega) Z hB) (
    pt_countK hmono_true (fun bl => pt_callK 21 (by lenT1) (sizeP_pt (I.dL - 1) I.dL hmono_true)
      [.var 19, .var 14] rfl (by simp [Atom.WS]) (by avT1) (fun _ _ => trivial) (Nat.zero_le _)
      (by simp [argsLmax, Atom.lmax])) (
    pt_bindK 21 (by lenT1) .add (.var 0) (.lit 1) (by wsT) (by wsT) (x := ((I.d + 1 : ℕ) : ℤ))
      (by ev1; push_cast; ring) (fun Z m hB _ _ _ => hvB _ (by omega) Z hB) (
    pt_bindK 22 (by lenT1) .add (.var 2) (.lit 1) (by wsT) (by wsT) (x := ((I.Q + 1 : ℕ) : ℤ))
      (by ev1; push_cast; ring) (fun Z m hB _ _ _ => hvB _ (by omega) Z hB) (
    pt_bindK 23 (by lenT1) .mul (.var 21) (.var 22) (by wsT) (by wsT) (x := ((y : ℕ) : ℤ))
      (by ev1; rw [hy]; push_cast; ring) (fun Z m hB _ _ _ => hvB _ (by omega) Z hB) (
    pt_bindK 24 (by lenT1) .add (.var 23) (.var 23) (by wsT) (by wsT) (x := ((y + y : ℕ) : ℤ))
      (by ev1; push_cast; ring) (fun Z m hB _ _ _ => hvB _ (by omega) Z hB) (
    pt_bindK 25 (by lenT1) .monus (.var 24) (.lit 1) (by wsT) (by wsT) (x := ((y + y - 1 : ℕ) : ℤ))
      (by ev1) (fun Z m hB _ _ _ => hvB _ (by omega) Z hB) (
    pt_bindK 26 (by lenT1) .add (.var 0) (.var 5) (by wsT) (by wsT) (x := ((I.d + I.pr : ℕ) : ℤ))
      (by ev1; push_cast; ring) (fun Z m hB _ _ _ => hvB _ (by omega) Z hB) (
    pt_bindK 27 (by lenT1) .add (.var 26) (.lit 3) (by wsT) (by wsT) (x := ((I.d + I.pr + 3 : ℕ) : ℤ))
      (by ev1; push_cast; ring) (fun Z m hB _ _ _ => hvB _ (by omega) Z hB) (
    pt_countK hmono_true (fun bl => pt_callK 29 (by lenT1) (sizeP_pt (y + y - 1) (I.d + I.pr + 3) hmono_true)
      [.var 25, .var 27] rfl (by simp [Atom.WS]) (by avT1) (fun _ _ => trivial) (Nat.zero_le _)
      (by simp [argsLmax, Atom.lmax])) (
    pt_bindK 29 (by lenT1) .add (.var 3) (.var 4) (by wsT) (by wsT) (x := ((I.k1 + I.k2 : ℕ) : ℤ))
      (by ev1; push_cast; ring) (fun Z m hB _ _ _ => hvB _ (by omega) Z hB) (
    pt_bindK 30 (by lenT1) .add (.var 29) (.var 6) (by wsT) (by wsT) (x := ((I.k1 + I.k2 + I.Bb : ℕ) : ℤ))
      (by ev1; push_cast; ring) (fun Z m hB _ _ _ => hvB _ (by omega) Z hB) (
    pt_bindK 31 (by lenT1) .add (.var 30) (.var 28) (by wsT) (by wsT)
      (x := ((I.k1 + I.k2 + I.Bb + I.cl : ℕ) : ℤ))
      (by ev1; rw [In1.cl, hy]; push_cast; ring) (fun Z m hB _ _ _ => hvB _ (by omega) Z hB) (
    pt_bindK 32 (by lenT1) .add (.var 31) (.lit 1) (by wsT) (by wsT)
      (x := ((I.k1 + I.k2 + I.Bb + I.cl + 1 : ℕ) : ℤ))
      (by ev1; push_cast; ring) (fun Z m hB _ _ _ => hvB _ (by omega) Z hB) (
    pt_bindK 33 (by lenT1) .add (.var 32) (.lit 2) (by wsT) (by wsT)
      (x := ((I.k1 + I.k2 + I.Bb + I.cl + 1 + 2 : ℕ) : ℤ))
      (by ev1; push_cast; ring) (fun Z m hB _ _ _ => hvB _ (by omega) Z hB) (
    pt_bindK 34 (by lenT1) .mul (.var 33) (.lit 40) (by wsT) (by wsT)
      (x := (((I.k1 + I.k2 + I.Bb + I.cl + 1 + 2) * 40 : ℕ) : ℤ))
      (by ev1; push_cast; ring) (fun Z m hB _ _ _ => hvB _ (by omega) Z hB) (
    pt_bindK 35 (by lenT1) .add (.var 34) (.lit 2) (by wsT) (by wsT)
      (x := (((I.k1 + I.k2 + I.Bb + I.cl + 1 + 2) * 40 + 2 : ℕ) : ℤ))
      (by ev1; push_cast; ring) (fun Z m hB _ _ _ => hvB _ (by omega) Z hB) (
    pt_callK 36 (by lenT1) h2
      [.var 0, .var 2, .var 7, .var 8, .var 9, .var 10, .var 11, .var 12, .var 13, .var 14, .var 15, .var 16,
        .var 17, .var 18, .var 20, .var 35] rfl (by simp [Atom.WS])
      (by avT1) (fun _ _ => trivial) le_rfl (by simp [argsLmax, Atom.lmax]))))))))))))))))))
  · linarith only []

/-! ## Phase 1b -/

theorem p1b_pt (TM : LProg) (S : Subs) (I : In1) (BF : ℕ) {o : List ℤ} {Wn : ℕ}
    (h1c : PT (p1c TM S) I.L1c (fun _ => True) o Wn BF) (hQ : I.Q = 2 ^ I.pr) (hp1 : I.p1 = 2 ^ I.k1)
    (hlab : I.labD = I.Q * (2 ^ I.k2 * 2 ^ I.k1))
    (hcol : I.colD < 2 ^ (I.d + I.pr + I.k1 + I.k1 + I.k2 + 2)) (hdL : I.dL = I.d + I.L)
    (hV : I.W + 2 * (I.d + I.L + I.pr + I.k1 + I.k2) + 4 < 2 ^ BF) :
    PT (p1b TM S) I.L1b (fun _ => True) o
      (Wn + 100 + 16 * (I.d + I.pr + I.k1 + I.k1 + I.k2 + 2) + 16 * I.dL) BF := by
  have hsc : (sizeOut I.colD (I.d + I.pr + I.k1 + I.k1 + I.k2 + 2)).length = I.colD.size :=
    sizeOut_length _ _ (Nat.size_le.2 hcol)
  have hsd : (sizeOut I.dL I.dL).length = I.dL.size := sizeOut_length _ _ (Nat.size_le.2 Nat.lt_two_pow_self)
  have hsd' : I.dL.size ≤ I.dL := Nat.size_le.2 Nat.lt_two_pow_self
  have hsc' : I.colD.size ≤ I.d + I.pr + I.k1 + I.k1 + I.k2 + 2 := Nat.size_le.2 hcol
  have hbJ : FieldRead.bits I.W I.colD I.dL = I.W + (I.colD.size + (I.dL.size - I.colD.size) - I.W) := by
    unfold FieldRead.bits; omega
  have hQs : I.Q.size = I.pr + 1 := by rw [hQ, Nat.size_pow]
  have hbT : FieldRead.bits I.W 1 I.Q = I.W + (I.pr + 1 - I.W) := by
    unfold FieldRead.bits; rw [hQs, Nat.size_one]; omega
  have hls : I.labD.size = I.pr + 1 + I.k2 + I.k1 := by
    rw [hlab, hQ, ← pow_add, ← pow_add, Nat.size_pow]; omega
  have hps : I.p1.size = I.k1 + 1 := by rw [hp1, Nat.size_pow]
  have hbN : FieldRead.bits I.W I.labD I.p1 = I.W + (I.pr + 1 + I.k2 + I.k1 - I.W) := by
    unfold FieldRead.bits; rw [hls, hps]; omega
  have hvB : ∀ x : ℕ, x ≤ I.W + 2 * (I.d + I.L + I.pr + I.k1 + I.k2) + 4 → ∀ Z, BF ≤ Z →
      ((x : ℕ) : ℤ).natAbs < 2 ^ Z := fun x hx Z hZ => natAbs_le_lt hx hV hZ
  unfold p1b
  apply pt_of_ex
  apply Exists.intro
  refine ⟨?_, ?_⟩
  · exact
    pt_bindK 16 (by lenT1) .add (.var 0) (.var 5) (by wsT) (by wsT) (x := ((I.d + I.pr : ℕ) : ℤ))
      (by ev1; push_cast; ring) (fun Z m hB _ _ _ => hvB _ (by omega) Z hB) (
    pt_bindK 17 (by lenT1) .add (.var 16) (.var 3) (by wsT) (by wsT) (x := ((I.d + I.pr + I.k1 : ℕ) : ℤ))
      (by ev1; push_cast; ring) (fun Z m hB _ _ _ => hvB _ (by omega) Z hB) (
    pt_bindK 18 (by lenT1) .add (.var 17) (.var 3) (by wsT) (by wsT)
      (x := ((I.d + I.pr + I.k1 + I.k1 : ℕ) : ℤ))
      (by ev1; push_cast; ring) (fun Z m hB _ _ _ => hvB _ (by omega) Z hB) (
    pt_bindK 19 (by lenT1) .add (.var 18) (.var 4) (by wsT) (by wsT)
      (x := ((I.d + I.pr + I.k1 + I.k1 + I.k2 : ℕ) : ℤ))
      (by ev1; push_cast; ring) (fun Z m hB _ _ _ => hvB _ (by omega) Z hB) (
    pt_bindK 20 (by lenT1) .add (.var 19) (.lit 2) (by wsT) (by wsT)
      (x := ((I.d + I.pr + I.k1 + I.k1 + I.k2 + 2 : ℕ) : ℤ))
      (by ev1; push_cast; ring) (fun Z m hB _ _ _ => hvB _ (by omega) Z hB) (
    pt_countK hmono_true (fun bl => pt_callK 22 (by lenT1)
      (sizeP_pt I.colD (I.d + I.pr + I.k1 + I.k1 + I.k2 + 2) hmono_true)
      [.var 13, .var 20] rfl (by simp [Atom.WS]) (by avT1) (fun _ _ => trivial) (Nat.zero_le _)
      (by simp [argsLmax, Atom.lmax])) (
    pt_countK hmono_true (fun bl => pt_callK 23 (by lenT1) (sizeP_pt I.dL I.dL hmono_true)
      [.var 14, .var 14] rfl (by simp [Atom.WS]) (by avT1) (fun _ _ => trivial) (Nat.zero_le _)
      (by simp [argsLmax, Atom.lmax])) (
    pt_bindK 23 (by lenT1) .monus (.var 22) (.var 21) (by wsT) (by wsT)
      (x := ((I.dL.size - I.colD.size : ℕ) : ℤ))
      (by ev1; rw [hsc, hsd]) (fun Z m hB _ _ _ => hvB _ (by omega) Z hB) (
    pt_bindK 24 (by lenT1) .add (.var 21) (.var 23) (by wsT) (by wsT)
      (x := ((I.colD.size + (I.dL.size - I.colD.size) : ℕ) : ℤ))
      (by ev1; rw [hsc]; push_cast; ring) (fun Z m hB _ _ _ => hvB _ (by omega) Z hB) (
    pt_bindK 25 (by lenT1) .monus (.var 24) (.var 8) (by wsT) (by wsT)
      (x := ((I.colD.size + (I.dL.size - I.colD.size) - I.W : ℕ) : ℤ))
      (by ev1) (fun Z m hB _ _ _ => hvB _ (by omega) Z hB) (
    pt_bindK 26 (by lenT1) .add (.var 8) (.var 25) (by wsT) (by wsT)
      (x := ((FieldRead.bits I.W I.colD I.dL : ℕ) : ℤ))
      (by ev1; rw [hbJ]; push_cast; ring) (fun Z m hB _ _ _ => hvB _ (by omega) Z hB) (
    pt_bindK 27 (by lenT1) .add (.var 5) (.lit 1) (by wsT) (by wsT) (x := ((I.pr + 1 : ℕ) : ℤ))
      (by ev1; push_cast; ring) (fun Z m hB _ _ _ => hvB _ (by omega) Z hB) (
    pt_bindK 28 (by lenT1) .monus (.var 27) (.var 8) (by wsT) (by wsT) (x := ((I.pr + 1 - I.W : ℕ) : ℤ))
      (by ev1) (fun Z m hB _ _ _ => hvB _ (by omega) Z hB) (
    pt_bindK 29 (by lenT1) .add (.var 8) (.var 28) (by wsT) (by wsT)
      (x := ((FieldRead.bits I.W 1 I.Q : ℕ) : ℤ))
      (by ev1; rw [hbT]; push_cast; ring) (fun Z m hB _ _ _ => hvB _ (by omega) Z hB) (
    pt_bindK 30 (by lenT1) .add (.var 27) (.var 4) (by wsT) (by wsT) (x := ((I.pr + 1 + I.k2 : ℕ) : ℤ))
      (by ev1; push_cast; ring) (fun Z m hB _ _ _ => hvB _ (by omega) Z hB) (
    pt_bindK 31 (by lenT1) .add (.var 30) (.var 3) (by wsT) (by wsT)
      (x := ((I.pr + 1 + I.k2 + I.k1 : ℕ) : ℤ))
      (by ev1; push_cast; ring) (fun Z m hB _ _ _ => hvB _ (by omega) Z hB) (
    pt_bindK 32 (by lenT1) .monus (.var 31) (.var 8) (by wsT) (by wsT)
      (x := ((I.pr + 1 + I.k2 + I.k1 - I.W : ℕ) : ℤ))
      (by ev1) (fun Z m hB _ _ _ => hvB _ (by omega) Z hB) (
    pt_bindK 33 (by lenT1) .add (.var 8) (.var 32) (by wsT) (by wsT)
      (x := ((FieldRead.bits I.W I.labD I.p1 : ℕ) : ℤ))
      (by ev1; rw [hbN]; push_cast; ring) (fun Z m hB _ _ _ => hvB _ (by omega) Z hB) (
    pt_callK 34 (by lenT1) h1c
      [.var 0, .var 1, .var 2, .var 3, .var 4, .var 5, .var 6, .var 7, .var 8, .var 9, .var 10, .var 11,
        .var 12, .var 13, .var 14, .var 15, .var 26, .var 29, .var 33] rfl (by simp [Atom.WS])
      (by avT1) (fun _ _ => trivial) le_rfl (by simp [argsLmax, Atom.lmax])))))))))))))))))))
  · linarith only []

end PreTwin

end RandomSubcubic

end LinearQuerySynthesis

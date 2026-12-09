import LinearQuerySynthesis.Consistency.Candidates.W5ao.PfElp
set_option autoImplicit false

/-! Supporting definitions and lemmas (`pt_bindA`, `bndE`, `elpW`, `QE`, `envL9`, `gateOut`, ...). -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace RowsTwin

open IBC IBC.LP IBC.LP.TW5 Elem WordNumerics

theorem pt_bindA {L : List ℤ} {Q : Mem → Prop} (o : Op) (a b : Atom) (ha : a.WS L.length)
    (hb : b.WS L.length) {body : LProg} {x : ℤ} {ob : List ℤ} {Wb N : ℕ} (hx : o.app (a.ev L) (b.ev L) = x)
    (hA : ∀ mm, Q mm → x.natAbs < mm.heap.length) (hT : PT body (L ++ [x]) Q ob Wb (N + 64).size) :
    PT (.bind o a b body) L Q ob (1 + Wb) (N + 64).size :=
  pt_bind o a b ha hb hx hT (fun _ mm _ _ hM hq _ => lt_trans (hA mm hq) hM.2.2.2)

/-- The bound of `elpP`. -/
def bndE (d nG E : ℕ) : ℕ := (nG + 1) * (d * (d * 4)) + 24 * (d * d) + 16 * d + 3 * nG + E + 16

/-- The work of `elpP`. -/
def elpW (d nG : ℕ) : ℕ := 10 + nG * (22 + d * (34 + d * 117)) + d * (4 + d * 122)

/-- The heap of `elpP`: the gate word at `aG`, the powers at `aPw`. -/
def QE {m : ℕ} (gates : List (EG (Fin m))) (aG aPw : ℕ) (mm : Mem) : Prop :=
  HeapAt mm aG (encGs gates) ∧ HeapAt mm aPw (encL (pows m))

/-- The environment of the gate loop. -/
def envL9 (d m nG aG aPw E : ℕ) : List ℤ :=
  [(d : ℤ), (m : ℤ), (nG : ℤ), (aG : ℤ), (aPw : ℤ), (E : ℤ)] ++ [((d * 4 : ℕ) : ℤ)] ++
    [((d * (d * 4) : ℕ) : ℤ)] ++ [((aPw + m : ℕ) : ℤ)] ++ [((2 ^ m : ℕ) : ℤ)]

/-- The rows of gate `t`. -/
def gateOut (d m : ℕ) (c : ℕ × ℕ × ℕ) (t : ℕ) : List ℤ :=
  (List.range d).flatMap fun i => (List.range d).flatMap fun j =>
    tmpl (rowN c.1 c.2.1 c.2.2 (2 ^ m) (2 ^ c.2.1) (2 ^ c.2.2) i) (t * (d * (d * 4))) (d * 4) j

theorem pow_le_of_lt {a m : ℕ} (h : a < m) : 2 ^ a ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) h.le

theorem gtB_pt {d m E aG aPw t κ a b : ℕ} {gates : List (EG (Fin m))} {Q : Mem → Prop} (hQ : HMono Q)
    (hQE : ∀ mm, Q mm → QE gates aG aPw mm) (hm : 2 ^ m ≤ d) (ht : t < gates.length)
    (hc : (gcs gates).getD t (0, 0, 0) = (κ, a, b)) :
    PT gtB (envL9 d m gates.length aG aPw E ++ [(t : ℤ)]) Q
      (gateOut d m (κ, a, b) t) (20 + d * (34 + d * 117)) (bndE d gates.length E + 64).size := by
  have hab := gcs_lt gates ht
  rw [hc] at hab
  obtain ⟨ha, hb⟩ := hab
  simp only at ha hb
  have hpa := (pow_le_of_lt ha).trans hm
  have hpb := (pow_le_of_lt hb).trans hm
  have hlenG := encGs_length gates
  have hrd : ∀ mm, Q mm → ∀ u < 3, mm.heap.getD (aG + t * 3 + u) 0 = [(κ : ℤ), (a : ℤ), (b : ℤ)].getD u 0 := by
    intro mm hq u hu
    rw [Nat.add_assoc, (hQE mm hq).1.2 _ (by rw [hlenG]; omega), encGs_getD gates ht hu, hc]
  have hadrG : ∀ mm, Q mm → aG + t * 3 + 2 < mm.heap.length := by
    intro mm hq; have := (hQE mm hq).1.1; rw [hlenG] at this; omega
  have hrdP : ∀ mm, Q mm → ∀ k < m + 1, mm.heap.getD (aPw + k) 0 = ((2 ^ k : ℕ) : ℤ) := by
    intro mm hq k hk
    rw [heapAt_encL (hQE mm hq).2 (by rw [pows_length]; exact hk), pows_getD hk]
  have hadrP : ∀ mm, Q mm → aPw + m < mm.heap.length := by
    intro mm hq; have := heapAt_encL_lt (hQE mm hq).2 (j := m) (by rw [pows_length]; omega); omega
  have hNt : t * 3 ≤ bndE d gates.length E := by unfold bndE; omega
  have hcells : t * (d * (d * 4)) + d * (d * 4) ≤ gates.length * (d * (d * 4)) := by
    have := Nat.mul_le_mul_right (d * (d * 4)) (show t + 1 ≤ gates.length by omega)
    rw [Nat.succ_mul] at this; exact this
  refine pt_mono (W := 1 + (1 + (2 + (1 + (2 + (1 + (2 + (1 + (2 + (1 + (2 + (1 + (2 + d * (34 + d * 117))))))))))))))
    ?_ (by generalize d * (34 + d * 117) = X; omega) le_rfl
  refine pt_bindB .mul (.var 10) (.lit 3) (by simp [Atom.WS, envL9]) trivial (x := ((t * 3 : ℕ) : ℤ))
    (N := bndE d gates.length E) (by simp [Atom.ev, Op.app, envL9]) (by simp only [Int.natAbs_natCast]; omega) ?_
  refine pt_bindA .add (.var 3) (.var 11) (by simp [Atom.WS, envL9]) (by simp [Atom.WS, envL9])
    (x := ((aG + t * 3 : ℕ) : ℤ)) (by simp [Atom.ev, Op.app, envL9])
    (fun mm hq => by simp only [Int.natAbs_natCast]; have := hadrG mm hq; omega) ?_
  refine pt_hget (.var 12) (by simp [Atom.WS, envL9]) (x := (κ : ℤ))
    (fun mm hq => by
      simp only [Atom.ev, envL9, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero,
        Int.toNat_natCast]
      simpa using hrd mm hq 0 (by norm_num))
    (fun mm hq => by simp [Atom.ev, envL9]; have := hadrG mm hq; omega) ?_
  refine pt_bindA .add (.var 12) (.lit 1) (by simp [Atom.WS, envL9]) trivial
    (x := ((aG + t * 3 + 1 : ℕ) : ℤ)) (by simp [Atom.ev, Op.app, envL9])
    (fun mm hq => by simp only [Int.natAbs_natCast]; have := hadrG mm hq; omega) ?_
  refine pt_hget (.var 14) (by simp [Atom.WS, envL9]) (x := (a : ℤ))
    (fun mm hq => by
      simp only [Atom.ev, envL9, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero,
        Int.toNat_natCast]
      simpa using hrd mm hq 1 (by norm_num))
    (fun mm hq => by simp [Atom.ev, envL9]; have := hadrG mm hq; omega) ?_
  refine pt_bindA .add (.var 12) (.lit 2) (by simp [Atom.WS, envL9]) trivial
    (x := ((aG + t * 3 + 2 : ℕ) : ℤ)) (by simp [Atom.ev, Op.app, envL9])
    (fun mm hq => by simp only [Int.natAbs_natCast]; exact hadrG mm hq) ?_
  refine pt_hget (.var 16) (by simp [Atom.WS, envL9]) (x := (b : ℤ))
    (fun mm hq => by
      simp only [Atom.ev, envL9, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero,
        Int.toNat_natCast]
      simpa using hrd mm hq 2 (by norm_num))
    (fun mm hq => by simp [Atom.ev, envL9]; exact hadrG mm hq) ?_
  refine pt_bindA .add (.var 4) (.var 15) (by simp [Atom.WS, envL9]) (by simp [Atom.WS, envL9])
    (x := ((aPw + a : ℕ) : ℤ)) (by simp [Atom.ev, Op.app, envL9])
    (fun mm hq => by simp only [Int.natAbs_natCast]; have := hadrP mm hq; omega) ?_
  refine pt_hget (.var 18) (by simp [Atom.WS, envL9]) (x := ((2 ^ a : ℕ) : ℤ))
    (fun mm hq => by
      simp only [Atom.ev, envL9, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero,
        Int.toNat_natCast]
      exact hrdP mm hq a (by omega))
    (fun mm hq => by simp [Atom.ev, envL9]; have := hadrP mm hq; omega) ?_
  refine pt_bindA .add (.var 4) (.var 17) (by simp [Atom.WS, envL9]) (by simp [Atom.WS, envL9])
    (x := ((aPw + b : ℕ) : ℤ)) (by simp [Atom.ev, Op.app, envL9])
    (fun mm hq => by simp only [Int.natAbs_natCast]; have := hadrP mm hq; omega) ?_
  refine pt_hget (.var 20) (by simp [Atom.WS, envL9]) (x := ((2 ^ b : ℕ) : ℤ))
    (fun mm hq => by
      simp only [Atom.ev, envL9, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero,
        Int.toNat_natCast]
      exact hrdP mm hq b (by omega))
    (fun mm hq => by simp [Atom.ev, envL9]; have := hadrP mm hq; omega) ?_
  refine pt_bindB .mul (.var 10) (.var 7) (by simp [Atom.WS, envL9]) (by simp [Atom.WS, envL9])
    (x := ((t * (d * (d * 4)) : ℕ) : ℤ)) (N := bndE d gates.length E) (by simp [Atom.ev, Op.app, envL9])
    (by simp only [Int.natAbs_natCast]; unfold bndE; nlinarith) ?_
  have hR : bndR (d * 4) (t * (d * (d * 4))) d (2 ^ m) d (2 ^ a) (2 ^ b) ≤ bndE d gates.length E := by
    unfold bndR bndE
    have h1 : d * 4 * (2 * (d + 2 ^ a + 2 ^ b)) ≤ 24 * (d * d) := by nlinarith
    nlinarith
  refine pt_callB (gateP_pt (κ := κ) (a := a) (b := b) hQ hR)
    [.var 6, .var 22, .var 0, .var 9, .var 13, .var 15, .var 17, .var 19, .var 21] rfl rfl (by simp [envL9])
    (by simp [Atom.WS]) ?_ (fun _ h => h) (by simp [argsLmax, Atom.lmax])
  simp [argVals, Atom.ev, envL9, envG]

end RowsTwin

end RandomSubcubic

end LinearQuerySynthesis

import LinearQuerySynthesis.Consistency.RowLayout.W5ag.Lib
import LinearQuerySynthesis.Consistency.RowLayout.W5bh.RowFacts
set_option autoImplicit false

/-!
# The row part glue on a generic argument list

`gatesP` writes `rs ++ link (b + |rs|) pins gs` and `pinsP` writes
`ps.map (port (b + |rs|) (|pins| + |gs|) ∘ port fe n1)`, for any 27-parameter twins of `rs`
(2a), `pins` (2b), `gs` (2c), the 28-parameter twin of `ps` (2d), the twin of `[fe, n1]` (2e), and any
twins of the forms of `link_twin` and `portMap_twinC` / `portMap_twin_W5ba` (`RowLayout/W5ba/PortMap.lean`). The argument list `L` is any list
of length 27 whose last entry is `b` (`partArgs C₀ n p i b` in `Row.lean`).
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace W5bh

open SLC IBC IBC.LP IBC.LP.TW5 IBC.LP.W5ag TwinRC

/-! ## Small facts -/

theorem encGtL_len : type_of% @_root_.LinearQuerySynthesis.TwinRC.length_encGtL := @_root_.LinearQuerySynthesis.TwinRC.length_encGtL

theorem encGtL_app (a b : List Gt) : encGtL (a ++ b) = encGtL a ++ encGtL b := List.flatMap_append

theorem encL_len (l : List ℕ) : (encL l).length = l.length := by simp [encL]

theorem argsLmax_vars (l : List ℕ) : argsLmax (l.map Atom.var) = 0 := by
  induction l with
  | nil => rfl
  | cons k l ih =>
    unfold argsLmax at ih ⊢
    simp only [List.map_cons, List.foldr_cons, ih]
    simp [Atom.lmax]

theorem ev27 {L : List ℤ} (hL : L.length = 27) (ys : List ℤ) (k : ℕ) (hk : 27 ≤ k) :
    (Atom.var k).ev (L ++ ys) = ys.getD (k - 27) 0 := by
  simp only [Atom.ev, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega : L.length ≤ k), hL]


theorem ev26 {L : List ℤ} (hL : L.length = 27) (ys : List ℤ) :
    (Atom.var 26).ev (L ++ ys) = L.getD 26 0 := by
  simp only [Atom.ev, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : 26 < L.length)]

theorem natAbs_le_lt {x S B Z : ℕ} (hx : x ≤ S) (hB : S.size ≤ B) (hZ : B ≤ Z) :
    ((x : ℤ)).natAbs < 2 ^ Z := by
  rw [Int.natAbs_natCast]
  exact lt_pow_of_size_le ((size_le_of_le hx).trans (hB.trans hZ))

section Kit

theorem pt_maxB {P : LProg} {L : List ℤ} {Q : IBC.LP.Mem → Prop} {o : List ℤ} {W B : ℕ}
    (h : PT P L Q o W (max B B)) : PT P L Q o W B := by rwa [max_self] at h

variable {L : List ℤ} {Q : Mem → Prop}

/-- A 27-parameter twin at its own argument list. -/
theorem pt27 {T : LProg} (hL : L.length = 27) {o : List ℤ} {W B : ℕ}
    (h : IsTwin T 27 (fun xs _ => xs = L) (fun _ _ => o) (fun _ => W) (fun _ => B)) : PT T L Q o W B := by
  unfold PT; rw [hL]
  exact weaken h (fun _ _ _ hp => hp.1) (fun _ _ _ _ => rfl) (fun _ _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)

/-- A 27-parameter twin called on the first 27 levels, at depth `d`. -/
theorem pt27call {T : LProg} (hL : L.length = 27) (ys : List ℤ) (d : ℕ) (hd : 27 + ys.length = d)
    {o : List ℤ} {W B : ℕ}
    (h : IsTwin T 27 (fun xs _ => xs = L) (fun _ _ => o) (fun _ => W) (fun _ => B)) :
    PT (T.call 27 d (idArgs 27)) (L ++ ys) Q o W B := by
  have hlen : (L ++ ys).length = d := by rw [List.length_append, hL, hd]
  have h1 := pt_call (L := L ++ ys) (Q := Q) h (idArgs 27) (idArgs_length 27)
    (fun a ha => by rw [hlen, ← hd]; exact idArgs_ws a ha) (fun _ _ => argVals_idArgs hL) (fun _ _ => rfl)
  rw [hlen] at h1
  refine pt_mono h1 le_rfl (max_le le_rfl ?_)
  rw [show idArgs 27 = (List.range 27).map Atom.var from rfl, argsLmax_vars]
  exact Nat.zero_le _

/-- The output of a 27-parameter twin is no longer than its work. -/
theorem len27 {T : LProg} (hL : L.length = 27) {o : List ℤ} {W B : ℕ}
    (h : IsTwin T 27 (fun xs _ => xs = L) (fun _ _ => o) (fun _ => W) (fun _ => B)) : o.length ≤ W :=
  pt_len (pt27 (Q := fun _ => True) hL h) (m := ⟨[], []⟩) trivial

end Kit

/-! ## The gates -/

/--
 **The gates of the row part** (27 parameters): the input pins (2b) and the joined circuit (2c)
copied to the heap, the reads (2a) written, then counted, and the joined circuit linked at
`b + |reads|` to the input pins (`link_twin`).
-/
def gatesP (Ta Tb Tc Tl : LProg) : LProg :=
  matP 27 (shiftP Tb 27 1)
    (matP 30 (shiftP (Tc.call 27 30 (idArgs 27)) 30 1)
      (.seq (Ta.call 27 33 (idArgs 27))
        (.count (shiftP (Ta.call 27 33 (idArgs 27)) 33 1)
          (.bind .div (av 33) (al 3)
            (.bind .add (av 26) (av 34)
              (.bind .div (av 30) (al 3)
                (Tl.call 5 37 [av 35, av 29, av 27, av 32, av 36])))))))

/-- The fit width of the gates glue. -/
def BG (Ba Bb Bc Cl b Wa Wb Wc : ℕ) : ℕ := max (max Ba (max Bb Bc)) ((b + Wa + Wb + Wc).size + Cl)

section Gates

variable {Ta Tb Tc Tl : LProg} {L : List ℤ} {b : ℕ} {rs gs : List Gt} {pins : List ℕ}
  {Wa Wb Wc Ba Bb Bc Cl : ℕ}

theorem gatesP_pt (hL : L.length = 27) (hb : L.getD 26 0 = (b : ℤ))
    (ha : IsTwin Ta 27 (fun xs _ => xs = L) (fun _ _ => encGtL rs) (fun _ => Wa) (fun _ => Ba))
    (hp : IsTwin Tb 27 (fun xs _ => xs = L) (fun _ _ => encL pins) (fun _ => Wb) (fun _ => Bb))
    (hc : IsTwin Tc 27 (fun xs _ => xs = L) (fun _ _ => encGtL gs) (fun _ => Wc) (fun _ => Bc))
    (hl : ∀ (b top : ℕ) (pins : List ℕ) (gs : List Gt) (aP aG : ℕ), (∀ g ∈ gs, g.Reads top) →
      IsTwin Tl 5 (fun xs m => xs = [(b : ℤ), (aP : ℤ), (pins.length : ℤ), (aG : ℤ), (gs.length : ℤ)] ∧
          HeapAt m aP (encL pins) ∧ HeapAt m aG (encGtL gs))
        (fun _ _ => encGtL (WiredProduct.link b pins gs))
        (fun _ => Cl * (pins.length + gs.length + 1)) (fun _ => (b + top).size + Cl))
    (hR : ∀ g ∈ gs, g.Reads (pins.length + gs.length)) :
    PT (gatesP Ta Tb Tc Tl) L (fun _ => True) (encGtL (rs ++ WiredProduct.link (b + rs.length) pins gs))
      ((Cl + 40) * (Wa + Wb + Wc + 1)) (BG Ba Bb Bc Cl b Wa Wb Wc) := by
  have hra : 3 * rs.length ≤ Wa := by have := len27 hL ha; rwa [encGtL_len] at this
  have hrp : pins.length ≤ Wb := by have := len27 hL hp; rwa [encL_len] at this
  have hrc : 3 * gs.length ≤ Wc := by have := len27 hL hc; rwa [encGtL_len] at this
  have hS : (b + Wa + Wb + Wc).size ≤ BG Ba Bb Bc Cl b Wa Wb Wc :=
    le_trans (Nat.le_add_right _ _) (le_max_right _ _)
  have hv : ∀ x : ℕ, x ≤ b + Wa + Wb + Wc → ∀ Z, BG Ba Bb Bc Cl b Wa Wb Wc ≤ Z → ((x : ℤ)).natAbs < 2 ^ Z :=
    fun x hx Z hZ => natAbs_le_lt hx hS hZ
  have hBa : Ba ≤ BG Ba Bb Bc Cl b Wa Wb Wc := le_trans (le_max_left _ _) (le_max_left _ _)
  have hBb : Bb ≤ BG Ba Bb Bc Cl b Wa Wb Wc :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)
  have hBc : Bc ≤ BG Ba Bb Bc Cl b Wa Wb Wc :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)
  -- stage 6: the link of the joined circuit to the input pins
  have L6 : ∀ aI aG : ℕ, PT (Tl.call 5 37 [av 35, av 29, av 27, av 32, av 36])
      (L ++ [(pins.length : ℤ), ((aI + pins.length : ℕ) : ℤ), (aI : ℤ), ((3 * gs.length : ℕ) : ℤ),
        ((aG + 3 * gs.length : ℕ) : ℤ), (aG : ℤ), ((3 * rs.length : ℕ) : ℤ), (rs.length : ℤ),
        ((b + rs.length : ℕ) : ℤ), (gs.length : ℤ)])
      (fun m => (True ∧ HeapAt m aI (encL pins)) ∧ HeapAt m aG (encGtL gs))
      (encGtL (WiredProduct.link (b + rs.length) pins gs)) (Cl * (pins.length + gs.length + 1))
      (BG Ba Bb Bc Cl b Wa Wb Wc) := by
    intro aI aG
    have h := pt_call (Q := fun m => (True ∧ HeapAt m aI (encL pins)) ∧ HeapAt m aG (encGtL gs))
      (L := L ++ [(pins.length : ℤ), ((aI + pins.length : ℕ) : ℤ), (aI : ℤ), ((3 * gs.length : ℕ) : ℤ),
        ((aG + 3 * gs.length : ℕ) : ℤ), (aG : ℤ), ((3 * rs.length : ℕ) : ℤ), (rs.length : ℤ),
        ((b + rs.length : ℕ) : ℤ), (gs.length : ℤ)])
      (hl (b + rs.length) (pins.length + gs.length) pins gs aI aG hR)
      [av 35, av 29, av 27, av 32, av 36] rfl
      (by intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl | rfl | rfl | rfl <;> simp [Atom.WS, hL])
      (fun m hm => ⟨by
        simp only [argVals, List.map_cons, List.map_nil]
        rw [ev27 hL _ 35 (by norm_num), ev27 hL _ 29 (by norm_num), ev27 hL _ 27 (by norm_num),
          ev27 hL _ 32 (by norm_num), ev27 hL _ 36 (by norm_num)]
        rfl, hm.1.2, hm.2⟩)
      (fun _ _ => rfl)
    have hlen : (L ++ [(pins.length : ℤ), ((aI + pins.length : ℕ) : ℤ), (aI : ℤ), ((3 * gs.length : ℕ) : ℤ),
        ((aG + 3 * gs.length : ℕ) : ℤ), (aG : ℤ), ((3 * rs.length : ℕ) : ℤ), (rs.length : ℤ),
        ((b + rs.length : ℕ) : ℤ), (gs.length : ℤ)]).length = 37 := by simp [hL]
    rw [hlen] at h
    refine pt_mono h le_rfl (max_le ?_ ?_)
    · refine le_trans (Nat.add_le_add_right (size_le_of_le ?_) _) (le_max_right _ _)
      omega
    · rw [show [av 35, av 29, av 27, av 32, av 36] = [35, 29, 27, 32, 36].map Atom.var from rfl, argsLmax_vars]
      exact Nat.zero_le _
  -- stages 3-5: the counts of the reads and of the joined circuit, and `b + |reads|`
  have L3 : ∀ aI aG : ℕ, PT
      (.bind .div (av 33) (al 3) (.bind .add (av 26) (av 34) (.bind .div (av 30) (al 3)
        (Tl.call 5 37 [av 35, av 29, av 27, av 32, av 36]))))
      (L ++ [(pins.length : ℤ), ((aI + pins.length : ℕ) : ℤ), (aI : ℤ), ((3 * gs.length : ℕ) : ℤ),
        ((aG + 3 * gs.length : ℕ) : ℤ), (aG : ℤ), ((3 * rs.length : ℕ) : ℤ)])
      (fun m => (True ∧ HeapAt m aI (encL pins)) ∧ HeapAt m aG (encGtL gs))
      (encGtL (WiredProduct.link (b + rs.length) pins gs)) (1 + (1 + (1 + Cl * (pins.length + gs.length + 1))))
      (BG Ba Bb Bc Cl b Wa Wb Wc) := by
    intro aI aG
    refine pt_bind .div (av 33) (al 3) (by simp [Atom.WS, hL]) (by simp [Atom.WS]) (x := (rs.length : ℤ))
      ?_ ?_ (fun Z m hZ _ _ _ _ => hv _ (by omega) Z hZ)
    · show (Atom.var 33).ev _ / 3 = _
      rw [ev27 hL _ 33 (by norm_num)]
      show ((3 * rs.length : ℕ) : ℤ) / 3 = _
      push_cast; omega
    rw [List.append_assoc]
    refine pt_bind .add (av 26) (av 34) (by simp [Atom.WS, hL]) (by simp [Atom.WS, hL])
      (x := ((b + rs.length : ℕ) : ℤ)) ?_ ?_ (fun Z m hZ _ _ _ _ => hv _ (by omega) Z hZ)
    · show (Atom.var 26).ev _ + (Atom.var 34).ev _ = _
      rw [ev26 hL, hb, ev27 hL _ 34 (by norm_num)]
      show (b : ℤ) + (rs.length : ℤ) = _
      push_cast; ring
    rw [List.append_assoc]
    refine pt_bind .div (av 30) (al 3) (by simp [Atom.WS, hL]) (by simp [Atom.WS])
      (x := (gs.length : ℤ)) ?_ ?_ (fun Z m hZ _ _ _ _ => hv _ (by omega) Z hZ)
    · show (Atom.var 30).ev _ / 3 = _
      rw [ev27 hL _ 30 (by norm_num)]
      show ((3 * gs.length : ℕ) : ℤ) / 3 = _
      push_cast; omega
    rw [List.append_assoc]
    exact L6 aI aG
  -- stage 2: the reads, written then counted
  have L2 : ∀ aI aG : ℕ, PT
      (.seq (Ta.call 27 33 (idArgs 27))
        (.count (shiftP (Ta.call 27 33 (idArgs 27)) 33 1)
          (.bind .div (av 33) (al 3) (.bind .add (av 26) (av 34) (.bind .div (av 30) (al 3)
            (Tl.call 5 37 [av 35, av 29, av 27, av 32, av 36]))))))
      (L ++ [(pins.length : ℤ), ((aI + pins.length : ℕ) : ℤ), (aI : ℤ), ((3 * gs.length : ℕ) : ℤ),
        ((aG + 3 * gs.length : ℕ) : ℤ), (aG : ℤ)])
      (fun m => (True ∧ HeapAt m aI (encL pins)) ∧ HeapAt m aG (encGtL gs))
      (encGtL rs ++ encGtL (WiredProduct.link (b + rs.length) pins gs))
      (2 * Wa + Cl * (pins.length + gs.length + 1) + 7) (BG Ba Bb Bc Cl b Wa Wb Wc) := by
    intro aI aG
    have hQ : HMono (fun m => (True ∧ HeapAt m aI (encL pins)) ∧ HeapAt m aG (encGtL gs)) :=
      hmono_and (hmono_and hmono_true (hmono_heapAt _ _)) (hmono_heapAt _ _)
    have hA := pt27call (Q := fun m => (True ∧ HeapAt m aI (encL pins)) ∧ HeapAt m aG (encGtL gs)) hL
      [(pins.length : ℤ), ((aI + pins.length : ℕ) : ℤ), (aI : ℤ), ((3 * gs.length : ℕ) : ℤ),
        ((aG + 3 * gs.length : ℕ) : ℤ), (aG : ℤ)] 33 rfl ha
    have hA' := pt_mono hA le_rfl hBa
    have hC := pt_count hQ hA' (by rw [encGtL_len, List.append_assoc]; exact L3 aI aG)
    have hlen : (L ++ [(pins.length : ℤ), ((aI + pins.length : ℕ) : ℤ), (aI : ℤ), ((3 * gs.length : ℕ) : ℤ),
        ((aG + 3 * gs.length : ℕ) : ℤ), (aG : ℤ)]).length = 33 := by simp [hL]
    rw [hlen] at hC
    have h := pt_seq hQ.stableM hA' (pt_maxB hC)
    exact pt_mono (pt_maxB h) (by omega) le_rfl
  -- stage 1: the joined circuit to the heap
  have L1 : ∀ aI : ℕ, PT
      (matP 30 (shiftP (Tc.call 27 30 (idArgs 27)) 30 1)
        (.seq (Ta.call 27 33 (idArgs 27))
          (.count (shiftP (Ta.call 27 33 (idArgs 27)) 33 1)
            (.bind .div (av 33) (al 3) (.bind .add (av 26) (av 34) (.bind .div (av 30) (al 3)
              (Tl.call 5 37 [av 35, av 29, av 27, av 32, av 36])))))))
      (L ++ [(pins.length : ℤ), ((aI + pins.length : ℕ) : ℤ), (aI : ℤ)])
      (fun m => True ∧ HeapAt m aI (encL pins))
      (encGtL rs ++ encGtL (WiredProduct.link (b + rs.length) pins gs))
      (2 * Wa + 8 * Wc + Cl * (pins.length + gs.length + 1) + 17) (BG Ba Bb Bc Cl b Wa Wb Wc) := by
    intro aI
    have hQ : HMono (fun m => True ∧ HeapAt m aI (encL pins)) := hmono_and hmono_true (hmono_heapAt _ _)
    have hC := pt27call (Q := fun m => True ∧ HeapAt m aI (encL pins)) hL
      [(pins.length : ℤ), ((aI + pins.length : ℕ) : ℤ), (aI : ℤ)] 30 rfl hc
    have hM := pt_mat hQ hC (fun aG => by rw [encGtL_len, List.append_assoc]; exact L2 aI aG)
    have hlen : (L ++ [(pins.length : ℤ), ((aI + pins.length : ℕ) : ℤ), (aI : ℤ)]).length = 30 := by
      simp [hL]
    rw [hlen] at hM
    refine pt_mono hM ?_ (max_le hBc le_rfl)
    rw [encGtL_len]; omega
  -- stage 0: the input pins to the heap
  have hP : PT Tb L (fun _ => True) (encL pins) Wb Bb := pt27 hL hp
  have hM := pt_mat hmono_true hP (fun aI => by rw [encL_len]; exact L1 aI)
  rw [hL] at hM
  have hM' := pt_mono hM (W' := (Cl + 40) * (Wa + Wb + Wc + 1)) (B' := BG Ba Bb Bc Cl b Wa Wb Wc) ?_
    (max_le hBb le_rfl)
  · exact pt_eq hM' (encGtL_app _ _).symm
  · rw [encL_len]
    have hX : Cl * (pins.length + gs.length + 1) ≤ Cl * (Wa + Wb + Wc + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    have e : (Cl + 40) * (Wa + Wb + Wc + 1) = Cl * (Wa + Wb + Wc + 1) + 40 * (Wa + Wb + Wc + 1) :=
      Nat.add_mul _ _ _
    omega

end Gates

end W5bh

end RandomSubcubic

end LinearQuerySynthesis


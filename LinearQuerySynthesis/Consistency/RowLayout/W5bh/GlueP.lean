import LinearQuerySynthesis.Consistency.RowLayout.W5bh.Glue
set_option autoImplicit false

/-!
# The row part pins glue on a generic argument list

`pinsP` (28 parameters: a 27-parameter list `L` with last entry `b`, then the kind) writes
`ps.map (port (b + |rs|) (|pins| + |gs|) ∘ port fe n1)`: the prefix pins `ps` (2d) and the two
numbers `[fe, n1]` (2e) copied to the heap, the lengths of the reads (2a), the input pins (2b) and the
joined circuit (2c) counted, then `portMap_twinC` / `portMap_twin_W5ba` (`RowLayout/W5ba/PortMap.lean`) on the heap-held `ps`.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace W5bh

open SLC IBC IBC.LP IBC.LP.TW5 IBC.LP.W5ag TwinRC

/-- A call at depth `d` of a twin, from a one-list twin. -/
theorem pt_callD {L : List ℤ} {Q : Mem → Prop} {k' d : ℕ} {T : LProg} {preT : List ℤ → Mem → Prop}
    {outT : List ℤ → Mem → List ℤ} {WT BT : List ℤ → ℕ} {o : List ℤ} (h : IsTwin T k' preT outT WT BT)
    (args : List Atom) (hk : args.length = k') (hd : L.length = d) (hargs : ∀ a ∈ args, a.WS d)
    (hpre : ∀ m, Q m → preT (argVals L args) m) (hout : ∀ m, Q m → outT (argVals L args) m = o) :
    PT (T.call k' d args) L Q o (WT (argVals L args)) (max (BT (argVals L args)) (argsLmax args)) := by
  subst hd; exact pt_call h args hk hargs hpre hout

/-- A 28-parameter twin at its own argument list. -/
theorem pt28 {T : LProg} {L : List ℤ} {κ : ℤ} {Q : Mem → Prop} (hL : L.length = 27) {o : List ℤ} {W B : ℕ}
    (h : IsTwin T 28 (fun xs _ => xs = L ++ [κ]) (fun _ _ => o) (fun _ => W) (fun _ => B)) :
    PT T (L ++ [κ]) Q o W B := by
  unfold PT; rw [List.length_append, hL]
  exact weaken h (fun _ _ _ hp => hp.1) (fun _ _ _ _ => rfl) (fun _ _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)

/-- **The pins of the row part** (28 parameters). -/
def pinsP (Ta Tb Tc Td Te Tp : LProg) : LProg :=
  matP 28 (shiftP Td 28 1)
    (matP 31 (shiftP (Te.call 27 31 (idArgs 27)) 31 1)
      (.count (shiftP (Ta.call 27 34 (idArgs 27)) 34 1)
        (.count (shiftP (Tb.call 27 35 (idArgs 27)) 35 1)
          (.count (shiftP (Tc.call 27 36 (idArgs 27)) 36 1)
            (.bind .div (av 34) (al 3)
              (.bind .add (av 26) (av 37)
                (.bind .div (av 36) (al 3)
                  (.bind .add (av 35) (av 39)
                    (.hget (av 33)
                      (.bind .add (av 33) (al 1)
                        (.hget (av 42)
                          (Tp.call 6 44 [av 38, av 40, av 41, av 43, av 30, av 28]))))))))))))

/-- The fit width of the pins glue. -/
def BP (Ba Bb Bc Bd Be Cp b Wa Wb Wc Wd We : ℕ) : ℕ :=
  max (max Bd (max Be (max Ba (max Bb Bc)))) ((b + 2 * (Wa + Wb + Wc + Wd + We) + 1).size + Cp)

section Pins

variable {Ta Tb Tc Td Te Tp : LProg} {L : List ℤ} {κ : ℤ} {b fe n1 : ℕ} {rs gs : List Gt}
  {pins ps : List ℕ} {Wa Wb Wc Wd We Ba Bb Bc Bd Be Cp : ℕ}

theorem pinsP_pt (hL : L.length = 27) (hb : L.getD 26 0 = (b : ℤ))
    (ha : IsTwin Ta 27 (fun xs _ => xs = L) (fun _ _ => encGtL rs) (fun _ => Wa) (fun _ => Ba))
    (hp : IsTwin Tb 27 (fun xs _ => xs = L) (fun _ _ => encL pins) (fun _ => Wb) (fun _ => Bb))
    (hc : IsTwin Tc 27 (fun xs _ => xs = L) (fun _ _ => encGtL gs) (fun _ => Wc) (fun _ => Bc))
    (hd : IsTwin Td 28 (fun xs _ => xs = L ++ [κ]) (fun _ _ => encL ps) (fun _ => Wd) (fun _ => Bd))
    (he : IsTwin Te 27 (fun xs _ => xs = L) (fun _ _ => encL [fe, n1]) (fun _ => We) (fun _ => Be))
    (hq : ∀ (rb n2 fe n1 : ℕ) (l : List ℕ) (a : ℕ),
      IsTwin Tp 6 (fun xs m => xs = [(rb : ℤ), (n2 : ℤ), (fe : ℤ), (n1 : ℤ), (a : ℤ), (l.length : ℤ)] ∧
          HeapAt m a (encL l))
        (fun _ _ => encL (l.map fun t => WiredProduct.port rb n2 (WiredProduct.port fe n1 t)))
        (fun _ => Cp * (l.length + 1)) (fun _ => (rb + n2 + fe + n1 + 1).size + Cp))
    (hfe : fe ≤ pins.length + gs.length) (hn1 : n1 ≤ gs.length) :
    PT (pinsP Ta Tb Tc Td Te Tp) (L ++ [κ]) (fun _ => True)
      (encL (ps.map fun t => WiredProduct.port (b + rs.length) (pins.length + gs.length)
        (WiredProduct.port fe n1 t)))
      ((Cp + 60) * (Wa + Wb + Wc + Wd + We + 1)) (BP Ba Bb Bc Bd Be Cp b Wa Wb Wc Wd We) := by
  have hra : 3 * rs.length ≤ Wa := by have := len27 hL ha; rwa [encGtL_len] at this
  have hrp : pins.length ≤ Wb := by have := len27 hL hp; rwa [encL_len] at this
  have hrc : 3 * gs.length ≤ Wc := by have := len27 hL hc; rwa [encGtL_len] at this
  have hrd : ps.length ≤ Wd := by
    have := pt_len (pt28 (Q := fun _ => True) hL hd) (m := ⟨[], []⟩) trivial
    rwa [encL_len] at this
  have hS : (b + 2 * (Wa + Wb + Wc + Wd + We) + 1).size ≤ BP Ba Bb Bc Bd Be Cp b Wa Wb Wc Wd We :=
    le_trans (Nat.le_add_right _ _) (le_max_right _ _)
  have hv : ∀ x : ℕ, x ≤ b + 2 * (Wa + Wb + Wc + Wd + We) + 1 → ∀ Z,
      BP Ba Bb Bc Bd Be Cp b Wa Wb Wc Wd We ≤ Z → ((x : ℤ)).natAbs < 2 ^ Z :=
    fun x hx Z hZ => natAbs_le_lt hx hS hZ
  have hB0 : max Bd (max Be (max Ba (max Bb Bc))) ≤ BP Ba Bb Bc Bd Be Cp b Wa Wb Wc Wd We := le_max_left _ _
  have hBd : Bd ≤ BP Ba Bb Bc Bd Be Cp b Wa Wb Wc Wd We := le_trans (le_max_left _ _) hB0
  have hBe : Be ≤ BP Ba Bb Bc Bd Be Cp b Wa Wb Wc Wd We :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hB0
  have hBa : Ba ≤ BP Ba Bb Bc Bd Be Cp b Wa Wb Wc Wd We :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hB0
  have hBb : Bb ≤ BP Ba Bb Bc Bd Be Cp b Wa Wb Wc Wd We :=
    le_trans (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _))
      (le_max_right _ _)) hB0
  have hBc : Bc ≤ BP Ba Bb Bc Bd Be Cp b Wa Wb Wc Wd We :=
    le_trans (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _))
      (le_max_right _ _)) hB0
  -- stages 5-11: the numbers of the two ports, then RowSubJ's port map
  have S5 : ∀ aD aE : ℕ, PT
      (.bind .div (av 34) (al 3)
        (.bind .add (av 26) (av 37)
          (.bind .div (av 36) (al 3)
            (.bind .add (av 35) (av 39)
              (.hget (av 33)
                (.bind .add (av 33) (al 1)
                  (.hget (av 42)
                    (Tp.call 6 44 [av 38, av 40, av 41, av 43, av 30, av 28]))))))))
      (L ++ [κ, (ps.length : ℤ), ((aD + ps.length : ℕ) : ℤ), (aD : ℤ), ((2 : ℕ) : ℤ), ((aE + 2 : ℕ) : ℤ),
        (aE : ℤ), ((3 * rs.length : ℕ) : ℤ), (pins.length : ℤ), ((3 * gs.length : ℕ) : ℤ)])
      (fun m => (True ∧ HeapAt m aD (encL ps)) ∧ HeapAt m aE (encL [fe, n1]))
      (encL (ps.map fun t => WiredProduct.port (b + rs.length) (pins.length + gs.length)
        (WiredProduct.port fe n1 t)))
      (1 + (1 + (1 + (1 + (2 + (1 + (2 + Cp * (ps.length + 1))))))))
      (BP Ba Bb Bc Bd Be Cp b Wa Wb Wc Wd We) := by
    intro aD aE
    refine pt_bind .div (av 34) (al 3) (by simp [Atom.WS, hL]) (by simp [Atom.WS]) (x := (rs.length : ℤ))
      ?_ ?_ (fun Z m hZ _ _ _ _ => hv _ (by omega) Z hZ)
    · show (Atom.var 34).ev _ / 3 = _
      rw [ev27 hL _ 34 (by norm_num)]
      show ((3 * rs.length : ℕ) : ℤ) / 3 = _
      push_cast; omega
    rw [List.append_assoc]
    refine pt_bind .add (av 26) (av 37) (by simp [Atom.WS, hL]) (by simp [Atom.WS, hL])
      (x := ((b + rs.length : ℕ) : ℤ)) ?_ ?_ (fun Z m hZ _ _ _ _ => hv _ (by omega) Z hZ)
    · show (Atom.var 26).ev _ + (Atom.var 37).ev _ = _
      rw [ev26 hL, hb, ev27 hL _ 37 (by norm_num)]
      show (b : ℤ) + (rs.length : ℤ) = _
      push_cast; ring
    rw [List.append_assoc]
    refine pt_bind .div (av 36) (al 3) (by simp [Atom.WS, hL]) (by simp [Atom.WS])
      (x := (gs.length : ℤ)) ?_ ?_ (fun Z m hZ _ _ _ _ => hv _ (by omega) Z hZ)
    · show (Atom.var 36).ev _ / 3 = _
      rw [ev27 hL _ 36 (by norm_num)]
      show ((3 * gs.length : ℕ) : ℤ) / 3 = _
      push_cast; omega
    rw [List.append_assoc]
    refine pt_bind .add (av 35) (av 39) (by simp [Atom.WS, hL]) (by simp [Atom.WS, hL])
      (x := ((pins.length + gs.length : ℕ) : ℤ)) ?_ ?_ (fun Z m hZ _ _ _ _ => hv _ (by omega) Z hZ)
    · show (Atom.var 35).ev _ + (Atom.var 39).ev _ = _
      rw [ev27 hL _ 35 (by norm_num), ev27 hL _ 39 (by norm_num)]
      show (pins.length : ℤ) + (gs.length : ℤ) = _
      push_cast; ring
    rw [List.append_assoc]
    refine pt_hget (av 33) (by simp [Atom.WS, hL]) (x := (fe : ℤ)) ?_ ?_ ?_
    · intro m hm
      rw [ev27 hL _ 33 (by norm_num)]
      show m.heap.getD ((aE : ℕ) : ℤ).toNat 0 = _
      rw [Int.toNat_natCast]
      have h := hm.2.2 0 (by simp [encL])
      simpa [encL] using h
    · intro m hm
      rw [ev27 hL _ 33 (by norm_num)]
      show ((aE : ℕ) : ℤ).toNat < _
      rw [Int.toNat_natCast]
      have h := hm.2.1
      simp [encL] at h
      omega
    rw [List.append_assoc]
    refine pt_bind .add (av 33) (al 1) (by simp [Atom.WS, hL]) (by simp [Atom.WS])
      (x := ((aE + 1 : ℕ) : ℤ)) ?_ ?_ ?_
    · show (Atom.var 33).ev _ + 1 = _
      rw [ev27 hL _ 33 (by norm_num)]
      show (aE : ℤ) + 1 = _
      push_cast; ring
    rotate_left
    · intro Z m _ _ _ hq h2
      rw [Int.natAbs_natCast]
      have h := hq.2.1
      simp [encL] at h
      have h3 : 2 ^ Z ≤ 2 ^ Z := le_rfl
      omega
    rw [List.append_assoc]
    refine pt_hget (av 42) (by simp [Atom.WS, hL]) (x := (n1 : ℤ)) ?_ ?_ ?_
    · intro m hm
      rw [ev27 hL _ 42 (by norm_num)]
      show m.heap.getD (((aE + 1 : ℕ) : ℤ)).toNat 0 = _
      rw [Int.toNat_natCast]
      have h := hm.2.2 1 (by simp [encL])
      simpa [encL] using h
    · intro m hm
      rw [ev27 hL _ 42 (by norm_num)]
      show (((aE + 1 : ℕ) : ℤ)).toNat < _
      rw [Int.toNat_natCast]
      have h := hm.2.1
      simp [encL] at h
      omega
    rw [List.append_assoc]
    refine pt_mono (pt_callD (hq (b + rs.length) (pins.length + gs.length) fe n1 ps aD)
      [av 38, av 40, av 41, av 43, av 30, av 28] rfl (by simp [hL]) ?_ ?_ (fun _ _ => rfl)) le_rfl
      (max_le ?_ ?_)
    · intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Atom.WS]
    · intro m hm
      refine ⟨?_, hm.1.2⟩
      simp only [argVals, List.map_cons, List.map_nil]
      rw [ev27 hL _ 38 (by norm_num), ev27 hL _ 40 (by norm_num), ev27 hL _ 41 (by norm_num),
        ev27 hL _ 43 (by norm_num), ev27 hL _ 30 (by norm_num), ev27 hL _ 28 (by norm_num)]
      rfl
    · refine le_trans (Nat.add_le_add_right (size_le_of_le ?_) _) (le_max_right _ _)
      omega
    · rw [show [av 38, av 40, av 41, av 43, av 30, av 28] = [38, 40, 41, 43, 30, 28].map Atom.var from rfl,
        argsLmax_vars]
      exact Nat.zero_le _
  -- stages 2-4: the three counts
  have S2 : ∀ aD aE : ℕ, PT
      (.count (shiftP (Ta.call 27 34 (idArgs 27)) 34 1)
        (.count (shiftP (Tb.call 27 35 (idArgs 27)) 35 1)
          (.count (shiftP (Tc.call 27 36 (idArgs 27)) 36 1)
            (.bind .div (av 34) (al 3)
              (.bind .add (av 26) (av 37)
                (.bind .div (av 36) (al 3)
                  (.bind .add (av 35) (av 39)
                    (.hget (av 33)
                      (.bind .add (av 33) (al 1)
                        (.hget (av 42)
                          (Tp.call 6 44 [av 38, av 40, av 41, av 43, av 30, av 28])))))))))))
      (L ++ [κ, (ps.length : ℤ), ((aD + ps.length : ℕ) : ℤ), (aD : ℤ), ((2 : ℕ) : ℤ), ((aE + 2 : ℕ) : ℤ),
        (aE : ℤ)])
      (fun m => (True ∧ HeapAt m aD (encL ps)) ∧ HeapAt m aE (encL [fe, n1]))
      (encL (ps.map fun t => WiredProduct.port (b + rs.length) (pins.length + gs.length)
        (WiredProduct.port fe n1 t)))
      (4 + Wa + (4 + Wb + (4 + Wc + (1 + (1 + (1 + (1 + (2 + (1 + (2 + Cp * (ps.length + 1)))))))))))
      (BP Ba Bb Bc Bd Be Cp b Wa Wb Wc Wd We) := by
    intro aD aE
    have hQ : HMono (fun m => (True ∧ HeapAt m aD (encL ps)) ∧ HeapAt m aE (encL [fe, n1])) :=
      hmono_and (hmono_and hmono_true (hmono_heapAt _ _)) (hmono_heapAt _ _)
    have hA := pt27call (Q := fun m => (True ∧ HeapAt m aD (encL ps)) ∧ HeapAt m aE (encL [fe, n1])) hL
      [κ, (ps.length : ℤ), ((aD + ps.length : ℕ) : ℤ), (aD : ℤ), ((2 : ℕ) : ℤ), ((aE + 2 : ℕ) : ℤ),
        (aE : ℤ)] 34 rfl ha
    have hB := pt27call (Q := fun m => (True ∧ HeapAt m aD (encL ps)) ∧ HeapAt m aE (encL [fe, n1])) hL
      [κ, (ps.length : ℤ), ((aD + ps.length : ℕ) : ℤ), (aD : ℤ), ((2 : ℕ) : ℤ), ((aE + 2 : ℕ) : ℤ),
        (aE : ℤ), ((3 * rs.length : ℕ) : ℤ)] 35 rfl hp
    have hC := pt27call (Q := fun m => (True ∧ HeapAt m aD (encL ps)) ∧ HeapAt m aE (encL [fe, n1])) hL
      [κ, (ps.length : ℤ), ((aD + ps.length : ℕ) : ℤ), (aD : ℤ), ((2 : ℕ) : ℤ), ((aE + 2 : ℕ) : ℤ),
        (aE : ℤ), ((3 * rs.length : ℕ) : ℤ), (pins.length : ℤ)] 36 rfl hc
    have c3 := pt_count hQ (pt_mono hC le_rfl hBc)
      (by rw [encGtL_len, List.append_assoc]; exact S5 aD aE)
    have l3 : (L ++ [κ, (ps.length : ℤ), ((aD + ps.length : ℕ) : ℤ), (aD : ℤ), ((2 : ℕ) : ℤ),
        ((aE + 2 : ℕ) : ℤ), (aE : ℤ), ((3 * rs.length : ℕ) : ℤ), (pins.length : ℤ)]).length = 36 := by
      simp [hL]
    rw [l3] at c3
    have c2 := pt_count hQ (pt_mono hB le_rfl hBb)
      (by rw [encL_len, List.append_assoc]; exact pt_maxB c3)
    have l2 : (L ++ [κ, (ps.length : ℤ), ((aD + ps.length : ℕ) : ℤ), (aD : ℤ), ((2 : ℕ) : ℤ),
        ((aE + 2 : ℕ) : ℤ), (aE : ℤ), ((3 * rs.length : ℕ) : ℤ)]).length = 35 := by
      simp [hL]
    rw [l2] at c2
    have c1 := pt_count hQ (pt_mono hA le_rfl hBa)
      (by rw [encGtL_len, List.append_assoc]; exact pt_maxB c2)
    have l1 : (L ++ [κ, (ps.length : ℤ), ((aD + ps.length : ℕ) : ℤ), (aD : ℤ), ((2 : ℕ) : ℤ),
        ((aE + 2 : ℕ) : ℤ), (aE : ℤ)]).length = 34 := by
      simp [hL]
    rw [l1] at c1
    exact pt_maxB c1
  -- stage 1: the two numbers of the ports to the heap
  have S1 : ∀ aD : ℕ, PT
      (matP 31 (shiftP (Te.call 27 31 (idArgs 27)) 31 1)
        (.count (shiftP (Ta.call 27 34 (idArgs 27)) 34 1)
          (.count (shiftP (Tb.call 27 35 (idArgs 27)) 35 1)
            (.count (shiftP (Tc.call 27 36 (idArgs 27)) 36 1)
              (.bind .div (av 34) (al 3)
                (.bind .add (av 26) (av 37)
                  (.bind .div (av 36) (al 3)
                    (.bind .add (av 35) (av 39)
                      (.hget (av 33)
                        (.bind .add (av 33) (al 1)
                          (.hget (av 42)
                            (Tp.call 6 44 [av 38, av 40, av 41, av 43, av 30, av 28]))))))))))))
      (L ++ [κ, (ps.length : ℤ), ((aD + ps.length : ℕ) : ℤ), (aD : ℤ)])
      (fun m => True ∧ HeapAt m aD (encL ps))
      (encL (ps.map fun t => WiredProduct.port (b + rs.length) (pins.length + gs.length)
        (WiredProduct.port fe n1 t)))
      (We + Wa + Wb + Wc + Cp * (ps.length + 1) + 47) (BP Ba Bb Bc Bd Be Cp b Wa Wb Wc Wd We) := by
    intro aD
    have hQ : HMono (fun m => True ∧ HeapAt m aD (encL ps)) := hmono_and hmono_true (hmono_heapAt _ _)
    have hE := pt27call (Q := fun m => True ∧ HeapAt m aD (encL ps)) hL
      [κ, (ps.length : ℤ), ((aD + ps.length : ℕ) : ℤ), (aD : ℤ)] 31 rfl he
    have hM := pt_mat hQ hE (fun aE => by rw [List.append_assoc]; exact S2 aD aE)
    have l0 : (L ++ [κ, (ps.length : ℤ), ((aD + ps.length : ℕ) : ℤ), (aD : ℤ)]).length = 31 := by
      simp [hL]
    rw [l0] at hM
    refine pt_mono hM ?_ (max_le hBe le_rfl)
    simp only [encL_len, List.length_cons, List.length_nil]
    omega
  -- stage 0: the prefix pins to the heap
  have hD : PT Td (L ++ [κ]) (fun _ => True) (encL ps) Wd Bd := pt28 hL hd
  have hM := pt_mat hmono_true hD (fun aD => by rw [encL_len, List.append_assoc]; exact S1 aD)
  have l00 : (L ++ [κ]).length = 28 := by simp [hL]
  rw [l00] at hM
  refine pt_mono hM ?_ (max_le hBd le_rfl)
  rw [encL_len]
  have hX : Cp * (ps.length + 1) ≤ Cp * (Wa + Wb + Wc + Wd + We + 1) := Nat.mul_le_mul_left _ (by omega)
  have e : (Cp + 60) * (Wa + Wb + Wc + Wd + We + 1) =
      Cp * (Wa + Wb + Wc + Wd + We + 1) + 60 * (Wa + Wb + Wc + Wd + We + 1) := Nat.add_mul _ _ _
  omega

end Pins

end W5bh

end RandomSubcubic

end LinearQuerySynthesis


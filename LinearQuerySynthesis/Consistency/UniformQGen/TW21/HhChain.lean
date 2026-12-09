import LinearQuerySynthesis.Consistency.UniformQGen.TW21.HhW

set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

/-!
* **`hhOff_twin`**: the loop over the offset wires `j < q`, each reading its number at `Kh + j` of the
  table `vX` (the canonical table of `lpXorC0`, whose data wires `Kh + j` are the offset wires) and
  writing a word on it;
* **`hh_chainG`**: the twin `hhP` for any parameter values, tables and called twins.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

open IBC IBC.LP Elem Elem.GenQ NumL SLC Refined.LX TwinRC TwinLX

theorem getD_snoc_of {l : List ℤ} {x : ℤ} {i : ℕ} (h : l.length = i) : (l ++ [x]).getD i 0 = x :=
  getD_snoc_len h.symm

theorem hhWA_ev (pre : List ℤ) (x : ℤ) (hl : pre.length = 36) : (hhWA 36).map (Atom.ev (pre ++ [x])) = hhWAv x := by
  simp only [hhWA, hhWAv, List.map_cons, List.map_nil, Atom.ev, getD_snoc_of hl]

theorem hhWC_ev (pre : List ℤ) (x : ℤ) (hl : pre.length = 36) : (hhWC 36).map (Atom.ev (pre ++ [x])) = hhWCv x := by
  simp only [hhWC, hhWCv, List.map_cons, List.map_nil, Atom.ev, getD_snoc_of hl]

/-- **The loop over the offset wires**, a word on each. -/
theorem hhOff_twin (w : ℕ → List Atom) (wv : ℤ → List ℤ)
    (hw : ∀ (pre : List ℤ) (x : ℤ), pre.length = 36 → (w 36).map (Atom.ev (pre ++ [x])) = wv x)
    (hwlit : (w 36).all (Atom.litb 32) = true) (hwws : (w 36).all (Atom.wsb 37) = true)
    {xs₀ : List ℤ} {Q : Mem → Prop} {vX : List ℤ} {hX Kh q B : ℕ} (hQ : StableH Q)
    (hQX : ∀ m, Q m → HeapAt m hX vX) (hlen : Kh + q ≤ vX.length) (hB5 : 5 ≤ B)
    (hl : xs₀.length = 34 := by evx) (h33 : xs₀.getD 33 0 = ((hX + Kh : ℕ) : ℤ) := by evx)
    (h7 : xs₀.getD 7 0 = (q : ℤ) := by evx) :
    IsTwin (.loop (.var 7) (hhOffB w)) 34 (fun xs m => xs = xs₀ ∧ Q m)
      (fun _ _ => (List.range q).flatMap fun j => wv (vX.getD (Kh + j) 0))
      (fun _ => 2 + q * ((1 + (2 + 2 * (w 36).length)) + 2)) (fun _ => B) := by
  have hb : ∀ j : ℕ, j < q → IsTwin (hhOffB w) 35 (fun ys m => ys = xs₀ ++ [(j : ℤ)] ∧ Q m)
      (fun _ _ => wv (vX.getD (Kh + j) 0)) (fun _ => 1 + (2 + 2 * (w 36).length)) (fun _ => B) := by
    intro j hj
    unfold hhOffB
    refine bind_K (x := ((hX + (Kh + j) : ℕ) : ℤ)) (by simp [hl]) .add (ws_var (by norm_num))
      (ws_var (by norm_num)) ?_ (fun Z m _ hq hM => heapAt_addr (hQX m hq) (j := Kh + j) (by omega) hM) ?_
    · simp only [Atom.ev, Op.app]
      rw [getD_snoc_lt (by omega), h33, getD_snoc_len hl.symm]
      push_cast
      ring
    refine hget_K (A := hX + (Kh + j)) (x := vX.getD (Kh + j) 0) (by simp [hl]) (ws_var (by norm_num)) ?_
      (fun m hq => tw3_heapAt_get (hQX m hq) (by omega)) ?_
    · simp only [Atom.ev]
      rw [getD_snoc_of (l := xs₀ ++ [(j : ℤ)]) (by simp [hl])]
      exact Int.toNat_natCast _
    exact outs_K (w 36) (atoms_ws hwws) (fun Z hZ => atoms_lit hwlit Z (le_trans hB5 hZ))
      (hw _ _ (by simp [hl]))
  have hws : (hhOffB w).WS 35 := ⟨show 33 < 35 by norm_num, show 34 < 35 by norm_num, show 35 < 36 by norm_num,
    (isTwin_outs (k := 37) (pre := fun _ _ => True) (B := fun _ => 5) (w 36) (atoms_ws hwws)
      (fun _ Z hZ => atoms_lit hwlit Z hZ)).ws⟩
  exact loop_K hl hQ (ws_var (by norm_num)) (by simp only [Atom.ev, h7, Int.toNat_natCast]) hws hb

theorem hhO_ok (Kh q : ℕ) (q' : Fin ((Kh + q) * 1)) :
    (lxorO Kh q q').1 < (Kh + q) + (lxorProg Kh q).length ∧ (lxorO Kh q q').2 < 3 := by
  have := q'.2
  rw [lxorProg_length]
  unfold lxorO
  split_ifs <;> simp <;> omega

theorem hh_vX_len (pp : PPar) (ν : LocW 3 1 (pp.Kh + pp.q) (LHh.lXG pp) → ℕ) :
    pp.Kh + pp.q + 5 ≤ (encL ((Enum.labels (LocW 3 1 (pp.Kh + pp.q) (LHh.lXG pp))).map ν)).length := by
  rw [encL, List.length_map, List.length_map, Enum.labels, List.length_map, List.length_finRange]
  show pp.Kh + pp.q + 5 ≤ (pp.Kh + pp.q) * 1 + ((pp.Kh + pp.q) * 1 + ((pp.Kh + pp.q) * (3 - 1) + LHh.lXG pp))
  unfold LHh.lXG
  omega

theorem hh_work_aux (K P : ℕ) : K * ((8 + 2 * (2 + P * 43)) + 2) ≤ 100 * ((K + 1) * (P + 1)) := by
  nlinarith

/-! ### The chain -/

/-- **The part's twin**, for any values. -/
theorem hh_chainG {Tp Tw Tx Tl : LProg} {Cl jl : ℕ} (n p i : ℕ) (A : Prop) (vP vW vX : List ℤ) (pp : PPar)
    (ν : LocW 3 1 (pp.Kh + pp.q) (LHh.lXG pp) → ℕ)
    (hvP4 : vP.getD 4 0 = (pp.q : ℤ)) (hvP5 : vP.getD 5 0 = (pp.Kh : ℤ)) (hvPl : 5 < vP.length)
    (hvW : ∀ s ≤ pp.Kh + 1, vW.getD s 0 = ((2 ^ s : ℕ) : ℤ)) (hvWl : pp.Kh + 1 < vW.length)
    (hvX : vX = encL ((Enum.labels (LocW 3 1 (pp.Kh + pp.q) (LHh.lXG pp))).map ν))
    (hq : pp.q ≤ 2 ^ pp.Kh)
    {Wp Ww Wx B : ℕ}
    (hp : IsTwin Tp 2 (fun xs _ => xs = [(n : ℤ), (p : ℤ)] ∧ True) (fun _ _ => vP) (fun _ => Wp) (fun _ => B))
    (hw : IsTwin Tw 1 (fun xs _ => xs = [((pp.Kh + 1 : ℕ) : ℤ)] ∧ True) (fun _ _ => vW) (fun _ => Ww)
      (fun _ => B))
    (hxws : Tx.WS 3)
    (hx : A → IsTwin Tx 3 (fun xs _ => xs = [(n : ℤ), (p : ℤ), (i : ℤ)] ∧ True) (fun _ _ => vX) (fun _ => Wx)
      (fun _ => B))
    (hl : LPT Tl Cl jl) (hCl : Cl ≤ B) (hBv : 1000 * (2 ^ pp.Kh + pp.Kh + pp.q + 1) ≤ B) :
    ∃ W : ℕ, W ≤ 8 * Wp + 8 * Ww + 8 * Wx + 2000 * ((pp.Kh + 1) * (2 ^ pp.Kh + 1)) + 1000 * pp.q +
        Cl * ((pp.Kh + pp.q) * (3 + 1) + 3 + LHh.lXG pp + (encLEs (lxorProg pp.Kh pp.q)).length +
          (encLEs (lxorProg pp.Kh pp.q)).length + 0 + 1) ^ jl + 2000 ∧
      IsTwin (hhP Tp Tw Tx Tl) 3 (fun xs _ => xs = [(n : ℤ), (p : ℤ), (i : ℤ)] ∧ A)
        (fun _ _ => (List.range pp.q).flatMap (fun j => hhWAv (vX.getD (pp.Kh + j) 0)) ++
          (encCz 0 (ECirc.map ν (lpermCan 3 1 (pp.Kh + pp.q) (LHh.lXG pp) (hhDflt pp)
            (lxorProg pp.Kh pp.q) (lxorProg pp.Kh pp.q) (lxorO pp.Kh pp.q) (lxorO pp.Kh pp.q))) ++
          (List.range pp.q).flatMap (fun j => hhWCv (vX.getD (pp.Kh + j) 0))))
        (fun _ => W) (fun _ => B) := by
  have hB5 : 5 ≤ B := by omega
  have h1K := Nat.one_le_two_pow (n := pp.Kh)
  have hP2 : 2 ^ (pp.Kh + 1) = 2 * 2 ^ pp.Kh := by rw [pow_succ]; ring
  have hXl : pp.Kh + pp.q + 5 ≤ vX.length := by rw [hvX]; exact hh_vX_len pp ν
  have litH : ∀ (as : List Atom), as.all (Atom.litb 32) = true → ∀ Z, B ≤ Z → ∀ a ∈ as, a.Lit Z :=
    fun as h Z hZ => atoms_lit h Z (le_trans hB5 hZ)
  have hGv : LHh.lXG pp ≤ 200 * (2 ^ pp.Kh + pp.q + 1) := by unfold LHh.lXG; omega
  apply Exists.intro
  refine ⟨?bound, ?twin⟩
  case twin =>
    unfold hhP
    exact mat_A (by stab) (call_A hp (atoms_ws (by rfl)) (fun _ _ => trivial) B le_rfl (litH _ (by rfl)))
      fun hP =>
    -- 6: hP + 4, 7: q
    bind_A (x := ((hP + 4 : ℕ) : ℤ)) .add (ws_var (by norm_num)) trivial
      (fun Z m _ hq hM => heapAt_addr hq.2 (by omega) hM) <|
    hget_A (A := hP + 4) (x := (pp.q : ℤ)) (ws_var (by norm_num))
      (fun m hq => heapAt_read hq.2 (by omega) hvP4) <|
    -- 8: hP + 5, 9: Kh
    bind_A (x := ((hP + 5 : ℕ) : ℤ)) .add (ws_var (by norm_num)) trivial
      (fun Z m _ hq hM => heapAt_addr hq.2 hvPl hM) <|
    hget_A (A := hP + 5) (x := (pp.Kh : ℤ)) (ws_var (by norm_num))
      (fun m hq => heapAt_read hq.2 hvPl hvP5) <|
    -- 10: Kh + 1
    bind_A (x := ((pp.Kh + 1 : ℕ) : ℤ)) .add (ws_var (by norm_num)) trivial
      (fun Z m hZ _ _ => val_lt (by omega) hZ) <|
    -- 11 12 13: the powers of two
    mat_A (by stab) (call_A hw (atoms_ws (by rfl)) (fun _ _ => trivial) B le_rfl (litH _ (by rfl)))
      fun hW =>
    -- 14 15 16: the table of the canonical wires
    mat_A (by stab) (call_A (IsTwin.of_imp hxws hx) (atoms_ws (by rfl))
      (fun m hq => ⟨hq.1.1, trivial⟩) B le_rfl (litH _ (by rfl))) fun hX =>
    -- 17: Kh + q
    bind_A (x := ((pp.Kh + pp.q : ℕ) : ℤ)) .add (ws_var (by norm_num)) (ws_var (by norm_num))
      (fun Z m hZ _ _ => val_lt (by omega) hZ) <|
    -- 18, 19: 2^Kh
    bind_A (x := ((hW + pp.Kh : ℕ) : ℤ)) .add (ws_var (by norm_num)) (ws_var (by norm_num))
      (fun Z m _ hq hM => heapAt_addr hq.1.2 (by omega) hM) <|
    hget_A (A := hW + pp.Kh) (x := ((2 ^ pp.Kh : ℕ) : ℤ)) (ws_var (by norm_num))
      (fun m hq => heapAt_read hq.1.2 (by omega) (hvW _ (by omega))) <|
    -- 20, 21: 2^(Kh+1)
    bind_A (x := ((hW + (pp.Kh + 1) : ℕ) : ℤ)) .add (ws_var (by norm_num)) (ws_var (by norm_num))
      (fun Z m _ hq hM => heapAt_addr hq.1.2 hvWl hM) <|
    hget_A (A := hW + (pp.Kh + 1)) (x := ((2 ^ (pp.Kh + 1) : ℕ) : ℤ)) (ws_var (by norm_num))
      (fun m hq => heapAt_read hq.1.2 hvWl (hvW _ le_rfl)) <|
    -- 22 23 24: the let-program
    mat_A (by stab) (call_A (hhFW_twin pp.Kh pp.q hW B vW (fun s hs => hvW s (by omega)) (by omega)
        (by omega) hB5) (atoms_ws (by rfl)) (fun m hq => hq.1.2) B le_rfl (litH _ (by rfl))) fun hF =>
    -- 25 26 27: the output map
    mat_A (by stab) (call_A (hhOW_twin pp.Kh pp.q B (by omega) hB5) (atoms_ws (by rfl))
      (fun _ _ => trivial) B le_rfl (litH _ (by rfl))) fun hO =>
    -- 28 29 30 31: G
    bind_A (x := ((2 ^ pp.Kh * 48 : ℕ) : ℤ)) .mul (ws_var (by norm_num)) trivial
      (fun Z m hZ _ _ => val_lt (by omega) hZ) <|
    bind_A (x := ((pp.q * 78 : ℕ) : ℤ)) .mul (ws_var (by norm_num)) trivial
      (fun Z m hZ _ _ => val_lt (by omega) hZ) <|
    bind_A (x := ((2 ^ pp.Kh * 48 + pp.q * 78 : ℕ) : ℤ)) .add (ws_var (by norm_num)) (ws_var (by norm_num))
      (fun Z m hZ _ _ => val_lt (by omega) hZ) <|
    bind_A (x := ((LHh.lXG pp : ℕ) : ℤ)) .add (ws_var (by norm_num)) trivial
      (fun Z m hZ _ _ => val_lt (by omega) hZ)
      (hx := by evs; unfold LHh.lXG; push_cast; ring) <|
    -- 32: the default wire
    bind_A (x := (((Enum.equiv (hhDflt pp) : Fin (Enum.card (LocW 3 1 (pp.Kh + pp.q) (LHh.lXG pp)))) : ℕ) : ℤ))
      .mul (ws_var (by norm_num)) trivial
      (fun Z m hZ _ _ => val_lt (by rw [hh_dflt]; omega) hZ)
      (hx := by evs; rw [hh_dflt]; push_cast; ring) <|
    -- 33: the address of the offset wires' numbers
    bind_A (x := ((hX + pp.Kh : ℕ) : ℤ)) .add (ws_var (by norm_num)) (ws_var (by norm_num))
      (fun Z m _ hq hM => heapAt_addr hq.1.1.2 (j := pp.Kh) (by omega) hM) <|
    -- the three pieces
    seqK (by stab)
      (hhOff_twin hhWA hhWAv hhWA_ev (by rfl) (by rfl) (by stab) (fun m hq => hq.1.1.2) (by omega) hB5)
      (seqK (by stab)
        (call_A (hl 3 1 (pp.Kh + pp.q) (LHh.lXG pp) (hhDflt pp) (lxorProg pp.Kh pp.q) (lxorProg pp.Kh pp.q)
          (lxorO pp.Kh pp.q) (lxorO pp.Kh pp.q) ν 0 hX hF hF hO hO) (atoms_ws (by rfl))
          (fun m hm => by
            obtain ⟨⟨⟨⟨⟨-, -⟩, -⟩, hHX⟩, hHF⟩, hHO⟩ := hm
            rw [hvX] at hHX
            exact ⟨hHX, hHF, hHF, hHO, hHO, lxorProg_ok hq, lxorProg_ok hq, by norm_num,
              fun q' => hhO_ok pp.Kh pp.q q', fun q' => hhO_ok pp.Kh pp.q q'⟩)
          B hCl (litH _ (by rfl)))
        (hhOff_twin hhWC hhWCv hhWC_ev (by rfl) (by rfl) (by stab) (fun m hq => hq.1.1.2) (by omega) hB5))
  case bound =>
    have h1 := hh_work_aux pp.Kh (2 ^ pp.Kh)
    have h2 : pp.Kh + 1 ≤ (pp.Kh + 1) * (2 ^ pp.Kh + 1) := Nat.le_mul_of_pos_right _ (by omega)
    simp only [hhHeadA, hhWA, hhWC, List.length_cons, List.length_nil, ← Nat.add_assoc, Nat.reduceAdd] at h1 h2 ⊢
    omega

end GenA2

end RS

end Refined

end LinearQuerySynthesis

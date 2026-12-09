import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ab.PhCFP

set_option autoImplicit false

/-!
Small bit writers: `zP` (`W` zeros, `cbits W 0`), `pbP d c` (`cbits W (2^k)`, `k` at level `c`), `p1P d`
(`cbits W 2`).
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace FrontTwin

namespace PhT

open IBC IBC.LP IBC.LP.TW5

/-- `W` zeros (`W` at level `0`). -/
def zP : LProg := .loop (.var 0) (.out (.lit 0))

/-- The bits of `2^k`, `k` at level `c`, at depth `d`. -/
def pbP (d c : ℕ) : LProg := .loop (.var 0) (.bind .eq (.var d) (.var c) (.out (.var (d + 1))))

/-- The bits of `2`, at depth `d`. -/
def p1P (d : ℕ) : LProg := .loop (.var 0) (.bind .eq (.var d) (.lit 1) (.out (.var (d + 1))))

section Bits

variable {L : List ℤ} {Q : Mem → Prop}

theorem z_pt (hS : StableM Q) {W : ℕ} (hW : L.getD 0 0 = W) (h0 : 0 < L.length) :
    PT zP L Q (encL (cbits W 0)) (2 + W * (2 + 2)) 0 := by
  have h := pt_loop (L := L) (Q := Q) (.var 0) (by simp [Atom.WS]; omega) rfl (C := W)
    (by simp only [Atom.ev]; rw [hW]; simp) hS (body := .out (.lit 0)) (by simp [LProg.WS, Atom.WS])
    (fun _ => [0]) (fun _ => 2) 0 (fun i _ => pt_mono (pt_eq (pt_out (.lit 0) (by simp [Atom.WS])) rfl) le_rfl
      (by simp [Atom.lmax]))
  refine pt_mono (pt_eq h ?_) (by simp) le_rfl
  rw [cbits_zero, flatMap_single_eq]; simp [encL]

theorem pb_pt (hS : StableM Q) {W k : ℕ} (c : ℕ) (hW : L.getD 0 0 = W) (hc : L.getD c 0 = k) (hcL : c < L.length)
    (hk : k < W) :
    PT (pbP L.length c) L Q (encL (cbits W (2 ^ k))) (2 + W * ((1 + 2) + 2)) 1 := by
  have h := pt_loop (L := L) (Q := Q) (.var 0) (by simp [Atom.WS]; omega) rfl (C := W)
    (by simp only [Atom.ev]; rw [hW]; simp) hS (body := .bind .eq (.var L.length) (.var c) (.out (.var (L.length + 1))))
    (by simp [LProg.WS, Atom.WS]; omega)
    (fun i => [((if i = k then 1 else 0 : ℕ) : ℤ)]) (fun _ => 1 + 2) 1 (fun i _ => ?_)
  · refine pt_mono (pt_eq h ?_) (by simp) le_rfl
    rw [cbits_pow W k hk, flatMap_single_eq]; simp [encL]
  · refine pt_bindN .eq (.var L.length) (.var c) (by simp [Atom.WS]) (by simp [Atom.WS]; omega)
      (x := if i = k then 1 else 0) (N := 1)
      (by show Op.app .eq ((L ++ [(i : ℤ)]).getD L.length 0) ((L ++ [(i : ℤ)]).getD c 0) = _
          rw [getD_snoc_eq, getD_append_lt hcL, hc]; exact op_eq_nat i k) (by simp) (by split_ifs <;> omega) ?_
    exact pt_mono (pt_eq (pt_out (.var (L.length + 1)) (by simp [Atom.WS])) (by simp [Atom.ev])) le_rfl
      (by simp [Atom.lmax])

theorem p1_pt (hS : StableM Q) {W : ℕ} (hW : L.getD 0 0 = W) (h0 : 0 < L.length) (h2 : 2 ≤ W) :
    PT (p1P L.length) L Q (encL (cbits W 2)) (2 + W * ((1 + 2) + 2)) 1 := by
  have h := pt_loop (L := L) (Q := Q) (.var 0) (by simp [Atom.WS]; omega) rfl (C := W)
    (by simp only [Atom.ev]; rw [hW]; simp) hS (body := .bind .eq (.var L.length) (.lit 1) (.out (.var (L.length + 1))))
    (by simp [LProg.WS, Atom.WS])
    (fun i => [((if i = 1 then 1 else 0 : ℕ) : ℤ)]) (fun _ => 1 + 2) 1 (fun i _ => ?_)
  · refine pt_mono (pt_eq h ?_) (by simp) le_rfl
    rw [cbits_two W h2, flatMap_single_eq]; simp [encL]
  · refine pt_bindN .eq (.var L.length) (.lit 1) (by simp [Atom.WS]) (by simp [Atom.WS])
      (x := if i = 1 then 1 else 0) (N := 1)
      (by show Op.app .eq ((L ++ [(i : ℤ)]).getD L.length 0) (1 : ℤ) = _
          rw [getD_snoc_eq]; exact op_eq_nat i 1) (by simp) (by split_ifs <;> omega) ?_
    exact pt_mono (pt_eq (pt_out (.var (L.length + 1)) (by simp [Atom.WS])) (by simp [Atom.ev])) le_rfl
      (by simp [Atom.lmax])

end Bits

/-- The fit bound of the patch-bit writer. -/
def nWB (W L s K P : ℕ) : ℕ := 2 * P + (L + 1) * (s + K + 1) + 4 * (s + 1) * (K + 2) + W + 12

def rowOut : LProg :=
  .seq zP (.seq (outHP.call 2 15 [.var 14, .var 12]) (.seq (pbP 15 3) (.seq zP (outHP.call 2 15 [.var 14, .var 12]))))

def rowP : LProg :=
  .bind .add (.var 10) (.lit 1)
    (matP 12 (shiftP (cftP.call 7 12 [.var 11, .var 4, .var 3, .var 0, .var 1, .var 6, .var 7]) 12 1) rowOut)

/-- The arguments of `wbP`. -/
def wbL (W L s K P b aT U aR aD : ℕ) : List ℤ :=
  [(W : ℤ), (L : ℤ), (s : ℤ), (K : ℤ), (P : ℤ), (b : ℤ), (aT : ℤ), (U : ℤ), (aR : ℤ), (aD : ℤ)]

theorem rowOut_pt {Q : Mem → Prop} (hQ : HMono Q) (W L s K P b aT U aR aD j aC : ℕ) (hK : K < W) (l : List ℤ) :
    PT rowOut (wbL W L s K P b aT U aR aD ++ [(j : ℤ)] ++ [((j + 1 : ℕ) : ℤ)] ++
      [(l.length : ℤ), ((aC + l.length : ℕ) : ℤ), (aC : ℤ)]) (fun mm => Q mm ∧ HeapAt mm aC l)
      (encL (cbits W 0) ++ (l ++ (encL (cbits W (2 ^ K)) ++ (encL (cbits W 0) ++ l))))
      ((2 + W * (2 + 2)) + ((7 * l.length + 2) + ((2 + W * ((1 + 2) + 2)) + ((2 + W * (2 + 2)) +
        (7 * l.length + 2))))) 1 := by
  have hS : StableM (fun mm => Q mm ∧ HeapAt mm aC l) := (hmono_and hQ (hmono_heapAt _ _)).stableM
  have hz := z_pt (L := wbL W L s K P b aT U aR aD ++ [(j : ℤ)] ++ [((j + 1 : ℕ) : ℤ)] ++
      [(l.length : ℤ), ((aC + l.length : ℕ) : ℤ), (aC : ℤ)]) hS (W := W) (by simp [wbL]) (by simp)
  have ho := pt_call (L := wbL W L s K P b aT U aR aD ++ [(j : ℤ)] ++ [((j + 1 : ℕ) : ℤ)] ++
      [(l.length : ℤ), ((aC + l.length : ℕ) : ℤ), (aC : ℤ)]) (Q := fun mm => Q mm ∧ HeapAt mm aC l)
    (outH_twin l aC) [.var 14, .var 12] rfl (by simp [wbL, Atom.WS])
    (fun mm hm => ⟨by simp [wbL, argVals, Atom.ev], hm.2⟩) (fun _ _ => rfl)
  have hp := pb_pt (L := wbL W L s K P b aT U aR aD ++ [(j : ℤ)] ++ [((j + 1 : ℕ) : ℤ)] ++
      [(l.length : ℤ), ((aC + l.length : ℕ) : ℤ), (aC : ℤ)]) hS (W := W) (k := K) 3 (by simp [wbL]) (by simp [wbL])
    (by simp) hK
  unfold rowOut
  exact pt_mono (pt_seq hS hz (pt_seq hS ho (pt_seq hS (by simpa [wbL] using hp) (pt_seq hS hz ho)))) le_rfl
    (by simp [argsLmax, Atom.lmax])

theorem encL_append (x y : List ℕ) : encL (x ++ y) = encL x ++ encL y := by simp [encL]

theorem encL_flatMap' {α : Type} (l : List α) (g : α → List ℕ) :
    encL (l.flatMap g) = l.flatMap fun x => encL (g x) := by simp [encL, List.map_flatMap]

/-- The work of one row. -/
def wRow (W L s K j : ℕ) : ℕ :=
  1 + (wCFT (j + 1) W L K + 7 * (cfTab W K L s 0 j).length + ((2 + W * (2 + 2)) +
    ((7 * (cfTab W K L s 0 j).length + 2) + ((2 + W * ((1 + 2) + 2)) + ((2 + W * (2 + 2)) +
      (7 * (cfTab W K L s 0 j).length + 2))))) + 10)

theorem cfTab_length (W K L s P j : ℕ) : (cfTab W K L s P j).length = (L + 1) * W := by
  rw [cfTab, List.length_flatMap]; simp [encL, cbits]

theorem rowP_pt {Q : Mem → Prop} (hQ : HMono Q) (W L s K P b aT U aR aD M j : ℕ) (hj : j < s) (hK : K < W)
    (hPM : P < M) (hKU : K ≤ U + 1) (hQT : ∀ mm, Q mm → HeapAt mm aT (tabL M U)) :
    PT rowP (wbL W L s K P b aT U aR aD ++ [(j : ℤ)]) Q
      (encL (wb1 W (L + 1) K (WiredPhaseGrid.cf K L s P) j)) (wRow W L s K j) (nWB W L s K P).size := by
  have hT := cfTab_length W K L s P j
  have hT0 := cfTab_length W K L s 0 j
  have hn1 : nCFT (j + 1) P K L ≤ (nWB W L s K P).size := by
    unfold nCFT; refine max_le (Nat.size_le_size ?_) (Nat.size_le_size ?_) <;> simp only [nP, n0, nWB] <;> nlinarith
  unfold rowP wRow
  refine pt_bindN .add (.var 10) (.lit 1) (by simp [wbL, Atom.WS]) (by simp [Atom.WS]) (x := j + 1)
    (N := nWB W L s K P) (by simp [wbL, Atom.ev, Op.app]) le_rfl (by unfold nWB; nlinarith) ?_
  refine pt_mono (pt_eq (pt_mat (L := wbL W L s K P b aT U aR aD ++ [(j : ℤ)] ++ [((j + 1 : ℕ) : ℤ)])
    (WB := (2 + W * (2 + 2)) + ((7 * (cfTab W K L s P j).length + 2) + ((2 + W * ((1 + 2) + 2)) +
      ((2 + W * (2 + 2)) + (7 * (cfTab W K L s P j).length + 2))))) (BB := 1) hQ
    (pt_call (L := wbL W L s K P b aT U aR aD ++ [(j : ℤ)] ++ [((j + 1 : ℕ) : ℤ)])
      (cft_pt hQ W K L s P j aT U M hj hK hPM hKU hQT) [.var 11, .var 4, .var 3, .var 0, .var 1, .var 6, .var 7] rfl
      (by simp [wbL, Atom.WS]) (fun mm hm => ⟨by simp [wbL, argVals, Atom.ev], hm⟩) (fun _ _ => rfl))
    (fun aC => rowOut_pt hQ W L s K P b aT U aR aD j aC hK (cfTab W K L s P j))) ?_) ?_ ?_
  · simp only [wb1, encL_append, cfTab, encL_flatMap', List.append_assoc]
  · simp [hT, hT0]
  · simp only [max_le_iff]
    exact ⟨⟨hn1, by simp [argsLmax, Atom.lmax]⟩, Nat.size_pos.2 (by unfold nWB; omega)⟩

def pairP : LProg :=
  .ite (.var 17)
    (.seq (outHP.call 2 18 [.var 13, .var 0]) (.seq (p1P 18) (.seq (pbP 18 5) (outHP.call 2 18 [.var 9, .var 0]))))
    (.seq (pbP 18 5) (.seq (outHP.call 2 18 [.var 9, .var 0]) (.seq (p1P 18) (outHP.call 2 18 [.var 13, .var 0]))))

def stepP : LProg :=
  .bind .mod (.var 14) (.var 11) (.bind .div (.var 15) (.lit 2) (.bind .mod (.var 15) (.lit 2)
    (.ite (.var 16) pairP (.ite (.var 17) zP (pbP 18 5)))))

/-- The arguments of the chain-entry bits. -/
def stL (W L s K P b aT U aR aD p : ℕ) : List ℤ :=
  wbL W L s K P b aT U aR aD ++ [((K + 1 : ℕ) : ℤ)] ++ [((2 * (K + 1) : ℕ) : ℤ)] ++ [((s * (2 * (K + 1)) : ℕ) : ℤ)] ++
    [((aR + W : ℕ) : ℤ)] ++ [(p : ℤ)]

theorem stepP_pt {Q : Mem → Prop} (hQ : HMono Q) (W L s K P b aT U aR aD p : ℕ) (wr wi : ℤ) (hb : b < W)
    (h2 : 2 ≤ W) (hp : p < s * (2 * (K + 1)))
    (hQR : ∀ mm, Q mm → HeapAt mm aR (encL (cbits W wr ++ cbits W wi)))
    (hQD : ∀ mm, Q mm → HeapAt mm aD (encL (cbits W (wr - 2 ^ b)))) :
    PT stepP (stL W L s K P b aT U aR aD p) Q (encL (wb3 W K b wr wi p))
      (1 + (1 + (1 + (1 + (1 + (40 * W + 20)))))) (nWB W L s K P).size := by
  have hS : StableM Q := hQ.stableM
  have hN : (nWB W L s K P).size ≤ (nWB W L s K P).size := le_rfl
  have h1N : 1 ≤ (nWB W L s K P).size := Nat.size_pos.2 (by unfold nWB; omega)
  have hT0 : 0 < 2 * (K + 1) := by omega
  have hq := Nat.mod_lt p hT0
  have hsT : s * (2 * (K + 1)) ≤ nWB W L s K P := by unfold nWB; nlinarith
  have hTN : 2 * (K + 1) ≤ nWB W L s K P := by unfold nWB; nlinarith
  have hl : (encL (cbits W wr)).length = W := by simp [encL, cbits]
  have hWI : ∀ mm, Q mm → HeapAt mm (aR + W) (encL (cbits W wi)) := fun mm hm => by
    have := heapAt_drop (l₁ := encL (cbits W wr)) (l₂ := encL (cbits W wi)) (by rw [← encL_append]; exact hQR mm hm)
    rwa [hl] at this
  set L18 := stL W L s K P b aT U aR aD p ++ [((p % (2 * (K + 1)) : ℕ) : ℤ)] ++
    [((p % (2 * (K + 1)) / 2 : ℕ) : ℤ)] ++ [((p % (2 * (K + 1)) % 2 : ℕ) : ℤ)] with hL18
  have hlen : L18.length = 18 := by simp [hL18, stL, wbL]
  have hwi := pt_call (L := L18) (Q := Q) (outH_twin (encL (cbits W wi)) (aR + W)) [.var 13, .var 0] rfl
    (by simp [hlen, Atom.WS]) (fun mm hm => ⟨by simp [hL18, stL, wbL, argVals, Atom.ev, encL, cbits], hWI mm hm⟩)
    (fun _ _ => rfl)
  have hd := pt_call (L := L18) (Q := Q) (outH_twin (encL (cbits W (wr - 2 ^ b))) aD) [.var 9, .var 0] rfl
    (by simp [hlen, Atom.WS]) (fun mm hm => ⟨by simp [hL18, stL, wbL, argVals, Atom.ev, encL, cbits], hQD mm hm⟩)
    (fun _ _ => rfl)
  have htwo := p1_pt (L := L18) hS (W := W) (by simp [hL18, stL, wbL]) (by omega) h2
  have hpb := pb_pt (L := L18) hS (W := W) (k := b) 5 (by simp [hL18, stL, wbL]) (by simp [hL18, stL, wbL])
    (by omega) hb
  have hz := z_pt (L := L18) hS (W := W) (by simp [hL18, stL, wbL]) (by omega)
  rw [hlen] at htwo hpb hwi hd
  have hlW : (encL (cbits W wi)).length = W ∧ (encL (cbits W (wr - 2 ^ b))).length = W := by simp [encL, cbits]
  unfold stepP
  refine pt_bindN .mod (.var 14) (.var 11) (by simp [stL, wbL, Atom.WS]) (by simp [stL, wbL, Atom.WS])
    (x := p % (2 * (K + 1))) (N := nWB W L s K P) (by simp [stL, wbL, Atom.ev, Op.app]) hN (by omega) ?_
  refine pt_bindN .div (.var 15) (.lit 2) (by simp [stL, wbL, Atom.WS]) (by simp [Atom.WS])
    (x := p % (2 * (K + 1)) / 2) (N := nWB W L s K P) (by simp [stL, wbL, Atom.ev, Op.app]) hN (by omega) ?_
  refine pt_bindN .mod (.var 15) (.lit 2) (by simp [stL, wbL, Atom.WS]) (by simp [Atom.WS])
    (x := p % (2 * (K + 1)) % 2) (N := nWB W L s K P) (by simp [stL, wbL, Atom.ev, Op.app]) hN (by omega) ?_
  rw [← hL18]
  have hA := pt_seq hS hwi (pt_seq hS htwo (pt_seq hS hpb hd))
  have hB := pt_seq hS hpb (pt_seq hS hd (pt_seq hS htwo hwi))
  have hwb : encL (wb3 W K b wr wi p) = if p % (2 * (K + 1)) / 2 = 0 then
      (if p % (2 * (K + 1)) % 2 = 0 then encL (cbits W (2 ^ b)) else encL (cbits W 0)) else
      if p % (2 * (K + 1)) % 2 = 0 then encL (cbits W (2 ^ b)) ++ (encL (cbits W (wr - 2 ^ b)) ++
        (encL (cbits W 2) ++ encL (cbits W wi))) else encL (cbits W wi) ++ (encL (cbits W 2) ++
        (encL (cbits W (2 ^ b)) ++ encL (cbits W (wr - 2 ^ b)))) := by
    unfold wb3; split_ifs <;> simp [encL_append]
  rw [hwb]
  by_cases hh : p % (2 * (K + 1)) / 2 = 0
  · rw [ite_eq_left hh]
    apply pt_iteF (.var 16)
    · simp [hlen, Atom.WS]
    · simp [hL18, stL, wbL, Atom.ev, hh]
    · by_cases hr : p % (2 * (K + 1)) % 2 = 0
      · rw [ite_eq_left hr]
        apply pt_iteF (.var 17)
        · simp [hlen, Atom.WS]
        · simp [hL18, stL, wbL, Atom.ev, hr]
        · exact pt_mono hpb (by omega) (by omega)
        · exact hz.ws
      · rw [ite_eq_right hr]
        apply pt_iteT (.var 17)
        · simp [hlen, Atom.WS]
        · show ((p % (2 * (K + 1)) % 2 : ℕ) : ℤ) ≠ 0; exact_mod_cast hr
        · exact pt_mono hz (by omega) (by omega)
        · exact hpb.ws
    · exact ⟨by simp [hlen, Atom.WS], hA.ws, hB.ws⟩
  · rw [ite_eq_right hh]
    apply pt_iteT (.var 16)
    · simp [hlen, Atom.WS]
    · show ((p % (2 * (K + 1)) / 2 : ℕ) : ℤ) ≠ 0; exact_mod_cast hh
    · unfold pairP
      by_cases hr : p % (2 * (K + 1)) % 2 = 0
      · rw [ite_eq_left hr]
        apply pt_iteF (.var 17)
        · simp [hlen, Atom.WS]
        · simp [hL18, stL, wbL, Atom.ev, hr]
        · exact pt_mono hB (by simp only [hlW]; omega) (by simp [argsLmax, Atom.lmax]; omega)
        · exact hA.ws
      · rw [ite_eq_right hr]
        apply pt_iteT (.var 17)
        · simp [hlen, Atom.WS]
        · show ((p % (2 * (K + 1)) % 2 : ℕ) : ℤ) ≠ 0; exact_mod_cast hr
        · exact pt_mono hA (by simp only [hlW]; omega) (by simp [argsLmax, Atom.lmax]; omega)
        · exact hB.ws
    · exact ⟨by simp [hlen, Atom.WS], hz.ws, hpb.ws⟩

def twosP : LProg := .bind .mul (.var 2) (.var 3) (.loop (.var 10) (p1P 12))

def stepsP : LProg :=
  .bind .add (.var 3) (.lit 1) (.bind .mul (.lit 2) (.var 10) (.bind .mul (.var 2) (.var 11)
    (.bind .add (.var 8) (.var 0) (.loop (.var 12) stepP))))

/-- **The patch bits of the phase program** (parameters `[W, L, s, K, P, b, aT, U, aR, aD]`). -/
def wbP : LProg := .seq (outs [al 0, al 1]) (.seq (.loop (.var 2) rowP) (.seq twosP stepsP))

/-- The work of `wbP`. -/
def wWB (W L s K : ℕ) : ℕ := 2 * 2 + ((2 + ∑ j ∈ Finset.range s, (wRow W L s K j + 2)) +
  ((1 + (2 + ∑ _p ∈ Finset.range (s * K), ((2 + W * ((1 + 2) + 2)) + 2))) +
   (1 + (1 + (1 + (1 + (2 + ∑ _p ∈ Finset.range (s * (2 * (K + 1))),
     ((1 + (1 + (1 + (1 + (1 + (40 * W + 20)))))) + 2))))))))

theorem wb_pt {Q : Mem → Prop} (hQ : HMono Q) (W L s K P b aT U aR aD M : ℕ) (wr wi : ℤ) (hK : K < W)
    (hb : b < W) (h2 : 2 ≤ W) (hPM : P < M) (hKU : K ≤ U + 1)
    (hQT : ∀ mm, Q mm → HeapAt mm aT (tabL M U))
    (hQR : ∀ mm, Q mm → HeapAt mm aR (encL (cbits W wr ++ cbits W wi)))
    (hQD : ∀ mm, Q mm → HeapAt mm aD (encL (cbits W (wr - 2 ^ b)))) :
    PT wbP (wbL W L s K P b aT U aR aD) Q
      (encL (wbits W (phW (L + 1) s K b (WiredPhaseGrid.cf K L s P) wr wi))) (wWB W L s K) (nWB W L s K P).size := by
  have hS : StableM Q := hQ.stableM
  have hN : (nWB W L s K P).size ≤ (nWB W L s K P).size := le_rfl
  have h1N : 1 ≤ (nWB W L s K P).size := Nat.size_pos.2 (by unfold nWB; omega)
  have hsK : s * K ≤ nWB W L s K P := by unfold nWB; nlinarith
  have hsT : s * (2 * (K + 1)) ≤ nWB W L s K P := by unfold nWB; nlinarith
  have h01 : PT (outs [al 0, al 1]) (wbL W L s K P b aT U aR aD) Q [0, 1] (2 * 2) (nWB W L s K P).size :=
    pt_mono (pt_eq (pt_outs _ (by simp [Atom.WS])) (by simp [Atom.ev])) le_rfl (by simp [argsLmax, Atom.lmax]; omega)
  have hrows := pt_loop (L := wbL W L s K P b aT U aR aD) (Q := Q) (.var 2) (by simp [wbL, Atom.WS]) rfl (C := s)
    (by simp [wbL, Atom.ev]) hS (body := rowP)
    (by simpa [wbL] using (rowP_pt (Q := Q) hQ W L 1 K P b aT U aR aD M 0 (by norm_num) hK hPM hKU hQT).ws)
    (fun j => encL (wb1 W (L + 1) K (WiredPhaseGrid.cf K L s P) j)) (fun j => wRow W L s K j)
    (nWB W L s K P).size (fun j hj => rowP_pt hQ W L s K P b aT U aR aD M j hj hK hPM hKU hQT)
  have htwos : PT twosP (wbL W L s K P b aT U aR aD) Q ((List.range (s * K)).flatMap fun _ => encL (cbits W 2))
      (1 + (2 + ∑ _p ∈ Finset.range (s * K), ((2 + W * ((1 + 2) + 2)) + 2))) (nWB W L s K P).size := by
    unfold twosP
    refine pt_bindN .mul (.var 2) (.var 3) (by simp [wbL, Atom.WS]) (by simp [wbL, Atom.WS]) (x := s * K)
      (N := nWB W L s K P) (by simp [wbL, Atom.ev, Op.app]) hN hsK ?_
    refine pt_loop (.var 10) (by simp [wbL, Atom.WS]) rfl (C := s * K) (by simp [wbL, Atom.ev]) hS
      (by simp [p1P, wbL, LProg.WS, Atom.WS]) _ _ _ (fun p _ => ?_)
    exact pt_mono (p1_pt (L := wbL W L s K P b aT U aR aD ++ [((s * K : ℕ) : ℤ)] ++ [(p : ℤ)]) hS (W := W)
      (by simp [wbL]) (by simp) h2) le_rfl h1N
  have hsteps : PT stepsP (wbL W L s K P b aT U aR aD) Q
      ((List.range (s * (2 * (K + 1)))).flatMap fun p => encL (wb3 W K b wr wi p))
      (1 + (1 + (1 + (1 + (2 + ∑ _p ∈ Finset.range (s * (2 * (K + 1))),
        ((1 + (1 + (1 + (1 + (1 + (40 * W + 20)))))) + 2)))))) (nWB W L s K P).size := by
    unfold stepsP
    refine pt_bindN .add (.var 3) (.lit 1) (by simp [wbL, Atom.WS]) (by simp [Atom.WS]) (x := K + 1)
      (N := nWB W L s K P) (by simp [wbL, Atom.ev, Op.app]) hN (by unfold nWB; nlinarith) ?_
    refine pt_bindN .mul (.lit 2) (.var 10) (by simp [Atom.WS]) (by simp [wbL, Atom.WS]) (x := 2 * (K + 1))
      (N := nWB W L s K P) (by simp [wbL, Atom.ev, Op.app]) hN (by unfold nWB; nlinarith) ?_
    refine pt_bindN .mul (.var 2) (.var 11) (by simp [wbL, Atom.WS]) (by simp [wbL, Atom.WS])
      (x := s * (2 * (K + 1))) (N := nWB W L s K P) (by simp [wbL, Atom.ev, Op.app]) hN hsT ?_
    refine pt_bindH .add (.var 8) (.var 0) (by simp [wbL, Atom.WS]) (by simp [wbL, Atom.WS]) (x := aR + W)
      (by simp [wbL, Atom.ev, Op.app]) (fun mm hm => by have := (hQR mm hm).1; simp [encL, cbits] at this; omega) ?_
    refine pt_loop (.var 12) (by simp [wbL, Atom.WS]) rfl (C := s * (2 * (K + 1)))
      (by show (((s * (2 * (K + 1)) : ℕ) : ℤ)).toNat = _; exact Int.toNat_natCast _) hS
      (by simpa [stL, wbL] using (stepP_pt (Q := Q) hQ W L 1 K P b aT U aR aD 0 wr wi hb h2 (by omega) hQR hQD).ws)
      _ _ _ (fun p hp => ?_)
    exact stepP_pt hQ W L s K P b aT U aR aD p wr wi hb h2 hp hQR hQD
  unfold wbP
  refine pt_mono (pt_eq (pt_seq hS h01 (pt_seq hS hrows (pt_seq hS htwos hsteps))) ?_) le_rfl (by simp)
  rw [wbits_phW]
  simp only [encL_append, encL_flatMap']
  simp [encL]

end PhT

end FrontTwin

end RandomSubcubic

end LinearQuerySynthesis

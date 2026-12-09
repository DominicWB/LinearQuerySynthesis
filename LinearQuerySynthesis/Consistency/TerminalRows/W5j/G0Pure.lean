import LinearQuerySynthesis.Consistency.TerminalRows.W5j.G0Defs
set_option autoImplicit false

/-!
The bridges between the package's word compiler (`SLC.letsProg`, `SLC.comp`, `wcirc`, `wout`) and
the LX compiler (`Refined.LX.lletsProg`, `lcomp`, `lwcirc`, `lwout`), the naturality of the word
compiler under renumbering (`comp_eq_reloc`), and the output wires of the multiplexer, of
`SelectArray.select` and of `RecordTerminalTable.emit`.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace GateTwin

open SLC

/-! ## Bridges -/

theorem lletsComp_map_e : ∀ (es : List WExp) (env : ℕ → ℕ) (t n : ℕ),
    Refined.LX.lletsComp (es.map Refined.LX.LE.e) env t n =
      ((letsComp es env t n).1.map Refined.LX.LIns.w, (letsComp es env t n).2)
  | [], _, _, _ => rfl
  | e :: es, env, t, n => by
    simp only [List.map_cons, Refined.LX.lletsComp, letsComp, Refined.LX.LE.comp, List.length_map,
      lletsComp_map_e es, List.map_append]

theorem lletsProg_map_e (n : ℕ) (es : List WExp) :
    Refined.LX.lletsProg n (es.map Refined.LX.LE.e) = (letsProg n es).map Refined.LX.LIns.w := by
  simp only [Refined.LX.lletsProg, letsProg, lletsComp_map_e]

theorem lletsReg_map_e (n : ℕ) (es : List WExp) :
    Refined.LX.lletsReg n (es.map Refined.LX.LE.e) = letsReg n es := by
  funext u
  simp only [Refined.LX.lletsReg, letsReg, lletsComp_map_e]

theorem lletsOK_map_e (es : List WExp) (n : ℕ) :
    Refined.LX.LLetsOK (es.map Refined.LX.LE.e) n ↔ LetsOK es n := by
  constructor
  · intro h j hj
    have := h j (by simpa using hj)
    simpa [Refined.LX.LE.VarsLt] using this
  · intro h j hj
    have hj' : j < es.length := by simpa using hj
    simpa [Refined.LX.LE.VarsLt] using h j hj'

theorem lcomp_map_w_aux (W z0 z1 : ℕ) : ∀ (prog : List WIns) (k : ℕ) (R : ℕ → List ℕ) (n : ℕ),
    Refined.LX.lcomp W z0 z1 k R n (prog.map Refined.LX.LIns.w) = SLC.comp W z0 z1 k R n prog
  | [], _, _, _ => rfl
  | ins :: is, k, R, n => by
    simp only [List.map_cons, Refined.LX.lcomp, SLC.comp, Refined.LX.lcompIns, lcomp_map_w_aux W z0 z1 is]

theorem lcomp_map_w : type_of% @_root_.LinearQuerySynthesis.RandomSubcubic.GateTwin.lcomp_map_w_aux :=
  @_root_.LinearQuerySynthesis.RandomSubcubic.GateTwin.lcomp_map_w_aux

theorem lwcirc_map_w (W n : ℕ) (prog : List WIns) :
    Refined.LX.lwcirc W n (prog.map Refined.LX.LIns.w) = wcirc W n prog := by
  simp only [Refined.LX.lwcirc, wcirc, lcomp_map_w]

theorem lwout_map_w (W n : ℕ) (prog : List WIns) :
    Refined.LX.lwout W n (prog.map Refined.LX.LIns.w) = wout W n prog := by
  funext j
  simp only [Refined.LX.lwout, wout, lcomp_map_w]

/-! ## Naturality of the word compiler -/

section Nat

variable (σ : ℕ → ℕ)

/-- `σ` maps the new wires `k' + t` to `k + t`. -/
def Sh (k' k : ℕ) : Prop := ∀ t, σ (k' + t) = k + t

variable {σ}

theorem Sh.base {k' k : ℕ} (h : Sh σ k' k) : σ k' = k := by simpa using h 0

theorem Sh.add {k' k : ℕ} (h : Sh σ k' k) (a : ℕ) : Sh σ (k' + a) (k + a) := fun t => by
  rw [Nat.add_assoc, h, Nat.add_assoc]

theorem Sh.at {k' k : ℕ} (h : Sh σ k' k) (a : ℕ) : σ (k' + a) = k + a := h a

theorem range'_map {k' k : ℕ} (h : Sh σ k' k) (n : ℕ) : (List.range' k' n).map σ = List.range' k n := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_range', Nat.one_mul]
  exact h i

theorem natG_map : ∀ (W m : ℕ), (natG W m).map (Gt.reloc σ) = natG W m
  | 0, _ => rfl
  | W + 1, m => by simp only [natG, List.map_cons, Gt.reloc, natG_map W (m / 2)]

theorem addW_map : ∀ (as bs : List ℕ) (c k' k : ℕ), Sh σ k' k →
    (addW k' as bs c).map (Gt.reloc σ) = addW k (as.map σ) (bs.map σ) (σ c)
  | a :: as, b :: bs, c, k', k, h => by
    simp only [addW, List.map_cons, List.map_append, fullAdd, List.map_nil, Gt.reloc, h.base, h.at 2,
      h.at 3, addW_map as bs (k' + 4) (k' + 5) (k + 5) (h.add 5), h.at 4]
  | [], _, _, _, _, _ => by simp [addW]
  | _ :: _, [], _, _, _, _ => by simp [addW]

theorem addSum_map : ∀ (as bs : List ℕ) (c k' k : ℕ), Sh σ k' k →
    (addSum k' as bs c).map σ = addSum k (as.map σ) (bs.map σ) (σ c)
  | a :: as, b :: bs, c, k', k, h => by
    simp only [addSum, List.map_cons, h.at 1, addSum_map as bs (k' + 4) (k' + 5) (k + 5) (h.add 5), h.at 4]
  | [], _, _, _, _, _ => by simp [addSum]
  | _ :: _, [], _, _, _, _ => by simp [addSum]

theorem notW_map : ∀ (as : List ℕ) (k' k : ℕ), (notW k' as).map (Gt.reloc σ) = notW k (as.map σ)
  | [], _, _ => rfl
  | a :: as, k', k => by simp only [notW, List.map_cons, Gt.reloc, notW_map as (k' + 1) (k + 1)]

theorem subG_map (as bs : List ℕ) (z1 : ℕ) {k' k : ℕ} (h : Sh σ k' k) :
    (subG k' as bs z1).map (Gt.reloc σ) = subG k (as.map σ) (bs.map σ) (σ z1) := by
  simp only [subG, List.map_append, notW_map bs k' k, List.length_map,
    addW_map as _ z1 _ _ (h.add bs.length), range'_map h]

theorem subOut_map (as bs : List ℕ) (z1 : ℕ) {k' k : ℕ} (h : Sh σ k' k) :
    (subOut k' as bs z1).map σ = subOut k (as.map σ) (bs.map σ) (σ z1) := by
  simp only [subOut, List.length_map, addSum_map as _ z1 _ _ (h.add bs.length), range'_map h]

theorem andG_map (b : ℕ) (as : List ℕ) : (andG b as).map (Gt.reloc σ) = andG (σ b) (as.map σ) := by
  simp [andG, Gt.reloc]

theorem mulStep_map (W z0 : ℕ) (as acc : List ℕ) (j b : ℕ) {k' k : ℕ} (h : Sh σ k' k) :
    (mulStep W z0 as k' acc j b).1.map (Gt.reloc σ) = (mulStep W (σ z0) (as.map σ) k (acc.map σ) j (σ b)).1 ∧
      (mulStep W z0 as k' acc j b).2.map σ = (mulStep W (σ z0) (as.map σ) k (acc.map σ) j (σ b)).2 := by
  have e : (List.replicate j z0 ++ List.range' k' (W - j)).map σ =
      List.replicate j (σ z0) ++ List.range' k (W - j) := by
    simp [List.map_replicate, range'_map h]
  constructor
  · simp only [mulStep, List.map_append, andG_map, List.map_take,
      addW_map acc _ z0 _ _ (h.add (W - j)), e]
  · simp only [mulStep, addSum_map acc _ z0 _ _ (h.add (W - j)), e]

theorem mulAux_map (W z0 : ℕ) (as : List ℕ) : ∀ (bs : List ℕ) (k' k : ℕ) (acc : List ℕ) (j : ℕ),
    Sh σ k' k →
    (mulAux W z0 as k' acc j bs).1.map (Gt.reloc σ) = (mulAux W (σ z0) (as.map σ) k (acc.map σ) j (bs.map σ)).1 ∧
      (mulAux W z0 as k' acc j bs).2.map σ = (mulAux W (σ z0) (as.map σ) k (acc.map σ) j (bs.map σ)).2
  | [], _, _, _, _, _ => by simp [mulAux]
  | b :: bs, k', k, acc, j, h => by
    obtain ⟨e1, e2⟩ := mulStep_map W z0 as acc j b h
    have hl : (mulStep W (σ z0) (as.map σ) k (acc.map σ) j (σ b)).1.length =
        (mulStep W z0 as k' acc j b).1.length := by rw [← e1, List.length_map]
    have ih := mulAux_map W z0 as bs (k' + (mulStep W z0 as k' acc j b).1.length)
      (k + (mulStep W z0 as k' acc j b).1.length) (mulStep W z0 as k' acc j b).2 (j + 1)
      (h.add _)
    simp only [mulAux, List.map_cons, List.map_append, e1, hl, ← e2]
    exact ⟨by rw [ih.1], ih.2⟩

theorem mulG_map (W z0 : ℕ) (as bs : List ℕ) {k' k : ℕ} (h : Sh σ k' k) :
    (mulG W z0 k' as bs).1.map (Gt.reloc σ) = (mulG W (σ z0) k (as.map σ) (bs.map σ)).1 ∧
      (mulG W z0 k' as bs).2.map σ = (mulG W (σ z0) k (as.map σ) (bs.map σ)).2 := by
  have := mulAux_map W z0 as bs k' k (List.replicate W z0) 0 h
  simpa [mulG, List.map_replicate] using this

theorem sarW_map (as : List ℕ) (c : ℕ) : (sarW as c).map σ = sarW (as.map σ) c := by
  cases as with
  | nil => simp [sarW]
  | cons a0 as0 =>
    have h : a0 :: as0 ≠ [] := List.cons_ne_nil _ _
    generalize a0 :: as0 = as at h ⊢
    have ht : topW (as.map σ) = σ (topW as) := by
      have hl : as.length - 1 < as.length := by
        have := List.length_pos_of_ne_nil h; omega
      simp only [topW, List.length_map, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem hl, Option.map_some, Option.getD_some]
    simp only [sarW, ht, List.map_drop, List.map_append, List.map_replicate]

theorem compIns_map (W z0 z1 n : ℕ) {k' k : ℕ} (h : Sh σ k' k) (R R' : ℕ → List ℕ)
    (hR : ∀ i < n, R i = (R' i).map σ) (ins : WIns) (hr : ins.Reads n) :
    (compIns W (σ z0) (σ z1) k R ins).1 = (compIns W z0 z1 k' R' ins).1.map (Gt.reloc σ) ∧
      (compIns W (σ z0) (σ z1) k R ins).2 = (compIns W z0 z1 k' R' ins).2.map σ := by
  cases ins with
  | cst c => exact ⟨(natG_map W _).symm, (range'_map h W).symm⟩
  | add i j =>
    obtain ⟨hi, hj⟩ := hr
    simp only [compIns, hR i hi, hR j hj]
    exact ⟨(addW_map _ _ z0 k' k h).symm, (addSum_map _ _ z0 k' k h).symm⟩
  | sub i j =>
    obtain ⟨hi, hj⟩ := hr
    simp only [compIns, hR i hi, hR j hj]
    exact ⟨(subG_map _ _ z1 h).symm, (subOut_map _ _ z1 h).symm⟩
  | mul i j =>
    obtain ⟨hi, hj⟩ := hr
    simp only [compIns, hR i hi, hR j hj]
    obtain ⟨e1, e2⟩ := mulG_map W z0 (R' i) (R' j) h
    exact ⟨e1.symm, e2.symm⟩
  | sar i c =>
    have hi : i < n := hr
    simp only [compIns, hR i hi]
    exact ⟨rfl, (sarW_map _ c).symm⟩

theorem wwf_cons {n : ℕ} {ins : WIns} {is : List WIns} (h : WWF n (ins :: is)) :
    ins.Reads n ∧ WWF (n + 1) is := by
  refine ⟨h 0 (by simp), fun j hj => ?_⟩
  have := h (j + 1) (by simp; omega)
  simpa [Nat.add_assoc, Nat.add_comm 1 j] using this

theorem comp_map (W z0 z1 : ℕ) : ∀ (prog : List WIns) (k' k : ℕ) (R R' : ℕ → List ℕ) (n : ℕ),
    Sh σ k' k → WWF n prog → (∀ i < n, R i = (R' i).map σ) →
    (SLC.comp W (σ z0) (σ z1) k R n prog).1 = (SLC.comp W z0 z1 k' R' n prog).1.map (Gt.reloc σ) ∧
      ∀ j < n + prog.length,
        (SLC.comp W (σ z0) (σ z1) k R n prog).2 j = ((SLC.comp W z0 z1 k' R' n prog).2 j).map σ
  | [], _, _, R, R', n, _, _, hR => ⟨rfl, fun j hj => hR j (by simpa using hj)⟩
  | ins :: is, k', k, R, R', n, h, hw, hR => by
    obtain ⟨hr, hw'⟩ := wwf_cons hw
    obtain ⟨e1, e2⟩ := compIns_map W z0 z1 n h R R' hR ins hr
    have hl : (compIns W (σ z0) (σ z1) k R ins).1.length = (compIns W z0 z1 k' R' ins).1.length := by
      rw [e1, List.length_map]
    have hR' : ∀ i < n + 1, Function.update R n (compIns W (σ z0) (σ z1) k R ins).2 i =
        (Function.update R' n (compIns W z0 z1 k' R' ins).2 i).map σ := by
      intro i hi
      by_cases hin : i = n
      · subst hin; simp [e2]
      · simp only [Function.update_of_ne hin]; exact hR i (by omega)
    have ih := comp_map W z0 z1 is (k' + (compIns W z0 z1 k' R' ins).1.length)
      (k + (compIns W z0 z1 k' R' ins).1.length) _ _ (n + 1) (h.add _) hw' hR'
    simp only [SLC.comp, e1, List.length_map, List.map_append]
    refine ⟨by rw [ih.1], fun j hj => ih.2 j (by simp at hj; omega)⟩

/-- The `j`-th cell of the concatenated words, each of width `W`. -/
theorem flat_getD (W : ℕ) (R : ℕ → List ℕ) : ∀ n : ℕ, (∀ i < n, (R i).length = W) →
    ((List.range n).flatMap R).length = n * W ∧
      ∀ i < n, ∀ b < W, ((List.range n).flatMap R).getD (i * W + b) 0 = (R i).getD b 0
  | 0, _ => by simp
  | n + 1, hR => by
    obtain ⟨hl, hg⟩ := flat_getD W R n (fun i hi => hR i (by omega))
    have hn := hR n (by omega)
    rw [List.range_succ, List.flatMap_append]
    refine ⟨by simp [hl, hn, Nat.succ_mul], fun i hi b hb => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
    · have hlt : i * W + b < ((List.range n).flatMap R).length := by
        rw [hl]; calc i * W + b < i * W + W := by omega
          _ = (i + 1) * W := by ring
          _ ≤ n * W := Nat.mul_le_mul_right _ hi
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt, ← List.getD_eq_getElem?_getD,
        hg i hi b hb]
    · subst hi
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hl]
      simp [List.getD_eq_getElem?_getD]

theorem comp_eq_reloc {W n k z0 z1 : ℕ} {R : ℕ → List ℕ} {prog : List WIns}
    (hR : ∀ i < n, (R i).length = W) (hwf : WWF n prog) :
    (SLC.comp W z0 z1 k R n prog).1 =
        ((wcirc W n prog).drop 2).map (Gt.reloc (relocT (srcTab n R z0 z1) k)) ∧
      ∀ j < n + prog.length,
        (SLC.comp W z0 z1 k R n prog).2 j = (wout W n prog j).map (relocT (srcTab n R z0 z1) k) := by
  set σ := relocT (srcTab n R z0 z1) k with hσ
  obtain ⟨hl, hg⟩ := flat_getD W R n hR
  have htl : (srcTab n R z0 z1).length = n * W + 2 := by simp [srcTab, hl]
  have hlt : ∀ t, t < n * W + 2 → σ t = (srcTab n R z0 z1).getD t 0 := by
    intro t ht
    simp only [hσ, relocT]
    rw [relocS_lt (by omega)]
  have hz0 : σ (n * W) = z0 := by
    rw [hlt _ (by omega), srcTab, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
    simp [hl]
  have hz1 : σ (n * W + 1) = z1 := by
    rw [hlt _ (by omega), srcTab, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
    simp [hl]
  have hsh : Sh σ (n * W + 2) k := by
    intro t
    simp only [hσ, relocT, relocS, htl]
    rw [ite_eq_right_iff.2 (fun h => absurd h (by omega))]
    omega
  have hRw : ∀ i < n, R i = (inWords W i).map σ := by
    intro i hi
    apply List.ext_getElem (by simp [inWords, hR i hi])
    intro b h1 h2
    have hb : b < W := by rw [hR i hi] at h1; exact h1
    simp only [inWords, List.getElem_map, List.getElem_range', Nat.one_mul]
    rw [hlt _ (by
      calc i * W + b < i * W + W := by omega
        _ = (i + 1) * W := by ring
        _ ≤ n * W := Nat.mul_le_mul_right _ hi
        _ ≤ n * W + 2 := by omega)]
    rw [srcTab, List.getD_eq_getElem?_getD, List.getElem?_append_left (by
      rw [hl]; calc i * W + b < i * W + W := by omega
        _ = (i + 1) * W := by ring
        _ ≤ n * W := Nat.mul_le_mul_right _ hi), ← List.getD_eq_getElem?_getD, hg i hi b hb,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some]
  have key := comp_map (σ := σ) W (n * W) (n * W + 1) prog (n * W + 2) k R (inWords W) n hsh hwf hRw
  rw [hz0, hz1] at key
  refine ⟨?_, fun j hj => ?_⟩
  · rw [key.1]; simp [wcirc]
  · rw [key.2 j hj]; rfl

end Nat

/-! ## Multiplexers, selection, tables -/

theorem muxOut_eq : ∀ (k : ℕ) (xs ys : List ℕ), xs.length = ys.length →
    muxOut k xs ys = (List.range xs.length).map fun i => k + 2 + 3 * i
  | k, x :: xs, y :: ys, h => by
    rw [muxOut, muxOut_eq (k + 3) xs ys (by simpa using h), List.length_cons, List.range_succ_eq_map]
    simp only [List.map_cons, List.map_map]
    congr 1
    apply List.map_congr_left
    intro i _
    simp only [Function.comp]; omega
  | _, [], [], _ => by simp [muxOut]
  | _, [], _ :: _, h => by simp at h
  | _, _ :: _, [], h => by simp at h

theorem select_next_out (base w : ℕ) (fb : List ℕ) (cs : List SelectArray.Candidate)
    (hfb : fb.length = w) (hc : ∀ c ∈ cs, c.bits.length = w) :
    (SelectArray.select base fb cs).next = base + 3 * w * cs.length ∧
      (SelectArray.select base fb cs).out =
        if cs = [] then fb else (List.range w).map fun i => base + 3 * w * (cs.length - 1) + 2 + 3 * i := by
  induction cs with
  | nil => simp [SelectArray.select]
  | cons c cs ih =>
    obtain ⟨h1, h2⟩ := ih (fun c' hc' => hc c' (by simp [hc']))
    have hcw := hc c (by simp)
    have hol : (SelectArray.select base fb cs).out.length = w := by
      rw [h2]; split_ifs <;> simp [hfb]
    simp only [SelectArray.select, SelectArray.extend, h1, hcw, List.length_cons, reduceCtorEq,
      ite_false]
    refine ⟨by ring, ?_⟩
    rw [muxOut_eq _ _ _ (by rw [hcw, hol]), hcw]
    simp only [Nat.add_sub_cancel]

theorem emit_len (b w : ℕ) : ∀ (as : List ℕ) (row : ℕ → List ℕ), (∀ i < 2 ^ as.length, (row i).length = w) →
    (RecordTerminalTable.emit b row as).code.length = 3 * w * (2 ^ as.length - 1) ∧
      (RecordTerminalTable.emit b row as).out.length = w := by
  intro as
  induction as generalizing b with
  | nil => intro row hrow; simp [RecordTerminalTable.emit, hrow 0 (by simp)]
  | cons z zs ih =>
    intro row hrow
    have hp : 2 ^ (zs.length + 1) = 2 * 2 ^ zs.length := by ring
    have he := ih b (fun i => row (2 * i)) (fun i hi => hrow _ (by simp [hp]; omega))
    have ho := ih (b + (RecordTerminalTable.emit b (fun i => row (2 * i)) zs).code.length)
      (fun i => row (2 * i + 1)) (fun i hi => hrow _ (by simp [hp]; omega))
    simp only [RecordTerminalTable.emit, List.length_append, List.length_cons]
    rw [he.1] at ho ⊢
    rw [muxW_length _ _ _ _ (by rw [ho.2, he.2]), muxOut_eq _ _ _ (by rw [ho.2, he.2]), ho.1,
      ho.2, hp]
    have h1 : 1 ≤ 2 ^ zs.length := Nat.one_le_two_pow
    refine ⟨?_, by simp⟩
    zify [h1, (by omega : 1 ≤ 2 * 2 ^ zs.length)]
    ring

theorem table_out (b w : ℕ) (row : ℕ → List ℕ) (as : List ℕ)
    (hrow : ∀ i < 2 ^ as.length, (row i).length = w) :
    (RecordTerminalTable.emit b row as).out =
      if as = [] then row 0 else (List.range w).map fun i => b + 3 * w * (2 ^ as.length - 2) + 2 + 3 * i := by
  cases as with
  | nil => simp [RecordTerminalTable.emit]
  | cons z zs =>
    have hp : 2 ^ (zs.length + 1) = 2 * 2 ^ zs.length := by ring
    have he := emit_len b w zs (fun i => row (2 * i)) (fun i hi => hrow _ (by simp [hp]; omega))
    have ho := emit_len (b + (RecordTerminalTable.emit b (fun i => row (2 * i)) zs).code.length) w zs
      (fun i => row (2 * i + 1)) (fun i hi => hrow _ (by simp [hp]; omega))
    simp only [RecordTerminalTable.emit, reduceCtorEq, ite_false, List.length_cons]
    rw [he.1] at ho ⊢
    rw [muxOut_eq _ _ _ (by rw [ho.2, he.2]), ho.2, ho.1, hp]
    apply List.map_congr_left
    intro i _
    have h1 : 1 ≤ 2 ^ zs.length := Nat.one_le_two_pow
    have : 2 * 2 ^ zs.length - 2 = 2 * (2 ^ zs.length - 1) := by omega
    rw [this]; ring

end GateTwin

end RandomSubcubic

end LinearQuerySynthesis

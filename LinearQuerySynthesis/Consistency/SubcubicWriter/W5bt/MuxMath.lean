import LinearQuerySynthesis.Consistency.SubcubicWriter.W5au.TopKit

set_option autoImplicit false

/-!
# B3M: pure identities and arithmetic bounds for `muxC`

Unconditional row-length, `RecordTerminalTable.emit` length, `labelPins` bit decomposition,
`RecordTerminalWriter.row` expansion, and `muxC.code` / `muxC.out` characterizations.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace PlanTwin

namespace W5bt

open IBC IBC.LP IBC.LP.TW5 IBC.LP.TW5.ZK IBC.LP.W5au SLC TwinRC GateTwin

/-! ## Pure list and bit lemmas -/

theorem flatMap_single {α β : Type} (f : α → β) : ∀ l : List α, l.flatMap (fun x => [f x]) = l.map f
  | [] => rfl
  | x :: l => by simp [flatMap_single f l]

theorem codeOf_label (d j : ℕ) :
    TermS.codeOf (WiredTerminal.label (d := d) j) = if j < d then 2 * j else 1 := by
  unfold WiredTerminal.label
  split_ifs with h <;> rfl

theorem mod_pow_div_mod_two {v K t : ℕ} (ht : t < K) : (v % 2 ^ K) / 2 ^ t % 2 = (v / 2 ^ t) % 2 := by
  obtain ⟨r, rfl⟩ : ∃ r, K = t + 1 + r := ⟨K - t - 1, by omega⟩
  have hpow : 2 ^ (t + 1 + r) = 2 ^ t * (2 * 2 ^ r) := by
    rw [pow_add, pow_add, pow_one, Nat.mul_assoc]
  have hpos : 0 < 2 ^ t := Nat.two_pow_pos t
  have hdiv : v = (v / 2 ^ (t + 1 + r)) * 2 ^ (t + 1 + r) + v % 2 ^ (t + 1 + r) := by
    simpa [Nat.mul_comm] using (Nat.div_add_mod v (2 ^ (t + 1 + r))).symm
  have hstep : v / 2 ^ t = (v / 2 ^ (t + 1 + r)) * (2 * 2 ^ r) + (v % 2 ^ (t + 1 + r)) / 2 ^ t := by
    have hmul : (v / 2 ^ (t + 1 + r)) * 2 ^ (t + 1 + r) = 2 ^ t * ((v / 2 ^ (t + 1 + r)) * (2 * 2 ^ r)) := by
      rw [hpow]; ring
    conv_lhs => rw [hdiv, hmul]
    rw [Nat.mul_add_div hpos]
  rw [hstep, show v / 2 ^ (t + 1 + r) * (2 * 2 ^ r) = 2 * (v / 2 ^ (t + 1 + r) * 2 ^ r) by ring,
    Nat.mul_add_mod]

theorem natBits_eq_one_iff {K v t : ℕ} (ht : t < K) :
    (natBits K v ⟨t, ht⟩ = 1) ↔ (v / 2 ^ t) % 2 = 1 := by
  have hval := natBits_apply K v ⟨t, ht⟩
  rw [mod_pow_div_mod_two ht] at hval
  constructor
  · intro h; rw [h] at hval; exact hval.symm.trans (by decide : (1 : ZMod 2).val = 1)
  · intro h
    apply ZMod.val_injective 2
    rw [hval, h]
    rfl

theorem labelPins_eq (d K z o j : ℕ) :
    RecordTerminalWriter.labelPins d K z o j =
      (List.range K).map fun t => if ((if j < d then 2 * j else 1) / 2 ^ t) % 2 = 1 then o else z := by
  refine List.ext_getElem (by simp [RecordTerminalWriter.labelPins]) fun t h1 h2 => ?_
  have ht : t < K := by simpa using h2
  simp only [RecordTerminalWriter.labelPins, List.getElem_ofFn, List.getElem_map, List.getElem_range,
    codeOf_label, natBits_eq_one_iff ht]

/-! ## Payload and row lengths -/

theorem payOut_length (a Q B : ℕ) :
    (RecordTerminalPayload.out a Q B).length = RecordTerminalPayload.width a :=
  GateTwin.wout_len _ _ _ _

theorem loc_length (a Q B base : ℕ) :
    (RecordTerminalBatch.loc a Q B base).length = RecordTerminalPayload.width a := by
  simp [RecordTerminalBatch.loc, payOut_length]

theorem row_length (first : Bool) (a d Q B K₁ K₂ b z o k : ℕ)
    (hK : K₂ ≤ RecordTerminalPayload.width a) :
    (RecordTerminalWriter.row first a d Q B K₁ K₂ b z o k).length = K₁ + K₂ := by
  unfold RecordTerminalWriter.row
  cases first <;> simp [RecordTerminalWriter.labelPins, loc_length, Nat.min_eq_left hK]

theorem take_loc_eq (a Q B b' K₂ : ℕ) (hK : K₂ ≤ RecordTerminalPayload.width a) :
    (RecordTerminalBatch.loc a Q B b').take K₂ =
      (List.range K₂).map fun t =>
        b' + min ((RecordTerminalPayload.out a Q B).getD t 0)
          (3 * RecordTerminalPayload.width a + (RecordTerminalPayload.code a Q B).length) := by
  have hl : (RecordTerminalPayload.out a Q B).length = RecordTerminalPayload.width a := payOut_length a Q B
  refine List.ext_getElem (by simp [loc_length, Nat.min_eq_left hK]) fun t h1 h2 => ?_
  have ht : t < K₂ := by simpa using h2
  have ht' : t < (RecordTerminalPayload.out a Q B).length := by omega
  simp only [RecordTerminalBatch.loc, List.getElem_take, List.getElem_map, List.getElem_range,
    WiredProduct.port]
  rw [List.getD_eq_getElem _ _ ht']

theorem row_eq (first : Bool) (a d Q B K₁ K₂ b z o k : ℕ)
    (hK : K₂ ≤ RecordTerminalPayload.width a) :
    RecordTerminalWriter.row first a d Q B K₁ K₂ b z o k =
      (if first then
          (List.range K₁).map fun t =>
            if ((if min k d < d then 2 * min k d else 1) / 2 ^ t) % 2 = 1 then o else z
        else List.replicate K₁ z) ++
      (List.range K₂).map fun t =>
        (b + min k d * RecordTerminalBatch.cost a Q B) +
          min ((RecordTerminalPayload.out a Q B).getD t 0)
            (3 * RecordTerminalPayload.width a + (RecordTerminalPayload.code a Q B).length) := by
  unfold RecordTerminalWriter.row
  dsimp only
  rw [labelPins_eq, take_loc_eq _ _ _ _ _ hK]

/-! ## Unconditional `RecordTerminalTable.emit` length & `muxC` shape -/

theorem emit_len_out (w : ℕ) : ∀ (as : List ℕ) (base : ℕ) (row : ℕ → List ℕ),
    (∀ i < 2 ^ as.length, (row i).length = w) →
    (RecordTerminalTable.emit base row as).code.length = 3 * w * (2 ^ as.length - 1) ∧
      (RecordTerminalTable.emit base row as).out.length = w
  | [], base, row, h => by
    simp [RecordTerminalTable.emit, h 0 (by simp)]
  | z :: zs, base, row, h => by
    have hE : ∀ i < 2 ^ zs.length, (row (2 * i)).length = w := fun i hi =>
      h (2 * i) (by simp only [List.length_cons, pow_succ]; omega)
    have hO : ∀ i < 2 ^ zs.length, (row (2 * i + 1)).length = w := fun i hi =>
      h (2 * i + 1) (by simp only [List.length_cons, pow_succ]; omega)
    obtain ⟨hlE, hoE⟩ := emit_len_out w zs base (fun i => row (2 * i)) hE
    obtain ⟨hlO, hoO⟩ := emit_len_out w zs (base + (RecordTerminalTable.emit base (fun i => row (2 * i)) zs).code.length)
      (fun i => row (2 * i + 1)) hO
    set e := RecordTerminalTable.emit base (fun i => row (2 * i)) zs
    set o := RecordTerminalTable.emit (base + e.code.length) (fun i => row (2 * i + 1)) zs
    have heq : o.out.length = e.out.length := hoO.trans hoE.symm
    refine ⟨?_, ?_⟩
    · change (e.code ++ (o.code ++ muxW (base + e.code.length + o.code.length) z o.out e.out)).length = _
      rw [List.length_append, List.length_append, muxW_length _ _ _ _ heq, hlE, hlO, hoO,
        List.length_cons, pow_succ]
      have hp : 1 ≤ 2 ^ zs.length := Nat.one_le_two_pow
      obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le hp
      rw [hq]
      have h1 : (1 + q) * 2 - 1 = 2 * q + 1 := by omega
      have h2 : 1 + q - 1 = q := by omega
      rw [h1, h2]
      ring
    · change (muxOut (base + e.code.length + o.code.length) o.out e.out).length = w
      rw [GateTwin.muxOut_eq _ _ _ heq, List.length_map, List.length_range, hoO]

theorem muxC_parts (a d Q B K₁ K₂ b z o top f g : ℕ) (I J : List ℕ)
    (hK : K₂ ≤ RecordTerminalPayload.width a) :
    let w := K₁ + K₂
    let r₁ := RecordTerminalWriter.row true a d Q B K₁ K₂ b z o
    let r₂ := RecordTerminalWriter.row false a d Q B K₁ K₂ b z o
    let l := RecordTerminalTable.emit top r₁ I
    let n := top + 3 * w * (2 ^ I.length - 1)
    let r := RecordTerminalTable.emit n r₂ J
    let m := n + 3 * w * (2 ^ J.length - 1)
    let p := SelectArray.select m (List.replicate w z) [⟨f, l.out⟩, ⟨g, r.out⟩]
    (muxC a d Q B K₁ K₂ b z o top f g I J).code = l.code ++ (r.code ++ SelectArray.gates p) ∧
    (muxC a d Q B K₁ K₂ b z o top f g I J).out =
      (List.range w).map (fun i => (m + 3 * w + 2) + 3 * i) := by
  intro w r₁ r₂ l n r m p
  obtain ⟨hlL, hoL⟩ := emit_len_out w I top r₁ (fun i _ => row_length true a d Q B K₁ K₂ b z o i hK)
  have hn : top + l.code.length = n := by dsimp only [n, l]; rw [hlL]
  obtain ⟨hlR, hoR⟩ := emit_len_out w J n r₂ (fun i _ => row_length false a d Q B K₁ K₂ b z o i hK)
  have hm : n + r.code.length = m := by dsimp only [m, r]; rw [hlR]
  have hsel := GateTwin.select_next_out m w (List.replicate w z) [⟨f, l.out⟩, ⟨g, r.out⟩]
    (by simp) (by
      intro c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> assumption)
  refine ⟨?_, ?_⟩
  · simp only [muxC, RecordTerminalMux.write, l, r, p, w, r₁, r₂, hn, hm]
  · simp only [muxC, RecordTerminalMux.write, l, r, w, r₁, r₂, hn, hm]
    rw [hsel.2]
    simp only [List.cons_ne_nil, ↓reduceIte, List.length_cons, List.length_nil]
    refine List.map_congr_left fun i _ => ?_
    omega

/-! ## Size and arithmetic helpers -/

theorem size_two_pow (l : ℕ) : (2 ^ l).size = l + 1 := by
  have h1 : (2 ^ l).size ≤ l + 1 := Nat.size_le.2 (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self l))
  have h2 : l < (2 ^ l).size := Nat.lt_size.2 le_rfl
  omega

theorem size_le_of_le {x y : ℕ} (h : x ≤ y) : x.size ≤ y.size :=
  Nat.size_le_size h

theorem natAbs_lt_of_size {x M Z : ℕ} (hx : x ≤ M) (hZ : M.size ≤ Z) : ((x : ℕ) : ℤ).natAbs < 2 ^ Z := by
  rw [Int.natAbs_natCast]
  calc x ≤ M := hx
    _ < 2 ^ M.size := Nat.lt_size_self M
    _ ≤ 2 ^ Z := Nat.pow_le_pow_right (by norm_num) hZ

theorem encRows_getD_zero (row : ℕ → List ℕ) (k : ℕ) :
    ∃ t, GateTwin.encRows row k = encL (row 0) ++ t := by
  unfold GateTwin.encRows
  have hp : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le hp
  rw [hq, Nat.add_comm 1 q, List.range_succ_eq_map, List.flatMap_cons]
  exact ⟨_, rfl⟩

theorem heapAt_encRows_zero {m : Mem} {aR : ℕ} {row : ℕ → List ℕ} {k : ℕ}
    (h : HeapAt m aR (GateTwin.encRows row k)) : HeapAt m aR (encL (row 0)) := by
  obtain ⟨t, ht⟩ := encRows_getD_zero row k
  rw [ht] at h
  exact TW5.heapAt_take h

theorem encGtL_append (a b : List Gt) : encGtL (a ++ b) = encGtL a ++ encGtL b := by
  simp [encGtL, List.flatMap_append]

end W5bt

end PlanTwin

end RandomSubcubic

end LinearQuerySynthesis

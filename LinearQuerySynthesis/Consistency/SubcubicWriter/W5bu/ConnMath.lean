import LinearQuerySynthesis.Consistency.SubcubicWriter.W5bt.MuxMain

set_option autoImplicit false

/-!
# B3C: pure identities and arithmetic bounds for `RecordTerminalPort.connector`

Unconditional decompositions of `natG`, `Idx.P`, `Idx.G`, `Idx.enable`, `Idx.idword`,
`RecordTerminalIndex.gates` wire-read bounds, `TabHeap` slice access, `connector` parts,
and `muxWork` inside `connWork`.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace PlanTwin

namespace W5bu

open IBC IBC.LP IBC.LP.TW5 IBC.LP.TW5.ZK IBC.LP.W5au SLC TwinRC GateTwin W5bt

/-! ## `natG` encoding -/

theorem encGtL_natG : ∀ (W Q : ℕ),
    encGtL (SLC.natG W Q) = (List.range W).flatMap fun t => [0, (((Q / 2 ^ t) % 2 : ℕ) : ℤ), 0]
  | 0, _ => rfl
  | W + 1, Q => by
    rw [SLC.natG, encGtL, List.flatMap_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    congr 1
    · simp only [TwinRC.encGt, ZMod.val_natCast, Nat.mod_mod]
      simp
    · rw [← encGtL, encGtL_natG W (Q / 2)]
      refine List.flatMap_congr fun t _ => ?_
      rw [Nat.div_div_eq_div_mul, ← pow_succ']

/-! ## `RecordTerminalIndex` unconditional structural lemmas -/

theorem idx_regs_length (d a Q j : ℕ) :
    (RecordTerminalIndex.regs d a Q j).length = RecordTerminalRead.Idx.W d a :=
  GateTwin.wout_len _ _ _ _

theorem idx_W_pos (d a : ℕ) : 0 < RecordTerminalRead.Idx.W d a := by
  dsimp [RecordTerminalRead.Idx.W, RecordTerminalIndex.width]; omega

theorem idx_pre_vars (W d : ℕ) : ∀ {k : ℕ}, k ≤ d →
    (RecordTerminalIndex.preCount W k).VarsLt (RecordTerminalIndex.source d)
  | 0, _ => trivial
  | k + 1, hk => by
    refine ⟨idx_pre_vars W d (by omega), WExp.varsLt_geZ ⟨?_, ?_⟩⟩
    · dsimp [WExp.VarsLt, RecordTerminalIndex.source]; omega
    · dsimp [WExp.VarsLt, RecordTerminalIndex.source]; omega

theorem idx_es_letsOK (W d Q : ℕ) :
    LetsOK (RecordTerminalIndex.es W d Q) (RecordTerminalIndex.source d) := by
  refine BlkOK.letsOK fun e he => ?_
  simp only [RecordTerminalIndex.es, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl
  · exact idx_pre_vars W d le_rfl
  · exact WExp.varsLt_geZ ⟨trivial, by dsimp [WExp.VarsLt, RecordTerminalIndex.source]; omega⟩
  · simp only [RecordTerminalIndex.secondIndex, RecordTerminalIndex.evenFlag, RecordTerminalIndex.small,
      RecordTerminalIndex.half, WExp.VarsLt, RecordTerminalIndex.source]
    have hge1 : WExp.VarsLt (d + 3) (WExp.geZ W (((WExp.cst 2).mul ((WExp.var 1).sar 1)).sub (WExp.var 1))) :=
      WExp.varsLt_geZ (by simp only [WExp.VarsLt]; exact ⟨⟨trivial, by omega⟩, by omega⟩)
    have hge2 : WExp.VarsLt (d + 3) (WExp.geZ W (((WExp.cst ↑(2 * d)).sub (WExp.cst 1)).sub (WExp.var 1))) :=
      WExp.varsLt_geZ (by simp only [WExp.VarsLt]; exact ⟨⟨trivial, trivial⟩, by omega⟩)
    exact ⟨⟨⟨hge1, hge2⟩, by omega⟩, ⟨⟨trivial, hge1, hge2⟩, trivial⟩⟩

theorem idx_gates_reads (d a Q : ℕ) :
    ∀ g ∈ RecordTerminalIndex.gates d a Q,
      g.Reads (RecordTerminalIndex.source d * RecordTerminalRead.Idx.W d a +
        (RecordTerminalIndex.gates d a Q).length) := by
  set W := RecordTerminalRead.Idx.W d a
  set n := RecordTerminalIndex.source d
  set prog := letsProg n (RecordTerminalIndex.es W d Q)
  have hok : LetsOK (RecordTerminalIndex.es W d Q) n := idx_es_letsOK W d Q
  have hwf : WWF n prog :=
    (letsComp_spec (RecordTerminalIndex.es W d Q) id n n (fun _ => 0) (fun _ => 0) hok
      (fun u hu => ⟨hu, rfl⟩)).1
  have hW1 : 1 ≤ W := idx_W_pos d a
  have hdrop := (GateTwin.wcirc_drop_WF hW1 hwf).1
  have hlen : (wcirc W n prog).length = 2 + ((wcirc W n prog).drop 2).length := by
    simp [wcirc]; omega
  intro g hg
  change g ∈ wcirc W n prog at hg
  have hmem : g = .const 0 ∨ g = .const 1 ∨ g ∈ (wcirc W n prog).drop 2 := by
    simp only [wcirc, List.drop_succ_cons, List.drop_zero, List.mem_cons] at hg ⊢
    exact hg
  rcases hmem with rfl | rfl | hg'
  · trivial
  · trivial
  · have := hdrop g hg'
    change g.Reads (n * W + (wcirc W n prog).length)
    rw [hlen, ← Nat.add_assoc]
    exact this

/-! ## `RecordTerminalBatch.flat` and `Idx.P` -/

theorem flat_eq_flatMap (W : ℕ) (hW : 0 < W) (w : ℕ → List ℕ) : ∀ n : ℕ,
    RecordTerminalBatch.flat W n w =
      (List.range n).flatMap fun i => (List.range W).map fun t => (w i).getD t 0
  | 0 => by simp [RecordTerminalBatch.flat]
  | n + 1 => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      ← flat_eq_flatMap W hW w n]
    refine List.ext_getElem ?_ fun j h1 h2 => ?_
    · simp [RecordTerminalBatch.flat]; ring
    · simp only [RecordTerminalBatch.flat, List.getElem_ofFn, List.length_ofFn] at h1 ⊢
      by_cases hj : j < n * W
      · rw [List.getElem_append_left (by simpa [RecordTerminalBatch.flat] using hj)]
        simp
      · rw [List.getElem_append_right (by simpa [RecordTerminalBatch.flat] using Nat.le_of_not_lt hj)]
        simp only [List.length_ofFn, List.getElem_map, List.getElem_range]
        have hlt : j - n * W < W := by
          have : (n + 1) * W = n * W + W := by ring
          omega
        have he : j = (j - n * W) + W * n := by
          have hcomm : W * n = n * W := Nat.mul_comm W n
          omega
        have hq : j / W = n := by
          rw [he, Nat.add_mul_div_left _ _ hW, Nat.div_eq_of_lt hlt, Nat.zero_add]
        have hr : j % W = j - n * W := by
          conv_lhs => rw [he]
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
        rw [hq, hr]

theorem idx_P_eq (d a : ℕ) (Tw Nw : List ℕ) (F : ℕ → List ℕ) :
    let W := RecordTerminalRead.Idx.W d a
    RecordTerminalRead.Idx.P d a (RecordTerminalPort.index d a Tw Nw F) =
      (List.range W).map (fun t => Tw.getD t 0) ++
      (List.range W).map (fun t => Nw.getD t 0) ++
      (List.range (d + 1)).flatMap (fun k => WiredScreen.resize (F k) W) := by
  intro W
  unfold RecordTerminalRead.Idx.P RecordTerminalIndex.source
  rw [flat_eq_flatMap W (idx_W_pos d a)]
  have hr : List.range (d + 3) = 0 :: 1 :: (List.range (d + 1)).map (· + 2) := by
    rw [show d + 3 = (d + 2) + 1 by omega, List.range_succ_eq_map,
      show d + 2 = (d + 1) + 1 by omega, List.range_succ_eq_map, List.map_cons, List.map_map]
    rfl
  rw [hr, List.flatMap_cons, List.flatMap_cons, List.flatMap_map, List.append_assoc]
  rw [show ((List.range W).map fun t => (RecordTerminalPort.index d a Tw Nw F 0).getD t 0) =
      (List.range W).map (fun t => Tw.getD t 0) by simp [RecordTerminalPort.index]]
  rw [show ((List.range W).map fun t => (RecordTerminalPort.index d a Tw Nw F 1).getD t 0) =
      (List.range W).map (fun t => Nw.getD t 0) by simp [RecordTerminalPort.index]]
  congr 1
  congr 1
  refine List.flatMap_congr fun k _ => ?_
  simp only [RecordTerminalPort.index, show k + 2 ≠ 0 by omega,
    show k + 2 ≠ 1 by omega, ↓reduceIte, Nat.add_sub_cancel]
  have hlen : (WiredScreen.resize (F k) W).length = W := WiredScreen.resize_length _ _
  conv_rhs => rw [← GateTwin.map_range_getD (WiredScreen.resize (F k) W), hlen]

/-! ## `TabHeap` slice access -/

theorem flatMap_eq_len {α β : Type} (f : α → List β) (w : ℕ) :
    ∀ l : List α, (∀ x ∈ l, (f x).length = w) → (l.flatMap f).length = l.length * w
  | [], _ => by simp
  | x :: l, h => by
    rw [List.flatMap_cons, List.length_append, h x (by simp),
      flatMap_eq_len f w l (fun y hy => h y (by simp [hy])), List.length_cons]
    ring

theorem heapAt_tabF {d aF wF aA wA : ℕ} {F A : ℕ → List ℕ} {m : Mem}
    (hT : TabHeap d F A aF wF aA wA m) {k : ℕ} (hk : k ≤ d) :
    HeapAt m (aF + k * wF) (encL (F k)) := by
  obtain ⟨hF, _, hFl, _⟩ := hT
  have hsplit : List.range (d + 1) = List.range k ++ k :: (List.range (d - k)).map (· + (k + 1)) := by
    rw [show d + 1 = k + ((d - k) + 1) by omega, List.range_add]
    congr 1
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [Nat.add_zero]
    congr 1
    refine List.map_congr_left fun t _ => ?_
    simp only [Function.comp_apply]; omega
  have hF' : encFT d F =
      encL ((List.range k).flatMap F) ++ (encL (F k) ++ encL (((List.range (d - k)).map (· + (k + 1))).flatMap F)) := by
    unfold encFT
    rw [hsplit, List.flatMap_append, List.flatMap_cons]
    simp only [encL, List.map_append]
  have hprefLen : (encL ((List.range k).flatMap F)).length = k * wF := by
    rw [encL, List.length_map, flatMap_eq_len F wF (List.range k) (fun t ht => hFl t (by
      rw [List.mem_range] at ht; omega)), List.length_range]
  rw [hF'] at hF
  have h1 := TW5.heapAt_drop hF
  rw [hprefLen] at h1
  exact TW5.heapAt_take h1

/-! ## `Idx.enable`, `Idx.idword`, and `connector` parts -/

theorem idx_enable_eq (d a Q base₁ : ℕ) :
    RecordTerminalRead.Idx.enable d a Q base₁ =
      base₁ + min ((RecordTerminalIndex.regs d a Q 1).getD 0 0)
        (RecordTerminalIndex.source d * RecordTerminalRead.Idx.W d a +
          (RecordTerminalIndex.gates d a Q).length) := by
  unfold RecordTerminalRead.Idx.enable RecordTerminalRead.Idx.refs WiredProduct.port
  have hpos : 0 < (RecordTerminalIndex.regs d a Q 1).length := by
    rw [idx_regs_length]; exact idx_W_pos d a
  cases hr : RecordTerminalIndex.regs d a Q 1 with
  | nil => rw [hr] at hpos; simp at hpos
  | cons u us => simp

theorem idx_idword_eq (d a Q base₁ j : ℕ) :
    RecordTerminalRead.Idx.idword d a Q base₁ j =
      (List.range (min d.size (RecordTerminalRead.Idx.W d a))).map fun t =>
        base₁ + min ((RecordTerminalIndex.regs d a Q j).getD t 0)
          (RecordTerminalIndex.source d * RecordTerminalRead.Idx.W d a +
            (RecordTerminalIndex.gates d a Q).length) := by
  have hlen : (RecordTerminalIndex.regs d a Q j).length = RecordTerminalRead.Idx.W d a :=
    idx_regs_length d a Q j
  have hh : RecordTerminalRead.Idx.h d = d.size := W5au.clog_succ d
  refine List.ext_getElem ?_ fun t h1 h2 => ?_
  · simp [RecordTerminalRead.Idx.idword, RecordTerminalRead.Idx.refs, hlen, hh]
  · have ht : t < min d.size (RecordTerminalRead.Idx.W d a) := by simpa using h2
    have htr : t < (RecordTerminalIndex.regs d a Q j).length := by omega
    simp only [RecordTerminalRead.Idx.idword, RecordTerminalRead.Idx.refs, List.getElem_take,
      List.getElem_map, List.getElem_range, WiredProduct.port]
    rw [List.getD_eq_getElem _ _ htr]

theorem idx_idword_length (d a Q base₁ j : ℕ) :
    (RecordTerminalRead.Idx.idword d a Q base₁ j).length =
      min d.size (RecordTerminalRead.Idx.W d a) := by
  rw [idx_idword_eq, List.length_map, List.length_range]

theorem connector_parts (d a Q B K₁ K₂ base z o q₁ q₂ : ℕ) (Tw Nw : List ℕ) (F A : ℕ → List ℕ) :
    let W := RecordTerminalPayload.width a
    let base₁ := base + W
    let Gidx := RecordTerminalRead.Idx.G d a Q base₁ (RecordTerminalPort.index d a Tw Nw F)
    let totIdx := RecordTerminalIndex.source d * RecordTerminalRead.Idx.W d a +
      (RecordTerminalIndex.gates d a Q).length
    let n := base₁ + totIdx + 1
    let bLay := n + 1
    let lay := RecordTerminalBatch.layer a Q B bLay (RecordTerminalPort.data d a z base F A) (d + 1)
    let top := bLay + (d + 1) * RecordTerminalBatch.cost a Q B
    let I := RecordTerminalRead.Idx.idword d a Q base₁ 0
    let J := RecordTerminalRead.Idx.idword d a Q base₁ 2
    let en := RecordTerminalRead.Idx.enable d a Q base₁
    (RecordTerminalPort.connector d a Q B K₁ K₂ base z o q₁ q₂ Tw Nw F A).code =
      SLC.natG W Q ++ (Gidx ++ ([.and q₁ en] ++ (lay ++ (muxC a d Q B K₁ K₂ bLay z o top n q₂ I J).code))) ∧
    (RecordTerminalPort.connector d a Q B K₁ K₂ base z o q₁ q₂ Tw Nw F A).out =
      (muxC a d Q B K₁ K₂ bLay z o top n q₂ I J).out := by
  intro W base₁ Gidx totIdx n bLay lay top I J en
  have hGlen : Gidx.length = totIdx + 1 := by
    simp only [Gidx, RecordTerminalRead.Idx.G, WiredProduct.length, RecordTerminalRead.Idx.P,
      RecordTerminalBatch.flat, List.length_ofFn, totIdx]
  have hn : base₁ + Gidx.length = n := by omega
  have hLlen : lay.length = (d + 1) * RecordTerminalBatch.cost a Q B :=
    RecordTerminalBatch.size_layer a Q B bLay (RecordTerminalPort.data d a z base F A) (d + 1)
  have htop : bLay + lay.length = top := by omega
  refine ⟨?_, ?_⟩
  · simp only [RecordTerminalPort.connector, RecordTerminalRead.published, RecordTerminalWriter.circuit,
      muxC, W, base₁, Gidx, hn, bLay, lay, htop, I, J, en]
  · simp only [RecordTerminalPort.connector, RecordTerminalRead.published, RecordTerminalWriter.circuit,
      muxC, W, base₁, Gidx, hn, bLay, lay, htop, I, J]

/-! ## `muxWork` inside `connWork` -/

theorem muxWork_le_connWork {d a K₁ K₂ lI lJ cM jM : ℕ} (hI : lI ≤ d.size) (hJ : lJ ≤ d.size) :
    muxWork a d K₁ K₂ lI lJ cM jM ≤ connWork d a K₁ K₂ (cM * 5 * 2 ^ jM) jM := by
  have hpI : 2 ^ lI ≤ 2 * d + 1 :=
    le_trans (Nat.pow_le_pow_right (by norm_num) hI) (W5au.two_pow_size_le d)
  have hpJ : 2 ^ lJ ≤ 2 * d + 1 :=
    le_trans (Nat.pow_le_pow_right (by norm_num) hJ) (W5au.two_pow_size_le d)
  have hD : d + 2 ^ lI + 2 ^ lJ + 1 ≤ 5 * (d + 1) := by omega
  have hS : a + K₁ + K₂ + lI + lJ + 1 ≤ 2 * (a + K₁ + K₂ + d.size + 1) := by omega
  unfold muxWork connWork
  calc cM * (d + 2 ^ lI + 2 ^ lJ + 1) * (a + K₁ + K₂ + lI + lJ + 1) ^ jM
      ≤ cM * (5 * (d + 1)) * (2 * (a + K₁ + K₂ + d.size + 1)) ^ jM :=
        Nat.mul_le_mul (Nat.mul_le_mul_left cM hD) (Nat.pow_le_pow_left hS jM)
    _ = cM * 5 * 2 ^ jM * (d + 1) * (a + K₁ + K₂ + d.size + 1) ^ jM := by
        rw [mul_pow]; ring

end W5bu

end PlanTwin

end RandomSubcubic

end LinearQuerySynthesis

import LinearQuerySynthesis.Consistency.SubcubicWriter.W5o.Defs

set_option autoImplicit false

/-!
`gs_eq`: the kernel gate word is the zeroed word circuit `gates0 K` with its division block patched,
`K.gs = (gates0 K).take (npre K) ++ ptail K.W (btab K.W (kd K) (kD K)) ((gates0 K).drop (npre K))`.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace KernelTwin

open IBC IBC.LP SLC TwinRC Bilinear BilinearEmit BooleanLower ComplexWireChain HornerTwin

/-! ## Appending programs -/

theorem comp_append (W z0 z1 : ℕ) : ∀ (p q : List WIns) (k : ℕ) (R : ℕ → List ℕ) (n : ℕ),
    SLC.comp W z0 z1 k R n (p ++ q) =
      ((SLC.comp W z0 z1 k R n p).1 ++
        (SLC.comp W z0 z1 (k + (SLC.comp W z0 z1 k R n p).1.length) (SLC.comp W z0 z1 k R n p).2
          (n + p.length) q).1,
       (SLC.comp W z0 z1 (k + (SLC.comp W z0 z1 k R n p).1.length) (SLC.comp W z0 z1 k R n p).2
          (n + p.length) q).2)
  | [], q, k, R, n => by simp [SLC.comp]
  | ins :: p, q, k, R, n => by
    rw [List.cons_append]
    simp only [SLC.comp]
    rw [comp_append W z0 z1 p q]
    simp only [List.length_append, List.length_cons, List.append_assoc, Nat.add_assoc, Nat.add_comm 1]

theorem letsComp_append : ∀ (es₁ es₂ : List WExp) (env : ℕ → ℕ) (t n : ℕ),
    letsComp (es₁ ++ es₂) env t n =
      ((letsComp es₁ env t n).1 ++
        (letsComp es₂ (letsComp es₁ env t n).2 (t + es₁.length) (n + (letsComp es₁ env t n).1.length)).1,
       (letsComp es₂ (letsComp es₁ env t n).2 (t + es₁.length) (n + (letsComp es₁ env t n).1.length)).2)
  | [], es₂, env, t, n => by simp [letsComp]
  | e :: es₁, es₂, env, t, n => by
    rw [List.cons_append]
    simp only [letsComp]
    rw [letsComp_append es₁ es₂]
    simp only [List.length_append, List.length_cons, List.append_assoc, Nat.add_assoc, Nat.add_comm 1]

/-!  ## Zeroing (after `G1aPure`, under new names) -/

/-- A word instruction with its constant zeroed. -/
def zeroI : WIns → WIns
  | .cst _ => .cst 0
  | .add i j => .add i j
  | .sub i j => .sub i j
  | .mul i j => .mul i j
  | .sar i c => .sar i c

theorem comp_zeroCst (env : ℕ → ℕ) : ∀ (e : WExp) (n : ℕ),
    (zeroCst e).comp env n = (((e.comp env n).1.map zeroI), (e.comp env n).2)
  | .var _, _ => rfl
  | .cst _, _ => rfl
  | .add a b, n => by
    simp only [zeroCst, WExp.comp, comp_zeroCst env a, comp_zeroCst env b, List.length_map,
      List.map_append, List.map_cons, List.map_nil, zeroI]
  | .sub a b, n => by
    simp only [zeroCst, WExp.comp, comp_zeroCst env a, comp_zeroCst env b, List.length_map,
      List.map_append, List.map_cons, List.map_nil, zeroI]
  | .mul a b, n => by
    simp only [zeroCst, WExp.comp, comp_zeroCst env a, comp_zeroCst env b, List.length_map,
      List.map_append, List.map_cons, List.map_nil, zeroI]
  | .sar a c, n => by
    simp only [zeroCst, WExp.comp, comp_zeroCst env a, List.length_map, List.map_append,
      List.map_cons, List.map_nil, zeroI]

theorem letsComp_zeroCst : ∀ (es : List WExp) (env : ℕ → ℕ) (t n : ℕ),
    letsComp (es.map zeroCst) env t n = ((letsComp es env t n).1.map zeroI, (letsComp es env t n).2)
  | [], _, _, _ => rfl
  | e :: es, env, t, n => by
    simp only [List.map_cons, letsComp, comp_zeroCst env e n, List.length_map,
      letsComp_zeroCst es, List.map_append]

theorem natG_length' (W x : ℕ) : (natG W x).length = W := natG_length W x

theorem comp_snd_zero (W z0 z1 : ℕ) : ∀ (prog : List WIns) (k : ℕ) (R : ℕ → List ℕ) (n : ℕ),
    (SLC.comp W z0 z1 k R n (prog.map zeroI)).2 = (SLC.comp W z0 z1 k R n prog).2
  | [], _, _, _ => rfl
  | .cst c :: is, k, R, n => by
    simp only [List.map_cons, zeroI, SLC.comp, compIns, natG_length', comp_snd_zero W z0 z1 is]
  | .add a b :: is, k, R, n => by simp only [List.map_cons, zeroI, SLC.comp, comp_snd_zero W z0 z1 is]
  | .sub a b :: is, k, R, n => by simp only [List.map_cons, zeroI, SLC.comp, comp_snd_zero W z0 z1 is]
  | .mul a b :: is, k, R, n => by simp only [List.map_cons, zeroI, SLC.comp, comp_snd_zero W z0 z1 is]
  | .sar a b :: is, k, R, n => by simp only [List.map_cons, zeroI, SLC.comp, comp_snd_zero W z0 z1 is]

theorem comp_len_zero (W z0 z1 : ℕ) : ∀ (prog : List WIns) (k : ℕ) (R : ℕ → List ℕ) (n : ℕ),
    (SLC.comp W z0 z1 k R n (prog.map zeroI)).1.length = (SLC.comp W z0 z1 k R n prog).1.length
  | [], _, _, _ => rfl
  | .cst c :: is, k, R, n => by
    simp only [List.map_cons, zeroI, SLC.comp, compIns, natG_length', List.length_append,
      comp_len_zero W z0 z1 is]
  | .add a b :: is, k, R, n => by
    simp only [List.map_cons, zeroI, SLC.comp, List.length_append, comp_len_zero W z0 z1 is]
  | .sub a b :: is, k, R, n => by
    simp only [List.map_cons, zeroI, SLC.comp, List.length_append, comp_len_zero W z0 z1 is]
  | .mul a b :: is, k, R, n => by
    simp only [List.map_cons, zeroI, SLC.comp, List.length_append, comp_len_zero W z0 z1 is]
  | .sar a b :: is, k, R, n => by
    simp only [List.map_cons, zeroI, SLC.comp, List.length_append, comp_len_zero W z0 z1 is]

/-! ## The exact multiplier length -/

theorem mulAux_len2 {W z0 : ℕ} {as : List ℕ} (has : as.length = W) :
    ∀ (bs : List ℕ) (k : ℕ) (acc : List ℕ) (j : ℕ), acc.length = W → j + bs.length ≤ W →
      2 * (mulAux W z0 as k acc j bs).1.length + bs.length * (bs.length + 2 * j) =
          bs.length * (2 * W + 1) + 10 * W * bs.length ∧
        (mulAux W z0 as k acc j bs).2.length = W
  | [], k, acc, j, hacc, _ => by simp [mulAux, hacc]
  | b :: bs, k, acc, j, hacc, hj => by
    simp only [List.length_cons] at hj
    have h1 := mulStep_length (z0 := z0) (j := j) (b := b) k has hacc (by omega)
    have h2 : (mulStep W z0 as k acc j b).2.length = W := by
      simp only [mulStep]
      rw [addSum_length _ _ _ _ (by simp [hacc]; omega), hacc]
    obtain ⟨ih1, ih2⟩ := mulAux_len2 has bs (k + (mulStep W z0 as k acc j b).1.length)
      (mulStep W z0 as k acc j b).2 (j + 1) h2 (by omega)
    refine ⟨?_, ih2⟩
    simp only [mulAux, List.length_append, List.length_cons]
    have hle : j ≤ W := by omega
    obtain ⟨e, he⟩ : ∃ e, W = j + e := ⟨W - j, by omega⟩
    subst he
    rw [show j + e - j = e by omega] at h1
    nlinarith [h1, ih1]

theorem mulG_len_eq {W z0 k : ℕ} {as bs : List ℕ} (has : as.length = W) (hbs : bs.length = W) :
    (mulG W z0 k as bs).1.length = mulLen W ∧ (mulG W z0 k as bs).2.length = W := by
  obtain ⟨h1, h2⟩ := mulAux_len2 (z0 := z0) has bs k (List.replicate W z0) 0 (by simp) (by omega)
  refine ⟨?_, h2⟩
  unfold mulG mulLen
  rw [hbs] at h1
  have e2 : W * (W + 1) % 2 = 0 := by
    rcases Nat.even_or_odd W with ⟨m, hm⟩ | ⟨m, hm⟩ <;> subst hm <;> ring_nf <;> omega
  have : 2 * (mulAux W z0 as k (List.replicate W z0) 0 bs).1.length = W * (W + 1) + 10 * W ^ 2 := by
    nlinarith [h1]
  omega

/-! ## One division line -/

/-- The instructions of a division line `divE (var i) m o t` at the first free register `n`, with the
register `reg` of `i` and the constants `a₁ = o m`, `a₂ = ⌈2^t / m⌉`, `a₃ = o`. -/
def insL (a₁ a₂ a₃ : ℤ) (reg n t : ℕ) : List WIns :=
  [.cst a₁, .add reg n, .cst a₂, .mul (n + 1) (n + 2), .sar (n + 3) t, .cst a₃, .sub (n + 4) (n + 5)]

theorem comp_divE (env : ℕ → ℕ) (i m o t n : ℕ) :
    (WExp.divE (.var i) m o t).comp env n =
      (insL ((o * m : ℕ) : ℤ) (((2 ^ t + m - 1) / m : ℕ) : ℤ) (o : ℤ) (env i) n t, n + 6) := rfl

theorem insL_zero (a₁ a₂ a₃ : ℤ) (reg n t : ℕ) : (insL a₁ a₂ a₃ reg n t).map zeroI = insL 0 0 0 reg n t := rfl

/-- The instructions of `L` division lines on the registers `regs j`. -/
def linesI (a₁ a₂ a₃ : ℤ) (regs : ℕ → ℕ) (n t : ℕ) (L : ℕ) : List WIns :=
  (List.range L).flatMap fun j => insL a₁ a₂ a₃ (regs j) (n + 7 * j) t

theorem ofFn_val {α : Type} (g : ℕ → α) (n : ℕ) :
    List.ofFn (fun j : Fin n => g j.val) = (List.range n).map g := by
  apply List.ext_getElem <;> simp

theorem letsComp_divs (d m first : ℕ) : ∀ (L j₀ : ℕ) (env : ℕ → ℕ) (t n : ℕ),
    first + j₀ + L ≤ t →
    (letsComp ((List.range L).map fun j => SignedDivision.divExpr d m (first + j₀ + j)) env t n).1 =
      linesI ((2 ^ d * m : ℕ) : ℤ) (((2 ^ (5 * d) + m - 1) / m : ℕ) : ℤ) ((2 ^ d : ℕ) : ℤ)
        (fun j => env (first + j₀ + j)) n (5 * d) L
  | 0, _, _, _, _, _ => by simp [letsComp, linesI]
  | L + 1, j₀, env, t, n, hL => by
    have hc : (SignedDivision.divExpr d m (first + j₀ + 0)).comp env n =
        (insL ((2 ^ d * m : ℕ) : ℤ) (((2 ^ (5 * d) + m - 1) / m : ℕ) : ℤ) ((2 ^ d : ℕ) : ℤ)
          (env (first + j₀)) n (5 * d), n + 6) := comp_divE env _ _ _ _ _
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [letsComp]
    have e1 : ((fun j => SignedDivision.divExpr d m (first + j₀ + j)) ∘ Nat.succ) =
        fun j => SignedDivision.divExpr d m (first + (j₀ + 1) + j) := by
      funext j; simp only [Function.comp_apply]; congr 1; omega
    rw [e1, hc, letsComp_divs d m first L (j₀ + 1) _ (t + 1) _ (by omega)]
    simp only [linesI, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map, insL,
      List.length_cons, List.length_nil, Nat.add_zero, Nat.mul_zero]
    congr 1
    apply List.flatMap_congr
    intro j hj
    have hj' := List.mem_range.mp hj
    rw [Function.update_of_ne (by omega)]
    simp only [show first + (j₀ + 1) + j = first + j₀ + (j + 1) by omega,
      show n + (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 7 * j = n + 7 * (j + 1) by omega]

/-! ## Patching a block by positions -/

/-- The patch at offset `o` of a division block. -/
def pfun (W : ℕ) (bt : List ℕ) (o : ℕ) (g : Gt) : Gt :=
  match cIdx W o with
  | some j => .const ((bt.getD j 0 : ℕ) : ZMod 2)
  | none => g

/-- The patch of a gate list placed at offset `off` of a division block. -/
def pmap (W : ℕ) (bt : List ℕ) (off : ℕ) (gs : List Gt) : List Gt :=
  (List.range gs.length).map fun i => pfun W bt (off + i) (gs.getD i (.const 0))

theorem pgate_eq (W : ℕ) (bt : List ℕ) (gs : List Gt) (i : ℕ) :
    pgate W bt gs i = pfun W bt (i % blk W) (gs.getD i (.const 0)) := rfl

theorem getD_append_left' {α : Type} (A B : List α) (d : α) {i : ℕ} (h : i < A.length) :
    (A ++ B).getD i d = A.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_append_right' {α : Type} (A B : List α) (d : α) (i : ℕ) :
    (A ++ B).getD (A.length + i) d = B.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right]

theorem pmap_append (W : ℕ) (bt : List ℕ) (off : ℕ) (A B : List Gt) :
    pmap W bt off (A ++ B) = pmap W bt off A ++ pmap W bt (off + A.length) B := by
  simp only [pmap, List.length_append, List.range_add, List.map_append, List.map_map]
  congr 1
  · apply List.map_congr_left; intro i hi
    rw [getD_append_left' _ _ _ (List.mem_range.mp hi)]
  · apply List.map_congr_left; intro i _
    simp only [Function.comp_apply]
    rw [getD_append_right', Nat.add_assoc]

theorem pmap_none (W : ℕ) (bt : List ℕ) (off : ℕ) (A : List Gt)
    (h : ∀ i < A.length, cIdx W (off + i) = none) : pmap W bt off A = A := by
  apply List.ext_getElem (by simp [pmap])
  intro i h1 h2
  simp only [pmap, List.getElem_map, List.getElem_range, pfun, h i h2]
  simp [List.getD_eq_getElem?_getD, h2]

theorem natG_eq' : ∀ (W x : ℕ), natG W x = (List.range W).map fun t => Gt.const ((x / 2 ^ t % 2 : ℕ) : ZMod 2)
  | 0, _ => rfl
  | W + 1, x => by
    rw [natG, natG_eq' W (x / 2), List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1
    · simp
    · congr 1; funext t; simp [Nat.div_div_eq_div_mul, pow_succ, mul_comm]

theorem pmap_natG (W : ℕ) (bt : List ℕ) (off j₀ x y : ℕ)
    (hc : ∀ t < W, cIdx W (off + t) = some (j₀ + t)) (hb : ∀ t < W, bt.getD (j₀ + t) 0 = x / 2 ^ t % 2) :
    pmap W bt off (natG W y) = natG W x := by
  rw [natG_eq' W x]
  apply List.ext_getElem (by simp [pmap, natG_length'])
  intro i h1 h2
  simp only [List.length_map, List.length_range] at h2
  simp only [pmap, List.getElem_map, List.getElem_range, pfun, hc i h2, hb i h2]

theorem cIdx_lo (W o : ℕ) (h : o < W) : cIdx W o = some o := by simp [cIdx, h]

theorem cIdx_A (W o : ℕ) (h1 : W ≤ o) (h2 : o < 6 * W) : cIdx W o = none := by
  simp only [cIdx]; split_ifs <;> first | omega | rfl

theorem cIdx_c2 (W o : ℕ) (h1 : 6 * W ≤ o) (h2 : o < 7 * W) : cIdx W o = some (o - 5 * W) := by
  simp only [cIdx]; split_ifs <;> first | omega | rfl

theorem cIdx_M (W o : ℕ) (h1 : 7 * W ≤ o) (h2 : o < 7 * W + mulLen W) : cIdx W o = none := by
  simp only [cIdx]; split_ifs <;> first | omega | rfl

theorem cIdx_c3 (W o : ℕ) (h1 : 7 * W + mulLen W ≤ o) (h2 : o < 8 * W + mulLen W) :
    cIdx W o = some (o - 5 * W - mulLen W) := by
  simp only [cIdx]; split_ifs <;> first | omega | rfl

theorem cIdx_S (W o : ℕ) (h1 : 8 * W + mulLen W ≤ o) : cIdx W o = none := by
  simp only [cIdx]; split_ifs <;> first | omega | rfl

theorem upd_len {W : ℕ} {R : ℕ → List ℕ} (hR : ∀ i, (R i).length = W) (n : ℕ) {w : List ℕ}
    (hw : w.length = W) : ∀ i, (Function.update R n w i).length = W := by
  intro i
  by_cases h : i = n
  · subst h; rw [Function.update_self, hw]
  · rw [Function.update_of_ne h, hR i]

theorem comp_snd_len {W z0 z1 : ℕ} : ∀ (prog : List WIns) (k : ℕ) (R : ℕ → List ℕ) (n : ℕ),
    (∀ i, (R i).length = W) → ∀ i, ((SLC.comp W z0 z1 k R n prog).2 i).length = W
  | [], _, _, _, hR => hR
  | ins :: is, k, R, n, hR => by
    simp only [SLC.comp]
    exact comp_snd_len is _ _ _ (upd_len hR n (compIns_len (z0 := z0) (z1 := z1) (k := k) hR ins).2)

/-- The gates of one instruction (all register words of width `W`). -/
def insLen (W : ℕ) : WIns → ℕ
  | .cst _ => W
  | .add _ _ => 5 * W
  | .sub _ _ => 6 * W
  | .mul _ _ => mulLen W
  | .sar _ _ => 0

theorem compIns_len_exact {W z0 z1 k : ℕ} {R : ℕ → List ℕ} (hR : ∀ i, (R i).length = W) (ins : WIns) :
    (compIns W z0 z1 k R ins).1.length = insLen W ins := by
  cases ins with
  | cst c => simp [compIns, insLen, natG_length']
  | add i j =>
    simp only [compIns, insLen]
    rw [addW_length _ _ _ _ (by rw [hR i, hR j]), hR i]
  | sub i j =>
    simp only [compIns, insLen]
    rw [subG_length _ _ _ _ (by rw [hR i, hR j]), hR j]
  | mul i j => exact (mulG_len_eq (hR i) (hR j)).1
  | sar i c => simp [compIns, insLen]

theorem comp_len_exact {W z0 z1 : ℕ} : ∀ (prog : List WIns) (k : ℕ) (R : ℕ → List ℕ) (n : ℕ),
    (∀ i, (R i).length = W) → (SLC.comp W z0 z1 k R n prog).1.length = (prog.map (insLen W)).sum
  | [], _, _, _, _ => rfl
  | ins :: is, k, R, n, hR => by
    simp only [SLC.comp, List.length_append, List.map_cons, List.sum_cons, compIns_len_exact hR ins]
    rw [comp_len_exact is _ _ _ (upd_len hR n (compIns_len (z0 := z0) (z1 := z1) (k := k) hR ins).2)]

/-- **Where the patch acts**: every constant instruction meets constant positions carrying its bits,
every other instruction meets no constant position. -/
def PCond (W : ℕ) (bt : List ℕ) : List WIns → ℕ → Prop
  | [], _ => True
  | .cst a :: is, off => (∃ j₀, (∀ t < W, cIdx W (off + t) = some (j₀ + t)) ∧
      ∀ t < W, bt.getD (j₀ + t) 0 = (a % 2 ^ W).toNat / 2 ^ t % 2) ∧ PCond W bt is (off + W)
  | .add _ _ :: is, off => (∀ x < 5 * W, cIdx W (off + x) = none) ∧ PCond W bt is (off + 5 * W)
  | .sub _ _ :: is, off => (∀ x < 6 * W, cIdx W (off + x) = none) ∧ PCond W bt is (off + 6 * W)
  | .mul _ _ :: is, off => (∀ x < mulLen W, cIdx W (off + x) = none) ∧ PCond W bt is (off + mulLen W)
  | .sar _ _ :: is, off => PCond W bt is off

theorem comp_pmap (W z0 z1 : ℕ) (bt : List ℕ) : ∀ (prog : List WIns) (k : ℕ) (R : ℕ → List ℕ) (n off : ℕ),
    (∀ i, (R i).length = W) → PCond W bt prog off →
    (SLC.comp W z0 z1 k R n prog).1 = pmap W bt off (SLC.comp W z0 z1 k R n (prog.map zeroI)).1
  | [], _, _, _, _, _, _ => by simp [SLC.comp, pmap]
  | .cst a :: is, k, R, n, off, hR, ⟨⟨j₀, hc, hb⟩, hP⟩ => by
    simp only [List.map_cons, zeroI, SLC.comp, compIns, natG_length']
    rw [pmap_append, natG_length', pmap_natG W bt off j₀ _ _ hc hb]
    congr 1
    exact comp_pmap W z0 z1 bt is _ _ _ _ (upd_len hR n (List.length_range' ..)) hP
  | .add i j :: is, k, R, n, off, hR, ⟨hc, hP⟩ => by
    simp only [List.map_cons, zeroI, SLC.comp]
    rw [pmap_append, compIns_len_exact hR, pmap_none W bt off _ (fun x hx => hc x (by
      rw [compIns_len_exact hR] at hx; exact hx))]
    congr 1
    exact comp_pmap W z0 z1 bt is _ _ _ _ (upd_len hR n (compIns_len (z0 := z0) (z1 := z1) (k := k) hR _).2) hP
  | .sub i j :: is, k, R, n, off, hR, ⟨hc, hP⟩ => by
    simp only [List.map_cons, zeroI, SLC.comp]
    rw [pmap_append, compIns_len_exact hR, pmap_none W bt off _ (fun x hx => hc x (by
      rw [compIns_len_exact hR] at hx; exact hx))]
    congr 1
    exact comp_pmap W z0 z1 bt is _ _ _ _ (upd_len hR n (compIns_len (z0 := z0) (z1 := z1) (k := k) hR _).2) hP
  | .mul i j :: is, k, R, n, off, hR, ⟨hc, hP⟩ => by
    simp only [List.map_cons, zeroI, SLC.comp]
    rw [pmap_append, compIns_len_exact hR, pmap_none W bt off _ (fun x hx => hc x (by
      rw [compIns_len_exact hR] at hx; exact hx))]
    congr 1
    exact comp_pmap W z0 z1 bt is _ _ _ _ (upd_len hR n (compIns_len (z0 := z0) (z1 := z1) (k := k) hR _).2) hP
  | .sar i c :: is, k, R, n, off, hR, hP => by
    simp only [List.map_cons, zeroI, SLC.comp, compIns, List.nil_append, List.length_nil, Nat.add_zero]
    exact comp_pmap W z0 z1 bt is _ _ _ _ (upd_len hR n (compIns_len (z0 := z0) (z1 := z1) (k := k) hR (.sar i c)).2) hP

/-- **One division line patched.** -/
theorem line_patch (W z0 z1 k : ℕ) (R : ℕ → List ℕ) (reg n t : ℕ) (a₁ a₂ a₃ : ℤ) (bt : List ℕ)
    (hR : ∀ i, (R i).length = W)
    (h₁ : ∀ s < W, bt.getD s 0 = (a₁ % 2 ^ W).toNat / 2 ^ s % 2)
    (h₂ : ∀ s < W, bt.getD (W + s) 0 = (a₂ % 2 ^ W).toNat / 2 ^ s % 2)
    (h₃ : ∀ s < W, bt.getD (2 * W + s) 0 = (a₃ % 2 ^ W).toNat / 2 ^ s % 2) :
    (SLC.comp W z0 z1 k R n (insL a₁ a₂ a₃ reg n t)).1 =
        pmap W bt 0 (SLC.comp W z0 z1 k R n (insL 0 0 0 reg n t)).1 ∧
      (SLC.comp W z0 z1 k R n (insL 0 0 0 reg n t)).1.length = blk W := by
  refine ⟨?_, ?_⟩
  · rw [← insL_zero a₁ a₂ a₃]
    apply comp_pmap W z0 z1 bt _ k R n 0 hR
    simp only [insL, PCond]
    refine ⟨⟨0, fun t ht => by rw [cIdx_lo _ _ (by omega)], fun t ht => by simpa using h₁ t ht⟩,
      fun x hx => cIdx_A _ _ (by omega) (by omega),
      ⟨W, fun t ht => by rw [cIdx_c2 _ _ (by omega) (by omega)]; try (congr 1; omega), h₂⟩,
      fun x hx => cIdx_M _ _ (by omega) (by omega),
      ⟨2 * W, fun t ht => by rw [cIdx_c3 _ _ (by omega) (by omega)]; try (congr 1; omega), h₃⟩,
      fun x hx => cIdx_S _ _ (by omega), trivial⟩
  · rw [comp_len_exact _ _ _ _ hR]
    simp only [insL, List.map_cons, List.map_nil, insLen, List.sum_cons, List.sum_nil, blk]
    omega

theorem ptail_append (W : ℕ) (bt : List ℕ) (B G : List Gt) (hB : B.length = blk W) :
    ptail W bt (B ++ G) = pmap W bt 0 B ++ ptail W bt G := by
  simp only [ptail, pmap, List.length_append, List.range_add, List.map_append, List.map_map]
  congr 1
  · apply List.map_congr_left; intro i hi
    have hi' := List.mem_range.mp hi
    rw [pgate_eq, getD_append_left' _ _ _ hi', Nat.mod_eq_of_lt (by omega), Nat.zero_add]
  · apply List.map_congr_left; intro i _
    simp only [Function.comp_apply]
    rw [pgate_eq, pgate_eq, getD_append_right', hB, Nat.add_mod_left]

theorem linesI_succ (a₁ a₂ a₃ : ℤ) (regs : ℕ → ℕ) (n t L : ℕ) :
    linesI a₁ a₂ a₃ regs n t (L + 1) =
      insL a₁ a₂ a₃ (regs 0) n t ++ linesI a₁ a₂ a₃ (fun j => regs (j + 1)) (n + 7) t L := by
  simp only [linesI, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map, Nat.mul_zero,
    Nat.add_zero]
  congr 1
  apply List.flatMap_congr; intro j _
  congr 1; omega

theorem linesI_zero (a₁ a₂ a₃ : ℤ) (regs : ℕ → ℕ) (n t L : ℕ) :
    (linesI a₁ a₂ a₃ regs n t L).map zeroI = linesI 0 0 0 regs n t L := by
  simp only [linesI, List.map_flatMap, insL_zero]

/-- **The division block patched.** -/
theorem lines_patch (W z0 z1 : ℕ) (bt : List ℕ) (a₁ a₂ a₃ : ℤ) (t : ℕ)
    (h₁ : ∀ s < W, bt.getD s 0 = (a₁ % 2 ^ W).toNat / 2 ^ s % 2)
    (h₂ : ∀ s < W, bt.getD (W + s) 0 = (a₂ % 2 ^ W).toNat / 2 ^ s % 2)
    (h₃ : ∀ s < W, bt.getD (2 * W + s) 0 = (a₃ % 2 ^ W).toNat / 2 ^ s % 2) :
    ∀ (L : ℕ) (regs : ℕ → ℕ) (k : ℕ) (R : ℕ → List ℕ) (n : ℕ), (∀ i, (R i).length = W) →
      (SLC.comp W z0 z1 k R n (linesI a₁ a₂ a₃ regs n t L)).1 =
          ptail W bt (SLC.comp W z0 z1 k R n (linesI 0 0 0 regs n t L)).1 ∧
        (SLC.comp W z0 z1 k R n (linesI 0 0 0 regs n t L)).1.length = L * blk W
  | 0, _, _, _, _, _ => by simp [linesI, SLC.comp, ptail]
  | L + 1, regs, k, R, n, hR => by
    obtain ⟨l1, l2⟩ := line_patch W z0 z1 k R (regs 0) n t a₁ a₂ a₃ bt hR h₁ h₂ h₃
    have e1 : (SLC.comp W z0 z1 k R n (insL a₁ a₂ a₃ (regs 0) n t)).1.length =
        (SLC.comp W z0 z1 k R n (insL 0 0 0 (regs 0) n t)).1.length := by
      rw [← insL_zero a₁ a₂ a₃, comp_len_zero]
    have e2 : (SLC.comp W z0 z1 k R n (insL a₁ a₂ a₃ (regs 0) n t)).2 =
        (SLC.comp W z0 z1 k R n (insL 0 0 0 (regs 0) n t)).2 := by
      rw [← insL_zero a₁ a₂ a₃, comp_snd_zero]
    have hR' := comp_snd_len (z0 := z0) (z1 := z1) (insL 0 0 0 (regs 0) n t) k R n hR
    obtain ⟨i1, i2⟩ := lines_patch W z0 z1 bt a₁ a₂ a₃ t h₁ h₂ h₃ L (fun j => regs (j + 1))
      (k + (SLC.comp W z0 z1 k R n (insL 0 0 0 (regs 0) n t)).1.length)
      (SLC.comp W z0 z1 k R n (insL 0 0 0 (regs 0) n t)).2 (n + 7) hR'
    simp only [linesI_succ, comp_append, insL, List.length_cons, List.length_nil, Nat.reduceAdd]
      at i1 i2 l1 l2 e1 e2 ⊢
    refine ⟨?_, ?_⟩
    · rw [e1, e2, l1, i1, ptail_append _ _ _ _ l2]
    · rw [List.length_append, i2, l2]; ring

/-! ## The kernel gate word -/

theorem out_end' (k r h base : ℕ) : outBase k r h base + cells k h ≤ base + count k r h := by
  cases h <;> simp [outBase, cells, count]
  omega

theorem toNat_natCast_mod (c W : ℕ) : (((c : ℕ) : ℤ) % 2 ^ W).toNat = c % 2 ^ W := by
  rw [show ((2 : ℤ) ^ W) = ((2 ^ W : ℕ) : ℤ) by push_cast; rfl, ← Int.natCast_mod, Int.toNat_natCast]

theorem mod_bit (c W s : ℕ) (hs : s < W) : c % 2 ^ W / 2 ^ s % 2 = c / 2 ^ s % 2 := by
  have hW : 2 ^ W = 2 ^ s * 2 ^ (W - s) := by rw [← pow_add]; congr 1; omega
  rw [hW, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (dvd_pow_self 2 (by omega))]

theorem btab_getD (W d D s : ℕ) (hs : s < W) :
    (btab W d D).getD s 0 = c1 d D / 2 ^ s % 2 ∧ (btab W d D).getD (W + s) 0 = c2 d D / 2 ^ s % 2 ∧
      (btab W d D).getD (2 * W + s) 0 = c3 d / 2 ^ s % 2 := by
  simp only [btab, List.getD_eq_getElem?_getD]
  refine ⟨?_, ?_, ?_⟩
  · rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; omega)]
    simp [hs]
  · rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by simp)]
    simp [hs]
  · rw [List.getElem?_append_right (by simp; omega)]
    simp only [List.length_append, List.length_map, List.length_range]
    rw [show 2 * W + s - (W + W) = s by omega]
    simp [hs]

theorem assemble (W : ℕ) (bt : List ℕ) (a b : Gt) (G1 G2 : List Gt) (L : ℕ) (hL : G2.length = L) :
    a :: b :: (G1 ++ ptail W bt G2) =
      (a :: b :: (G1 ++ G2)).take ((a :: b :: (G1 ++ G2)).length - L) ++
        ptail W bt ((a :: b :: (G1 ++ G2)).drop ((a :: b :: (G1 ++ G2)).length - L)) := by
  have e : (a :: b :: (G1 ++ G2)).length - L = (a :: b :: G1).length := by
    simp only [List.length_cons, List.length_append, hL]; omega
  rw [e, show a :: b :: (G1 ++ G2) = (a :: b :: G1) ++ G2 by simp, List.take_left', List.drop_left']
  · simp
  · rfl
  · rfl

/-- **The gate identity**: the kernel gate word is the zeroed word circuit with its division block
patched by the bits of the three division constants. -/
theorem gs_eq (K : Kernel) :
    K.gs = (gates0 K).take (npre K) ++ ptail K.W (btab K.W (kd K) (kD K)) ((gates0 K).drop (npre K)) := by
  have hgs : K.gs = wcirc K.W (kb K) (letsProg (kb K)
      (expressions (generate K.q K.h (kb K) (IndexCost.contiguous K.k K.h 0)
        (IndexCost.contiguous K.k K.h (cells K.k K.h))) ++
       ExactProduct.divs (kd K) (kD K) (outBase K.k K.r K.h (kb K)) (cells K.k K.h))) :=
    ProductSetup.compiler_value _ _ _ _ _ _ _
  have hg0 : gates0 K = wcirc K.W (kb K) (letsProg (kb K)
      (expressions (generate K.q K.h (kb K) (IndexCost.contiguous K.k K.h 0)
        (IndexCost.contiguous K.k K.h (cells K.k K.h))) ++
       (ExactProduct.divs (kd K) (kD K) (outBase K.k K.r K.h (kb K)) (cells K.k K.h)).map zeroCst)) := rfl
  have hpre : (expressions (generate K.q K.h (kb K) (IndexCost.contiguous K.k K.h 0)
      (IndexCost.contiguous K.k K.h (cells K.k K.h)))).length = count K.k K.r K.h := by
    simp [expressions, generate_length]
  have htl : ExactProduct.divs (kd K) (kD K) (outBase K.k K.r K.h (kb K)) (cells K.k K.h) =
      (List.range (cells K.k K.h)).map
        (fun j => SignedDivision.divExpr (kd K) (kD K) (outBase K.k K.r K.h (kb K) + 0 + j)) := by
    simp only [ExactProduct.divs, Nat.add_zero]
    exact ofFn_val (fun j => SignedDivision.divExpr (kd K) (kD K) (outBase K.k K.r K.h (kb K) + j)) _
  have hout := out_end' K.k K.r K.h (kb K)
  have hbits : ∀ s < K.W, (btab K.W (kd K) (kD K)).getD s 0 =
      ((((2 ^ kd K * kD K : ℕ) : ℤ)) % 2 ^ K.W).toNat / 2 ^ s % 2 ∧
      (btab K.W (kd K) (kD K)).getD (K.W + s) 0 =
      ((((2 ^ (5 * kd K) + kD K - 1) / kD K : ℕ) : ℤ) % 2 ^ K.W).toNat / 2 ^ s % 2 ∧
      (btab K.W (kd K) (kD K)).getD (2 * K.W + s) 0 = ((((2 ^ kd K : ℕ) : ℤ)) % 2 ^ K.W).toNat / 2 ^ s % 2 := by
    intro s hs
    simp only [toNat_natCast_mod, mod_bit _ _ _ hs]
    exact btab_getD _ _ _ _ hs
  have hR0 : ∀ i, (inWords K.W i).length = K.W := fun i => by simp [inWords]
  rw [hgs, hg0]
  unfold wcirc letsProg
  rw [letsComp_append, letsComp_append, letsComp_zeroCst, htl,
    letsComp_divs _ _ _ _ 0 _ _ _ (by rw [hpre]; omega), linesI_zero, comp_append, comp_append]
  obtain ⟨E1, E2⟩ := lines_patch K.W _ _ (btab K.W (kd K) (kD K)) _ _ _ (5 * kd K)
    (fun s hs => (hbits s hs).1) (fun s hs => (hbits s hs).2.1) (fun s hs => (hbits s hs).2.2)
    (cells K.k K.h) _ _ _ _ (comp_snd_len _ _ _ _ hR0)
  rw [E1]
  rw [npre, hg0]
  unfold wcirc letsProg
  rw [letsComp_append, letsComp_zeroCst, htl,
    letsComp_divs _ _ _ _ 0 _ _ _ (by rw [hpre]; omega), linesI_zero, comp_append]
  exact assemble _ _ _ _ _ _ _ E2

end KernelTwin

end RandomSubcubic

end LinearQuerySynthesis

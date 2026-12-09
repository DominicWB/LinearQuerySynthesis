import LinearQuerySynthesis.Consistency.TerminalRows.TwinLX.P_TW9CircM
import LinearQuerySynthesis.Consistency.Candidates.W5k.G1aDefs
set_option autoImplicit false

/-!
* `portList_patch`: the word circuit of `WiredRowsFinish.complete` is the circuit of the program with
  its constants zeroed, its constant gates patched in order by `finBit`; the register words agree.
* `rho_eq_sqrt`: `rho b = ⌊√(2^(2b-1))⌋` for `b ≥ 1`, `rho 0 = 0`.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace RowsTwin

open IBC IBC.LP SLC TwinRC Elem OracleRecords WordNumerics HornerTwin

/-! ## Zeroing constants -/

/-- A word instruction with its constant zeroed. -/
def zeroI : WIns → WIns
  | .cst _ => .cst 0
  | .add i j => .add i j
  | .sub i j => .sub i j
  | .mul i j => .mul i j
  | .sar i c => .sar i c

/-- The constants of a word program, in order. -/
def csts : List WIns → List ℤ
  | [] => []
  | .cst c :: is => c :: csts is
  | .add _ _ :: is => csts is
  | .sub _ _ :: is => csts is
  | .mul _ _ :: is => csts is
  | .sar _ _ :: is => csts is

/-- The constants of an expression, in post-order. -/
def cstE : WExp → List ℤ
  | .var _ => []
  | .cst c => [c]
  | .add a b => cstE a ++ cstE b
  | .sub a b => cstE a ++ cstE b
  | .mul a b => cstE a ++ cstE b
  | .sar a _ => cstE a

theorem csts_append : ∀ (p q : List WIns), csts (p ++ q) = csts p ++ csts q
  | [], _ => rfl
  | .cst c :: p, q => by simp [csts, csts_append p q]
  | .add _ _ :: p, q => by simp [csts, csts_append p q]
  | .sub _ _ :: p, q => by simp [csts, csts_append p q]
  | .mul _ _ :: p, q => by simp [csts, csts_append p q]
  | .sar _ _ :: p, q => by simp [csts, csts_append p q]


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

theorem csts_comp (env : ℕ → ℕ) : ∀ (e : WExp) (n : ℕ), csts (e.comp env n).1 = cstE e
  | .var _, _ => rfl
  | .cst _, _ => rfl
  | .add a b, n => by
    simp only [WExp.comp, csts_append, csts_comp env a, csts_comp env b, cstE, csts, List.append_nil]
  | .sub a b, n => by
    simp only [WExp.comp, csts_append, csts_comp env a, csts_comp env b, cstE, csts, List.append_nil]
  | .mul a b, n => by
    simp only [WExp.comp, csts_append, csts_comp env a, csts_comp env b, cstE, csts, List.append_nil]
  | .sar a c, n => by
    simp only [WExp.comp, csts_append, csts_comp env a, cstE, csts, List.append_nil]

theorem letsComp_zeroCst : ∀ (es : List WExp) (env : ℕ → ℕ) (t n : ℕ),
    letsComp (es.map zeroCst) env t n = ((letsComp es env t n).1.map zeroI, (letsComp es env t n).2)
  | [], _, _, _ => rfl
  | e :: es, env, t, n => by
    simp only [List.map_cons, letsComp, comp_zeroCst env e n, List.length_map,
      letsComp_zeroCst es, List.map_append]

theorem csts_letsComp : ∀ (es : List WExp) (env : ℕ → ℕ) (t n : ℕ),
    csts (letsComp es env t n).1 = es.flatMap cstE
  | [], _, _, _ => rfl
  | e :: es, env, t, n => by
    simp only [letsComp, csts_append, csts_comp, csts_letsComp es, List.flatMap_cons]

theorem letsProg_zeroCst (n : ℕ) (es : List WExp) :
    letsProg n (es.map zeroCst) = (letsProg n es).map zeroI := by
  simp only [letsProg, letsComp_zeroCst]

theorem letsReg_zeroCst (n : ℕ) (es : List WExp) : letsReg n (es.map zeroCst) = letsReg n es := by
  funext u; simp only [letsReg, letsComp_zeroCst]

/-! ## Constant gates -/

/-- A constant gate. -/
def isC : Gt → Bool
  | .const _ => true
  | .not _ => false
  | .and _ _ => false
  | .xor _ _ => false

/-- No constant gate. -/
def NoC (gs : List Gt) : Prop := ∀ g ∈ gs, isC g = false


theorem patch_append_noC (f : ℕ → ZMod 2) : ∀ (gs hs : List Gt) (j : ℕ), NoC gs →
    patch f j (gs ++ hs) = gs ++ patch f j hs
  | [], _, _, _ => rfl
  | .const a :: _, _, _, h => by have := h (.const a) (by simp); simp [isC] at this
  | .not a :: gs, hs, j, h => by
    simp only [List.cons_append, patch, patch_append_noC f gs hs j (fun g hg => h g (by simp [hg]))]
  | .and a b :: gs, hs, j, h => by
    simp only [List.cons_append, patch, patch_append_noC f gs hs j (fun g hg => h g (by simp [hg]))]
  | .xor a b :: gs, hs, j, h => by
    simp only [List.cons_append, patch, patch_append_noC f gs hs j (fun g hg => h g (by simp [hg]))]

theorem noC_append {gs hs : List Gt} (h1 : NoC gs) (h2 : NoC hs) : NoC (gs ++ hs) := by
  intro g hg; rcases List.mem_append.mp hg with h | h
  exacts [h1 g h, h2 g h]

theorem noC_fullAdd (k a b c : ℕ) : NoC (fullAdd k a b c) := by
  intro g hg; simp only [fullAdd, List.mem_cons, List.not_mem_nil] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | h <;> simp_all [isC]

theorem noC_addW : ∀ (k : ℕ) (as bs : List ℕ) (c : ℕ), NoC (addW k as bs c)
  | _, [], _, _ => by intro g hg; simp [addW] at hg
  | _, _ :: _, [], _ => by intro g hg; simp [addW] at hg
  | k, a :: as, b :: bs, c => by
    simp only [addW]; exact noC_append (noC_fullAdd _ _ _ _) (noC_addW _ as bs _)

theorem noC_notW : ∀ (k : ℕ) (as : List ℕ), NoC (notW k as)
  | _, [] => by intro g hg; simp [notW] at hg
  | k, a :: as => by
    intro g hg; simp only [notW, List.mem_cons] at hg
    rcases hg with rfl | h
    · rfl
    · exact noC_notW _ as g h

theorem noC_andG (b : ℕ) (as : List ℕ) : NoC (andG b as) := by
  intro g hg; simp only [andG, List.mem_map] at hg; obtain ⟨_, _, rfl⟩ := hg; rfl

theorem noC_mulAux (W z0 : ℕ) (as : List ℕ) : ∀ (bs : List ℕ) (k : ℕ) (acc : List ℕ) (j : ℕ),
    NoC (mulAux W z0 as k acc j bs).1
  | [], _, _, _ => by intro g hg; simp [mulAux] at hg
  | b :: bs, k, acc, j => by
    simp only [mulAux]
    exact noC_append (noC_append (noC_andG _ _) (noC_addW _ _ _ _)) (noC_mulAux W z0 as bs _ _ _)

theorem noC_compIns (W z0 z1 k : ℕ) (R : ℕ → List ℕ) (ins : WIns) (h : ∀ c, ins ≠ .cst c) :
    NoC (compIns W z0 z1 k R ins).1 := by
  cases ins with
  | cst c => exact absurd rfl (h c)
  | add i j => exact noC_addW _ _ _ _
  | sub i j => exact noC_append (noC_notW _ _) (noC_addW _ _ _ _)
  | mul i j => exact noC_mulAux _ _ _ _ _ _ _
  | sar i c => intro g hg; simp [compIns] at hg

/-- Bit `s` of the `W`-bit two's complement of `c`. -/
def cbit (W : ℕ) (c : ℤ) (s : ℕ) : ZMod 2 := (((c % 2 ^ W).toNat / 2 ^ s % 2 : ℕ) : ZMod 2)

theorem natG_eq : ∀ (W x : ℕ), natG W x = (List.range W).map fun t => Gt.const ((x / 2 ^ t % 2 : ℕ) : ZMod 2) := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.TwinLX.TW9.natG_eq, *]

theorem patch_natG (f : ℕ → ZMod 2) : ∀ (W x j : ℕ) (hs : List Gt),
    patch f j (natG W x ++ hs) = ((List.range W).map fun t => Gt.const (f (j + t))) ++ patch f (j + W) hs
  | 0, _, j, hs => by simp [natG]
  | W + 1, x, j, hs => by
    rw [natG, List.cons_append, patch, patch_natG f W (x / 2) (j + 1) hs, List.range_succ_eq_map,
      List.map_cons, List.map_map]
    simp only [Nat.add_zero, List.cons_append]
    congr 2
    · refine List.map_congr_left (fun t _ => ?_)
      simp only [Function.comp_apply]
      congr 2; omega
    · congr 1; omega

theorem comp_snd_zero (W z0 z1 : ℕ) : ∀ (prog : List WIns) (k : ℕ) (R : ℕ → List ℕ) (n : ℕ),
    (SLC.comp W z0 z1 k R n (prog.map zeroI)).2 = (SLC.comp W z0 z1 k R n prog).2
  | [], _, _, _ => rfl
  | .cst c :: is, k, R, n => by
    simp only [List.map_cons, zeroI, SLC.comp, compIns, natG_length, comp_snd_zero W z0 z1 is]
  | .add a b :: is, k, R, n => by simp only [List.map_cons, zeroI, SLC.comp, comp_snd_zero W z0 z1 is]
  | .sub a b :: is, k, R, n => by simp only [List.map_cons, zeroI, SLC.comp, comp_snd_zero W z0 z1 is]
  | .mul a b :: is, k, R, n => by simp only [List.map_cons, zeroI, SLC.comp, comp_snd_zero W z0 z1 is]
  | .sar a b :: is, k, R, n => by simp only [List.map_cons, zeroI, SLC.comp, comp_snd_zero W z0 z1 is]

theorem comp_patch (W z0 z1 : ℕ) (f : ℕ → ZMod 2) : ∀ (prog : List WIns) (k : ℕ) (R : ℕ → List ℕ)
    (n j : ℕ), (∀ t < W * (csts prog).length, f (j + t) = cbit W ((csts prog).getD (t / W) 0) (t % W)) →
    (SLC.comp W z0 z1 k R n prog).1 = patch f j (SLC.comp W z0 z1 k R n (prog.map zeroI)).1
  | [], _, _, _, _, _ => rfl
  | .cst c :: is, k, R, n, j, hf => by
    simp only [List.map_cons, zeroI, SLC.comp, compIns, natG_length]
    rw [patch_natG, natG_eq]
    have hW : ∀ t < W, f (j + t) = cbit W c t := by
      intro t ht
      have := hf t (by simp only [csts, List.length_cons]; nlinarith)
      rw [Nat.div_eq_of_lt ht, Nat.mod_eq_of_lt ht] at this
      simpa [csts] using this
    congr 1
    · apply List.map_congr_left; intro t ht
      rw [hW t (List.mem_range.mp ht)]; rfl
    · apply comp_patch W z0 z1 f is
      intro t ht
      have hpos : 0 < W := by
        rcases Nat.eq_zero_or_pos W with h | h
        · simp [h] at ht
        · exact h
      have := hf (W + t) (by simp only [csts, List.length_cons]; nlinarith)
      rw [Nat.add_comm W t, Nat.add_div_right _ hpos, Nat.add_mod_right] at this
      rw [show j + W + t = j + (t + W) by omega, this]
      simp [csts]
  | .add a b :: is, k, R, n, j, hf => by
    simp only [List.map_cons, zeroI, SLC.comp]
    rw [patch_append_noC _ _ _ _ (noC_compIns _ _ _ _ _ _ (by simp))]
    congr 1; exact comp_patch W z0 z1 f is _ _ _ _ hf
  | .sub a b :: is, k, R, n, j, hf => by
    simp only [List.map_cons, zeroI, SLC.comp]
    rw [patch_append_noC _ _ _ _ (noC_compIns _ _ _ _ _ _ (by simp))]
    congr 1; exact comp_patch W z0 z1 f is _ _ _ _ hf
  | .mul a b :: is, k, R, n, j, hf => by
    simp only [List.map_cons, zeroI, SLC.comp]
    rw [patch_append_noC _ _ _ _ (noC_compIns _ _ _ _ _ _ (by simp))]
    congr 1; exact comp_patch W z0 z1 f is _ _ _ _ hf
  | .sar a b :: is, k, R, n, j, hf => by
    simp only [List.map_cons, zeroI, SLC.comp]
    rw [patch_append_noC _ _ _ _ (noC_compIns _ _ _ _ _ _ (by simp))]
    congr 1; exact comp_patch W z0 z1 f is _ _ _ _ hf

/-! ## The constants of `complete` -/

theorem cstE_expr {α : Type} (fm : WiredRows.Form α) (get : α → ℕ) : cstE (WiredRows.expr fm get) = [] := by
  obtain ⟨b, m⟩ := fm
  cases b <;> cases m with
  | one => rfl
  | two s i j => cases s <;> rfl

theorem cstE_program {d : ℕ} (k : ℕ) : ∀ (rs : List (Fin d → Row d)) (o : ℕ),
    (WiredRows.program k rs o).flatMap cstE = []
  | [], _ => rfl
  | r :: rs, o => by
    rw [WiredRows.program, List.flatMap_append, cstE_program k rs, List.append_nil, List.flatMap_eq_nil_iff]
    intro e he
    obtain ⟨a, rfl⟩ := List.mem_ofFn.mp he
    exact cstE_expr _ _

theorem cstE_finBlock (d k b E o : ℕ) :
    (WiredRowsFinish.finBlock d k b E o).flatMap cstE =
      (List.finRange (d * (k * 2))).flatMap fun _ => [(2 : ℤ) ^ b, (WiredRowsFinish.rho b : ℤ)] := by
  rw [WiredRowsFinish.finBlock, List.ofFn_eq_map, List.flatMap_map]
  rfl

theorem pairs_length {α : Type} (A B : ℤ) : ∀ l : List α, (l.flatMap fun _ => [A, B]).length = 2 * l.length
  | [] => rfl
  | _ :: l => by simp only [List.flatMap_cons, List.length_append, pairs_length A B l, List.length_cons, List.length_nil]; ring

theorem pairs_getD {α : Type} (A B : ℤ) : ∀ (l : List α) (i : ℕ), i < 2 * l.length →
    (l.flatMap fun _ => [A, B]).getD i 0 = if i % 2 = 0 then A else B
  | [], i, h => by simp at h
  | _ :: _, 0, _ => by simp
  | _ :: _, 1, _ => by simp
  | _ :: l, i + 2, h => by
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.getD_cons_succ]
    rw [pairs_getD A B l i (by simp only [List.length_cons] at h; omega), Nat.add_mod_right]

theorem cbit_nat (W x s : ℕ) (hs : s < W) : cbit W (x : ℤ) s = ((x / 2 ^ s % 2 : ℕ) : ZMod 2) := by
  unfold cbit
  have h1 : ((x : ℤ) % 2 ^ W).toNat = x % 2 ^ W := by
    rw [show ((2 : ℤ) ^ W) = ((2 ^ W : ℕ) : ℤ) by push_cast; rfl, ← Int.natCast_mod, Int.toNat_natCast]
  have hW : 2 ^ W = 2 ^ s * 2 ^ (W - s) := by rw [← pow_add]; congr 1; omega
  rw [h1, hW, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (dvd_pow_self 2 (by omega))]

/-! ## The patch identity -/

/-- **The patch** (`portList_patch` of the interface, proved here under a new name). -/
theorem portList_patch {d : ℕ} (W b E base z₀ z₁ : ℕ) (pins : ℕ → List ℕ)
    (rs : List (Fin d → Row d)) :
    (WiredRowsPort.portList d W b E base z₀ z₁ pins rs).1 =
        patch (finBit W b) 0 (SLC.comp W z₀ z₁ base pins (WiredRows.cells d d)
          (letsProg (WiredRows.cells d d) ((WiredRowsFinish.complete d b E rs).map zeroCst))).1 ∧
      ∀ u, (WiredRowsPort.portList d W b E base z₀ z₁ pins rs).2
          (letsReg (WiredRows.cells d d) (WiredRowsFinish.complete d b E rs) u) =
        (SLC.comp W z₀ z₁ base pins (WiredRows.cells d d)
          (letsProg (WiredRows.cells d d) ((WiredRowsFinish.complete d b E rs).map zeroCst))).2
          (letsReg (WiredRows.cells d d) ((WiredRowsFinish.complete d b E rs).map zeroCst) u) := by
  rw [letsProg_zeroCst, letsReg_zeroCst, comp_snd_zero]
  refine ⟨?_, fun _ => rfl⟩
  apply comp_patch
  have hc : csts (letsProg (WiredRows.cells d d) (WiredRowsFinish.complete d b E rs)) =
      (List.finRange (d * (d * 2))).flatMap fun _ => [(2 : ℤ) ^ b, (WiredRowsFinish.rho b : ℤ)] := by
    rw [letsProg, csts_letsComp, WiredRowsFinish.complete, List.flatMap_append, cstE_program,
      List.nil_append, cstE_finBlock]
  intro t ht
  rw [hc] at ht ⊢
  rw [pairs_length, List.length_finRange] at ht
  have hpos : 0 < W := by
    rcases Nat.eq_zero_or_pos W with h | h
    · simp [h] at ht
    · exact h
  have htW : t / W < 2 * (d * (d * 2)) := by
    rw [Nat.div_lt_iff_lt_mul hpos]; linarith
  rw [pairs_getD _ _ _ _ (by rw [List.length_finRange]; exact htW), Nat.zero_add, finBit]
  split_ifs with h
  · rw [show ((2 : ℤ) ^ b) = ((2 ^ b : ℕ) : ℤ) by push_cast; rfl, cbit_nat _ _ _ (Nat.mod_lt _ hpos)]
  · rw [cbit_nat _ _ _ (Nat.mod_lt _ hpos)]

/-! ## `rho` -/

/-- **`rho` is an integer square root** (`rho_eq_sqrt` of the interface). -/
theorem rho_eq_sqrt (b : ℕ) :
    WiredRowsFinish.rho b = if b = 0 then 0 else Nat.sqrt (2 ^ (2 * b - 1)) := by
  unfold WiredRowsFinish.rho
  split_ifs with hb
  · subst hb
    rw [show ⌊(1 / 2 : ℚ) * 4 ^ 0⌋₊ = 0 from Nat.floor_eq_zero.mpr (by norm_num)]
    rfl
  · obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
    have h : (1 / 2 : ℚ) * 4 ^ (c + 1) = ((2 ^ (2 * (c + 1) - 1) : ℕ) : ℚ) := by
      rw [show 2 * (c + 1) - 1 = 2 * c + 1 by omega]
      push_cast
      rw [pow_succ, pow_succ, pow_mul]
      norm_num
      ring
    rw [h, Nat.floor_natCast]

end RowsTwin

end RandomSubcubic

end LinearQuerySynthesis

import LinearQuerySynthesis.Consistency.SubcubicWriter.W5u.G1dSub

set_option autoImplicit false

/-!
Pure facts about `WiredPhase.Layout.numbered` used by `phaseGates_twin_stmt` and `phaseRefs_twin_stmt`:
* `phProg_eq`, `phCirc_eq`, `phOut_eq`: the phase program has only `XE.e` entries, so its extended
  circuit is the word circuit of the let-program `phW` (bridges `xcomp_map_w`, `xletsComp_map_e`);
* `encLEs_zero`: the TwinLX encoding of the zeroed program, entry by entry;
* `wbits_phW`: the patch bits of the program, entry by entry;
* `letsOK_zero`, `prim0_spec`, `patch_reads`, `patch_length`: structural facts consumed by `wcircLets_twin` and `link_twin`.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace FrontTwin

namespace PhT

open IBC IBC.LP SLC TwinRC Refined Refined.PhaseC Refined.XC

/-! ## The phase program as a let-program -/

/-- **The phase program as word expressions** (`phProg` without the `XE.e` wrappers). -/
def phW (nZ s K b : ℕ) (a : ℕ → ℕ → ℕ) (wr wi : ℤ) : List WExp :=
  List.ofFn (fun j : Fin s => expE nZ K a j) ++
    (List.ofFn (fun p : Fin (s * K) => PhaseC.bitE nZ (p / K) (p % K)) ++
      List.ofFn (fun p : Fin (s * (2 * (K + 1))) => xEnt nZ s K b wr wi p))

theorem phProg_eq (nZ s K b : ℕ) (a : ℕ → ℕ → ℕ) (wr wi : ℤ) :
    phProg nZ s K b a wr wi = (phW nZ s K b a wr wi).map XE.e := by
  simp only [phProg, phW, List.map_append, List.map_ofFn]
  rfl

theorem xcomp_map_w (W z0 z1 : ℕ) : ∀ (prog : List WIns) (k : ℕ) (R : ℕ → List ℕ) (n : ℕ),
    xcomp W z0 z1 k R n (prog.map XIns.w) = SLC.comp W z0 z1 k R n prog
  | [], _, _, _ => rfl
  | ins :: is, k, R, n => by
    simp only [List.map_cons, xcomp, SLC.comp]
    rw [show xcompIns W z0 z1 k R (XIns.w ins) = compIns W z0 z1 k R ins from rfl, xcomp_map_w W z0 z1 is]

theorem xletsComp_map_e : ∀ (es : List WExp) (env : ℕ → ℕ) (t n : ℕ),
    xletsComp (es.map XE.e) env t n = ((letsComp es env t n).1.map XIns.w, (letsComp es env t n).2)
  | [], _, _, _ => rfl
  | e :: es, env, t, n => by
    simp only [List.map_cons, xletsComp, letsComp, XE.comp, List.length_map, xletsComp_map_e es,
      List.map_append]

theorem phCirc_eq (nZ s K b : ℕ) (a : ℕ → ℕ → ℕ) (wr wi : ℤ) (W : ℕ) :
    phCirc nZ s K b a wr wi W = wcirc W nZ (letsProg nZ (phW nZ s K b a wr wi)) := by
  simp only [phCirc, xwcirc, wcirc, xletsProg, letsProg, phProg_eq, xletsComp_map_e, xcomp_map_w]

theorem phOut_eq (nZ s K b : ℕ) (a : ℕ → ℕ → ℕ) (wr wi : ℤ) (W u : ℕ) :
    phOut nZ s K b a wr wi W u =
      wout W nZ (letsProg nZ (phW nZ s K b a wr wi)) (letsReg nZ (phW nZ s K b a wr wi) u) := by
  simp only [phOut, xwout, wout, xletsProg, letsProg, xletsReg, letsReg, phProg_eq, xletsComp_map_e,
    xcomp_map_w]

/-! ## Zeroed constants -/

theorem varsLt_zero {t : ℕ} : ∀ e : WExp, (RowsTwin.zeroCst e).VarsLt t ↔ e.VarsLt t
  | .var _ => Iff.rfl
  | .cst _ => Iff.rfl
  | .add a b => by simp only [RowsTwin.zeroCst, WExp.VarsLt, varsLt_zero a, varsLt_zero b]
  | .sub a b => by simp only [RowsTwin.zeroCst, WExp.VarsLt, varsLt_zero a, varsLt_zero b]
  | .mul a b => by simp only [RowsTwin.zeroCst, WExp.VarsLt, varsLt_zero a, varsLt_zero b]
  | .sar a _ => by simp only [RowsTwin.zeroCst, WExp.VarsLt, varsLt_zero a]

theorem size_zero : ∀ e : WExp, (RowsTwin.zeroCst e).size = e.size
  | .var _ => rfl
  | .cst _ => rfl
  | .add a b => by simp only [RowsTwin.zeroCst, WExp.size, size_zero a, size_zero b]
  | .sub a b => by simp only [RowsTwin.zeroCst, WExp.size, size_zero a, size_zero b]
  | .mul a b => by simp only [RowsTwin.zeroCst, WExp.size, size_zero a, size_zero b]
  | .sar a _ => by simp only [RowsTwin.zeroCst, WExp.size, size_zero a]

theorem letsOK_phW (nZ s K b : ℕ) (a : ℕ → ℕ → ℕ) (wr wi : ℤ) : LetsOK (phW nZ s K b a wr wi) nZ := by
  have h := phProg_ok (nZ := nZ) (s := s) (K := K) (b := b) (a := a) (wr := wr) (wi := wi)
  rw [phProg_eq] at h
  intro j hj
  have := h j (by simpa using hj)
  simpa [XE.VarsLt] using this

theorem letsOK_zero (nZ s K b : ℕ) (a : ℕ → ℕ → ℕ) (wr wi : ℤ) :
    LetsOK ((phW nZ s K b a wr wi).map RowsTwin.zeroCst) nZ := by
  intro j hj
  simp only [List.getElem_map]
  exact (varsLt_zero _).2 (letsOK_phW nZ s K b a wr wi j (by simpa using hj))

/-- Every constant instruction is `cst 0`. -/
def ZeroC : WIns → Prop
  | .cst c => c = 0
  | _ => True

theorem comp_zeroC (env : ℕ → ℕ) : ∀ (e : WExp) (n : ℕ), ∀ ins ∈ ((RowsTwin.zeroCst e).comp env n).1, ZeroC ins
  | .var _, _ => by simp [RowsTwin.zeroCst, WExp.comp]
  | .cst _, _ => by simp [RowsTwin.zeroCst, WExp.comp, ZeroC]
  | .add a b, n => by
    intro ins h
    simp only [RowsTwin.zeroCst, WExp.comp, List.mem_append, List.mem_singleton] at h
    rcases h with (h | h) | h
    · exact comp_zeroC env a n ins h
    · exact comp_zeroC env b _ ins h
    · subst h; trivial
  | .sub a b, n => by
    intro ins h
    simp only [RowsTwin.zeroCst, WExp.comp, List.mem_append, List.mem_singleton] at h
    rcases h with (h | h) | h
    · exact comp_zeroC env a n ins h
    · exact comp_zeroC env b _ ins h
    · subst h; trivial
  | .mul a b, n => by
    intro ins h
    simp only [RowsTwin.zeroCst, WExp.comp, List.mem_append, List.mem_singleton] at h
    rcases h with (h | h) | h
    · exact comp_zeroC env a n ins h
    · exact comp_zeroC env b _ ins h
    · subst h; trivial
  | .sar a _, n => by
    intro ins h
    simp only [RowsTwin.zeroCst, WExp.comp, List.mem_append, List.mem_singleton] at h
    rcases h with h | h
    · exact comp_zeroC env a n ins h
    · subst h; trivial

theorem letsComp_zeroC : ∀ (es : List WExp) (env : ℕ → ℕ) (t n : ℕ),
    ∀ ins ∈ (letsComp (es.map RowsTwin.zeroCst) env t n).1, ZeroC ins
  | [], _, _, _ => by simp [letsComp]
  | e :: es, env, t, n => by
    intro ins h
    simp only [List.map_cons, letsComp, List.mem_append] at h
    rcases h with h | h
    · exact comp_zeroC env e n ins h
    · exact letsComp_zeroC es _ _ _ ins h

theorem wexec_zero : ∀ (prog : List WIns) (n : ℕ), (∀ ins ∈ prog, ZeroC ins) →
    ∀ m, wexec (fun _ => 0) n prog m = 0
  | [], _, _, _ => rfl
  | ins :: is, n, h, m => by
    have hv : ins.val (fun _ => 0) = 0 := by
      have := h ins (by simp)
      cases ins with
      | cst c => exact this
      | add i j => simp [WIns.val]
      | sub i j => simp [WIns.val]
      | mul i j => simp [WIns.val]
      | sar i c => simp [WIns.val]
    rw [wexec, hv]
    have e : Function.update (fun _ : ℕ => (0 : ℤ)) n 0 = fun _ => 0 := by
      funext x; by_cases hx : x = n <;> simp [hx]
    rw [e]
    exact wexec_zero is (n + 1) (fun i hi => h i (by simp [hi])) m

/-- The zeroed phase circuit (`G0`'s `wcircLets_twin` writes it). -/
def prim0 (nZ s K b : ℕ) (a : ℕ → ℕ → ℕ) (wr wi : ℤ) (W : ℕ) : List Gt :=
  wcirc W nZ (letsProg nZ ((phW nZ s K b a wr wi).map RowsTwin.zeroCst))

theorem prim0_spec (nZ s K b : ℕ) (a : ℕ → ℕ → ℕ) (wr wi : ℤ) {W : ℕ} (hW : 1 ≤ W) :
    WF (nZ * W) (prim0 nZ s K b a wr wi W) ∧
      (prim0 nZ s K b a wr wi W).length ≤
        2 + 6 * W ^ 2 * letsSize ((phW nZ s K b a wr wi).map RowsTwin.zeroCst) := by
  set es := (phW nZ s K b a wr wi).map RowsTwin.zeroCst
  have hok := letsOK_zero nZ s K b a wr wi
  have henv : WExp.EnvOK id nZ nZ (fun _ => 0) (fun _ => 0) := fun u hu => ⟨hu, rfl⟩
  obtain ⟨hwf, hlen, -, -⟩ := letsComp_spec es id nZ nZ (fun _ => 0) (fun _ => 0) hok henv
  have hz : ∀ m, wexec (fun _ => 0) nZ (letsComp es id nZ nZ).1 m = 0 :=
    wexec_zero _ nZ (letsComp_zeroC _ id nZ nZ)
  obtain ⟨h1, -, h3⟩ := wcirc_spec hW hwf (fun _ => 0) (fun m _ => by
    rw [hz m]; exact ⟨by simp, by positivity⟩)
  rw [hlen] at h3
  exact ⟨h1, h3⟩

theorem reads_mono {k k' : ℕ} (h : k ≤ k') : ∀ {g : Gt}, g.Reads k → g.Reads k'
  | .const _, _ => trivial
  | .not _, hg => lt_of_lt_of_le hg h
  | .and _ _, hg => ⟨lt_of_lt_of_le hg.1 h, lt_of_lt_of_le hg.2 h⟩
  | .xor _ _, hg => ⟨lt_of_lt_of_le hg.1 h, lt_of_lt_of_le hg.2 h⟩

theorem reads_of_WF {k : ℕ} {gs : List Gt} (h : WF k gs) : ∀ g ∈ gs, g.Reads (k + gs.length) := by
  intro g hg
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg
  exact reads_mono (by omega) (h j hj)

theorem patch_length (f : ℕ → ZMod 2) : ∀ (j : ℕ) (gs : List Gt), (RowsTwin.patch f j gs).length = gs.length
  | _, [] => rfl
  | j, .const _ :: gs => by simp [RowsTwin.patch, patch_length f (j + 1) gs]
  | j, .not _ :: gs => by simp [RowsTwin.patch, patch_length f j gs]
  | j, .and _ _ :: gs => by simp [RowsTwin.patch, patch_length f j gs]
  | j, .xor _ _ :: gs => by simp [RowsTwin.patch, patch_length f j gs]

theorem patch_reads (f : ℕ → ZMod 2) {k : ℕ} : ∀ (j : ℕ) (gs : List Gt), (∀ g ∈ gs, g.Reads k) →
    ∀ g ∈ RowsTwin.patch f j gs, g.Reads k
  | _, [], _ => by simp [RowsTwin.patch]
  | j, .const _ :: gs, h => by
    intro g hg
    simp only [RowsTwin.patch, List.mem_cons] at hg
    rcases hg with rfl | hg
    · trivial
    · exact patch_reads f (j + 1) gs (fun g hg => h g (by simp [hg])) g hg
  | j, .not i :: gs, h => by
    intro g hg
    simp only [RowsTwin.patch, List.mem_cons] at hg
    rcases hg with rfl | hg
    · exact h _ (by simp)
    · exact patch_reads f j gs (fun g hg => h g (by simp [hg])) g hg
  | j, .and i i' :: gs, h => by
    intro g hg
    simp only [RowsTwin.patch, List.mem_cons] at hg
    rcases hg with rfl | hg
    · exact h _ (by simp)
    · exact patch_reads f j gs (fun g hg => h g (by simp [hg])) g hg
  | j, .xor i i' :: gs, h => by
    intro g hg
    simp only [RowsTwin.patch, List.mem_cons] at hg
    rcases hg with rfl | hg
    · exact h _ (by simp)
    · exact patch_reads f j gs (fun g hg => h g (by simp [hg])) g hg

/-! ## The encoding of the zeroed program -/

/-- One term `0 · z_n` of the zeroed exponent sum, and its addition. -/
def encT (n : ℕ) : List ℤ := [1, 0, 0, 0, 4, -1, (n : ℤ), 0, 2, -3, -1, 0]

/-- The zeroed exponent sum `∑_{t < nZ} 0 · z_t`. -/
def encS (nZ : ℕ) : List ℤ := [1, 0, 0, 0] ++ (List.range nZ).flatMap encT

/-- **An exponent entry**, zeroed. -/
def encE1 (nZ K : ℕ) : List ℤ :=
  encS nZ ++ [1, 0, 0, 0] ++ encS nZ ++
    [5, -1, (K : ℤ), 0, 4, -((3 * nZ + 3 : ℕ) : ℤ), -1, 0, 3, -((3 * nZ + 5 : ℕ) : ℤ), -1, 0, 6, -1, 0, 0]

/-- **A bit entry**, zeroed (`c` the exponent variable, `i` the bit). -/
def encE2 (c i : ℕ) : List ℤ :=
  [5, (c : ℤ), (i : ℤ), 0, 1, 0, 0, 0, 5, (c : ℤ), ((i + 1 : ℕ) : ℤ), 0, 4, -2, -1, 0, 3, -4, -1, 0, 6, -1, 0, 0]

/-- A chain constant, zeroed. -/
def encEc : List ℤ := [1, 0, 0, 0, 6, -1, 0, 0]

/-- **A chain step, part `0`**, zeroed (`x0 x1` the previous chain words, `bv` the bit, `sh = 2b`). -/
def encE30 (x0 x1 bv sh : ℕ) : List ℤ :=
  [4, (x0 : ℤ), (x0 : ℤ), 0, 4, (x1 : ℤ), (x1 : ℤ), 0, 3, -2, -1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 4, (bv : ℤ), -1, 0, 2, -3, -1, 0,
    4, -5, -1, 0, 1, 0, 0, 0, 4, (x0 : ℤ), (x1 : ℤ), 0, 4, -2, -1, 0, 1, 0, 0, 0, 4, (bv : ℤ), -1, 0, 4, -3, -1, 0,
    3, -7, -1, 0, 5, -1, (sh : ℤ), 0, 6, -1, 0, 0]

/-- **A chain step, part `1`**, zeroed. -/
def encE31 (x0 x1 bv sh : ℕ) : List ℤ :=
  [4, (x0 : ℤ), (x0 : ℤ), 0, 4, (x1 : ℤ), (x1 : ℤ), 0, 3, -2, -1, 0, 1, 0, 0, 0, 4, (bv : ℤ), -1, 0, 4, -3, -1, 0, 1, 0, 0, 0,
    4, (x0 : ℤ), (x1 : ℤ), 0, 4, -2, -1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 4, (bv : ℤ), -1, 0, 2, -3, -1, 0, 4, -5, -1, 0,
    2, -9, -1, 0, 5, -1, (sh : ℤ), 0, 6, -1, 0, 0]

/-- **A chain entry**, zeroed. -/
def encE3 (nZ s K b p : ℕ) : List ℤ :=
  if p % (2 * (K + 1)) / 2 = 0 then encEc
  else if p % (2 * (K + 1)) % 2 = 0 then
    encE30 (xI nZ s K (p / (2 * (K + 1))) (p % (2 * (K + 1)) / 2 - 1) 0)
      (xI nZ s K (p / (2 * (K + 1))) (p % (2 * (K + 1)) / 2 - 1) 1)
      (bI nZ s K (p / (2 * (K + 1))) (K - 1 - (p % (2 * (K + 1)) / 2 - 1))) (2 * b)
  else
    encE31 (xI nZ s K (p / (2 * (K + 1))) (p % (2 * (K + 1)) / 2 - 1) 0)
      (xI nZ s K (p / (2 * (K + 1))) (p % (2 * (K + 1)) / 2 - 1) 1)
      (bI nZ s K (p / (2 * (K + 1))) (K - 1 - (p % (2 * (K + 1)) / 2 - 1))) (2 * b)

/-- **The encoding of the zeroed phase program.** -/
def encPh (nZ s K b : ℕ) : List ℤ :=
  (List.range s).flatMap (fun _ => encE1 nZ K) ++
    ((List.range (s * K)).flatMap (fun p => encE2 (nZ + p / K) (p % K)) ++
      (List.range (s * (2 * (K + 1)))).flatMap (encE3 nZ s K b))

theorem flatMap_ofFn {α β : Type} : ∀ {n : ℕ} (f : Fin n → α) (g : α → List β) (h : ℕ → List β),
    (∀ i : Fin n, g (f i) = h i) → (List.ofFn f).flatMap g = (List.range n).flatMap h
  | 0, _, _, _, _ => rfl
  | n + 1, f, g, h, hfg => by
    rw [List.ofFn_succ', List.range_succ, List.concat_eq_append, List.flatMap_append, List.flatMap_append,
      flatMap_ofFn (fun i : Fin n => f i.castSucc) g h (fun i => hfg i.castSucc)]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [hfg (Fin.last n)]
    rfl

@[simp] theorem opd_var (d t : ℕ) : TwinLX.opd d (.var t) = (t : ℤ) := rfl
@[simp] theorem opd_cst (d : ℕ) (c : ℤ) : TwinLX.opd d (.cst c) = -(d : ℤ) := rfl
@[simp] theorem opd_add (d : ℕ) (x y : WExp) : TwinLX.opd d (.add x y) = -(d : ℤ) := rfl
@[simp] theorem opd_sub (d : ℕ) (x y : WExp) : TwinLX.opd d (.sub x y) = -(d : ℤ) := rfl
@[simp] theorem opd_mul (d : ℕ) (x y : WExp) : TwinLX.opd d (.mul x y) = -(d : ℤ) := rfl
@[simp] theorem opd_sar (d : ℕ) (x : WExp) (c : ℕ) : TwinLX.opd d (.sar x c) = -(d : ℤ) := rfl

theorem zero_sumE (f : ℕ → WExp) : ∀ n, RowsTwin.zeroCst (ChildC.sumE f n) = ChildC.sumE (fun t => RowsTwin.zeroCst (f t)) n
  | 0 => rfl
  | n + 1 => by simp only [ChildC.sumE, RowsTwin.zeroCst, zero_sumE f n]

theorem opd_sumE (f : ℕ → WExp) (d : ℕ) : ∀ n, TwinLX.opd d (ChildC.sumE f n) = -(d : ℤ)
  | 0 => rfl
  | _ + 1 => rfl

theorem size_sumT : ∀ n, (ChildC.sumE (fun t => WExp.mul (.cst 0) (.var t)) n).size = 3 * n + 1
  | 0 => rfl
  | n + 1 => by simp only [ChildC.sumE, WExp.size, size_sumT n]; ring

theorem encWE_sumT : ∀ n, TwinLX.encWE (ChildC.sumE (fun t => WExp.mul (.cst 0) (.var t)) n) = encS n
  | 0 => rfl
  | n + 1 => by
    simp only [ChildC.sumE, TwinLX.encWE, encWE_sumT n, encS, List.range_succ, List.flatMap_append,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc, opd_sumE, WExp.size, opd_mul,
      opd_cst, opd_var, encT]
    simp

theorem encLE_expE (nZ K : ℕ) (a : ℕ → ℕ → ℕ) (j : ℕ) :
    TwinLX.encLE (LX.LE.e (RowsTwin.zeroCst (expE nZ K a j))) = encE1 nZ K := by
  have hs : RowsTwin.zeroCst (sumA nZ a j) = ChildC.sumE (fun t => WExp.mul (.cst 0) (.var t)) nZ := by
    rw [sumA, zero_sumE]; rfl
  simp only [expE, RowsTwin.zeroCst, hs, TwinLX.encLE, TwinLX.encWE, encWE_sumT, opd_sumE, opd_cst, opd_mul,
    opd_sar, opd_sub, WExp.size, size_sumT, encE1, List.append_assoc, List.cons_append, List.nil_append]
  simp only [List.append_cancel_left_eq, List.cons.injEq]
  push_cast
  simp only [true_and, and_true]
  constructor <;> ring

theorem encLE_bitE (nZ j i : ℕ) :
    TwinLX.encLE (LX.LE.e (RowsTwin.zeroCst (bitE nZ j i))) = encE2 (nZ + j) i := by
  simp [PhaseC.bitE, cI, RowsTwin.zeroCst, TwinLX.encLE, TwinLX.encWE, WExp.size, encE2]

theorem encLE_xEnt (nZ s K b : ℕ) (wr wi : ℤ) (p : ℕ) :
    TwinLX.encLE (LX.LE.e (RowsTwin.zeroCst (xEnt nZ s K b wr wi p))) = encE3 nZ s K b p := by
  unfold xEnt encE3
  split_ifs with h0 h1 h2
  · simp [RowsTwin.zeroCst, TwinLX.encLE, TwinLX.encWE, encEc]
  · simp [RowsTwin.zeroCst, TwinLX.encLE, TwinLX.encWE, encEc]
  · simp only [stepE, h2, ↓reduceIte]
    simp [RowsTwin.zeroCst, TwinLX.encLE, TwinLX.encWE, WExp.size, encE30]
  · simp only [stepE, h2, ↓reduceIte]
    simp [RowsTwin.zeroCst, TwinLX.encLE, TwinLX.encWE, WExp.size, encE31]

theorem encLEs_zero (nZ s K b : ℕ) (a : ℕ → ℕ → ℕ) (wr wi : ℤ) :
    TwinLX.encLEs (((phW nZ s K b a wr wi).map RowsTwin.zeroCst).map LX.LE.e) = encPh nZ s K b := by
  simp only [TwinLX.encLEs, phW, List.map_append, List.flatMap_append, encPh, List.map_ofFn,
    Function.comp_def]
  rw [
    flatMap_ofFn _ _ (fun _ => encE1 nZ K) (fun j => encLE_expE nZ K a j),
    flatMap_ofFn _ _ (fun p => encE2 (nZ + p / K) (p % K)) (fun p => encLE_bitE nZ _ _),
    flatMap_ofFn _ _ (encE3 nZ s K b) (fun p => encLE_xEnt nZ s K b wr wi p)]

/-! ## Lengths -/

theorem encWE_length : ∀ e : WExp, (TwinLX.encWE e).length = 4 * e.size
  | .var _ => rfl
  | .cst _ => rfl
  | .add a b => by simp only [TwinLX.encWE, List.length_append, encWE_length a, encWE_length b, WExp.size]; simp; ring
  | .sub a b => by simp only [TwinLX.encWE, List.length_append, encWE_length a, encWE_length b, WExp.size]; simp; ring
  | .mul a b => by simp only [TwinLX.encWE, List.length_append, encWE_length a, encWE_length b, WExp.size]; simp; ring
  | .sar a _ => by simp only [TwinLX.encWE, List.length_append, encWE_length a, WExp.size]; simp; ring

theorem letsSize_le_enc : ∀ es : List WExp, 4 * letsSize es ≤ (TwinLX.encLEs (es.map LX.LE.e)).length
  | [] => by simp [letsSize, TwinLX.encLEs]
  | e :: es => by
    have ih := letsSize_le_enc es
    simp only [letsSize, TwinLX.encLEs] at ih
    simp only [letsSize, List.map_cons, List.sum_cons, TwinLX.encLEs, List.flatMap_cons, List.length_append,
      TwinLX.encLE, encWE_length, List.length_cons, List.length_nil]
    omega

theorem encS_length (nZ : ℕ) : (encS nZ).length = 12 * nZ + 4 := by
  simp only [encS, List.length_append, List.length_flatMap, encT]
  simp; ring

theorem encE3_length_le (nZ s K b p : ℕ) : (encE3 nZ s K b p).length ≤ 68 := by
  unfold encE3; split_ifs <;> simp [encEc, encE30, encE31]

theorem length_flatMap_le {α : Type} (g : ℕ → List α) (c : ℕ) :
    ∀ n, (∀ i < n, (g i).length ≤ c) → ((List.range n).flatMap g).length ≤ n * c
  | 0, _ => by simp
  | n + 1, h => by
    rw [List.range_succ, List.flatMap_append, List.length_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have := length_flatMap_le g c n (fun i hi => h i (by omega))
    have := h n (by omega)
    rw [Nat.succ_mul]; omega

theorem encPh_length_le (nZ s K b : ℕ) : (encPh nZ s K b).length ≤ 200 * (s + 1) * (nZ + K + 1) := by
  have h1 := length_flatMap_le (fun _ => encE1 nZ K) (24 * nZ + 28) s (fun i _ => by
    simp [encE1, encS_length]; omega)
  have h2 := length_flatMap_le (fun p => encE2 (nZ + p / K) (p % K)) 24 (s * K) (fun i _ => by simp [encE2])
  have h3 := length_flatMap_le (encE3 nZ s K b) 68 (s * (2 * (K + 1))) (fun i _ => encE3_length_le nZ s K b i)
  simp only [encPh, List.length_append]
  nlinarith

/-! ## The patch bits of the program -/

theorem csts_sumA (nZ : ℕ) (a : ℕ → ℕ → ℕ) (j : ℕ) :
    csts (sumA nZ a j) = 0 :: (List.range nZ).map fun t => ((a j t : ℕ) : ℤ) := by
  unfold sumA
  induction nZ with
  | zero => rfl
  | succ n ih => simp only [ChildC.sumE, csts, ih, List.range_succ, List.map_append]; simp

/-- The patch bits of an exponent entry. -/
def wb1 (W nZ K : ℕ) (a : ℕ → ℕ → ℕ) (j : ℕ) : List ℕ :=
  (cbits W 0 ++ (List.range nZ).flatMap (fun t => cbits W (a j t))) ++ cbits W (2 ^ K) ++
    (cbits W 0 ++ (List.range nZ).flatMap (fun t => cbits W (a j t)))

/-- The patch bits of a chain entry. -/
def wb3 (W K b : ℕ) (wr wi : ℤ) (p : ℕ) : List ℕ :=
  if p % (2 * (K + 1)) / 2 = 0 then (if p % (2 * (K + 1)) % 2 = 0 then cbits W (2 ^ b) else cbits W 0)
  else if p % (2 * (K + 1)) % 2 = 0 then
    cbits W (2 ^ b) ++ cbits W (wr - 2 ^ b) ++ cbits W 2 ++ cbits W wi
  else cbits W wi ++ cbits W 2 ++ cbits W (2 ^ b) ++ cbits W (wr - 2 ^ b)

theorem wb_expE (W nZ K : ℕ) (a : ℕ → ℕ → ℕ) (j : ℕ) : (csts (expE nZ K a j)).flatMap (cbits W) = wb1 W nZ K a j := by
  simp only [expE, csts, csts_sumA, wb1, List.flatMap_cons, List.flatMap_append, List.flatMap_map,
    List.append_assoc, List.flatMap_nil, List.append_nil]

theorem wb_bitE (W nZ j i : ℕ) : (csts (PhaseC.bitE nZ j i)).flatMap (cbits W) = cbits W 2 := by
  simp [PhaseC.bitE, csts]

theorem wb_xEnt (W nZ s K b : ℕ) (wr wi : ℤ) (p : ℕ) :
    (csts (xEnt nZ s K b wr wi p)).flatMap (cbits W) = wb3 W K b wr wi p := by
  unfold xEnt wb3
  split_ifs with h0 h1 h2
  · simp [csts]
  · simp [csts]
  · simp only [stepE, h2, ↓reduceIte]; simp [csts]
  · simp only [stepE, h2, ↓reduceIte]; simp [csts]

theorem wbits_phW (W nZ s K b : ℕ) (a : ℕ → ℕ → ℕ) (wr wi : ℤ) :
    wbits W (phW nZ s K b a wr wi) = [0, 1] ++
      ((List.range s).flatMap (wb1 W nZ K a) ++
        ((List.range (s * K)).flatMap (fun _ => cbits W 2) ++
          (List.range (s * (2 * (K + 1)))).flatMap (wb3 W K b wr wi))) := by
  simp only [wbits, phW, List.flatMap_append]
  rw [flatMap_ofFn _ (fun e => (csts e).flatMap (cbits W)) (wb1 W nZ K a) (fun j => wb_expE W nZ K a j),
    flatMap_ofFn _ (fun e => (csts e).flatMap (cbits W)) (fun _ => cbits W 2) (fun p => wb_bitE W nZ _ _),
    flatMap_ofFn _ (fun e => (csts e).flatMap (cbits W)) (wb3 W K b wr wi) (fun p => wb_xEnt W nZ s K b wr wi p)]

end PhT

end FrontTwin

end RandomSubcubic

end LinearQuerySynthesis

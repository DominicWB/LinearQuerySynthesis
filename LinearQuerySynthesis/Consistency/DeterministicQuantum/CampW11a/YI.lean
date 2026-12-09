import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampD11.Defs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.Statements
import LinearQuerySynthesis.Consistency.Generation.Camp.D4.ExactSize

/-! Supporting definitions and lemmas (`run_compose_gen`, `numW_map`, `Pre`, `Bnd`, `BRd`, `Out`, ...). -/

set_option autoImplicit false

namespace LinearQuerySynthesis

namespace SLC

/--
 **Appending a relocated block with arbitrary virtual inputs**: `run_compose` with `a` input wires and
any input values `v` in place of `nIn * W` and `inBits W nIn x`.
-/
theorem run_compose_gen {a : ℕ} {gs : List Gt} (hwf : WF (a) gs) (w : ℕ → ZMod 2)
    (base : ℕ) (src : ℕ → ℕ) (hsrc : ∀ t < a, src t < base) (v : ℕ → ZMod 2)
    (hx : ∀ t < a, w (src t) = v t) :
    ∀ t < a + gs.length,
      run w base (gs.map (Gt.reloc (relocS src (a) base))) (relocS src (a) base t) =
        run (v) (a) gs t := by
  set k := a with hk
  set gs' := gs.map (Gt.reloc (relocS src k base)) with hgs'
  have hwf' : WF base gs' := relocS_WF hsrc hwf
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro ht
    by_cases htk : t < k
    · rw [relocS_lt htk, run_lt _ _ _ (hsrc t htk), hx t htk, run_lt _ _ _ htk]
    · obtain ⟨j, rfl⟩ : ∃ j, t = k + j := ⟨t - k, by omega⟩
      have hj : j < gs.length := by omega
      have hj' : j < gs'.length := by rw [hgs', List.length_map]; exact hj
      rw [relocS_ge, run_spec w base gs' hwf' j hj', run_spec _ k gs hwf j hj]
      simp only [hgs', List.getElem_map]
      rw [Gt.reloc_val]
      exact Gt.val_congr (hwf j hj) fun i hi => ih i hi (by omega)

/-- The number on the image of a list of wires. -/
theorem numW_map (w : ℕ → ZMod 2) (f : ℕ → ℕ) :
    ∀ os : List ℕ, numW w (os.map f) = numW (fun i => w (f i)) os
  | [] => rfl
  | o :: os => by simp only [List.map_cons, numW, numW_map w f os]

end SLC

namespace Refined

namespace YC

open SLC XC

/-! ### Instruction programs: semantics, reads, preconditions, word bounds -/

namespace YIns

/-- The precondition of an instruction (a block has none). -/
def Pre (r : ℕ → ℤ) : YIns → Prop
  | x ins => ins.Pre r
  | bc _ _ _ => True

/-- The word bounds of a block: it reads bits below `W` and has fewer than `W` outputs. -/
def Bnd (W : ℕ) : YIns → Prop
  | x _ => True
  | bc args _ os => (∀ a ∈ args, a.2 < W) ∧ os.length < W

/-- The registers read by a block are below `n` (no condition on a word instruction). -/
def BRd (n : ℕ) : YIns → Prop
  | x _ => True
  | bc args _ _ => ∀ a ∈ args, a.1 < n

/-- A block has at most `W` outputs. -/
def Out (W : ℕ) : YIns → Prop
  | x _ => True
  | bc _ _ os => os.length ≤ W

end YIns

/-- **The integer semantics** of an instruction program: instruction `j` writes register `n + j`. -/
def ywexec (r : ℕ → ℤ) (n : ℕ) : List YIns → ℕ → ℤ
  | [] => r
  | ins :: is => ywexec (Function.update r n (ins.val r)) (n + 1) is

theorem ywexec_lt (r : ℕ → ℤ) (n : ℕ) (prog : List YIns) {i : ℕ} (hi : i < n) :
    ywexec r n prog i = r i := by
  induction prog generalizing r n with
  | nil => rfl
  | cons ins is ih => rw [ywexec, ih _ _ (by omega), Function.update_of_ne (by omega)]

theorem ywexec_append (r : ℕ → ℤ) (n : ℕ) (p q : List YIns) :
    ywexec r n (p ++ q) = ywexec (ywexec r n p) (n + p.length) q := by
  induction p generalizing r n with
  | nil => simp [ywexec]
  | cons ins is ih =>
    rw [List.cons_append, ywexec, ih, ywexec, List.length_cons]
    congr 1; omega

theorem ywexec_map_x (r : ℕ → ℤ) (n : ℕ) (prog : List XIns) :
    ywexec r n (prog.map YIns.x) = xwexec r n prog := by
  induction prog generalizing r n with
  | nil => rfl
  | cons ins is ih => rw [List.map_cons, ywexec, xwexec, ← ih]; rfl

/-- Every instruction reads only earlier registers. -/
def YWWF (n : ℕ) (prog : List YIns) : Prop :=
  ∀ (j : ℕ) (hj : j < prog.length), (prog[j]).Reads (n + j)

theorem YWWF_append {n : ℕ} {p q : List YIns} (h1 : YWWF n p) (h2 : YWWF (n + p.length) q) :
    YWWF n (p ++ q) := by
  intro j hj
  by_cases hj1 : j < p.length
  · rw [List.getElem_append_left hj1]; exact h1 j hj1
  · rw [List.getElem_append_right (by omega)]
    have := h2 (j - p.length) (by simp at hj; omega)
    rwa [show n + p.length + (j - p.length) = n + j by omega] at this

theorem YWWF_map_x {n : ℕ} {prog : List XIns} (h : XWWF n prog) : YWWF n (prog.map YIns.x) := by
  intro j hj
  simp only [List.getElem_map]
  exact h j (by simpa using hj)

/-- Every block reads only earlier registers. -/
def YBRd (n : ℕ) (prog : List YIns) : Prop :=
  ∀ (j : ℕ) (hj : j < prog.length), (prog[j]).BRd (n + j)

theorem YBRd_append {n : ℕ} {p q : List YIns} (h1 : YBRd n p) (h2 : YBRd (n + p.length) q) :
    YBRd n (p ++ q) := by
  intro j hj
  by_cases hj1 : j < p.length
  · rw [List.getElem_append_left hj1]; exact h1 j hj1
  · rw [List.getElem_append_right (by omega)]
    have := h2 (j - p.length) (by simp at hj; omega)
    rwa [show n + p.length + (j - p.length) = n + j by omega] at this

/-- **The preconditions along the execution.** -/
def YPre : (ℕ → ℤ) → ℕ → List YIns → Prop
  | _, _, [] => True
  | r, n, ins :: is => ins.Pre r ∧ YPre (Function.update r n (ins.val r)) (n + 1) is

theorem YPre_append : ∀ (r : ℕ → ℤ) (n : ℕ) (p q : List YIns), YPre r n p →
    YPre (ywexec r n p) (n + p.length) q → YPre r n (p ++ q)
  | _, _, [], _, _, h => by simpa [ywexec] using h
  | r, n, ins :: is, q, ⟨h1, h2⟩, h3 => by
    refine ⟨h1, YPre_append _ _ is q h2 ?_⟩
    rw [ywexec, List.length_cons] at h3
    rwa [show n + 1 + is.length = n + (is.length + 1) by omega]

theorem YPre_map_x : ∀ (r : ℕ → ℤ) (n : ℕ) (prog : List XIns), XPre r n prog →
    YPre r n (prog.map YIns.x)
  | _, _, [], _ => trivial
  | _, _, _ :: is, ⟨h1, h2⟩ => ⟨h1, YPre_map_x _ _ is h2⟩

/-- The word bounds of the blocks of a program. -/
def YBnd (W : ℕ) (prog : List YIns) : Prop := ∀ ins ∈ prog, ins.Bnd W

/-- The output bound of the blocks of a program. -/
def YOut (W : ℕ) (prog : List YIns) : Prop := ∀ ins ∈ prog, ins.Out W

/-! ### The sharing cache -/

/-- **The cache invariant**: the relocated gates of the cached block were emitted below `k`, and its
wires hold the run of the block on the current values of its argument wires. -/
def CacheOK (z0 : ℕ) (w : ℕ → ZMod 2) (k : ℕ) : Cache → Prop
  | none => True
  | some (aw, gs, b) => (∀ t < aw.length, aw.getD t z0 < b) ∧ b + gs.length ≤ k ∧
      ∀ v : ℕ → ZMod 2, (∀ t < aw.length, w (aw.getD t z0) = v t) →
        ∀ t < aw.length + gs.length,
          w (relocS (fun i => aw.getD i z0) aw.length b t) = run v aw.length gs t

/-- Running more gates keeps the cache invariant (later gates write later wires). -/
theorem cacheOK_run {z0 : ℕ} {w : ℕ → ZMod 2} {k : ℕ} {c : Cache} (h : CacheOK z0 w k c)
    (gs₂ : List Gt) : CacheOK z0 (run w k gs₂) (k + gs₂.length) c := by
  rcases c with _ | ⟨aw, gs, b⟩
  · trivial
  · obtain ⟨h1, h2, h3⟩ := h
    refine ⟨h1, by omega, fun v hv t ht => ?_⟩
    have hv' : ∀ t < aw.length, w (aw.getD t z0) = v t := fun t ht => by
      rw [← hv t ht, run_lt _ _ _ (by have := h1 t ht; omega)]
    have hlt : relocS (fun i => aw.getD i z0) aw.length b t < k := by
      unfold relocS
      split_ifs with h
      · have := h1 t h; dsimp only; omega
      · omega
    rw [run_lt _ _ _ hlt, h3 v hv' t ht]

/-- **The cache relation**: a register-level cache `cI` (arguments as registers and bits, gates) is the
compiler's cache read through the register words `R`. -/
def CacheRel (z0 : ℕ) (R : ℕ → List ℕ) (cI : Option (List (ℕ × ℕ) × List Gt)) (c : Cache) : Prop :=
  ∀ args gs, cI = some (args, gs) → ∃ b, c = some (args.map (fun a => (R a.1).getD a.2 z0), gs, b)

/-! ### The register-level cost -/

/-- The cost of one instruction after the register-level cache `cI`: the exact gate count of a word
instruction, `0` for a block equal to the cached one, else its gates. -/
def yiHead (W : ℕ) (cI : Option (List (ℕ × ℕ) × List Gt)) : YIns → ℕ
  | .x ins => insCost W ins
  | .bc args gs _ => if cI = some (args, gs) then 0 else gs.length

/-- The register-level cache after an instruction. -/
def yiNext : YIns → Option (List (ℕ × ℕ) × List Gt)
  | .x _ => none
  | .bc args gs _ => some (args, gs)

/-- **The register-level cost** of an instruction program. -/
def yicost (W : ℕ) : Option (List (ℕ × ℕ) × List Gt) → List YIns → ℕ
  | _, [] => 0
  | c, ins :: is => yiHead W c ins + yicost W (yiNext ins) is

/-! ### One instruction -/

theorem ycompIns_none (W z0 z1 k : ℕ) (R : ℕ → List ℕ) (args : List (ℕ × ℕ)) (gs : List Gt)
    (os : List ℕ) :
    ycompIns W z0 z1 k R none (.bc args gs os) =
      ((bcAt W z0 k (args.map fun a => (R a.1).getD a.2 z0) gs os).1,
        (bcAt W z0 k (args.map fun a => (R a.1).getD a.2 z0) gs os).2,
        some (args.map (fun a => (R a.1).getD a.2 z0), gs, k)) := rfl

theorem ycompIns_hit {W z0 z1 k b : ℕ} {R : ℕ → List ℕ} {args : List (ℕ × ℕ)} {gs gs' : List Gt}
    {os aw' : List ℕ} (hh : aw' = args.map (fun a => (R a.1).getD a.2 z0) ∧ gs' = gs) :
    ycompIns W z0 z1 k R (some (aw', gs', b)) (.bc args gs os) =
      ([], (bcAt W z0 b (args.map fun a => (R a.1).getD a.2 z0) gs os).2, some (aw', gs', b)) := by
  simp only [ycompIns]
  exact ite_eq_left hh

theorem ycompIns_miss {W z0 z1 k b : ℕ} {R : ℕ → List ℕ} {args : List (ℕ × ℕ)} {gs gs' : List Gt}
    {os aw' : List ℕ} (hh : ¬ (aw' = args.map (fun a => (R a.1).getD a.2 z0) ∧ gs' = gs)) :
    ycompIns W z0 z1 k R (some (aw', gs', b)) (.bc args gs os) =
      ((bcAt W z0 k (args.map fun a => (R a.1).getD a.2 z0) gs os).1,
        (bcAt W z0 k (args.map fun a => (R a.1).getD a.2 z0) gs os).2,
        some (args.map (fun a => (R a.1).getD a.2 z0), gs, k)) := by
  simp only [ycompIns]
  exact ite_eq_right hh

/-- **An argument wire of a block holds the bit `bitZ` of its register's value.** -/
theorem argWire_val {W z0 : ℕ} {w : ℕ → ZMod 2} {ws : List ℕ} {v : ℤ} (h : Holds w ws W v) {q : ℕ}
    (hq : q < W) : w (ws.getD q z0) = bitZ v q := by
  have hl : q < ws.length := by rw [h.1]; exact hq
  have e1 : ws.getD q z0 = ws.getD q 0 := by
    rw [List.getD_eq_getElem _ _ hl, List.getD_eq_getElem _ _ hl]
  have hb := bit_numW w ws hl
  have hn : numW w ws = (v % 2 ^ W).toNat := by rw [← h.2, Int.toNat_natCast]
  have he := bit_emod v hq
  rw [e1]
  unfold bitZ
  rw [← he, ← hn, ← hb, Int.cast_natCast, ZMod.natCast_zmod_val]

/-- **The output word of a block** relocated at `b`, padded with the zero wire. -/
theorem bcOut_spec {W z0 a b k' : ℕ} {w' : ℕ → ZMod 2} {gs : List Gt} {os : List ℕ} {src : ℕ → ℕ}
    {v : ℕ → ZMod 2} (hos : ∀ o ∈ os, o < a + gs.length) (hosW : os.length < W)
    (hsrc : ∀ t < a, src t < b) (hb : b + gs.length ≤ k') (hz0 : z0 < k') (hw0 : w' z0 = 0)
    (hrun : ∀ t < a + gs.length, w' (relocS src a b t) = run v a gs t) :
    Holds w' (os.map (relocS src a b) ++ List.replicate (W - os.length) z0) W
        (numW (run v a gs) os : ℤ) ∧
      Below k' (os.map (relocS src a b) ++ List.replicate (W - os.length) z0) := by
  refine ⟨⟨by simp only [List.length_append, List.length_map, List.length_replicate]; omega, ?_⟩, ?_⟩
  · rw [numW_append, numW_replicate_zero _ hw0, mul_zero, add_zero, numW_map]
    have e : numW (fun i => w' (relocS src a b i)) os = numW (run v a gs) os :=
      numW_congr fun o ho => hrun o (hos o ho)
    rw [e]
    have h1 := numW_lt (run v a gs) os
    have h2 : 2 ^ os.length ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : ((numW (run v a gs) os : ℕ) : ℤ) < 2 ^ W := by exact_mod_cast lt_of_lt_of_le h1 h2
    rw [Int.emod_eq_of_lt (by positivity) h3]
  · intro i hi
    rcases List.mem_append.1 hi with h | h
    · obtain ⟨o, ho, rfl⟩ := List.mem_map.1 h
      unfold relocS
      split_ifs with h'
      · have := hsrc o h'; omega
      · have := hos o ho; omega
    · rw [List.eq_of_mem_replicate h]; exact hz0

/-- **A block compiled at the first free wire** (no cache hit): its gates, its output word and the new
cache. -/
theorem bc_miss {W z0 k : ℕ} {w : ℕ → ZMod 2} {r : ℕ → ℤ} {args : List (ℕ × ℕ)} {gs : List Gt}
    {os : List ℕ} {aw : List ℕ} (hz0 : z0 < k) (hw0 : w z0 = 0) (hawl : aw.length = args.length)
    (hwfg : WF args.length gs) (hos : ∀ o ∈ os, o < args.length + gs.length) (hosW : os.length < W)
    (hsrc : ∀ t < aw.length, aw.getD t z0 < k)
    (hv : ∀ t < aw.length, w (aw.getD t z0) = argW r args t) :
    WF k (bcAt W z0 k aw gs os).1 ∧
      Below (k + (bcAt W z0 k aw gs os).1.length) (bcAt W z0 k aw gs os).2 ∧
      Holds (run w k (bcAt W z0 k aw gs os).1) (bcAt W z0 k aw gs os).2 W (bcVal r args gs os) ∧
      CacheOK z0 (run w k (bcAt W z0 k aw gs os).1) (k + (bcAt W z0 k aw gs os).1.length)
        (some (aw, gs, k)) := by
  rw [← hawl] at hwfg hos
  have hwf' := relocS_WF hsrc hwfg
  have hl : (gs.map (Gt.reloc (relocS (fun i => aw.getD i z0) aw.length k))).length = gs.length :=
    List.length_map _
  have hcomp := run_compose_gen hwfg w k (fun i => aw.getD i z0) hsrc
  obtain ⟨o1, o2⟩ := bcOut_spec (W := W) (z0 := z0) (k' := k + gs.length)
    (w' := run w k (gs.map (Gt.reloc (relocS (fun i => aw.getD i z0) aw.length k)))) hos hosW hsrc
    (le_refl _) (by omega) (by rw [run_lt _ _ _ hz0, hw0]) (hcomp (argW r args) hv)
  simp only [bcAt]
  refine ⟨hwf', by rw [hl]; exact o2, ?_, ⟨hsrc, by omega, fun v hv' t ht => ?_⟩⟩
  · unfold bcVal; rw [← hawl]; exact o1
  · have hv'' : ∀ t < aw.length, w (aw.getD t z0) = v t := fun t ht => by
      rw [← hv' t ht, run_lt _ _ _ (hsrc t ht)]
    exact hcomp v hv'' t ht

/-- **A cache hit**: no gate, the output word read from the cached gates. -/
theorem bc_hit {W z0 k b : ℕ} {w : ℕ → ZMod 2} {r : ℕ → ℤ} {args : List (ℕ × ℕ)} {gs : List Gt}
    {os : List ℕ} {aw : List ℕ} (hz0 : z0 < k) (hw0 : w z0 = 0) (hawl : aw.length = args.length)
    (hos : ∀ o ∈ os, o < args.length + gs.length) (hosW : os.length < W)
    (hv : ∀ t < aw.length, w (aw.getD t z0) = argW r args t)
    (hc : CacheOK z0 w k (some (aw, gs, b))) :
    Below k (bcAt W z0 b aw gs os).2 ∧ Holds w (bcAt W z0 b aw gs os).2 W (bcVal r args gs os) := by
  obtain ⟨h1, h2, h3⟩ := hc
  rw [← hawl] at hos
  obtain ⟨o1, o2⟩ := bcOut_spec (W := W) (z0 := z0) (k' := k) hos hosW h1 h2 hz0 hw0
    (h3 (argW r args) hv)
  simp only [bcAt]
  refine ⟨o2, ?_⟩
  unfold bcVal; rw [← hawl]; exact o1

/-- **One instruction is correct** (the analog of `XC.xcompIns_spec` with the cache invariant). -/
theorem ycompIns_spec (w : ℕ → ZMod 2) {W z0 z1 k n : ℕ} {R : ℕ → List ℕ} {r : ℕ → ℤ} {c : Cache}
    (hW : 1 ≤ W) (hz0 : z0 < k) (hz1 : z1 < k) (hw0 : w z0 = 0) (hw1 : w z1 = 1)
    (hR : ∀ i < n, Holds w (R i) W (r i) ∧ Below k (R i) ∧ InRange W (r i))
    {ins : YIns} (hins : ins.Reads n) (hpre : ins.Pre r) (hbnd : ins.Bnd W)
    (hc : CacheOK z0 w k c) :
    WF k (ycompIns W z0 z1 k R c ins).1 ∧
      Below (k + (ycompIns W z0 z1 k R c ins).1.length) (ycompIns W z0 z1 k R c ins).2.1 ∧
      Holds (run w k (ycompIns W z0 z1 k R c ins).1) (ycompIns W z0 z1 k R c ins).2.1 W
        (ins.val r) ∧
      CacheOK z0 (run w k (ycompIns W z0 z1 k R c ins).1)
        (k + (ycompIns W z0 z1 k R c ins).1.length) (ycompIns W z0 z1 k R c ins).2.2 := by
  cases ins with
  | x ins =>
    obtain ⟨h1, h2, h3, -⟩ := xcompIns_spec w hW hz0 hz1 hw0 hw1 hR hins hpre
    exact ⟨h1, h2, h3, trivial⟩
  | bc args gs os =>
    obtain ⟨hargs, hwfg, hos⟩ := hins
    obtain ⟨hbits, hosW⟩ := hbnd
    have hawl : (args.map fun a => (R a.1).getD a.2 z0).length = args.length := List.length_map _
    have hget : ∀ t (ht : t < args.length), (args.map fun a => (R a.1).getD a.2 z0).getD t z0 =
        (R args[t].1).getD args[t].2 z0 := fun t ht => by
      rw [List.getD_eq_getElem _ _ (by rw [hawl]; exact ht), List.getElem_map]
    have hsrc : ∀ t < (args.map fun a => (R a.1).getD a.2 z0).length,
        (args.map fun a => (R a.1).getD a.2 z0).getD t z0 < k := fun t ht => by
      rw [hawl] at ht
      have hm : args[t] ∈ args := List.getElem_mem ht
      have hRl : args[t].2 < (R args[t].1).length := by
        rw [(hR _ (hargs _ hm)).1.1]; exact hbits _ hm
      rw [hget t ht, List.getD_eq_getElem _ _ hRl]
      exact (hR _ (hargs _ hm)).2.1 _ (List.getElem_mem hRl)
    have hv : ∀ t < (args.map fun a => (R a.1).getD a.2 z0).length,
        w ((args.map fun a => (R a.1).getD a.2 z0).getD t z0) = argW r args t := fun t ht => by
      rw [hawl] at ht
      have hm : args[t] ∈ args := List.getElem_mem ht
      rw [hget t ht, argWire_val (hR _ (hargs _ hm)).1 (hbits _ hm)]
      simp only [argW, List.getElem?_eq_getElem ht]
    rcases c with _ | ⟨aw', gs', b⟩
    · rw [ycompIns_none]
      exact bc_miss hz0 hw0 hawl hwfg hos hosW hsrc hv
    · by_cases hh : aw' = (args.map fun a => (R a.1).getD a.2 z0) ∧ gs' = gs
      · rw [ycompIns_hit hh]
        have hc2 := hc
        rw [hh.1, hh.2] at hc2
        obtain ⟨h1, h2⟩ := bc_hit hz0 hw0 hawl hos hosW hv hc2
        exact ⟨fun j hj => by simp at hj, by simpa using h1, h2, cacheOK_run hc []⟩
      · rw [ycompIns_miss hh]
        exact bc_miss hz0 hw0 hawl hwfg hos hosW hsrc hv

/-- **The count of one instruction**: its output word has `W` wires, the cache relation is kept, and its
gates are at most its register-level cost. -/
theorem ycompIns_count {W z0 z1 k n : ℕ} {R : ℕ → List ℕ} {c : Cache}
    {cI : Option (List (ℕ × ℕ) × List Gt)} (hlen : ∀ i, (R i).length = W) {ins : YIns}
    (hrd : ins.BRd n) (hout : ins.Out W) (hcr : CacheRel z0 R cI c) :
    (ycompIns W z0 z1 k R c ins).2.1.length = W ∧
      CacheRel z0 (Function.update R n (ycompIns W z0 z1 k R c ins).2.1) (yiNext ins)
        (ycompIns W z0 z1 k R c ins).2.2 ∧
      (ycompIns W z0 z1 k R c ins).1.length ≤ yiHead W cI ins := by
  cases ins with
  | x ins =>
    obtain ⟨l1, l2⟩ := xcompIns_length (z0 := z0) (z1 := z1) (k := k) hlen ins
    exact ⟨l2, fun _ _ h => by simp [yiNext] at h, le_of_eq l1⟩
  | bc args gs os =>
    have hos : os.length ≤ W := hout
    have hupd : ∀ O : List ℕ, (args.map fun a => (Function.update R n O a.1).getD a.2 z0) =
        args.map fun a => (R a.1).getD a.2 z0 := fun O =>
      List.map_congr_left fun a ha => by
        have := hrd a ha
        rw [Function.update_of_ne (by omega)]
    have hol : ∀ b, (bcAt W z0 b (args.map fun a => (R a.1).getD a.2 z0) gs os).2.length = W :=
      fun b => by
        simp only [bcAt, List.length_append, List.length_map, List.length_replicate]; omega
    have hml : ∀ b, (bcAt W z0 b (args.map fun a => (R a.1).getD a.2 z0) gs os).1.length =
        gs.length := fun b => by simp only [bcAt, List.length_map]
    have hrel : ∀ (O : List ℕ) (b : ℕ),
        CacheRel z0 (Function.update R n O) (yiNext (.bc args gs os))
          (some (args.map (fun a => (R a.1).getD a.2 z0), gs, b)) := fun O b args2 gs2 h => by
      simp only [yiNext, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨b, by rw [hupd]⟩
    rcases c with _ | ⟨aw', gs', b⟩
    · have hn : cI ≠ some (args, gs) := fun h => by
        obtain ⟨b, hb⟩ := hcr args gs h
        simp at hb
      rw [ycompIns_none]
      refine ⟨hol k, hrel _ k, ?_⟩
      simp only [yiHead, ite_eq_right hn, hml]
      exact le_refl _
    · by_cases hh : aw' = (args.map fun a => (R a.1).getD a.2 z0) ∧ gs' = gs
      · rw [ycompIns_hit hh]
        refine ⟨hol b, ?_, by simp⟩
        rw [hh.1, hh.2]
        exact hrel _ b
      · have hn : cI ≠ some (args, gs) := fun h => by
          obtain ⟨b', hb'⟩ := hcr args gs h
          simp only [Option.some.injEq, Prod.mk.injEq] at hb'
          exact hh ⟨hb'.1, hb'.2.1⟩
        rw [ycompIns_miss hh]
        refine ⟨hol k, hrel _ k, ?_⟩
        simp only [yiHead, ite_eq_right hn, hml]
        exact le_refl _

/-! ### The compiler -/

/-- **The compiler with Boolean blocks is correct** (the analog of `XC.xcomp_spec`): every register word
holds its value and lies below the end of the compiled gates. -/
theorem ycomp_spec {W z0 z1 : ℕ} (hW : 1 ≤ W) : ∀ (prog : List YIns) (w : ℕ → ZMod 2) (k : ℕ)
    (R : ℕ → List ℕ) (n : ℕ) (r : ℕ → ℤ) (c : Cache), YWWF n prog → YBnd W prog → z0 < k → z1 < k →
    w z0 = 0 → w z1 = 1 → (∀ i < n, Holds w (R i) W (r i) ∧ Below k (R i)) →
    (∀ m < n + prog.length, InRange W (ywexec r n prog m)) → YPre r n prog → CacheOK z0 w k c →
    WF k (ycomp W z0 z1 k R n c prog).1 ∧
      (∀ m < n + prog.length,
        Holds (run w k (ycomp W z0 z1 k R n c prog).1) ((ycomp W z0 z1 k R n c prog).2 m) W
          (ywexec r n prog m) ∧
        Below (k + (ycomp W z0 z1 k R n c prog).1.length) ((ycomp W z0 z1 k R n c prog).2 m))
  | [], w, k, R, n, r, c, _, _, _, _, _, _, hR, _, _, _ => by
    refine ⟨fun j hj => by simp [ycomp] at hj, fun m hm => ?_⟩
    simp only [List.length_nil, add_zero] at hm
    simpa [ycomp, run, ywexec] using hR m hm
  | ins :: is, w, k, R, n, r, c, hwf, hbnd, hz0, hz1, hw0, hw1, hR, hrange, hpre, hc => by
    have hins : ins.Reads n := by
      have := hwf 0 (by simp)
      simp only [List.getElem_cons_zero, add_zero] at this
      exact this
    have hwf' : YWWF (n + 1) is := fun j' hj' => by
      have := hwf (j' + 1) (by simp; omega)
      simpa [Nat.add_assoc, Nat.add_comm 1 j'] using this
    have hbnd' : YBnd W is := fun i hi => hbnd i (List.mem_cons_of_mem _ hi)
    have hRr : ∀ i < n, Holds w (R i) W (r i) ∧ Below k (R i) ∧ InRange W (r i) := by
      intro i hi
      have := hrange i (by simp; omega)
      rw [ywexec, ywexec_lt _ _ _ (by omega), Function.update_of_ne (by omega)] at this
      exact ⟨(hR i hi).1, (hR i hi).2, this⟩
    obtain ⟨hp1, hp2⟩ := hpre
    obtain ⟨hwf1, hbel1, hhol1, hc1⟩ :=
      ycompIns_spec w hW hz0 hz1 hw0 hw1 hRr hins hp1 (hbnd ins List.mem_cons_self) hc
    set p := ycompIns W z0 z1 k R c ins with hp
    set w₁ := run w k p.1 with hw₁
    have hR' : ∀ i < n + 1, Holds w₁ (Function.update R n p.2.1 i) W
        (Function.update r n (ins.val r) i) ∧
        Below (k + p.1.length) (Function.update R n p.2.1 i) := by
      intro i hi
      by_cases hin : i = n
      · subst hin
        simp only [Function.update_self]
        exact ⟨hhol1, hbel1⟩
      · rw [Function.update_of_ne hin, Function.update_of_ne hin]
        have hi' : i < n := by omega
        exact ⟨(hR i hi').1.run (hR i hi').2 _, (hR i hi').2.mono (by omega)⟩
    obtain ⟨hwf2, hspec2⟩ := ycomp_spec (z0 := z0) (z1 := z1) hW is w₁ (k + p.1.length)
      (Function.update R n p.2.1) (n + 1) (Function.update r n (ins.val r)) p.2.2 hwf' hbnd'
      (by omega) (by omega) (by rw [hw₁, run_lt _ _ _ hz0, hw0]) (by rw [hw₁, run_lt _ _ _ hz1, hw1])
      hR' (fun m hm => by have := hrange m (by simp; omega); rwa [ywexec] at this) hp2 hc1
    refine ⟨?_, fun m hm => ?_⟩
    · simp only [ycomp, ← hp]; exact WF_append hwf1 hwf2
    · obtain ⟨h1, h2⟩ := hspec2 m (by simp at hm; omega)
      simp only [ycomp, ← hp, ywexec, List.length_append]
      refine ⟨?_, by rw [← Nat.add_assoc]; exact h2⟩
      rw [run_append, ← hw₁]; exact h1

/-- **The gate count of the compiler**: at most the register-level cost, for blocks reading earlier
registers with at most `W` outputs (no value, range or precondition). -/
theorem ycomp_count {W z0 z1 : ℕ} : ∀ (prog : List YIns) (k : ℕ) (R : ℕ → List ℕ) (n : ℕ) (c : Cache)
    (cI : Option (List (ℕ × ℕ) × List Gt)), YBRd n prog → YOut W prog → (∀ i, (R i).length = W) →
    CacheRel z0 R cI c → (ycomp W z0 z1 k R n c prog).1.length ≤ yicost W cI prog
  | [], _, _, _, _, _, _, _, _, _ => by simp [ycomp]
  | ins :: is, k, R, n, c, cI, hrd, hout, hlen, hcr => by
    have hrd1 : ins.BRd n := by
      have := hrd 0 (by simp)
      simp only [List.getElem_cons_zero, add_zero] at this
      exact this
    have hrd' : YBRd (n + 1) is := fun j' hj' => by
      have := hrd (j' + 1) (by simp; omega)
      simpa [Nat.add_assoc, Nat.add_comm 1 j'] using this
    obtain ⟨l1, l2, l3⟩ := ycompIns_count (z1 := z1) (k := k) hlen hrd1 (hout ins List.mem_cons_self) hcr
    have hlen' : ∀ i, (Function.update R n (ycompIns W z0 z1 k R c ins).2.1 i).length = W := by
      intro i
      by_cases hin : i = n
      · subst hin; rw [Function.update_self]; exact l1
      · rw [Function.update_of_ne hin]; exact hlen i
    have ih := ycomp_count (z0 := z0) (z1 := z1) is (k + (ycompIns W z0 z1 k R c ins).1.length)
      (Function.update R n (ycompIns W z0 z1 k R c ins).2.1) (n + 1) (ycompIns W z0 z1 k R c ins).2.2
      (yiNext ins) hrd' (fun i hi => hout i (List.mem_cons_of_mem _ hi)) hlen' l2
    simp only [ycomp, List.length_append, yicost]
    omega

/-- **The circuit of an instruction program is correct** (`XC.xwcirc_spec` and `XC.xwcirc_below`). -/
theorem ywcirc_spec {W nIn : ℕ} (hW : 1 ≤ W) {prog : List YIns} (hwf : YWWF nIn prog)
    (hbnd : YBnd W prog) (x : ℕ → ℤ)
    (hrange : ∀ m < nIn + prog.length, InRange W (ywexec x nIn prog m)) (hpre : YPre x nIn prog) :
    WF (nIn * W) (ywcirc W nIn prog) ∧
      ∀ m < nIn + prog.length,
        Holds (run (inBits W nIn x) (nIn * W) (ywcirc W nIn prog)) (ywout W nIn prog m) W
          (ywexec x nIn prog m) ∧
        Below (nIn * W + (ywcirc W nIn prog).length) (ywout W nIn prog m) := by
  set w₀ := inBits W nIn x
  set w₂ := run w₀ (nIn * W) [Gt.const 0, Gt.const 1] with hw₂
  have hz0 : w₂ (nIn * W) = 0 := by
    rw [hw₂, run_cons, run_cons, run_nil, Function.update_of_ne (by omega), Function.update_self]
    rfl
  have hz1 : w₂ (nIn * W + 1) = 1 := by
    rw [hw₂, run_cons, run_cons, run_nil, Function.update_self]; rfl
  have hR : ∀ i < nIn, Holds w₂ (inWords W i) W (x i) ∧ Below (nIn * W + 2) (inWords W i) := by
    intro i hi
    have hb : Below (nIn * W) (inWords W i) := by
      intro t ht
      rw [inWords, List.mem_range'_1] at ht
      nlinarith
    exact ⟨(inBits_holds W nIn x hi hW).run hb _, hb.mono (by omega)⟩
  obtain ⟨hwf2, hspec⟩ := ycomp_spec hW prog w₂ (nIn * W + 2) (inWords W) nIn x none hwf hbnd
    (by omega) (by omega) hz0 hz1 hR hrange hpre trivial
  have hcons : ywcirc W nIn prog = [Gt.const 0, Gt.const 1] ++
      (ycomp W (nIn * W) (nIn * W + 1) (nIn * W + 2) (inWords W) nIn none prog).1 := rfl
  have hrun : run w₀ (nIn * W) (ywcirc W nIn prog) =
      run w₂ (nIn * W + 2)
        (ycomp W (nIn * W) (nIn * W + 1) (nIn * W + 2) (inWords W) nIn none prog).1 := by
    rw [hcons, run_append, ← hw₂]
    rfl
  have hl : (ywcirc W nIn prog).length = 2 +
      (ycomp W (nIn * W) (nIn * W + 1) (nIn * W + 2) (inWords W) nIn none prog).1.length := by
    rw [hcons, List.length_append]; rfl
  refine ⟨?_, fun m hm => ⟨?_, ?_⟩⟩
  · rw [hcons]
    refine WF_append (fun j hj => ?_) hwf2
    match j, hj with
    | 0, _ => trivial
    | 1, _ => trivial
  · rw [hrun, ywout]; exact (hspec m hm).1
  · rw [hl, ywout]; exact (hspec m hm).2.mono (by omega)

/-- **The gate count of the circuit of an instruction program.** -/
theorem ywcirc_length_le {W nIn : ℕ} {prog : List YIns} (hrd : YBRd nIn prog) (hout : YOut W prog) :
    (ywcirc W nIn prog).length ≤ 2 + yicost W none prog := by
  have h := ycomp_count (z0 := nIn * W) (z1 := nIn * W + 1) prog (nIn * W + 2) (inWords W) nIn none
    none hrd hout (fun i => by simp [inWords]) (fun _ _ h => by simp at h)
  simp only [ywcirc, List.length_cons]
  omega

end YC

end Refined

end LinearQuerySynthesis

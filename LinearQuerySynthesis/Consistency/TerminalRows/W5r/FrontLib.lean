import LinearQuerySynthesis.Consistency.TerminalRows.W5j.G0Lib
import LinearQuerySynthesis.Consistency.TerminalRows.W5t.Lib
import LinearQuerySynthesis.Consistency.TerminalRows.W5q.G3B
import LinearQuerySynthesis.Consistency.TerminalRows.W3i.TwinLibA
set_option autoImplicit false

/-! Supporting definitions and lemmas (`HM`, `HM.stable`, `heapAt_grow`, `letS`, `Stp`, `chain`, ...). -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace TermTwin

namespace FrontW5r

open IBC IBC.LP SLC

/-! ## Heap-monotone preconditions -/

/-- A precondition kept when the heap grows, whatever the output. -/
def HM (pre : List ℤ → Mem → Prop) : Prop :=
  ∀ xs (m : Mem) (b t : List ℤ), pre xs m → pre xs ⟨b, m.heap ++ t⟩

theorem HM.stable {pre : List ℤ → Mem → Prop} (h : HM pre) : TW5.Stable pre := by
  intro xs m P env hp
  obtain ⟨t, ht⟩ := run_hprefix P env m
  have e : P.run env m = ⟨(P.run env m).buf, m.heap ++ t⟩ := by rw [← ht]
  rw [e]; exact h xs m _ t hp

theorem heapAt_grow : type_of% @_root_.LinearQuerySynthesis.RandomSubcubic.GuardTwin.heapAt_ext :=
  @_root_.LinearQuerySynthesis.RandomSubcubic.GuardTwin.heapAt_ext

/-! ## Copy to the heap -/

theorem letS {k : ℕ} {pre : List ℤ → Mem → Prop} (hS : HM pre) {T body : LProg}
    {v f g : List ℤ → List ℤ} {WT BT WB BB : List ℤ → ℕ}
    (hT : IsTwin T k pre (fun xs _ => v xs) WT BT)
    (hb : IsTwin body (k + 3) (fun ys m => ∃ (xs : List ℤ) (h a : ℕ),
        ys = xs ++ [((v xs).length : ℤ), (h : ℤ), (a : ℤ)] ∧ xs.length = k ∧ pre xs m ∧ HeapAt m a (v xs))
      (fun ys _ => g ys) WB BB)
    (hg : ∀ xs (h a : ℕ), xs.length = k → g (xs ++ [((v xs).length : ℤ), (h : ℤ), (a : ℤ)]) = f xs)
    (W B : List ℤ → ℕ)
    (hW : ∀ xs m (h a : ℕ), xs.length = k → pre xs m →
      WT xs + 7 * (v xs).length + WB (xs ++ [((v xs).length : ℤ), (h : ℤ), (a : ℤ)]) + 10 ≤ W xs)
    (hB : ∀ xs m (h a : ℕ), xs.length = k → pre xs m →
      BT xs ≤ B xs ∧ BB (xs ++ [((v xs).length : ℤ), (h : ℤ), (a : ℤ)]) ≤ B xs) :
    IsTwin (matP k (shiftP T k 1) body) k pre (fun xs _ => f xs) W B := by
  have hmE : ∀ (m₁ : Mem) (v' : List ℤ), matEnv m₁ v' =
      [((v'.length : ℕ) : ℤ), ((m₁.heap.length + v'.length : ℕ) : ℤ), ((m₁.heap.length : ℕ) : ℤ)] :=
    fun _ _ => rfl
  have h := IsTwin.mat (pre := pre) hT hb (fun xs m hl hp => by
      obtain ⟨t, ht⟩ := run_hprefix T xs m
      refine ⟨xs, (T.run xs m).heap.length + (v xs).length, (T.run xs m).heap.length, by rw [hmE], hl, ?_, ?_⟩
      · show pre xs ⟨m.buf, (T.run xs m).heap ++ v xs⟩
        rw [ht, List.append_assoc]; exact hS xs m _ _ hp
      · refine ⟨le_of_eq (by simp [matMem]), fun j hj => ?_⟩
        show ((T.run xs m).heap ++ v xs).getD ((T.run xs m).heap.length + j) 0 = (v xs).getD j 0
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
        congr 2; omega)
    W B (fun xs m hl hp => by rw [hmE]; exact hW xs m _ _ hl hp)
    (fun xs m hl hp => by rw [hmE]; exact hB xs m _ _ hl hp)
  refine TW5.weaken h (fun _ _ _ hp => hp) (fun xs m hl _ => ?_) (fun _ _ _ _ => le_refl _)
    (fun _ _ _ _ => le_refl _)
  show g _ = f xs
  rw [hmE]; exact hg xs _ _ hl

/-! ## Straight-line steps -/

/-- A step: one machine operation, or one heap read. -/
inductive Stp where
  | bd (o : Op) (a b : Atom)
  | hg (a : Atom)

/-- The steps, then the body. -/
def chain : List Stp → LProg → LProg
  | [], P => P
  | .bd o a b :: ss, P => .bind o a b (chain ss P)
  | .hg a :: ss, P => .hget a (chain ss P)

def Stp.val (m : Mem) (env : List ℤ) : Stp → ℤ
  | .bd o a b => o.app (a.ev env) (b.ev env)
  | .hg a => m.heap.getD (a.ev env).toNat 0

def Stp.cost : Stp → ℕ
  | .bd .. => 1
  | .hg _ => 2

def Stp.OK (Z : ℕ) (m : Mem) (env : List ℤ) : Stp → Prop
  | .bd o a b => (o.app (a.ev env) (b.ev env)).natAbs < 2 ^ Z
  | .hg a => (a.ev env).toNat < m.heap.length

def Stp.WS (d : ℕ) : Stp → Prop
  | .bd _ a b => a.WS d ∧ b.WS d
  | .hg a => a.WS d


/-- The environment after the steps. -/
def cEnv (m : Mem) : List Stp → List ℤ → List ℤ
  | [], env => env
  | s :: ss, env => cEnv m ss (env ++ [s.val m env])

def cCost : List Stp → ℕ
  | [] => 0
  | s :: ss => s.cost + cCost ss

def cOK (Z : ℕ) (m : Mem) : List Stp → List ℤ → Prop
  | [], _ => True
  | s :: ss, env => s.OK Z m env ∧ cOK Z m ss (env ++ [s.val m env])

def cWS : ℕ → List Stp → Prop
  | _, [] => True
  | d, s :: ss => s.WS d ∧ cWS (d + 1) ss


theorem chain_run (m : Mem) : ∀ (ss : List Stp) (env : List ℤ) (P : LProg),
    (chain ss P).run env m = P.run (cEnv m ss env) m
  | [], _, _ => rfl
  | .bd _ _ _ :: ss, _, P => chain_run m ss _ P
  | .hg _ :: ss, _, P => chain_run m ss _ P

theorem chain_work (m : Mem) : ∀ (ss : List Stp) (env : List ℤ) (P : LProg),
    (chain ss P).work env m = cCost ss + P.work (cEnv m ss env) m
  | [], _, _ => by simp [chain, cCost, cEnv]
  | .bd _ _ _ :: ss, _, P => by
    simp only [chain, LProg.work, chain_work m ss, cCost, cEnv, Stp.cost, Stp.val]; omega
  | .hg _ :: ss, _, P => by
    simp only [chain, LProg.work, chain_work m ss, cCost, cEnv, Stp.cost, Stp.val]; omega

theorem chain_fits (Z : ℕ) (m : Mem) : ∀ (ss : List Stp) (env : List ℤ) (P : LProg),
    cOK Z m ss env → P.Fits Z (cEnv m ss env) m → (chain ss P).Fits Z env m
  | [], _, _, _, h => h
  | .bd _ _ _ :: ss, _, P, ⟨h1, h2⟩, h => ⟨h1, chain_fits Z m ss _ P h2 h⟩
  | .hg _ :: ss, _, P, ⟨h1, h2⟩, h => ⟨h1, chain_fits Z m ss _ P h2 h⟩

theorem chain_ws : ∀ (d : ℕ) (ss : List Stp) (P : LProg), cWS d ss → P.WS (d + ss.length) →
    (chain ss P).WS d
  | d, [], P, _, h => by simpa [chain] using h
  | d, .bd o a b :: ss, P, ⟨⟨ha, hb⟩, h2⟩, h =>
    ⟨ha, hb, chain_ws (d + 1) ss P h2 (by simpa [Nat.add_assoc, Nat.add_comm 1] using h)⟩
  | d, .hg a :: ss, P, ⟨ha, h2⟩, h =>
    ⟨ha, chain_ws (d + 1) ss P h2 (by simpa [Nat.add_assoc, Nat.add_comm 1] using h)⟩


theorem cEnv_length (m : Mem) : ∀ (ss : List Stp) (env : List ℤ),
    (cEnv m ss env).length = env.length + ss.length
  | [], _ => by simp [cEnv]
  | s :: ss, env => by simp [cEnv, cEnv_length m ss]; omega

theorem cEnv_envB {Z : ℕ} {m : Mem} (hM : MemB Z m) : ∀ (ss : List Stp) (env : List ℤ),
    EnvB Z env → cOK Z m ss env → EnvB Z (cEnv m ss env)
  | [], _, h, _ => h
  | .bd _ _ _ :: ss, _, h, ⟨h1, h2⟩ => cEnv_envB hM ss _ (envB_snoc h h1) h2
  | .hg _ :: ss, _, h, ⟨_, h2⟩ => cEnv_envB hM ss _ (envB_snoc h (getD_lt_of hM.2.1 _)) h2

/-- **Straight-line steps before a twin.** -/
theorem chainT {k : ℕ} {pre preB : List ℤ → Mem → Prop} {outB : List ℤ → Mem → List ℤ}
    {WB BB : List ℤ → ℕ} {ss : List Stp} {P : LProg}
    (hb : IsTwin P (k + ss.length) preB outB WB BB) (hws : cWS k ss)
    (hpre : ∀ xs m, xs.length = k → pre xs m → preB (cEnv m ss xs) m)
    (W B : List ℤ → ℕ)
    (hW : ∀ xs m, xs.length = k → pre xs m → cCost ss + WB (cEnv m ss xs) ≤ W xs)
    (hB : ∀ Z xs m, xs.length = k → pre xs m → B xs ≤ Z → EnvB Z xs → MemB Z m →
      cOK Z m ss xs ∧ BB (cEnv m ss xs) ≤ Z) :
    IsTwin (chain ss P) k pre (fun xs m => outB (cEnv m ss xs) m) W B where
  ws := chain_ws k ss P hws hb.ws
  run xs m hl hp := by
    rw [chain_run]; exact hb.run _ m (by rw [cEnv_length]; omega) (hpre xs m hl hp)
  work xs m hl hp := by
    rw [chain_work]
    have := hb.work _ m (by rw [cEnv_length]; omega) (hpre xs m hl hp)
    have := hW xs m hl hp
    omega
  fits Z xs m hl hp hBZ hE hM h1 h2 := by
    obtain ⟨hok, hbb⟩ := hB Z xs m hl hp hBZ hE hM
    have hw := hW xs m hl hp
    obtain ⟨F, M⟩ := hb.fits Z _ m (by rw [cEnv_length]; omega) (hpre xs m hl hp) hbb
      (cEnv_envB hM ss xs hE hok) hM (by omega) (by omega)
    exact ⟨chain_fits Z m ss xs P hok F, by rw [chain_run]; exact M⟩

/-!  ## A loop of fixed count (`loopF`) -/

export _root_.LinearQuerySynthesis.RandomSubcubic.GateTwin (getD_snoc_k)

export _root_.LinearQuerySynthesis.RandomSubcubic.GateTwin (loopF)

/-! ## Expression templates -/

/-- **An expression template**: variables and constants are atoms. -/
inductive TE where
  | var (a : Atom)
  | cst (a : Atom)
  | add (x y : TE)
  | sub (x y : TE)
  | mul (x y : TE)
  | sar (x : TE) (c : Atom)

namespace TE

/-- The expression of a template in an environment. -/
def inst (env : List ℤ) : TE → WExp
  | var a => .var (a.ev env).toNat
  | cst a => .cst (a.ev env)
  | add x y => .add (x.inst env) (y.inst env)
  | sub x y => .sub (x.inst env) (y.inst env)
  | mul x y => .mul (x.inst env) (y.inst env)
  | sar x c => .sar (x.inst env) (c.ev env).toNat

def size : TE → ℕ
  | var _ => 0
  | cst _ => 1
  | add x y => x.size + y.size + 1
  | sub x y => x.size + y.size + 1
  | mul x y => x.size + y.size + 1
  | sar x _ => x.size + 1

/-- The operand atom (`TwinLX.opd`). -/
def opd (d : ℕ) : TE → Atom
  | var a => a
  | _ => .lit (-(d : ℤ))

/-- The tokens (`TwinLX.encWE`). -/
def tok : TE → List Atom
  | var _ => []
  | cst a => [.lit 1, a, .lit 0, .lit 0]
  | add x y => x.tok ++ y.tok ++ [.lit 2, x.opd (1 + y.size), y.opd 1, .lit 0]
  | sub x y => x.tok ++ y.tok ++ [.lit 3, x.opd (1 + y.size), y.opd 1, .lit 0]
  | mul x y => x.tok ++ y.tok ++ [.lit 4, x.opd (1 + y.size), y.opd 1, .lit 0]
  | sar x c => x.tok ++ [.lit 5, x.opd 1, c, .lit 0]

/-- The variable atoms and the shift atoms are nonnegative. -/
def NN (env : List ℤ) : TE → Prop
  | var a => 0 ≤ a.ev env
  | cst _ => True
  | add x y => x.NN env ∧ y.NN env
  | sub x y => x.NN env ∧ y.NN env
  | mul x y => x.NN env ∧ y.NN env
  | sar x c => x.NN env ∧ 0 ≤ c.ev env


theorem size_inst (env : List ℤ) : ∀ e : TE, (e.inst env).size = e.size
  | var _ => rfl
  | cst _ => rfl
  | add x y => by simp only [inst, WExp.size, size, size_inst env x, size_inst env y]
  | sub x y => by simp only [inst, WExp.size, size, size_inst env x, size_inst env y]
  | mul x y => by simp only [inst, WExp.size, size, size_inst env x, size_inst env y]
  | sar x _ => by simp only [inst, WExp.size, size, size_inst env x]

theorem opd_ev (env : List ℤ) (d : ℕ) : ∀ e : TE, e.NN env → (e.opd d).ev env = TwinLX.opd d (e.inst env)
  | var a, h => by simp only [opd, inst, TwinLX.opd]; exact (Int.toNat_of_nonneg h).symm
  | cst _, _ => rfl
  | add _ _, _ => rfl
  | sub _ _, _ => rfl
  | mul _ _, _ => rfl
  | sar _ _, _ => rfl

theorem tok_ev (env : List ℤ) : ∀ e : TE, e.NN env → e.tok.map (Atom.ev env) = TwinLX.encWE (e.inst env)
  | var _, _ => rfl
  | cst _, _ => rfl
  | add x y, ⟨hx, hy⟩ => by
    simp only [tok, inst, TwinLX.encWE, List.map_append, tok_ev env x hx, tok_ev env y hy, List.map_cons,
      List.map_nil, opd_ev env _ x hx, opd_ev env _ y hy, size_inst]; rfl
  | sub x y, ⟨hx, hy⟩ => by
    simp only [tok, inst, TwinLX.encWE, List.map_append, tok_ev env x hx, tok_ev env y hy, List.map_cons,
      List.map_nil, opd_ev env _ x hx, opd_ev env _ y hy, size_inst]; rfl
  | mul x y, ⟨hx, hy⟩ => by
    simp only [tok, inst, TwinLX.encWE, List.map_append, tok_ev env x hx, tok_ev env y hy, List.map_cons,
      List.map_nil, opd_ev env _ x hx, opd_ev env _ y hy, size_inst]; rfl
  | sar x c, ⟨hx, hc⟩ => by
    simp only [tok, inst, TwinLX.encWE, List.map_append, tok_ev env x hx, List.map_cons, List.map_nil,
      opd_ev env _ x hx, Int.toNat_of_nonneg hc]; rfl

/-- The tokens of a let-program entry (`TwinLX.encLE (.e _)`). -/
def tokLE (e : TE) : List Atom := e.tok ++ [.lit 6, e.opd 1, .lit 0, .lit 0]

theorem tokLE_ev (env : List ℤ) (e : TE) (h : e.NN env) :
    (tokLE e).map (Atom.ev env) = TwinLX.encLE (.e (e.inst env)) := by
  simp only [tokLE, TwinLX.encLE, List.map_append, tok_ev env e h, List.map_cons, List.map_nil,
    opd_ev env 1 e h]; rfl


end TE

/-! ## Constant templates of atoms -/

/-- **A list of atoms written out**, with a memory-free output. -/
theorem outsT {k : ℕ} {pre : List ℤ → Mem → Prop} (as : List Atom) (hws : ∀ a ∈ as, a.WS k) (B : ℕ)
    (hlit : ∀ a ∈ as, a.lmax ≤ B) :
    IsTwin (outsP as) k pre (fun xs _ => as.map (Atom.ev xs)) (fun _ => 2 * as.length) (fun _ => B) :=
  isTwin_outs as hws (fun _ _ hB a ha => TW5.lit_lt_of_le ((hlit a ha).trans hB))

/-! ## Sums -/

theorem sum_range_le (n c : ℕ) (f : ℕ → ℕ) (h : ∀ j < n, f j ≤ c) :
    ∑ j ∈ Finset.range n, f j ≤ n * c := by
  have := Finset.sum_le_card_nsmul (Finset.range n) f c (fun j hj => h j (Finset.mem_range.1 hj))
  simpa using this

end FrontW5r

end TermTwin

end RandomSubcubic

end LinearQuerySynthesis

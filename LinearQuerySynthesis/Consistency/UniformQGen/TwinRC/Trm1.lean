import LinearQuerySynthesis.Consistency.UniformQGen.TwinRC.TrmIface

set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

/-!
`e0E_num`: the terminal numbered by `num` is `tUnN ++ (26 copies of rdN)`, where `tUnN` (the unamplified
terminal) is the preparation `prepV`, the adjoint of the Givens product `gvPN`, the attenuation `atN`
and the exchange `tswN`, and a round `rdN` is `trN false`, the adjoint of `tUnN`, `trN true`, `tUnN`.
Also the tools of the composition (heap facts, a merge of twins over a parameter) and the sizes.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

open IBC IBC.LP Elem Elem.GenQ NumL Explicit

namespace TT

/-! ### Tools -/

abbrev V (i : ℕ) : Atom := .var i
abbrev L (z : ℤ) : Atom := .lit z

@[simp] theorem ev_V {env : List ℤ} {i : ℕ} : (V i).ev env = env.getD i 0 := rfl
@[simp] theorem ev_L {env : List ℤ} {z : ℤ} : (L z).ev env = z := rfl

theorem ws_V {d i : ℕ} (h : i < d) : (V i).WS d := h
@[simp] theorem ws_L {d : ℕ} {z : ℤ} : (L z).WS d := trivial
theorem lit_V {Z i : ℕ} : (V i).Lit Z := trivial
theorem lit_L {Z : ℕ} {z : ℤ} (h : z.natAbs < 2 ^ Z) : (L z).Lit Z := h

theorem HeapAt.mono {m m' : Mem} {a : ℕ} {l : List ℤ} (h : HeapAt m a l) (h' : ∃ t, m'.heap = m.heap ++ t) :
    HeapAt m' a l := by
  obtain ⟨t, ht⟩ := h'
  refine ⟨by rw [ht, List.length_append]; have := h.1; omega, fun j hj => ?_⟩
  rw [ht, List.getD_eq_getElem?_getD, List.getElem?_append_left (by have := h.1; omega),
    ← List.getD_eq_getElem?_getD]
  exact h.2 j hj

theorem HeapAt.run {m : Mem} {a : ℕ} {l : List ℤ} (h : HeapAt m a l) (P : LProg) (env : List ℤ) :
    HeapAt (P.run env m) a l := HeapAt.mono h (run_hprefix P env m)

theorem heapAt_matOld {T : LProg} {xs : List ℤ} {m : Mem} {a : ℕ} {l : List ℤ} (h : HeapAt m a l)
    (v : List ℤ) : HeapAt (matMem m (T.run xs m) v) a l := by
  obtain ⟨t, ht⟩ := run_hprefix T xs m
  exact HeapAt.mono h ⟨t ++ v, by simp [matMem, ht]⟩

theorem heapAt_matNew (m m₁ : Mem) (v : List ℤ) : HeapAt (matMem m m₁ v) m₁.heap.length v := by
  refine ⟨by simp [matMem], fun j hj => ?_⟩
  simp only [matMem]
  rw [List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left]

/-- **A family of twins of one program, merged** over a parameter, the output read off the parameters. -/
theorem IsTwin.exOut {ι : Type*} {T : LProg} {k : ℕ} {pre : ι → List ℤ → Mem → Prop}
    {out : ι → List ℤ → Mem → List ℤ} {out' : List ℤ → Mem → List ℤ} {W B : List ℤ → ℕ} (hws : T.WS k)
    (h : ∀ i, IsTwin T k (pre i) (out i) W B) (ho : ∀ i xs m, pre i xs m → out i xs m = out' xs m) :
    IsTwin T k (fun xs m => ∃ i, pre i xs m) out' W B where
  ws := hws
  run xs m hl := fun ⟨i, hp⟩ => by rw [(h i).run xs m hl hp, ho i xs m hp]
  work xs m hl := fun ⟨i, hp⟩ => (h i).work xs m hl hp
  fits Z xs m hl := fun ⟨i, hp⟩ => (h i).fits Z xs m hl hp

/-! ### Sizes -/

theorem encC_append (c₁ c₂ : List (EG ℕ)) : encC (c₁ ++ c₂) = encC c₁ ++ encC c₂ := by
  simp [encC]

theorem length_encC (c : List (EG ℕ)) : (encC c).length = 3 * c.length := by
  induction c with
  | nil => rfl
  | cons e c ih =>
    simp only [encC, List.flatMap_cons, List.length_append, length_encG, List.length_cons] at ih ⊢
    omega

theorem encNLU_append {T : Type} (tg : T → ℤ) (l₁ l₂ : List (NOp T)) :
    encNLU tg (l₁ ++ l₂) = encNLU tg l₁ ++ encNLU tg l₂ := by
  simp [encNLU, List.flatMap_append]

theorem encNLU_nofCirc {T : Type} (tg : T → ℤ) (c : List (EG ℕ)) :
    encNLU tg (nofCirc c : List (NOp T)) = encC c := by
  induction c with
  | nil => rfl
  | cons e c ih =>
    simp only [nofCirc, List.map_cons, encNLU, List.flatMap_cons, encC] at ih ⊢
    rw [ih]; rfl

theorem wszT_append {T : Type} (l₁ l₂ : List (NOp T)) : wszT (l₁ ++ l₂) = wszT l₁ + wszT l₂ := by
  simp [wszT, List.map_append, List.sum_append]

theorem wszT_nofCirc {T : Type} (c : List (EG ℕ)) : wszT (nofCirc c : List (NOp T)) = 3 * c.length := by
  induction c with
  | nil => rfl
  | cons e c ih =>
    simp only [nofCirc, List.map_cons, wszT, List.map_map, List.sum_cons, List.length_cons] at ih ⊢
    rw [show (nopSz ∘ NOp.g : EG ℕ → ℕ) = fun _ => 3 from rfl] at ih ⊢
    simp only [nopSz] at ih ⊢
    omega

theorem wszT_nopAdjL {T : Type} (l : List (NOp T)) : wszT (nopAdjL l) = wszT l := by
  have h : (nopSz ∘ nopAdj : NOp T → ℕ) = nopSz := by
    funext o
    cases o <;> rfl
  simp only [wszT, nopAdjL, List.map_reverse, List.sum_reverse, List.map_map, h]

theorem two_length_le_wszT {T : Type} (l : List (NOp T)) : 2 * l.length ≤ wszT l := by
  induction l with
  | nil => simp [wszT]
  | cons o l ih =>
    have : 2 ≤ nopSz o := by cases o <;> simp [nopSz]
    simp only [wszT, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    omega

theorem wszT_flatMap_const {T : Type} (l : List (NOp T)) :
    ∀ m : ℕ, wszT ((List.range m).flatMap fun _ => l) = m * wszT l
  | 0 => by simp [wszT]
  | m + 1 => by
    rw [List.range_succ, List.flatMap_append, wszT_append, wszT_flatMap_const l m]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    ring

theorem ecirc_map_map {α β γ : Type*} (f : β → γ) (g : α → β) (c : ECirc α) :
    ECirc.map f (ECirc.map g c) = ECirc.map (f ∘ g) c := by
  simp only [ECirc.map, List.map_map]
  congr 1
  funext e
  cases e <;> rfl

theorem ecirc_map_adj {α : Type*} (f : α → ℕ) (c : ECirc α) :
    ECirc.map f (ECirc.adj c) = ECirc.adj (ECirc.map f c) :=
  IBC.LP.adj_map f c

/-! ### The parts, numbered -/

noncomputable section

variable (n p : ℕ)

/-- The tags of the terminal's two lookups. -/
abbrev Tg : Type := Fin (Prm.J n + 1) × Fin 8

/-- The preparation, numbered. -/
def prepV : List (NOp (Tg n)) :=
  (RS.tPrepOpsX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)
    (Prm.d₀ n) ((0 : Fin (Prm.J n + 1)), (0 : Fin 8)) ((0 : Fin (Prm.J n + 1)), (1 : Fin 8))).map
      (EOp.num (νT n p))

/-- The numbering of the Givens wires. -/
def νG : GvW (Prm.K₁ n p) (rCh n p) → ℕ :=
  νT n p ∘ ιGv (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (Prm.D n p + 3)
    (tpGvX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3))

/-- The Givens rotation `k`, numbered. -/
def gvN (k : ℕ) : ECirc ℕ :=
  ECirc.map (νG n p) (RS.gvC k (gvAE (rCh n p) (Prm.d₀ n) k) (gvBE (rCh n p) (Prm.d₀ n) k))

/-- The Givens product, numbered. -/
def gvPN : ECirc ℕ := ECirc.map (νG n p) (Explicit.gvPC (Prm.d₀ n) (Prm.K₁ n p) (rCh n p) (Prm.d₀ n - 1))

/-- The attenuation, numbered. -/
def atN : ECirc ℕ :=
  ECirc.map (νT n p ∘ ιAt (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (Prm.D n p + 3)
      (tpAtX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)))
    (RS.atC (rCh n p) (attAE (rCh n p) (Prm.d₀ n)) (attBE (rCh n p) (Prm.d₀ n)))

/-- The binary exchange, numbered. -/
def tswN : ECirc ℕ :=
  ECirc.map (νT n p)
    (RS.tswCX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.d₀ n)
      (TPoolX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3))
      (tpBsX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)))

/-- The reflection about the data port, numbered. -/
def trN (neg : Bool) : ECirc ℕ :=
  ECirc.map (νT n p)
    (Explicit.trCX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.d₀ n)
      (TPoolX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3))
      (tpPtX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)) neg)

/-- **The unamplified terminal, numbered.** -/
def tUnN : List (NOp (Tg n)) :=
  prepV n p ++ (nofCirc (ECirc.adj (gvPN n p)) ++ (nofCirc (atN n p) ++ nofCirc (tswN n p)))

/-- **One round, numbered.** -/
def rdN : List (NOp (Tg n)) :=
  nofCirc (trN n p false) ++ (nopAdjL (tUnN n p) ++ (nofCirc (trN n p true) ++ tUnN n p))

theorem tUn_num :
    (Explicit.tUnOpsX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.d₀ n)
      ((0 : Fin (Prm.J n + 1)), (0 : Fin 8)) ((0 : Fin (Prm.J n + 1)), (1 : Fin 8))).map
        (EOp.num (νT n p)) = tUnN n p := by
  simp only [Explicit.tUnOpsX, List.map_append, NumL.map_num_ofCirc, ecirc_map_map, ecirc_map_adj]
  rfl

theorem trmOps_num : ∀ m : ℕ,
    (Explicit.trmOpsX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.d₀ n)
      ((0 : Fin (Prm.J n + 1)), (0 : Fin 8)) ((0 : Fin (Prm.J n + 1)), (1 : Fin 8)) m).map
        (EOp.num (νT n p)) = tUnN n p ++ (List.range m).flatMap fun _ => rdN n p
  | 0 => by simp [Explicit.trmOpsX, tUn_num]
  | m + 1 => by
    rw [Explicit.trmOpsX, List.map_append, trmOps_num m, List.range_succ, List.flatMap_append]
    simp only [List.map_append, NumL.map_num_ofCirc, IBC.LP.num_adj, tUn_num, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.append_assoc]
    rfl

/-- **The numbered terminal.** -/
theorem e0E_num : (e0E n p).map (EOp.num num) = tUnN n p ++ (List.range 26).flatMap fun _ => rdN n p := by
  unfold e0E
  refine (NumL.map_num_map _ _ _).trans ?_
  refine (NumL.map_num_map _ _ _).trans ?_
  exact trmOps_num n p 26

theorem encC_gvPC (f : GvW (Prm.K₁ n p) (rCh n p) → ℕ) : ∀ m : ℕ,
    encC (ECirc.map f (Explicit.gvPC (Prm.d₀ n) (Prm.K₁ n p) (rCh n p) m)) =
      (List.range m).flatMap fun k =>
        encC (ECirc.map f (RS.gvC k (gvAE (rCh n p) (Prm.d₀ n) k) (gvBE (rCh n p) (Prm.d₀ n) k)))
  | 0 => by simp [Explicit.gvPC, ECirc.map, encC]
  | m + 1 => by
    rw [Explicit.gvPC, List.range_succ, List.flatMap_append, ← encC_gvPC f m]
    simp only [ECirc.map, List.map_append, encC_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]

theorem encC_gvPN : encC (gvPN n p) = (List.range (Prm.d₀ n - 1)).flatMap fun k => encC (gvN n p k) :=
  encC_gvPC n p (νG n p) (Prm.d₀ n - 1)

/-- **The written numbers of the terminal**: `53` copies of the unamplified terminal at least. -/
theorem wszT_e0E : 53 * wszT (tUnN n p) ≤ wszT ((e0E n p).map (EOp.num num)) := by
  rw [e0E_num, wszT_append, wszT_flatMap_const]
  simp only [rdN, wszT_append, wszT_nopAdjL]
  nlinarith

/-- The Givens product is a third of the unamplified terminal's written numbers at most. -/
theorem three_gvPN_le : 3 * (gvPN n p).length ≤ wszT (tUnN n p) := by
  simp only [tUnN, wszT_append, wszT_nofCirc, ECirc.adj, List.length_reverse, List.length_map]
  omega

end

end TT

end GenA2

end RS

end Refined

end LinearQuerySynthesis

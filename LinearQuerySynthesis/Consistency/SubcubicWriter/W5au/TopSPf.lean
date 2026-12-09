import LinearQuerySynthesis.Consistency.SubcubicWriter.W5au.TopSB

set_option autoImplicit false

/-!
# The reader block twin (`S_pt`)

`S_pt`: for every connector-like twin `TC` (value `V`), the reader block `SP TS TR TC` at the
arguments `s.args` with the heap `s.Mem0` writes `V s.conn`, with work `s.work` and fit width `s.fit`.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace PlanTwin

namespace W5au

open IBC IBC.LP IBC.LP.TW5 IBC.LP.TW5.ZK IBC.LP.W5au SLC TwinRC

/-- The arguments of the connector call (levels of `SP`). -/
def argsC : List Atom :=
  [.var 26, .var 60, .var 13, .var 73, .var 10, .var 11, .var 14, .var 15, .var 16, .var 17, .var 18, .var 76,
    .var 63, .var 79, .var 63, .var 23, .var 54, .var 24, .var 68]

namespace SIn

variable (s : SIn)

def Tw' : List ℕ := WiredScreen.resize s.Tw s.p.Wd
def Nw' : List ℕ := WiredScreen.resize s.Nw s.p.Wd

def E72 (a1 a2 a3 : ℕ) : List ℤ := eM (s.E69 a1 a2) (pows s.p.bB) a3
def E73 (a1 a2 a3 : ℕ) : List ℤ := s.E72 a1 a2 a3 ++ [((a3 + s.p.bB : ℕ) : ℤ)]
def E74 (a1 a2 a3 : ℕ) : List ℤ := s.E73 a1 a2 a3 ++ [((2 ^ s.p.bB : ℕ) : ℤ)]
def E77 (a1 a2 a3 a4 : ℕ) : List ℤ := eM (s.E74 a1 a2 a3) (encL s.Tw') a4
def E80 (a1 a2 a3 a4 a5 : ℕ) : List ℤ := eM (s.E77 a1 a2 a3 a4) (encL s.Nw') a5

def M45 (a1 : ℕ) (mm : Mem) : Prop := s.Mem0 mm ∧ HeapAt mm a1 [(s.p.D.size : ℤ)]
def M49 (a1 a2 : ℕ) (mm : Mem) : Prop := s.M45 a1 mm ∧ HeapAt mm a2 [(s.p.L.size : ℤ)]
def M72 (a1 a2 a3 : ℕ) (mm : Mem) : Prop := s.M49 a1 a2 mm ∧ HeapAt mm a3 (pows s.p.bB)
def M77 (a1 a2 a3 a4 : ℕ) (mm : Mem) : Prop := s.M72 a1 a2 a3 mm ∧ HeapAt mm a4 (encL s.Tw')
def M80 (a1 a2 a3 a4 a5 : ℕ) (mm : Mem) : Prop := s.M77 a1 a2 a3 a4 mm ∧ HeapAt mm a5 (encL s.Nw')

/-- The work of a reader block. -/
def work (cS cR cC jC : ℕ) : ℕ :=
  connWork s.p.D s.p.aw s.p.K₁ s.p.K₂ cC jC + cS * (s.p.D + 1) + cS * (s.p.L + 1) + 2 * (cR * (s.p.Wd + 1)) +
    14 * s.p.Wd + 18 * s.p.bB + 200

/-- The fit width of a reader block. -/
def fit (cS cR cC jC : ℕ) : ℕ :=
  (s.base + s.Q + 2 ^ s.p.bB + connWork s.p.D s.p.aw s.p.K₁ s.p.K₂ cC jC + s.p.Xmax).size + s.p.bB + cS + cR +
    cC + 2

theorem hmono0 : HMono s.Mem0 :=
  hmono_and (hmono_heapAt _ _) (hmono_and (hmono_heapAt _ _) (hmono_and (hmono_heapAt _ _)
    (hmono_and (hmono_heapAt _ _) (fun _ _ h _ => h))))

theorem len_args : s.args.length = 25 := by simp [SIn.args, Pm.args]

theorem len_E80 (a1 a2 a3 a4 a5 : ℕ) : (s.E80 a1 a2 a3 a4 a5).length = 80 := by
  simp [E80, E77, E74, E73, E72, E69, E50, E46, E42, eM, SIn.args, Pm.args, Pm.vs1, Pm.vs2, Tw', Nw', encL,
    WiredScreen.resize_length]

theorem argsC_eval (a1 a2 a3 a4 a5 : ℕ) :
    argVals (s.E80 a1 a2 a3 a4 a5) argsC = connArgs s.p.D s.p.aw s.Q (2 ^ s.p.bB) s.p.K₁ s.p.K₂ s.base s.z s.o
      s.q₁ s.q₂ a4 s.Tw'.length a5 s.Nw'.length s.aF s.p.wp s.aA s.p.wA := by
  simp [argVals, argsC, connArgs, E80, E77, E74, E73, E72, E69, E50, E46, E42, eM, SIn.args, Pm.args, Pm.vs1,
    Pm.vs2, Tw', Nw', encL, WiredScreen.resize_length, Atom.ev]

end SIn

theorem argsLmax_argsC : argsLmax argsC = 0 := rfl

namespace SIn

variable (s : SIn)

theorem len_E42 : s.E42.length = 42 := by simp [E42, SIn.args, Pm.args, Pm.vs1]
theorem len_E45 (a1 : ℕ) : (eM s.E42 [(s.p.D.size : ℤ)] a1).length = 45 := by simp [s.len_E42]
theorem len_E46 (a1 : ℕ) : (s.E46 a1).length = 46 := by simp [E46, s.len_E42]
theorem len_E49 (a1 a2 : ℕ) : (eM (s.E46 a1) [(s.p.L.size : ℤ)] a2).length = 49 := by simp [s.len_E46]
theorem len_E50 (a1 a2 : ℕ) : (s.E50 a1 a2).length = 50 := by simp [E50, s.len_E46]
theorem len_E69 (a1 a2 : ℕ) : (s.E69 a1 a2).length = 69 := by simp [E69, s.len_E50, Pm.vs2]
theorem len_E72 (a1 a2 a3 : ℕ) : (s.E72 a1 a2 a3).length = 72 := by simp [E72, s.len_E69, pows]
theorem len_E73 (a1 a2 a3 : ℕ) : (s.E73 a1 a2 a3).length = 73 := by simp [E73, s.len_E72]
theorem len_E74 (a1 a2 a3 : ℕ) : (s.E74 a1 a2 a3).length = 74 := by simp [E74, s.len_E73]
theorem len_E77 (a1 a2 a3 a4 : ℕ) : (s.E77 a1 a2 a3 a4).length = 77 := by
  simp [E77, s.len_E74, Tw', encL, WiredScreen.resize_length]

theorem ev_TR1 (a1 a2 a3 : ℕ) : argVals (s.E74 a1 a2 a3) [.var 19, .var 20, .var 63] =
    [(s.aT : ℤ), (s.Tw.length : ℤ), (s.p.Wd : ℤ)] := by
  simp [argVals, E74, E73, E72, E69, E50, E46, E42, eM, SIn.args, Pm.args, Pm.vs1, Pm.vs2, pows, Atom.ev]

theorem ev_TR2 (a1 a2 a3 a4 : ℕ) : argVals (s.E77 a1 a2 a3 a4) [.var 21, .var 22, .var 63] =
    [(s.aN : ℤ), (s.Nw.length : ℤ), (s.p.Wd : ℤ)] := by
  simp [argVals, E77, E74, E73, E72, E69, E50, E46, E42, eM, SIn.args, Pm.args, Pm.vs1, Pm.vs2, Tw', encL, WiredScreen.resize_length, pows, Atom.ev]

theorem ev_72 (a1 a2 a3 : ℕ) : (Atom.var 72).ev (s.E73 a1 a2 a3) = ((a3 + s.p.bB : ℕ) : ℤ) := by
  simp only [Atom.ev, E73]
  rw [← s.len_E72 a1 a2 a3, getD_snoc_eq]

theorem ev_bind72 (a1 a2 a3 : ℕ) :
    Op.app .add ((Atom.var 71).ev (s.E72 a1 a2 a3)) ((Atom.var 9).ev (s.E72 a1 a2 a3)) = ((a3 + s.p.bB : ℕ) : ℤ) := by
  simp [Op.app, E72, E69, E50, E46, E42, eM, SIn.args, Pm.args, Pm.vs1, Pm.vs2, pows, Atom.ev]

theorem ev_pow (a1 a2 : ℕ) : argVals (s.E69 a1 a2) [.var 9] = [(s.p.bB : ℤ)] := by
  simp [argVals, E69, E50, E46, E42, eM, SIn.args, Pm.args, Pm.vs1, Pm.vs2, Atom.ev]

theorem ev_48 (a1 a2 : ℕ) : (Atom.var 48).ev (eM (s.E46 a1) [(s.p.L.size : ℤ)] a2) = (a2 : ℤ) := by
  simp [E46, E42, eM, SIn.args, Pm.args, Pm.vs1, Atom.ev]

theorem ev_TS2 (a1 : ℕ) : argVals (s.E46 a1) [.var 0, .var 0] = [(s.p.L : ℤ), (s.p.L : ℤ)] := by
  simp [argVals, E46, E42, eM, SIn.args, Pm.args, Pm.vs1, Atom.ev]

theorem ev_44 (a1 : ℕ) : (Atom.var 44).ev (eM s.E42 [(s.p.D.size : ℤ)] a1) = (a1 : ℤ) := by
  simp [E42, eM, SIn.args, Pm.args, Pm.vs1, Atom.ev]

theorem ev_TS1 : argVals s.E42 [.var 26, .var 26] = [(s.p.D : ℤ), (s.p.D : ℤ)] := by
  simp [argVals, E42, SIn.args, Pm.args, Pm.vs1, Atom.ev]

end SIn

theorem heapAt_one {mm : Mem} {a : ℕ} {x : ℤ} (h : HeapAt mm a [x]) : mm.heap.getD a 0 = x ∧ a < mm.heap.length := by
  have := h.2 0 (by simp)
  simp only [Nat.add_zero, List.getD_cons_zero] at this
  exact ⟨this, by have := h.1; simp at this; omega⟩

section N

variable {L : List ℤ} {Q : Mem → Prop}

/-- `pt_mat` at a known depth `n` and one fit width. -/
theorem pt_matN {T body : LProg} {v o : List ℤ} {WT WB B : ℕ} (n : ℕ) (hn : L.length = n) (hQ : HMono Q)
    (hT : PT T L Q v WT B)
    (hb : ∀ a : ℕ, PT body (L ++ [(v.length : ℤ), ((a + v.length : ℕ) : ℤ), (a : ℤ)])
      (fun m => Q m ∧ HeapAt m a v) o WB B) :
    PT (matP n (shiftP T n 1) body) L Q o (WT + 7 * v.length + WB + 10) B := by
  subst hn
  have := pt_mat hQ hT hb
  rwa [max_self] at this

/-- `pt_call` at a known depth `n` and a fit width `B`. -/
theorem pt_callN {k' : ℕ} {T : LProg} {preT : List ℤ → Mem → Prop} {outT : List ℤ → Mem → List ℤ}
    {WT BT : List ℤ → ℕ} {o : List ℤ} (h : IsTwin T k' preT outT WT BT) (args : List Atom) (n : ℕ)
    (hn : L.length = n) (hk : args.length = k') (hargs : ∀ a ∈ args, a.WS n)
    (hpre : ∀ m, Q m → preT (argVals L args) m) (hout : ∀ m, Q m → outT (argVals L args) m = o) (B : ℕ)
    (hB : max (BT (argVals L args)) (argsLmax args) ≤ B) :
    PT (T.call k' n args) L Q o (WT (argVals L args)) B := by
  subst hn
  exact pt_mono (pt_call h args hk (fun a ha => hargs a ha) hpre hout) le_rfl hB

/-- `pt_callP` at a known depth `n` and arity `k`. -/
theorem pt_callPN {T : LProg} {L' : List ℤ} {Q' : Mem → Prop} {o : List ℤ} {W B : ℕ}
    (h : PT T L' Q' o W B) (args : List Atom) (k n : ℕ) (hk' : L'.length = k) (hn : L.length = n)
    (hk : args.length = L'.length) (hargs : ∀ a ∈ args, a.WS n) (hv : argVals L args = L')
    (hq : ∀ m, Q m → Q' m) :
    PT (T.call k n args) L Q o W (max B (argsLmax args)) := by
  subst hn hk'
  exact pt_callP h args hk hargs hv hq

end N

theorem S_pt {TS TR TC : LProg} {cS cR cC jC : ℕ} {V : WiredChain.Circuit → List ℤ}
    (hS : ∀ x m : ℕ, x < 2 ^ m → IsTwin TS 2 (fun xs _ => xs = [(x : ℤ), (m : ℤ)]) (fun _ _ => [(x.size : ℤ)])
      (fun _ => cS * (m + 1)) (fun _ => cS))
    (hR : ∀ (ws : List ℕ) (V a : ℕ), IsTwin TR 3
      (fun xs m => xs = [(a : ℤ), (ws.length : ℤ), (V : ℤ)] ∧ HeapAt m a (encL ws))
      (fun _ _ => encL (WiredScreen.resize ws V)) (fun _ => cR * (V + 1)) (fun _ => cR))
    (hC : ∀ (d a Q B K₁ K₂ base z o q₁ q₂ aT aN aF wF aA wA : ℕ) (Tw Nw : List ℕ) (F A : ℕ → List ℕ),
      K₂ ≤ RecordTerminalPayload.width a →
      IsTwin TC 19 (fun xs m => xs = connArgs d a Q B K₁ K₂ base z o q₁ q₂ aT Tw.length aN Nw.length aF wF aA wA ∧
          HeapAt m aT (encL Tw) ∧ HeapAt m aN (encL Nw) ∧ TabHeap d F A aF wF aA wA m)
        (fun _ _ => V (RecordTerminalPort.connector d a Q B K₁ K₂ base z o q₁ q₂ Tw Nw F A))
        (fun _ => connWork d a K₁ K₂ cC jC) (fun _ => (base + Q + B + connWork d a K₁ K₂ cC jC).size + cC))
    (s : SIn) :
    PT (SP TS TR TC) s.args s.Mem0 (V s.conn) (s.work cS cR cC jC) (s.fit cS cR cC jC) := by
  have hK : s.p.K₂ ≤ RecordTerminalPayload.width s.p.aw := by
    simp only [RecordTerminalPayload.width, Pm.aw]; omega
  have hfit : (s.base + s.Q + 2 ^ s.p.bB + connWork s.p.D s.p.aw s.p.K₁ s.p.K₂ cC jC).size + cC ≤
      s.fit cS cR cC jC := by
    have := Nat.size_le_size (Nat.le_add_right (s.base + s.Q + 2 ^ s.p.bB +
      connWork s.p.D s.p.aw s.p.K₁ s.p.K₂ cC jC) s.p.Xmax)
    simp only [SIn.fit]; omega
  have hXm : s.p.Xmax < 2 ^ s.fit cS cR cC jC := by
    have h1 := Nat.lt_size_self s.p.Xmax
    have h2 := Nat.size_le_size (Nat.le_add_left s.p.Xmax (s.base + s.Q + 2 ^ s.p.bB +
      connWork s.p.D s.p.aw s.p.K₁ s.p.K₂ cC jC))
    exact h1.trans_le (Nat.pow_le_pow_right (by norm_num) (by simp only [SIn.fit]; omega))
  have hvs : ∀ x ∈ s.p.vs1 ++ s.p.vs2, ∀ Z, s.fit cS cR cC jC ≤ Z → ((x : ℕ) : ℤ).natAbs < 2 ^ Z := by
    intro x hx Z hZ
    rw [Int.natAbs_natCast]
    exact (vs_le s.p x hx).trans_lt (hXm.trans_le (Nat.pow_le_pow_right (by norm_num) hZ))
  have hB0 : ∀ c : ℕ, c ≤ cS + cR + cC → max c 0 ≤ s.fit cS cR cC jC := by
    intro c hc; simp only [SIn.fit, Nat.max_zero]; omega
  have hM49 : ∀ a1 a2, HMono (s.M49 a1 a2) := fun _ _ =>
    hmono_and (hmono_and s.hmono0 (hmono_heapAt _ _)) (hmono_heapAt _ _)
  -- the connector call
  have h80 := fun a1 a2 a3 a4 a5 => pt_callN (L := s.E80 a1 a2 a3 a4 a5) (Q := s.M80 a1 a2 a3 a4 a5)
    (hC s.p.D s.p.aw s.Q (2 ^ s.p.bB) s.p.K₁ s.p.K₂ s.base s.z s.o s.q₁ s.q₂ a4 a5 s.aF s.p.wp s.aA s.p.wA
      s.Tw' s.Nw' s.F s.A hK)
    argsC 80 (s.len_E80 a1 a2 a3 a4 a5) rfl (by simp [argsC, Atom.WS])
    (fun mm hm => ⟨s.argsC_eval a1 a2 a3 a4 a5, hm.1.2, hm.2, hm.1.1.1.1.1.2.2⟩) (fun _ _ => rfl)
    (o := V s.conn) (s.fit cS cR cC jC) (by rw [argsLmax_argsC, Nat.max_zero]; exact hfit)
  -- the label pins and the index pins resized
  have h77 := fun a1 a2 a3 a4 => pt_matN (L := s.E77 a1 a2 a3 a4) (Q := s.M77 a1 a2 a3 a4) 77
    (s.len_E77 a1 a2 a3 a4)
    (hmono_and (hmono_and (hmono_and (hmono_and s.hmono0 (hmono_heapAt _ _)) (hmono_heapAt _ _))
      (hmono_heapAt _ _)) (hmono_heapAt _ _))
    (pt_callN (L := s.E77 a1 a2 a3 a4) (Q := s.M77 a1 a2 a3 a4) (hR s.Nw s.p.Wd s.aN)
      [.var 21, .var 22, .var 63] 77 (s.len_E77 a1 a2 a3 a4) rfl (by simp [Atom.WS])
      (fun mm hm => ⟨s.ev_TR2 a1 a2 a3 a4, hm.1.1.1.1.2.1⟩) (fun _ _ => rfl) (s.fit cS cR cC jC)
      (hB0 cR (by omega)))
    (fun a5 => h80 a1 a2 a3 a4 a5)
  have h74 := fun a1 a2 a3 => pt_matN (L := s.E74 a1 a2 a3) (Q := s.M72 a1 a2 a3) 74 (s.len_E74 a1 a2 a3)
    (hmono_and (hM49 a1 a2) (hmono_heapAt _ _))
    (pt_callN (L := s.E74 a1 a2 a3) (Q := s.M72 a1 a2 a3) (hR s.Tw s.p.Wd s.aT)
      [.var 19, .var 20, .var 63] 74 (s.len_E74 a1 a2 a3) rfl (by simp [Atom.WS])
      (fun mm hm => ⟨s.ev_TR1 a1 a2 a3, hm.1.1.1.1⟩) (fun _ _ => rfl) (s.fit cS cR cC jC)
      (hB0 cR (by omega)))
    (fun a4 => h77 a1 a2 a3 a4)
  -- `2^bB`
  have h73 := fun a1 a2 a3 => pt_hget (L := s.E73 a1 a2 a3) (Q := s.M72 a1 a2 a3) (.var 72)
    (by rw [s.len_E73]; simp [Atom.WS]) (x := ((2 ^ s.p.bB : ℕ) : ℤ))
    (fun mm hm => by
      rw [s.ev_72, Int.toNat_natCast]
      have := hm.2.2 s.p.bB (by simp [pows_length])
      rw [this, pows_getD _ _ le_rfl])
    (fun mm hm => by
      rw [s.ev_72, Int.toNat_natCast]
      have := hm.2.1
      simp only [pows_length] at this; omega)
    (h74 a1 a2 a3)
  have h72 := fun a1 a2 a3 => pt_bind (L := s.E72 a1 a2 a3) (Q := s.M72 a1 a2 a3) .add (.var 71) (.var 9)
    (by rw [s.len_E72]; simp [Atom.WS]) (by rw [s.len_E72]; simp [Atom.WS]) (x := ((a3 + s.p.bB : ℕ) : ℤ))
    (s.ev_bind72 a1 a2 a3) (h73 a1 a2 a3)
    (fun Z mm _ _ hM hm _ => by
      rw [Int.natAbs_natCast]
      have h1 := hm.2.1
      have h2 := hM.2.2.2
      simp only [pows_length] at h1; omega)
  have h69 := fun a1 a2 => pt_matN (L := s.E69 a1 a2) (Q := s.M49 a1 a2) 69 (s.len_E69 a1 a2) (hM49 a1 a2)
    (pt_mono (pt_callPN (L := s.E69 a1 a2) (Q := s.M49 a1 a2) (powP_pt s.p.bB) [.var 9] 1 69 rfl
      (s.len_E69 a1 a2) rfl (by simp [Atom.WS]) (s.ev_pow a1 a2) (fun _ _ => trivial)) le_rfl
      (by simp only [argsLmax, Atom.lmax, List.map, List.foldr, Nat.max_zero, SIn.fit]; omega))
    (fun a3 => h72 a1 a2 a3)
  -- the second chain: `w'`, `aw`, the index width, the phase width
  have h50 := fun a1 a2 => pt_chain (Q := s.M49 a1 a2) chain2 (s.p.vs2.map fun x : ℕ => (x : ℤ)) (s.E50 a1 a2)
    (s.chain2_ok a1 a2) (fun x hx Z hZ => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      exact hvs y (List.mem_append_right _ hy) Z hZ) (h69 a1 a2)
  -- the size of `L`
  have h49 := fun a1 a2 => pt_hget (L := eM (s.E46 a1) [(s.p.L.size : ℤ)] a2) (Q := s.M49 a1 a2) (.var 48)
    (by rw [s.len_E49]; simp [Atom.WS]) (x := (s.p.L.size : ℤ))
    (fun mm hm => by rw [s.ev_48, Int.toNat_natCast]; exact (heapAt_one hm.2).1)
    (fun mm hm => by rw [s.ev_48, Int.toNat_natCast]; exact (heapAt_one hm.2).2)
    (h50 a1 a2)
  have h46 := fun a1 => pt_matN (L := s.E46 a1) (Q := s.M45 a1) 46 (s.len_E46 a1)
    (hmono_and s.hmono0 (hmono_heapAt _ _))
    (pt_callN (L := s.E46 a1) (Q := s.M45 a1) (hS s.p.L s.p.L Nat.lt_two_pow_self) [.var 0, .var 0] 46
      (s.len_E46 a1) rfl (by simp [Atom.WS]) (fun _ _ => s.ev_TS2 a1) (fun _ _ => rfl)
      (o := [(s.p.L.size : ℤ)]) (s.fit cS cR cC jC) (hB0 cS (by omega)))
    (fun a2 => h49 a1 a2)
  -- the size of `D`
  have h45 := fun a1 => pt_hget (L := eM s.E42 [(s.p.D.size : ℤ)] a1) (Q := s.M45 a1) (.var 44)
    (by rw [s.len_E45]; simp [Atom.WS]) (x := (s.p.D.size : ℤ))
    (fun mm hm => by rw [s.ev_44, Int.toNat_natCast]; exact (heapAt_one hm.2).1)
    (fun mm hm => by rw [s.ev_44, Int.toNat_natCast]; exact (heapAt_one hm.2).2)
    (h46 a1)
  have h42 := pt_matN (L := s.E42) (Q := s.Mem0) 42 s.len_E42 s.hmono0
    (pt_callN (L := s.E42) (Q := s.Mem0) (hS s.p.D s.p.D Nat.lt_two_pow_self) [.var 26, .var 26] 42
      s.len_E42 rfl (by simp [Atom.WS]) (fun _ _ => s.ev_TS1) (fun _ _ => rfl)
      (o := [(s.p.D.size : ℤ)]) (s.fit cS cR cC jC) (hB0 cS (by omega)))
    (fun a1 => h45 a1)
  -- the first chain: `D`, `e`, `m`, `w`
  have h25 := pt_chain (Q := s.Mem0) chain1 (s.p.vs1.map fun x : ℕ => (x : ℤ)) s.args s.chain1_ok
    (fun x hx Z hZ => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      exact hvs y (List.mem_append_left _ hy) Z hZ) h42
  refine pt_mono h25 ?_ le_rfl
  simp only [chain1, chain2, List.length_cons, List.length_nil, pows_length, encL,
    List.length_map, WiredScreen.resize_length, SIn.work]
  omega

end W5au

end PlanTwin

end RandomSubcubic

end LinearQuerySynthesis

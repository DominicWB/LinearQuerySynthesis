import LinearQuerySynthesis.Consistency.SubcubicWriter.W5v.G2BodyP

set_option autoImplicit false

/-!
* `stageP`: the ports of the body (depth 85);
* `stageA`: payload to the heap, its gates, tag pins, eight-way read, then `stageP` (depth 74);
* `stageB`: ports, chosen array, permutation table to the heap, the front, `base`, then `stageA`
 (depth 64).
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace BodyTwin

open IBC IBC.LP

/-! ## Reading an environment -/

theorem ev_lt {l s : List ℤ} {i : ℕ} (h : i < l.length) : (l ++ s).getD i 0 = l.getD i 0 :=
  getD_append_lt h

theorem ev_ge {l s : List ℤ} {i : ℕ} (h : l.length ≤ i) :
    (l ++ s).getD i 0 = s.getD (i - l.length) 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right h]

/-- The public numbers of the parameters `FA ++ PA` (`|FA| = 38`, `|PA| = 26`). -/
theorem pubAt_ev {FA PA s : List ℤ} (hFA : FA.length = 38) (hPA : PA.length = 26) :
    pubAt.map (Atom.ev (FA ++ (PA ++ s))) = PA := by
  apply List.ext_getElem
  · simp [pubAt, hPA]
  · intro t h1 h2
    simp only [pubAt, List.length_map, List.length_range] at h1
    simp only [pubAt, List.getElem_map, List.getElem_range, Atom.ev]
    rw [ev_ge (show FA.length ≤ 38 + t by omega), hFA, Nat.add_sub_cancel_left,
      ev_lt (show t < PA.length by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
    rfl

/-- Evaluate the atoms of a nested environment. -/
syntax "evs" "[" (Lean.Parser.Tactic.simpStar <|> Lean.Parser.Tactic.simpErase <|>
  Lean.Parser.Tactic.simpLemma),* "]" : tactic
macro_rules
  | `(tactic| evs [$ts,*]) => `(tactic| simp only [Nat.reduceLT, Nat.reduceLeDiff, Nat.reduceSub,
      Nat.reduceAdd, Atom.ev, Op.app, argVals, List.map_cons,
      List.map_nil, List.map_append, List.append_assoc, List.cons_append, List.nil_append,
      List.singleton_append, List.length_append, List.length_cons, List.length_nil, ev_lt, ev_ge,
      List.getD_cons_succ, List.getD_cons_zero, Int.toNat_natCast, Nat.cast_ofNat, Nat.cast_one,
      Nat.cast_zero, $ts,*])

/-!  ## Combinators (`matVB`, `hmono_mat`) -/

section
variable {k : ℕ} {α : Type} {e : α → List ℤ} {Q : α → Mem → Prop} {body : LProg} {out : List ℤ}
  {WB B : ℕ}

theorem matVB {T : LProg} {v : List ℤ} {WT : ℕ} (hQ : HMono Q)
    (hT : IsTwin T k (fun ys m => ∃ A, ys = e A ∧ Q A m) (fun _ _ => v) (fun _ => WT) (fun _ => B))
    (hb : IsTwin body (k + 3)
      (fun ys m => ∃ A : α × ℕ, ys = e A.1 ++ [(v.length : ℤ), ((A.2 + v.length : ℕ) : ℤ), (A.2 : ℤ)] ∧
        Q A.1 m ∧ HeapAt m A.2 v)
      (fun _ _ => out) (fun _ => WB) (fun _ => B)) :
    IsTwin (matP k (shiftP T k 1) body) k (fun ys m => ∃ A, ys = e A ∧ Q A m) (fun _ _ => out)
      (fun _ => WT + 7 * v.length + WB + 10) (fun _ => B) :=
  monoV (matV hQ hT hb) le_rfl (max_le le_rfl le_rfl)

theorem hmono_mat (hQ : HMono Q) (v : List ℤ) :
    HMono (fun (A : α × ℕ) m => Q A.1 m ∧ HeapAt m A.2 v) :=
  fun A m m' t ht h => ⟨hQ A.1 m m' t ht h.1, heapAt_grow ht h.2⟩

end

theorem idArgs_lit (Z : ℕ) : ∀ a ∈ idArgs 38, a.Lit Z := fun a ha => by
  simp only [idArgs, List.mem_map] at ha
  obtain ⟨_, _, rfl⟩ := ha
  trivial

theorem pay_args_ws' : ∀ a ∈ pubAt ++ [Atom.var 73, .var 69, .var 72], a.WS 74 := by
  intro a ha
  rcases List.mem_append.1 ha with h | h
  · simp only [pubAt, List.mem_map, List.mem_range] at h
    obtain ⟨t, ht, rfl⟩ := h
    show 38 + t < 74
    omega
  · simp at h
    rcases h with rfl | rfl | rfl <;> simp [Atom.WS]

theorem pay_args_lit' (Z : ℕ) : ∀ a ∈ pubAt ++ [Atom.var 73, .var 69, .var 72], a.Lit Z := by
  intro a ha
  rcases List.mem_append.1 ha with h | h
  · simp only [pubAt, List.mem_map] at h
    obtain ⟨_, _, rfl⟩ := h
    trivial
  · simp at h
    rcases h with rfl | rfl | rfl <;> trivial

/-! ## The program in three stages -/

/-- The program after the front and `base`: the payload (to the heap), its gates, the tag pins
(to the heap), the eight-way read, the ports. -/
def restP (Tpay Tread Taff : LProg) : LProg :=
  matP 74 (shiftP (Tpay.call 29 74 (pubAt ++ [.var 73, .var 69, .var 72])) 74 1) <|
  .bind .mul (.var 59) (.lit 8) <| .bind .sub (.var 74) (.var 77) <|
  .seq (outHP.call 2 79 [.var 76, .var 78]) <|
  .bind .div (.var 78) (.lit 3) <| .bind .add (.var 73) (.var 79) <| .bind .add (.var 76) (.var 78) <|
  matP 82 (shiftP (outsP [.lit 2, .lit 3, .lit 4]) 82 1) <|
  .seq (Tread.call 5 85 [.var 80, .var 59, .var 81, .var 84, .lit 3]) (portsP Taff)

theorem bodyP_eq (Tf Tp Tc Taff Tpay Tread : LProg) : bodyP Tf Tp Tc Taff Tpay Tread =
    matP 64 (shiftP (Tp.call 38 64 (idArgs 38)) 64 1)
      (matP 67 (shiftP (Tc.call 38 67 (idArgs 38)) 67 1)
        (matP 70 (shiftP (permP Taff) 70 1)
          (.seq (Tf.call 38 73 (idArgs 38)) (.hget (.var 66) (restP Tpay Tread Taff))))) := rfl

section Stages
variable {α : Type} [Inhabited α] {e : α → List ℤ} {Q : α → Mem → Prop}

/-- **Stage P** (depth 85): the ports of the body. -/
theorem stageP (hQ : HMono Q) {Taff : LProg} {Caff : ℕ}
    (haff : ∀ a s m : ℕ, IsTwin Taff 3 (fun xs _ => xs = [(a : ℤ), (s : ℤ), (m : ℤ)])
      (fun _ _ => encL ((List.range m).map fun i => a + s * i)) (fun _ => Caff * (m + 1))
      (fun _ => (a + s * m).size + Caff))
    {win ch : List ℤ} {b0 act flag : ℤ} {K cl rb B N : ℕ} {a1 : α → ℕ}
    (hwin : win.length = K) (hch : ch.length = cl)
    (hel : ∀ A, (e A).length = 85) (h59 : ∀ A, (e A).getD 59 0 = K)
    (h64 : ∀ A, (e A).getD 64 0 = ((3 + K + cl : ℕ) : ℤ)) (h66 : ∀ A, (e A).getD 66 0 = a1 A)
    (h80 : ∀ A, (e A).getD 80 0 = rb)
    (hQ1 : ∀ A m, Q A m → HeapAt m (a1 A) ([b0, act, flag] ++ win ++ ch))
    (hB3 : ∀ Z, B ≤ Z → 3 ≤ Z) (hBN : ∀ Z, B ≤ Z → N < 2 ^ Z) (hN : rb + 21 * K + 2 ≤ N)
    (hBaff : ∀ Z, B ≤ Z → (rb + 18 * K + 2 + 3 * K).size + Caff ≤ Z) :
    IsTwin (portsP Taff) 85 (fun ys m => ∃ A, ys = e A ∧ Q A m)
      (fun _ _ => [act, flag, (K : ℤ)] ++ (win ++ ([(K : ℤ)] ++
        (encL ((List.range K).map fun t => rb + 18 * K + 2 + 3 * t) ++ ([(cl : ℤ)] ++ ch)))))
      (fun _ => Caff * (K + 1) + 7 * K + 7 * cl + 27) (fun _ => B) := by
  have hlen : ∀ A m, Q A m → a1 A + (3 + K + cl) ≤ m.heap.length := fun A m h => by
    have := (hQ1 A m h).1
    simp only [List.length_append, List.length_cons, List.length_nil, hwin, hch] at this
    omega
  unfold portsP
  apply monoV (hB := le_rfl)
  · -- level 85: a₁ + 1; 86: active; 87: a₁ + 2; 88: flag; 89: a₁ + 3; 90: a₁ + 3 + K
    apply bindV .add (.var 66) (.lit 1) (by simp [Atom.WS]) trivial
      (v := fun A => ((a1 A + 1 : ℕ) : ℤ)) (hv := fun A => by evs [h66]; omega)
      (hfit := fun Z A m hQA _ hM => by
        rw [Int.natAbs_natCast]; have := hlen A m hQA; have := hM.2.2.2; omega)
    apply hgetV (.var 85) (by simp [Atom.WS]) (v := fun _ => act) (hv := fun A m hQA => by
      have h := hQ1 A m hQA
      have := hlen A m hQA
      evs [hel]
      exact ⟨by omega, h.2 1 (by simp)⟩)
    apply bindV .add (.var 66) (.lit 2) (by simp [Atom.WS]) trivial
      (v := fun A => ((a1 A + 2 : ℕ) : ℤ)) (hv := fun A => by evs [hel, h66]; omega)
      (hfit := fun Z A m hQA _ hM => by
        rw [Int.natAbs_natCast]; have := hlen A m hQA; have := hM.2.2.2; omega)
    apply hgetV (.var 87) (by simp [Atom.WS]) (v := fun _ => flag) (hv := fun A m hQA => by
      have h := hQ1 A m hQA
      have := hlen A m hQA
      evs [hel]
      exact ⟨by omega, h.2 2 (by simp)⟩)
    apply bindV .add (.var 66) (.lit 3) (by simp [Atom.WS]) trivial
      (v := fun A => ((a1 A + 3 : ℕ) : ℤ)) (hv := fun A => by evs [hel, h66]; omega)
      (hfit := fun Z A m hQA _ hM => by
        rw [Int.natAbs_natCast]; have := hlen A m hQA; have := hM.2.2.2; omega)
    apply bindV .add (.var 89) (.var 59) (by simp [Atom.WS]) (by simp [Atom.WS])
      (v := fun A => ((a1 A + 3 + K : ℕ) : ℤ)) (hv := fun A => by evs [hel, h59]; omega)
      (hfit := fun Z A m hQA _ hM => by
        rw [Int.natAbs_natCast]; have := hlen A m hQA; have := hM.2.2.2; omega)
    -- 91: 3 + cl; 92: cl; 93: 18 K; 94: rb + 18 K; 95: rb + 18 K + 2
    apply bindV .sub (.var 64) (.var 59) (by simp [Atom.WS]) (by simp [Atom.WS])
      (v := fun _ => ((3 + cl : ℕ) : ℤ)) (hv := fun A => by evs [hel, h64, h59]; omega)
      (hfit := fun Z A m hQA _ hM => by
        rw [Int.natAbs_natCast]; have := hlen A m hQA; have := hM.2.2.2; omega)
    apply bindV .sub (.var 91) (.lit 3) (by simp [Atom.WS]) trivial
      (v := fun _ => ((cl : ℕ) : ℤ)) (hv := fun A => by evs [hel]; omega)
      (hfit := fun Z A m hQA _ hM => by
        rw [Int.natAbs_natCast]; have := hlen A m hQA; have := hM.2.2.2; omega)
    apply bindV .mul (.var 59) (.lit 18) (by simp [Atom.WS]) trivial
      (v := fun _ => ((18 * K : ℕ) : ℤ)) (hv := fun A => by evs [hel, h59]; omega)
      (hfit := fun Z A m _ hBZ _ => by rw [Int.natAbs_natCast]; have := hBN Z hBZ; omega)
    apply bindV .add (.var 80) (.var 93) (by simp [Atom.WS]) (by simp [Atom.WS])
      (v := fun _ => ((rb + 18 * K : ℕ) : ℤ)) (hv := fun A => by evs [hel, h80]; omega)
      (hfit := fun Z A m _ hBZ _ => by rw [Int.natAbs_natCast]; have := hBN Z hBZ; omega)
    apply bindV .add (.var 94) (.lit 2) (by simp [Atom.WS]) trivial
      (v := fun _ => ((rb + 18 * K + 2 : ℕ) : ℤ)) (hv := fun A => by evs [hel]; omega)
      (hfit := fun Z A m _ hBZ _ => by rw [Int.natAbs_natCast]; have := hBN Z hBZ; omega)
    -- depth 96: the outputs
    apply seqV hQ
    · exact outsV [.var 86, .var 88, .var 59] [act, flag, (K : ℤ)] (fun A => by evs [hel, h59])
        (by simp [Atom.WS]) (fun Z _ a ha => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl | rfl <;> trivial)
    apply seqV hQ
    · exact callVA (fun A => outH_twin win (a1 A + 3)) rfl
        (fun a ha => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl <;> simp [Atom.WS])
        (fun A m hQA => ⟨by evs [hel, h59, hwin], by
          have h := hQ1 A m hQA
          rw [List.append_assoc] at h
          exact TW5.heapAt_take (TW5.heapAt_drop (l₁ := [b0, act, flag]) h)⟩)
        _ le_rfl (fun Z _ => ⟨Nat.zero_le _, fun a ha => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl <;> trivial⟩)
    apply seqV hQ
    · exact outsV [.var 59] [(K : ℤ)] (fun A => by evs [hel, h59]) (by simp [Atom.WS])
        (fun Z _ a ha => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          subst ha; trivial)
    apply seqV hQ
    · exact callV (haff (rb + 18 * K + 2) 3 K) rfl
        (fun a ha => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl | rfl <;> simp [Atom.WS])
        (fun A m _ => by evs [hel, h59]) _ le_rfl
        (fun Z hZ => ⟨hBaff Z hZ, fun a ha => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl | rfl
          · trivial
          · exact lit_ok (k := 3) (by norm_num) (hB3 Z hZ)
          · trivial⟩)
    apply seqV hQ
    · exact outsV [.var 92] [(cl : ℤ)] (fun A => by evs [hel]) (by simp [Atom.WS])
        (fun Z _ a ha => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          subst ha; trivial)
    exact callVA (fun A => outH_twin ch (a1 A + 3 + K)) rfl
      (fun a ha => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl <;> simp [Atom.WS])
      (fun A m hQA => ⟨by evs [hel, hch], by
        have h := TW5.heapAt_drop (hQ1 A m hQA)
        have e3 : ([b0, act, flag] ++ win).length = 3 + K := by simp [hwin]; omega
        rw [e3, ← Nat.add_assoc] at h
        exact h⟩)
      _ le_rfl (fun Z _ => ⟨Nat.zero_le _, fun a ha => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl <;> trivial⟩)
  · simp only [List.length_cons, List.length_nil, hwin, hch]
    omega

/-- **Stage A** (depth 74): the payload to the heap, its gates to the output, the tag pins to the
heap, the eight-way read, then the ports (`stageP`). -/
theorem stageA (hQ : HMono Q) {Tpay Tread Taff : LProg} {Caff : ℕ}
    (haff : ∀ a s m : ℕ, IsTwin Taff 3 (fun xs _ => xs = [(a : ℤ), (s : ℤ), (m : ℤ)])
      (fun _ _ => encL ((List.range m).map fun i => a + s * i)) (fun _ => Caff * (m + 1))
      (fun _ => (a + s * m).size + Caff))
    {PA v2 v3 g4 q4 gR win ch : List ℤ} {b0 act flag : ℤ} {base K cl PG Wpay Bpay Wr Br B N : ℕ}
    {a1 a2 a3 : α → ℕ}
    (hwin : win.length = K) (hch : ch.length = cl) (hg4 : g4.length = 3 * PG) (hq4 : q4.length = 8 * K)
    (hel : ∀ A, (e A).length = 74)
    (hpa : ∀ A, argVals (e A) (pubAt ++ [.var 73, .var 69, .var 72]) =
      PA ++ [(base : ℤ), (a2 A : ℤ), (a3 A : ℤ)])
    (h59 : ∀ A, (e A).getD 59 0 = K) (h64 : ∀ A, (e A).getD 64 0 = ((3 + K + cl : ℕ) : ℤ))
    (h66 : ∀ A, (e A).getD 66 0 = a1 A) (h73 : ∀ A, (e A).getD 73 0 = base)
    (hQh : ∀ A m, Q A m → HeapAt m (a1 A) ([b0, act, flag] ++ win ++ ch) ∧ HeapAt m (a2 A) v2 ∧
      HeapAt m (a3 A) v3)
    (hpay : ∀ aC aπ : ℕ, IsTwin Tpay 29 (fun xs m => xs = PA ++ [(base : ℤ), (aC : ℤ), (aπ : ℤ)] ∧
        HeapAt m aC v2 ∧ HeapAt m aπ v3) (fun _ _ => g4 ++ q4) (fun _ => Wpay) (fun _ => Bpay))
    (hread : ∀ aR aZ : ℕ, IsTwin Tread 5 (fun xs m => xs = [((base + PG : ℕ) : ℤ), (K : ℤ), (aR : ℤ),
        (aZ : ℤ), 3] ∧ HeapAt m aR q4 ∧ HeapAt m aZ [2, 3, 4]) (fun _ _ => gR) (fun _ => Wr)
        (fun _ => Br))
    (hB3 : ∀ Z, B ≤ Z → 3 ≤ Z) (hBN : ∀ Z, B ≤ Z → N < 2 ^ Z) (hN : base + PG + 24 * K + 11 ≤ N)
    (hBpay : ∀ Z, B ≤ Z → Bpay ≤ Z) (hBr : ∀ Z, B ≤ Z → Br ≤ Z)
    (hBaff : ∀ Z, B ≤ Z → (base + PG + 18 * K + 2 + 3 * K).size + Caff ≤ Z) :
    IsTwin (restP Tpay Tread Taff) 74 (fun ys m => ∃ A, ys = e A ∧ Q A m)
      (fun _ _ => g4 ++ (gR ++ ([act, flag, (K : ℤ)] ++ (win ++ ([(K : ℤ)] ++
        (encL ((List.range K).map fun t => base + PG + 18 * K + 2 + 3 * t) ++ ([(cl : ℤ)] ++ ch)))))))
      (fun _ => Wpay + Wr + Caff * (K + 1) + 42 * PG + 63 * K + 7 * cl + 100) (fun _ => B) := by
  have Q4 := hmono_mat hQ (g4 ++ q4)
  have Q5 := hmono_mat Q4 [2, 3, 4]
  have hv4 : ∀ (a : ℕ) (m : Mem), HeapAt m a (g4 ++ q4) → a + (3 * PG + 8 * K) ≤ m.heap.length :=
    fun a m h => by have := h.1; simp only [List.length_append, hg4, hq4] at this; omega
  unfold restP
  apply monoV (hB := le_rfl)
  · apply matVB (v := g4 ++ q4) hQ
    · exact callVA (fun A => hpay (a2 A) (a3 A)) (by simp [pubAt]) pay_args_ws'
        (fun A m hQA => ⟨hpa A, (hQh A m hQA).2.1, (hQh A m hQA).2.2⟩) _ le_rfl
        (fun Z hZ => ⟨hBpay Z hZ, pay_args_lit' Z⟩)
    -- depth 77 (`A : α × ℕ`, `a₄ = A.2`): 77: 8 K; 78: 3 |payG|
    apply bindV .mul (.var 59) (.lit 8) (by simp [Atom.WS]) trivial
      (v := fun _ => ((8 * K : ℕ) : ℤ)) (hv := fun A => by evs [hel, h59]; omega)
      (hfit := fun Z A m _ hBZ _ => by rw [Int.natAbs_natCast]; have := hBN Z hBZ; omega)
    apply bindV .sub (.var 74) (.var 77) (by simp [Atom.WS]) (by simp [Atom.WS])
      (v := fun _ => ((3 * PG : ℕ) : ℤ)) (hv := fun A => by evs [hel, hg4, hq4]; omega)
      (hfit := fun Z A m hQA _ hM => by
        rw [Int.natAbs_natCast]; have := hv4 _ m hQA.2; have := hM.2.2.2; omega)
    apply seqV Q4
    · exact callVA (fun A : α × ℕ => outH_twin g4 A.2) rfl
        (fun a ha => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl <;> simp [Atom.WS])
        (fun A m hQA => ⟨by evs [hel, hg4], TW5.heapAt_take hQA.2⟩) _ le_rfl
        (fun Z _ => ⟨Nat.zero_le _, fun a ha => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl <;> trivial⟩)
    -- 79: |payG|; 80: rb = base + |payG|; 81: a₄ + 3 |payG|
    apply bindV .div (.var 78) (.lit 3) (by simp [Atom.WS]) trivial
      (v := fun _ => ((PG : ℕ) : ℤ)) (hv := fun A => by evs [hel]; omega)
      (hfit := fun Z A m hQA _ hM => by
        rw [Int.natAbs_natCast]; have := hv4 _ m hQA.2; have := hM.2.2.2; omega)
    apply bindV .add (.var 73) (.var 79) (by simp [Atom.WS]) (by simp [Atom.WS])
      (v := fun _ => ((base + PG : ℕ) : ℤ)) (hv := fun A => by evs [hel, h73]; omega)
      (hfit := fun Z A m _ hBZ _ => by rw [Int.natAbs_natCast]; have := hBN Z hBZ; omega)
    apply bindV .add (.var 76) (.var 78) (by simp [Atom.WS]) (by simp [Atom.WS])
      (v := fun A => ((A.2 + 3 * PG : ℕ) : ℤ)) (hv := fun A => by evs [hel]; omega)
      (hfit := fun Z A m hQA _ hM => by
        rw [Int.natAbs_natCast]; have := hv4 _ m hQA.2; have := hM.2.2.2; omega)
    -- the tag pins to the heap (depth 82 → 85, `a_Z = A.2`)
    apply matVB (v := [2, 3, 4]) Q4
    · exact outsV [.lit 2, .lit 3, .lit 4] [2, 3, 4] (fun A => rfl) (by simp [Atom.WS])
        (fun Z hZ a ha => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl | rfl
          · exact lit_ok (k := 2) (by norm_num) (hB3 Z hZ)
          · exact lit_ok (k := 3) (by norm_num) (hB3 Z hZ)
          · exact lit_ok (k := 4) (by norm_num) (hB3 Z hZ))
    apply seqV Q5
    · exact callVA (fun A : (α × ℕ) × ℕ => hread (A.1.2 + 3 * PG) A.2) rfl
        (fun a ha => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl | rfl | rfl | rfl <;> simp [Atom.WS])
        (fun A m hQA => ⟨by evs [hel, h59], by
          have h := TW5.heapAt_drop hQA.1.2
          rw [hg4] at h
          exact h, hQA.2⟩) _ le_rfl
        (fun Z hZ => ⟨hBr Z hZ, fun a ha => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl | rfl | rfl | rfl
          · trivial
          · trivial
          · trivial
          · trivial
          · exact lit_ok (k := 3) (by norm_num) (hB3 Z hZ)⟩)
    exact stageP Q5 haff (b0 := b0) (a1 := fun A => a1 A.1.1) hwin hch
      (fun A => by evs [hel]) (fun A => by evs [hel, h59]) (fun A => by evs [hel, h64])
      (fun A => by evs [hel, h66]) (fun A => by evs [hel])
      (fun A m hQA => (hQh A.1.1 m hQA.1.1).1) hB3 hBN (by omega) hBaff
  · simp only [List.length_append, List.length_cons, List.length_nil, hg4, hq4]
    omega

/-- **Stage B** (depth 64): the ports, the chosen array and the permutation table to the heap, the
front, `base = ports[0]`, then `stageA`. The parameters are `FA ++ PA`. -/
theorem stageB {Tf Tp Tc Taff Tpay Tread : LProg} {Caff : ℕ}
    (haff : ∀ a s m : ℕ, IsTwin Taff 3 (fun xs _ => xs = [(a : ℤ), (s : ℤ), (m : ℤ)])
      (fun _ _ => encL ((List.range m).map fun i => a + s * i)) (fun _ => Caff * (m + 1))
      (fun _ => (a + s * m).size + Caff))
    {FA PA gF v2 g4 q4 gR win ch : List ℤ} {FH : Mem → Prop} {act flag : ℤ}
    {base K cl PG di dr Wf Bf Wp Bp Wc Bc Wpay Bpay Wr Br B N W : ℕ}
    (hFA : FA.length = 38) (hPA : PA.length = 26)
    (h13 : PA.getD 13 0 = dr) (h15 : PA.getD 15 0 = di) (h21 : PA.getD 21 0 = K)
    (hFH : ∀ (m m' : Mem) (t : List ℤ), m'.heap = m.heap ++ t → FH m → FH m')
    (hf : IsTwin Tf 38 (fun xs mm => xs = FA ∧ FH mm) (fun _ _ => gF) (fun _ => Wf) (fun _ => Bf))
    (hp : IsTwin Tp 38 (fun xs mm => xs = FA ∧ FH mm) (fun _ _ => [(base : ℤ), act, flag] ++ win ++ ch)
      (fun _ => Wp) (fun _ => Bp))
    (hc : IsTwin Tc 38 (fun xs mm => xs = FA ∧ FH mm) (fun _ _ => v2) (fun _ => Wc) (fun _ => Bc))
    (hwin : win.length = K) (hch : ch.length = cl) (hg4 : g4.length = 3 * PG) (hq4 : q4.length = 8 * K)
    (hpay : ∀ aC aπ : ℕ, IsTwin Tpay 29 (fun xs m => xs = PA ++ [(base : ℤ), (aC : ℤ), (aπ : ℤ)] ∧
        HeapAt m aC v2 ∧ HeapAt m aπ (encL ((List.range di).map fun t => dr + 1 * t) ++
          encL ((List.range dr).map fun t => 0 + 1 * t)))
      (fun _ _ => g4 ++ q4) (fun _ => Wpay) (fun _ => Bpay))
    (hread : ∀ aR aZ : ℕ, IsTwin Tread 5 (fun xs m => xs = [((base + PG : ℕ) : ℤ), (K : ℤ), (aR : ℤ),
        (aZ : ℤ), 3] ∧ HeapAt m aR q4 ∧ HeapAt m aZ [2, 3, 4]) (fun _ _ => gR) (fun _ => Wr)
        (fun _ => Br))
    (hB3 : ∀ Z, B ≤ Z → 3 ≤ Z) (hBN : ∀ Z, B ≤ Z → N < 2 ^ Z) (hN : base + PG + 24 * K + 11 ≤ N)
    (hBf : ∀ Z, B ≤ Z → Bf ≤ Z) (hBp : ∀ Z, B ≤ Z → Bp ≤ Z) (hBc : ∀ Z, B ≤ Z → Bc ≤ Z)
    (hBa1 : ∀ Z, B ≤ Z → (dr + 1 * di).size + Caff ≤ Z) (hBa2 : ∀ Z, B ≤ Z → (0 + 1 * dr).size + Caff ≤ Z)
    (hBpay : ∀ Z, B ≤ Z → Bpay ≤ Z) (hBr : ∀ Z, B ≤ Z → Br ≤ Z)
    (hBaff : ∀ Z, B ≤ Z → (base + PG + 18 * K + 2 + 3 * K).size + Caff ≤ Z)
    (hW : Wp + Wc + Wf + 7 * (3 + K + cl + v2.length + (di + dr)) + Caff * (di + 1) +
      Caff * (dr + 1) + Wpay + Wr + Caff * (K + 1) + 42 * PG + 63 * K + 7 * cl + 140 ≤ W) :
    IsTwin (bodyP Tf Tp Tc Taff Tpay Tread) 64 (fun ys m => ∃ _ : Unit, ys = FA ++ PA ∧ FH m)
      (fun _ _ => gF ++ (g4 ++ (gR ++ ([act, flag, (K : ℤ)] ++ (win ++ ([(K : ℤ)] ++
        (encL ((List.range K).map fun t => base + PG + 18 * K + 2 + 3 * t) ++ ([(cl : ℤ)] ++ ch))))))))
      (fun _ => W) (fun _ => B) := by
  have Q0 : HMono (fun (_ : Unit) m => FH m) := fun _ m m' t ht h => hFH m m' t ht h
  have Q1 := hmono_mat Q0 ([(base : ℤ), act, flag] ++ win ++ ch)
  have Q2 := hmono_mat Q1 v2
  have Q3 := hmono_mat Q2 (encL ((List.range di).map fun t => dr + 1 * t) ++
    encL ((List.range dr).map fun t => 0 + 1 * t))
  rw [bodyP_eq]
  apply monoV (hB := le_rfl)
  · apply matVB (v := [(base : ℤ), act, flag] ++ win ++ ch) Q0
    · exact callV hp (idArgs_length 38) (fun a ha => idArgs_ws (k := 38) (e := 26) a ha)
        (fun _ m hQA => ⟨argVals_idArgs hFA, hQA⟩) _ le_rfl (fun Z hZ => ⟨hBp Z hZ, idArgs_lit Z⟩)
    apply matVB (v := v2) Q1
    · exact callV hc (idArgs_length 38) (fun a ha => idArgs_ws (k := 38) (e := 29) a ha)
        (fun _ m hQA => ⟨by simp only [List.append_assoc]; exact argVals_idArgs hFA, hQA.1⟩) _ le_rfl
        (fun Z hZ => ⟨hBc Z hZ, idArgs_lit Z⟩)
    apply matVB (v := encL ((List.range di).map fun t => dr + 1 * t) ++
      encL ((List.range dr).map fun t => 0 + 1 * t)) Q2
    · exact seqV Q2
        (callV (haff dr 1 di) rfl
          (fun a ha => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
            rcases ha with rfl | rfl | rfl <;> simp [Atom.WS])
          (fun _ _ _ => by evs [hFA, hPA, h13, h15]) _ le_rfl
          (fun Z hZ => ⟨hBa1 Z hZ, fun a ha => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
            rcases ha with rfl | rfl | rfl
            · trivial
            · exact lit_ok (k := 1) (by norm_num) (hB3 Z hZ)
            · trivial⟩))
        (callV (haff 0 1 dr) rfl
          (fun a ha => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
            rcases ha with rfl | rfl | rfl <;> simp [Atom.WS])
          (fun _ _ _ => by evs [hFA, hPA, h13]) _ le_rfl
          (fun Z hZ => ⟨hBa2 Z hZ, fun a ha => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
            rcases ha with rfl | rfl | rfl
            · exact lit_ok (k := 0) (by norm_num) (hB3 Z hZ)
            · exact lit_ok (k := 1) (by norm_num) (hB3 Z hZ)
            · trivial⟩))
    apply seqV Q3
    · exact callV hf (idArgs_length 38) (fun a ha => idArgs_ws (k := 38) (e := 35) a ha)
        (fun _ m hQA => ⟨by simp only [List.append_assoc]; exact argVals_idArgs hFA, hQA.1.1.1⟩) _
        le_rfl (fun Z hZ => ⟨hBf Z hZ, idArgs_lit Z⟩)
    apply hgetV (.var 66) (by simp [Atom.WS]) (v := fun _ => (base : ℤ)) (hv := fun A m hQA => by
      have h := hQA.1.1.2
      have hl := h.1
      simp only [List.length_append, List.length_cons, List.length_nil] at hl
      evs [hFA, hPA]
      exact ⟨by omega, h.2 0 (by simp)⟩)
    exact stageA Q3 haff (b0 := (base : ℤ)) (a1 := fun A => A.1.1.2) (a2 := fun A => A.1.2)
      (a3 := fun A => A.2) hwin hch hg4 hq4
      (fun A => by evs [hFA, hPA])
      (fun A => by evs [hFA, hPA, pubAt_ev hFA hPA])
      (fun A => by evs [hFA, hPA, h21])
      (fun A => by evs [hFA, hPA, hwin, hch]; omega)
      (fun A => by evs [hFA, hPA])
      (fun A => by evs [hFA, hPA])
      (fun A m hQA => ⟨hQA.1.1.2, hQA.1.2, hQA.2⟩)
      hpay hread hB3 hBN hN hBpay hBr hBaff
  · simp only [List.length_append, List.length_cons, List.length_nil, encL, List.length_map,
      List.length_range, hwin, hch]
    omega

end Stages

end BodyTwin

end RandomSubcubic

end LinearQuerySynthesis


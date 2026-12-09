import LinearQuerySynthesis.Consistency.TerminalRows.W3i.TwinIfaceDefs
set_option autoImplicit false

/-! Proofs of three statements of `TwinIface.lean`, under the same names. -/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

open Exec Gen

/-! ### Counting an output -/

/-- **Count an output** (`count p body`). -/
theorem IsTwin.count {p body : LProg} {k : ℕ} {pre preP preB : List ℤ → Mem → Prop}
    {outP outB : List ℤ → Mem → List ℤ} {WP BP WB BB : List ℤ → ℕ}
    (hp : IsTwin p (k + 1) preP outP WP BP) (hb : IsTwin body (k + 1) preB outB WB BB)
    (hpreP : ∀ xs m, xs.length = k → pre xs m → preP (xs ++ [(m.buf.length : ℤ)]) m)
    (hpreB : ∀ xs m, xs.length = k → pre xs m →
      preB (xs ++ [((outP (xs ++ [(m.buf.length : ℤ)]) m).length : ℤ)])
        ⟨m.buf, (p.run (xs ++ [(m.buf.length : ℤ)]) m).heap⟩)
    (W B : List ℤ → ℕ)
    (hW : ∀ xs m, xs.length = k → pre xs m →
      4 + WP (xs ++ [(m.buf.length : ℤ)]) + WB (xs ++ [((outP (xs ++ [(m.buf.length : ℤ)]) m).length : ℤ)]) ≤ W xs)
    (hB : ∀ xs m, xs.length = k → pre xs m → BP (xs ++ [(m.buf.length : ℤ)]) ≤ B xs ∧
      BB (xs ++ [((outP (xs ++ [(m.buf.length : ℤ)]) m).length : ℤ)]) ≤ B xs) :
    IsTwin (.count p body) k pre
      (fun xs m => outB (xs ++ [((outP (xs ++ [(m.buf.length : ℤ)]) m).length : ℤ)])
        ⟨m.buf, (p.run (xs ++ [(m.buf.length : ℤ)]) m).heap⟩) W B := by
  have key : ∀ xs m, xs.length = k → pre xs m →
      (p.run (xs ++ [(m.buf.length : ℤ)]) m).buf.length - m.buf.length =
        (outP (xs ++ [(m.buf.length : ℤ)]) m).length := by
    intro xs m hl hpr
    rw [hp.run _ m (by simp [hl]) (hpreP xs m hl hpr)]
    simp
  refine ⟨⟨hp.ws, hb.ws⟩, ?_, ?_, ?_⟩
  · intro xs m hl hpr
    simp only [LProg.run]
    rw [key xs m hl hpr]
    exact hb.run _ _ (by simp [hl]) (hpreB xs m hl hpr)
  · intro xs m hl hpr
    simp only [LProg.work]
    rw [key xs m hl hpr]
    have := hp.work _ m (by simp [hl]) (hpreP xs m hl hpr)
    have := hb.work _ _ (by simp [hl]) (hpreB xs m hl hpr)
    have := hW xs m hl hpr
    omega
  · intro Z xs m hl hpr hBZ hE hM h1 h2
    obtain ⟨b1, b2⟩ := hB xs m hl hpr
    have hw := hW xs m hl hpr
    have hP := hpreP xs m hl hpr
    have wP := hp.work _ m (by simp [hl]) hP
    obtain ⟨F1, M1⟩ := hp.fits Z _ m (by simp [hl]) hP (b1.trans hBZ)
      (envB_snoc hE (by simpa using hM.2.2.1)) hM (by omega) (by omega)
    have l1 := run_len_work p (xs ++ [(m.buf.length : ℤ)]) m
    rw [hp.run _ m (by simp [hl]) hP, List.length_append] at l1
    have l2 := run_hlen_work p (xs ++ [(m.buf.length : ℤ)]) m
    have MB : MemB Z ⟨m.buf, (p.run (xs ++ [(m.buf.length : ℤ)]) m).heap⟩ :=
      ⟨hM.1, M1.2.1, hM.2.2.1, M1.2.2.2⟩
    obtain ⟨F2, M2⟩ := hb.fits Z _ _ (by simp [hl]) (hpreB xs m hl hpr) (b2.trans hBZ)
      (envB_snoc hE (by simp; omega)) MB (by simp only []; omega) (by simp only []; omega)
    refine ⟨⟨F1, ?_⟩, ?_⟩
    · rw [key xs m hl hpr]; exact F2
    · show MemB Z (LProg.run (.count p body) xs m)
      simp only [LProg.run]
      rw [key xs m hl hpr]
      exact M2

/-! ### Copy to heap: work and fits -/

section Mat

variable {d : ℕ} {T body : LProg} {env : List ℤ} {m : Mem} {v : List ℤ}

/-- The program `matP` counts: `T`, then the copy. -/
def matInner (d : ℕ) (T : LProg) : LProg :=
  .seq T (.blen (.bind .sub (.var (d + 1)) (.var d) (.loop (.var (d + 2)) (copyBody d))))

theorem matP_eq (d : ℕ) (T body : LProg) :
    matP d T body = .count (matInner d T) (.hlen (.bind .sub (.var (d + 1)) (.var d) body)) := rfl

theorem matInner_work (hd : env.length = d) (hv : (matM T env m).buf = m.buf ++ v) :
    (matInner d T).work (env ++ [(m.buf.length : ℤ)]) m =
      T.work (env ++ [(m.buf.length : ℤ)]) m + 4 + 7 * v.length := by
  set L₀ := m.buf.length
  set m₁ := matM T env m
  set env1 := env ++ [(L₀ : ℤ)]
  show T.work env1 m + (LProg.blen _).work env1 m₁ = _
  have hb1 : m₁.buf.length = L₀ + v.length := by rw [hv, List.length_append]
  simp only [LProg.work]
  have e1 : (env1 ++ [(m₁.buf.length : ℤ)]).getD (d + 1) 0 = ((L₀ + v.length : ℕ) : ℤ) := by
    rw [getD_snoc_len (by simp [env1, hd]), hb1]
  have e0 : (env1 ++ [(m₁.buf.length : ℤ)]).getD d 0 = (L₀ : ℤ) := by
    rw [getD_snoc_lt (by simp [env1, hd]), getD_snoc_len (by simp [hd])]
  simp only [Atom.ev, e1, e0, Op.app]
  have ev : ((L₀ + v.length : ℕ) : ℤ) - (L₀ : ℤ) = (v.length : ℤ) := by push_cast; ring
  rw [ev]
  have e2 : (env1 ++ [(m₁.buf.length : ℤ)] ++ [(v.length : ℤ)]).getD (d + 2) 0 = (v.length : ℤ) :=
    getD_snoc_len (by simp [env1, hd])
  rw [e2, Int.toNat_natCast]
  have hl3 : (env1 ++ [(m₁.buf.length : ℤ)] ++ [(v.length : ℤ)]).length = d + 3 := by simp [env1, hd]
  have hL3 : (env1 ++ [(m₁.buf.length : ℤ)] ++ [(v.length : ℤ)]).getD d 0 = (L₀ : ℤ) := by
    rw [getD_snoc_lt (by simp [env1, hd]), e0]
  have hb : ∀ j < v.length, (m.buf ++ v).getD (L₀ + j) 0 = v.getD j 0 := by
    intro j hj
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_right, L₀]
  rw [copy_work hl3 hL3 hb v.length 0 m₁ hv (by omega)]
  omega

theorem matInner_fits {Z : ℕ} (hd : env.length = d) (hv : (matM T env m).buf = m.buf ++ v)
    (hT : T.Fits Z (env ++ [(m.buf.length : ℤ)]) m) (hZ : (matM T env m).buf.length < 2 ^ Z)
    (hH : (matM T env m).heap.length + v.length < 2 ^ Z) :
    (matInner d T).Fits Z (env ++ [(m.buf.length : ℤ)]) m := by
  refine ⟨hT, ?_⟩
  set L₀ := m.buf.length
  set m₁ := matM T env m
  set env1 := env ++ [(L₀ : ℤ)]
  show (LProg.blen _).Fits Z env1 m₁
  have hb1 : m₁.buf.length = L₀ + v.length := by rw [hv, List.length_append]
  simp only [LProg.Fits]
  have e1 : (env1 ++ [(m₁.buf.length : ℤ)]).getD (d + 1) 0 = ((L₀ + v.length : ℕ) : ℤ) := by
    rw [getD_snoc_len (by simp [env1, hd]), hb1]
  have e0 : (env1 ++ [(m₁.buf.length : ℤ)]).getD d 0 = (L₀ : ℤ) := by
    rw [getD_snoc_lt (by simp [env1, hd]), getD_snoc_len (by simp [hd])]
  simp only [Atom.ev, e1, e0, Op.app]
  have ev : ((L₀ + v.length : ℕ) : ℤ) - (L₀ : ℤ) = (v.length : ℤ) := by push_cast; ring
  rw [ev]
  refine ⟨by simp only [Int.natAbs_natCast]; omega, ?_⟩
  have e2 : (env1 ++ [(m₁.buf.length : ℤ)] ++ [(v.length : ℤ)]).getD (d + 2) 0 = (v.length : ℤ) :=
    getD_snoc_len (by simp [env1, hd])
  rw [e2, Int.toNat_natCast]
  have hl3 : (env1 ++ [(m₁.buf.length : ℤ)] ++ [(v.length : ℤ)]).length = d + 3 := by simp [env1, hd]
  have hL3 : (env1 ++ [(m₁.buf.length : ℤ)] ++ [(v.length : ℤ)]).getD d 0 = (L₀ : ℤ) := by
    rw [getD_snoc_lt (by simp [env1, hd]), e0]
  have hb : ∀ j < v.length, (m.buf ++ v).getD (L₀ + j) 0 = v.getD j 0 := by
    intro j hj
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_right, L₀]
  exact copy_fits hl3 hL3 hb (by simp [L₀]) (by rw [← hv]; exact hZ) v.length 0 m₁ hv (by omega) hH

/-- The continuation of `matP` after the count. -/
theorem matCont_env (hd : env.length = d) (h₁ L : ℕ) :
    Op.sub.app ((Atom.var (d + 1)).ev (env ++ [(L : ℤ)] ++ [((h₁ + L : ℕ) : ℤ)]))
      ((Atom.var d).ev (env ++ [(L : ℤ)] ++ [((h₁ + L : ℕ) : ℤ)])) = (h₁ : ℤ) := by
  rw [ev_var_eq, ev_var_eq, getD_snoc_len (by simp [hd]), getD_snoc_lt (by simp [hd]),
    getD_snoc_len (by simp [hd])]
  show ((h₁ + L : ℕ) : ℤ) - (L : ℤ) = h₁
  push_cast; ring

theorem matEnv_eq (hd : env.length = d) (m₁ : Mem) (v : List ℤ) :
    env ++ [(v.length : ℤ)] ++ [((m₁.heap.length + v.length : ℕ) : ℤ)] ++
        [Op.sub.app ((Atom.var (d + 1)).ev (env ++ [(v.length : ℤ)] ++ [((m₁.heap.length + v.length : ℕ) : ℤ)]))
          ((Atom.var d).ev (env ++ [(v.length : ℤ)] ++ [((m₁.heap.length + v.length : ℕ) : ℤ)]))] =
      env ++ matEnv m₁ v := by
  rw [matCont_env hd]
  simp [matEnv]

theorem work_matP (hd : env.length = d) (hv : (matM T env m).buf = m.buf ++ v) :
    (matP d T body).work env m = T.work (env ++ [(m.buf.length : ℤ)]) m + 7 * v.length + 10 +
      body.work (env ++ matEnv (matM T env m) v) (matMem m (matM T env m) v) := by
  have hp : (matInner d T).run (env ++ [(m.buf.length : ℤ)]) m = ⟨m.buf ++ v, (matM T env m).heap ++ v⟩ :=
    matP_inner hd hv
  rw [matP_eq]
  simp only [LProg.work]
  rw [matInner_work hd hv, hp]
  simp only [List.length_append, Nat.add_sub_cancel_left]
  rw [matEnv_eq hd]
  simp only [matMem]
  omega

theorem fits_matP {Z : ℕ} (hd : env.length = d) (hv : (matM T env m).buf = m.buf ++ v)
    (hT : T.Fits Z (env ++ [(m.buf.length : ℤ)]) m) (hZ : (matM T env m).buf.length < 2 ^ Z)
    (hH : (matM T env m).heap.length + v.length < 2 ^ Z)
    (hb : body.Fits Z (env ++ matEnv (matM T env m) v) (matMem m (matM T env m) v)) :
    (matP d T body).Fits Z env m := by
  have hp : (matInner d T).run (env ++ [(m.buf.length : ℤ)]) m = ⟨m.buf ++ v, (matM T env m).heap ++ v⟩ :=
    matP_inner hd hv
  rw [matP_eq]
  refine ⟨matInner_fits hd hv hT hZ hH, ?_⟩
  rw [hp]
  simp only [List.length_append, Nat.add_sub_cancel_left, LProg.Fits]
  have e := matEnv_eq hd (matM T env m) v
  rw [matCont_env hd] at e ⊢
  refine ⟨by simp only [Int.natAbs_natCast]; omega, ?_⟩
  rw [e]
  exact hb

theorem run_matP' (hd : env.length = d) (hv : (matM T env m).buf = m.buf ++ v) :
    (matP d T body).run env m = body.run (env ++ matEnv (matM T env m) v) (matMem m (matM T env m) v) := by
  rw [run_matP hd hv]
  rfl

/-- **Copy to heap, then continue** (`matP`). -/
theorem IsTwin.mat {T body : LProg} {k : ℕ} {pre preB : List ℤ → Mem → Prop}
    {outT outB : List ℤ → Mem → List ℤ} {WT BT WB BB : List ℤ → ℕ}
    (hT : IsTwin T k pre outT WT BT) (hb : IsTwin body (k + 3) preB outB WB BB)
    (hpre : ∀ xs m, xs.length = k → pre xs m →
      preB (xs ++ matEnv (T.run xs m) (outT xs m)) (matMem m (T.run xs m) (outT xs m)))
    (W B : List ℤ → ℕ)
    (hW : ∀ xs m, xs.length = k → pre xs m →
      WT xs + 7 * (outT xs m).length + WB (xs ++ matEnv (T.run xs m) (outT xs m)) + 10 ≤ W xs)
    (hB : ∀ xs m, xs.length = k → pre xs m →
      BT xs ≤ B xs ∧ BB (xs ++ matEnv (T.run xs m) (outT xs m)) ≤ B xs) :
    IsTwin (matP k (shiftP T k 1) body) k pre
      (fun xs m => outB (xs ++ matEnv (T.run xs m) (outT xs m)) (matMem m (T.run xs m) (outT xs m))) W B := by
  have hM1 : ∀ xs m, xs.length = k → matM (shiftP T k 1) xs m = T.run xs m :=
    fun xs m hl => run_shiftP T hl (by simp) m
  have hv : ∀ xs m, xs.length = k → pre xs m →
      (matM (shiftP T k 1) xs m).buf = m.buf ++ outT xs m := by
    intro xs m hl hp; rw [hM1 xs m hl]; exact hT.run xs m hl hp
  have hlen : ∀ xs m, xs.length = k → pre xs m → (outT xs m).length ≤ WT xs := by
    intro xs m hl hp
    have h1 := run_len_work T xs m
    have h2 := hT.work xs m hl hp
    rw [hT.run xs m hl hp, List.length_append] at h1
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨⟨ws_shiftP hT.ws, ?_⟩, ?_⟩
    · simp only [LProg.WS, Atom.WS, copyBody]; omega
    · exact ⟨show k + 1 < k + 2 by omega, show k < k + 2 by omega, hb.ws⟩
  · intro xs m hl hp
    rw [run_matP' hl (hv xs m hl hp), hM1 xs m hl]
    exact hb.run _ _ (by simp [hl, matEnv]) (hpre xs m hl hp)
  · intro xs m hl hp
    rw [work_matP hl (hv xs m hl hp), hM1 xs m hl, work_shiftP T hl (by simp) m]
    have := hT.work xs m hl hp
    have := hb.work _ _ (by simp [hl, matEnv]) (hpre xs m hl hp)
    have := hW xs m hl hp
    have := hlen xs m hl hp
    omega
  · intro Z xs m hl hp hBZ hE hM h1 h2
    obtain ⟨b1, b2⟩ := hB xs m hl hp
    have hw := hW xs m hl hp
    have hv' := hlen xs m hl hp
    have wT := hT.work xs m hl hp
    obtain ⟨F1, M1⟩ := hT.fits Z xs m hl hp (b1.trans hBZ) hE hM (by omega) (by omega)
    have l2 := run_hlen_work T xs m
    have hbuf := hT.run xs m hl hp
    have MB : MemB Z (matMem m (T.run xs m) (outT xs m)) := by
      refine ⟨hM.1, ?_, hM.2.2.1, ?_⟩
      · intro x hx
        rcases List.mem_append.1 hx with hx | hx
        · exact M1.2.1 x hx
        · exact M1.1 x (by rw [hbuf]; exact List.mem_append_right _ hx)
      · show ((T.run xs m).heap ++ outT xs m).length < 2 ^ Z
        rw [List.length_append]; omega
    have EB : EnvB Z (xs ++ matEnv (T.run xs m) (outT xs m)) := by
      intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · exact hE x hx
      · simp only [matEnv, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> simp only [Int.natAbs_natCast] <;> omega
    have wB := hb.work _ _ (by simp [hl, matEnv]) (hpre xs m hl hp)
    obtain ⟨F2, M2⟩ := hb.fits Z _ _ (by simp [hl, matEnv]) (hpre xs m hl hp) (b2.trans hBZ) EB MB
      (by show m.buf.length + _ < _; omega)
      (by show ((T.run xs m).heap ++ outT xs m).length + _ < _; rw [List.length_append]; omega)
    refine ⟨?_, ?_⟩
    · refine fits_matP hl (hv xs m hl hp) ?_ ?_ ?_ ?_
      · rw [fits_shiftP T hl (by simp)]; exact F1
      · rw [hM1 xs m hl]; exact M1.2.2.1
      · rw [hM1 xs m hl]; omega
      · rw [hM1 xs m hl]; exact F2
    · rw [run_matP' hl (hv xs m hl hp), hM1 xs m hl]; exact M2

end Mat

/-! ### A heap slice to the output -/

theorem flatMap_range_getD_take (l : List ℤ) :
    ∀ n, n ≤ l.length → (List.range n).flatMap (fun i : ℕ => [l.getD i 0]) = l.take n
  | 0, _ => by simp
  | n + 1, h => by
    rw [List.range_succ, List.flatMap_append, flatMap_range_getD_take l n (by omega), List.take_add_one,
      List.getElem?_eq_getElem (by omega)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show n < l.length by omega)]

theorem flatMap_range_getD (l : List ℤ) : (List.range l.length).flatMap (fun i : ℕ => [l.getD i 0]) = l := by
  rw [flatMap_range_getD_take l l.length (le_refl _), List.take_length]

/-- **A heap slice to the output.** -/
theorem outH_twin (l : List ℤ) (a : ℕ) :
    IsTwin outHP 2 (fun xs m => xs = [(a : ℤ), (l.length : ℤ)] ∧ HeapAt m a l) (fun _ _ => l)
      (fun _ => 7 * l.length + 2) (fun _ => 0) := by
  -- the body at `[a, len, i]`
  have hbody : IsTwin (.bind .add (.var 0) (.var 2) (.hget (.var 3) (.out (.var 4)))) 3
      (fun ys m => ∃ i : ℕ, ys = [(a : ℤ), (l.length : ℤ), (i : ℤ)] ∧ i < l.length ∧ HeapAt m a l)
      (fun ys _ => [l.getD (ys.getD 2 0).toNat 0]) (fun _ => 5) (fun _ => 0) := by
    refine ⟨⟨show 0 < 3 by omega, show 2 < 3 by omega, show 3 < 4 by omega, show 4 < 5 by omega⟩, ?_, ?_, ?_⟩
    · rintro ys m - ⟨i, rfl, hi, hH⟩
      have e : m.heap.getD (a + i) 0 = l.getD i 0 := hH.2 i hi
      have e' : ((a : ℤ) + (i : ℤ)).toNat = a + i := by omega
      have e2 : m.heap[a + i]?.getD 0 = l[i]?.getD 0 := by simpa [List.getD_eq_getElem?_getD] using e
      simp only [LProg.run, Atom.ev, Op.app, List.cons_append, List.nil_append, List.getD_eq_getElem?_getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, e', Int.toNat_natCast]
      rw [e2]
    · rintro ys m - ⟨i, rfl, hi, hH⟩
      simp [LProg.work]
    · rintro Z ys m - ⟨i, rfl, hi, hH⟩ - hE hM h1 h2
      have hh := hH.1
      have hZ := hM.2.2.2
      have F : (LProg.bind .add (.var 0) (.var 2) (.hget (.var 3) (.out (.var 4)))).Fits Z
          [(a : ℤ), (l.length : ℤ), (i : ℤ)] m := by
        simp only [LProg.Fits, Atom.ev, Op.app]
        simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some]
        refine ⟨by omega, by simp; omega, by omega⟩
      exact ⟨F, memB_run _ _ m ⟨trivial, trivial, trivial, trivial⟩ hE hM F⟩
  have hL := IsTwin.loop (pre := fun xs m => xs = [(a : ℤ), (l.length : ℤ)] ∧ HeapAt m a l) hbody
    (.var 1) (show 1 < 2 by omega) (fun _ => l.length) (fun _ => 5)
    (fun xs m _ hp => by rw [hp.1]; simp [Atom.ev])
    (fun xs m i _ hp hi => ⟨i, by rw [hp.1]; rfl, hi, hp.2⟩)
    (fun xs m i _ hp hi => ⟨hp.1, by
      have e : (LProg.bind .add (.var 0) (.var 2) (.hget (.var 3) (.out (.var 4)))).run (xs ++ [(i : ℤ)]) m =
          ⟨m.buf ++ _, m.heap⟩ := rfl
      rw [e]; exact hp.2⟩)
    (fun _ _ _ _ _ _ => le_refl _) (fun _ => 0) (fun _ _ _ _ _ _ => le_refl _)
  refine hL.mono (fun _ _ _ h => h) (fun xs m _ hp => ?_) (fun _ => by omega) (fun _ => le_refl _)
  rw [hp.1]
  simp only [List.cons_append, List.nil_append, List.getD_eq_getElem?_getD, List.getElem?_cons_succ,
    List.getElem?_cons_zero, Option.getD_some, Int.toNat_natCast]
  exact flatMap_range_getD l

end LP

end IBC

end LinearQuerySynthesis

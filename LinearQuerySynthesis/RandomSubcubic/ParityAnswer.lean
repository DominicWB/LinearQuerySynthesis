import LinearQuerySynthesis.RandomSubcubic.RawFields

/-! Final parity applied to an emitted payload, including all invalid
addresses. The validity bit is used last; nothing is assumed about other
outputs for an idle or out-of-range address. -/
namespace LinearQuerySynthesis.RandomSubcubic.ParityAnswer
open SLC OracleRecords
abbrev Mem := ℕ → ZMod 2

/-- A tail-recursive linear parity scan, with firm output/circuit bounds. -/
theorem sel_layout {k acc : ℕ} (wp mp : List ℕ) (hl : wp.length=mp.length)
    (hw : Below k wp) (hm : Below k mp) (ha : acc<k) :
    WF k (selBit k acc wp mp) ∧ selOut k acc wp mp < k+(selBit k acc wp mp).length := by
  induction wp generalizing k acc mp with
  | nil =>
    cases mp with
    | nil => exact ⟨by intro j h; simp [selBit] at h,ha⟩
    | cons a as => simp at hl
  | cons b bs ih =>
    cases mp with
    | nil => simp at hl
    | cons m ms =>
      have hl' : bs.length=ms.length := by simpa using hl
      have hb := hw b List.mem_cons_self
      have hx := hm m List.mem_cons_self
      have rt := ih (k:=k+2) (acc:=k+1) ms hl'
        (fun j h => (hw j (List.mem_cons_of_mem _ h)).trans_le (by omega))
        (fun j h => (hm j (List.mem_cons_of_mem _ h)).trans_le (by omega)) (by omega)
      have prefix_ok : WF k [Gt.and b m,Gt.xor acc k] := by
        intro j hj
        have : j<2 := hj
        interval_cases j
        · exact ⟨hb,hx⟩
        · exact ⟨by omega,by omega⟩
      refine ⟨WF_append prefix_ok rt.1,?_⟩
      change selOut (k+2) (k+1) bs ms < _
      rw [selBit_length _ _ _ _ hl]
      have h := rt.2
      rw [selBit_length _ _ _ _ hl'] at h
      simp only [List.length_cons]
      omega

def scan (base : ℕ) {K : ℕ} (word mask : Fin K → ℕ) :=
  selBit (base+1) base (List.ofFn word) (List.ofFn mask)
def finish (base flag : ℕ) {K : ℕ} (word mask : Fin K → ℕ) : List Gt :=
  Gt.const 0 :: (scan base word mask ++
    [Gt.and flag (selOut (base+1) base (List.ofFn word) (List.ofFn mask))])

theorem count (base flag : ℕ) {K : ℕ} (word mask : Fin K → ℕ) :
    (finish base flag word mask).length=2*K+2 := by
  have h := selBit_length (base+1) base (List.ofFn word) (List.ofFn mask) (by simp)
  simp only [List.length_ofFn] at h
  change (_ ++ [_]).length + 1 = _
  simp only [List.length_append,List.length_cons,List.length_nil,scan,h]

private theorem zip_fn {K : ℕ} (x y : Fin K → ℕ) :
    (List.ofFn x).zip (List.ofFn y) = List.ofFn (fun i => (x i,y i)) := by
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp

theorem spec (base flag : ℕ) {K : ℕ} (word mask : Fin K → ℕ) (w : Mem)
    (hf : flag<base) (hw : ∀ j, word j<base) (hm : ∀ j, mask j<base) :
    WF base (finish base flag word mask) ∧
    run w base (finish base flag word mask) (base+1+2*K) =
      w flag * dot (fun j => w (word j)) (fun j => w (mask j)) := by
  let xs := List.ofFn word
  let ys := List.ofFn mask
  have hx : Below (base+1) xs := by intro b h; obtain ⟨j,rfl⟩ := List.mem_ofFn.mp h; exact (hw j).trans_le (by omega)
  have hy : Below (base+1) ys := by intro b h; obtain ⟨j,rfl⟩ := List.mem_ofFn.mp h; exact (hm j).trans_le (by omega)
  have hl : xs.length=ys.length := by simp [xs,ys]
  have sl := sel_layout xs ys hl hx hy (by omega : base<base+1)
  let c := scan base word mask
  let o := selOut (base+1) base xs ys
  have cl : c.length=2*K := by simpa only [c,scan,xs,ys,List.length_ofFn] using selBit_length (base+1) base xs ys hl
  let init := Function.update w base 0
  have one : WF base [Gt.const 0] := by
    intro j hj
    obtain rfl : j=0 := by simpa using hj
    exact True.intro
  have body : WF (base+1) (c ++ [.and flag o]) :=
    WF_append sl.1 (fun j h => by
      obtain rfl : j=0 := by simpa using h
      exact ⟨by omega,sl.2⟩)
  refine ⟨WF_append one body,?_⟩
  have z := selBit_spec init (base+1) base xs ys hl hx hy (by omega)
  change run init (base+1) c o = _ at z
  change run init (base+1) (c ++ [Gt.and flag o]) (base+1+2*K) = _
  rw [←cl, run_append, run_cons_self]
  change (run init (base+1) c flag) * run init (base+1) c o = _
  rw [run_lt _ _ _ (by omega), z]
  simp only [xs,ys,zip_fn,List.map_ofFn, List.sum_ofFn,Function.comp_apply]
  simp only [init,Function.update_self,Function.update_of_ne (Nat.ne_of_lt hf),
    Function.update_of_ne (Nat.ne_of_lt (hw _)),Function.update_of_ne (Nat.ne_of_lt (hm _)), zero_add,dot]

/-- Output correctness is demanded of the payload circuit only on a live tag.
Only the flag and the unchanged mask are consulted on a malformed tag. -/
theorem raw {J K N R : ℕ} (W : Fin (J+1) × Fin 8 → ℕ → Fin K → ZMod 2)
    (a : Fin (K+addrW J N R) → ZMod 2) (base flag : ℕ) (word mask : Fin K → ℕ) (w : Mem)
    (hf : flag<base) (hw : ∀ j, word j<base) (hm : ∀ j, mask j<base)
    (ready : w flag = if RawFields.value a / (N*R) < (J+1)*8 then 1 else 0)
    (keep : ∀ j, w (mask j) = a (Fin.castAdd _ j))
    (payload : ∀ h : RawFields.value a / (N*R) < (J+1)*8, ∀ j,
        w (word j) = W (Enum.equiv.symm ⟨_,h⟩) (RawFields.value a % R) j) :
    run w base (finish base flag word mask) (base+1+2*K)=oracleN J K N R W a := by
  rw [(spec base flag word mask w hf hw hm).2,ready]
  unfold oracleN
  change _ = if h : RawFields.value a / (N*R) < (J+1)*8 then _ else _
  split <;> rename_i h
  · simp only [one_mul]
    rw [show (fun j => w (word j)) = _ from funext (payload h), funext keep]
    rfl
  · simp

end LinearQuerySynthesis.RandomSubcubic.ParityAnswer

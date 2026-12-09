import LinearQuerySynthesis.RandomSubcubic.ProductSerial

/-! Connect an emitted primitive circuit to previously computed bits. Its input
pins may be reordered or aliased. Reading the pin list sequentially costs one
fan-in two copy per pin; no lookup through this list at each primitive gate.
A final zero wire provides the standalone circuit's default at unallocated ports.
The caller need not guarantee zero on its unallocated workspace. -/
namespace LinearQuerySynthesis.RandomSubcubic.WiredProduct
open SLC Exec Gen
abbrev Mem := ℕ → ZMod 2

def move (b : ℕ) : Gt → Gt
  | .const z => .const z
  | .not i => .not (b+i)
  | .and i j => .and (b+i) (b+j)
  | .xor i j => .xor (b+i) (b+j)

private theorem eval_move (b : ℕ) (g : Gt) (w : Mem) :
    (move b g).val w = g.val (fun i => w (b+i)) := by cases g <;> rfl

private theorem reads_move {b n : ℕ} {g : Gt} (h : g.Reads n) :
    (move b g).Reads (b+n) := by
  cases g with
  | const _ => trivial
  | not _ => exact Nat.add_lt_add_left h b
  | and _ _ | xor _ _ => exact ⟨Nat.add_lt_add_left h.1 b,Nat.add_lt_add_left h.2 b⟩

private theorem wf_move {n : ℕ} (b : ℕ) {gs : List Gt} (h : WF n gs) :
    WF (b+n) (gs.map (move b)) := by
  intro j hj
  simp only [List.getElem_map, Nat.add_assoc]
  exact reads_move (h j (by simpa using hj))

private theorem sim (b : ℕ) (gs : List Gt) (k : ℕ) (x w : Mem) (wf : WF k gs)
    (agree : ∀ i<k, w (b+i) = x i) (i : ℕ) (hi : i<k+gs.length) :
    run w (b+k) (gs.map (move b)) (b+i) = run x k gs i := by
  induction gs generalizing k x w with
  | nil => exact agree i (by simpa using hi)
  | cons g gs ih =>
    have h₀ : g.Reads k := by
      have h := wf 0 (by simp)
      exact h
    have ht : WF (k+1) gs := fun j hj => by
      have h := wf (j+1) (by simp; omega)
      simpa only [List.getElem_cons_succ, Nat.add_right_comm k 1 j, Nat.add_assoc] using h
    have hg := (eval_move b g w).trans (Gt.val_congr h₀ agree)
    simp only [List.map_cons,run_cons,show b+k+1=b+(k+1) by omega]
    apply ih _ _ _ ht _ (by simp at hi; omega)
    intro j hj
    by_cases e : j=k
    · subst j
      simp only [Function.update_self,hg]
    · rw [Function.update_of_ne (by omega),Function.update_of_ne e]
      exact agree j (by omega)

private theorem later (gs : List Gt) (w : Mem) (k i : ℕ) (hi : k + gs.length ≤ i) :
    run w k gs i = w i := by
  induction gs generalizing w k with
  | nil => rfl
  | cons g gs ih =>
    rw [run_cons, ih _ _ (by simp at hi; omega), Function.update_of_ne (by simp at hi; omega)]

def copyPin (i : ℕ) : Gt := .and i i

def input (w : Mem) (pins : List ℕ) (j : ℕ) : ZMod 2 :=
  if h : j<pins.length then w pins[j] else 0

private theorem copy_val {b : ℕ} (pins : List ℕ) (h : Below b pins) (w : Mem)
    (i : ℕ) (hi : i<pins.length) :
    run w b (pins.map copyPin) (b+i) = input w pins i := by
  have hb (g : Gt) (hg : g ∈ pins.map copyPin) : g.Reads b := by
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hg
    exact ⟨h j hj,h j hj⟩
  have wf : WF b (pins.map copyPin) := by
    intro j hj
    simp only [List.getElem_map]
    have hh := h _ (List.getElem_mem (by simpa using hj : j < pins.length))
    exact ⟨by omega,by omega⟩
  have hi' : i<(pins.map copyPin).length := by simpa using hi
  rw [run_spec _ _ _ wf i hi', List.getElem_map, input, dite_eq_left hi]
  dsimp only [copyPin,Gt.val]
  rw [run_lt _ _ _ (h _ (List.getElem_mem hi))]
  exact (show ∀ z : ZMod 2, z*z=z by decide) _

/-- Actual primitive list installed at wire b. The final zero is also the
default when an arbitrary local output port lies beyond the standalone list. -/
def link (b : ℕ) (pins : List ℕ) (gs : List Gt) :=
  pins.map copyPin ++ (gs.map (move b) ++ [Gt.const 0])

theorem length (b : ℕ) (pins : List ℕ) (gs : List Gt) :
    (link b pins gs).length = pins.length+gs.length+1 := by simp [link,Nat.add_assoc]

def port (b n j : ℕ) := b + min j n

theorem port_lt (b n j : ℕ) : port b n j < b+n+1 := by unfold port; omega

theorem link_wf (b : ℕ) (pins : List ℕ) (gs : List Gt) (hp : Below b pins)
    (hw : WF pins.length gs) : WF b (link b pins gs) := by
  apply WF_append
  · intro j hj
    simp only [List.getElem_map]
    have hh := hp _ (List.getElem_mem (by simpa using hj : j < pins.length))
    exact ⟨by omega,by omega⟩
  · simp only [List.length_map]
    apply WF_append (wf_move b hw)
    intro j hj
    obtain rfl : j=0 := by simpa using hj
    trivial

/-- Every local wire can be read from the parent; even an unallocated
local read agrees with the standalone default (zero), regardless of what was
initially beyond the parent's last written wire. -/
theorem link_spec (b : ℕ) (pins : List ℕ) (gs : List Gt) (w : Mem)
    (hp : Below b pins) (hw : WF pins.length gs) (j : ℕ) :
    run w b (link b pins gs) (port b (pins.length+gs.length) j) =
      run (input w pins) pins.length gs j := by
  let w₁ := run w b (pins.map copyPin)
  let top := pins.length+gs.length
  have hsim (j : ℕ) (hj : j<top) := sim b gs pins.length (input w pins) w₁ hw
    (copy_val pins hp w) j hj
  simp only [link,run_append,List.length_map]
  by_cases hj : j<top
  · rw [show port b (pins.length+gs.length) j = b+j by exact congrArg (b+·) (Nat.min_eq_left hj.le),
      run_lt _ _ _ (by dsimp [top] at hj; omega)]
    exact hsim j hj
  · have he : port b (pins.length+gs.length) j = b+pins.length+gs.length := by unfold port; dsimp [top] at hj; omega
    rw [he,run_cons_self, later gs _ pins.length j (by dsimp [top] at hj; omega)]
    simp [input,Gt.val,show ¬ j<pins.length by dsimp [top] at hj; omega]

theorem port_word (b : ℕ) (pins : List ℕ) (gs : List Gt) (w : Mem)
    (hp : Below b pins) (hw : WF pins.length gs) (ws : List ℕ) :
    numW (run w b (link b pins gs)) (ws.map (port b (pins.length+gs.length))) =
      numW (run (input w pins) pins.length gs) ws := by
  induction ws with
  | nil => rfl
  | cons i ws ih => simp only [List.map_cons,numW,link_spec b pins gs w hp hw,ih]

end LinearQuerySynthesis.RandomSubcubic.WiredProduct

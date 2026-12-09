import LinearQuerySynthesis.RandomSubcubic.RecordDispatchCost

/-! The complete two-comparator generator for an arbitrary live tag word,
including the address arithmetic needed to return both indicator wires. -/
namespace LinearQuerySynthesis.RandomSubcubic.RecordDispatchEmit
open SLC Gen Exec WiredProduct WiredChainEmit RecordDispatchTags OracleRecords
set_option maxHeartbeats 500000
structure TagCode where
  gs : List Gt
  next : ℕ
  r : ℕ
  u : ℕ

def tagsC (base : ℕ) (ps : List ℕ) (r u : ℕ) : Cnt TagCode := do
  let ps' ← dropC 3 ps
  let a ← standalone base ps' r
  let na ← lenC a
  let b ← addN base na
  let re ← subN b 1
  let d ← standalone b ps u
  let nd ← lenC d
  let next ← addN b nd
  let undo ← subN next 1
  let gs ← prependC a d
  pure ⟨gs,next,re,undo⟩

theorem tags_value (C : Config) (i base : ℕ) (ps : List ℕ) :
    (tagsC base ps (record C i) (undo C i)).val =
      ⟨gates C i base ps,base+(gates C i base ps).length,recPin C i base ps,undoPin C i base ps⟩ := by
  simp only [tagsC,standalone,val_bind,lenC_val,value,List.append_nil,addN_val,subN_val,
    (prepend_spec ..).1,val_pure,dropC_val]
  simp [gates,recG,undoG,recPin,undoPin,Nat.add_assoc]

theorem tags_cost {Z b r u : ℕ} (ps : List ℕ) (hz : 3<2^Z) (hr : r<2^Z) (hu : u<2^Z)
    (cap : b+4*ps.length+2<2^Z) :
    (tagsC b ps r u).cost≤(23*ps.length+11)*cB Z+8*ps.length+6 := by
  let a := test b (ps.drop 3) r
  let t := b+a.length
  let d := test t ps u
  have small : (ps.drop 3).length≤ps.length := by simp
  have al : a.length=2*(ps.drop 3).length+1 := length ..
  have dl : d.length=2*ps.length+1 := length ..
  have z2 : 2<2^Z := by omega
  have av := standalone_spec (ps.drop 3) hr z2 (b:=b) (by omega)
  have dv := standalone_spec ps hu z2 (b:=t) (by dsimp [t];omega)
  change _=a ∧ _ at av
  change _=d ∧ _ at dv
  have ac := av.2
  have dc := dv.2
  have asize := lenC_cost_le (l:=a) (show a.length<2^Z by omega)
  have dsize := lenC_cost_le (l:=d) (show d.length<2^Z by omega)
  have bsmall : b<2^Z := by omega
  have tsmall : t<2^Z := by dsimp [t];omega
  have big : t+d.length<2^Z := by dsimp [t];omega
  have add := cN_le_cB bsmall (by omega : a.length<2^Z)
  have dd := cN_le_cB tsmall (by omega : d.length<2^Z)
  have p1 := cN_le_cB tsmall (by omega : 1<2^Z)
  have p2 := cN_le_cB big (by omega : 1<2^Z)
  have drop := Nat.mul_le_mul_left 3 (cN_le_cB hz (by omega : 1<2^Z))
  simp only [tagsC,cost_bind,dropC_val,av.1,lenC_val,addN_val,addN_cost,
    subN_cost,cost_pure,Nat.add_zero]
  change 3*cN 3 1+(_+( _+( _+(cN t 1+((standalone t ps u).cost+
    ((lenC (standalone t ps u).val).cost+(cN t (standalone t ps u).val.length+
      (cN (t+(standalone t ps u).val.length) 1+(prependC a (standalone t ps u).val).cost))))))))≤_
  rw [dv.1,(prepend_spec ..).2]
  have l0 := Nat.mul_le_mul_right (9*cB Z+3) small
  have la := Nat.mul_le_mul_right (cB Z) (show a.length≤2*ps.length+1 by omega)
  rw [dl] at dsize
  simp only [Nat.add_mul] at la dsize ⊢
  have e1 : ps.length*(9*cB Z+3)=9*(ps.length*cB Z)+3*ps.length := by ring
  rw [e1] at l0 dc
  rw [show 2*ps.length*cB Z=2*(ps.length*cB Z) by ring] at la dsize
  rw [show 23*ps.length*cB Z=23*(ps.length*cB Z) by ring]
  omega

end LinearQuerySynthesis.RandomSubcubic.RecordDispatchEmit

import ColoredTrees

def zhaoUnpaint : BinaryTree Bool → ZhaoTree
  | .nil => .nil
  | .node _ l r => .node () (zhaoUnpaint l) (zhaoUnpaint r)

def zhaoPaint : ZhaoTree → List Bool → BinaryTree Bool
  | .nil,_ => .nil
  | .node _ l r, bits =>
    .node (bits.headD false) (zhaoPaint l (bits.tail.take l.numNodes))
      (zhaoPaint r (bits.tail.drop l.numNodes))

theorem zhaoUnpaint_size (t : BinaryTree Bool) : (zhaoUnpaint t).numNodes = t.numNodes := by
  induction t <;> simp [zhaoUnpaint, *]

theorem zhaoUnpaint_paint (t : ZhaoTree) (bits : List Bool) : zhaoUnpaint (zhaoPaint t bits) = t := by
  induction t generalizing bits with
  | nil => rfl
  | node u l r ihl ihr => cases u; simp [zhaoUnpaint,zhaoPaint,ihl,ihr]

theorem zhaoColorBits_paint (t : ZhaoTree) (bits : List Bool) (length : bits.length = t.numNodes) :
    zhaoColorBits (zhaoPaint t bits) = bits := by
  induction t generalizing bits with
  | nil => simpa [zhaoPaint,zhaoColorBits] using (List.length_eq_zero_iff.mp length).symm
  | node u l r ihl ihr =>
    cases bits with
    | nil => simp at length
    | cons b bs =>
      have len : bs.length = l.numNodes + r.numNodes := Nat.succ.inj length
      have hl : (bs.take l.numNodes).length = l.numNodes := by rw [List.length_take,min_eq_left (by omega)]
      have hr : (bs.drop l.numNodes).length = r.numNodes := by rw [List.length_drop]; omega
      simp only [zhaoPaint,zhaoColorBits,List.headD_cons,List.tail_cons,ihl _ hl,ihr _ hr,
        List.take_append_drop]

theorem zhaoPaint_unpaint (t : BinaryTree Bool) : zhaoPaint (zhaoUnpaint t) (zhaoColorBits t) = t := by
  induction t with
  | nil => rfl
  | node b l r ihl ihr =>
    simp only [zhaoUnpaint,zhaoPaint,zhaoColorBits,List.headD_cons,List.tail_cons,zhaoUnpaint_size,
      ← zhaoColorBits_length l,List.take_left,List.drop_left,ihl,ihr]

abbrev ZhaoColoredTrees (m b : ℕ) :=
  {t : BinaryTree Bool // zhaoColoredRoot t ∧ t.numNodes = m ∧ (zhaoColorBits t).count true = b}

abbrev ZhaoBits (m b : ℕ) := {bits : List Bool // bits.length = m ∧ bits.count true = b}

def zhaoColorAtRoot (bits : List Bool) : Prop :=
  match bits with
  | [] => True
  | b :: _ => b = true

theorem zhaoColoredRoot_bits (t : BinaryTree Bool) :
    zhaoColoredRoot t ↔ zhaoColorAtRoot (zhaoColorBits t) := by
  cases t <;> rfl

def zhaoPaintEquiv (m b : ℕ) : ZhaoColoredTrees m b ≃
    {t : ZhaoTree // t.numNodes = m} × {l : ZhaoBits m b // zhaoColorAtRoot l.val} where
  toFun t := ⟨⟨zhaoUnpaint t.val,(zhaoUnpaint_size t.val).trans t.prop.2.1⟩,
    ⟨⟨zhaoColorBits t.val,(zhaoColorBits_length t.val).trans t.prop.2.1,t.prop.2.2⟩,
      (zhaoColoredRoot_bits t.val).mp t.prop.1⟩⟩
  invFun p := by
    let t := zhaoPaint p.1.val p.2.val.val
    have hout : zhaoColorBits t = p.2.val.val :=
      zhaoColorBits_paint _ _ (p.2.val.prop.1.trans p.1.prop.symm)
    refine ⟨t,?_⟩
    rw [zhaoColoredRoot_bits,hout,← zhaoColorBits_length,hout]
    exact ⟨p.2.prop,p.2.val.prop.1,p.2.val.prop.2⟩
  left_inv t := Subtype.ext (zhaoPaint_unpaint t.val)
  right_inv p := Prod.ext (Subtype.ext (zhaoUnpaint_paint _ _)) (Subtype.ext (Subtype.ext
    (zhaoColorBits_paint _ _ (p.2.val.prop.1.trans p.1.prop.symm))))

def zhaoMarkedBits (m b : ℕ) : {l : ZhaoBits (m+1) (b+1) // zhaoColorAtRoot l.val} ≃ ZhaoBits m b where
  toFun l := ⟨l.val.val.tail, by
    obtain ⟨⟨xs,hl,hc⟩, root⟩ := l
    cases xs with
    | nil => simp at hl
    | cons a as =>
      change a = true at root
      subst a
      exact ⟨Nat.succ.inj hl, by simpa using hc⟩⟩
  invFun l := ⟨⟨true :: l.val, by simp [l.prop.1], by simp [l.prop.2]⟩,rfl⟩
  left_inv l := by
    apply Subtype.ext
    apply Subtype.ext
    obtain ⟨⟨xs,hl,hc⟩,root⟩ := l
    cases xs with
    | nil => simp at hl
    | cons a as => change a = true at root; subst a; rfl
  right_inv l := rfl

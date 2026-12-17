import BitCount

def zhaoHasBlock (t : ZhaoTree) : Bool := !decide (t = .nil)

theorem zhaoHasBlock_true (t : ZhaoTree) : zhaoHasBlock t = true ↔ t ≠ .nil := by
  simp [zhaoHasBlock]

def zhaoFillBlocks : List Bool → List ZhaoTree → List ZhaoTree
  | [],_ => []
  | false :: bits, ts => .nil :: zhaoFillBlocks bits ts
  | true :: bits, [] => .nil :: zhaoFillBlocks bits []
  | true :: bits, t :: ts => t :: zhaoFillBlocks bits ts

theorem zhaoFillBlocks_spec (bits : List Bool) (ts : List ZhaoTree)
    (count : bits.count true = ts.length) (nonempty : ∀ t ∈ ts, t ≠ .nil) :
    (zhaoFillBlocks bits ts).map zhaoHasBlock = bits ∧
      (zhaoFillBlocks bits ts).filter zhaoHasBlock = ts := by
  induction bits generalizing ts with
  | nil =>
    have e : ts = [] := List.length_eq_zero_iff.mp count.symm
    subst ts
    exact ⟨rfl,rfl⟩
  | cons b bs ih =>
    cases b with
    | false =>
      have hh := ih ts (by simpa using count) nonempty
      simp [zhaoFillBlocks,zhaoHasBlock,hh.1,hh.2]
    | true =>
      cases ts with
      | nil => simp at count
      | cons t ts =>
        have ht := (zhaoHasBlock_true t).mpr (nonempty t (by simp))
        obtain ⟨em,ef⟩ := ih ts (by simpa using count)
          (fun t ht => nonempty t (List.mem_cons_of_mem _ ht))
        simp [zhaoFillBlocks,ht,em,ef]

theorem zhaoFillBlocks_recover (ts : List ZhaoTree) :
    zhaoFillBlocks (ts.map zhaoHasBlock) (ts.filter zhaoHasBlock) = ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    cases t with
    | nil => simp [zhaoFillBlocks,zhaoHasBlock,ih]
    | node u l r =>
      have h : zhaoHasBlock (.node u l r) = true := (zhaoHasBlock_true _).mpr (by simp)
      rw [List.map_cons,List.filter_cons,h]
      simp [zhaoFillBlocks,ih]

theorem zhaoBlock_mask_count (ts : List ZhaoTree) :
    (ts.map zhaoHasBlock).count true = (ts.filter zhaoHasBlock).length := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    cases h : zhaoHasBlock t <;> simp [h,ih]

theorem zhaoFilter_nonempty (ts : List ZhaoTree) :
    ∀ t ∈ ts.filter zhaoHasBlock, t ≠ .nil := by
  intro t ht
  exact (zhaoHasBlock_true t).mp (List.mem_filter.mp ht).2

abbrev ZhaoNonemptyLayouts (m b : ℕ) :=
  {raw : ZhaoRawLayout // raw.Valid ∧ raw.1.numNodes = m ∧ raw.2.length = b}

abbrev ZhaoLayoutWithCount (m k b : ℕ) :=
  {p : ZhaoTreeLayouts m k // (p.val.2.filter zhaoHasBlock).length = b}

noncomputable def zhaoEmptyBlocksEquiv (m k b : ℕ) :
    ZhaoLayoutWithCount m k b ≃ ZhaoNonemptyLayouts m b × ZhaoBits k b where
  toFun p := by
    let raw : ZhaoRawLayout := (p.val.val.1,p.val.val.2.filter zhaoHasBlock)
    let bits := p.val.val.2.map zhaoHasBlock
    refine ⟨⟨raw,⟨(zhaoLayout_noEmpty _ _).mpr p.val.prop.2.2,zhaoFilter_nonempty _⟩,
      p.val.prop.1,p.prop⟩, ⟨bits,by simp [bits,p.val.prop.2.1],?_⟩⟩
    rw [zhaoBlock_mask_count,p.prop]
  invFun p := by
    let bs := zhaoFillBlocks p.2.val p.1.val.2
    have spec := zhaoFillBlocks_spec p.2.val p.1.val.2
      (p.2.prop.2.trans p.1.prop.2.2.symm) p.1.prop.1.2
    have len : bs.length = k := by
      have hl := congrArg List.length spec.1
      simpa only [List.length_map,p.2.prop.1] using hl
    have valid : zhaoLayout bs (zhaoFirstTreeDescents p.1.val.1) := by
      apply (zhaoLayout_noEmpty _ _).mp
      change zhaoLayout (bs.filter zhaoHasBlock) _
      rw [spec.2]
      exact p.1.prop.1.1
    exact ⟨⟨(p.1.val.1,bs),p.1.prop.2.1,len,valid⟩,(congrArg List.length spec.2).trans p.1.prop.2.2⟩
  left_inv p := by
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext rfl (zhaoFillBlocks_recover _)
  right_inv p := by
    obtain ⟨em,ef⟩ := zhaoFillBlocks_spec p.2.val p.1.val.2
      (p.2.prop.2.trans p.1.prop.2.2.symm) p.1.prop.1.2
    exact Prod.ext (Subtype.ext (Prod.ext rfl ef)) (Subtype.ext em)

import LayoutEquiv

theorem zhaoFirstBits_length (t : ZhaoTree) :
    (zhaoFirstTreeDescents t).length = t.numNodes := by
  induction t with
  | nil => rfl
  | node _ l r ihl ihr =>
    simp only [zhaoFirstTreeDescents,BinaryTree.numNodes,List.length_cons,List.length_append,ihl,ihr]

theorem zhaoFirstBits_nil (t : ZhaoTree) : zhaoFirstTreeDescents t = [] ↔ t = .nil := by
  cases t <;> simp [zhaoFirstTreeDescents]

theorem zhaoFirstBits_last (t : ZhaoTree) :
    zhaoFirstTreeDescents t = [] ∨ ∃ bs, zhaoFirstTreeDescents t = bs ++ [false] := by
  induction t with
  | nil => exact Or.inl rfl
  | node u a b iha ihb =>
    right
    rcases ihb with h | ⟨t,ht⟩
    · rcases iha with ha | ⟨s,hs⟩
      · have anil := (zhaoFirstBits_nil a).mp ha
        exact ⟨[], by simp [zhaoFirstTreeDescents,h,anil]⟩
      · exact ⟨decide (a ≠ .nil) :: s, by simp [zhaoFirstTreeDescents,h,hs]⟩
    · exact ⟨decide (a ≠ .nil) :: (zhaoFirstTreeDescents a ++ t), by
        simp [zhaoFirstTreeDescents,ht,List.append_assoc]⟩

theorem zhaoLayout_append (xs ys : List ZhaoTree) (u v : List Bool)
    (hl : zhaoLayout xs u) (hr : zhaoLayout ys v) :
    zhaoLayout (xs ++ ys) (u ++ v) := by
  induction xs generalizing u with
  | nil =>
    have hu : u = [] := hl
    simpa [hu] using hr
  | cons t ts ih =>
    obtain ⟨hs,hp,ht⟩ := hl
    change zhaoLayout (t :: (ts ++ ys)) (u ++ v)
    refine ⟨by simp only [List.length_append]; omega, ?_,?_⟩
    · rw [List.take_append_of_le_length (by omega), hp]
    · rw [List.drop_append_of_le_length hs]
      exact ih _ ht

theorem zhaoLayout_noEmpty (ts : List ZhaoTree) (bits : List Bool) :
    zhaoLayout (ts.filter (fun t => !decide (t = .nil))) bits ↔ zhaoLayout ts bits := by
  induction ts generalizing bits with
  | nil => rfl
  | cons t ts ih =>
    cases t with
    | nil => simp [zhaoLayout,ih]
    | node u l r => simp [zhaoLayout,ih]

theorem zhaoLayout_positive_empty (ts : List ZhaoTree) (positive : ∀ t ∈ ts, t ≠ .nil)
    (h : zhaoLayout ts []) : ts = [] := by
  cases ts with
  | nil => rfl
  | cons t ts =>
    have hne := positive t (by simp)
    cases t with
    | nil => exact (hne rfl).elim
    | node u l r =>
      have hl : (BinaryTree.node u l r).numNodes ≤ ([] : List Bool).length := h.1
      simp at hl

theorem zhaoLayout_splitAtFalse (ts : List ZhaoTree) (u v : List Bool)
    (nonempty : ∀ t ∈ ts, t ≠ .nil)
    (last : u = [] ∨ ∃ initBits, u = initBits ++ [false])
    (valid : zhaoLayout ts (u ++ v)) :
    ∃ xs ys, ts = xs ++ ys ∧ zhaoLayout xs u ∧ zhaoLayout ys v := by
  induction ts generalizing u with
  | nil =>
    have he : u ++ v = [] := valid
    obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp he
    exact ⟨[],[],rfl,rfl,rfl⟩
  | cons t ts ih =>
    cases u with
    | nil => exact ⟨[],t::ts,rfl,rfl,valid⟩
    | cons b u =>
      obtain ⟨hs,hp,ht⟩ := valid
      have hle : t.numNodes ≤ (b :: u).length := by
        by_contra! contra
        obtain ⟨pre,he⟩ := last.resolve_left (by simp)
        have ht : pre.length < t.numNodes-1 := by
          have sz := congrArg List.length he
          simp only [List.length_append,List.length_singleton] at sz
          omega
        have hbit : ((b :: u) ++ v)[pre.length]? = some false := by
          rw [he,List.append_assoc,List.getElem?_append_right (by omega)]
          simp
        have hbit' := congrArg (fun bits : List Bool => bits[pre.length]?) hp
        simp only [List.getElem?_take,ht,ite_true,hbit,List.getElem?_replicate] at hbit'
        simp at hbit'
      have hd : ((b :: u).drop t.numNodes) = [] ∨
          ∃ mid, (b :: u).drop t.numNodes = mid ++ [false] := by
        obtain ⟨pre,he⟩ := last.resolve_left (by simp)
        by_cases len : t.numNodes ≤ pre.length
        · refine Or.inr ⟨pre.drop t.numNodes,?_⟩
          rw [he,List.drop_append_of_le_length len]
        · refine Or.inl ?_
          apply List.length_eq_zero_iff.mp
          have e := congrArg List.length he
          simp only [List.length_append,List.length_singleton] at e
          rw [List.length_drop]
          omega
      have rest : zhaoLayout ts ((b :: u).drop t.numNodes ++ v) := by
        simpa only [List.drop_append_of_le_length hle] using ht
      obtain ⟨xs,ys,es,hl,hr⟩ :=
        ih _ (fun p hp => nonempty p (List.mem_cons_of_mem _ hp)) hd rest
      refine ⟨t :: xs,ys,by simp only [List.cons_append,es],⟨hle,?_,hl⟩,hr⟩
      simpa only [List.take_append_of_le_length (by omega : t.numNodes-1 ≤ (b :: u).length)] using hp

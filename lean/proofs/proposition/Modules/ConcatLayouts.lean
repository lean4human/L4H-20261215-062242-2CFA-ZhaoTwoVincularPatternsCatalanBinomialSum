import PacketForest

theorem zhaoPositive_prefix_unique {a b c d : List ZhaoTree}
    (positive : ∀ p ∈ a ++ b, p ≠ .nil)
    (same : a ++ b = c ++ d) (size : zhaoLayoutSize a = zhaoLayoutSize c) :
    a = c ∧ b = d := by
  induction a generalizing c with
  | nil =>
    cases c with
    | nil => exact ⟨rfl,same⟩
    | cons t ts =>
      have ht : t ≠ .nil := positive t (by rw [same]; simp)
      cases t with
      | nil => exact (ht rfl).elim
      | node u l r => simp [zhaoLayoutSize] at size; omega
  | cons s as ih =>
    cases c with
    | nil =>
      have hs : s ≠ .nil := positive s (by simp)
      cases s with
      | nil => exact (hs rfl).elim
      | node u l r => simp [zhaoLayoutSize] at size
    | cons t cs =>
      obtain ⟨rfl,he⟩ := List.cons.inj same
      have l : zhaoLayoutSize as = zhaoLayoutSize cs := by
        change s.numNodes + zhaoLayoutSize as = s.numNodes + zhaoLayoutSize cs at size
        omega
      obtain ⟨rfl,rfl⟩ := ih (fun q hq => positive q (List.mem_cons_of_mem _ hq)) he l
      exact ⟨rfl,rfl⟩

theorem ZhaoRawLayout.concat_exists (ts : List ZhaoTree) (bs : List ZhaoTree)
    (valid : zhaoLayout bs (ts.flatMap zhaoFirstTreeDescents))
    (positive : ∀ b ∈ bs, b ≠ .nil) :
    ∃ ls : List ZhaoRawLayout, ls.map Prod.fst = ts ∧ ls.flatMap Prod.snd = bs ∧
      ∀ l ∈ ls, l.Valid := by
  induction ts generalizing bs with
  | nil =>
    have he := zhaoLayout_positive_empty bs positive valid
    exact ⟨[],rfl,he.symm,by simp⟩
  | cons t ts ih =>
    obtain ⟨a,b,e,ha,hb⟩ := zhaoLayout_splitAtFalse bs (zhaoFirstTreeDescents t)
      (ts.flatMap zhaoFirstTreeDescents) positive (zhaoFirstBits_last t) valid
    have hpa : ∀ q ∈ a, q ≠ .nil := fun q hq => positive q (e ▸ List.mem_append_left _ hq)
    have hpb : ∀ q ∈ b, q ≠ .nil := fun q hq => positive q (e ▸ List.mem_append_right _ hq)
    obtain ⟨rest,et,ep,vr⟩ := ih b hb hpb
    refine ⟨(t,a) :: rest, by simp [et], by simpa [ep] using e.symm,?_⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨ha,hpa⟩
    · exact vr p hp

theorem ZhaoRawLayout.concat_unique {xs ys : List ZhaoRawLayout}
    (validX : ∀ x ∈ xs, x.Valid) (validY : ∀ y ∈ ys, y.Valid)
    (trees : xs.map Prod.fst = ys.map Prod.fst)
    (blocks : xs.flatMap Prod.snd = ys.flatMap Prod.snd) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    have he := congrArg List.length trees
    exact (List.length_eq_zero_iff.mp (by simpa using he.symm)).symm
  | cons x xs ih =>
    cases ys with
    | nil => simp at trees
    | cons y ys =>
      obtain ⟨sameTree,ht⟩ := List.cons.inj trees
      have hx := validX x (by simp)
      have hy := validY y (by simp)
      have hxSize := zhaoLayout_size _ _ hx.1
      have hySize := zhaoLayout_size _ _ hy.1
      rw [sameTree, ← hySize] at hxSize
      have hp : ∀ q ∈ x.2 ++ xs.flatMap Prod.snd, q ≠ .nil := by
        intro q hq
        rcases List.mem_append.mp hq with h | h
        · exact hx.2 q h
        · obtain ⟨p,hp,hq⟩ := List.mem_flatMap.mp h
          exact (validX p (List.mem_cons_of_mem _ hp)).2 q hq
      obtain ⟨sameBlocks, hb⟩ := zhaoPositive_prefix_unique hp blocks hxSize
      have same := Prod.ext sameTree sameBlocks
      rw [same, ih (fun p hp => validX p (List.mem_cons_of_mem _ hp))
        (fun p hp => validY p (List.mem_cons_of_mem _ hp)) ht hb]

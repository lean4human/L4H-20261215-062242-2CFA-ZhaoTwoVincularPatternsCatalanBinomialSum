import ConcatLayouts

theorem zhaoSplitAt_index {α : Type} (xs : List α) (i : ℕ) (bound : i < xs.length) :
    ∃ l a r, xs = l ++ a :: r ∧ l.length = i := by
  induction xs generalizing i with
  | nil => simp at bound
  | cons a xs ih =>
    cases i with
    | zero => exact ⟨[],a,xs,rfl,rfl⟩
    | succ i =>
      obtain ⟨l,b,r,he,h⟩ := ih i (by simpa using bound)
      exact ⟨a :: l,b,r,by simp [he],by simp [h]⟩

theorem ZhaoPacketPart.exists_with_contexts (shape : ZhaoTree) (fs : List ZhaoPacketForest)
    (len : fs.length = shape.numNodes) :
    ∃ p : ZhaoPacketPart, p.shape = shape ∧ p.contexts = fs.map ZhaoPacketForest.layout := by
  induction shape generalizing fs with
  | nil =>
    have h := List.length_eq_zero_iff.mp len
    subst fs
    exact ⟨.nil,rfl,rfl⟩
  | node u l r ihl ihr =>
    cases u
    have bound : l.numNodes < fs.length := by rw [len]; simp only [BinaryTree.numNodes]; omega
    obtain ⟨a,f,b,rfl,ha⟩ := zhaoSplitAt_index fs l.numNodes bound
    have hb : b.length = r.numNodes := by
      simp only [List.length_append,List.length_cons,BinaryTree.numNodes] at len
      omega
    obtain ⟨pl,hl,cl⟩ := ihl a ha
    obtain ⟨pr,hr,cr⟩ := ihr b hb
    refine ⟨.packet (.node pl f pr),?_,?_⟩
    · simp [ZhaoPacketPart.shape,ZhaoPacket.shape,hl,hr]
    · simp [ZhaoPacketPart.contexts,ZhaoPacket.contexts,cl,cr,List.append_assoc]

theorem ZhaoPacket.exists_with_contexts (shape : ZhaoTree) (nonempty : shape ≠ .nil)
    (fs : List ZhaoPacketForest) (len : fs.length = shape.numNodes) :
    ∃ p : ZhaoPacket, p.shape = shape ∧ p.contexts = fs.map ZhaoPacketForest.layout := by
  obtain ⟨p,he,hc⟩ := ZhaoPacketPart.exists_with_contexts shape fs len
  cases p with
  | nil => exact (nonempty he.symm).elim
  | packet p => exact ⟨p,he,hc⟩

mutual

theorem ZhaoPacketPart.unique_with_contexts
    (p q : ZhaoPacketPart) (shape : p.shape = q.shape) (context : p.contexts = q.contexts)
    (inj : ∀ f g : ZhaoPacketForest, f.layout ∈ p.contexts → f.layout = g.layout → f = g) :
    p = q := by
  cases p with
  | nil =>
    cases q with
    | nil => rfl
    | packet q => cases q; simp [ZhaoPacketPart.shape,ZhaoPacket.shape] at shape
  | packet p =>
    cases q with
    | nil => cases p; simp [ZhaoPacketPart.shape,ZhaoPacket.shape] at shape
    | packet q => exact congrArg ZhaoPacketPart.packet (p.unique_with_contexts q shape context inj)

theorem ZhaoPacket.unique_with_contexts
    (p q : ZhaoPacket) (shape : p.shape = q.shape) (context : p.contexts = q.contexts)
    (inj : ∀ f g : ZhaoPacketForest, f.layout ∈ p.contexts → f.layout = g.layout → f = g) :
    p = q := by
  cases p with
  | node l f r =>
    cases q with
    | node a g b =>
      obtain ⟨_,hl,hr⟩ := BinaryTree.node.inj shape
      have lsize : l.contexts.length = a.contexts.length := by
        rw [ZhaoPacketPart.contexts_length,ZhaoPacketPart.contexts_length,hl]
      have e : l.contexts ++ (f.layout :: r.contexts) =
          a.contexts ++ (g.layout :: b.contexts) := by
        simpa [ZhaoPacket.contexts,List.append_assoc] using context
      obtain ⟨cl,cr⟩ := List.append_inj e lsize
      obtain ⟨hf,ht⟩ := List.cons.inj cr
      have el := l.unique_with_contexts a hl cl
        (fun f g h => inj f g (by
          change f.layout ∈ (l.contexts ++ [_]) ++ r.contexts
          exact List.mem_append_left _ (List.mem_append_left _ h)))
      have er := r.unique_with_contexts b hr ht
        (fun f g h => inj f g (by
          change f.layout ∈ (l.contexts ++ [_]) ++ r.contexts
          exact List.mem_append_right _ h))
      have ef := inj f g (by simp [ZhaoPacket.contexts]) hf
      rw [el,ef,er]

end

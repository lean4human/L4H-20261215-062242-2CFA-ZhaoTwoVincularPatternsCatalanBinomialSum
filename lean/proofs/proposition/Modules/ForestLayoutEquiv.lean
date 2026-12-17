import PacketShape

private theorem zhaoMap_exists {α β : Type} (f : α → β) (l : List β)
    (h : ∀ b ∈ l, ∃ a, f a = b) : ∃ xs : List α, xs.map f = l := by
  induction l with
  | nil => exact ⟨[],rfl⟩
  | cons b bs ih =>
    obtain ⟨a,ha⟩ := h b (by simp)
    obtain ⟨as,has⟩ := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    exact ⟨a :: as, by simp [ha,has]⟩

private theorem zhaoLayout_dropSpine (t : ZhaoTree) (ts : List ZhaoTree) (a : ZhaoTree)
    (cs : List ZhaoTree) (tail : ZhaoTree)
    (len : (a :: cs).length = t.numNodes)
    (valid : zhaoLayout (t :: ts) (zhaoFirstTreeDescents (zhaoSpine (a :: cs) tail))) :
    zhaoLayout ts ((tail :: (a :: cs).reverse).flatMap zhaoFirstTreeDescents) := by
  rw [zhaoSpine_bits] at valid
  have h := valid.2.2
  have e : (List.replicate cs.length true ++ [decide (tail ≠ .nil)]).length = t.numNodes := by
    simp [← len]
  rw [List.append_assoc (List.replicate cs.length true ++ [decide (tail ≠ .nil)]),
    ← e, List.drop_left] at h
  exact h

private theorem zhaoSpine_section_small {cs : List ZhaoTree} {tail t : ZhaoTree}
    (split : zhaoSpine cs tail = t) (nonempty : 0 < cs.length)
    {x : ZhaoTree} (hx : x ∈ tail :: cs.reverse) : x.numNodes < t.numNodes := by
  have e := zhaoSpine_size cs tail
  rw [split] at e
  rcases List.mem_cons.mp hx with rfl | hx
  · omega
  · have hh : x.numNodes ≤ zhaoLayoutSize cs := by
      have hmem : x.numNodes ∈ cs.map BinaryTree.numNodes :=
        List.mem_map.mpr ⟨x,List.mem_reverse.mp hx,rfl⟩
      exact List.le_sum_of_mem hmem
    omega

theorem ZhaoPacketForest.layout_exists (raw : ZhaoRawLayout) (valid : raw.Valid) :
    ∃ f : ZhaoPacketForest, f.layout = raw := by
  generalize hn : raw.1.numNodes = n
  induction n using Nat.strong_induction_on generalizing raw with
  | h n ih =>
    obtain ⟨tree,blocks⟩ := raw
    cases blocks with
    | nil =>
      have h : zhaoFirstTreeDescents tree = [] := valid.1
      have hn := (zhaoFirstBits_nil tree).mp h
      subst tree
      exact ⟨.nil,rfl⟩
    | cons t ts =>
      have layout : zhaoLayout (t :: ts) (zhaoFirstTreeDescents tree) := valid.1
      have nonempty : t ≠ .nil := valid.2 t (by simp)
      obtain ⟨cs,tail,hlen,hsp⟩ := zhaoSpine_exists tree t.numNodes layout.1 layout.2.1
      have positive : 0 < cs.length := by
        rw [hlen]
        cases t with
        | nil => exact (nonempty rfl).elim
        | node => simp
      cases cs with
      | nil => exact (Nat.lt_irrefl 0 positive).elim
      | cons a cs =>
        have hlayout := zhaoLayout_dropSpine t ts a cs tail hlen
          (by rw [hsp]; exact layout)
        obtain ⟨pieces,hp,hs,hv⟩ := ZhaoRawLayout.concat_exists _ ts hlayout
          (fun t ht => valid.2 t (List.mem_cons_of_mem _ ht))
        obtain ⟨forests,hforests⟩ := zhaoMap_exists ZhaoPacketForest.layout pieces (by
          intro p hmem
          have hm : p.1 ∈ tail :: (a :: cs).reverse := by
            rw [← hp]
            exact List.mem_map.mpr ⟨p,hmem,rfl⟩
          refine ih p.1.numNodes ?_ p (hv p hmem) rfl
          exact hn ▸ zhaoSpine_section_small hsp positive hm)
        cases forests with
        | nil => simp [← hforests] at hp
        | cons head rest =>
          have headTree : head.layout.1 = tail := by
            have h := congrArg (List.map (@Prod.fst ZhaoTree (List ZhaoTree))) hforests
            rw [hp] at h
            exact (List.cons.inj h).1
          have contextTrees : (rest.map ZhaoPacketForest.layout).map Prod.fst = (a :: cs).reverse := by
            have h := congrArg (List.map (@Prod.fst ZhaoTree (List ZhaoTree))) hforests
            rw [hp] at h
            exact (List.cons.inj h).2
          have hlenRest := congrArg List.length contextTrees
          simp only [List.length_map,List.length_reverse] at hlenRest
          have out : head.layout.2 ++ (rest.map ZhaoPacketForest.layout).flatMap Prod.snd = ts := by
            have h := congrArg (List.flatMap (@Prod.snd ZhaoTree (List ZhaoTree))) hforests
            rw [hs] at h
            exact h
          obtain ⟨p,hshape,hctx⟩ := ZhaoPacket.exists_with_contexts t nonempty rest.reverse
            (by simpa only [List.length_reverse,hlenRest] using hlen)
          refine ⟨.cons p head, Prod.ext ?_ ?_⟩
          · change zhaoSpine (p.contexts.map Prod.fst) head.layout.1 = _
            rw [headTree,hctx,List.map_reverse,List.map_reverse, contextTrees,
              List.reverse_reverse,hsp]
          · change p.shape :: (head.layout.2 ++ p.contexts.reverse.flatMap Prod.snd) = _
            rw [hshape,hctx,← List.map_reverse,List.reverse_reverse,out]

theorem ZhaoPacketForest.layout_injective : Function.Injective ZhaoPacketForest.layout := by
  intro f
  generalize hn : f.layout.1.numNodes = n
  induction n using Nat.strong_induction_on generalizing f with
  | h n ih =>
    intro g same
    cases f with
    | nil =>
      cases g with
      | nil => rfl
      | cons q g =>
        have he := congrArg Prod.snd same
        change [] = q.shape :: _ at he
        simp at he
    | cons p f =>
      cases g with
      | nil =>
        have he := congrArg Prod.snd same
        change p.shape :: _ = [] at he
        simp at he
      | cons q g =>
        have he := congrArg Prod.snd same
        change p.shape :: (f.layout.2 ++ p.contexts.reverse.flatMap Prod.snd) =
          q.shape :: (g.layout.2 ++ q.contexts.reverse.flatMap Prod.snd) at he
        obtain ⟨shape,blocks⟩ := List.cons.inj he
        have hsz : (p.contexts.map Prod.fst).length = (q.contexts.map Prod.fst).length := by
          rw [List.length_map,List.length_map,p.contexts_length,q.contexts_length,shape]
        have htree := congrArg Prod.fst same
        obtain ⟨cs,ht⟩ := zhaoSpine_unique hsz htree
        let left := f.layout :: p.contexts.reverse
        let right := g.layout :: q.contexts.reverse
        have ht' : left.map Prod.fst = right.map Prod.fst := by
          simp only [left,right,List.map_cons,List.map_reverse,cs,ht]
        have vl : ∀ x ∈ left, ZhaoRawLayout.Valid x := by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact f.layout_valid
          · exact p.contexts_valid x (List.mem_reverse.mp hx)
        have vr : ∀ x ∈ right, ZhaoRawLayout.Valid x := by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact g.layout_valid
          · exact q.contexts_valid x (List.mem_reverse.mp hx)
        have pieces := ZhaoRawLayout.concat_unique vl vr ht' blocks
        have hh : f.layout = g.layout ∧ p.contexts.reverse = q.contexts.reverse :=
          List.cons.inj pieces
        have hctx := List.reverse_inj.mp hh.2
        have pos : 0 < (p.contexts.map Prod.fst).length := by
          rw [List.length_map,p.contexts_length]
          cases p
          simp [ZhaoPacket.shape]
        have small (t : ZhaoPacketForest) (hm : t.layout ∈ left) : t.layout.1.numNodes < n := by
          have htmem : t.layout.1 ∈ f.layout.1 :: (p.contexts.map Prod.fst).reverse := by
            rw [← List.map_reverse]
            exact List.mem_map.mpr ⟨t.layout,hm,rfl⟩
          exact hn ▸ zhaoSpine_section_small
            (show zhaoSpine (p.contexts.map Prod.fst) f.layout.1 =
              (ZhaoPacketForest.cons p f).layout.1 from rfl) pos htmem
        have sameTail := ih _ (small f (by simp [left])) (f := f) rfl hh.1
        have sameHead := p.unique_with_contexts q shape hctx
          (fun a b ha hab => ih _ (small a (by simp [left,ha])) (f := a) rfl hab)
        rw [sameHead,sameTail]

noncomputable def zhaoForestLayoutEquiv :
    ZhaoPacketForest ≃ {raw : ZhaoRawLayout // raw.Valid} :=
  Equiv.ofBijective (fun f => ⟨f.layout,f.layout_valid⟩)
    ⟨fun a b h => ZhaoPacketForest.layout_injective (congrArg Subtype.val h), by
      rintro ⟨p,hp⟩
      obtain ⟨f,hf⟩ := ZhaoPacketForest.layout_exists p hp
      exact ⟨f,Subtype.ext hf⟩⟩

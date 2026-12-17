import Spine

mutual

inductive ZhaoPacket
  | node (left : ZhaoPacketPart) (context : ZhaoPacketForest) (right : ZhaoPacketPart)

inductive ZhaoPacketPart
  | nil
  | packet (p : ZhaoPacket)

inductive ZhaoPacketForest
  | nil
  | cons (p : ZhaoPacket) (tail : ZhaoPacketForest)

end

mutual

def ZhaoPacket.shape : ZhaoPacket → ZhaoTree
  | .node left _ right => .node () left.shape right.shape

def ZhaoPacketPart.shape : ZhaoPacketPart → ZhaoTree
  | .nil => .nil
  | .packet p => p.shape

end

abbrev ZhaoRawLayout := ZhaoTree × List ZhaoTree

mutual

def ZhaoPacket.contexts : ZhaoPacket → List ZhaoRawLayout
  | .node left context right => left.contexts ++ [context.layout] ++ right.contexts

def ZhaoPacketPart.contexts : ZhaoPacketPart → List ZhaoRawLayout
  | .nil => []
  | .packet p => p.contexts

def ZhaoPacketForest.layout : ZhaoPacketForest → ZhaoRawLayout
  | .nil => (.nil,[])
  | .cons p rest =>
    (zhaoSpine (p.contexts.map Prod.fst) rest.layout.1,
      p.shape :: (rest.layout.2 ++ p.contexts.reverse.flatMap Prod.snd))

end

mutual

theorem ZhaoPacket.contexts_length (p : ZhaoPacket) : p.contexts.length = p.shape.numNodes := by
  cases p with
  | node l f r =>
    simp only [ZhaoPacket.contexts,ZhaoPacket.shape,List.length_append,List.length_singleton,
      BinaryTree.numNodes,ZhaoPacketPart.contexts_length l,ZhaoPacketPart.contexts_length r]
    omega

theorem ZhaoPacketPart.contexts_length (p : ZhaoPacketPart) : p.contexts.length = p.shape.numNodes := by
  cases p with
  | nil => rfl
  | packet p => exact p.contexts_length

end

def ZhaoRawLayout.Valid (p : ZhaoRawLayout) : Prop :=
  zhaoLayout p.2 (zhaoFirstTreeDescents p.1) ∧ ∀ q ∈ p.2, q ≠ .nil

theorem ZhaoRawLayout.valid_append (ps : List ZhaoRawLayout)
    (valid : ∀ p ∈ ps, p.Valid) :
    zhaoLayout (ps.flatMap Prod.snd) (ps.flatMap (fun a => zhaoFirstTreeDescents a.1)) ∧
      ∀ p ∈ ps.flatMap Prod.snd, p ≠ .nil := by
  induction ps with
  | nil => simp [zhaoLayout]
  | cons a ps ih =>
    obtain ⟨validTail,nonempty⟩ := ih (fun q hq => valid q (List.mem_cons_of_mem _ hq))
    have hv := valid a (by simp)
    refine ⟨zhaoLayout_append _ _ _ _ hv.1 validTail,?_⟩
    intro p hp
    rcases List.mem_append.mp hp with hl | hr
    · exact hv.2 p hl
    · exact nonempty p hr

private theorem assemble_layout {t : ZhaoTree} {a : List ZhaoRawLayout} {tail : ZhaoRawLayout}
    (first : t ≠ .nil) (len : a.length = t.numNodes)
    (valid : ∀ p ∈ a, p.Valid) (vTail : tail.Valid) :
    (show ZhaoRawLayout from
      (zhaoSpine (a.map Prod.fst) tail.1, t :: (tail.2 ++ a.reverse.flatMap Prod.snd))).Valid := by
  have ha : a ≠ [] := by
    intro he
    cases t with
    | nil => exact first rfl
    | node => simp [he] at len
  obtain ⟨c,cs,rfl⟩ : ∃ c cs, a = c :: cs := by
    cases a with
    | nil => exact (ha rfl).elim
    | cons c cs => exact ⟨c,cs,rfl⟩
  obtain ⟨vc,nc⟩ := ZhaoRawLayout.valid_append (c :: cs).reverse
    (fun p hp => valid p (List.mem_reverse.mp hp))
  have len' : t.numNodes = cs.length + 1 := len.symm
  refine ⟨?_,?_⟩
  · change zhaoLayout (t :: (tail.2 ++ (c :: cs).reverse.flatMap Prod.snd))
      (zhaoFirstTreeDescents (zhaoSpine (c.1 :: cs.map Prod.fst) tail.1))
    rw [zhaoSpine_bits]
    have hmap :
        (c.1 :: cs.map Prod.fst).reverse.flatMap zhaoFirstTreeDescents =
          (c :: cs).reverse.flatMap (fun p => zhaoFirstTreeDescents p.1) := by
      change ((c :: cs).map Prod.fst).reverse.flatMap zhaoFirstTreeDescents = _
      rw [← List.map_reverse,List.flatMap_map]
    rw [hmap]
    have hf : (List.replicate (cs.map Prod.fst).length true ++
        [decide (tail.1 ≠ .nil)]).length = t.numNodes := by simp [len']
    change _ ≤ _ ∧ _ ∧ _
    refine ⟨?_,?_,?_⟩
    · simp only [List.length_append,hf]
      omega
    · simp only [len',List.length_map,Nat.add_sub_cancel]
      rw [List.append_assoc,List.append_assoc,
        List.take_append_of_le_length (by simp),List.take_replicate,min_self]
    · have split := zhaoLayout_append _ _ _ _ vTail.1 vc
      rw [List.append_assoc (List.replicate (cs.map Prod.fst).length true ++
        [decide (tail.1 ≠ .nil)]), ← hf, List.drop_left]
      exact split
  · intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact first
    · rcases List.mem_append.mp hq with hl | hr
      · exact vTail.2 q hl
      · exact nc q hr

mutual

theorem ZhaoPacket.contexts_valid (p : ZhaoPacket) : ∀ l ∈ p.contexts, l.Valid := by
  cases p with
  | node l f r =>
    intro a ha
    change a ∈ l.contexts ++ [f.layout] ++ r.contexts at ha
    rcases List.mem_append.mp ha with hl | hr
    · rcases List.mem_append.mp hl with hl | hm
      · exact l.contexts_valid a hl
      · have : a = f.layout := by simpa using hm
        subst a
        exact f.layout_valid
    · exact r.contexts_valid a hr

theorem ZhaoPacketPart.contexts_valid (p : ZhaoPacketPart) : ∀ l ∈ p.contexts, l.Valid := by
  cases p with
  | nil => simp [ZhaoPacketPart.contexts]
  | packet p => exact p.contexts_valid

theorem ZhaoPacketForest.layout_valid (f : ZhaoPacketForest) : f.layout.Valid := by
  cases f with
  | nil => exact ⟨rfl,by simp [ZhaoPacketForest.layout]⟩
  | cons p tail =>
    exact assemble_layout (by cases p; simp [ZhaoPacket.shape]) p.contexts_length
      p.contexts_valid tail.layout_valid

end

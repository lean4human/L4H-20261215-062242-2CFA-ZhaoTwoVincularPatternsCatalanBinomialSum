import LayoutSplit

def zhaoSpine : List ZhaoTree → ZhaoTree → ZhaoTree
  | [], t => t
  | c :: cs, t => .node () (zhaoSpine cs t) c

theorem zhaoSpine_size (cs : List ZhaoTree) (t : ZhaoTree) :
    (zhaoSpine cs t).numNodes = cs.length + t.numNodes + zhaoLayoutSize cs := by
  induction cs with
  | nil => simp [zhaoSpine,zhaoLayoutSize]
  | cons c cs ih =>
    simp only [zhaoSpine,BinaryTree.numNodes,ih,List.length_cons,zhaoLayoutSize,List.map_cons,List.sum_cons]
    omega

theorem zhaoSpine_bits (c : ZhaoTree) (cs : List ZhaoTree) (t : ZhaoTree) :
    zhaoFirstTreeDescents (zhaoSpine (c :: cs) t) =
      List.replicate cs.length true ++ [decide (t ≠ .nil)] ++ zhaoFirstTreeDescents t ++
        ((c :: cs).reverse.flatMap zhaoFirstTreeDescents) := by
  induction cs generalizing c with
  | nil => simp [zhaoSpine,zhaoFirstTreeDescents]
  | cons d ds ih =>
    simp only [zhaoSpine] at ⊢
    change zhaoFirstTreeDescents (.node () (zhaoSpine (d :: ds) t) c) = _
    rw [zhaoFirstTreeDescents, ih d]
    simp [zhaoSpine,List.replicate_succ,List.append_assoc]

theorem zhaoSpine_exists (t : ZhaoTree) (k : ℕ)
    (bound : k ≤ (zhaoFirstTreeDescents t).length)
    (leading : (zhaoFirstTreeDescents t).take (k-1) = List.replicate (k-1) true) :
    ∃ cs tail, cs.length = k ∧ zhaoSpine cs tail = t := by
  induction k generalizing t with
  | zero => exact ⟨[],t,rfl,rfl⟩
  | succ k ih =>
    cases t with
    | nil => simp [zhaoFirstTreeDescents] at bound
    | node u a b =>
      cases u
      cases k with
      | zero => exact ⟨[b],a,rfl,rfl⟩
      | succ q =>
        simp only [zhaoFirstTreeDescents,List.take_succ_cons,Nat.add_sub_cancel,
          List.replicate_succ,List.cons.injEq,decide_eq_true_eq] at leading
        obtain ⟨nonempty,hp⟩ := leading
        have hbound : q+1 ≤ (zhaoFirstTreeDescents a).length := by
          by_contra! hh
          rcases zhaoFirstBits_last a with h | ⟨ini,hini⟩
          · exact nonempty ((zhaoFirstBits_nil a).mp h)
          · have hl : ini.length < q := by
              rw [hini] at hh
              simp only [List.length_append,List.length_singleton] at hh
              omega
            have hab : (zhaoFirstTreeDescents a ++ zhaoFirstTreeDescents b)[ini.length]? =
                some false := by
              rw [hini,List.append_assoc,List.getElem?_append_right (by omega)]
              simp
            have e := congrArg (fun bits : List Bool => bits[ini.length]?) hp
            simp only [List.getElem?_take,hl,ite_true,hab,List.getElem?_replicate] at e
            simp at e
        have before : (zhaoFirstTreeDescents a).take (q+1-1) =
            List.replicate (q+1-1) true := by
          simp only [Nat.add_sub_cancel]
          simpa only [List.take_append_of_le_length (by omega : q ≤ (zhaoFirstTreeDescents a).length)] using hp
        obtain ⟨cs,tail,hcs,hsp⟩ := ih a hbound before
        exact ⟨b :: cs,tail,by simp [hcs],by simp [zhaoSpine,hsp]⟩

theorem zhaoSpine_unique {xs ys : List ZhaoTree} {a b : ZhaoTree}
    (length : xs.length = ys.length) (he : zhaoSpine xs a = zhaoSpine ys b) : xs = ys ∧ a = b := by
  induction xs generalizing ys with
  | nil =>
    have h : ys = [] := List.length_eq_zero_iff.mp length.symm
    subst ys
    exact ⟨rfl,he⟩
  | cons x xs ih =>
    cases ys with
    | nil => simp at length
    | cons y ys =>
      change BinaryTree.node () (zhaoSpine xs a) x =
        BinaryTree.node () (zhaoSpine ys b) y at he
      obtain ⟨_,e₁,e₂⟩ := BinaryTree.node.inj he
      obtain ⟨rfl,rfl⟩ := ih (by simpa using length) e₁
      exact ⟨congrArg (· :: xs) e₂,rfl⟩

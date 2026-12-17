import AvoidDecomposition

def zhaoTreeWord (off : ℕ) : BinaryTree Unit → List ℕ
  | .nil => []
  | .node () l r => zhaoTreeWord off l ++
      (off + l.numNodes + r.numNodes) :: zhaoTreeWord (off + l.numNodes) r

theorem zhaoTreeWord_perm (tree : BinaryTree Unit) (off : ℕ) :
    (zhaoTreeWord off tree).Perm (List.range' off tree.numNodes) := by
  induction tree using BinaryTree.unitRecOn generalizing off with
  | base => exact List.Perm.refl _
  | ind l r ihl ihr =>
    let m := l.numNodes
    let n := r.numNodes
    let root := off + m + n
    change (zhaoTreeWord off l ++ root :: zhaoTreeWord (off + m) r).Perm
      (List.range' off (m+n+1))
    rw [List.range'_1_concat, show off + (m+n) = root by dsimp [root]; omega]
    have split := (ihl off).append (ihr (off+m))
    rw [List.range'_append_1] at split
    have last : (root :: List.range' off (m+n)).Perm (List.range' off (m+n) ++ [root]) := by
      simpa only [List.append_nil] using
        (List.perm_middle (l₁ := List.range' off (m+n)) (l₂ := []) (a := root)).symm
    exact List.perm_middle.trans ((split.cons root).trans last)

theorem zhaoTreeWord_length (tree : BinaryTree Unit) (off : ℕ) :
    (zhaoTreeWord off tree).length = tree.numNodes := by
  simpa using (zhaoTreeWord_perm tree off).length_eq

theorem zhaoTreeWord_avoid (tree : BinaryTree Unit) (off : ℕ) :
    zhaoAvoid231 (zhaoTreeWord off tree) := by
  induction tree using BinaryTree.unitRecOn generalizing off with
  | base =>
    rintro ⟨a,b,c,h,_,_⟩
    simp [zhaoTreeWord] at h
  | ind l r ihl ihr =>
    change zhaoAvoid231 (zhaoTreeWord off l ++
      (off + l.numNodes + r.numNodes) :: zhaoTreeWord (off+l.numNodes) r)
    have memL (a : ℕ) (ha : a ∈ zhaoTreeWord off l) : off ≤ a ∧ a < off + l.numNodes := by
      obtain ⟨i, hi, he⟩ := List.mem_range'.mp ((zhaoTreeWord_perm l off).mem_iff.mp ha)
      omega
    have memR (b : ℕ) (hb : b ∈ zhaoTreeWord (off+l.numNodes) r) :
        off + l.numNodes ≤ b ∧ b < off + l.numNodes + r.numNodes := by
      obtain ⟨i, hi, he⟩ := List.mem_range'.mp ((zhaoTreeWord_perm r (off+l.numNodes)).mem_iff.mp hb)
      omega
    apply zhaoAvoid_join _ _ _ (ihl _) (ihr _)
    · intro a ha
      have := (memL a ha).2
      omega
    · exact fun b hb => (memR b hb).2
    · intro a ha b hb
      exact (memL a ha).2.trans_le (memR b hb).1

theorem zhaoTreeWord_exists (n : ℕ) (off : ℕ) (word : List ℕ)
    (perm : word.Perm (List.range' off n)) (avoid : zhaoAvoid231 word) :
    ∃ tree : BinaryTree Unit, tree.numNodes = n ∧ zhaoTreeWord off tree = word := by
  induction n using Nat.strong_induction_on generalizing off word with
  | h n ih =>
    cases n with
    | zero =>
      have hn : word = [] := by simpa using perm
      exact ⟨.nil, rfl, hn.symm⟩
    | succ n =>
      have hroot : off + n ∈ word := perm.mem_iff.mpr (by rw [List.range'_1_concat]; simp)
      obtain ⟨l, r, rfl⟩ := List.mem_iff_append.mp hroot
      have hnil : (l ++ r).Perm (List.range' off n) := by
        rw [List.range'_1_concat] at perm
        apply List.Perm.cons_inv (a := off+n)
        have last : (List.range' off n ++ [off+n]).Perm ((off+n) :: List.range' off n) := by
          simpa only [List.append_nil] using
            (List.perm_middle (l₁ := List.range' off n) (l₂ := []) (a := off+n))
        exact List.perm_middle.symm.trans (perm.trans last)
      have distinct := perm.nodup_iff.mpr (List.nodup_range' 1 (by decide))
      have hl : ∀ a ∈ l, a < off + n := by
        intro a ha
        have hm := List.mem_range'.mp (hnil.mem_iff.mp (List.mem_append_left _ ha))
        simp at hm
        omega
      have cross := zhaoAvoid_root_cross l r (off+n) hl distinct avoid
      obtain ⟨pl, pr⟩ := zhaoSplit_interval l r off n hnil cross
      have len : l.length+r.length=n := by simpa using hnil.length_eq
      have avl := zhaoAvoid_sublist (List.sublist_append_left l ((off+n)::r)) avoid
      have avr := zhaoAvoid_sublist ((List.sublist_cons_self _ _).trans
        (List.sublist_append_right l ((off+n)::r))) avoid
      obtain ⟨ltree, hl, hleft⟩ := ih l.length (by omega) off l pl avl
      obtain ⟨rtree, hr, hright⟩ := ih r.length (by omega) (off+l.length) r pr avr
      refine ⟨.node () ltree rtree, ?_, ?_⟩
      · change ltree.numNodes+rtree.numNodes+1 = n+1
        omega
      · simp only [zhaoTreeWord, hl, hr, hleft, hright]
        rw [Nat.add_assoc, len]

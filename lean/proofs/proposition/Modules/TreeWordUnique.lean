import CatalanTreeWords

open Function

theorem zhaoTreeWord_root_index (off : ℕ) (left right : BinaryTree Unit) :
    (zhaoTreeWord off (.node () left right)).idxOf (off+left.numNodes+right.numNodes) =
      left.numNodes := by
  let root := off + left.numNodes + right.numNodes
  have hnm : root ∉ zhaoTreeWord off left := by
    intro hm
    obtain ⟨i, hi, he⟩ := List.mem_range'.mp ((zhaoTreeWord_perm left off).mem_iff.mp hm)
    dsimp [root] at he
    omega
  change (zhaoTreeWord off left ++ root :: zhaoTreeWord (off+left.numNodes) right).idxOf root = _
  rw [List.idxOf_append_of_notMem hnm]
  simp [zhaoTreeWord_length]

theorem zhaoTreeWord_injective (off : ℕ) : Injective (zhaoTreeWord off) := by
  intro left
  induction left using BinaryTree.unitRecOn generalizing off with
  | base =>
    intro t h
    cases t with
    | nil => rfl
    | node _ l r =>
      have he := congrArg List.length h
      simp [zhaoTreeWord_length, BinaryTree.numNodes] at he
  | ind ll lr ihl ihr =>
    intro t h
    cases t with
    | nil =>
      have he := congrArg List.length h
      simp [zhaoTreeWord_length, BinaryTree.numNodes] at he
    | node val rl rr =>
      cases val
      have total := congrArg List.length h
      simp only [zhaoTreeWord_length, BinaryTree.numNodes] at total
      have root : off+ll.numNodes+lr.numNodes = off+rl.numNodes+rr.numNodes := by omega
      have leftCount : ll.numNodes = rl.numNodes := by
        rw [← zhaoTreeWord_root_index off ll lr, h, root, zhaoTreeWord_root_index]
      change zhaoTreeWord off ll ++ (off+ll.numNodes+lr.numNodes) ::
        zhaoTreeWord (off+ll.numNodes) lr = zhaoTreeWord off rl ++
        (off+rl.numNodes+rr.numNodes) :: zhaoTreeWord (off+rl.numNodes) rr at h
      have hl := congrArg (List.take ll.numNodes) h
      rw [← zhaoTreeWord_length ll off, List.take_left, zhaoTreeWord_length ll off,
        leftCount, ← zhaoTreeWord_length rl off, List.take_left] at hl
      have hr := congrArg (List.drop ll.numNodes) h
      rw [← zhaoTreeWord_length ll off, List.drop_left, zhaoTreeWord_length ll off,
        leftCount, ← zhaoTreeWord_length rl off, List.drop_left] at hr
      have he := (List.cons.inj hr).2
      rw [zhaoTreeWord_length] at he
      rw [ihl _ hl, ihr _ he]

import DecoratedBlocks

abbrev ZhaoTree := BinaryTree Unit

def zhaoInorderDescents : ZhaoTree → List Bool
  | .nil => []
  | .node _ l r => zhaoInorderDescents l ++ (decide (r ≠ .nil)) :: zhaoInorderDescents r

/-- Remove the first inorder vertex, retaining its right subtree and its left-spine ancestors. -/
def zhaoFirstSplit : ZhaoTree → Option (ZhaoTree × ZhaoTree)
  | .nil => none
  | .node _ l r =>
    match zhaoFirstSplit l with
    | none => some (r,.nil)
    | some (a,b) => some (a,.node () b r)

def zhaoFirstMerge (a : ZhaoTree) : ZhaoTree → ZhaoTree
  | .nil => .node () .nil a
  | .node _ l r => .node () (zhaoFirstMerge a l) r

theorem zhaoFirstSplit_none (t : ZhaoTree) : zhaoFirstSplit t = none ↔ t = .nil := by
  cases t with
  | nil => simp [zhaoFirstSplit]
  | node u l r =>
    cases e : zhaoFirstSplit l <;> simp [zhaoFirstSplit,e]

theorem zhaoFirstSplit_merge (a b : ZhaoTree) :
    zhaoFirstSplit (zhaoFirstMerge a b) = some (a,b) := by
  induction b with
  | nil => rfl
  | node u l r ih => cases u; simp [zhaoFirstMerge,zhaoFirstSplit,ih]

theorem zhaoFirstMerge_split {t a b : ZhaoTree} (eqn : zhaoFirstSplit t = some (a,b)) :
    zhaoFirstMerge a b = t := by
  induction t generalizing a b with
  | nil => simp [zhaoFirstSplit] at eqn
  | node u l r ih =>
    cases u
    cases h : zhaoFirstSplit l with
    | none =>
      have eqn : some (r,.nil) = some (a,b) := by simpa [zhaoFirstSplit,h] using eqn
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eqn)
      rw [(zhaoFirstSplit_none l).mp h]
      rfl
    | some p =>
      obtain ⟨c,d⟩ := p
      have eqn : some (c,.node () d r) = some (a,b) := by
        simpa [zhaoFirstSplit,h] using eqn
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eqn)
      simp [zhaoFirstMerge,ih h]

theorem zhaoFirstMerge_size (a b : ZhaoTree) :
    (zhaoFirstMerge a b).numNodes = a.numNodes + b.numNodes + 1 := by
  induction b with
  | nil => simp [zhaoFirstMerge]
  | node u l r ih =>
    simp only [zhaoFirstMerge,BinaryTree.numNodes,ih]
    omega

theorem zhaoFirstMerge_bits (a b : ZhaoTree) :
    zhaoInorderDescents (zhaoFirstMerge a b) =
      decide (a ≠ .nil) :: (zhaoInorderDescents a ++ zhaoInorderDescents b) := by
  induction b with
  | nil => simp [zhaoFirstMerge,zhaoInorderDescents]
  | node u l r ih =>
    simp [zhaoFirstMerge,zhaoInorderDescents,ih,List.append_assoc]

/-- The two children give the rest of the first run and the word after that run. -/
def zhaoFromFirstTree : ZhaoTree → ZhaoTree
  | .nil => .nil
  | .node _ a b => zhaoFirstMerge (zhaoFromFirstTree a) (zhaoFromFirstTree b)

theorem zhaoFromFirstTree_size (t : ZhaoTree) :
    (zhaoFromFirstTree t).numNodes = t.numNodes := by
  induction t with
  | nil => rfl
  | node u l r ihl ihr => simp [zhaoFromFirstTree,zhaoFirstMerge_size,ihl,ihr]

theorem zhaoFromFirstTree_nil (t : ZhaoTree) : zhaoFromFirstTree t = .nil ↔ t = .nil := by
  cases t with
  | nil => simp [zhaoFromFirstTree]
  | node u l r =>
    have h := zhaoFromFirstTree_size (.node u l r)
    simp only [BinaryTree.numNodes] at h
    constructor
    · intro e
      rw [e] at h
      simp at h
    · simp

def zhaoFirstTreeDescents : ZhaoTree → List Bool
  | .nil => []
  | .node _ a b => decide (a ≠ .nil) :: (zhaoFirstTreeDescents a ++ zhaoFirstTreeDescents b)

theorem zhaoFromFirstTree_bits (t : ZhaoTree) :
    zhaoInorderDescents (zhaoFromFirstTree t) = zhaoFirstTreeDescents t := by
  induction t with
  | nil => rfl
  | node u l r ihl ihr =>
    simp [zhaoFromFirstTree,zhaoFirstMerge_bits,zhaoFirstTreeDescents,ihl,ihr,zhaoFromFirstTree_nil]

theorem zhaoFromFirstTree_bijective : Function.Bijective zhaoFromFirstTree := by
  constructor
  · intro t s
    induction t generalizing s with
    | nil => intro e; exact ((zhaoFromFirstTree_nil s).mp e.symm).symm
    | node u a b iha ihb =>
      cases u
      cases s with
      | nil => intro e; have h := (zhaoFromFirstTree_nil (.node () a b)).mp e; simp at h
      | node v c d =>
        cases v
        intro h
        have h' := congrArg zhaoFirstSplit h
        simp only [zhaoFromFirstTree,zhaoFirstSplit_merge,Option.some.injEq,Prod.mk.injEq] at h'
        rw [iha h'.1, ihb h'.2]
  · intro t
    generalize ht : t.numNodes = n
    induction n using Nat.strong_induction_on generalizing t with
    | h n ih =>
      cases eqn : zhaoFirstSplit t with
      | none => exact ⟨.nil, ((zhaoFirstSplit_none t).mp eqn).symm⟩
      | some p =>
        obtain ⟨a,b⟩ := p
        have hmerge := zhaoFirstMerge_split eqn
        have sz := zhaoFirstMerge_size a b
        rw [hmerge,ht] at sz
        obtain ⟨c,hc⟩ := ih a.numNodes (by omega) a rfl
        obtain ⟨d,hd⟩ := ih b.numNodes (by omega) b rfl
        exact ⟨.node () c d, by simp [zhaoFromFirstTree,hc,hd,hmerge]⟩

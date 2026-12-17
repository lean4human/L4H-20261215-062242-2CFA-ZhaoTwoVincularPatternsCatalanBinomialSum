import FirstTree

def zhaoDescentBits : List ℕ → List Bool
  | [] => []
  | [_] => [false]
  | a :: b :: rest => decide (b < a) :: zhaoDescentBits (b :: rest)

theorem zhaoDescentBits_length (w : List ℕ) : (zhaoDescentBits w).length = w.length := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases w with
    | nil => rfl
    | cons b bs => simp [zhaoDescentBits,ih]

theorem zhaoDescentBits_ascAppend (u v : List ℕ)
    (ascending : ∀ a ∈ u, ∀ b ∈ v, a < b) :
    zhaoDescentBits (u ++ v) = zhaoDescentBits u ++ zhaoDescentBits v := by
  induction u with
  | nil => rfl
  | cons a as ih =>
    cases as with
    | nil =>
      cases v with
      | nil => rfl
      | cons b bs =>
        have h := ascending a (by simp) b (by simp)
        simp [zhaoDescentBits, not_lt_of_ge h.le]
    | cons b bs =>
      have h := ih (fun x hx => ascending x (List.mem_cons_of_mem _ hx))
      simp only [List.cons_append,zhaoDescentBits] at ⊢
      exact congrArg (_ :: ·) h

theorem zhaoDescentBits_cons_max (a : ℕ) (w : List ℕ) (upper : ∀ b ∈ w, b < a) :
    zhaoDescentBits (a :: w) = decide (w ≠ []) :: zhaoDescentBits w := by
  cases w with
  | nil => rfl
  | cons b bs => simp [zhaoDescentBits,upper b (by simp)]

theorem zhaoTreeWord_bits (t : ZhaoTree) (off : ℕ) :
    zhaoDescentBits (zhaoTreeWord off t) = zhaoInorderDescents t := by
  induction t using BinaryTree.unitRecOn generalizing off with
  | base => rfl
  | ind l r ihl ihr =>
    simp only [zhaoTreeWord,zhaoInorderDescents]
    have hl (a : ℕ) (ha : a ∈ zhaoTreeWord off l) : a < off + l.numNodes :=
      (List.mem_range'_1.mp ((zhaoTreeWord_perm l off).mem_iff.mp ha)).2
    have hr (a : ℕ) (ha : a ∈ zhaoTreeWord (off+l.numNodes) r) :
        off + l.numNodes ≤ a ∧ a < off + l.numNodes + r.numNodes :=
      List.mem_range'_1.mp ((zhaoTreeWord_perm r (off+l.numNodes)).mem_iff.mp ha)
    rw [zhaoDescentBits_ascAppend, zhaoDescentBits_cons_max, ihl, ihr]
    · have e : zhaoTreeWord (off+l.numNodes) r = [] ↔ r = .nil := by
        constructor
        · intro he
          have len := zhaoTreeWord_length r (off+l.numNodes)
          rw [he] at len
          cases r with
          | nil => rfl
          | node => simp at len
        · rintro rfl
          rfl
      simp [e]
    · exact fun a ha => (hr a ha).2
    · intro a ha b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact (hl a ha).trans_le (Nat.le_add_right _ _)
      · exact (hl a ha).trans_le (hr b hb).1

theorem zhaoDescentBits_drop (u v : List ℕ) :
    (zhaoDescentBits (u ++ v)).drop u.length = zhaoDescentBits v := by
  induction u with
  | nil => rfl
  | cons a as ih =>
    cases as with
    | nil => cases v <;> rfl
    | cons b bs => exact ih

theorem zhaoDescentBits_prefix (u v : List ℕ) :
    (zhaoDescentBits (u ++ v)).take (u.length-1) = (zhaoDescentBits u).dropLast := by
  induction u with
  | nil => rfl
  | cons a as ih =>
    cases as with
    | nil => rfl
    | cons b bs =>
      have hn : zhaoDescentBits (b :: bs) ≠ [] := by
        intro h
        have ln := zhaoDescentBits_length (b :: bs)
        simp [h] at ln
      simp only [List.cons_append,zhaoDescentBits,List.length_cons,Nat.add_sub_cancel,
        List.take_succ_cons,List.dropLast_cons_of_ne_nil hn]
      exact congrArg (_ :: ·) ih

theorem zhaoDescentBits_dropLast_desc (u : List ℕ) :
    (zhaoDescentBits u).dropLast = List.replicate (u.length-1) true ↔
      u.Pairwise (· > ·) := by
  induction u with
  | nil => simp [zhaoDescentBits]
  | cons a as ih =>
    cases as with
    | nil => simp [zhaoDescentBits]
    | cons b bs =>
      have hn : zhaoDescentBits (b :: bs) ≠ [] := by
        intro h
        have ln := zhaoDescentBits_length (b :: bs)
        simp [h] at ln
      simp only [List.length_cons,Nat.add_sub_cancel,List.replicate_succ,
        zhaoDescentBits,List.dropLast_cons_of_ne_nil hn,List.cons.injEq,
        decide_eq_true_eq]
      change b < a ∧ (zhaoDescentBits (b :: bs)).dropLast =
          List.replicate ((b :: bs).length-1) true ↔ _
      rw [ih]
      constructor
      · rintro ⟨lt,tail⟩
        apply List.pairwise_cons.mpr
        refine ⟨?_,tail⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact lt
        · exact ((List.pairwise_cons.mp tail).1 _ hx).trans lt
      · intro h
        exact ⟨(List.pairwise_cons.mp h).1 b (by simp),(List.pairwise_cons.mp h).2⟩

/-- A list of descending blocks uses these lengths to cut a descent bit string. -/
def zhaoLayout : List ZhaoTree → List Bool → Prop
  | [], bits => bits = []
  | t :: ts, bits =>
    t.numNodes ≤ bits.length ∧
      bits.take (t.numNodes-1) = List.replicate (t.numNodes-1) true ∧
      zhaoLayout ts (bits.drop t.numNodes)

theorem zhaoLayout_concat (ps : List ZhaoDecoratedBlock)
    (sizes : ∀ p ∈ ps, p.1.length = p.2.numNodes) :
    zhaoLayout (ps.map Prod.snd) (zhaoDescentBits (ps.map Prod.fst).flatten) ↔
      ∀ p ∈ ps, p.1.Pairwise (· > ·) := by
  induction ps with
  | nil => simp [zhaoLayout,zhaoDescentBits]
  | cons p ps ih =>
    obtain ⟨u,t⟩ := p
    have hu := sizes (u,t) (by simp)
    have ht := ih (fun p hp => sizes p (List.mem_cons_of_mem _ hp))
    change zhaoLayout (t :: ps.map Prod.snd)
        (zhaoDescentBits (u ++ (ps.map Prod.fst).flatten)) ↔ _
    simp only [zhaoLayout,← hu,zhaoDescentBits_length,List.length_append,Nat.le_add_right,
      true_and,zhaoDescentBits_prefix,zhaoDescentBits_drop,zhaoDescentBits_dropLast_desc,ht]
    constructor
    · rintro ⟨head,tail⟩ p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact head
      · exact tail p hp
    · intro h
      exact ⟨h (u,t) (by simp),fun p hp => h p (List.mem_cons_of_mem _ hp)⟩

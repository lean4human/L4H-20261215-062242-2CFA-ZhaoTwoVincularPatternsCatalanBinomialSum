import Blocks

theorem zhaoMonotonePush_perm (x : ℕ) (stack : List ℕ) :
    ((zhaoMonotonePush x stack).2 ++ (zhaoMonotonePush x stack).1).Perm (x :: stack) := by
  induction stack with
  | nil => rfl
  | cons a as ih =>
    by_cases h : x < a
    · simp only [zhaoMonotonePush, ite_eq_left h, List.cons_append]
      exact (ih.cons _).trans (List.Perm.swap _ _ _)
    · simp [zhaoMonotonePush, h]

theorem zhaoMonotoneSortState_perm (input stack : List ℕ) :
    ((zhaoMonotoneSortState input stack).2 ++
      (zhaoMonotoneSortState input stack).1).Perm (input ++ stack) := by
  induction input generalizing stack with
  | nil => rfl
  | cons x xs ih =>
    let p := zhaoMonotonePush x stack
    let s := zhaoMonotoneSortState xs p.1
    change ((p.2 ++ s.2) ++ s.1).Perm ((x :: xs) ++ stack)
    rw [List.append_assoc]
    have h1 : (p.2 ++ (s.2 ++ s.1)).Perm (p.2 ++ (xs ++ p.1)) := (ih _).append_left _
    have h2 : (p.2 ++ (xs ++ p.1)).Perm (xs ++ (p.2 ++ p.1)) := by
      simpa only [List.append_assoc] using
        (List.perm_append_comm (l₁ := p.2) (l₂ := xs)).append_right p.1
    have h3 : (xs ++ (p.2 ++ p.1)).Perm (xs ++ x :: stack) :=
      (zhaoMonotonePush_perm x stack).append_left _
    have h4 : (xs ++ x :: stack).Perm ((x :: xs) ++ stack) := by
      exact List.perm_middle
    exact h1.trans (h2.trans (h3.trans h4))

theorem zhaoMonotoneSort_perm (input : List ℕ) : (zhaoMonotoneSort input).Perm input := by
  simpa only [zhaoMonotoneSort, List.append_nil] using zhaoMonotoneSortState_perm input []

theorem zhaoMonotonePush_under (x m : ℕ) (low : List ℕ) (hm : m ≤ x) :
    zhaoMonotonePush x (low ++ [m]) =
      ((zhaoMonotonePush x low).1 ++ [m], (zhaoMonotonePush x low).2) := by
  induction low with
  | nil => simp [zhaoMonotonePush, Nat.not_lt_of_ge hm]
  | cons a as ih => by_cases h : x < a <;> simp [zhaoMonotonePush, h, ih]

theorem zhaoMonotoneSortState_under (input low : List ℕ) (m : ℕ) (hm : ∀ a ∈ input, m ≤ a) :
    zhaoMonotoneSortState input (low ++ [m]) =
      ((zhaoMonotoneSortState input low).1 ++ [m], (zhaoMonotoneSortState input low).2) := by
  induction input generalizing low with
  | nil => rfl
  | cons a as ih =>
    simp only [zhaoMonotoneSortState, zhaoMonotonePush_under a m low (hm a (by simp))]
    rw [ih _ (fun b hb => hm b (List.mem_cons_of_mem _ hb))]

theorem zhaoMonotonePush_min (x : ℕ) (stack : List ℕ) (hx : ∀ a ∈ stack, x < a) :
    zhaoMonotonePush x stack = ([x], stack) := by
  induction stack with
  | nil => rfl
  | cons a as ih =>
    simp [zhaoMonotonePush, hx a (by simp), ih (fun b hb => hx b (List.mem_cons_of_mem _ hb))]

theorem zhaoMonotoneSortState_append (l r stack : List ℕ) :
    zhaoMonotoneSortState (l ++ r) stack =
      ((zhaoMonotoneSortState r (zhaoMonotoneSortState l stack).1).1,
       (zhaoMonotoneSortState l stack).2 ++ (zhaoMonotoneSortState r
         (zhaoMonotoneSortState l stack).1).2) := by
  induction l generalizing stack with
  | nil => rfl
  | cons a as ih =>
    simp only [List.cons_append, zhaoMonotoneSortState]
    rw [ih]
    simp only [List.append_assoc]

theorem zhaoMonotoneSort_split_min (l r : List ℕ) (m : ℕ)
    (hl : ∀ a ∈ l, m < a) (hr : ∀ a ∈ r, m < a) :
    zhaoMonotoneSort (l ++ m :: r) = zhaoMonotoneSort l ++ zhaoMonotoneSort r ++ [m] := by
  have hm : ∀ a ∈ (zhaoMonotoneSortState l []).1, m < a := by
    intro a ha
    apply hl a
    exact (zhaoMonotoneSort_perm l).mem_iff.mp (List.mem_append_right _ ha)
  simp only [zhaoMonotoneSort, zhaoMonotoneSortState_append, zhaoMonotoneSortState,
    zhaoMonotonePush_min m _ hm]
  have hh := zhaoMonotoneSortState_under r [] m (fun a ha => (hr a ha).le)
  rw [List.nil_append] at hh
  rw [hh]
  simp only [List.append_assoc]

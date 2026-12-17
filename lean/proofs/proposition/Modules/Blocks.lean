import Target

abbrev zhaoPair2a := zhaoA007317Pair2BlocksThreeTwelve
abbrev zhaoPair2b := zhaoA007317Pair2BlocksTwelveThree
abbrev zhaoPair2push := zhaoA007317Pair2PushGreedily
abbrev zhaoPair2sort := zhaoA007317Pair2StackSort

def zhaoMonotonePush (x : ℕ) : List ℕ → List ℕ × List ℕ
  | [] => ([x], [])
  | a :: as =>
    if x < a then
      let (s, out) := zhaoMonotonePush x as
      (s, a :: out)
    else (x :: a :: as, [])

def zhaoMonotoneSortState : List ℕ → List ℕ → List ℕ × List ℕ
  | [], stack => (stack, [])
  | x :: xs, stack =>
    let (s, out) := zhaoMonotonePush x stack
    let (final, rest) := zhaoMonotoneSortState xs s
    (final, out ++ rest)

def zhaoMonotoneSort (input : List ℕ) : List ℕ :=
  let (stack, emitted) := zhaoMonotoneSortState input []
  emitted ++ stack

theorem zhaoPair2a_cons₂ (x a b : ℕ) (bs : List ℕ) :
    zhaoPair2a x (a :: b :: bs) = (decide (a < b ∧ b < x) || zhaoPair2a x (b :: bs)) := by
  simp [zhaoA007317Pair2BlocksThreeTwelve]

theorem zhaoPair2a_descending (x : ℕ) (stack : List ℕ)
    (desc : stack.Pairwise (· ≥ ·)) : zhaoPair2a x stack = false := by
  induction stack with
  | nil => rfl
  | cons a as ih =>
    cases as with
    | nil => rfl
    | cons b bs =>
      have h := (List.pairwise_cons.mp desc).1 b (by simp)
      have h' : ¬a < b := by omega
      rw [zhaoPair2a_cons₂, ih (List.pairwise_cons.mp desc).2]
      simp [h']

theorem zhaoPair2a_under_max (x m : ℕ) (low high : List ℕ) (lt : x < m)
    (dl : low.Pairwise (· ≥ ·)) (dh : (m :: high).Pairwise (· ≥ ·)) :
    zhaoPair2a x (low ++ m :: high) = false := by
  induction low with
  | nil => exact zhaoPair2a_descending _ _ dh
  | cons a as ih =>
    cases as with
    | nil =>
      simp only [List.cons_append, List.nil_append, zhaoPair2a_cons₂,
        zhaoPair2a_descending x _ dh]
      simp [show ¬ m < x by omega]
    | cons b bs =>
      have h := (List.pairwise_cons.mp dl).1 b (by simp)
      have h' : ¬a < b := by omega
      rw [List.cons_append, List.cons_append, zhaoPair2a_cons₂]
      change (_ || zhaoPair2a x ((b :: bs) ++ m :: high)) = false
      rw [ih (List.pairwise_cons.mp dl).2]
      simp [h']

theorem zhaoPair2push_under_max (x m : ℕ) (low high : List ℕ) (lt : x < m)
    (dl : low.Pairwise (· ≥ ·)) (dh : (m :: high).Pairwise (· ≥ ·))
    (bl : ∀ a ∈ low, a < m) :
    zhaoPair2push x (low ++ m :: high) =
      ((zhaoMonotonePush x low).1 ++ m :: high, (zhaoMonotonePush x low).2) := by
  induction low with
  | nil =>
    have ha := zhaoPair2a_descending x (m :: high) dh
    have hb : ¬∃ a ∈ high, m < a := by
      rintro ⟨a,hm,hlt⟩
      have := (List.pairwise_cons.mp dh).1 a hm
      omega
    simp [zhaoMonotonePush, zhaoA007317Pair2PushGreedily,
      zhaoA007317Pair2BlocksTwelveThree, ha, hb]
  | cons a as ih =>
    have ha := zhaoPair2a_under_max x m (a :: as) high lt dl dh
    have hAny : (as ++ m :: high).any (fun b => decide (a < b)) = true := by
      exact List.any_eq_true.mpr ⟨m, by simp, decide_eq_true (bl a (by simp))⟩
    have tailHi : ∀ b ∈ as, b < m := fun b hb => bl b (List.mem_cons_of_mem _ hb)
    have hrec := ih (List.pairwise_cons.mp dl).2 tailHi
    rw [List.cons_append] at ha ⊢
    by_cases h : x < a <;>
      simp [zhaoA007317Pair2PushGreedily,zhaoA007317Pair2BlocksTwelveThree,
        zhaoMonotonePush, hAny, hrec, ha, h]

theorem zhaoPair2a_above_max (x m : ℕ) (a : ℕ) (as high : List ℕ) (mx : m < x)
    (upper : ∀ b ∈ a :: as, b < m) :
    zhaoPair2a x ((a :: as) ++ m :: high) = true := by
  induction as generalizing a with
  | nil =>
    simp only [List.cons_append, List.nil_append, zhaoPair2a_cons₂]
    simp [upper a (by simp), mx]
  | cons b bs ih =>
    simp only [List.cons_append, zhaoPair2a_cons₂]
    have ht := ih b (fun c hc => upper c (List.mem_cons_of_mem _ hc))
    change (_ || zhaoPair2a x ((b :: bs) ++ m :: high)) = true
    rw [ht, Bool.or_true]

theorem zhaoPair2push_above_max (x m : ℕ) (low high : List ℕ) (mx : m < x)
    (dh : (m :: high).Pairwise (· ≥ ·)) (upper : ∀ b ∈ low, b < m) :
    zhaoPair2push x (low ++ m :: high) = (x :: m :: high, low) := by
  induction low with
  | nil =>
    have ha := zhaoPair2a_descending x (m :: high) dh
    simp [zhaoA007317Pair2PushGreedily, zhaoA007317Pair2BlocksTwelveThree, ha,
      show ¬ x < m by omega]
  | cons a as ih =>
    have ha := zhaoPair2a_above_max x m a as high mx upper
    have ht := ih (fun b hb => upper b (List.mem_cons_of_mem _ hb))
    rw [List.cons_append] at ha ⊢
    simp [zhaoA007317Pair2PushGreedily, ha, ht]

theorem zhaoMonotonePush_bounded (x m : ℕ) (stack : List ℕ) (xm : x < m)
    (desc : stack.Pairwise (· ≥ ·)) (upper : ∀ b ∈ stack, b < m) :
    (zhaoMonotonePush x stack).1.Pairwise (· ≥ ·) ∧
      (∀ b ∈ (zhaoMonotonePush x stack).1, b < m) := by
  induction stack with
  | nil => simpa [zhaoMonotonePush] using xm
  | cons a as ih =>
    have hs := List.pairwise_cons.mp desc
    have ha := upper a (by simp)
    have hu : ∀ b ∈ as, b < m := fun b hb => upper b (List.mem_cons_of_mem _ hb)
    by_cases h : x < a
    · simpa [zhaoMonotonePush, h] using ih hs.2 hu
    · rw [zhaoMonotonePush, ite_eq_right h]
      refine ⟨List.pairwise_cons.mpr ⟨?_, desc⟩, ?_⟩
      · intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · omega
        · exact (hs.1 b hb).trans (Nat.le_of_not_gt h)
      · intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · exact xm
        · exact upper b hb

theorem zhaoPair2sort_with_max (input low high : List ℕ) (m : ℕ)
    (hi : ∀ b ∈ input, b < m)
    (dl : low.Pairwise (· ≥ ·)) (dh : (m :: high).Pairwise (· ≥ ·))
    (bl : ∀ b ∈ low, b < m) :
    zhaoPair2sort input (low ++ m :: high) =
      (zhaoMonotoneSortState input low).2 ++
        (zhaoMonotoneSortState input low).1 ++ m :: high := by
  induction input generalizing low with
  | nil => rfl
  | cons x xs ih =>
    have xm := hi x (by simp)
    have rest : ∀ b ∈ xs, b < m := fun b hb => hi b (List.mem_cons_of_mem _ hb)
    obtain ⟨desc, upper⟩ := zhaoMonotonePush_bounded x m low xm dl bl
    have eqn : zhaoPair2sort (x :: xs) (low ++ m :: high) =
        (zhaoPair2push x (low ++ m :: high)).2 ++
          zhaoPair2sort xs (zhaoPair2push x (low ++ m :: high)).1 := by
      change zhaoA007317Pair2StackSort (x :: xs) (low ++ m :: high) = _
      rw [zhaoA007317Pair2StackSort]
    rw [eqn, zhaoPair2push_under_max x m low high xm dl dh bl, zhaoMonotoneSortState]
    simp only
    rw [ih _ rest desc upper]
    simp only [List.append_assoc]

theorem zhaoPair2sort_cons (x : ℕ) (input stack : List ℕ) :
    zhaoPair2sort (x :: input) stack =
      (zhaoPair2push x stack).2 ++ zhaoPair2sort input (zhaoPair2push x stack).1 := by
  change zhaoA007317Pair2StackSort (x :: input) stack = _
  rw [zhaoA007317Pair2StackSort]

theorem zhaoPair2sort_next_max (input low high : List ℕ) (x m : ℕ) (rest : List ℕ)
    (hi : ∀ b ∈ input, b < m)
    (dl : low.Pairwise (· ≥ ·)) (dh : (m :: high).Pairwise (· ≥ ·))
    (bl : ∀ b ∈ low, b < m) (mx : m < x) :
    zhaoPair2sort (input ++ x :: rest) (low ++ m :: high) =
      (zhaoMonotoneSortState input low).2 ++
        (zhaoMonotoneSortState input low).1 ++ zhaoPair2sort rest (x :: m :: high) := by
  induction input generalizing low with
  | nil =>
    rw [List.nil_append, zhaoPair2sort_cons, zhaoPair2push_above_max x m low high mx dh bl]
    rfl
  | cons a as ih =>
    have am := hi a (by simp)
    have ht : ∀ b ∈ as, b < m := fun b hb => hi b (List.mem_cons_of_mem _ hb)
    obtain ⟨desc, upper⟩ := zhaoMonotonePush_bounded a m low am dl bl
    rw [List.cons_append, zhaoPair2sort_cons, zhaoPair2push_under_max a m low high am dl dh bl,
      zhaoMonotoneSortState]
    simp only
    rw [ih _ ht desc upper]
    simp only [List.append_assoc]

def zhaoRecordWord (blocks : List (ℕ × List ℕ)) : List ℕ :=
  blocks.flatMap fun (m, block) => m :: block

def zhaoRecordOutput (blocks : List (ℕ × List ℕ)) : List ℕ :=
  blocks.flatMap fun (_, block) => zhaoMonotoneSort block

def zhaoRecordValues (blocks : List (ℕ × List ℕ)) : List ℕ := blocks.map Prod.fst

theorem zhaoPair2sort_records_aux (m : ℕ) (block high : List ℕ)
    (suffix : List (ℕ × List ℕ))
    (hi : (m :: high).Pairwise (· ≥ ·))
    (hb : ∀ a ∈ block, a < m)
    (hs : ((m, block) :: suffix).Pairwise (fun a b => a.1 < b.1))
    (bound : ∀ p ∈ suffix, ∀ a ∈ p.2, a < p.1) :
    zhaoPair2sort (block ++ zhaoRecordWord suffix) (m :: high) =
      zhaoMonotoneSort block ++ zhaoRecordOutput suffix ++
        (zhaoRecordValues suffix).reverse ++ m :: high := by
  induction suffix generalizing m block high with
  | nil =>
    have hh := zhaoPair2sort_with_max block [] high m hb (by simp) hi (by simp)
    simpa [zhaoRecordWord, zhaoRecordOutput, zhaoRecordValues, zhaoMonotoneSort,
      List.append_assoc] using hh
  | cons p suffix ih =>
    obtain ⟨x,bs⟩ := p
    have mx : m < x := (List.pairwise_cons.mp hs).1 (x,bs) (by simp)
    have hd : (x :: m :: high).Pairwise (· ≥ ·) := by
      refine List.pairwise_cons.mpr ⟨?_,hi⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact mx.le
      · exact ((List.pairwise_cons.mp hi).1 _ ha).trans mx.le
    have hbs := bound (x,bs) (by simp)
    have htl : ∀ p ∈ suffix, ∀ a ∈ p.2, a < p.1 :=
      fun p hp => bound p (List.mem_cons_of_mem _ hp)
    have eqn : zhaoRecordWord ((x, bs) :: suffix) = x :: (bs ++ zhaoRecordWord suffix) := rfl
    rw [eqn]
    have step := zhaoPair2sort_next_max block [] high x m (bs ++ zhaoRecordWord suffix) hb
      (by simp) hi (by simp) mx
    rw [List.nil_append] at step
    rw [step, ih x bs (m :: high) hd hbs (List.pairwise_cons.mp hs).2 htl]
    simp [zhaoRecordOutput, zhaoRecordValues, zhaoMonotoneSort, List.append_assoc]

theorem zhaoPair2sort_records (blocks : List (ℕ × List ℕ))
    (ascending : blocks.Pairwise (fun a b => a.1 < b.1))
    (bound : ∀ p ∈ blocks, ∀ a ∈ p.2, a < p.1) :
    zhaoPair2sort (zhaoRecordWord blocks) [] =
      zhaoRecordOutput blocks ++ (zhaoRecordValues blocks).reverse := by
  cases blocks with
  | nil => rfl
  | cons p bs =>
    obtain ⟨m,block⟩ := p
    change zhaoPair2sort (m :: (block ++ zhaoRecordWord bs)) [] = _
    rw [zhaoPair2sort_cons]
    change zhaoPair2sort (block ++ zhaoRecordWord bs) [m] = _
    rw [zhaoPair2sort_records_aux m block [] bs (by simp) (bound (m,block) (by simp)) ascending
      (fun p hp => bound p (List.mem_cons_of_mem _ hp))]
    simp [zhaoRecordOutput, zhaoRecordValues, List.append_assoc]

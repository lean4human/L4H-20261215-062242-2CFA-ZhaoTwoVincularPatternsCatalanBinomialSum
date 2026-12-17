import Monotone


def zhaoBad231 (word : List ℕ) : Prop :=
  ∃ a b c, [a, b, c].Sublist word ∧ a < b ∧ c < a

def zhaoAvoid231 (word : List ℕ) : Prop := ¬ zhaoBad231 word

theorem zhaoAfter_eq (a : ℕ) (word : List ℕ) :
    zhaoA007317Pair2Completes231 a word = true ↔
      ∃ b c, [b, c].Sublist word ∧ a < b ∧ c < a := by
  induction word with
  | nil => simp [zhaoA007317Pair2Completes231]
  | cons b word ih =>
    rw [zhaoA007317Pair2Completes231, Bool.or_eq_true, ih]
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
      List.sublist_cons_iff, List.cons.injEq]
    constructor <;> aesop

theorem zhaoContains_iff (word : List ℕ) :
    zhaoA007317Pair2Contains231 word = true ↔ zhaoBad231 word := by
  induction word with
  | nil => simp [zhaoA007317Pair2Contains231,zhaoBad231]
  | cons a word ih =>
    rw [zhaoA007317Pair2Contains231, Bool.or_eq_true, ih, zhaoAfter_eq]
    simp only [zhaoBad231, List.sublist_cons_iff, List.cons.injEq]
    constructor <;> aesop

theorem zhaoContains_false_iff (word : List ℕ) :
    zhaoA007317Pair2Contains231 word = false ↔ zhaoAvoid231 word := by
  rw [Bool.eq_false_iff]
  exact not_congr (zhaoContains_iff word)


theorem zhaoAvoid_sublist {xs ys : List ℕ} (h : xs.Sublist ys) (ha : zhaoAvoid231 ys) :
    zhaoAvoid231 xs := by
  rintro ⟨a,b,c,occ,ab,ca⟩
  exact ha ⟨a,b,c,occ.trans h,ab,ca⟩

theorem zhaoAvoid_of_descending {xs : List ℕ} (h : xs.Pairwise (· ≥ ·)) : zhaoAvoid231 xs := by
  rintro ⟨a,b,c,occ,ab,ca⟩
  have hd := h.sublist occ
  have ba := (List.pairwise_cons.mp hd).1 b (by simp)
  omega

theorem zhaoDescending_of_avoid_last_min (before : List ℕ) (m : ℕ)
    (min : ∀ a ∈ before, m < a) (good : zhaoAvoid231 (before ++ [m])) :
    before.Pairwise (· ≥ ·) := by
  induction before with
  | nil => simp
  | cons a as ih =>
    refine List.pairwise_cons.mpr ⟨?_, ?_⟩
    · intro b hb
      by_contra! hab
      apply good
      refine ⟨a,b,m,?_,hab,min a (by simp)⟩
      have hb' : [b].Sublist as := List.singleton_sublist.mpr hb
      exact (hb'.append (List.Sublist.refl [m])).cons_cons a
    · apply ih (fun b hb => min b (List.mem_cons_of_mem _ hb))
      exact zhaoAvoid_sublist (List.Sublist.cons a (List.Sublist.refl _)) good

theorem zhaoMonotoneSort_avoid_iff_desc (input : List ℕ) (unique : input.Nodup) :
    zhaoAvoid231 (zhaoMonotoneSort input) ↔ (zhaoMonotoneSort input).Pairwise (· ≥ ·) := by
  refine ⟨?_, zhaoAvoid_of_descending⟩
  intro good
  cases input with
  | nil => simp [zhaoMonotoneSort,zhaoMonotoneSortState]
  | cons a as =>
    have nonempty : (a :: as).toFinset.Nonempty := ⟨a, by simp⟩
    let m := (a :: as).toFinset.min' nonempty
    have hm : m ∈ a :: as := List.mem_toFinset.mp (Finset.min'_mem _ _)
    have minimum (x : ℕ) (h : x ∈ a :: as) : m ≤ x :=
      Finset.min'_le _ _ (List.mem_toFinset.mpr h)
    obtain ⟨u,v,hs⟩ := List.append_of_mem hm
    have nodup := hs ▸ unique
    have least (u0 : ℕ) (hu : u0 ∈ u ++ v) : m < u0 := by
      have hle : m ≤ u0 := minimum u0 (by
        rw [hs]
        rcases List.mem_append.mp hu with hh | hh
        · exact List.mem_append_left _ hh
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ hh))
      have hne : u0 ≠ m := by
        intro he
        subst u0
        rcases List.mem_append.mp hu with hh | hh
        · exact (List.nodup_append.mp nodup).2.2 m hh m (by simp) rfl
        · exact (List.nodup_cons.mp (List.nodup_append.mp nodup).2.1).1 hh
      exact lt_of_le_of_ne hle (Ne.symm hne)
    have hu (u0 : ℕ) (hu0 : u0 ∈ u) : m < u0 := least u0 (List.mem_append_left _ hu0)
    have hv (v0 : ℕ) (hv0 : v0 ∈ v) : m < v0 := least v0 (List.mem_append_right _ hv0)
    rw [hs,zhaoMonotoneSort_split_min u v m hu hv] at good ⊢
    have hlower : ∀ x ∈ zhaoMonotoneSort u ++ zhaoMonotoneSort v, m < x := by
      intro x hx
      rcases List.mem_append.mp hx with h | h
      · exact hu x ((zhaoMonotoneSort_perm u).mem_iff.mp h)
      · exact hv x ((zhaoMonotoneSort_perm v).mem_iff.mp h)
    exact List.pairwise_append.mpr
      ⟨zhaoDescending_of_avoid_last_min _ _ hlower good, by simp, by simpa using fun x hx => (hlower x hx).le⟩

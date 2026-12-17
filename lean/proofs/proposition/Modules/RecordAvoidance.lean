import TreeWordUnique

theorem zhaoRecordValues_desc (bs : List (ℕ × List ℕ)) (valid : zhaoRecordValid bs) :
    (zhaoRecordValues bs).reverse.Pairwise (· > ·) := by
  rw [List.pairwise_reverse]
  exact (List.pairwise_map.mpr valid.1)

theorem zhaoAvoid_append_high {low high : List ℕ}
    (d : high.Pairwise (· > ·)) (separated : ∀ x ∈ low, ∀ y ∈ high, x < y) :
    zhaoAvoid231 (low ++ high) ↔ zhaoAvoid231 low := by
  constructor
  · exact zhaoAvoid_sublist (List.sublist_append_left _ _)
  · intro good
    cases high with
    | nil => simpa using good
    | cons m h =>
      apply zhaoAvoid_join low h m good
      · exact zhaoAvoid_of_descending ((List.pairwise_cons.mp d).2.imp (fun h => h.le))
      · exact fun x hx => separated x hx m (by simp)
      · exact (List.pairwise_cons.mp d).1
      · exact fun x hx y hy => separated x hx y (List.mem_cons_of_mem _ hy)

theorem zhaoRecordAvoid_iff (bs : List (ℕ × List ℕ)) (valid : zhaoRecordValid bs)
    (distinct : (zhaoRecordWord bs).Nodup) :
    zhaoAvoid231 (zhaoPair2sort (zhaoRecordWord bs) []) ↔
      zhaoAvoid231 (zhaoRecordOutput bs) ∧
        (∀ x ∈ zhaoRecordLow bs, ∀ y ∈ zhaoRecordValues bs, x < y) := by
  rw [zhaoPair2sort_records _ valid.1 valid.2]
  have ded := zhaoRecordValues_desc bs valid
  constructor
  · intro good
    refine ⟨zhaoAvoid_sublist (List.sublist_append_left _ _) good, ?_⟩
    cases hs : (zhaoRecordValues bs).reverse with
    | nil =>
      intro x hx y hy
      have hy' := List.mem_reverse.mpr hy
      rw [hs] at hy'
      exact False.elim (List.not_mem_nil hy')
    | cons m h =>
      rw [hs] at ded
      have ne : (zhaoRecordOutput bs ++ m :: h).Nodup := by
        rw [← hs]
        exact (((zhaoRecordOutput_perm bs).append (List.reverse_perm _)).trans
          (zhaoRecordWord_perm bs).symm).nodup_iff.mpr distinct
      have hm : m ∈ zhaoRecordValues bs := List.mem_reverse.mp (by rw [hs]; simp)
      have above (x : ℕ) (hx : x ∈ zhaoRecordLow bs) : x < m := by
        obtain ⟨p,hp,hx⟩ := List.mem_flatMap.mp hx
        have mp : p.1 ≤ m := by
          have hmem : p.1 ∈ m :: h := by
            rw [← hs]
            exact List.mem_reverse.mpr (List.mem_map.mpr ⟨p,hp,rfl⟩)
          rcases List.mem_cons.mp hmem with he | ht
          · exact he.le
          · exact ((List.pairwise_cons.mp ded).1 _ ht).le
        exact (valid.2 p hp x hx).trans_le mp
      have left := fun x hx => above x ((zhaoRecordOutput_perm bs).mem_iff.mp hx)
      have cross := zhaoAvoid_root_cross (zhaoRecordOutput bs) h m left ne (by simpa only [hs] using good)
      intro x hx y hy
      have hmy : y ∈ m :: h := hs ▸ List.mem_reverse.mpr hy
      rcases List.mem_cons.mp hmy with rfl | hy
      · exact above x hx
      · exact cross x ((zhaoRecordOutput_perm bs).mem_iff.mpr hx) y hy
  · rintro ⟨good,sep⟩
    exact (zhaoAvoid_append_high ded (fun x hx y hy =>
      sep x ((zhaoRecordOutput_perm bs).mem_iff.mp hx) y (List.mem_reverse.mp hy))).mpr good

theorem zhaoRecordIntervals (n : ℕ) (bs : List (ℕ × List ℕ))
    (valid : zhaoRecordValid bs) (hp : (zhaoRecordWord bs).Perm (List.range n))
    (good : zhaoAvoid231 (zhaoPair2sort (zhaoRecordWord bs) [])) :
    (zhaoRecordLow bs).Perm (List.range (zhaoRecordLow bs).length) ∧
      zhaoRecordValues bs = List.range' (zhaoRecordLow bs).length bs.length := by
  have hi := ((zhaoRecordAvoid_iff bs valid (hp.nodup_iff.mpr List.nodup_range)).mp good).2
  have perm := (zhaoRecordWord_perm bs).symm.trans hp
  rw [List.range_eq_range'] at perm
  obtain ⟨hl,hh⟩ := zhaoSplit_interval _ _ 0 _ perm hi
  refine ⟨by simpa [List.range_eq_range'] using hl, ?_⟩
  have hz : (zhaoRecordValues bs).Pairwise (· ≤ ·) :=
    (List.pairwise_map.mpr valid.1).imp fun h => h.le
  have he := List.Perm.eq_of_pairwise' hz
    (List.sortedLE_range' (0 + (zhaoRecordLow bs).length) (zhaoRecordValues bs).length 1).pairwise hh
  simpa [zhaoRecordValues] using he

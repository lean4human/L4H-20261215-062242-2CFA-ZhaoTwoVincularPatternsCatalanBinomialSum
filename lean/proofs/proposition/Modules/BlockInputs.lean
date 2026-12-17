import RecordAvoidance

abbrev ZhaoPair2GoodWords (n : ℕ) :=
  {word : List ℕ // word.Perm (List.range n) ∧ zhaoAvoid231 (zhaoPair2sort word [])}

abbrev ZhaoBlocks (m k : ℕ) :=
  {bs : List (List ℕ) // bs.length = k ∧ bs.flatten.Perm (List.range m) ∧
    zhaoAvoid231 (bs.flatMap zhaoMonotoneSort)}

theorem zhaoLow_eq_flatten (bs : List (ℕ × List ℕ)) :
    zhaoRecordLow bs = (bs.map Prod.snd).flatten := by
  simp only [zhaoRecordLow, ← List.flatMap_id, List.flatMap_map, id_eq]

theorem zhaoOutput_eq_flatMap (bs : List (ℕ × List ℕ)) :
    zhaoRecordOutput bs = (bs.map Prod.snd).flatMap zhaoMonotoneSort := by
  simp only [zhaoRecordOutput, List.flatMap_map]

theorem zhaoZip_pairs (bs : List (ℕ × List ℕ)) :
    (bs.map Prod.fst).zip (bs.map Prod.snd) = bs := by
  induction bs with
  | nil => rfl
  | cons p ps ih => cases p; simp [ih]

def zhaoBlockPairing {m k : ℕ} (blocks : ZhaoBlocks m k) : List (ℕ × List ℕ) :=
  (List.range' m k).zip blocks.val

theorem zhaoBlockPairing_fst {m k : ℕ} (blocks : ZhaoBlocks m k) :
    zhaoRecordValues (zhaoBlockPairing blocks) = List.range' m k := by
  exact List.map_fst_zip (by simp [blocks.prop.1])

theorem zhaoBlockPairing_snd {m k : ℕ} (blocks : ZhaoBlocks m k) :
    (zhaoBlockPairing blocks).map Prod.snd = blocks.val :=
  List.map_snd_zip (by simp [blocks.prop.1])

theorem zhaoBlockPairing_valid {m k : ℕ} (blocks : ZhaoBlocks m k) :
    zhaoRecordValid (zhaoBlockPairing blocks) := by
  refine ⟨?_,?_⟩
  · apply List.pairwise_map.mp
    change (zhaoRecordValues (zhaoBlockPairing blocks)).Pairwise (· < ·)
    rw [zhaoBlockPairing_fst]
    exact List.pairwise_lt_range'
  · intro p hp x hx
    have hxm : x < m := by
      apply List.mem_range.mp
      apply blocks.prop.2.1.mem_iff.mp
      rw [← zhaoBlockPairing_snd blocks]
      exact List.mem_flatten.mpr ⟨p.2,List.mem_map.mpr ⟨p,hp,rfl⟩,hx⟩
    have hmp : m ≤ p.1 := by
      have hmem : p.1 ∈ zhaoRecordValues (zhaoBlockPairing blocks) :=
        List.mem_map.mpr ⟨p,hp,rfl⟩
      rw [zhaoBlockPairing_fst] at hmem
      exact (List.mem_range'_1.mp hmem).1
    exact hxm.trans_le hmp

theorem zhaoBlockInput_perm {m k : ℕ} (blocks : ZhaoBlocks m k) :
    (zhaoRecordWord (zhaoBlockPairing blocks)).Perm (List.range (m+k)) := by
  apply (zhaoRecordWord_perm _).trans
  rw [zhaoLow_eq_flatten, zhaoBlockPairing_snd, zhaoBlockPairing_fst]
  refine (blocks.prop.2.1.append_right _).trans ?_
  have he : List.range m ++ List.range' m k = List.range (m+k) := by
    simpa only [List.range_eq_range', Nat.zero_add] using
      (List.range'_append_1 (s := 0) (m := m) (n := k))
  rw [he]

theorem zhaoBlockInput_good {m k : ℕ} (blocks : ZhaoBlocks m k) :
    zhaoAvoid231 (zhaoPair2sort (zhaoRecordWord (zhaoBlockPairing blocks)) []) := by
  apply (zhaoRecordAvoid_iff _ (zhaoBlockPairing_valid blocks)
    ((zhaoBlockInput_perm blocks).nodup_iff.mpr List.nodup_range)).mpr
  refine ⟨?_,?_⟩
  · rw [zhaoOutput_eq_flatMap,zhaoBlockPairing_snd]
    exact blocks.prop.2.2
  · rw [zhaoLow_eq_flatten,zhaoBlockPairing_snd,zhaoBlockPairing_fst]
    intro x hx y hy
    exact (List.mem_range.mp (blocks.prop.2.1.mem_iff.mp hx)).trans_le
      (List.mem_range'_1.mp hy).1

noncomputable def zhaoBlockInputEquiv (n : ℕ) (positive : 0 < n) :
    (Σ m : Fin n, ZhaoBlocks m.val (n-m.val)) ≃ ZhaoPair2GoodWords n :=
  Equiv.ofBijective (fun ⟨m,b⟩ =>
    ⟨zhaoRecordWord (zhaoBlockPairing b), by
      simpa only [Nat.add_sub_of_le m.isLt.le] using zhaoBlockInput_perm b, zhaoBlockInput_good b⟩) (by
    constructor
    · rintro ⟨a,b⟩ ⟨c,d⟩ he
      have h := zhaoRecordUnique (zhaoBlockPairing_valid b) (zhaoBlockPairing_valid d)
        (congrArg Subtype.val he)
      have hn := congrArg (fun p => (zhaoRecordLow p).length) h
      have hname {m k} (blocks : ZhaoBlocks m k) :
          (zhaoRecordLow (zhaoBlockPairing blocks)).length = m := by
        rw [zhaoLow_eq_flatten,zhaoBlockPairing_snd]
        simpa only [List.length_range] using blocks.prop.2.1.length_eq
      rw [hname b, hname d] at hn
      obtain rfl : a = c := Fin.ext hn
      have hs := congrArg (List.map (@Prod.snd ℕ (List ℕ))) h
      rw [zhaoBlockPairing_snd,zhaoBlockPairing_snd] at hs
      obtain rfl : b = d := Subtype.ext hs
      rfl
    · rintro ⟨word, perm, good⟩
      obtain ⟨bs, rfl, valid⟩ := zhaoRecordExists word (perm.nodup_iff.mpr List.nodup_range)
      obtain ⟨hperm,hrecords⟩ := zhaoRecordIntervals n bs valid perm good
      have hk : 0 < bs.length := by
        cases bs with
        | nil =>
          have hlen := perm.length_eq
          simp [zhaoRecordWord] at hlen
          omega
        | cons p ps => simp
      have hsum : (zhaoRecordLow bs).length + bs.length = n := by
        simpa [zhaoRecordValues] using ((zhaoRecordWord_perm bs).symm.trans perm).length_eq
      let m : Fin n := ⟨(zhaoRecordLow bs).length, by omega⟩
      have len : (bs.map Prod.snd).length = n-m.val := by simp [m]; omega
      have hgood := ((zhaoRecordAvoid_iff bs valid (perm.nodup_iff.mpr List.nodup_range)).mp good).1
      let b : ZhaoBlocks m.val (n-m.val) := ⟨bs.map Prod.snd, len, by
        rw [← zhaoLow_eq_flatten]
        exact hperm, by rwa [← zhaoOutput_eq_flatMap]⟩
      refine ⟨⟨m,b⟩, Subtype.ext ?_⟩
      change zhaoRecordWord (zhaoBlockPairing b) = zhaoRecordWord bs
      apply congrArg zhaoRecordWord
      change (List.range' m.val (n-m.val)).zip (bs.map Prod.snd) = bs
      rw [show n-m.val = bs.length by simpa using len.symm, ← hrecords]
      exact zhaoZip_pairs bs)

import Avoidance
import RecordStructure

theorem zhaoAvoid_root_cross (l r : List ℕ) (root : ℕ)
    (hl : ∀ a ∈ l, a < root) (distinct : (l ++ root :: r).Nodup)
    (avoid : zhaoAvoid231 (l ++ root :: r)) :
    ∀ a ∈ l, ∀ b ∈ r, a < b := by
  intro a ha b hb
  have hne : a ≠ b := by
    intro h
    subst b
    exact (List.nodup_append.mp distinct).2.2 _ ha _ (List.mem_cons_of_mem _ hb) rfl
  by_contra! hle
  have hs : [a, root, b].Sublist (l ++ root :: r) :=
    List.sublist_append_iff.mpr ⟨[a], [root,b], rfl,
      List.singleton_sublist.mpr ha, (List.singleton_sublist.mpr hb).cons_cons _⟩
  exact avoid ⟨a,root,b,hs,hl _ ha,lt_of_le_of_ne hle hne.symm⟩

theorem zhaoAvoid_join (l r : List ℕ) (root : ℕ)
    (left : zhaoAvoid231 l) (right : zhaoAvoid231 r)
    (hl : ∀ x ∈ l, x < root) (hr : ∀ x ∈ r, x < root)
    (cross : ∀ a ∈ l, ∀ b ∈ r, a < b) : zhaoAvoid231 (l ++ root :: r) := by
  rintro ⟨a,b,c,h,hab,hca⟩
  obtain ⟨u,v,he,hu,hv⟩ := List.sublist_append_iff.mp h
  have hrange (x : ℕ) (hx : x ∈ root :: r) (ha : a ∈ l) : a < x := by
    rcases List.mem_cons.mp hx with h | h
    · simpa [h] using hl a ha
    · exact cross a ha x h
  rcases u with (_ | ⟨a',us⟩)
  · simp only [List.nil_append] at he
    subst v
    rcases List.sublist_cons_iff.mp hv with h | ⟨tail, hroot, htail⟩
    · exact right ⟨a,b,c,h,hab,hca⟩
    · have h : a = root := (List.cons.inj hroot).1
      have hbc : [b,c].Sublist r := (List.cons.inj hroot).2 ▸ htail
      exact (not_lt_of_ge (hr b (hbc.subset (by simp))).le) (h ▸ hab)
  · simp only [List.cons_append, List.cons.injEq] at he
    obtain ⟨rfl,he⟩ := he
    have ha : a ∈ l := hu.subset (by simp)
    rcases us with (_ | ⟨b',us⟩)
    · simp only [List.nil_append] at he
      subst v
      have hc : c ∈ r := by
        rcases List.sublist_cons_iff.mp hv with h | ⟨tail, hroot, htail⟩
        · exact h.subset (by simp)
        · have h : [c].Sublist r := (List.cons.inj hroot).2 ▸ htail
          exact List.singleton_sublist.mp h
      exact (not_lt_of_ge (cross _ ha _ hc).le) hca
    · simp only [List.cons_append,List.cons.injEq] at he
      obtain ⟨rfl,he⟩ := he
      rcases us with (_ | ⟨c',us⟩)
      · simp only [List.nil_append] at he
        subst v
        exact (not_lt_of_ge (hrange c (List.singleton_sublist.mp hv) ha).le) hca
      · simp only [List.cons_append,List.cons.injEq] at he
        obtain ⟨rfl,he⟩ := he
        have hempty := List.append_eq_nil_iff.mp he.symm
        obtain ⟨rfl,rfl⟩ := hempty
        exact left ⟨a,b,c,hu,hab,hca⟩

theorem zhaoSplit_interval (l r : List ℕ) (off n : ℕ)
    (perm : (l ++ r).Perm (List.range' off n))
    (cross : ∀ a ∈ l, ∀ b ∈ r, a < b) :
    l.Perm (List.range' off l.length) ∧
    r.Perm (List.range' (off + l.length) r.length) := by
  let sortedL := l.mergeSort (fun a b => a ≤ b)
  let sortedR := r.mergeSort (fun a b => a ≤ b)
  have pl : sortedL.Perm l := List.mergeSort_perm _ _
  have pr : sortedR.Perm r := List.mergeSort_perm _ _
  have ordered : (sortedL ++ sortedR).Pairwise (· ≤ ·) :=
    List.pairwise_append.mpr ⟨List.pairwise_mergeSort' _ _, List.pairwise_mergeSort' _ _,
      fun a ha b hb => (cross _ (pl.mem_iff.mp ha) _ (pr.mem_iff.mp hb)).le⟩
  have heq := List.Perm.eq_of_pairwise' ordered (List.sortedLE_range' off n 1).pairwise
    ((pl.append pr).trans perm)
  have htotal : l.length + r.length = n := by simpa using perm.length_eq
  have len := pl.length_eq
  have leL : l.length ≤ n := by omega
  have htake := congrArg (List.take l.length) heq
  have hdrop := congrArg (List.drop l.length) heq
  rw [← len, List.take_left, len, List.take_range'_of_length_ge leL] at htake
  rw [← len, List.drop_left, len, List.drop_range'] at hdrop
  refine ⟨pl.symm.trans (htake ▸ List.Perm.refl _), pr.symm.trans ?_⟩
  simpa only [hdrop, Nat.mul_one, show n - l.length = r.length by omega] using
    (List.Perm.refl sortedR)

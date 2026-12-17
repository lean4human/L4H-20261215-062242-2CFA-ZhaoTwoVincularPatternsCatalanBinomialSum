import Avoidance

def zhaoRecordValid (bs : List (ℕ × List ℕ)) : Prop :=
  bs.Pairwise (fun p q => p.1 < q.1) ∧ ∀ p ∈ bs, ∀ x ∈ p.2, x < p.1

private theorem after_takeBelow (m : ℕ) (input : List ℕ) :
    (input.dropWhile (fun x => decide (x < m))).head?.isSome →
      ∀ x, (input.dropWhile (fun x => decide (x < m))).head? = some x → m ≤ x := by
  induction input with
  | nil => simp
  | cons a as ih =>
    by_cases h : a < m
    · simpa [List.dropWhile, h] using ih
    · intro _ x hx
      simp [List.dropWhile, h] at hx
      omega

private theorem mem_takeBelow {m x : ℕ} {input : List ℕ}
    (h : x ∈ input.takeWhile (fun y => decide (y < m))) : x < m := by
  induction input with
  | nil => simp at h
  | cons a as ih =>
    by_cases ha : a < m
    · simp only [List.takeWhile_cons_of_pos (p := fun y => decide (y < m)) (decide_eq_true ha), List.mem_cons] at h
      exact h.elim (fun e => e ▸ ha) ih
    · rw [List.takeWhile_cons_of_neg (p := fun y => decide (y < m)) (fun h => ha (of_decide_eq_true h))] at h
      simp at h

theorem zhaoRecordExists (input : List ℕ) (unique : input.Nodup) :
    ∃ bs : List (ℕ × List ℕ), zhaoRecordWord bs = input ∧ zhaoRecordValid bs := by
  generalize hl : input.length = n
  induction n using Nat.strong_induction_on generalizing input with
  | h n ih =>
    cases input with
    | nil => exact ⟨[],rfl,by simp [zhaoRecordValid]⟩
    | cons m rest =>
      let lower := rest.takeWhile (fun x => decide (x < m))
      let rest' := rest.dropWhile (fun x => decide (x < m))
      have split : lower ++ rest' = rest := List.takeWhile_append_dropWhile
      have smaller : rest'.length < n := by
        have h := congrArg List.length split
        simp only [List.length_append] at h
        simp only [List.length_cons] at hl
        omega
      have nd : rest'.Nodup := by
        have restNd := (List.nodup_cons.mp unique).2
        rw [← split] at restNd
        exact (List.nodup_append.mp restNd).2.1
      obtain ⟨tail,flat,valid⟩ := ih _ smaller rest' nd rfl
      refine ⟨(m,lower) :: tail, ?_, ?_⟩
      · change m :: (lower ++ zhaoRecordWord tail) = m :: rest
        rw [flat,split]
      · refine ⟨List.pairwise_cons.mpr ⟨?_,valid.1⟩, ?_⟩
        · intro p hp
          cases tail with
          | nil => simp at hp
          | cons q qs =>
            have qhead : rest'.head? = some q.1 := by
              rw [← flat]
              rfl
            have hge : m ≤ q.1 := after_takeBelow m rest (by
              change rest'.head?.isSome
              simp [qhead]) q.1 qhead
            have hq : q.1 ∈ rest := by
              rw [← split]
              apply List.mem_append_right
              rw [← flat]
              cases q
              simp [zhaoRecordWord]
            have hlt : m < q.1 := lt_of_le_of_ne hge (fun he =>
              (List.nodup_cons.mp unique).1 (he ▸ hq))
            rcases List.mem_cons.mp hp with rfl | hp
            · exact hlt
            · exact hlt.trans ((List.pairwise_cons.mp valid.1).1 p hp)
        · intro p hp x hx
          rcases List.mem_cons.mp hp with rfl | hp
          · exact mem_takeBelow hx
          · exact valid.2 _ hp _ hx

private theorem take_record (p : ℕ × List ℕ) (bs : List (ℕ × List ℕ))
    (valid : zhaoRecordValid (p :: bs)) :
    (p.2 ++ zhaoRecordWord bs).takeWhile (fun x => decide (x < p.1)) = p.2 := by
  rw [List.takeWhile_append_of_pos (fun x hx =>
    decide_eq_true (valid.2 p (by simp) x hx))]
  cases bs with
  | nil => simp [zhaoRecordWord]
  | cons q qs =>
    have lt : p.1 < q.1 := (List.pairwise_cons.mp valid.1).1 q (by simp)
    change p.2 ++ (q.1 :: (q.2 ++ zhaoRecordWord qs)).takeWhile _ = p.2
    rw [List.takeWhile_cons_of_neg (p := fun x => decide (x < p.1))
      (fun h => (not_lt_of_ge lt.le) (of_decide_eq_true h))]
    simp

theorem zhaoRecordUnique {bs cs : List (ℕ × List ℕ)}
    (hb : zhaoRecordValid bs) (hc : zhaoRecordValid cs) (eqn : zhaoRecordWord bs = zhaoRecordWord cs) :
    bs = cs := by
  induction bs generalizing cs with
  | nil =>
    cases cs with
    | nil => rfl
    | cons q qs => change [] = q.1 :: _ at eqn; simp at eqn
  | cons p bs ih =>
    cases cs with
    | nil => change p.1 :: _ = [] at eqn; simp at eqn
    | cons q cs =>
      obtain ⟨m,l⟩ := p
      obtain ⟨n,r⟩ := q
      change m :: (l ++ zhaoRecordWord bs) = n :: (r ++ zhaoRecordWord cs) at eqn
      obtain ⟨rfl,ht⟩ := List.cons.inj eqn
      have hh := congrArg (List.takeWhile (fun x : ℕ => decide (x < m))) ht
      change ((_ : List ℕ) ++ zhaoRecordWord bs).takeWhile (fun x => decide (x < m)) =
        ((_ : List ℕ) ++ zhaoRecordWord cs).takeWhile (fun x => decide (x < m)) at hh
      have left := take_record (m,l) bs hb
      have right := take_record (m,r) cs hc
      dsimp only at left right
      rw [left,right] at hh
      subst r
      have htail : zhaoRecordValid bs :=
        ⟨(List.pairwise_cons.mp hb.1).2, fun p hp => hb.2 p (List.mem_cons_of_mem _ hp)⟩
      have htail' : zhaoRecordValid cs :=
        ⟨(List.pairwise_cons.mp hc.1).2, fun p hp => hc.2 p (List.mem_cons_of_mem _ hp)⟩
      rw [ih htail htail' (List.append_cancel_left ht)]

def zhaoRecordLow (bs : List (ℕ × List ℕ)) : List ℕ :=
  bs.flatMap Prod.snd

theorem zhaoRecordOutput_perm (blocks : List (ℕ × List ℕ)) :
    (zhaoRecordOutput blocks).Perm (zhaoRecordLow blocks) := by
  induction blocks with
  | nil => rfl
  | cons p ps ih =>
    exact (zhaoMonotoneSort_perm p.2).append ih

theorem zhaoRecordWord_perm (blocks : List (ℕ × List ℕ)) :
    (zhaoRecordWord blocks).Perm (zhaoRecordLow blocks ++ zhaoRecordValues blocks) := by
  induction blocks with
  | nil => rfl
  | cons p ps ih =>
    have perm : (p.2 ++ zhaoRecordWord ps).Perm
        ((p.2 ++ zhaoRecordLow ps) ++ zhaoRecordValues ps) := by
      simpa only [List.append_assoc] using ih.append_left p.2
    exact (perm.cons _).trans List.perm_middle.symm

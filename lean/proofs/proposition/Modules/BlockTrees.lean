import BlockInputs

/-- The Cartesian tree of a block is read from the location of its minimum.
Its descending output provides the labels in postorder. -/
def zhaoBlockWord : BinaryTree Unit → List ℕ → List ℕ
  | .nil, _ => []
  | .node _ l r, out =>
    zhaoBlockWord l (out.take l.numNodes) ++ out.getLastD 0 ::
      zhaoBlockWord r ((out.drop l.numNodes).take r.numNodes)

theorem zhaoBlockWord_node (l r : BinaryTree Unit) (u v : List ℕ) (m : ℕ)
    (hu : u.length = l.numNodes) (hv : v.length = r.numNodes) :
    zhaoBlockWord (.node () l r) (u ++ v ++ [m]) =
      zhaoBlockWord l u ++ m :: zhaoBlockWord r v := by
  have left : (u ++ v ++ [m]).take l.numNodes = u := by
    rw [← hu, List.append_assoc, List.take_left]
  have right : ((u ++ v ++ [m]).drop l.numNodes).take r.numNodes = v := by
    rw [← hu, ← hv, List.append_assoc, List.drop_left, List.take_left]
  have last : (u ++ v ++ [m]).getLastD 0 = m := by
    induction u ++ v using List.reverseRecOn with
    | nil => rfl
    | append_singleton tail a ih =>
      -- Appending a singleton determines the last entry for any prefix.
      simp
  simp only [zhaoBlockWord,left,right,last]

theorem zhaoBlockWord_perm_sort (t : BinaryTree Unit) (out : List ℕ)
    (len : out.length = t.numNodes) (desc : out.Pairwise (· > ·)) :
    (zhaoBlockWord t out).Perm out ∧ zhaoMonotoneSort (zhaoBlockWord t out) = out := by
  induction t generalizing out with
  | nil =>
    have he : out = [] := List.length_eq_zero_iff.mp len
    subst out
    exact ⟨by rfl, by rfl⟩
  | node a l r ihl ihr =>
    cases a
    induction out using List.reverseRecOn with
    | nil => simp at len
    | append_singleton body m _ =>
      simp only [List.length_append, List.length_singleton, BinaryTree.numNodes] at len
      let u := body.take l.numNodes
      let v := body.drop l.numNodes
      have he : u ++ v = body := List.take_append_drop _ _
      have hu : u.length = l.numNodes := by
        simp [u, List.length_take, Nat.min_eq_left (by omega : l.numNodes ≤ body.length)]
      have hv : v.length = r.numNodes := by
        simp only [v,List.length_drop]
        omega
      rw [← he, zhaoBlockWord_node l r u v m hu hv] at ⊢
      have hd : ((u ++ v) ++ [m]).Pairwise (· > ·) := he ▸ desc
      have uv := List.pairwise_append.mp hd |>.1
      have hd₁ := (List.pairwise_append.mp uv).1
      have hd₂ := (List.pairwise_append.mp uv).2.1
      obtain ⟨hp₁, hs₁⟩ := ihl u hu hd₁
      obtain ⟨hp₂, hs₂⟩ := ihr v hv hd₂
      have hmin : ∀ x ∈ u ++ v, m < x := fun x hx => (List.pairwise_append.mp hd).2.2 x hx m (by simp)
      refine ⟨?_,?_⟩
      · apply (List.perm_middle.trans ((hp₁.append hp₂).cons m)).trans
        simpa using (List.perm_middle (a := m) (l₁ := u ++ v) (l₂ := [])).symm
      · rw [zhaoMonotoneSort_split_min, hs₁,hs₂]
        · exact fun x hx => hmin x (List.mem_append_left _ (hp₁.mem_iff.mp hx))
        · exact fun x hx => hmin x (List.mem_append_right _ (hp₂.mem_iff.mp hx))

theorem zhaoBlockMinSplit (input : List ℕ) (nonempty : input ≠ []) (distinct : input.Nodup) :
    ∃ u m v, input = u ++ m :: v ∧ (∀ a ∈ u, m < a) ∧ (∀ a ∈ v, m < a) := by
  have hn : input.toFinset.Nonempty := by
    cases input with
    | nil => exact (nonempty rfl).elim
    | cons a as => exact ⟨a,by simp⟩
  let m := input.toFinset.min' hn
  have mem : m ∈ input := List.mem_toFinset.mp (Finset.min'_mem _ _)
  obtain ⟨u,v,e⟩ := List.append_of_mem mem
  have hd := e ▸ distinct
  have lower (x : ℕ) (hx : x ∈ u ++ v) : m < x := by
    rcases List.mem_append.mp hx with hu | hv
    · have hmem : x ∈ input := e.symm ▸ List.mem_append_left _ hu
      exact lt_of_le_of_ne (Finset.min'_le _ x (List.mem_toFinset.mpr hmem))
        ((List.nodup_append.mp hd).2.2 x hu m (by simp)).symm
    · have hmem : x ∈ input := e.symm ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hv)
      have ne : m ≠ x := by
        intro he
        exact (List.nodup_cons.mp (List.nodup_append.mp hd).2.1).1 (he ▸ hv)
      exact lt_of_le_of_ne (Finset.min'_le _ x (List.mem_toFinset.mpr hmem)) ne
  exact ⟨u,m,v,e,fun a ha => lower a (List.mem_append_left _ ha),
    fun a ha => lower a (List.mem_append_right _ ha)⟩

theorem zhaoBlockWord_exists (input : List ℕ) (nd : input.Nodup)
    (desc : (zhaoMonotoneSort input).Pairwise (· > ·)) :
    ∃ t : BinaryTree Unit, t.numNodes = input.length ∧ zhaoBlockWord t (zhaoMonotoneSort input) = input := by
  generalize hl : input.length = n
  induction n using Nat.strong_induction_on generalizing input with
  | h n ih =>
    by_cases nonempty : input = []
    · subst input
      exact ⟨.nil,hl,rfl⟩
    · obtain ⟨u,m,v,rfl,hminu,hminv⟩ := zhaoBlockMinSplit _ nonempty nd
      rw [zhaoMonotoneSort_split_min _ _ _ hminu hminv] at desc
      have descuv := (List.pairwise_append.mp desc).1
      have hd₁ := (List.pairwise_append.mp descuv).1
      have hd₂ := (List.pairwise_append.mp descuv).2.1
      have nd' := List.nodup_append.mp nd
      simp only [List.length_append, List.length_cons] at hl
      obtain ⟨l,hl₁,hl₂⟩ := ih u.length (by omega) u nd'.1 hd₁ rfl
      obtain ⟨r,hr₁,hr₂⟩ := ih v.length (by omega) v (List.nodup_cons.mp nd'.2.1).2 hd₂ rfl
      refine ⟨.node () l r, by simp [hl₁,hr₁]; omega, ?_⟩
      rw [zhaoMonotoneSort_split_min _ _ _ hminu hminv, zhaoBlockWord_node,hl₂,hr₂]
      · exact (zhaoMonotoneSort_perm u).length_eq.trans hl₁.symm
      · exact (zhaoMonotoneSort_perm v).length_eq.trans hr₁.symm

theorem zhaoBlockWord_injective (t s : BinaryTree Unit) (out : List ℕ)
    (lt : out.length = t.numNodes) (ls : out.length = s.numNodes)
    (desc : out.Pairwise (· > ·)) (same : zhaoBlockWord t out = zhaoBlockWord s out) :
    t = s := by
  induction t generalizing s out with
  | nil =>
    cases s with
    | nil => rfl
    | node a l r => simp only [BinaryTree.numNodes] at lt ls; omega
  | node a l r ihl ihr =>
    cases a
    cases s with
    | nil => simp only [BinaryTree.numNodes] at lt ls; omega
    | node b c d =>
      cases b
      induction out using List.reverseRecOn with
      | nil => simp at lt
      | append_singleton body m _ =>
        simp only [List.length_append, List.length_singleton, BinaryTree.numNodes] at lt ls
        let lu := body.take l.numNodes
        let ru := body.drop l.numNodes
        let lv := body.take c.numNodes
        let rv := body.drop c.numNodes
        have hu : lu ++ ru = body := List.take_append_drop _ _
        have hv : lv ++ rv = body := List.take_append_drop _ _
        have llu : lu.length = l.numNodes := List.length_take.trans (Nat.min_eq_left (by omega))
        have lru : ru.length = r.numNodes := by simp only [ru,List.length_drop]; omega
        have llv : lv.length = c.numNodes := List.length_take.trans (Nat.min_eq_left (by omega))
        have lrv : rv.length = d.numNodes := by simp only [rv,List.length_drop]; omega
        have hdesc := List.pairwise_append.mp desc
        have hldu : lu.Pairwise (· > ·) := (List.pairwise_append.mp (hu ▸ hdesc.1)).1
        have hrdu : ru.Pairwise (· > ·) := (List.pairwise_append.mp (hu ▸ hdesc.1)).2.1
        have hldv : lv.Pairwise (· > ·) := (List.pairwise_append.mp (hv ▸ hdesc.1)).1
        have hp := (zhaoBlockWord_perm_sort l lu llu hldu).1
        have hq := (zhaoBlockWord_perm_sort c lv llv hldv).1
        have hm : m ∉ body := by
          intro hm
          exact (lt_irrefl m) (hdesc.2.2 m hm m (by simp))
        have notU : m ∉ zhaoBlockWord l lu := fun hm' =>
          hm (hu ▸ List.mem_append_left _ (hp.mem_iff.mp hm'))
        have notV : m ∉ zhaoBlockWord c lv := fun hm' =>
          hm (hv ▸ List.mem_append_left _ (hq.mem_iff.mp hm'))
        have same' : zhaoBlockWord l lu ++ m :: zhaoBlockWord r ru =
            zhaoBlockWord c lv ++ m :: zhaoBlockWord d rv := by
          rw [← zhaoBlockWord_node l r lu ru m llu lru, hu,
            ← zhaoBlockWord_node c d lv rv m llv lrv, hv]
          exact same
        have sizes := congrArg (List.idxOf m) same'
        simp only [List.idxOf_append_of_notMem notU, List.idxOf_append_of_notMem notV,
          List.idxOf_cons_self, Nat.add_zero, hp.length_eq, hq.length_eq, llu,llv] at sizes
        have eLeft : lu = lv := by simp only [lu,lv,sizes]
        have eRight : ru = rv := by simp only [ru,rv,sizes]
        rw [← eLeft, ← eRight] at same'
        have hLeftLength : (zhaoBlockWord l lu).length = (zhaoBlockWord c lu).length := by
          rw [hp.length_eq, eLeft, hq.length_eq]
        obtain ⟨el,er⟩ := List.append_inj same' hLeftLength
        have hleft := ihl c lu llu (llu.trans sizes) hldu el
        have hright := ihr d ru lru (eRight ▸ lrv) hrdu (List.cons.inj er).2
        rw [hleft,hright]

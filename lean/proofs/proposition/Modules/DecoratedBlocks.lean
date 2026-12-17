import BlockTrees

abbrev ZhaoDecoratedBlock := List ℕ × BinaryTree Unit

abbrev ZhaoDecoratedBlocks (m k : ℕ) :=
  {ps : List ZhaoDecoratedBlock //
    ps.length = k ∧ (ps.map Prod.fst).flatten.Perm (List.range m) ∧
    zhaoAvoid231 (ps.map Prod.fst).flatten ∧
    ∀ p ∈ ps, p.1.Pairwise (· > ·) ∧ p.1.length = p.2.numNodes}

def zhaoDecodeBlock (p : ZhaoDecoratedBlock) : List ℕ :=
  zhaoBlockWord p.2 p.1

theorem zhaoDecodeBlocks_output (ps : List ZhaoDecoratedBlock)
    (valid : ∀ p ∈ ps, p.1.Pairwise (· > ·) ∧ p.1.length = p.2.numNodes) :
    ((ps.map zhaoDecodeBlock).flatten).Perm ((ps.map Prod.fst).flatten) ∧
      (ps.map zhaoDecodeBlock).flatMap zhaoMonotoneSort = (ps.map Prod.fst).flatten := by
  induction ps with
  | nil => exact ⟨by rfl,rfl⟩
  | cons p ps ih =>
    obtain ⟨desc,len⟩ := valid p (by simp)
    obtain ⟨perm,eqn⟩ := zhaoBlockWord_perm_sort p.2 p.1 len desc
    obtain ⟨perms,eqns⟩ := ih (fun q hq => valid q (List.mem_cons_of_mem _ hq))
    refine ⟨perm.append perms,?_⟩
    change zhaoMonotoneSort (zhaoDecodeBlock p) ++ (ps.map zhaoDecodeBlock).flatMap zhaoMonotoneSort =
      p.1 ++ (ps.map Prod.fst).flatten
    rw [eqns, zhaoDecodeBlock, eqn]

theorem zhaoDecorateBlocks_exists (bs : List (List ℕ)) (nd : bs.flatten.Nodup)
    (good : zhaoAvoid231 (bs.flatMap zhaoMonotoneSort)) :
    ∃ ps : List ZhaoDecoratedBlock, ps.map zhaoDecodeBlock = bs ∧
      ps.map Prod.fst = bs.map zhaoMonotoneSort ∧
      ∀ p ∈ ps, p.1.Pairwise (· > ·) ∧ p.1.length = p.2.numNodes := by
  induction bs with
  | nil => exact ⟨[],rfl,rfl,by simp⟩
  | cons b bs ih =>
    have d := List.nodup_append.mp (show (b ++ bs.flatten).Nodup from nd)
    have g : zhaoAvoid231 (zhaoMonotoneSort b ++ bs.flatMap zhaoMonotoneSort) := good
    have goodHead := zhaoAvoid_sublist (List.sublist_append_left _ _) g
    have goodTail := zhaoAvoid_sublist (List.sublist_append_right _ _) g
    have desc := (zhaoMonotoneSort_avoid_iff_desc b d.1).mp goodHead
    have unique := (zhaoMonotoneSort_perm b).nodup_iff.mpr d.1
    have strict : (zhaoMonotoneSort b).Pairwise (· > ·) := by
      rw [List.pairwise_iff_getElem] at desc ⊢
      intro i j hi hj hij
      exact lt_of_le_of_ne (desc i j hi hj hij) (fun e =>
        (Nat.ne_of_lt hij) (unique.eq_of_getElem_eq hi hj e.symm))
    obtain ⟨t,hlen,eHead⟩ := zhaoBlockWord_exists b d.1 strict
    obtain ⟨ps,eTail,eOut,valid⟩ := ih d.2.1 goodTail
    refine ⟨(zhaoMonotoneSort b,t)::ps, ?_,?_,?_⟩
    · simp [zhaoDecodeBlock,eHead,eTail]
    · simp [eOut]
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨strict,(zhaoMonotoneSort_perm b).length_eq.trans hlen.symm⟩
      · exact valid p hp

theorem zhaoDecodeBlocks_inj {ps qs : List ZhaoDecoratedBlock}
    (hp : ∀ p ∈ ps, p.1.Pairwise (· > ·) ∧ p.1.length = p.2.numNodes)
    (hq : ∀ q ∈ qs, q.1.Pairwise (· > ·) ∧ q.1.length = q.2.numNodes)
    (he : ps.map zhaoDecodeBlock = qs.map zhaoDecodeBlock) : ps = qs := by
  induction ps generalizing qs with
  | nil => simpa using he
  | cons p ps ih =>
    cases qs with
    | nil => simp at he
    | cons q qs =>
      obtain ⟨hHead,hTail⟩ := List.cons.inj he
      obtain ⟨pdesc,plen⟩ := hp p (by simp)
      obtain ⟨qdesc,qlen⟩ := hq q (by simp)
      have ep := (zhaoBlockWord_perm_sort p.2 p.1 plen pdesc).2
      have eq := (zhaoBlockWord_perm_sort q.2 q.1 qlen qdesc).2
      have sameOut := ep.symm.trans ((congrArg zhaoMonotoneSort hHead).trans eq)
      have sameTree := zhaoBlockWord_injective p.2 q.2 p.1 plen
        (sameOut ▸ qlen) pdesc (by
          change zhaoBlockWord p.2 p.1 = zhaoBlockWord q.2 q.1 at hHead
          simpa only [← sameOut] using hHead)
      have hpq := Prod.ext sameOut sameTree
      have hps := ih (fun t ht => hp t (List.mem_cons_of_mem _ ht))
        (fun t ht => hq t (List.mem_cons_of_mem _ ht)) hTail
      rw [hpq,hps]

noncomputable def zhaoBlockDecoration (m k : ℕ) :
    ZhaoDecoratedBlocks m k ≃ ZhaoBlocks m k :=
  Equiv.ofBijective (fun p =>
    let out := zhaoDecodeBlocks_output p.val p.prop.2.2.2
    ⟨p.val.map zhaoDecodeBlock, by simp [p.prop.1], out.1.trans p.prop.2.1,
      out.2.symm ▸ p.prop.2.2.1⟩) (by
    constructor
    · intro p q h
      exact Subtype.ext (zhaoDecodeBlocks_inj p.prop.2.2.2 q.prop.2.2.2 (congrArg Subtype.val h))
    · intro b
      obtain ⟨ps,eBlocks,eOut,valid⟩ :=
        zhaoDecorateBlocks_exists b.val (b.prop.2.1.nodup_iff.mpr List.nodup_range) b.prop.2.2
      have hlen := congrArg List.length eBlocks
      have out := zhaoDecodeBlocks_output ps valid
      have pe : (ps.map Prod.fst).flatten.Perm (List.range m) :=
        out.1.symm.trans (eBlocks ▸ b.prop.2.1)
      have good : zhaoAvoid231 (ps.map Prod.fst).flatten := by
        rw [← out.2,eBlocks]
        exact b.prop.2.2
      exact ⟨⟨ps,by simpa [b.prop.1] using hlen,pe,good,valid⟩,Subtype.ext eBlocks⟩)

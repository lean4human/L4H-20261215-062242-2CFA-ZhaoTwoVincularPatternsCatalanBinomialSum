import DescentBits

def zhaoLayoutSize (ts : List ZhaoTree) : ℕ := (ts.map BinaryTree.numNodes).sum

theorem zhaoLayout_size (ts : List ZhaoTree) (bits : List Bool) (valid : zhaoLayout ts bits) :
    zhaoLayoutSize ts = bits.length := by
  induction ts generalizing bits with
  | nil => simp [zhaoLayout] at valid; simp [zhaoLayoutSize, valid]
  | cons t ts ih =>
    obtain ⟨hle,_,tail⟩ := valid
    have h := ih _ tail
    simp only [List.length_drop] at h
    change t.numNodes + zhaoLayoutSize ts = bits.length
    omega

def zhaoTakeBlocks (word : List ℕ) : List ZhaoTree → List ZhaoDecoratedBlock
  | [] => []
  | t :: ts => (word.take t.numNodes,t) :: zhaoTakeBlocks (word.drop t.numNodes) ts

@[simp] theorem zhaoTakeBlocks_snd (word : List ℕ) (ts : List ZhaoTree) :
    (zhaoTakeBlocks word ts).map Prod.snd = ts := by
  induction ts generalizing word <;> simp [zhaoTakeBlocks, *]

@[simp] theorem zhaoTakeBlocks_len (word : List ℕ) (ts : List ZhaoTree) :
    (zhaoTakeBlocks word ts).length = ts.length := by
  have e := congrArg List.length (zhaoTakeBlocks_snd word ts)
  simpa only [List.length_map] using e

theorem zhaoTakeBlocks_exact (word : List ℕ) (ts : List ZhaoTree)
    (size : zhaoLayoutSize ts = word.length) :
    ((zhaoTakeBlocks word ts).map Prod.fst).flatten = word ∧
      ∀ p ∈ zhaoTakeBlocks word ts, p.1.length = p.2.numNodes := by
  induction ts generalizing word with
  | nil =>
    have hn : word = [] := List.length_eq_zero_iff.mp size.symm
    subst word
    simp [zhaoTakeBlocks]
  | cons t ts ih =>
    change t.numNodes + zhaoLayoutSize ts = word.length at size
    have hle : t.numNodes ≤ word.length := by omega
    obtain ⟨head,tail⟩ := ih (word.drop t.numNodes) (by rw [List.length_drop]; omega)
    constructor
    · change word.take t.numNodes ++ ((zhaoTakeBlocks (word.drop t.numNodes) ts).map Prod.fst).flatten = word
      rw [head,List.take_append_drop]
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact List.length_take.trans (min_eq_left hle)
      · exact tail p hp

theorem zhaoTakeBlocks_recover (ps : List ZhaoDecoratedBlock)
    (valid : ∀ p ∈ ps, p.1.length = p.2.numNodes) :
    zhaoTakeBlocks (ps.map Prod.fst).flatten (ps.map Prod.snd) = ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨u,t⟩ := p
    have h : u.length = t.numNodes := valid (u,t) (by simp)
    change ((u ++ (ps.map Prod.fst).flatten).take t.numNodes,t) ::
      zhaoTakeBlocks ((u ++ (ps.map Prod.fst).flatten).drop t.numNodes) (ps.map Prod.snd) = _
    rw [← h,List.take_left,List.drop_left,ih (fun p hp => valid p (List.mem_cons_of_mem _ hp))]

abbrev ZhaoTreeLayouts (m k : ℕ) :=
  {p : ZhaoTree × List ZhaoTree //
    p.1.numNodes = m ∧ p.2.length = k ∧ zhaoLayout p.2 (zhaoFirstTreeDescents p.1)}

theorem zhaoFirstWord_bits (t : ZhaoTree) :
    zhaoDescentBits (zhaoTreeWord 0 (zhaoFromFirstTree t)) = zhaoFirstTreeDescents t := by
  rw [zhaoTreeWord_bits,zhaoFromFirstTree_bits]

noncomputable def zhaoLayoutEquiv (m k : ℕ) : ZhaoTreeLayouts m k ≃ ZhaoDecoratedBlocks m k :=
  Equiv.ofBijective (fun p => by
    let word := zhaoTreeWord 0 (zhaoFromFirstTree p.val.1)
    let ps := zhaoTakeBlocks word p.val.2
    have he : zhaoLayout p.val.2 (zhaoDescentBits word) := by
      rw [zhaoFirstWord_bits]
      exact p.prop.2.2
    have len := zhaoLayout_size _ _ he
    rw [zhaoDescentBits_length] at len
    obtain ⟨flat,size⟩ := zhaoTakeBlocks_exact word p.val.2 len
    have hdesc : ∀ q ∈ ps, q.1.Pairwise (· > ·) := by
      apply (zhaoLayout_concat ps size).mp
      rw [zhaoTakeBlocks_snd,flat]
      exact he
    refine ⟨ps,by simp [ps,p.prop.2.1],?_,?_,fun q hq => ⟨hdesc q hq,size q hq⟩⟩
    · rw [flat,List.range_eq_range']
      simpa only [word,zhaoFromFirstTree_size,p.prop.1] using
        zhaoTreeWord_perm (zhaoFromFirstTree p.val.1) 0
    · rw [flat]
      exact zhaoTreeWord_avoid _ _) (by
    constructor
    · intro p q e
      have h : zhaoTakeBlocks (zhaoTreeWord 0 (zhaoFromFirstTree p.val.1)) p.val.2 =
          zhaoTakeBlocks (zhaoTreeWord 0 (zhaoFromFirstTree q.val.1)) q.val.2 := congrArg Subtype.val e
      have es := congrArg (List.map (@Prod.snd (List ℕ) ZhaoTree)) h
      rw [zhaoTakeBlocks_snd,zhaoTakeBlocks_snd] at es
      have ew := congrArg (fun x => (x.map (@Prod.fst (List ℕ) ZhaoTree)).flatten) h
      have hFlat (q : ZhaoTreeLayouts m k) :
          ((zhaoTakeBlocks (zhaoTreeWord 0 (zhaoFromFirstTree q.val.1)) q.val.2).map Prod.fst).flatten =
            zhaoTreeWord 0 (zhaoFromFirstTree q.val.1) := by
        have hlen := zhaoLayout_size _ _ q.prop.2.2
        rw [← zhaoFirstWord_bits,zhaoDescentBits_length] at hlen
        exact (zhaoTakeBlocks_exact _ _ hlen).1
      rw [hFlat p,hFlat q] at ew
      exact Subtype.ext (Prod.ext (zhaoFromFirstTree_bijective.1 (zhaoTreeWord_injective 0 ew)) es)
    · intro p
      have hp : (p.val.map Prod.fst).flatten.Perm (List.range' 0 m) := by
        simpa only [← List.range_eq_range'] using p.prop.2.1
      obtain ⟨t,hlen,word⟩ := zhaoTreeWord_exists m 0 _ hp p.prop.2.2.1
      obtain ⟨s,hs⟩ := zhaoFromFirstTree_bijective.2 t
      have hsize (q : ZhaoDecoratedBlock) (hq : q ∈ p.val) : q.1.length = q.2.numNodes :=
        (p.prop.2.2.2 q hq).2
      have valid := (zhaoLayout_concat p.val hsize).mpr (fun q hq => (p.prop.2.2.2 q hq).1)
      rw [← word, ← hs, zhaoFirstWord_bits] at valid
      have hm : s.numNodes = m := by rw [← zhaoFromFirstTree_size s,hs,hlen]
      let q : ZhaoTreeLayouts m k := ⟨(s,p.val.map Prod.snd),hm,by simp [p.prop.1],valid⟩
      refine ⟨q,Subtype.ext ?_⟩
      change zhaoTakeBlocks (zhaoTreeWord 0 (zhaoFromFirstTree s)) (p.val.map Prod.snd) = p.val
      rw [hs,word]
      exact zhaoTakeBlocks_recover _ hsize)

import EmptyBlocks
import Mathlib.Data.Nat.Choose.Vandermonde

noncomputable def zhaoNonemptyColored (m b : ℕ) : ZhaoNonemptyLayouts m b ≃ ZhaoColoredTrees m b := by
  let rawEq : {x : ZhaoRawLayout // x.Valid ∧ x.1.numNodes = m ∧ x.2.length = b} ≃
      {x : {raw : ZhaoRawLayout // raw.Valid} // x.val.1.numNodes = m ∧ x.val.2.length = b} :=
    { toFun := fun x => ⟨⟨x.val,x.prop.1⟩,x.prop.2⟩,
      invFun := fun x => ⟨x.val.val,x.val.prop,x.prop⟩,
      left_inv := fun _ => rfl,
      right_inv := fun _ => rfl }
  let treeEq : {t : {v : BinaryTree Bool // zhaoColoredRoot v} //
      t.val.numNodes = m ∧ (zhaoColorBits t.val).count true = b} ≃ ZhaoColoredTrees m b :=
    { toFun := fun x => ⟨x.val.val,x.val.prop,x.prop⟩,
      invFun := fun x => ⟨⟨x.val,x.prop.1⟩,x.prop.2⟩,
      left_inv := fun _ => rfl,
      right_inv := fun _ => rfl }
  let e₁ : {f : ZhaoPacketForest // f.layout.1.numNodes = m ∧ f.layout.2.length = b} ≃
      {x : {raw : ZhaoRawLayout // raw.Valid} // x.val.1.numNodes = m ∧ x.val.2.length = b} :=
    zhaoForestLayoutEquiv.subtypeEquiv (fun f => by
    change (f.layout.1.numNodes = m ∧ f.layout.2.length = b) ↔
      (f.layout.1.numNodes = m ∧ f.layout.2.length = b)
    rfl)
  let e₂ : {f : ZhaoPacketForest // f.layout.1.numNodes = m ∧ f.layout.2.length = b} ≃
      {t : {v : BinaryTree Bool // zhaoColoredRoot v} //
        t.val.numNodes = m ∧ (zhaoColorBits t.val).count true = b} :=
    zhaoColoredForestEquiv.subtypeEquiv (fun f => by
    change (f.layout.1.numNodes = m ∧ f.layout.2.length = b) ↔
      (zhaoColorEncode .nil f).numNodes = m ∧ (zhaoColorBits (zhaoColorEncode .nil f)).count true = b
    simp [zhaoColorEncode_size,zhaoColorEncode_marks,ZhaoPacketPart.shape,ZhaoPacketPart.contexts])
  exact rawEq.trans (e₁.symm.trans (e₂.trans treeEq))

noncomputable def zhaoSizedTrees (m : ℕ) :
    {t : ZhaoTree // t.numNodes = m} ≃ ↥(BinaryTree.treesOfNumNodesEq m) :=
  Equiv.subtypeEquivRight (fun _ => BinaryTree.mem_treesOfNumNodesEq.symm)

theorem zhaoColoredCard_succ (m b : ℕ) :
    Nat.card (ZhaoNonemptyLayouts (m+1) (b+1)) = catalan (m+1) * m.choose b := by
  let e := (zhaoNonemptyColored (m+1) (b+1)).trans ((zhaoPaintEquiv _ _).trans
    (Equiv.prodCongr (zhaoSizedTrees _) (zhaoMarkedBits m b)))
  rw [Nat.card_congr e,Nat.card_prod,zhaoBitsCard,Nat.card_eq_fintype_card,Fintype.card_coe,
    BinaryTree.treesOfNumNodesEq_card_eq_catalan]

instance zhaoNonemptyLayouts_finite (m b : ℕ) : Finite (ZhaoNonemptyLayouts m b) := by
  let e := (zhaoNonemptyColored m b).trans (zhaoPaintEquiv m b)
  let : Finite {t : ZhaoTree // t.numNodes = m} := Finite.of_equiv _ (zhaoSizedTrees m).symm
  exact Finite.of_equiv _ e.symm

instance zhaoLayoutWithCount_finite (m k b : ℕ) : Finite (ZhaoLayoutWithCount m k b) :=
  Finite.of_equiv _ (zhaoEmptyBlocksEquiv m k b).symm

theorem zhaoNonemptyLayouts_noBlocks (m : ℕ) : IsEmpty (ZhaoNonemptyLayouts (m+1) 0) := by
  constructor
  intro x
  have el : x.val.2 = [] := List.length_eq_zero_iff.mp x.prop.2.2
  have hn := x.prop.1.1
  rw [el] at hn
  have htree := (zhaoFirstBits_nil _).mp hn
  have hs := x.prop.2.1
  rw [htree] at hs
  simp at hs

theorem zhaoLayouts_zero (k : ℕ) : Nat.card (ZhaoTreeLayouts 0 k) = 1 := by
  have allEmpty (p : ZhaoTreeLayouts 0 k) : p.val = (.nil,List.replicate k .nil) := by
    have ht : p.val.1 = .nil := by
      have h := p.prop.1
      cases ht : p.val.1 with
      | nil => rfl
      | node u l r => simp [ht] at h
    have layout := p.prop.2.2
    rw [ht] at layout
    have size := zhaoLayout_size _ _ layout
    change zhaoLayoutSize p.val.2 = 0 at size
    have empty (t : ZhaoTree) (hm : t ∈ p.val.2) : t = .nil := by
      have hn := List.le_sum_of_mem (List.mem_map.mpr ⟨t,hm,rfl⟩ :
        t.numNodes ∈ p.val.2.map BinaryTree.numNodes)
      change t.numNodes ≤ zhaoLayoutSize p.val.2 at hn
      rw [size] at hn
      cases t with
      | nil => rfl
      | node u l r => simp at hn
    exact Prod.ext ht (by simpa [p.prop.2.1] using List.eq_replicate_of_mem empty)
  have emptyLayout (s : ℕ) : zhaoLayout (List.replicate s (BinaryTree.nil : ZhaoTree)) [] := by
    induction s with
    | zero => rfl
    | succ k ih => simpa [List.replicate_succ,zhaoLayout] using ih
  let : Unique (ZhaoTreeLayouts 0 k) := {
    default := ⟨(.nil,List.replicate k .nil),rfl,by simp,emptyLayout k⟩
    uniq := fun p => Subtype.ext (allEmpty p) }
  exact Nat.card_unique

noncomputable def zhaoLayoutSigma (m k : ℕ) :
    ZhaoTreeLayouts m k ≃ Σ b : Fin (k+1), ZhaoLayoutWithCount m k b.val := by
  let index (x : ZhaoTreeLayouts m k) : Fin (k+1) :=
    ⟨(x.val.2.filter zhaoHasBlock).length, by
      have len := List.length_filter_le (p := zhaoHasBlock) (l := x.val.2)
      have := x.prop.2.1
      omega⟩
  exact (Equiv.sigmaFiberEquiv index).symm.trans
    (Equiv.sigmaCongrRight fun b => Equiv.subtypeEquivRight (fun x =>
      ⟨congrArg Fin.val, fun h => Fin.ext (congrArg id h)⟩))

theorem zhaoLayoutWithCount_succ (m k b : ℕ) :
    Nat.card (ZhaoLayoutWithCount (m+1) k (b+1)) =
      catalan (m+1) * (m.choose b * k.choose (b+1)) := by
  rw [Nat.card_congr (zhaoEmptyBlocksEquiv _ _ _), Nat.card_prod,
    zhaoColoredCard_succ,zhaoBitsCard,Nat.mul_assoc]

theorem zhaoLayoutWithCount_zero (m k : ℕ) :
    Nat.card (ZhaoLayoutWithCount (m+1) k 0) = 0 := by
  have : IsEmpty (ZhaoNonemptyLayouts (m+1) 0) := zhaoNonemptyLayouts_noBlocks m
  rw [Nat.card_congr (zhaoEmptyBlocksEquiv _ _ _),Nat.card_prod]
  simp

theorem zhaoLayoutCard_succ (m k : ℕ) (positive : 0 < k) :
    Nat.card (ZhaoTreeLayouts (m+1) k) =
      (m+k).choose (m+1) * catalan (m+1) := by
  classical
  let (b : Fin (k+1)) : Fintype (ZhaoLayoutWithCount (m+1) k b.val) := Fintype.ofFinite _
  rw [Nat.card_congr (zhaoLayoutSigma (m+1) k),Nat.card_eq_fintype_card,Fintype.card_sigma]
  simp_rw [← Nat.card_eq_fintype_card]
  rw [Fin.sum_univ_eq_sum_range (fun b => Nat.card (ZhaoLayoutWithCount (m+1) k b)),Finset.sum_range_succ']
  rw [zhaoLayoutWithCount_zero,add_zero]
  simp_rw [zhaoLayoutWithCount_succ,← Finset.mul_sum]
  rw [Nat.mul_comm]
  congr 1
  have hlarge : m+1 ≤ m+k := by omega
  rw [← Nat.choose_symm hlarge,show m+k-(m+1) = k-1 by omega,
    Nat.add_choose_eq,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    show (k-1).succ = k by omega]
  apply Finset.sum_congr rfl
  intro i hi
  have hi := Finset.mem_range.mp hi
  rw [← Nat.choose_symm (show i+1 ≤ k by omega),show k-(i+1) = k-1-i by omega]

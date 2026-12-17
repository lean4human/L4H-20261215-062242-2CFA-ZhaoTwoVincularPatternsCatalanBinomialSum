import Target
import LayoutCount

open Function Equiv

abbrev ZhaoPair2Words (n : ℕ) := {l : List ℕ // l.Perm (List.range n)}

theorem zhaoPair2OfFn_perm (n : ℕ) (p : Perm (Fin n)) :
    (List.ofFn (fun i => (p i).val)).Perm (List.range n) := by
  have hi : Injective (fun i => (p i).val) := Fin.val_injective.comp p.injective
  apply (List.perm_ext_iff_of_nodup (List.nodup_ofFn.mpr hi) List.nodup_range).mpr
  intro a
  rw [List.mem_ofFn,List.mem_range]
  constructor
  · rintro ⟨i,rfl⟩
    exact (p i).isLt
  · intro h
    obtain ⟨i,hi⟩ := p.surjective ⟨a,h⟩
    exact ⟨i,congrArg Fin.val hi⟩

noncomputable def zhaoPair2WordEquiv (n : ℕ) : Perm (Fin n) ≃ ZhaoPair2Words n :=
  Equiv.ofBijective (fun p => ⟨_, zhaoPair2OfFn_perm n p⟩) (by
    constructor
    · intro a b h
      ext i
      exact congrFun (List.ofFn_inj.mp (congrArg Subtype.val h)) i
    · rintro ⟨word,hperm⟩
      have size : word.length = n := by simpa using hperm.length_eq
      have nodup := hperm.nodup_iff.mpr List.nodup_range
      let get (i : Fin n) : Fin n :=
        ⟨word.get (Fin.cast size.symm i),List.mem_range.mp
          (hperm.mem_iff.mp (List.getElem_mem (by simp [size])))⟩
      have getInj : Injective get := by
        intro i j h
        apply Fin.ext
        apply nodup.eq_of_getElem_eq (i := i.val) (j := j.val)
          (by rw [size]; exact i.isLt) (by rw [size]; exact j.isLt)
        exact congrArg Fin.val h
      let p := Equiv.ofBijective get ⟨getInj,Finite.surjective_of_injective getInj⟩
      refine ⟨p,Subtype.ext ?_⟩
      refine List.ext_get (by simp [size]) (fun i hi hj => ?_)
      rw [List.get_ofFn]
      rfl)

theorem zhaoPair2Card (n : ℕ) :
    ((Finset.univ.filter (fun p : Equiv.Perm (Fin n) => zhaoA007317Pair2IsSortable p = true)).card) =
      Nat.card (ZhaoPair2GoodWords n) := by
  let p (π : Perm (Fin n)) := zhaoA007317Pair2IsSortable π = true
  let q (w : ZhaoPair2Words n) := zhaoAvoid231 (zhaoPair2sort w.val [])
  let mid : {w : ZhaoPair2Words n // q w} ≃ ZhaoPair2GoodWords n :=
    { toFun := fun w => ⟨w.val.val,w.val.prop,w.prop⟩
      invFun := fun w => ⟨⟨w.val,w.prop.1⟩,w.prop.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let e : {π // p π} ≃ ZhaoPair2GoodWords n :=
    ((zhaoPair2WordEquiv n).subtypeEquiv (fun π => by
      change zhaoA007317Pair2IsSortable π = true ↔
        zhaoAvoid231 (zhaoPair2sort (List.ofFn (fun i => (π i).val)) [])
      simp only [zhaoA007317Pair2IsSortable,Bool.not_eq_true']
      rw [show (List.finRange n).map (fun i => (π i).val) =
        List.ofFn (fun i => (π i).val) by
        simp [List.finRange,List.map_ofFn,Function.comp_def]]
      exact zhaoContains_false_iff _)).trans mid
  have : DecidablePred p := fun _ => inferInstanceAs (Decidable (_ = true))
  rw [Nat.card_congr e.symm,Nat.card_eq_fintype_card,Fintype.card_subtype p]
  congr 1
  ext π
  simp [p]

theorem zhaoBlocksCard (m k : ℕ) (positive : 0 < k) :
    Nat.card (ZhaoBlocks m k) = (m+k-1).choose m * catalan m := by
  rw [Nat.card_congr (zhaoBlockDecoration _ _).symm,Nat.card_congr (zhaoLayoutEquiv _ _).symm]
  cases m with
  | zero => simp [zhaoLayouts_zero]
  | succ m =>
    rw [zhaoLayoutCard_succ m k positive,show m+1+k-1 = m+k by omega]

theorem wishpool_solution : wishpool_target_prop := by
  intro n hn
  rw [zhaoPair2Card,Nat.card_congr (zhaoBlockInputEquiv n hn).symm]
  classical
  let (m : Fin n) : Finite (ZhaoBlocks m.val (n-m.val)) := by
    have : Finite (ZhaoPair2GoodWords n) := by
      let e := (zhaoPair2WordEquiv n)
      have : Finite (ZhaoPair2Words n) := Finite.of_equiv _ e
      exact Finite.of_injective (fun w : ZhaoPair2GoodWords n => (⟨w.val,w.prop.1⟩ : ZhaoPair2Words n))
        (fun a b he => Subtype.ext (congrArg (fun w : ZhaoPair2Words n => w.val) he))
    exact Finite.of_injective
      (fun b : ZhaoBlocks m.val (n-m.val) => zhaoBlockInputEquiv n hn ⟨m,b⟩)
      (fun a b h => by
        have e := (zhaoBlockInputEquiv n hn).injective h
        exact eq_of_heq (Sigma.mk.inj_iff.mp e).2)
  let (m : Fin n) : Fintype (ZhaoBlocks m.val (n-m.val)) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card,Fintype.card_sigma,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro m _
  rw [← Nat.card_eq_fintype_card,zhaoBlocksCard _ _ (Nat.sub_pos_of_lt m.isLt),
    Nat.add_sub_of_le m.isLt.le]

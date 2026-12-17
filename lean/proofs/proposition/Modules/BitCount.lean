import PaintTree

instance zhaoBitsFinite (m b : ℕ) : Finite (ZhaoBits m b) :=
  Finite.of_injective (fun w : ZhaoBits m b =>
    fun i : Fin m => w.val.get (Fin.cast w.prop.1.symm i)) (by
      intro a b eqn
      apply Subtype.ext
      apply List.ext_get (a.prop.1.trans b.prop.1.symm)
      intro i hi hj
      have h := congrFun eqn ⟨i,by simpa only [a.prop.1] using hi⟩
      exact h)

def zhaoBitsStep (m b : ℕ) : ZhaoBits (m+1) (b+1) ≃ ZhaoBits m b ⊕ ZhaoBits m (b+1) where
  toFun l := by
    obtain ⟨xs,hlen,hcnt⟩ := l
    cases xs with
    | nil => simp at hlen
    | cons hd tail =>
      cases hd
      · exact Sum.inr ⟨tail,Nat.succ.inj hlen, by simpa using hcnt⟩
      · exact Sum.inl ⟨tail,Nat.succ.inj hlen, by simpa using hcnt⟩
  invFun
    | .inl a => ⟨true :: a.val, by simp [a.prop.1], by simp [a.prop.2]⟩
    | .inr a => ⟨false :: a.val, by simp [a.prop.1], by simp [a.prop.2]⟩
  left_inv l := by
    obtain ⟨xs,len,cnt⟩ := l
    cases xs with
    | nil => simp at len
    | cons hd tail => cases hd <;> rfl
  right_inv s := by cases s <;> rfl

theorem zhaoBitsCard (m b : ℕ) : Nat.card (ZhaoBits m b) = m.choose b := by
  induction m generalizing b with
  | zero =>
    cases b with
    | zero =>
      have : Unique (ZhaoBits 0 0) := {
        default := ⟨[],rfl,rfl⟩
        uniq := fun t => Subtype.ext (List.length_eq_zero_iff.mp t.prop.1) }
      simp
    | succ b =>
      have : IsEmpty (ZhaoBits 0 (b+1)) := ⟨by
        intro a
        have he := List.length_eq_zero_iff.mp a.prop.1
        have hc := a.prop.2
        simp [he] at hc⟩
      simp
  | succ m ih =>
    cases b with
    | zero =>
      have : Unique (ZhaoBits (m+1) 0) := {
        default := ⟨List.replicate (m+1) false,by simp,by rw [List.count_replicate]; rfl⟩
        uniq := fun t => Subtype.ext (by
          have h : ∀ a ∈ t.val, a = false := by
            intro a hm
            cases a with
            | false => rfl
            | true =>
              have hn := List.count_pos_iff.mpr hm
              rw [t.prop.2] at hn
              exact (Nat.lt_irrefl 0 hn).elim
          simpa [t.prop.1] using List.eq_replicate_of_mem h) }
      simp
    | succ b =>
      rw [Nat.card_congr (zhaoBitsStep m b),Nat.card_sum,ih,ih,Nat.choose_succ_succ]

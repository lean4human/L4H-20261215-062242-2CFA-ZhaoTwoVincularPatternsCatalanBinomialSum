import ForestLayoutEquiv

def zhaoColorDecode : BinaryTree Bool → ZhaoPacketPart × ZhaoPacketForest
  | .nil => (.nil,.nil)
  | .node mark a b =>
    let (l,c) := zhaoColorDecode a
    let (r,s) := zhaoColorDecode b
    let p := ZhaoPacket.node l c r
    if mark then (.nil,.cons p s) else (.packet p,s)

def zhaoColorEncode : ZhaoPacketPart → ZhaoPacketForest → BinaryTree Bool
  | .nil,.nil => .nil
  | .nil,.cons (.node l c r) s => .node true (zhaoColorEncode l c) (zhaoColorEncode r s)
  | .packet (.node l c r),s => .node false (zhaoColorEncode l c) (zhaoColorEncode r s)
termination_by p f => sizeOf p + sizeOf f
decreasing_by all_goals simp_wf; omega

theorem zhaoColorDecode_encode (p : ZhaoPacketPart) (f : ZhaoPacketForest) :
    zhaoColorDecode (zhaoColorEncode p f) = (p,f) := by
  induction p,f using zhaoColorEncode.induct <;> simp [zhaoColorEncode,zhaoColorDecode, *]

theorem zhaoColorEncode_decode (t : BinaryTree Bool) :
    zhaoColorEncode (zhaoColorDecode t).1 (zhaoColorDecode t).2 = t := by
  induction t with
  | nil => simp [zhaoColorEncode,zhaoColorDecode]
  | node mark a b iha ihb =>
    cases mark <;> simp [zhaoColorDecode,zhaoColorEncode,iha,ihb]

def zhaoColoredRoot : BinaryTree Bool → Prop
  | .nil => True
  | .node mark _ _ => mark = true

theorem zhaoColorEncode_forest (t : BinaryTree Bool) :
    zhaoColoredRoot t ↔ (zhaoColorDecode t).1 = .nil := by
  cases t with
  | nil => simp [zhaoColoredRoot,zhaoColorDecode]
  | node mark a b =>
    cases mark <;> simp [zhaoColoredRoot,zhaoColorDecode]

def zhaoColoredForestEquiv : ZhaoPacketForest ≃ {t : BinaryTree Bool // zhaoColoredRoot t} where
  toFun f := ⟨zhaoColorEncode .nil f, by
    rw [zhaoColorEncode_forest,zhaoColorDecode_encode]⟩
  invFun t := (zhaoColorDecode t.1).2
  left_inv f := by
    change (zhaoColorDecode (zhaoColorEncode .nil f)).2 = f
    rw [zhaoColorDecode_encode]
  right_inv t := by
    apply Subtype.ext
    change zhaoColorEncode .nil (zhaoColorDecode t.val).2 = t.val
    conv_lhs => rw [← (zhaoColorEncode_forest t.val).mp t.prop]
    exact zhaoColorEncode_decode t.val

def zhaoColorBits : BinaryTree Bool → List Bool
  | .nil => []
  | .node bit a b => bit :: (zhaoColorBits a ++ zhaoColorBits b)

theorem zhaoColorBits_length (t : BinaryTree Bool) :
    (zhaoColorBits t).length = t.numNodes := by
  induction t with
  | nil => rfl
  | node bit a b ha hb =>
    simp [zhaoColorBits,ha,hb]

theorem zhaoColorCount_forest_cons (p : ZhaoPacket) (f : ZhaoPacketForest) :
    (ZhaoPacketForest.cons p f).layout.2.length =
      1 + f.layout.2.length + (p.contexts.map (fun x => x.2.length)).sum := by
  have h (ls : List ZhaoRawLayout) :
      (ls.flatMap Prod.snd).length = (ls.map (fun x => x.2.length)).sum := by
    induction ls with
    | nil => rfl
    | cons l ls ih => simp [ih]
  simp only [ZhaoPacketForest.layout,List.length_cons,List.length_append,h,List.map_reverse,
    List.sum_reverse]
  omega

theorem zhaoColorEncode_size (p : ZhaoPacketPart) (f : ZhaoPacketForest) :
    (zhaoColorEncode p f).numNodes =
      p.shape.numNodes + (p.contexts.map (fun x => x.1.numNodes)).sum + f.layout.1.numNodes := by
  induction p,f using zhaoColorEncode.induct with
  | case1 => simp [zhaoColorEncode,ZhaoPacketPart.shape,ZhaoPacketPart.contexts,ZhaoPacketForest.layout]
  | case2 l c r s ihl ihr =>
    simp only [zhaoColorEncode,BinaryTree.numNodes,ihl,ihr,ZhaoPacketPart.shape,
      ZhaoPacketPart.contexts,List.map_nil,List.sum_nil,Nat.zero_add,ZhaoPacketForest.layout,
      zhaoSpine_size,ZhaoPacket.shape,ZhaoPacket.contexts,
      List.map_append,List.map_cons,List.sum_append,List.sum_cons,zhaoLayoutSize,List.map_map,
      Function.comp_def,List.length_append,List.length_map,List.length_singleton,
      ZhaoPacketPart.contexts_length]
    ac_rfl
  | case3 l c r s ihl ihr =>
    simp only [zhaoColorEncode,BinaryTree.numNodes,ihl,ihr,ZhaoPacketPart.shape,
      ZhaoPacketPart.contexts,ZhaoPacket.contexts,ZhaoPacket.shape,List.map_append,
      List.map_cons,List.sum_append,List.sum_cons,List.map_nil,List.sum_nil,Nat.add_zero]
    omega

theorem zhaoColorEncode_marks (p : ZhaoPacketPart) (f : ZhaoPacketForest) :
    (zhaoColorBits (zhaoColorEncode p f)).count true =
      (p.contexts.map (fun x => x.2.length)).sum + f.layout.2.length := by
  induction p,f using zhaoColorEncode.induct with
  | case1 => simp [zhaoColorEncode,zhaoColorBits,ZhaoPacketPart.contexts,ZhaoPacketForest.layout]
  | case2 l c r s ihl ihr =>
    simp only [zhaoColorEncode,zhaoColorBits,List.count_cons_self,List.count_append,ihl,ihr,
      ZhaoPacketPart.contexts,List.map_nil,List.sum_nil,Nat.zero_add,zhaoColorCount_forest_cons,
      ZhaoPacket.contexts,List.map_append,List.map_cons,List.sum_append,List.sum_cons]
    omega
  | case3 l c r s ihl ihr =>
    simp only [zhaoColorEncode,zhaoColorBits,List.count_cons,List.count_append,ihl,ihr,
      ZhaoPacketPart.contexts,ZhaoPacket.contexts,List.map_append,List.map_cons,List.sum_append,
      List.sum_cons,List.map_nil,List.sum_nil, show (false == true) = false by decide, Bool.false_eq_true, ite_false, Nat.add_zero]
    omega

import H19EnumScan
import NumberPureProof107

/-! Bridge the standalone list-based native replay to the exact
rooted-frame enumeration, retaining a representative up to congruence at
every stage. Lexicographic minimality is not required for completeness:
whichever normalized image the canonicalizer selects is congruent. -/
namespace F17.H19PureBridge

open Friedman17.Witness
open F17.H19Scan

abbrev LShape := NumberPure.S

theorem congruent_transitive {A B C : Shape} (h : Congruent A B)
    (h' : Congruent B C) : Congruent A C := by
  obtain ⟨a,t,rfl⟩ := h
  obtain ⟨b,u,rfl⟩ := h'
  refine ⟨compO b a, shift u (rot b t), ?_⟩
  simp only [act, Finset.image_image]
  congr 1
  funext p
  simp only [Function.comp_apply]
  rw [← rot_comp, rot_shift]
  apply Prod.ext <;> simp [shift, add_assoc]

theorem congruent_self (A : Shape) : Congruent A A :=
  ⟨unitO,(0,0),by simp [act,shift]⟩

theorem finite_add (p q : Point) : NumberPure.add p q = shift p q := rfl

theorem finite_sub (p q : Point) : NumberPure.sub p q = delta p q := rfl

theorem add_sub_cancel (a b : Point) : NumberPure.add (NumberPure.sub a b) b = a := by
  apply Prod.ext <;> simp [NumberPure.add, NumberPure.sub]

theorem sub_add_cancel (a b : Point) : NumberPure.sub (NumberPure.add a b) b = a := by
  apply Prod.ext <;> simp [NumberPure.add, NumberPure.sub]

theorem pure_dirs_iff {p q : Point} : q ∈ NumberPure.dirs.map (NumberPure.add p) ↔ Adj p q := by
  rcases p with ⟨x,y⟩
  rcases q with ⟨u,v⟩
  simp only [NumberPure.dirs, List.map_cons, List.map_nil, NumberPure.add, List.mem_cons,
    List.not_mem_nil, or_false, Adj, Prod.mk.injEq, Prod.fst, Prod.snd]
  omega

theorem pure_rotation_mem (s : LShape) (a : Orient) :
    s.map (rot a) ∈ NumberPure.os s := by
  rcases a with ⟨i,j,k⟩
  have hunit : rot (false,false,false) = id := funext rot_unit
  cases i <;> cases j <;> cases k <;> simp [NumberPure.os, rot, diag, hunit]

theorem pure_rotation_sound {s u : LShape} (h : u ∈ NumberPure.os s) :
    ∃ a : Orient, u = s.map (rot a) := by
  simp only [NumberPure.os, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨unitO, ?_⟩
    have hunit : rot unitO = id := funext rot_unit
    rw [hunit, List.map_id]
  · exact ⟨(false,false,true), by rfl⟩
  · exact ⟨(false,true,false), by rfl⟩
  · exact ⟨(false,true,true), by rfl⟩
  · exact ⟨(true,false,false), by rfl⟩
  · exact ⟨(true,false,true), by rfl⟩
  · exact ⟨(true,true,false), by rfl⟩
  · exact ⟨(true,true,true), by rfl⟩

def normShift (s : LShape) : Point :=
  ((s.map Prod.fst).min?.getD 0,(s.map Prod.snd).min?.getD 0)

theorem norm_rot_act (s : LShape) (a : Orient) :
    (NumberPure.norm (s.map (rot a))).toFinset =
      act a (negate (normShift (s.map (rot a)))) s.toFinset := by
  ext p
  simp only [NumberPure.norm, List.mem_toFinset, List.mem_mergeSort, List.mem_map,
    act, Finset.mem_image]
  have eq (x : Point) :
      NumberPure.sub (rot a x) (normShift (s.map (rot a))) =
        shift (negate (normShift (s.map (rot a)))) (rot a x) := by
    apply Prod.ext <;> simp [NumberPure.sub, shift, negate] <;> omega
  constructor
  · rintro ⟨y,⟨x,hx,rfl⟩,hy⟩
    exact ⟨x,hx, (eq x).symm.trans hy⟩
  · rintro ⟨x,hx,hy⟩
    exact ⟨rot a x,⟨x,hx,rfl⟩,(eq x).trans hy⟩

theorem norm_congruent_of_os {s u : LShape} (h : u ∈ NumberPure.os s) :
    Congruent s.toFinset (NumberPure.norm u).toFinset := by
  obtain ⟨a,rfl⟩ := pure_rotation_sound h
  exact ⟨a,_,(norm_rot_act s a).symm⟩

theorem pure_canon_congruent (s : LShape) :
    Congruent s.toFinset (NumberPure.canon s).toFinset := by
  let step (a t : LShape) := let b := NumberPure.norm t
      if List.lex b a NumberPure.ltP then b else a
  have aux (ts : List LShape) (ht : ∀ t ∈ ts, t ∈ NumberPure.os s)
      (g : LShape) (hg : Congruent s.toFinset g.toFinset) :
      Congruent s.toFinset (ts.foldl step g).toFinset := by
    induction ts generalizing g with
    | nil => exact hg
    | cons z zs ih =>
      exact ih (fun t h => ht t (List.mem_cons_of_mem z h)) _ (by
        dsimp only [step]
        split
        · exact norm_congruent_of_os (ht z (List.mem_cons_self ..))
        · exact hg)
  exact aux (NumberPure.os s) (fun _ e => e) _ (norm_congruent_of_os (by simp [NumberPure.os]))

theorem pure_dedup_mem {α : Type} [BEq α] [Hashable α] [LawfulBEq α] [LawfulHashable α]
    {xs : List α} {a : α} :
    a ∈ NumberPure.dedup xs ↔ a ∈ xs := mem_hashDedup

theorem toFinset_add_map (s : LShape) (t : Point) :
    (s.map (NumberPure.add t)).toFinset = act unitO t s.toFinset := by
  ext p
  simp only [List.mem_toFinset, List.mem_map, act, Finset.mem_image, rot_unit, finite_add]

theorem pure_norm_placement {q : LShape} {u : Shape}
    (hc : Congruent q.toFinset u) :
    ∃ r ∈ NumberPure.dedup ((NumberPure.os q).map NumberPure.norm),
      ∃ t, (r.map (NumberPure.add t)).toFinset = u := by
  obtain ⟨o,t,rfl⟩ := hc
  let r := NumberPure.norm (q.map (rot o))
  refine ⟨r, pure_dedup_mem.mpr (List.mem_map.mpr ⟨_, pure_rotation_mem q o,rfl⟩),
    shift t (normShift (q.map (rot o))), ?_⟩
  rw [toFinset_add_map, norm_rot_act]
  unfold act
  rw [Finset.image_image]
  congr 1
  funext p
  simp only [Function.comp_apply, rot_unit]
  apply Prod.ext <;> simp [shift, negate] <;> omega

theorem pure_append_complete {p q : LShape} {u : Shape}
    (hc : Congruent q.toFinset u) (hd : Disjoint p.toFinset u)
    (ht : ∃ a ∈ p.toFinset, ∃ b ∈ u, Adj a b) :
    ∃ z ∈ NumberPure.appendFan p (NumberPure.dedup ((NumberPure.os q).map NumberPure.norm)),
      z.toFinset = p.toFinset ∪ u := by
  obtain ⟨a,ha,b,hb,hab⟩ := ht
  obtain ⟨r,hr,t,hru⟩ := pure_norm_placement hc
  have hbN : b ∉ p := fun h => Finset.disjoint_left.mp hd (List.mem_toFinset.mpr h) hb
  have hb' : b ∈ (r.map (NumberPure.add t)).toFinset := hru.symm ▸ hb
  obtain ⟨c,hc',hbc⟩ := List.mem_map.mp (List.mem_toFinset.mp hb')
  let bd : List Point :=
    (NumberPure.dedup (p.flatMap (fun x => NumberPure.dirs.map (NumberPure.add x)))).filter
      (fun x => !p.contains x)
  have hbBd : b ∈ bd := by
    apply List.mem_filter.mpr
    refine ⟨pure_dedup_mem.mpr (List.mem_flatMap.mpr
      ⟨a, List.mem_toFinset.mp ha, pure_dirs_iff.mpr hab⟩), ?_⟩
    simp [List.contains_iff, hbN]
  have ht' : t ∈ NumberPure.dedup (bd.flatMap (fun x => r.map (NumberPure.sub x))) := by
    apply pure_dedup_mem.mpr
    refine List.mem_flatMap.mpr ⟨b,hbBd,List.mem_map.mpr ⟨c,hc',?_⟩⟩
    rw [← hbc, sub_add_cancel]
  refine ⟨r.map (NumberPure.add t) ++ p, ?_, ?_⟩
  · unfold NumberPure.appendFan
    apply List.mem_flatMap.mpr
    refine ⟨r,hr,List.mem_filterMap.mpr ⟨t,ht',?_⟩⟩
    have hall : (r.map (NumberPure.add t)).all (fun x => !p.contains x) = true := by
      apply List.all_eq_true.mpr
      intro x hx
      have hxu : x ∈ u := hru ▸ List.mem_toFinset.mpr hx
      have hxp : x ∉ p := fun hh => Finset.disjoint_left.mp hd (List.mem_toFinset.mpr hh) hxu
      simp [List.contains_iff, hxp]
    change (if (r.map (NumberPure.add t)).all (fun x => !p.contains x) = true then
      some (r.map (NumberPure.add t) ++ p) else none) = some (r.map (NumberPure.add t) ++ p)
    rw [if_pos hall]
  · rw [List.toFinset_append, hru, Finset.union_comm]

private theorem raw_boundary_sound {p : Shape} {b : Point} (h : b ∈ boundary p) :
    ∃ a ∈ p, Adj a b := by
  unfold boundary at h
  obtain ⟨a,ha,hab⟩ := List.mem_flatMap.mp (List.mem_filter.mp (mem_hashDedup.mp h)).1
  exact ⟨a,sorted_mem.mp ha,neighbor_iff.mp hab⟩

private theorem raw_attach_sound {p q s : Shape} (h : s ∈ attachRaw p q) :
    ∃ u : Shape, Congruent q u ∧ Disjoint p u ∧
      (∃ a ∈ p, ∃ b ∈ u, Adj a b) ∧ p ∪ u = s := by
  unfold attachRaw at h
  obtain ⟨o,_,ho⟩ := List.mem_flatMap.mp (mem_dedupShapes.mp h)
  unfold attachOne at ho
  obtain ⟨t,ht,he⟩ := List.mem_filterMap.mp ho
  rw [rotatedList_eq_act] at he
  change (if Disjoint p (act o t q) then some (p ∪ act o t q) else none) = some s at he
  split at he
  next hd =>
    obtain ⟨b,hb,hbt⟩ := List.mem_flatMap.mp (mem_hashDedup.mp ht)
    obtain ⟨rc,hrc,hrct⟩ := List.mem_map.mp hbt
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hrc
    subst t
    obtain ⟨a,ha,hab⟩ := raw_boundary_sound hb
    have hbu : b ∈ act o (delta b (rot o c)) q := Finset.mem_image.mpr
      ⟨c,sorted_mem.mp hc,add_sub_cancel _ _⟩
    exact ⟨_,⟨o,_,rfl⟩,hd,⟨a,ha,b,hbu,hab⟩,Option.some.inj he⟩
  next hn => exact Option.noConfusion he

theorem disjoint_act {A B : Shape} (a : Orient) (t : Point) (h : Disjoint A B) :
    Disjoint (act a t A) (act a t B) := by
  apply Finset.disjoint_left.mpr
  intro p hA hB
  obtain ⟨x,hx,he⟩ := Finset.mem_image.mp hA
  obtain ⟨y,hy,he'⟩ := Finset.mem_image.mp hB
  have hxy : x = y := acting_injective a t (he.trans he'.symm)
  exact Finset.disjoint_left.mp h hx (hxy.symm ▸ hy)

theorem pure_grow_cover {xs : List Shape} {ps : List LShape} {q : LShape} {s : Shape}
    (h : ∀ p ∈ xs, ∃ p' ∈ ps, Congruent p p'.toFinset)
    (hs : s ∈ grow xs q.toFinset) :
    ∃ s' ∈ NumberPure.grow ps q, Congruent s s'.toFinset := by
  obtain ⟨p,hp,hps⟩ := mem_grow.mp hs
  obtain ⟨p',hp',a,t,hC⟩ := h p hp
  obtain ⟨u,hqu,hpu,⟨x,hx,y,hy,hxy⟩,rfl⟩ := raw_attach_sound hps
  let U := act a t u
  have hU : Congruent q.toFinset U := congruent_transitive hqu ⟨a,t,rfl⟩
  have hd : Disjoint p'.toFinset U := hC ▸ disjoint_act a t hpu
  have htouch : ∃ A ∈ p'.toFinset, ∃ B ∈ U, Adj A B := by
    rw [← hC]
    exact ⟨shift t (rot a x),Finset.mem_image_of_mem _ hx,
      shift t (rot a y),Finset.mem_image_of_mem _ hy,acting_adj a t hxy⟩
  obtain ⟨z,hz,hzu⟩ := pure_append_complete hU hd htouch
  have hzz : Congruent (p ∪ u) z.toFinset := ⟨a,t,by
    rw [hzu, ← hC]
    exact Finset.image_union _ _⟩
  refine ⟨NumberPure.canon z, ?_, congruent_transitive hzz (pure_canon_congruent z)⟩
  exact pure_dedup_mem.mpr (List.mem_flatMap.mpr
    ⟨p',hp',List.mem_map.mpr ⟨z,hz,rfl⟩⟩)

theorem frames19_covered_by_pure {d : LShape} {F : Shape}
    (h : F ∈ frames19 d.toFinset) :
    ∃ G ∈ NumberPure.frames d, Congruent F G.toFinset := by
  let u : LShape := [(0,0)]
  have hu : u.toFinset = unitShape := rfl
  have h0 (p : Shape) (hp : p ∈ [d.toFinset]) :
      ∃ p' ∈ [d], Congruent p p'.toFinset := by
    obtain rfl := List.mem_singleton.mp hp
    exact ⟨d,List.mem_singleton_self _,congruent_self _⟩
  have hDD (p : Shape) (hp : p ∈ grow [d.toFinset] d.toFinset) :
      ∃ p' ∈ NumberPure.grow [d] d, Congruent p p'.toFinset := pure_grow_cover h0 hp
  have hDU (p : Shape) (hp : p ∈ grow [d.toFinset] u.toFinset) :
      ∃ p' ∈ NumberPure.grow [d] u, Congruent p p'.toFinset := pure_grow_cover h0 hp
  have hDDD (p : Shape) (hp : p ∈ grow (grow [d.toFinset] d.toFinset) d.toFinset) :
      ∃ p' ∈ NumberPure.grow (NumberPure.grow [d] d) d, Congruent p p'.toFinset :=
    pure_grow_cover hDD hp
  have hDDU (p : Shape) (hp : p ∈ dedupShapes
      (grow (grow [d.toFinset] d.toFinset) u.toFinset ++
        grow (grow [d.toFinset] u.toFinset) d.toFinset)) :
      ∃ p' ∈ NumberPure.dedup (NumberPure.grow (NumberPure.grow [d] d) u ++
        NumberPure.grow (NumberPure.grow [d] u) d), Congruent p p'.toFinset := by
    rcases List.mem_append.mp (mem_dedupShapes.mp hp) with e|e
    · obtain ⟨p',hp',he⟩ := pure_grow_cover hDD e
      exact ⟨p',pure_dedup_mem.mpr (List.mem_append_left _ hp'),he⟩
    · obtain ⟨p',hp',he⟩ := pure_grow_cover hDU e
      exact ⟨p',pure_dedup_mem.mpr (List.mem_append_right _ hp'),he⟩
  unfold frames19 at h
  simp only [← hu] at h
  rcases List.mem_append.mp (mem_dedupShapes.mp h) with e|e
  · obtain ⟨p',hp',he⟩ := pure_grow_cover hDDD e
    exact ⟨p',pure_dedup_mem.mpr (List.mem_append_left _ hp'),he⟩
  · obtain ⟨p',hp',he⟩ := pure_grow_cover hDDU e
    exact ⟨p',pure_dedup_mem.mpr (List.mem_append_right _ hp'),he⟩

theorem pure_candidate_of_three_donors {d : LShape} {F : Shape}
    (hD : d.toFinset.card = 6) (hF : Connected F) (harea : F.card = 19)
    (hP : AtLeast F d.toFinset 3) :
    ∃ G ∈ NumberPure.frames d, Congruent F G.toFinset := by
  obtain ⟨r,hr,hc⟩ := H19EnumScan.scanned_candidate_of_three_donors hD hF harea hP
  obtain ⟨q,hq,hcq⟩ := frames19_covered_by_pure hr
  exact ⟨q,hq,congruent_transitive hc hcq⟩

#print axioms pure_candidate_of_three_donors

end F17.H19PureBridge

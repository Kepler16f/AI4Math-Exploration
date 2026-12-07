
import H19PureBridge

/- The standalone program's placement and packing tests are sound and complete
for the existing finite-set model. -/
namespace F17.NumberPurePack
open Friedman17.Witness
open F17.NumberPure F17.H19PureBridge

set_option maxRecDepth 100000
set_option maxHeartbeats 500000

def orientationsList (q : S) : List S := dedup ((os q).map norm)

private theorem orientations_sound {q r : S} (h : r ∈ orientationsList q) :
    Congruent q.toFinset r.toFinset := by
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp (pure_dedup_mem.mp h)
  exact norm_congruent_of_os hz

private def placeAt (f z : S) (x : P) : Option S :=
  let p := z.map (add (sub x (z.headD (0,0))))
  if p.all f.contains then some p else none

private def slotChoices (f z : S) : List S := f.filterMap (placeAt f z)

private theorem slots_eq (f q : S) :
    slots f q = (orientationsList q).flatMap (slotChoices f) := rfl

private theorem slots_sound {f q r : S} (h : r ∈ NumberPure.slots f q) :
    r.toFinset ⊆ f.toFinset ∧ Congruent q.toFinset r.toFinset := by
  rw [slots_eq] at h
  obtain ⟨z,hz,hr⟩ := List.mem_flatMap.mp h
  rw [slotChoices] at hr
  obtain ⟨x,hx,he⟩ := List.mem_filterMap.mp hr
  change (if (z.map (add (sub x (z.headD (0,0))))).all f.contains then
    some (z.map (add (sub x (z.headD (0,0))))) else none) = some r at he
  split at he
  next hh =>
    obtain rfl := (Option.some.inj he).symm
    refine ⟨?_,?_⟩
    · intro a ha
      exact List.mem_toFinset.mpr (List.contains_iff.mp (List.all_eq_true.mp hh a (List.mem_toFinset.mp ha)))
    · exact congruent_transitive (orientations_sound hz)
        ⟨unitO,sub x (z.headD (0,0)),(toFinset_add_map z _).symm⟩
  next hh => exact Option.noConfusion he

private theorem slots_complete {f q : S} {r : Shape} (hq : q.toFinset.Nonempty)
    (hsub : r ⊆ f.toFinset) (hc : Congruent q.toFinset r) :
    ∃ s ∈ NumberPure.slots f q, s.toFinset = r := by
  obtain ⟨z,hz,d,hmap⟩ := pure_norm_placement hc
  have hz' : z ∈ orientationsList q := hz
  have hzn : z.toFinset.Nonempty := by
    obtain ⟨a,t,he⟩ := orientations_sound hz'
    rw [← he]
    exact hq.image _
  have hza : z.headD (0,0) ∈ z := by
    cases hzList : z with
    | nil => simp [hzList] at hzn
    | cons a s => simp [hzList]
  let x := add d (z.headD (0,0))
  let s := z.map (add d)
  have hs : s.toFinset = r := hmap
  have hx : x ∈ f := by
    apply List.mem_toFinset.mp
    apply hsub
    rw [← hs]
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,hza,rfl⟩)
  refine ⟨s,?_,hs⟩
  rw [slots_eq]
  apply List.mem_flatMap.mpr
  refine ⟨z,hz',?_⟩
  rw [slotChoices]
  refine List.mem_filterMap.mpr ⟨x,hx,?_⟩
  change (if (z.map (add (sub x (z.headD (0,0))))).all f.contains then
    some (z.map (add (sub x (z.headD (0,0))))) else none) = some s
  rw [show sub x (z.headD (0,0)) = d from H19PureBridge.sub_add_cancel _ _]
  have hh : s.all f.contains = true := List.all_eq_true.mpr (fun y hy =>
    List.contains_iff.mpr (List.mem_toFinset.mp (hsub (by rw [← hs]; exact List.mem_toFinset.mpr hy))))
  exact if_pos hh

theorem slots_mem_iff {f q : S} {r : Shape} (hq : q.toFinset.Nonempty) :
    r ∈ ((NumberPure.slots f q).map List.toFinset).toFinset ↔
      r ⊆ f.toFinset ∧ Congruent q.toFinset r := by
  rw [List.mem_toFinset,List.mem_map]
  constructor
  · rintro ⟨s,hs,rfl⟩
    exact slots_sound hs
  · rintro ⟨hs,hc⟩
    exact slots_complete hq hs hc

private def listFamily (rs : List S) : Finset Shape :=
  (rs.map List.toFinset).toFinset

private theorem mem_listFamily {rs : List S} {r : Shape} :
    r ∈ listFamily rs ↔ ∃ s ∈ rs, s.toFinset = r := by
  rw [listFamily,List.mem_toFinset,List.mem_map]

private def away (s r : S) : Bool := r.all (fun q => !s.contains q)

private theorem away_iff (s r : S) : away s r = true ↔ Disjoint s.toFinset r.toFinset := by
  rw [away,List.all_eq_true,Finset.disjoint_left]
  constructor
  · intro h x hx hr
    have hh := h x (List.mem_toFinset.mp hr)
    simp at hh
    exact hh (List.mem_toFinset.mp hx)
  · intro h x hx
    have hxs : ¬ x ∈ s := fun hs => h (List.mem_toFinset.mpr hs) (List.mem_toFinset.mpr hx)
    cases hc : s.contains x with
    | false => rfl
    | true => exact False.elim (hxs (List.contains_iff.mp hc))

private theorem member_tail_of_ne {s : S} {ss : List S} {v : Shape}
    (hv : v ∈ listFamily (s::ss)) (hn : v ≠ s.toFinset) :
    ∃ r ∈ ss, r.toFinset = v := by
  obtain ⟨r,hr,he⟩ := mem_listFamily.mp hv
  exact ⟨r, (List.mem_cons.mp hr).resolve_left (fun e => hn (he.symm.trans (congrArg _ e))), he⟩

private theorem packable_cons_iff {s : S} {ss : List S} {k : Nat} (hn : s.toFinset.Nonempty) :
    PackableIn (listFamily (s::ss)) (k+1) ↔
      PackableIn (listFamily (ss.filter (away s))) k ∨ PackableIn (listFamily ss) (k+1) := by
  constructor
  · rintro ⟨T,hT,hk,hdis⟩
    by_cases hST : s.toFinset ∈ T
    · refine Or.inl ⟨T.erase s.toFinset,?_,?_,?_⟩
      · intro v hv
        obtain ⟨hvne,hvT⟩ := Finset.mem_erase.mp hv
        obtain ⟨r,hr,he⟩ := member_tail_of_ne (hT hvT) hvne
        refine mem_listFamily.mpr ⟨r,List.mem_filter.mpr ⟨hr,(away_iff _ _).mpr ?_⟩,he⟩
        rw [he]
        exact hdis hST hvT (Ne.symm hvne)
      · rw [Finset.card_erase_of_mem hST,hk] <;> omega
      · intro a ha b hb he
        exact hdis (Finset.erase_subset _ _ ha) (Finset.erase_subset _ _ hb) he
    · refine Or.inr ⟨T,?_,hk,hdis⟩
      intro v hv
      exact mem_listFamily.mpr (member_tail_of_ne (hT hv) (fun he => hST (he ▸ hv)))
  · rintro (⟨T,hT,hk,hdis⟩|⟨T,hT,hk,hdis⟩)
    · have hsd (v : Shape) (hv : v ∈ T) : Disjoint s.toFinset v := by
        obtain ⟨r,hr,rfl⟩ := mem_listFamily.mp (hT hv)
        exact (away_iff _ _).mp (List.mem_filter.mp hr).2
      have hST : s.toFinset ∉ T := by
        intro h
        obtain ⟨x,hx⟩ := hn
        exact (Finset.disjoint_left.mp (hsd _ h)) hx hx
      refine ⟨insert s.toFinset T,?_,by rw [Finset.card_insert_of_not_mem hST,hk],?_⟩
      · intro v hv
        rcases Finset.mem_insert.mp hv with rfl|hv
        · exact mem_listFamily.mpr ⟨s,by simp,rfl⟩
        · obtain ⟨r,hr,he⟩ := mem_listFamily.mp (hT hv)
          exact mem_listFamily.mpr ⟨r,List.mem_cons_of_mem _ (List.mem_filter.mp hr).1,he⟩
      · intro a ha b hb hab
        rcases Finset.mem_insert.mp ha with rfl|ha
        · exact hsd b ((Finset.mem_insert.mp hb).resolve_left (Ne.symm hab))
        · rcases Finset.mem_insert.mp hb with rfl|hb
          · exact (hsd a ha).symm
          · exact hdis ha hb hab
    · refine ⟨T,?_,hk,hdis⟩
      intro v hv
      obtain ⟨r,hr,he⟩ := mem_listFamily.mp (hT hv)
      exact mem_listFamily.mpr ⟨r,List.mem_cons_of_mem _ hr,he⟩

private theorem packs_cons (s : S) (ss : List S) (k : Nat) :
    NumberPure.packs (s::ss) (k+1) =
      (NumberPure.packs (ss.filter (away s)) k || NumberPure.packs ss (k+1)) := by
  simp only [NumberPure.packs.eq_2,NumberPure.packs.see.eq_2]
  rfl

private theorem packs_iff (rs : List S) (k : Nat)
    (hne : ∀ r ∈ rs, r.toFinset.Nonempty) :
    NumberPure.packs rs k = true ↔ PackableIn (listFamily rs) k := by
  induction k generalizing rs with
  | zero =>
    rw [NumberPure.packs.eq_1]
    constructor
    · intro _
      exact ⟨∅,Finset.empty_subset _,rfl,by simp [DisjointFamily,Set.Pairwise]⟩
    · intro _
      rfl
  | succ k ih =>
    induction rs with
    | nil =>
      constructor
      · intro h
        rw [NumberPure.packs.eq_2,NumberPure.packs.see.eq_1] at h
        exact Bool.noConfusion h
      · rintro ⟨T,hT,hc,_⟩
        have he : T = ∅ := Finset.subset_empty.1 (by simpa [listFamily] using hT)
        simp [he] at hc
    | cons s ss it =>
      have hs : s.toFinset.Nonempty := hne s (by simp)
      have hss : ∀ r ∈ ss, (List.toFinset r).Nonempty :=
        fun r hr => hne r (List.mem_cons_of_mem _ hr)
      have hsf : ∀ r ∈ ss.filter (away s), (List.toFinset r).Nonempty :=
        fun r hr => hss r (List.mem_filter.mp hr).1
      rw [packs_cons, Bool.or_eq_true, ih _ hsf, it hss, packable_cons_iff hs]

theorem has_iff {F Q : NumberPure.S} {k : Nat} (hQ : Q.toFinset.Nonempty) :
    NumberPure.has F Q k = true ↔ AtLeast F.toFinset Q.toFinset k := by
  have hn : ∀ r ∈ NumberPure.slots F Q, r.toFinset.Nonempty := by
    intro r hr
    have he := congruent_card (slots_sound hr).2
    exact Finset.card_pos.mp (by rw [← he]; exact Finset.card_pos.mpr hQ)
  rw [NumberPure.has,packs_iff _ _ hn]
  constructor
  · rintro ⟨T,hT,hcard,hdis⟩
    exact ⟨T,hcard,hdis,fun r hr => (slots_mem_iff hQ).mp (hT hr)⟩
  · rintro ⟨T,hcard,hdis,hT⟩
    exact ⟨T,fun r hr => (slots_mem_iff hQ).mpr (hT r hr),hcard,hdis⟩

#print axioms has_iff

end F17.NumberPurePack

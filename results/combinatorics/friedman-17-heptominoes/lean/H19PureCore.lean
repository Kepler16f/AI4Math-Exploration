import H19PureBridge

/-! Exact donor tilings of connected 12- and 18-cell cores are covered
by two and three successive canonical attachments, respectively. -/

namespace F17.H19PureCore

open Friedman17.Witness Relation Assembly H19PureBridge

set_option maxHeartbeats 750000

def chain (d : NumberPure.S) : ℕ → List NumberPure.S
  | 0 => [d]
  | n+1 => NumberPure.grow (chain d n) d

private theorem hstep {d p' : NumberPure.S} {P U : Shape} {xs : List NumberPure.S}
    (hp : p' ∈ xs) (hc : Congruent P p'.toFinset) (hu : Congruent d.toFinset U)
    (hd : Disjoint P U) (ht : ∃ a ∈ P, ∃ b ∈ U, Adj a b) :
    ∃ s ∈ NumberPure.grow xs d, Congruent (P ∪ U) s.toFinset := by
  have hs := H19Scan.attachRaw_complete hu hd ht
  have hg : P ∪ U ∈ H19Scan.grow [P] d.toFinset := by
    exact H19Scan.mem_grow.mpr ⟨P, by simp, hs⟩
  apply pure_grow_cover (xs := [P]) (ps := xs) (q := d) _ hg
  intro p hx
  obtain rfl := List.mem_singleton.mp hx
  exact ⟨p',hp,hc⟩

private theorem route_to_chain {d : NumberPure.S} {V I : Finset Shape} {root : Shape}
    (hd : root = d.toFinset)
    (hdis : DisjointFamily V)
    (hC : ∀ U ∈ V, Congruent d.toFinset U)
    (path : ReflTransGen (AdjacentInsert V (ObjectAdjacent id Adj)) {root} I) :
    I ⊆ V → ∃ n, n+1 = I.card ∧ ∃ s ∈ chain d n, Congruent (I.biUnion id) s.toFinset := by
  induction path with
  | refl =>
    intro _
    exact ⟨0, by simp, d, by simp [chain], by simpa [hd] using congruent_self d.toFinset⟩
  | @tail T _ _ step ih =>
    obtain ⟨u,hu,huT,v,hv,hAdj,rfl⟩ := step
    intro hs
    have hTV : T ⊆ V := fun _ h => hs (Finset.mem_insert_of_mem h)
    obtain ⟨n,hn,b,hb,hCb⟩ := ih hTV
    obtain ⟨_,x,hx,y,hy,hxy⟩ := hAdj
    have hdis' : Disjoint (T.biUnion id) u := by
      apply Finset.disjoint_left.mpr
      intro p hp hpu
      obtain ⟨w,hw,hwv⟩ := Finset.mem_biUnion.mp hp
      exact Finset.disjoint_left.mp (hdis (hTV hw) hu (fun eq => huT (eq ▸ hw))) hwv hpu
    obtain ⟨s,hs',hCs⟩ := hstep hb hCb (hC u hu) hdis'
      ⟨x, Finset.mem_biUnion.mpr ⟨v,hv,hx⟩, y, hy, hxy⟩
    refine ⟨n+1, ?_, s, hs', ?_⟩
    · rw [Finset.card_insert_of_not_mem huT, ← hn]
    · rw [Finset.biUnion_insert, Finset.union_comm]
      exact hCs

private theorem adj_symm {p q : Point} (h : Adj p q) : Adj q p := by
  rcases h with ⟨h,h'⟩ | ⟨h,h'⟩
  · exact Or.inl ⟨h.symm,h'.symm⟩
  · exact Or.inr ⟨h.symm,h'.symm⟩

private theorem path_exists {F : Shape} (h : Connected F) : ∃ q, ConnectedTo F Adj q := by
  induction h with
  | single p => exact ⟨p,connectedTo_singleton Adj p⟩
  | @add S p _ _ ha ih =>
    obtain ⟨q,hq⟩ := ih
    obtain ⟨v,hv,hpv⟩ := ha
    exact ⟨q,connectedTo_insert hq hv (adj_symm hpv)⟩

private theorem path_from_any {F : Shape} (h : Connected F) {r : Point} (hr : r ∈ F) :
    ConnectedTo F Adj r := by
  have ex := path_exists h
  obtain ⟨q,hq⟩ := ex
  have sym : Symmetric (Within F Adj) := fun _ _ e => ⟨e.2.1,e.1,adj_symm e.2.2⟩
  exact ⟨hr,fun p hp => ((hq.2 r hr).symmetric sym).trans (hq.2 p hp)⟩

theorem pure_candidate_exact_donor_core {d : NumberPure.S} {F : Shape} {k : ℕ}
    (hD : d.toFinset.card = 6) (hF : Connected F) (harea : F.card = 6*k)
    (hk : 0 < k) (hpack : AtLeast F d.toFinset k) :
    ∃ G ∈ chain d (k-1), Congruent F G.toFinset := by
  obtain ⟨S,hS,hdis,hP⟩ := hpack
  obtain ⟨root,hRoot⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  obtain ⟨a,t,hact⟩ := (hP root hRoot).2
  let b := invO a
  let v := negate (rot b t)
  let G := act b v F
  let W := S.image (act b v)
  have hGD : act b v root = d.toFinset := by rw [← hact]; exact inverse_act a t d.toFinset
  have hDW : d.toFinset ∈ W := Finset.mem_image.mpr ⟨root,hRoot,hGD⟩
  have hInj : Function.Injective (act b v) := by
    intro A B h
    simpa only [inverse_act] using congrArg (act (invO b) (negate (rot (invO b) v))) h
  have hWcard : W.card = k := by rw [show W = S.image (act b v) from rfl,
    Finset.card_image_of_injective _ hInj, hS]
  have hWdis : DisjointFamily W := by
    intro A hA B hB hn
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp (show A ∈ W from hA)
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp (show B ∈ W from hB)
    exact disjoint_act b v (hdis hx hy (fun he => hn (congrArg (act b v) he)))
  have hCong : ∀ z ∈ W, Congruent d.toFinset z := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    exact congruent_transitive (hP x hx).2 ⟨b,v,rfl⟩
  have hWne : ∀ z ∈ W, z.Nonempty := by
    intro z hz
    exact Finset.card_pos.mp (by rw [← congruent_card (hCong z hz), hD]; decide)
  have hGW : G = W.biUnion id := by
    change act b v F = W.biUnion id
    apply (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro x hx
      obtain ⟨z,hz,hxz⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
      exact Finset.image_subset_image (hP y hy).1 hxz
    · have hw : (W.biUnion id).card = ∑ z ∈ W, z.card := Finset.card_biUnion hWdis
      rw [card_act b v F,harea,hw]
      rw [Finset.sum_congr rfl (show ∀ z ∈ W, z.card = 6 from
        fun z hz => (congruent_card (hCong z hz)).symm.trans hD)]
      simp [hWcard, Nat.mul_comm]
  obtain ⟨p,hp⟩ := hWne _ hDW
  have hpG : p ∈ G := by rw [hGW]; exact Finset.mem_biUnion.mpr ⟨_,hDW,hp⟩
  have route := frame_assembly_complete_of_partition
    (cells := id) (path_from_any (act_connected b v hF) hpG) hGW
    (fun hi hj hn => hWdis hi hj hn) hWne hDW hp
  obtain ⟨n,hn,s,hs,hCs⟩ := route_to_chain rfl hWdis hCong route Finset.Subset.rfl
  rw [hWcard] at hn
  have hnn : n = k-1 := by omega
  rw [← hGW] at hCs
  rw [hnn] at hs
  exact ⟨s,hs,congruent_transitive ⟨b,v,rfl⟩ hCs⟩

theorem pure_candidate_two_donors {d : NumberPure.S} {F : Shape}
    (hD : d.toFinset.card = 6) (hF : Connected F) (ha : F.card = 12)
    (hP : AtLeast F d.toFinset 2) :
    ∃ G ∈ NumberPure.grow [d] d, Congruent F G.toFinset :=
  pure_candidate_exact_donor_core (k := 2) hD hF ha (by decide) hP

theorem pure_candidate_three_donor_core {d : NumberPure.S} {F : Shape}
    (hD : d.toFinset.card = 6) (hF : Connected F) (ha : F.card = 18)
    (hP : AtLeast F d.toFinset 3) :
    ∃ G ∈ NumberPure.grow (NumberPure.grow [d] d) d, Congruent F G.toFinset :=
  pure_candidate_exact_donor_core (k := 3) hD hF ha (by decide) hP

#print axioms pure_candidate_two_donors
#print axioms pure_candidate_three_donor_core

end F17.H19PureCore

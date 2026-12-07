import Witness
import Deletion
import ShapeCoverage

namespace F17.Bridge

open Friedman17.Witness
open Relation

theorem adj_symm {p q : Point} (h : Adj p q) : Adj q p := by
  rcases h with ⟨h, h'⟩ | ⟨h, h'⟩
  · exact Or.inl ⟨h.symm, h'.symm⟩
  · exact Or.inr ⟨h.symm, h'.symm⟩

theorem connected_as_paths (S : Shape) : Connected S ↔ Deletion.IsConnected (adj := Adj) S := by
  constructor
  · intro h
    induction h with
    | single p => exact ⟨p, Assembly.connectedTo_singleton Adj p⟩
    | @add s p hs hp ha ih =>
      obtain ⟨q, hq, he⟩ := ha
      obtain ⟨r, hr⟩ := ih
      exact ⟨r, Assembly.connectedTo_insert hr hq (adj_symm he)⟩
  · rintro ⟨r, hr⟩
    suffices aux : ∀ {U : Shape}, ReflTransGen (Assembly.AdjacentInsert S Adj) {r} U →
        Connected U by
      exact aux (Assembly.connectedTo_iff_adjacent_insertion.mp hr)
    intro U path
    induction path with
    | refl => exact Connected.single r
    | tail _ step ih =>
      obtain ⟨p, _, hp, q, hq, ha, rfl⟩ := step
      exact Connected.add ih hp ⟨q, hq, adj_symm ha⟩

def motion (a : Orient) (t : Point) : Equiv.Perm Point where
  toFun p := shift t (rot a p)
  invFun p := rot (invO a) (delta p t)
  left_inv p := by
    have hc : delta (shift t (rot a p)) t = rot a p := by
      apply Prod.ext <;> simp [delta, shift]
    change rot (invO a) (delta (shift t (rot a p)) t) = p
    rw [hc, rot_comp, comp_inv, rot_unit]
  right_inv p := by
    have he : invO (invO a) = a := by
      rcases a with ⟨i,j,k⟩
      cases i <;> cases j <;> cases k <;> decide
    have hc := comp_inv (invO a)
    rw [he] at hc
    change shift t (rot a (rot (invO a) (delta p t))) = p
    rw [rot_comp, hc, rot_unit]
    apply Prod.ext <;> simp [delta, shift]

def Legal (g : Equiv.Perm Point) : Prop := ∃ a t, g = motion a t

theorem legal_id : Legal (Equiv.refl Point) := by
  refine ⟨unitO, (0,0), Equiv.ext ?_⟩
  intro p
  change p = shift (0,0) (rot unitO p)
  apply Prod.ext <;> simp [shift]

theorem image_motion (P : Shape) (a : Orient) (t : Point) :
    P.map (motion a t).toEmbedding = act a t P := by
  rw [Finset.map_eq_image]
  rfl

theorem congruence_equiv {P Q : Shape} : Lower.Congruent Legal P Q ↔ Congruent P Q := by
  constructor
  · rintro ⟨g, ⟨a, t, rfl⟩, he⟩
    exact ⟨a, t, (image_motion P a t).symm.trans he⟩
  · rintro ⟨a, t, he⟩
    exact ⟨motion a t, ⟨a, t, rfl⟩, (image_motion P a t).trans he⟩

theorem congruent_symmetry {P Q : Shape} (h : Congruent P Q) : Congruent Q P := by
  obtain ⟨a,t,rfl⟩ := h
  let u : Point := (-t.1,-t.2)
  refine ⟨invO a, rot (invO a) u, ?_⟩
  simp only [act, Finset.image_image]
  convert (Finset.image_id (s := P)) using 2
  funext p
  change shift (rot (invO a) u) (rot (invO a) (shift t (rot a p))) = p
  rw [← rot_shift]
  have hc : shift u (shift t (rot a p)) = rot a p := by
    apply Prod.ext <;> simp [u, shift]
  rw [hc, rot_comp, comp_inv, rot_unit]

theorem congruent_transitive {P Q R : Shape} (h : Congruent P Q) (h' : Congruent Q R) :
    Congruent P R := by
  obtain ⟨a,t,rfl⟩ := h
  obtain ⟨b,u,rfl⟩ := h'
  refine ⟨compO b a, shift u (rot b t), ?_⟩
  simp only [act, Finset.image_image]
  congr 1
  funext p
  simp only [Function.comp_apply]
  rw [← rot_comp, rot_shift]
  apply Prod.ext <;> simp [shift, add_assoc]

theorem neighbor_iff {p q : Point} :
    q ∈ ShapeCoverage.neighbors p ↔ Adj p q := by
  rcases p with ⟨x,y⟩
  rcases q with ⟨u,v⟩
  simp only [ShapeCoverage.neighbors, Adj, List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq, Prod.fst, Prod.snd]
  omega

theorem standard_orientations {g : Point → Point} (hg : g ∈ ShapeCoverage.transforms) :
    ∃ a : Orient, g = rot a := by
  simp only [ShapeCoverage.transforms, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(false,false,false), rfl⟩
  · exact ⟨(false,false,true), rfl⟩
  · exact ⟨(false,true,false), rfl⟩
  · exact ⟨(false,true,true), rfl⟩
  · exact ⟨(true,false,false), rfl⟩
  · exact ⟨(true,false,true), rfl⟩
  · exact ⟨(true,true,false), rfl⟩
  · exact ⟨(true,true,true), rfl⟩

theorem normalized_list_congruent (s : List Point) {g : Point → Point}
    (hg : g ∈ ShapeCoverage.transforms) :
    Congruent s.toFinset (ShapeCoverage.normalize (s.map g)).toFinset := by
  obtain ⟨a,rfl⟩ := standard_orientations hg
  let z := s.map (rot a)
  let x := (z.map Prod.fst).min?.getD 0
  let y := (z.map Prod.snd).min?.getD 0
  refine ⟨a,(-x,-y), ?_⟩
  unfold ShapeCoverage.normalize
  rw [ShapeCoverage.ordered_toFinset]
  ext p
  simp only [act, Finset.mem_image, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨q,hq,rfl⟩
    refine ⟨rot a q, ⟨q,hq,rfl⟩, ?_⟩
    apply Prod.ext <;> simp [x,y,z,shift, sub_eq_add_neg, add_comm]
  · rintro ⟨_,⟨q,hq,rfl⟩,rfl⟩
    refine ⟨q,hq, ?_⟩
    apply Prod.ext <;> simp [x,y,z,shift, sub_eq_add_neg, add_comm]

theorem all_hexominoes_in_atlas {P : Shape} (hp : Connected P) (hc : P.card = 6) :
    ∃ q ∈ ShapeCoverage.atlasTargets, Congruent P q.toFinset := by
  obtain ⟨o,ho⟩ := (connected_as_paths P).mp hp
  have hconn : Assembly.ConnectedTo P (fun a b => b ∈ ShapeCoverage.neighbors a) o := by
    refine ⟨ho.1, ?_⟩
    intro z hz
    exact ReflTransGen.mono (fun _ _ h =>
      ⟨h.1, h.2.1, neighbor_iff.mpr h.2.2⟩) (ho.2 z hz)
  obtain ⟨s,q,g,g',hs,hq,hg,hg',he⟩ := ShapeCoverage.free_hexomino_atlas hc hconn
  refine ⟨q,hq,?_⟩
  have hA : Congruent P s.toFinset := by
    refine ⟨unitO,(-o.1,-o.2), ?_⟩
    rw [hs]
    have f : (fun p => shift (-o.1,-o.2) (rot unitO p)) = ShapeCoverage.translateOrigin o := by
      funext p
      rw [rot_unit]
      apply Prod.ext <;> simp [shift, ShapeCoverage.translateOrigin, sub_eq_add_neg, add_comm]
    simp only [act, f]
  have hB := normalized_list_congruent s hg
  have hC := normalized_list_congruent q hg'
  rw [he] at hB
  exact congruent_transitive (congruent_transitive hA hB) (congruent_symmetry hC)

theorem atleast_equiv {F P : Shape} {n : ℕ} (hp : P.Nonempty) :
    AtLeast F P n ↔ Lower.Packs Legal F P n := by
  classical
  constructor
  · rintro ⟨S, hcard, hdisj, hc⟩
    let e : Fin n ≃ ↥S := (Fintype.equivFinOfCardEq (by simpa using hcard)).symm
    have hchoose : ∀ i : Fin n, ∃ g : Equiv.Perm Point,
        Legal g ∧ P.map g.toEmbedding = (e i).val := by
      intro i
      exact congruence_equiv.mpr (hc _ (e i).property).2
    choose g hg hK using hchoose
    refine ⟨⟨g, hg, ?_, ?_⟩⟩
    · intro i
      rw [hK]
      exact (hc _ (e i).property).1
    · intro i j hij
      rw [hK, hK]
      exact hdisj (e i).property (e j).property (fun he => hij (e.injective (Subtype.ext he)))
  · rintro ⟨p⟩
    let f : Fin n → Shape := fun i => P.map (p.motion i).toEmbedding
    let S := Finset.univ.image f
    have hinj : Function.Injective f := by
      intro i j he
      by_contra hne
      have hd := p.separated hne
      change Disjoint (f i) (f j) at hd
      rw [he, disjoint_self] at hd
      exact (Finset.Nonempty.map hp).ne_empty hd
    refine ⟨S, by simp [S, Finset.card_image_of_injective _ hinj], ?_, ?_⟩
    · intro A hA B hB hn
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hA
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hB
      exact p.separated (fun e => hn (congrArg f e))
    · intro A hA
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hA
      exact ⟨p.inside i, congruence_equiv.mp ⟨p.motion i, p.legal i, rfl⟩⟩

theorem packs_mono {F P : Shape} {j n : ℕ}
    (hjn : j ≤ n) (h : Lower.Packs Legal F P n) : Lower.Packs Legal F P j := by
  obtain ⟨p⟩ := h
  refine ⟨⟨fun i => p.motion (Fin.castLE hjn i),
    fun i => p.legal _, fun i => p.inside _, ?_⟩⟩
  intro i i' hn
  exact p.separated (fun he => hn (Fin.ext (congrArg (fun x : Fin n => x.val) he)))

theorem exact_equiv {F P : Shape} {n : ℕ} (hp : P.Nonempty) :
    ExactPack F P n ↔ Lower.IsMaximum Legal F P n := by
  constructor
  · rintro ⟨h, hn⟩
    refine ⟨(atleast_equiv hp).mp h, ?_⟩
    intro j hj
    by_contra he
    exact hn ((atleast_equiv hp).mpr (packs_mono (by omega) hj))
  · rintro ⟨h, hm⟩
    refine ⟨(atleast_equiv hp).mpr h, ?_⟩
    intro hn
    have he := hm _ ((atleast_equiv hp).mp hn)
    omega

theorem positive_witness_lower_bound {F P : Shape} {n : ℕ}
    (h : Distinguishing F P n) (hn : 0 < n) (hp : P.card = 6) :
    15 ≤ F.card := by
  obtain ⟨hF, hP, hE, hU⟩ := h
  have h' : Lower.Distinguishes Legal (Deletion.IsConnected (adj := Adj)) F P n := by
    refine ⟨(connected_as_paths F).mp hF, (connected_as_paths P).mp hP, hn,
      (exact_equiv (connected_nonempty hP)).mp hE, ?_⟩
    intro Q hQ he
    have hQc := (connected_as_paths Q).mpr hQ
    exact congruence_equiv.mpr (congruent_symmetry
      (hU Q hQc ((exact_equiv (connected_nonempty hQc)).mpr he)))
  obtain ⟨Q,hsub,hc,hs⟩ := Deletion.connected_delete h'.target_admissible (by omega)
  exact Lower.hexomino_area_ge_fifteen legal_id h' hp hsub hc (by omega)

#print axioms connected_as_paths
#print axioms congruence_equiv
#print axioms all_hexominoes_in_atlas
#print axioms positive_witness_lower_bound
end F17.Bridge

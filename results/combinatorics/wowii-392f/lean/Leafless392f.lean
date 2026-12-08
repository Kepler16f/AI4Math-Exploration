import Induced392

/-! The leafless case of WOWII #392f, including the saturation-number
strengthening. The argument does not require connectedness. -/
namespace Wow392f
open SimpleGraph Finset Wow392d

variable {V : Type*} [Fintype V]
set_option linter.unusedSectionVars false

noncomputable section
open Classical

private def cut (G : SimpleGraph V) (L R : Finset V) : Finset (V × V) :=
  univ.filter fun p => p.1 ∈ L ∧ p.2 ∈ R ∧ G.Adj p.1 p.2

private theorem memCut {G : SimpleGraph V} {L R : Finset V} {a b : V} :
    (a,b) ∈ cut G L R ↔ a ∈ L ∧ b ∈ R ∧ G.Adj a b := by
  simp [cut]

private theorem cut_comm (G : SimpleGraph V) (L R : Finset V) :
    (cut G L R).card = (cut G R L).card := by
  have he : (cut G L R).image Prod.swap = cut G R L := by
    ext ⟨a,b⟩
    constructor
    · intro h
      obtain ⟨⟨x,y⟩, hh, he⟩ := mem_image.mp h
      change (y,x) = (a,b) at he
      cases he
      obtain ⟨hx,hy,hxy⟩ := memCut.mp hh
      exact memCut.mpr ⟨hy,hx,hxy.symm⟩
    · intro h
      obtain ⟨ha,hb,hab⟩ := memCut.mp h
      exact mem_image.mpr ⟨(b,a), memCut.mpr ⟨hb,ha,hab.symm⟩, rfl⟩
  rw [← he, card_image_of_injective _ Prod.swap_injective]

private theorem cut_insert (G : SimpleGraph V) (L R : Finset V) {v : V} (hv : v ∉ L) :
    (cut G (insert v L) R).card = (cut G L R).card + (G.neighborFinset v ∩ R).card := by
  let P := (G.neighborFinset v ∩ R).image (fun w => (v,w))
  have hsplit : cut G (insert v L) R = cut G L R ∪ P := by
    ext ⟨a,b⟩
    simp only [memCut, mem_insert, mem_union, P, mem_image, mem_inter,
      mem_neighborFinset, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl | ha, hb, hh⟩
      · exact Or.inr ⟨b, ⟨hh,hb⟩, rfl, rfl⟩
      · exact Or.inl ⟨ha,hb,hh⟩
    · rintro (⟨ha,hb,hh⟩ | ⟨w, ⟨hvw,hw⟩, rfl, rfl⟩)
      · exact ⟨Or.inr ha,hb,hh⟩
      · exact ⟨Or.inl rfl,hw,hvw⟩
  have hdis : Disjoint (cut G L R) P := by
    apply Finset.disjoint_left.mpr
    rintro ⟨a,b⟩ h₁ h₂
    obtain ⟨w, _, he⟩ := mem_image.mp h₂
    change (v,w) = (a,b) at he
    cases he
    exact hv (memCut.mp h₁).1
  rw [hsplit, card_union_of_disjoint hdis, card_image_of_injective _ (Prod.mk_right_injective v)]

private theorem cut_flip (G : SimpleGraph V) (L R : Finset V) {v : V}
    (hvL : v ∈ L) (hvR : v ∉ R)
    (hmax : (cut G (L.erase v) (insert v R)).card ≤ (cut G L R).card) :
    (G.neighborFinset v ∩ L).card ≤ (G.neighborFinset v ∩ R).card := by
  have hL : insert v (L.erase v) = L := insert_erase hvL
  have hc := cut_insert G (L.erase v) R (not_mem_erase _ _)
  rw [hL] at hc
  have hx := cut_insert G R (L.erase v) hvR
  rw [← cut_comm G (L.erase v) (insert v R), ← cut_comm G (L.erase v) R] at hx
  have hi : G.neighborFinset v ∩ L.erase v = G.neighborFinset v ∩ L := by
    ext w
    simp only [mem_inter, mem_neighborFinset, mem_erase]
    exact ⟨fun h => ⟨h.1,h.2.2⟩, fun h => ⟨h.1,h.1.ne.symm,h.2⟩⟩
  rw [hi] at hx
  omega

/-- A maximum cut with arbitrary consistent pins; an unpinned vertex has
at least as many neighbors across the cut as on its own side. -/
private theorem pinnedCut (G : SimpleGraph V) (P Q : Finset V)
    (hpq : Disjoint P Q) :
    ∃ L R : Finset V, Disjoint L R ∧ L ∪ R = univ ∧ P ⊆ L ∧ Q ⊆ R ∧
      ∀ v, v ∉ P → v ∉ Q →
        (v ∈ L → (G.neighborFinset v ∩ L).card ≤ (G.neighborFinset v ∩ R).card) ∧
        (v ∈ R → (G.neighborFinset v ∩ R).card ≤ (G.neighborFinset v ∩ L).card) := by
  let C := (univ : Finset (Finset V)).filter fun L => P ⊆ L ∧ Disjoint Q L
  have hC (L : Finset V) : L ∈ C ↔ P ⊆ L ∧ Disjoint Q L := by simp [C]
  obtain ⟨L, hLC, hm⟩ := Finset.exists_max_image C
    (fun X => (cut G X (univ \ X)).card) ⟨P,(hC P).mpr ⟨Subset.rfl,hpq.symm⟩⟩
  let R := univ \ L
  have hR (v : V) : v ∈ R ↔ v ∉ L := by simp [R]
  have hdlr : Disjoint L R := Finset.disjoint_left.mpr fun v hv hvr => (hR v).mp hvr hv
  have hj : L ∪ R = univ := by ext v; simp [hR, Classical.em]
  obtain ⟨hPL, hQL⟩ := (hC L).mp hLC
  have hQR : Q ⊆ R := fun v hv => (hR v).mpr (Finset.disjoint_left.mp hQL hv)
  refine ⟨L,R,hdlr,hj,hPL,hQR,?_⟩
  intro v hvP hvQ
  constructor
  · intro hvL
    apply cut_flip G L R hvL (fun h => (hR _).mp h hvL)
    have ha : L.erase v ∈ C := by
      apply (hC _).mpr
      refine ⟨?_, hQL.mono_right (erase_subset _ _)⟩
      intro x hx
      exact mem_erase.mpr ⟨fun e => hvP (e ▸ hx),hPL hx⟩
    have he : univ \ L.erase v = insert v R := by
      ext x
      by_cases eq : x = v
      · subst x; simp
      · simp [eq,hR]
    simpa only [he] using hm _ ha
  · intro hvR
    have hvL := (hR _).mp hvR
    apply cut_flip G R L hvR hvL
    have ha : insert v L ∈ C := by
      apply (hC _).mpr
      refine ⟨hPL.trans (subset_insert _ _), Finset.disjoint_left.mpr ?_⟩
      intro x hx hx'
      rcases mem_insert.mp hx' with rfl | hx'
      · exact hvQ hx
      · exact Finset.disjoint_left.mp hQL hx hx'
    have he : univ \ insert v L = R.erase v := by
      ext x
      simp [hR]
    have hh := hm _ ha
    rw [he, cut_comm G (insert v L) (R.erase v), cut_comm G L R] at hh
    exact hh

private theorem gamma_le (G : SimpleGraph V) {D : Set V} (h : IsTwoDominating G D) :
    twoDominationNumber G ≤ D.ncard := by
  unfold twoDominationNumber
  exact csInf_le (OrderBot.bddBelow _) ⟨D, h, rfl⟩

private theorem matching_bdd (G : SimpleGraph V) :
    BddAbove {n : ℕ | ∃ M : G.Subgraph, M.IsMatching ∧ M.edgeSet.ncard = n} := by
  refine ⟨G.edgeSet.ncard, ?_⟩
  intro n hn
  obtain ⟨M, _, rfl⟩ := hn
  exact Set.ncard_le_ncard M.edgeSet_subset

private theorem matching_le (G : SimpleGraph V) (M : G.Subgraph) (hM : M.IsMatching) :
    M.edgeSet.ncard ≤ matchingNumber G := by
  unfold matchingNumber
  exact le_csSup (matching_bdd G) ⟨M, hM, rfl⟩

private theorem matching_max (G : SimpleGraph V) :
    ∃ M : G.Subgraph, M.IsMatching ∧ M.edgeSet.ncard = matchingNumber G := by
  unfold matchingNumber
  apply Nat.sSup_mem _ (matching_bdd G)
  refine ⟨(⊥ : G.Subgraph).edgeSet.ncard, ⟨⊥, ?_, rfl⟩⟩
  intro v hv
  simp at hv

private def liftMatching {H G : SimpleGraph V} (h : H ≤ G) (M : H.Subgraph) : G.Subgraph where
  verts := M.verts
  Adj := M.Adj
  adj_sub := fun ha => h (M.adj_sub ha)
  edge_vert := M.edge_vert
  symm := M.symm

private theorem lift_isMatching {H G : SimpleGraph V} (h : H ≤ G) {M : H.Subgraph}
    (hm : M.IsMatching) : (liftMatching h M).IsMatching := hm

private theorem lift_edges {H G : SimpleGraph V} (h : H ≤ G) (M : H.Subgraph) :
    (liftMatching h M).edgeSet = M.edgeSet := rfl

private theorem verts_subset_of_matching {G : SimpleGraph V} {X : Set V}
    {M : (restrictGraph G X).Subgraph} (hm : M.IsMatching) : M.verts ⊆ X := by
  intro v hv
  obtain ⟨w, ha, _⟩ := hm hv
  exact (M.adj_sub ha).2.1

private theorem union_matching {G : SimpleGraph V} {M N : G.Subgraph}
    (hm : M.IsMatching) (hn : N.IsMatching) (hj : Disjoint M.verts N.verts) :
    (M ⊔ N).IsMatching ∧ (M ⊔ N).edgeSet.ncard = M.edgeSet.ncard + N.edgeSet.ncard := by
  refine ⟨hm.sup hn (by simpa only [hm.support_eq_verts, hn.support_eq_verts] using hj), ?_⟩
  classical
  rw [Subgraph.edgeSet_sup]
  refine Set.ncard_union_eq ?_ (Set.toFinite _) (Set.toFinite _)
  refine Set.disjoint_left.mpr ?_
  intro e he hf
  induction e using Sym2.ind with
  | h a b =>
    exact Set.disjoint_left.mp hj
      (M.edge_vert (Subgraph.mem_edgeSet.mp he)) (N.edge_vert (Subgraph.mem_edgeSet.mp hf))

private theorem maximum_maximal {G : SimpleGraph V}
    {M : G.Subgraph} (hm : M.IsMatching)
    (hc : M.edgeSet.ncard = matchingNumber G) : IsMaximalMatching M := by
  refine ⟨hm, ?_⟩
  intro v w h
  by_contra hnot
  have hnv : v ∉ M.verts := fun h => hnot (.inl h)
  have hnw : w ∉ M.verts := fun h => hnot (.inr h)
  let N := G.subgraphOfAdj h
  have hn : N.IsMatching := SimpleGraph.Subgraph.IsMatching.subgraphOfAdj h
  have hdisj : Disjoint M.verts N.verts := by
    apply Set.disjoint_left.mpr
    intro z hz hz'
    have := show z ∈ ({v, w} : Set V) from hz'
    rcases Set.mem_insert_iff.mp this with rfl | hzw
    · exact hnv hz
    · rw [Set.mem_singleton_iff] at hzw
      exact hnw (hzw ▸ hz)
  obtain ⟨hMN, hcard⟩ := union_matching hm hn hdisj
  have hb := matching_le G (M ⊔ N) hMN
  have hncard : N.edgeSet.ncard = 1 := by simp [N, SimpleGraph.edgeSet_subgraphOfAdj]
  omega

private theorem saturation_min (G : SimpleGraph V) :
    ∃ M : G.Subgraph, IsMaximalMatching M ∧ M.edgeSet.ncard = saturationNumber G := by
  unfold saturationNumber
  obtain ⟨M, hm, hc⟩ := matching_max G
  exact Nat.sInf_mem (s := {n | ∃ M : G.Subgraph, IsMaximalMatching M ∧ M.edgeSet.ncard = n})
    ⟨_, M, maximum_maximal hm hc, rfl⟩

private theorem matching_verts_card {G : SimpleGraph V} {M : G.Subgraph} (hM : M.IsMatching) :
    M.verts.ncard = 2 * M.edgeSet.ncard := by
  classical
  letI : Fintype M.verts := Fintype.ofFinite _
  letI : Fintype M.coe.edgeSet := Fintype.ofFinite _
  have hii : (M.coe.edgeSet).ncard = M.edgeSet.ncard := by
    rw [← M.image_coe_edgeSet_coe]
    symm
    exact Set.ncard_image_of_injOn
      ((Sym2.map.injective Subtype.val_injective).injOn)
  have hh : ∀ v : M.verts, M.degree v = 1 := fun v =>
    (SimpleGraph.Subgraph.degree_eq_one_iff_unique_adj).2 (hM v.property)
  have hs := M.coe.sum_degrees_eq_twice_card_edges
  simp only [SimpleGraph.Subgraph.coe_degree, hh, Finset.sum_const,
    nsmul_eq_mul, mul_one, Finset.card_univ] at hs
  rw [← hii]
  simpa [Set.ncard_eq_toFinset_card', Set.toFinset_card, SimpleGraph.edgeFinset_card] using hs


private theorem matchingFromPairing [Fintype V] (G : SimpleGraph V) (D : Finset V)
    (f : D → V) (hf : Function.Injective f)
    (hout : ∀ x, f x ∉ D) (hadj : ∀ x : D, G.Adj x (f x)) :
    ∃ M : G.Subgraph, M.IsMatching ∧ D.card ≤ M.edgeSet.ncard := by
  classical
  let M : G.Subgraph :=
    { verts := {v | v ∈ D ∨ ∃ x : D, f x = v}
      Adj := fun v w => ∃ x : D, (v = (x : V) ∧ w = f x) ∨ (v = f x ∧ w = (x : V))
      adj_sub := by
        rintro v w ⟨x, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact hadj x
        · exact (hadj x).symm
      edge_vert := by
        rintro v w ⟨x, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩
        · exact Or.inl x.property
        · exact Or.inr ⟨x, rfl⟩
      symm := by
        rintro v w ⟨x, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩
        · exact ⟨x, Or.inr ⟨h₂, h₁⟩⟩
        · exact ⟨x, Or.inl ⟨h₂, h₁⟩⟩ }
  refine ⟨M, ?_, ?_⟩
  · intro v hv
    change v ∈ D ∨ ∃ x : D, f x = v at hv
    rcases hv with hv | ⟨x, rfl⟩
    · let x : D := ⟨v, hv⟩
      refine ⟨f x, ⟨x, Or.inl ⟨rfl, rfl⟩⟩, ?_⟩
      rintro w ⟨y, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩
      · have hxy : x = y := Subtype.ext h₁
        exact h₂.trans (congrArg f hxy).symm
      · exact ((hout y) (h₁ ▸ hv)).elim
    · refine ⟨(x : V), ⟨x, Or.inr ⟨rfl, rfl⟩⟩, ?_⟩
      rintro w ⟨y, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩
      · exact ((hout x) (h₁.symm ▸ y.property)).elim
      · exact h₂.trans (congrArg Subtype.val (hf h₁)).symm
  · let e : D → M.edgeSet := fun x => ⟨s((x : V), f x), ⟨x, Or.inl ⟨rfl, rfl⟩⟩⟩
    have he : Function.Injective e := by
      intro x y h
      have h' : s((x : V), f x) = s((y : V), f y) := congrArg Subtype.val h
      rcases Sym2.eq_iff.mp h' with ⟨hxy, _⟩ | ⟨hxy, _⟩
      · exact Subtype.ext hxy
      · exact ((hout y) (hxy ▸ x.property)).elim
    rw [← Set.Nat.card_coe_set_eq, ← Set.ncard_coe_Finset D, ← Set.Nat.card_coe_set_eq]
    exact Nat.card_le_card_of_injective e he


/-- The open neighborhood of the vertices of graph degree exactly two. -/
def degreeTwoNeighbors (G : SimpleGraph V) : Set V :=
  neighbors G {v | (G.neighborSet v).ncard = 2}

/-- Vertices with exactly one neighbor in the open neighborhood of the
minimum-degree vertices. -/
def singleMinNeighbor (G : SimpleGraph V) : Set V :=
  {v | (G.neighborSet v ∩ neighbors G (minimumDegreeVertices G)).ncard = 1}

private theorem degree_card (G : SimpleGraph V) (v : V) :
    (G.neighborSet v).ncard = (G.neighborFinset v).card := by
  rw [Set.ncard_eq_toFinset_card']; rfl

private theorem degree_ge_min (G : SimpleGraph V) (v : V) :
    minimumDegree G ≤ (G.neighborSet v).ncard :=
  csInf_le (OrderBot.bddBelow _) ⟨v,rfl⟩

private theorem two_of_finset {G : SimpleGraph V} {v : V}
    (S : Finset V) (T : Set V) (hc : 2 ≤ S.card)
    (hs : ∀ w ∈ S, G.Adj v w ∧ w ∈ T) : twoAmong G T v := by
  obtain ⟨a,b,ha,hb,hab⟩ := Finset.one_lt_card_iff.mp (by omega : 1 < S.card)
  exact ⟨a,(hs a ha).2,b,(hs b hb).2,hab,(hs a ha).1,(hs b hb).1⟩

private theorem cutPairsCover (H : SimpleGraph V) (L R : Finset V)
    (hd : Disjoint L R) :
    ∃ (D : Finset V) (M : H.Subgraph), M.IsMatching ∧ D.card ≤ M.edgeSet.ncard ∧
      ∀ v w, H.Adj v w → ((v ∈ L ∧ w ∈ R) ∨ (v ∈ R ∧ w ∈ L)) →
        v ∉ D → w ∈ D := by
  obtain ⟨D, _, hc, f, hf, hfd⟩ := hallCover L R H.Adj hd
  obtain ⟨M, hm, hcard⟩ := matchingFromPairing H D f hf (fun x => (hfd x).2.1)
    (fun x => (hfd x).2.2.elim id SimpleGraph.Adj.symm)
  refine ⟨D,M,hm,hcard,?_⟩
  intro v w he hcross hvD
  rcases hcross with ⟨hv,hw⟩ | ⟨hv,hw⟩
  · exact (hc v hv w hw he).resolve_left hvD
  · exact (hc w hw v hv he.symm).resolve_right hvD

/-- Vertices that need to be preselected despite removing the matched
endpoints: their unique qualifying neighbor still remains. -/
def residualSingletons (G : SimpleGraph V)
    (M : (restrictGraph G (degreeTwoNeighbors G)).Subgraph) : Set V :=
  {v | v ∈ singleMinNeighbor G ∧ v ∉ M.verts ∧
    ∃ w ∈ degreeTwoNeighbors G, w ∉ M.verts ∧ G.Adj v w}

/-- The refined bound for each chosen maximal matching. -/
theorem leafless_maximal_matching (G : SimpleGraph V) (hδ : 2 ≤ minimumDegree G)
    (M : (restrictGraph G (degreeTwoNeighbors G)).Subgraph) (hm : IsMaximalMatching M) :
    twoDominationNumber G ≤ matchingNumber G + M.edgeSet.ncard + (residualSingletons G M).ncard := by
  let B := degreeTwoNeighbors G
  let U := residualSingletons G M
  let X := M.verts
  let S := X ∪ U
  let H := restrictGraph G Sᶜ
  let P := (univ : Finset V).filter (fun v => v ∈ B ∧ v ∉ S)
  let Q := (univ : Finset V).filter (fun v => ∃ w ∈ P, H.Adj v w)
  have hP (v : V) : v ∈ P ↔ v ∈ B ∧ v ∉ S := by simp [P]
  have hQ (v : V) : v ∈ Q ↔ ∃ w ∈ P, H.Adj v w := by simp [Q]
  have hpq : Disjoint P Q := by
    apply Finset.disjoint_left.mpr
    intro v hv hq
    obtain ⟨w,hw,hvw⟩ := (hQ v).mp hq
    obtain ⟨hvB,hvS⟩ := (hP v).mp hv
    obtain ⟨hwB,hwS⟩ := (hP w).mp hw
    exact (hm.2 v w ⟨hvw.1,hvB,hwB⟩).elim
      (fun hvX => hvS (.inl hvX)) (fun hwX => hwS (.inl hwX))
  obtain ⟨L,R,hd,hunion,hPL,hQR,hmax⟩ := pinnedCut H P Q hpq
  let cross := fun v w => (v ∈ L ∧ w ∈ R) ∨ (v ∈ R ∧ w ∈ L)
  let T := fun v => {w | w ∈ S ∨ cross v w}
  have hTwice (v : V) (hvS : v ∉ S) : twoAmong G (T v) v := by
    have hdeg := hδ.trans (degree_ge_min G v)
    by_cases hvP : v ∈ P
    · apply two_of_finset (G.neighborFinset v) (T v)
      · simpa only [← degree_card] using hdeg
      intro w hw
      have hvw := (G.mem_neighborFinset v w).mp hw
      refine ⟨hvw,?_⟩
      by_cases hwS : w ∈ S
      · exact Or.inl hwS
      · exact Or.inr (Or.inl ⟨hPL hvP,hQR ((hQ w).mpr ⟨v,hvP,hvw.symm,hwS,hvS⟩)⟩)
    by_cases hvQ : v ∈ Q
    · obtain ⟨a,haP,hva⟩ := (hQ v).mp hvQ
      have haB := ((hP a).mp haP).1
      have haB' := haB
      obtain ⟨b,hb,hba⟩ := haB'
      have hb2 : (G.neighborSet b).ncard = 2 := hb
      have hδ2 : minimumDegree G = 2 := le_antisymm (hb2 ▸ degree_ge_min G b) hδ
      have hB : B = neighbors G (minimumDegreeVertices G) := by
        simp only [B, degreeTwoNeighbors, minimumDegreeVertices, hδ2]
      let K := G.neighborFinset v ∩ B.toFinset
      have haK : a ∈ K := mem_inter.mpr ⟨(G.mem_neighborFinset v _).mpr hva.1,
        Set.mem_toFinset.mpr haB⟩
      have hpos : 0 < K.card := card_pos.mpr ⟨a,haK⟩
      have hK : K.card = (G.neighborSet v ∩ B).ncard := by
        rw [Set.ncard_eq_toFinset_card']
        congr 1
        ext w
        simp [K]
      have hne : K.card ≠ 1 := by
        intro hc
        apply hvS
        right
        change v ∈ singleMinNeighbor G ∧ v ∉ X ∧
          ∃ w ∈ B, w ∉ X ∧ G.Adj v w
        have haS := ((hP a).mp haP).2
        refine ⟨?_, fun h => hvS (.inl h), a, haB, fun h => haS (.inl h), hva.1⟩
        change (G.neighborSet v ∩ neighbors G (minimumDegreeVertices G)).ncard = 1
        rw [← hB, ← hK]
        exact hc
      apply two_of_finset K (T v) (by omega)
      intro w hw
      obtain ⟨hvw,hwB⟩ := mem_inter.mp hw
      have hvw := (G.mem_neighborFinset v w).mp hvw
      have hwB := Set.mem_toFinset.mp hwB
      refine ⟨hvw,?_⟩
      by_cases hwS : w ∈ S
      · exact Or.inl hwS
      · exact Or.inr (Or.inr ⟨hQR hvQ,hPL ((hP w).mpr ⟨hwB,hwS⟩)⟩)
    by_cases hv2 : (G.neighborSet v).ncard = 2
    · apply two_of_finset (G.neighborFinset v) (T v)
      · simpa only [← degree_card, hv2] using (le_refl 2)
      intro w hw
      have hvw := (G.mem_neighborFinset v w).mp hw
      refine ⟨hvw,Or.inl ?_⟩
      by_contra hwS
      have hwB : w ∈ B := ⟨v,hv2,hvw.symm⟩
      exact hvQ ((hQ v).mpr ⟨w,(hP w).mpr ⟨hwB,hwS⟩,hvw,hvS,hwS⟩)
    · let N := G.neighborFinset v
      let A := N.filter (· ∈ S)
      let Z := H.neighborFinset v
      have hZ : Z = N.filter (· ∉ S) := by
        ext w
        simp only [Z,N,mem_filter,mem_neighborFinset]
        exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,hvS,h.2⟩⟩
      have hNZ : A.card + Z.card = N.card := by
        rw [hZ]
        exact filter_card_add_filter_neg_card_eq_card (s := N) (· ∈ S)
      have hZLR : (Z ∩ L).card + (Z ∩ R).card = Z.card := by
        have he : (Z ∩ L) ∪ (Z ∩ R) = Z := by rw [← inter_union_distrib_left, hunion, inter_univ]
        calc
          _ = ((Z ∩ L) ∪ (Z ∩ R)).card :=
            (card_union_of_disjoint (hd.mono inter_subset_right inter_subset_right)).symm
          _ = Z.card := congrArg Finset.card he
      let C := Z.filter (cross v)
      have hC2 : Z.card ≤ C.card + C.card := by
        have hvLR : v ∈ L ∪ R := by rw [hunion]; exact mem_univ v
        obtain hvL | hvR := mem_union.mp hvLR
        · have hnR : v ∉ R := Finset.disjoint_left.mp hd hvL
          have hC : C = Z ∩ R := by ext w; simp [C,cross,hvL,hnR]
          have hh := (hmax v hvP hvQ).1 hvL
          change (Z ∩ L).card ≤ (Z ∩ R).card at hh
          rw [hC]
          omega
        · have hnL : v ∉ L := fun hnL => Finset.disjoint_left.mp hd hnL hvR
          have hC : C = Z ∩ L := by ext w; simp [C,cross,hvR,hnL]
          have hh := (hmax v hvP hvQ).2 hvR
          change (Z ∩ R).card ≤ (Z ∩ L).card at hh
          rw [hC]
          omega
      have hAC : Disjoint A C := by
        apply Finset.disjoint_left.mpr
        intro w hwa hwc
        have hwZ : w ∈ Z := (mem_filter.mp hwc).1
        rw [hZ] at hwZ
        exact (mem_filter.mp hwZ).2 (mem_filter.mp hwa).2
      have hn : 3 ≤ N.card := by
        have hc : N.card = (G.neighborSet v).ncard := (degree_card G v).symm
        omega
      apply two_of_finset (A ∪ C) (T v)
      · rw [card_union_of_disjoint hAC]
        omega
      intro w hw
      obtain hwa | hwc := mem_union.mp hw
      · obtain ⟨hwn,hws⟩ := mem_filter.mp hwa
        exact ⟨(G.mem_neighborFinset v _).mp hwn, Or.inl hws⟩
      · obtain ⟨hwz,hwc⟩ := mem_filter.mp hwc
        exact ⟨((H.mem_neighborFinset v _).mp hwz).1,Or.inr hwc⟩
  obtain ⟨D,N,hn,hD,hcov⟩ := cutPairsCover H L R hd
  have hdom : IsTwoDominating G (S ∪ (D : Set V)) := by
    intro v hv
    have hvS : v ∉ S := fun h => hv (.inl h)
    have hvD : v ∉ D := fun h => hv (.inr h)
    obtain ⟨a,ha,b,hb,hab,hva,hvb⟩ := hTwice v hvS
    have hh : ∀ w ∈ T v, G.Adj v w → w ∈ S ∪ (D : Set V) := by
      intro w hw h
      by_cases hwS : w ∈ S
      · exact Or.inl hwS
      · exact Or.inr (hcov v w ⟨h,hvS,hwS⟩ (hw.resolve_left hwS) hvD)
    exact ⟨a,hh a ha hva,b,hh b hb hvb,hab,hva,hvb⟩
  have hx : X.ncard = 2 * M.edgeSet.ncard := matching_verts_card hm.1
  have hs : S.ncard ≤ X.ncard + U.ncard := Set.ncard_union_le _ _
  have hsd : (S ∪ (D : Set V)).ncard ≤ S.ncard + D.card := by
    simpa only [Set.ncard_coe_Finset] using Set.ncard_union_le S (D : Set V)
  have hGamma := gamma_le G hdom
  let M' := liftMatching (show restrictGraph G B ≤ G from fun a b h => h.1) M
  let N' := liftMatching (show H ≤ G from fun a b h => h.1) N
  have hdMN : Disjoint M'.verts N'.verts := by
    apply Set.disjoint_left.mpr
    intro v hv hw
    have hvX : v ∈ X := hv
    have hwS : v ∉ S := verts_subset_of_matching hn hw
    exact hwS (.inl hvX)
  obtain ⟨hMN,hsize⟩ := union_matching
    (show M'.IsMatching from hm.1) (show N'.IsMatching from hn) hdMN
  have hcap := matching_le G (M' ⊔ N') hMN
  rw [hsize] at hcap
  change M.edgeSet.ncard + N.edgeSet.ncard ≤ matchingNumber G at hcap
  change _ ≤ _ + _ + U.ncard
  omega

/-- A strengthening of the leafless case: the minimum size of a maximal
matching in the indicated induced subgraph suffices. -/
theorem leafless_saturation (G : SimpleGraph V) (hδ : 2 ≤ minimumDegree G) :
    twoDominationNumber G ≤ matchingNumber G +
      saturationNumber (restrictGraph G (degreeTwoNeighbors G)) + (singleMinNeighbor G).ncard := by
  obtain ⟨M,hm,hmc⟩ := saturation_min (restrictGraph G (degreeTwoNeighbors G))
  rw [← hmc]
  have h := leafless_maximal_matching G hδ M hm
  have hsub : residualSingletons G M ⊆ singleMinNeighbor G := fun _ hv => hv.1
  have hle := Set.ncard_le_ncard hsub
  omega

/-- The original WOWII #392f inequality holds in every leafless simple
graph of minimum degree at least two. -/
theorem leafless_bound (G : SimpleGraph V) (hδ : 2 ≤ minimumDegree G) :
    twoDominationNumber G ≤ matchingNumber G +
      matchingNumber (G.induce (degreeTwoNeighbors G)) + (singleMinNeighbor G).ncard := by
  rw [← matchingNumber_restrict_eq_induce]
  have h := leafless_saturation G hδ
  have hμ := saturation_le_matching (restrictGraph G (degreeTwoNeighbors G))
  omega

/-- The usual maximum-cut bound is recovered if the minimum degree is at
least three. -/
theorem min_degree_three_bound (G : SimpleGraph V) (hδ : 3 ≤ minimumDegree G) :
    twoDominationNumber G ≤ matchingNumber G := by
  let B := degreeTwoNeighbors G
  have hempty : B = ∅ := by
    apply Set.eq_empty_iff_forall_not_mem.mpr
    rintro v ⟨a, ha, _⟩
    have h := hδ.trans (degree_ge_min G a)
    change (G.neighborSet a).ncard = 2 at ha
    omega
  let M : (restrictGraph G B).Subgraph := ⊥
  have hm : IsMaximalMatching M := by
    constructor
    · intro v hv
      simp [M] at hv
    · intro v w h
      have hv : v ∈ B := h.2.1
      rw [hempty] at hv
      exact (Set.not_mem_empty v hv).elim
  have h := leafless_maximal_matching G (by omega) M hm
  have hS : residualSingletons G M = ∅ := by
    apply Set.eq_empty_iff_forall_not_mem.mpr
    rintro v ⟨_, _, w, hw, _⟩
    change w ∈ B at hw
    rw [hempty] at hw
    exact Set.not_mem_empty w hw
  simpa [M, hS] using h

#print axioms min_degree_three_bound
#print axioms leafless_maximal_matching
#print axioms leafless_bound
#print axioms leafless_saturation

end
end Wow392f

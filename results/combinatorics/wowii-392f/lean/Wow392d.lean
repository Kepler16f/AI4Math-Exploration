import Demand392
import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Data.Nat.Lattice
import Mathlib.Data.Set.Card

/-! Proof of WOWII #392d. Induced matching numbers are represented by deleting
all edges incident to excluded vertices; isolated vertices do not affect a matching. -/
set_option linter.unusedSectionVars false

namespace Wow392d
open SimpleGraph
universe u
variable {V : Type u} [Fintype V]

def IsTwoDominating (G : SimpleGraph V) (D : Set V) : Prop :=
  ∀ v ∉ D, ∃ a ∈ D, ∃ b ∈ D, a ≠ b ∧ G.Adj v a ∧ G.Adj v b

noncomputable def twoDominationNumber (G : SimpleGraph V) : ℕ :=
  sInf { n | ∃ D : Set V, IsTwoDominating G D ∧ D.ncard = n }

noncomputable def matchingNumber (G : SimpleGraph V) : ℕ :=
  sSup { n | ∃ M : G.Subgraph, M.IsMatching ∧ M.edgeSet.ncard = n }

def restrictGraph (G : SimpleGraph V) (X : Set V) : SimpleGraph V where
  Adj a b := G.Adj a b ∧ a ∈ X ∧ b ∈ X
  symm := fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩
  loopless := fun _ h => G.loopless _ h.1

def Leaf (G : SimpleGraph V) (v : V) : Prop := ∃! w, G.Adj v w
def pendants (G : SimpleGraph V) : Set V := {v | Leaf G v}
def neighbors (G : SimpleGraph V) (X : Set V) : Set V := {v | ∃ x ∈ X, G.Adj v x}
def supports (G : SimpleGraph V) : Set V := neighbors G (pendants G)
noncomputable def minimumDegree (G : SimpleGraph V) : ℕ :=
  sInf (Set.range fun v => (G.neighborSet v).ncard)
noncomputable def minimumDegreeVertices (G : SimpleGraph V) : Set V :=
  {v | (G.neighborSet v).ncard = minimumDegree G}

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

/-- A matching is maximal when every edge meets a matched vertex.
This is the add-no-edge notion, not the maximum-cardinality notion. -/
def IsMaximalMatching {G : SimpleGraph V} (M : G.Subgraph) : Prop :=
  M.IsMatching ∧ ∀ v w, G.Adj v w → v ∈ M.verts ∨ w ∈ M.verts

/-- Size of a smallest maximal matching. -/
noncomputable def saturationNumber (G : SimpleGraph V) : ℕ :=
  sInf {n | ∃ M : G.Subgraph, IsMaximalMatching M ∧ M.edgeSet.ncard = n}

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

theorem saturation_le_matching (G : SimpleGraph V) :
    saturationNumber G ≤ matchingNumber G := by
  obtain ⟨M, hm, hc⟩ := saturation_min G
  rw [← hc]
  exact matching_le G M hm.1

private theorem restrict_noIsolatedLeafSupports (G : SimpleGraph V) :
    let W := (neighbors G (supports G))ᶜ
    restrictGraph G ((pendants G ∪ supports G)ᶜ ∩ W) = restrictGraph G W := by
  intro W
  ext a b
  change (G.Adj a b ∧ (a ∉ pendants G ∪ supports G ∧ a ∈ W) ∧
      (b ∉ pendants G ∪ supports G ∧ b ∈ W)) ↔ G.Adj a b ∧ a ∈ W ∧ b ∈ W
  constructor
  · rintro ⟨h, ha, hb⟩
    exact ⟨h, ha.2, hb.2⟩
  · rintro ⟨h, ha, hb⟩
    have hnone (x y : V) (hxy : G.Adj x y) (hx : x ∈ W) (hy : y ∈ W) :
        x ∉ pendants G ∪ supports G := by
      rintro (hp | hs)
      · exact hx ⟨y, ⟨x, hp, hxy.symm⟩, hxy⟩
      · exact hy ⟨x, hs, hxy.symm⟩
    exact ⟨h, ⟨hnone a b h ha hb, ha⟩, ⟨hnone b a h.symm hb ha, hb⟩⟩

private theorem walk_stays_pair {G : SimpleGraph V} {x y : V}
    (hx : ∀ z, G.Adj x z → z = y) (hy : ∀ z, G.Adj y z → z = x)
    {a b : V} (w : G.Walk a b) (ha : a = x ∨ a = y) : b = x ∨ b = y := by
  induction w with
  | nil => exact ha
  | @cons a v b he rest ih =>
    apply ih
    rcases ha with rfl | rfl
    · exact Or.inr (hx v he)
    · exact Or.inl (hy v he)

private theorem leaves_not_adj {G : SimpleGraph V} (gc : G.Connected)
    (gn : 2 < Fintype.card V) {x y : V} (hx : Leaf G x) (hy : Leaf G y) :
    ¬ G.Adj x y := by
  classical
  intro he
  obtain ⟨a, _, hu⟩ := hx
  obtain ⟨b, _, hv⟩ := hy
  have hxy : ∀ z, G.Adj x z → z = y := fun z hz => (hu z hz).trans (hu y he).symm
  have hyx : ∀ z, G.Adj y z → z = x := fun z hz => (hv z hz).trans (hv x he.symm).symm
  have hsub : (Finset.univ : Finset V) ⊆ {x, y} := by
    intro z _
    obtain ⟨w⟩ := gc.preconnected x z
    simpa using walk_stays_pair hxy hyx w (Or.inl rfl)
  have hb := (Finset.card_le_card hsub).trans Finset.card_le_two
  simpa using (not_le_of_gt gn) (by simpa using hb)

private theorem not_leaf_of_support {G : SimpleGraph V} (gc : G.Connected)
    (gn : 2 < Fintype.card V) {x : V} (hx : x ∈ supports G) : ¬ Leaf G x := by
  intro hl
  obtain ⟨p, hp, he⟩ := hx
  exact leaves_not_adj gc gn hl hp he

private theorem exists_neighbor {G : SimpleGraph V} (gc : G.Connected)
    (gn : 2 < Fintype.card V) (x : V) : ∃ y, G.Adj x y := by
  classical
  letI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨y, hy⟩ := exists_ne x
  obtain ⟨w⟩ := gc.preconnected x y
  cases w with
  | nil => exact (hy rfl).elim
  | cons he _ => exact ⟨_, he⟩

private theorem two_neighbors_of_not_leaf {G : SimpleGraph V} (gc : G.Connected)
    (gn : 2 < Fintype.card V) {v : V} (hv : ¬ Leaf G v) :
    ∃ a b, a ≠ b ∧ G.Adj v a ∧ G.Adj v b := by
  classical
  obtain ⟨a, ha⟩ := exists_neighbor gc gn v
  by_cases h : ∃ b, G.Adj v b ∧ b ≠ a
  · obtain ⟨b, hb, hne⟩ := h
    exact ⟨a, b, hne.symm, ha, hb⟩
  · apply False.elim
    apply hv
    refine ⟨a, ha, ?_⟩
    intro z hz
    by_contra hne
    exact h ⟨z, hz, hne⟩

private theorem private_matching_aux {G : SimpleGraph V} (gc : G.Connected)
    (gn : 2 < Fintype.card V) (T : Finset V)
    (ht : ∀ s ∈ T, s ∈ supports G) :
    ∃ M : G.Subgraph, M.IsMatching ∧ M.edgeSet.ncard = T.card ∧
      M.verts ⊆ ((T : Set V) ∪ {p | Leaf G p ∧ ∃ s ∈ T, G.Adj p s}) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨⊥, ?_, ?_, ?_⟩
    · intro v hv
      simp at hv
    · simp
    · simp
  | @insert s T hs ih =>
    obtain ⟨M, hm, hc, hvM⟩ := ih (fun x hx => ht x (by simp [hx]))
    have hsS := ht s (by simp)
    obtain ⟨p, hp, hsp⟩ := hsS
    let N := G.subgraphOfAdj hsp
    have hn : N.IsMatching := SimpleGraph.Subgraph.IsMatching.subgraphOfAdj hsp
    have hd : Disjoint M.verts N.verts := by
      apply Set.disjoint_left.mpr
      intro z hz hzN
      have hzn : z ∈ ({s, p} : Set V) := hzN
      have hzM := hvM hz
      rcases Set.mem_insert_iff.mp hzn with hzs | hzp
      · subst z
        rcases hzM with hst | ⟨hsl, _⟩
        · exact hs hst
        · exact not_leaf_of_support gc gn (ht s (Finset.mem_insert_self s T)) hsl
      · have hzp' : z = p := Set.mem_singleton_iff.mp hzp
        subst z
        rcases hzM with hpt | ⟨_, t, hti, hpt⟩
        · change p ∈ T at hpt
          exact not_leaf_of_support gc gn (ht p (Finset.mem_insert_of_mem hpt)) hp
        · obtain ⟨w, _, huniq⟩ := hp
          have he : t = s := (huniq t hpt).trans (huniq s hsp.symm).symm
          exact hs (he ▸ hti)
    obtain ⟨hMN, he⟩ := union_matching hm hn hd
    refine ⟨M ⊔ N, hMN, ?_, ?_⟩
    · have hncard : N.edgeSet.ncard = 1 := by simp [N, SimpleGraph.edgeSet_subgraphOfAdj]
      simpa [hs, hc, hncard] using he
    · intro z hz
      rcases hz with hzM | hzN
      · rcases hvM hzM with hzT | ⟨hpl, x, hxT, hzA⟩
        · exact Or.inl (by simp [hzT])
        · exact Or.inr ⟨hpl, x, by simp [hxT], hzA⟩
      · have hh : z ∈ ({s, p} : Set V) := hzN
        rcases Set.mem_insert_iff.mp hh with rfl | hzp
        · exact Or.inl (by simp)
        · have heq : z = p := Set.mem_singleton_iff.mp hzp
          subst z
          exact Or.inr ⟨hp, s, by simp, hsp.symm⟩

private theorem private_matching {G : SimpleGraph V} (gc : G.Connected)
    (gn : 2 < Fintype.card V) :
    ∃ M : G.Subgraph, M.IsMatching ∧ M.edgeSet.ncard = (supports G).ncard ∧
      M.verts ⊆ supports G ∪ pendants G := by
  classical
  let T := (supports G).toFinset
  obtain ⟨M, hm, hc, hv⟩ := private_matching_aux gc gn T
    (fun s hs => by simpa [T] using hs)
  refine ⟨M, hm, ?_, ?_⟩
  · simpa [T, Set.ncard_eq_toFinset_card'] using hc
  · intro v hv'
    rcases hv hv' with hh | ⟨hh, _⟩
    · exact Or.inl (by simpa [T] using hh)
    · exact Or.inr hh

/-- Both-neighbor and one-neighbor demands. The stronger first condition
selects *all* neighbors of an omitted (Q)-vertex, not merely two. -/
def MixedDemandStatement (W : Type*) [Fintype W] : Prop :=
  ∀ (G : SimpleGraph W) (Q X : W → Prop),
  (∀ v w, Q v → Q w → ¬ G.Adj v w) →
  (∀ v, X v → ∃ w, G.Adj v w) →
  ∃ (D : Set W) (M : G.Subgraph), M.IsMatching ∧ D.ncard ≤ M.edgeSet.ncard ∧
    (∀ v, v ∉ D → X v → ∃ w ∈ D, G.Adj v w) ∧
    ∀ v w, v ∉ D → Q v → G.Adj v w → w ∈ D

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


private theorem matching_mono {G H : SimpleGraph V} (h : H ≤ G) :
    matchingNumber H ≤ matchingNumber G := by
  obtain ⟨M, hM, hc⟩ := matching_max H
  rw [← hc, ← lift_edges h M]
  exact matching_le G (liftMatching h M) (lift_isMatching h hM)

def twoAmong (G : SimpleGraph V) (B : Set V) (v : V) : Prop :=
  ∃ a ∈ B, ∃ b ∈ B, a ≠ b ∧ G.Adj v a ∧ G.Adj v b

private theorem bound_pendants (mix : MixedDemandStatement V) (G : SimpleGraph V)
    (gc : G.Connected) (gn : 2 < Fintype.card V) :
    twoDominationNumber G ≤ matchingNumber G +
      saturationNumber (restrictGraph G (neighbors G (supports G))ᶜ) +
      (pendants G).ncard := by
  classical
  let P := pendants G
  let S := supports G
  let U := P ∪ S
  let W := (neighbors G S)ᶜ
  let R := Uᶜ ∩ W
  have hRW : restrictGraph G R = restrictGraph G W := restrict_noIsolatedLeafSupports G
  obtain ⟨MR, hMRfull, hMRmin⟩ := saturation_min (restrictGraph G R)
  have hMR := hMRfull.1
  let X := MR.verts
  let B := U ∪ X
  let F := Bᶜ
  let J := restrictGraph G F
  let Q : V → Prop := fun v => v ∈ R ∧ v ∈ F
  let A : V → Prop := fun v => v ∈ F ∧ ¬ twoAmong G B v
  have hQ : ∀ v w, Q v → Q w → ¬ J.Adj v w := by
    intro v w hv hw he
    have vX : v ∉ X := fun h => hv.2 (Or.inr h)
    have wX : w ∉ X := fun h => hw.2 (Or.inr h)
    exact (hMRfull.2 v w ⟨he.1, hv.1, hw.1⟩).elim vX wX
  have hA : ∀ v, A v → ∃ w, J.Adj v w := by
    intro v hv
    have hnv : ¬ Leaf G v := fun hp => hv.1 (Or.inl (Or.inl hp))
    obtain ⟨a, b, hab, hva, hvb⟩ := two_neighbors_of_not_leaf gc gn hnv
    by_cases ha : a ∈ B
    · have hb : b ∉ B := fun hb => hv.2 ⟨a, ha, b, hb, hab, hva, hvb⟩
      exact ⟨b, hvb, hv.1, hb⟩
    · exact ⟨a, hva, hv.1, ha⟩
  obtain ⟨C, MC, hMC, hC, hX, hY⟩ := mix J Q A hQ hA
  have hDom : IsTwoDominating G (B ∪ C) := by
    intro v hv
    have hvB : v ∉ B := fun h => hv (Or.inl h)
    have hvC : v ∉ C := fun h => hv (Or.inr h)
    by_cases htwo : twoAmong G B v
    · obtain ⟨a, ha, b, hb, hab, h1, h2⟩ := htwo
      exact ⟨a, Or.inl ha, b, Or.inl hb, hab, h1, h2⟩
    · by_cases hR : v ∈ R
      · have hnv : ¬ Leaf G v := fun hp => hvB (Or.inl (Or.inl hp))
        obtain ⟨a, b, hab, hva, hvb⟩ := two_neighbors_of_not_leaf gc gn hnv
        have hcover : ∀ w, G.Adj v w → w ∈ B ∪ C := by
          intro w hw
          by_cases h : w ∈ B
          · exact Or.inl h
          · exact Or.inr (hY v w hvC ⟨hR, hvB⟩ ⟨hw, hvB, h⟩)
        exact ⟨a, hcover a hva, b, hcover b hvb, hab, hva, hvb⟩
      · have hs : v ∈ neighbors G S := by
          by_contra hn
          apply hR
          exact ⟨fun hu => hvB (Or.inl hu), hn⟩
        obtain ⟨a, haS, hva⟩ := hs
        obtain ⟨b, hbC, hvb⟩ := hX v hvC ⟨hvB, htwo⟩
        have haB : a ∈ B := Or.inl (Or.inr haS)
        have hab : a ≠ b := fun e => hvb.2.2 (e ▸ haB)
        exact ⟨a, Or.inl haB, b, Or.inr hbC, hab, hva, hvb.1⟩
  obtain ⟨MP, hMP, hMPcard, hMPsub⟩ := private_matching gc gn
  let MR' := liftMatching (show restrictGraph G R ≤ G from fun _ _ h => h.1) MR
  let MC' := liftMatching (show J ≤ G from fun _ _ h => h.1) MC
  have hMR' : MR'.IsMatching := lift_isMatching _ hMR
  have hMC' : MC'.IsMatching := lift_isMatching _ hMC
  have hXR : X ⊆ R := verts_subset_of_matching hMR
  have hCF : MC'.verts ⊆ F := verts_subset_of_matching hMC
  have hPR : Disjoint MP.verts MR'.verts := by
    refine Set.disjoint_left.mpr ?_
    intro v hp hr
    obtain hp' | hp' := hMPsub hp
    · exact (hXR hr).1 (Or.inr hp')
    · exact (hXR hr).1 (Or.inl hp')
  have hPC : Disjoint (MP ⊔ MR').verts MC'.verts := by
    refine Set.disjoint_left.mpr ?_
    intro v hx he
    apply hCF he
    rcases hx with hp | hr
    · rcases hMPsub hp with hs | hs
      · exact Or.inl (Or.inr hs)
      · exact Or.inl (Or.inl hs)
    · exact Or.inr hr
  obtain ⟨hm1, he1⟩ := union_matching hMP hMR' hPR
  obtain ⟨hm2, he2⟩ := union_matching hm1 hMC' hPC
  have hbmatch := matching_le G ((MP ⊔ MR') ⊔ MC') hm2
  rw [he2, he1] at hbmatch
  have hbmatch' : S.ncard + MR.edgeSet.ncard + MC.edgeSet.ncard ≤ matchingNumber G := by
    simpa [MR', MC', lift_edges, hMPcard, S] using hbmatch
  have hcX : X.ncard = 2 * MR.edgeSet.ncard := matching_verts_card hMR
  have hrmon : MR.edgeSet.ncard = saturationNumber (restrictGraph G W) := by
    rw [hMRmin, hRW]
  have hf := gamma_le G hDom
  have hbc := Set.ncard_union_le B C
  have hux := Set.ncard_union_le U X
  have hps := Set.ncard_union_le P S
  change B.ncard ≤ U.ncard + X.ncard at hux
  change U.ncard ≤ P.ncard + S.ncard at hps
  have hsum : twoDominationNumber G ≤ matchingNumber G +
      saturationNumber (restrictGraph G W) + P.ncard := by
    have hCx := hC
    omega
  exact hsum

private theorem leaf_ncard {G : SimpleGraph V} {v : V} (h : Leaf G v) :
    (G.neighborSet v).ncard = 1 := by
  obtain ⟨w, hw, hu⟩ := h
  apply Set.ncard_eq_one.mpr
  refine ⟨w, Set.ext fun u => ?_⟩
  change G.Adj v u ↔ u = w
  exact ⟨fun ha => hu u ha, fun q => q.symm ▸ hw⟩

private theorem pendant_subset_minDegree {G : SimpleGraph V} (gc : G.Connected)
    (gn : 2 < Fintype.card V) : pendants G ⊆ minimumDegreeVertices G := by
  intro p hp
  have hp1 := leaf_ncard hp
  change (G.neighborSet p).ncard = sInf (Set.range fun v => (G.neighborSet v).ncard)
  letI : Nonempty V := ⟨p⟩
  have hlow : 1 ≤ sInf (Set.range fun v => (G.neighborSet v).ncard) := by
    apply le_csInf (Set.range_nonempty _)
    rintro _ ⟨v, rfl⟩
    obtain ⟨w, hw⟩ := exists_neighbor gc gn v
    exact (Set.ncard_pos (Set.toFinite (G.neighborSet v))).mpr ⟨w, hw⟩
  have hhi : sInf (Set.range fun v => (G.neighborSet v).ncard) ≤ 1 := by
    rw [← hp1]
    exact csInf_le (OrderBot.bddBelow _) ⟨p, rfl⟩
  omega

theorem wow392d_of_mixed (mix : MixedDemandStatement V) (G : SimpleGraph V)
    (gc : G.Connected) (gn : 2 < Fintype.card V) :
    twoDominationNumber G ≤ matchingNumber G +
      matchingNumber (restrictGraph G (neighbors G (supports G))ᶜ) +
      (minimumDegreeVertices G).ncard := by
  have h := bound_pendants mix G gc gn
  have hsat := saturation_le_matching (restrictGraph G (neighbors G (supports G))ᶜ)
  have hP := Set.ncard_le_ncard (pendant_subset_minDegree gc gn)
  omega

/-- Written on the Wall II conjecture #392d, using actual matching and
ordinary (not total) 2-domination numbers. -/
theorem conjecture392d (G : SimpleGraph V) (gc : G.Connected)
    (gn : 2 < Fintype.card V) :
    twoDominationNumber G ≤ matchingNumber G +
      matchingNumber (restrictGraph G (neighbors G (supports G))ᶜ) +
      (minimumDegreeVertices G).ncard := by
  classical
  apply wow392d_of_mixed _ G gc gn
  intro J Q A hQ hA
  obtain ⟨D, M, hM, hc, h1, h2⟩ := mixed_demand J Q A hQ hA
  exact ⟨(D : Set V), M, hM, by simpa using hc, by simpa using h1, by simpa using h2⟩

/-- The stronger bound from the manuscript: replace the second matching
number by the size of a smallest maximal matching, and count only leaves. -/
theorem conjecture392d_strengthened (G : SimpleGraph V) (gc : G.Connected)
    (gn : 2 < Fintype.card V) :
    twoDominationNumber G ≤ matchingNumber G +
      saturationNumber (restrictGraph G (neighbors G (supports G))ᶜ) +
      (pendants G).ncard := by
  classical
  apply bound_pendants _ G gc gn
  intro J Q A hQ hA
  obtain ⟨D, M, hM, hc, h1, h2⟩ := mixed_demand J Q A hQ hA
  exact ⟨(D : Set V), M, hM, by simpa using hc, by simpa using h1, by simpa using h2⟩

#print axioms conjecture392d
#print axioms conjecture392d_strengthened

end Wow392d

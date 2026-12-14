import Rank36Base
import Rank36Star
import Mathlib.Data.Fintype.EquivFin

open Finset
open scoped Classical
namespace Rank36

variable {α : Type*} [DecidableEq α] {F : Set (Finset α)}

/-- Given any prescribed point, all the other seven can be avoided at once. -/
theorem singleton_through (hU : Uniform F) (hL : Local F) (hA : Avoids F)
    {A B : Finset α} (aF : A ∈ F) (bF : B ∈ F) (h : (A ∩ B).card = 8)
    {p : α} (hp : p ∈ A ∩ B) :
    ∃ C ∈ F, A ∩ B ∩ C = {p} := by
  obtain ⟨C,cF,hc⟩ := hA ((A ∩ B).erase p) (by rw [card_erase_of_mem hp,h])
  have sub : A ∩ B ∩ C ⊆ {p} := by
    intro x hx
    rw [mem_singleton]
    obtain ⟨hab, hcx⟩ := mem_inter.mp hx
    by_contra hn
    exact disjoint_left.mp hc hcx (mem_erase.mpr ⟨hn,hab⟩)
  have non := common₃ hU hL aF bF cF
  rw [← inter_assoc] at non
  exact ⟨C,cF,eq_of_subset_of_card_le sub (by rw [card_singleton]; exact card_pos.mpr non)⟩

theorem exists_star (hU : Uniform F) (hL : Local F) (hA : Avoids F)
    {A B : Finset α} (aF : A ∈ F) (bF : B ∈ F) (h : (A ∩ B).card = 8) :
    ∃ E, Star F A B E := by
  let e := (Finset.equivFinOfCardEq h).symm
  have ex : ∀ i : Fin 8, ∃ C ∈ F, A ∩ B ∩ C = {(e i).val} :=
    fun i => singleton_through hU hL hA aF bF h (e i).property
  let E := fun i => Classical.choose (ex i)
  have spec (i) : E i ∈ F ∧ A ∩ B ∩ E i = {(e i).val} := Classical.choose_spec (ex i)
  refine ⟨E, fun i => (spec i).1, ?_, ?_⟩
  · intro i
    rw [(spec i).2, card_singleton]
  · intro i j hij
    rw [(spec i).2, (spec j).2]
    apply disjoint_left.mpr
    intro x hx hy
    apply hij
    apply e.injective
    exact Subtype.ext ((mem_singleton.mp hx).symm.trans (mem_singleton.mp hy))

/-- A companion hits each anchor exactly eight times. -/
theorem companion_size (hU : Uniform F) (hL : Local F) (hA : Avoids F)
    {A B C : Finset α} (aF : A ∈ F) (bF : B ∈ F) (cF : C ∈ F)
    (hs : (A ∩ B ∩ C).card = 1) :
    (A ∩ C).card = 8 ∧ (B ∩ C).card = 8 := by
  have ht : (C ∩ (A ∩ B)).card = 1 := by rw [inter_comm,hs]
  have sum := small_triple hU hL hA cF aF bF (by omega)
  rw [inter_comm C A, inter_comm C B, ht] at sum
  have ac := pair_ge hU hL hA aF cF
  have bc := pair_ge hU hL hA bF cF
  omega

private theorem row_size (hU : Uniform F) (hL : Local F) (hA : Avoids F)
    {A B C : Finset α} (aF : A ∈ F) (bF : B ∈ F) (cF : C ∈ F)
    (hs : (A ∩ B ∩ C).card = 1) : ((A ∪ B) ∩ C).card = 15 := by
  obtain ⟨ac,bc⟩ := companion_size hU hL hA aF bF cF hs
  have co := card_union_add_card_inter (A ∩ C) (B ∩ C)
  have he : (A ∩ C) ∩ (B ∩ C) = A ∩ B ∩ C := by ext; simp
  rw [← union_inter_distrib_right, he] at co
  omega

/-- No repeated companion point lies outside the two anchors. -/
theorem no_exterior (hU : Uniform F) (hL : Local F) (hA : Avoids F)
    {A B C D : Finset α} (aF : A ∈ F) (bF : B ∈ F) (cF : C ∈ F) (dF : D ∈ F)
    (hm : (A ∩ B).card = 8)
    (hc : (A ∩ B ∩ C).card = 1) (hd : (A ∩ B ∩ D).card = 1)
    (dis : Disjoint (A ∩ B ∩ C) (A ∩ B ∩ D)) :
    C ∩ D ⊆ A ∪ B := by
  intro x hx
  obtain ⟨cx,dx⟩ := mem_inter.mp hx
  by_contra hnx
  have sub : insert x ((A ∪ B) ∩ D) ⊆ (A ∪ B ∪ C) ∩ D := by
    intro y hy
    rcases mem_insert.mp hy with rfl|hy
    · exact mem_inter.mpr ⟨mem_union_right _ cx,dx⟩
    · obtain ⟨ab,dy⟩ := mem_inter.mp hy
      exact mem_inter.mpr ⟨mem_union_left _ ab,dy⟩
  have hm' := card_le_card sub
  rw [card_insert_of_notMem (show x ∉ (A ∪ B) ∩ D from fun hx => hnx (mem_inter.mp hx).1),
    row_size hU hL hA aF bF dF hd] at hm'
  have h1 := card_union_add_card_inter A B
  have h2 := card_union_add_card_inter (A ∪ B) C
  have h3 := card_union_add_card_inter (A ∪ B ∪ C) D
  have hc' := row_size hU hL hA aF bF cF hc
  have ha := hU A aF
  have hb := hU B bF
  have hcc := hU C cF
  have hdd := hU D dF
  have hs : (A ∪ B ∪ C ∪ D).card ≤ 105 := by omega
  have ht : ({A,B,C,D} : Finset (Finset α)).card ≤ 7 := by
    have ha' := card_insert_le A ({B,C,D} : Finset (Finset α))
    have hb' := card_insert_le B ({C,D} : Finset (Finset α))
    have hc'' := card_insert_le C ({D} : Finset (Finset α))
    rw [card_singleton] at hc''
    omega
  obtain ⟨y,hy⟩ := hL {A,B,C,D} (by simpa using And.intro aF (And.intro bF (And.intro cF dF)))
    (by simp) ht (by simpa only [biUnion_insert, id_eq, singleton_biUnion, union_assoc] using hs)
  have hab : y ∈ A ∩ B := mem_inter.mpr ⟨hy A (by simp),hy B (by simp)⟩
  exact disjoint_left.mp dis (mem_inter.mpr ⟨hab,hy C (by simp)⟩) (mem_inter.mpr ⟨hab,hy D (by simp)⟩)



theorem star_no_exterior (hU : Uniform F) (hL : Local F) (hA : Avoids F)
    {A B : Finset α} {E : Fin 8 → Finset α} (aF : A ∈ F) (bF : B ∈ F)
    (hm : (A ∩ B).card = 8) (s : Star F A B E) (i j : Fin 8) (ne : i ≠ j) :
    E i ∩ E j ⊆ A ∪ B :=
  no_exterior hU hL hA aF bF (s.1 i) (s.1 j) hm (s.2.1 i) (s.2.1 j) (s.2.2 i j ne)

/-- Each repeated pair partitions into its two wing traces, with no overlap
on the anchor core and no point outside the anchor union. -/
theorem pair_partition (hU : Uniform F) (hL : Local F) (hA : Avoids F)
    {A B C D : Finset α} (aF : A ∈ F) (bF : B ∈ F) (cF : C ∈ F) (dF : D ∈ F)
    (hm : (A ∩ B).card = 8)
    (hc : (A ∩ B ∩ C).card = 1) (hd : (A ∩ B ∩ D).card = 1)
    (dis : Disjoint (A ∩ B ∩ C) (A ∩ B ∩ D)) :
    (C ∩ D).card = (A ∩ C ∩ D).card + (B ∩ C ∩ D).card := by
  have sub := no_exterior hU hL hA aF bF cF dF hm hc hd dis
  have diff : Disjoint (A ∩ C ∩ D) (B ∩ C ∩ D) := by
    apply disjoint_left.mpr
    intro x hx hy
    simp only [mem_inter] at hx hy
    have ab := mem_inter.mpr (And.intro hx.1.1 hy.1.1)
    exact disjoint_left.mp dis (mem_inter.mpr ⟨ab,hx.1.2⟩) (mem_inter.mpr ⟨ab,hx.2⟩)
  have eq : (A ∩ C ∩ D) ∪ (B ∩ C ∩ D) = C ∩ D := by
    rw [← union_inter_distrib_right, ← union_inter_distrib_right, inter_assoc,
      inter_eq_right.mpr sub]
  rw [← card_union_of_disjoint diff, eq]

private theorem same_wing {A B C D : Finset α}
    (dis : Disjoint (A ∩ B ∩ C) (A ∩ B ∩ D)) :
    ((A ∩ C) \ B) ∩ ((A ∩ D) \ B) = A ∩ C ∩ D := by
  ext x
  simp only [mem_inter, mem_sdiff]
  constructor
  · rintro ⟨⟨ac,_⟩,⟨⟨_,d⟩,_⟩⟩
    exact ⟨ac,d⟩
  · rintro ⟨⟨a,c⟩,d⟩
    have nx : x ∉ B := by
      intro b
      have ab := mem_inter.mpr (And.intro a b)
      exact disjoint_left.mp dis (mem_inter.mpr ⟨ab,c⟩) (mem_inter.mpr ⟨ab,d⟩)
    exact ⟨⟨⟨a,c⟩,nx⟩,⟨⟨a,d⟩,nx⟩⟩

private theorem triple_shores (A B C D G : Finset α) :
    (((A ∩ C) \ B) ∩ ((A ∩ D) \ B) ∩ ((A ∩ G) \ B)).card +
    (((B ∩ C) \ A) ∩ ((B ∩ D) \ A) ∩ ((B ∩ G) \ A)).card ≤
    (C ∩ D ∩ G).card := by
  have dis : Disjoint (((A ∩ C) \ B) ∩ ((A ∩ D) \ B) ∩ ((A ∩ G) \ B))
      (((B ∩ C) \ A) ∩ ((B ∩ D) \ A) ∩ ((B ∩ G) \ A)) := by
    apply disjoint_left.mpr
    intro x hx hy
    simp only [mem_sdiff,mem_inter] at hx hy
    exact hx.2.2 hy.2.1.1
  rw [← card_union_of_disjoint dis]
  apply card_le_card
  intro x hx
  simp only [mem_union,mem_sdiff,mem_inter] at hx ⊢
  rcases hx with hx | hx <;> exact ⟨⟨hx.1.1.1.2,hx.1.2.1.2⟩,hx.2.1.2⟩

/-- Convert a four-per-shore overlap cap into the exact two-shore
moment instance. Nothing outside the two anchors is counted. -/
theorem project (hU : Uniform F) (hL : Local F) (hA : Avoids F)
    {A B : Finset α} {E : Fin 8 → Finset α} (aF : A ∈ F) (bF : B ∈ F)
    (hm : (A ∩ B).card = 8) (s : Star F A B E)
    (cap : ∀ {P Q C D : Finset α}, P ∈ F → Q ∈ F → C ∈ F → D ∈ F →
      (P ∩ Q).card = 8 → (P ∩ Q ∩ C).card = 1 → (P ∩ Q ∩ D).card = 1 →
      Disjoint (P ∩ Q ∩ C) (P ∩ Q ∩ D) → (P ∩ C ∩ D).card ≤ 4)
    (spread : ∀ {P Q D : Finset α}, P ∈ F → Q ∈ F → D ∈ F →
      (P ∩ Q).card = 8 → 7 + 2 * (P ∩ Q ∩ D).card ≤ (P ∩ D).card + (Q ∩ D).card) :
    ∃ U V : Fin 8 → Finset α,
      (∀ i, (U i).card = 7) ∧ (∀ i, (V i).card = 7) ∧
      (∀ i j, i ≠ j → (U i ∩ U j).card = 4) ∧
      (∀ i j, i ≠ j → (V i ∩ V j).card = 4) ∧
      (∀ i j k, i ≠ j → i ≠ k → j ≠ k →
        (U i ∩ U j ∩ U k).card + (V i ∩ V j ∩ V k).card ≤ 4) := by
  let U i := (A ∩ E i) \ B
  let V i := (B ∩ E i) \ A
  have rev : Star F B A E := by unfold Star; rw [inter_comm B A]; exact s
  have pair (i j : Fin 8) (ne : i ≠ j) :
      (E i ∩ E j).card = 8 ∧ (U i ∩ U j).card = 4 ∧ (V i ∩ V j).card = 4 := by
    have ge := pair_ge hU hL hA (s.1 i) (s.1 j)
    have part := pair_partition hU hL hA aF bF (s.1 i) (s.1 j) hm
      (s.2.1 i) (s.2.1 j) (s.2.2 i j ne)
    have left := cap aF bF (s.1 i) (s.1 j) hm (s.2.1 i) (s.2.1 j) (s.2.2 i j ne)
    have right := cap bF aF (s.1 i) (s.1 j) (by rw [inter_comm,hm])
      (rev.2.1 i) (rev.2.1 j) (rev.2.2 i j ne)
    unfold U V
    rw [same_wing (s.2.2 i j ne), same_wing (rev.2.2 i j ne)]
    omega
  refine ⟨U,V,?_,?_,fun i j h => (pair i j h).2.1,fun i j h => (pair i j h).2.2,?_⟩
  · intro i
    have ac := (companion_size hU hL hA aF bF (s.1 i) (s.2.1 i)).1
    have ct := card_sdiff_add_card_inter (A ∩ E i) B
    rw [inter_right_comm A (E i) B, s.2.1 i,ac] at ct
    unfold U
    omega
  · intro i
    have bc := (companion_size hU hL hA aF bF (s.1 i) (s.2.1 i)).2
    have ct := card_sdiff_add_card_inter (B ∩ E i) A
    rw [inter_right_comm B (E i) A, rev.2.1 i,bc] at ct
    unfold V
    omega
  · intro i j k hij hik hjk
    have t := spread (s.1 i) (s.1 j) (s.1 k) (pair i j hij).1
    rw [(pair i k hik).1, (pair j k hjk).1] at t
    exact (triple_shores A B (E i) (E j) (E k)).trans (by omega)

end Rank36

#print axioms Rank36.exists_star
#print axioms Rank36.no_exterior
#print axioms Rank36.project

import Finish
import Prelude31
import Mathlib.Data.Fintype.EquivFin

open Finset
open scoped Classical
namespace Rank31

variable {α : Type*} [DecidableEq α] {F : Set (Finset α)}

/-- Given any prescribed point, all the other six can be avoided at once. -/
theorem singleton_through (hU : Uniform F) (hL : Local F) (hA : Avoids F)
    {A B : Finset α} (aF : A ∈ F) (bF : B ∈ F) (h : (A ∩ B).card = 7)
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
    {A B : Finset α} (aF : A ∈ F) (bF : B ∈ F) (h : (A ∩ B).card = 7) :
    ∃ E, Star F A B E := by
  let e := (Finset.equivFinOfCardEq h).symm
  have ex : ∀ i : Fin 7, ∃ C ∈ F, A ∩ B ∩ C = {(e i).val} :=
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

/-- A companion hits each anchor exactly seven times. -/
theorem companion_size (hU : Uniform F) (hL : Local F) (hA : Avoids F)
    {A B C : Finset α} (aF : A ∈ F) (bF : B ∈ F) (cF : C ∈ F)
    (hs : (A ∩ B ∩ C).card = 1) :
    (A ∩ C).card = 7 ∧ (B ∩ C).card = 7 := by
  have ht : (C ∩ (A ∩ B)).card = 1 := by rw [inter_comm,hs]
  have sum := small_triple hU hL hA cF aF bF (by omega)
  rw [inter_comm C A, inter_comm C B, ht] at sum
  have ac := pair_ge hU hL hA aF cF
  have bc := pair_ge hU hL hA bF cF
  omega

private theorem row_size (hU : Uniform F) (hL : Local F) (hA : Avoids F)
    {A B C : Finset α} (aF : A ∈ F) (bF : B ∈ F) (cF : C ∈ F)
    (hs : (A ∩ B ∩ C).card = 1) : ((A ∪ B) ∩ C).card = 13 := by
  obtain ⟨ac,bc⟩ := companion_size hU hL hA aF bF cF hs
  have co := card_union_add_card_inter (A ∩ C) (B ∩ C)
  have he : (A ∩ C) ∩ (B ∩ C) = A ∩ B ∩ C := by ext; simp
  rw [← union_inter_distrib_right, he] at co
  omega

/-- No repeated companion point lies outside the two anchors. -/
theorem no_exterior (hU : Uniform F) (hL : Local F) (hA : Avoids F)
    {A B C D : Finset α} (aF : A ∈ F) (bF : B ∈ F) (cF : C ∈ F) (dF : D ∈ F)
    (hm : (A ∩ B).card = 7)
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
  have hs : (A ∪ B ∪ C ∪ D).card ≤ 90 := by omega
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


/-- Remaining external inputs. 'overlap' and 'pivot' are the outcomes of
Stone's computational tests. 'mixed' is the existence conclusion from the
separate exclusion of components containing only balanced quartets. These
are explicit hypotheses, not definitions of a successful transversal. -/
structure Stone (F : Set (Finset α)) : Prop where
  mixed : ∃ A ∈ F, ∃ B ∈ F, ∃ C ∈ F, ∃ D ∈ F,
    (A ∩ B).card = 7 ∧ (A ∩ B ∩ C).card = 1 ∧ (A ∩ B ∩ D).card = 1 ∧
    Disjoint (A ∩ B ∩ C) (A ∩ B ∩ D) ∧ (A ∩ C ∩ D).card = 3 ∧ (B ∩ C ∩ D).card = 4
  overlap : ∀ {A B C D : Finset α}, A ∈ F → B ∈ F → C ∈ F → D ∈ F →
    (A ∩ B).card = 7 → (A ∩ B ∩ C).card = 1 → (A ∩ B ∩ D).card = 1 →
    Disjoint (A ∩ B ∩ C) (A ∩ B ∩ D) → (A ∩ C ∩ D).card ≤ 4
  pivot : ∀ {A B C D X : Finset α}, A ∈ F → B ∈ F → C ∈ F → D ∈ F → X ∈ F →
    (A ∩ B).card = 7 → (A ∩ B ∩ C).card = 1 → (A ∩ B ∩ D).card = 1 →
    Disjoint (A ∩ B ∩ C) (A ∩ B ∩ D) →
    ∀ {x : α}, x ∈ A ∩ C → x ∉ B → x ∉ D → A ∩ C ∩ X = {x} → A ∩ B ∩ D ⊆ X

/-- Seven distinct singleton traces use the full central intersection. -/
theorem star_covers {A B : Finset α} {E : Fin 7 → Finset α}
    (hm : (A ∩ B).card = 7) (s : Star F A B E) :
    univ.biUnion (fun i => (A ∩ B) ∩ E i) = A ∩ B := by
  exact (sevenTracePacking (A ∩ B) (fun i => (A ∩ B) ∩ E i) hm.ge
    (by omega) (fun _ => inter_subset_left) s.2.2 (fun i => by rw [hm,s.2.1 i]; decide)).2.2

/-- Even using only the first implication of Stone's pivot test, no
projected point can be private to one row. -/
theorem projection_repeats (hU : Uniform F) (hL : Local F) (hA : Avoids F)
    (S : Stone F) {A B : Finset α} {E : Fin 7 → Finset α}
    (aF : A ∈ F) (bF : B ∈ F) (hm : (A ∩ B).card = 7) (s : Star F A B E)
    (i : Fin 7) : (A ∩ E i) \ B ⊆ RepeatOn A E := by
  intro x hx
  obtain ⟨xe,xb⟩ := mem_sdiff.mp hx
  obtain ⟨xa,xi⟩ := mem_inter.mp xe
  apply mem_filter.mpr
  refine ⟨xa, ?_⟩
  by_contra hsolo
  have missing (j : Fin 7) (ne : i ≠ j) : x ∉ E j :=
    fun xj => hsolo ⟨i,j,ne,xi,xj⟩
  have hi := s.2.1 i
  have hi' : (A ∩ E i ∩ B).card = 1 := by rw [inter_right_comm]; exact hi
  have ac := (companion_size hU hL hA aF bF (s.1 i) hi).1
  obtain ⟨X,xF,sx⟩ := singleton_through hU hL hA aF (s.1 i) ac xe
  have dis : Disjoint (A ∩ E i ∩ B) (A ∩ E i ∩ X) := by
    rw [sx]
    apply disjoint_left.mpr
    intro z hz hm'
    rw [mem_singleton] at hm'
    subst z
    exact xb (mem_inter.mp hz).2
  have cap := S.overlap aF (s.1 i) bF xF ac hi' (by rw [sx, card_singleton]) dis
  have sub : A ∩ B ⊆ (A ∩ B ∩ E i) ∪ (A ∩ B ∩ X) := by
    intro y hy
    have mem := hy
    rw [← star_covers hm s] at mem
    obtain ⟨j,_,yj⟩ := mem_biUnion.mp mem
    by_cases ne : i = j
    · subst j
      exact mem_union_left _ yj
    · have yy := S.pivot aF bF (s.1 i) (s.1 j) xF hm hi (s.2.1 j) (s.2.2 i j ne)
        xe xb (missing j ne) sx yj
      exact mem_union_right _ (mem_inter.mpr ⟨hy,yy⟩)
  have count := (card_le_card sub).trans (card_union_le _ _)
  omega

theorem large_trace (hU : Uniform F) (hL : Local F) (hA : Avoids F)
    (S : Stone F) {R G : Finset α} {E : Fin 7 → Finset α}
    (hR : R ∈ F) (hG : G ∈ F) (hm : (R ∩ G).card = 7) (s : Star F R G E) :
    8 ≤ (RepeatOn R E).card := by
  let U (i : Fin 7) := (R ∩ E i) \ G
  have six (i) : (U i).card = 6 := by
    have c := (companion_size hU hL hA hR hG (s.1 i) (s.2.1 i)).1
    have hc := card_sdiff_add_card_inter (R ∩ E i) G
    rw [inter_right_comm R (E i) G, s.2.1 i, c] at hc
    unfold U
    omega
  have cap := S.overlap hR hG (s.1 0) (s.1 1) hm (s.2.1 0) (s.2.1 1) (s.2.2 0 1 (by decide))
  have sub : U 0 ∩ U 1 ⊆ R ∩ E 0 ∩ E 1 := by
    intro x hx
    obtain ⟨h0,h1⟩ := mem_inter.mp hx
    exact mem_inter.mpr ⟨(mem_sdiff.mp h0).1, (mem_inter.mp (mem_sdiff.mp h1).1).2⟩
  have ub := (card_le_card sub).trans cap
  have cnt := card_union_add_card_inter (U 0) (U 1)
  rw [six,six] at cnt
  have lower := card_le_card (union_subset (projection_repeats hU hL hA S hR hG hm s 0)
    (projection_repeats hU hL hA S hR hG hm s 1))
  change (U 0 ∪ U 1).card ≤ (RepeatOn R E).card at lower
  omega

/-- A mixed quartet's two companions themselves form a minimum pair. -/
theorem mixed_minimum (hU : Uniform F) (hL : Local F) (hA : Avoids F)
    {A B C D : Finset α} (aF : A ∈ F) (bF : B ∈ F) (cF : C ∈ F) (dF : D ∈ F)
    (hm : (A ∩ B).card = 7)
    (hc : (A ∩ B ∩ C).card = 1) (hd : (A ∩ B ∩ D).card = 1)
    (dis : Disjoint (A ∩ B ∩ C) (A ∩ B ∩ D))
    (three : (A ∩ C ∩ D).card = 3) (four : (B ∩ C ∩ D).card = 4) :
    (C ∩ D).card = 7 := by
  have cov := no_exterior hU hL hA aF bF cF dF hm hc hd dis
  have sub : C ∩ D ⊆ (A ∩ C ∩ D) ∪ (B ∩ C ∩ D) := by
    intro x hx
    obtain ⟨cx,dx⟩ := mem_inter.mp hx
    rcases mem_union.mp (cov hx) with ax|bx
    · exact mem_union_left _ (mem_inter.mpr ⟨mem_inter.mpr ⟨ax,cx⟩,dx⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨mem_inter.mpr ⟨bx,cx⟩,dx⟩)
  have upper := (card_le_card sub).trans (card_union_le _ _)
  have lower := pair_ge hU hL hA cF dF
  omega

/-- Each repeated point of the new star is in exactly one of C or D.
Thus the old anchor B has room for at most six repeated points. -/
theorem small_trace (hU : Uniform F) (hL : Local F) (hA : Avoids F)
    (S : Stone F) :
    ∃ B ∈ F, ∃ E : Fin 7 → Finset α, (∀ i, E i ∈ F) ∧ (RepeatOn B E).card ≤ 6 := by
  obtain ⟨A,aF,B,bF,C,cF,D,dF,hm,hc,hd,dis,three,four⟩ := S.mixed
  have cd := mixed_minimum hU hL hA aF bF cF dF hm hc hd dis three four
  have bc := (companion_size hU hL hA aF bF cF hc).2
  have bd := (companion_size hU hL hA aF bF dF hd).2
  obtain ⟨E,s⟩ := exists_star hU hL hA cF dF cd
  refine ⟨B,bF,E,s.1,?_⟩
  have sub : RepeatOn B E ⊆ ((B ∩ C) \ D) ∪ ((B ∩ D) \ C) := by
    intro x hx
    obtain ⟨xb,i,j,ne,xi,xj⟩ := mem_filter.mp hx
    have cov := no_exterior hU hL hA cF dF (s.1 i) (s.1 j) cd (s.2.1 i) (s.2.1 j) (s.2.2 i j ne)
    have notBoth : x ∉ C ∩ D := fun xp => disjoint_left.mp (s.2.2 i j ne)
      (mem_inter.mpr ⟨xp,xi⟩) (mem_inter.mpr ⟨xp,xj⟩)
    rcases mem_union.mp (cov (mem_inter.mpr ⟨xi,xj⟩)) with xc|xd
    · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_inter.mpr ⟨xb,xc⟩,
        fun xd => notBoth (mem_inter.mpr ⟨xc,xd⟩)⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_inter.mpr ⟨xb,xd⟩,
        fun xc => notBoth (mem_inter.mpr ⟨xc,xd⟩)⟩)
  have total := (card_le_card sub).trans (card_union_le _ _)
  have left := card_sdiff_add_card_inter (B ∩ C) D
  have right := card_sdiff_add_card_inter (B ∩ D) C
  rw [inter_right_comm B D C] at right
  omega

end Rank31

#print axioms Rank31.small_trace
#print axioms Rank31.large_trace

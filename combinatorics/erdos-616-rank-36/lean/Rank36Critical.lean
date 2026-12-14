import Rank36Compact
import Rank36Minimum

namespace Rank36
open Finset
variable {α : Type*} [DecidableEq α]

/-- Prescribe any thin trace by avoiding its complement in an intersection. -/
theorem thin_trace {F : Set (Finset α)} (hU : Uniform F) (hL : Local F)
    (hA : Avoids F) {A B J : Finset α} (aF : A ∈ F) (bF : B ∈ F)
    (hab : (A ∩ B).card ≤ 14) (hJ : J ⊆ A ∩ B)
    (jSize : J.card + 7 = (A ∩ B).card) :
    ∃ C ∈ F, A ∩ B ∩ C = J ∧ (A ∩ C).card = 8 ∧ (B ∩ C).card = 8 := by
  have comp := card_sdiff_add_card_eq_card hJ
  obtain ⟨C,cF,d⟩ := hA ((A ∩ B) \ J) (by omega)
  have sub : A ∩ B ∩ C ⊆ J := by
    intro x hx
    obtain ⟨xp,xc⟩ := mem_inter.mp hx
    by_contra hn
    exact disjoint_left.mp d xc (mem_sdiff.mpr ⟨xp,hn⟩)
  have ub := card_le_card sub
  have ht : (A ∩ B ∩ C).card ≤ 7 := by omega
  have aa := small_triple hU hL hA aF bF cF (by rwa [← inter_assoc])
  have hb : (B ∩ (A ∩ C)).card ≤ 7 := by rw [← inter_assoc, inter_comm B A]; exact ht
  have bb := small_triple hU hL hA bF aF cF hb
  rw [← inter_assoc] at aa
  rw [inter_comm B A, ← inter_assoc, inter_comm B A] at bb
  have ac := pair_ge hU hL hA aF cF
  have bc := pair_ge hU hL hA bF cF
  exact ⟨C,cF,eq_of_subset_of_card_le sub (by omega),by omega,by omega⟩

/-- The union of all minimum traces of an edge in a finite family. -/
def anchorCore (S : Finset (Finset α)) (A : Finset α) : Finset α :=
  (S.filter (fun B ↦ (A ∩ B).card = 8)).biUnion (fun B ↦ A ∩ B)

theorem core_sub {S : Finset (Finset α)} {A : Finset α} : anchorCore S A ⊆ A := by
  intro x hx
  obtain ⟨B,_,h⟩ := mem_biUnion.mp hx
  exact (mem_inter.mp h).1

theorem thin_inter_subset_core {S : Finset (Finset α)} (u : Uniform (↑S : Set (Finset α)))
    (l : Local (↑S : Set (Finset α))) (a : Avoids (↑S : Set (Finset α)))
    {A D : Finset α} (aS : A ∈ S) (dS : D ∈ S) (thin : (A ∩ D).card ≤ 14) :
    A ∩ D ⊆ anchorCore S A := by
  intro x hx
  have lo := pair_ge u l a aS dS
  have hd := card_erase_of_mem hx
  obtain ⟨J,hJ,cJ⟩ := exists_subset_card_eq (s := (A ∩ D).erase x)
    (n := (A ∩ D).card - 8) (by omega)
  have no : x ∉ J := fun h ↦ notMem_erase x _ (hJ h)
  have sub : insert x J ⊆ A ∩ D :=
    insert_subset hx (hJ.trans (erase_subset _ _))
  have cs := card_insert_of_notMem no
  obtain ⟨C,cS,tc,ac,_⟩ := thin_trace u l a aS dS thin sub (by omega)
  apply mem_biUnion.mpr
  refine ⟨C,mem_filter.mpr ⟨cS,ac⟩,?_⟩
  have h' : x ∈ A ∩ D ∩ C := by rw [tc]; simp
  exact mem_inter.mpr ⟨(mem_inter.mp hx).1,(mem_inter.mp h').2⟩

theorem core_in_thick {S : Finset (Finset α)} (u : Uniform (↑S : Set (Finset α)))
    (l : Local (↑S : Set (Finset α))) (a : Avoids (↑S : Set (Finset α)))
    {A D : Finset α} (aS : A ∈ S) (dS : D ∈ S) (thick : 15 ≤ (A ∩ D).card) :
    anchorCore S A ⊆ D := by
  intro x hx
  obtain ⟨B,hB,hxB⟩ := mem_biUnion.mp hx
  obtain ⟨bS,ab⟩ := mem_filter.mp hB
  by_contra ne
  have lt : (A ∩ B ∩ D).card < (A ∩ B).card :=
    card_lt_card ⟨inter_subset_left,fun z ↦ ne ((mem_inter.mp (z hxB)).2)⟩
  have st := small_triple u l a aS bS dS (by rw [← inter_assoc]; omega)
  rw [← inter_assoc,ab] at st
  omega

/-- A finite family critically failing to admit a seven-point transversal. -/
def Critical (S : Finset (Finset α)) : Prop :=
  ∀ D ∈ S, ∃ T : Finset α, T.card ≤ 7 ∧ Hits T (↑(S.erase D) : Set (Finset α))

theorem finite_critical {F : Set (Finset α)} (a : Avoids F) :
    ∃ S : Finset (Finset α), (∀ E ∈ S, E ∈ F) ∧
      Avoids (↑S : Set (Finset α)) ∧ Critical S := by
  classical
  let P := fun k : ℕ ↦ ∃ S : Finset (Finset α), S.card = k ∧
    (∀ E ∈ S, E ∈ F) ∧ Avoids (↑S : Set (Finset α))
  have ex : ∃ k, P k := by
    obtain ⟨S,hs,ha⟩ := finite_avoidance_witness 7 F a
    exact ⟨S.card,S,rfl,hs,ha⟩
  obtain ⟨S,hS,sF,ha⟩ := Nat.find_spec ex
  refine ⟨S,sF,ha,?_⟩
  intro D hD
  rcases avoids_or_cover (↑(S.erase D) : Set (Finset α)) with e | cov
  · have low := Nat.find_min' ex (show P (S.erase D).card from
      ⟨S.erase D,rfl,fun E hE ↦ sF E (mem_of_mem_erase hE),e⟩)
    have lt := card_erase_lt_of_mem hD
    omega
  · exact cov

theorem critical_anchor_cap {S : Finset (Finset α)} (u : Uniform (↑S : Set (Finset α)))
    (l : Local (↑S : Set (Finset α))) (a : Avoids (↑S : Set (Finset α))) (crit : Critical S)
    {A B D : Finset α} (aS : A ∈ S) (bS : B ∈ S) (dS : D ∈ S)
    (ab : (A ∩ B).card = 8) (ne : A ≠ D) : (A ∩ D).card ≤ 14 := by
  classical
  by_contra! over
  have wD := core_in_thick u l a aS dS over
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (A ∩ B).card from by omega)
  have xw : x ∈ anchorCore S A := mem_biUnion.mpr ⟨B,mem_filter.mpr ⟨bS,ab⟩,hx⟩
  obtain ⟨T,cT,hit⟩ := crit D dS
  have hd : Disjoint D T := by
    by_contra hn
    obtain ⟨E,eS,ed⟩ := a T cT
    have nED : E ≠ D := by intro hh; subst E; exact hn ed
    obtain ⟨z,hz⟩ := hit E (mem_erase.mpr ⟨nED,eS⟩)
    exact disjoint_left.mp ed (mem_inter.mp hz).2 (mem_inter.mp hz).1
  obtain ⟨y,hy⟩ := hit A (mem_erase.mpr ⟨ne,aS⟩)
  obtain ⟨yT,yA⟩ := mem_inter.mp hy
  have yw : y ∉ anchorCore S A := fun h ↦ disjoint_left.mp hd (wD h) yT
  let T' := insert x (T.erase y)
  have cT' : T'.card ≤ 7 := by
    have h1 := card_insert_le x (T.erase y)
    have h2 := card_erase_of_mem yT
    change (insert x (T.erase y)).card ≤ 7
    omega
  have hit' : Hits T' (↑S : Set (Finset α)) := by
    intro E eS
    by_cases hyE : y ∈ E
    · have he : 15 ≤ (A ∩ E).card := by
        by_contra! low
        exact yw (thin_inter_subset_core u l a aS eS (by omega) (mem_inter.mpr ⟨yA,hyE⟩))
      exact ⟨x,mem_inter.mpr ⟨mem_insert_self _ _,core_in_thick u l a aS eS he xw⟩⟩
    · by_cases eD : E = D
      · subst E
        exact ⟨x,mem_inter.mpr ⟨mem_insert_self _ _,wD xw⟩⟩
      · obtain ⟨z,hz⟩ := hit E (mem_erase.mpr ⟨eD,eS⟩)
        obtain ⟨hzT,hzE⟩ := mem_inter.mp hz
        have ney : z ≠ y := by rintro rfl; exact hyE hzE
        exact ⟨z,mem_inter.mpr ⟨mem_insert_of_mem (mem_erase.mpr ⟨ney,hzT⟩),hzE⟩⟩
  obtain ⟨E,eS,ed⟩ := a T' cT'
  obtain ⟨z,hz⟩ := hit' E eS
  exact disjoint_left.mp ed (mem_inter.mp hz).2 (mem_inter.mp hz).1

theorem critical_pair_cap {S : Finset (Finset α)} (u : Uniform (↑S : Set (Finset α)))
    (l : Local (↑S : Set (Finset α))) (a : Avoids (↑S : Set (Finset α))) (crit : Critical S)
    {C D : Finset α} (cS : C ∈ S) (dS : D ∈ S) (ne : C ≠ D) :
    (C ∩ D).card ≤ 14 := by
  obtain ⟨A,aS,B,bS,ab⟩ := minimum_pair u l a
  by_cases h : A = C
  · subst A
    exact critical_anchor_cap u l a crit aS bS dS ab ne
  · have thin := critical_anchor_cap u l a crit aS bS cS ab h
    have lo := pair_ge u l a aS cS
    obtain ⟨J,hJ,hc⟩ := exists_subset_card_eq (s := A ∩ C) (n := (A ∩ C).card - 7) (by omega)
    obtain ⟨E,eS,_,_,ce⟩ := thin_trace u l a aS cS thin hJ (by omega)
    exact critical_anchor_cap u l a crit cS eS dS ce ne

end Rank36

#print axioms Rank36.thin_trace
#print axioms Rank36.critical_pair_cap

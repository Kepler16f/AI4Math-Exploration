import Geometry
import Minimum

/-!
# Isolating the remaining computer-assisted input

The three fields below are the external claims still needed. The first two
are stated at the level of the public quartet and pivot calculations. The
last is a *weakened* consequence of the public Fano-component argument:
only a global all-balanced system needs to be excluded. We do not assume
an oriented mixed quartet in this interface.
-/
namespace Rank31
open Finset

variable {α : Type*} [DecidableEq α] {F : Set (Finset α)}

/-- Two companion rows at distinct singleton pivots of a minimum pair. -/
structure Quartet (F : Set (Finset α)) (A B C D : Finset α) : Prop where
  a : A ∈ F
  b : B ∈ F
  c : C ∈ F
  d : D ∈ F
  minimum : (A ∩ B).card = 7
  first : (A ∩ B ∩ C).card = 1
  second : (A ∩ B ∩ D).card = 1
  separate : Disjoint (A ∩ B ∩ C) (A ∩ B ∩ D)

theorem Quartet.swap {A B C D : Finset α} (q : Quartet F A B C D) :
    Quartet F B A C D :=
  ⟨q.b,q.a,q.c,q.d,by rw [inter_comm]; exact q.minimum,
   by rw [inter_comm B A]; exact q.first, by rw [inter_comm B A]; exact q.second,
   by rw [inter_comm B A]; exact q.separate⟩

/-- Stone's mask bits in order A, B, C, D; X is an additional edge. -/
def cell5 (A B C D : Finset α) := (A ∩ C) \ (B ∪ D)
def cell7 (A B C D : Finset α) := (A ∩ B ∩ C) \ D
def cell13 (A B C D : Finset α) := (A ∩ C ∩ D) \ B
def cell11 (A B C D : Finset α) := (A ∩ B ∩ D) \ C

/-- Explicit remaining interface; no foreign verifier is executed in Lean. -/
structure StoneAfterMinimum (F : Set (Finset α)) : Prop where
  types : ∀ {A B C D : Finset α}, Quartet F A B C D →
    ((A ∩ C ∩ D).card = 3 ∧ (B ∩ C ∩ D).card = 4) ∨
    ((A ∩ C ∩ D).card = 4 ∧ (B ∩ C ∩ D).card = 3) ∨
    ((A ∩ C ∩ D).card = 4 ∧ (B ∩ C ∩ D).card = 4)
  pivot_cells : ∀ {A B C D X : Finset α}, Quartet F A B C D → X ∈ F →
    (cell5 A B C D ∩ X).card = 1 →
    (cell7 A B C D ∩ X).card = 0 →
    (cell13 A B C D ∩ X).card = 0 →
    (cell11 A B C D ∩ X).card = 1
  forbid_balanced : (∃ A ∈ F, ∃ B ∈ F, (A ∩ B).card = 7) →
    (∀ {A B C D : Finset α}, Quartet F A B C D →
      (A ∩ C ∩ D).card = 4 ∧ (B ∩ C ∩ D).card = 4) → False

/-- The cell counts imply the needed containment even if labels are not
assumed distinct beforehand. -/
theorem pivot_of_cells (S : StoneAfterMinimum F) {A B C D X : Finset α}
    (q : Quartet F A B C D) (hX : X ∈ F) {x : α}
    (hx : x ∈ A ∩ C) (hb : x ∉ B) (hd : x ∉ D) (he : A ∩ C ∩ X = {x}) :
    A ∩ B ∩ D ⊆ X := by
  have unique {y} (ha : y ∈ A) (hc : y ∈ C) (hy : y ∈ X) : y = x := by
    apply mem_singleton.mp
    rw [← he]
    exact mem_inter.mpr ⟨mem_inter.mpr ⟨ha,hc⟩,hy⟩
  have h5 : cell5 A B C D ∩ X = {x} := by
    ext y
    constructor
    · intro hy
      obtain ⟨hy5,hyX⟩ := mem_inter.mp hy
      obtain ⟨ha,hc⟩ := mem_inter.mp (mem_sdiff.mp hy5).1
      exact mem_singleton.mpr (unique ha hc hyX)
    · intro hy
      obtain rfl := mem_singleton.mp hy
      exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨hx,by simp [hb,hd]⟩,
        (mem_inter.mp (show _ ∈ A ∩ C ∩ X by rw [he]; simp)).2⟩
  have h7 : (cell7 A B C D ∩ X).card = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro y hy
    obtain ⟨hy7,hyX⟩ := mem_inter.mp hy
    obtain ⟨hab,hc⟩ := mem_inter.mp (mem_sdiff.mp hy7).1
    obtain ⟨ha,hby⟩ := mem_inter.mp hab
    exact hb ((unique ha hc hyX) ▸ hby)
  have h13 : (cell13 A B C D ∩ X).card = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro y hy
    obtain ⟨hy13,hyX⟩ := mem_inter.mp hy
    obtain ⟨hac,hdy⟩ := mem_inter.mp (mem_sdiff.mp hy13).1
    obtain ⟨ha,hc⟩ := mem_inter.mp hac
    exact hd ((unique ha hc hyX) ▸ hdy)
  have hit := S.pivot_cells q hX (by rw [h5,card_singleton]) h7 h13
  have sub : cell11 A B C D ∩ X ⊆ A ∩ B ∩ D :=
    fun _ hy => (mem_sdiff.mp (mem_inter.mp hy).1).1
  have eq := eq_of_subset_of_card_le sub (by rw [q.second,hit])
  rw [← eq]
  exact inter_subset_right

/-- Once the minimum pair exists, excluding the uniform case and swapping
the anchors if necessary gives the desired orientation. -/
theorem stone_from_after_minimum (hU : Uniform F) (hL : Local F) (hA : Avoids F)
    (S : StoneAfterMinimum F) : Stone F := by
  constructor
  · by_contra h
    apply S.forbid_balanced (minimum_pair hU hL hA)
    intro A B C D q
    rcases S.types q with h34|h43|h44
    · exact False.elim (h ⟨A,q.a,B,q.b,C,q.c,D,q.d,q.minimum,q.first,q.second,q.separate,h34⟩)
    · have p := q.swap
      exact False.elim (h ⟨B,p.a,A,p.b,C,p.c,D,p.d,p.minimum,p.first,p.second,p.separate,
        h43.2,h43.1⟩)
    · exact h44
  · intro A B C D a b c d h t u r
    have ty := S.types ⟨a,b,c,d,h,t,u,r⟩
    omega
  · intro A B C D X a b c d e h t u r x hx hb hd he
    exact pivot_of_cells S ⟨a,b,c,d,h,t,u,r⟩ e hx hb hd he

end Rank31

#print axioms Rank31.pivot_of_cells
#print axioms Rank31.stone_from_after_minimum

import Rank36Types
import Rank36Swap

/-!
# Reduction to four orbit exclusions

The (4,5) branch is dispensed with by the one-point exchange, not by
a finite search. All statements below use explicit arguments for the
remaining exclusions, not oracle constants.
-/

namespace Rank36
open Finset

variable {α : Type*} [DecidableEq α] {F : Set (Finset α)}

def HighExclusions (F : Set (Finset α)) : Prop :=
  ∀ {A B C D : Finset α}, Quartet F A B C D →
    let p := (A ∩ C ∩ D).card
    let q := (B ∩ C ∩ D).card
    ¬ ((p = 6 ∧ q = 7) ∨ (p = 6 ∧ q = 6) ∨ (p = 5 ∧ q = 6))

def Last55 (F : Set (Finset α)) : Prop :=
  ∀ {A B C D : Finset α}, Quartet F A B C D →
    ¬ ((A ∩ C ∩ D).card = 5 ∧ (B ∩ C ∩ D).card = 5)

private theorem wing_seven (u : Uniform F) (l : Local F) (av : Avoids F)
    {A B C D : Finset α} (q : Quartet F A B C D) : (A ∩ C ∩ D).card ≤ 7 := by
  have ac := (companion_size u l av q.a q.b q.c q.first).1
  have sub : A ∩ C ∩ D ⊆ (A ∩ C) \ B := by
    intro x hx
    obtain ⟨hac,hd⟩ := mem_inter.mp hx
    obtain ⟨ha,hc⟩ := mem_inter.mp hac
    refine mem_sdiff.mpr ⟨hac,?_⟩
    intro hb
    exact disjoint_left.mp q.separate (mem_inter.mpr ⟨mem_inter.mpr ⟨ha,hb⟩,hc⟩)
      (mem_inter.mpr ⟨mem_inter.mpr ⟨ha,hb⟩,hd⟩)
  have h := card_le_card sub
  have h2 := card_sdiff_add_card_inter (A ∩ C) B
  rw [inter_right_comm A C B, q.first,ac] at h2
  omega

theorem cap_of_high (u : Uniform F) (l : Local F) (av : Avoids F)
    (high : HighExclusions F) (closure : Closure77 F) : ProjectionCap F := by
  intro A B C D a b c d m h1 h2 sep
  have q : Quartet F A B C D := ⟨a,b,c,d,m,h1,h2,sep⟩
  obtain ⟨ac,bc⟩ := companion_size u l av a b c h1
  obtain ⟨ad,bd⟩ := companion_size u l av a b d h2
  have eq := pair_partition u l av a b c d m h1 h2 sep
  have sa := spread_seven u l av a c d ac
  have sb := spread_seven u l av b c d bc
  have hiA := wing_seven u l av q
  have hiB := wing_seven u l av q.swap
  have ban := high q
  have rev := high q.swap
  have no77 := closure q
  dsimp only at ban rev
  omega

theorem balanced_pair (u : Uniform F) (l : Local F) (av : Avoids F)
    (cap : ProjectionCap F) {A B C D : Finset α} (q : Quartet F A B C D) :
    ((A ∩ C ∩ D).card = 4 ∧ (B ∩ C ∩ D).card = 4) ∨
    ((A ∩ C ∩ D).card = 5 ∧ (B ∩ C ∩ D).card = 5) := by
  obtain ⟨ac,bc⟩ := companion_size u l av q.a q.b q.c q.first
  obtain ⟨ad,bd⟩ := companion_size u l av q.a q.b q.d q.second
  have eq := pair_partition u l av q.a q.b q.c q.d q.minimum q.first q.second q.separate
  have sa := spread_eight u l av cap q.a q.c q.d ac
  have sb := spread_eight u l av cap q.b q.c q.d bc
  have low := pair_ge u l av q.c q.d
  have high := cap q.a q.b q.c q.d q.minimum q.first q.second q.separate
  omega

theorem balanced_reduced (u : Uniform F) (l : Local F) (av : Avoids F)
    (high : HighExclusions F) (closure : Closure77 F) (last : Last55 F)
    {A B C D : Finset α} (q : Quartet F A B C D) :
    (A ∩ C ∩ D).card = 4 ∧ (B ∩ C ∩ D).card = 4 :=
  (balanced_pair u l av (cap_of_high u l av high closure) q).resolve_right (last q)

end Rank36

#print axioms Rank36.balanced_reduced


import Rank36Project

namespace Rank36
open Finset
variable {α : Type*} [DecidableEq α]

/-- Four edges, with two companions through distinct pivots. -/
structure Quartet (F : Set (Finset α)) (A B C D : Finset α) : Prop where
  a : A ∈ F
  b : B ∈ F
  c : C ∈ F
  d : D ∈ F
  minimum : (A ∩ B).card = 8
  first : (A ∩ B ∩ C).card = 1
  second : (A ∩ B ∩ D).card = 1
  separate : Disjoint (A ∩ B ∩ C) (A ∩ B ∩ D)

theorem Quartet.swap {F : Set (Finset α)} {A B C D : Finset α}
    (q : Quartet F A B C D) : Quartet F B A C D :=
  ⟨q.b,q.a,q.c,q.d,by rw [inter_comm]; exact q.minimum,
   by rw [inter_comm B A]; exact q.first, by rw [inter_comm B A]; exact q.second,
   by rw [inter_comm B A]; exact q.separate⟩

/-- The five exclusions supplied by the finite checker files. -/
def SearchedTypes (F : Set (Finset α)) : Prop :=
  ∀ {A B C D : Finset α}, Quartet F A B C D →
    let p := (A ∩ C ∩ D).card
    let q := (B ∩ C ∩ D).card
    ¬ ((p = 6 ∧ q = 7) ∨ (p = 6 ∧ q = 6) ∨ (p = 5 ∧ q = 6) ∨
      (p = 4 ∧ q = 5) ∨ (p = 5 ∧ q = 5))

/-- Separate handwritten rank-36 closure step, not a C++ exclusion. -/
def Closure77 (F : Set (Finset α)) : Prop :=
  ∀ {A B C D : Finset α}, Quartet F A B C D →
    ¬ ((A ∩ C ∩ D).card = 7 ∧ (B ∩ C ∩ D).card = 7)

def Spread (F : Set (Finset α)) : Prop :=
  ∀ {X Y R : Finset α}, X ∈ F → Y ∈ F → R ∈ F → (X ∩ Y).card = 8 →
    7 + 2 * (X ∩ Y ∩ R).card ≤ (X ∩ R).card + (Y ∩ R).card

/-- Pair overlaps reduce analytically to seven types up to a shore swap.
The supplied exclusions leave only (4,4). -/
theorem balanced_of_exclusions {F : Set (Finset α)} (u : Uniform F) (l : Local F)
    (av : Avoids F) (s : Spread F) (search : SearchedTypes F) (closure : Closure77 F)
    {A B C D : Finset α} (q : Quartet F A B C D) :
    (A ∩ C ∩ D).card = 4 ∧ (B ∩ C ∩ D).card = 4 := by
  obtain ⟨ac,bc⟩ := companion_size u l av q.a q.b q.c q.first
  obtain ⟨ad,bd⟩ := companion_size u l av q.a q.b q.d q.second
  have outside := no_exterior u l av q.a q.b q.c q.d q.minimum q.first q.second q.separate
  have dis : (A ∩ C ∩ D) ∩ (B ∩ C ∩ D) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    simp only [mem_inter] at hx
    exact disjoint_left.mp q.separate
      (mem_inter.mpr ⟨mem_inter.mpr ⟨hx.1.1.1,hx.2.1.1⟩,hx.1.1.2⟩)
      (mem_inter.mpr ⟨mem_inter.mpr ⟨hx.1.1.1,hx.2.1.1⟩,hx.1.2⟩)
  have eq : (A ∩ C ∩ D) ∪ (B ∩ C ∩ D) = C ∩ D := by
    ext x
    simp only [mem_union,mem_inter]
    constructor
    · rintro (⟨⟨_,hC⟩,hD⟩|⟨⟨_,hC⟩,hD⟩) <;> exact ⟨hC,hD⟩
    · rintro ⟨hC,hD⟩
      rcases mem_union.mp (outside (mem_inter.mpr ⟨hC,hD⟩)) with hA|hB
      · exact Or.inl ⟨⟨hA,hC⟩,hD⟩
      · exact Or.inr ⟨⟨hB,hC⟩,hD⟩
  have both := card_union_add_card_inter (A ∩ C ∩ D) (B ∩ C ∩ D)
  rw [eq,dis,card_empty] at both
  have lC := pair_ge u l av q.c q.d
  have hiA : (A ∩ C ∩ D).card ≤ 7 := by
    have sub : A ∩ C ∩ D ⊆ (A ∩ C) \ B := by
      intro x hx
      obtain ⟨hac,hd⟩ := mem_inter.mp hx
      obtain ⟨ha,hc⟩ := mem_inter.mp hac
      refine mem_sdiff.mpr ⟨hac,?_⟩
      intro hb
      exact disjoint_left.mp q.separate (mem_inter.mpr ⟨mem_inter.mpr ⟨ha,hb⟩,hc⟩) (mem_inter.mpr ⟨mem_inter.mpr ⟨ha,hb⟩,hd⟩)
    have h := card_le_card sub
    have h2 := card_sdiff_add_card_inter (A ∩ C) B
    rw [inter_right_comm A C B, q.first,ac] at h2
    omega
  have hiB : (B ∩ C ∩ D).card ≤ 7 := by
    have sub : B ∩ C ∩ D ⊆ (B ∩ C) \ A := by
      intro x hx
      obtain ⟨hbc,hd⟩ := mem_inter.mp hx
      obtain ⟨hb,hc⟩ := mem_inter.mp hbc
      refine mem_sdiff.mpr ⟨hbc,?_⟩
      intro ha
      exact disjoint_left.mp q.separate
        (mem_inter.mpr ⟨mem_inter.mpr ⟨ha,hb⟩,hc⟩)
        (mem_inter.mpr ⟨mem_inter.mpr ⟨ha,hb⟩,hd⟩)
    have h := card_le_card sub
    have h2 := card_sdiff_add_card_inter (B ∩ C) A
    rw [inter_right_comm B C A, inter_comm B A, q.first,bc] at h2
    omega
  have sa := s q.a q.c q.d ac
  have sb := s q.b q.c q.d bc
  have ban := search q
  have banS := search q.swap
  have no77 := closure q
  dsimp only at ban banS
  omega

end Rank36

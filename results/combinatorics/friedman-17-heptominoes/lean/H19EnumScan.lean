import H19Enum
import H19Scan

/-! The production scanner deduplicates across all paths at each stage. This
does not affect the exhaustive root-fixed donor-list reduction. -/

namespace F17.H19EnumScan

open Friedman17.Witness H19Enum H19Scan

theorem mem_frames19 {D G : Shape} :
    G ∈ frames19 D ↔ G ∈ framesFor attachRaw D := by
  simp only [framesFor, words19, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.mem_append, runWord, List.foldl_cons, List.foldl_nil, advance, piece,
    if_pos rfl, Bool.false_eq_true, if_false]
  simp only [frames19, mem_dedupShapes, List.mem_append, mem_grow, List.mem_flatMap, unitShape,
    List.mem_cons, List.not_mem_nil, or_false, exists_eq_left]
  constructor
  · rintro (h | ⟨p, h | h, hp⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨p, h, hp⟩)
    · exact Or.inr (Or.inr ⟨p, h, hp⟩)
  · rintro (h | ⟨p, h, hp⟩ | ⟨p, h, hp⟩)
    · exact Or.inl h
    · exact Or.inr ⟨p, Or.inl h, hp⟩
    · exact Or.inr ⟨p, Or.inr h, hp⟩

/-- Production scanner completeness, as applied to a frame containing three
disjoint copies of any specified hexomino. -/
theorem scanned_candidate_of_three_donors
    {D F : Shape} (hD : D.card = 6) (hF : Connected F) (harea : F.card = 19)
    (hpack : AtLeast F D 3) :
    ∃ G ∈ frames19 D, Congruent F G := by
  obtain ⟨G,hG,h⟩ := candidate_of_three_donors (@attachRaw_complete) hD hF harea hpack
  exact ⟨G, mem_frames19.mpr hG, h⟩

#print axioms scanned_candidate_of_three_donors

end F17.H19EnumScan

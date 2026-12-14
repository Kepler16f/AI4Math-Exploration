import Erdos616Projective.Upper

/-!
Inclusion-exclusion for four binary flats. Count the whole vector-space union,
then remove zero once. All meet lengths refer to flats including zero.
-/

namespace Erdos616Projective.Upper

variable {V I : Type} [DecidableEq V]

private def fresh (L U : List V) := L.filter (fun x => decide (x ∉ U))

private theorem mem_fresh {x : V} {L U : List V} :
    x ∈ fresh L U ↔ x ∈ L ∧ x ∉ U := by simp [fresh]

private theorem two_count (A B : List V) :
    (fresh B A).length + (meet B A).length = B.length := by
  induction B with
  | nil => simp [fresh, meet]
  | cons x B ih =>
    by_cases xa : x ∈ A <;> simp [fresh, meet, xa] at * <;> omega

private theorem three_count (A B C : List V) :
    (fresh C (A ++ B)).length + (meet C A).length + (meet C B).length =
    C.length + (meet C (meet A B)).length := by
  induction C with
  | nil => simp [fresh, meet]
  | cons x C ih =>
    by_cases xa : x ∈ A <;> by_cases xb : x ∈ B <;>
      simp [fresh, meet, xa, xb] at * <;> omega

private theorem four_count (A B C D : List V) :
    (fresh D (A ++ B ++ C)).length + (meet D A).length + (meet D B).length +
      (meet D C).length + (meet D (meet A (meet B C))).length =
    D.length + (meet D (meet A B)).length + (meet D (meet A C)).length +
      (meet D (meet B C)).length := by
  induction D with
  | nil => simp [fresh, meet]
  | cons x D ih =>
    by_cases xa : x ∈ A <;> by_cases xb : x ∈ B <;> by_cases xc : x ∈ C <;>
      simp [fresh, meet, xa, xb, xc] at * <;> omega

private theorem union_mem {x : V} {A B C D : List V}
    (h : x ∈ A ∨ x ∈ B ∨ x ∈ C ∨ x ∈ D) :
    x ∈ A ++ fresh B A ++ fresh C (A ++ B) ++ fresh D (A ++ B ++ C) := by
  simp only [List.mem_append, mem_fresh]
  grind

theorem common4 (B : Binary V) {F : I → List V} (hf : ∀ i, Flat B (F i))
    (sz : ∀ i, (F i).length = 32) (ad : Admissible B F 31)
    (pair : ∀ i j, 8 ≤ (meet (F i) (F j)).length)
    (a b c d : I) (abc : (meet (F c) (meet (F a) (F b))).length ≤ 2)
    (tri : (meet (F d) (meet (F a) (F b))).length +
      (meet (F d) (meet (F a) (F c))).length + (meet (F d) (meet (F b) (F c))).length ≤ 10) :
    ∃ x, x ∈ pts B (F a) ∧ x ∈ pts B (F b) ∧ x ∈ pts B (F c) ∧ x ∈ pts B (F d) := by
  let U := F a ++ fresh (F b) (F a) ++ fresh (F c) (F a ++ F b) ++ fresh (F d) (F a ++ F b ++ F c)
  have hz : B.zero ∈ U := union_mem (Or.inl (hf a).zero)
  have hc : (U.erase B.zero).length ≤ 3 * 31 - 3 := by
    have h2 := two_count (F a) (F b)
    have h3 := three_count (F a) (F b) (F c)
    have h4 := four_count (F a) (F b) (F c) (F d)
    have hm : B.zero ∈ meet (F d) (meet (F a) (meet (F b) (F c))) :=
      mem_meet.mpr ⟨(hf d).zero, mem_meet.mpr ⟨(hf a).zero,
        mem_meet.mpr ⟨(hf b).zero, (hf c).zero⟩⟩⟩
    have hp := List.length_pos_of_mem hm
    have hb := pair b a
    have hca := pair c a
    have hcb := pair c b
    have hda := pair d a
    have hdb := pair d b
    have hdc := pair d c
    rw [List.length_erase_of_mem hz]
    simp only [U, List.length_append, sz] at h2 h3 h4 ⊢
    omega
  have hs : ∀ i, i = a ∨ i = b ∨ i = c ∨ i = d → pts B (F i) ⊆ U.erase B.zero := by
    intro i hi x hx
    obtain ⟨hm,hn⟩ := (mem_pts B (hf i)).mp hx
    apply (List.mem_erase_of_ne hn).mpr
    apply union_mem
    rcases hi with rfl|rfl|rfl|rfl
    · exact .inl hm
    · exact .inr (.inl hm)
    · exact .inr (.inr (.inl hm))
    · exact .inr (.inr (.inr hm))
  obtain ⟨x,hx⟩ := ad _ _ ⟨a, .inl rfl⟩ hc hs
  exact ⟨x, hx a (.inl rfl), hx b (.inr (.inl rfl)), hx c (.inr (.inr (.inl rfl))),
    hx d (.inr (.inr (.inr rfl)))⟩

#print axioms common4

end Erdos616Projective.Upper

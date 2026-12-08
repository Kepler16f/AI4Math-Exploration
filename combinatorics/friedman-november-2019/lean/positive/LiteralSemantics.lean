import LiteralWitness

namespace MathMagicLiteral

private theorem mem_eraseLoop (x : Nat) (A B : List Nat) :
    x ∈ List.eraseDups.loop A B ↔ x ∈ A ∨ x ∈ B := by
  induction A generalizing B with
  | nil => simp [List.eraseDups.loop]
  | cons a A ih =>
    cases e : B.elem a with
    | false =>
      simp only [List.eraseDups.loop, e, ih, List.mem_cons]
      constructor
      · intro h
        rcases h with h|h|h
        · exact Or.inl (Or.inr h)
        · exact Or.inl (Or.inl h)
        · exact Or.inr h
      · intro h
        rcases h with (h|h)|h
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
    | true =>
      have ha : a ∈ B := by simpa only [List.elem_eq_contains, List.contains_iff_mem] using e
      simp only [List.eraseDups.loop, e, ih, List.mem_cons]
      constructor
      · intro h
        rcases h with h|h
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
      · intro h
        rcases h with (rfl|h)|h
        · exact Or.inr ha
        · exact Or.inl h
        · exact Or.inr h

theorem mem_uniqueIDs (x : Nat) (L : List Nat) : x ∈ L.eraseDups ↔ x ∈ L := by
  simp [List.eraseDups, mem_eraseLoop]

private theorem nodup_eraseLoop (A B : List Nat) (h : B.Nodup) :
    (List.eraseDups.loop A B).Nodup := by
  induction A generalizing B with
  | nil =>
    simpa [List.eraseDups.loop, List.Nodup, List.pairwise_reverse, ne_comm] using h
  | cons a A ih =>
    cases e : B.elem a with
    | false =>
      simp only [List.eraseDups.loop, e]
      apply ih
      refine List.nodup_cons.mpr ⟨?_, h⟩
      intro ha
      have q : B.elem a = true := by simpa only [List.elem_eq_contains, List.contains_iff_mem] using ha
      rw [e] at q
      contradiction
    | true =>
      simpa only [List.eraseDups.loop, e] using ih B h

theorem uniqueIDs_nodup (L : List Nat) : L.eraseDups.Nodup :=
  nodup_eraseLoop L [] List.nodup_nil

def UnitAdj (p q : Pt) : Prop :=
  (p.1+1=q.1 ∧ p.2=q.2) ∨ (q.1+1=p.1 ∧ p.2=q.2) ∨
  (p.1=q.1 ∧ p.2+1=q.2) ∨ (p.1=q.1 ∧ q.2+1=p.2)

private theorem in_optional_single (P : Prop) [Decidable P] (x y : Pt) :
    x ∈ (if P then [y] else []) ↔ P ∧ x = y := by
  by_cases h : P <;> simp [h]

theorem sideCells_spec (w h : Nat) (p q : Pt) (hx : p.1 < w) (hy : p.2 < h) :
    q ∈ sideCells w h p ↔ q.1 < w ∧ q.2 < h ∧ UnitAdj p q := by
  rcases p with ⟨x,y⟩
  rcases q with ⟨u,v⟩
  change x < w at hx
  change y < h at hy
  simp only [sideCells, List.mem_append, in_optional_single, Prod.mk.injEq,
    UnitAdj, or_assoc]
  constructor
  · intro e
    rcases e with e|e|e|e <;> rcases e with ⟨a,b,c⟩
    · exact ⟨by omega, by omega, Or.inr (Or.inl ⟨by omega, by omega⟩)⟩
    · exact ⟨by omega, by omega, Or.inl ⟨by omega, by omega⟩⟩
    · exact ⟨by omega, by omega, Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))⟩
    · exact ⟨by omega, by omega, Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))⟩
  · rintro ⟨hw,hh,e⟩
    rcases e with e|e|e|e <;> rcases e with ⟨a,b⟩
    · exact Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)
    · exact Or.inl ⟨by omega, by omega, by omega⟩
    · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))

/-- The computed neighbor IDs are precisely the other tiles sharing a unit side
    with the specified tile, with no diagonal-only contact counted. -/
theorem neighborIDs_exact (L : Literal) (S : List Nat) (m : Nat)
    (H : Realizes L S m) (i j : Nat) (hi : i < L.board.length) (hj : j < L.board.length) :
    j ∈ L.neighborIDs L.board[i]! i ↔
      j ≠ i ∧ ∃ p ∈ L.board[i]!, ∃ q ∈ L.board[j]!, UnitAdj p q := by
  simp only [Literal.neighborIDs, mem_uniqueIDs, List.mem_filter, bne_iff_ne]
  constructor
  · intro hh
    obtain ⟨q, hq, heq⟩ := List.mem_map.mp hh.1
    obtain ⟨p, hp, hn⟩ := List.mem_flatMap.mp hq
    have hpw := on_board L S m H i hi p hp
    have hv := (sideCells_spec L.w L.h p q hpw.1 hpw.2.1).mp hn
    obtain ⟨r, hr, qm, _⟩ := exact_cover L S m H q.1 q.2 hv.1 hv.2.1
    have rOwn := (on_board L S m H r hr q qm).2.2
    have e : r = j := rOwn.symm.trans heq
    have qmem : q ∈ L.board[j]! := by simpa only [e] using qm
    exact ⟨hh.2, p, hp, q, qmem, hv.2.2⟩
  · rintro ⟨ne, p, hp, q, hq, adj⟩
    have pValid := on_board L S m H i hi p hp
    have qValid := on_board L S m H j hj q hq
    have hq' : q ∈ sideCells L.w L.h p :=
      (sideCells_spec L.w L.h p q pValid.1 pValid.2.1).mpr ⟨qValid.1, qValid.2.1, adj⟩
    have h' := List.mem_flatMap.mpr ⟨p,hp,hq'⟩
    exact ⟨List.mem_map.mpr ⟨q,h',qValid.2.2⟩,ne⟩

/-- In particular the list length counts distinct neighboring tiles. -/
theorem neighborIDs_nodup (L : Literal) (T : Tile) (i : Nat) :
    (L.neighborIDs T i).Nodup := uniqueIDs_nodup _

#print axioms neighborIDs_exact
#print axioms neighborIDs_nodup
end MathMagicLiteral


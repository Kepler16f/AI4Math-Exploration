import BoundaryCounting


namespace FriedmanBalance

open Finset

structure Box where
  x0 : ℕ
  x1 : ℕ
  y0 : ℕ
  y1 : ℕ
  hx : x0 ≤ x1
  hy : y0 ≤ y1

def Box.hasCell (B : Box) {w h : ℕ} (p : Cell w h) : Prop :=
  B.x0 ≤ p.1.val ∧ p.1.val ≤ B.x1 ∧
  B.y0 ≤ p.2.val ∧ p.2.val ≤ B.y1

private def mkCell {w h : ℕ} (x y : ℕ) (hx : x ≤ w) (hy : y ≤ h) : Cell w h :=
  (⟨x, Nat.lt_succ_of_le hx⟩, ⟨y, Nat.lt_succ_of_le hy⟩)

/-- An interior rectangle has at least four distinct neighbours even when
    the rectangles are not congruent. Each of the four witness contacts
    can be chosen so that any ordinary rectangle containing any two of
    their exterior cells would also contain the central rectangle's
    lower-left cell, hence cannot be a different tile. -/
theorem rectangular_interior_degree {w h n A : ℕ} (T : Partition w h n A)
    (box : Fin n → Box)
    (exactBox : ∀ i p, T.owner p = i ↔ (box i).hasCell p)
    (i : Fin n)
    (iWest : 0 < (box i).x0) (iEast : (box i).x1 < w)
    (iSouth : 0 < (box i).y0) (iNorth : (box i).y1 < h) :
    4 ≤ degree T i := by
  classical
  let B := box i
  change 0 < B.x0 at iWest
  change B.x1 < w at iEast
  change 0 < B.y0 at iSouth
  change B.y1 < h at iNorth
  have hx := B.hx
  have hy := B.hy
  let anchor : Cell w h := mkCell B.x0 B.y0 (by omega) (by omega)
  let innerE : Cell w h := mkCell B.x1 B.y0 (by omega) (by omega)
  let innerN : Cell w h := mkCell B.x0 B.y1 (by omega) (by omega)
  let outerW : Cell w h := mkCell (B.x0 - 1) B.y0 (by omega) (by omega)
  let outerE : Cell w h := mkCell (B.x1 + 1) B.y0 (by omega) (by omega)
  let outerS : Cell w h := mkCell B.x0 (B.y0 - 1) (by omega) (by omega)
  let outerN : Cell w h := mkCell B.x0 (B.y1 + 1) (by omega) (by omega)
  have ownAnchor : T.owner anchor = i := by
    apply (exactBox i anchor).mpr
    change B.hasCell anchor
    simp [Box.hasCell, anchor, mkCell, hx, hy]
  let inner : Bool × Bool → Cell w h
    | (false, false) => anchor
    | (false, true) => innerE
    | (true, false) => anchor
    | (true, true) => innerN
  let outer : Bool × Bool → Cell w h
    | (false, false) => outerW
    | (false, true) => outerE
    | (true, false) => outerS
    | (true, true) => outerN
  let f : Bool × Bool → Fin n := fun j => T.owner (outer j)
  have outerNotI : ∀ j, f j ≠ i := by
    rintro ⟨a,b⟩ Hj
    have U : B.hasCell (outer (a,b)) := (exactBox i (outer (a,b))).mp Hj
    cases a <;> cases b <;> simp [outer, outerW, outerE, outerS, outerN,
      Box.hasCell, mkCell] at U <;> omega
  have innerOwn : ∀ j, T.owner (inner j) = i := by
    rintro ⟨a,b⟩
    apply (exactBox _ _).mpr
    change B.hasCell (inner (a,b))
    cases a <;> cases b <;> simp [inner, innerE, innerN, anchor, Box.hasCell, mkCell, hx, hy]
  have contact : ∀ j, sideAdj (inner j) (outer j) := by
    rintro ⟨a,b⟩
    cases a <;> cases b
    · refine Or.inr ⟨rfl, Or.inr ?_⟩
      change B.x0 - 1 + 1 = B.x0
      omega
    · exact Or.inr ⟨rfl, Or.inl rfl⟩
    · refine Or.inl ⟨rfl, Or.inr ?_⟩
      change B.y0 - 1 + 1 = B.y0
      omega
    · exact Or.inl ⟨rfl, Or.inl rfl⟩
  have f_mem : ∀ j ∈ (univ : Finset (Bool × Bool)), f j ∈ neighbors T i := by
    intro j _
    apply mem_filter.mpr
    exact ⟨mem_univ _, (outerNotI j).symm,
      inner j, outer j, innerOwn j, rfl, contact j⟩
  have f_inj : Set.InjOn f (univ : Finset (Bool × Bool)).toSet := by
    intro j _ k _ hjk
    by_cases he : j = k
    · exact he
    exfalso
    have hj : (box (f j)).hasCell (outer j) := (exactBox _ _).mp rfl
    have hk : (box (f j)).hasCell (outer k) := (exactBox _ _).mp hjk.symm
    generalize hQ : box (f j) = Q at hj hk ⊢
    have HA : Q.hasCell anchor := by
      rcases j with ⟨a,b⟩; rcases k with ⟨c,d⟩
      cases a <;> cases b <;> cases c <;> cases d <;>
        (try contradiction) <;>
        simp [outer, outerW, outerE, outerS, outerN, anchor, Box.hasCell, mkCell] at hj hk ⊢ <;>
        omega
    have owns := (exactBox (f j) anchor).mpr (hQ.symm ▸ HA)
    exact outerNotI j (owns.symm.trans ownAnchor)
  have count := Finset.card_le_card_of_injOn f f_mem f_inj
  simpa [degree] using count

#print axioms rectangular_interior_degree

end FriedmanBalance


import LiteralSemantics

namespace Friedman2019

open MathMagicLiteral

abbrev ZPt := Int × Int

def liftPt (p : Pt) : ZPt := (Int.ofNat p.1, Int.ofNat p.2)

/-- A signed coordinate permutation followed by an integer translation. -/
structure Motion where
  swapXY : Bool
  negateX : Bool
  negateY : Bool
  dx : Int
  dy : Int
deriving Inhabited

def Motion.act (u : Motion) (p : Pt) : ZPt :=
  let (x,y) := liftPt (if u.swapXY then (p.2,p.1) else p)
  (u.dx + (if u.negateX then -x else x),
   u.dy + (if u.negateY then -y else y))

/-- The placed cell set is exactly the image of the prototile cell set
    under a grid dihedral motion. The input ordering has no significance. -/
def PlacedCopy (P T : Tile) : Prop :=
  T.Nodup ∧ ∃ u : Motion, ∀ q : ZPt,
    q ∈ T.map liftPt ↔ ∃ p ∈ P, q = u.act p

def InRect (w h : Nat) (p : Pt) : Prop := p.1 < w ∧ p.2 < h

/-- Adjacency of distinct tiles whose cells share a full unit edge. -/
def Contact (B : List Tile) (i j : Nat) : Prop :=
  j ≠ i ∧ ∃ p ∈ B[i]!, ∃ q ∈ B[j]!, UnitAdj p q

/-- Cardinality of the distinct contact set: the counting list is
    duplicate-free and contains exactly the admissible neighboring indices. -/
def HasDegree (B : List Tile) (i d : Nat) : Prop :=
  ∃ N : List Nat, N.Nodup ∧ N.length = d ∧
    ∀ j : Nat, j ∈ N ↔ j < B.length ∧ Contact B i j

private theorem count_nodup_indicator (a : Nat) (L : List Nat) (hn : L.Nodup) :
    L.count a = if a ∈ L then 1 else 0 := by
  induction L with
  | nil => simp
  | cons b T ih =>
    obtain ⟨hnot, hnodup⟩ := List.nodup_cons.mp hn
    by_cases h : b = a
    · subst b
      simp [List.count_eq_zero_of_not_mem hnot]
    · simp [List.count_cons_of_ne h, Ne.symm h, ih hnodup]

/-- Counting the same contact set in any order gives the same degree. -/
theorem degree_unique (B : List Tile) (i d e : Nat)
    (hd : HasDegree B i d) (he : HasDegree B i e) : d = e := by
  obtain ⟨D,hn,ld,hD⟩ := hd
  obtain ⟨E,hm,le,hE⟩ := he
  have hperm : D.Perm E := List.perm_iff_count.mpr (fun a => by
    rw [count_nodup_indicator a D hn, count_nodup_indicator a E hm]
    have hh : a ∈ D ↔ a ∈ E := (hD a).trans (hE a).symm
    by_cases ha : a ∈ D
    · simp [ha, hh.mp ha]
    · simp [ha, mt hh.mpr ha])
  exact ld.symm.trans (hperm.length_eq.trans le)

/-- An exact balanced tiling of the indicated rectangle, with literal tiles B.
    This definition does not mention an owner map or any Boolean checker. -/
def IsBalancedTiling (P : Tile) (w h : Nat) (S : List Nat) (m : Nat) (B : List Tile) : Prop :=
  0 < w ∧ 0 < h ∧ S ≠ [] ∧ S.Nodup ∧ 0 < m ∧
  (∀ i, i < B.length → PlacedCopy P B[i]!) ∧
  (∀ i, i < B.length → ∀ p ∈ B[i]!, InRect w h p) ∧
  (∀ p, InRect w h p →
    ∃ i, i < B.length ∧ p ∈ B[i]! ∧
      ∀ j, j < B.length → p ∈ B[j]! → j = i) ∧
  (∃ D : List Nat, D.length = B.length ∧
    (∀ i, i < B.length → HasDegree B i D[i]!) ∧
    (∀ d ∈ D, d ∈ S) ∧ (∀ d ∈ S, D.count d = m))

/-- Common proposition certified by all four positive table entries. -/
def HasBalancedTiling (P : Tile) (w h : Nat) (S : List Nat) (m : Nat) : Prop :=
  ∃ B : List Tile, IsBalancedTiling P w h S m B

/-- Normalized L tetromino. -/
def L4 : Tile := [(0,0), (0,1), (0,2), (1,0)]
/-- Normalized L pentomino. -/
def L5 : Tile := [(0,0), (0,1), (0,2), (0,3), (1,0)]
/-- Normalized P pentomino: a square with one attached cell. -/
def P5 : Tile := [(0,0), (0,1), (0,2), (1,0), (1,1)]

/-- The supplied motions serve solely to speed up the exact shape checks;
    the soundness theorem below verifies their geometric meanings. -/
def motionCheck (L : Literal) (M : List Motion) : Bool :=
  L.board.zipIdx.all fun (T,i) =>
    decide T.Nodup && decide (T.map liftPt = L.P.map M[i]!.act)

theorem checked_placement (L : Literal) (M : List Motion) (h : motionCheck L M = true)
    (i : Nat) (hi : i < L.board.length) : PlacedCopy L.P L.board[i]! := by
  have hzip : i < L.board.zipIdx.length := by simpa only [List.length_zipIdx] using hi
  have hidx : (L.board.zipIdx)[i] ∈ L.board.zipIdx := List.getElem_mem hzip
  rw [List.getElem_zipIdx] at hidx
  have hx : (L.board[i]!,i) ∈ L.board.zipIdx := by
    simpa only [Nat.zero_add, getElem!_pos L.board i hi] using hidx
  obtain ⟨hn, he⟩ := Bool.and_eq_true_iff.mp ((List.all_eq_true.mp h) _ hx)
  refine ⟨of_decide_eq_true hn, M[i]!, ?_⟩
  intro q
  rw [show List.map liftPt L.board[i]! = List.map M[i]!.act L.P from of_decide_eq_true he]
  constructor
  · intro hm
    obtain ⟨p,hp,heq⟩ := List.mem_map.mp hm
    exact ⟨p,hp,heq.symm⟩
  · rintro ⟨p,hp,heq⟩
    exact List.mem_map.mpr ⟨p,hp,heq.symm⟩

private theorem all_neighborIDs_in_bounds (L : Literal) (S : List Nat) (m : Nat)
    (H : Realizes L S m) (i j : Nat) (hi : i < L.board.length)
    (hj : j ∈ L.neighborIDs L.board[i]! i) : j < L.board.length := by
  simp only [Literal.neighborIDs, mem_uniqueIDs, List.mem_filter] at hj
  obtain ⟨q, hq, heq⟩ := List.mem_map.mp hj.1
  obtain ⟨p, hp, hside⟩ := List.mem_flatMap.mp hq
  have hpBoard := on_board L S m H i hi p hp
  have hqBoard := (sideCells_spec L.w L.h p q hpBoard.1 hpBoard.2.1).mp hside
  obtain ⟨r, hr, htile, _⟩ := exact_cover L S m H q.1 q.2 hqBoard.1 hqBoard.2.1
  have hrj := (on_board L S m H r hr q htile).2.2.symm.trans heq
  rwa [← hrj]

theorem checked_degree (L : Literal) (S : List Nat) (m : Nat) (H : Realizes L S m)
    (i : Nat) (hi : i < L.board.length) : HasDegree L.board i L.degrees[i]! := by
  have hzip : i < L.board.zipIdx.length := by simpa only [List.length_zipIdx] using hi
  have hd : i < L.degrees.length := by simpa only [Literal.degrees, List.length_map] using hzip
  refine ⟨L.neighborIDs L.board[i]! i, neighborIDs_nodup _ _ _, ?_, ?_⟩
  · rw [getElem!_pos L.degrees i hd]
    simp only [Literal.degrees, List.getElem_map, List.getElem_zipIdx,
      Nat.zero_add, getElem!_pos L.board i hi]
  · intro j
    constructor
    · intro h
      have hj := all_neighborIDs_in_bounds L S m H i j hi h
      exact ⟨hj,(neighborIDs_exact L S m H i j hi hj).mp h⟩
    · rintro ⟨hj,h⟩
      exact (neighborIDs_exact L S m H i j hi hj).mpr h

/-- Soundness: Boolean checks imply the purely mathematical proposition. -/
theorem literal_sound (L : Literal) (M : List Motion) (S : List Nat) (m : Nat)
    (H : Realizes L S m) (hM : motionCheck L M = true) (hs : S ≠ []) (hns : S.Nodup) :
    IsBalancedTiling L.P L.w L.h S m L.board := by
  refine ⟨H.1,H.2.1,hs,hns,H.2.2.2.2.2.1,checked_placement L M hM,?_,?_,?_⟩
  · intro i hi p hp
    obtain ⟨hw,hh,_⟩ := on_board L S m H i hi p hp
    exact ⟨hw,hh⟩
  · rintro ⟨x,y⟩ ⟨hx,hy⟩
    exact exact_cover L S m H x y hx hy
  · refine ⟨L.degrees, by simp [Literal.degrees], checked_degree L S m H, ?_, ?_⟩
    · intro d hd
      exact List.contains_iff_mem.mp (List.all_eq_true.mp H.2.2.2.2.1 d hd)
    · intro d hd
      exact beq_iff_eq.mp (List.all_eq_true.mp H.2.2.2.2.2.2 d hd)

#print axioms degree_unique
#print axioms checked_placement
#print axioms checked_degree
#print axioms literal_sound

end Friedman2019

import Std

/- A reusable, kernel-reduced explicit finite polyomino tiling certificate.
   Coordinates are integer unit-cell indexes, not continuous placements.
   Shape validity uses the eight dihedral transforms and translation. -/
namespace MathMagicLiteral

abbrev Pt := Nat × Nat
abbrev Tile := List Pt
def minX (T : Tile) : Nat := T.foldl (fun m p => min m p.1) ((T.headD (0,0)).1)
def minY (T : Tile) : Nat := T.foldl (fun m p => min m p.2) ((T.headD (0,0)).2)
def maxX (T : Tile) : Nat := T.foldl (fun m p => max m p.1) 0
def maxY (T : Tile) : Nat := T.foldl (fun m p => max m p.2) 0
def normalize (T : Tile) : Tile :=
  let i := minX T
  let j := minY T
  T.map (fun p => (p.1-i,p.2-j))
def orientation (P : Tile) (s f g : Bool) : Tile :=
  let Q := normalize (if s then P.map (fun p => (p.2,p.1)) else P)
  let i := maxX Q
  let j := maxY Q
  Q.map (fun p => (if f then i-p.1 else p.1, if g then j-p.2 else p.2))
def dihedral (P : Tile) : List Tile :=
  [false,true].flatMap (fun s =>
    [false,true].flatMap (fun f => [false,true].map (orientation P s f)))
def copyOf (P T : Tile) : Bool :=
  T.length == P.length &&
  let Q := normalize T
  (dihedral P).any (fun V => V.all (fun q => Q.contains q))

structure Literal where
  w : Nat
  h : Nat
  P : Tile
  board : List Tile
  code : Nat

/-- Seven-bit little-endian digits index the tiles of the witness. -/
def Literal.owner (L : Literal) (p : Pt) : Nat :=
  (L.code >>> (7*(p.1+L.w*p.2))) &&& 127
def Literal.belongs (L : Literal) (i : Nat) (p : Pt) : Bool :=
  p.1 < L.w && p.2 < L.h && L.owner p == i

def Literal.tileOK (L : Literal) (T : Tile) (i : Nat) : Bool :=
  copyOf L.P T && T.all (L.belongs i)

def Literal.cellOK (L : Literal) (z : Nat) : Bool :=
  let p := (z%L.w,z/L.w)
  let i := L.owner p
  i < L.board.length && (L.board[i]!).contains p

def Literal.tileCheck (L : Literal) : Bool :=
  (L.board.zipIdx).all (fun (T,i) => L.tileOK T i)
def Literal.cellCheck (L : Literal) : Bool :=
  (List.range (L.w*L.h)).all L.cellOK

def sideCells (w h : Nat) (p : Pt) : List Pt :=
  (if p.1 > 0 then [(p.1-1,p.2)] else []) ++
  (if p.1+1 < w then [(p.1+1,p.2)] else []) ++
  (if p.2 > 0 then [(p.1,p.2-1)] else []) ++
  (if p.2+1 < h then [(p.1,p.2+1)] else [])
def Literal.neighborIDs (L : Literal) (T : Tile) (i : Nat) : List Nat :=
  let U := (T.flatMap (sideCells L.w L.h)).map L.owner
  (U.filter (fun j => j != i)).eraseDups
def Literal.degrees (L : Literal) : List Nat :=
  (L.board.zipIdx).map (fun (T,i) => (L.neighborIDs T i).length)
def Literal.degreeCheck (L : Literal) (S : List Nat) : Bool :=
  L.degrees.all (fun d => S.contains d)

def Realizes (L : Literal) (S : List Nat) (m : Nat) : Prop :=
  0 < L.w ∧ 0 < L.h ∧
  L.tileCheck = true ∧ L.cellCheck = true ∧
  L.degreeCheck S = true ∧
  0 < m ∧ (S.all (fun d => L.degrees.count d == m) = true)

/-- Every grid point belongs to exactly one of the indexed literal tiles,
    stated without the packed code in the membership predicate. -/
theorem exact_cover (L : Literal) (S : List Nat) (m : Nat) (H : Realizes L S m)
    (x y : Nat) (hx : x < L.w) (hy : y < L.h) :
    ∃ i, i < L.board.length ∧ (x,y) ∈ L.board[i]! ∧
      ∀ j, j < L.board.length → (x,y) ∈ L.board[j]! → j = i := by
  have hw : 0 < L.w := H.1
  have hxy : L.w*y+x < L.w*L.h := by
    calc
      L.w*y+x < L.w*y+L.w := Nat.add_lt_add_left hx _
      _ = L.w*(y+1) := (Nat.mul_succ _ _).symm
      _ ≤ L.w*L.h := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hy)
  have h0 : L.cellOK (L.w*y+x) = true :=
    (List.all_eq_true.mp H.2.2.2.1) _ (List.mem_range.mpr hxy)
  have hm : (L.w*y+x)%L.w = x := by
    rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hx]
  have hd : (L.w*y+x)/L.w = y := by
    rw [Nat.mul_add_div hw, Nat.div_eq_of_lt hx, Nat.add_zero]
  have h : L.owner (x,y) < L.board.length ∧ (x,y) ∈ L.board[L.owner (x,y)]! := by
    simpa only [Literal.cellOK, hm, hd, Bool.and_eq_true_iff,
      decide_eq_true_eq, List.contains_iff_mem] using h0
  refine ⟨L.owner (x,y), h.1, h.2, ?_⟩
  intro j hj M
  have hJ : j < L.board.zipIdx.length := by simpa only [List.length_zipIdx] using hj
  have m' : (L.board.zipIdx)[j] ∈ L.board.zipIdx := List.getElem_mem hJ
  rw [List.getElem_zipIdx] at m'
  have mm : (L.board[j]!,j) ∈ L.board.zipIdx := by
    simpa only [Nat.zero_add, getElem!_pos L.board j hj] using m'
  have b : L.tileOK L.board[j]! j = true := (List.all_eq_true.mp H.2.2.1) _ mm
  have hi : (L.board[j]!).all (L.belongs j) = true := (Bool.and_eq_true_iff.mp b).2
  have c : L.belongs j (x,y) = true := (List.all_eq_true.mp hi) _ M
  have he : L.owner (x,y) = j := by simpa [Literal.belongs, hx, hy] using c
  exact he.symm

/-- A listed cell of any tile is on the board and has its stated owner. -/
theorem on_board (L : Literal) (S : List Nat) (m : Nat) (H : Realizes L S m)
    (i : Nat) (hi : i < L.board.length) (p : Pt) (hp : p ∈ L.board[i]!) :
    p.1 < L.w ∧ p.2 < L.h ∧ L.owner p = i := by
  have hz : i < L.board.zipIdx.length := by simpa only [List.length_zipIdx] using hi
  have z : (L.board.zipIdx)[i] ∈ L.board.zipIdx := List.getElem_mem hz
  rw [List.getElem_zipIdx] at z
  have u : (L.board[i]!,i) ∈ L.board.zipIdx := by
    simpa only [Nat.zero_add, getElem!_pos L.board i hi] using z
  have v : L.tileOK L.board[i]! i = true := (List.all_eq_true.mp H.2.2.1) _ u
  have c : L.belongs i p = true := (List.all_eq_true.mp (Bool.and_eq_true_iff.mp v).2) _ hp
  simpa [Literal.belongs, Bool.and_eq_true_iff, and_assoc] using c

#print axioms exact_cover
#print axioms on_board
end MathMagicLiteral


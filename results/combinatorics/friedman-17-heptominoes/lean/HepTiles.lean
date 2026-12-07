import HepExist
import Bridge
import HepCatalog
import Mathlib.Data.List.Nodup

/-!
# Certifying periodic tilings of the infinite square lattice

A certificate has a finite motif and integer periods `(w,0),(s,h)`.
Every cell of every motif tile is kept as a tagged entry, so duplicate
coverage (including self-overlap through periodicity) fails the check.
Only the finite quotient check is computational; passage to the entire
infinite lattice is proved by integer division.
-/

namespace F17.HepTiles

open Friedman17.Witness
open Friedman17.HepExist

abbrev Piece := Orient × Point

structure Certificate where
  shape : List Point
  w : ℤ
  h : ℤ
  s : ℤ
  pieces : List Piece
deriving DecidableEq

def Certificate.residue (C : Certificate) (p : Point) : Point :=
  ((p.1 - (p.2 / C.h) * C.s) % C.w, p.2 % C.h)

def Certificate.coeff (C : Certificate) (p : Point) : Point :=
  ((p.1 - (p.2 / C.h) * C.s) / C.w, p.2 / C.h)

def Certificate.offset (C : Certificate) (a : Point) : Point :=
  (a.1*C.w + a.2*C.s, a.2*C.h)

def Certificate.base (C : Certificate) (T : Piece) : List Point :=
  C.shape.map (fun p => shift T.2 (rot T.1 p))

def Certificate.tagged (C : Certificate) : List (Piece × Point) :=
  C.pieces.flatMap (fun T => (C.base T).map (fun p => (T,p)))

def Certificate.residues (C : Certificate) : List Point :=
  C.tagged.map (fun p => C.residue p.2)

def Certificate.domain (C : Certificate) : List Point :=
  (List.range C.h.toNat).flatMap fun (y : Nat) =>
    (List.range C.w.toNat).map fun (x : Nat) => (Int.ofNat x, Int.ofNat y)

/-- Positivity and an exact, nonoverlapping covering of the quotient. -/
def Certificate.Good (C : Certificate) : Prop :=
  0 < C.w ∧ 0 < C.h ∧ C.residues.Nodup ∧
    C.domain.all (fun p => C.residues.contains p) = true

instance (C : Certificate) : Decidable C.Good := by unfold Certificate.Good; infer_instance

theorem tagged_mem {C : Certificate} {T : Piece} {p : Point} :
    (T,p) ∈ C.tagged ↔ T ∈ C.pieces ∧ p ∈ C.base T := by
  simp [Certificate.tagged]

theorem residue_domain {C : Certificate} (g : C.Good) (p : Point) :
    C.residue p ∈ C.domain := by
  let r := C.residue p
  have hx0 : 0 ≤ r.1 := Int.emod_nonneg _ (ne_of_gt g.1)
  have hy0 : 0 ≤ r.2 := Int.emod_nonneg _ (ne_of_gt g.2.1)
  have hx1 : r.1 < C.w := Int.emod_lt_of_pos _ g.1
  have hy1 : r.2 < C.h := Int.emod_lt_of_pos _ g.2.1
  unfold Certificate.domain
  change r ∈ (List.range C.h.toNat).flatMap
    (fun y : Nat => (List.range C.w.toNat).map (fun x : Nat => (Int.ofNat x, Int.ofNat y)))
  have hry : r.2.toNat < C.h.toNat := by omega
  have hrx : r.1.toNat < C.w.toNat := by omega
  rw [List.mem_flatMap]
  refine ⟨r.2.toNat, List.mem_range.mpr hry, ?_⟩
  rw [List.mem_map]
  refine ⟨r.1.toNat, List.mem_range.mpr hrx, ?_⟩
  change ((r.1.toNat : ℤ),(r.2.toNat : ℤ)) = r
  exact Prod.ext (Int.toNat_of_nonneg hx0) (Int.toNat_of_nonneg hy0)

theorem tagged_representative {C : Certificate} (g : C.Good) (p : Point) :
    ∃ t ∈ C.tagged, C.residue t.2 = C.residue p := by
  have h := List.all_eq_true.mp g.2.2.2 (C.residue p) (residue_domain g p)
  exact List.mem_map.mp (List.contains_iff_mem.mp h)

theorem tagged_injective {C : Certificate} (g : C.Good)
    {t u : Piece × Point} (ht : t ∈ C.tagged) (hu : u ∈ C.tagged)
    (h : C.residue t.2 = C.residue u.2) : t = u :=
  List.inj_on_of_nodup_map g.2.2.1 ht hu h

theorem offset_injective {C : Certificate} (g : C.Good) :
    Function.Injective C.offset := by
  intro a b h
  have hy : a.2*C.h = b.2*C.h := congrArg Prod.snd h
  have hy' := mul_right_cancel₀ (ne_of_gt g.2.1) hy
  have hx : a.1*C.w + a.2*C.s = b.1*C.w + b.2*C.s := congrArg Prod.fst h
  rw [hy'] at hx
  exact Prod.ext (mul_right_cancel₀ (ne_of_gt g.1) (add_right_cancel hx)) hy'

theorem coeff_decomp (C : Certificate) (p : Point) :
    shift (C.offset (C.coeff p)) (C.residue p) = p := by
  have hx := Int.ediv_add_emod' (p.1 - (p.2 / C.h) * C.s) C.w
  have hy := Int.ediv_add_emod' p.2 C.h
  apply Prod.ext
  · dsimp [shift,Certificate.offset,Certificate.coeff,Certificate.residue]
    omega
  · exact hy

theorem residue_offset {C : Certificate} (g : C.Good) (a p : Point) :
    C.residue (shift (C.offset a) p) = C.residue p := by
  have hh : (a.2*C.h+p.2)/C.h = a.2+p.2/C.h :=
    Int.mul_add_ediv_right _ _ (ne_of_gt g.2.1)
  apply Prod.ext
  · change ((a.1*C.w+a.2*C.s+p.1)-(a.2*C.h+p.2)/C.h*C.s)%C.w =
      (p.1-p.2/C.h*C.s)%C.w
    rw [hh]
    have he : a.1*C.w+a.2*C.s+p.1-(a.2+p.2/C.h)*C.s =
      (p.1-p.2/C.h*C.s)+a.1*C.w := by ring
    rw [he, Int.add_mul_emod_self]
  · change (a.2*C.h+p.2)%C.h = p.2%C.h
    rw [add_comm, Int.add_mul_emod_self]

abbrev TileIndex (C : Certificate) := {p : Piece // p ∈ C.pieces} × Point

def Certificate.tile (C : Certificate) (i : TileIndex C) : Shape :=
  act i.1.val.1 (shift (C.offset i.2) i.1.val.2) C.shape.toFinset

theorem tile_congruent (C : Certificate) (i : TileIndex C) :
    Congruent C.shape.toFinset (C.tile i) :=
  ⟨i.1.val.1, shift (C.offset i.2) i.1.val.2, rfl⟩

theorem mem_tile {C : Certificate} {i : TileIndex C} {p : Point} :
    p ∈ C.tile i ↔ ∃ z ∈ C.base i.1.val, shift (C.offset i.2) z = p := by
  have e (q : Point) :
      shift (shift (C.offset i.2) i.1.val.2) (rot i.1.val.1 q) =
        shift (C.offset i.2) (shift i.1.val.2 (rot i.1.val.1 q)) := by
    apply Prod.ext <;> simp [shift,add_assoc]
  simp only [Certificate.tile, act, Finset.mem_image, List.mem_toFinset,
    Certificate.base, List.mem_map]
  constructor
  · rintro ⟨q,hq,hEq⟩
    exact ⟨_, ⟨q,hq,rfl⟩, (e q).symm.trans hEq⟩
  · rintro ⟨_,⟨q,hq,rfl⟩,hEq⟩
    exact ⟨q,hq,(e q).trans hEq⟩

/-- The finite certificate gives a genuine partition of all of ℤ². -/
theorem exists_unique_tile_cell {C : Certificate} (g : C.Good) (p : Point) :
    ∃! i : TileIndex C, p ∈ C.tile i := by
  obtain ⟨a,ha,hres⟩ := tagged_representative g p
  obtain ⟨hpiece,hbase⟩ := tagged_mem.mp ha
  let d := delta (C.coeff p) (C.coeff a.2)
  let i : TileIndex C := (⟨a.1,hpiece⟩,d)
  have he : shift (C.offset d) a.2 = p := by
    have h1 := coeff_decomp C a.2
    have h2 := coeff_decomp C p
    rw [hres] at h1
    calc
      _ = shift (C.offset d) (shift (C.offset (C.coeff a.2)) (C.residue p)) :=
        congrArg (shift (C.offset d)) h1.symm
      _ = shift (C.offset (C.coeff p)) (C.residue p) := by
        apply Prod.ext <;> simp [d,delta,shift,Certificate.offset] <;> ring
      _ = p := h2
  refine ⟨i, mem_tile.mpr ⟨a.2,hbase,he⟩,?_⟩
  intro j hj
  obtain ⟨z,hz,hej⟩ := mem_tile.mp hj
  have hsame : C.residue z = C.residue a.2 := by
    rw [← residue_offset g j.2 z, hej, hres]
  have hjtag : (j.1.val,z) ∈ C.tagged := tagged_mem.mpr ⟨j.1.property,hz⟩
  have ej := tagged_injective g hjtag ha hsame
  have epiece : j.1 = i.1 := Subtype.ext (congrArg Prod.fst ej)
  have ep : z = a.2 := congrArg Prod.snd ej
  have eqsh : shift (C.offset j.2) a.2 = shift (C.offset d) a.2 := by rw [← ep,hej,ep,he]
  have hoff : C.offset j.2 = C.offset d := by
    apply Prod.ext
    · exact add_right_cancel (congrArg Prod.fst eqsh)
    · exact add_right_cancel (congrArg Prod.snd eqsh)
  exact Prod.ext epiece (offset_injective g hoff)


private theorem gridWalk_of_connected {P : Shape} (hP : Connected P) :
    Friedman17.Exist.walkConnected Friedman17.Exist.gridAdj P := by
  obtain ⟨o,ho⟩ := (F17.Bridge.connected_as_paths P).mp hP
  intro a ha b hb
  have hs : Symmetric (F17.Assembly.Within P Adj) :=
    fun _ _ h => ⟨h.2.1,h.1,F17.Bridge.adj_symm h.2.2⟩
  have r := ((Relation.ReflTransGen.symmetric hs) (ho.2 a ha)).trans (ho.2 b hb)
  refine Relation.ReflTransGen.mono (fun p q h => ?_) r
  refine ⟨h.1,h.2.1,?_⟩
  have hh := h.2.2
  unfold Adj at hh
  unfold Friedman17.Exist.gridAdj
  omega

/-- Every good quotient whose target is connected gives an actual connected
plane tiling by freely congruent copies of that target. -/
theorem certificate_tiles {C : Certificate} (g : C.Good)
    (hc : Connected C.shape.toFinset) :
    ∃ t : PlaneTiling C.shape.toFinset.card,
      ∀ a, Congruent C.shape.toFinset (t.tile a) := by
  have hCover : ∀ a, ∃! i, a ∈ C.tile i := exists_unique_tile_cell g
  have hCard : ∀ i, (C.tile i).card = C.shape.toFinset.card :=
    fun i => (congruent_card (tile_congruent C i)).symm
  have hConn : ∀ i, Friedman17.Exist.walkConnected Friedman17.Exist.gridAdj (C.tile i) :=
    fun i => gridWalk_of_connected (congruent_connected hc (tile_congruent C i))
  refine ⟨PlaneTiling.ofUnique C.tile hCover hCard hConn, ?_⟩
  intro a
  obtain ⟨i,hi⟩ := PlaneTiling.ofUnique_tile_range C.tile hCover hCard hConn a
  rw [hi]
  exact tile_congruent C i

/-- Congruence transports the existence statement to a connected input shape. -/
theorem certificate_tiles_of_congruent {C : Certificate} {P : Shape}
    (g : C.Good) (hP : Connected P) (h : Congruent P C.shape.toFinset) :
    ∃ t : PlaneTiling P.card, ∀ a, Congruent P (t.tile a) := by
  have hCover : ∀ a, ∃! i, a ∈ C.tile i := exists_unique_tile_cell g
  have hCard : ∀ i, (C.tile i).card = P.card :=
    fun i => (congruent_card (F17.Bridge.congruent_transitive h (tile_congruent C i))).symm
  have hConn : ∀ i, Friedman17.Exist.walkConnected Friedman17.Exist.gridAdj (C.tile i) :=
    fun i => gridWalk_of_connected
      (congruent_connected hP (F17.Bridge.congruent_transitive h (tile_congruent C i)))
  refine ⟨PlaneTiling.ofUnique C.tile hCover hCard hConn, ?_⟩
  intro a
  obtain ⟨i,hi⟩ := PlaneTiling.ofUnique_tile_range C.tile hCover hCard hConn a
  rw [hi]
  exact F17.Bridge.congruent_transitive h (tile_congruent C i)

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def smallCertificates : List Certificate := [
  ⟨[(0,0)], 1, 1, 0, [((false,false,false),(0,0))]⟩,
  ⟨[(0,0),(0,1)], 1, 2, 0, [((false,false,false),(0,0))]⟩,
  ⟨[(0,0),(0,1),(0,2)], 1, 3, 0, [((false,false,false),(0,0))]⟩,
  ⟨[(0,0),(0,1),(1,0)], 3, 1, 1, [((false,false,false),(0,0))]⟩,
  ⟨[(0,0),(0,1),(0,2),(0,3)], 2, 2, 1, [((false,false,false),(0,0))]⟩,
  ⟨[(0,0),(0,1),(0,2),(1,0)], 4, 1, 1, [((false,false,false),(0,0))]⟩,
  ⟨[(0,0),(0,1),(0,2),(1,1)], 2, 2, 1, [((false,false,false),(0,0))]⟩,
  ⟨[(0,0),(0,1),(1,0),(1,1)], 2, 2, 0, [((false,false,false),(0,0))]⟩,
  ⟨[(0,0),(0,1),(1,1),(1,2)], 2, 2, 0, [((false,false,false),(0,0))]⟩,
  ⟨[(0,0),(0,1),(0,2),(0,3),(0,4)], 1, 5, 0, [((false,false,false),(0,0))]⟩,
  ⟨[(0,0),(0,1),(0,2),(0,3),(1,0)], 5, 1, 1, [((false,false,false),(0,0))]⟩,
  ⟨[(0,0),(0,1),(0,2),(0,3),(1,1)], 5, 1, 2, [((false,false,true),(0,3))]⟩,
  ⟨[(0,0),(0,1),(0,2),(1,0),(1,1)], 5, 1, 2, [((false,false,true),(0,2))]⟩,
  ⟨[(0,0),(0,1),(0,2),(1,0),(1,2)], 5, 2, 2, [((false,false,false),(0,0)), ((false,true,false),(4,1))]⟩,
  ⟨[(0,0),(0,1),(0,2),(1,0),(2,0)], 5, 1, 1, [((false,false,false),(0,0))]⟩,
  ⟨[(0,0),(0,1),(0,2),(1,1),(2,1)], 5, 2, 1, [((false,false,false),(0,0)), ((false,true,false),(4,1))]⟩,
  ⟨[(0,0),(0,1),(0,2),(1,2),(1,3)], 5, 1, 1, [((false,false,true),(0,3))]⟩,
  ⟨[(0,0),(0,1),(1,1),(1,2),(2,1)], 2, 5, 0, [((true,false,false),(0,0)), ((true,true,true),(3,4))]⟩,
  ⟨[(0,0),(0,1),(1,1),(1,2),(2,2)], 5, 1, 1, [((false,false,true),(0,2))]⟩,
  ⟨[(0,0),(0,1),(1,1),(2,1),(2,2)], 5, 1, 1, [((false,false,true),(0,2))]⟩,
  ⟨[(0,1),(1,0),(1,1),(1,2),(2,1)], 5, 1, 2, [((false,false,false),(0,0))]⟩,
  ⟨[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5)], 2, 3, 1, [((false,false,false),(0,0))]⟩,
  ⟨[(0,0),(0,1),(0,2),(0,3),(0,4),(1,0)], 6, 1, 1, [((false,false,false),(0,0))]⟩,
  ⟨[(0,0),(0,1),(0,2),(0,3),(0,4),(1,1)], 3, 2, 1, [((false,false,false),(0,0))]⟩,
  ⟨[(0,0),(0,1),(0,2),(0,3),(0,4),(1,2)], 2, 3, 1, [((false,false,false),(0,0))]⟩,
  ⟨[(0,0),(0,1),(0,2),(0,3),(1,0),(1,1)], 3, 2, 1, [((false,false,false),(0,0))]⟩,
  ⟨[(0,0),(0,1),(0,2),(0,3),(1,0),(1,2)], 3, 4, 0, [((false,false,false),(0,0)), ((false,true,false),(2,1))]⟩,
  ⟨[(0,0),(0,1),(0,2),(0,3),(1,0),(1,3)], 3, 4, 0, [((false,false,false),(0,0)), ((false,true,false),(2,2))]⟩,
  ⟨[(0,0),(0,1),(0,2),(0,3),(1,0),(2,0)], 6, 1, 1, [((false,false,false),(0,0))]⟩,
  ⟨[(0,0),(0,1),(0,2),(0,3),(1,1),(1,2)], 2, 3, 1, [((false,false,false),(0,0))]⟩,
  ⟨[(0,0),(0,1),(0,2),(0,3),(1,1),(2,1)], 4, 3, 2, [((false,false,false),(0,0)), ((false,true,true),(3,3))]⟩,
  ⟨[(0,0),(0,1),(0,2),(0,3),(1,3),(1,4)], 6, 1, 1, [((false,false,true),(0,4))]⟩,
  ⟨[(0,0),(0,1),(0,2),(1,0),(1,1),(1,2)], 2, 3, 0, [((false,false,false),(0,0))]⟩,
  ⟨[(0,0),(0,1),(0,2),(1,0),(1,1),(2,0)], 3, 4, 0, [((false,false,false),(0,0)), ((false,true,true),(2,3))]⟩,
  ⟨[(0,0),(0,1),(0,2),(1,0),(1,1),(2,1)], 3, 2, 1, [((false,false,false),(0,0))]⟩,
  ⟨[(0,0),(0,1),(0,2),(1,0),(1,2),(1,3)], 3, 4, 1, [((false,false,false),(0,0)), ((false,true,true),(3,5))]⟩,
  ⟨[(0,0),(0,1),(0,2),(1,0),(1,2),(2,0)], 3, 4, 0, [((false,false,false),(0,0)), ((false,true,true),(2,3))]⟩,
  ⟨[(0,0),(0,1),(0,2),(1,1),(1,2),(1,3)], 2, 3, 0, [((false,false,false),(0,0))]⟩,
  ⟨[(0,0),(0,1),(0,2),(1,1),(2,0),(2,1)], 3, 2, 1, [((false,false,true),(0,2))]⟩,
  ⟨[(0,0),(0,1),(0,2),(1,1),(2,1),(3,1)], 6, 2, 1, [((false,false,false),(0,0)), ((false,true,false),(5,1))]⟩,
  ⟨[(0,0),(0,1),(0,2),(1,2),(1,3),(1,4)], 2, 3, 0, [((false,false,false),(0,0))]⟩,
  ⟨[(0,0),(0,1),(0,2),(1,2),(1,3),(2,2)], 3, 4, 0, [((true,false,false),(0,0)), ((true,true,true),(3,3))]⟩,
  ⟨[(0,0),(0,1),(0,2),(1,2),(1,3),(2,3)], 6, 1, 1, [((false,false,true),(0,3))]⟩,
  ⟨[(0,0),(0,1),(0,2),(1,2),(2,2),(2,3)], 6, 1, 1, [((false,false,true),(0,3))]⟩,
  ⟨[(0,0),(0,1),(1,0),(1,1),(1,2),(2,1)], 3, 2, 1, [((false,false,true),(0,2))]⟩,
  ⟨[(0,0),(0,1),(1,0),(1,1),(1,2),(2,2)], 2, 3, 0, [((false,false,false),(0,0))]⟩,
  ⟨[(0,0),(0,1),(1,1),(1,2),(1,3),(2,1)], 3, 2, 1, [((true,true,false),(3,0))]⟩,
  ⟨[(0,0),(0,1),(1,1),(1,2),(1,3),(2,2)], 2, 3, 0, [((false,false,false),(0,0))]⟩,
  ⟨[(0,0),(0,1),(1,1),(1,2),(1,3),(2,3)], 3, 2, 1, [((true,true,true),(3,2))]⟩,
  ⟨[(0,0),(0,1),(1,1),(1,2),(2,0),(2,1)], 2, 3, 0, [((true,false,false),(0,0))]⟩,
  ⟨[(0,0),(0,1),(1,1),(1,2),(2,1),(3,1)], 2, 6, 0, [((true,false,false),(0,0)), ((true,true,true),(3,5))]⟩,
  ⟨[(0,0),(0,1),(1,1),(1,2),(2,2),(2,3)], 2, 3, 0, [((true,false,false),(0,0))]⟩,
  ⟨[(0,0),(0,1),(1,1),(2,1),(2,2),(3,1)], 3, 4, 1, [((true,false,false),(0,0)), ((true,true,true),(4,5))]⟩,
  ⟨[(0,0),(0,1),(1,1),(2,1),(3,1),(3,2)], 3, 2, 1, [((true,false,true),(0,3))]⟩,
  ⟨[(0,1),(1,0),(1,1),(1,2),(1,3),(2,1)], 4, 3, 1, [((false,false,false),(0,0)), ((false,false,true),(2,3))]⟩,
  ⟨[(0,1),(1,0),(1,1),(1,2),(1,3),(2,2)], 2, 3, 1, [((false,false,false),(0,0))]⟩
]

def hepCertificates : List Certificate := [
  ⟨[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(0,6)], 1, 7, 0, [((false,false,false),(0,0))]⟩,
  ⟨[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0)], 7, 1, 1, [((false,false,false),(0,0))]⟩,
  ⟨[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,1)], 7, 1, 2, [((true,false,false),(0,0))]⟩,
  ⟨[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,2)], 7, 1, 2, [((false,false,true),(0,5))]⟩,
  ⟨[(0,0),(0,1),(0,2),(0,3),(0,4),(1,0),(1,1)], 7, 1, 2, [((true,false,false),(0,0))]⟩,
  ⟨[(0,0),(0,1),(0,2),(0,3),(0,4),(1,0),(1,2)], 7, 2, 2, [((false,false,false),(0,0)), ((false,true,true),(6,5))]⟩,
  ⟨[(0,0),(0,1),(0,2),(0,3),(0,4),(1,0),(1,3)], 28, 1, 13, [((false,false,true),(0,4)), ((true,false,true),(3,1)), ((false,true,false),(25,0)), ((true,true,false),(11,0))]⟩,
  ⟨[(0,0),(0,1),(0,2),(0,3),(0,4),(1,0),(2,0)], 7, 1, 1, [((false,false,false),(0,0))]⟩,
  ⟨[(0,0),(0,1),(0,2),(0,3),(0,4),(1,1),(1,2)], 7, 1, 2, [((false,false,true),(0,4))]⟩,
  ⟨[(0,0),(0,1),(0,2),(0,3),(0,4),(1,1),(1,3)], 7, 2, 3, [((false,false,false),(0,0)), ((false,true,false),(2,1))]⟩,
  ⟨[(0,0),(0,1),(0,2),(0,3),(0,4),(1,1),(2,1)], 7, 2, 1, [((false,false,false),(0,0)), ((false,true,true),(5,5))]⟩,
  ⟨[(0,0),(0,1),(0,2),(0,3),(0,4),(1,2),(2,2)], 7, 2, 3, [((true,false,false),(0,0)), ((true,false,true),(6,3))]⟩,
  ⟨[(0,0),(0,1),(0,2),(0,3),(0,4),(1,4),(1,5)], 7, 1, 1, [((false,false,true),(0,5))]⟩,
  ⟨[(0,0),(0,1),(0,2),(0,3),(1,0),(1,1),(1,2)], 7, 1, 2, [((false,false,true),(0,3))]⟩,
  ⟨[(0,0),(0,1),(0,2),(0,3),(1,0),(1,1),(1,3)], 7, 2, 2, [((false,false,true),(0,3)), ((false,true,false),(4,0))]⟩,
  ⟨[(0,0),(0,1),(0,2),(0,3),(1,0),(1,1),(2,0)], 7, 2, 1, [((false,false,false),(0,0)), ((false,true,true),(5,3))]⟩,
  ⟨[(0,0),(0,1),(0,2),(0,3),(1,0),(1,1),(2,1)], 7, 1, 2, [((true,false,false),(0,0))]⟩,
  ⟨[(0,0),(0,1),(0,2),(0,3),(1,0),(1,2),(2,0)], 7, 2, 2, [((true,false,false),(0,0)), ((true,true,true),(8,3))]⟩,
  ⟨[(0,0),(0,1),(0,2),(0,3),(1,0),(1,2),(2,2)], 7, 2, 3, [((false,false,true),(0,3)), ((false,true,false),(6,0))]⟩,
  ⟨[(0,0),(0,1),(0,2),(0,3),(1,0),(1,3),(1,4)], 7, 2, 2, [((false,false,false),(0,0)), ((true,false,false),(1,1))]⟩,
  ⟨[(0,0),(0,1),(0,2),(0,3),(1,0),(1,3),(2,0)], 7, 2, 3, [((false,false,false),(0,0)), ((false,true,true),(6,3))]⟩,
  ⟨[(0,0),(0,1),(0,2),(0,3),(1,0),(2,0),(2,1)], 7, 2, 2, [((true,false,false),(0,0)), ((true,true,true),(6,3))]⟩,
  ⟨[(0,0),(0,1),(0,2),(0,3),(1,0),(2,0),(3,0)], 7, 1, 1, [((false,false,false),(0,0))]⟩,
  ⟨[(0,0),(0,1),(0,2),(0,3),(1,1),(1,2),(2,1)], 7, 2, 2, [((true,false,false),(0,0)), ((true,true,true),(8,3))]⟩,
  ⟨[(0,0),(0,1),(0,2),(0,3),(1,1),(1,3),(1,4)], 14, 1, 3, [((false,false,false),(0,0)), ((false,true,true),(5,4))]⟩,
  ⟨[(0,0),(0,1),(0,2),(0,3),(1,1),(2,0),(2,1)], 7, 2, 2, [((true,false,false),(0,0)), ((true,true,true),(7,3))]⟩,
  ⟨[(0,0),(0,1),(0,2),(0,3),(1,1),(2,1),(2,2)], 7, 1, 2, [((true,false,false),(0,0))]⟩,
  ⟨[(0,0),(0,1),(0,2),(0,3),(1,1),(2,1),(3,1)], 7, 2, 1, [((false,false,false),(0,0)), ((false,true,true),(5,3))]⟩,
  ⟨[(0,0),(0,1),(0,2),(0,3),(1,2),(1,3),(1,4)], 7, 1, 2, [((true,true,false),(4,0))]⟩,
  ⟨[(0,0),(0,1),(0,2),(0,3),(1,3),(1,4),(1,5)], 7, 1, 1, [((true,true,false),(5,0))]⟩,
  ⟨[(0,0),(0,1),(0,2),(0,3),(1,3),(1,4),(2,3)], 7, 2, 1, [((true,true,false),(4,0)), ((true,false,true),(3,3))]⟩,
  ⟨[(0,0),(0,1),(0,2),(0,3),(1,3),(1,4),(2,4)], 7, 1, 1, [((false,false,true),(0,4))]⟩,
  ⟨[(0,0),(0,1),(0,2),(0,3),(1,3),(2,3),(2,4)], 7, 1, 1, [((false,false,true),(0,4))]⟩,
  ⟨[(0,0),(0,1),(0,2),(0,4),(1,2),(1,3),(1,4)], 7, 2, 2, [((false,false,false),(0,0)), ((false,true,true),(5,5))]⟩,
  ⟨[(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(2,0)], 7, 1, 2, [((false,false,false),(0,0))]⟩,
  ⟨[(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(2,1)], 7, 2, 2, [((false,false,false),(0,0)), ((true,false,false),(4,1))]⟩,
  ⟨[(0,0),(0,1),(0,2),(1,0),(1,1),(2,1),(2,2)], 7, 2, 2, [((true,true,false),(2,0)), ((true,false,true),(5,3))]⟩,
  ⟨[(0,0),(0,1),(0,2),(1,0),(1,1),(2,1),(3,1)], 7, 2, 1, [((false,false,false),(0,0)), ((false,true,true),(6,3))]⟩,
  ⟨[(0,0),(0,1),(0,2),(1,0),(1,2),(1,3),(2,0)], 7, 2, 2, [((false,false,false),(0,0)), ((false,true,true),(5,3))]⟩,
  ⟨[(0,0),(0,1),(0,2),(1,0),(1,2),(1,3),(2,2)], 7, 2, 3, [((false,false,true),(3,3)), ((false,true,false),(6,0))]⟩,
  ⟨[(0,0),(0,1),(0,2),(1,0),(1,2),(1,3),(2,3)], 7, 2, 2, [((true,true,false),(5,0)), ((true,false,true),(1,3))]⟩,
  ⟨[(0,0),(0,1),(0,2),(1,0),(1,2),(2,0),(2,2)], 7, 2, 3, [((false,false,false),(0,0)), ((false,true,false),(6,1))]⟩,
  ⟨[(0,0),(0,1),(0,2),(1,0),(1,2),(2,2),(2,3)], 7, 2, 3, [((false,false,false),(0,0)), ((false,true,true),(5,3))]⟩,
  ⟨[(0,0),(0,1),(0,2),(1,1),(1,2),(1,3),(2,1)], 7, 2, 2, [((false,false,false),(0,0)), ((true,false,false),(2,0))]⟩,
  ⟨[(0,0),(0,1),(0,2),(1,1),(1,2),(1,3),(2,2)], 7, 1, 2, [((true,true,false),(3,0))]⟩,
  ⟨[(0,0),(0,1),(0,2),(1,1),(1,2),(1,3),(2,3)], 2, 7, 0, [((false,false,false),(0,0)), ((false,true,true),(3,7))]⟩,
  ⟨[(0,0),(0,1),(0,2),(1,1),(1,2),(2,2),(2,3)], 7, 1, 2, [((false,false,true),(0,3))]⟩,
  ⟨[(0,0),(0,1),(0,2),(1,1),(2,0),(2,1),(2,2)], 7, 1, 2, [((true,false,false),(0,0))]⟩,
  ⟨[(0,0),(0,1),(0,2),(1,1),(2,0),(2,1),(3,0)], 7, 1, 2, [((true,false,true),(0,3))]⟩,
  ⟨[(0,0),(0,1),(0,2),(1,1),(2,0),(2,1),(3,1)], 7, 2, 1, [((false,false,true),(0,2)), ((false,true,false),(6,1))]⟩,
  ⟨[(0,0),(0,1),(0,2),(1,1),(2,1),(2,2),(2,3)], 7, 2, 2, [((true,false,true),(0,2)), ((true,true,false),(7,1))]⟩,
  ⟨[(0,0),(0,1),(0,2),(1,1),(2,1),(3,0),(3,1)], 7, 2, 2, [((true,false,true),(0,3)), ((true,true,false),(5,0))]⟩,
  ⟨[(0,0),(0,1),(0,2),(1,1),(2,1),(3,1),(4,1)], 7, 2, 1, [((false,false,false),(0,0)), ((false,true,false),(6,1))]⟩,
  ⟨[(0,0),(0,1),(0,2),(1,2),(1,3),(1,4),(2,2)], 7, 2, 1, [((true,true,false),(7,0)), ((true,false,true),(0,3))]⟩,
  ⟨[(0,0),(0,1),(0,2),(1,2),(1,3),(1,4),(2,3)], 2, 7, 0, [((false,false,false),(0,0)), ((false,true,true),(3,8))]⟩,
  ⟨[(0,0),(0,1),(0,2),(1,2),(1,3),(1,4),(2,4)], 7, 1, 1, [((true,true,false),(4,0))]⟩,
  ⟨[(0,0),(0,1),(0,2),(1,2),(1,3),(2,1),(2,2)], 7, 2, 2, [((false,false,true),(0,3)), ((false,true,false),(6,0))]⟩,
  ⟨[(0,0),(0,1),(0,2),(1,2),(1,3),(2,2),(2,3)], 7, 2, 1, [((true,true,false),(3,0)), ((true,false,true),(3,3))]⟩,
  ⟨[(0,0),(0,1),(0,2),(1,2),(1,3),(2,3),(2,4)], 7, 1, 1, [((false,false,true),(0,4))]⟩,
  ⟨[(0,0),(0,1),(0,2),(1,2),(1,3),(2,3),(3,3)], 7, 1, 1, [((false,false,true),(0,3))]⟩,
  ⟨[(0,0),(0,1),(0,2),(1,2),(2,2),(2,3),(2,4)], 7, 1, 1, [((false,false,true),(0,4))]⟩,
  ⟨[(0,0),(0,1),(0,2),(1,2),(2,2),(2,3),(3,2)], 7, 2, 1, [((true,true,false),(3,0)), ((true,false,true),(3,3))]⟩,
  ⟨[(0,0),(0,1),(0,2),(1,2),(2,2),(2,3),(3,3)], 7, 1, 1, [((false,false,true),(0,3))]⟩,
  ⟨[(0,0),(0,1),(0,2),(1,2),(2,2),(3,2),(3,3)], 7, 1, 1, [((false,false,true),(0,3))]⟩,
  ⟨[(0,0),(0,1),(0,3),(0,4),(1,1),(1,2),(1,3)], 7, 2, 2, [((false,false,false),(0,0)), ((true,false,false),(1,0))]⟩,
  ⟨[(0,0),(0,1),(0,3),(1,1),(1,2),(1,3),(2,1)], 7, 2, 1, [((true,true,false),(3,0)), ((true,false,true),(4,3))]⟩,
  ⟨[(0,0),(0,1),(0,3),(1,1),(1,2),(1,3),(2,2)], 2, 7, 0, [((false,false,false),(0,0)), ((false,false,true),(1,7))]⟩,
  ⟨[(0,0),(0,1),(1,0),(1,1),(1,2),(1,3),(2,1)], 7, 2, 1, [((true,false,true),(0,2)), ((true,true,false),(6,1))]⟩,
  ⟨[(0,0),(0,1),(1,0),(1,1),(1,2),(1,3),(2,2)], 7, 1, 2, [((true,false,true),(0,2))]⟩,
  ⟨[(0,0),(0,1),(1,0),(1,1),(1,2),(1,3),(2,3)], 7, 1, 2, [((false,false,false),(0,0))]⟩,
  ⟨[(0,0),(0,1),(1,0),(1,1),(1,2),(2,1),(2,2)], 7, 1, 2, [((false,false,true),(0,2))]⟩,
  ⟨[(0,0),(0,1),(1,0),(1,1),(1,2),(2,2),(2,3)], 2, 7, 0, [((false,false,false),(0,0)), ((false,true,true),(3,6))]⟩,
  ⟨[(0,0),(0,1),(1,1),(1,2),(1,3),(1,4),(2,1)], 7, 2, 1, [((true,true,false),(7,0)), ((true,false,true),(1,3))]⟩,
  ⟨[(0,0),(0,1),(1,1),(1,2),(1,3),(1,4),(2,2)], 2, 7, 0, [((false,false,false),(0,0)), ((false,true,true),(3,7))]⟩,
  ⟨[(0,0),(0,1),(1,1),(1,2),(1,3),(1,4),(2,3)], 7, 2, 1, [((true,false,false),(0,0)), ((true,true,true),(8,3))]⟩,
  ⟨[(0,0),(0,1),(1,1),(1,2),(1,3),(1,4),(2,4)], 7, 1, 1, [((true,true,false),(4,0))]⟩,
  ⟨[(0,0),(0,1),(1,1),(1,2),(1,3),(2,0),(2,1)], 7, 2, 2, [((true,false,false),(0,0)), ((true,true,false),(7,1))]⟩,
  ⟨[(0,0),(0,1),(1,1),(1,2),(1,3),(2,1),(2,2)], 7, 2, 1, [((true,true,false),(3,0)), ((true,false,true),(4,3))]⟩,
  ⟨[(0,0),(0,1),(1,1),(1,2),(1,3),(2,1),(2,3)], 7, 2, 3, [((false,true,false),(4,0)), ((false,false,true),(4,3))]⟩,
  ⟨[(0,0),(0,1),(1,1),(1,2),(1,3),(2,1),(3,1)], 7, 2, 2, [((false,false,false),(0,0)), ((false,true,true),(6,3))]⟩,
  ⟨[(0,0),(0,1),(1,1),(1,2),(1,3),(2,2),(3,2)], 7, 2, 2, [((false,false,true),(1,3)), ((false,true,false),(8,0))]⟩,
  ⟨[(0,0),(0,1),(1,1),(1,2),(1,3),(2,3),(2,4)], 7, 1, 1, [((true,false,true),(0,2))]⟩,
  ⟨[(0,0),(0,1),(1,1),(1,2),(2,0),(2,1),(3,1)], 2, 7, 0, [((true,false,false),(0,0)), ((true,false,true),(1,6))]⟩,
  ⟨[(0,0),(0,1),(1,1),(1,2),(2,1),(2,2),(3,1)], 2, 7, 0, [((true,false,false),(0,0)), ((true,true,true),(3,6))]⟩,
  ⟨[(0,0),(0,1),(1,1),(1,2),(2,1),(3,0),(3,1)], 7, 2, 2, [((false,false,false),(0,0)), ((true,false,false),(5,1))]⟩,
  ⟨[(0,0),(0,1),(1,1),(1,2),(2,1),(3,1),(3,2)], 7, 2, 2, [((false,false,false),(0,0)), ((false,true,true),(7,3))]⟩,
  ⟨[(0,0),(0,1),(1,1),(1,2),(2,1),(3,1),(4,1)], 2, 7, 0, [((true,false,false),(0,0)), ((true,true,true),(3,6))]⟩,
  ⟨[(0,0),(0,1),(1,1),(1,2),(2,2),(2,3),(3,2)], 2, 7, 0, [((true,false,false),(0,0)), ((true,true,true),(3,6))]⟩,
  ⟨[(0,0),(0,1),(1,1),(1,2),(2,2),(2,3),(3,3)], 7, 1, 1, [((false,false,true),(0,3))]⟩,
  ⟨[(0,0),(0,1),(1,1),(1,2),(2,2),(3,2),(3,3)], 7, 1, 1, [((false,false,true),(0,3))]⟩,
  ⟨[(0,0),(0,1),(1,1),(2,0),(2,1),(2,2),(3,1)], 7, 1, 2, [((true,false,false),(0,0))]⟩,
  ⟨[(0,0),(0,1),(1,1),(2,1),(2,2),(2,3),(3,1)], 7, 1, 2, [((false,true,false),(3,0))]⟩,
  ⟨[(0,0),(0,1),(1,1),(2,1),(2,2),(2,3),(3,2)], 7, 2, 2, [((false,false,true),(0,3)), ((false,true,false),(8,0))]⟩,
  ⟨[(0,0),(0,1),(1,1),(2,1),(2,2),(2,3),(3,3)], 7, 1, 1, [((false,false,true),(0,3))]⟩,
  ⟨[(0,0),(0,1),(1,1),(2,1),(2,2),(3,1),(4,1)], 7, 2, 1, [((false,false,false),(0,0)), ((false,true,true),(7,3))]⟩,
  ⟨[(0,0),(0,1),(1,1),(2,1),(3,1),(3,2),(4,1)], 7, 2, 1, [((true,true,false),(2,0)), ((true,false,true),(4,5))]⟩,
  ⟨[(0,0),(0,1),(1,1),(2,1),(3,1),(4,1),(4,2)], 7, 1, 1, [((false,false,true),(0,2))]⟩,
  ⟨[(0,1),(0,2),(1,0),(1,1),(1,2),(1,3),(2,1)], 7, 1, 2, [((false,false,false),(0,0))]⟩,
  ⟨[(0,1),(1,0),(1,1),(1,2),(1,3),(1,4),(2,1)], 7, 2, 1, [((true,false,false),(0,0)), ((true,true,false),(7,1))]⟩,
  ⟨[(0,1),(1,0),(1,1),(1,2),(1,3),(1,4),(2,2)], 2, 7, 0, [((false,false,false),(1,0)), ((false,true,true),(2,7))]⟩,
  ⟨[(0,1),(1,0),(1,1),(1,2),(1,3),(1,4),(2,3)], 7, 1, 2, [((false,false,false),(0,0))]⟩,
  ⟨[(0,1),(1,0),(1,1),(1,2),(1,3),(2,2),(3,2)], 7, 2, 1, [((false,false,true),(0,3)), ((false,true,false),(6,0))]⟩,
  ⟨[(0,1),(1,0),(1,1),(1,2),(2,2),(2,3),(3,2)], 7, 2, 3, [((false,false,false),(0,0)), ((false,true,true),(6,3))]⟩,
  ⟨[(0,1),(1,1),(2,0),(2,1),(2,2),(3,1),(4,1)], 7, 1, 2, [((true,false,false),(0,0))]⟩
]

/-- The four exceptional catalogue entries (the complementary witness family). -/
def exceptionalShapes : List Shape := [
  ([(0,0),(0,1),(0,2),(0,3),(0,4),(1,0),(1,4)] : List Point).toFinset,
  ([(0,0),(0,1),(0,2),(1,0),(1,2),(2,0),(2,1)] : List Point).toFinset,
  ([(0,0),(0,1),(0,2),(1,2),(1,3),(2,2),(3,2)] : List Point).toFinset,
  ([(0,1),(1,0),(1,1),(1,2),(1,3),(2,1),(3,1)] : List Point).toFinset]

theorem small_length : smallCertificates.length = 56 := rfl
theorem hep_length : hepCertificates.length = 104 := rfl

/-- Concrete residue checks, performed by kernel reduction. -/
private theorem small_all_good :
    smallCertificates.all (fun C => decide C.Good) = true := by decide

private theorem hep_all_good :
    hepCertificates.all (fun C => decide C.Good) = true := by decide

theorem small_good {C : Certificate} (hC : C ∈ smallCertificates) : C.Good :=
  of_decide_eq_true (List.all_eq_true.mp small_all_good C hC)

theorem hep_good {C : Certificate} (hC : C ∈ hepCertificates) : C.Good :=
  of_decide_eq_true (List.all_eq_true.mp hep_all_good C hC)


def smallKeys := smallCertificates.map (fun C => shapeKey C.shape.toFinset)
def hepKeys := hepCertificates.map (fun C => shapeKey C.shape.toFinset)
def exceptionKeys := exceptionalShapes.map shapeKey

/-- The independently generated complete catalogues are covered by these keys. -/
private theorem small_cover_check :
    F17.HepCatalog.smallCatalog.all (fun Q => smallKeys.contains (shapeKey Q)) = true := by
  native_decide

private theorem hep_cover_check :
    F17.HepCatalog.catalog.all (fun Q => (hepKeys ++ exceptionKeys).contains (shapeKey Q)) = true := by
  native_decide

/-- Every connected shape of at most six cells tiles the entire square lattice. -/
theorem small_shape_tiles {P : Shape} (hP : Connected P) (hs : P.card ≤ 6) :
    ∃ t : PlaneTiling P.card, ∀ a, Congruent P (t.tile a) := by
  obtain ⟨Q,hQ,hPQ⟩ := F17.HepCatalog.all_smaller_in_smallCatalog hP hs
  have hk : shapeKey Q ∈ smallKeys :=
    List.contains_iff_mem.mp (List.all_eq_true.mp small_cover_check Q hQ)
  obtain ⟨C,hC,hCkey⟩ := List.mem_map.mp hk
  have hp := connected_nonempty hP
  exact certificate_tiles_of_congruent (small_good hC) hP
    ((shapeKey_congruent hp).mpr (((shapeKey_congruent hp).mp hPQ).trans hCkey.symm))

/-- Every connected seven-cell shape tiles the entire square lattice or is
congruent to one of the four exceptional catalogue entries. -/
theorem heptomino_tiles_or_exception {P : Shape} (hP : Connected P) (hc : P.card = 7) :
    (∃ t : PlaneTiling P.card, ∀ a, Congruent P (t.tile a)) ∨
      (∃ Q ∈ exceptionalShapes, Congruent P Q) := by
  obtain ⟨Q,hQ,hPQ⟩ := F17.HepCatalog.all_heptominoes_in_catalog hP hc
  have hk := List.contains_iff_mem.mp (List.all_eq_true.mp hep_cover_check Q hQ)
  have hp := connected_nonempty hP
  rcases List.mem_append.mp hk with hk | hk
  · obtain ⟨C,hC,hCkey⟩ := List.mem_map.mp hk
    exact Or.inl (certificate_tiles_of_congruent (hep_good hC) hP
      ((shapeKey_congruent hp).mpr (((shapeKey_congruent hp).mp hPQ).trans hCkey.symm)))
  · obtain ⟨R,hR,hRkey⟩ := List.mem_map.mp hk
    exact Or.inr ⟨R,hR,
      (shapeKey_congruent hp).mpr (((shapeKey_congruent hp).mp hPQ).trans hRkey.symm)⟩

end F17.HepTiles

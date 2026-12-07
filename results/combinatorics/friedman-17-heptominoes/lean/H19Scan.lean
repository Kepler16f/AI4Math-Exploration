import Witness
import Std.Data.HashSet.Lemmas

/-! The executable finite donor scan for 19-cell frames. -/
namespace F17.H19Scan

open Friedman17.Witness

def pointLE (p q : Point) : Prop :=
  p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 ≤ q.2)

instance : DecidableRel pointLE := by
  intro p q
  unfold pointLE
  infer_instance

instance : IsTrans Point pointLE := ⟨by
  rintro ⟨a,b⟩ ⟨c,d⟩ ⟨e,f⟩ h1 h2
  unfold pointLE at *
  simp only [Prod.fst, Prod.snd] at *
  omega⟩

instance : IsAntisymm Point pointLE := ⟨by
  rintro ⟨a,b⟩ ⟨c,d⟩ h1 h2
  unfold pointLE at *
  simp only [Prod.fst, Prod.snd] at *
  congr <;> omega⟩

instance : IsTotal Point pointLE := ⟨by
  rintro ⟨a,b⟩ ⟨c,d⟩
  simp only [pointLE, Prod.fst, Prod.snd]
  omega⟩

def sorted (s : Shape) : List Point := s.sort pointLE

theorem sorted_mem {p : Point} {s : Shape} : p ∈ sorted s ↔ p ∈ s := Finset.mem_sort _

theorem sorted_toFinset (s : Shape) : (sorted s).toFinset = s := Finset.sort_toFinset _ _

def hashDedup {α : Type} [BEq α] [Hashable α] (xs : List α) : List α :=
  (Std.HashSet.ofList xs).toList

theorem mem_hashDedup {α : Type} [BEq α] [Hashable α] [LawfulBEq α] [LawfulHashable α]
    {xs : List α} {x : α} : x ∈ hashDedup xs ↔ x ∈ xs := by
  rw [hashDedup, Std.HashSet.mem_toList, Std.HashSet.mem_iff_contains,
    Std.HashSet.contains_ofList, List.contains_iff]

def dedupShapes (xs : List Shape) : List Shape :=
  (hashDedup (xs.map sorted)).map List.toFinset

theorem mem_dedupShapes {xs : List Shape} {x : Shape} :
    x ∈ dedupShapes xs ↔ x ∈ xs := by
  simp only [dedupShapes, List.mem_map, mem_hashDedup, exists_exists_and_eq_and,
    sorted_toFinset, exists_eq_right]

def allOrients : List Orient :=
  [(false,false,false),(false,false,true),(false,true,false),(false,true,true),
   (true,false,false),(true,false,true),(true,true,false),(true,true,true)]

theorem orient_mem (o : Orient) : o ∈ allOrients := by
  rcases o with ⟨i,j,k⟩
  cases i <;> cases j <;> cases k <;> decide

def neighbors (p : Point) : List Point :=
  [(p.1+1,p.2), (p.1-1,p.2), (p.1,p.2+1), (p.1,p.2-1)]

theorem neighbor_iff {p q : Point} : q ∈ neighbors p ↔ Adj p q := by
  rcases p with ⟨x,y⟩
  rcases q with ⟨u,v⟩
  simp only [neighbors, Adj, List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq, Prod.fst, Prod.snd]
  omega

def boundary (p : Shape) : List Point :=
  hashDedup ((sorted p).flatMap neighbors |>.filter (· ∉ p))

theorem boundary_complete {p : Shape} {a b : Point}
    (ha : a ∈ p) (hb : b ∉ p) (hab : Adj a b) : b ∈ boundary p := by
  apply mem_hashDedup.mpr
  exact List.mem_filter.mpr ⟨List.mem_flatMap.mpr
    ⟨a, sorted_mem.mpr ha, neighbor_iff.mpr hab⟩, by simp [hb]⟩

def attachOne (p q : Shape) (B : List Point) (o : Orient) : List Shape :=
  let R := (sorted q).map (rot o)
  let V := hashDedup (B.flatMap fun b => R.map (delta b))
  V.filterMap fun t =>
    let u := ((R.map (shift t))).toFinset
    if Disjoint p u then some (p ∪ u) else none

theorem rotatedList_eq_act (q : Shape) (o : Orient) (t : Point) :
    (((sorted q).map (rot o)).map (shift t)).toFinset = act o t q := by
  ext x
  simp only [List.map_map, List.mem_toFinset, List.mem_map, Function.comp_apply, act,
    Finset.mem_image, sorted_mem]

def attachRaw (p q : Shape) : List Shape :=
  let B := boundary p
  dedupShapes (allOrients.flatMap (attachOne p q B))

theorem attachRaw_complete {p q r : Shape} (hc : Congruent q r)
    (hd : Disjoint p r) (ht : ∃ a ∈ p, ∃ b ∈ r, Adj a b) :
    p ∪ r ∈ attachRaw p q := by
  obtain ⟨o,t,rfl⟩ := hc
  obtain ⟨a,ha,b,hb,hab⟩ := ht
  obtain ⟨c,hc,hbc⟩ := Finset.mem_image.mp (show b ∈ act o t q from hb)
  have hb' : b ∉ p := fun h => Finset.disjoint_left.mp hd h hb
  have hbB := boundary_complete ha hb' hab
  unfold attachRaw
  rw [mem_dedupShapes]
  refine List.mem_flatMap.mpr ⟨o,orient_mem o,?_⟩
  unfold attachOne
  refine List.mem_filterMap.mpr ⟨t, ?_, ?_⟩
  · apply mem_hashDedup.mpr
    exact List.mem_flatMap.mpr ⟨b,hbB,List.mem_map.mpr
      ⟨rot o c,List.mem_map.mpr ⟨c,sorted_mem.mpr hc,rfl⟩,by
        rw [← hbc]
        obtain ⟨x,y⟩ := t
        simp [shift, delta]⟩⟩
  · simp only [rotatedList_eq_act, if_pos hd]

def grow (xs : List Shape) (q : Shape) : List Shape :=
  dedupShapes (xs.flatMap fun p => attachRaw p q)

theorem mem_grow {xs : List Shape} {q r : Shape} :
    r ∈ grow xs q ↔ ∃ p ∈ xs, r ∈ attachRaw p q := by
  rw [grow, mem_dedupShapes, List.mem_flatMap]

def unitShape : Shape := {(0,0)}

def frames19 (D : Shape) : List Shape :=
  let dd := grow [D] D
  let du := grow [D] unitShape
  let ddd := grow dd D
  let ddu := dedupShapes (grow dd unitShape ++ grow du D)
  dedupShapes (grow ddd unitShape ++ grow ddu D)


end F17.H19Scan

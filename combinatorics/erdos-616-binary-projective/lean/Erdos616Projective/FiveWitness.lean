import Std.Tactic

namespace Erdos616Projective.FiveWitness

/-- Nonzero binary four-vectors, indexed by their positive masks minus one. -/
abbrev Point := Fin 15
abbrev Row := Fin 15

def dot (x a : Fin 15) : Nat :=
  let u := (x.val + 1) &&& (a.val + 1)
  ((u % 2) + ((u / 2) % 2) + ((u / 4) % 2) + ((u / 8) % 2)) % 2

def core (a : Row) (x : Point) : Bool := dot x a == 0

/-- Search in the explicitly enumerated fifteen available points. -/
def triple (a b c : Row) : Bool :=
  (List.finRange 15).any fun x => core a x && core b x && core c x

def avoided (x y : Point) : Bool :=
  (List.finRange 15).any fun a => !(core a x) && !(core a y)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem core_certificate :
    ((List.finRange 15).all fun a =>
      ((List.finRange 15).filter (core a)).length == 7) = true ∧
    ((List.finRange 15).all fun a => (List.finRange 15).all fun b =>
      (List.finRange 15).all fun c => triple a b c) = true ∧
    ((List.finRange 15).all fun x => (List.finRange 15).all fun y =>
      avoided x y) = true ∧
    ((List.finRange 15).all fun a =>
      core a 0 || core a 1 || core a 2) = true := by decide

/-- Compressed incidence coordinates: only occupied private points are needed. -/
abbrev Vertex := Sum Point (Row × Fin 24)

def member (a : Row) : Vertex → Bool
  | .inl x => core a x
  | .inr (b, _) => a == b

def hits (vs : List Vertex) (a : Row) : Prop := ∃ x ∈ vs, member a x = true

theorem triple_core (a b c : Row) :
    ∃ x : Point, core a x = true ∧ core b x = true ∧ core c x = true := by
  have h := List.all_eq_true.mp core_certificate.2.1 a (List.mem_finRange a)
  have h' := List.all_eq_true.mp h b (List.mem_finRange b)
  have h'' := List.all_eq_true.mp h' c (List.mem_finRange c)
  obtain ⟨x, _, hx⟩ := List.any_eq_true.mp h''
  exact ⟨x, by simpa [and_assoc] using hx⟩

theorem avoids_two (x y : Point) : ∃ a : Row, core a x = false ∧ core a y = false := by
  have h := List.all_eq_true.mp core_certificate.2.2.1 x (List.mem_finRange x)
  have h' := List.all_eq_true.mp h y (List.mem_finRange y)
  obtain ⟨a, _, ha⟩ := List.any_eq_true.mp h'
  exact ⟨a, by simpa using ha⟩

def replacement (v : Vertex) : Point :=
  match v with
  | .inl x => x
  | .inr (a, _) =>
    ((List.finRange 15).find? (core a)).getD 0

theorem replacement_private (a : Row) (j : Fin 24) :
    core a (replacement (.inr (a,j))) = true := by
  have h := List.all_eq_true.mp core_certificate.2.2.2 a (List.mem_finRange a)
  change core a (((List.finRange 15).find? (core a)).getD 0) = true
  cases hf : (List.finRange 15).find? (core a) with
  | some x => simpa using List.find?_some hf
  | none =>
      have h₀ := List.find?_eq_none.mp hf 0 (List.mem_finRange 0)
      have h₁ := List.find?_eq_none.mp hf 1 (List.mem_finRange 1)
      have h₂ := List.find?_eq_none.mp hf 2 (List.mem_finRange 2)
      simp_all

theorem replacement_hits (a : Row) (v : Vertex)
    (h : member a v = true) : core a (replacement v) = true := by
  cases v with
  | inl x => exact h
  | inr p =>
    obtain ⟨b,j⟩ := p
    have hab : a = b := by simpa [member] using h
    subst b
    exact replacement_private a j

/-- All 15 rows cannot be hit using at most two compressed vertices. -/
theorem no_two_hit_all (vs : List Vertex) (h : vs.length ≤ 2) :
    ∃ a : Row, ¬ hits vs a := by
  cases vs with
  | nil => exact ⟨0, by simp [hits]⟩
  | cons v tail =>
    cases tail with
    | nil =>
      obtain ⟨a,ha,_⟩ := avoids_two (replacement v) (replacement v)
      refine ⟨a, ?_⟩
      rintro ⟨x,hx,hm⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      subst x
      exact Bool.noConfusion (ha.symm.trans (replacement_hits a v hm))
    | cons w rest =>
      have hz : rest.length = 0 := by simpa using h
      have hr : rest = [] := List.length_eq_zero_iff.mp hz
      subst rest
      obtain ⟨a,hv,hw⟩ := avoids_two (replacement v) (replacement w)
      refine ⟨a, ?_⟩
      rintro ⟨x,hx,hm⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with (rfl | rfl)
      · exact Bool.noConfusion (hv.symm.trans (replacement_hits a _ hm))
      · exact Bool.noConfusion (hw.symm.trans (replacement_hits a _ hm))

theorem three_hit_all (a : Row) : hits [.inl 0, .inl 1, .inl 2] a := by
  have h := List.all_eq_true.mp core_certificate.2.2.2 a (List.mem_finRange a)
  simp only [Bool.or_eq_true] at h
  rcases h with (h | h) | h
  · exact ⟨.inl 0, by simp, h⟩
  · exact ⟨.inl 1, by simp, h⟩
  · exact ⟨.inl 2, by simp, h⟩

#print axioms core_certificate
#print axioms no_two_hit_all
#print axioms three_hit_all

def privateRow (a : Row) : List Vertex :=
  (List.finRange 24).map (fun j => .inr (a,j))

def row (a : Row) : List Vertex :=
  ((List.finRange 15).filter (core a)).map Sum.inl ++ privateRow a

theorem row_length (a : Row) : (row a).length = 31 := by
  have h := List.all_eq_true.mp core_certificate.1 a (List.mem_finRange a)
  have h' : ((List.finRange 15).filter (core a)).length = 7 := by simpa using h
  simp [row, privateRow, h']

theorem mem_row_iff (a : Row) (v : Vertex) : v ∈ row a ↔ member a v = true := by
  cases v with
  | inl x => simp [row, privateRow, member, List.mem_finRange]
  | inr p =>
      obtain ⟨b,j⟩ := p
      simp [row, privateRow, member, List.mem_finRange]

theorem privateRow_length (a : Row) : (privateRow a).length = 24 := by
  simp [privateRow]

theorem privateRow_nodup (a : Row) : (privateRow a).Nodup := by
  rw [privateRow, List.Nodup, List.pairwise_map]
  apply (List.nodup_finRange 24).imp
  intro x y h he
  exact h (by simpa using he)

theorem row_nodup (a : Row) : (row a).Nodup := by
  rw [row, List.nodup_append]
  refine ⟨?_, privateRow_nodup a, ?_⟩
  · rw [List.Nodup, List.pairwise_map]
    apply ((List.nodup_finRange 15).filter (core a)).imp
    intro x y h he
    exact h (by simpa using he)
  · intro x hx y hy he
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hy
    contradiction

theorem private_union (rows : List Row) (h : rows.Nodup) :
    (rows.flatMap privateRow).Nodup ∧
    (rows.flatMap privateRow).length = 24 * rows.length := by
  constructor
  · rw [List.Nodup, List.pairwise_flatMap]
    refine ⟨fun a _ => privateRow_nodup a, h.imp ?_⟩
    intro a b hab x hx y hy he
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hy
    exact hab (by simpa using congrArg Prod.fst (Sum.inr.inj he))
  · clear h
    induction rows with
    | nil => simp
    | cons a as ih => simp only [List.flatMap_cons, List.length_append, privateRow_length,
        List.length_cons, ih]; omega

/-- Any nonempty distinct rows whose union contains at most 90 vertices
have a common vertex. The list 'covered' can be any listing or superset of the union. -/
theorem local_admissibility (rows : List Row) (covered : List Vertex)
    (hne : rows ≠ []) (hn : rows.Nodup) (hc : covered.length ≤ 90)
    (hcover : ∀ a ∈ rows, row a ⊆ covered) :
    ∃ v : Vertex, ∀ a ∈ rows, member a v = true := by
  obtain ⟨hnd,hlen⟩ := private_union rows hn
  have hsub : rows.flatMap privateRow ⊆ covered := by
    intro v hv
    obtain ⟨a,ha,hv⟩ := List.mem_flatMap.mp hv
    exact hcover a ha (List.mem_append_right _ hv)
  have hr := hnd.length_le_of_subset hsub
  rw [hlen] at hr
  have hr3 : rows.length ≤ 3 := by omega
  cases rows with
  | nil => contradiction
  | cons a tail =>
      cases tail with
      | nil =>
          obtain ⟨x,hx,_,_⟩ := triple_core a a a
          exact ⟨.inl x, by simpa [member] using hx⟩
      | cons b tail =>
          cases tail with
          | nil =>
              obtain ⟨x,hax,hbx,_⟩ := triple_core a b b
              exact ⟨.inl x, by simpa [member] using And.intro hax hbx⟩
          | cons c tail =>
              have ht : tail = [] := List.length_eq_zero_iff.mp (by simpa using hr3)
              subst tail
              obtain ⟨x,hax,hbx,hcx⟩ := triple_core a b c
              exact ⟨.inl x, by simpa [member] using And.intro hax (And.intro hbx hcx)⟩

#print axioms row_length
#print axioms row_nodup
#print axioms local_admissibility

end Erdos616Projective.FiveWitness

import HepAssembly
import H19Scan

/-! Structural bridge for the compact area-19 donor-core certificate. -/

namespace F17.H19GraphCore
open Friedman17.Witness

def Touches (S T : Shape) : Prop := ∃ x ∈ S, ∃ y ∈ T, Adj x y

/-- Removing a single cell loses at most one member of any disjoint packing. -/
theorem pack_remove_one {U P : Shape} {p : Point} {n : ℕ}
    (h : AtLeast (insert p U) P (n+1)) : AtLeast U P n := by
  classical
  obtain ⟨S, hs, hd, hp⟩ := h
  suffices hh : ∃ T ⊆ S, T.card = n ∧ ∀ A ∈ T, p ∉ A by
    obtain ⟨T, ht, hc, hm⟩ := hh
    refine ⟨T, hc, fun A hA B hB hne => hd (ht hA) (ht hB) hne, ?_⟩
    intro A hA
    obtain ⟨hsub, hh⟩ := hp A (ht hA)
    refine ⟨fun x hx => ?_, hh⟩
    exact (Finset.mem_insert.mp (hsub hx)).resolve_left (fun e => hm A hA (e ▸ hx))
  by_cases hq : ∃ Q ∈ S, p ∈ Q
  · obtain ⟨Q, hQ, hqp⟩ := hq
    refine ⟨S.erase Q, Finset.erase_subset Q S, ?_, ?_⟩
    · rw [Finset.card_erase_of_mem hQ, hs]
      omega
    · intro A hA hpa
      obtain ⟨hne, hAS⟩ := Finset.mem_erase.mp hA
      exact Finset.disjoint_left.mp (hd hAS hQ hne) hpa hqp
  · obtain ⟨T, ht, hc⟩ := Finset.exists_subset_card_eq (s := S)
      (n := n) (by omega)
    exact ⟨T, ht, hc, fun A hA hx => hq ⟨A,ht hA,hx⟩⟩

/-- A connected set inside two noncontacting regions lives in just one region. -/
theorem connected_in_separated_union {A B T : Shape} (hc : Connected T)
    (ht : T ⊆ A ∪ B) (hn : ¬ Touches A B) : T ⊆ A ∨ T ⊆ B := by
  classical
  by_cases hA : T ⊆ A
  · exact Or.inl hA
  · right
    intro a ha
    by_contra hb
    have haA := (Finset.mem_union.mp (ht ha)).resolve_right hb
    obtain ⟨b,hbt,hba⟩ := Finset.not_subset.mp hA
    obtain ⟨x,hx,y,hy,hya,hxy⟩ := Assembly.crossing_of_path haA hba
      (HepAssembly.walk_connected hc a ha b hbt)
    exact hn ⟨x,hx,y,(Finset.mem_union.mp (ht hy)).resolve_left hya,hxy⟩

/-- A connected tile of the same cardinality cannot use an isolated component
unless it equals that component. Thus all copies avoid a separated, noncongruent tile. -/
theorem pack_avoids_separated {A B P : Shape} {n : ℕ}
    (hc : Connected P) (hcard : P.card = A.card)
    (hnc : ¬ Congruent P A) (hn : ¬ Touches A B)
    (h : AtLeast (A ∪ B) P n) : AtLeast B P n := by
  obtain ⟨S,hs,hd,hpieces⟩ := h
  refine ⟨S,hs,hd,?_⟩
  intro T hT
  obtain ⟨hsub,hcT⟩ := hpieces T hT
  have hb := connected_in_separated_union (congruent_connected hc hcT) hsub hn
  refine ⟨hb.resolve_left ?_,hcT⟩
  intro hA
  have e : T = A := Finset.eq_of_subset_of_card_le hA
    ((hcard.symm.trans (congruent_card hcT)).le)
  exact hnc (e ▸ hcT)

/-- Even a single equally large different connected tile in the union forces contact. -/
theorem touch_of_foreign_tile {A B P : Shape} (hc : Connected P)
    (ha : P.card = A.card) (hb : P.card = B.card)
    (hca : ¬ Congruent P A)
    (h : AtLeast (A ∪ B) P 2) : Touches A B := by
  by_contra hn
  have hB := pack_avoids_separated hc ha hca hn h
  have hle := pack_area hB
  have hp := Finset.card_pos.mpr (connected_nonempty hc)
  omega

theorem touches_comm {A B : Shape} : Touches A B ↔ Touches B A := by
  constructor <;> rintro ⟨a,ha,b,hb,he⟩
  · exact ⟨b,hb,a,ha,Bridge.adj_symm he⟩
  · exact ⟨b,hb,a,ha,Bridge.adj_symm he⟩

/-- Two touching connected regions have connected union. -/
theorem connected_of_touch {A B : Shape} (ha : Connected A) (hb : Connected B)
    (he : Touches A B) : Connected (A ∪ B) := by
  obtain ⟨x,hx,y,hy,hxy⟩ := he
  exact HepAssembly.connected_union_across ha hb hx hy hxy


private theorem pack_two_tiles {X Y B : Shape}
    (hb : Connected B) (hx : Congruent B X) (hy : Congruent B Y)
    (hd : Disjoint X Y) : AtLeast (X ∪ Y) B 2 := by
  classical
  have hne : X ≠ Y := by
    intro e
    obtain ⟨x,hxmem⟩ := connected_nonempty (congruent_connected hb hx)
    exact Finset.disjoint_left.mp hd hxmem (e ▸ hxmem)
  refine ⟨{X,Y}, Finset.card_pair hne, ?_, ?_⟩
  · intro V hV W hW hVW
    change V ∈ ({X,Y} : Finset Shape) at hV
    change W ∈ ({X,Y} : Finset Shape) at hW
    have hv : V = X ∨ V = Y := by simpa only [Finset.mem_insert,Finset.mem_singleton] using hV
    have hw : W = X ∨ W = Y := by simpa only [Finset.mem_insert,Finset.mem_singleton] using hW
    rcases hv with rfl|rfl <;> rcases hw with rfl|rfl
    · exact (hVW rfl).elim
    · exact hd
    · exact hd.symm
    · exact (hVW rfl).elim
  · intro V hV
    have hv : V = X ∨ V = Y := by simpa only [Finset.mem_insert,Finset.mem_singleton] using hV
    rcases hv with rfl|rfl
    · exact ⟨fun _ h => Finset.mem_union_left _ h,hx⟩
    · exact ⟨fun _ h => Finset.mem_union_right _ h,hy⟩

private theorem noncongruent_to_tile {A B X : Shape}
    (h : ¬ Congruent A B) (hx : Congruent B X) : ¬ Congruent A X :=
  fun hax => h (Bridge.congruent_transitive hax (Bridge.congruent_symmetry hx))

private theorem no_isolate {X Y Z A B C : Shape}
    (hB6 : B.card = 6) (ha6 : A.card = 6) (hc6 : C.card = 6)
    (hB : Connected B) (ha : Connected A) (hc : Connected C)
    (hab : ¬ Congruent A B) (hcb : ¬ Congruent C B)
    (hx : Congruent B X) (hy : Congruent B Y) (hz : Congruent B Z) (hYZ : Disjoint Y Z)
    (ha2 : AtLeast (X ∪ (Y ∪ Z)) A 2) (hc2 : AtLeast (X ∪ (Y ∪ Z)) C 2)
    (hpair : ∀ U : Shape, Connected U → U.card = 12 → AtLeast U B 2 →
      AtLeast U A 2 → AtLeast U C 2 → False) : Touches X Y ∨ Touches X Z := by
  by_contra hn
  have hsep : ¬ Touches X (Y ∪ Z) := by
    rintro ⟨x,hx',y,hy',hxy⟩
    rcases Finset.mem_union.mp hy' with h|h
    · exact hn (Or.inl ⟨x,hx',y,h,hxy⟩)
    · exact hn (Or.inr ⟨x,hx',y,h,hxy⟩)
  have hx6 := (congruent_card hx).symm.trans hB6
  have hy6 := (congruent_card hy).symm.trans hB6
  have hz6 := (congruent_card hz).symm.trans hB6
  have haYZ := pack_avoids_separated ha (ha6.trans hx6.symm)
    (noncongruent_to_tile hab hx) hsep ha2
  have hcYZ := pack_avoids_separated hc (hc6.trans hx6.symm)
    (noncongruent_to_tile hcb hx) hsep hc2
  have htouch := touch_of_foreign_tile ha (ha6.trans hy6.symm) (ha6.trans hz6.symm)
    (noncongruent_to_tile hab hy) haYZ
  have hconn := connected_of_touch (congruent_connected hB hy) (congruent_connected hB hz) htouch
  have hcard : (Y ∪ Z).card = 12 := by rw [Finset.card_union_of_disjoint hYZ, hy6, hz6]
  exact hpair _ hconn hcard (pack_two_tiles hB hy hz hYZ) haYZ hcYZ

private theorem touch_union_left {X Y Z : Shape} (h : Touches X Z) : Touches (X ∪ Y) Z := by
  obtain ⟨x,hx,z,hz,h⟩ := h
  exact ⟨x,Finset.mem_union_left _ hx,z,hz,h⟩

private theorem touch_union_right {X Y Z : Shape} (h : Touches Y Z) : Touches (X ∪ Y) Z := by
  obtain ⟨y,hy,z,hz,h⟩ := h
  exact ⟨y,Finset.mem_union_right _ hy,z,hz,h⟩

/-- The disconnected case reduces to the test for a connected two-donor core. -/
theorem connected_core_of_no_double_tiling {U A B C : Shape}
    (hU : U.card = 18) (hB6 : B.card = 6) (ha6 : A.card = 6) (hc6 : C.card = 6)
    (hB : Connected B) (ha : Connected A) (hc : Connected C)
    (hab : ¬ Congruent A B) (hcb : ¬ Congruent C B)
    (hb3 : AtLeast U B 3) (ha2 : AtLeast U A 2) (hc2 : AtLeast U C 2)
    (hpair : ∀ V : Shape, Connected V → V.card = 12 → AtLeast V B 2 →
      AtLeast V A 2 → AtLeast V C 2 → False) : Connected U := by
  classical
  obtain ⟨S, hs, hdis, hS⟩ := hb3
  have hcard : (S.biUnion id).card = 18 := by
    rw [Finset.card_biUnion (by intro a ha b hb hn; exact hdis ha hb hn)]
    change ∑ X ∈ S, X.card = 18
    rw [Finset.sum_congr rfl (fun X hX => (congruent_card (hS X hX).2).symm.trans hB6)]
    simp [hs]
  have hsub : S.biUnion id ⊆ U := by
    intro x hx
    obtain ⟨Q,hQ,hxQ⟩ := Finset.mem_biUnion.mp hx
    exact (hS Q hQ).1 hxQ
  have hcover : S.biUnion id = U :=
    Finset.eq_of_subset_of_card_le hsub (hU.trans hcard.symm).le
  obtain ⟨X,Y,Z,hxy,hxz,hyz,rfl⟩ := Finset.card_eq_three.mp hs
  have hxS : X ∈ ({X,Y,Z} : Finset Shape) := by simp
  have hyS : Y ∈ ({X,Y,Z} : Finset Shape) := by simp
  have hzS : Z ∈ ({X,Y,Z} : Finset Shape) := by simp
  have hx := (hS X hxS).2
  have hy := (hS Y hyS).2
  have hz := (hS Z hzS).2
  have hcov : X ∪ (Y ∪ Z) = U := by
    simpa only [Finset.biUnion_insert, Finset.singleton_biUnion, id_eq] using hcover
  have hcX : Connected X := congruent_connected hB hx
  have hcY : Connected Y := congruent_connected hB hy
  have hcZ : Connected Z := congruent_connected hB hz
  have ha2' : AtLeast (X ∪ (Y ∪ Z)) A 2 := by rwa [hcov]
  have hc2' : AtLeast (X ∪ (Y ∪ Z)) C 2 := by rwa [hcov]
  have noisoX := no_isolate hB6 ha6 hc6 hB ha hc hab hcb hx hy hz
    (hdis hyS hzS hyz) ha2' hc2' hpair
  have noisoY := no_isolate hB6 ha6 hc6 hB ha hc hab hcb hy hx hz
    (hdis hxS hzS hxz)
    (by simpa only [Finset.union_left_comm X Y Z] using ha2')
    (by simpa only [Finset.union_left_comm X Y Z] using hc2') hpair
  have noisoZ := no_isolate hB6 ha6 hc6 hB ha hc hab hcb hz hx hy
    (hdis hxS hyS hxy)
    (by simpa only [Finset.union_comm Z (X ∪ Y), Finset.union_assoc] using ha2')
    (by simpa only [Finset.union_comm Z (X ∪ Y), Finset.union_assoc] using hc2') hpair
  rw [← hcov]
  rcases noisoX with hXY | hXZ
  · have hXYc := connected_of_touch hcX hcY hXY
    have hjoin : Touches (X ∪ Y) Z := by
      rcases noisoZ with hZX | hZY
      · exact touch_union_left (touches_comm.mp hZX)
      · exact touch_union_right (touches_comm.mp hZY)
    simpa only [Finset.union_assoc] using connected_of_touch hXYc hcZ hjoin
  · have hXZc := connected_of_touch hcX hcZ hXZ
    have hjoin : Touches (X ∪ Z) Y := by
      rcases noisoY with hYX | hYZ
      · exact touch_union_left (touches_comm.mp hYX)
      · exact touch_union_right (touches_comm.mp hYZ)
    simpa only [Finset.union_assoc, Finset.union_comm Z Y] using connected_of_touch hXZc hcY hjoin

/-- A connected frame with a single cell adjoined puts that cell on the
edge boundary of its remaining nonempty core. -/
theorem filler_in_boundary {U : Shape} {p : Point} (hU : U.Nonempty)
    (hp : p ∉ U) (hF : Connected (insert p U)) : p ∈ H19Scan.boundary U := by
  by_contra hn
  have hnotouch : ¬ Touches U {p} := by
    rintro ⟨x,hx,y,hy,hxy⟩
    obtain rfl := Finset.mem_singleton.mp hy
    exact hn (H19Scan.boundary_complete hx hp hxy)
  have hsub : insert p U ⊆ U ∪ {p} := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|h
    · simp
    · exact Finset.mem_union_left _ h
  rcases connected_in_separated_union hF hsub hnotouch with hh|hh
  · exact hp (hh (Finset.mem_insert_self _ _))
  · obtain ⟨q,hq⟩ := hU
    have he := Finset.mem_singleton.mp (hh (Finset.mem_insert_of_mem hq))
    exact hp (he ▸ hq)

/-- Via the compact two/three donor-core check, a connected filled core
cannot admit both full competing donor triples. -/
theorem exclude_insert_of_core_checks {U A B C : Shape} {p : Point}
    (hF : Connected (insert p U)) (hUcard : U.card = 18) (hp : p ∉ U)
    (hB6 : B.card = 6) (ha6 : A.card = 6) (hc6 : C.card = 6)
    (hB : Connected B) (ha : Connected A) (hc : Connected C)
    (hab : ¬ Congruent A B) (hcb : ¬ Congruent C B)
    (hb3 : AtLeast U B 3)
    (ha3 : AtLeast (insert p U) A 3) (hc3 : AtLeast (insert p U) C 3)
    (hpair : ∀ V : Shape, Connected V → V.card = 12 → AtLeast V B 2 →
      AtLeast V A 2 → AtLeast V C 2 → False)
    (htriple : ∀ (U : Shape) (p : Point), Connected U → U.card = 18 →
      p ∈ H19Scan.boundary U → AtLeast U B 3 → AtLeast U A 2 → AtLeast U C 2 →
      AtLeast (insert p U) A 3 → AtLeast (insert p U) C 3 → False) : False := by
  have ha2 : AtLeast U A 2 := pack_remove_one ha3
  have hc2 : AtLeast U C 2 := pack_remove_one hc3
  have hUconn := connected_core_of_no_double_tiling hUcard hB6 ha6 hc6 hB ha hc
    hab hcb hb3 ha2 hc2 hpair
  have hpb := filler_in_boundary (connected_nonempty hUconn) hp hF
  exact htriple U p hUconn hUcard hpb hb3 ha2 hc2 ha3 hc3

#print axioms pack_remove_one
#print axioms connected_core_of_no_double_tiling
#print axioms exclude_insert_of_core_checks
end F17.H19GraphCore

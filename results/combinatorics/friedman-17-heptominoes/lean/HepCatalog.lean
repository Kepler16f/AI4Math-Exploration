import Bridge

/-!
# The complete catalogue of seven-cell free polyominoes

Start with the proven rooted growth enumeration from `ShapeCoverage`, at six
insertions after the origin singleton. Normalize under the eight grid
orientations and translation. The general coverage theorem is structural: any
connected seven-cell set can be translated to a rooted connected set and has
a representative in the growth enumeration. The finite check certifies that
the resulting entries are 108 distinct free types and verifies the entries'
coordinates and connectivity. No claim about minima is made here.
-/

namespace F17.HepCatalog

open Friedman17.Witness
open F17.ShapeCoverage (rooted key translateOrigin translateOrigin_injective translate_adj
  rooted_of_connected rooted_complete normalization_provenance neighbors)
open F17.Bridge (connected_as_paths neighbor_iff normalized_list_congruent
  congruent_transitive congruent_symmetry)

/-- The normalized, ordered coordinate lists of the generated catalogue,
represented with the same orientation convention as the hexomino catalogue. -/
def catalogLists : List (List Point) :=
  ((rooted 6).map key).dedup

/-- The seven-cell catalogue as finite sets, compatible with `Witness`. -/
def catalog : List Shape :=
  catalogLists.map List.toFinset

/-- General bridge: a connected `n+1` cell set is congruent to a member of
the rooted enumeration after `n` insertions. -/
theorem congruent_rooted {P : Shape} {n : ℕ} (hp : Connected P)
    (hc : P.card = n+1) : ∃ s ∈ rooted n, Congruent P s.toFinset := by
  obtain ⟨o,ho⟩ := (connected_as_paths P).mp hp
  let A := P.image (translateOrigin o)
  have hAc : A.card = n + 1 :=
    (Finset.card_image_of_injective _ (translateOrigin_injective _)).trans hc
  have hO : translateOrigin o o = (0,0) := by simp [translateOrigin]
  have hA : Assembly.ConnectedTo A (fun a b => b ∈ neighbors a) (0,0) := by
    refine ⟨hO ▸ Finset.mem_image_of_mem _ ho.1, ?_⟩
    intro b hb
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hb
    have path := ho.2 a ha
    have hlift : ∀ {x y}, Assembly.Within P Adj x y →
        Assembly.Within A (fun a b => b ∈ neighbors a)
          (translateOrigin o x) (translateOrigin o y) :=
      fun h => ⟨Finset.mem_image_of_mem _ h.1, Finset.mem_image_of_mem _ h.2.1,
        translate_adj _ (neighbor_iff.mpr h.2.2)⟩
    have he := Relation.ReflTransGen.lift (translateOrigin o) (fun _ _ e => hlift e) path
    rwa [hO] at he
  obtain ⟨d,hd⟩ := rooted_of_connected hA
  have hdn : d = n := by
    have hh := hd.card
    omega
  subst d
  obtain ⟨s,hs,he⟩ := rooted_complete hd
  refine ⟨s,hs,unitO,(-o.1,-o.2),?_⟩
  rw [he]
  have hf : (fun p => shift (-o.1,-o.2) (rot unitO p)) = translateOrigin o := by
    funext p
    rw [rot_unit]
    apply Prod.ext <;> simp [shift, translateOrigin, sub_eq_add_neg, add_comm]
  simp only [act, hf]
  rfl

/-- Every connected seven-cell shape has a congruent catalogue entry.
This coverage implication does not require the native finite audit. -/
theorem all_heptominoes_in_catalog {P : Shape} (hp : Connected P) (hc : P.card = 7) :
    ∃ Q ∈ catalog, Congruent P Q := by
  obtain ⟨s,hs,hPs⟩ := congruent_rooted (n := 6) hp hc
  have hkey : key s ∈ catalogLists :=
    List.mem_dedup.mpr (List.mem_map.mpr ⟨s,hs,rfl⟩)
  refine ⟨(key s).toFinset, List.mem_map.mpr ⟨key s,hkey,rfl⟩, ?_⟩
  obtain ⟨g,hg,he⟩ := normalization_provenance s
  have hsqm := normalized_list_congruent s hg
  rw [he] at hsqm
  exact congruent_transitive hPs hsqm

/-- Conditions on a materialized catalogue entry, using the independent
D4 invariant and flood-connectivity code in `Witness`. -/
def EntryData (Q : Shape) : Prop :=
  connectedCheck Q = true ∧ Q.card = 7 ∧ boundingMin Q = (0,0) ∧
    ∀ p ∈ Q, 0 ≤ p.1 ∧ p.1 ≤ 6 ∧ 0 ≤ p.2 ∧ p.2 ≤ 6

instance (Q : Shape) : Decidable (EntryData Q) := by
  unfold EntryData
  infer_instance

private theorem catalogue_audit :
    catalog.length = 108 ∧ (catalog.map shapeKey).Nodup ∧
      (catalog.all fun Q => decide (EntryData Q)) = true := by
  native_decide

theorem catalog_length : catalog.length = 108 := catalogue_audit.1

/-- Distinct positions in the catalogue have distinct complete D4 keys. -/
theorem catalog_distinct : (catalog.map shapeKey).Nodup := catalogue_audit.2.1

theorem catalog_entry_data {Q : Shape} (hQ : Q ∈ catalog) : EntryData Q :=
  of_decide_eq_true ((List.all_eq_true.mp catalogue_audit.2.2) Q hQ)

theorem catalog_entries {Q : Shape} (hQ : Q ∈ catalog) :
    Connected Q ∧ Q.card = 7 ∧ boundingMin Q = (0,0) := by
  obtain ⟨h1,h2,h3,_⟩ := catalog_entry_data hQ
  exact ⟨connectedCheck_sound h1, h2, h3⟩

theorem catalog_entry_fits_six {Q : Shape} (hQ : Q ∈ catalog) :
    ∀ p ∈ Q, 0 ≤ p.1 ∧ p.1 ≤ 6 ∧ 0 ≤ p.2 ∧ p.2 ≤ 6 :=
  (catalog_entry_data hQ).2.2.2

theorem congruent_entries_eq {Q R : Shape} (hQ : Q ∈ catalog) (hR : R ∈ catalog)
    (h : Congruent Q R) : Q = R := by
  have he := (shapeKey_congruent (connected_nonempty (catalog_entries hQ).1)).mp h
  exact List.inj_on_of_nodup_map catalog_distinct hQ hR he

/-- Existence and uniqueness of the representative, at the level of the
mathematical congruence relation rather than a comparison of raw lists. -/
theorem unique_heptomino_representative {P : Shape} (hp : Connected P) (hc : P.card = 7) :
    ∃! Q : Shape, Q ∈ catalog ∧ Congruent P Q := by
  obtain ⟨Q,hQ,hPQ⟩ := all_heptominoes_in_catalog hp hc
  refine ⟨Q, ⟨hQ,hPQ⟩, ?_⟩
  intro R hR
  exact congruent_entries_eq hR.1 hQ (congruent_transitive (congruent_symmetry hR.2) hPQ)

/-- The free catalogue for any positive area, using the same rooted
enumeration and normalization as the seven-cell catalogue. -/
def catalogFor (k : ℕ) : List Shape :=
  (((rooted (k-1)).map key).dedup).map List.toFinset

theorem all_connected_in_catalogFor {P : Shape} {k : ℕ}
    (hp : Connected P) (hc : P.card = k) : ∃ Q ∈ catalogFor k, Congruent P Q := by
  have hpos : 0 < k := hc ▸ Finset.card_pos.mpr (connected_nonempty hp)
  have he : k - 1 + 1 = k := by omega
  obtain ⟨s,hs,hPs⟩ := congruent_rooted (n := k-1) hp (by rw [he]; exact hc)
  have hkey : key s ∈ ((rooted (k-1)).map key).dedup :=
    List.mem_dedup.mpr (List.mem_map.mpr ⟨s,hs,rfl⟩)
  refine ⟨(key s).toFinset, List.mem_map.mpr ⟨key s,hkey,rfl⟩, ?_⟩
  obtain ⟨g,hg,hgkey⟩ := normalization_provenance s
  have hskey := normalized_list_congruent s hg
  rw [hgkey] at hskey
  exact congruent_transitive hPs hskey

/-- Concatenate the six positive areas below seven. -/
def smallCatalog : List Shape :=
  (List.range 6).flatMap fun i => catalogFor (i+1)

theorem all_smaller_in_smallCatalog {P : Shape} (hp : Connected P)
    (hc : P.card ≤ 6) : ∃ Q ∈ smallCatalog, Congruent P Q := by
  have hpos : 0 < P.card := Finset.card_pos.mpr (connected_nonempty hp)
  obtain ⟨Q,hQ,hPQ⟩ := all_connected_in_catalogFor hp rfl
  refine ⟨Q, List.mem_flatMap.mpr ⟨P.card-1, List.mem_range.mpr (by omega), ?_⟩, hPQ⟩
  rwa [show P.card - 1 + 1 = P.card by omega]

private def EntryOfSize (k : ℕ) (Q : Shape) : Prop :=
  connectedCheck Q = true ∧ Q.card = k ∧ boundingMin Q = (0,0)

private instance (k : ℕ) (Q : Shape) : Decidable (EntryOfSize k Q) := by
  unfold EntryOfSize
  infer_instance

private theorem small_catalogue_audit :
    smallCatalog.length = 56 ∧ (smallCatalog.map shapeKey).Nodup ∧
      ((List.range 6).all fun i =>
        (catalogFor (i+1)).all fun Q => decide (EntryOfSize (i+1) Q)) = true := by
  native_decide

theorem smallCatalog_length : smallCatalog.length = 56 := small_catalogue_audit.1

theorem smallCatalog_distinct : (smallCatalog.map shapeKey).Nodup :=
  small_catalogue_audit.2.1

theorem catalogFor_entries_of_small {k : ℕ} {Q : Shape}
    (hk0 : 0 < k) (hk6 : k ≤ 6) (hQ : Q ∈ catalogFor k) :
    Connected Q ∧ Q.card = k ∧ boundingMin Q = (0,0) := by
  have hidx : k-1 ∈ List.range 6 := List.mem_range.mpr (by omega)
  have hSize := (List.all_eq_true.mp small_catalogue_audit.2.2) (k-1) hidx
  rw [show k-1+1 = k by omega] at hSize
  have hQData : EntryOfSize k Q := of_decide_eq_true ((List.all_eq_true.mp hSize) Q hQ)
  exact ⟨connectedCheck_sound hQData.1, hQData.2⟩

theorem smallCatalog_entries {Q : Shape} (hQ : Q ∈ smallCatalog) :
    Connected Q ∧ 1 ≤ Q.card ∧ Q.card ≤ 6 ∧ boundingMin Q = (0,0) := by
  obtain ⟨i,hi,hQi⟩ := List.mem_flatMap.mp hQ
  have hi6 := List.mem_range.mp hi
  obtain ⟨hQconn,hQcard,hQmin⟩ :=
    catalogFor_entries_of_small (by omega) (by omega) hQi
  exact ⟨hQconn, by omega, by omega, hQmin⟩

end F17.HepCatalog

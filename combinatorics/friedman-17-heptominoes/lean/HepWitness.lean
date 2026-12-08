import Bridge

/-!
# Four identifying heptomino frames for Friedman #17

The coordinate lists were checked against the illustrated targets and the explicit frame data. Coordinates are
zero-based, x increasing to the right and y increasing down. Each theorem uses
the previously proved soundness of Witness.check against *all* finite connected
rivals, including rivals whose areas are different from seven.
-/

namespace Friedman17.HepWitness

open Friedman17.Witness

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Sicherman t7-31 target and frame. -/
def w31 : Record :=
  ⟨fromPoints [(0,0), (0,1), (0,2), (1,2), (1,3), (2,2), (3,2)],
    fromPoints [(0,4), (0,7), (1,0), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (2,3), (2,8), (3,3), (3,8), (4,3), (4,4), (4,5), (5,5), (5,6), (6,5), (7,5)], 2, 22⟩

theorem w31_heptomino : w31.target.card = 7 := by decide

theorem w31_verified : Verified w31 := by
  change w31.frame.card = 22 ∧ Distinguishing w31.frame w31.target 2
  exact ⟨by decide, check_sound (by native_decide)⟩

/-- Sicherman t7-86 target and frame. -/
def w86 : Record :=
  ⟨fromPoints [(0,0), (0,1), (1,1), (2,1), (3,1), (4,0), (4,1)],
    fromPoints [(0,0), (0,1), (1,0), (2,0), (3,0), (4,0), (4,1), (4,2), (5,2), (6,2), (7,2), (8,2), (8,3), (9,3), (10,3), (11,3), (12,2), (12,3)], 2, 18⟩

theorem w86_heptomino : w86.target.card = 7 := by decide

theorem w86_verified : Verified w86 := by
  change w86.frame.card = 18 ∧ Distinguishing w86.frame w86.target 2
  exact ⟨by decide, check_sound (by native_decide)⟩

/-- Sicherman t7-107 target and frame. -/
def w107 : Record :=
  ⟨fromPoints [(0,1), (1,0), (1,1), (1,2), (1,3), (2,1), (3,1)],
    fromPoints [(0,3), (0,4), (0,5), (1,1), (1,4), (1,7), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6), (2,7), (2,8), (2,9), (3,0), (3,1), (3,2), (3,4), (3,7), (4,1), (4,7)], 2, 22⟩

theorem w107_heptomino : w107.target.card = 7 := by decide

theorem w107_verified : Verified w107 := by
  change w107.frame.card = 22 ∧ Distinguishing w107.frame w107.target 2
  exact ⟨by decide, check_sound (by native_decide)⟩

/-- Kaplan Figure 1 (holed) target and frame. -/
def wKaplan : Record :=
  ⟨fromPoints [(0,0), (0,1), (1,0), (1,2), (2,0), (2,1), (2,2)],
    fromPoints [(0,4), (0,5), (0,6), (1,4), (1,6), (2,0), (2,1), (2,3), (2,4), (2,6), (3,0), (3,2), (3,3), (3,5), (4,0), (4,1), (4,2), (4,3), (4,4), (4,5)], 2, 20⟩

theorem wKaplan_heptomino : wKaplan.target.card = 7 := by decide

theorem wKaplan_verified : Verified wKaplan := by
  change wKaplan.frame.card = 20 ∧ Distinguishing wKaplan.frame wKaplan.target 2
  exact ⟨by decide, check_sound (by native_decide)⟩

def records : List Record := [w31, w86, w107, wKaplan]

theorem records_length : records.length = 4 := rfl

theorem record_metadata :
    records.map (fun r => (r.area, r.count)) = [(22, 2), (18, 2), (22, 2), (20, 2)] := rfl

theorem distinct_d4_record_keys : (records.map fun r => shapeKey r.target).Nodup := by
  native_decide

theorem all_records_verified (w : Record) (hw : w ∈ records) :
    w.target.card = 7 ∧ Verified w := by
  simp only [records, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · exact ⟨w31_heptomino, w31_verified⟩
  · exact ⟨w86_heptomino, w86_verified⟩
  · exact ⟨w107_heptomino, w107_verified⟩
  · exact ⟨wKaplan_heptomino, wKaplan_verified⟩

theorem distinct_up_to_congruence :
    records.Pairwise (fun (a b : Record) => ¬ Witness.Congruent a.target b.target) := by
  have h := List.pairwise_map.mp (show
    ((records.map fun r => shapeKey r.target).Pairwise (· ≠ ·))
    from distinct_d4_record_keys)
  apply h.imp_of_mem
  intro a b ha _ hnab hc
  exact hnab ((shapeKey_congruent (connected_nonempty (all_records_verified a ha).2.2.2.1)).mp hc)


/-- If a positive count distinguishes a heptomino, it is at least two and a
six-cell connected deletion must pack at least one more copy. -/
theorem heptomino_lower_bound {F P : Shape} {k : ℕ}
    (h : Distinguishing F P k) (hk : 0 < k) (hPcard : P.card = 7) :
    2 ≤ k ∧ (k+1) * 6 ≤ F.card := by
  obtain ⟨hF, hP, hE, hU⟩ := h
  have h' : F17.Lower.Distinguishes F17.Bridge.Legal
      (F17.Deletion.IsConnected (adj := Adj)) F P k := by
    refine ⟨(F17.Bridge.connected_as_paths F).mp hF,
      (F17.Bridge.connected_as_paths P).mp hP, hk,
      (F17.Bridge.exact_equiv (connected_nonempty hP)).mp hE, ?_⟩
    intro Q hQ he
    have hQc := (F17.Bridge.connected_as_paths Q).mpr hQ
    exact F17.Bridge.congruence_equiv.mpr (F17.Bridge.congruent_symmetry
      (hU Q hQc ((F17.Bridge.exact_equiv (connected_nonempty hQc)).mpr he)))
  obtain ⟨hkm, harea⟩ := F17.Deletion.distinguishing_lower_bound F17.Bridge.legal_id
    (by omega : 3 ≤ P.card) h'
  have hdeletion := (le_max_right (k * P.card) ((k+1)*(P.card-1))).trans harea
  exact ⟨hkm, by simpa [hPcard] using hdeletion⟩

theorem heptomino_area_ge_eighteen {F P : Shape} {k : ℕ}
    (h : Distinguishing F P k) (hk : 0 < k) (hPcard : P.card = 7) :
    18 ≤ F.card := by
  obtain ⟨_,harea⟩ := heptomino_lower_bound h hk hPcard
  omega

/-- An attained minimum among connected frames at positive multiplicity. -/
def IsMinimumArea (P : Shape) (area : ℕ) : Prop :=
  (∃ F k, F.card = area ∧ 0 < k ∧ Distinguishing F P k) ∧
    ∀ F k, 0 < k → Distinguishing F P k → area ≤ F.card

/-- Exact minimum for the wide U-shaped seven-cell target. -/
theorem w86_exact_minimum : IsMinimumArea w86.target 18 := by
  refine ⟨⟨w86.frame, 2, w86_verified.1, by decide, w86_verified.2⟩, ?_⟩
  intro F k hk h
  exact heptomino_area_ge_eighteen h hk w86_heptomino

#print axioms heptomino_area_ge_eighteen
#print axioms w86_exact_minimum

#print axioms all_records_verified
#print axioms distinct_d4_record_keys

end Friedman17.HepWitness

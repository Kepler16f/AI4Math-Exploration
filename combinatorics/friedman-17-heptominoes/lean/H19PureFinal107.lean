import H19PureBridge
import NumberPurePack
import H19Geo
import H19Transport

/-! The independent lightweight native evaluation, the complete donor
enumeration, and the geometric packing specification jointly prove
the unconditional t7-107 minimum-area theorem. -/
namespace F17.H19PureFinal107

open Friedman17.Witness Friedman17.HepWitness H19Parity
open H19PureBridge H19Transport

set_option maxRecDepth 10000
set_option maxHeartbeats 0

private theorem target_eq : NumberPure.p107.toFinset = w107.target := by decide

private theorem anchored_donor_card : NumberPure.d107.toFinset.card = 6 := by decide

private theorem anchored_donor_congruent : Congruent NumberPure.d107.toFinset r107 := by
  apply (shapeKey_congruent (by decide)).mpr
  decide

private theorem second_donor_congruent : Congruent NumberPure.u107.toFinset q107 := by
  apply (shapeKey_congruent (by decide)).mpr
  decide

private theorem exact2_sound {f q : NumberPure.S} (hne : q.toFinset.Nonempty)
    (h : NumberPure.exact2 f q = true) : ExactPack f.toFinset q.toFinset 2 := by
  rw [NumberPure.exact2, Bool.and_eq_true] at h
  refine ⟨(NumberPurePack.has_iff hne).mp h.1, ?_⟩
  intro hn
  have he := (NumberPurePack.has_iff hne).mpr hn
  rw [he] at h
  exact Bool.noConfusion h.2

private theorem source_to_congruent {F P Q : Shape} {k : ℕ}
    (h : Congruent Q P) (hP : AtLeast F P k) : AtLeast F Q k := by
  obtain ⟨S,hc,hd,hpos⟩ := hP
  exact ⟨S,hc,hd,fun Z hz => ⟨(hpos Z hz).1,congruent_transitive h (hpos Z hz).2⟩⟩

theorem no_distinguishing_107_area19 {F : Shape} {k : ℕ}
    (h : Distinguishing F w107.target k) (hk : 0 < k) (ha : F.card = 19) : False := by
  have hk2 := H19Probe.count_two_of_area_le_nineteen h hk w107_heptomino ha.le
  subst k
  have hr : AtLeast F r107 3 := H19Probe.donor_has_three h hk w107_heptomino
    (show r107 ⊆ w107.target by exact Finset.erase_subset _ _)
    (connectedCheck_sound (F := r107) (by decide)) (by decide)
  have hq : AtLeast F q107 3 := H19Probe.donor_has_three h hk w107_heptomino
    (show q107 ⊆ w107.target by exact Finset.erase_subset _ _)
    (connectedCheck_sound (F := q107) (by decide)) (by decide)
  obtain ⟨g,hg,hfg⟩ := pure_candidate_of_three_donors anchored_donor_card h.1 ha
    (source_to_congruent anchored_donor_congruent hr)
  have hG := distinguishing_frame_congruent hfg h
  have hqg := (atleast_frame_congruent hfg).mp hq
  have hqg' : AtLeast g.toFinset NumberPure.u107.toFinset 3 :=
    source_to_congruent second_donor_congruent hqg
  have hpg : AtLeast g.toFinset NumberPure.p107.toFinset 2 := target_eq.symm ▸ hG.2.2.1.1
  have hu : NumberPure.has g NumberPure.u107 3 = true :=
    (NumberPurePack.has_iff (by decide)).mpr hqg'
  have hp : NumberPure.has g NumberPure.p107 2 = true :=
    (NumberPurePack.has_iff (by decide)).mpr hpg
  have hh := List.all_eq_true.mp NumberPure.replay107.2 g hg
  have hblock : (NumberPure.exact2 g NumberPure.v31 = true ∨
      NumberPure.exact2 g NumberPure.i5 = true) ∨ NumberPure.exact2 g NumberPure.s4 = true := by
    simpa [NumberPure.pass107, hp, hu, Bool.or_eq_true] using hh
  have aux {q : NumberPure.S} (hqConn : Connected q.toFinset) (hsmall : q.toFinset.card ≠ 7)
      (hqExact : NumberPure.exact2 g q = true) : False := by
    have hExact := exact2_sound (connected_nonempty hqConn) hqExact
    have hc := congruent_card (hG.2.2.2 q.toFinset hqConn hExact)
    rw [w107_heptomino] at hc
    exact hsmall hc.symm
  rcases hblock with (he|he)|he
  · exact aux (q := NumberPure.v31) (connectedCheck_sound (by decide)) (by decide) he
  · exact aux (q := NumberPure.i5) (connectedCheck_sound (by decide)) (by decide) he
  · exact aux (q := NumberPure.s4) (connectedCheck_sound (by decide)) (by decide) he

theorem exact107 : IsMinimumArea w107.target 20 := by
  refine ⟨⟨w107_20.frame,2,w107_20_verified.1,by decide,w107_20_verified.2⟩,?_⟩
  intro F k hk h
  by_contra! hlt
  have hlow := t7_107_ge_nineteen h hk
  exact no_distinguishing_107_area19 h hk (by omega)

#print axioms exact107
end F17.H19PureFinal107

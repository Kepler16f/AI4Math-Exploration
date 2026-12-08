import H19GraphCore
import H19PureCore
import H19PureBoundary
import NumberPurePack
import H19T31
import H19Transport

namespace F17.H19GraphFinal
open Friedman17.Witness Friedman17.HepWitness
open H19Parity H19T31 H19Transport H19GraphCore

set_option maxHeartbeats 0
set_option maxRecDepth 20000

private theorem eqD : NumberPure.d31.toFinset = r31 := by decide

private theorem congruA : Congruent NumberPure.u31.toFinset third31 := by
  apply (shapeKey_congruent (by decide)).mpr
  decide

private theorem congruC : Congruent NumberPure.v31.toFinset q31 := by
  apply (shapeKey_congruent (by decide)).mpr
  decide

private theorem target_transport {F P Q : Shape} {k : ℕ}
    (h : Congruent Q P) (hp : AtLeast F P k) : AtLeast F Q k :=
  HepAssembly.atleast_transport (Bridge.congruent_symmetry h) hp

private theorem exclude_defect {P Q : Shape} (hp : defect P = 0) (hq : defect Q ≠ 0) :
    ¬ Congruent P Q := by
  rintro ⟨o,t,rfl⟩
  apply hq
  rw [← Bridge.image_motion, defect_motion, hp, mul_zero]

private theorem pure_has_of {U P : Shape} {G q : NumberPure.S} {k : Nat}
    (hu : Congruent U G.toFinset) (ht : Congruent q.toFinset P)
    (hn : q.toFinset.Nonempty) (h : AtLeast U P k) : NumberPure.has G q k = true :=
  (NumberPurePack.has_iff hn).mpr (target_transport ht ((atleast_frame_congruent hu).mp h))

/-- Soundness of the stored compact test at size 12. -/
theorem pair_branch (U : Shape) (hU : Connected U) (hu12 : U.card = 12)
    (hb : AtLeast U r31 2) (ha : AtLeast U third31 2) (hc : AtLeast U q31 2) : False := by
  have hb' : AtLeast U NumberPure.d31.toFinset 2 := by rwa [eqD]
  obtain ⟨G,hG,hUG⟩ := H19PureCore.pure_candidate_two_donors
    (d := NumberPure.d31) (by decide) hU hu12 hb'
  have ha' := pure_has_of hUG congruA (by decide) ha
  have hc' := pure_has_of hUG congruC (by decide) hc
  have e := List.all_eq_true.mp NumberPure.replay31cores.2.1 G hG
  simp [ha',hc'] at e

private theorem boundary_sound {U : Shape} {p : Point} (hp : p ∈ H19Scan.boundary U) :
    p ∉ U ∧ ∃ x ∈ U, Adj x p := by
  unfold H19Scan.boundary at hp
  rw [H19Scan.mem_hashDedup] at hp
  obtain ⟨hd,hn⟩ := List.mem_filter.mp hp
  obtain ⟨x,hx,hadj⟩ := List.mem_flatMap.mp hd
  exact ⟨by simpa using hn, x, H19Scan.sorted_mem.mp hx, H19Scan.neighbor_iff.mp hadj⟩

/-- Soundness of the stored compact test at size 18 with one boundary cell. -/
theorem triple_branch (U : Shape) (p : Point) (hU : Connected U) (hu18 : U.card = 18)
    (hp : p ∈ H19Scan.boundary U) (hb : AtLeast U r31 3)
    (ha : AtLeast U third31 2) (hc : AtLeast U q31 2)
    (ha3 : AtLeast (insert p U) third31 3)
    (hc3 : AtLeast (insert p U) q31 3) : False := by
  have hb' : AtLeast U NumberPure.d31.toFinset 3 := by rwa [eqD]
  obtain ⟨G,hG,hUG⟩ := H19PureCore.pure_candidate_three_donor_core
    (d := NumberPure.d31) (by decide) hU hu18 hb'
  have ha' := pure_has_of hUG congruA (by decide) ha
  have hc' := pure_has_of hUG congruC (by decide) hc
  have e := List.all_eq_true.mp NumberPure.replay31cores.2.2.2 G hG
  have e' : (NumberPure.edgeBound G).all (fun q => NumberPure.pass31 (q::G)) = true := by
    simpa [NumberPure.candidates31Core,ha',hc'] using e
  obtain ⟨hpnot,x,hx,hxadj⟩ := boundary_sound hp
  obtain ⟨o,t,hGact⟩ := hUG
  let q := shift t (rot o p)
  let y := shift t (rot o x)
  have hqnot : q ∉ G.toFinset := by
    rw [← hGact]
    intro hq
    obtain ⟨z,hz,he⟩ := Finset.mem_image.mp hq
    have ez : z = p := acting_injective o t he
    exact hpnot (ez ▸ hz)
  have hy : y ∈ G.toFinset := by
    rw [← hGact]
    exact Finset.mem_image_of_mem _ hx
  have hq : q ∈ NumberPure.edgeBound G := H19PureBoundary.mem_edgeBound.mpr
    ⟨hqnot,y,hy,acting_adj o t hxadj⟩
  have hframe : Congruent (insert p U) (q::G).toFinset := by
    refine ⟨o,t,?_⟩
    rw [List.toFinset_cons]
    change act o t (insert p U) = insert q G.toFinset
    rw [show act o t (insert p U) = insert q (act o t U) by
         simp only [act,Finset.image_insert,q],hGact]
  have pa := pure_has_of hframe congruA (by decide) ha3
  have pc := pure_has_of hframe congruC (by decide) hc3
  have ee := List.all_eq_true.mp e' q hq
  simp [NumberPure.pass31,pa,pc] at ee

theorem no_distinguishing_31_area19 {F : Shape} {k : ℕ}
    (h : Distinguishing F w31.target k) (hk : 0 < k) (harea : F.card = 19) : False := by
  have ha := H19Probe.donor_has_three h hk w31_heptomino
    (show third31 ⊆ w31.target by exact Finset.erase_subset _ _)
    (connectedCheck_sound (F := third31) (by decide)) (by decide)
  have hb := H19Probe.donor_has_three h hk w31_heptomino
    (show r31 ⊆ w31.target by exact Finset.erase_subset _ _)
    (connectedCheck_sound (F := r31) (by decide)) (by decide)
  have hc := H19Probe.donor_has_three h hk w31_heptomino
    (show q31 ⊆ w31.target by exact Finset.erase_subset _ _)
    (connectedCheck_sound (F := q31) (by decide)) (by decide)
  obtain ⟨T,p,hT,hdis,hfit,hp,hcover⟩ := H19Transport.one_filler
    harea (show r31.card = 6 by decide) hb
  let U := T.biUnion id
  have hUcard : U.card = 18 := by
    have he := congrArg Finset.card hcover
    rw [Finset.card_insert_of_not_mem hp,harea] at he
    change (T.biUnion id).card = 18
    omega
  have hUb : AtLeast U r31 3 := ⟨T,hT,hdis,fun Q hQ =>
    ⟨fun _ h => Finset.mem_biUnion.mpr ⟨Q,hQ,h⟩,(hfit Q hQ).2⟩⟩
  have hconn' : Connected (insert p U) := by simpa only [U,hcover] using h.1
  have ha' : AtLeast (insert p U) third31 3 := by simpa only [U,hcover] using ha
  have hc' : AtLeast (insert p U) q31 3 := by simpa only [U,hcover] using hc
  exact exclude_insert_of_core_checks hconn' hUcard hp
    (by decide) (by decide) (by decide) (connectedCheck_sound (by decide))
    (connectedCheck_sound (by decide)) (connectedCheck_sound (by decide))
    (exclude_defect (by decide) (by decide)) (exclude_defect (by decide) (by decide))
    hUb ha' hc' pair_branch triple_branch

theorem exact31 : IsMinimumArea w31.target 20 := by
  refine ⟨⟨w31_20.frame,2,w31_20_verified.1,by decide,w31_20_verified.2⟩,?_⟩
  intro F k hk h
  by_contra! hh
  have hlow := t7_31_ge_nineteen h hk
  exact no_distinguishing_31_area19 h hk (by omega)

#print axioms exact31
end F17.H19GraphFinal

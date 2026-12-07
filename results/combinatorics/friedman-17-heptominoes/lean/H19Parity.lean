import HepWitness
import Mathlib

namespace F17.H19Parity

open Friedman17.Witness Friedman17.HepWitness
open scoped BigOperators

def color (p : Point) : ℤ :=
  if (p.1 + p.2) % 2 = 0 then 1 else -1

def defect (P : Shape) : ℤ := ∑ x ∈ P, color x

theorem parity_rot (a : Orient) (p : Point) :
    ((rot a p).1 + (rot a p).2) % 2 = (p.1 + p.2) % 2 := by
  rcases a with ⟨i,j,k⟩
  rcases p with ⟨x,y⟩
  cases i <;> cases j <;> cases k <;>
    simp [rot,diag] <;> omega

theorem color_move (a : Orient) (t p : Point) :
    color (shift t (rot a p)) = color t * color p := by
  have hp := parity_rot a p
  unfold color
  simp only [shift,Prod.fst,Prod.snd]
  split_ifs <;> omega

theorem defect_motion (a : Orient) (t : Point) (P : Shape) :
    defect (P.map (Bridge.motion a t).toEmbedding) = color t * defect P := by
  unfold defect
  rw [Finset.sum_map,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun x _ => color_move a t x)

theorem lower_model {F P : Shape} {n : ℕ} (h : Distinguishing F P n) (hn : 0 < n) :
    Lower.Distinguishes Bridge.Legal (Deletion.IsConnected (adj := Adj)) F P n := by
  obtain ⟨hF,hP,hE,hUnique⟩ := h
  refine ⟨(Bridge.connected_as_paths F).mp hF,(Bridge.connected_as_paths P).mp hP,hn,
    (Bridge.exact_equiv (connected_nonempty hP)).mp hE,?_⟩
  intro Q hQ hExact
  have hQ' := (Bridge.connected_as_paths Q).mpr hQ
  exact Bridge.congruence_equiv.mpr (Bridge.congruent_symmetry
    (hUnique Q hQ' ((Bridge.exact_equiv (connected_nonempty hQ')).mpr hExact)))

theorem occupied_defect {F Q : Shape} {n : ℕ} (p : Lower.Packing Bridge.Legal F Q n) :
    defect p.occupied = ∑ i : Fin n, defect (Q.map (p.motion i).toEmbedding) := by
  classical
  unfold defect Lower.Packing.occupied
  rw [Finset.sum_biUnion]
  intro i _ j _ hne
  exact p.separated hne

theorem defect_copy_zero {F Q : Shape} {n : ℕ} (p : Lower.Packing Bridge.Legal F Q n)
    (h : defect Q = 0) (i : Fin n) :
    defect (Q.map (p.motion i).toEmbedding) = 0 := by
  obtain ⟨a,t,ht⟩ := p.legal i
  rw [ht,defect_motion,h,mul_zero]

theorem defect_copy_two {F Q : Shape} {n : ℕ} (p : Lower.Packing Bridge.Legal F Q n)
    (h : defect Q = 2 ∨ defect Q = -2) (i : Fin n) :
    defect (Q.map (p.motion i).toEmbedding) % 4 = 2 := by
  obtain ⟨a,t,ht⟩ := p.legal i
  rw [ht, defect_motion]
  rcases h with h|h <;> rw [h] <;> unfold color <;> split <;> decide

/-- A positive distinguishing count cannot use an 18-cell frame when two
connected six-cell deletions have respectively checkerboard defect zero and ±2. -/
theorem exclude_eighteen {F P Q R : Shape} {n : ℕ}
    (h : Distinguishing F P n) (hn : 0 < n) (hP : P.card = 7) (hF : F.card = 18)
    (hQ : Q ⊆ P) (hQc : Connected Q) (hQsize : Q.card = 6) (hQzero : defect Q = 0)
    (hR : R ⊆ P) (hRc : Connected R) (hRsize : R.card = 6)
    (hRtwo : defect R = 2 ∨ defect R = -2) : False := by
  have hm := lower_model h hn
  obtain ⟨p,hp⟩ := Lower.deletion_tiles_at_equality Bridge.legal_id hm
    (by omega) hQ ((Bridge.connected_as_paths _).mp hQc) (by omega) (by omega)
  obtain ⟨q,hq⟩ := Lower.deletion_tiles_at_equality Bridge.legal_id hm
    (by omega) hR ((Bridge.connected_as_paths _).mp hRc) (by omega) (by omega)
  have e0 := occupied_defect p
  have e2 := occupied_defect q
  rw [hp] at e0
  rw [hq] at e2
  simp only [defect_copy_zero p hQzero,Finset.sum_const_zero] at e0
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one] at e2
  have t0 := defect_copy_two q hRtwo 0
  have t1 := defect_copy_two q hRtwo 1
  have t2 := defect_copy_two q hRtwo 2
  change defect F = defect (R.map (q.motion 0).toEmbedding) +
    (defect (R.map (q.motion 1).toEmbedding) + defect (R.map (q.motion 2).toEmbedding)) at e2
  omega

def q31 := w31.target.erase (0,0)
def r31 := w31.target.erase (3,2)
def q107 := w107.target.erase (0,1)
def r107 := w107.target.erase (1,3)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem t7_31_ge_nineteen {F : Shape} {n : ℕ} (h : Distinguishing F w31.target n)
    (hn : 0 < n) : 19 ≤ F.card := by
  have ha := heptomino_area_ge_eighteen h hn w31_heptomino
  by_contra hh
  exact exclude_eighteen h hn w31_heptomino (by omega)
    (Finset.erase_subset _ _) (connectedCheck_sound (F := q31) (by decide)) (by decide) (by decide)
    (Finset.erase_subset _ _) (connectedCheck_sound (F := r31) (by decide)) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem t7_107_ge_nineteen {F : Shape} {n : ℕ} (h : Distinguishing F w107.target n)
    (hn : 0 < n) : 19 ≤ F.card := by
  have ha := heptomino_area_ge_eighteen h hn w107_heptomino
  by_contra hh
  exact exclude_eighteen h hn w107_heptomino (by omega)
    (Finset.erase_subset _ _) (connectedCheck_sound (F := q107) (by decide)) (by decide) (by decide)
    (Finset.erase_subset _ _) (connectedCheck_sound (F := r107) (by decide)) (by decide) (by decide)

#print axioms t7_31_ge_nineteen
#print axioms t7_107_ge_nineteen
end F17.H19Parity

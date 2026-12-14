import Erdos616Projective.FiveEmbedding
import Erdos616Projective.UpperFive

namespace Erdos616Projective.FiveExact
open FiveWitness FiveEmbedding
noncomputable local instance : DecidableEq Ambient := Classical.typeDecidableEq Ambient

private theorem comm16 : ∀ x y : Fin 16, x ^^^ y = y ^^^ x := by decide
private theorem comm4 : ∀ x y : Fin 4, x ^^^ y = y ^^^ x := by decide
private theorem assoc16 : ∀ x y z : Fin 16, (x ^^^ y) ^^^ z = x ^^^ (y ^^^ z) := by decide
private theorem assoc4 : ∀ x y z : Fin 4, (x ^^^ y) ^^^ z = x ^^^ (y ^^^ z) := by decide
private theorem self16 : ∀ x : Fin 16, x ^^^ x = 0 := by decide
private theorem self4 : ∀ x : Fin 4, x ^^^ x = 0 := by decide
private theorem zero16 : ∀ x : Fin 16, x ^^^ 0 = x := by decide
private theorem zero4 : ∀ x : Fin 4, x ^^^ 0 = x := by decide

def binary : Upper.Binary Ambient where
  zero := origin
  op := plus
  comm := fun _x _y => Prod.ext (comm16 _ _) (funext (fun _ => comm4 _ _))
  assoc := fun _x _y _z => Prod.ext (assoc16 _ _ _) (funext (fun _ => assoc4 _ _ _))
  op_self := fun _x => Prod.ext (self16 _) (funext (fun _ => self4 _))
  op_zero := fun _x => Prod.ext (zero16 _) (funext (fun _ => zero4 _))

theorem flat (a : Row) : Upper.Flat binary (listing a) := by
  have h := binary_space_size a
  exact ⟨h.2.1, (h.2.2 _).mpr (origin_mem a), fun hx hy =>
    (h.2.2 _).mpr (plus_mem a _ _ ((h.2.2 _).mp hx) ((h.2.2 _).mp hy))⟩

theorem mem_iff (a : Row) (v : Ambient) :
    v ∈ Upper.pts binary (listing a) ↔ pointOn a v := by
  rw [Upper.mem_pts binary (flat a), (binary_space_size a).2.2 v]
  exact and_comm

theorem admissible : Upper.Admissible binary listing 31 := by
  classical
  intro P z hP hz hc
  let rows := (List.finRange 15).filter (fun i => decide (P i))
  have hr : ∀ a : Row, a ∈ rows ↔ P a := by
    intro a
    simp [rows, List.mem_finRange]
  have hn : rows ≠ [] := by
    obtain ⟨a,ha⟩ := hP
    exact List.ne_nil_of_mem ((hr a).mpr ha)
  have hnd : rows.Nodup := (List.nodup_finRange 15).filter _
  obtain ⟨v,hv⟩ := projective_admissibility rows z hn hnd hz (by
    intro a ha u hu
    exact hc a ((hr a).mp ha) ((mem_iff a u).mpr hu))
  exact ⟨v, fun a ha => (mem_iff a v).mpr (hv a ((hr a).mpr ha))⟩

theorem sharpness_witness :
    (∀ a, Upper.Flat binary (listing a) ∧ (listing a).length = 32) ∧
    Upper.Admissible binary listing 31 ∧
    (∃ z : List Ambient, z.length = 3 ∧ Upper.Covers binary listing z) ∧
    (∀ z, Upper.Covers binary listing z → 3 ≤ z.length) := by
  refine ⟨fun a => ⟨flat a,(binary_space_size a).1⟩,admissible,?_,?_⟩
  · obtain ⟨z,hz,hc⟩ := projective_upper
    refine ⟨z,hz,fun a => ?_⟩
    obtain ⟨v,hv,hp⟩ := hc a
    exact ⟨v,hv,(mem_iff a v).mpr hp⟩
  · intro z hc
    apply Classical.byContradiction
    intro hn
    obtain ⟨a,ha⟩ := projective_lower z (by omega)
    obtain ⟨v,hv,hm⟩ := hc a
    exact ha v hv ((mem_iff a v).mp hm)

/-- Sharp universal bound and exact attainment in the same Lean model. -/
theorem exact_five :
    (∀ {V I : Type} [DecidableEq V] (B : Upper.Binary V) (F : I → List V),
      (∀ i, Upper.Flat B (F i)) → (∀ i, (F i).length = 32) →
      Upper.Admissible B F 31 → ∃ z : List V, z.Nodup ∧ Upper.Covers B F z ∧
        z.length ≤ 3) ∧
    (∀ z, Upper.Covers binary listing z → 3 ≤ z.length) := by
  exact ⟨fun B _ hf hs ha => Upper.upper5 B hf hs ha, sharpness_witness.2.2.2⟩

#print axioms sharpness_witness
#print axioms exact_five
end Erdos616Projective.FiveExact

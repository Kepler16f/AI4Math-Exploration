import Std

/-!
# Binary coordinate fibres for Erdős #616

This file proves the counting step once the independent witness coordinates
have been chosen. No relation between the affine shifts on different fibres
is assumed. The last theorem treats **all** choices of a fifth nonzero
normal distinct from the four basis normals, not just three representatives.

The linear-algebraic reduction to these coordinates is external to this file.
-/

namespace Erdos616Projective.Fibres

/-- All binary coordinate strings of length `h`. -/
def words : Nat → List (List Bool)
  | 0 => [[]]
  | h + 1 => (words h).map (false :: ·) ++ (words h).map (true :: ·)

theorem words_length (h : Nat) : (words h).length = 2^h := by
  induction h with
  | zero => rfl
  | succ h ih => simp [words, ih, Nat.pow_succ, Nat.mul_two]

theorem mem_words (x : List Bool) (h : Nat) : x ∈ words h ↔ x.length = h := by
  induction h generalizing x with
  | zero => simp [words]
  | succ h ih =>
    cases x with
    | nil => simp [words]
    | cons b xs => cases b <;> simp [words, ih]

theorem words_nodup (h : Nat) : (words h).Nodup := by
  induction h with
  | zero => simp [words]
  | succ h ih =>
    rw [words, List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · simpa only [List.Nodup, List.pairwise_map, ne_eq, List.cons.injEq,
        true_and] using ih
    · simpa only [List.Nodup, List.pairwise_map, ne_eq, List.cons.injEq,
        true_and] using ih
    · intro a ha b hb
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb
      simp

/-- `none` means that the corresponding space misses the fibre.
`some b` means that it contains exactly the points with coordinate `b`.
The predicate is true if at least one of these conditions hits the point. -/
def hit : List (Option Bool) → List Bool → Bool
  | [], _ => false
  | _ :: _, [] => false
  | c :: cs, b :: bs => (c == some b) || hit cs bs

/-- Number of spaces whose projections contain the quotient vector. -/
def degree (cs : List (Option Bool)) : Nat := cs.countP Option.isSome

/-- Count of the uncovered part of the fibre, for arbitrary affine shifts. -/
theorem count_misses (cs : List (Option Bool)) :
    (words cs.length).countP (fun x => !(hit cs x)) = 2^(cs.length - degree cs) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have hd : degree cs ≤ cs.length := List.countP_le_length
    have he : cs.length + 1 - degree cs = cs.length - degree cs + 1 := by omega
    rw [List.length_cons, words, List.countP_append, List.countP_map, List.countP_map]
    cases c with
    | none =>
      have hx : degree (none :: cs) = degree cs := by simp [degree]
      simp only [Function.comp_def, hit, Bool.false_or, hx, he, Nat.pow_succ,
        Nat.mul_two, show (none == some true) = false from rfl,
        show (none == some false) = false from rfl, ih]
    | some b =>
      have hx : degree (some b :: cs) = degree cs + 1 := by simp [degree]
      rw [hx, Nat.add_sub_add_right]
      cases b <;> simp [Function.comp_def, hit, ih, List.countP_false]

private theorem complement (xs : List α) (p : α → Bool) :
    xs.countP p + xs.countP (fun x => !(p x)) = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.countP_cons, List.countP_cons, List.length_cons]
    cases p x <;> simp <;> omega

/-- In an h-dimensional fibre with d active conditions, exactly
`2^h − 2^(h−d)` points belong to the union. -/
theorem fibre_formula (cs : List (Option Bool)) :
    (words cs.length).countP (hit cs) = 2^cs.length - 2^(cs.length - degree cs) := by
  have hc := complement (words cs.length) (hit cs)
  rw [count_misses, words_length] at hc
  omega

/-! ## Five quotient hyperplanes with trivial common intersection in dimension four -/

abbrev V4 := Bool × Bool × Bool × Bool
abbrev V5 := Bool × Bool × Bool × Bool × Bool

def cube : List V4 :=
  [false, true].flatMap fun a =>
  [false, true].flatMap fun b =>
  [false, true].flatMap fun c =>
  [false, true].map fun d => (a,b,c,d)

theorem cube_nodup : cube.Nodup := by decide

theorem mem_cube (x : V4) : x ∈ cube := by
  rcases x with ⟨a,b,c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

def weight (a : V4) : Nat :=
  [a.1,a.2.1,a.2.2.1,a.2.2.2].countP id

/-- A legitimate fifth normal is nonzero and not a basis vector. -/
def valid (a : V4) : Prop :=
  a ≠ (false,false,false,false) ∧ a ≠ (true,false,false,false) ∧
  a ≠ (false,true,false,false) ∧ a ≠ (false,false,true,false) ∧
  a ≠ (false,false,false,true)

/-- Binary dot product. -/
def dot (a v : V4) : Bool :=
  (a.1 && v.1) ^^ (a.2.1 && v.2.1) ^^
  (a.2.2.1 && v.2.2.1) ^^ (a.2.2.2 && v.2.2.2)

/-- Only a zero value of the quotient linear form leaves an active condition. -/
def condAt (value shift : Bool) : Option Bool :=
  if value then none else some shift

def tests (a v : V4) (t : V5) : List (Option Bool) :=
  [condAt v.1 t.1, condAt v.2.1 t.2.1, condAt v.2.2.1 t.2.2.1,
   condAt v.2.2.2 t.2.2.2.1, condAt (dot a v) t.2.2.2.2]

def zeros (a v : V4) : Nat :=
  [v.1,v.2.1,v.2.2.1,v.2.2.2,dot a v].countP (!·)

theorem degree_tests (a v : V4) (t : V5) : degree (tests a v t) = zeros a v := by
  have h (x y : Bool) : (condAt x y).isSome = !x := by cases x <;> rfl
  simp only [degree, tests, zeros, List.countP_cons, List.countP_nil, h]

/-- Explicit count with an arbitrary 5-bit affine shift over each quotient point. -/
def actualUnion (a : V4) (t : V4 → V5) : Nat :=
  (cube.map fun v => (words 5).countP (hit (tests a v (t v)))).sum

def predictedUnion (a : V4) : Nat :=
  (cube.map fun v => 32 - 2^(5 - zeros a v)).sum

theorem actual_eq_predicted (a : V4) (t : V4 → V5) :
    actualUnion a t = predictedUnion a := by
  unfold actualUnion predictedUnion
  apply congrArg List.sum
  apply List.map_congr_left
  intro v _
  have hh := fibre_formula (tests a v (t v))
  rw [degree_tests] at hh
  exact hh

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
/-- All eleven nontrivial fifth normals, computed by kernel reduction. -/
theorem predicted_cases (a : V4) (ha : valid a) :
    (weight a = 2 ∧ predictedUnion a = 395) ∨
    (weight a = 3 ∧ predictedUnion a = 389) ∨
    (weight a = 4 ∧ predictedUnion a = 391) := by
  rcases a with ⟨a,b,c,d⟩
  unfold valid at ha
  cases a <;> cases b <;> cases c <;> cases d <;> first | decide | simp at ha

theorem actual_cases (a : V4) (ha : valid a) (t : V4 → V5) :
    (weight a = 2 ∧ actualUnion a t = 395) ∨
    (weight a = 3 ∧ actualUnion a t = 389) ∨
    (weight a = 4 ∧ actualUnion a t = 391) := by
  rw [actual_eq_predicted]
  exact predicted_cases a ha

/-- Even after removing the zero vector, the union exceeds `3·127−3`. -/
theorem projective_union_large (a : V4) (ha : valid a) (t : V4 → V5) :
    3 * (2^7 - 1) - 3 < actualUnion a t - 1 := by
  have hc := actual_cases a ha t
  omega

end Erdos616Projective.Fibres

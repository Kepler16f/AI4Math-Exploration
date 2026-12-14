import Std

/-!
# An integral hard-core packing bound

A graph is given by its open-neighborhood lists `N`. For a list of distinct
vertices `xs` and forbidden set `F`, `mass N a xs F` is the sum over the
independent sets I of xs avoiding F, with integer weights a^(|xs|-|I|).
For a positive regular degree a this gives activity 1/a. No measure theory
or real exponentials are used; all inequalities are cross-multiplied.
-/

namespace Erdos616Projective.HardCore
variable {V : Type} [DecidableEq V]

def mass (N : V → List V) (a : Nat) : List V → List V → Nat
  | [], _ => 1
  | x :: xs, F => a * mass N a xs F +
      if x ∈ F then 0 else mass N a xs (N x ++ F)

variable {N : V → List V} {a : Nat} {xs F G : List V}

theorem mass_pos (ha : 0 < a) (N : V → List V) (xs F : List V) :
    0 < mass N a xs F := by
  induction xs with
  | nil => simp [mass]
  | cons x xs ih =>
    exact Nat.lt_of_lt_of_le (Nat.mul_pos ha ih) (Nat.le_add_right _ _)

theorem mass_anti (N : V → List V) (a : Nat)
    (h : ∀ x ∈ xs, x ∈ F → x ∈ G) :
    mass N a xs G ≤ mass N a xs F := by
  induction xs generalizing F G with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [mass, mass]
    have h' : ∀ y ∈ xs, y ∈ F → y ∈ G :=
      fun y hy => h y (List.mem_cons_of_mem _ hy)
    apply Nat.add_le_add (Nat.mul_le_mul_left _ (ih h'))
    by_cases hx : x ∈ G
    · simp only [ite_eq_left hx]; exact Nat.zero_le _
    · have hn : x ∉ F := fun hf => hx (h x (by simp) hf)
      rw [ite_eq_right hx, ite_eq_right hn]
      apply ih
      intro y hy
      simp only [List.mem_append]
      exact Or.imp_right (h' y hy)

theorem mass_congr (N : V → List V) (a : Nat)
    (h : ∀ x ∈ xs, x ∈ F ↔ x ∈ G) :
    mass N a xs F = mass N a xs G :=
  Nat.le_antisymm (mass_anti N a (fun x hx => (h x hx).mpr))
    (mass_anti N a (fun x hx => (h x hx).mp))

theorem mass_fresh (N : V → List V) (a : Nat) {x : V} (hx : x ∉ xs)
    (F : List V) : mass N a xs (x :: F) = mass N a xs F := by
  apply mass_congr
  intro y hy
  have h : y ≠ x := by intro e; exact hx (e ▸ hy)
  simp [h]

theorem mass_perm (hs : ∀ x y, x ∈ N y ↔ y ∈ N x) (a : Nat)
    {ys : List V} (hp : xs.Perm ys) (F : List V) :
    mass N a xs F = mass N a ys F := by
  induction hp generalizing F with
  | nil => rfl
  | cons x h ih => simp only [mass, ih]
  | trans _ _ ih₁ ih₂ => exact (ih₁ _).trans (ih₂ _)
  | swap x y zs =>
    have hc : mass N a zs (N x ++ (N y ++ F)) =
        mass N a zs (N y ++ (N x ++ F)) := by
      apply mass_congr
      intro t _
      simp only [List.mem_append, or_left_comm]
    by_cases hx : x ∈ F <;> by_cases hy : y ∈ F <;>
      by_cases he : x ∈ N y <;>
      simp [mass, hx, hy, he, ← hs x y, hc, Nat.mul_add, Nat.add_assoc,
        Nat.add_left_comm, Nat.add_comm]

theorem mass_delete (hs : ∀ x y, x ∈ N y ↔ y ∈ N x)
    (hi : ∀ x, x ∉ N x) (a : Nat) (hd : xs.Nodup)
    {x : V} (hx : x ∈ xs) (hf : x ∉ F) :
    (a+1) * mass N a xs (x :: F) + mass N a xs (N x ++ F)
    = (a+1) * mass N a xs F := by
  have p := mass_perm hs a (List.perm_cons_erase hx)
  have q : x ∉ xs.erase x := hd.not_mem_erase
  have c : mass N a (xs.erase x) (N x ++ (N x ++ F)) =
           mass N a (xs.erase x) (N x ++ F) := by
    apply mass_congr
    intro y _
    simp [or_self_left]
  rw [p _, p _, p _]
  simp only [mass, List.mem_cons, List.mem_append, hi, hf, true_or, false_or,
    ite_true, ite_false, mass_fresh N a q F, c, Nat.add_zero]
  simp [Nat.add_mul, Nat.mul_add, Nat.add_assoc, Nat.add_comm]

theorem single_lower (hs : ∀ x y, x ∈ N y ↔ y ∈ N x)
    (hi : ∀ x, x ∉ N x) (a : Nat) (hd : xs.Nodup) (x : V) (F : List V) :
    a * mass N a xs F ≤ (a + 1) * mass N a xs (x :: F) := by
  by_cases h : x ∈ xs ∧ x ∉ F
  · have h₁ := mass_delete hs hi a hd h.1 h.2
    have h₂ : mass N a xs (N x ++ F) ≤ mass N a xs F :=
      mass_anti N a (fun y _ hy => List.mem_append.mpr (Or.inr hy))
    rw [Nat.add_mul, Nat.one_mul] at h₁
    rw [Nat.add_mul, Nat.one_mul] at h₁
    rw [Nat.add_mul, Nat.one_mul]
    omega
  · have h₁ : mass N a xs (x :: F) = mass N a xs F := by
      apply mass_congr
      intro y hy
      rw [List.mem_cons]
      constructor
      · rintro (rfl | h')
        · exact Classical.byContradiction (fun ht => h ⟨hy, ht⟩)
        · exact h'
      · exact Or.inr
    rw [h₁, Nat.add_mul, Nat.one_mul]
    exact Nat.le_add_right _ _

theorem lower (hs : ∀ x y, x ∈ N y ↔ y ∈ N x)
    (hi : ∀ x, x ∉ N x) (a : Nat) (hd : xs.Nodup) (G F : List V) :
    a^G.length * mass N a xs F ≤ (a + 1)^G.length * mass N a xs (G ++ F) := by
  induction G with
  | nil => simp
  | cons x G ih =>
    have h := single_lower hs hi a hd x (G ++ F)
    rw [List.length_cons, List.cons_append, Nat.pow_succ, Nat.pow_succ]
    calc
      _ = a * (a^G.length * mass N a xs F) := by ac_rfl
      _ ≤ a * ((a+1)^G.length * mass N a xs (G ++ F)) := Nat.mul_le_mul_left _ ih
      _ = (a+1)^G.length * (a * mass N a xs (G ++ F)) := by ac_rfl
      _ ≤ _ := by rw [Nat.mul_assoc ((a+1)^G.length) (a+1)]; exact Nat.mul_le_mul_left _ h

/-- A fresh vertex has conditional inclusion probability at least
`a^a / (a+1)^(a+1)`, for a graph with exactly a neighbors per vertex. -/
theorem single_upper (hs : ∀ x y, x ∈ N y ↔ y ∈ N x)
    (hi : ∀ x, x ∉ N x) (hr : ∀ x ∈ xs, (N x).length = a)
    (hd : xs.Nodup) {x : V} (hx : x ∈ xs) (hf : x ∉ F) :
    (a+1)^(a+1) * mass N a xs (x :: F) ≤
      ((a+1)^(a+1) - a^a) * mass N a xs F := by
  have eq := congrArg ((a+1)^a * ·) (mass_delete hs hi a hd hx hf)
  have h := lower hs hi a hd (N x) F
  rw [hr x hx] at h
  rw [Nat.mul_add] at eq
  simp only [← Nat.mul_assoc, ← Nat.pow_succ, Nat.succ_eq_add_one] at eq
  rw [Nat.sub_mul]
  omega

/-- Avoiding a given list of distinct vertices has exponentially small mass. -/
theorem upper (hs : ∀ x y, x ∈ N y ↔ y ∈ N x)
    (hi : ∀ x, x ∉ N x) (hr : ∀ x ∈ xs, (N x).length = a)
    (hd : xs.Nodup) (T : List V) (ht : T.Nodup) (sub : T ⊆ xs) :
    ((a+1)^(a+1))^T.length * mass N a xs T ≤
      ((a+1)^(a+1) - a^a)^T.length * mass N a xs [] := by
  induction T with
  | nil => simp
  | cons x T ih =>
    obtain ⟨hx, hT⟩ := List.nodup_cons.mp ht
    have h := single_upper hs hi hr hd (sub (by simp : x ∈ x :: T)) hx
    have h' := ih hT (fun _ hy => sub (List.mem_cons_of_mem _ hy))
    let A := (a+1)^(a+1)
    let B := A - a^a
    change A^(x::T).length * _ ≤ B^(x::T).length * _
    rw [List.length_cons, Nat.pow_succ A T.length, Nat.pow_succ B T.length, Nat.mul_assoc (A^T.length) A]
    calc
      _ ≤ A^T.length * (B * mass N a xs T) := Nat.mul_le_mul_left _ h
      _ = B * (A^T.length * mass N a xs T) := by ac_rfl
      _ ≤ B * (B^T.length * mass N a xs []) := Nat.mul_le_mul_left _ h'
      _ = _ := by unfold B A; ac_rfl


/-- Sum of bad-event masses. A test t fails if it misses the chosen set. -/
def bad (N : V → List V) (a : Nat) (xs F : List V) (ts : List (List V)) : Nat :=
  (ts.map (fun t => mass N a xs (F ++ t))).sum

theorem bad_cons (N : V → List V) (a : Nat) (x : V)
    (xs F : List V) (ts : List (List V)) :
    bad N a (x::xs) F ts = a * bad N a xs F ts +
      if x ∈ F then 0 else bad N a xs (N x ++ F) (ts.filter fun t => decide (x ∉ t)) := by
  induction ts with
  | nil => simp [bad]
  | cons t ts ih =>
    have step (ys B : List V) (rs : List (List V)) :
        bad N a ys B (t::rs) = mass N a ys (B ++ t) + bad N a ys B rs := by
      simp [bad]
    rw [step, ih, step, mass, List.filter_cons]
    by_cases hf : x ∈ F <;> by_cases ht : x ∈ t <;>
      simp [hf, ht, step, Nat.mul_add, List.append_assoc] <;> omega

def Hits (I : List V) (ts : List (List V)) : Prop := ∀ t ∈ ts, ∃ v ∈ I, v ∈ t

def Independent (N : V → List V) (I : List V) : Prop :=
  I.Nodup ∧ I.Pairwise (fun x y => y ∉ N x)

theorem witness {ts : List (List V)} (hd : xs.Nodup)
    (h : bad N a xs F ts < mass N a xs F) :
    ∃ I ⊆ xs, Independent N I ∧ (∀ v ∈ I, v ∉ F) ∧ Hits I ts := by
  induction xs generalizing F ts with
  | nil =>
    cases ts with
    | nil => exact ⟨[], by simp, by simp [Independent], by simp, by simp [Hits]⟩
    | cons t ts => simp [bad, mass] at h
  | cons x xs ih =>
    obtain ⟨hx, hd'⟩ := List.nodup_cons.mp hd
    by_cases h' : bad N a xs F ts < mass N a xs F
    · obtain ⟨I, sub, hind, hf, ht⟩ := ih hd' h'
      exact ⟨I, fun _ hv => List.mem_cons_of_mem _ (sub hv), hind, hf, ht⟩
    rw [bad_cons, mass] at h
    have h'' := Nat.mul_le_mul_left a (Nat.le_of_not_gt h')
    by_cases hxf : x ∈ F
    · simp only [ite_eq_left hxf, Nat.add_zero] at h
      exact False.elim (Nat.not_lt.mpr h'' h)
    simp only [ite_eq_right hxf] at h
    have hw : bad N a xs (N x ++ F) (ts.filter fun t => decide (x ∉ t)) <
        mass N a xs (N x ++ F) := by omega
    obtain ⟨I, sub, ⟨nd, pw⟩, hf, ht⟩ := ih hd' hw
    refine ⟨x::I, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
    · intro y hy
      rcases List.mem_cons.mp hy with hxy | hy'
      · simp [hxy]
      · exact List.mem_cons_of_mem _ (sub hy')
    · exact List.nodup_cons.mpr ⟨fun hy => hx (sub hy), nd⟩
    · exact List.pairwise_cons.mpr ⟨fun y hy hy' =>
        hf y hy (List.mem_append.mpr (Or.inl hy')), pw⟩
    · intro y hy
      rcases List.mem_cons.mp hy with hxy | hy'
      · exact hxy.symm ▸ hxf
      · exact fun hy'' => hf y hy' (List.mem_append.mpr (Or.inr hy''))
    · intro t hts
      by_cases hxt : x ∈ t
      · exact ⟨x, by simp, hxt⟩
      · obtain ⟨v, hv, hvt⟩ := ht t (List.mem_filter.mpr ⟨hts, by simp [hxt]⟩)
        exact ⟨v, List.mem_cons_of_mem _ hv, hvt⟩

/-- Fully discrete union bound: each test t gets an integer budget cost(t)/C.
If costs dominate the hard-core failure estimates and sum to less than one,
some independent set meets every test. -/
theorem packing (hs : ∀ x y, x ∈ N y ↔ y ∈ N x)
    (hi : ∀ x, x ∉ N x) (hr : ∀ x ∈ xs, (N x).length = a) (ha : 0 < a)
    (hd : xs.Nodup) (ts : List (List V))
    (ht : ∀ t ∈ ts, t.Nodup ∧ t ⊆ xs) (C : Nat) (cost : List V → Nat)
    (hc : ∀ t ∈ ts, C * ((a+1)^(a+1) - a^a)^t.length ≤ cost t * ((a+1)^(a+1))^t.length)
    (small : (ts.map cost).sum < C) :
    ∃ I ⊆ xs, Independent N I ∧ Hits I ts := by
  have per (t : List V) (h : t ∈ ts) :
      C * mass N a xs t ≤ cost t * mass N a xs [] := by
    have h₁ := upper hs hi hr hd t (ht t h).1 (ht t h).2
    have h₂ := Nat.mul_le_mul_left C h₁
    have h₃ := Nat.mul_le_mul_right (mass N a xs []) (hc t h)
    rw [← Nat.mul_assoc, ← Nat.mul_assoc] at h₂
    have h₄ := Nat.le_trans h₂ h₃
    rw [Nat.mul_comm C, Nat.mul_comm (cost t), Nat.mul_assoc, Nat.mul_assoc] at h₄
    exact Nat.le_of_mul_le_mul_left h₄ (Nat.pow_pos (Nat.pow_pos (Nat.succ_pos _)))
  have total : C * bad N a xs [] ts ≤ (ts.map cost).sum * mass N a xs [] := by
    clear small hc ht
    induction ts with
    | nil => simp [bad]
    | cons t ts ih =>
      have h := per t (by simp)
      have h' := ih (fun u hu => per u (List.mem_cons_of_mem _ hu))
      have hb : bad N a xs [] (t :: ts) = mass N a xs t + bad N a xs [] ts := by
        simp [bad]
      rw [hb, Nat.mul_add, List.map_cons, List.sum_cons, Nat.add_mul]
      exact Nat.add_le_add h h'
  have v := Nat.lt_of_le_of_lt total (Nat.mul_lt_mul_of_pos_right small (mass_pos ha N xs []))
  obtain ⟨I, sub, hind, _, good⟩ := witness hd (Nat.lt_of_mul_lt_mul_left v)
  exact ⟨I, sub, hind, good⟩

end Erdos616Projective.HardCore

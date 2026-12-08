import Lean.Elab.Tactic.Omega

namespace Friedman2019

universe u

/-- Cell coordinates; square-side contact is orthogonal distance one. -/
abbrev Pt := Int × Int

def Side (p q : Pt) : Prop :=
  (q.1 = p.1 + 1 ∧ q.2 = p.2) ∨
  (q.1 = p.1 - 1 ∧ q.2 = p.2) ∨
  (q.1 = p.1 ∧ q.2 = p.2 + 1) ∨
  (q.1 = p.1 ∧ q.2 = p.2 - 1)

structure Box where
  xl : Int
  xr : Int
  yb : Int
  yt : Int

def Box.holds (B : Box) (p : Pt) : Prop :=
  B.xl ≤ p.1 ∧ p.1 ≤ B.xr ∧ B.yb ≤ p.2 ∧ p.2 ≤ B.yt

def Box.interior (B : Box) (p : Pt) : Prop :=
  B.xl < p.1 ∧ p.1 < B.xr ∧ B.yb < p.2 ∧ p.2 < B.yt

def Box.spanSum (B : Box) : Int := B.xr - B.xl + (B.yt - B.yb)

def Box.tight (B : Box) (T : Pt → Prop) : Prop :=
  (∀ p, T p → B.holds p) ∧
  (∃ p, T p ∧ p.1 = B.xl) ∧ (∃ p, T p ∧ p.1 = B.xr) ∧
  (∃ p, T p ∧ p.2 = B.yb) ∧ (∃ p, T p ∧ p.2 = B.yt)

def Box.translate (B : Box) (dx dy : Int) : Box :=
  ⟨B.xl + dx, B.xr + dx, B.yb + dy, B.yt + dy⟩

def Box.reflectX (B : Box) : Box := ⟨-B.xr, -B.xl, B.yb, B.yt⟩

def Box.swapXY (B : Box) : Box := ⟨B.yb, B.yt, B.xl, B.xr⟩

theorem Box.tight_translate {B : Box} {T : Pt → Prop}
    (h : B.tight T) (dx dy : Int) :
    (B.translate dx dy).tight (fun p => T (p.1-dx,p.2-dy)) := by
  obtain ⟨hall,⟨pl,hl,hxl⟩,⟨pr,hr,hxr⟩,⟨pb,hb,hyb⟩,⟨pt,ht,hyt⟩⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    have ⟨h1,h2,h3,h4⟩ := hall _ hp
    change B.xl ≤ p.1-dx at h1
    change p.1-dx ≤ B.xr at h2
    change B.yb ≤ p.2-dy at h3
    change p.2-dy ≤ B.yt at h4
    dsimp [Box.holds,Box.translate]
    omega
  · exact ⟨(pl.1+dx,pl.2+dy), by simpa, by simp [Box.translate,hxl]⟩
  · exact ⟨(pr.1+dx,pr.2+dy), by simpa, by simp [Box.translate,hxr]⟩
  · exact ⟨(pb.1+dx,pb.2+dy), by simpa, by simp [Box.translate,hyb]⟩
  · exact ⟨(pt.1+dx,pt.2+dy), by simpa, by simp [Box.translate,hyt]⟩

theorem Box.tight_reflect {B : Box} {T : Pt → Prop}
    (h : B.tight T) : B.reflectX.tight (fun p => T (-p.1,p.2)) := by
  obtain ⟨hall,⟨pl,hl,hxl⟩,⟨pr,hr,hxr⟩,⟨pb,hb,hyb⟩,⟨pt,ht,hyt⟩⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    have ⟨h1,h2,h3,h4⟩ := hall _ hp
    change B.xl ≤ -p.1 at h1
    change -p.1 ≤ B.xr at h2
    change B.yb ≤ p.2 at h3
    change p.2 ≤ B.yt at h4
    dsimp [Box.holds,Box.reflectX]
    omega
  · exact ⟨(-pr.1,pr.2), by simpa, by simp [Box.reflectX,hxr]⟩
  · exact ⟨(-pl.1,pl.2), by simpa, by simp [Box.reflectX,hxl]⟩
  · exact ⟨(-pb.1,pb.2), by simpa, by simp [Box.reflectX,hyb]⟩
  · exact ⟨(-pt.1,pt.2), by simpa, by simp [Box.reflectX,hyt]⟩

theorem Box.tight_swap {B : Box} {T : Pt → Prop}
    (h : B.tight T) : B.swapXY.tight (fun p => T (p.2,p.1)) := by
  obtain ⟨hall,⟨pl,hl,hxl⟩,⟨pr,hr,hxr⟩,⟨pb,hb,hyb⟩,⟨pt,ht,hyt⟩⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    have ⟨h1,h2,h3,h4⟩ := hall _ hp
    exact ⟨h3,h4,h1,h2⟩
  · exact ⟨(pb.2,pb.1), by simpa, hyb⟩
  · exact ⟨(pt.2,pt.1), by simpa, hyt⟩
  · exact ⟨(pl.2,pl.1), by simpa, hxl⟩
  · exact ⟨(pr.2,pr.1), by simpa, hxr⟩

/-- Copies obtained by grid translations and the standard generators of D4. -/
inductive LatticeRigidCopy : Box → (Pt → Prop) → Box → (Pt → Prop) → Prop
  | base (B : Box) (T : Pt → Prop) : LatticeRigidCopy B T B T
  | translate {A B : Box} {S T : Pt → Prop} (dx dy : Int) :
      LatticeRigidCopy A S B T →
      LatticeRigidCopy A S (B.translate dx dy) (fun p => T (p.1-dx,p.2-dy))
  | reflect {A B : Box} {S T : Pt → Prop} :
      LatticeRigidCopy A S B T →
      LatticeRigidCopy A S B.reflectX (fun p => T (-p.1,p.2))
  | swap {A B : Box} {S T : Pt → Prop} :
      LatticeRigidCopy A S B T →
      LatticeRigidCopy A S B.swapXY (fun p => T (p.2,p.1))

theorem LatticeRigidCopy.preserves_span {A B : Box} {S T : Pt → Prop}
    (h : LatticeRigidCopy A S B T) : A.spanSum = B.spanSum := by
  induction h with
  | base => rfl
  | translate _ _ _ h | reflect _ h | swap _ h =>
    simp [Box.spanSum,Box.translate,Box.reflectX,Box.swapXY] at *
    omega

theorem LatticeRigidCopy.preserves_tight {A B : Box} {S T : Pt → Prop}
    (h : LatticeRigidCopy A S B T) (hS : A.tight S) : B.tight T := by
  induction h with
  | base => exact hS
  | translate dx dy _ h => exact Box.tight_translate (h hS) dx dy
  | reflect _ h => exact Box.tight_reflect (h hS)
  | swap _ h => exact Box.tight_swap (h hS)

/-- A side-closed set outside a bounded barrier cannot include any cell
on or past any of the four coordinate extremes of the barrier's box. -/
theorem bounded_island_strict_inside
    (R B : Box) (barrier island : Pt → Prop)
    (hB : ∀ p, barrier p → B.holds p)
    (hR : ∀ p, island p → R.holds p)
    (hclosed : ∀ p q, island p → Side p q → ¬ barrier q → island q)
    (p : Pt) (hp : island p) :
    B.interior p := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · false_or_by_contra
    rename_i h
    have hray (n : Nat) : island (p.1 - n, p.2) := by
      induction n with
      | zero => simpa using hp
      | succ n ih =>
        apply hclosed _ _ ih
        · exact Or.inr (Or.inl ⟨by change p.1 - ((n + 1 : Nat) : Int) = p.1 - (n : Int) - 1; omega, rfl⟩)
        · intro hq
          have hh := (hB _ hq).1
          change B.xl ≤ p.1 - (n.succ : Int) at hh
          omega
    have hh := (hR _ (hray (Int.toNat (p.1 - R.xl + 1)))).1
    change R.xl ≤ p.1 - ((p.1 - R.xl + 1).toNat : Int) at hh
    omega
  · false_or_by_contra
    rename_i h
    have hray (n : Nat) : island (p.1 + n, p.2) := by
      induction n with
      | zero => simpa using hp
      | succ n ih =>
        apply hclosed _ _ ih
        · exact Or.inl ⟨by change p.1 + ((n + 1 : Nat) : Int) = p.1 + (n : Int) + 1; omega, rfl⟩
        · intro hq
          have hh := (hB _ hq).2.1
          change p.1 + (n.succ : Int) ≤ B.xr at hh
          omega
    have hh := (hR _ (hray (Int.toNat (R.xr - p.1 + 1)))).2.1
    change p.1 + ((R.xr - p.1 + 1).toNat : Int) ≤ R.xr at hh
    omega
  · false_or_by_contra
    rename_i h
    have hray (n : Nat) : island (p.1, p.2 - n) := by
      induction n with
      | zero => simpa using hp
      | succ n ih =>
        apply hclosed _ _ ih
        · exact Or.inr (Or.inr (Or.inr ⟨rfl,
            by change p.2 - ((n + 1 : Nat) : Int) = p.2 - (n : Int) - 1; omega⟩))
        · intro hq
          have hh := (hB _ hq).2.2.1
          change B.yb ≤ p.2 - (n.succ : Int) at hh
          omega
    have hh := (hR _ (hray (Int.toNat (p.2 - R.yb + 1)))).2.2.1
    change R.yb ≤ p.2 - ((p.2 - R.yb + 1).toNat : Int) at hh
    omega
  · false_or_by_contra
    rename_i h
    have hray (n : Nat) : island (p.1, p.2 + n) := by
      induction n with
      | zero => simpa using hp
      | succ n ih =>
        apply hclosed _ _ ih
        · exact Or.inr (Or.inr (Or.inl ⟨rfl,
            by change p.2 + ((n + 1 : Nat) : Int) = p.2 + (n : Int) + 1; omega⟩))
        · intro hq
          have hh := (hB _ hq).2.2.2
          change p.2 + (n.succ : Int) ≤ B.yt at hh
          omega
    have hh := (hR _ (hray (Int.toNat (R.yt - p.2 + 1)))).2.2.2
    change p.2 + ((R.yt - p.2 + 1).toNat : Int) ≤ R.yt at hh
    omega

/-- In particular an island cannot contain one tile of the same bounding-box
span sum as the barrier. This invariant is preserved by all lattice rigid
motions of a tile, including permutations of the coordinate axes. -/
theorem bounded_island_forbids_same_span
    (R B C : Box) (barrier island tile : Pt → Prop)
    (hB : ∀ p, barrier p → B.holds p)
    (hR : ∀ p, island p → R.holds p)
    (hclosed : ∀ p q, island p → Side p q → ¬ barrier q → island q)
    (htile : ∀ p, tile p → island p)
    (hC : C.tight tile) (hspan : B.spanSum = C.spanSum) : False := by
  obtain ⟨_, ⟨pl, hpl, hxl⟩, ⟨pr, hpr, hxr⟩, ⟨pb, hpb, hyb⟩, ⟨pt, hpt, hyt⟩⟩ := hC
  have hl := (bounded_island_strict_inside R B barrier island hB hR hclosed pl (htile _ hpl)).1
  have hr := (bounded_island_strict_inside R B barrier island hB hR hclosed pr (htile _ hpr)).2.1
  have hb := (bounded_island_strict_inside R B barrier island hB hR hclosed pb (htile _ hpb)).2.2.1
  have ht := (bounded_island_strict_inside R B barrier island hB hR hclosed pt (htile _ hpt)).2.2.2
  unfold Box.spanSum at hspan
  omega

/-- A grid-cell partition version of the one-tile deletion step. The contact
closure hypothesis is satisfied by a union of surviving contact components.
The proof does not assume the barrier tile is simply connected. -/
theorem partition_no_wall_free_component {α : Type u}
    (R B : Box) (owner : Pt → α) (removed : α) (inside : α → Prop)
    (hB : ∀ p, R.holds p → owner p = removed → B.holds p)
    (hinterior : ∀ p, R.holds p → inside (owner p) → R.interior p)
    (hstep : ∀ p q, R.holds p → R.holds q → Side p q →
      inside (owner p) → owner q ≠ removed → inside (owner q))
    (id : α) (hId : inside id) (C : Box)
    (hC : C.tight (fun p => R.holds p ∧ owner p = id))
    (hspan : B.spanSum = C.spanSum) : False := by
  let barrier : Pt → Prop := fun p => R.holds p ∧ owner p = removed
  let island : Pt → Prop := fun p => R.holds p ∧ inside (owner p)
  apply bounded_island_forbids_same_span R B C barrier island
    (fun p => R.holds p ∧ owner p = id)
  · exact fun p hp => hB p hp.1 hp.2
  · exact fun p hp => hp.1
  · intro p q hp hpq hq
    have hpi := hinterior p hp.1 hp.2
    have hqR : R.holds q := by
      rcases hpi with ⟨h1,h2,h3,h4⟩
      rcases hpq with h | h | h | h <;>
        rcases h with ⟨ha,hb⟩ <;>
        exact ⟨by omega, by omega, by omega, by omega⟩
    have hn : owner q ≠ removed := fun he => hq ⟨hqR, he⟩
    exact ⟨hqR, hstep p q hp.1 hqR hpq hp.2 hn⟩
  · exact fun _ hp => ⟨hp.1, hp.2 ▸ hId⟩
  · exact hC
  · exact hspan

/-- Genuine adjacency between distinct owners in a rectangular cell partition. -/
def OwnerAdjacent {α : Type u} (R : Box) (owner : Pt → α) (i j : α) : Prop :=
  i ≠ j ∧ ∃ p q, R.holds p ∧ R.holds q ∧
    owner p = i ∧ owner q = j ∧ Side p q

inductive ReachAvoid {α : Type u} (adj : α → α → Prop) (deleted start : α) : α → Prop
  | here : start ≠ deleted → ReachAvoid adj deleted start start
  | step {i j : α} :
      ReachAvoid adj deleted start i → adj i j → j ≠ deleted →
      ReachAvoid adj deleted start j

theorem ReachAvoid.not_deleted {α : Type u} {adj : α → α → Prop} {deleted start i : α}
    (h : ReachAvoid adj deleted start i) : i ≠ deleted := by
  cases h with
  | here hn => exact hn
  | step _ _ hn => exact hn

/-- The graph path-to-wall property needed before the plane embedding
is formed. The two participating tiles need only have equal tight sums
of coordinate spans. -/
theorem surviving_tile_reaches_wall {α : Type u}
    (R B C : Box) (owner : Pt → α) (removed id : α) (hne : id ≠ removed)
    (hB : ∀ p, R.holds p → owner p = removed → B.holds p)
    (hC : C.tight (fun p => R.holds p ∧ owner p = id))
    (hspan : B.spanSum = C.spanSum) :
    ∃ p, R.holds p ∧ ¬ R.interior p ∧
      ReachAvoid (OwnerAdjacent R owner) removed id (owner p) := by
  classical
  false_or_by_contra
  rename_i hout
  refine partition_no_wall_free_component R B owner removed
    (ReachAvoid (OwnerAdjacent R owner) removed id) hB ?_ ?_ id
    (ReachAvoid.here hne) C hC hspan
  · intro p hp hr
    false_or_by_contra
    rename_i hnp
    exact hout ⟨p, hp, hnp, hr⟩
  · intro p q hp hq he hr hn
    by_cases hh : owner p = owner q
    · exact hh ▸ hr
    · exact ReachAvoid.step hr ⟨hh, p, q, hp, hq, rfl, rfl, he⟩ hn

/-- The path-to-wall conclusion for actual lattice-rigid copies. -/
theorem surviving_congruent_tile_reaches_wall {α : Type u}
    (R B C : Box) (owner : Pt → α) (removed id : α) (hne : id ≠ removed)
    (hB : B.tight (fun p => R.holds p ∧ owner p = removed))
    (hcopy : LatticeRigidCopy B (fun p => R.holds p ∧ owner p = removed)
      C (fun p => R.holds p ∧ owner p = id)) :
    ∃ p, R.holds p ∧ ¬ R.interior p ∧
      ReachAvoid (OwnerAdjacent R owner) removed id (owner p) :=
  surviving_tile_reaches_wall R B C owner removed id hne (fun p hp he => hB.1 p ⟨hp,he⟩)
    (hcopy.preserves_tight hB) hcopy.preserves_span

#print axioms LatticeRigidCopy.preserves_tight
#print axioms LatticeRigidCopy.preserves_span
#print axioms surviving_congruent_tile_reaches_wall
#print axioms bounded_island_strict_inside
#print axioms bounded_island_forbids_same_span
#print axioms partition_no_wall_free_component
#print axioms surviving_tile_reaches_wall

end Friedman2019

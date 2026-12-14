import Rank36Types
import Rank36NoExterior
import Rank36FullCore

/-!
The rank-36 (7,7) gap lemma, prior to using any late exclusions.
A frame consists of three edges admitting a duplicate at another pivot,
and the 22-set of their repeated points. Rotating a frame and changing
a pivot preserves this 22-set. Minimizing intersection with a specified
seven-set then yields every fifteen-trace, without Johnson connectivity.
-/
namespace Rank36
open Finset
variable {α : Type*} [DecidableEq α] {F : Set (Finset α)}
  {W A B C D : Finset α}

/-- Only the first three local tests. Neither (4,5) nor (5,5) is excluded. -/
def EarlyTypes (F : Set (Finset α)) : Prop :=
  ∀ {A B C D : Finset α}, Quartet F A B C D →
    let p := (A ∩ C ∩ D).card
    let q := (B ∩ C ∩ D).card
    ¬ ((p = 6 ∧ q = 7) ∨ (p = 6 ∧ q = 6) ∨ (p = 5 ∧ q = 6))

private structure Rules (F : Set (Finset α)) : Prop where
  u : Uniform F
  l : Local F
  a : Avoids F
  s : Spread F
  e : EarlyTypes F

private structure Frame (F : Set (Finset α)) (W A B C : Finset α) : Prop where
  core : W = (A ∩ B) ∪ (A ∩ C) ∪ (B ∩ C)
  dup : ∃ D, Quartet F A B C D ∧ (C ∩ D).card = 14

private theorem Frame.swap (f : Frame F W A B C) : Frame F W B A C := by
  obtain ⟨D,q,cd⟩ := f.dup
  refine ⟨?_,D,q.swap,cd⟩
  rw [f.core,inter_comm B A,union_right_comm]

private theorem Frame.sizes (f : Frame F W A B C) (r : Rules F) :
    (A ∩ B).card = 8 ∧ (A ∩ C).card = 8 ∧ (B ∩ C).card = 8 ∧
    (A ∩ B ∩ C).card = 1 ∧ (C ∩ W).card = 15 ∧ W.card = 22 := by
  obtain ⟨D,q,_⟩ := f.dup
  obtain ⟨ac,bc⟩ := companion_size r.u r.l r.a q.a q.b q.c q.first
  have ab := q.minimum
  have abc := q.first
  have h1 := card_union_add_card_inter (A ∩ C) (B ∩ C)
  have h2 := card_union_add_card_inter (A ∩ B) (C ∩ W)
  have h3 : (A ∩ C) ∩ (B ∩ C) = A ∩ B ∩ C := by ext; simp
  have h4 : (A ∩ C) ∪ (B ∩ C) = C ∩ W := by
    rw [f.core]; ext; simp only [mem_inter,mem_union]; tauto
  have h5 : (A ∩ B) ∪ (C ∩ W) = W := by rw [← h4, ← union_assoc,← f.core]
  have h6 : (A ∩ B) ∩ (C ∩ W) = A ∩ B ∩ C := by
    rw [f.core]; ext; simp only [mem_inter,mem_union]; tauto
  rw [h3,h4] at h1
  rw [h5,h6] at h2
  omega

private theorem one_shore (r : Rules F) (q : Quartet F A B C D) :
    (A ∩ C ∩ D).card ≤ 7 := by
  have ac := (companion_size r.u r.l r.a q.a q.b q.c q.first).1
  have sub : A ∩ C ∩ D ⊆ (A ∩ C) \ B := by
    intro x hx
    obtain ⟨hac,hd⟩ := mem_inter.mp hx
    obtain ⟨ha,hc⟩ := mem_inter.mp hac
    refine mem_sdiff.mpr ⟨hac,?_⟩
    intro hb
    exact disjoint_left.mp q.separate (mem_inter.mpr ⟨mem_inter.mpr ⟨ha,hb⟩,hc⟩)
      (mem_inter.mpr ⟨mem_inter.mpr ⟨ha,hb⟩,hd⟩)
  have h := card_le_card sub
  have h2 := card_sdiff_add_card_inter (A ∩ C) B
  rw [inter_right_comm A C B, q.first,ac] at h2
  omega

private theorem near_top (r : Rules F) (q : Quartet F A B C D)
    (high : 6 ≤ (B ∩ C ∩ D).card) : (C ∩ D).card = 14 := by
  have eq := pair_partition r.u r.l r.a q.a q.b q.c q.d q.minimum q.first q.second q.separate
  have bc := (companion_size r.u r.l r.a q.a q.b q.c q.first).2
  have bd := (companion_size r.u r.l r.a q.a q.b q.d q.second).2
  have ub := one_shore r q
  have ub' := one_shore r q.swap
  have spread := r.s q.b q.c q.d bc
  have gap := r.e q
  have rev := r.e q.swap
  dsimp only at gap rev
  omega

/-- In a frame ABC, any alternative through AC outside B duplicates B. -/
private theorem Frame.pivot_ac (f : Frame F W A B C) (r : Rules F)
    {x : α} (hx : x ∈ A ∩ C) (nx : x ∉ B) :
    ∃ G, Quartet F A C B G ∧ (B ∩ G).card = 14 ∧ A ∩ C ∩ G = {x} := by
  obtain ⟨D,q,cd⟩ := f.dup
  have ac := (companion_size r.u r.l r.a q.a q.b q.c q.first).1
  obtain ⟨G,gF,tr⟩ := singleton_through r.u r.l r.a q.a q.c ac hx
  have p : Quartet F A C B G := by
    refine ⟨q.a,q.c,q.b,gF,ac,?_,by rw [tr,card_singleton],?_⟩
    · rw [inter_right_comm]; exact q.first
    · rw [tr]
      apply disjoint_left.mpr
      intro y hy hy'
      rw [mem_singleton] at hy'
      subst y
      exact nx (mem_inter.mp hy).2
  have cg := (companion_size r.u r.l r.a p.a p.b p.d p.second).2
  have large : 7 ≤ (C ∩ D ∩ G).card := by
    by_contra! lt
    have h := small_triple r.u r.l r.a q.c q.d gF (by rw [← inter_assoc]; omega)
    rw [← inter_assoc] at h
    omega
  have sub : C ∩ D ∩ G ⊆ (A ∩ C ∩ G) ∪ (C ∩ B ∩ G) := by
    have outside := no_exterior r.u r.l r.a q.a q.b q.c q.d
      q.minimum q.first q.second q.separate
    intro y hy
    obtain ⟨yy,hg⟩ := mem_inter.mp hy
    have yc := (mem_inter.mp yy).1
    rcases mem_union.mp (outside yy) with ha|hb
    · exact mem_union_left _ (mem_inter.mpr ⟨mem_inter.mpr ⟨ha,yc⟩,hg⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨mem_inter.mpr ⟨yc,hb⟩,hg⟩)
  have bound := (card_le_card sub).trans (card_union_le _ _)
  rw [tr,card_singleton] at bound
  exact ⟨G,p,near_top r p (by omega),tr⟩

private theorem Frame.rot (f : Frame F W A B C) (r : Rules F) : Frame F W A C B := by
  obtain ⟨ab,ac,bc,abc,_⟩ := f.sizes r
  have ct := card_sdiff_add_card_inter (A ∩ C) B
  rw [inter_right_comm A C B] at ct
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < ((A ∩ C) \ B).card by omega)
  obtain ⟨xAC, nx⟩ := mem_sdiff.mp hx
  obtain ⟨G,p,bg,_⟩ := f.pivot_ac r xAC nx
  refine ⟨?_,G,p,bg⟩
  rw [f.core,inter_comm C B,union_comm (A ∩ B) (A ∩ C)]

private theorem Frame.duplicate_core (f : Frame F W A B C) (r : Rules F)
    (q : Quartet F A B C D) (cd : (C ∩ D).card = 14) :
    W = (A ∩ B) ∪ (C ∩ D) := by
  have dis : Disjoint (A ∩ B) (C ∩ D) := by
    apply disjoint_left.mpr
    intro x hx hy
    exact disjoint_left.mp q.separate (mem_inter.mpr ⟨hx,(mem_inter.mp hy).1⟩)
      (mem_inter.mpr ⟨hx,(mem_inter.mp hy).2⟩)
  have outside := no_exterior r.u r.l r.a q.a q.b q.c q.d
    q.minimum q.first q.second q.separate
  symm
  apply eq_of_subset_of_card_le
  · rw [f.core]
    intro x hx
    rcases mem_union.mp hx with ab|cd'
    · exact mem_union_left _ (mem_union_left _ ab)
    have xc := (mem_inter.mp cd').1
    rcases mem_union.mp (outside cd') with xa|xb
    · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨xa,xc⟩))
    · exact mem_union_right _ (mem_inter.mpr ⟨xb,xc⟩)
  · rw [card_union_of_disjoint dis,q.minimum,cd,(f.sizes r).2.2.2.2.2]

/-- Replacing C at a new pivot preserves the frame and the entire core W. -/
private theorem Frame.change (f : Frame F W A B C) (r : Rules F)
    {x : α} (hx : x ∈ A ∩ B) (nx : x ∉ C) :
    ∃ D, Frame F W A B D ∧ A ∩ B ∩ D = {x} := by
  obtain ⟨D,q,cd,tr⟩ := (f.rot r).pivot_ac r hx nx
  have back : Quartet F A B D C :=
    ⟨q.a,q.b,q.d,q.c,q.minimum,q.second,q.first,q.separate.symm⟩
  have dc : (D ∩ C).card = 14 := by rw [inter_comm,cd]
  have new : Frame F (A ∩ B ∪ A ∩ D ∪ B ∩ D) A B D := ⟨rfl,C,back,dc⟩
  have h := new.duplicate_core r back dc
  rw [inter_comm D C, ← f.duplicate_core r q cd] at h
  exact ⟨D,h ▸ new,tr⟩

/-- Keeping C fixed, make any specified point of its core trace the pivot. -/
private theorem Frame.center (f : Frame F W A B C) (r : Rules F)
    {x : α} (hc : x ∈ C) (hw : x ∈ W) :
    ∃ P Q, Frame F W P Q C ∧ x ∈ P ∩ Q := by
  have helper {R S : Finset α} (g : Frame F W R S C) (hr : x ∈ R) :
      ∃ P Q, Frame F W P Q C ∧ x ∈ P ∩ Q := by
    by_cases hs : x ∈ S
    · exact ⟨R,S,g,mem_inter.mpr ⟨hr,hs⟩⟩
    obtain ⟨D,d,eq⟩ := (g.rot r).change r (mem_inter.mpr ⟨hr,hc⟩) hs
    have hx : x ∈ R ∩ C ∩ D := by rw [eq]; simp
    exact ⟨R,D,d.rot r,mem_inter.mpr ⟨hr,(mem_inter.mp hx).2⟩⟩
  rw [f.core] at hw
  simp only [mem_union,mem_inter] at hw
  rcases hw with ((⟨ha,_⟩ | ⟨ha,_⟩) | ⟨hb,_⟩)
  · exact helper f ha
  · exact helper f ha
  · exact helper f.swap hb

private theorem Frame.reduce (f : Frame F W A B C) (r : Rules F)
    {S : Finset α} (sw : S ⊆ W) (sz : S.card = 7) (could : (S ∩ C).Nonempty) :
    ∃ P Q D, Frame F W P Q D ∧ (S ∩ D).card < (S ∩ C).card := by
  obtain ⟨x,hx⟩ := could
  obtain ⟨xs,xc⟩ := mem_inter.mp hx
  obtain ⟨P,Q,g,xpq⟩ := f.center r xc (sw xs)
  obtain ⟨pq,_,_,pqc,_⟩ := g.sizes r
  have cnt := card_sdiff_add_card_inter (P ∩ Q) S
  have ub : (P ∩ Q ∩ S).card ≤ S.card := card_le_card inter_subset_right
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < ((P ∩ Q) \ S).card by omega)
  obtain ⟨ypq,ys⟩ := mem_sdiff.mp hy
  have yc : y ∉ C := by
    intro hyc
    have yx := card_le_one.mp pqc.le y (mem_inter.mpr ⟨ypq,hyc⟩) x (mem_inter.mpr ⟨xpq,xc⟩)
    exact ys (yx.symm ▸ xs)
  obtain ⟨D,d,tr⟩ := g.change r ypq yc
  refine ⟨P,Q,D,d,card_lt_card ⟨?_,?_⟩⟩
  · intro z hz
    obtain ⟨zs,zd⟩ := mem_inter.mp hz
    have zw := sw zs
    rw [g.core] at zw
    simp only [mem_union,mem_inter] at zw
    rcases zw with ((⟨hp,hq⟩ | ⟨_,zc⟩) | ⟨_,zc⟩)
    · have mem : z ∈ P ∩ Q ∩ D := mem_inter.mpr ⟨mem_inter.mpr ⟨hp,hq⟩,zd⟩
      rw [tr,mem_singleton] at mem
      exact (ys (mem ▸ zs)).elim
    · exact mem_inter.mpr ⟨zs,zc⟩
    · exact mem_inter.mpr ⟨zs,zc⟩
  · intro rev
    have mem : x ∈ P ∩ Q ∩ D := mem_inter.mpr ⟨xpq,(mem_inter.mp (rev hx)).2⟩
    rw [tr,mem_singleton] at mem
    exact ys (mem ▸ xs)

/-- Minimize the number of target points still present. Any positive minimum
would be reduced by changing the pivot without losing the original core. -/
private theorem Frame.realize (f : Frame F W A B C) (r : Rules F)
    (H : Finset α) (hw : H ⊆ W) (hsz : H.card = 15) :
    ∃ D ∈ F, D ∩ W = H := by
  classical
  let S := W \ H
  have sz : S.card = 7 := by
    have t := card_sdiff_add_card_eq_card hw
    rw [(f.sizes r).2.2.2.2.2,hsz] at t
    unfold S
    omega
  let test (n : ℕ) := ∃ P Q D, Frame F W P Q D ∧ (S ∩ D).card = n
  have ex : ∃ n, test n := ⟨_,A,B,C,f,rfl⟩
  obtain ⟨P,Q,D,d,minimal⟩ := Nat.find_spec ex
  have empty : ¬(S ∩ D).Nonempty := by
    intro bad
    obtain ⟨P',Q',D',hd',lt⟩ := d.reduce r sdiff_subset sz bad
    have le := Nat.find_min' ex (show test (S ∩ D').card from ⟨P',Q',D',hd',rfl⟩)
    exact (Nat.not_lt.mpr (minimal.le.trans le)) lt
  obtain ⟨E,q,_⟩ := d.dup
  refine ⟨D,q.c,eq_of_subset_of_card_le ?_ ?_⟩
  · intro x hx
    obtain ⟨xd,xw⟩ := mem_inter.mp hx
    by_contra xh
    exact empty ⟨x,mem_inter.mpr ⟨mem_sdiff.mpr ⟨xw,xh⟩,xd⟩⟩
  · rw [hsz,(d.sizes r).2.2.2.2.1]

/-- The early exclusions alone yield the (7,7) exclusion. The proof is
independent of the late tests and of any pair upper bound. -/
theorem closure77 (u : Uniform F) (l : Local F) (a : Avoids F)
    (s : Spread F) (e : EarlyTypes F) : Closure77 F := by
  intro A B C D q h
  have cd := pair_partition u l a q.a q.b q.c q.d q.minimum q.first q.second q.separate
  rw [h.1,h.2] at cd
  let W := (A ∩ B) ∪ (A ∩ C) ∪ (B ∩ C)
  have f : Frame F W A B C := ⟨rfl,D,q,cd⟩
  have r : Rules F := ⟨u,l,a,s,e⟩
  obtain ⟨ab,ac,bc,_,cw,w⟩ := f.sizes r
  exact full_core_false u l q.c w cw (f.realize r)
    (no_common_out u l a q.a q.b q.c ab ac bc f.core cw)

theorem SearchedTypes.early (s : SearchedTypes F) : EarlyTypes F := by
  intro A B C D q
  have h := s q
  dsimp only at h ⊢
  tauto

end Rank36

#print axioms Rank36.closure77

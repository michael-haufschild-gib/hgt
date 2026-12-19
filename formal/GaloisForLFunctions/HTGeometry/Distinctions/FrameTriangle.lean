import GaloisForLFunctions.HTGeometry.Distinctions.ParityFrames

/-!
# Intersecting pairs and the exceptional four classes

With a base value of zero the nonzero values of a frame are pairs.
Any two meet. Either they share one point, or they comprise exactly
the three edges of a triangle. Both alternatives suffice.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Observations

open Records Laws

namespace Maps

variable {X Y : Type*} {v : X → Set Y} {A B : Set Y} {a b c : Y}

theorem Short.cases (h : Short A) (n : A ≠ ∅) : A.ncard = 2 :=
  Set.ncard_eq_two.mpr (h.resolve_left n)

theorem Short.bound (h : Short A) : A.ncard ≤ 2 := by
  by_cases e : A = ∅
  · rw [e,Set.ncard_empty]; exact Nat.zero_le _
  exact (h.cases e).le

theorem meets (s : A.ncard = 2) (t : B.ncard = 2) (k : Short (toggle A B)) :
    ∃ i ∈ A, i ∈ B := by
  have p := Set.ncard_eq_two.mp s
  have q := Set.ncard_eq_two.mp t
  have w := toggle_count (Short.finite (.inr p)) (Short.finite (.inr q))
  have u := k.bound
  by_contra n
  have e : A ∩ B = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun i l => n ⟨i,l.1,l.2⟩
  rw [e,Set.ncard_empty,s,t] at w
  omega

theorem Short.either (s : Short A) (n : A ≠ ∅) (p : a ≠ b)
    (k : Short (toggle {a,b} A)) : a ∈ A ∨ b ∈ A := by
  obtain ⟨i,u,j⟩ := meets (Set.ncard_pair p) (s.cases n) k
  rcases (show i = a ∨ i = b from u) with rfl|rfl
  · exact .inl j
  exact .inr j

theorem Short.sum (a b : Y) : Short (toggle ({a} : Set Y) {b}) := by
  by_cases p : a = b
  · exact .inl (by rw [p,toggle_same])
  exact .inr ⟨a,b,p,singleton_sum p⟩

theorem Short.star (p : a ≠ b) (q : a ≠ c) :
    Short (toggle ({a,b} : Set Y) {a,c}) := by
  rw [← singleton_sum p,← singleton_sum q,two_copies]
  exact Short.sum b c

/-- A single centre for all nonempty differences. -/
def Hub (v : X → Set Y) (a : Y) : Prop := ∀ x, v x ≠ ∅ → a ∈ v x

def triangle (a b c : Y) : Set (Set Y) := {∅,{a,b},{a,c},{b,c}}

theorem triangle_mem : A ∈ triangle a b c ↔
    A = ∅ ∨ A = {a,b} ∨ A = {a,c} ∨ A = {b,c} := Iff.rfl

def Exceptional (v : X → Set Y) : Prop :=
  ∃ a b c : Y, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ Set.range v = triangle a b c

namespace Frame
variable (h : Frame v) {o : X} (e : v o = ∅)
include h e

theorem short (x : X) : Short (v x) := by
  have k := h.2 o x
  rwa [e,zero_toggle] at k

theorem points (k : Hub v a) : ∃ f : X → Y, v = fun x => toggle {a} {f x} := by
  have t (x : X) : ∃ b, v x = toggle {a} {b} := by
    by_cases n : v x = ∅
    · exact ⟨a,n.trans (toggle_same _).symm⟩
    obtain ⟨b,m,w⟩ := opposite (a := ⟨v x,(h.short e x).cases n⟩) (k x n)
    exact ⟨b,w.trans (singleton_sum m.symm).symm⟩
  choose f i using t
  exact ⟨f,funext i⟩

theorem hits {x : X} (n : v x ≠ ∅) (p : a ≠ b) (k : {a,b} ∈ Set.range v) :
    a ∈ v x ∨ b ∈ v x := by
  obtain ⟨y,r⟩ := k
  exact (h.short e x).either n p (by rw [← r]; exact h.2 _ _)

theorem off {x : X} (n : v x ≠ ∅) (p : a ≠ b) (q : a ≠ c) (r : b ≠ c)
    (s : {a,b} ∈ Set.range v) (t : {a,c} ∈ Set.range v) (l : a ∉ v x) : v x = {b,c} :=
  two_in (a := ⟨v x,(h.short e x).cases n⟩) r
    ((h.hits e n p s).resolve_left l) ((h.hits e n q t).resolve_left l)

theorem fills (p : a ≠ b) (q : a ≠ c) (r : b ≠ c) (s : {a,b} ∈ Set.range v)
    (t : {a,c} ∈ Set.range v) (u : {b,c} ∈ Set.range v) : Set.range v = triangle a b c := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x,rfl⟩
    rw [triangle_mem]
    by_cases n : v x = ∅
    · exact .inl n
    by_cases l : a ∈ v x
    · rcases h.hits e n r u with i|j
      · exact .inr (.inl (two_in (a := ⟨v x,(h.short e x).cases n⟩) p l i))
      exact .inr (.inr (.inl (two_in (a := ⟨v x,(h.short e x).cases n⟩) q l j)))
    exact .inr (.inr (.inr (h.off e n p q r s t l)))
  intro A i
  rcases triangle_mem.mp i with rfl|rfl|rfl|rfl
  · exact ⟨o,e⟩
  · exact s
  · exact t
  exact u

theorem dichotomy (d : ∃ x, v x ≠ ∅) : (∃ a, Hub v a) ∨ Exceptional v := by
  obtain ⟨x,n⟩ := d
  obtain ⟨a,b,p,w⟩ := (h.short e x).resolve_left n
  have s : {a,b} ∈ Set.range v := ⟨x,w⟩
  by_cases g : Hub v b
  · exact .inl ⟨b,g⟩
  by_cases k : Hub v a
  · exact .inl ⟨a,k⟩
  simp only [Hub,not_forall] at g k
  obtain ⟨y,m,u⟩ := g
  obtain ⟨z,l,j⟩ := k
  have i := (h.hits e m p s).resolve_right u
  obtain ⟨c,q,f⟩ := opposite (a := ⟨v y,(h.short e y).cases m⟩) i
  change v y = {a,c} at f
  have t : {a,c} ∈ Set.range v := ⟨y,f⟩
  have r : b ≠ c := fun b' => u (by rw [f,b']; exact .inr rfl)
  exact .inr ⟨a,b,c,p,q.symm,r,h.fills e p q.symm r s t ⟨z,h.off e l p q.symm r s t j⟩⟩

end Frame

theorem Exceptional.no_hub (h : Exceptional v) (d : Y) : ¬Hub v d := by
  obtain ⟨a,b,c,p,q,r,k⟩ := h
  intro m
  have i {j l : Y} (s : ({j,l} : Set Y) ∈ triangle a b c) : d = j ∨ d = l := by
    obtain ⟨x,w⟩ := (show ({j,l} : Set Y) ∈ Set.range v from k.symm ▸ s)
    have t := m x (by rw [w]; exact fun e => Set.eq_empty_iff_forall_notMem.mp e j (.inl rfl))
    rw [w] at t
    exact t
  have s := i (j := a) (l := b) (.inr (.inl rfl))
  have t := i (j := a) (l := c) (.inr (.inr (.inl rfl)))
  have u := i (j := b) (l := c) (.inr (.inr (.inr rfl)))
  rcases s with s|s
  · rw [s] at u; exact q (u.resolve_left p)
  rw [s] at t
  exact r (t.resolve_left p.symm)

theorem triangle_short (p : a ≠ b) (q : a ≠ c) (r : b ≠ c) (i : A ∈ triangle a b c) :
    Short A := by
  rcases triangle_mem.mp i with rfl|rfl|rfl|rfl
  · exact .inl rfl
  · exact .inr ⟨_,_,p,rfl⟩
  · exact .inr ⟨_,_,q,rfl⟩
  exact .inr ⟨_,_,r,rfl⟩

theorem triangle_frame (p : a ≠ b) (q : a ≠ c) (r : b ≠ c)
    (i : Set.range v ⊆ triangle a b c) : Frame v := by
  have w (x : X) := i (Set.mem_range_self x)
  refine ⟨fun x => (triangle_short p q r (w x)).finite,?_⟩
  intro x y
  have s := triangle_short p q r (w x)
  have t := triangle_short p q r (w y)
  rcases triangle_mem.mp (w x) with u|u|u|u
  · rw [u,zero_toggle]; exact t
  all_goals
    rcases triangle_mem.mp (w y) with l|l|l|l
    · rw [l,toggle_zero]; exact s
    all_goals rw [u,l]
  all_goals
    first
    | exact .inl (toggle_same _)
    | exact Short.star p q
    | exact Short.star q p
    | rw [Set.pair_comm a b]; exact Short.star p.symm r
    | rw [Set.pair_comm a b]; exact Short.star r p.symm
    | rw [Set.pair_comm a c,Set.pair_comm b c]; exact Short.star q.symm r.symm
    | rw [Set.pair_comm a c,Set.pair_comm b c]; exact Short.star r.symm q.symm

theorem Exceptional.frame (h : Exceptional v) : Frame v := by
  obtain ⟨a,b,c,p,q,r,w⟩ := h
  exact triangle_frame p q r w.le

#print axioms meets
#print axioms Frame.points
#print axioms Frame.dichotomy
#print axioms Exceptional.no_hub
#print axioms triangle_frame
#print axioms Exceptional.frame

end Maps

end Observations

end GaloisForLFunctions.HTGeometry.Distinctions

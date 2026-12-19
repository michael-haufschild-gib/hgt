import GaloisForLFunctions.HTGeometry.UniformObservations.ReturnTest
import GaloisForLFunctions.HTGeometry.UniformObservations.OrderRigidity

/-!
# Universal associative extension of an untyped source

Maps are injections preserving and reflecting excluded pairs. No
compatibility with any operation or orientation is imposed on the maps.
For a connected source passing the parity test, every such map to a
source admitting associative composition extends uniquely across the
rectangle of recovered names. When both families are determined by
pairs these maps preserve and reflect every joint test.
-/

namespace GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion

open LocalTests
open scoped Classical

universe u v
variable {E : Type u} {F : Type v} {N : Set (Set E)} {M : Set (Set F)} {f : E → F}

def Faithful (N : Set (Set E)) (M : Set (Set F)) (f : E → F) : Prop :=
  Function.Injective f ∧ ∀ x y, Touch N x y ↔ Touch M (f x) (f y)

theorem Faithful.all_sets (h : Faithful N M f) (a : Flag N) (b : Flag M) (s : Set E) :
    s ∈ N ↔ f '' s ∈ M := by
  rw [a s, b (f '' s)]
  constructor
  · rintro p _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ e
    exact congrArg f (p hx hy ((h.2 _ _).mpr e))
  · intro p x hx y hy e
    exact h.1 (p ⟨_,hx,rfl⟩ ⟨_,hy,rfl⟩ ((h.2 _ _).mp e))

theorem Faithful.joined (h : Faithful N M f) {x y : E} (p : Joined N x y) :
    Joined M (f x) (f y) := by
  induction p with
  | refl => exact .refl
  | tail _ t ih => exact ih.tail ((h.2 _ _).mp t)

def Faithful.pull (h : Faithful N M f) (t : Roles M) : Roles N where
  left := Setoid.ker fun e => t.row (f e)
  right := Setoid.ker fun e => t.col (f e)
  cover _ _ := (h.2 _ _).trans (t.touch _ _)
  separate _ _ l r := h.1 (t.separates (Prod.ext l r))

theorem Faithful.align (h : Faithful N M f) (t : Roles M) (s : Roles N)
    (c : Connected N) : ∃ u : Roles M, s = h.pull u := by
  rcases s.unique c (h.pull t) with e|e
  · exact ⟨t,e⟩
  · exact ⟨t.swap,e⟩

namespace Roles

variable (t : Roles M)

/-- Two non-touching alternatives have at most two common neighbours. -/
private theorem cross {a b x : F} (ne : ¬ Touch M a b)
    (p : Touch M a x) (q : Touch M x b) :
    (t.left a x ∧ t.right b x) ∨ (t.right a x ∧ t.left b x) := by
  rcases (t.cover _ _).mp p with l|r <;> rcases (t.cover _ _).mp q with u|v
  · exact (ne ((t.cover _ _).mpr (.inl (t.left.iseqv.trans l u)))).elim
  · exact .inl ⟨l,t.right.iseqv.symm v⟩
  · exact .inr ⟨r,t.left.iseqv.symm u⟩
  · exact (ne ((t.cover _ _).mpr (.inr (t.right.iseqv.trans r v)))).elim

private theorem agree {a b x y : F} (p : t.left a x ∧ t.right b x)
    (q : t.left a y ∧ t.right b y) : x = y :=
  t.separate (t.left.iseqv.trans (t.left.iseqv.symm p.1) q.1)
    (t.right.iseqv.trans (t.right.iseqv.symm p.2) q.2)

include t in
theorem fourth_unique {a b p q r : F} (ne : ¬ Touch M a b)
    (ap : Touch M a p) (pb : Touch M p b) (aq : Touch M a q) (qb : Touch M q b)
    (ar : Touch M a r) (rb : Touch M r b) (u : q ≠ p) (v : r ≠ p) : q = r := by
  have h (x) (l : Touch M a x) (k : Touch M x b) := t.cross ne l k
  rcases h p ap pb with p'|p'
  · have q' := (h q aq qb).resolve_left (fun g => u (t.agree g p'))
    have r' := (h r ar rb).resolve_left (fun g => v (t.agree g p'))
    exact t.swap.agree q' r'
  · have q' := (h q aq qb).resolve_right (fun g => u (t.swap.agree g p'))
    have r' := (h r ar rb).resolve_right (fun g => v (t.swap.agree g p'))
    exact t.agree q' r'

variable (s : Roles N)

abbrev rectangle := Order.matchings s.L s.R

def mark (a : E) : s.L × s.R := (s.row a, s.col a)

theorem marked : Faithful N s.rectangle s.mark :=
  ⟨s.separates,fun a b => (s.touch a b).trans (Order.touches (s.mark a) (s.mark b)).symm⟩

theorem rectangular_flag : Flag s.rectangle :=
  (show Presents s.rectangle Prod.fst Prod.snd from
    ⟨fun _ _ h => h,fun _ => Iff.rfl⟩).flag

theorem rectangular_law :
    ∃ T, Admissible s.rectangle T ∧ Associative T := by
  have g : Presents s.rectangle Prod.fst Prod.snd := ⟨fun _ _ h => h,fun _ => Iff.rfl⟩
  have full : Fills g.roles := fun a _ c _ _ => ⟨(a.1,c.2),rfl,rfl⟩
  exact ⟨_,table_admissible g.roles,full.associative⟩

private theorem extends_aligned (c : Connected N) (h : Faithful N M f) (sq : Squares M)
    (aligned : s = h.pull t) :
    ∃ g, Faithful s.rectangle M g ∧ ∀ e, g (s.mark e) = f e := by
  have left (a b) : s.row a = s.row b ↔ t.row (f a) = t.row (f b) := by
    rw [row, row, Quotient.eq]
    rw [aligned]
    rfl
  have right (a b) : s.col a = s.col b ↔ t.col (f a) = t.col (f b) := by
    rw [col, col, Quotient.eq]
    rw [aligned]
    rfl
  have cl := (fills_iff_closed t).mp ((fills_iff_squares t).mpr sq)
  have pick (p : s.L × s.R) :
      ∃ z, (∀ a, s.row a = p.1 → t.row z = t.row (f a)) ∧
        (∀ b, s.col b = p.2 → t.col z = t.col (f b)) := by
    rcases p with ⟨x,y⟩
    obtain ⟨a,rfl⟩ := s.row_onto x
    obtain ⟨b,rfl⟩ := s.col_onto y
    obtain ⟨z,l,r⟩ := t.generated t.observed_at cl (h.joined (c a b))
    exact ⟨z,fun a' e => l.trans ((left a' a).mp e).symm,
      fun b' e => r.trans ((right b' b).mp e).symm⟩
  choose g hg using pick
  have cmp (p q : s.L × s.R) :
      (p.1 = q.1 ↔ t.row (g p) = t.row (g q)) ∧
      (p.2 = q.2 ↔ t.col (g p) = t.col (g q)) := by
    obtain ⟨a,ha⟩ := s.row_onto p.1
    obtain ⟨b,hb⟩ := s.row_onto q.1
    obtain ⟨d,hd⟩ := s.col_onto p.2
    obtain ⟨e,he⟩ := s.col_onto q.2
    rw [(hg p).1 a ha, (hg q).1 b hb, (hg p).2 d hd, (hg q).2 e he, ← left, ← right,
      ha, hb, hd, he]
    exact ⟨Iff.rfl,Iff.rfl⟩
  refine ⟨g,⟨?_,?_⟩,?_⟩
  · intro p q eq
    exact Prod.ext ((cmp p q).1.mpr (congrArg t.row eq)) ((cmp p q).2.mpr (congrArg t.col eq))
  · intro p q
    exact (Order.touches _ _).trans
      ((or_congr (cmp p q).1 (cmp p q).2).trans (t.touch _ _).symm)
  · intro a
    exact t.separates (Prod.ext ((hg _).1 a rfl) ((hg _).2 a rfl))

include t in
private theorem unique_on_corners (c : Connected N) {g k : s.L × s.R → F}
    (u : Faithful s.rectangle M g) (v : Faithful s.rectangle M k)
    (same : ∀ e, g (s.mark e) = k (s.mark e)) : g = k := by
  funext p
  rcases p with ⟨x,y⟩
  apply (s.full_iff.mpr c x y) (fun i j => g (i,j) = k (i,j))
  · rintro _ _ ⟨e,rfl,rfl⟩
    exact same e
  · intro i j test
    obtain ⟨a,b,l,m,r⟩ := (corner_iff _ _ _ _ _).mp test
    by_cases e : i = a
    · subst a
      exact r
    by_cases d : j = b
    · subst b
      exact l
    have ne : ¬ Touch M (g (i,b)) (g (a,j)) := by
      rw [← u.2, Order.touches]
      exact fun h => h.elim e (Ne.symm d)
    apply t.fourth_unique (p := g (a,b)) ne
    · exact (u.2 _ _).mp ((Order.touches _ _).mpr (.inr rfl))
    · exact (u.2 _ _).mp ((Order.touches _ _).mpr (.inl rfl))
    · exact (u.2 _ _).mp ((Order.touches _ _).mpr (.inl rfl))
    · exact (u.2 _ _).mp ((Order.touches _ _).mpr (.inr rfl))
    · rw [l]
      exact (v.2 _ _).mp ((Order.touches _ _).mpr (.inl rfl))
    · rw [r]
      exact (v.2 _ _).mp ((Order.touches _ _).mpr (.inr rfl))
    · exact fun p => e (congrArg Prod.fst (u.1 p))
    · rw [m]
      exact fun p => e (congrArg Prod.fst (v.1 p))

/-- The embedding need only preserve distinctions and the pairwise exclusions.
It neither names the two roles nor intertwines a given composition. -/
theorem universal (c : Connected N) (h : Faithful N M f)
    (law : ∃ T, Admissible M T ∧ Associative T) :
    ∃! g, Faithful s.rectangle M g ∧ ∀ e, g (s.mark e) = f e := by
  obtain ⟨parity,sq⟩ := (associative_exists_iff M).mp law
  obtain ⟨t⟩ := (roles_iff M).mpr parity
  obtain ⟨w,eq⟩ := h.align t s c
  obtain ⟨g,u,p⟩ := extends_aligned w s c h sq eq
  refine ⟨g,⟨u,p⟩,?_⟩
  rintro k ⟨v,q⟩
  exact unique_on_corners t s c v u (fun a => (q a).trans (p a).symm)

theorem lower_bound [Fintype E] [Fintype F] (c : Connected N) (h : Faithful N M f)
    (law : ∃ T, Admissible M T ∧ Associative T) :
    Fintype.card s.L * Fintype.card s.R ≤ Fintype.card F := by
  obtain ⟨g,hg,_⟩ := (s.universal c h law).exists
  rw [← Fintype.card_prod]
  exact Fintype.card_le_of_injective g hg.1

end Roles

#print axioms Faithful.all_sets
#print axioms Roles.fourth_unique
#print axioms Roles.rectangular_law
#print axioms Roles.universal
#print axioms Roles.lower_bound

end GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion

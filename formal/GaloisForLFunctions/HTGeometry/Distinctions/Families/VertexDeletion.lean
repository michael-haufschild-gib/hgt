import GaloisForLFunctions.HTGeometry.Distinctions.Families.GeneratorDuality
import GaloisForLFunctions.HTGeometry.Distinctions.Families.Totals

/-!
# Which vertices are necessary on a row?

A deletion fails precisely when some remaining vertex needs the
deleted vertex on every legal subrow containing it. On unions of
sets of size at most two, a remaining vertex can need at most one
other vertex.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Families

variable {I J : Type*} {D : Set (Set I)} {E : J → Set I} {R : Set I} {u v w : I}

def Needs (D : Set (Set I)) (R : Set I) (v u : I) :=
  v ≠ u ∧ ∀ T ∈ D, T ⊆ R → v ∈ T → u ∈ T

def locked (D : Set (Set I)) (R : Set I) := {u ∈ R | R \ {u} ∉ D}

def dependent (D : Set (Set I)) (R : Set I) := {v ∈ R | ∃ u ∈ R, Needs D R v u}

theorem locked_iff (p : u ∈ R) :
    u ∈ locked (generated E) R ↔ ∃ v ∈ R, Needs (generated E) R v u := by
  constructor
  · intro n
    by_contra z
    apply n.2
    intro v q
    by_contra b
    have g : Needs (generated E) R v u := by
      refine ⟨q.2,fun T t l m => ?_⟩
      obtain ⟨j,h,d⟩ := t v m
      by_contra w
      exact b ⟨j,h,fun x a => ⟨l (d a),fun e => w ((show x = u from e) ▸ d a)⟩⟩
    exact z ⟨v,q.1,g⟩
  rintro ⟨v,q,h⟩
  exact ⟨p,fun s => (h.2 _ s Set.sdiff_subset ⟨q,h.1⟩).2 rfl⟩

theorem dependent_of_lock (p : u ∈ locked (generated E) R) :
    (dependent (generated E) R).Nonempty := by
  obtain ⟨v,b,m⟩ := (locked_iff (E := E) p.1).mp p
  exact ⟨v,b,u,p.1,m⟩

variable [Finite I]

theorem one_need (h : ∀ j, (E j).ncard ≤ 2) (r : R ∈ generated E) (p : v ∈ R)
    (a : Needs (generated E) R v u) (b : Needs (generated E) R v w) : u = w := by
  obtain ⟨j,m,l⟩ := r v p
  have i := a.2 _ (generator E j) l m
  have k := b.2 _ (generator E j) l m
  by_contra q
  exact (h j).not_gt ((Set.two_lt_ncard (Set.toFinite _)).mpr
    ⟨v,m,u,i,w,k,a.1,b.1,q⟩)

theorem graph_deletions (h : ∀ j, (E j).ncard ≤ 2) (r : R ∈ generated E) :
    (locked (generated E) R).ncard ≤ (dependent (generated E) R).ncard := by
  have g (i) (p : i ∈ locked (generated E) R) := (locked_iff (E := E) p.1).mp p
  let f (i : I) := if p : i ∈ locked (generated E) R then (g i p).choose else i
  have b (i) (p : i ∈ locked (generated E) R) :
      f i ∈ R ∧ Needs (generated E) R (f i) i := by
    rw [show f i = (g i p).choose from dif_pos p]
    exact (g i p).choose_spec
  refine Set.ncard_le_ncard_of_injOn f (fun i p => ⟨(b i p).1,i,p.1,(b i p).2⟩) ?_
  intro i p j q e
  exact one_need h r (b i p).1 (b i p).2 (e.symm ▸ (b j q).2)

/-- If every nonempty legal row can be enlarged inside R, a locked
vertex is necessary for every other vertex of R. -/
theorem upper_deletions
    (h : ∀ S ∈ generated E, S.Nonempty → ∀ T, S ⊆ T → T ⊆ R → T ∈ generated E) :
    (locked (generated E) R).ncard ≤ (dependent (generated E) R).ncard := by
  have b (v) (p : v ∈ R) (u) (q : u ∈ locked (generated E) R) (e : v ≠ u) :
      v ∈ dependent (generated E) R := by
    refine ⟨p,u,q.1,e,fun S s l m => ?_⟩
    by_contra w
    exact q.2 (h S s ⟨v,m⟩ _ (fun i f => ⟨l f,fun z => w ((show i = u from z) ▸ f)⟩)
      Set.sdiff_subset)
  by_cases a : locked (generated E) R ⊆ dependent (generated E) R
  · exact Set.ncard_le_ncard a
  obtain ⟨u,p,n⟩ := Set.not_subset.mp a
  have l : locked (generated E) R ⊆ {u} :=
    fun v q => by_contra fun z => n (b u p.1 v q (fun f => z f.symm))
  have d := Set.ncard_le_ncard l
  rw [Set.ncard_singleton] at d
  exact d.trans ((Set.ncard_pos (Set.toFinite _)).mpr (dependent_of_lock p))

#print axioms locked_iff
#print axioms dependent_of_lock
#print axioms one_need
#print axioms graph_deletions
#print axioms upper_deletions

end GaloisForLFunctions.HTGeometry.Distinctions.Families

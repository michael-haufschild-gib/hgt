import GaloisForLFunctions.HTGeometry.Distinctions.CanonicalIncidence

/-!
# Witnesses for indispensable questions

A question is indispensable when it alone distinguishes
two states. A map with those two possible outputs can copy that
question. Every separating family that can read this map must
recover the very same question without any choice of polarity.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Dynamics

open Records Laws Contrast Observations

namespace Incidence

variable {X I : Type*} {F : I → X → X} {A : Set I}
  {M N : Set (X → X)} {B C : Set (Bit X)} {p q : Bit X}
  {f g : X → X} {x y z : X}

def Exposed (B : Set (Bit X)) (p : Bit X) :=
  ∃ x y, ¬ p.obs x y ∧ ∀ q ∈ B, ¬ q.obs x y → q = p

def Basis (B : Set (Bit X)) := Separates B ∧ ∀ p ∈ B, Exposed B p

theorem expose (h : Separates B) (_b : p ∈ B) :
    Exposed B p ↔ ¬ Separates (B \ {p}) := by
  constructor
  · rintro ⟨x,y,n,t⟩ m
    have u := m x y fun q a => by_contra fun v => a.2 (t q a.1 v)
    exact n (u ▸ p.obs.refl x)
  intro k
  by_contra t
  apply k
  intro x y m
  have a : ∀ q ∈ B, ¬ q.obs x y → q = p :=
    fun q e w => by_contra fun u => w (m q ⟨e,u⟩)
  have s : p.obs x y := by_contra fun v => t ⟨_,_,v,a⟩
  exact h x y fun q e => by_contra fun v => v ((a _ e v).symm ▸ s)

theorem basis_iff : Basis B ↔ Separates B ∧ ∀ C ⊆ B, Separates C → B ⊆ C := by
  constructor
  · rintro ⟨s,l⟩
    exact ⟨s,fun _ m t p b => by_contra fun z =>
      (expose s b).mp (l p b) (t.mono fun _ a => ⟨m a,fun e => z (e ▸ a)⟩)⟩
  rintro ⟨s,l⟩
  exact ⟨s,fun _ b => (expose s b).mpr fun h =>
    (l _ (fun _ m => m.1) h b).2 rfl⟩

def copy (p : Bit X) (x y : X) (z : X) : X := if p.obs x z then x else y

theorem copy_same (p : Bit X) (e : q.obs x y) : Bit.restrict (copy p x y) q = 0 := by
  apply Bit.ext
  intro a b
  refine iff_of_true ?_ (Bit.zero_at _ _)
  change q.obs (copy p x y a) (copy p x y b)
  unfold copy
  split <;> split <;> first | exact q.obs.refl _ | exact e | exact q.obs.symm e

theorem copy_apart (p : Bit X) (e : ¬ q.obs x y) : Bit.restrict (copy p x y) q = p := by
  apply Bit.ext
  intro a b
  change q.obs (copy p x y a) (copy p x y b) ↔ p.obs a b
  rw [Maps.narrow_triangle p.small x a b]
  have n : ¬ q.obs y x := fun u => e (q.obs.symm u)
  by_cases i : p.obs x a <;> by_cases j : p.obs x b <;>
    simp [copy,i,j,e,n]

theorem copy_iff (n : ¬ p.obs x y) :
    copy p x y ∈ maps B ↔ ∀ q ∈ B, ¬ q.obs x y → q = p := by
  constructor
  · intro m q b t
    have u := m q b
    rw [reads,copy_apart p t] at u
    exact (u.resolve_left (fun e => n (e.symm ▸ Bit.zero_at _ _))).symm
  intro t q b
  by_cases e : q.obs x y
  · exact Or.inl (copy_same p e)
  exact Or.inr ((copy_apart p e).trans (t _ b e).symm)

def required (M : Set (X → X)) :=
  {p | ∃ x y, ¬ p.obs x y ∧ copy p x y ∈ M}

theorem exposed_iff : Exposed B p ↔ p ∈ required (maps B) :=
  ⟨fun ⟨x,y,n,t⟩ => ⟨x,y,n,(copy_iff n).mpr t⟩,
    fun ⟨x,y,n,t⟩ => ⟨x,y,n,(copy_iff n).mp t⟩⟩

theorem necessary (h : Separates B) (l : M ⊆ maps B) : required M ⊆ B := by
  rintro p ⟨x,y,n,t⟩
  by_contra z
  have e := h x y fun q b => by_contra fun w => z (((copy_iff n).mp (l t) _ b w) ▸ b)
  exact n (e ▸ p.obs.refl x)

theorem Basis.recover (b : Basis B) : required (maps B) = B :=
  Set.Subset.antisymm (necessary b.1 Set.Subset.rfl) fun _ p => exposed_iff.mp (b.2 _ p)

#print axioms basis_iff
#print axioms copy_apart
#print axioms copy_iff
#print axioms exposed_iff
#print axioms necessary
#print axioms Basis.recover

end Incidence

end Dynamics

end GaloisForLFunctions.HTGeometry.Distinctions

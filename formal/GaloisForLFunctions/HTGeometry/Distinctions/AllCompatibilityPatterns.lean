import GaloisForLFunctions.HTGeometry.Distinctions.AllCosetModels

/-!
# Which families of changes can be observed together?

The only universal restrictions are closure under taking subsets,
the empty family and finite character. Every such family occurs
already for commuting involutions. One may use a full orbit and
one folded orbit for each minimal forbidden set.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Dynamics

open Records Laws Contrast Observations

variable {X I : Type*} {F : I → X → X} {A B D E : Set I} {i j : I}
  {f g : X → X} {P Q : Set X} {x y z : X}

variable {M N : Set (Set I)}

def line (D : Set I) : Set (Set I) := {∅,D}

theorem line_linear (D : Set I) : Linear (line D) := by
  refine ⟨Or.inl rfl,?_⟩
  rintro S T (rfl|rfl) (rfl|rfl) <;> simp [line,toggle_same,toggle_zero,zero_toggle]

def model (M : Set (Set I)) := switches Set.univ (fun d : ↥(insert ∅ M : Set (Set I)) => line d.val)

theorem model_works (M : Set (Set I)) (A : Set I) :
    CommutingInvolutions (model M) A :=
  (switches_regular _ _).down (Set.subset_univ _)

theorem model_rule (M : Set (Set I)) (A : Set I) :
    Observable (model M) A ↔ ∀ D ∈ M, D ∈ parts A → D = ∅ := by
  unfold model
  rw [common_relations (Set.subset_univ _) (fun _ => line_linear _)]
  constructor
  · intro k D d a
    have t := k ⟨D,Or.inr d⟩ ⟨∅,Or.inl rfl⟩
    have g : D ∈ line ∅ ∩ parts A := t.le ⟨Or.inr rfl,a⟩
    exact g.1.elim id id
  intro k
  have s (i : ↥(insert ∅ M : Set (Set I))) : line i.val ∩ parts A = {∅} := by
    ext T
    constructor
    · rintro ⟨p|p,a⟩
      · exact p
      change T = i.val at p
      subst T
      exact i.property.elim id (fun m => k _ m a)
    rintro rfl
    exact ⟨Or.inl rfl,(parts_linear A).1⟩
  exact fun i j => (s i).trans (s j).symm

def spectrum (F : I → X → X) := {A | Observable F A}

def Finitary (M : Set (Set I)) :=
  ∅ ∈ M ∧ ∀ A, A ∈ M ↔ ∀ D ∈ parts A, D ∈ M

def forbidden (M : Set (Set I)) := {A | A ∉ M ∧ ∀ D ⊂ A, D ∈ M}

theorem spectral (F : I → X → X) : Finitary (spectrum F) :=
  ⟨empty _,fun _ => ⟨fun o _ d => Observable.down o d.2,fun k =>
    compact.mpr fun _ l t => k _ ⟨t,l⟩⟩⟩

theorem Finitary.restrict (m : Finitary M) (a : A ∈ M) (l : B ⊆ A) : B ∈ M :=
  (m.2 _).mpr fun _ d => (m.2 _).mp a _ (part_subset d l)

theorem Finitary.failure (m : Finitary M) (n : A ∉ M) :
    ∃ D ∈ forbidden M, D ∈ parts A := by
  have t : ∃ D ∈ parts A, D ∉ M :=
    by_contra fun q => n ((m.2 _).mpr fun _ d => by_contra fun v => q ⟨_,d,v⟩)
  obtain ⟨D,d,k⟩ := t
  let H := {B | B ⊆ D ∧ B ∉ M}
  have u : H.Finite := d.1.finite_subsets.subset fun _ z => z.1
  obtain ⟨B,⟨b,v⟩,l⟩ := u.exists_minimal ⟨D,Set.Subset.rfl,k⟩
  exact ⟨B,⟨v,fun _ q => by_contra fun e => q.2 (l ⟨q.1.trans b,e⟩ q.1)⟩,
    d.1.subset b,b.trans d.2⟩

theorem realize (m : Finitary M) : spectrum (model (forbidden M)) = M := by
  ext A
  change Observable (model (forbidden M)) A ↔ _
  rw [model_rule]
  constructor
  · intro g
    by_contra n
    obtain ⟨D,d,t⟩ := m.failure n
    exact d.1 ((g D d t).symm ▸ m.1)
  intro a D d k
  exact (d.1 (m.restrict a k.2)).elim

theorem same_spectrum (F : I → X → X) :
    spectrum (model (forbidden (spectrum F))) = spectrum F := realize (spectral F)

universe u

theorem all_spectra {I : Type u} (M : Set (Set I)) :
    (∃ (X : Type u) (F : I → X → X), CommutingInvolutions F Set.univ ∧ spectrum F = M) ↔
      Finitary M :=
  ⟨fun ⟨_,F,_,e⟩ => e ▸ spectral F,
    fun m => ⟨_,_,model_works _ _,realize m⟩⟩

theorem finite_spectra {I : Type u} [Finite I] (M : Set (Set I)) :
    (∃ (X : Type u) (_ : Finite X) (F : I → X → X),
      CommutingInvolutions F Set.univ ∧ spectrum F = M) ↔
      ∅ ∈ M ∧ ∀ A ∈ M, ∀ B ⊆ A, B ∈ M := by
  constructor
  · rintro ⟨_,_,F,_,rfl⟩
    exact ⟨empty F,fun _ o _ l => Observable.down o l⟩
  rintro ⟨e,l⟩
  have m : Finitary M := ⟨e,fun A => ⟨fun a _ d => l A a _ d.2,
    fun k => k A (whole (Set.toFinite _))⟩⟩
  refine ⟨_,?_,_,model_works _ _,realize m⟩
  unfold Bundle
  infer_instance

#print axioms model_works
#print axioms model_rule
#print axioms spectral
#print axioms Finitary.failure
#print axioms realize
#print axioms same_spectrum
#print axioms all_spectra
#print axioms finite_spectra

end Dynamics

end GaloisForLFunctions.HTGeometry.Distinctions

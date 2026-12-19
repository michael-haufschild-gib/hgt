import GaloisForLFunctions.HTGeometry.Distinctions.ResetAlgebra

/-!
# Which observations have an admissible erasure?

Choose a representative of each class. The choice works exactly
when every observation on the chosen slice is its quotient by
the class relation. The slice uniquely specifies the map.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Dynamics

open Records Laws Contrast Observations

namespace Retractions

variable {X : Type*} {H : Set (Setoid X)} {K L J : Setoid X} {f g : X → X} {x y z : X}

def Splits (H : Set (Setoid X)) (K : Setoid X) :=
  ∃ f, Reset H f ∧ Setoid.ker f = K

def Slice (H : Set (Setoid X)) (K : Setoid X) (S : Set X) :=
  (∀ x, ∃! y, y ∈ S ∧ K x y) ∧
  ∀ L ∈ H, ∀ x ∈ S, ∀ y ∈ S, (K ⊔ L) x y → L x y

theorem Reset.slice (p : Reset H f) :
    Slice H (Setoid.ker f) (Set.range f) := by
  constructor
  · intro x
    refine ⟨f x,⟨⟨x,rfl⟩,Setoid.ker_def.mpr (p.2.2 x).symm⟩,?_⟩
    rintro _ ⟨⟨y,rfl⟩,h⟩
    exact (p.2.2 y).symm.trans (Setoid.ker_def.mp h).symm
  rintro L k _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ h
  rw [← p.trace (included H k),Setoid.comap_rel,p.2.2,p.2.2] at h
  exact h

theorem Slice.realize {S : Set X} (s : Slice H K S) (k : K ∈ closure H) :
    ∃! f, Reset H f ∧ Setoid.ker f = K ∧ Set.range f = S := by
  choose f a b using fun x => ExistsUnique.exists (s.1 x)
  have eq (x y : X) (p : y ∈ S) (q : K x y) : y = f x :=
    (s.1 x).unique ⟨p,q⟩ ⟨a _,b _⟩
  have ker : Setoid.ker f = K := by
    apply Setoid.ext
    intro x y
    rw [Setoid.ker_def]
    exact ⟨fun h => K.trans (b x) (h.symm ▸ K.symm (b y)),fun h =>
      eq y _ (a x) (K.trans (K.symm h) (b x))⟩
  have adm : Admissible H f := by
    intro L l x y h
    let R := K ⊔ L
    have u (x : X) : R x (f x) := Setoid.le_def.mp le_sup_left (b x)
    have v : R x y := Setoid.le_def.mp le_sup_right h
    exact s.2 L l _ (a x) _ (a y) (R.trans (R.symm (u x)) (R.trans v (u y)))
  have fix (x) (h : x ∈ S) : f x = x := (eq x x h (K.refl _)).symm
  refine ⟨f,⟨⟨adm,ker.symm ▸ k,fun x => fix _ (a _)⟩,ker,
    Set.Subset.antisymm (by rintro _ ⟨x,rfl⟩; exact a x) (fun _ u => ⟨_,fix _ u⟩)⟩,?_⟩
  rintro g ⟨t,u,v⟩
  exact funext fun x => eq x _ (v.le ⟨x,rfl⟩) (by rw [← u,Setoid.ker_def,t.2.2])

theorem splits_iff : Splits H K ↔ K ∈ closure H ∧ ∃ S, Slice H K S := by
  constructor
  · rintro ⟨f,p,rfl⟩
    exact ⟨p.2.1,_,p.slice⟩
  rintro ⟨k,S,s⟩
  obtain ⟨f,⟨a,t,_⟩,_⟩ := s.realize k
  exact ⟨_,a,t⟩

theorem Splits.join (p : Splits H K) (q : Splits H L) : Splits H (K ⊔ L) := by
  obtain ⟨_,a,rfl⟩ := p
  obtain ⟨_,b,rfl⟩ := q
  exact ⟨_,a.comp b,a.product b⟩

#print axioms Reset.slice
#print axioms Slice.realize
#print axioms splits_iff
#print axioms Splits.join

end Retractions

end Dynamics

end GaloisForLFunctions.HTGeometry.Distinctions

import GaloisForLFunctions.HTGeometry.Distinctions.InjectionsOrConcentration

/-!
# Every admissible small image is retractable

The smaller cutoff is the sharp upper bound on singular
rank. Every nonempty set up to that size is the image of an
idempotent substitution.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements.Experiments

open Readings.Incidence.Changes

variable {X Y : Type*} {H : Set (Set X)} {D E : Set X} {f g k : X → X} {x y : X}
  {M : Set (X → X)}

namespace Rows

variable {Q : Type*} {a : Q → Set X} {i j l m p q : Q} {s t : Q → Q} {U V W : Set Q}

open Equiv

variable {b c n : ℕ}

theorem Concentrated.size (t : Concentrated s n) :
    (Set.range s).Finite ∧ (Set.range s).ncard ≤ n := by
  obtain ⟨i,k⟩ := t
  let V := (s ⁻¹' {i})ᶜ
  have r : V.Finite := Set.finite_of_encard_le_coe k.le
  have g : i ∉ s '' V := fun ⟨_,t,u⟩ => t u
  have e : Set.range s ⊆ insert i (s '' V) := by
    rintro _ ⟨z,rfl⟩
    by_cases a : s z = i
    · exact .inl a
    exact .inr ⟨z,a,rfl⟩
  have h := (r.image s).insert i
  refine ⟨h.subset e,(Set.ncard_le_ncard e h).trans ?_⟩
  rw [Set.ncard_insert_of_notMem g (r.image s)]
  have u := Set.ncard_image_le (f := s) r
  have y : V.encard < ↑n := k
  rw [← r.cast_ncard_eq,ENat.coe_lt_coe] at y
  omega

variable [Infinite Q]

theorem retract (k : Cutoffs a b c) (t : U.Finite) (p : U.Nonempty)
    (e : U.ncard ≤ min b c) :
    ∃ s : Q → Q, Valid a s ∧ ¬ Function.Injective s ∧ Set.range s = U ∧ s ∘ s = s := by
  obtain ⟨i,u⟩ := p
  let s (z : Q) := if z ∈ U then z else i
  have r (z : Q) : s z ∈ U := by
    unfold s
    split
    · assumption
    exact u
  have f (z) (m : z ∈ U) : s z = z := if_pos m
  have l : (s ⁻¹' {i})ᶜ ⊆ U \ {i} := by
    intro z w
    exact ⟨by_contra fun v => w (show s z = i from if_neg v),fun y =>
      w (show s z = i by rw [show z = i from y,f _ u])⟩
  have g := t.subset (show U \ {i} ⊆ U from fun _ b => b.1)
  have y : Concentrated s (min b c) := by
    refine ⟨i,(Set.encard_le_encard l).trans_lt ?_⟩
    rw [← g.cast_ncard_eq,ENat.coe_lt_coe,Set.ncard_sdiff_singleton_of_mem u]
    have h := Set.ncard_ne_zero_of_mem u t
    omega
  refine ⟨s,y.valid k,?_,Set.Subset.antisymm ?_ (fun z m => ⟨z,f _ m⟩),funext fun z =>
    f _ (r z)⟩
  · obtain ⟨z,m⟩ := t.exists_notMem
    intro a
    exact m (a ((show s z = i from if_neg m).trans (f _ u).symm) ▸ u)
  rintro _ ⟨z,rfl⟩
  exact r z

theorem singular_images (d : Reduced a) (k : Cutoffs a b c) :
    (∃ s : Q → Q, Valid a s ∧ ¬ Function.Injective s ∧ Set.range s = U) ↔
      U.Finite ∧ U.Nonempty ∧ U.ncard ≤ min b c := by
  constructor
  · rintro ⟨s,l,m,rfl⟩
    have z := (((all_substitutions d k).mp l).resolve_left m).size
    exact ⟨z.1,Set.range_nonempty _,z.2⟩
  rintro ⟨t,p,e⟩
  obtain ⟨s,l,m,v,_⟩ := retract k t p e
  exact ⟨s,l,m,v⟩

#print axioms Concentrated.size
#print axioms retract
#print axioms singular_images

end Rows

end Statements.Experiments

end GaloisForLFunctions.HTGeometry.Distinctions

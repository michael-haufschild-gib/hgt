import GaloisForLFunctions.HTGeometry.Distinctions.OrbitClassification
import GaloisForLFunctions.HTGeometry.Distinctions.CosetModels

/-!
# A concrete normal form for every system of commuting involutions

Each orbit is a coset space of finite subsets. One coset model
realizes any prescribed collection of linear stabilizers and every
system is equivalent to the model obtained from its own loops.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Dynamics

open Records Laws Contrast Observations

variable {X I : Type*} {F : I → X → X} {A B D E : Set I} {i j : I}
  {f g : X → X} {P Q : Set X} {x y z : X}

variable {J : Type*} {K L : Set (Set I)} {W : J → Set (Set I)} {u : J}

def centre (A : Set I) (W : J → Set (Set I)) (u : J) := atPart W u (parts_linear A).1

theorem along (d : D ∈ parts A) (p : Bundle A W) :
    (move (switches A W) D p).val.1 = p.val.1 := by rw [switches_move d]; rfl

theorem visits (p : Bundle A W) : p ∈ orbit (switches A W) A (centre A W p.val.1) := by
  obtain ⟨D,d,t⟩ := p.property
  refine ⟨_,d,?_⟩
  rw [switches_move d]
  apply Subtype.ext
  refine Prod.ext rfl ?_
  change coset (coset (W p.val.1) ∅) D = p.val.2
  rw [coset_zero,t]

def bundleOrbits (A : Set I) (W : J → Set (Set I)) :
    J ≃ orbits (switches A W) A where
  toFun u := region _ _ (centre A W u)
  invFun v := (origin v).val.1
  left_inv u := by
    obtain ⟨D,d,t⟩ := (switches_regular A W).same_region.mpr (region_origin
      (region (switches A W) A (centre A W u)))
    exact (congrArg (fun p => p.val.1) t).symm.trans (along d _)
  right_inv v := ((switches_regular A W).same_region.mp (visits (origin v))).symm.trans
    (region_origin v)

theorem model_types (l : Linear (W u)) (d : W u ⊆ parts A) :
    types (switches A W) A (bundleOrbits A W u) = W u := by
  have t := region_origin (bundleOrbits A W u)
  have g := switches_regular A W
  have s : origin (bundleOrbits A W u) ∈ orbit (switches A W) A (centre A W u) :=
    g.same_region.mpr t
  exact (stable_along g s).symm.trans (switches_stabilizer (centre A W u) l d)

theorem normal_form (h : CommutingInvolutions F A) :
    ∃ e : X ≃ Bundle A (types F A), Respects F (switches A (types F A)) A e := by
  apply (classification h (switches_regular A (types F A))).mpr
  exact ⟨bundleOrbits A _,fun u =>
    (model_types (W := types F A) (u := u) (h.stabilizer_linear _) (fun _ t => t.1)).symm⟩

theorem restricted_stabilizer (v : B ⊆ A) (l : ∀ u, Linear (W u)) (p : Bundle A W) :
    stabilizer (switches A W) B p = W p.val.1 ∩ parts B := by
  ext D
  constructor
  · rintro ⟨d,t⟩
    have a := part_subset d v
    exact ⟨(shift_fixed a p (l _)).mp ((switches_move a p).symm.trans t),d⟩
  rintro ⟨q,d⟩
  have a := part_subset d v
  exact ⟨d,(switches_move a p).trans ((shift_fixed a _ (l _)).mpr q)⟩

theorem common_relations (v : B ⊆ A) (l : ∀ u, Linear (W u)) :
    Observable (switches A W) B ↔ ∀ i j, W i ∩ parts B = W j ∩ parts B := by
  rw [stabilizer_test ((switches_regular A W).down v)]
  refine ⟨fun h i j => ?_,fun t x y => ?_⟩
  · have q := h (centre A W i) (centre A W j)
    rw [restricted_stabilizer v l,restricted_stabilizer v l] at q
    exact q
  rw [restricted_stabilizer v l,restricted_stabilizer v l,t x.val.1 y.val.1]

#print axioms visits
#print axioms bundleOrbits
#print axioms model_types
#print axioms normal_form
#print axioms restricted_stabilizer
#print axioms common_relations

end Dynamics

end GaloisForLFunctions.HTGeometry.Distinctions

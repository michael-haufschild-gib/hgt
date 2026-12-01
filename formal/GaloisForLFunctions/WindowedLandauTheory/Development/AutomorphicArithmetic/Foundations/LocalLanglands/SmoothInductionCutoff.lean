import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.SmoothInductionSupport

/-! Cutting off on a left-invariant subset stable under an open group of
right translations preserves smooth induction. This permits gluing
extensions supported on finitely many open double cosets. -/

noncomputable section

namespace Representation

variable {G W : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup W] [Module ℂ W] {P : Subgroup G} {ρ : Representation ℂ P W}

open Classical in
def smoothInductionCutoff (u : (coind P.subtype ρ).smoothVectors) (S : Set G)
    (hP : ∀ (p : P) (g : G), p.val * g ∈ S ↔ g ∈ S)
    {K : Subgroup G} (hK : IsOpen (K : Set G))
    (hS : ∀ (k : K) (g : G), g * k.val ∈ S ↔ g ∈ S) :
    (coind P.subtype ρ).smoothVectors := by
  let z : coindV P.subtype ρ := ⟨fun g => if g ∈ S then u.val.val g else 0, fun p g => by
    change (if p.val * g ∈ S then u.val.val (p.val * g) else 0) =
      ρ p (if g ∈ S then u.val.val g else 0)
    rw [hP]
    split_ifs
    · exact smoothInduction_equivariance P.subtype ρ u p g
    · rw [map_zero]⟩
  let U := (coind P.subtype ρ).vectorStabilizer u.val
  have hU : IsOpen (U : Set G) := ((coind P.subtype ρ).mem_smoothVectors u.val).mp u.2
  have hKU : IsOpen ((K ⊓ U : Subgroup G) : Set G) := hK.inter hU
  refine ⟨z, ((coind P.subtype ρ).mem_smoothVectors z).mpr
    ((coind P.subtype ρ).isOpen_vectorStabilizer_of_open_subgroup hKU ?_)⟩
  intro k hk
  apply Subtype.ext
  funext g
  change (if g * k ∈ S then u.val.val (g * k) else 0) =
    (if g ∈ S then u.val.val g else 0)
  rw [hS ⟨k, hk.1⟩ g]
  have he : coind P.subtype ρ k u.val = u.val := hk.2
  have heval : u.val.val (g * k) = u.val.val g :=
    congrArg (fun f : coindV P.subtype ρ => f.val g) he
  rw [heval]

open Classical in
@[simp] theorem smoothInductionCutoff_apply
    (u : (coind P.subtype ρ).smoothVectors) (S : Set G)
    (hP : ∀ (p : P) (g : G), p.val * g ∈ S ↔ g ∈ S)
    {K : Subgroup G} (hK : IsOpen (K : Set G))
    (hS : ∀ (k : K) (g : G), g * k.val ∈ S ↔ g ∈ S) (x : G) :
    (smoothInductionCutoff u S hP hK hS).val.val x =
      if x ∈ S then u.val.val x else 0 :=
  rfl

end Representation

#print axioms Representation.smoothInductionCutoff

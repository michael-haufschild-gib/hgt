import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.IndexTwoPadicCohomologyLength
import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.GaloisValuations.ContinuousConstSMulQuotient

/-! Restriction takes the Selmer group of a family of subgroups
to the Selmer group of their intersections with the smaller group.
For p-adic quotient coefficients at two, an index-two restriction
can lose at most one in length. -/

noncomputable section

open WindowedLandauTheory.GaloisCohomology

namespace ReciprocityTheory.Gal

variable {R G M : Type*} [CommRing R] [Group G] [TopologicalSpace G]
  [AddCommGroup M] [Module R M] [TopologicalSpace M]
  [IsTopologicalAddGroup M] [ContinuousConstSMul R M]
  (ρ : Representation R G M)

theorem resH1_eq_zero_of_subgroupOf (H K : Subgroup G) (x : H1 ρ)
    (hx : resH1 ρ K.subtype continuous_subtype_val x = 0) :
    resH1 (ρ.comp H.subtype) (K.subgroupOf H).subtype continuous_subtype_val
      (resH1 ρ H.subtype continuous_subtype_val x) = 0 := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  simp only [resH1, Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero] at hx ⊢
  obtain ⟨m, hm⟩ := (mem_coboundaries1 (ρ.comp K.subtype) _).mp hx
  refine (mem_coboundaries1 _ _).mpr ⟨m, fun u => ?_⟩
  exact hm ⟨u.val.val, u.property⟩

section Length

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

theorem length_sha1_le_add_one_of_index_two
    {G : Type*} [Group G] [TopologicalSpace G] {ι : Type*}
    (ρ : Representation ℤ_[2] G (QZ 2)) (H : Subgroup G) (K : ι → Subgroup G)
    (hρ : ContAction ρ) (hH : H.index ∣ 2) :
    Module.length ℤ_[2] (Sha1 ρ (fun i => (K i).subtype) (fun _ => continuous_subtype_val)) ≤
      Module.length ℤ_[2] (Sha1 (ρ.comp H.subtype)
        (fun i => ((K i).subgroupOf H).subtype) (fun _ => continuous_subtype_val)) + 1 := by
  let P := Sha1 ρ (fun i => (K i).subtype) (fun _ => continuous_subtype_val)
  let Q := Sha1 (ρ.comp H.subtype)
    (fun i => ((K i).subgroupOf H).subtype) (fun _ => continuous_subtype_val)
  let g := resH1 ρ H.subtype continuous_subtype_val
  have hPQ (x : P) : g x.val ∈ Q := by
    have hx := x.property
    simp only [P, Sha1, Submodule.mem_iInf, LinearMap.mem_ker] at hx
    simp only [Q, Sha1, Submodule.mem_iInf, LinearMap.mem_ker]
    exact fun i => resH1_eq_zero_of_subgroupOf ρ H (K i) x.val (hx i)
  let f := (g.comp P.subtype).codRestrict Q hPQ
  have hlen : Module.length ℤ_[2] P =
      Module.length ℤ_[2] f.ker + Module.length ℤ_[2] f.range := by
    apply Module.length_eq_add_of_exact f.ker.subtype f.rangeRestrict
      (Submodule.subtype_injective _) f.surjective_rangeRestrict
    rw [LinearMap.exact_iff, LinearMap.ker_rangeRestrict, Submodule.range_subtype]
  let j : f.ker →ₗ[ℤ_[2]] g.ker := P.subtype.restrict (fun _ hx => congrArg Subtype.val hx)
  have hj : Function.Injective j := by
    intro x y h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun a : g.ker => a.val) h
  have hker₀ : Module.length ℤ_[2] f.ker ≤ Module.length ℤ_[2] g.ker :=
    Module.length_le_of_injective (R := ℤ_[2]) (N := f.ker) (M := g.ker) j hj
  have hker := hker₀.trans (UpperTheory.V.Two.length_ker_resH1_le_one ρ H hρ hH)
  have hrange : Module.length ℤ_[2] f.range ≤ Module.length ℤ_[2] Q :=
    Module.length_le_of_injective f.range.subtype (Submodule.subtype_injective f.range)
  change Module.length ℤ_[2] P ≤ Module.length ℤ_[2] Q + 1
  rw [hlen, add_comm]
  exact add_le_add hrange hker

end Length

end ReciprocityTheory.Gal

#print axioms ReciprocityTheory.Gal.length_sha1_le_add_one_of_index_two

import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.PoitouTateSelmerLength

/-! The restriction map bounds integral second cohomology by the global
Selmer module and the sum of the local invariant lengths. -/

open NumberField ReciprocityTheory.Gal WindowedLandauTheory.GaloisCohomology
open GlobalTheory.TateLimit

namespace UpperTheory.V.LDataCardLeFinrank

theorem VLen_le_shaLen_add (hP : GlobalTheory.Published.PoitouTateDuality)
    (hF : LocalFinitenessK) (hT : LocalTateDualityK)
    {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    {l : ℕ} [Fact l.Prime] (hc : PTCase F l) (D : LData F Ω l) (e : ℤ) :
    VLen D e ≤ shaLen D e + sumLocalH0TwistLength D e := by
  classical
  have hf := fun r hr => finite_level D e hP hc r hr
  have hs := ptShaAt D e hF hT (fun r hr => (hf r hr).1)
    (fun r hr => (hf r hr).2.1) (hf 1 one_pos).2.2 hc
  let f := localH2 D e
  have hker : Sha2Zl D e = LinearMap.ker f := by
    change _ = LinearMap.ker (localH2 D e)
    rw [localH2, LinearMap.ker_pi]
    rfl
  have hlen := Module.length_eq_add_of_exact (LinearMap.ker f).subtype f.rangeRestrict
    (Submodule.subtype_injective _) f.surjective_rangeRestrict (by
      rw [LinearMap.exact_iff, Submodule.range_subtype, LinearMap.ker_rangeRestrict])
  have hloc (v : D.S) := local_tate_duality_h2_limit hF hT D e v
  rw [VLen, hlen, ← hker, hs]
  refine add_le_add le_rfl ?_
  have hsub := Module.length_le_of_injective (f := (LinearMap.range f).subtype) Subtype.val_injective
  refine hsub.trans (le_of_eq ?_)
  rw [Module.length_pi_of_fintype, sumLocalH0TwistLength]
  exact Finset.sum_congr rfl fun v _ => hloc v

end UpperTheory.V.LDataCardLeFinrank

#print axioms UpperTheory.V.LDataCardLeFinrank.VLen_le_shaLen_add

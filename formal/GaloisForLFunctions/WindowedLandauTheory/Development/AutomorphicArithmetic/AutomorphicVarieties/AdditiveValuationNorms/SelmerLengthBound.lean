import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.PoitouTateSelmerLength

/-! Poitou–Tate identifies Selmer length with the length of a
submodule of integral second cohomology. -/

open NumberField WindowedLandauTheory.GaloisCohomology

namespace UpperTheory.V.LDataCardLeFinrank

theorem ptCase_of_isTotallyComplex (F : Type) [Field F] [NumberField F] [IsTotallyComplex F]
    (l : ℕ) : PTCase F l :=
  Or.inr (NumberField.nrRealPlaces_eq_zero_iff.mpr inferInstance)

end UpperTheory.V.LDataCardLeFinrank

namespace UpperTheory.V.PropA

theorem shaLeV (hPT : GlobalTheory.Published.PoitouTateDuality)
    (hLF : LocalFinitenessK) (hLT : LocalTateDualityK)
    {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    {l : ℕ} [Fact l.Prime] (hc : PTCase F l) (D : LData F Ω l) (e : ℤ) :
    shaLen D e ≤ VLen D e := by
  have hf := fun r hr => GlobalTheory.TateLimit.finite_level D e hPT hc r hr
  have hs := GlobalTheory.TateLimit.ptShaAt D e hLF hLT (fun r hr => (hf r hr).1)
    (fun r hr => (hf r hr).2.1) (hf 1 one_pos).2.2 hc
  rw [VLen, ← hs]
  exact Module.length_le_of_injective (f := (Sha2Zl D e).subtype) Subtype.val_injective

end UpperTheory.V.PropA

#print axioms UpperTheory.V.PropA.shaLeV

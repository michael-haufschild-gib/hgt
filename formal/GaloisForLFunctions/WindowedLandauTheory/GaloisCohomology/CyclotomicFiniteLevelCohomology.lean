import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.CyclotomicFiniteTwists

/-! The cyclotomic Galois action on the integers reduces to the
corresponding finite twist at every prime-power level. -/

noncomputable section

open NumberField IsDedekindDomain ReciprocityTheory.Gal
open WindowedLandauTheory.ConjugateSelfDual WindowedLandauTheory.GaloisCohomology

namespace GlobalTheory.TateLimit

variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    {l : ℕ} [Fact l.Prime]

omit [IsAlgClosure F Ω] in
theorem chi_loc (D : LData F Ω l) (v : D.S) (g : Dec (F := F) (D.A v)) :
    D.chi (locFam D.S D.A v g) = cycZ F Ω l g := DFunLike.congr_fun D.hchi (g : G F Ω)

omit [IsAlgClosure F Ω] in
theorem mem_above (D : LData F Ω l) (v : HeightOneSpectrum (𝓞 F)) :
    v ∈ D.S ↔ ((l : ℕ) : 𝓞 F) ∈ v.asIdeal := by
  rw [← Finset.mem_coe, D.hS]; rfl

theorem continuous_chi (D : LData F Ω l) (n : ℤ) :
    Continuous fun g => (((D.chi ^ n) g : ℤ_[l]ˣ) : ℤ_[l]) := by
  have hc : Continuous D.chi := by
    rw [(QuotientGroup.isQuotientMap_mk _).continuous_iff]
    have : (D.chi ∘ QuotientGroup.mk : G F Ω → _) = cycZ F Ω l := by rw [← D.hchi]; rfl
    rw [this]; exact continuous_cycZ F Ω l
  exact Units.continuous_val.comp (hc.zpow n)

theorem contAction_zlTw (D : LData F Ω l) (n : ℤ) : ContAction (zlTw D n) :=
  ((continuous_chi D n).comp continuous_fst).mul continuous_snd

abbrev zr (D : LData F Ω l) (n : ℤ) (r : ℕ) :
    Representation (ZMod (l ^ r)) (GS Ω (D.S : Set (HeightOneSpectrum (𝓞 F)))) (ZMod (l ^ r)) :=
  charRep (redChar (D.chi ^ n) r)

theorem contAction_zr (D : LData F Ω l) (n : ℤ) (r : ℕ) : ContAction (zr D n r) :=
  (((GlobalTheory.PadicCocycleLift.continuous_toZModPow r).comp (continuous_chi D n)).comp continuous_fst).mul
    continuous_snd

omit [IsAlgClosure F Ω] in
theorem red_zlTw (D : LData F Ω l) (n : ℤ) (r : ℕ) (g) (x : ℤ_[l]) :
    PadicInt.toZModPow r (zlTw D n g x) = zr D n r g (PadicInt.toZModPow r x) := map_mul _ _ _

abbrev zd (D : LData F Ω l) (n : ℤ) (r : ℕ) := twDual (redChar D.chi r) (zr D n r)


theorem redChar_chi (D : LData F Ω l) (r : ℕ) :
    (redChar D.chi r).comp (toGS Ω _) = cycMod F Ω l r := by
  rw [redChar, MonoidHom.comp_assoc, D.hchi]; rfl

end GlobalTheory.TateLimit

#print axioms GlobalTheory.TateLimit.red_zlTw
#print axioms GlobalTheory.TateLimit.contAction_zr

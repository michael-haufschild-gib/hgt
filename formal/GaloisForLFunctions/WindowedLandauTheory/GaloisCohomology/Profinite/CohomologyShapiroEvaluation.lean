import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.CoinducedCohomologyEvaluation

/-! Shapiro's isomorphism is induced by restriction and evaluation at
the identity. Dimension shifting uses coinduction from the trivial group. -/

namespace GroundTheory.GroupCoh

open CategoryTheory Limits Rep groupCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G] (S : Subgroup G)

private noncomputable abbrev coindShortComplex (X : ShortComplex (Rep k S)) :=
  X.map (coindFunctor k S.subtype)

private theorem shortExact_coind {X : ShortComplex (Rep k S)} (hX : X.ShortExact) :
    (coindShortComplex S X).ShortExact := by
  have hf := (Rep.mono_iff_injective X.f).1 hX.mono_f
  have he := hX.exact.map (forget₂ (Rep k S) (ModuleCat k))
  rw [ShortComplex.moduleCat_exact_iff] at he
  have he' (a : X.X₂) (ha : X.g.hom a = 0) : ∃ b : X.X₁, X.f.hom b = a := he a ha
  refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
  · rw [← ShortComplex.exact_map_iff_of_faithful _ (forget₂ (Rep k G) (ModuleCat k)),
      ShortComplex.moduleCat_exact_iff]
    intro a ha
    let f : coind S.subtype X.X₂ := a
    have h (g : G) : X.g.hom (f.1 g) = 0 :=
      congrArg (fun z : coind S.subtype X.X₃ => z.1 g) ha
    choose b hb using fun g => he' (f.1 g) (h g)
    refine ⟨(⟨b, fun s g => hf ?_⟩ : coind S.subtype X.X₁), Subtype.ext (funext hb)⟩
    rw [hb, f.2 s g, ← hb g]
    exact (Rep.hom_comm_apply X.f s (b g)).symm
  · exact (Rep.mono_iff_injective _).2 fun a b h =>
      Subtype.ext (funext fun g => hf (congrArg (fun z : coind S.subtype X.X₂ => z.1 g) h))
  · haveI := hX.epi_g
    exact (coindFunctor k S.subtype).map_epi X.g

private noncomputable def coindShortComplexEval (X : ShortComplex (Rep k S)) :
    (coindShortComplex S X).map (resFunctor S.subtype) ⟶ X where
  τ₁ := coindEvalOne S X.X₁
  τ₂ := coindEvalOne S X.X₂
  τ₃ := coindEvalOne S X.X₃
  comm₁₂ := by ext f; rfl
  comm₂₃ := by ext f; rfl

theorem isIso_coindCohomologyEval (n : ℕ) (B : Rep k S) :
    IsIso (coindCohomologyEval S B n) := by
  induction n generalizing B with
  | zero => exact isIso_coindCohomologyEval_zero S B
  | succ n ih =>
    let T : Subgroup S := ⊥
    let B₀ := res T.subtype B
    let D := coind T.subtype B₀
    let u : B ⟶ D := resCoindToHom T.subtype B B₀ (𝟙 B₀)
    haveI : Mono u := (Rep.mono_iff_injective u).2 fun a b h => by
      have hh := congrArg (fun f : D => f.1 1) h
      change B.ρ 1 a = B.ρ 1 b at hh
      simpa only [map_one, Module.End.one_apply] using hh
    let X := ShortComplex.mk u (cokernel.π u) (cokernel.condition u)
    let Y := coindShortComplex S X
    have hX : X.ShortExact := { exact := ShortComplex.exact_cokernel u }
    have hY : Y.ShortExact := shortExact_coind S hX
    haveI : Subsingleton T :=
      ⟨fun a b => Subtype.ext ((Subgroup.mem_bot.1 a.2).trans (Subgroup.mem_bot.1 b.2).symm)⟩
    have hzero : IsZero (groupCohomology X.X₂ (n + 1)) :=
      (isZero_groupCohomology_succ_of_subsingleton B₀ n).of_iso (coindIso B₀ (n + 1))
    have hzero' : IsZero (groupCohomology Y.X₂ (n + 1)) :=
      hzero.of_iso (coindIso X.X₂ (n + 1))
    let dX := δ hX n (n + 1) rfl
    let dY := δ hY n (n + 1) rfl
    haveI : Epi dX := epi_δ_of_isZero hX n hzero
    haveI : Epi dY := epi_δ_of_isZero hY n hzero'
    have hcomm : dY ≫ coindCohomologyEval S B (n + 1) = coindCohomologyEval S X.X₃ n ≫ dX :=
      δ_comp_map S.subtype hY hX (coindShortComplexEval S X) n (n + 1) rfl
    have e₂ := ih X.X₂
    have e₃ := ih X.X₃
    haveI : Epi (coindCohomologyEval S B (n + 1)) := by
      haveI : Epi (dY ≫ coindCohomologyEval S B (n + 1)) := by
        rw [hcomm]
        exact @epi_comp _ _ _ _ _ (coindCohomologyEval S X.X₃ n)
          (@IsIso.epi_of_iso _ _ _ _ _ e₃) dX inferInstance
      exact epi_of_epi dY _
    haveI : Mono (coindCohomologyEval S B (n + 1)) := by
      rw [ModuleCat.mono_iff_injective, injective_iff_map_eq_zero]
      intro x hx
      obtain ⟨a, rfl⟩ := (ModuleCat.epi_iff_surjective dY).1 inferInstance x
      have hd : dX.hom ((coindCohomologyEval S X.X₃ n).hom a) = 0 := by
        have hh : (coindCohomologyEval S B (n + 1)).hom (dY.hom a) =
            dX.hom ((coindCohomologyEval S X.X₃ n).hom a) :=
          congrArg (fun f => f.hom a) hcomm
        exact hh.symm.trans hx
      obtain ⟨b, hb⟩ := (ShortComplex.moduleCat_exact_iff _).1
        (mapShortComplex₃_exact hX (i := n) (j := n + 1) rfl) _ hd
      obtain ⟨c, rfl⟩ := (ModuleCat.epi_iff_surjective (coindCohomologyEval S X.X₂ n)).1
        (@IsIso.epi_of_iso _ _ _ _ _ e₂) b
      let a' := (groupCohomology.map (MonoidHom.id G) Y.g n).hom c
      have ha : (coindCohomologyEval S X.X₃ n).hom a' = (coindCohomologyEval S X.X₃ n).hom a :=
        (congrArg (fun f => f.hom c) (coindCohomologyEval_natural S X.g n)).trans hb
      have hinj := (ModuleCat.mono_iff_injective (coindCohomologyEval S X.X₃ n)).1
        (@IsIso.mono_of_iso _ _ _ _ _ e₃)
      rw [← hinj ha]
      have hz := congrArg (fun f => f.hom c) (mapShortComplex₃ hY (i := n) (j := n + 1) rfl).zero
      change dY.hom a' = 0 at hz
      exact hz
    exact isIso_of_mono_of_epi _

end GroundTheory.GroupCoh

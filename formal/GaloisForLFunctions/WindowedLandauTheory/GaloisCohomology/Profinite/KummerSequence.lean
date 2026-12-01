import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.DiscreteGaloisModules

/-! The power map on separably closed field units gives the short exact Kummer sequence. -/

namespace GroundTheory.ProfCoh

open CategoryTheory

universe u

section General

variable {k G : Type u} [CommRing k] [Group G]

theorem shortComplex_exact_of_forall_exists (S : ShortComplex (Rep.{u} k G))
    (h : ∀ x₂ : S.X₂, S.g.hom x₂ = 0 → ∃ x₁ : S.X₁, S.f.hom x₁ = x₂) : S.Exact := by
  rw [← ShortComplex.exact_map_iff_of_faithful _ (forget₂ (Rep.{u} k G) (ModuleCat.{u} k)),
    ShortComplex.moduleCat_exact_iff]
  exact h


theorem nsmul_id_hom_apply (A : Rep.{u} k G) (m : ℕ) (x : A) : (m • 𝟙 A).hom x = m • x := by
  induction m with
  | zero => simp
  | succ m ih => rw [succ_nsmul, Rep.add_hom, Representation.IntertwiningMap.coe_add,
      Pi.add_apply, ih, succ_nsmul]; rfl

end General

section ULiftInt

def uliftIntLinearMap {A B : Type*} [AddCommGroup A] [AddCommGroup B] (f : A →+ B) :
    A →ₗ[ULift.{u} ℤ] B where
  toFun := f
  map_add' := f.map_add
  map_smul' r x := by
    change f (r.down • x) = r.down • f x
    exact map_zsmul f r.down x

@[simp]
theorem uliftIntLinearMap_apply {A B : Type*} [AddCommGroup A] [AddCommGroup B] (f : A →+ B)
    (x : A) : uliftIntLinearMap.{u} f x = f x :=
  rfl

end ULiftInt

variable (K L : Type u) [Field K] [Field L] [Algebra K L]

section Kummer

variable (n : ℕ)

def rootsOfUnityToUnits : galRootsOfUnity.{u} K L n ⟶ galUnits.{u} K L :=
  Rep.ofHom ⟨uliftIntLinearMap (MonoidHom.toAdditive (rootsOfUnity n L).subtype), fun σ => by
    ext x
    rfl⟩

@[simp]
theorem rootsOfUnityToUnits_hom_apply (x : Additive (rootsOfUnity n L)) :
    ((rootsOfUnityToUnits K L n).hom x : Additive Lˣ) =
      Additive.ofMul ((Additive.toMul x : rootsOfUnity n L) : Lˣ) :=
  rfl

noncomputable def kummerSequence : ShortComplex (Rep.{u} (ULift.{u} ℤ) Gal(L/K)) :=
  ShortComplex.mk (rootsOfUnityToUnits K L n) (n • 𝟙 (galUnits.{u} K L)) (by
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    change n • Additive.ofMul
      (((Additive.toMul (α := rootsOfUnity n L) x : rootsOfUnity n L) : Lˣ)) = (0 : Additive Lˣ)
    rw [← ofMul_pow, (mem_rootsOfUnity n _).1 (Additive.toMul (α := rootsOfUnity n L) x).2,
      ofMul_one])

end Kummer

section Sequence

variable {K L} (n : ℕ)

theorem kummerSequence_exact : (kummerSequence K L n).Exact := by
  refine shortComplex_exact_of_forall_exists _ fun x hx => ?_
  have hx' : n • (x : Additive Lˣ) = 0 := (nsmul_id_hom_apply (galUnits.{u} K L) n x).symm.trans hx
  have h : (Additive.toMul (α := Lˣ) x) ^ n = 1 := congrArg Additive.toMul hx'
  exact ⟨(Additive.ofMul (⟨Additive.toMul (α := Lˣ) x, (mem_rootsOfUnity n _).2 h⟩ :
    rootsOfUnity n L) : Additive (rootsOfUnity n L)), rfl⟩

theorem rootsOfUnityToUnits_injective :
    Function.Injective (rootsOfUnityToUnits K L n).hom := fun _ _ h =>
  Additive.toMul.injective (Subtype.ext (congrArg (Additive.toMul (α := Lˣ)) h))

theorem nsmul_id_galUnits_surjective [IsSepClosed L] (hn : (n : L) ≠ 0) :
    Function.Surjective (n • 𝟙 (galUnits.{u} K L)).hom := by
  have : NeZero (n : L) := ⟨hn⟩
  intro y
  obtain ⟨z, hz⟩ := IsSepClosed.exists_pow_nat_eq ((Additive.toMul (α := Lˣ) y : Lˣ) : L) n
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact hn Nat.cast_zero
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [zero_pow hn0] at hz
    exact (Additive.toMul (α := Lˣ) y).ne_zero hz.symm
  refine ⟨(Additive.ofMul (Units.mk0 z hz0) : Additive Lˣ), ?_⟩
  refine (nsmul_id_hom_apply (galUnits.{u} K L) n _).trans ?_
  apply Additive.toMul.injective
  apply Units.ext
  change ((Units.mk0 z hz0 ^ n : Lˣ) : L) = _
  rw [Units.val_pow_eq_pow_val, Units.val_mk0]
  exact hz

theorem kummerSequence_shortExact_of_ne_zero [IsSepClosed L] (hn : (n : L) ≠ 0) :
    (kummerSequence K L n).ShortExact where
  exact := kummerSequence_exact n
  mono_f := (Rep.mono_iff_injective _).2 (rootsOfUnityToUnits_injective n)
  epi_g := (Rep.epi_iff_surjective _).2 (nsmul_id_galUnits_surjective n hn)

theorem kummerSequence_shortExact [IsSepClosure K L] (hn : (n : K) ≠ 0) :
    (kummerSequence K L n).ShortExact := by
  have : IsSepClosed L := IsSepClosure.sep_closed K
  refine kummerSequence_shortExact_of_ne_zero n ?_
  rw [← map_natCast (algebraMap K L)]
  exact (map_ne_zero (algebraMap K L)).2 hn

variable [Algebra.IsIntegral K L]

instance isDiscreteRep_kummerSequence_X₁ : IsDiscreteRep (kummerSequence K L n).X₁ :=
  inferInstanceAs (IsDiscreteRep (galRootsOfUnity.{u} K L n))

instance isDiscreteRep_kummerSequence_X₂ : IsDiscreteRep (kummerSequence K L n).X₂ :=
  inferInstanceAs (IsDiscreteRep (galUnits.{u} K L))

instance isDiscreteRep_kummerSequence_X₃ : IsDiscreteRep (kummerSequence K L n).X₃ :=
  inferInstanceAs (IsDiscreteRep (galUnits.{u} K L))

end Sequence

end GroundTheory.ProfCoh

#print axioms GroundTheory.ProfCoh.kummerSequence_shortExact

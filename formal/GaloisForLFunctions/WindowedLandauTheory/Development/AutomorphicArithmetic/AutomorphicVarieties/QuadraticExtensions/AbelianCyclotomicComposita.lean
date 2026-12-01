import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.QuadraticExtensions.RationalModularCyclotomicCharacter
import Mathlib.FieldTheory.KrullTopology
import Mathlib.GroupTheory.Index

/-! Modular cyclotomic characters commute with reduction. Intersecting
the transported unit subgroups therefore describes composita, and the
absolute subgroup has index equal to the prescribed degree. -/

noncomputable section

open NumberField WindowedLandauTheory.ConjugateSelfDual

namespace UpperTheory.V

namespace AbF

instance (A : AbF) : NeZero A.m := ⟨A.pos.ne'⟩

def sup (A B : AbF) : AbF :=
  ⟨A.m * B.m, Nat.mul_pos A.pos B.pos,
    A.H.comap (ZMod.unitsMap (dvd_mul_right _ _)) ⊓ B.H.comap (ZMod.unitsMap (dvd_mul_left _ _))⟩

def quad (p : ℕ) : AbF :=
  ⟨max p 1, by omega, (powMonoidHom 2 : (ZMod (max p 1))ˣ →* _).range⟩

end AbF

namespace Two

variable (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω]

theorem unitsMap_galChar_of_dvd (m N : ℕ) [NeZero m] [NeZero N]
    (hmN : m ∣ N) (g : G ℚ Ω) :
    ZMod.unitsMap hmN (galChar Ω N g) = galChar Ω m g := by
  letI : IsAlgClosed Ω := IsAlgClosure.isAlgClosed ℚ
  letI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap ℚ Ω).injective
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω N
  obtain ⟨d, hd⟩ := hmN
  have hprim : IsPrimitiveRoot (ζ ^ d) m := hζ.pow (NeZero.pos N) (by rw [hd, mul_comm])
  have hpow : g (ζ ^ d) = (ζ ^ d) ^ (galChar Ω N g : ZMod N).val := by
    rw [map_pow, galChar_spec N g ζ hζ.pow_eq_one, ← pow_mul, ← pow_mul, mul_comm]
  have he := galChar_eq_of_primitiveRoot Ω m g (ζ ^ d) hprim _ hpow
  apply Units.ext
  rw [he, ← ZMod.cast_eq_val]
  rfl

theorem galChar_surjective (m : ℕ) [NeZero m] :
    Function.Surjective (galChar Ω m) := by
  intro a
  letI : IsAlgClosed Ω := IsAlgClosure.isAlgClosed ℚ
  letI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap ℚ Ω).injective
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω m
  have hprim := hζ.pow_of_coprime ((a : ZMod m).val) (ZMod.val_coe_unit_coprime a)
  have hmin (μ : Ω) (hμ : IsPrimitiveRoot μ m) : minpoly ℚ μ = Polynomial.cyclotomic m ℚ := by
    have h := Polynomial.cyclotomic_eq_minpoly_rat hμ (NeZero.pos m)
    exact (congrArg (fun A : Algebra ℚ Ω => @minpoly ℚ Ω _ _ A μ)
      (Subsingleton.elim _ _)).trans h.symm
  have he := (hmin _ hprim).trans (hmin _ hζ).symm
  obtain ⟨g, hg⟩ := (Normal.minpoly_eq_iff_mem_orbit (F := ℚ) (E := Ω)).mp he
  refine ⟨g, Units.ext ?_⟩
  rw [galChar_eq_of_primitiveRoot Ω m g ζ hζ _ hg, ZMod.natCast_zmod_val]

theorem isOpen_galChar_ker (m : ℕ) [NeZero m] :
    IsOpen ((galChar Ω m).ker : Set (G ℚ Ω)) := by
  letI : IsAlgClosed Ω := IsAlgClosure.isAlgClosed ℚ
  letI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap ℚ Ω).injective
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω m
  let L := IntermediateField.adjoin ℚ {ζ}
  letI : FiniteDimensional ℚ L :=
    IntermediateField.adjoin.finiteDimensional (hζ.isIntegral (NeZero.pos m)).tower_top
  apply Subgroup.isOpen_mono (H₁ := L.fixingSubgroup) ?_ L.fixingSubgroup_isOpen
  intro g hg
  have hfix : g ζ = ζ ^ 1 := by
    rw [pow_one]
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).mp hg ζ
      (IntermediateField.subset_adjoin ℚ {ζ} (Set.mem_singleton ζ))
  apply MonoidHom.mem_ker.mpr
  apply Units.ext
  simpa only [Units.val_one, Nat.cast_one] using galChar_eq_of_primitiveRoot Ω m g ζ hζ 1 hfix

theorem abU_sup (A B : AbF) : abU Ω (A.sup B) = abU Ω A ⊓ abU Ω B := by
  ext g
  change
    (ZMod.unitsMap (dvd_mul_right A.m B.m) (galChar Ω (A.m * B.m) g) ∈ A.H ∧
      ZMod.unitsMap (dvd_mul_left B.m A.m) (galChar Ω (A.m * B.m) g) ∈ B.H) ↔
    (galChar Ω A.m g ∈ A.H ∧ galChar Ω B.m g ∈ B.H)
  rw [unitsMap_galChar_of_dvd Ω A.m (A.m * B.m) (dvd_mul_right _ _),
    unitsMap_galChar_of_dvd Ω B.m (A.m * B.m) (dvd_mul_left _ _)]

theorem abU_index (A : AbF) : (abU Ω A).index = A.deg :=
  Subgroup.index_comap_of_surjective _ (galChar_surjective Ω A.m)

theorem galChar_ker_le_abU (A : AbF) : (galChar Ω A.m).ker ≤ abU Ω A := by
  intro g hg
  change galChar Ω A.m g ∈ A.H
  rw [MonoidHom.mem_ker.mp hg]
  exact one_mem _

theorem isOpen_abU (A : AbF) : IsOpen (abU Ω A : Set (G ℚ Ω)) :=
  Subgroup.isOpen_mono (galChar_ker_le_abU Ω A) (isOpen_galChar_ker Ω A.m)

private theorem galChar_ker_congr (m n : ℕ) [NeZero m] [NeZero n] (e : m = n) :
    (galChar Ω m).ker = (galChar Ω n).ker := by
  subst n
  rfl

theorem abU_cyc (m : ℕ) [NeZero m] : abU Ω (AbF.cyc m) = (galChar Ω m).ker := by
  change Subgroup.comap _ ⊥ = _
  rw [MonoidHom.comap_bot]
  exact galChar_ker_congr Ω _ _ (max_eq_left NeZero.one_le)

def withI (M : AbF) : AbF := M.sup (AbF.cyc 4)
def base2 (M : AbF) (q d : ℕ) : AbF := (withI M |>.sup (AbF.quad q)).sup (AbF.quad d)

theorem base2_modulus (M : AbF) {q d : ℕ} (hq : 0 < q) (hd : 0 < d) :
    (base2 M q d).m = M.m * 4 * q * d := by
  change M.m * max 4 1 * max q 1 * max d 1 = _
  rw [max_eq_left (by omega : 1 ≤ 4), max_eq_left hq, max_eq_left hd]

end Two
end UpperTheory.V

#print axioms UpperTheory.V.Two.abU_sup
#print axioms UpperTheory.V.Two.isOpen_abU

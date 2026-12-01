import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.IntegerCohomologyCharacters
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality

/-! The character description of integral second cohomology respects restriction and integer scaling. -/

namespace GroundTheory.ProfCoh

open CategoryTheory groupCohomology

variable {G G' : Type} [Group G] [Group G'] [Fintype G] [Fintype G'] (ρ : G' →* G)

noncomputable def intMulRes (m : ℤ) : Rep.res ρ (Rep.trivial ℤ G ℤ) ⟶ Rep.trivial ℤ G' ℤ :=
  Rep.ofHom ⟨m • LinearMap.id, fun _ => by
    ext
    rfl⟩

omit [Fintype G] [Fintype G'] in
@[simp]
theorem intMulRes_hom_apply (m : ℤ) (x : ℤ) : (intMulRes ρ m).hom x = m * x :=
  rfl

theorem h2IntAddEquiv_map_intMulRes (m : ℤ) (z : groupCohomology (Rep.trivial ℤ G ℤ) 2) :
    GroundTheory.GroupCoh.h2IntAddEquiv G' ((groupCohomology.map ρ (intMulRes ρ m) 2).hom z) =
      m • (GroundTheory.GroupCoh.h2IntAddEquiv G z).comp (MonoidHom.toAdditive ρ) := by
  obtain ⟨χ, rfl⟩ := (GroundTheory.GroupCoh.h2IntAddEquiv G).symm.surjective z
  rw [AddEquiv.apply_symm_apply]
  choose y hy using fun g : G => QuotientAddGroup.mk_surjective (χ (Additive.ofMul g))
  have hx : ∀ g h : G, ∃ n : ℤ, (n : ℚ) = y g + y h - y (g * h) := by
    intro g h
    have h0 : ((y g + y h - y (g * h) : ℚ) : AddCircle (1 : ℚ)) = 0 := by
      have e1 := hy g
      have e2 := hy h
      have e3 := hy (g * h)
      change (QuotientAddGroup.mk (y g + y h - y (g * h)) : AddCircle (1 : ℚ)) = 0
      rw [QuotientAddGroup.mk_sub, QuotientAddGroup.mk_add, e1, e2, e3, ofMul_mul, map_add, sub_self]
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (p := (1 : ℚ))).1 h0
    exact ⟨n, by simpa using hn⟩
  choose x hxeq using hx
  obtain ⟨hc, hz⟩ := GroundTheory.GroupCoh.h2IntAddEquiv_symm_apply_eq_H2_class G χ y hy
    (fun p => x p.1 p.2) fun g h => hxeq g h
  obtain ⟨hc', hz'⟩ := GroundTheory.GroupCoh.h2IntAddEquiv_symm_apply_eq_H2_class G'
    (m • χ.comp (MonoidHom.toAdditive ρ)) (fun g => m * y (ρ g)) (fun g => by
      change (QuotientAddGroup.mk (m * y (ρ g)) : AddCircle (1 : ℚ)) =
        m • χ (Additive.ofMul (ρ g))
      rw [← hy, ← zsmul_eq_mul, QuotientAddGroup.mk_zsmul])
    (fun p => m * x (ρ p.1) (ρ p.2)) fun g h => by
      push_cast
      rw [hxeq, map_mul]
      ring
  apply (GroundTheory.GroupCoh.h2IntAddEquiv G').symm.injective
  rw [AddEquiv.symm_apply_apply, hz', hz, groupCohomology.H2π_comp_map_apply]
  congr 1

end GroundTheory.ProfCoh

#print axioms GroundTheory.ProfCoh.h2IntAddEquiv_map_intMulRes

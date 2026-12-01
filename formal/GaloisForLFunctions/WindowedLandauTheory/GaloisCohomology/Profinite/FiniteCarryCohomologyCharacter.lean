import GaloisForLFunctions.HTGeometry.ABHN.CyclicGaloisH2CarryCocycle
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.IntegerCohomologyCharacters
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.RationalCircleTorsionCoordinates

/-! The integer carry cocycle is the connecting class of the corresponding rational-circle character. -/

namespace GroundTheory.GroupCoh

open CategoryTheory groupCohomology GaloisForLFunctions.HTGeometry.ABHN

variable {G : Type} [Group G] [Fintype G] {n : ℕ} [NeZero n]

theorem intCharacter_of_carry (χ : Additive G →+ ZMod n)
    (c : cocycles₂ (Rep.trivial ℤ G ℤ))
    (hc : ∀ g h, c (g, h) = (cyclicCarry n (χ (Additive.ofMul g)) (χ (Additive.ofMul h)) : ℤ)) :
    h2IntAddEquiv G ((H2π (Rep.trivial ℤ G ℤ)).hom c) =
      QZ.toAddCircle.toAddMonoidHom.comp ((QZ.zmodToQZ n).comp χ) := by
  let ψ := QZ.toAddCircle.toAddMonoidHom.comp ((QZ.zmodToQZ n).comp χ)
  let y (g : G) : ℚ := (χ (Additive.ofMul g)).val / n
  have hy (g : G) : (y g : AddCircle (1 : ℚ)) = ψ (Additive.ofMul g) := by
    change _ = QZ.toAddCircle (QZ.zmodToQZ n _)
    rw [QZ.zmodToQZ_apply]
    rfl
  have hx (g h : G) : (c (g, h) : ℚ) = y g + y h - y (g * h) := by
    have hn : (n : ℚ) ≠ 0 := by exact_mod_cast (NeZero.ne n)
    rw [hc]
    dsimp only [y]
    rw [ofMul_mul, map_add]
    have hs := zmod_val_add_split (χ (Additive.ofMul g)) (χ (Additive.ofMul h))
    have hq := congrArg (fun a : ℕ => (a : ℚ)) hs
    push_cast at hq ⊢
    field_simp [hn]
    linarith only [hq]
  obtain ⟨hc', he⟩ := h2IntAddEquiv_symm_apply_eq_H2_class G ψ y hy c hx
  change (h2IntAddEquiv G) ((H2π _).hom c) = ψ
  calc
    _ = (h2IntAddEquiv G) ((h2IntAddEquiv G).symm ψ) :=
      congrArg (h2IntAddEquiv G) he.symm
    _ = ψ := (h2IntAddEquiv G).apply_symm_apply ψ

end GroundTheory.GroupCoh

#print axioms GroundTheory.GroupCoh.intCharacter_of_carry

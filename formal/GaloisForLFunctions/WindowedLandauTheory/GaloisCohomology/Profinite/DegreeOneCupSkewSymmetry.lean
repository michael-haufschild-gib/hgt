import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.ContinuousBocksteinSequence
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.ContinuousCupPairings

/-! Reversing the factors of a degree-one cup negates its class.
The negative pointwise product gives the coboundary. -/

namespace GroundTheory.ProfCoh

open CategoryTheory MonoidalCategory GroundTheory.GroupCoh

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {A B C : Rep.{u} k G} [IsDiscreteRep A] [IsDiscreteRep B] [IsDiscreteRep C]

private theorem crossed_cocycle_one (z : cocycles A 1) (g h : G) :
    cochainOf A (cocycleι A 1 z) ![g * h] =
      cochainOf A (cocycleι A 1 z) ![g] + A.ρ g (cochainOf A (cocycleι A 1 z) ![h]) := by
  have hz := congrFun (d_cocycleι z) ![g, h]
  rw [inhomogeneousCochains_d_one_apply_vec, Pi.zero_apply] at hz
  apply eq_of_sub_eq_zero
  calc
    _ = -(A.ρ g (cochainOf A (cocycleι A 1 z) ![h]) -
        cochainOf A (cocycleι A 1 z) ![g * h] + cochainOf A (cocycleι A 1 z) ![g]) := by abel
    _ = 0 := by rw [hz, neg_zero]

private theorem cochainOf_degreeOne_cup (β : A →ₗ[k] B →ₗ[k] C)
    (hβ : ∀ (g : G) (a : A) (b : B), β (A.ρ g a) (B.ρ g b) = C.ρ g (β a b))
    (x : cocycles A 1) (y : cocycles B 1) (g h : G) :
    cochainOf C (cocycleι C 2
        (HomologicalComplex.cyclesMap (cochainsMap (pairingHom β hβ)) 2 (cupCocycles rfl x y))) ![g, h] =
      β (cochainOf A (cocycleι A 1 x) ![g]) (B.ρ g (cochainOf B (cocycleι B 1 y) ![h])) := by
  rw [cochainOf_cocycleι_cyclesMap_pairingHom]
  have hp := Fin.partialProd_succ (![g, h] : Fin 2 → G) (0 : Fin 2)
  rw [show (0 : Fin 2).castSucc = 0 from rfl, Fin.partialProd_zero, one_mul] at hp
  change β (cochainOf A (cocycleι A 1 x) (fun i : Fin 1 => (![g, h] : Fin 2 → G) ⟨i, by omega⟩))
    (B.ρ (Fin.partialProd ![g, h] (0 : Fin 2).succ)
      (cochainOf B (cocycleι B 1 y) (fun j : Fin 1 => (![g, h] : Fin 2 → G) ⟨1 + j, by omega⟩))) = _
  rw [hp]
  congr <;> funext i <;> fin_cases i <;> rfl

theorem cupPairing_one_swap (β : A →ₗ[k] B →ₗ[k] C)
    (hβ : ∀ (g : G) (a : A) (b : B), β (A.ρ g a) (B.ρ g b) = C.ρ g (β a b))
    (x : cohomology A 1) (y : cohomology B 1) :
    cupPairing (pairingHom β hβ) (rfl : 1 + 1 = 2) x y =
      -cupPairing (pairingHom β.flip (fun g b a => hβ g a b)) (rfl : 1 + 1 = 2) y x := by
  obtain ⟨x, rfl⟩ := cohomologyπ_surjective A 1 x
  obtain ⟨y, rfl⟩ := cohomologyπ_surjective B 1 y
  rw [← add_eq_zero_iff_eq_neg, cupPairing_cohomologyπ, cupPairing_cohomologyπ,
    ← map_add, cohomologyπ_two_eq_zero_iff]
  let f (g : G) := cochainOf A (cocycleι A 1 x) ![g]
  let l (g : G) := cochainOf B (cocycleι B 1 y) ![g]
  have hvec : Continuous (fun g : G => (![g] : Fin 1 → G)) :=
    continuous_pi fun i => by fin_cases i; exact continuous_id
  have hf : IsLocallyConstant f := (isLocallyConstant_cochainOf _).comp_continuous hvec
  have hl : IsLocallyConstant l := (isLocallyConstant_cochainOf _).comp_continuous hvec
  refine ⟨fun g => -β (f g) (l g), hf.comp₂ hl fun a b => -β a b, fun g h => ?_⟩
  rw [map_add, cochainOf_add, Pi.add_apply, cochainOf_degreeOne_cup, cochainOf_degreeOne_cup]
  change β (f g) (B.ρ g (l h)) + β (A.ρ g (f h)) (l g) =
    C.ρ g (-β (f h) (l h)) - (-β (f (g * h)) (l (g * h))) + -β (f g) (l g)
  have hx : f (g * h) = f g + A.ρ g (f h) := crossed_cocycle_one x g h
  have hy : l (g * h) = l g + B.ρ g (l h) := crossed_cocycle_one y g h
  rw [hx, hy, map_neg, ← hβ]
  simp only [map_add, LinearMap.add_apply]
  abel

end GroundTheory.ProfCoh

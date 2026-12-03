import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.ContinuousCarryBockstein

/-! Degree-zero cup products commute with all degrees after transposing
the coefficient pairing. -/

namespace GroundTheory.ProfCoh

open CategoryTheory MonoidalCategory GroundTheory.GroupCoh

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {A B C : Rep.{u} k G} [IsDiscreteRep A] [IsDiscreteRep B] [IsDiscreteRep C]

theorem cupPairing_zero_swap (β : A →ₗ[k] B →ₗ[k] C)
    (hβ : ∀ (g : G) (a : A) (b : B), β (A.ρ g a) (B.ρ g b) = C.ρ g (β a b))
    {q : ℕ} (x : cohomology A 0) (y : cohomology B q) :
    cupPairing (pairingHom β hβ) (Nat.zero_add q) x y =
      cupPairing (pairingHom β.flip (fun g b a => hβ g a b)) (Nat.add_zero q) y x := by
  let a := (H0Iso A).hom.hom x
  have hx : (H0Iso A).inv.hom a = x := (H0Iso A).hom_inv_id_apply x
  obtain ⟨z, hz, hzc⟩ := exists_cocycle_H0Iso_inv A a
  obtain ⟨w, rfl⟩ := cohomologyπ_surjective B q y
  rw [← hx, ← hz, cupPairing_cohomologyπ, cupPairing_cohomologyπ]
  congr 1
  apply cocycleι_injective
  apply cochainOf_injective
  funext s
  rw [cochainOf_cocycleι_cyclesMap_pairingHom, cochainOf_cocycleι_cyclesMap_pairingHom,
    hzc, partialProd_mk_zero, map_one, Module.End.one_apply]
  have hs : (fun j : Fin q => s ⟨0 + j, by omega⟩) = s :=
    funext fun j => congrArg s (Fin.ext (Nat.zero_add _))
  rw [hs]
  change β (a : A) (cochainOf B (cocycleι B q w) s) =
    β (A.ρ (Fin.partialProd s ⟨q, Nat.lt_succ_self q⟩) (a : A))
      (cochainOf B (cocycleι B q w) s)
  rw [a.2]

end GroundTheory.ProfCoh

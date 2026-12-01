import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.GaloisRepresentations.TranscendenceTraces.EtaleCorrespondenceFunctor
import GaloisForLFunctions.WindowedLandauTheory.Development.AbelianVarietyTheory.Definitions.EtaleCohomology.FiniteMorphismEtaleLocalSections

/-! Coefficients in the direct sum of sections on finite pullbacks
lift on a common étale neighborhood, since each element uses
only finitely many summands. -/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open scoped DirectSum Classical

namespace UpperTheory.Gal.TranscendenceTraces

private theorem locally_forall_finset {ι : Type} {U : Scheme.{0}} (s : Finset ι)
    (P : ι → ∀ V : Scheme.{0}, (V ⟶ U) → Prop)
    (h : ∀ i ∈ s, Loc U (P i)) : Loc U (fun V g => ∀ i ∈ s, P i V g) := by
  induction s using Finset.induction_on with
  | empty => exact Loc.of_forall fun _ _ i hi => (Finset.notMem_empty i hi).elim
  | @insert i s hi ih =>
    obtain ⟨S, hS, h₁⟩ := h i (Finset.mem_insert_self _ _)
    obtain ⟨T, hT, h₂⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    refine ⟨S ⊓ T, Scheme.etaleTopology.intersection_covering hS hT, fun V g hg j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact h₁ V g hg.1
    · exact h₂ V g hg.2 j hj

variable {R : Type} [CommRing R] {Z S : Scheme.{0}} {p : Z ⟶ S}

private theorem DS.map_component {G J : Shv R} (f : G ⟶ J) {U : Scheme.{0}}
    (x : DS p G U) (u : U ⟶ S) :
    (DS.map p f U x) u = Sec.map f (x u) := by
  induction x using DirectSum.induction_on with
  | zero => simp [Sec.map]
  | of v a =>
    have h := DS.map_inc p f v a
    simp only [inc, DirectSum.lof_eq_of] at h
    rw [h]
    by_cases hv : v = u
    · subst hv
      simp [DirectSum.of_eq_same]
    · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hv), DirectSum.of_eq_of_ne _ _ _ (Ne.symm hv)]
      simp [Sec.map]
  | add x y hx hy => simp [map_add, hx, hy, Sec.map]

private theorem locally_lifts_summand [IsFinite p] (T : ShortComplex (Shv R)) (hT : T.Exact)
    (U : Scheme.{0}) (u : U ⟶ S) (b : Sec T.X₂ (pullback p u)) (hb : Sec.map T.g b = 0) :
    Loc U fun V g => ∃ a : DS p T.X₁ V, DS.map p T.f V a = DS.res p T.X₂ g (inc p T.X₂ u b) := by
  have hlift := (exact_iff_locally_lifts T).mp hT _ b hb
  apply (finiteMorphism_locally_lifts_sections T.f (pullback.snd p u) b hlift).imp
  rintro V g ⟨a, ha⟩
  let k : pullback p (g ≫ u) ⟶ pullback (pullback.snd p u) g :=
    pullback.lift (pbm p g u (g ≫ u) rfl) (pullback.snd p (g ≫ u)) (pbm_snd p g u _ rfl)
  refine ⟨inc p T.X₁ (g ≫ u) (Sec.res k a), ?_⟩
  rw [DS.map_inc, DS.res_inc p T.X₂ g u _ rfl, Sec.map_res, ha, ← Sec.res_comp]
  simp only [k, pullback.lift_fst]

theorem locally_lifts_directSum [IsFinite p] (T : ShortComplex (Shv R)) (hT : T.Exact)
    (U : Scheme.{0}) (x : DS p T.X₂ U) (hx : DS.map p T.g U x = 0) :
    Loc U fun V g => ∃ a : DS p T.X₁ V, DS.map p T.f V a = DS.res p T.X₂ g x := by
  have hz (u : U ⟶ S) : Sec.map T.g (x u) = 0 := by
    rw [← DS.map_component, hx]
    rfl
  have hlift := locally_forall_finset x.support
    (fun u V g => ∃ a : DS p T.X₁ V, DS.map p T.f V a = DS.res p T.X₂ g (inc p T.X₂ u (x u)))
    (fun u _ => locally_lifts_summand T hT U u (x u) (hz u))
  apply hlift.imp
  intro V g hg
  choose a ha using fun u : x.support => hg u u.2
  refine ⟨∑ u : x.support, a u, ?_⟩
  rw [map_sum]
  simp only [ha]
  rw [← map_sum]
  congr 1
  conv_rhs => rw [← DirectSum.sum_support_of x]
  simp only [inc, DirectSum.lof_eq_of]
  exact Finset.sum_coe_sort x.support (fun u => DirectSum.of (fun i => Sec T.X₂ (pullback p i)) u (x u))

end UpperTheory.Gal.TranscendenceTraces

#print axioms UpperTheory.Gal.TranscendenceTraces.locally_lifts_directSum

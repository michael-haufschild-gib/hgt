import GaloisForLFunctions.WindowedLandauTheory.Development.AbelianVarietyTheory.Definitions.EtaleCohomology.PointedEtaleColimit
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.Henselian
import Mathlib.Algebra.Polynomial.Lifts

/-! A simple root in the pointed residue field lifts at a standard
étale stage. This makes the pointed étale colimit henselian. -/

noncomputable section

open Polynomial CategoryTheory

namespace GlobalTheory.EtC.PointedEtaleAlgebra

variable {A k : Type} [CommRing A] [Field k] [Algebra A k]

theorem root_in_colimit (X : PointedEtaleAlgebra A k) (f : X.Ring[X])
    (hf : f.Monic) (b : k) (hb : f.eval₂ X.point.toRingHom b = 0)
    (hd : f.derivative.eval₂ X.point.toRingHom b ≠ 0) :
    ∃ x : Colim A k, (f.map (inclusion A k X).toRingHom).IsRoot x ∧ specialize A k x = b := by
  let B := X.Ring
  let P : StandardEtalePair B := ⟨f, hf, f.derivative, ⟨1, 0, 1, by simp⟩⟩
  letI : Algebra B k := X.point.toRingHom.toAlgebra
  letI : IsScalarTower A B k := IsScalarTower.of_algebraMap_eq (R := A) (S := B) (A := k)
    (fun a => (X.point.commutes a).symm)
  letI : Algebra A P.Ring := ((algebraMap B P.Ring).comp (algebraMap A B)).toAlgebra
  letI : IsScalarTower A B P.Ring := IsScalarTower.of_algebraMap_eq' (R := A) (S := B) (A := P.Ring) rfl
  letI : Algebra.Etale A P.Ring := Algebra.Etale.comp A B P.Ring
  have hbP : P.HasMap b := ⟨hb, isUnit_iff_ne_zero.mpr hd⟩
  let q : P.Ring →ₐ[A] k := (P.lift b hbP).restrictScalars A
  obtain ⟨Y, e, he⟩ := exists_presentation q
  let i : X ⟶ Y := ⟨e.symm.toAlgHom.comp (IsScalarTower.toAlgHom A B P.Ring), by
    ext x
    change Y.point (e.symm (algebraMap B P.Ring x)) = X.point x
    rw [he]
    change q (e (e.symm (algebraMap B P.Ring x))) = X.point x
    rw [AlgEquiv.apply_symm_apply]
    exact (P.lift b hbP).commutes x⟩
  let j : P.Ring →ₐ[A] Colim A k := (inclusion A k Y).comp e.symm.toAlgHom
  have hj : j.toRingHom.comp (algebraMap B P.Ring) = (inclusion A k X).toRingHom :=
    RingHom.ext (inclusion_map i)
  refine ⟨j P.X, ?_, ?_⟩
  · change (f.map (inclusion A k X).toRingHom).eval (j P.X) = 0
    rw [Polynomial.eval_map, ← hj]
    exact (hom_eval₂ f (algebraMap B P.Ring) j.toRingHom P.X).symm.trans
      ((congrArg j.toRingHom P.hasMap_X.1).trans (map_zero j.toRingHom))
  · change specialize A k (inclusion A k Y (e.symm P.X)) = b
    rw [specialize_inclusion, he]
    change q (e (e.symm P.X)) = b
    rw [AlgEquiv.apply_symm_apply]
    exact P.lift_X b hbP

private theorem exists_polynomial_representative (f : (Colim A k)[X]) (a : Colim A k)
    (hf : f.Monic) :
    ∃ (X : PointedEtaleAlgebra A k) (g : X.Ring[X]) (b : X.Ring),
      g.Monic ∧ g.map (inclusion A k X).toRingHom = f ∧ inclusion A k X b = a := by
  classical
  obtain ⟨X, hX⟩ := exists_common_representatives (insert a (f.support.image f.coeff))
  obtain ⟨b, hb⟩ := hX a (Finset.mem_insert_self _ _)
  have hcoeff (n : ℕ) : f.coeff n ∈ Set.range (inclusion A k X).toRingHom := by
    by_cases hn : n ∈ f.support
    · exact hX _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨n, hn, rfl⟩))
    · rw [notMem_support_iff.mp hn]
      exact ⟨0, map_zero _⟩
  obtain ⟨g, hg, _, hgm⟩ := lifts_and_natDegree_eq_and_monic
    ((lifts_iff_coeff_lifts f).mpr hcoeff) hf
  exact ⟨X, g, b, hgm, hg, hb⟩

theorem exists_simple_root (f : (Colim A k)[X]) (hf : f.Monic) (b : k)
    (hb : f.eval₂ (specialize A k).toRingHom b = 0)
    (hd : f.derivative.eval₂ (specialize A k).toRingHom b ≠ 0) :
    ∃ x : Colim A k, f.IsRoot x ∧ specialize A k x = b := by
  obtain ⟨X, g, a, hg, rfl, _⟩ := exists_polynomial_representative f 0 hf
  have heval (p : X.Ring[X]) :
      (p.map (inclusion A k X).toRingHom).eval₂ (specialize A k).toRingHom b =
        p.eval₂ X.point.toRingHom b := by
    rw [eval₂_map, show (specialize A k).toRingHom.comp (inclusion A k X).toRingHom = X.point.toRingHom
      from RingHom.ext (specialize_inclusion X)]
  rw [heval g] at hb
  rw [derivative_map, heval g.derivative] at hd
  exact root_in_colimit X g hg b hb hd

instance colimHenselian : HenselianLocalRing (Colim A k) where
  is_henselian f hf a ha hd := by
    let ρ := specialize A k
    have heval (p : (Colim A k)[X]) : ρ (p.eval a) = p.eval₂ ρ.toRingHom (ρ a) := by
      change ρ.toRingHom (p.eval a) = p.eval₂ ρ.toRingHom (ρ.toRingHom a)
      simpa only [eval₂_id, RingHom.comp_id] using hom_eval₂ p (RingHom.id (Colim A k)) ρ.toRingHom a
    rw [maximalIdeal_colim, RingHom.mem_ker] at ha
    change ρ (f.eval a) = 0 at ha
    rw [heval f] at ha
    have hder := (hd.map ρ).ne_zero
    rw [heval f.derivative] at hder
    obtain ⟨x, hx, hxb⟩ := exists_simple_root f hf (ρ a) ha hder
    refine ⟨x, hx, ?_⟩
    rw [maximalIdeal_colim, RingHom.mem_ker, map_sub]
    exact sub_eq_zero.mpr hxb

end GlobalTheory.EtC.PointedEtaleAlgebra

import GaloisForLFunctions.WindowedLandauTheory.Development.AbelianVarietyTheory.Definitions.EtaleCohomology.EtaleSimplicialCohomology
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

/-! The integral Tate twist modulo q is the étale sheaf generated
by primitive q-th roots with the cyclotomic power relations. -/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

namespace GlobalTheory.EtC

def Prim (q : ℕ) (A : Type) [CommRing A] : Type := {ζ : A // IsUnit (q : A) ∧ Polynomial.aeval ζ (Polynomial.cyclotomic q ℤ) = 0}

def Prim.map {q : ℕ} {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (ζ : Prim q A) : Prim q B :=
  ⟨f ζ.1, by simpa using ζ.2.1.map f, by
    have h := Polynomial.aeval_algHom_apply f.toIntAlgHom ζ.1 (Polynomial.cyclotomic q ℤ)
    rw [ζ.2.2, map_zero] at h
    exact h⟩

def twRel (q : ℕ) (i : ℤ) (A : Type) [CommRing A] : Submodule (ULift.{1} (ZMod q)) (Prim q A →₀ ULift.{1} (ZMod q)) :=
  Submodule.span _ {x | ∃ (ζ ξ : Prim q A) (a : (ZMod q)ˣ), ξ.1 = ζ.1 ^ (a : ZMod q).val ∧
    x = Finsupp.single ξ 1 - Finsupp.single ζ (ULift.up ((a ^ i : (ZMod q)ˣ) : ZMod q))}

theorem twRel_le (q : ℕ) (i : ℤ) {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) :
    twRel q i A ≤ (twRel q i B).comap (Finsupp.lmapDomain _ _ (Prim.map f)) := by
  refine Submodule.span_le.mpr ?_
  rintro x ⟨ζ, ξ, a, hξ, rfl⟩
  simp only [SetLike.mem_coe, Submodule.mem_comap, map_sub, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  refine Submodule.subset_span ⟨Prim.map f ζ, Prim.map f ξ, a, ?_, rfl⟩
  show f ξ.1 = f ζ.1 ^ _
  rw [hξ, map_pow]

def twF (q : ℕ) (i : ℤ) : CommRingCat.{0} ⥤ ModuleCat.{1} (ULift.{1} (ZMod q)) where
  obj A := ModuleCat.of _ ((Prim q A →₀ ULift.{1} (ZMod q)) ⧸ twRel q i A)
  map f := ModuleCat.ofHom (Submodule.mapQ _ _ (Finsupp.lmapDomain _ _ (Prim.map f.hom)) (twRel_le q i f.hom))
  map_id A := by
    refine ModuleCat.hom_ext (Submodule.linearMap_qext _ (LinearMap.ext fun x => ?_))
    change Submodule.Quotient.mk (Finsupp.mapDomain id x) = Submodule.Quotient.mk x
    rw [Finsupp.mapDomain_id]
  map_comp f g := by
    refine ModuleCat.hom_ext (Submodule.linearMap_qext _ (LinearMap.ext fun x => ?_))
    change Submodule.Quotient.mk (Finsupp.mapDomain (Prim.map g.hom ∘ Prim.map f.hom) x) =
      Submodule.Quotient.mk (Finsupp.mapDomain (Prim.map g.hom) (Finsupp.mapDomain (Prim.map f.hom) x))
    rw [Finsupp.mapDomain_comp]

def tw (q : ℕ) (i : ℤ) : Shv (ZMod q) := ofRings (ZMod q) (twF q i)

def twGen {q : ℕ} (i : ℤ) {U : Scheme.{0}} (ζ : Prim q Γ(U, ⊤)) : Sec (tw q i) U :=
  ofRings.sec (twF q i) U (Submodule.Quotient.mk (Finsupp.single ζ 1))

def resGen {q : ℕ} (i : ℤ) {U : Scheme.{0}} (ζ : Prim q Γ(U, ⊤)) : Sec ((res _ (tw q i)).X 0) U :=
  Sec.map (resι _ (tw q i)) (twGen i ζ)

abbrev Ht (q : ℕ) (E : Spc) (n i : ℤ) : Type 1 := H (ZMod q) E (tw q i) n


end GlobalTheory.EtC

#print axioms GlobalTheory.EtC.tw

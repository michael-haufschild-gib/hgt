import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexCohomology

/-! Composition and scalar multiplication of cocycles descend to
cohomology of complexes of homomorphisms. -/

noncomputable section

open CategoryTheory CochainComplex CochainComplex.HomComplex

namespace GlobalTheory.EtC

section General
universe v u
variable {C : Type u} [Category.{v} C] [Preadditive C] {K L M : CochainComplex C ℤ} {m n k : ℤ}

def zcomp (a : Cocycle K L m) (b : Cocycle L M n) (h : m + n = k) : Cocycle K M k :=
  Cocycle.mk (a.1.comp b.1 h) (k + 1) rfl (by
    rw [δ_comp _ _ h (m + 1) (n + 1) (k + 1) rfl rfl rfl]
    simp)

def cpre (a : Cocycle K L m) (M : CochainComplex C ℤ) (n k : ℤ) (h : m + n = k) :
    CohomologyClass L M n →+ CohomologyClass K M k :=
  CohomologyClass.descAddMonoidHom
    (AddMonoidHom.mk' (fun b => CohomologyClass.mk (zcomp a b h)) (fun b b' => by
      rw [← CohomologyClass.mk_add]; congr 1
      exact Cocycle.ext (Cochain.comp_add _ _ _ h)))
    (by
      rintro ⟨b, hb⟩ ⟨n', hn', β, rfl⟩
      change CohomologyClass.mk _ = 0
      rw [CohomologyClass.mk_eq_zero_iff]
      refine ⟨m + n', by omega, a.1.comp β rfl, ?_⟩
      rw [δ_comp _ _ rfl (m + 1) n k (by omega) rfl hn']
      simp [zcomp])

def cpost (K : CochainComplex C ℤ) (b : Cocycle L M n) (m k : ℤ) (h : m + n = k) :
    CohomologyClass K L m →+ CohomologyClass K M k :=
  CohomologyClass.descAddMonoidHom
    (AddMonoidHom.mk' (fun a => CohomologyClass.mk (zcomp a b h)) (fun a a' => by
      rw [← CohomologyClass.mk_add]; congr 1
      exact Cocycle.ext (Cochain.add_comp _ _ _ h)))
    (by
      rintro ⟨a, ha⟩ ⟨m', hm', α, rfl⟩
      change CohomologyClass.mk _ = 0
      rw [CohomologyClass.mk_eq_zero_iff]
      let w : Cochain L M n := b.1
      refine ⟨m' + n, by omega, n.negOnePow • α.comp w rfl, ?_⟩
      change δ (m' + n) k (n.negOnePow • α.comp w rfl) = (δ m' m α).comp w h
      have hw : δ n (n + 1) w = 0 := b.δ_eq_zero _
      calc
        δ (m' + n) k (n.negOnePow • α.comp w rfl) =
            n.negOnePow • δ (m' + n) k (α.comp w rfl) :=
          δ_units_smul (R := ℤ) (m' + n) k n.negOnePow (α.comp w rfl)
        _ = (δ m' m α).comp w h := by
          have hd := δ_comp α w rfl m (n + 1) k (by omega) hm' rfl
          simp only [hw, Cochain.comp_zero, zero_add] at hd
          exact (congrArg (n.negOnePow • ·) hd).trans (by simp [smul_smul]))

theorem cpre_mk (a : Cocycle K L m) (b : Cocycle L M n) (h : m + n = k) :
    cpre a M n k h (CohomologyClass.mk b) = CohomologyClass.mk (zcomp a b h) := rfl

theorem cpost_mk (a : Cocycle K L m) (b : Cocycle L M n) (h : m + n = k) :
    cpost K b m k h (CohomologyClass.mk a) = CohomologyClass.mk (zcomp a b h) := rfl

variable {S : Type*} [Ring S] [Linear S C]

def csmul (K L : CochainComplex C ℤ) (n : ℤ) (r : S) : CohomologyClass K L n →+ CohomologyClass K L n :=
  CohomologyClass.descAddMonoidHom
    (AddMonoidHom.mk' (fun a => CohomologyClass.mk (r • a)) (fun a a' => by rw [smul_add, CohomologyClass.mk_add]))
    (by
      rintro ⟨a, ha⟩ ⟨m', hm', α, rfl⟩
      change CohomologyClass.mk _ = 0
      rw [CohomologyClass.mk_eq_zero_iff]
      exact ⟨m', hm', r • α, δ_smul _ _ _ _⟩)

abbrev cmodule (S : Type*) [Ring S] [Linear S C] (K L : CochainComplex C ℤ) (n : ℤ) : Module S (CohomologyClass K L n) where
  smul r x := csmul K L n r x
  one_smul x := by
    obtain ⟨x, rfl⟩ := x.mk_surjective
    exact congrArg CohomologyClass.mk (one_smul _ x)
  mul_smul r s x := by
    obtain ⟨x, rfl⟩ := x.mk_surjective
    exact congrArg CohomologyClass.mk (mul_smul r s x)
  smul_zero r := map_zero (csmul K L n r)
  smul_add r := map_add (csmul K L n r)
  add_smul r s x := by
    obtain ⟨x, rfl⟩ := x.mk_surjective
    exact congrArg CohomologyClass.mk (add_smul r s x)
  zero_smul x := by
    obtain ⟨x, rfl⟩ := x.mk_surjective
    exact congrArg CohomologyClass.mk (zero_smul _ x)

end General

end GlobalTheory.EtC

#print axioms GlobalTheory.EtC.cpre
#print axioms GlobalTheory.EtC.cpost
#print axioms GlobalTheory.EtC.cmodule

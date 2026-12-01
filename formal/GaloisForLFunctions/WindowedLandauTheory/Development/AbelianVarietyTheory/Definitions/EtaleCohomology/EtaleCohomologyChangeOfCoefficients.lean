import GaloisForLFunctions.WindowedLandauTheory.Development.AbelianVarietyTheory.Definitions.EtaleCohomology.EtaleCochainEvaluation

/-! A natural additive map of coefficient complexes induces a map on cohomology,
including when the scalar rings differ. -/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex

namespace GlobalTheory.EtC

section
variable {S R : Type} [CommRing S] [CommRing R]

structure SemiMap (I : Cx S) (J : Cx R) where
  app : ∀ (U : Scheme.{0}) (s : ℤ), Sec (I.X s) U →+ Sec (J.X s) U
  nat : ∀ {V U : Scheme.{0}} (g : V ⟶ U) (s : ℤ) (a : Sec (I.X s) U), Sec.res g (app U s a) = app V s (Sec.res g a)
  comm : ∀ (U : Scheme.{0}) (s t : ℤ) (a : Sec (I.X s) U), Sec.map (J.d s t) (app U s a) = app U t (Sec.map (I.d s t) a)

structure NatOp (I : Cx S) (J : Cx R) where
  app : ∀ (E : Spc) (n : ℤ), CohomologyClass ((chains S).obj E) I n →+ CohomologyClass ((chains R).obj E) J n
  nat : ∀ {E E' : Spc} (f : E ⟶ E') (n : ℤ) (x : CohomologyClass ((chains S).obj E') I n),
    cpre (Cocycle.ofHom ((chains R).map f)) J n n (zero_add n) (app E' n x) =
      app E n (cpre (Cocycle.ofHom ((chains S).map f)) I n n (zero_add n) x)

end

def SemiMap.IsImage {R S : Type} [CommRing R] [CommRing S] {I : Cx S} {J : Cx R} (ρ : SemiMap I J) {E : Spc} {n : ℤ}
    (α : Cochain ((chains S).obj E) I n) (β : Cochain ((chains R).obj E) J n) : Prop :=
  ∀ (p : ℕ) (s : ℤ) (h : -(p : ℤ) + n = s) (U : Scheme.{0}) (x : Sx E p U), ev β p s h U x = ρ.app U s (ev α p s h U x)


namespace SemiMap

open CochainEvaluation

variable {R : Type} [CommRing R]
variable {S : Type} [CommRing S] {I : Cx S} {J : Cx R} (ρ : SemiMap I J) {E : Spc} {n : ℤ}

theorem image_cochain_exists (a : Cochain ((chains S).obj E) I n) : ∃ b, ρ.IsImage a b :=
  ev_exists (fun p s h U x => ρ.app U s (ev a p s h U x)) (fun p s h V U g x => by rw [ρ.nat, ev_res])

theorem image_unique {a : Cochain ((chains S).obj E) I n} {b b' : Cochain ((chains R).obj E) J n}
    (h : ρ.IsImage a b) (h' : ρ.IsImage a b') : b = b' :=
  ev_ext b b' fun p s hs U x => (h p s hs U x).trans (h' p s hs U x).symm

theorem image_add {a a' : Cochain ((chains S).obj E) I n} {b b' : Cochain ((chains R).obj E) J n}
    (h : ρ.IsImage a b) (h' : ρ.IsImage a' b') : ρ.IsImage (a + a') (b + b') := fun p s hs U x => by
  rw [ev_add, ev_add, map_add, h p s hs, h' p s hs]

theorem image_zero : ρ.IsImage (0 : Cochain ((chains S).obj E) I n) 0 := fun p s hs U x => by
  rw [ev_zero, ev_zero, map_zero]

theorem image_δ {m : ℤ} (hm : n + 1 = m) {a : Cochain ((chains S).obj E) I n} {b : Cochain ((chains R).obj E) J n}
    (h : ρ.IsImage a b) : ρ.IsImage (δ n m a) (δ n m b) := by
  intro p t ht U x
  cases p with
  | zero => rw [ev_δ_zero hm b U _ t rfl, ev_δ_zero hm a U _ t rfl, h, ρ.comm]
  | succ p =>
    rw [ev_δ_succ hm b U p _ t rfl, ev_δ_succ hm a U p _ t rfl, h, ρ.comm, map_add, Units.smul_def, Units.smul_def, map_zsmul, map_sum]
    refine congrArg₂ (· + ·) rfl (congrArg _ (Finset.sum_congr rfl fun i _ => ?_))
    rw [map_zsmul, h]

theorem image_pull {E' : Spc} (f : E' ⟶ E) {a : Cochain ((chains S).obj E) I n} {b : Cochain ((chains R).obj E) J n}
    (h : ρ.IsImage a b) : ρ.IsImage ((Cochain.ofHom ((chains S).map f)).comp a (zero_add n))
      ((Cochain.ofHom ((chains R).map f)).comp b (zero_add n)) := fun p s hs U x => by
  rw [ev_pull, ev_pull, h]

def imgc (α : Cocycle ((chains S).obj E) I n) : Cocycle ((chains R).obj E) J n :=
  Cocycle.mk (image_cochain_exists ρ α.1).choose (n + 1) rfl (by
    have h := image_δ ρ rfl (image_cochain_exists ρ α.1).choose_spec
    rw [Cocycle.δ_eq_zero] at h
    exact image_unique ρ h (image_zero ρ))

theorem imgc_spec (α : Cocycle ((chains S).obj E) I n) : ρ.IsImage α.1 (imgc ρ α).1 :=
  (image_cochain_exists ρ α.1).choose_spec

theorem imgc_eq (α : Cocycle ((chains S).obj E) I n) (β : Cocycle ((chains R).obj E) J n) (h : ρ.IsImage α.1 β.1) :
    imgc ρ α = β := Cocycle.ext (image_unique ρ (imgc_spec ρ α) h)

def op : NatOp I J where
  app E n := CohomologyClass.descAddMonoidHom
    (AddMonoidHom.mk' (fun α => CohomologyClass.mk (imgc ρ α)) (fun α α' => by
      rw [← CohomologyClass.mk_add]; congr 1
      exact imgc_eq ρ _ _ (image_add ρ (imgc_spec ρ α) (imgc_spec ρ α'))))
    (by
      rintro ⟨a, ha⟩ ⟨n', hn', a', rfl⟩
      change CohomologyClass.mk _ = 0
      rw [CohomologyClass.mk_eq_zero_iff]
      obtain ⟨b, hb⟩ := image_cochain_exists ρ a'
      exact ⟨n', hn', b, image_unique ρ (image_δ ρ hn' hb) (imgc_spec ρ ⟨_, ha⟩)⟩)
  nat f n x := by
    obtain ⟨x, rfl⟩ := x.mk_surjective
    exact congrArg CohomologyClass.mk (imgc_eq ρ (zcomp (Cocycle.ofHom ((chains S).map f)) x (zero_add n))
      (zcomp (Cocycle.ofHom ((chains R).map f)) (imgc ρ x) (zero_add n)) (image_pull ρ f (imgc_spec ρ x))).symm

theorem op_mk (α : Cocycle ((chains S).obj E) I n) :
    ρ.op.app E n (CohomologyClass.mk α) = CohomologyClass.mk (imgc ρ α) := rfl

end SemiMap

end GlobalTheory.EtC

#print axioms GlobalTheory.EtC.SemiMap.op

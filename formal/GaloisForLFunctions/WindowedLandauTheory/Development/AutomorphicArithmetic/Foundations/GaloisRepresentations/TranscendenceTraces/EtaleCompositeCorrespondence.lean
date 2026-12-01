import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.GaloisRepresentations.TranscendenceTraces.EtaleCorrespondenceComposition

/-! Pullback squares for a composite factor through the intermediate scheme.
The fibre sum and the correspondence cochain map compose along this factorization. -/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry CochainComplex CochainComplex.HomComplex GlobalTheory.EtC

namespace UpperTheory.Gal.TranscendenceTraces

theorem sum_fibre_comp {W V U : Scheme.{0}} (r : W ⟶ V) (p : V ⟶ U) [IsFinite r] [IsFinite p]
    {Ω : Type} [Field Ω] (x : gp Ω ⟶ U) {M : Type*} [AddCommGroup M] (c : (gp Ω ⟶ W) → M) :
    ∑ᶠ z ∈ fib (r ≫ p) x, c z = ∑ᶠ y ∈ fib p x, ∑ᶠ z ∈ fib r y, c z := by
  have hset : fib (r ≫ p) x = ⋃ y ∈ fib p x, fib r y := by
    ext z
    simp only [fib, Set.mem_setOf_eq, Set.mem_iUnion, exists_prop]
    constructor
    · intro hz
      exact ⟨z ≫ r, by rw [Category.assoc]; exact hz, rfl⟩
    · rintro ⟨y, hy, hz⟩
      rw [← Category.assoc, hz, hy]
  have hdisj : (fib p x).PairwiseDisjoint (fun y => fib r y) := by
    intro y₁ _ y₂ _ hne
    refine Set.disjoint_left.mpr ?_
    intro z h₁ h₂
    apply hne
    simp only [fib, Set.mem_setOf_eq] at h₁ h₂
    rw [← h₁, ← h₂]
  change ∑ᶠ z ∈ fib (r ≫ p) x, c z = ∑ᶠ y ∈ fib p x, ∑ᶠ z ∈ fib r y, c z
  rw [hset]
  exact finsum_mem_biUnion hdisj (GlobalTheory.FinEt.finite_geometric_fibre p x) (fun y _ => GlobalTheory.FinEt.finite_geometric_fibre r y)

namespace CompositeCorrespondence

variable {W Z S : Scheme.{0}} (r : W ⟶ Z) (p : Z ⟶ S)

def innerMap (A : Sq (r ≫ p)) : A.V ⟶ pullback p A.u :=
  pullback.lift (A.v ≫ r) A.r (by rw [Category.assoc]; exact A.pb.w)

theorem innerMap_fst (A : Sq (r ≫ p)) : innerMap r p A ≫ pullback.fst p A.u = A.v ≫ r := pullback.lift_fst _ _ _

theorem innerMap_snd (A : Sq (r ≫ p)) : innerMap r p A ≫ pullback.snd p A.u = A.r := pullback.lift_snd _ _ _

abbrev outerSquare (A : Sq (r ≫ p)) : Sq p := Sq.of p A.u

def innerSquare (A : Sq (r ≫ p)) : Sq r :=
  ⟨pullback p A.u, A.V, pullback.fst p A.u, A.v, innerMap r p A,
    IsPullback.of_bot (by rw [innerMap_snd]; exact A.pb) (innerMap_fst r p A).symm (IsPullback.of_hasPullback p A.u)⟩

variable {r p}

def middleMap {A A' : Sq (r ≫ p)} (t : A.To A') : pullback p A.u ⟶ pullback p A'.u :=
  pullback.lift (pullback.fst p A.u) (pullback.snd p A.u ≫ t.g)
    (by rw [Category.assoc, t.hu]; exact pullback.condition)

theorem middleMap_fst {A A' : Sq (r ≫ p)} (t : A.To A') : middleMap t ≫ pullback.fst p A'.u = pullback.fst p A.u :=
  pullback.lift_fst _ _ _

theorem middleMap_snd {A A' : Sq (r ≫ p)} (t : A.To A') :
    middleMap t ≫ pullback.snd p A'.u = pullback.snd p A.u ≫ t.g := pullback.lift_snd _ _ _

def toOuter {A A' : Sq (r ≫ p)} (t : A.To A') : (outerSquare r p A).To (outerSquare r p A') :=
  ⟨t.g, middleMap t, t.hu, middleMap_fst t, middleMap_snd t⟩

def toInner {A A' : Sq (r ≫ p)} (t : A.To A') : (innerSquare r p A).To (innerSquare r p A') :=
  ⟨middleMap t, t.k, middleMap_fst t, t.hv, by
      change t.k ≫ innerMap r p A' = innerMap r p A ≫ middleMap t
      apply pullback.hom_ext
      · rw [Category.assoc, Category.assoc, innerMap_fst, middleMap_fst, innerMap_fst, ← Category.assoc, t.hv]
      · rw [Category.assoc, Category.assoc, innerMap_snd, middleMap_snd, ← Category.assoc, innerMap_snd, t.hr]⟩

variable (r p)

private def composeSections {R₁ R₂ R₃ : Type} [CommRing R₁] [CommRing R₂] [CommRing R₃] {F : Shv R₁} {G : Shv R₂} {H : Shv R₃}
    (a : Fam0 r F G) (b : Fam0 p G H) : Fam0 (r ≫ p) F H where
  app A := (b.app (outerSquare r p A)).comp (a.app (innerSquare r p A))
  nat {A A'} t x := by
    have h1 := b.nat (toOuter t) (a.app (innerSquare r p A') x)
    have h2 := a.nat (toInner t) x
    exact h1.trans (congrArg (b.app (outerSquare r p A)) h2)


variable {R₁ R₂ R₃ : Type} [CommRing R₁] [CommRing R₂] [CommRing R₃]
    {I : Cx R₁} {J : Cx R₂} {K : Cx R₃}

def composeFamily (σ : Fam r I J) (τ : Fam p J K) : Fam (r ≫ p) I K where
  deg s := composeSections r p (σ.deg s) (τ.deg s)
  comm A s t a :=
    (τ.comm (outerSquare r p A) s t _).trans
      (congrArg ((τ.deg t).app (outerSquare r p A)) (σ.comm (innerSquare r p A) s t a))

theorem op_composeFamily (σ : Fam r I J) (τ : Fam p J K) (n : ℤ)
    (x : CohomologyClass ((chains R₁).obj (sch.obj W)) I n) :
    (composeFamily r p σ τ).op n x = τ.op n (σ.op n x) := by
  obtain ⟨a, rfl⟩ := x.mk_surjective
  rw [Fam.op_mk, Fam.op_mk, Fam.op_mk]
  apply congrArg CohomologyClass.mk
  apply Fam.cocycleMap_unique
  intro k s hs A
  let B := outerSquare r p A
  let C := innerSquare r p A
  change ev (τ.cochainMap n (σ.cocycleMap n a).1) k s hs B.U B.u =
    (τ.deg s).app B ((σ.deg s).app C (ev a.1 k s hs C.V C.v))
  have ht := τ.cochainMap_image (σ.cocycleMap n a).1 k s hs B
  have hh := σ.cochainMap_image a.1 k s hs C
  exact ht.trans (congrArg ((τ.deg s).app B) hh)

end CompositeCorrespondence
end UpperTheory.Gal.TranscendenceTraces

#print axioms UpperTheory.Gal.TranscendenceTraces.CompositeCorrespondence.op_composeFamily

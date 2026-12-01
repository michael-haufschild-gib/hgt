import GaloisForLFunctions.WindowedLandauTheory.Development.AbelianVarietyTheory.Definitions.EtaleCohomology.EtaleTateSectionLabels
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.GaloisRepresentations.TranscendenceTraces.FiniteSchemeGeometricFibres

/-! Weighted sums of étale sections are specified fibrewise.
A weight is admissible when its geometric fibre sums on locally
constant integer functions remain locally constant under base change. -/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC

namespace UpperTheory.Gal.TranscendenceTraces

abbrev Wt (Z : Scheme.{0}) : Type 1 :=
  ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω], (gp Ω ⟶ Z) → ℤ

def fib {Ω : Type} [Field Ω] {V U : Scheme.{0}} (r : V ⟶ U) (x : gp Ω ⟶ U) :
    Set (gp Ω ⟶ V) := {z | z ≫ r = x}

def Wt.const (Z : Scheme.{0}) (d : ℤ) : Wt Z := fun _ _ _ _ => d

structure Sq {Z S : Scheme.{0}} (p : Z ⟶ S) : Type 1 where
  U : Scheme.{0}
  V : Scheme.{0}
  u : U ⟶ S
  v : V ⟶ Z
  r : V ⟶ U
  pb : IsPullback v r p u

abbrev Sq.of {Z S U : Scheme.{0}} (p : Z ⟶ S) (u : U ⟶ S) : Sq p :=
  ⟨U, pullback p u, u, pullback.fst p u, pullback.snd p u, IsPullback.of_hasPullback p u⟩

def Sq.self {Z S : Scheme.{0}} (p : Z ⟶ S) : Sq p :=
  ⟨S, Z, 𝟙 S, 𝟙 Z, p, IsPullback.of_horiz_isIso ⟨by simp⟩⟩

structure Sq.To {Z S : Scheme.{0}} {p : Z ⟶ S} (A B : Sq p) where
  g : A.U ⟶ B.U
  k : A.V ⟶ B.V
  hu : g ≫ B.u = A.u
  hv : k ≫ B.v = A.v
  hr : k ≫ B.r = A.r ≫ g

theorem Sq.To.isPullback {Z S : Scheme.{0}} {p : Z ⟶ S} {A B : Sq p} (t : A.To B) :
    IsPullback t.k A.r B.r t.g :=
  IsPullback.of_right (by rw [t.hv, t.hu]; exact A.pb) t.hr B.pb

theorem Sq.finite {Z S : Scheme.{0}} {p : Z ⟶ S} [IsFinite p] (A : Sq p) : IsFinite A.r :=
  MorphismProperty.of_isPullback A.pb ‹_›

def IsWt {Z S : Scheme.{0}} (p : Z ⟶ S) (w : Wt Z) : Prop :=
  ∀ (A : Sq p) (φ : A.V → ℤ), IsLocallyConstant φ →
    ∃ ψ : A.U → ℤ, IsLocallyConstant ψ ∧
      ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (x : gp Ω ⟶ A.U),
        ψ (pt x) = ∑ᶠ z ∈ fib A.r x, w Ω (z ≫ A.v) * φ (pt z)

theorem isWt_zero {Z S : Scheme.{0}} (p : Z ⟶ S) : IsWt p (Wt.const Z 0) :=
  fun _ _ _ => ⟨0, IsLocallyConstant.const 0, fun _ _ _ _ => by simp [Wt.const]⟩

def IsSum {R : Type} [CommRing R] {F : Shv R} {Z S : Scheme.{0}} {p : Z ⟶ S}
    (w : Wt Z) (A : Sq p) (a : Sec F A.V) (b : Sec F A.U) : Prop :=
  ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (x : gp Ω ⟶ A.U),
    Sec.res x b = ∑ᶠ z ∈ fib A.r x, w Ω (z ≫ A.v) • Sec.res z a

theorem IsSum.res {R : Type} [CommRing R] {F : Shv R} {Z S : Scheme.{0}} {p : Z ⟶ S}
    {w : Wt Z} {A B : Sq p} (t : A.To B) {a : Sec F B.V} {b : Sec F B.U}
    (h : IsSum w B a b) : IsSum w A (Sec.res t.k a) (Sec.res t.g b) := by
  intro Ω _ _ x
  rw [← Sec.res_comp, h Ω (x ≫ t.g)]
  symm
  refine finsum_mem_eq_of_bijOn (fun z => z ≫ t.k)
    (GlobalTheory.FinEt.fibre_bijOn_of_isPullback t.isPullback x) ?_
  intro z _
  rw [← Sec.res_comp, Category.assoc, t.hv]

theorem IsSum.tw_unique {q : ℕ} [NeZero q] {i : ℤ} {Z S : Scheme.{0}} {p : Z ⟶ S}
    {w : Wt Z} {A : Sq p} {a : Sec (tw q i) A.V} {b c : Sec (tw q i) A.U}
    (hb : IsSum w A a b) (hc : IsSum w A a c) : b = c :=
  twSection_ext_geometricPoints i fun Ω _ _ x => (hb Ω x).trans (hc Ω x).symm

theorem exists_isSum_of_primitive {q : ℕ} [NeZero q] {i : ℤ} {Z S : Scheme.{0}}
    {p : Z ⟶ S} [IsFinite p] {w : Wt Z} (hw : IsWt p w) (A : Sq p)
    (ζ : Prim q Γ(A.U, ⊤)) (a : Sec (tw q i) A.V) :
    ∃ b : Sec (tw q i) A.U, IsSum w A a b := by
  letI : IsFinite A.r := A.finite
  obtain ⟨φ, hφ, hφa⟩ := exists_locallyConstant_of_twSection i (ζ.map A.r.appTop.hom) a
  obtain ⟨ψ, hψ, hsum⟩ := hw A φ hφ
  obtain ⟨b, hb⟩ := exists_twSection_of_locallyConstant i ζ ψ hψ
  refine ⟨b, fun Ω _ _ x => ?_⟩
  have hfin : (fib A.r x).Finite := GlobalTheory.FinEt.finite_geometric_fibre A.r x
  rw [hb Ω x, hsum Ω x, finsum_mem_eq_finite_toFinset_sum _ hfin,
    finsum_mem_eq_finite_toFinset_sum _ hfin, Finset.sum_smul]
  refine Finset.sum_congr rfl fun z hz => ?_
  have hzx : z ≫ A.r = x := hfin.mem_toFinset.mp hz
  rw [hφa Ω z, ← res_twGen i A.r ζ, ← Sec.res_comp, hzx, mul_smul]

end UpperTheory.Gal.TranscendenceTraces

#print axioms UpperTheory.Gal.TranscendenceTraces.IsSum.res
#print axioms UpperTheory.Gal.TranscendenceTraces.exists_isSum_of_primitive

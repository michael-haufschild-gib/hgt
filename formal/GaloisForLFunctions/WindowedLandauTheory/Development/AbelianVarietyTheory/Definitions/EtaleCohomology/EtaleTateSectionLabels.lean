import GaloisForLFunctions.WindowedLandauTheory.Development.AbelianVarietyTheory.Definitions.EtaleCohomology.EtaleTateGeometricSections
import GaloisForLFunctions.WindowedLandauTheory.Development.AbelianVarietyTheory.Definitions.EtaleCohomology.EtaleSectionsCover
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen

/-! With a primitive root on the base, Tate sections are described by
locally constant integer coefficients modulo the torsion modulus.
The coefficients are compared after restriction to geometric points. -/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry Opposite

namespace GlobalTheory.EtC

abbrev gp (K : Type) [Field K] := Spec (CommRingCat.of K)

def pt {K : Type} [Field K] {X : Scheme.{0}} (x : gp K ⟶ X) : X :=
  x (IsLocalRing.closedPoint K)

theorem pt_comp {K : Type} [Field K] {X Y : Scheme.{0}} (x : gp K ⟶ X) (f : X ⟶ Y) :
    pt (x ≫ f) = f (pt x) := Scheme.Hom.comp_apply _ _ _

theorem pt_eq {K : Type} [Field K] {X : Scheme.{0}} (x : gp K ⟶ X) (u : gp K) :
    x u = pt x := congrArg x (Subsingleton.elim _ _)

theorem exists_geometricPoint (X : Scheme.{0}) (u : X) :
    ∃ (K : Type) (_ : Field K) (_ : IsAlgClosed K) (x : gp K ⟶ X), pt x = u := by
  let K := AlgebraicClosure (X.residueField u)
  let x : gp K ⟶ X :=
    Spec.map (CommRingCat.ofHom (algebraMap (X.residueField u) K)) ≫ X.fromSpecResidueField u
  exact ⟨K, inferInstance, inferInstance, x,
    (Scheme.Hom.comp_apply _ _ _).trans (Scheme.fromSpecResidueField_apply u _)⟩

private theorem res_res {R : Type} [CommRing R] {F : Shv R} {X Y Z : Scheme.{0}}
    (g : X ⟶ Y) (h : Y ⟶ Z) (x : Sec F Z) :
    Sec.res g (Sec.res h x) = Sec.res (g ≫ h) x :=
  (Sec.res_comp g h x).symm

private theorem nsmul_twSection_mod {q : ℕ} {i : ℤ} {U : Scheme.{0}}
    (n : ℕ) (x : Sec (tw q i) U) : n • x = (n % q) • x := by
  conv_lhs => rw [← Nat.mod_add_div n q]
  simp only [add_nsmul, mul_nsmul', nsmul_twSection, add_zero]


private theorem res_eq_of_range {q : ℕ} {i : ℤ} {U V : Scheme.{0}} (g : V ⟶ U) [Etale g]
    (y G : Sec (tw q i) U) (c : ℕ) (h : Sec.res g y = c • Sec.res g G) {Ω : Type} [Field Ω]
    (x : gp Ω ⟶ U) (hx : pt x ∈ Set.range g) : Sec.res x y = c • Sec.res x G := by
  obtain ⟨v, hv⟩ := hx
  obtain ⟨t, -, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := x) (g := g)
    (IsLocalRing.closedPoint Ω) v hv.symm
  have hE : Etale (pullback.fst x g) := inferInstance
  have hz := (sec_sep_glue_of_points _ (tw q i) (gp Ω) Unit (fun _ => pullback x g) (fun _ => pullback.fst x g)
    (fun _ => hE) (fun u => ⟨(), t, Subsingleton.elim _ _⟩)).1 (Sec.res x y - c • Sec.res x G) (fun _ => by
      rw [Sec.res_sub, Sec.res_nsmul, res_res, res_res, pullback.condition, ← res_res, ← res_res, h, Sec.res_nsmul, sub_self])
  exact sub_eq_zero.mp hz

theorem exists_locallyConstant_of_twSection {q : ℕ} [NeZero q] (i : ℤ)
    {U : Scheme.{0}} (ζ : Prim q Γ(U, ⊤)) (y : Sec (tw q i) U) :
    ∃ φ : U → ℤ, IsLocallyConstant φ ∧ ∀ (K : Type) [Field K] [IsAlgClosed K]
      (x : gp K ⟶ U), Sec.res x y = φ (pt x) • Sec.res x (twGen i ζ) := by
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  let P : (V : Scheme.{0}) → (V ⟶ U) → Prop :=
    fun V g => ∃ c : ℕ, Sec.res g y = c • Sec.res g (twGen i ζ)
  have hP : ∀ (V W : Scheme) (g : V ⟶ U) (k : W ⟶ V), P V g → P W (k ≫ g) := by
    rintro V W g k ⟨c, hc⟩
    exact ⟨c, by rw [← res_res, hc, Sec.res_nsmul, res_res]⟩
  have hloc : Loc U P := twSection_locally_mul i ζ y
  have hpts := (loc_iff_etale_affine_points U P hP).mp hloc
  choose V g hVa hge hgr hc using hpts
  choose c hc using hc
  have key : ∀ (u : U) {Ω : Type} [Field Ω] (x : gp Ω ⟶ U), pt x ∈ Set.range (g u) →
      Sec.res x y = c u • Sec.res x (twGen i ζ) := by
    intro u Ω _ x hx
    haveI := hge u
    exact res_eq_of_range (g u) y (twGen i ζ) (c u) (hc u) x hx
  have uniq : ∀ (u u' : U) {Ω : Type} [Field Ω] (x : gp Ω ⟶ U),
      pt x ∈ Set.range (g u) → pt x ∈ Set.range (g u') → c u % q = c u' % q := by
    intro u u' Ω _ x hx hx'
    have hR : ∀ n : ℕ, n • Sec.res x (twGen i ζ) = 0 → q ∣ n := by
      intro n hn
      rw [res_twGen] at hn
      letI : Nonempty (gp Ω) := ⟨IsLocalRing.closedPoint Ω⟩
      exact dvd_of_twGen_nsmul_eq_zero i _ n hn
    have heq : (c u % q) • Sec.res x (twGen i ζ) = (c u' % q) • Sec.res x (twGen i ζ) := by
      rw [← nsmul_twSection_mod, ← nsmul_twSection_mod, ← key u x hx, ← key u' x hx']
    have hlt : ∀ a b : ℕ, a < q → b < q → a ≤ b →
        a • Sec.res x (twGen i ζ) = b • Sec.res x (twGen i ζ) → a = b := by
      intro a b ha hb hab he
      have hs : a • Sec.res x (twGen i ζ) + (b - a) • Sec.res x (twGen i ζ) =
          a • Sec.res x (twGen i ζ) + 0 := by
        rw [← add_nsmul, Nat.add_sub_cancel' hab, add_zero, he]
      have h0 := hR (b - a) (add_left_cancel hs)
      have := Nat.eq_zero_of_dvd_of_lt h0 (by omega)
      omega
    rcases le_total (c u % q) (c u' % q) with hab | hab
    · exact hlt _ _ (Nat.mod_lt _ hq) (Nat.mod_lt _ hq) hab heq
    · exact (hlt _ _ (Nat.mod_lt _ hq) (Nat.mod_lt _ hq) hab heq.symm).symm
  refine ⟨fun u => ((c u % q : ℕ) : ℤ), ?_, ?_⟩
  · rw [IsLocallyConstant.iff_exists_open]
    intro u
    letI := hge u
    refine ⟨Set.range (g u), (g u).isOpenMap.isOpen_range, hgr u, fun u' hu' => ?_⟩
    obtain ⟨Ω, _, _, x, hx⟩ := exists_geometricPoint U u'
    have hx1 : pt x ∈ Set.range (g u) := hx ▸ hu'
    have hx2 : pt x ∈ Set.range (g u') := hx ▸ hgr u'
    simp only [uniq u' u x hx2 hx1]
  · intro Ω _ _ x
    rw [key (pt x) x (hgr (pt x)), natCast_zsmul, ← nsmul_twSection_mod]

theorem exists_twSection_of_locallyConstant {q : ℕ} [NeZero q] (i : ℤ)
    {U : Scheme.{0}} (ζ : Prim q Γ(U, ⊤)) (φ : U → ℤ) (hφ : IsLocallyConstant φ) :
    ∃ y : Sec (tw q i) U, ∀ (K : Type) [Field K] [IsAlgClosed K] (x : gp K ⟶ U),
      Sec.res x y = φ (pt x) • Sec.res x (twGen i ζ) := by
  let V : ℤ → U.Opens := fun n => ⟨{x | φ x = n}, hφ.isOpen_fiber n⟩
  have hmem : ∀ (n : ℤ) (v : (V n : Scheme)), φ ((V n).ι v) = n := by
    intro n v
    have h1 : (V n).ι v ∈ Set.range (V n).ι := ⟨v, rfl⟩
    rw [Scheme.Opens.range_ι] at h1
    exact h1
  have hcov : ∀ u : U, ∃ n, ∃ v, (V n).ι v = u := by
    intro u
    refine ⟨φ u, ?_⟩
    have h1 : u ∈ Set.range (V (φ u)).ι := by
      rw [Scheme.Opens.range_ι]
      exact rfl
    exact h1
  obtain ⟨y, hy⟩ := (sec_sep_glue_of_points (ZMod q) (tw q i) U ℤ (fun n => (V n : Scheme)) (fun n => (V n).ι)
    (fun n => inferInstance) hcov).2 (fun n => n • Sec.res (V n).ι (twGen i ζ)) (by
      intro n m
      by_cases h : n = m
      · subst h
        rw [Sec.res_zsmul, Sec.res_zsmul, res_res, res_res, pullback.condition]
      · haveI : IsEmpty ↥(pullback (V n).ι (V m).ι) := by
          refine ⟨fun p => h ?_⟩
          have e1 := hmem n (pullback.fst (V n).ι (V m).ι p)
          have e2 := hmem m (pullback.snd (V n).ι (V m).ι p)
          have hc : (V n).ι (pullback.fst (V n).ι (V m).ι p) =
              (V m).ι (pullback.snd (V n).ι (V m).ι p) :=
            congrArg (fun f : pullback (V n).ι (V m).ι ⟶ U => f p) pullback.condition
          rw [hc] at e1
          exact e1.symm.trans e2
        exact Sec.eq_of_isEmpty _ _)
  refine ⟨y, ?_⟩
  intro Ω _ _ x
  have hr : Set.range x ⊆ Set.range (V (φ (pt x))).ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨s, rfl⟩
    show φ (x s) = φ (pt x)
    rw [show s = IsLocalRing.closedPoint Ω from Subsingleton.elim _ _]
    rfl
  obtain ⟨k, hk⟩ : ∃ k, k ≫ (V (φ (pt x))).ι = x := ⟨_, IsOpenImmersion.lift_fac _ _ hr⟩
  calc Sec.res x y = Sec.res (k ≫ (V (φ (pt x))).ι) y := by rw [hk]
    _ = Sec.res k ((φ (pt x)) • Sec.res (V (φ (pt x))).ι (twGen i ζ)) := by
        rw [← res_res, hy]
    _ = φ (pt x) • Sec.res x (twGen i ζ) := by rw [Sec.res_zsmul, res_res, hk]

end GlobalTheory.EtC

#print axioms GlobalTheory.EtC.exists_locallyConstant_of_twSection
#print axioms GlobalTheory.EtC.exists_twSection_of_locallyConstant

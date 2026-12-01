import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.GaloisRepresentations.TranscendenceTraces.EtaleWeightedSections
import GaloisForLFunctions.WindowedLandauTheory.Development.AbelianVarietyTheory.Definitions.EtaleCohomology.GeometricPointLifting

/-! The weighted sum of a torsion Tate section exists by gluing
its sums on étale neighborhoods with primitive roots. -/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC

namespace UpperTheory.Gal.TranscendenceTraces

variable {Z S : Scheme.{0}} {p : Z ⟶ S}

abbrev Sq.baseChange (A : Sq p) {U : Scheme.{0}} (g : U ⟶ A.U) : Sq p :=
  ⟨U, pullback A.r g, g ≫ A.u, pullback.fst A.r g ≫ A.v, pullback.snd A.r g,
    (IsPullback.of_hasPullback A.r g).paste_horiz A.pb⟩

def Sq.baseChangeTo (A : Sq p) {U : Scheme.{0}} (g : U ⟶ A.U) : (A.baseChange g).To A :=
  ⟨g, pullback.fst A.r g, rfl, rfl, pullback.condition⟩

def Sq.baseChangeMap (A : Sq p) {U U' : Scheme.{0}} {g : U ⟶ A.U} {g' : U' ⟶ A.U}
    (k : U ⟶ U') (hk : k ≫ g' = g) : (A.baseChange g).To (A.baseChange g') where
  g := k
  k := pullback.lift (pullback.fst A.r g) (pullback.snd A.r g ≫ k) (by
    rw [Category.assoc, hk]
    exact pullback.condition)
  hu := by simp [Sq.baseChange, ← Category.assoc, hk]
  hv := by
    change pullback.lift _ _ _ ≫ pullback.fst A.r g' ≫ A.v = pullback.fst A.r g ≫ A.v
    rw [pullback.lift_fst_assoc]
  hr := pullback.lift_snd _ _ _

theorem exists_isSum_tw {q : ℕ} [NeZero q] {i : ℤ} [IsFinite p] {w : Wt Z}
    (hw : IsWt p w) (hq : IsUnit (q : Γ(S, ⊤))) (A : Sq p) (a : Sec (tw q i) A.V) :
    ∃ b : Sec (tw q i) A.U, IsSum w A a b := by
  have hqA : IsUnit (q : Γ(A.U, ⊤)) := by simpa using hq.map A.u.appTop.hom
  have hcov := (loc_iff_etale_affine_points A.U
    (fun V _ => Nonempty (Prim q Γ(V, ⊤)))
    (fun V W _ k h => ⟨h.some.map k.appTop.hom⟩)).mp (PrimLoc.locally_exists_primitive hqA)
  choose U g _ hg hsurj hζ using hcov
  have hex (u : A.U) :
      ∃ b : Sec (tw q i) (U u),
        IsSum w (A.baseChange (g u)) (Sec.res (A.baseChangeTo (g u)).k a) b :=
    exists_isSum_of_primitive hw (A.baseChange (g u)) (hζ u).some _
  choose b hb using hex
  have hcover : ∀ u : A.U, ∃ i v, g i v = u := fun u =>
    ⟨u, (hsurj u).choose, (hsurj u).choose_spec⟩
  obtain ⟨b₀, hb₀⟩ := (sec_sep_glue_of_points (ZMod q) (tw q i) A.U _ U g hg hcover).2 b (by
    intro j k
    let f := pullback.fst (g j) (g k) ≫ g j
    let t₁ : (A.baseChange f).To (A.baseChange (g j)) :=
      A.baseChangeMap (pullback.fst (g j) (g k)) rfl
    let t₂ : (A.baseChange f).To (A.baseChange (g k)) :=
      A.baseChangeMap (pullback.snd (g j) (g k)) pullback.condition.symm
    have h₁ : IsSum w (A.baseChange f) (Sec.res (A.baseChangeTo f).k a) (Sec.res t₁.g (b j)) := by
      simpa only [← Sec.res_comp, t₁, Sq.baseChangeMap, Sq.baseChangeTo, pullback.lift_fst] using (hb j).res t₁
    have h₂ : IsSum w (A.baseChange f) (Sec.res (A.baseChangeTo f).k a) (Sec.res t₂.g (b k)) := by
      simpa only [← Sec.res_comp, t₂, Sq.baseChangeMap, Sq.baseChangeTo, pullback.lift_fst] using (hb k).res t₂
    exact h₁.tw_unique h₂)
  refine ⟨b₀, fun Ω _ _ x => ?_⟩
  let u := pt x
  letI : Etale (g u) := hg u
  obtain ⟨y, hy⟩ := exists_geometric_lift (g u) x (hsurj u)
  let t := A.baseChangeTo (g u)
  rw [← hy, Sec.res_comp, hb₀ u, hb u Ω y]
  refine finsum_mem_eq_of_bijOn (fun z => z ≫ t.k)
    (GlobalTheory.FinEt.fibre_bijOn_of_isPullback t.isPullback y) ?_
  intro z _
  rw [← Sec.res_comp, Category.assoc, t.hv]

end UpperTheory.Gal.TranscendenceTraces

#print axioms UpperTheory.Gal.TranscendenceTraces.exists_isSum_tw

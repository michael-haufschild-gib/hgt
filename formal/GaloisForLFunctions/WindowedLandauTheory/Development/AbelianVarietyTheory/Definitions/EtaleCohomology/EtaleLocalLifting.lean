import GaloisForLFunctions.WindowedLandauTheory.Development.AbelianVarietyTheory.Definitions.EtaleCohomology.EtaleSimplicialCohomology
import Mathlib.CategoryTheory.Sites.EpiMono
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! Exactness of a short complex of étale sheaves is local liftability
of sections in the kernel. Sheafification is locally bijective. -/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry Opposite

namespace GlobalTheory.EtC

def Loc (U : Scheme.{0}) (P : ∀ V : Scheme.{0}, (V ⟶ U) → Prop) : Prop :=
  ∃ S : Sieve U, S ∈ Scheme.etaleTopology U ∧
    ∀ (V : Scheme.{0}) (g : V ⟶ U), S.arrows g → P V g

variable {U : Scheme.{0}} {P Q : ∀ V : Scheme.{0}, (V ⟶ U) → Prop}

theorem Loc.of_forall (h : ∀ V g, P V g) : Loc U P :=
  ⟨⊤, Scheme.etaleTopology.top_mem U, fun V g _ => h V g⟩

theorem Loc.imp (h : Loc U P) (hPQ : ∀ V g, P V g → Q V g) : Loc U Q := by
  obtain ⟨S, hS, hP⟩ := h
  exact ⟨S, hS, fun V g hg => hPQ V g (hP V g hg)⟩

theorem Loc.bind (h : Loc U P) (hPQ : ∀ V g, P V g → Loc V (fun W k => Q W (k ≫ g))) :
    Loc U Q := by
  obtain ⟨S, hS, hP⟩ := h
  let T : Sieve U :=
    { arrows := fun V g => ∀ (W : Scheme.{0}) (k : W ⟶ V), Q W (k ≫ g)
      downward_closed := fun {V W} g hg k X a => by
        simpa only [Category.assoc] using hg X (a ≫ k) }
  refine ⟨T, Scheme.etaleTopology.transitive hS T ?_, fun V g hg => ?_⟩
  · intro V g hg
    obtain ⟨R, hR, hQ⟩ := hPQ V g (hP V g hg)
    refine Scheme.etaleTopology.superset_covering ?_ hR
    intro W k hk X a
    simpa only [Category.assoc] using hQ X (a ≫ k) (R.downward_closed hk a)
  · simpa only [Category.id_comp] using hg V (𝟙 V)

instance etaleModules_wEqualsLocallyBijective (R : Type) [CommRing R] :
    Scheme.etaleTopology.{0}.WEqualsLocallyBijective (ModuleCat.{1} (ULift.{1} R)) := by
  haveI : EssentiallySmall.{1} Scheme.{0} := inferInstance
  exact GrothendieckTopology.WEqualsLocallyBijective.ofEssentiallySmall _

variable {R : Type} [CommRing R]

section
variable {F : Shv R} {V U : Scheme.{0}} (g : V ⟶ U)

@[simp] theorem Sec.res_zero : Sec.res g (0 : Sec F U) = 0 :=
  map_zero (F.obj.map g.op).hom

theorem Sec.res_add (x y : Sec F U) : Sec.res g (x + y) = Sec.res g x + Sec.res g y :=
  map_add (F.obj.map g.op).hom x y

theorem Sec.res_sub (x y : Sec F U) : Sec.res g (x - y) = Sec.res g x - Sec.res g y :=
  map_sub (F.obj.map g.op).hom x y

theorem Sec.res_nsmul (n : ℕ) (x : Sec F U) : Sec.res g (n • x) = n • Sec.res g x :=
  map_nsmul (F.obj.map g.op).hom n x

theorem Sec.res_zsmul (n : ℤ) (x : Sec F U) : Sec.res g (n • x) = n • Sec.res g x :=
  map_zsmul (F.obj.map g.op).hom n x

end

@[simp] theorem Sec.res_id {U : Scheme.{0}} {F : Shv R} (x : Sec F U) :
    Sec.res (𝟙 U) x = x :=
  congrArg (fun f => f.hom x) (F.obj.map_id (op U))

theorem Sec.res_comp {W V U : Scheme.{0}} {F : Shv R}
    (k : W ⟶ V) (g : V ⟶ U) (a : Sec F U) :
    Sec.res (k ≫ g) a = Sec.res k (Sec.res g a) := by
  simp only [Sec.res, op_comp, Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply]

theorem Sec.map_res {F G : Shv R} (φ : F ⟶ G) {V U : Scheme.{0}}
    (g : V ⟶ U) (a : Sec F U) :
    Sec.map φ (Sec.res g a) = Sec.res g (Sec.map φ a) :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (φ.hom.naturality g.op)) a

theorem toSheafify_locally_lifts
    (P : Scheme.{0}ᵒᵖ ⥤ ModuleCat.{1} (ULift.{1} R))
    (U : Scheme.{0}) (a : Sec ((presheafToSheaf Scheme.etaleTopology _).obj P) U) :
    Loc U fun V g => ∃ x, ((toSheafify Scheme.etaleTopology P).app (op V)).hom x = Sec.res g a :=
  ⟨_, Presheaf.imageSieve_mem Scheme.etaleTopology (toSheafify Scheme.etaleTopology P) a,
    fun _ _ hg => hg⟩

theorem toSheafify_locally_zero
    (P : Scheme.{0}ᵒᵖ ⥤ ModuleCat.{1} (ULift.{1} R))
    (U : Scheme.{0}) (a : P.obj (op U)) (ha : ((toSheafify Scheme.etaleTopology P).app (op U)).hom a = 0) :
    Loc U fun _ g => (P.map g.op).hom a = 0 := by
  have h : ((toSheafify Scheme.etaleTopology P).app (op U)).hom a =
      ((toSheafify Scheme.etaleTopology P).app (op U)).hom 0 := by rw [ha, map_zero]
  refine ⟨_, Presheaf.equalizerSieve_mem Scheme.etaleTopology
    (toSheafify Scheme.etaleTopology P) a 0 h, fun V g hg => ?_⟩
  change (P.map g.op).hom a = (P.map g.op).hom 0 at hg
  simpa only [map_zero] using hg

private theorem epi_iff_locally_lifts {F G : Shv R} (φ : F ⟶ G) :
    Epi φ ↔ ∀ U (b : Sec G U), Loc U fun V g => ∃ a : Sec F V, Sec.map φ a = Sec.res g b := by
  rw [← Sheaf.isLocallySurjective_iff_epi']
  constructor
  · intro h U b
    exact ⟨_, Presheaf.imageSieve_mem Scheme.etaleTopology φ.hom b, fun V g hg => hg⟩
  · intro h
    constructor
    intro U b
    obtain ⟨S, hS, hP⟩ := h U b
    exact Scheme.etaleTopology.superset_covering (fun V g hg => hP V g hg) hS

private theorem exists_section_of_kernel {G K : Shv R} (ψ : G ⟶ K) {U : Scheme.{0}}
    (b : Sec G U) (hb : Sec.map ψ b = 0) : ∃ k : Sec (kernel ψ) U, Sec.map (kernel.ι ψ) k = b := by
  let E : Shv R ⥤ ModuleCat.{1} (ULift.{1} R) :=
    sheafToPresheaf Scheme.etaleTopology _ ⋙ (evaluation _ _).obj (op U)
  let S := ShortComplex.mk (kernel.ι ψ) ψ (kernel.condition ψ)
  have hS : S.Exact := ShortComplex.exact_of_f_is_kernel S (kernelIsKernel ψ)
  have hm : Mono S.f := inferInstanceAs (Mono (kernel.ι ψ))
  have hp : PreservesLimit (parallelPair S.g 0) E :=
    inferInstanceAs (PreservesLimit (parallelPair ψ 0) E)
  exact (ShortComplex.moduleCat_exact_iff _).mp (hS.map_of_mono_of_preservesKernel E hm hp) b hb

theorem exact_iff_locally_lifts (S : ShortComplex (Shv R)) :
    S.Exact ↔ ∀ U (b : Sec S.X₂ U), Sec.map S.g b = 0 →
      Loc U fun V g => ∃ a : Sec S.X₁ V, Sec.map S.f a = Sec.res g b := by
  let j := kernel.ι S.g
  let f := kernel.lift S.g S.f S.zero
  have hf : f ≫ j = S.f := kernel.lift_ι _ _ _
  have hinj (V : Scheme.{0}) : Function.Injective (Sec.map j (U := V)) := by
    haveI : Mono j.hom := inferInstanceAs (Mono ((sheafToPresheaf _ _).map (kernel.ι S.g)))
    exact (ModuleCat.mono_iff_injective _).mp inferInstance
  rw [ShortComplex.exact_iff_epi_kernel_lift, epi_iff_locally_lifts]
  constructor
  · intro h U b hb
    obtain ⟨k, rfl⟩ := exists_section_of_kernel S.g b hb
    refine (h U k).imp fun V g ⟨a, ha⟩ => ⟨a, ?_⟩
    change Sec.map f a = Sec.res g k at ha
    rw [← hf]
    change Sec.map j (Sec.map f a) = Sec.res g (Sec.map j k)
    rw [ha, Sec.map_res]
  · intro h U k
    have hk : Sec.map S.g (Sec.map j k) = 0 := by
      change Sec.map (j ≫ S.g) k = 0
      rw [kernel.condition]
      rfl
    refine (h U _ hk).imp fun V g ⟨a, ha⟩ => ⟨a, hinj V ?_⟩
    change Sec.map (f ≫ j) a = Sec.map j (Sec.res g k)
    rw [hf, Sec.map_res]
    exact ha

end GlobalTheory.EtC

#print axioms GlobalTheory.EtC.exact_iff_locally_lifts

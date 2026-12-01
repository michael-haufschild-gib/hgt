import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.LocalUnipotentCompactSubgroups
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.CompactSmoothInvariants
import Mathlib.RepresentationTheory.Coinvariants

/-! Coinvariants of smooth representations of a block unipotent radical
preserve injections. Each relation uses finitely many group elements and
can be checked inside one compact open subgroup. -/

noncomputable section

namespace Representation

variable {G V W : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ G V) (σ : Representation ℂ G W)

omit [IsTopologicalGroup G] in
theorem exists_compact_coinvariant_relation
    (hG : ∀ S : Finset G, ∃ K : Subgroup G, IsCompact (K : Set G) ∧ ∀ g ∈ S, g ∈ K)
    {x : W} (hx : x ∈ Coinvariants.ker σ) :
    ∃ K : Subgroup G, IsCompact (K : Set G) ∧ x ∈ Coinvariants.ker (σ.comp K.subtype) := by
  classical
  obtain ⟨T, hT, hxT⟩ := Submodule.mem_span_finite_of_mem_span hx
  have h (w : W) (hw : w ∈ T) : ∃ g : G, ∃ v : W, w = σ g v - v := by
    obtain ⟨⟨g, v⟩, he⟩ := hT hw
    exact ⟨g, v, he.symm⟩
  choose! g v hg using h
  obtain ⟨K, hK, hmem⟩ := hG (T.image g)
  refine ⟨K, hK, (Submodule.span_le.mpr ?_) hxT⟩
  intro w hw
  rw [hg w hw]
  exact Coinvariants.sub_mem_ker (ρ := σ.comp K.subtype)
    (⟨g w, hmem _ (Finset.mem_image_of_mem _ hw)⟩ : K) (v w)

theorem coinvariants_map_injective_of_compact_subgroups
    (hG : ∀ S : Finset G, ∃ K : Subgroup G, IsCompact (K : Set G) ∧ ∀ g ∈ S, g ∈ K)
    (hρ : ∀ v : V, IsOpen {g : G | ρ g v = v})
    (hσ : ∀ w : W, IsOpen {g : G | σ g w = w})
    (f : IntertwiningMap ρ σ) (hf : Function.Injective f) :
    Function.Injective (Coinvariants.map ρ σ f) := by
  apply (LinearMap.ker_eq_bot).mp
  apply eq_bot_iff.mpr
  intro y hy
  obtain ⟨x, rfl⟩ := Coinvariants.mk_surjective ρ y
  rw [LinearMap.mem_ker, Coinvariants.map_mk, Coinvariants.mk_eq_zero] at hy
  obtain ⟨K, hK, hx⟩ := exists_compact_coinvariant_relation σ hG hy
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let r : Representation ℂ K V := ρ.comp K.subtype
  let s : Representation ℂ K W := σ.comp K.subtype
  have hr := invariants_isCompl_coinvariantKer_of_compact r
    (fun v => (hρ v).preimage continuous_subtype_val)
  have hs := invariants_isCompl_coinvariantKer_of_compact s
    (fun v => (hσ v).preimage continuous_subtype_val)
  have htop : x ∈ r.invariants ⊔ Coinvariants.ker r := hr.sup_eq_top.symm ▸ Submodule.mem_top
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp htop
  have hmap : Coinvariants.ker r ≤ (Coinvariants.ker s).comap f.toLinearMap := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨k, z⟩, rfl⟩
    change f (ρ k.val z - z) ∈ Coinvariants.ker s
    rw [map_sub, IntertwiningMap.isIntertwining ρ σ f]
    exact Coinvariants.sub_mem_ker (ρ := s) k (f z)
  have hfa : f a ∈ s.invariants := fun k => by
    have he := LinearMap.congr_fun (f.isIntertwining' k.val) a
    change f (ρ k.val a) = σ k.val (f a) at he
    rw [show ρ k.val a = a from ha k] at he
    exact he.symm
  have hfa' : f a ∈ Coinvariants.ker s := by
    rw [map_add] at hx
    have hb' : f b ∈ Coinvariants.ker s := hmap hb
    simpa only [add_sub_cancel_right] using Submodule.sub_mem (Coinvariants.ker s) hx hb'
  have h0 : f a = 0 := by
    have hf0 : f a ∈ s.invariants ⊓ Coinvariants.ker s := ⟨hfa, hfa'⟩
    rw [hs.inf_eq_bot, Submodule.mem_bot] at hf0
    exact hf0
  have ha0 := hf (h0.trans (map_zero f.toLinearMap).symm)
  rw [ha0, zero_add, Submodule.mem_bot, Coinvariants.mk_eq_zero]
  refine (Submodule.span_le.mpr ?_) hb
  rintro _ ⟨⟨k, z⟩, rfl⟩
  exact Coinvariants.sub_mem_ker k.val z

end Representation

open Matrix Representation

namespace GlobalTheory.GLp

theorem coinvariants_map_injective_localBlockUnipotent
    {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    {n : ℕ} (b : Fin n → ℕ) {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ (blockUnipotentRadical K b) V)
    (σ : Representation ℂ (blockUnipotentRadical K b) W)
    (hρ : ∀ v : V, IsOpen {g : blockUnipotentRadical K b | ρ g v = v})
    (hσ : ∀ w : W, IsOpen {g : blockUnipotentRadical K b | σ g w = w})
    (f : IntertwiningMap ρ σ) (hf : Function.Injective f) :
    Function.Injective (Coinvariants.map ρ σ f) :=
  coinvariants_map_injective_of_compact_subgroups ρ σ (fun S => by
    obtain ⟨H, hC, -, hS⟩ := exists_compactOpen_subgroup_of_finset_unipotent b S
    exact ⟨H, hC, hS⟩) hρ hσ f hf

end GlobalTheory.GLp

#print axioms GlobalTheory.GLp.coinvariants_map_injective_localBlockUnipotent

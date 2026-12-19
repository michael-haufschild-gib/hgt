import GaloisForLFunctions.HTGeometry.Distinctions.RandomErasureClassification

/-!
# The forced one-place parameters

Each product distribution is determined by the probabilities
of individual affirmative answers. Every parameter vector has
a unique signed realization, obtained by prescribing all-absent
probabilities and recovering the full population.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Contrast

open Records Laws

namespace Margins

open Observations

namespace Erasures

variable {I R : Type*} {C H : Set (Set I)} {A B S T D : Set I} {i : I}

variable [Fintype I] [CommRing R] {w v μ ν : Set I → R}
  {p q : (Set I → R) → Set I → R} {F : Set I → (Set I → R) → Set I → R}

def sites (A : Set I) := Finset.univ.filter (fun i => i ∈ A)

theorem site : i ∈ sites A ↔ i ∈ A := by simp [sites]

theorem no_sites : sites (∅ : Set I) = ∅ := by ext; simp [site]

theorem all_sites : sites (Set.univ : Set I) = Finset.univ := by ext; simp [site]

theorem with_site (A : Set I) (i : I) : sites (insert i A) = insert i (sites A) := by
  ext; simp [site]

def rate (μ : Set I → R) (i : I) := 1 - moment μ {i}

def coins (q : I → R) : Set I → R :=
  reconstruct all_independent (fun D => ∏ i ∈ (sites D), (1 - q i))

theorem coin_moment (q : I → R) (D : Set I) :
    moment (coins q) D = ∏ i ∈ (sites D), (1 - q i) :=
  (reconstructs all_independent _).2 D (all_shattered D)

theorem coin_unit (q : I → R) : moment (coins q) ∅ = 1 := by
  rw [coin_moment,no_sites,Finset.prod_empty]

theorem coin_rate (q : I → R) : rate (coins q) = q := by
  funext i
  have h : sites ({i} : Set I) = {i} := by ext; simp [site]
  rw [rate,coin_moment,h,Finset.prod_singleton,sub_sub_cancel]

theorem coins_factor (q : I → R) : Factors (coins q) := by
  apply factors_iff.mpr
  intro A
  refine moment_ext (all_supported _) (all_supported _) fun D _ => ?_
  have l : (sites (A ∩ D)) ⊆ (sites D) := fun _ m =>
    site.mpr (site.mp m).2
  have e : sites (D \ A) = (sites D) \ (sites (A ∩ D)) := by
    ext i
    simp only [site,Finset.mem_sdiff,Set.mem_sdiff,Set.mem_inter_iff]
    tauto
  change mass _ _ ∅ = _
  rw [mass_mix,show mass (coins q) (D \ A) ∅ = moment (coins q) (D \ A) from rfl,
    show mass (coins q) (A ∩ D) ∅ = moment (coins q) (A ∩ D) from rfl,
    coin_moment,coin_moment,coin_moment,e,Finset.prod_sdiff l]

theorem Factors.expand (p : Factors μ) (e : moment μ ∅ = 1) (A T : Set I) :
    mass μ A T = ∏ i ∈ (sites A), mass μ {i} T := by
  have s := Set.toFinite A
  induction A,s using Set.Finite.induction_on with
  | empty => rw [mass_empty,e,no_sites,Finset.prod_empty]
  | @insert i A n _ ih =>
    have l : insert i A \ A = {i} := by ext j; by_cases k : j = i <;> simp [k,n]
    have r : A ∩ insert i A = A := Set.inter_eq_self_of_subset_left (Set.subset_insert _ _)
    rw [p A (insert i A) T,l,r,ih,with_site,Finset.prod_insert
      (fun v => n (site.mp v))]

theorem Factors.unique (p : Factors μ) (e : moment μ ∅ = 1) : μ = coins (rate μ) := by
  refine moment_ext (all_supported _) (all_supported _) fun A _ => ?_
  rw [coin_moment]
  refine (p.expand e A ∅).trans (Finset.prod_congr rfl fun i _ => ?_)
  rw [rate,sub_sub_cancel]
  rfl

#print axioms coin_moment
#print axioms coin_unit
#print axioms coin_rate
#print axioms coins_factor
#print axioms Factors.expand
#print axioms Factors.unique

end Erasures

end Margins

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions

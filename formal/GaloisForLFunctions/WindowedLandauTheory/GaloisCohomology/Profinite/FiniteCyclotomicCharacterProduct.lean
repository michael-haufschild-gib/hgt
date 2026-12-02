import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.FiniteCyclotomicPrincipalUnits
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.FiniteRationalCyclotomicCharacter
import Mathlib.Algebra.GCDMonoid.FinsetLemmas

/-! Combining finitely many prime-power principal cyclotomic characters produces
a cyclic quotient. Its fixed field lies in the corresponding cyclotomic compositum. -/

noncomputable section

open IntermediateField

namespace GroundTheory.ProfCoh.CyclotomicLayer

local notation "ℚ̄" => AlgebraicClosure ℚ
local notation "Γ" => Gal(ℚ̄/ℚ)

variable (p : ℕ) [hp : Fact p.Prime] (n : ℕ)

def principalMod : Γ →* principalUnits p n := by
  letI : NeZero (p ^ (n + principalDepth p)) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  exact (principalPower p n).comp (cyclotomicMod _)

theorem fixingSubgroup_le_principalMod_ker :
    (rootsOfUnityField (p ^ (n + principalDepth p))).fixingSubgroup ≤ (principalMod p n).ker := by
  letI : NeZero (p ^ (n + principalDepth p)) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  rw [← cyclotomicMod_ker]
  intro σ hσ
  change principalPower p n (cyclotomicMod _ σ) = 1
  rw [MonoidHom.mem_ker.mp hσ, map_one]

theorem isOpen_ker_principalMod : IsOpen ((principalMod p n).ker : Set Γ) := by
  letI : NeZero (p ^ (n + principalDepth p)) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  exact Subgroup.isOpen_mono (fixingSubgroup_le_principalMod_ker p n)
    (rootsOfUnityField (p ^ (n + principalDepth p))).fixingSubgroup_isOpen

variable (s : Finset Nat.Primes) (depth : s → ℕ)

private instance (q : s) : Fact (q.val : ℕ).Prime := ⟨q.1.2⟩

def principalProduct : Γ →* (∀ q : s, principalUnits (q.val : ℕ) (depth q)) where
  toFun σ q := principalMod (q.val : ℕ) (depth q) σ
  map_one' := funext fun _ => map_one _
  map_mul' _ _ := funext fun _ => map_mul _ _ _

theorem isOpen_ker_principalProduct : IsOpen ((principalProduct s depth).ker : Set Γ) := by
  have hker : ((principalProduct s depth).ker : Set Γ) =
      ⋂ q : s, ((principalMod (q.val : ℕ) (depth q)).ker : Set Γ) := by
    ext σ
    rw [Set.mem_iInter]
    exact ⟨fun h q => congrFun (MonoidHom.mem_ker.mp h) q, fun h => funext h⟩
  rw [hker]
  exact isOpen_iInter_of_finite fun q => isOpen_ker_principalMod (q.val : ℕ) (depth q)

instance : IsCyclic (∀ q : s, principalUnits (q.val : ℕ) (depth q)) := by
  apply isCyclic_iff_exists_orderOf_eq_natCard.mpr
  choose g hg using fun q : s =>
    isCyclic_iff_exists_orderOf_eq_natCard.mp (inferInstance : IsCyclic
      (principalUnits (q.val : ℕ) (depth q)))
  refine ⟨g, ?_⟩
  rw [Pi.orderOf, Finset.lcm_eq_prod, Nat.card_pi]
  · exact Finset.prod_congr rfl fun q _ => hg q
  · intro a _ b _ hab
    rw [Function.onFun, hg a, hg b, card_principalUnits, card_principalUnits]
    exact ((Nat.coprime_primes a.1.2 b.1.2).mpr (fun h => hab (Subtype.ext (Subtype.ext h)))).pow _ _

theorem principalProduct_ker_le (q : s) :
    (principalProduct s depth).ker ≤ (principalMod (q.val : ℕ) (depth q)).ker :=
  fun _ h => congrFun (MonoidHom.mem_ker.mp h) q

theorem cyclotomicCompositum_fixingSubgroup_le_ker :
    (⨆ q : s, rootsOfUnityField ((q.val : ℕ) ^ (depth q + principalDepth (q.val : ℕ)))).fixingSubgroup ≤
      (principalProduct s depth).ker := by
  intro σ hσ
  apply MonoidHom.mem_ker.mpr
  funext q
  exact fixingSubgroup_le_principalMod_ker (q.val : ℕ) (depth q)
    (IntermediateField.fixingSubgroup_le (le_iSup (fun q : s =>
      rootsOfUnityField ((q.val : ℕ) ^ (depth q + principalDepth (q.val : ℕ)))) q) hσ)

end GroundTheory.ProfCoh.CyclotomicLayer

#print axioms GroundTheory.ProfCoh.CyclotomicLayer.isOpen_ker_principalProduct
#print axioms GroundTheory.ProfCoh.CyclotomicLayer.cyclotomicCompositum_fixingSubgroup_le_ker

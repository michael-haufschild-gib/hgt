import GaloisForLFunctions.HTGeometry.UniformObservations.FundamentalIdentity
import GaloisForLFunctions.HTGeometry.UniformObservations.AcceptanceRigidity

/-!
# The metric and the accepted set from the quadratic operators alone

An input x is pure if all Q(x)y lie on its own line. There the coefficient
of x is its pairing with y. Additivity extends this pairing uniquely.
Conversely the accepted set determines every Q(x)y by the form recovered
from its scalar. No coordinate probes occur in either prescription.
-/

open Finset Complex
open scoped Classical ComplexConjugate
noncomputable section

namespace GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Quadratic

open Activation Intrinsic Mixture

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

def Line (q : V → V → V) (x : V) : Prop := ∀ y, ∃ c : ℂ, q x y = c • x

def Pairing (q : V → V → V) (H : V → V → ℂ) : Prop :=
  (∀ x y z, H (x+y) z = H x z + H y z) ∧ ∀ x, Line q x → ∀ y, q x y = H x y • x

def Measures (q : V → V → V) (B : Set V) : Prop :=
  ∃ H, Pairing q H ∧ B = accepted (fun x => H (q x x) x)

def Recovers (B : Set V) (q : V → V → V) : Prop :=
  ∃ R H, Reads B R ∧ FitsMetric R H ∧ ∀ x y z, H (q x y) z = form R x y z

variable {E : Type*} [Fintype E] {N : Set (Set E)}
    {x : E → ℂ}

theorem line_iff : Line (Q N) x ↔ Fixed N x := by
  refine ⟨fun p i j => ?_,fun f y => ⟨_,at_fixed f y⟩⟩
  by_cases n : x i = 0
  · obtain ⟨c,h⟩ := p (indicator {j})
    rw [← column,h,Pi.smul_apply,smul_eq_mul,n,mul_zero,zero_mul]
  obtain ⟨c,h⟩ := p (indicator {i})
  have u := congrFun h i
  rw [diagonal,Pi.smul_apply,smul_eq_mul] at u
  have e := mul_right_cancel₀ n u
  rw [Reading.symmetric N x j i,← column,h,Pi.smul_apply,smul_eq_mul,← e]

theorem pairs (N : Set (Set E)) : Pairing (Q N) overlap :=
  ⟨overlap_add,fun _ h => at_fixed (line_iff.mp h)⟩

theorem pairing_iff (p : Pairs N) {H : (E → ℂ) → (E → ℂ) → ℂ} :
    Pairing (Q N) H ↔ H = overlap := by
  refine ⟨fun g => ?_,by rintro rfl; exact pairs _⟩
  have r := (Reality.reality_iff N).mpr p
  apply (metric_iff r).mp
  refine ⟨g.1,fun z t w => ?_⟩
  have d := (pure_fixed p).mp t
  rw [← (overlap_fits r).2 _ t w]
  by_cases n : z = 0
  · subst z
    have v := g.1 0 0 w
    rw [add_zero] at v
    have k : H 0 w = 0 := add_left_cancel (v.symm.trans (add_zero _).symm)
    simp only [k,overlap,Pi.zero_apply,zero_mul,sum_const_zero]
  have l : H z w = overlap z w :=
    smul_left_injective ℂ n ((g.2 z (line_iff.mpr d) w).symm.trans (at_fixed d w))
  rw [l]

theorem q_form (p : Pairs N) (x y z : E → ℂ) :
    overlap (Q N x y) z = form (returned N) x y z := by
  rw [form_eq p,Intrinsic.evaluate_swap p x z y,Intrinsic.evaluate,Fintype.sum_prod_type,overlap]
  refine sum_congr rfl fun i _ => ?_
  rw [Q,Finset.sum_mul]
  exact sum_congr rfl fun j _ => by rw [map_mul,mul_assoc,mul_comm (conj (y j))]

theorem measures_iff (p : Pairs N) (B : Set (E → ℂ)) :
    Measures (Q N) B ↔ B = accepted (returned N) := by
  refine ⟨?_,fun t => ⟨_,pairs N,t⟩⟩
  rintro ⟨H,g,t⟩
  rw [(pairing_iff p).mp g] at t
  exact t

theorem recovers_iff (g : Mixes (accepted (returned N))) (q : (E → ℂ) → (E → ℂ) → E → ℂ) :
    Recovers (accepted (returned N)) q ↔ q = Q N := by
  have p := (Reality.reality_iff N).mp g.real
  refine ⟨?_,by rintro rfl; exact ⟨_,_,g.reads,overlap_fits g.real,q_form p⟩⟩
  rintro ⟨R,H,r,u,v⟩
  have e := r.unique g.reads
  subst R
  rw [(metric_iff g.real).mp u] at v
  funext a b i
  rw [← overlap_probe (q a b) i,← overlap_probe (Q N a b) i,v,q_form p]

theorem mutual_recovery (f : Fundamental (Q N)) :
    (∃! H, Pairing (Q N) H) ∧ (∃! B, Measures (Q N) B) ∧
    (∃! q, Recovers (accepted (returned N)) q) := by
  have p := exchange f
  have g := (geometry_iff N).mpr f
  exact ⟨⟨_,pairs N,fun _ => (pairing_iff p).mp⟩,
    ⟨_,(measures_iff p _).mpr rfl,fun _ => (measures_iff p _).mp⟩,
    ⟨_,(recovers_iff g _).mpr rfl,fun _ => (recovers_iff g _).mp⟩⟩

#print axioms line_iff
#print axioms pairing_iff
#print axioms q_form
#print axioms measures_iff
#print axioms recovers_iff
#print axioms mutual_recovery

end GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Quadratic

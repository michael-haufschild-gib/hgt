import GaloisForLFunctions.HTGeometry.ConstraintRelativity.DelayedActions
import GaloisForLFunctions.HTGeometry.ConstraintRelativity.PointObservations

/-!
# Reading delayed actions inside an actual detector

Supply a family of input ideals to a smallest detector. A list of
actions given on those inputs can be performed simultaneously exactly
when one element of the law matches the prescribed multipliers there.
For a split filtration, applying this to powers of the shift recovers
the coefficient spaces on the supplied sites.
-/

namespace HTGeometry.ConstraintRelativity.Detector.Jets
open GaloisForLFunctions.RepresentationLifting Polynomial Module RelativeDuality Continuation
noncomputable section
variable {k ι : Type*} [Field k]
variable {D : Type*} [CommRing D] [Algebra k D] {N i j d : ℕ}

open Configuration

section
variable {B M : Type*} [CommRing B] [Algebra k B] [AddCommGroup M] [Module k M]
    {A : Subalgebra k B} {τ : A →ₐ[k] End k M} {q : B →ₗ[k] M} {δ : B}

variable [FiniteDimensional k M] [FiniteDimensional k A]

theorem simultaneous (hq : Detects τ q δ) (h : Exposed A δ)
    (hm : finrank k M = finrank k A) (e : ι → B) (b : ι → A) :
    (∃ L : End k M, ∀ i, ∀ u ∈ port q (e i), L u = τ (b i) u) ↔
      ∃ a : A, ∀ i, e i * a.val = e i * (b i).val := by
  constructor
  · rintro ⟨L,hL⟩
    obtain ⟨z,hz⟩ := output hq
    have hi := Detector.separates hq hz (h.full hq.absent) hm.le
    obtain ⟨a,ha⟩ := cyclic hi (z.comp L)
    refine ⟨a,fun i => ?_⟩
    apply agree hq h hz
    intro y
    rw [mul_left_comm (e i) a.val,mul_left_comm (e i) (b i).val,
      hq.2.2.2,hq.2.2.2,ha,LinearMap.comp_apply,hL i _ (in_port.mpr ⟨y,rfl⟩)]
  · rintro ⟨a,ha⟩
    refine ⟨τ a,?_⟩
    intro i u hu
    obtain ⟨y,rfl⟩ := in_port.mp hu
    rw [← hq.2.2.2,← hq.2.2.2,← mul_assoc,← mul_assoc,mul_comm a.val,ha,mul_comm (e i)]

theorem port_level (hq : Detects τ q δ) (h : Exposed A δ)
    (hm : finrank k M = finrank k A) (e : ι → B) (x : A) (n : ℕ) (c : ι → k) :
    c ∈ level (τ x) (fun i => port q (e i)) n ↔
      ∃ a : A, ∀ i, e i * a.val = c i • (e i * x.val^n) := by
  have he := simultaneous hq h hm e (fun i => c i • x^n)
  simp only [map_smul,map_pow,LinearMap.smul_apply,Subalgebra.coe_smul,
    Subalgebra.coe_pow,mul_smul_comm] at he
  exact he

end

variable {ℓ : Dual k D} {p : D} {V : Submodule k D}

theorem exposed {A : Subalgebra k (Jet D (N+1))} (hp : ℓ p = 1)
    (ht : ∀ u, mon (N+1) N u ∈ A ↔ ℓ u = 0) (hℓ : Pairs ℓ) :
    Exposed A (mon (N+1) N p) := by
  intro I hi hn
  obtain ⟨a,ha,hu⟩ := hits hℓ hi hn
  have hl := layer_last hp (A := A) (fun u => (ht u).mpr) a
  have hle : layer A (mon (N+1) N a) ≤ A.toSubmodule ⊔ I :=
    sup_le_sup_left ((Submodule.span_singleton_le_iff_mem _ _).mpr hu) _
  have hδ : mon (N+1) N p ∉ A := by rw [ht,hp];exact one_ne_zero
  rw [(layer_point hδ hl).mpr (mt (ht a).mp ha)] at hle
  exact hle (Submodule.mem_sup_right (Submodule.mem_span_singleton.mpr ⟨1,one_smul k _⟩))

theorem row_scale (hi : i < N) (w : D) (a : Jet D N) :
    row k N i (mon N 0 w * a) = w * row k N i a := by
  conv_lhs => rw [← decompose k a,Finset.mul_sum,map_sum]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr hi),mon_mul,zero_add,
    row_mon k hi,if_pos rfl]
  intro j _ hj
  rw [mon_mul,zero_add,row_mon k hi,if_neg (Ne.symm hj)]

variable (hd : 0 < d) (hV : (1 : D) ∈ V) (hW : V^d ≤ LinearMap.ker ℓ)
  {M : Type*} [AddCommGroup M] [Module k M] [FiniteDimensional k M]
  {τ : law hd hV hW →ₐ[k] End k M} {q : Jet D (2*d+2) →ₗ[k] M}

theorem recover_sites [FiniteDimensional k D] (hp : ℓ p = 1) (hℓ : Pairs ℓ)
    (hq : Detects τ q (topMark d p)) (hm : finrank k M = finrank k (law hd hV hW))
    (e : ι → D) (hj : j < 2*d+2) (c : ι → k) :
    c ∈ level (τ (shift hd hV hW)) (fun i => port q (mon (2*d+2) 0 (e i))) j ↔
    ∃ w ∈ flag V ℓ d j, ∀ i, e i * w = c i • e i := by
  haveI := finite_jet (D := D) k (2*d+2)
  have hh : Exposed (law hd hV hW) (topMark d p) :=
    exposed hp (high hd hV hW (by omega) (by omega)) hℓ
  rw [port_level hq hh hm _ (shift hd hV hW)]
  change (∃ a : law hd hV hW, ∀ i, mon _ 0 (e i) * a.val =
    c i • (mon _ 0 (e i) * truncatedRoot D (2*d+2)^j)) ↔ _
  rw [variable_power]
  constructor
  · rintro ⟨a,ha⟩
    refine ⟨_,member hd hV hW a _ hj,fun i => ?_⟩
    have ht := congrArg (row k _ j) (ha i)
    rw [row_scale hj,map_smul,mon_mul,zero_add,mul_one,row_mon k hj,if_pos rfl] at ht
    exact ht
  · rintro ⟨w,hw,he⟩
    refine ⟨⟨_,mon_mem (F := flag V ℓ d) hw _⟩,fun i => ?_⟩
    change mon _ 0 (e i) * mon _ j w = _
    rw [mon_mul,he,mon_smul,mon_mul,mul_one]

end
end HTGeometry.ConstraintRelativity.Detector.Jets

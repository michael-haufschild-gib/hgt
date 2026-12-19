import GaloisForLFunctions.HTGeometry.ConstraintRelativity.PointCalibration
import GaloisForLFunctions.HTGeometry.ConstraintRelativity.DetectorLevels

/-!
# Recovering the observation space and the repeated labels

In the experiment with two copies of a finite set of inputs, retain
only the shift of a minimum detector and the subspaces fed by the
first copy. Its second level is exactly the given observation space
pulled back to those inputs. In particular repetitions are visible,
even when all the unlabelled operator data coincide.
-/

namespace HTGeometry.ConstraintRelativity.Detector.Jets
open GaloisForLFunctions.RepresentationLifting Polynomial Module RelativeDuality Continuation
noncomputable section
variable {k ι : Type*} [Field k]
variable {D : Type*} [CommRing D] [Algebra k D] {N i j d : ℕ}

namespace Points
open Configuration
variable {X Y κ M M' : Type*} {U : Submodule k (X → k)} {V : Submodule k (Y → k)}
  {p : ι → X} {p' : κ → Y}
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  [AddCommGroup M] [Module k M] [FiniteDimensional k M]
  [AddCommGroup M'] [Module k M'] [FiniteDimensional k M']

omit [Fintype ι] in
theorem spike_value (i : ι) (a : Twin k ι) (c : k) :
    spike k i * a = c • spike k i ↔ a.1 i = c := by
  constructor
  · intro h
    have he := congrFun (congrArg Prod.fst h) i
    change (Pi.single i 1 : ι → k) i * a.1 i = c * (Pi.single i 1 : ι → k) i at he
    rwa [Pi.single_eq_same,one_mul,mul_one] at he
  · rintro rfl
    apply Prod.ext
    · funext j
      change (Pi.single i 1 : ι → k) j * a.1 j = a.1 i * (Pi.single i 1 : ι → k) j
      by_cases h : j = i
      · subst j;rw [mul_comm]
      · rw [Pi.single_eq_of_ne h,mul_zero,zero_mul]
    · change 0 * a.2 = a.1 i • 0
      rw [zero_mul,smul_zero]

abbrev input (k ι : Type*) (d : ℕ) [Field k] := Jet (Twin k ι) (2*d+2)
def supplied (q : input k ι d →ₗ[k] M) (i : ι) :=
  port q (mon (2*d+2) 0 (spike k i))
def step (hd : 0 < d) (hU : 1 ∈ U) (p : ι → X) : system hd hU p :=
  shift hd (unit_image (duplicate k p) hU) (image_under d (zero_difference k p))

variable {hd : 0 < d} {hU : 1 ∈ U} {hV : 1 ∈ V}
  {τ : system hd hU p →ₐ[k] End k M} {q : input k ι d →ₗ[k] M}
  {τ' : system hd hV p' →ₐ[k] End k M'} {q' : input k κ d →ₗ[k] M'}
  {a : ι} {b : κ}

theorem read_space (h2 : 2 ≤ d) (hq : Detects τ q (topMark d (spike k a)))
    (hm : finrank k M = finrank k (system hd hU p)) (c : ι → k) :
    c ∈ level (τ (step hd hU p)) (supplied q) 2 ↔ ∃ f ∈ U, f ∘ p = c := by
  have he := recover_sites hd (unit_image (duplicate k p) hU)
    (image_under d (zero_difference k p)) (reading k a) (pairing k ι) hq hm (spike k)
    (j := 2) (by omega) c
  rw [flag_low _ _ (by omega),show 2 / 2 = 1 by decide,pow_one] at he
  refine he.trans ?_
  constructor
  · rintro ⟨w,⟨f,hf,rfl⟩,hw⟩
    exact ⟨f,hf,funext fun i => (spike_value i _ _).mp (hw i)⟩
  · rintro ⟨f,hf,rfl⟩
    exact ⟨_,⟨f,hf,rfl⟩,fun i => (spike_value i _ _).mpr rfl⟩

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
theorem match_points (h : Points.Separates U) (h' : Points.Separates V)
    (hp : Function.Surjective p) (hp' : Function.Surjective p') (σ : κ ≃ ι)
    (hf : ∀ f ∈ U, ∃ g ∈ V, ∀ i, f (p (σ i)) = g (p' i))
    (hg : ∀ g ∈ V, ∃ f ∈ U, ∀ i, f (p (σ i)) = g (p' i)) :
    ∃ e : Y ≃ X, (∀ f, f ∈ U ↔ f ∘ e ∈ V) ∧ ∀ i, p (σ i) = e (p' i) := by
  choose l hl using hp'
  let m := fun y => p (σ (l y))
  have hm (i : κ) : p (σ i) = m (p' i) := by
    by_contra hn
    obtain ⟨f,hf',hne⟩ := h _ _ hn
    obtain ⟨g,_,he⟩ := hf f hf'
    apply hne
    unfold m
    rw [he,he,hl]
  have hi : Function.Injective m := by
    intro y z hy
    by_contra hn
    obtain ⟨g,hg',hne⟩ := h' _ _ hn
    obtain ⟨f,_,he⟩ := hg g hg'
    have he' (v : Y) : f (m v) = g v := (he (l v)).trans (congrArg g (hl v))
    exact hne ((he' y).symm.trans ((congrArg f hy).trans (he' z)))
  have hs : Function.Surjective m := by
    intro x
    obtain ⟨i,rfl⟩ := hp x
    exact ⟨_,(hm (σ.symm i)).symm.trans (congrArg p (σ.apply_symm_apply i))⟩
  let e := Equiv.ofBijective m ⟨hi,hs⟩
  refine ⟨e,fun f => ?_,hm⟩
  have he (g : Y → k) (a : X → k) (he : ∀ i, a (p (σ i)) = g (p' i)) : a ∘ e = g :=
    funext fun y => (he (l y)).trans (congrArg g (hl y))
  constructor
  · intro ha
    obtain ⟨g,hg',he'⟩ := hf f ha
    rwa [he _ _ he']
  · intro ha
    obtain ⟨a,hf',he'⟩ := hg _ ha
    have hfa : a = f := funext fun x => by
      obtain ⟨y,rfl⟩ := e.surjective x
      exact congrFun (he _ _ he') y
    exact hfa ▸ hf'

theorem marked_sites (h2 : 2 ≤ d) (h : Points.Separates U) (h' : Points.Separates V)
    (hp : Function.Surjective p) (hp' : Function.Surjective p')
    (hq : Detects τ q (topMark d (spike k a))) (hq' : Detects τ' q' (topMark d (spike k b)))
    (hm : finrank k M = finrank k (system hd hU p))
    (hm' : finrank k M' = finrank k (system hd hV p'))
    {σ : κ ≃ ι} {E : M ≃ₗ[k] M'} (he : Identifies E (τ (step hd hU p))
      (supplied q ∘ σ) (τ' (step hd hV p')) (supplied q')) :
    Marked U V p p' := by
  refine (marked_iff h p p').mpr ?_
  have hs : Identifies E.symm (τ' (step hd hV p')) (supplied q' ∘ σ.symm)
      (τ (step hd hU p)) (supplied q) := by
    refine ⟨he.reverse.1,?_⟩
    intro i u
    have h0 := he.reverse.2 (σ.symm i) u
    rwa [Function.comp_apply,σ.apply_symm_apply] at h0
  have hf (f) (hf : f ∈ U) : ∃ g ∈ V, ∀ i, f (p (σ i)) = g (p' i) := by
    have hf' := (read_space h2 hq hm _).mpr ⟨f,hf,rfl⟩
    obtain ⟨g,hg,hge⟩ := (read_space h2 hq' hm' _).mp
      (level_transport (P := supplied q) (σ := σ) he hf')
    exact ⟨g,hg,fun i => (congrFun hge i).symm⟩
  have hg (g) (hg : g ∈ V) : ∃ f ∈ U, ∀ i, f (p (σ i)) = g (p' i) := by
    have hg' := (read_space h2 hq' hm' _).mpr ⟨g,hg,rfl⟩
    obtain ⟨f,hf,hfe⟩ := (read_space h2 hq hm _).mp
      (level_transport (P := supplied q') (σ := σ.symm) hs hg')
    refine ⟨f,hf,fun i => ?_⟩
    exact (congrFun hfe (σ i)).trans (congrArg (g ∘ p') (σ.symm_apply_apply _))
  obtain ⟨e,hu,hσ⟩ := match_points h h' hp hp' σ hf hg
  exact ⟨e,hu,σ,hσ⟩

abbrev Binary (k : Type*) [Field k] (hd : 0 < d) (a : Bool × Bool → Bool) :=
  system hd (Submodule.mem_top : (1 : Bool → k) ∈ ⊤) a

/-- The supplied subspaces distinguish three plus one from two plus two. -/
theorem distinguishes (h2 : 2 ≤ d)
    {τ : Binary k hd uneven →ₐ[k] End k M} {q : input k (Bool × Bool) d →ₗ[k] M}
    {τ' : Binary k hd balanced →ₐ[k] End k M'} {q' : input k (Bool × Bool) d →ₗ[k] M'}
    (hq : Detects τ q (topMark d (spike k (false,false))))
    (hq' : Detects τ' q' (topMark d (spike k (false,false))))
    (hm : finrank k M = finrank k (Binary k hd uneven))
    (hm' : finrank k M' = finrank k (Binary k hd balanced)) :
    ¬ ∃ (σ : (Bool × Bool) ≃ (Bool × Bool)) (E : M ≃ₗ[k] M'),
      Identifies E (τ (step hd Submodule.mem_top uneven)) (supplied q ∘ σ)
        (τ' (step hd Submodule.mem_top balanced)) (supplied q') := by
  rintro ⟨σ,E,he⟩
  exact not_marked k (marked_sites h2 (separates_all k _) (separates_all k _)
    uneven_onto balanced_onto hq hq' hm hm' (σ := σ) he)

end Points

end
end HTGeometry.ConstraintRelativity.Detector.Jets

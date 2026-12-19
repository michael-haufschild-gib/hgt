import GaloisForLFunctions.HTGeometry.Distinctions.Physics.HereditaryLocality

/-!
# Recovering a hereditary family with product preparations

Give every state on a chosen subcube the same probability and zero
probability elsewhere. A single floor comparison tests the chosen face
at its sharp replica order. Varying the face recovers exactly the visible
interaction family, without resolving any individual phase character.
-/

noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Physics

open Finset Filter Topology

variable {V : Type*} [DecidableEq V]

/-- Rows with all sites outside s in the no state. -/
abbrev Rows (s : Finset V) := ↥s.powerset

def row (s : Finset V) (x : Rows s) := x.val

omit [DecidableEq V] in
theorem row_subset (s : Finset V) (x : Rows s) : row s x ⊆ s :=
  mem_powerset.mp x.property

def share (s : Finset V) : ℝ := (2 ^ s.card : ℝ)⁻¹

def population (s : Finset V) (x : Finset V) : ℝ := if x ⊆ s then share s else 0

variable [Fintype V]

theorem population_sum (s : Finset V) : ∑ x, population s x = 1 := by
  rw [← sum_subset (subset_univ s.powerset) (f := population s) (by
    intro x _ a
    exact if_neg (fun h => a (mem_powerset.mpr h)))]
  calc
    _ = ∑ _x ∈ s.powerset, share s :=
      sum_congr rfl fun _ h => if_pos (mem_powerset.mp h)
    _ = 1 := by simp [share,nsmul_eq_mul]

theorem subcube_amplitude (s : Finset V) (E : Finset V → ℝ) (t : ℝ) :
    finiteSpectralSurvivalAmplitude (population s) E t =
      finiteSpectralSurvivalAmplitude (fun _ : Rows s => share s) (E ∘ row s) t := by
  unfold finiteSpectralSurvivalAmplitude
  let f := fun x : Finset V => (population s x : ℂ) *
    Complex.exp (((E x * t : ℝ) : ℂ) * Complex.I)
  have a : (∑ x ∈ s.powerset, f x) = ∑ x, f x := by
    apply sum_subset (subset_univ _)
    intro x _ n
    have b : ¬x ⊆ s := fun h => n (mem_powerset.mpr h)
    simp [f,population,b]
  rw [← a,sum_subtype s.powerset (p := fun x => x ∈ s.powerset) (fun _ => Iff.rfl)]
  apply sum_congr rfl
  intro x _
  have b := mem_powerset.mp x.property
  simp [f,population,b,row]

omit [Fintype V] in
private theorem sent_back (s : Finset V) (z : Rows s → ℤ) (x : Rows s) :
    send (row s) z (row s x) = z x := by
  rw [send,sum_eq_single x]
  · intro y a n
    exact (n (Subtype.ext (mem_filter.mp a).2)).elim
  exact fun n => (n (mem_filter.mpr ⟨mem_univ _,rfl⟩)).elim

def project (s x : Finset V) : Rows s :=
  ⟨x ∩ s,mem_powerset.mpr (inter_subset_right)⟩

private theorem subcube_tally (s t : Finset V) :
    tally (row s) (send (project s) (contrast s)) t =
      if t = s then (-1 : ℤ) ^ s.card else 0 := by
  rw [send_tally]
  have a := projected_tally s t (contrast s)
  rw [send_tally,tally_contrast] at a
  change tally (id ∘ fun x => x ∩ s) (contrast s) t = _
  rw [a]
  by_cases h : t = s
  · subst t
    rw [if_pos (Subset.refl _)]
  rw [if_neg h,ite_self]

variable {K L : Finset (Finset V)} {c d : Finset V → ℝ} {s : Finset V} {m : ℕ}

/-- With positive populations on the subcube, reaching the floor
tests membership of a visible face. -/
theorem subcube_floor (hK : Hereditary K) (hc : LinearIndependent ℚ c) (hs : Visible m s)
    {w : Rows s → ℝ} (p : ∀ x, 0 < w x) :
    fidelityReplicaCollisionMass w (energy K c ∘ row s) m =
      fidelityReplicaPermutationFloor w m ↔ s ∈ K := by
  rw [fidelityReplicaCollisionMass_eq_floor_iff p,rigid_iff]
  constructor
  · intro rigid
    by_contra n
    have a : ResolvedReplicaDetects (energy K c ∘ row s) m (send (project s) (contrast s)) := by
      refine ⟨send_realizes _ (contrast_realizes hs),(resonance_iff _ _ _ hc).mpr ?_⟩
      intro t ht
      rw [subcube_tally,if_neg (fun e : t = s => n (e ▸ ht))]
    have b := subcube_tally s s
    rw [rigid _ a,if_pos rfl] at b
    simp [tally] at b
    exact pow_ne_zero _ (by decide : (-1 : ℤ) ≠ 0) b.symm
  intro h z a
  have e : send (row s) z = 0 := by
    apply all_tallies_zero
    intro t
    rw [send_tally]
    by_cases sub : t ⊆ s
    · exact (resonance_iff _ _ _ hc).mp a.2 t (hK h sub)
    apply sum_eq_zero
    intro x _
    exact if_neg (fun b => sub (b.trans (row_subset s x)))
  funext x
  rw [← sent_back s z x,e]
  rfl

/-- Restriction of the spectrum and zero-padding of populations
give identical measured moments for every averaging window. -/
theorem subcube_mean (s : Finset V) (E : Finset V → ℝ) (m : ℕ) :
    finiteSpectralSurvivalFidelityMean (population s) E m =
      finiteSpectralSurvivalFidelityMean (fun _ : Rows s => share s) (E ∘ row s) m := by
  funext T
  simp only [finiteSpectralSurvivalFidelityMean,finiteSpectralSurvivalFidelity,
    subcube_amplitude]

theorem subcube_collision (s : Finset V) (E : Finset V → ℝ) (m : ℕ) :
    fidelityReplicaCollisionMass (population s) E m =
      fidelityReplicaCollisionMass (fun _ : Rows s => share s) (E ∘ row s) m := by
  have h := finiteSpectralSurvivalFidelityMean_tendsto_collisionMass (population s) E m
  rw [subcube_mean] at h
  exact Complex.ofReal_injective (tendsto_nhds_unique h
    (finiteSpectralSurvivalFidelityMean_tendsto_collisionMass _ _ _))

/-- Operational test on the full labelled spectrum with product-state
populations. Only the time-averaged return is compared to a known floor. -/
def ReachesFloor (E : Finset V → ℝ) (m : ℕ) (s : Finset V) : Prop :=
  Tendsto (finiteSpectralSurvivalFidelityMean (population s) E m)
    atTop (𝓝 (fidelityReplicaPermutationFloor (fun _ : Rows s => share s) m : ℂ))

theorem prepared_face (hK : Hereditary K) (hc : LinearIndependent ℚ c) (hs : Visible m s) :
    ReachesFloor (energy K c) m s ↔ s ∈ K := by
  let w := fun _ : Rows s => share s
  have p : ∀ x, 0 < w x := fun _ => inv_pos.mpr (pow_pos (by norm_num) _)
  have e := subcube_mean s (energy K c) m
  have h := finiteSpectralSurvivalFidelityMean_tendsto_collisionMass w (energy K c ∘ row s) m
  rw [ReachesFloor,e,← subcube_floor hK hc hs p]
  exact ⟨fun a => Complex.ofReal_injective (tendsto_nhds_unique h a),
    fun b => by rwa [← b]⟩

/-- Exact equivalence between the product-state floor tests and the
entire order-m resolved record on independent hereditary models. -/
theorem product_reconstruction (hK : Hereditary K) (hL : Hereditary L)
    (hc : LinearIndependent ℚ c) (hd : LinearIndependent ℚ d) (m : ℕ) :
    (∀ s, Visible m s → (ReachesFloor (energy K c) m s ↔ ReachesFloor (energy L d) m s)) ↔
      ResolvedReplicaDetects (energy K c) m = ResolvedReplicaDetects (energy L d) m := by
  rw [same_record_iff hK hL hc hd m]
  exact forall_congr' fun s => forall_congr' fun v =>
    iff_congr (prepared_face hK hc v) (prepared_face hL hd v)

#print axioms population_sum
#print axioms subcube_amplitude
#print axioms subcube_collision
#print axioms subcube_floor
#print axioms prepared_face
#print axioms product_reconstruction

end GaloisForLFunctions.HTGeometry.Distinctions.Physics

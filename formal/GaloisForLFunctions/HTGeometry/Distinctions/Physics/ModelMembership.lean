import GaloisForLFunctions.HTGeometry.Distinctions.Physics.TranslatedProbes

/-!
# Recognizing arbitrary diagonal interaction models

An m-copy relation which is forced by a model may test more than one
missing coefficient. Intersect every row in the two histories with
one missing face. Only its subfaces can now contribute. Triangular
elimination therefore turns separate witnesses for missing faces
into a decision procedure for model membership, even for degenerate
and arithmetically dependent energies.
-/

noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Physics

open Finset

variable {V : Type*} [DecidableEq V]

/-- Admitting an expansion on the supplied faces. -/
def Fits (K : Finset (Finset V)) (E : Finset V → ℝ) :=
  ∃ c, E = energy K c

variable [Fintype V] {K : Finset (Finset V)} {E F : Finset V → ℝ}
  {s : Finset V} {m : ℕ}

/-- A copy order decides the model when membership is constant on
equal resolved recurrence records, with no condition on the energies. -/
def Decides (K : Finset (Finset V)) (m : ℕ) :=
  ∀ E F : Finset V → ℝ, ResolvedReplicaDetects E m = ResolvedReplicaDetects F m →
    (Fits K E ↔ Fits K F)

/-- Equal joint counts on every supplied face. -/
def Silent (K : Finset (Finset V)) (z : Finset V → ℤ) :=
  ∀ t ∈ K, tally id z t = 0

/-- A signed difference of two length-m histories exposing a missing face. -/
def Exposes (K : Finset (Finset V)) (m : ℕ) (s : Finset V) :=
  ∃ z, SpectralCharacterReplicaRealizes m z ∧ Silent K z ∧ tally id z s ≠ 0

/-- The alternating evaluations form triangular coordinates on all energies. -/
theorem contrast_ext (h : ∀ s, finiteTorusCharacterDetuning (contrast s) E =
    finiteTorusCharacterDetuning (contrast s) F) : E = F := by
  funext s
  refine Finset.strongInductionOn s (p := fun t => E t = F t) ?_
  intro t ih
  have e := h t
  rw [origin_detuning,origin_detuning] at e
  simp only [difference, union_empty] at e
  have mem : t ∈ t.powerset := mem_powerset.mpr (Subset.refl t)
  have same : (∑ x ∈ t.powerset.erase t, (-1 : ℝ) ^ x.card * E x) =
      ∑ x ∈ t.powerset.erase t, (-1 : ℝ) ^ x.card * F x := by
    apply sum_congr rfl
    intro x hx
    obtain ⟨n,b⟩ := mem_erase.mp hx
    have sub := mem_powerset.mp b
    rw [ih x ⟨sub, fun r => n (Subset.antisymm sub r)⟩]
  rw [sum_erase_eq_sub mem, sum_erase_eq_sub mem, e] at same
  exact mul_left_cancel₀ (pow_ne_zero _ (by norm_num : (-1:ℝ) ≠ 0)) (sub_right_inj.mp same)

/-- Every energy has a binary interaction expansion. Omitting a
face is possible exactly when its alternating evaluation vanishes. -/
theorem fits_iff (K : Finset (Finset V)) (E : Finset V → ℝ) :
    Fits K E ↔ ∀ s ∉ K, finiteTorusCharacterDetuning (contrast s) E = 0 := by
  constructor
  · rintro ⟨c,rfl⟩ s n
    rw [contrast_detuning, if_neg n]
  intro h
  let c := fun s : Finset V => (-1 : ℝ) ^ s.card * finiteTorusCharacterDetuning (contrast s) E
  refine ⟨c,contrast_ext fun s => ?_⟩
  rw [contrast_detuning]
  by_cases a : s ∈ K
  · rw [if_pos a]
    unfold c
    rw [← mul_assoc, ← mul_pow]
    simp
  rw [if_neg a,h s a]

/-- Project a signed history onto a face. The projection leaves every
subface count unchanged and kills every other count. -/
theorem projected_tally (s t : Finset V) (z : Finset V → ℤ) :
    tally id (send (fun x => x ∩ s) z) t = if t ⊆ s then tally id z t else 0 := by
  rw [send_tally]
  by_cases a : t ⊆ s
  · rw [if_pos a]
    apply sum_congr rfl
    intro x _
    have e : t ⊆ x ∩ s ↔ t ⊆ x := by
      exact ⟨fun h i b => (mem_inter.mp (h b)).1,fun h i b => mem_inter.mpr ⟨h b,a b⟩⟩
    by_cases p : t ⊆ x
    · exact (if_pos (e.mpr p)).trans (if_pos p).symm
    exact (if_neg (mt e.mp p)).trans (if_neg p).symm
  rw [if_neg a]
  apply sum_eq_zero
  intro x _
  exact if_neg fun h => a fun i b => (mem_inter.mp (h b)).2

/-- A relation of the whole model is a relation of each member. -/
theorem silent_detuning {z : Finset V → ℤ} (hz : Silent K z) (h : Fits K E) :
    finiteTorusCharacterDetuning z E = 0 := by
  obtain ⟨c,rfl⟩ := h
  rw [show energy K c = energy K c ∘ id from rfl,detuning_table]
  exact sum_eq_zero fun t a => by rw [hz t a,Int.cast_zero,zero_smul]

/-- Projecting the witnesses allows reconstruction in order of
increasing face size, one absent coefficient at a time. -/
private theorem eliminate_missing (cover : ∀ s ∉ K, Exposes K m s)
    (c : Finset V → ℝ)
    (h : ∀ z, SpectralCharacterReplicaRealizes m z → Silent K z →
      finiteTorusCharacterDetuning z (energy univ c) = 0)
    (s : Finset V) : s ∉ K → c s = 0 := by
  refine Finset.strongInductionOn s (p := fun t => t ∉ K → c t = 0) ?_
  intro s ih absent
  obtain ⟨z,r,a,n⟩ := cover s absent
  have silent : Silent K (send (fun x => x ∩ s) z) := by
    intro t ht
    rw [projected_tally,a t ht,ite_self]
  have test := h _ (send_realizes _ r) silent
  rw [show energy univ c = energy univ c ∘ id from rfl, detuning_table,
    sum_eq_single s] at test
  · rw [projected_tally,if_pos (Subset.refl _),Rat.smul_def,Rat.cast_intCast] at test
    exact (mul_eq_zero.mp test).resolve_left (by exact_mod_cast n)
  · intro t _ ne
    rw [projected_tally]
    by_cases sub : t ⊆ s
    · rw [if_pos sub]
      by_cases old : t ∈ K
      · rw [a t old, Int.cast_zero, zero_smul]
      rw [ih t ⟨sub,fun r => ne (Subset.antisymm sub r)⟩ old, smul_zero]
    rw [if_neg sub, Int.cast_zero, zero_smul]
  exact fun p => False.elim (p (mem_univ _))

/-- When each missing face has an exposing history, the forced
resonances of this single order are a complete membership test. -/
theorem fits_iff_forced (cover : ∀ s ∉ K, Exposes K m s) (E : Finset V → ℝ) :
    Fits K E ↔ ∀ z, SpectralCharacterReplicaRealizes m z → Silent K z →
      ResolvedReplicaDetects E m z := by
  refine ⟨fun h _ a b => ⟨a,silent_detuning b h⟩,?_⟩
  intro h
  have full : Fits univ E := (fits_iff _ _).mpr (fun s n => (n (mem_univ s)).elim)
  obtain ⟨c,rfl⟩ := full
  have zero := eliminate_missing cover c (fun z r a => (h z r a).2)
  apply (fits_iff _ _).mpr
  intro s n
  rw [contrast_detuning,if_pos (mem_univ _),zero s n,mul_zero]

/-- Failure to expose a missing face gives two actual equal records,
outside and inside the model. -/
theorem adjoining_iff {c : Finset V → ℝ} (hc : LinearIndependent ℚ c)
    (K : Finset (Finset V)) (m : ℕ) (s : Finset V) :
    ResolvedReplicaDetects (energy K c) m =
      ResolvedReplicaDetects (energy (insert s K) c) m ↔ ¬ Exposes K m s := by
  have rule (L : Finset (Finset V)) (z : Finset V → ℤ) :
      ResolvedReplicaDetects (energy L c) m z ↔
        SpectralCharacterReplicaRealizes m z ∧ Silent L z :=
    and_congr_right fun _ => resonance_iff id z L hc
  constructor
  · rintro h ⟨z,r,a,n⟩
    have k := (rule K z).mpr ⟨r,a⟩
    rw [h] at k
    exact n (((rule _ z).mp k).2 s (mem_insert_self _ _))
  intro n
  funext z
  apply propext
  rw [rule,rule]
  refine and_congr_right fun r => ⟨fun a t b => ?_,fun a t b => a t (mem_insert_of_mem b)⟩
  rcases mem_insert.mp b with e|b
  · subst t
    exact by_contra fun k => n ⟨z,r,a,k⟩
  exact a t b

/-- **Arbitrary family criterion.** There is no arithmetic or
nondegeneracy restriction on the table whose membership is decided. -/
theorem decides_iff (K : Finset (Finset V)) (m : ℕ) :
    Decides K m ↔ ∀ s ∉ K, Exposes K m s := by
  constructor
  · intro decide s n
    by_contra f
    obtain ⟨c,hc⟩ := exists_independent V
    have h := (decide _ _ ((adjoining_iff hc K m s).mpr f)).mp ⟨c,rfl⟩
    have e := (fits_iff _ _).mp h s n
    rw [contrast_detuning, if_pos (mem_insert_self _ _)] at e
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (hc.ne_zero s) e
  intro cover E F record
  rw [fits_iff_forced cover, fits_iff_forced cover, record]

#print axioms contrast_ext
#print axioms fits_iff
#print axioms projected_tally
#print axioms fits_iff_forced
#print axioms adjoining_iff
#print axioms decides_iff

end GaloisForLFunctions.HTGeometry.Distinctions.Physics

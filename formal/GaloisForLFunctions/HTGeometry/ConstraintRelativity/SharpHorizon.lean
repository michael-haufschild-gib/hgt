import GaloisForLFunctions.HTGeometry.ConstraintRelativity.PencilPowers

/-!
# The extra product level is necessary

In dimension s+1 compare one truncated branch with a length-s branch
and an isolated point. Identifying the first s+1 powers makes every
detector through level s agree up to conjugacy. At level s+1 the two
operator algebras separate: only the second source has a nontrivial
idempotent. The construction works over every field.
-/

namespace HTGeometry.ConstraintRelativity.Detector.Jets
open GaloisForLFunctions.RepresentationLifting Polynomial Module RelativeDuality Continuation
noncomputable section
variable {k ι : Type*} [Field k]
variable {D : Type*} [CommRing D] [Algebra k D] {N i j d : ℕ}

namespace Pencil
variable {s : ℕ}

abbrev Single (k : Type*) [Field k] (s : ℕ) := Jet k (s+1)
abbrev Split (k : Type*) [Field k] (s : ℕ) := k × Jet k s

variable (k) in
def axis (s : ℕ) : Single k s := truncatedRoot k (s+1)

variable (k) in
def pair (s : ℕ) : Split k s := (1,truncatedRoot k s)

def separate (k : Type*) [Field k] (s : ℕ) : Single k s →ₗ[k] Split k s where
  toFun a := (∑ i ∈ Finset.range (s+1), row k (s+1) i a,
    assemble s fun j => row k (s+1) j a)
  map_add' a b := by
    apply Prod.ext
    · simp only [Prod.fst_add,map_add,Finset.sum_add_distrib]
    · apply equal k
      intro i hi
      change row k s i (assemble s _) = row k s i (assemble s _ + assemble s _)
      rw [map_add,row_assemble k hi,row_assemble k hi,row_assemble k hi,map_add]
  map_smul' c a := by
    apply Prod.ext
    · change ∑ i ∈ Finset.range (s+1), row k (s+1) i (c • a) =
        c • (∑ i ∈ Finset.range (s+1), row k (s+1) i a)
      simp only [map_smul,Finset.smul_sum]
    · apply equal k
      intro i hi
      change row k s i (assemble s _) = row k s i (c • assemble s _)
      rw [map_smul,row_assemble k hi,row_assemble k hi,map_smul]

theorem small_pow (k : Type*) [Field k] (hi : i ≤ s) :
    separate k s (axis k s ^ i) = pair k s ^ i := by
  rw [axis,variable_power,pair,Prod.pow_mk,one_pow,variable_power]
  apply Prod.ext
  · change (∑ j ∈ Finset.range (s+1), row k (s+1) j (mon (s+1) i (1 : k))) = 1
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr (by omega)),row_mon k (by omega),
      if_pos rfl]
    intro j hj hji
    rw [row_mon k (Finset.mem_range.mp hj),if_neg hji]
  · apply equal k
    intro j hj
    change row k s j (assemble s _) = row k s j (mon s i (1 : k))
    rw [row_assemble k hj,row_mon k (by omega),row_mon k hj]

theorem test_iff {a : Single k s} {c : k} {b : Jet k s} :
    separate k s a = (c,b) ↔
      (∑ i ∈ Finset.range s, row k (s+1) i a) + row k (s+1) s a = c ∧
      ∀ j < s, row k (s+1) j a = row k s j b := by
  change ((∑ i ∈ Finset.range (s+1), row k (s+1) i a),
    assemble s (fun j => row k (s+1) j a)) = (c,b) ↔ _
  rw [Prod.mk.injEq,Finset.sum_range_succ]
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · rintro rfl j hj
    rw [row_assemble k hj]
  · intro h
    apply equal k
    intro j hj
    rw [row_assemble k hj,h j hj]

def splitMap (k : Type*) [Field k] (s : ℕ) : Single k s ≃ₗ[k] Split k s := by
  refine LinearEquiv.ofBijective (separate k s) ⟨?_,?_⟩
  · intro a b h
    obtain ⟨c,y,he⟩ : ∃ c y, separate k s b = (c,y) := ⟨_,_,rfl⟩
    obtain ⟨hx,ha⟩ := test_iff.mp (h.trans he)
    obtain ⟨hz,hb⟩ := test_iff.mp he
    have hl (i : ℕ) (hi : i < s) := (ha i hi).trans (hb i hi).symm
    apply equal k
    intro i hi
    by_cases h' : i < s
    · exact hl i h'
    · have he' := hx.trans hz.symm
      have hs : ∑ j ∈ Finset.range s, row k (s+1) j a =
          ∑ j ∈ Finset.range s, row k (s+1) j b :=
        Finset.sum_congr rfl fun j hj => hl j (Finset.mem_range.mp hj)
      rw [hs] at he'
      rw [show i=s by omega];exact add_left_cancel he'
  · rintro ⟨c,b⟩
    let t := ∑ j ∈ Finset.range s, row k s j b
    let a := assemble (s+1) (fun j => if j<s then row k s j b else c-t)
    have he (i : ℕ) (hi : i < s) : row k (s+1) i a = row k s i b := by
      unfold a
      rw [row_assemble k (by omega),if_pos hi]
    refine ⟨a,test_iff.mpr ⟨?_,he⟩⟩
    have hs : ∑ j ∈ Finset.range s, row k (s+1) j a = t :=
      Finset.sum_congr rfl fun j hj => he j (Finset.mem_range.mp hj)
    rw [hs]
    unfold a
    rw [row_assemble k (by omega),if_neg (by omega),add_comm t,sub_add_cancel]

variable (k) in
theorem identified (hi : i ≤ s) :
    splitMap k s (axis k s ^ i) = pair k s ^ i := small_pow k hi

theorem span_axis (k : Type*) [Field k] (s : ℕ) : line k (axis k s)^s = ⊤ := by
  apply Submodule.eq_top_iff'.mpr
  intro a
  rw [← decompose k a]
  apply Submodule.sum_mem
  intro i hi
  have h := (line k (axis k s)^s).smul_mem (row k (s+1) i a)
    (power k (axis k s) (by have := Finset.mem_range.mp hi;omega : i ≤ s))
  rwa [axis,variable_power,← mon_smul,smul_eq_mul,mul_one] at h

theorem span_pair (k : Type*) [Field k] (s : ℕ) : line k (pair k s)^s = ⊤ := by
  apply Submodule.eq_top_iff'.mpr
  intro y
  obtain ⟨x,rfl⟩ := (splitMap k s).surjective y
  rw [← carry (splitMap k s) (fun i hi => identified k hi) le_rfl,span_axis]
  exact Submodule.mem_top

theorem one_row (k : Type*) [Field k] (h : 0 < N) : row k N 0 (1 : Jet k N) = 1 := by
  rw [← mon_unit N,row_mon k h,if_pos rfl]

theorem nonzero (k : Type*) [Field k] (h : 0 < N) : Nontrivial (Jet k N) := by
  refine ⟨⟨0,1,?_⟩⟩
  intro he
  have ht := congrArg (row k N 0) he
  rw [map_zero,one_row k h] at ht
  exact zero_ne_one ht

theorem idempotent {a : Jet k N} (hN : 0 < N) (ha : IsIdempotentElem a) :
    a = 0 ∨ a = 1 := by
  have hz (b : Jet k N) (hb : IsIdempotentElem b) (h : row k N 0 b = 0) : b = 0 := by
    have he : Order k 1 b := by
      intro j hj _
      rwa [show j = 0 by omega]
    exact (hb.pow_eq hN.ne').symm.trans ((he.pow N).vanish le_rfl)
  have hm := congrArg (row k N 0) (show a*a = a from ha)
  rw [row_mul_zero k hN] at hm
  by_cases h : row k N 0 a = 0
  · exact Or.inl (hz a ha h)
  right
  have hu : row k N 0 a = 1 := mul_left_cancel₀ h (by rw [mul_one,hm])
  exact (sub_eq_zero.mp (hz _ ha.one_sub (by rw [map_sub,one_row k hN,hu,sub_self]))).symm

theorem not_iso (k : Type*) [Field k] (hs : 0 < s) :
    ¬ Nonempty (Single k s ≃ₐ[k] Split k s) := by
  rintro ⟨e⟩
  haveI := nonzero k hs
  let a : Split k s := (1,0)
  have he : IsIdempotentElem (e.symm a) := by
    change e.symm a * e.symm a = e.symm a
    rw [← map_mul]
    exact congrArg e.symm (Prod.ext (mul_one (1 : k)) (zero_mul (0 : Jet k s)))
  rcases idempotent (by omega : 0 < s+1) he with h|h
  · have hm := congrArg e h
    rw [AlgEquiv.apply_symm_apply,map_zero] at hm
    exact one_ne_zero (congrArg Prod.fst hm : (1 : k) = 0)
  · have hm := congrArg e h
    rw [AlgEquiv.apply_symm_apply,map_one] at hm
    exact zero_ne_one (congrArg Prod.snd hm : (0 : Jet k s) = 1)

/-- The two systems are indistinguishable exactly through degree s.
Their distinguished spaces already span at s, and the extra product
level never becomes redundant, however large s is. -/
theorem sharp (k : Type*) [Field k] (hs : 0 < s) (hd : 0 < d) :
    letI := nonzero k (by omega : 0 < s+1)
    Same (Double.response hd (unit k (axis k s))) (topMark d (Double.marker k (Single k s)))
      (Double.response hd (unit k (pair k s))) (topMark d (Double.marker k (Split k s))) ↔
      d ≤ s := by
  haveI := nonzero k (by omega : 0 < s+1)
  haveI := finite_jet (D := k) k (s+1)
  haveI := finite_jet (D := k) k s
  constructor
  · intro he
    by_contra! ht
    obtain ⟨e,_⟩ := (Double.detection hd (unit k (axis k s)) (unit k (pair k s))
      hs ht (span_axis k s) (span_pair k s)).mp he
    exact not_iso k hs ⟨e⟩
  · intro ht
    exact indistinguishable hd (splitMap k s) (fun i hi => identified k (hi.trans ht))

theorem same_powers (k : Type*) [Field k] (s i : ℕ) (a : Single k s) :
    a ∈ line k (axis k s)^i ↔ splitMap k s a ∈ line k (pair k s)^i := by
  by_cases hi : i ≤ s
  · exact carry (splitMap k s) (fun _ h => identified k h) hi a
  exact iff_of_true (powers (unit k (axis k s)) (by omega : s ≤ i)
    (show a ∈ line k (axis k s)^s by rw [span_axis];exact Submodule.mem_top))
    (powers (unit k (pair k s)) (by omega : s ≤ i)
      (show splitMap k s a ∈ line k (pair k s)^s by rw [span_pair];exact Submodule.mem_top))

/-- All interpolation ranks agree, even above the separation threshold. -/
theorem same_ranks (k : Type*) [Field k] (s i : ℕ) :
    finrank k ↥(line k (axis k s)^i : Submodule k (Single k s)) =
      finrank k ↥(line k (pair k s)^i : Submodule k (Split k s)) := by
  let L := line k (axis k s)^i
  let R := line k (pair k s)^i
  let e := splitMap k s
  have he : L.map e.toLinearMap = R := by
    ext b
    obtain ⟨a,rfl⟩ := e.surjective b
    rw [Submodule.mem_map]
    exact ⟨fun ⟨u,hu,h⟩ => (same_powers k s i a).mp (e.injective h ▸ hu),
      fun ha => ⟨a,(same_powers k s i a).mpr ha,rfl⟩⟩
  change finrank k L = finrank k R
  rw [← he,← LinearMap.range_domRestrict]
  exact (LinearMap.finrank_range_of_inj (f := e.toLinearMap.domRestrict L)
    (e.injective.comp (Submodule.subtype_injective L))).symm

theorem same_volume (k : Type*) [Field k] (s d : ℕ) :
    volume (line k (axis k s)) d = volume (line k (pair k s)) d := by
  unfold volume
  congr 1
  exact Finset.sum_congr rfl fun i _ => same_ranks k s i

end Pencil

end
end HTGeometry.ConstraintRelativity.Detector.Jets

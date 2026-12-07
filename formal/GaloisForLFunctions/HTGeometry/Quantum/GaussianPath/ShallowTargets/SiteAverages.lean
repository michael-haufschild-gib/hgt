import GaloisForLFunctions.HTGeometry.SiteSupportedReindex

/-!
# Averaging an operator over a set of sites

The average of an operator X over the site v is the normalized partial
trace over v tensored with the identity at v:

  (E_v X)(x, y) = [x_v = y_v] (X(x, y) + X(x', y'))/2,

where x', y' are x, y with the bit at v reversed. It is the mean of the four
conjugates of X by the bit flip at v, the sign at v and their product, so it
does not increase the operator norm. It preserves Hermitian operators,
removes v from the support of X, and fixes X when X does not act at v.

Composing such maps over a set A of sites gives an average over A: a linear
contraction that removes A from every support and fixes the operators
supported off A.
-/

open Matrix Finset
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.ShallowTargets
noncomputable section
variable {K : ℕ}

private abbrev Reg (K : ℕ) := Matrix (Fin K → Bool) (Fin K → Bool) ℂ

/-- The configuration x with the bit at v reversed. -/
def flipAt (v : Fin K) (x : Fin K → Bool) : Fin K → Bool := Function.update x v (!x v)

theorem flipAt_same (v : Fin K) (x : Fin K → Bool) : flipAt v x v=!x v :=
  Function.update_self v _ x

theorem flipAt_ne {v w : Fin K} (h : w ≠ v) (x : Fin K → Bool) : flipAt v x w=x w :=
  Function.update_of_ne h _ x

theorem flipAt_flipAt (v : Fin K) (x : Fin K → Bool) : flipAt v (flipAt v x)=x := by
  funext w
  by_cases h : w=v
  · rw [h,flipAt_same,flipAt_same,Bool.not_not]
  · rw [flipAt_ne h,flipAt_ne h]

/-- Reversal of the bit at v as a permutation of configurations. -/
def flipEquiv (v : Fin K) : (Fin K → Bool) ≃ (Fin K → Bool) :=
  ⟨flipAt v,flipAt v,flipAt_flipAt v,flipAt_flipAt v⟩

/-- The sign of the bit at v, as a diagonal unitary. -/
def signAt (v : Fin K) : Reg K := Matrix.diagonal fun x => if x v then (-1:ℂ) else 1

theorem signAt_mem_unitary (v : Fin K) : signAt v ∈ unitary (Reg K) := by
  have hs : star (signAt v)=signAt v := by
    rw [Matrix.star_eq_conjTranspose,signAt,Matrix.diagonal_conjTranspose]
    congr 1
    funext x
    by_cases h : x v <;> simp [h]
  have hsq : signAt v*signAt v=1 := by
    rw [signAt,Matrix.diagonal_mul_diagonal,←Matrix.diagonal_one]
    congr 1
    funext x
    by_cases h : x v <;> simp [h]
  rw [Unitary.mem_iff,hs]
  exact ⟨hsq,hsq⟩

/-- Average over the site v. -/
def siteAverage (v : Fin K) : Reg K →ₗ[ℂ] Reg K where
  toFun X := Matrix.of fun x y =>
    if x v=y v then (X x y+X (flipAt v x) (flipAt v y))/2 else 0
  map_add' X Y := by
    ext x y
    simp only [Matrix.of_apply,Matrix.add_apply]
    split_ifs <;> ring
  map_smul' c X := by
    ext x y
    simp only [Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,RingHom.id_apply]
    split_ifs <;> ring

theorem siteAverage_apply (v : Fin K) (X : Reg K) (x y : Fin K → Bool) :
    siteAverage v X x y=if x v=y v then (X x y+X (flipAt v x) (flipAt v y))/2 else 0 := rfl

/-- The average is the mean of four unitary conjugates. -/
theorem siteAverage_eq_mean (v : Fin K) (X : Reg K) :
    siteAverage v X=(1/4:ℂ) • (X+signAt v*X*signAt v+
      Matrix.reindexAlgEquiv ℂ ℂ (flipEquiv v) X+
      signAt v*Matrix.reindexAlgEquiv ℂ ℂ (flipEquiv v) X*signAt v) := by
  ext x y
  have hr (a b : Fin K → Bool) :
      Matrix.reindexAlgEquiv ℂ ℂ (flipEquiv v) X a b=X (flipAt v a) (flipAt v b) := rfl
  simp only [siteAverage_apply,Matrix.smul_apply,Matrix.add_apply,signAt,Matrix.diagonal_mul,
    Matrix.mul_diagonal,hr,smul_eq_mul]
  by_cases hx : x v <;> by_cases hy : y v <;> simp [hx,hy] <;> ring

/-- Averaging over a site does not increase the operator norm. -/
theorem norm_siteAverage_le (v : Fin K) (X : Reg K) : ‖siteAverage v X‖ ≤ ‖X‖ := by
  have hZ := signAt_mem_unitary v
  have hR : ‖Matrix.reindexAlgEquiv ℂ ℂ (flipEquiv v) X‖=‖X‖ :=
    l2_opNorm_reindexAlgEquiv_eq (flipEquiv v) X
  have h1 : ‖signAt v*X*signAt v‖=‖X‖ := by
    rw [CStarRing.norm_mul_mem_unitary _ hZ,CStarRing.norm_mem_unitary_mul _ hZ]
  have h2 : ‖signAt v*Matrix.reindexAlgEquiv ℂ ℂ (flipEquiv v) X*signAt v‖=‖X‖ := by
    rw [CStarRing.norm_mul_mem_unitary _ hZ,CStarRing.norm_mem_unitary_mul _ hZ,hR]
  rw [siteAverage_eq_mean,norm_smul]
  have h3 := norm_add_le (X+signAt v*X*signAt v+Matrix.reindexAlgEquiv ℂ ℂ (flipEquiv v) X)
    (signAt v*Matrix.reindexAlgEquiv ℂ ℂ (flipEquiv v) X*signAt v)
  have h4 := norm_add_le (X+signAt v*X*signAt v) (Matrix.reindexAlgEquiv ℂ ℂ (flipEquiv v) X)
  have h5 := norm_add_le X (signAt v*X*signAt v)
  rw [h2] at h3
  rw [hR] at h4
  rw [h1] at h5
  have hq : ‖(1/4:ℂ)‖=1/4 := by norm_num
  rw [hq]
  linarith only [h3,h4,h5]

/-- Averaging preserves Hermitian operators. -/
theorem siteAverage_isHermitian (v : Fin K) {X : Reg K} (hX : X.IsHermitian) :
    (siteAverage v X).IsHermitian := by
  ext x y
  have hxy (a b : Fin K → Bool) : star (X a b)=X b a := by
    have h := congrFun (congrFun hX b) a
    rwa [Matrix.conjTranspose_apply] at h
  rw [Matrix.conjTranspose_apply,siteAverage_apply,siteAverage_apply]
  by_cases h : x v=y v
  · rw [if_pos h,if_pos h.symm,star_div₀,star_add,hxy,hxy,star_ofNat]
  · rw [if_neg h,if_neg (fun e => h e.symm),star_zero]

/-- Averaging over v removes v from the support. -/
theorem siteAverage_supported {S : Finset (Fin K)} {X : Reg K} (h : IsSiteSupported S X)
    (v : Fin K) : IsSiteSupported (S.erase v) (siteAverage v X) := by
  constructor
  · rintro x y ⟨w,hw,hne⟩
    rw [siteAverage_apply]
    split_ifs with hv
    · have hwv : w ≠ v := fun e => hne (e ▸ hv)
      have hwS : w ∉ S := fun hS => hw (mem_erase.mpr ⟨hwv,hS⟩)
      rw [h.1 x y ⟨w,hwS,hne⟩,h.1 _ _ ⟨w,hwS,by rwa [flipAt_ne hwv,flipAt_ne hwv]⟩]
      norm_num
    · rfl
  · intro x y x' y' hx hy hxy hxy'
    have hv : x v=y v := hxy v (notMem_erase v S)
    have hv' : x' v=y' v := hxy' v (notMem_erase v S)
    rw [siteAverage_apply,siteAverage_apply,if_pos hv,if_pos hv']
    have ho : ∀ w, w ∉ S → x w=y w := fun w hw => hxy w fun hm => hw (mem_of_mem_erase hm)
    have ho' : ∀ w, w ∉ S → x' w=y' w := fun w hw => hxy' w fun hm => hw (mem_of_mem_erase hm)
    have hfo : ∀ w, w ∉ S → flipAt v x w=flipAt v y w := by
      intro w hw
      by_cases hwv : w=v
      · rw [hwv,flipAt_same,flipAt_same,hv]
      · rw [flipAt_ne hwv,flipAt_ne hwv]
        exact ho w hw
    have hfo' : ∀ w, w ∉ S → flipAt v x' w=flipAt v y' w := by
      intro w hw
      by_cases hwv : w=v
      · rw [hwv,flipAt_same,flipAt_same,hv']
      · rw [flipAt_ne hwv,flipAt_ne hwv]
        exact ho' w hw
    by_cases hc : x v=x' v
    · have hcy : y v=y' v := by rw [←hv,←hv',hc]
      have hxS : ∀ w ∈ S, x w=x' w := fun w hw => by
        by_cases hwv : w=v
        · rw [hwv]
          exact hc
        · exact hx w (mem_erase.mpr ⟨hwv,hw⟩)
      have hyS : ∀ w ∈ S, y w=y' w := fun w hw => by
        by_cases hwv : w=v
        · rw [hwv]
          exact hcy
        · exact hy w (mem_erase.mpr ⟨hwv,hw⟩)
      have hfx : ∀ w ∈ S, flipAt v x w=flipAt v x' w := fun w hw => by
        by_cases hwv : w=v
        · rw [hwv,flipAt_same,flipAt_same,hc]
        · rw [flipAt_ne hwv,flipAt_ne hwv]
          exact hxS w hw
      have hfy : ∀ w ∈ S, flipAt v y w=flipAt v y' w := fun w hw => by
        by_cases hwv : w=v
        · rw [hwv,flipAt_same,flipAt_same,hcy]
        · rw [flipAt_ne hwv,flipAt_ne hwv]
          exact hyS w hw
      rw [h.2 x y x' y' hxS hyS ho ho',h.2 _ _ _ _ hfx hfy hfo hfo']
    · have hb : x' v=!x v := by
        revert hc
        generalize x v=a
        generalize x' v=a'
        cases a <;> cases a' <;> simp
      have hby : y' v=!y v := by rw [←hv',hb,hv]
      have hxS : ∀ w ∈ S, flipAt v x w=x' w := fun w hw => by
        by_cases hwv : w=v
        · rw [hwv,flipAt_same,hb]
        · rw [flipAt_ne hwv]
          exact hx w (mem_erase.mpr ⟨hwv,hw⟩)
      have hyS : ∀ w ∈ S, flipAt v y w=y' w := fun w hw => by
        by_cases hwv : w=v
        · rw [hwv,flipAt_same,hby]
        · rw [flipAt_ne hwv]
          exact hy w (mem_erase.mpr ⟨hwv,hw⟩)
      have hxS' : ∀ w ∈ S, x w=flipAt v x' w := fun w hw => by
        by_cases hwv : w=v
        · rw [hwv,flipAt_same,hb,Bool.not_not]
        · rw [flipAt_ne hwv]
          exact hx w (mem_erase.mpr ⟨hwv,hw⟩)
      have hyS' : ∀ w ∈ S, y w=flipAt v y' w := fun w hw => by
        by_cases hwv : w=v
        · rw [hwv,flipAt_same,hby,Bool.not_not]
        · rw [flipAt_ne hwv]
          exact hy w (mem_erase.mpr ⟨hwv,hw⟩)
      rw [h.2 (flipAt v x) (flipAt v y) x' y' hxS hyS hfo ho',
        h.2 x y (flipAt v x') (flipAt v y') hxS' hyS' ho hfo']
      ring

/-- An operator that does not act at v is fixed by the average over v. -/
theorem siteAverage_of_notMem {S : Finset (Fin K)} {X : Reg K} (h : IsSiteSupported S X)
    {v : Fin K} (hv : v ∉ S) : siteAverage v X=X := by
  ext x y
  rw [siteAverage_apply]
  split_ifs with hxy
  · have he : X (flipAt v x) (flipAt v y)=X x y := by
      have hSv : ∀ w, w ∈ S → w ≠ v := fun w hw e => hv (e ▸ hw)
      by_cases ho : ∀ w, w ∉ S → x w=y w
      · refine h.2 _ _ _ _ (fun w hw => flipAt_ne (hSv w hw) x)
          (fun w hw => flipAt_ne (hSv w hw) y) ?_ ho
        intro w hw
        by_cases hwv : w=v
        · rw [hwv,flipAt_same,flipAt_same,hxy]
        · rw [flipAt_ne hwv,flipAt_ne hwv]
          exact ho w hw
      · push Not at ho
        obtain ⟨w,hw,hne⟩ := ho
        have hwv : w ≠ v := fun e => hne (e ▸ hxy)
        rw [h.1 x y ⟨w,hw,hne⟩,h.1 _ _ ⟨w,hw,by rwa [flipAt_ne hwv,flipAt_ne hwv]⟩]
    rw [he]
    ring
  · exact (h.1 x y ⟨v,hv,hxy⟩).symm

/-- A linear map on operators that averages out the sites of A: it does
not increase the operator norm, preserves Hermitian operators, removes A
from every support and fixes the operators supported off A. -/
structure IsAverage (A : Finset (Fin K)) (Φ : Reg K →ₗ[ℂ] Reg K) : Prop where
  norm_le : ∀ X : Reg K, ‖Φ X‖ ≤ ‖X‖
  hermitian : ∀ X : Reg K, X.IsHermitian → (Φ X).IsHermitian
  supported : ∀ (S : Finset (Fin K)) (X : Reg K), IsSiteSupported S X →
    IsSiteSupported (S \ A) (Φ X)
  fixed : ∀ (S : Finset (Fin K)) (X : Reg K), IsSiteSupported S X → Disjoint S A → Φ X=X

theorem isAverage_id : IsAverage (∅ : Finset (Fin K)) LinearMap.id where
  norm_le _ := le_rfl
  hermitian _ h := h
  supported S X h := by rwa [sdiff_empty]
  fixed _ _ _ _ := rfl

theorem IsAverage.insert {A : Finset (Fin K)} {Φ : Reg K →ₗ[ℂ] Reg K} (h : IsAverage A Φ)
    (v : Fin K) : IsAverage (insert v A) (siteAverage v ∘ₗ Φ) where
  norm_le X := (norm_siteAverage_le v (Φ X)).trans (h.norm_le X)
  hermitian X hX := siteAverage_isHermitian v (h.hermitian X hX)
  supported S X hS := by
    refine (siteAverage_supported (h.supported S X hS) v).mono ?_
    intro w hw
    simp only [mem_erase,mem_sdiff,mem_insert] at hw ⊢
    tauto
  fixed S X hS hd := by
    have hvS : v ∉ S := fun hv => disjoint_left.mp hd hv (mem_insert_self v A)
    have hA : Disjoint S A := hd.mono_right (subset_insert v A)
    change siteAverage v (Φ X)=X
    rw [h.fixed S X hS hA]
    exact siteAverage_of_notMem hS hvS

/-- Every set of sites has an average. -/
theorem exists_isAverage (A : Finset (Fin K)) : ∃ Φ : Reg K →ₗ[ℂ] Reg K, IsAverage A Φ := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨_,isAverage_id⟩
  | insert v A _ ih =>
    obtain ⟨Φ,hΦ⟩ := ih
    exact ⟨_,hΦ.insert v⟩

#print axioms exists_isAverage
end
end GaloisForLFunctions.HTGeometry.ShallowTargets

import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.ModularityArgument.ClassCounting.DeterminantsOfAdditiveCharacters
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.ModularityArgument.ClassCounting.ProjectiveBarTransfer
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.ModularityArgument.ClassCounting.GroupBarPrismProduct
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.ModularityArgument.ClassCounting.CyclicGroupCupEvaluation

/-! The cup evaluation of a cyclic prism depends on the determinant of its linear automorphism. -/

noncomputable section

namespace UpperTheory.V.ZK

section Values

variable {k : Type} [Field k]

def HasVal (q : ℕ) [NeZero q] (e : ℕ) (ζ : kˣ) (hζ : ζ ^ q = 1) (v : kˣ →* Cq q)
    (θ : Fam k (ZMod q) (2 * e + 1 + 1 + 1)) : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module k V] [Finite V] (x : ℕ) (g : V ≃ₗ[k] V),
    θ V (prism (ZMod q) g _ (cm (ZMod q) ((scal V).comp (chi q ζ hζ x)) _ (zc q e))) =
      (x : ZMod q) ^ (e + 1) * Multiplicative.toAdd (v (LinearEquiv.det g))

end Values

def STheta : Prop :=
  ∀ (k : Type) [Field k] [Finite k] (q : ℕ) [NeZero q] (e : ℕ) (ζ : kˣ) (hζ : IsPrimitiveRoot ζ q) (v : kˣ →* Cq q),
    ∃ θ : Fam k (ZMod q) (2 * e + 1 + 1 + 1), IsAdd θ ∧ HasVal q e ζ hζ.pow_eq_one v θ

def SThetaOf : Prop := SChain → SPrism → SPrismMul → SZc → STrans → SCoc → STheta

private lemma conj_fix (h1 : SChain) {A : Type} [CommRing A] {C G : Type} [Group C] [Group G] (f : C →* G) (g : G)
    (hg : ∀ c, f c * g = g * f c) (m : ℕ) (z : Ch A C m) :
    cm A (MulAut.conj g⁻¹).toMonoidHom m (cm A f m z) = cm A f m z := by
  have h := (h1 A).2.2.1 C G G f (MulAut.conj g⁻¹).toMonoidHom m z
  rw [← h]
  congr 2
  ext c
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]
  rw [mul_assoc, hg c, inv_mul_cancel_left]

private lemma cyc_cm (h1 : SChain) {A : Type} [CommRing A] {C G : Type} [Group C] [Group G] (f : C →* G)
    {m : ℕ} {z : Ch A C (m + 1)} (hz : Cyc z) : Cyc (cm A f (m + 1) z) := by
  unfold Cyc at *
  rw [(h1 A).2.1, hz, map_zero]

private lemma cyc_prism (h1 : SChain) (h2 : SPrism) {A : Type} [CommRing A] {C G : Type} [Group C] [Group G]
    (f : C →* G) (g : G) (hg : ∀ c, f c * g = g * f c) {m : ℕ} {z : Ch A C (m + 1)} (hz : Cyc z) :
    Cyc (prism A g (m + 1) (cm A f (m + 1) z)) := by
  have hw : Cyc (cm A f (m + 1) z) := cyc_cm h1 f hz
  have hp := h2 A G g m (cm A f (m + 1) z)
  unfold Cyc at hw ⊢
  rw [hw, map_zero, add_zero, conj_fix h1 f g hg (m + 1) z, sub_self] at hp
  exact hp

private lemma scal_comm {k V : Type} [Field k] [AddCommGroup V] [Module k V] (u : kˣ) (g : V ≃ₗ[k] V) :
    scal V u * g = g * scal V u := by
  ext x
  simp [scal, Units.smul_def]

theorem sThetaOf : SThetaOf := by
  intro h1 h2 h3 h4 h5 h6 k _ _ q _ e ζ hζ v
  obtain ⟨t, ht0, htv⟩ := h6 k q e ζ hζ v
  have hcard : ((Nat.card k : ℕ) : ZMod q) = 1 := by
    have hd : q ∣ Nat.card kˣ := by
      rw [hζ.eq_orderOf]
      exact orderOf_dvd_natCard ζ
    rw [Nat.card_units] at hd
    have hpos : 0 < Nat.card k := Nat.card_pos
    rw [← Nat.sub_add_cancel hpos, Nat.cast_add, (ZMod.natCast_eq_zero_iff _ _).2 hd,
      Nat.cast_one, zero_add]
  obtain ⟨θ, hθ, hθk⟩ := h5 k (ZMod q) hcard (2 * e + 1 + 1) t ht0
  refine ⟨θ, hθ, ?_⟩
  unfold HasVal
  intro V _ _ _ x g
  by_cases hq : q = 1
  · subst hq
    exact Subsingleton.elim _ _
  have hq1 : 1 < q := by
    have := NeZero.ne q
    omega
  have ha0 : (ζ : k) ≠ 0 := ζ.ne_zero
  have ha1 : (ζ : k) ≠ 1 := by
    intro h
    exact hζ.ne_one hq1 (Units.val_eq_one.mp h)
  let w : kˣ →* Multiplicative (ZMod q) := MonoidHom.mk'
    (fun u => Multiplicative.ofAdd ((x : ZMod q) ^ (e + 1) * Multiplicative.toAdd (v u)))
    (by
      intro a b
      simp only [map_mul, toAdd_mul, mul_add, ofAdd_add])
  have hP : ∀ (W : Type) [AddCommGroup W] [Module k W] (g' : W ≃ₗ[k] W),
      Cyc (prism (ZMod q) g' (2 * e + 1 + 1)
        (cm (ZMod q) ((scal W).comp (chi q ζ hζ.pow_eq_one x)) (2 * e + 1 + 1) (zc q e))) := by
    intro W _ _ g'
    exact cyc_prism (A := ZMod q) (m := 2 * e + 1) (z := zc q e) h1 h2
      ((scal W).comp (chi q ζ hζ.pow_eq_one x)) g' (fun c => scal_comm (chi q ζ hζ.pow_eq_one x c) g') (h4 q e)
  have hmul : ∀ (W : Type) [AddCommGroup W] [Module k W] [Finite W] (g₁ g₂ : W ≃ₗ[k] W),
      θ W (prism (ZMod q) (g₁ * g₂) (2 * e + 1 + 1)
        (cm (ZMod q) ((scal W).comp (chi q ζ hζ.pow_eq_one x)) (2 * e + 1 + 1) (zc q e))) =
      θ W (prism (ZMod q) g₁ (2 * e + 1 + 1)
        (cm (ZMod q) ((scal W).comp (chi q ζ hζ.pow_eq_one x)) (2 * e + 1 + 1) (zc q e))) +
      θ W (prism (ZMod q) g₂ (2 * e + 1 + 1)
        (cm (ZMod q) ((scal W).comp (chi q ζ hζ.pow_eq_one x)) (2 * e + 1 + 1) (zc q e))) := by
    intro W _ _ _ g₁ g₂
    have hz : Cyc (cm (ZMod q) ((scal W).comp (chi q ζ hζ.pow_eq_one x)) (2 * e + 1 + 1) (zc q e)) :=
      cyc_cm h1 _ (h4 q e)
    have hb := hθ.bdry W _ (h3 (ZMod q) (W ≃ₗ[k] W) g₁ g₂ (2 * e + 1) _ hz)
    rw [conj_fix h1 ((scal W).comp (chi q ζ hζ.pow_eq_one x)) g₁
      (fun c => scal_comm (chi q ζ hζ.pow_eq_one x c) g₁) (2 * e + 1 + 1) (zc q e), map_sub, map_sub,
      sub_eq_zero, sub_eq_iff_eq_add] at hb
    rw [hb, add_comm]
  let F : ∀ (W : Type) [AddCommGroup W] [Module k W] [Finite W], (W ≃ₗ[k] W) →* Multiplicative (ZMod q) :=
    fun W _ _ _ => MonoidHom.mk'
      (fun g₁ => Multiplicative.ofAdd (θ W (prism (ZMod q) g₁ (2 * e + 1 + 1)
        (cm (ZMod q) ((scal W).comp (chi q ζ hζ.pow_eq_one x)) (2 * e + 1 + 1) (zc q e)))))
      (fun g₁ g₂ => by simp only [hmul W g₁ g₂, ofAdd_add])
  have key := character_family_eq_det (ζ : k) ha0 ha1 F w ?_ ?_ ?_ V g
  · exact Multiplicative.ofAdd.injective key
  · intro V' W' _ _ _ _ _ _ φ g'
    show Multiplicative.ofAdd _ = Multiplicative.ofAdd _
    congr 1
    have hc : (cj φ).comp ((scal V').comp (chi q ζ hζ.pow_eq_one x)) =
        (scal W').comp (chi q ζ hζ.pow_eq_one x) := by
      ext u y
      simp [cj, scal, Units.smul_def]
    rw [← hθ.iso V' W' φ _ (hP V' g'), (h1 _).2.2.2.1, ← (h1 _).2.2.1, hc]
  · intro V' W' _ _ _ _ _ _ g₁ g₂
    let f : Cq q →* (V' ≃ₗ[k] V') × (W' ≃ₗ[k] W') :=
      MonoidHom.prod ((scal V').comp (chi q ζ hζ.pow_eq_one x)) ((scal W').comp (chi q ζ hζ.pow_eq_one x))
    have hy := cyc_prism h1 h2 f (g₁, g₂) (fun c => Prod.ext (scal_comm _ g₁) (scal_comm _ g₂)) (h4 q e)
    have ha := hθ.add _ V' W' (MonoidHom.fst _ _) (MonoidHom.snd _ _) _ hy
    rw [(h1 _).2.2.2.1, (h1 _).2.2.2.1, (h1 _).2.2.2.1, ← (h1 _).2.2.1, ← (h1 _).2.2.1,
      ← (h1 _).2.2.1] at ha
    show Multiplicative.ofAdd _ = Multiplicative.ofAdd _ * Multiplicative.ofAdd _
    rw [← ofAdd_add]
    congr 1
  · intro u
    have hy := cyc_prism h1 h2 (chi q ζ hζ.pow_eq_one x) u (fun c => mul_comm _ _) (h4 q e)
    have hu := hθk _ hy
    rw [htv x u, (h1 _).2.2.2.1, ← (h1 _).2.2.1] at hu
    show Multiplicative.ofAdd _ = Multiplicative.ofAdd _
    rw [hu]


end UpperTheory.V.ZK

#print axioms UpperTheory.V.ZK.sThetaOf

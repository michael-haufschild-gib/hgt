import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.PoitouTateGlobalReduction
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.LocalTwistInvariantsExponent
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.PadicModuleTorsionFromQuotients
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Sha1TorsionFiltration

/-! Finite Poitou–Tate Sha cardinalities identify the length of integral Sha² with the length of torsion Sha¹. -/

noncomputable section

open NumberField IsDedekindDomain ReciprocityTheory.Gal
open WindowedLandauTheory.ConjugateSelfDual WindowedLandauTheory.GaloisCohomology
open GlobalTheory.Published GlobalTheory.Published.PoitouTate

namespace GlobalTheory.TateLimit

variable {l : ℕ} [Fact l.Prime]
variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]

local instance (r : ℕ) : NeZero (l ^ r) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩

local instance (r : ℕ) : Finite (TDual (ZMod (l ^ r)) (ZMod (l ^ r))) := DFunLike.finite _

variable (D : LData F Ω l) (e : ℤ)
  (hF : LocalFinitenessK) (hT : LocalTateDualityK)
  (hN : ∀ r, 0 < r → ∃ j, NineTermExact D.S D.A (redChar D.chi r) j (zr D (e + 1) r)
    (contAction_zr D (e + 1) r))
  (hS : ∀ r, 0 < r → ShaDual D.S D.A (redChar D.chi r) (zr D (e + 1) r))
  (h3 : Subsingleton (Hn (zr D (e + 1) 1) 3))

omit [IsAlgClosure F Ω] in
theorem nonempty_S : Nonempty D.S := by
  have hu : ¬ IsUnit ((l : ℕ) : 𝓞 F) := fun h => by
    have h1 := h.map (Algebra.norm ℤ)
    rw [← map_natCast (algebraMap ℤ (𝓞 F)), Algebra.norm_algebraMap,
      isUnit_pow_iff (by rw [RingOfIntegers.rank]; exact Module.finrank_pos.ne'), Int.isUnit_iff_natAbs_eq,
      Int.natAbs_natCast] at h1
    exact (Fact.out : l.Prime).one_lt.ne' h1
  obtain ⟨m, hm, hl⟩ := Ideal.exists_le_maximal (Ideal.span {((l : ℕ) : 𝓞 F)})
    (by rwa [Ne, Ideal.span_singleton_eq_top])
  have hl' := hl (Ideal.mem_span_singleton_self _)
  have h0 : m ≠ ⊥ := fun h => by
    rw [h, Ideal.mem_bot] at hl'
    exact (Fact.out : l.Prime).ne_zero (Nat.cast_eq_zero.1 hl')
  exact ⟨⟨⟨m, hm.isPrime, h0⟩, (mem_above D _).2 hl'⟩⟩

include hF hT in

theorem exists_kill_pi (he : e ≠ 0) : ∃ m : ℕ,
    ∀ p : LocalIntegralH2 D e, (l : ℤ_[l]) ^ m • p = 0 := by
  obtain ⟨c, hc⟩ := exists_kill_localTwistInvariants D he
  obtain ⟨ι, -, h2, -⟩ := exists_iota D.chi e c
  have hart : ∀ v : D.S, IsArtinian ℤ_[l] (H2 ((zlTw D (e + 1)).comp (locFam D.S D.A v))) :=
    fun v => by
      have : Finite (H0 ((qzTw D e).comp (locFam D.S D.A v))) :=
        ((Set.finite_range ι).subset fun a ha => (h2 a).1 (hc v a ha)).to_subtype
      have h := local_tate_duality_h2_limit hF hT D e v
      have h' : Module.length ℤ_[l] (H0 ((qzTw D e).comp (locFam D.S D.A v))) ≠ ⊤ :=
        Module.length_ne_top
      rw [← h, Module.length_ne_top_iff, isFiniteLength_iff_isNoetherian_isArtinian] at h'
      exact h'.2
  have := finite_pi D e hF hT
  obtain ⟨m, hm⟩ := IsArtinian.monotone_stabilizes (R := ℤ_[l])
    (M := LocalIntegralH2 D e)
    ⟨fun r => OrderDual.toDual (lpow l _ r), fun r s h => lpow_anti _ h⟩
  refine ⟨m, fun p => lpow_sep (l := l) _ _ fun r => ?_⟩
  have hp : (l : ℤ_[l]) ^ m • p ∈ lpow l _ m := ⟨p, rfl⟩
  rcases le_total m r with h | h
  · exact (OrderDual.toDual.injective (hm r h)).le hp
  · exact lpow_anti _ h hp

include hF hT hN hS h3 in
private theorem eventually_saturated_and_torsion_coboundary : ∃ c : ℕ, ∀ r, c ≤ r →
    (∀ x p, localH2 D e x = (l : ℤ_[l]) ^ r • p →
      ∃ x', localH2 D e x = (l : ℤ_[l]) ^ r • localH2 D e x') ∧
    ∀ a : QZ l, (∀ v, ∃ b : QZ l, (l : ℤ_[l]) ^ r • b = 0 ∧ ∀ g,
      qzTw D e (locFam D.S D.A v g) a - a = qzTw D e (locFam D.S D.A v g) b - b) →
      ∃ b : QZ l, (l : ℤ_[l]) ^ r • b = 0 ∧ ∀ g, qzTw D e g a - a = qzTw D e g b - b := by
  letI := finite_pi D e hF hT
  choose ι h1 h2 h4 using exists_iota D.chi e
  rcases eq_or_ne e 0 with he | he
  · have htr : ∀ g a, qzTw D e g a = a := fun g a => by simp [qzTw, he]
    have htf := GlobalTheory.padicInt_torsionFree_of_card_quotient_pow l (IntegralH2Cokernel D e) fun r hr => by
      have hH : H0 (zd D (e + 1) r) = ⊤ :=
        eq_top_iff.2 fun n _ g => h1 r ((h4 r g n).trans (htr g _))
      rw [card_cok D e hF hT hN hS h3 r hr, hH, Nat.card_congr Submodule.topEquiv.toEquiv]
      exact (GlobalTheory.ZModDual.card_dual_eq (l ^ r) (ZMod (l ^ r))).trans (Nat.card_zmod _)
    refine ⟨0, fun r _ => ⟨fun x p h => ?_, fun a _ => ⟨0, smul_zero _, fun g => ?_⟩⟩⟩
    · obtain ⟨x', hx'⟩ := (Submodule.Quotient.mk_eq_zero _).1 (htf r (Submodule.Quotient.mk p) (by
        rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]; exact ⟨x, h⟩))
      exact ⟨x', by rw [hx', h]⟩
    · rw [htr, htr, sub_self, sub_self]
  · obtain ⟨c, hc⟩ := exists_kill_localTwistInvariants D he
    obtain ⟨m, hm⟩ := exists_kill_pi D e hF hT he
    refine ⟨c + m, fun r hr => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
    refine ⟨fun x p h => ⟨0, ?_⟩, fun a ha => ⟨a, ?_, fun _ => rfl⟩⟩
    · rw [h, map_zero, smul_zero, ← add_assoc, pow_add, mul_smul, hm, smul_zero]
    · obtain ⟨v⟩ := nonempty_S D
      obtain ⟨b, hb, hab⟩ := ha v
      have h0 := hc v (a - b) fun g => by
        rw [map_sub, sub_eq_sub_iff_sub_eq_sub]; exact hab g
      have h5 : (l : ℤ_[l]) ^ (k + (c + m)) • (a - b) = 0 := by
        rw [add_comm c m, ← add_assoc, pow_add, mul_smul, h0, smul_zero]
      rwa [smul_sub, hb, sub_zero] at h5

include hF hT hN hS h3 in
theorem ptShaAt : PTShaAt D e := by
  intro _
  have hX := (global_lim D e hF hT hS h3).1
  have hP := finite_pi D e hF hT
  have hgal : IsGalois F Ω := IsAlgClosure.isGalois F Ω
  choose ι h1 h2 h4 using exists_iota D.chi e
  obtain ⟨P, hm, hu, hc⟩ := GlobalTheory.sha1_exhausted_by_torsion_levels l _ D.S _ (locFam D.S D.A) (continuous_locFam D.S D.A)
    (QZ l) (qzTw D e) (GlobalTheory.qz_torsion_zmod_embedding l).1
  obtain ⟨c, key⟩ := eventually_saturated_and_torsion_coboundary D e hF hT hN hS h3
  have hker : Sha2Zl D e = LinearMap.ker (localH2 D e) := by rw [localH2, LinearMap.ker_pi]; rfl
  rw [hker]
  refine GlobalTheory.padicInt_length_eq_of_card_quotient_eq_card_submodule l _ _ (fun r => (lpow l _ r).comap (LinearMap.ker (localH2 D e)).subtype) P
    (c + 1) (fun r s h => Submodule.comap_mono (lpow_anti _ h))
    (fun x hx => Subtype.ext (lpow_sep (l := l) _ _ hx)) hm hu fun r hr => ?_
  obtain ⟨k1, k2⟩ := key r (by omega)
  obtain ⟨⟨f1, -, -, f2⟩, -⟩ := hS r (by omega)
  have e1 := hc r _ _ (zd D (e + 1) r) (ι r) (h1 r) (h2 r) (h4 r) k2
  refine ⟨Nat.finite_of_card_ne_zero (e1.trans_ne Nat.card_pos.ne'), ?_⟩
  refine ((cok_ker D e hF hT hS h3 r).2 k1).trans (Eq.trans ?_ (e1.trans f2).symm)
  change Nat.card (LinearMap.ker (loc2 D.S D.A (zr D (e + 1) r))) = _
  rw [loc2, LinearMap.ker_pi]
  rfl


theorem finite_level (hP : PoitouTateDuality) (hc : PTCase F l) (r : ℕ) (hr : 0 < r) :
    (∃ j, NineTermExact D.S D.A (redChar D.chi r) j (zr D (e + 1) r) (contAction_zr D (e + 1) r)) ∧
    ShaDual D.S D.A (redChar D.chi r) (zr D (e + 1) r) ∧ Subsingleton (Hn (zr D (e + 1) r) 3) := by
  obtain ⟨ζ, hζ⟩ := exists_primitiveRoot_pow F Ω l r
  obtain ⟨inv, -, h⟩ := hP F Ω l r (hc.imp id fun h => (NumberField.nrRealPlaces_eq_zero_iff).1 h)
    hr ζ hζ
  obtain ⟨a, b, c⟩ := h D.S (fun v hv => (mem_above D v).2 hv) D.A D.hA _ (redChar_chi D r) _ _
    (contAction_zr D (e + 1) r)
  exact ⟨⟨_, a⟩, b, c 3 le_rfl⟩

end GlobalTheory.TateLimit

#print axioms GlobalTheory.TateLimit.ptShaAt

#print axioms GlobalTheory.TateLimit.finite_level

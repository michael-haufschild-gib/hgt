import GaloisForLFunctions.WindowedLandauTheory.Development.AbelianVarietyTheory.Definitions.EtaleCohomology.EtaleQuotientScalarExtension
import GaloisForLFunctions.WindowedLandauTheory.Development.AbelianVarietyTheory.Definitions.EtaleCohomology.EtaleLocalDivisibility

/-! Bounded-below acyclic complexes of locally divisible coefficient
sheaves remain acyclic after reduction of the coefficient modulus.
The local lift in each degree uses the complementary factor one degree below. -/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

namespace GlobalTheory.EtC

variable {R : Type} [CommRing R]

private theorem res_nsmul {F : Shv R} {V U : Scheme.{0}} (g : V ⟶ U) (n : ℕ) (s : Sec F U) :
    Sec.res g (n • s) = n • Sec.res g s :=
  map_nsmul ((F.obj.map g.op).hom) n s

private theorem res_sub {F : Shv R} {V U : Scheme.{0}} (g : V ⟶ U) (s t : Sec F U) :
    Sec.res g (s - t) = Sec.res g s - Sec.res g t :=
  map_sub ((F.obj.map g.op).hom) s t

private theorem map_nsmul_sec {F G : Shv R} (f : F ⟶ G) {U : Scheme.{0}} (n : ℕ) (s : Sec F U) :
    Sec.map f (n • s) = n • Sec.map f s :=
  map_nsmul (f.hom.app (op U)).hom n s

private theorem map_add_sec {F G : Shv R} (f : F ⟶ G) {U : Scheme.{0}} (s t : Sec F U) :
    Sec.map f (s + t) = Sec.map f s + Sec.map f t :=
  map_add (f.hom.app (op U)).hom s t

private theorem map_zero_sec {F G : Shv R} (f : F ⟶ G) {U : Scheme.{0}} :
    Sec.map f (0 : Sec F U) = 0 :=
  map_zero (f.hom.app (op U)).hom

private theorem map_d_d (K : Cx R) (i j k : ℤ) {U : Scheme.{0}} (w : Sec (K.X i) U) :
    Sec.map (K.d j k) (Sec.map (K.d i j) w) = 0 := by
  change Sec.map (K.d i j ≫ K.d j k) w = 0
  rw [K.d_comp_d i j k]
  rfl

private theorem nsmul_modulus (q : ℕ) {F : Shv (ZMod q)} {U : Scheme.{0}} (z : Sec F U) : q • z = 0 := by
  rw [← Nat.cast_smul_eq_nsmul (ULift.{1} (ZMod q))]
  rw [show (q : ULift.{1} (ZMod q)) = 0 from ULift.ext _ _ (by simp), zero_smul]

private def LocalBoundaryMod (K : Cx R) (r : ℕ) (i : ℤ) : Prop :=
  ∀ (h j : ℤ), h + 1 = i → i + 1 = j → ∀ (U : Scheme.{0}) (x : Sec (K.X i) U),
    (Loc U fun V g => ∃ y : Sec (K.X j) V, Sec.map (K.d i j) (Sec.res g x) = r • y) →
    Loc U fun V g => ∃ (u : Sec (K.X h) V) (y : Sec (K.X i) V),
      Sec.res g x = Sec.map (K.d h i) u + r • y

private theorem localBoundaryMod_succ {Q : ℕ} (K : Cx (ZMod Q)) (r s : ℕ)
    (hrs : r * s = Q) (hdiv : ∀ n, LocallyDivisible (K.X n) r s)
    (hK : K.Acyclic) (i : ℤ) (ih : LocalBoundaryMod K s (i - 1)) :
    LocalBoundaryMod K r i := by
  intro h j hh hj U x hL
  obtain rfl : h = i - 1 := by omega
  subst j
  refine hL.bind fun V g ⟨y, hy⟩ => ?_
  have hcocycle : Sec.map (K.d i (i + 1)) (s • Sec.res g x) = 0 := by
    rw [map_nsmul_sec, hy, smul_smul, mul_comm, hrs, nsmul_modulus]
  have hex := (K.exactAt_iff' (i - 1) i (i + 1) (by simp) (by simp)).mp (hK i)
  refine ((exact_iff_locally_lifts _).mp hex V _ hcocycle).bind fun W k ⟨c, hc⟩ => ?_
  change Sec.map (K.d (i - 1) i) c =
    Sec.res (F := K.X i) k (s • Sec.res g x) at hc
  rw [res_nsmul] at hc
  have hprev := ih (i - 1 - 1) i (by omega) (by omega) W c
    (Loc.of_forall fun Z l => ⟨Sec.res l (Sec.res k (Sec.res g x)), by
      rw [Sec.map_res, hc, res_nsmul]⟩)
  refine hprev.bind fun Z l ⟨w, v, hw⟩ => ?_
  have hz : s • (Sec.res l (Sec.res k (Sec.res g x)) - Sec.map (K.d (i - 1) i) v) = 0 := by
    rw [smul_sub, ← res_nsmul, ← hc, ← Sec.map_res, hw, map_add_sec, map_nsmul_sec,
      map_d_d, zero_add, sub_self]
  refine (hdiv i Z _ hz).imp fun Z' j ⟨v', hv'⟩ => ⟨Sec.res j v, v', ?_⟩
  rw [res_sub, ← Sec.map_res, sub_eq_iff_eq_add] at hv'
  simpa only [Sec.res_comp, add_comm] using hv'

private theorem localBoundaryMod_of_boundedBelow {Q : ℕ} (K : Cx (ZMod Q)) (q e : ℕ)
    (hqe : q * e = Q) (a : ℤ) [K.IsStrictlyGE a]
    (hq : ∀ n, LocallyDivisible (K.X n) q e)
    (he : ∀ n, LocallyDivisible (K.X n) e q)
    (hK : K.Acyclic) (n : ℤ) : LocalBoundaryMod K q n := by
  have base (r : ℕ) (i : ℤ) (hi : i < a) : LocalBoundaryMod K r i := by
    intro h j _ _ U x _
    have hZ : Limits.IsZero (K.X i) := K.isZero_of_isStrictlyGE a i hi
    have hid : 𝟙 (K.X i) = 0 := hZ.eq_of_src _ _
    have hz (V : Scheme.{0}) (z : Sec (K.X i) V) : z = 0 := by
      change Sec.map (𝟙 (K.X i)) z = 0
      rw [hid]
      rfl
    exact Loc.of_forall fun V g => ⟨0, 0, by rw [hz V (Sec.res g x), map_zero_sec, smul_zero, add_zero]⟩
  have step : ∀ k : ℕ, ∀ i : ℤ, i < a + k → LocalBoundaryMod K q i ∧ LocalBoundaryMod K e i := by
    intro k
    induction k with
    | zero => intro i hi; exact ⟨base q i (by simpa using hi), base e i (by simpa using hi)⟩
    | succ k ih =>
      intro i hi
      obtain ⟨h1, h2⟩ := ih (i - 1) (by push_cast at hi; omega)
      exact ⟨localBoundaryMod_succ K q e hqe hq hK i h2,
        localBoundaryMod_succ K e q ((mul_comm e q).trans hqe) he hK i h1⟩
  exact (step (n - a + 1).toNat n (by omega)).1

theorem acyclic_extendScalars_zmod {Q q : ℕ} [NeZero Q] (hq : q ∣ Q) (K : Cx (ZMod Q))
    (a : ℤ) [K.IsStrictlyGE a]
    (hdiv : ∀ n, LocallyDivisible (K.X n) q (Q / q))
    (hdiv' : ∀ n, LocallyDivisible (K.X n) (Q / q) q)
    (hK : K.Acyclic) : (extCx (ZMod.castHom hq (ZMod q)) K).Acyclic := by
  let φ := ZMod.castHom hq (ZMod q)
  let L := extCx φ K
  have hqe : q * (Q / q) = Q := Nat.mul_div_cancel' hq
  have hloc := localBoundaryMod_of_boundedBelow K q (Q / q) hqe a hdiv hdiv' hK
  intro n
  rw [L.exactAt_iff' (n - 1) n (n + 1) (by simp) (by simp), exact_iff_locally_lifts]
  change ∀ (U : Scheme.{0}) (z : Sec ((extSh φ).obj (K.X n)) U),
    Sec.map ((extSh φ).map (K.d n (n + 1))) z = 0 →
    Loc U fun V g => ∃ b : Sec ((extSh φ).obj (K.X (n - 1))) V,
      Sec.map ((extSh φ).map (K.d (n - 1) n)) b = Sec.res g z
  intro U z hz
  change Sec.map ((extSh φ).map (K.d n (n + 1))) z = 0 at hz
  refine (extSh_sec_locally_surjective hq (K.X n) U z).bind fun V g ⟨x, hx⟩ => ?_
  have hdx : extSh.sec φ (K.X (n + 1)) V (Sec.map (K.d n (n + 1)) x) = 0 := by
    rw [← extSh.sec_map, hx, Sec.map_res, hz]
    exact map_zero (((extSh φ).obj (K.X (n + 1))).obj.map g.op).hom
  have hlocal : Loc V fun W k => ∃ y : Sec (K.X (n + 1)) W,
      Sec.map (K.d n (n + 1)) (Sec.res k x) = q • y :=
    (extSh_sec_eq_zero_loc hq (K.X (n + 1)) V _ hdx).imp fun W k ⟨y, hy⟩ =>
      ⟨y, (Sec.map_res (K.d n (n + 1)) k x).trans hy⟩
  refine (hloc n (n - 1) (n + 1) (by omega) rfl V x hlocal).imp fun W k ⟨b, y, hy⟩ => ?_
  refine ⟨extSh.sec φ (K.X (n - 1)) W b, ?_⟩
  change Sec.map ((extSh φ).map (K.d (n - 1) n)) (extSh.sec φ (K.X (n - 1)) W b) =
    Sec.res (k ≫ g) z
  rw [extSh.sec_map, Sec.res_comp, ← hx, extSh.sec_res, hy, map_add, map_nsmul, nsmul_modulus, add_zero]

end GlobalTheory.EtC

#print axioms GlobalTheory.EtC.acyclic_extendScalars_zmod

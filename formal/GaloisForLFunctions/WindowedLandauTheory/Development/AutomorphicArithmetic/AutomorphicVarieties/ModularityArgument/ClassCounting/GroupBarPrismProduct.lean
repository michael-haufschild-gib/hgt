import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.ModularityArgument.ClassCounting.HomogeneousPrismHomotopy

/-! A degree-two homotopy compares the prism for consecutive right translations with the sum of their prisms. -/

noncomputable section

namespace UpperTheory.V.ZK

variable (A : Type) [CommRing A] {G : Type} [Group G]

private def mulPrism (k k' : G) : ∀ n : ℕ, Ch A G n →ₗ[A] Ch A G (n + 2)
  | 0 => 0
  | n + 1 => Finsupp.linearCombination A fun x =>
      cone A (x 0) (n + 2)
        (hprism A (· * k') (n + 1) (hmap A (· * k) (n + 1) (Finsupp.single x 1)) +
          mulPrism k k' n (Finsupp.single (Fin.tail x) 1))

private theorem mulPrism_cone (k k' a : G) (n : ℕ) (y : Ch A G n) :
    mulPrism A k k' (n + 1) (cone A a n y) =
      cone A a (n + 2)
        (hprism A (· * k') (n + 1) (hmap A (· * k) (n + 1) (cone A a n y)) +
          mulPrism A k k' n y) := by
  let L := (mulPrism A k k' (n + 1)).comp (cone A a n)
  let R := (cone A a (n + 2)).comp
    (((hprism A (· * k') (n + 1)).comp (hmap A (· * k) (n + 1))).comp (cone A a n) +
      mulPrism A k k' n)
  change L y = R y
  refine ch_ext A (fun x => ?_) y
  simp only [L, R, LinearMap.comp_apply, LinearMap.add_apply, cone_single, mulPrism,
    Finsupp.linearCombination_single, one_smul, Fin.cons_zero, Fin.tail_cons]

private theorem hmap_right_mul (k k' : G) (n : ℕ) (y : Ch A G n) :
    hmap A (· * k') n (hmap A (· * k) n y) = hmap A (· * (k * k')) n y := by
  refine ch_ext A (f := (hmap A (· * k') n).comp (hmap A (· * k) n))
    (g := hmap A (· * (k * k')) n) (fun x => ?_) y
  simp only [LinearMap.comp_apply, hmap_single, mul_assoc]

private theorem hprism_cone_right (k a : G) (n : ℕ) (y : Ch A G n) :
    hprism A (· * k) (n + 1) (cone A a n y) =
      cone A a (n + 1) (hmap A (· * k) (n + 1) (cone A a n y) - hprism A (· * k) n y) := by
  rw [hprism_cone, hmap_cone, map_sub]

private theorem hbd_mulPrism (k k' : G) (n : ℕ) (y : Ch A G (n + 1)) :
    hbd A G (n + 2) (mulPrism A k k' (n + 1) y) =
      mulPrism A k k' n (hbd A G n y) -
        (hprism A (· * (k * k')) (n + 1) y - hprism A (· * k) (n + 1) y -
          hprism A (· * k') (n + 1) (hmap A (· * k) (n + 1) y)) := by
  induction n with
  | zero =>
    let L := (hbd A G 2).comp (mulPrism A k k' 1)
    let R := (mulPrism A k k' 0).comp (hbd A G 0) -
      (hprism A (· * (k * k')) 1 - hprism A (· * k) 1 -
        (hprism A (· * k') 1).comp (hmap A (· * k) 1))
    change L y = R y
    refine ch_ext A (fun x => ?_) y
    have hx : Finsupp.single x (1 : A) = cone A (x 0) 0 (Finsupp.single (Fin.tail x) 1) := by simp
    simp only [L, R, LinearMap.comp_apply, LinearMap.sub_apply]
    rw [hx]
    have hp := eq_sub_of_add_eq
      (hbd_hprism A (· * k') 0 (hmap A (· * k) 1
        (cone A (x 0) 0 (Finsupp.single (Fin.tail x) 1))))
    simp only [hprism_zero, sub_zero, hmap_right_mul] at hp
    simp only [mulPrism_cone, mulPrism.eq_1, LinearMap.zero_apply, add_zero, hbd_cone,
      hp, map_sub, hprism_cone_right, hprism_zero, sub_zero]
    abel
  | succ n ih =>
    let L := (hbd A G (n + 3)).comp (mulPrism A k k' (n + 2))
    let R := (mulPrism A k k' (n + 1)).comp (hbd A G (n + 1)) -
      (hprism A (· * (k * k')) (n + 2) - hprism A (· * k) (n + 2) -
        (hprism A (· * k') (n + 2)).comp (hmap A (· * k) (n + 2)))
    change L y = R y
    refine ch_ext A (fun x => ?_) y
    have hx : Finsupp.single x (1 : A) = cone A (x 0) (n + 1)
        (Finsupp.single (Fin.tail x) 1) := by simp
    simp only [L, R, LinearMap.comp_apply, LinearMap.sub_apply]
    rw [hx]
    generalize Finsupp.single (Fin.tail x) (1 : A) = z
    have hp := eq_sub_of_add_eq
      (hbd_hprism A (· * k') (n + 1) (hmap A (· * k) (n + 2) (cone A (x 0) (n + 1) z)))
    simp only [mulPrism_cone, hbd_cone, map_add, map_sub, hp, hmap_right_mul, hbd_hmap,
      hprism_cone_right, ih]
    abel

private theorem hprism_left_mul (a k : G) (n : ℕ) (y : Ch A G n) :
    hprism A (· * k) n (hmap A (a * ·) n y) = hmap A (a * ·) (n + 1) (hprism A (· * k) n y) := by
  refine ch_ext A (f := (hprism A (· * k) n).comp (hmap A (a * ·) n))
    (g := (hmap A (a * ·) (n + 1)).comp (hprism A (· * k) n)) (fun x => ?_) y
  simp only [LinearMap.comp_apply, hmap_single, hprism_single, one_smul, map_sum, map_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 2
  funext j
  simp only [pv]
  split_ifs <;> simp [mul_assoc]

private theorem hmap_mul_comm (a k : G) (n : ℕ) (y : Ch A G n) :
    hmap A (· * k) n (hmap A (a * ·) n y) = hmap A (a * ·) n (hmap A (· * k) n y) := by
  refine ch_ext A (f := (hmap A (· * k) n).comp (hmap A (a * ·) n))
    (g := (hmap A (a * ·) n).comp (hmap A (· * k) n)) (fun x => ?_) y
  simp only [LinearMap.comp_apply, hmap_single, mul_assoc]

private theorem mulPrism_left_mul (a k k' : G) (n : ℕ) (y : Ch A G n) :
    mulPrism A k k' n (hmap A (a * ·) n y) =
      hmap A (a * ·) (n + 2) (mulPrism A k k' n y) := by
  induction n with
  | zero => simp [mulPrism]
  | succ n ih =>
    refine ch_ext A (f := (mulPrism A k k' (n + 1)).comp (hmap A (a * ·) (n + 1)))
      (g := (hmap A (a * ·) (n + 3)).comp (mulPrism A k k' (n + 1))) (fun x => ?_) y
    have hx : Finsupp.single x (1 : A) = cone A (x 0) n (Finsupp.single (Fin.tail x) 1) := by simp
    simp only [LinearMap.comp_apply]
    rw [hx]
    generalize Finsupp.single (Fin.tail x) (1 : A) = z
    have h := hmap_cone A (a * ·) (x 0) n z
    rw [h, mulPrism_cone, ← h, hmap_mul_comm, hprism_left_mul, ih,
      ← map_add, ← hmap_cone, mulPrism_cone]

private theorem toInh_left_mul (a : G) (n : ℕ) (y : Ch A G (n + 1)) :
    toInh A G n (hmap A (a * ·) (n + 1) y) = toInh A G n y := by
  refine ch_ext A (f := (toInh A G n).comp (hmap A (a * ·) (n + 1))) (g := toInh A G n)
    (fun x => ?_) y
  simp only [LinearMap.comp_apply, hmap_single, toInh_single, mul_inv_rev, inv_mul_cancel_left,
    mul_assoc]

private def toHom (n : ℕ) : Ch A G n →ₗ[A] Ch A G (n + 1) :=
  Finsupp.lmapDomain A A Fin.partialProd

private theorem toInh_toHom (n : ℕ) (z : Ch A G n) : toInh A G n (toHom A n z) = z := by
  refine ch_ext A (f := (toInh A G n).comp (toHom A n)) (g := LinearMap.id) (fun x => ?_) z
  simp only [LinearMap.comp_apply, LinearMap.id_apply, toHom, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single, toInh_partialProd]

private theorem mulPrism_toHom (k k' : G) (n : ℕ) (y : Ch A G (n + 1)) :
    toInh A G (n + 2) (mulPrism A k k' (n + 1) (toHom A n (toInh A G n y))) =
      toInh A G (n + 2) (mulPrism A k k' (n + 1) y) := by
  refine ch_ext A
    (f := ((toInh A G (n + 2)).comp (mulPrism A k k' (n + 1))).comp
      ((toHom A n).comp (toInh A G n)))
    (g := (toInh A G (n + 2)).comp (mulPrism A k k' (n + 1))) (fun x => ?_) y
  have hx : toHom A n (toInh A G n (Finsupp.single x 1)) =
      hmap A ((x 0)⁻¹ * ·) (n + 1) (Finsupp.single x 1) := by
    simp only [toInh_single, hmap_single, toHom, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_single]
    congr 1
    funext i
    have hi := congrFun (Fin.partialProd_left_inv x) i
    simp only [Pi.smul_apply, smul_eq_mul] at hi
    exact eq_inv_mul_iff_mul_eq.mpr hi
  simp only [LinearMap.comp_apply, hx, mulPrism_left_mul, toInh_left_mul]

/-- On cycles the prism for a product differs from the sum of successive prisms by a boundary. -/
theorem sPrismMul : SPrismMul := by
  intro A _ G _ k k' m z hz
  let y := toHom A (m + 1) z
  have hy : toInh A G (m + 1) y = z := toInh_toHom A (m + 1) z
  have hdy : toInh A G m (hbd A G (m + 1) y) = 0 := by
    rw [← bd_toInh, hy]
    exact hz
  have hd : toInh A G (m + 2) (mulPrism A k k' (m + 1) (hbd A G (m + 1) y)) = 0 := by
    rw [← mulPrism_toHom, hdy, map_zero, map_zero, map_zero]
  refine LinearMap.mem_range.mpr ⟨-toInh A G (m + 3) (mulPrism A k k' (m + 2) y), ?_⟩
  rw [map_neg, bd_toInh, hbd_mulPrism, map_sub, hd, zero_sub, neg_neg, map_sub, map_sub,
    ← prism_toInh, ← prism_toInh, ← prism_toInh, ← conj_toInh, hy]

end UpperTheory.V.ZK

end

#print axioms UpperTheory.V.ZK.sPrismMul

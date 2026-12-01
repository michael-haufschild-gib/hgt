import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.HerbrandQuotientCardinality

/-! A short exact sequence of two-periodic complexes induces a cyclic exact sequence on cohomology. -/

namespace GroundTheory.GroupCoh

section Maps

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

def kerMap {fA : A →+ A} {fB : B →+ B} (i : A →+ B) (hf : ∀ a, i (fA a) = fB (i a)) :
    fA.ker →+ fB.ker :=
  (i.comp fA.ker.subtype).codRestrict fB.ker fun a => by
    rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, AddSubgroup.coe_subtype, ← hf,
      AddMonoidHom.mem_ker.1 a.2, map_zero]

@[simp]
theorem kerMap_apply {fA : A →+ A} {fB : B →+ B} (i : A →+ B) (hf : ∀ a, i (fA a) = fB (i a))
    (a : fA.ker) : (kerMap i hf a : B) = i a :=
  rfl

def KerModRange.map {fA gA : A →+ A} {fB gB : B →+ B} (i : A →+ B)
    (hf : ∀ a, i (fA a) = fB (i a)) (hg : ∀ a, i (gA a) = gB (i a)) :
    KerModRange fA gA →+ KerModRange fB gB :=
  QuotientAddGroup.map _ _ (kerMap i hf) fun a ha => by
    rw [AddSubgroup.mem_comap, AddSubgroup.mem_addSubgroupOf, kerMap_apply]
    rw [AddSubgroup.mem_addSubgroupOf] at ha
    obtain ⟨x, hx⟩ := AddMonoidHom.mem_range.1 ha
    exact AddMonoidHom.mem_range.2 ⟨i x, by rw [← hg, hx]⟩

theorem KerModRange.map_mk {fA gA : A →+ A} {fB gB : B →+ B} (i : A →+ B)
    (hf : ∀ a, i (fA a) = fB (i a)) (hg : ∀ a, i (gA a) = gB (i a)) (a : fA.ker) :
    KerModRange.map i hf hg (QuotientAddGroup.mk a : KerModRange fA gA) =
      (QuotientAddGroup.mk (kerMap i hf a) : KerModRange fB gB) :=
  rfl

end Maps

section Hexagon

variable {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  {fA gA : A →+ A} {fB gB : B →+ B} {fC gC : C →+ C} {i : A →+ B} {p : B →+ C}

theorem KerModRange.ker_map_eq_range_map (hi : Function.Injective i)
    (hp : Function.Surjective p) (hex : Function.Exact i p)
    (hfi : ∀ a, i (fA a) = fB (i a)) (hgi : ∀ a, i (gA a) = gB (i a))
    (hfp : ∀ b, p (fB b) = fC (p b)) (hgp : ∀ b, p (gB b) = gC (p b))
    (hfgB : ∀ b, fB (gB b) = 0) :
    (KerModRange.map p hfp hgp).ker = (KerModRange.map i hfi hgi).range := by
  ext x
  induction x using QuotientAddGroup.induction_on with
  | H z =>
  obtain ⟨b, hb⟩ := z
  rw [AddMonoidHom.mem_ker, KerModRange.map_mk, KerModRange.mk_eq_zero_iff, kerMap_apply,
    AddMonoidHom.mem_range]
  constructor
  · intro h
    obtain ⟨c, hc⟩ := AddMonoidHom.mem_range.1 h
    obtain ⟨b', rfl⟩ := hp c
    obtain ⟨a, ha⟩ : b - gB b' ∈ Set.range i :=
      (hex _).1 (by rw [map_sub, hgp, hc, sub_self])
    have hfa : fA a = 0 := hi (by
      rw [hfi, ha, map_sub, hfgB, AddMonoidHom.mem_ker.1 hb, sub_zero, map_zero])
    refine ⟨QuotientAddGroup.mk ⟨a, hfa⟩, ?_⟩
    rw [KerModRange.map_mk, KerModRange.mk_eq_mk_iff, kerMap_apply]
    exact AddMonoidHom.mem_range.2 ⟨-b', by rw [ha, map_neg]; abel⟩
  · rintro ⟨y, hy⟩
    induction y using QuotientAddGroup.induction_on with
    | H w =>
    obtain ⟨a, ha⟩ := w
    rw [KerModRange.map_mk, KerModRange.mk_eq_mk_iff, kerMap_apply] at hy
    obtain ⟨b'', hb''⟩ := AddMonoidHom.mem_range.1 hy
    have hpa : p (i a) = 0 := (hex _).2 ⟨a, rfl⟩
    refine AddMonoidHom.mem_range.2 ⟨-p b'', ?_⟩
    have : b = i a - gB b'' := by rw [hb'']; abel
    show gC (-p b'') = p b
    rw [this, map_sub, hpa, hgp, map_neg, zero_sub]

def connDomain (fB : B →+ B) (i : A →+ B) : AddSubgroup B :=
  i.range.comap fB

theorem connDomain_mem_ker (hex : Function.Exact i p) (hfp : ∀ b, p (fB b) = fC (p b))
    (s : connDomain fB i) : p s ∈ fC.ker := by
  have : p (fB s) = 0 := (hex _).2 (AddMonoidHom.mem_range.1 (AddSubgroup.mem_comap.1 s.2))
  rw [AddMonoidHom.mem_ker, ← hfp, this]

def connLeft (hex : Function.Exact i p) (hfp : ∀ b, p (fB b) = fC (p b)) :
    connDomain fB i →+ KerModRange fC gC :=
  (QuotientAddGroup.mk' _).comp <|
    (p.comp (connDomain fB i).subtype).codRestrict fC.ker (connDomain_mem_ker hex hfp)

theorem connLeft_apply (hex : Function.Exact i p) (hfp : ∀ b, p (fB b) = fC (p b))
    (s : connDomain fB i) :
    (connLeft hex hfp s : KerModRange fC gC) =
      QuotientAddGroup.mk (⟨p s, connDomain_mem_ker hex hfp s⟩ : fC.ker) :=
  rfl

noncomputable def connInv (hi : Function.Injective i) : connDomain fB i →+ A :=
  (AddMonoidHom.ofInjective hi).symm.toAddMonoidHom.comp <|
    (fB.comp (connDomain fB i).subtype).codRestrict i.range fun s => s.2

theorem apply_connInv (hi : Function.Injective i) (s : connDomain fB i) :
    i (connInv hi s) = fB s :=
  AddMonoidHom.apply_ofInjective_symm hi _

theorem connInv_mem_ker (hi : Function.Injective i) (hgi : ∀ a, i (gA a) = gB (i a))
    (hgfB : ∀ b, gB (fB b) = 0) (s : connDomain fB i) : connInv hi s ∈ gA.ker := by
  rw [AddMonoidHom.mem_ker]
  apply hi
  rw [hgi, apply_connInv, hgfB, map_zero]

noncomputable def connRight (hi : Function.Injective i) (hgi : ∀ a, i (gA a) = gB (i a))
    (hgfB : ∀ b, gB (fB b) = 0) : connDomain fB i →+ KerModRange gA fA :=
  (QuotientAddGroup.mk' _).comp <| (connInv hi).codRestrict gA.ker (connInv_mem_ker hi hgi hgfB)

theorem connRight_apply (hi : Function.Injective i) (hgi : ∀ a, i (gA a) = gB (i a))
    (hgfB : ∀ b, gB (fB b) = 0) (s : connDomain fB i) :
    (connRight hi hgi hgfB s : KerModRange gA fA) =
      QuotientAddGroup.mk (⟨connInv hi s, connInv_mem_ker hi hgi hgfB s⟩ : gA.ker) :=
  rfl

theorem connLeft_surjective (hp : Function.Surjective p) (hex : Function.Exact i p)
    (hfp : ∀ b, p (fB b) = fC (p b)) :
    Function.Surjective (connLeft hex hfp : connDomain fB i →+ KerModRange fC gC) := by
  intro y
  induction y using QuotientAddGroup.induction_on with
  | H z =>
  obtain ⟨c, hc⟩ := z
  obtain ⟨b, rfl⟩ := hp c
  have hb : b ∈ connDomain fB i :=
    AddSubgroup.mem_comap.2 (AddMonoidHom.mem_range.2
      ((hex _).1 (by rw [hfp]; exact AddMonoidHom.mem_ker.1 hc)))
  exact ⟨⟨b, hb⟩, rfl⟩

theorem ker_connLeft_le (hi : Function.Injective i) (hp : Function.Surjective p)
    (hex : Function.Exact i p) (hfi : ∀ a, i (fA a) = fB (i a))
    (hgi : ∀ a, i (gA a) = gB (i a)) (hfp : ∀ b, p (fB b) = fC (p b))
    (hgp : ∀ b, p (gB b) = gC (p b)) (hfgB : ∀ b, fB (gB b) = 0) (hgfB : ∀ b, gB (fB b) = 0) :
    (connLeft hex hfp : connDomain fB i →+ KerModRange fC gC).ker ≤
      (connRight hi hgi hgfB : connDomain fB i →+ KerModRange gA fA).ker := by
  intro s hs
  rw [AddMonoidHom.mem_ker, connLeft_apply, KerModRange.mk_eq_zero_iff] at hs
  rw [AddMonoidHom.mem_ker, connRight_apply, KerModRange.mk_eq_zero_iff]
  obtain ⟨c, hc⟩ := AddMonoidHom.mem_range.1 hs
  obtain ⟨b', rfl⟩ := hp c
  obtain ⟨a, ha⟩ : (s : B) - gB b' ∈ Set.range i :=
    (hex _).1 (by rw [map_sub, hgp, hc]; exact sub_self _)
  refine AddMonoidHom.mem_range.2 ⟨a, hi ?_⟩
  rw [hfi, ha, apply_connInv, map_sub, hfgB, sub_zero]

noncomputable def connecting (hi : Function.Injective i) (hp : Function.Surjective p)
    (hex : Function.Exact i p) (hfi : ∀ a, i (fA a) = fB (i a))
    (hgi : ∀ a, i (gA a) = gB (i a)) (hfp : ∀ b, p (fB b) = fC (p b))
    (hgp : ∀ b, p (gB b) = gC (p b)) (hfgB : ∀ b, fB (gB b) = 0) (hgfB : ∀ b, gB (fB b) = 0) :
    KerModRange fC gC →+ KerModRange gA fA :=
  (QuotientAddGroup.lift _ (connRight hi hgi hgfB : connDomain fB i →+ KerModRange gA fA)
      (ker_connLeft_le hi hp hex hfi hgi hfp hgp hfgB hgfB)).comp
    (QuotientAddGroup.quotientKerEquivOfSurjective _
      (connLeft_surjective hp hex hfp)).symm.toAddMonoidHom

theorem connecting_connLeft (hi : Function.Injective i) (hp : Function.Surjective p)
    (hex : Function.Exact i p) (hfi : ∀ a, i (fA a) = fB (i a))
    (hgi : ∀ a, i (gA a) = gB (i a)) (hfp : ∀ b, p (fB b) = fC (p b))
    (hgp : ∀ b, p (gB b) = gC (p b)) (hfgB : ∀ b, fB (gB b) = 0) (hgfB : ∀ b, gB (fB b) = 0)
    (s : connDomain fB i) :
    connecting hi hp hex hfi hgi hfp hgp hfgB hgfB (connLeft hex hfp s) =
      (connRight hi hgi hgfB s : KerModRange gA fA) := by
  have : (QuotientAddGroup.quotientKerEquivOfSurjective _
      (connLeft_surjective hp hex hfp)).symm (connLeft hex hfp s : KerModRange fC gC) =
      (QuotientAddGroup.mk s : connDomain fB i ⧸ (connLeft hex hfp :
        connDomain fB i →+ KerModRange fC gC).ker) :=
    (AddEquiv.symm_apply_eq _).2 rfl
  rw [connecting, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, this,
    QuotientAddGroup.lift_mk]

theorem ker_connecting (hi : Function.Injective i) (hp : Function.Surjective p)
    (hex : Function.Exact i p) (hfi : ∀ a, i (fA a) = fB (i a))
    (hgi : ∀ a, i (gA a) = gB (i a)) (hfp : ∀ b, p (fB b) = fC (p b))
    (hgp : ∀ b, p (gB b) = gC (p b)) (hfgB : ∀ b, fB (gB b) = 0) (hgfB : ∀ b, gB (fB b) = 0) :
    (connecting hi hp hex hfi hgi hfp hgp hfgB hgfB).ker = (KerModRange.map p hfp hgp).range := by
  ext y
  constructor
  · intro hy
    obtain ⟨s, rfl⟩ := connLeft_surjective hp hex hfp y
    rw [AddMonoidHom.mem_ker, connecting_connLeft, connRight_apply,
      KerModRange.mk_eq_zero_iff] at hy
    obtain ⟨a, ha⟩ := AddMonoidHom.mem_range.1 hy
    have hk : (s : B) - i a ∈ fB.ker := by
      rw [AddMonoidHom.mem_ker, map_sub, ← hfi, ha, apply_connInv, sub_self]
    refine ⟨QuotientAddGroup.mk ⟨_, hk⟩, ?_⟩
    rw [KerModRange.map_mk, connLeft_apply, KerModRange.mk_eq_mk_iff, kerMap_apply]
    have hpa : p (i a) = 0 := (hex _).2 ⟨a, rfl⟩
    rw [map_sub, hpa, sub_zero, sub_self]
    exact zero_mem _
  · rintro ⟨x, rfl⟩
    induction x using QuotientAddGroup.induction_on with
    | H z =>
    obtain ⟨b, hb⟩ := z
    have hb' : b ∈ connDomain fB i := by
      refine AddSubgroup.mem_comap.2 ?_
      rw [AddMonoidHom.mem_ker.1 hb]
      exact zero_mem _
    have h1 : KerModRange.map p hfp hgp (QuotientAddGroup.mk ⟨b, hb⟩ : KerModRange fB gB) =
        connLeft hex hfp ⟨b, hb'⟩ := rfl
    have h2 : connInv hi ⟨b, hb'⟩ = 0 :=
      hi (by rw [apply_connInv, map_zero]; exact AddMonoidHom.mem_ker.1 hb)
    rw [AddMonoidHom.mem_ker, h1, connecting_connLeft, connRight_apply,
      KerModRange.mk_eq_zero_iff]
    simp only [h2]
    exact zero_mem _

theorem range_connecting (hi : Function.Injective i) (hp : Function.Surjective p)
    (hex : Function.Exact i p) (hfi : ∀ a, i (fA a) = fB (i a))
    (hgi : ∀ a, i (gA a) = gB (i a)) (hfp : ∀ b, p (fB b) = fC (p b))
    (hgp : ∀ b, p (gB b) = gC (p b)) (hfgB : ∀ b, fB (gB b) = 0) (hgfB : ∀ b, gB (fB b) = 0) :
    (connecting hi hp hex hfi hgi hfp hgp hfgB hgfB).range = (KerModRange.map i hgi hfi).ker := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨s, rfl⟩ := connLeft_surjective hp hex hfp y
    rw [AddMonoidHom.mem_ker, connecting_connLeft, connRight_apply, KerModRange.map_mk,
      KerModRange.mk_eq_zero_iff, kerMap_apply, apply_connInv]
    exact AddMonoidHom.mem_range.2 ⟨s, rfl⟩
  · intro hx
    induction x using QuotientAddGroup.induction_on with
    | H z =>
    obtain ⟨a, ha⟩ := z
    rw [AddMonoidHom.mem_ker, KerModRange.map_mk, KerModRange.mk_eq_zero_iff,
      kerMap_apply] at hx
    obtain ⟨b, hb⟩ := AddMonoidHom.mem_range.1 hx
    have hb' : b ∈ connDomain fB i := by
      refine AddSubgroup.mem_comap.2 ?_
      rw [hb]
      exact AddMonoidHom.mem_range.2 ⟨a, rfl⟩
    refine ⟨connLeft hex hfp ⟨b, hb'⟩, ?_⟩
    rw [connecting_connLeft, connRight_apply]
    have : connInv hi ⟨b, hb'⟩ = a := hi (by rw [apply_connInv]; exact hb)
    congr 1
    exact Subtype.ext this

end Hexagon

end GroundTheory.GroupCoh

#print axioms GroundTheory.GroupCoh.range_connecting

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteGroups.Actions.StabilizerOrbitTransport
public import Nyll.AlgebraicCurves.Places.Ramification.GaloisPlaceFiber
public import Nyll.AlgebraicCurves.Places.Restriction.RestrictEq

/-! # Orbits of places above a boundary in a finite Galois extension -/

@[expose] public section

noncomputable section

namespace AlgebraicCurve.Place

variable {k E L : Type*} [Field k] [Field E] [Field L]
  [Algebra k E] [Algebra k L] [Algebra E L] [IsScalarTower k E L]
  [FiniteDimensional E L] [IsGalois E L]

/-- The native Galois action on the inverse image of a set of places. Applied
to the boundary at an intermediate field, these are the top cover's cusps. -/
def galoisPlacePreimage (S : Set (Place k E)) : SubMulAction Gal(L/E) (Place k L) where
  carrier := {w | w.restrict E ∈ S}
  smul_mem' := by
    intro σ w hw
    change (SemilinearAut.ofAlgAut (σ.restrictScalars k) • w).restrict E ∈ S
    rw [restrict_ofAlgAut_smul]
    exact hw

/-- The orbits on the top cover's cusps are precisely the actual cusps
of the intermediate cover, with the bijection given by restriction. -/
def galoisPlacePreimageOrbitEquiv (S : Set (Place k E)) :
    MulAction.orbitRel.Quotient Gal(L/E) (galoisPlacePreimage (L := L) S) ≃ S := by
  let T := galoisPlacePreimage (L := L) S
  let restrict : T → S := fun w => ⟨w.val.restrict E, w.property⟩
  have hrel (a b : T) (h : MulAction.orbitRel Gal(L/E) T a b) :
      restrict a = restrict b := by
    change ∃ σ : Gal(L/E), σ • b = a at h
    obtain ⟨σ, hσ⟩ := h
    have hw : SemilinearAut.ofAlgAut (σ.restrictScalars k) • b.val = a.val :=
      congrArg Subtype.val hσ
    apply Subtype.ext
    change a.val.restrict E = b.val.restrict E
    rw [← hw, restrict_ofAlgAut_smul]
  let f : MulAction.orbitRel.Quotient Gal(L/E) T → S := Quotient.lift restrict hrel
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro a b
    refine Quotient.inductionOn₂ a b ?_
    intro a b h
    have hw : a.val.restrict E = b.val.restrict E := congrArg Subtype.val h
    obtain ⟨σ, hσ⟩ := exists_algEquiv_smul_eq_of_restrict_eq b.val a.val hw
    exact Quotient.sound ⟨σ, Subtype.ext hσ⟩
  · intro w
    obtain ⟨x, hx⟩ := exists_restrict_eq (M := L) w.val
    have hmem : x.restrict E ∈ S := hx ▸ w.property
    exact ⟨Quotient.mk'' (⟨x, hmem⟩ : T), Subtype.ext hx⟩

omit [FiniteDimensional E L] in
/-- Restricting a place through an intermediate field agrees with direct
restriction to the same original scalar field. -/
theorem restrict_fixedField_trans
    {F : Type*} [Field F] [Algebra k F] [Algebra F E] [Algebra F L]
    [IsScalarTower k F E] [IsScalarTower k F L] [IsScalarTower F E L]
    [Algebra.IsIntegral F E] [Algebra.IsIntegral F L] (w : Place k L) :
    (w.restrict E).restrict F = w.restrict F := by
  apply Place.ext
  ext x
  rw [restrict_toValuationSubring, restrict_toValuationSubring, ValuationSubring.mem_comap,
    ValuationSubring.mem_comap, restrict_toValuationSubring, ValuationSubring.mem_comap,
    IsScalarTower.algebraMap_apply F E L]

/-- For each subgroup of the actual deck group, the subgroup orbits on
the top boundary are the places of its intermediate fixed field above
the original boundary. -/
def galoisPlacePreimageSubgroupOrbitEquiv
    (S : Set (Place k E)) (H : Subgroup Gal(L/E)) :
    MulAction.orbitRel.Quotient H (galoisPlacePreimage (L := L) S) ≃
      {v : Place k (IntermediateField.fixedField H) | v.restrict E ∈ S} := by
  let F := IntermediateField.fixedField H
  letI : IsScalarTower k F L := IsScalarTower.to₁₃₄ k E F L
  let T := galoisPlacePreimage (L := L) S
  let e : H ≃* Gal(L/F) := IntermediateField.subgroupEquivAlgEquiv H
  let restrict (w : T) : {v : Place k F | v.restrict E ∈ S} :=
    ⟨w.val.restrict F, by
      change (w.val.restrict F).restrict E ∈ S
      rw [restrict_fixedField_trans]
      exact w.property⟩
  have hact (σ : H) :
      (e σ).restrictScalars k = (σ.val : Gal(L/E)).restrictScalars k :=
    AlgEquiv.ext fun _ => rfl
  have hrel (a b : T) (h : MulAction.orbitRel H T a b) : restrict a = restrict b := by
    change ∃ σ : H, σ • b = a at h
    obtain ⟨σ, hσ⟩ := h
    have hval : SemilinearAut.ofAlgAut (σ.val.restrictScalars k) • b.val = a.val :=
      congrArg (fun w : T => w.val) hσ
    apply Subtype.ext
    change a.val.restrict F = b.val.restrict F
    rw [← hval, ← hact σ, restrict_ofAlgAut_smul]
  let f : MulAction.orbitRel.Quotient H T → _ := Quotient.lift restrict hrel
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro a b
    refine Quotient.inductionOn₂ a b ?_
    intro a b h
    have hw : a.val.restrict F = b.val.restrict F := congrArg Subtype.val h
    obtain ⟨τ, hτ⟩ := exists_algEquiv_smul_eq_of_restrict_eq b.val a.val hw
    let σ := e.symm τ
    have hστ : (σ.val : Gal(L/E)).restrictScalars k = τ.restrictScalars k := by
      rw [← hact σ, e.apply_symm_apply]
    refine Quotient.sound ⟨σ, Subtype.ext ?_⟩
    change SemilinearAut.ofAlgAut (σ.val.restrictScalars k) • b.val = a.val
    rw [hστ]
    exact hτ
  · intro v
    obtain ⟨w, hw⟩ := exists_restrict_eq (M := L) v.val
    have hmem : w.restrict E ∈ S := by
      rw [← restrict_fixedField_trans (E := F), hw]
      exact v.property
    exact ⟨Quotient.mk'' (⟨w, hmem⟩ : T), Subtype.ext hw⟩

/-- Under any identification of the finite deck quotient with the actual
field Galois group, the subgroup orbit count is the boundary count of
the corresponding intermediate fixed field. -/
def galoisPlacePreimageFixedFieldOrbitEquiv
    {G : Type*} [Group G] (S : Set (Place k E)) (e : G ≃* Gal(L/E))
    (H : Subgroup G) :
    let X := galoisPlacePreimage (L := L) S
    let _ : MulAction G X := MulAction.compHom X e.toMonoidHom
    MulAction.orbitRel.Quotient H X ≃
      {v : Place k (IntermediateField.fixedField (H.map e.toMonoidHom)) | v.restrict E ∈ S} :=
  (MulAction.orbitRelQuotientCompMulEquiv (X := galoisPlacePreimage (L := L) S) e H).trans
    (galoisPlacePreimageSubgroupOrbitEquiv S (H.map e.toMonoidHom))

end AlgebraicCurve.Place

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.FiniteEtaleProperFiniteCase

public import Nyll.EtaleFundamentalGroups.GeometricFiber.ProperPrimeToSpecialization
public import Nyll.EtaleFundamentalGroups.GaloisCovers.ExtendedQuotientKernel
public import Nyll.EtaleFundamentalGroups.GaloisCovers.IsomorphismTransport
public import Nyll.ProCGroups.Topologies.ContinuousMulEquiv

/-! # Proper geometric specialization in residue characteristic zero -/

public section

noncomputable section

attribute [local instance] AlgebraicGeometry.isEquivalence_finiteEtaleBaseChange_of_isIso

open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale ProCGroups.Abelian IsLocalRing

namespace EtaleFundamentalGroups

universe u

attribute [local instance] finiteEtaleOverCategory
  finiteEtaleHasPullbacksAlong finiteEtaleIsStableUnderBaseChangeAlong

section

variable (R K Ω : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [HenselianLocalRing R]
  [IsSepClosed (ResidueField R)] [Field K] [Field Ω] [IsSepClosed Ω]
  [Algebra R K] [IsFractionRing R K] [Algebra K Ω] [Algebra R Ω] [IsScalarTower R K Ω]
  {X : Scheme.{u}} (f : X ⟶ Spec (.of R)) [IsProper f] [Smooth f]
  [GeometricallyConnected f]

local notation "η" => Spec.algebraMap R Ω

include K

/-- In residue characteristic zero all finite geometric generic Galois
covers of the proper family extend over the complete strict model. -/
theorem exists_proper_geometricGalois_cover_extension_residueCharZero
    [CharZero (ResidueField R)] (W : FiniteEtale (Limits.pullback f η)) [IsGalois W] :
    ∃ Z : FiniteEtale X, Nonempty ((FiniteEtale.pullback (pullback.fst f η)).obj Z ≅ W) := by
  let ηK := Spec.algebraMap R K
  let ηΩ := Spec.algebraMap K Ω
  let fK := pullback.snd f ηK
  let Y := pullback ηΩ fK
  let q := pullback.snd ηΩ fK ≫ pullback.fst f ηK
  have hbase : ηΩ ≫ ηK = η := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun r : R →+* Ω => Spec.map (CommRingCat.ofHom r))
      (IsScalarTower.algebraMap_eq R K Ω).symm
  have hcart : IsPullback q (pullback.fst ηΩ fK) f η := by
    rw [← hbase]
    exact (IsPullback.of_hasPullback ηΩ fK).flip.paste_horiz (IsPullback.of_hasPullback f ηK)
  let e : Y ≅ pullback f η := hcart.isoPullback
  let : ConnectedSpace Y :=
    GeometricallyConnected.connectedSpace_of_subsingleton (pullback.fst ηΩ fK)
  let : ConnectedSpace (pullback f η : Scheme.{u}) :=
    GeometricallyConnected.connectedSpace_of_subsingleton (pullback.snd f η)
  let P := (FiniteEtale.pullback e.hom).obj W
  let : IsGalois P := (isGalois_pullback_and_card_aut_of_isIso e.hom W).1
  obtain ⟨Z, ⟨a⟩⟩ := exists_original_smoothProper_geometricGalois_cover R K Ω 0 f P (Or.inl rfl)
  let b := finiteEtalePullbackCompObjIso e.hom (pullback.fst f η) q
    hcart.isoPullback_hom_fst Z
  let : (FiniteEtale.pullback e.hom).IsEquivalence := by
    unfold AlgebraicGeometry.FiniteEtale.pullback
    infer_instance
  exact ⟨Z, ⟨(FiniteEtale.pullback e.hom).preimageIso (b ≪≫ a)⟩⟩

/-- The projection from the proper geometric generic fibre of a residue
characteristic-zero complete strict model is an isomorphism. -/
theorem fundamentalGroupHom_properComplete_generic_residueCharZero_bijective
    [CharZero (ResidueField R)] {E : Type u} [Field E] [IsSepClosed E]
    (x : Spec (.of E) ⟶ pullback f η) :
    Function.Bijective (fundamentalGroupHom (pullback.fst f η) x) := by
  let : ConnectedSpace (pullback f η : Scheme.{u}) :=
    GeometricallyConnected.connectedSpace_of_subsingleton (pullback.snd f η)
  let : ConnectedSpace X := GeometricallyConnected.connectedSpace (f := f) f.isOpenMap
  refine ⟨?_, fundamentalGroupHom_smoothProper_fiberFst_surjective_of_strictHenselian R f η x⟩
  apply fundamentalGroupHom_injective_of_galoisCover_extensions _ x
  intro W hW
  let : IsGalois W := hW
  let hZ := exists_proper_geometricGalois_cover_extension_residueCharZero R K Ω f W
  exact ⟨hZ.choose, hZ.choose_spec.some⟩

/-- The proper specialization of complete strictly Henselian residue
characteristic zero is an isomorphism on the actual geometric groups. -/
theorem properComplete_geometricSpecialization_residueCharZero_bijective
    [CharZero (ResidueField R)]
    {k E₁ E₂ : Type u} [Field k] [IsSepClosed k] [Field E₁] [IsSepClosed E₁] [Field E₂]
    (s : Spec (.of k) ⟶ Spec (.of R)) (ι : ResidueField R →+* k)
    (hs : s = Spec.map (CommRingCat.ofHom ι) ≫ Spec.map (CommRingCat.ofHom (residue R)))
    (x : Spec (.of E₁) ⟶ pullback f η) (y : Spec (.of E₂) ⟶ pullback f s)
    (t : fiber (x ≫ pullback.fst f η) ≅ fiber (y ≫ pullback.fst f s)) :
    Function.Bijective (properCompleteGeometricSpecializationHom R f s ι hs η x y t) := by
  have hProj := fundamentalGroupHom_properComplete_generic_residueCharZero_bijective R K Ω f x
  refine ⟨?_, properCompleteGeometricSpecializationHom_surjective R f s ι hs η x y t⟩
  exact (fundamentalGroupEquivProperCompleteGeometricClosedFiber R f s ι hs y).symm.injective.comp
    ((continuousConjAut t).injective.comp hProj.injective)

end

end EtaleFundamentalGroups

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Purity.PuncturedSpectrumPurityNormalization
public import Nyll.EtaleFundamentalGroups.FiniteEtale.FunctionField
public import Nyll.EtaleFundamentalGroups.FiniteEtale.Integral
import StacksFrontier.AlgebraicGeometry.Curves.InseparableFactorizationChain

/-!
# Finiteness of canonical normalizations from dense open covers

A connected finite-etale cover of a nonempty quasi-compact open subscheme
induces a finite separable extension of the ambient function field.  Hence
the relative normalization of the ambient scheme in that extension is
finite.
-/

@[expose] public section

noncomputable section

open CategoryTheory TopologicalSpace
open CategoryTheory.PreGaloisCategory

namespace AlgebraicGeometry

universe u

namespace IsNormalIntegral

/-- The source of a nonempty open immersion into a normal integral scheme
is normal. -/
theorem of_isOpenImmersion
    {X U : Scheme.{u}} [IsIntegral X] [IsNormalIntegral X]
    [IsIntegral U] (j : U ⟶ X) [IsOpenImmersion j] :
    IsNormalIntegral U := by
  let e : U ≅ j.opensRange := j.isoOpensRange
  let : Nonempty j.opensRange := Nonempty.map e.hom inferInstance
  apply IsNormalIntegral.of_stalks U
  intro u
  let : IsIntegrallyClosed
      ((j.opensRange : Scheme).presheaf.stalk (e.hom u)) :=
    IsNormalIntegral.stalk_isIntegrallyClosed (e.hom u)
  exact IsIntegrallyClosed.of_equiv
    (asIso (e.hom.stalkMap u)).commRingCatIsoToRingEquiv

end IsNormalIntegral

namespace FiniteEtale

private theorem isFinite_fromNormalization_of_eq
    {Y X : Scheme.{u}} (f g : Y ⟶ X)
    [QuasiCompact f] [QuasiSeparated f]
    [QuasiCompact g] [QuasiSeparated g]
    (h : f = g) (hf : IsFinite f.fromNormalization) :
    IsFinite g.fromNormalization := by
  subst g
  exact hf

/-- The generic composite attached to a connected finite-etale cover of an
open subscheme is the generic-extension morphism for the induced ambient
function-field algebra structure. -/
theorem genericExtensionMorphism_eq_connectedCoverGenericComposite_comp
    {X U : Scheme.{u}} [IsIntegral X] [IsIntegral U]
    [IsNormalIntegral U] [IsLocallyNoetherian U]
    (j : U ⟶ X) [IsOpenImmersion j]
    (W : FiniteEtale U) [IsConnected W] :
    let : IsIntegral W.left :=
      EtaleFundamentalGroups.isIntegral_left_of_isConnected_finiteEtale W
    let L := W.left.functionField
    let : Algebra U.functionField L :=
      EtaleFundamentalGroups.finiteEtaleFunctionFieldAlgebra W
    let : IsDominant j := ⟨j.isOpenEmbedding.isOpenMap.denseRange_of_isPreirreducibleSpace j⟩
    let e : X.functionField ≃+* U.functionField :=
      RingEquiv.ofBijective (AlgebraicGeometry.functionFieldMap j) (by
        unfold AlgebraicGeometry.functionFieldMap
        exact ConcreteCategory.bijective_of_isIso _)
    let : Algebra X.functionField L :=
      ((algebraMap U.functionField L).comp e.toRingHom).toAlgebra
    X.genericExtensionMorphism L = connectedCoverGenericComposite W ≫ j := by
  intro sharedOwner1 L sharedOwner2 dom e sharedOwner3
  let hj : DenseRange j :=
    j.isOpenEmbedding.isOpenMap.denseRange_of_isPreirreducibleSpace j
  let wHom : W.left ⟶ U := W.hom
  let hw : DenseRange wHom :=
    EtaleFundamentalGroups.finiteEtale_hom_denseRange_of_isConnected W
  let q : W.left ⟶ X := wHom ≫ j
  let hq : DenseRange q := by
    change DenseRange (j.base ∘ wHom.base)
    exact hj.comp hw j.continuous
  have : IsDominant wHom := ⟨hw⟩
  have : IsDominant q := ⟨hq⟩
  have hfieldMap : algebraMap X.functionField L = AlgebraicGeometry.functionFieldMap q :=
    (AlgebraicGeometry.functionFieldMap_comp wHom j).symm
  have hnatural := genericExtensionMorphism_functionFieldMap q hq
  dsimp only at hnatural
  erw [← hfieldMap] at hnatural
  have hXself :
      CommRingCat.ofHom
          (algebraMap X.functionField X.functionField) = 𝟙 _ := rfl
  have hLself :
      CommRingCat.ofHom (algebraMap L L) = 𝟙 _ := rfl
  simpa only [Scheme.genericExtensionMorphism, q,
    connectedCoverGenericComposite, connectedCoverGenericMorphism,
    wHom, hXself, hLself, Spec.map_id, Category.id_comp,
    Category.comp_id, Category.assoc] using hnatural

private theorem connectedCoverGenericNormalization_isFinite_core
    {X U : Scheme.{u}}
    [IsIntegral X] [IsNormalIntegral X] [IsLocallyNoetherian X]
    [IsIntegral U] [IsNormalIntegral U] [IsLocallyNoetherian U]
    (j : U ⟶ X) [IsOpenImmersion j] [QuasiCompact j] [QuasiSeparated j]
    (W : FiniteEtale U) [IsConnected W] :
    letI : IsIntegral W.left :=
      EtaleFundamentalGroups.isIntegral_left_of_isConnected_finiteEtale W
    IsFinite (connectedCoverGenericComposite W ≫ j).fromNormalization := by
  let : IsIntegral W.left := EtaleFundamentalGroups.isIntegral_left_of_isConnected_finiteEtale W
  let L := W.left.functionField
  let : Algebra U.functionField L :=
    EtaleFundamentalGroups.finiteEtaleFunctionFieldAlgebra W
  have : IsDominant j := ⟨j.isOpenEmbedding.isOpenMap.denseRange_of_isPreirreducibleSpace j⟩
  let e : X.functionField ≃+* U.functionField :=
    RingEquiv.ofBijective (AlgebraicGeometry.functionFieldMap j) (by
        unfold AlgebraicGeometry.functionFieldMap
        exact ConcreteCategory.bijective_of_isIso _)
  let : Algebra X.functionField L :=
    ((algebraMap U.functionField L).comp e.toRingHom).toAlgebra
  have hcompat :
      (algebraMap X.functionField L).comp e.symm.toRingHom =
        (RingEquiv.refl L).toRingHom.comp (algebraMap U.functionField L) := by
    ext a
    exact congrArg (algebraMap U.functionField L) (e.apply_symm_apply a)
  let : FiniteDimensional U.functionField L :=
    EtaleFundamentalGroups.finiteDimensional_functionField_of_finiteEtale_isConnected W
  let : FiniteDimensional X.functionField L :=
    Module.Finite.of_equiv_equiv e.symm (RingEquiv.refl L) hcompat
  let : Algebra.IsSeparable U.functionField L :=
    EtaleFundamentalGroups.isSeparable_functionField_of_finiteEtale_isConnected W
  let : Algebra.IsSeparable X.functionField L :=
    Algebra.IsSeparable.of_equiv_equiv e.symm (RingEquiv.refl L) hcompat
  have hsource :
      X.genericExtensionMorphism L = connectedCoverGenericComposite W ≫ j := by
    exact genericExtensionMorphism_eq_connectedCoverGenericComposite_comp j W
  exact isFinite_fromNormalization_of_eq
    (X.genericExtensionMorphism L)
    (connectedCoverGenericComposite W ≫ j) hsource
    (Scheme.Hom.isFinite_fromNormalization_genericExtension X L)

/-- The canonical relative normalization attached to a connected
finite-etale cover of a nonempty quasi-compact open subscheme is finite over
the ambient normal locally Noetherian integral scheme. -/
theorem connectedCoverGenericNormalization_isFinite_of_isOpenImmersion
    {X U : Scheme.{u}}
    [IsIntegral X] [IsNormalIntegral X] [IsLocallyNoetherian X]
    (j : U ⟶ X) [IsOpenImmersion j] [QuasiCompact j] [QuasiSeparated j]
    [Nonempty U]
    (W : FiniteEtale U) [IsConnected W] :
    let : IsIntegral U := isIntegral_of_isOpenImmersion j
    letI : IsNormalIntegral U := IsNormalIntegral.of_isOpenImmersion j
    letI : IsLocallyNoetherian U :=
      isLocallyNoetherian_of_isOpenImmersion j
    IsFinite (connectedCoverGenericComposite W ≫ j).fromNormalization := by
  intro hUintegral
  let hUnormal : @IsNormalIntegral U hUintegral :=
    @IsNormalIntegral.of_isOpenImmersion X U _ _ hUintegral j _
  let hUnoetherian : IsLocallyNoetherian U :=
    isLocallyNoetherian_of_isOpenImmersion j
  exact @connectedCoverGenericNormalization_isFinite_core
    X U _ _ _
      hUintegral hUnormal hUnoetherian
    j _ _ _ W _

end FiniteEtale

end AlgebraicGeometry

end

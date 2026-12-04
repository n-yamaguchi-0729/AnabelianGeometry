/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Pi1.Tame.TameCoverProperKernel
public import Nyll.SchemeTheory.FunctionFields.StructureMorphismNaturality
public import Nyll.EtaleFundamentalGroups.Pi1.Tame.FundamentalGroup

/-!
# Proper descent at the originally selected point of a tame cover

The fibre point associated to the given lift constructs the native function
field embedding, and its generic morphism is proved equal to the given lift.
The actual compactification square supplies the structural coefficient map.
The full wild-kernel inclusion therefore holds for the original pointed map,
without a point-identification or coefficient-compatibility assumption.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicCurve SchemeTheory
open AlgebraicGeometry.FiniteEtale CategoryTheory.PreGaloisCategory

namespace EtaleFundamentalGroups.Tame

attribute [local instance] CurveModel.isIntegral CurveModel.isProper CurveModel.smooth
attribute [local instance] AlgebraicGeometry.FiniteEtale.genericPoint_isDominant

/-- The original tame projection kernel restricted to the actual selected
cover point dies on the actual proper compactification. -/
theorem tameCover_projection_kernel_le_proper_kernel
    {K F E : Type} [Field K] [Field F] [Field E] [Algebra K F] [Algebra K E]
    (M : CurveModel K F) (N : CurveModel K E)
    {U : Scheme} [IsIntegral U] [IsNormalIntegral U] [IsLocallyNoetherian U]
    [QuasiSeparatedSpace U]
    (j : U ⟶ M.C) [IsOpenImmersion j]
    (B : FiniteEtale U) [IsConnected B] (htame : IsTame M.toBase j B)
    (d : N.C ⟶ M.C) (hd : d ≫ M.toBase = N.toBase)
    (k : B.left ⟶ N.C) [IsOpenImmersion k] (hk : k ≫ d = B.hom ≫ j) :
    let Ω := SeparableClosure U.functionField
    let η := U.genericExtensionMorphism Ω
    ∀ (y : Spec (.of Ω) ⟶ B.left) (hy : y ≫ B.hom = η),
      (tameProjection M.toBase j η).toMonoidHom.ker.comap
          (pointedFundamentalGroupHom B.hom y η hy).toMonoidHom ≤
        (fundamentalGroupHom k y).toMonoidHom.ker := by
  intro Ω η y hy
  let : Algebra K U.functionField := (baseToFunctionField (j ≫ M.toBase)).toAlgebra
  have hIntegral : IsIntegral B.left := isIntegral_left_of_isConnected_finiteEtale B
  have : IsIntegral ((Functor.id Scheme).obj B.left) := hIntegral
  have : IsIntegral ((Functor.fromPUnit U).obj B.right) := inferInstanceAs (IsIntegral U)
  let UF := U.functionField
  let L := B.left.functionField
  let : Algebra UF L := finiteEtaleFunctionFieldAlgebra B
  have : FiniteDimensional UF L := finiteDimensional_functionField_of_finiteEtale_isConnected B
  have : Algebra.IsSeparable UF L := isSeparable_functionField_of_finiteEtale_isConnected B
  let w := (fiberObjEquivHom η B).symm (Over.homMk y hy)
  let g := fiberObjEquivHom η B w
  let fField := finiteEtaleGenericHomFunctionFieldAlgHom B g
  let : Algebra L Ω := fField.toRingHom.toAlgebra
  have : IsScalarTower UF L Ω := by
    apply IsScalarTower.of_algebraMap_eq'
    apply RingHom.ext
    intro a
    change algebraMap U.functionField Ω a =
      fField (algebraMap U.functionField B.left.functionField a)
    exact (fField.commutes a).symm
  have : IsSepClosure L Ω :=
    ⟨IsSepClosure.sep_closed UF, Algebra.isSeparable_tower_top_of_isSeparable UF L Ω⟩
  let jL := B.left.fromSpecStalk (genericPoint B.left)
  let : Algebra K L := ((algebraMap UF L).comp (algebraMap K UF)).toAlgebra
  have : IsScalarTower K UF L := IsScalarTower.of_algebraMap_eq' rfl
  have hbase : (U.fromSpecStalk (genericPoint U) ≫ j) ≫ M.toBase =
      Spec.map (CommRingCat.ofHom (algebraMap K UF)) := by
    rw [Category.assoc]
    exact fromSpecStalk_genericPoint_comp_base (j ≫ M.toBase)
  have hkbase : k ≫ N.toBase = B.hom ≫ (j ≫ M.toBase) := by
    rw [← hd, ← Category.assoc, hk, Category.assoc]
  have hcoeff : algebraMap K L = baseToFunctionField (B.hom ≫ (j ≫ M.toBase)) :=
    functionFieldMap_comp_baseToFunctionField (j ≫ M.toBase) B.hom
      (finiteEtale_hom_denseRange_of_isConnected B)
  have hbaseB : (jL ≫ k) ≫ N.toBase =
      Spec.map (CommRingCat.ofHom (algebraMap K L)) := by
    rw [Category.assoc, hkbase, hcoeff]
    exact fromSpecStalk_genericPoint_comp_base (B.hom ≫ (j ≫ M.toBase))
  have : IsLocallyNoetherian N.C := LocallyOfFiniteType.isLocallyNoetherian N.toBase
  have : IsIntegrallyClosed Γ(Spec (.of K), ⊤) :=
    IsIntegrallyClosed.of_equiv (Scheme.ΓSpecIso (.of K)).symm.commRingCatIsoToRingEquiv
  have : IsNormalIntegral N.C := IsNormalIntegral.of_stalks N.C
    (fun z => (Smooth.isDomain_and_isIntegrallyClosed_stalk N.toBase z).2)
  have hkernel := connectedTameCover_boundaryWildKernel_le_proper_kernel
    M.toBase j hbase B htame w N.toBase k hbaseB
  have hg : g = Over.homMk y hy := (fiberObjEquivHom η B).apply_symm_apply _
  have hnative : ξ L Ω ≫ jL = y := by
    have hrec := finiteEtaleGenericHomFunctionFieldAlgHom_spec B g
    change ξ L Ω ≫ jL = g.left at hrec
    rw [hg] at hrec
    exact hrec
  have hker : (tameProjection M.toBase j η).toMonoidHom.ker =
      boundaryWildKernel K U.functionField Ω M.toBase j
        (U.fromSpecStalk (genericPoint U)) := tameProjection_ker M.toBase j
  have hpoint : (ξ L Ω ≫ jL) ≫ B.hom = η :=
    (congrArg (fun z => z ≫ B.hom) hnative).trans hy
  have hkernel' :
      (boundaryWildKernel K U.functionField Ω M.toBase j
        (U.fromSpecStalk (genericPoint U))).comap
          (pointedFundamentalGroupHom B.hom (ξ L Ω ≫ jL) η hpoint).toMonoidHom ≤
        (fundamentalGroupHom k (ξ L Ω ≫ jL)).toMonoidHom.ker := hkernel
  let P (z : Spec (.of Ω) ⟶ B.left) : Prop :=
    ∀ hz : z ≫ B.hom = η,
      (boundaryWildKernel K U.functionField Ω M.toBase j
        (U.fromSpecStalk (genericPoint U))).comap
          (pointedFundamentalGroupHom B.hom z η hz).toMonoidHom ≤
        (fundamentalGroupHom k z).toMonoidHom.ker
  have hP : P (ξ L Ω ≫ jL) := fun _ => hkernel'
  rw [hker]
  exact ((congrArg P hnative).mp hP) hy

end EtaleFundamentalGroups.Tame

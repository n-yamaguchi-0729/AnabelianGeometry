/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.FirstCoverArithmeticKernel
public import Nyll.EtaleFundamentalGroups.GaloisCovers.OpenSubgroupDiagram
public import Nyll.EtaleFundamentalGroups.GeometricFiber.GeometricAbelianGaloisAction
public import Nyll.EtaleFundamentalGroups.GeometricFiber.EquivariantFiberCoverIso
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticKernelEquivalence
public import Nyll.EtaleFundamentalGroups.GeometricFiber.MatchedFiberArithmeticCoverTransport
public import Nyll.EtaleFundamentalGroups.GeometricFiber.PointedCoverInjectivity
public import Nyll.EtaleFundamentalGroups.GaloisCategories.ConnectedActions
public import Nyll.EtaleFundamentalGroups.FiniteEtale.Connected
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting
public import Nyll.ProCGroups.Topologies.ContinuousMulEquiv

/-!
# Geometric connectedness of actual section-neighborhood covers

The geometric kernel acts transitively on the original cover fiber when its
point stabilizer surjects onto the arithmetic Galois group. The actual pointed
base-change fiber comparison transports this action to the geometric cover.
The resulting connectedness is stated for the cover's exact extension of
constants, so it supplies the arithmetic exact sequence for that cover.

For the actual first-layer section-neighborhood diagram, stabilizer
surjectivity follows from section containment. No geometric connectedness
of the covering scheme is assumed.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory
open ProCGroups.Abelian

namespace AlgebraicGeometry.FiniteEtale

universe u

variable (k L : Type u) [Field k] [Field L] [Algebra k L] [IsSepClosure k L]
variable (X : Scheme.{u}) [CompactSpace X] [QuasiSeparatedSpace X]
variable (f : X ⟶ Spec (.of k))
variable [ConnectedSpace ↑(Limits.pullback
  (Spec.map (CommRingCat.ofHom (algebraMap k L))) f)]
variable {Ω : Type u} [Field Ω] [IsSepClosed Ω]
variable (xi : Spec (.of Ω) ⟶ Limits.pullback
  (Spec.map (CommRingCat.ofHom (algebraMap k L))) f)

/-- A connected finite étale cover is geometrically connected if the stabilizer
of an actual fiber point maps onto the original arithmetic Galois group. -/
theorem connectedSpace_constantFieldCover_of_surjective_stabilizer
    (A : FiniteEtale X) [IsConnected A]
    (x : (fiber (xi ≫ Limits.pullback.snd _ f)).obj A)
    (hπ : Function.Surjective
      ((arithmeticFundamentalGroupHom k L f (xi ≫ Limits.pullback.snd _ f)).toMonoidHom.comp
        (MulAction.stabilizer (Aut (fiber (xi ≫ Limits.pullback.snd _ f))) x).subtype)) :
    ConnectedSpace ↑(Limits.pullback
      (Spec.map (CommRingCat.ofHom (algebraMap k L))) (A.hom ≫ f)) := by
  let : ConnectedSpace X := connectedSpace_of_connected_constantField k L f
  let c := Spec.map (CommRingCat.ofHom (algebraMap k L))
  let b := Limits.pullback.snd c f
  let π := arithmeticFundamentalGroupHom k L f (xi ≫ b)
  let B := (pullback b).obj A
  let e := pointedPullbackFiberEquiv b xi (xi ≫ b) rfl A
  let E := geometricFundamentalGroupKernelEquiv k L X f xi
  let : Nonempty ((fiber xi).obj B) := ⟨e.symm x⟩
  let : MulAction.IsPretransitive π.toMonoidHom.ker ((fiber (xi ≫ b)).obj A) :=
    MulAction.isPretransitive_ker_of_surjective_stabilizer π.toMonoidHom x hπ
  have he (g : Aut (fiber xi)) (y : (fiber xi).obj B) :
      e (g • y) = (E g : Aut (fiber (xi ≫ b))) • e y := by
    have hE : (E g : Aut (fiber (xi ≫ b))) = fundamentalGroupHom b xi g :=
      geometricFundamentalGroupKernelEquiv_apply k L X f xi g
    exact (pointedPullbackFiberEquiv_smul b xi (xi ≫ b) rfl A g y).trans
      (congrArg (fun a : Aut (fiber (xi ≫ b)) => a • e y) hE.symm)
  let : MulAction.IsPretransitive (Aut (fiber xi)) ((fiber xi).obj B) := by
    constructor
    intro y z
    obtain ⟨n, hn⟩ := MulAction.exists_smul_eq π.toMonoidHom.ker (e y) (e z)
    obtain ⟨g, rfl⟩ := E.surjective n
    refine ⟨g, e.injective ?_⟩
    exact (he g y).trans hn
  let : IsConnected B := FiberFunctor.isConnected_of_isPretransitive (fiber xi) B
  let : ConnectedSpace B.left := connectedSpace_left_of_isConnected B
  let eB : B.left ≅ Limits.pullback c (A.hom ≫ f) :=
    (Limits.pullbackSymmetry A.hom b) ≪≫ Limits.pullbackLeftPullbackSndIso c f A.hom
  exact eB.hom.homeomorph.connectedSpace_iff.mp inferInstance

/-- Every actual first-layer neighborhood of a section yields a geometrically
connected finite étale cover over the original constant field. -/
theorem connectedSpace_firstSectionCover :
    let π := arithmeticFundamentalGroupHom k L f (xi ≫ Limits.pullback.snd _ f)
    let _connectedX : ConnectedSpace X := connectedSpace_of_connected_constantField k L f
    ∀ (H : OpenSubgroup (ArithmeticFirstQuotient π.toMonoidHom.ker))
      (s : (L ≃ₐ[k] L) →* ArithmeticFirstQuotient π.toMonoidHom.ker)
      (_hs : ∀ γ, arithmeticFirstProjection π (s γ) = γ)
      (_hH : s.range ≤ H.toSubgroup),
      ConnectedSpace ↑(Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k L)))
        ((openSubgroupCover (fiber (xi ≫ Limits.pullback.snd _ f))
          (firstCoverArithmeticSubgroup π.toMonoidHom.ker H)).hom ≫ f)) := by
  intro π _connectedX H s hs hH
  let F := fiber (xi ≫ Limits.pullback.snd _ f)
  let U := firstCoverArithmeticSubgroup π.toMonoidHom.ker H
  let A := openSubgroupCover F U
  let x := openSubgroupCoverPoint F U
  apply connectedSpace_constantFieldCover_of_surjective_stabilizer k L X f xi A x
  have hsurj := firstCoverArithmeticProjection_surjective_of_section π H s hs hH
  intro γ
  obtain ⟨g, hg⟩ := hsurj γ
  refine ⟨⟨(g : Aut F), ?_⟩, hg⟩
  change (g : Aut F) ∈ MulAction.stabilizer (Aut F) (openSubgroupCoverPoint F U)
  rw [openSubgroupCoverPoint_stabilizer]
  exact g.property

/-- The actual geometric fundamental group of the chosen section-neighborhood
cover identifies with its original geometric subgroup. The chosen point
retains its coefficient projection, the exact arithmetic covering subgroup,
and the original pointed covering map on geometric elements. -/
theorem exists_firstSectionCoverGeometricEquiv :
    let π := arithmeticFundamentalGroupHom k L f (xi ≫ Limits.pullback.snd _ f)
    let _connectedX : ConnectedSpace X := connectedSpace_of_connected_constantField k L f
    ∀ (H : OpenSubgroup (ArithmeticFirstQuotient π.toMonoidHom.ker))
      (s : (L ≃ₐ[k] L) →* ArithmeticFirstQuotient π.toMonoidHom.ker)
      (_hs : ∀ γ, arithmeticFirstProjection π (s γ) = γ)
      (_hH : s.range ≤ H.toSubgroup),
      let A := openSubgroupCover (fiber (xi ≫ Limits.pullback.snd _ f))
        (firstCoverArithmeticSubgroup π.toMonoidHom.ker H)
      ∃ (y : Spec (.of Ω) ⟶ Limits.pullback
          (Spec.map (CommRingCat.ofHom (algebraMap k L))) (A.hom ≫ f))
        (hy : (y ≫ Limits.pullback.snd _ (A.hom ≫ f)) ≫ A.hom =
          xi ≫ Limits.pullback.snd _ f)
        (E : Aut (fiber y) ≃ₜ* firstCoverGeometricSubgroup π.toMonoidHom.ker H),
        y ≫ Limits.pullback.fst _ (A.hom ≫ f) = xi ≫ Limits.pullback.fst _ f ∧
        (pointedFundamentalGroupHom A.hom (y ≫ Limits.pullback.snd _ (A.hom ≫ f))
          (xi ≫ Limits.pullback.snd _ f) hy).toMonoidHom.range =
            (firstCoverArithmeticSubgroup π.toMonoidHom.ker H).toSubgroup ∧
        ∀ g : Aut (fiber y),
          ((E g).val : Aut (fiber (xi ≫ Limits.pullback.snd _ f))) =
            pointedFundamentalGroupHom A.hom (y ≫ Limits.pullback.snd _ (A.hom ≫ f))
              (xi ≫ Limits.pullback.snd _ f) hy
                (fundamentalGroupHom (Limits.pullback.snd _ (A.hom ≫ f)) y g) := by
  intro π _connectedX H s hs hH A
  let c := Spec.map (CommRingCat.ofHom (algebraMap k L))
  let b := Limits.pullback.snd c f
  let F := fiber (xi ≫ b)
  let U := firstCoverArithmeticSubgroup π.toMonoidHom.ker H
  let x := openSubgroupCoverPoint F U
  let z := actualFiberPointLift (xi ≫ b) A x
  have hz : z ≫ A.hom = xi ≫ b := actualFiberPointLift_comp (xi ≫ b) A x
  let y : Spec (.of Ω) ⟶ Limits.pullback c (A.hom ≫ f) :=
    Limits.pullback.lift (xi ≫ Limits.pullback.fst c f) z (by
      rw [Category.assoc, Limits.pullback.condition]
      change xi ≫ b ≫ f = z ≫ A.hom ≫ f
      rw [← Category.assoc, ← hz, Category.assoc])
  have hysnd : y ≫ Limits.pullback.snd c (A.hom ≫ f) = z :=
    Limits.pullback.lift_snd _ _ _
  let a := y ≫ Limits.pullback.snd c (A.hom ≫ f)
  have hy : a ≫ A.hom = xi ≫ b := by
    change (y ≫ Limits.pullback.snd c (A.hom ≫ f)) ≫ A.hom = xi ≫ b
    rw [hysnd]
    exact hz
  have hpoint : (fiberObjEquivHom (xi ≫ b) A).symm (Over.homMk a hy) = x := by
    apply (fiberObjEquivHom (xi ≫ b) A).injective
    rw [Equiv.apply_symm_apply]
    apply Over.OverMorphism.ext
    exact hysnd
  let j := pointedFundamentalGroupHom A.hom a (xi ≫ b) hy
  have hjrange : j.toMonoidHom.range = U.toSubgroup := by
    change (pointedFundamentalGroupHom A.hom a (xi ≫ b) hy).toMonoidHom.range = _
    rw [pointedFundamentalGroupHom_range_eq_stabilizer A a (xi ≫ b) hy, hpoint]
    exact openSubgroupCoverPoint_stabilizer F U
  have hju (v : Aut (fiber a)) : j v ∈ U := hjrange.le ⟨v, rfl⟩
  let : ConnectedSpace A.left := connectedSpace_left_of_isConnected A
  let eC : Aut (fiber a) ≃ₜ* U :=
    ProCGroups.ContinuousMulEquiv.ofBijectiveCompactToT2
      (j.toMonoidHom.codRestrict U.toSubgroup hju)
      (j.continuous_toFun.subtype_mk hju) (by
        constructor
        · intro v w hvw
          exact pointedFundamentalGroupHom_injective A a (xi ≫ b) hy
            (congrArg Subtype.val hvw)
        · intro u
          obtain ⟨v, hv⟩ := hjrange.ge u.property
          exact ⟨v, Subtype.ext hv⟩)
  let πA := arithmeticFundamentalGroupHom k L (A.hom ≫ f) a
  have hπC (v : Aut (fiber a)) : firstCoverArithmeticProjection π H (eC v) = πA v := by
    change π (j v) = πA v
    exact arithmeticFundamentalGroupHom_pointed_comp k L A.hom f a (xi ≫ b) hy v
  let EK := ProCGroups.kernelContinuousMulEquiv eC πA.toMonoidHom
    (firstCoverArithmeticProjection π H).toMonoidHom hπC
  have : CompactSpace ((Functor.fromPUnit X).obj A.right) :=
    inferInstanceAs (CompactSpace X)
  have : QuasiSeparatedSpace ((Functor.fromPUnit X).obj A.right) :=
    inferInstanceAs (QuasiSeparatedSpace X)
  let : CompactSpace A.left := QuasiCompact.compactSpace_of_compactSpace A.hom
  let : QuasiSeparatedSpace A.left := quasiSeparatedSpace_of_quasiSeparated A.hom
  let : ConnectedSpace ↑(Limits.pullback c (A.hom ≫ f)) :=
    connectedSpace_firstSectionCover k L X f xi H s hs hH
  let EG := geometricFundamentalGroupKernelEquiv k L A.left (A.hom ≫ f) y
  let E := EG.trans (EK.trans (firstCoverKernelEquiv π H))
  refine ⟨y, hy, E, Limits.pullback.lift_fst _ _ _, hjrange, ?_⟩
  intro g
  change ((firstCoverKernelEquiv π H (EK (EG g))).val : Aut F) =
    j (fundamentalGroupHom (Limits.pullback.snd c (A.hom ≫ f)) y g)
  calc
    ((firstCoverKernelEquiv π H (EK (EG g))).val : Aut F) =
        ((EK (EG g)).val : Aut F) := firstCoverKernelEquiv_coe π H (EK (EG g))
    _ = (eC (EG g).val : Aut F) := congrArg (fun u : U => (u : Aut F))
      (ProCGroups.kernelContinuousMulEquiv_coe_apply eC πA.toMonoidHom
        (firstCoverArithmeticProjection π H).toMonoidHom hπC (EG g))
    _ = j (EG g).val := rfl
    _ = j (fundamentalGroupHom (Limits.pullback.snd c (A.hom ≫ f)) y g) :=
      congrArg j (geometricFundamentalGroupKernelEquiv_apply k L A.left (A.hom ≫ f) y g)

end AlgebraicGeometry.FiniteEtale

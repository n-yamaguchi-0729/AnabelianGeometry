/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.DescendedCoverKernelImage
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticSurjective
public import Nyll.EtaleFundamentalGroups.GeometricFiber.GeometricAbelianGaloisAction
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ConstantFieldInclusionFiberPoint
public import Nyll.EtaleFundamentalGroups.GaloisCategories.NormalDomination
public import Nyll.ProCGroups.Abelian.FirstAbelianCovers
public import Nyll.ProCGroups.Abelian.ArithmeticThreeStepCoverImages
public import Nyll.ProCGroups.Topologies.TopologicallyCharacteristicSubgroups

/-!
# Arithmetic Galois domination of an actual abelian geometric cover

An abelian Galois cover over the separable closure descends to a finite
constant field. The actual descended covering subgroup contains the
original geometric commutator, as follows from the computed arithmetic
kernel image. Taking its normal core gives an arithmetic Galois cover
that still contains that commutator and dominates the same descended
cover. Neither normality of the descent nor a kernel-containment premise
is required.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open CategoryTheory.PreGaloisCategory EtaleFundamentalGroups ProCGroups.Abelian
open ProCGroups.Abelian.MixedAbelianProSigma

namespace AlgebraicGeometry.FiniteEtale

/-- An actual abelian geometric Galois cover admits an arithmetic Galois
refinement through a finite constant-field model. The chosen arithmetic
point stabilizer contains the first geometric kernel of the original
arithmetic fundamental group, computed from its native marking. -/
theorem exists_normal_domination_of_abelian_geometric_cover
    (k κ : Type u) [Field k] [PerfectField k] [Field κ]
    [Algebra k κ] [IsSepClosure k κ]
    (X : Scheme.{u}) [CompactSpace X] [QuasiSeparatedSpace X]
    (f : X ⟶ Spec (.of k))
    [ConnectedSpace (show Scheme.{u} from
      Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k κ))) f)]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (xi : Spec (.of Ω) ⟶
      Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k κ))) f)
    (W : FiniteEtale
      (Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k κ))) f))
    [IsGalois W] [IsMulCommutative (Aut W)] (w : (fiber xi).obj W) :
    let _ : ConnectedSpace X := connectedSpace_of_connected_constantField k κ f
    ∃ E : IntermediateField k κ, FiniteDimensional k E ∧
      ∃ N : FiniteEtale
        (Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k E))) f),
        Nonempty ((FiniteEtale.pullback (finiteStageCoefficientMap k κ E X f)).obj N ≅ W) ∧
          ∃ (B : FiniteEtale X) (_ : IsGalois B)
            (y : (fiber (xi ≫ Limits.pullback.snd _ f)).obj B)
            (t : B.left ⟶ N.left),
            t ≫ N.hom ≫ Limits.pullback.snd
              (Spec.map (CommRingCat.ofHom (algebraMap k E))) f = B.hom ∧
            arithmeticFirstKernel
              (arithmeticFundamentalGroupHom k κ f
                (xi ≫ Limits.pullback.snd _ f)).toMonoidHom.ker ≤
              MulAction.stabilizer π₁ᵉᵗ(xi ≫ Limits.pullback.snd _ f) y ∧
            ∃ H : OpenNormalSubgroup (ArithmeticThreeStepQuotient
                (arithmeticFundamentalGroupHom k κ f
                  (xi ≫ Limits.pullback.snd _ f)).toMonoidHom.ker),
              H.toSubgroup.comap (arithmeticThreeStepMk
                (arithmeticFundamentalGroupHom k κ f
                  (xi ≫ Limits.pullback.snd _ f)).toMonoidHom.ker).toMonoidHom =
                    MulAction.stabilizer π₁ᵉᵗ(xi ≫ Limits.pullback.snd _ f) y ∧
              arithmeticFirstKernel (arithmeticThreeStepProjection
                (arithmeticFundamentalGroupHom k κ f
                  (xi ≫ Limits.pullback.snd _ f))).toMonoidHom.ker ≤ H.toSubgroup := by
  intro hX
  have : IsSepClosed κ := IsSepClosure.sep_closed k
  obtain ⟨E, hfinite, N, ⟨rec⟩⟩ :=
    FiniteEtale.exists_finiteIntermediateField_scheme_model k κ X f W
  have : FiniteDimensional k E := hfinite
  have hφ : IsFiniteEtale
      (Spec.map (CommRingCat.ofHom (algebraMap k E))) :=
    constantField_specMap_isFiniteEtale k E
  let φE := Spec.map (CommRingCat.ofHom (algebraMap k E))
  let φκ := Spec.map (CommRingCat.ofHom (algebraMap k κ))
  let ψ := Spec.map (CommRingCat.ofHom (algebraMap E κ))
  let c : N.left ⟶ Spec (.of E) := N.hom ≫ Limits.pullback.fst φE f
  let a : N.left ⟶ X := N.hom ≫ Limits.pullback.snd φE f
  have : IsFiniteEtale N.hom := N.prop
  have : IsFiniteEtale a := by dsimp only [a]; infer_instance
  let A : FiniteEtale X := FiniteEtale.mk a
  obtain ⟨_, _, x, _, _, hpoint, hkernel⟩ :=
    recoveredCover_arithmeticKernel_image k κ X f xi W w E N rec
  let z : Spec (.of Ω) ⟶ N.left := x ≫ Limits.pullback.snd ψ c
  let xbase : Spec (.of Ω) ⟶ X := xi ≫ Limits.pullback.snd φκ f
  let xA : (fiber xbase).obj A :=
    (fiberObjEquivHom xbase A).symm (Over.homMk z hpoint)
  let π := arithmeticFundamentalGroupHom k κ f xbase
  let D := π.toMonoidHom.ker
  let i := fundamentalGroupHom (Limits.pullback.snd φκ f) xi
  let J := pointedFundamentalGroupHom a z xbase hpoint
  have hrange : J.toMonoidHom.range = MulAction.stabilizer π₁ᵉᵗ(xbase) xA :=
    pointedFundamentalGroupHom_range_eq_stabilizer A z xbase hpoint
  have hfirst : arithmeticFirstKernel D ≤ MulAction.stabilizer π₁ᵉᵗ(xbase) xA := by
    let e := geometricFundamentalGroupKernelEquiv k κ X f xi
    have hcomm := closedCommutator_le_stabilizer_of_abelian_galois (fiber xi) W w
    rintro g ⟨d, hd, rfl⟩
    have hecomm : e.symm d ∈ Subgroup.closedCommutator π₁ᵉᵗ(xi) :=
      Subgroup.closedCommutator_map_le
        (ContinuousMonoidHom.ofClass e.symm) ⟨d, hd, rfl⟩
    have heval : i (e.symm d) = (d : π₁ᵉᵗ(xbase)) :=
      congrArg Subtype.val (e.apply_symm_apply d)
    have hm : i (e.symm d) ∈
        (MulAction.stabilizer π₁ᵉᵗ(xi) w).map i.toMonoidHom :=
      ⟨e.symm d, hcomm hecomm, rfl⟩
    rw [← hkernel] at hm
    obtain ⟨v, _, hv⟩ := hm
    rw [← hrange]
    exact ⟨v, hv.trans heval⟩
  obtain ⟨B, hB, y, t, _, hBfirst, _⟩ :=
    exists_pointed_galois_domination_preserving_normal
      (fiber xbase) A xA (arithmeticFirstKernel D) hfirst
  have : IsGalois B := hB
  let NB : OpenNormalSubgroup π₁ᵉᵗ(xbase) :=
    { toOpenSubgroup := ⟨MulAction.stabilizer π₁ᵉᵗ(xbase) y,
        stabilizer_isOpen π₁ᵉᵗ(xbase) y⟩
      isNormal' := stabilizer_normal_of_isGalois (fiber xbase) B y }
  obtain ⟨H, hpreimage, hHfirst⟩ := exists_threeStep_normalCover_image π NB hBfirst
  exact ⟨E, hfinite, N, ⟨rec⟩, B, hB, y, t.left, t.w, hBfirst,
    H, hpreimage, hHfirst⟩

end AlgebraicGeometry.FiniteEtale

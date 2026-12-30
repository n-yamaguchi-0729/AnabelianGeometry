module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.KummerTheory.SplitArithmeticCyclicChart
public import Nyll.AnabelianGeometry.KummerTheory.SharedCyclicNativeFirstChart

/-! # Actual normalized arithmetic cyclic covers at their common root points -/

public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicGeometry.ProjSpace AlgebraicCurve EtaleFundamentalGroups
open AnabelianGeometry.ProjectiveLine AnabelianGeometry.WeightFiltration
open scoped RatFunc

namespace AnabelianGeometry.KummerTheory

attribute [local instance] MvPolynomial.gradedAlgebra Polynomial.algebra
  Stacks.AlgebraicGeometry.ProjPolyChart.isIntegral_proj

/-- The native normalized arithmetic cover has its split labels and actual
point in the common root field, lying above the original base point and
identifying with the literal rational model point. -/
theorem exists_splitCyclicNativeArithmeticPoint
    (k κ Ω : Type) [Field k] [CharZero k] [Field κ] [IsAlgClosed κ]
    [Field Ω] [Algebra k κ] [IsAlgClosure k κ]
    [Algebra (RatFunc κ) Ω] [IsAlgClosure (RatFunc κ) Ω]
    (s : Finset (Projectivization k (k × k))) (b : s)
    (r : {a : s // a ≠ b} → k) (hInf : b.val = infinityPoint)
    (hAff : ∀ i, i.val.val = affinePoint (r i))
    (n : ℕ+) [HasEnoughRootsOfUnity k (n : ℕ)]
    (a : {i : s // i ≠ b} → k) (ha : ∀ i, a i ^ (n : ℕ) = r i)
    (u : Pic0.openKummerUnits k (RatFunc k)
      ((projectiveLineRatFuncModel k).openBoundaryPlaces (rationalConfigurationOpen s).ι) n)
    (hu : (u.val : RatFunc k) = RatFunc.X) :
    let X : Scheme := (rationalConfigurationOpen s : Scheme)
    let W := rationalConfigurationArithmeticCyclicCover k s n u
    let : Algebra (originalFieldGeometricScheme k κ s).functionField Ω :=
      rationalConfigurationCyclicBaseAmbientAlgebra k κ Ω s n n.pos
    ∃ (S : Finset (Projectivization k (k × k)))
      (J : W.left ≅ (rationalConfigurationOpen S : Scheme)),
      J.hom ≫ (rationalConfigurationOpen S).ι ≫ π k 1 =
        W.hom ≫ (rationalConfigurationOpen s).ι ≫ π k 1 ∧
      let : IsConnected W := finiteEtale_isConnected_of_leftIso W J
      let : IsIntegral W.left := isIntegral_left_of_isConnected_finiteEtale W
      let : Algebra X.functionField W.left.functionField := finiteEtaleFunctionFieldAlgebra W
      let i := J.hom ≫ (rationalConfigurationOpen S).ι
      let C := (projectiveLineRatFuncModel k).ffEquiv.trans
        i.functionFieldRingEquivOfIsOpenImmersion
      let : Algebra W.left.functionField Ω := arithmeticCyclicCoverAmbientAlgebra k κ Ω C
      let x := W.left.genericExtensionMorphism Ω
      let : Algebra (originalFieldGeometricScheme k κ S).functionField Ω :=
        rationalConfigurationSharedAmbientAlgebra k κ S Ω
      (∀ z, C.symm (algebraMap X.functionField W.left.functionField
        (rationalConfigurationArithmeticFunctionFieldEquiv k s z)) =
          ratFuncPowerHom k n n.pos z) ∧
      x ≫ W.hom = rationalConfigurationArithmeticBasePoint k κ s Ω ∧
      x ≫ J.hom = rationalConfigurationArithmeticBasePoint k κ S Ω ∧
      ∃ E : Finset k,
        (infinityPoint : Projectivization k (k × k)) ∈ S ∧
        (∀ z, affinePoint z ∈ S ↔ z ∈ E) ∧
        (∀ i (z : k), z ^ (n : ℕ) = r i → z ∈ E) ∧
        ∀ z : E, ∃ i, z.val ^ (n : ℕ) = r i := by
  intro X W ambient
  obtain ⟨S, J, q, hJ, hq, hPower, coords⟩ :=
    exists_splitArithmeticCyclicChart k s b r hInf hAff n a ha u hu
  have hf : J.hom ≫ (rationalConfigurationOpen S).ι ≫ π k 1 =
      W.hom ≫ (rationalConfigurationOpen s).ι ≫ π k 1 := by
    rw [← hq, ← Category.assoc, hJ]
  let : IsConnected W := finiteEtale_isConnected_of_leftIso W J
  let : IsIntegral W.left := isIntegral_left_of_isConnected_finiteEtale W
  let i := J.hom ≫ (rationalConfigurationOpen S).ι
  let C := (projectiveLineRatFuncModel k).ffEquiv.trans i.functionFieldRingEquivOfIsOpenImmersion
  have hx := (rationalConfiguration_cyclicCoverAmbient_point k κ Ω s n n.pos W C hPower).2.2
  have hz := rationalConfiguration_nativeCyclicChart_point k κ Ω S J
  exact ⟨S, J, hf, hPower, hx, hz, coords⟩

end AnabelianGeometry.KummerTheory

module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.CoverComparison.GeometricBasePoint
public import Nyll.AnabelianGeometry.WeightFiltration.ArithmeticAlignedCoefficientEmbedding
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MetabelianQuotients.MetabelianOuterSchemeIsomorphism

/-! # Arithmetic metabelian base point transport with aligned constants

A change to the chosen generic arithmetic point induces an equivalence
of the actual marked pro-p metabelian quotients. The coefficient
embedding at that same point realizes its actual arithmetic comparison.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AnabelianGeometry.ArithmeticIsomorphisms
open ProCGroups ProCGroups.ProC ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.WeightFiltration

local instance compactAlignedRetainedKernel
    {A B : Type*} [Group A] [TopologicalSpace A] [CompactSpace A]
    [Group B] [TopologicalSpace B] [T2Space B] (q : A →ₜ* B) :
    CompactSpace q.toMonoidHom.ker :=
  (ContinuousMonoidHom.isClosed_ker q).isClosedEmbedding_subtypeVal.compactSpace

/-- The actual marked base point equivalence is compatible with the chosen
coefficient comparison, with the quotient map evaluated on original lifts. -/
theorem exists_aligned_arithmeticProPMetabelian_basepoint
    (k κ Ω : Type) [Field k] [Field κ] [Field Ω]
    [Algebra k κ] [IsSepClosure k κ] [IsSepClosed κ]
    [IsAlgClosed Ω] [IsSepClosed Ω] {X : Scheme}
    (f : X ⟶ Spec (.of k)) [GeometricallyConnected f]
    {Λ : Type} [Field Λ] [IsSepClosed Λ]
    (x : Spec (.of Λ) ⟶ X) (xi : Spec (.of Ω) ⟶ X) (p : ℕ) [Fact p.Prime] :
    let q := arithmeticFundamentalGroupHom k κ f x
    let q' := arithmeticFundamentalGroupHom k κ f xi
    ∃ t : fiber x ≅ fiber xi,
      ∃ ht : ∀ g, q' (continuousConjAut t g) = q g,
      let e := arithmeticProPMetabelianCongr p q q' (continuousConjAut t) ht
      (∀ g, arithmeticProPMetabelianProjection p q' (e g) =
        arithmeticProPMetabelianProjection p q g) ∧
      let _AkΩ : Algebra k Ω := (Spec.preimage (xi ≫ f)).hom.toAlgebra
      ∃ b : κ →ₐ[k] Ω,
        let _AκΩ : Algebra κ Ω := b.toRingHom.toAlgebra
        let _hkκΩ : IsScalarTower k κ Ω :=
          IsScalarTower.of_algebraMap_eq (fun a => (b.commutes a).symm)
        let hbase : xi ≫ f = ξ k Ω := (Spec.map_preimage (xi ≫ f)).symm
        fieldFiberExtensionIso k κ Ω ≪≫ (eqToIso (congrArg fiber hbase)).symm =
          ((nonempty_fiber_iso (xi ≫ f) (ξ k κ)).some).symm := by
  intro q q'
  obtain ⟨t, ht⟩ := exists_arithmetic_preserving_fiberIso k κ f x xi
  refine ⟨t, ht, ?_⟩
  intro e
  constructor
  · intro y
    obtain ⟨g, rfl⟩ := arithmeticProPMetabelianMk_surjective p q y
    change arithmeticProPMetabelianProjection p q'
      (arithmeticProPMetabelianCongr p q q' (continuousConjAut t) ht
        (arithmeticProPMetabelianMk p q g)) = q g
    rw [arithmeticProPMetabelianCongr_apply_mk]
    exact ht g
  · intro AkΩ
    obtain ⟨b, hb⟩ := exists_arithmeticAlignedCoefficientEmbedding k κ Ω f xi
    refine ⟨b, ?_⟩
    intro AκΩ hkκΩ hbase
    exact hb.1

end AnabelianGeometry.WeightFiltration

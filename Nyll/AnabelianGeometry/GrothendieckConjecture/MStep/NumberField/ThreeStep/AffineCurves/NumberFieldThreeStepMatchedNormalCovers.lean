/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.CoverComparison.ArithmeticThreeStepCoverRepointing
public import Nyll.EtaleFundamentalGroups.GaloisCovers.ThreeStepCoverConjugatedConstants
public import Nyll.ProCGroups.Abelian.ThreeStepCoverConstantGroupTransport

/-! # Matched three-step quotients of the actual normal covers -/

public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale EtaleFundamentalGroups
open ProCGroups ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma
open ProCGroups.FiniteStepSolvableQuotients

namespace AnabelianGeometry.ArithmeticIsomorphisms

attribute [local instance] threeStepKernelCompact
  threeStepOpenSubgroupTopologicalGroup threeStepOpenSubgroupCompact

/-- Corresponding covering subgroups carry a mixed comparison at their
actual pointed arithmetic groups, with the same original representatives. -/
theorem exists_mixed_threeStepTransport_of_cover_inclusions
    (k E₁ E₂ K : Type) [Field k] [Field E₁] [Field E₂] [Field K]
    [Algebra k E₁] [Algebra k E₂] [Algebra E₁ K] [Algebra E₂ K] [Algebra k K]
    [IsScalarTower k E₁ K] [IsScalarTower k E₂ K] [IsGalois k K]
    [IsSepClosure k K] [IsSepClosure E₁ K] [IsSepClosure E₂ K]
    [FiniteDimensional k E₁] [FiniteDimensional k E₂]
    [IsAlgClosure E₁ K] [IsAlgClosure E₂ K]
    {S T A B : Scheme}
    (f : S ⟶ Spec (.of k)) (g : T ⟶ Spec (.of k))
    (c : A ⟶ Spec (.of E₁)) (d : B ⟶ Spec (.of E₂))
    [GeometricallyConnected c] [GeometricallyConnected d]
    (a : A ⟶ S) (b : B ⟶ T)
    (ha : a ≫ f = c ≫ Spec.algebraMap k E₁)
    (hb : b ≫ g = d ≫ Spec.algebraMap k E₂)
    {Ω Λ : Type} [Field Ω] [Field Λ] [IsSepClosed Ω] [IsSepClosed Λ]
    (x : Spec (.of Ω) ⟶ A) (y : Spec (.of Λ) ⟶ B) (sigma : Set ℕ) :
    let p := arithmeticFundamentalGroupHom k K f (x ≫ a)
    let q := arithmeticFundamentalGroupHom k K g (y ≫ b)
    let pA := arithmeticFundamentalGroupHom E₁ K c x
    let qB := arithmeticFundamentalGroupHom E₂ K d y
    ∀ (e : ArithmeticThreeStepQuotient p.ker ≃ₜ* ArithmeticThreeStepQuotient q.ker)
      (_he : ∀ z, arithmeticThreeStepProjection q (e z) = arithmeticThreeStepProjection p z)
      (H : OpenSubgroup (ArithmeticThreeStepQuotient p.ker))
      (_hFirst : arithmeticFirstKernel (arithmeticThreeStepProjection p).ker ≤ H.toSubgroup)
      (e₁ : π₁ᵉᵗ(x) ≃ₜ* threeStepCoverPreimage p H)
      (e₂ : π₁ᵉᵗ(y) ≃ₜ* threeStepCoverPreimage q (transportThreeStepCover p q e H)),
    (∀ z, (e₁ z : π₁ᵉᵗ(x ≫ a)) = fundamentalGroupHom a x z) →
    (∀ z, (e₂ z : π₁ᵉᵗ(y ≫ b)) = fundamentalGroupHom b y z) →
    ∃ (θ : E₁ ≃ₐ[k] E₂) (γ : Gal(K/k)) (D : Gal(K/E₁) ≃ₜ* Gal(K/E₂))
      (Ψ : ArithmeticQuotient sigma pA.ker ≃ₜ* ArithmeticQuotient sigma qB.ker),
      (∀ z, algebraMap E₂ K (θ z) = γ (algebraMap E₁ K z)) ∧
      (∀ z, (D z).restrictScalars k = γ * z.restrictScalars k * γ⁻¹) ∧
      (∀ z, arithmeticProjection sigma qB (Ψ z) = D (arithmeticProjection sigma pA z)) ∧
      ∀ u : π₁ᵉᵗ(x), ∀ v : π₁ᵉᵗ(y),
        arithmeticThreeStepMk q.ker (e₂ v).val = e (arithmeticThreeStepMk p.ker (e₁ u).val) →
        Ψ (arithmeticMk sigma pA.ker u) = arithmeticMk sigma qB.ker v := by
  intro p q pA qB e he H hFirst e₁ e₂ he₁ he₂
  obtain ⟨α, β, θ, D, hα, hβ, hθ, hD⟩ :=
    exists_constantComparisons_of_threeStep_cover_inclusions k E₁ E₂ K
      f g c d a b ha hb x y e he H e₁ e₂ he₁ he₂
  let r₁ : Gal(K/E₁) →* Gal(K/k) :=
    (MulAut.conj α⁻¹).toMonoidHom.comp (AlgEquiv.restrictScalarsHom k)
  let r₂ : Gal(K/E₂) →* Gal(K/k) :=
    (MulAut.conj β⁻¹).toMonoidHom.comp (AlgEquiv.restrictScalarsHom k)
  have hr₁ : Function.Injective r₁ :=
    (MulAut.conj α⁻¹).injective.comp (AlgEquiv.restrictScalars_injective k)
  have hR (z : Gal(K/E₁)) : r₂ (D z) = r₁ z := by
    change β⁻¹ * (D z).restrictScalars k * β = α⁻¹ * z.restrictScalars k * α
    rw [hD]
    group
  have hp (z : π₁ᵉᵗ(x)) : threeStepCoverOriginalProjection p H (e₁ z) = r₁ (pA z) := by
    change arithmeticFundamentalGroupHom k K f (x ≫ a) (e₁ z).val =
      α⁻¹ * (arithmeticFundamentalGroupHom E₁ K c x z).restrictScalars k * α
    rw [hα z]
    group
  have hq (z : π₁ᵉᵗ(y)) :
      threeStepCoverOriginalProjection q (transportThreeStepCover p q e H) (e₂ z) =
        r₂ (qB z) := by
    change arithmeticFundamentalGroupHom k K g (y ≫ b) (e₂ z).val =
      β⁻¹ * (arithmeticFundamentalGroupHom E₂ K d y z).restrictScalars k * β
    rw [hβ z]
    group
  obtain ⟨Ψ, hΨ, hRep⟩ := exists_threeStepCoverMixedTransport_of_constantGroupEquiv
    p q e he H hFirst sigma pA qB r₁ r₂ hr₁ D hR e₁ e₂ hp hq
  exact ⟨θ, β * α⁻¹, D, Ψ, hθ, hD, hΨ, hRep⟩

/-- At any chosen points on the corresponding covers, the transported
quotient, its representatives in the original three-step group, and its
coefficient comparison all come from the same original equivalence. -/
theorem exists_mixed_normalCoverTransport_of_arithmetic_threeStep
    (k E₁ E₂ K : Type) [Field k] [Field E₁] [Field E₂] [Field K]
    [Algebra k E₁] [Algebra k E₂] [Algebra E₁ K] [Algebra E₂ K] [Algebra k K]
    [IsScalarTower k E₁ K] [IsScalarTower k E₂ K] [IsGalois k K]
    [IsSepClosure k K] [IsSepClosure E₁ K] [IsSepClosure E₂ K]
    [FiniteDimensional k E₁] [FiniteDimensional k E₂]
    [IsAlgClosure E₁ K] [IsAlgClosure E₂ K]
    {S T : Scheme} [ConnectedSpace S] [ConnectedSpace T]
    (f : S ⟶ Spec (.of k)) (g : T ⟶ Spec (.of k))
    [GeometricallyConnected f] [GeometricallyConnected g]
    (A : FiniteEtale S) (B : FiniteEtale T) [IsConnected A] [IsConnected B]
    (c : A.left ⟶ Spec (.of E₁)) (d : B.left ⟶ Spec (.of E₂))
    [GeometricallyConnected c] [GeometricallyConnected d]
    (ha : A.hom ≫ f = c ≫ Spec.algebraMap k E₁)
    (hb : B.hom ≫ g = d ≫ Spec.algebraMap k E₂)
    {Ω Λ Ω' Λ' : Type} [Field Ω] [Field Λ] [Field Ω'] [Field Λ']
    [IsSepClosed Ω] [IsSepClosed Λ] [IsSepClosed Ω'] [IsSepClosed Λ']
    (xi : Spec (.of Ω) ⟶ S) (yi : Spec (.of Λ) ⟶ T)
    (x : Spec (.of Ω') ⟶ A.left) (y : Spec (.of Λ') ⟶ B.left)
    (a : (fiber xi).obj A) (b : (fiber yi).obj B) (sigma : Set ℕ) :
    let p₀ := arithmeticFundamentalGroupHom k K f xi
    let q₀ := arithmeticFundamentalGroupHom k K g yi
    let p := arithmeticFundamentalGroupHom k K f (x ≫ A.hom)
    let q := arithmeticFundamentalGroupHom k K g (y ≫ B.hom)
    let pA := arithmeticFundamentalGroupHom E₁ K c x
    let qB := arithmeticFundamentalGroupHom E₂ K d y
    ∀ (Φ : ArithmeticThreeStepQuotient p₀.ker ≃ₜ* ArithmeticThreeStepQuotient q₀.ker)
      (_hΦ : ∀ z, arithmeticThreeStepProjection q₀ (Φ z) =
        arithmeticThreeStepProjection p₀ z)
      (H : OpenSubgroup (ArithmeticThreeStepQuotient p₀.ker)) [H.toSubgroup.Normal],
    arithmeticFirstKernel (arithmeticThreeStepProjection p₀).ker ≤ H.toSubgroup →
    MulAction.stabilizer π₁ᵉᵗ(xi) a = (threeStepCoverPreimage p₀ H).toSubgroup →
    MulAction.stabilizer π₁ᵉᵗ(yi) b =
      (threeStepCoverPreimage q₀ (transportThreeStepCover p₀ q₀ Φ H)).toSubgroup →
    ∃ (s : fiber (x ≫ A.hom) ≅ fiber xi) (t : fiber (y ≫ B.hom) ≅ fiber yi)
      (θ : E₁ ≃ₐ[k] E₂) (γ : Gal(K/k)) (D : Gal(K/E₁) ≃ₜ* Gal(K/E₂))
      (Ψ : ArithmeticQuotient sigma pA.ker ≃ₜ* ArithmeticQuotient sigma qB.ker),
      (∀ z, q₀ (continuousConjAut t z) = q z) ∧
      (∀ z, p₀ (continuousConjAut s z) = p z) ∧
      (∀ z, algebraMap E₂ K (θ z) = γ (algebraMap E₁ K z)) ∧
      (∀ z, (D z).restrictScalars k = γ * z.restrictScalars k * γ⁻¹) ∧
      (∀ z, arithmeticProjection sigma qB (Ψ z) = D (arithmeticProjection sigma pA z)) ∧
      ∀ u : π₁ᵉᵗ(x), ∀ v : π₁ᵉᵗ(y),
        arithmeticThreeStepMk q₀.ker (continuousConjAut t (fundamentalGroupHom B.hom y v)) =
          Φ (arithmeticThreeStepMk p₀.ker
            (continuousConjAut s (fundamentalGroupHom A.hom x u))) →
        Ψ (arithmeticMk sigma pA.ker u) = arithmeticMk sigma qB.ker v := by
  intro p₀ q₀ p q pA qB Φ hΦ H hNormal hFirst haStab hbStab
  let H₂ := transportThreeStepCover p₀ q₀ Φ H
  let : H₂.toSubgroup.Normal := transportThreeStepCover_normal p₀ q₀ Φ H
  have hFirst₂ := transportThreeStepCover_first p₀ q₀ Φ hΦ H hFirst
  obtain ⟨s, hs, β₁, hβ₁, hπβ₁, hHₙ, hFirstₙ, e₁, he₁⟩ :=
    exists_arithmetic_threeStep_normalCover_repointing k K f xi A a x H hFirst haStab
  obtain ⟨t, ht, β₂, hβ₂, hπβ₂, _, _, e₂, he₂⟩ :=
    exists_arithmetic_threeStep_normalCover_repointing k K g yi B b y H₂ hFirst₂ hbStab
  let Hₙ := preimageOpenSubgroup (ContinuousMonoidHom.toContinuousMonoidHom β₁) H
  let e := β₁.trans (Φ.trans β₂.symm)
  let : Hₙ.toSubgroup.Normal := hHₙ
  obtain ⟨he, _, htransport⟩ := paired_threeStep_repointing_cover_transport
    p₀ q₀ p q β₁ β₂ hπβ₁ hπβ₂ Φ hΦ H
  obtain ⟨e₂ₙ, he₂ₙ⟩ := htransport (fundamentalGroupHom B.hom y) e₂ he₂
  obtain ⟨θ, γ, D, Ψ, hθ, hD, hΨ, hRep⟩ :=
    exists_mixed_threeStepTransport_of_cover_inclusions k E₁ E₂ K
      f g c d A.hom B.hom ha hb x y sigma e he Hₙ hFirstₙ e₁ e₂ₙ he₁ he₂ₙ
  refine ⟨s, t, θ, γ, D, Ψ, ht, hs, hθ, hD, hΨ, ?_⟩
  intro u v huv
  apply hRep
  rw [he₁, he₂ₙ]
  apply β₂.injective
  change β₂ (arithmeticThreeStepMk q.ker (fundamentalGroupHom B.hom y v)) =
    β₂ (β₂.symm (Φ (β₁ (arithmeticThreeStepMk p.ker (fundamentalGroupHom A.hom x u)))))
  rw [β₂.apply_symm_apply, hβ₁, hβ₂]
  exact huv

end AnabelianGeometry.ArithmeticIsomorphisms

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MarkedQuotients.MixedGeometricRepresentative
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.ThreeStepQuotients.ThreeStepMixedOuter
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.NumberField.MixedQuotient.PuncturedCurves.GeometricAbelianCoefficientAction
public import Nyll.ProCGroups.Abelian.ThreeStepMatchedGeometricRepresentatives

/-! # Geometric abelian covariance of the actual three-step cover comparison -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open ProCGroups ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.ArithmeticIsomorphisms

/-- Three-step transport on both actual cover inclusions gives a square
on the full geometric abelianizations. Its matched representatives retain
the labels needed for deck covariance on the same covers. -/
theorem threeStep_matched_geometricCoverAbelianActions
    (k E K : Type) [Field k] [Field E] [Field K]
    [Algebra k E] [Algebra E K] [Algebra k K] [IsScalarTower k E K]
    [IsSepClosure k K] [IsSepClosure E K]
    {X Y A B : Scheme} [CompactSpace X] [QuasiSeparatedSpace X]
    [CompactSpace Y] [QuasiSeparatedSpace Y]
    [CompactSpace A] [QuasiSeparatedSpace A] [CompactSpace B] [QuasiSeparatedSpace B]
    (f : X ⟶ Spec (.of k)) (g : Y ⟶ Spec (.of k))
    (c : A ⟶ Spec (.of E)) (d : B ⟶ Spec (.of E)) :
    let b := Spec.algebraMap k K
    let e := Spec.algebraMap E K
    let Xbar := (pullback b f : Scheme)
    let Ybar := (pullback b g : Scheme)
    let Abar := (pullback e c : Scheme)
    let Bbar := (pullback e d : Scheme)
    ∀ [ConnectedSpace Xbar] [ConnectedSpace Ybar] [ConnectedSpace Abar] [ConnectedSpace Bbar]
      {Ω₁ Ω₂ Λ₁ Λ₂ : Type} [Field Ω₁] [Field Ω₂] [Field Λ₁] [Field Λ₂]
      [IsSepClosed Ω₁] [IsSepClosed Ω₂] [IsSepClosed Λ₁] [IsSepClosed Λ₂]
      (x : Spec (.of Ω₁) ⟶ Xbar) (y : Spec (.of Ω₂) ⟶ Ybar)
      (a : Spec (.of Λ₁) ⟶ Abar) (b' : Spec (.of Λ₂) ⟶ Bbar)
      (v₁ : Abar ⟶ Xbar) (v₂ : Bbar ⟶ Ybar)
      (t₁ : fiber (a ≫ v₁) ≅ fiber x) (t₂ : fiber (b' ≫ v₂) ≅ fiber y)
      (sigma : Set ℕ),
    let jX := fundamentalGroupHom (pullback.snd b f) x
    let jY := fundamentalGroupHom (pullback.snd b g) y
    let jA := fundamentalGroupHom (pullback.snd e c) a
    let jB := fundamentalGroupHom (pullback.snd e d) b'
    let p := arithmeticFundamentalGroupHom k K f (x ≫ pullback.snd b f)
    let q := arithmeticFundamentalGroupHom k K g (y ≫ pullback.snd b g)
    let pA := arithmeticFundamentalGroupHom E K c (a ≫ pullback.snd e c)
    let qB := arithmeticFundamentalGroupHom E K d (b' ≫ pullback.snd e d)
    ∀ (i₁ : π₁ᵉᵗ(a ≫ pullback.snd e c) →* π₁ᵉᵗ(x ≫ pullback.snd b f))
      (i₂ : π₁ᵉᵗ(b' ≫ pullback.snd e d) →* π₁ᵉᵗ(y ≫ pullback.snd b g)),
    (∀ z, p (i₁ z) = (pA z).restrictScalars k) →
    (∀ z, q (i₂ z) = (qB z).restrictScalars k) →
    (∀ z, i₁ (jA z) = jX (t₁.conjAut (fundamentalGroupHom v₁ a z))) →
    (∀ z, i₂ (jB z) = jY (t₂.conjAut (fundamentalGroupHom v₂ b' z))) →
    ∀ (Φ : ArithmeticThreeStepQuotient p.ker ≃ₜ* ArithmeticThreeStepQuotient q.ker)
      (hΦ : ∀ z, arithmeticThreeStepProjection q (Φ z) = arithmeticThreeStepProjection p z)
      (Ψ : ArithmeticQuotient sigma pA.ker ≃ₜ* ArithmeticQuotient sigma qB.ker)
      (hΨ : ∀ z, arithmeticProjection sigma qB (Ψ z) = arithmeticProjection sigma pA z),
    (∀ u v, arithmeticThreeStepMk q.ker (i₂ v) = Φ (arithmeticThreeStepMk p.ker (i₁ u)) →
      Ψ (arithmeticMk sigma pA.ker u) = arithmeticMk sigma qB.ker v) →
    (∀ u, ∃ v, arithmeticThreeStepMk q.ker (i₂ v) = Φ (arithmeticThreeStepMk p.ker (i₁ u))) →
    let A₀ := geometricAbelianEquivOfMixed E K c d a b' sigma Ψ hΨ
    let F := mixedEquivOfThreeStep sigma p q Φ hΦ
    let F₀ := geometricAbelianEquivOfMixed k K f g x y sigma F
      (mixedEquivOfThreeStep_over_base sigma p q Φ hΦ)
    let L₁ (z : π₁ᵉᵗ(a)) := arithmeticThreeStepMk p.ker (i₁ (jA z))
    let L₂ (z : π₁ᵉᵗ(b')) := arithmeticThreeStepMk q.ker (i₂ (jB z))
    (∀ u, ∃ v, L₂ v = Φ (L₁ u)) ∧
    (∀ u v, L₂ v = Φ (L₁ u) →
      A₀ (TopologicalAbelianization.mk _ u) = TopologicalAbelianization.mk _ v) ∧
    (geometricAbelianMap b' y v₂ t₂).comp (ContinuousMonoidHom.toContinuousMonoidHom A₀) =
      (ContinuousMonoidHom.toContinuousMonoidHom F₀).comp (geometricAbelianMap a x v₁ t₁) := by
  intro b e Xbar Ybar Abar Bbar hXbar hYbar hAbar hBbar
    Ω₁ Ω₂ Λ₁ Λ₂ hΩ₁ hΩ₂ hΛ₁ hΛ₂ hsΩ₁ hsΩ₂ hsΛ₁ hsΛ₂ x y a b' v₁ v₂ t₁ t₂ sigma
    jX jY jA jB p q pA qB i₁ i₂ hp hq hSquare₁ hSquare₂ Φ hΦ Ψ hΨ hRep hLift
    A₀ F F₀ L₁ L₂
  let r : Gal(K/E) →* Gal(K/k) := AlgEquiv.restrictScalarsHom k
  have hr : Function.Injective r := AlgEquiv.restrictScalars_injective k
  have hGeoA := arithmetic_exactSequence_of_isSepClosure E K A c a
  have hGeoB := arithmetic_exactSequence_of_isSepClosure E K B d b'
  have hGeo : ∀ u, ∃ v, L₂ v = Φ (L₁ u) :=
    exists_matched_geometric_cover_representative p q pA.toMonoidHom qB.toMonoidHom r hr i₁ i₂
      (MonoidHom.ext hp) (MonoidHom.ext hq) jA.toMonoidHom jB.toMonoidHom
      hGeoA.2.2.symm hGeoB.2.2.symm Φ hΦ hLift
  have hAb (u v) (h : L₂ v = Φ (L₁ u)) :
      A₀ (TopologicalAbelianization.mk _ u) = TopologicalAbelianization.mk _ v :=
    geometricAbelianEquivOfMixed_apply_mk_of_matched_representatives E K c d a b' sigma
      Ψ hΨ u v (hRep (jA u) (jB v) h)
  refine ⟨hGeo, hAb, ?_⟩
  apply TopologicalAbelianization.hom_ext
  intro u
  obtain ⟨v, hv⟩ := hGeo u
  change geometricAbelianMap b' y v₂ t₂ (A₀ (TopologicalAbelianization.mk _ u)) =
    F₀ (TopologicalAbelianization.mk _ (t₁.conjAut (fundamentalGroupHom v₁ a u)))
  rw [hAb u v hv]
  change TopologicalAbelianization.mk _ (t₂.conjAut (fundamentalGroupHom v₂ b' v)) = _
  symm
  apply geometricAbelianEquivOfMixed_apply_mk_of_matched_representatives k K f g x y sigma
  apply mixedEquivOfThreeStep_apply_mk_of_eq sigma p q Φ hΦ
  symm
  change arithmeticThreeStepMk q.ker (jY (t₂.conjAut (fundamentalGroupHom v₂ b' v))) =
    Φ (arithmeticThreeStepMk p.ker (jX (t₁.conjAut (fundamentalGroupHom v₁ a u))))
  rw [← hSquare₁ u, ← hSquare₂ v]
  exact hv

end AnabelianGeometry.ArithmeticIsomorphisms

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.RelativeClosedComparisonModPower
public import Nyll.EtaleFundamentalGroups.GeometricFiber.BasePoint

/-! # The actual lifted split-field isomorphism induces the comparison modulo the modulus -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AnabelianGeometry.ArithmeticIsomorphisms
open ProCGroups ProCGroups.ProC ProCGroups.Abelian

namespace AnabelianGeometry.WeightFiltration

/-- The two actual projection squares of the lifted isomorphism identify
its original geometric action. The comparison from prime-field reconstruction
is used on the same residue points and transported through their specified
kernel equivalence. -/
theorem liftedPlaceGenericAbelianMap_modPowers
    {R K Q₁ Q₂ W₁ W₂ X₁ X₂ Y₁ Y₂ : Scheme}
    (f : Q₁ ⟶ R) (g : Q₂ ⟶ R) (s : K ⟶ R)
    (I : Q₁ ≅ Q₂) (hI : I.hom ≫ g = f)
    (Iη : W₁ ≅ W₂) (a : W₁ ⟶ Q₁) (a' : W₂ ⟶ Q₂)
    (hη : Iη.hom ≫ a' = a ≫ I.hom)
    (P : W₁ ⟶ X₁) (Q : W₂ ⟶ X₂) (F : X₁ ≅ X₂)
    (hF : P ≫ F.hom = Iη.hom ≫ Q)
    (J₁ : pullback s f ≅ Y₁) (J₂ : pullback s g ≅ Y₂) (Fₛ : Y₁ ≅ Y₂)
    (hFₛ : J₁.hom ≫ Fₛ.hom = (coefficientBaseChangeSchemeIso s f g I hI).hom ≫ J₂.hom)
    [ConnectedSpace W₂] [ConnectedSpace (pullback s g : Scheme)] [ConnectedSpace Y₂]
    {Ω Λ Ω₀ Λ₀ U V U₀ V₀ : Type}
    [Field Ω] [Field Λ] [Field Ω₀] [Field Λ₀]
    [Field U] [Field V] [Field U₀] [Field V₀]
    [IsSepClosed Ω] [IsSepClosed Λ] [IsSepClosed U] [IsSepClosed V]
    [IsSepClosed U₀] [IsSepClosed V₀]
    (x : Spec (.of Ω) ⟶ W₁) (y : Spec (.of Λ) ⟶ W₂)
    (x₀ : Spec (.of Ω₀) ⟶ X₁) (y₀ : Spec (.of Λ₀) ⟶ X₂)
    (u : Spec (.of U) ⟶ pullback s f) (v : Spec (.of V) ⟶ pullback s g)
    (u₀ : Spec (.of U₀) ⟶ Y₁) (v₀ : Spec (.of V₀) ⟶ Y₂)
    (tP : fiber (x ≫ P) ≅ fiber x₀) (tQ : fiber (y ≫ Q) ≅ fiber y₀)
    (tJ₁ : fiber (u ≫ J₁.hom) ≅ fiber u₀) (tJ₂ : fiber (v ≫ J₂.hom) ≅ fiber v₀)
    (t₁ : fiber (x ≫ a) ≅ fiber (u ≫ pullback.snd s f))
    (t₂ : fiber (y ≫ a') ≅ fiber (v ≫ pullback.snd s g))
    {A B B₀ : Type 1} [CommGroup A] [CommGroup B] [CommGroup B₀]
    [TopologicalSpace A] [TopologicalSpace B]
    [IsTopologicalGroup A] [IsTopologicalGroup B] [T2Space A] [T2Space B] [CompactSpace B]
    (p N : ℕ) [Fact p.Prime] (hpN : ¬ p ∣ N) (Φs : A →ₜ* B)
    (hPrimeTo : Function.Surjective (AbelianProSigmaQuotient.map (Set.singleton p)ᶜ
      (fundamentalGroupHom (pullback.snd s f) u)))
    (r₁ : π₁ᵉᵗ(u ≫ pullback.snd s f) →ₜ* A)
    (r₂ : π₁ᵉᵗ(v ≫ pullback.snd s g) →ₜ* B)
    (d : TopologicalAbelianization (Aut (fiber u₀)) →ₜ* A)
    (e : TopologicalAbelianization (Aut (fiber v₀)) →ₜ* B)
    (hd : ∀ z : π₁ᵉᵗ(u), d (geometricAbelianMap u u₀ J₁.hom tJ₁
      (TopologicalAbelianization.mk _ z)) = r₁ (fundamentalGroupHom (pullback.snd s f) u z))
    (he : ∀ z : π₁ᵉᵗ(v), e (geometricAbelianMap v v₀ J₂.hom tJ₂
      (TopologicalAbelianization.mk _ z)) = r₂ (fundamentalGroupHom (pullback.snd s g) v z))
    (E : B ≃* B₀)
    (hGC : ∀ (t : fiber (u₀ ≫ Fₛ.hom) ≅ fiber v₀)
        (z : TopologicalAbelianization (Aut (fiber u₀))),
      let q := QuotientGroup.mk' (powMonoidHom (α := B₀) N).range
      q (E (e (geometricAbelianMap u₀ v₀ Fₛ.hom t z))) = q (E (Φs (d z)))) :
    let X := TopologicalAbelianization (Aut (fiber x))
    let Y := TopologicalAbelianization (Aut (fiber y))
    let X₀ := TopologicalAbelianization (Aut (fiber x₀))
    let Y₀ := TopologicalAbelianization (Aut (fiber y₀))
    let α := (ContinuousMonoidHom.toContinuousMonoidHom (continuousConjAut t₁)).comp
      (fundamentalGroupHom a x)
    let β := (ContinuousMonoidHom.toContinuousMonoidHom (continuousConjAut t₂)).comp
      (fundamentalGroupHom a' y)
    let sp₁ := TopologicalAbelianization.lift (r₁.comp α)
    let sp₂ := TopologicalAbelianization.lift (r₂.comp β)
    ∀ (EP : X ≃ₜ* X₀) (EQ : Y ≃ₜ* Y₀),
      (∀ z, EP z = geometricAbelianMap x x₀ P tP z) →
      (∀ z, EQ z = geometricAbelianMap y y₀ Q tQ z) →
    ∀ (Φ₀ : X₀ ≃ₜ* Y₀) [Finite (Y₀ ⧸ (powMonoidHom (α := Y₀) N).range)],
      Function.Surjective sp₂ →
      HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p) sp₂.toMonoidHom.ker →
      (∀ z : X, sp₂ (EQ.symm (Φ₀ (EP z))) = Φs (sp₁ z)) →
      ∀ (t₀ : fiber (x₀ ≫ F.hom) ≅ fiber y₀) (z : X₀),
        let q := QuotientGroup.mk' (powMonoidHom (α := Y₀) N).range
        q (geometricAbelianMap x₀ y₀ F.hom t₀ z) = q (Φ₀ z) := by
  intro X Y X₀ Y₀ α β sp₁ sp₂ EP EQ hEP hEQ Φ₀ hFinite hSurj hProP hSpec t₀
  let Iₛ := coefficientBaseChangeSchemeIso s f g I hI
  obtain ⟨tη⟩ := nonempty_fiber_iso (x ≫ Iη.hom) y
  obtain ⟨ts⟩ := nonempty_fiber_iso (u ≫ Iₛ.hom) v
  obtain ⟨tGC⟩ := nonempty_fiber_iso (u₀ ≫ Fₛ.hom) v₀
  let ψ : B →* B ⧸ (powMonoidHom (α := B) N).range := QuotientGroup.mk' _
  have hGC' (z : TopologicalAbelianization (Aut (fiber u₀))) :
      ψ (e (geometricAbelianMap u₀ v₀ Fₛ.hom tGC z)) = ψ (Φs (d z)) :=
    powerQuotientEq_of_mulEquiv E N _ _ (hGC tGC z)
  have hClosed := relativeClosedRepresentative_modPowers_of_residueSquare
    J₁.hom J₂.hom Iₛ.hom Fₛ.hom hFₛ (pullback.snd s f) (pullback.snd s g)
    u v u₀ v₀ tJ₁ tJ₂ ts tGC N Φs r₁ r₂ d e hd he hGC'
  exact originalGeometricAbelianMap_modPowers_of_liftedResidueComparison
    a a' (pullback.snd s f) (pullback.snd s g) Iη.hom Iₛ.hom I.hom hη
    (coefficientBaseChangeSchemeIso_snd s f g I hI)
    P Q F.hom hF x y u v x₀ y₀ tη ts t₁ t₂ tP tQ t₀
    p N hpN Φs hPrimeTo r₁ r₂ hClosed EP EQ hEP hEQ Φ₀ hSurj hProP hSpec

end AnabelianGeometry.WeightFiltration

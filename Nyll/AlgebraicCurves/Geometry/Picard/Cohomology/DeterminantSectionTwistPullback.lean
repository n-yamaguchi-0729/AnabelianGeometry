/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgEquivZeroCut
public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.SectionsOf
public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveFiniteMapData
public import Nyll.SchemeTheory.Modules.LocallyFreeOfRank
public import Nyll.SchemeTheory.Modules.ExteriorPower.Det
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.IdealSheafModule
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.AlgebraicCurves.Geometry.Picard.Theta.ThetaBundle
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.Cartier
public import Nyll.AlgebraicCurves.Geometry.Picard.Cohomology.ShortExactPushforwardTensorIdealOfSection
public import Nyll.AlgebraicCurves.Geometry.Picard.Cohomology.LocallyFreePushforwardFibre
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Determinants.DetSuccIsoDetTensor
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Tensor.InvertibleTensor
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealInvertibleModule
public import Nyll.AlgebraicCurves.Geometry.Schemes.Morphisms.HomInvertibleKerCompEqId

/-! # Determinants and pullback along a section -/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory NeronModelInfra

universe u

namespace AlgebraicGeometry.RelPicard

/-- Change all three objects before taking determinants, so that the rank and
line bundle hypotheses apply to the stated objects directly. -/
theorem det_of_presented_sequence {X : Scheme.{u}} {A B L : X.Modules} {n : ℕ}
    (S : ShortComplex X.Modules) (exactS : S.ShortExact)
    (a : S.X₁ ≅ A) (b : S.X₂ ≅ B) (l : S.X₃ ≅ L)
    (left : Scheme.Modules.IsLocallyFreeOfRank n A)
    (middle : Scheme.Modules.IsLocallyFreeOfRank (n + 1) B)
    (right : Scheme.Modules.IsInvertible L) :
    Nonempty (Scheme.Modules.det (n + 1) B ≅ Scheme.Modules.det n A ⊗ L) := by
  let D := ShortComplex.mk (a.inv ≫ S.f ≫ b.hom) (b.inv ≫ S.g ≫ l.hom) (by
    rw [Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, ← Category.assoc S.f, S.zero,
      zero_comp, comp_zero])
  let i : S ≅ D := ShortComplex.isoMk a b l
    (by change a.hom ≫ a.inv ≫ S.f ≫ b.hom = _; rw [Iso.hom_inv_id_assoc])
    (by change b.hom ≫ b.inv ≫ S.g ≫ l.hom = _; rw [Iso.hom_inv_id_assoc])
  exact Scheme.Modules.nonempty_det_succ_iso_det_tensor_of_shortExact D
    (ShortComplex.shortExact_of_iso i exactS) left middle right

theorem nonempty_det_pushforward_iso_det_pushforward_tensor_idealOfSection_tensor_pullback
    (R : Type u) [CommRing R] [IsNoetherianRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of
      R))
    [IsProper c] [SmoothOfRelativeDimension 1 c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (h𝔉 : ∀ m₀ : ℕ, ∃ 𝔉 : SmoothProperCurve.FiniteMapData c ε, m₀ ≤ 𝔉.m)
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) [LocallyOfFiniteType t]
    (p : T ⟶ pullback c t) (hp : p ≫ pullback.snd c t = 𝟙 T)
    (F : (pullback c t).Modules) (hF : Scheme.Modules.IsInvertible F) (n : ℕ)
    (hfib : ∀ (k : Type u) [Field k] (s : Spec (CommRingCat.of k) ⟶ T)
      (𝒲 : (pullback (pullback.snd c t) s).TwoAffineOpenCover),
      Subsingleton (𝒲.sectionsOf (fibreAt c t s) (fibreModule c t s (F ⊗ p.ker.module))).H1 ∧
        Module.finrank k (𝒲.sectionsOf (fibreAt c t s) (fibreModule c t s (F ⊗ p.ker.module))).H0 =
          n)
    (hfib' : ∀ (k : Type u) [Field k] (s : Spec (CommRingCat.of k) ⟶ T)
      (𝒲 : (pullback (pullback.snd c t) s).TwoAffineOpenCover),
      Subsingleton (𝒲.sectionsOf (fibreAt c t s) (fibreModule c t s F)).H1 ∧
        Module.finrank k (𝒲.sectionsOf (fibreAt c t s) (fibreModule c t s F)).H0 = n + 1) :
    Nonempty (Scheme.Modules.det (n + 1) ((Scheme.Modules.pushforward (pullback.snd c t)).obj F) ≅
      Scheme.Modules.det n ((Scheme.Modules.pushforward (pullback.snd c t)).obj (F ⊗ p.ker.module))
        ⊗
        (Scheme.Modules.pullback p).obj F) := by
  have : SmoothOfRelativeDimension 1 (pullback.snd c t) :=
    (smoothOfRelativeDimension_isStableUnderBaseChange 1).of_isPullback
      (IsPullback.of_hasPullback c t) inferInstance
  obtain ⟨S, exactS, ⟨a⟩, ⟨b⟩, ⟨l⟩⟩ :=
    exists_shortExact_pushforward_tensor_idealOfSection_of_forall_fibre R c ε h𝔉 t p hp F hF n hfib
  have line := hF.tensor (Scheme.Hom.isInvertible_ker_of_comp_eq_id p hp).isInvertible_module
  exact det_of_presented_sequence S exactS a b l
    (isLocallyFreeOfRank_pushforward_of_forall_fibre R c ε h𝔉 t _ line n hfib)
    (isLocallyFreeOfRank_pushforward_of_forall_fibre R c ε h𝔉 t F hF _ hfib') (hF.pullback p)

end AlgebraicGeometry.RelPicard

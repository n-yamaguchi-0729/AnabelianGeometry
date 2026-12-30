/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.FiniteEtale.Local.OfTargetLocalizations
public import Nyll.SchemeTheory.LocalGeometry.EtaleStalkPrimeLocalization
public import Mathlib.AlgebraicGeometry.Noetherian
public import Nyll.SchemeTheory.FiniteEtale.Basic
import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.EtaleDescent

/-!
# Finite etaleness from the punctured locus and boundary stalks

For a morphism of finite presentation, formal etaleness of every stalk is
enough to recover etaleness.  Combining this with the finite-presentation
consequence of finiteness over a locally Noetherian target gives a boundary
criterion: a finite morphism which is etale on an open set is finite etale as
soon as its stalk maps at the complementary points are formally etale.

The local input is deliberately only formal etaleness.  In applications to a
normalization, this is the part supplied by punctured purity after identifying
the localized normalization with the canonical local extension.
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace EtaleFundamentalGroups

universe u

open AlgebraicGeometry

/-- A locally finitely presented scheme morphism whose stalk maps are all
formally etale is etale. -/
theorem etale_of_stalkMap_formallyEtale
    {Y X : Scheme.{u}} (f : Y ⟶ X) [LocallyOfFinitePresentation f]
    (hstalk : ∀ y : Y, (f.stalkMap y).hom.FormallyEtale) :
    Etale f := by
  let P := stalkwise @RingHom.FormallyEtale
  let : P.RespectsIso :=
    stalkwise_respectsIso AlgebraicGeometry.formallyEtale_respectsIso
  let : IsZariskiLocalAtTarget P :=
    stalkwiseIsZariskiLocalAtTarget_of_respectsIso
      AlgebraicGeometry.formallyEtale_respectsIso
  let : IsZariskiLocalAtSource P :=
    stalkwise_isZariskiLocalAtSource_of_respectsIso
      AlgebraicGeometry.formallyEtale_respectsIso
  refine ⟨fun {U} hU {V} hV hVU ↦ ?_⟩
  let := (f.appLE U V hVU).hom.toAlgebra
  let : Algebra.FinitePresentation Γ(X, U) Γ(Y, V) := f.finitePresentation_appLE hU hV hVU
  change Algebra.Etale Γ(X, U) Γ(Y, V)
  apply etale_of_formallyEtale_localizationsAtPrime_all_maximalIdeals
    (R := Γ(X, U)) (S := Γ(Y, V))
  intro Q hQ
  have hres : P (f.resLE U V hVU) :=
    IsZariskiLocalAtSource.resLE hVU hstalk
  let e : Arrow.mk (f.resLE U V hVU) ≅
    Arrow.mk (Spec.map (CommRingCat.ofHom (f.appLE U V hVU).hom)) :=
    Arrow.isoMk hV.isoSpec hU.isoSpec (by
      change V.toSpecΓ ≫ Spec.map (f.appLE U V hVU) =
        f.resLE U V hVU ≫ U.toSpecΓ
      exact Scheme.Opens.toSpecΓ_SpecMap_appLE f U V hVU)
  have hspec : P (Spec.map (CommRingCat.ofHom (f.appLE U V hVU).hom)) :=
    (P.arrow_mk_iso_iff e).mp hres
  change (Localization.localRingHom
    (Ideal.comap (f.appLE U V hVU).hom Q) Q
    (f.appLE U V hVU).hom rfl).FormallyEtale
  exact (stalkwise_SpecMap_iff AlgebraicGeometry.formallyEtale_respectsIso
    (CommRingCat.ofHom (f.appLE U V hVU).hom)).mp hspec Q hQ.isPrime

/-- Boundary criterion for finite etaleness.  It is enough to know etaleness
over an open set and formal etaleness of the original stalk maps over its
complement. -/
theorem isFiniteEtale_of_isFinite_of_restrict_etale_of_boundary_stalkMap_formallyEtale
    {Y X : Scheme.{u}} [IsLocallyNoetherian X]
    (f : Y ⟶ X) [IsFinite f] (U : X.Opens)
    (hU : Etale (f ∣_ U))
    (hboundary : ∀ y : Y, f y ∉ U → (f.stalkMap y).hom.FormallyEtale) :
    IsFiniteEtale f := by
  refine (isFiniteEtale_iff f).mpr ⟨inferInstance, etale_of_stalkMap_formallyEtale f ?_⟩
  intro y
  by_cases hy : f y ∈ U
  · let yU : f ⁻¹ᵁ U := ⟨y, hy⟩
    let : Etale (f ∣_ U) := hU
    have hlocal : ((f ∣_ U).stalkMap yU).hom.FormallyEtale := by
      change @Algebra.FormallyEtale _ _ _ _
        ((f ∣_ U).stalkMap yU).hom.toAlgebra
      exact (f ∣_ U).stalkMap_formallyEtale_of_etale yU
    exact (AlgebraicGeometry.formallyEtale_respectsIso.arrow_mk_iso_iff
      (morphismRestrictStalkMap f U yU)).mp hlocal
  · exact hboundary y hy

end EtaleFundamentalGroups

end

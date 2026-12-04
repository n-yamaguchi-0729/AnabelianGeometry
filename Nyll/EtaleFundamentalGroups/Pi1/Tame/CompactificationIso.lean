/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Inertia.SourcePlaceRestriction
public import Nyll.EtaleFundamentalGroups.Inertia.Tame.SuppliedPlaceWildImage
public import Nyll.EtaleFundamentalGroups.Pi1.Tame.FundamentalGroup
public import Nyll.ProCGroups.Abelian.ArithmeticPrimaryGeometricKernel

/-! # Tame fundamental groups for isomorphic compactifications of an open -/

public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicCurve
open EtaleFundamentalGroups.Inertia ProCGroups ProCGroups.Abelian

namespace EtaleFundamentalGroups.Tame

attribute [local instance] AlgebraicGeometry.FiniteEtale.genericPoint_isDominant
  AlgebraicGeometry.Scheme.Hom.isDominant_of_isOpenImmersion

section Places

variable {k F : Type} [Field k] [Field F] [Algebra k F]
  {C D : Scheme} [IsIntegral C] [IsIntegral D]
  (c : C ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c]
  (d : D ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 d]
  (E : C ≅ D)
  (P : Spec (.of F) ⟶ C) [IsDominant P] [IsPreimmersion P]
  (Q : Spec (.of F) ⟶ D) [IsDominant Q] [IsPreimmersion Q]

private theorem closedPointSourcePlace_eq_of_iso
    (h : P ≫ E.hom = Q) (hP : P ≫ c = ξ k F) (hQ : Q ≫ d = ξ k F)
    (x : closedPoints C) (y : closedPoints D) (hy : E.hom x.val = y.val) :
    closedPointSourcePlace c P hP x = closedPointSourcePlace d Q hQ y := by
  obtain ⟨x, hx⟩ := x
  obtain ⟨y, hyClosed⟩ := y
  change E.hom x = y at hy
  subst y
  let : Algebra (C.presheaf.stalk x) F := genericFieldSourceStalkAlgebra P x
  let : Algebra (D.presheaf.stalk (E.hom x)) F :=
    genericFieldSourceStalkAlgebra Q (E.hom x)
  have hSource : P ≫ E.hom = Spec.map (CommRingCat.ofHom (algebraMap F F)) ≫ Q := by
    rw [h]
    change Q = Spec.map (𝟙 (CommRingCat.of F)) ≫ Q
    rw [Spec.map_id, Category.id_comp]
  have hCoeff : (algebraMap (C.presheaf.stalk x) F).comp (E.hom.stalkMap x).hom =
      algebraMap (D.presheaf.stalk (E.hom x)) F := by
    have hCoeff := genericFieldSourceStalkMap_comp Q P E.hom hSource x
    exact hCoeff.trans (RingHom.id_comp _)
  apply Place.ext
  apply ValuationSubring.toSubring_injective
  rw [← closedPointSourcePlace_range c P hP ⟨x, hx⟩,
    ← closedPointSourcePlace_range d Q hQ ⟨E.hom x, hyClosed⟩]
  apply Subring.ext
  intro a
  constructor
  · rintro ⟨b, rfl⟩
    obtain ⟨w, rfl⟩ := (ConcreteCategory.bijective_of_isIso (E.hom.stalkMap x)).surjective b
    exact ⟨w, (RingHom.congr_fun hCoeff w).symm⟩
  · rintro ⟨b, rfl⟩
    exact ⟨E.hom.stalkMap x b, RingHom.congr_fun hCoeff b⟩

end Places

section Wild

variable {k : Type} [Field k] {C D U : Scheme} [IsIntegral C] [IsIntegral D] [IsIntegral U]
  (c : C ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c]
  (d : D ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 d]
  (i : U ⟶ C) [IsOpenImmersion i] (E : C ≅ D)

local notation "j" => i ≫ E.hom
local notation "F" => U.functionField
local notation "Λ" => SeparableClosure F
local notation "p" => U.fromSpecStalk (genericPoint U)
local notation "ξ₀" => ξ F Λ ≫ p

private theorem boundaryWildKernel_eq_of_compactificationIso
    (hE : E.hom ≫ d = c) (r : ℕ) [Fact r.Prime] [CharP k r] :
    boundaryWildKernel k F Λ c i p = boundaryWildKernel k F Λ d j p := by
  let : Algebra k F := (baseToFunctionField (i ≫ c)).toAlgebra
  have hP : (p ≫ i) ≫ c = ξ k F :=
    (Category.assoc _ _ _).trans (fromSpecStalk_genericPoint_comp_base (i ≫ c))
  have hQ : (p ≫ j) ≫ d = ξ k F := by
    rw [Category.assoc, Category.assoc, hE]
    exact hP
  let H := E.hom.homeomorph
  have hClosed (x : C) : IsClosed ({E.hom x} : Set D) ↔ IsClosed ({x} : Set C) := by
    change IsClosed ({H x} : Set D) ↔ IsClosed ({x} : Set C)
    rw [← Set.image_singleton]
    exact H.isClosed_image
  have hBoundary (x : C) : E.hom x ∉ Set.range j ↔ x ∉ Set.range i := by
    apply not_congr
    constructor
    · rintro ⟨u, h⟩
      exact ⟨u, H.injective h⟩
    · rintro ⟨u, rfl⟩
      exact ⟨u, rfl⟩
  have hWild (x : C) (hx : IsClosed ({x} : Set C)) :
      normalizationWildImageAt k F Λ c i p x hx =
        normalizationWildImageAt k F Λ d j p (E.hom x) ((hClosed x).mpr hx) := by
    let xC : closedPoints C := ⟨x, mem_closedPoints_iff.mpr hx⟩
    let xD : closedPoints D := ⟨E.hom x, mem_closedPoints_iff.mpr ((hClosed x).mpr hx)⟩
    have hPlace := closedPointSourcePlace_eq_of_iso c d E (p ≫ i) (p ≫ j)
      (Category.assoc _ _ _) hP hQ xC xD rfl
    rw [normalizationWildImageAt_eq_iSup_suppliedPlaceWild k F Λ c i p hP r xC,
      normalizationWildImageAt_eq_iSup_suppliedPlaceWild k F Λ d j p hQ r xD, hPlace]
  unfold boundaryWildKernel
  apply congrArg (fun s : Set (π₁ᵉᵗ(ξ₀)) => (Subgroup.normalClosure s).topologicalClosure)
  ext z
  constructor
  · rintro ⟨x, hx, hb, hz⟩
    exact ⟨E.hom x, (hClosed x).mpr hx, (hBoundary x).mpr hb, hWild x hx ▸ hz⟩
  · rintro ⟨y, hy, hb, hz⟩
    obtain ⟨x, rfl⟩ := H.surjective y
    have hx := (hClosed x).mp hy
    exact ⟨x, hx, (hBoundary x).mp hb, (hWild x hx).symm ▸ hz⟩

private theorem tameProjection_ker_eq_at_generic_of_compactificationIso
    (hE : E.hom ≫ d = c) :
    (tameProjection c i ξ₀).ker = (tameProjection d j ξ₀).ker := by
  rcases CharP.exists' k with hzero | ⟨r, hr, hchar⟩
  · let : CharZero k := hzero
    have hC : (tameProjection c i ξ₀).ker = ⊥ :=
      (MonoidHom.ker_eq_bot_iff (f := (tameProjection c i ξ₀).toMonoidHom)).mpr
        (tameProjectionEquivOfCharZero c i ξ₀).injective
    have hD : (tameProjection d j ξ₀).ker = ⊥ :=
      (MonoidHom.ker_eq_bot_iff (f := (tameProjection d j ξ₀).toMonoidHom)).mpr
        (tameProjectionEquivOfCharZero d j ξ₀).injective
    exact hC.trans hD.symm
  · let : Fact r.Prime := hr
    let : CharP k r := hchar
    rw [tameProjection_ker, tameProjection_ker]
    exact boundaryWildKernel_eq_of_compactificationIso c d i E hE r

/-- An isomorphism of compactifications over their field identifies the two
actual tame quotients of the same open at any chosen geometric point. -/
theorem exists_tameEquiv_of_compactificationIso
    (hE : E.hom ≫ d = c) {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (x : Spec (.of Ω) ⟶ U) :
    ∃ A : π₁ᵗ(c, i, x) ≃ₜ* π₁ᵗ(d, j, x),
      ∀ g, A (tameProjection c i x g) = tameProjection d j x g := by
  let f := tameProjection c i ξ₀
  let g := tameProjection d j ξ₀
  let F₀ := continuousQuotientByKernelEquiv f (tameProjection_surjective c i ξ₀)
  let G₀ := continuousQuotientByKernelEquiv g (tameProjection_surjective d j ξ₀)
  have hker := tameProjection_ker_eq_at_generic_of_compactificationIso c d i E hE
  let K := QuotientGroup.congrₜ f.ker g.ker (ContinuousMulEquiv.refl _)
    ((Subgroup.map_id _).trans hker)
  obtain ⟨t⟩ := nonempty_fiber_iso ξ₀ x
  let C₀ := tameBasepointChange c i t
  let D₀ := tameBasepointChange d j t
  refine ⟨C₀.symm.trans (F₀.symm.trans (K.trans (G₀.trans D₀))), ?_⟩
  intro z
  obtain ⟨v, rfl⟩ := (continuousConjAut t).surjective z
  change D₀ (G₀ (K (F₀.symm (C₀.symm (tameProjection c i x (continuousConjAut t v)))))) =
    tameProjection d j x (continuousConjAut t v)
  rw [← tameBasepointChange_projection c i t v, C₀.symm_apply_apply]
  have hF : F₀ (QuotientGroup.mk' f.ker v) = f v := rfl
  change D₀ (G₀ (K (F₀.symm (f v)))) = _
  rw [← hF, F₀.symm_apply_apply]
  exact tameBasepointChange_projection d j t v

end Wild

end EtaleFundamentalGroups.Tame

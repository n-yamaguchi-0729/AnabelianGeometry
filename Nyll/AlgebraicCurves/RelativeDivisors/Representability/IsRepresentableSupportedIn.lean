/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Nyll.AlgebraicCurves.RelativeDivisors.Representability.RelEffCartierDivFunctor
public import Nyll.AlgebraicCurves.RelativeDivisors.PointSums.RelEffCartierDivSum
public import Nyll.AlgebraicCurves.RelativeDivisors.Support.RelEffCartierDivSupportedIn
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.RelEffCartierDivRestrict
public import Nyll.AlgebraicCurves.RelativeDivisors.Representability.IsUniversalIsAffine
public import Nyll.AlgebraicCurves.RelativeDivisors.Representability.IsUniversalEmpty

/-! # Representing support conditions by affine charts -/

@[expose] public section

open CategoryTheory Opposite

universe u

namespace AlgebraicGeometry.RelEffCartierDiv

variable {𝒞 S : Scheme.{u}} (f : 𝒞 ⟶ S) [IsSeparated f] (r : ℕ)

/-- The restriction equivalences form an isomorphism on the total presheaves. -/
noncomputable def supportedInFunctorIso (U : 𝒞.Opens) :
    (supportedIn f r U).toFunctor ≅ functor (U.ι ≫ f) r :=
  NatIso.ofComponents (fun T => Equiv.toIso
    { toFun := fun x => ⟨x.val.1, supportedFamilyEquiv f r U x.val.1 ⟨x.val.2, x.property⟩⟩
      invFun := fun z =>
        let A := (supportedFamilyEquiv f r U z.1).symm z.2
        ⟨⟨z.1, A.val⟩, A.property⟩
      left_inv := by
        rintro ⟨⟨g, D⟩, hD⟩
        exact congrArg (fun A : {E : RelEffCartierDiv f r g // E.SupportedIn U} =>
          (⟨⟨g, A.val⟩, A.property⟩ : (supportedIn f r U).toFunctor.obj T))
          ((supportedFamilyEquiv f r U g).symm_apply_apply ⟨D, hD⟩)
      right_inv := by
        rintro ⟨g, D⟩
        exact congrArg (Sigma.mk g) ((supportedFamilyEquiv f r U g).apply_symm_apply D) }) (by
    intro T W φ
    apply ConcreteCategory.hom_ext
    rintro ⟨⟨g, D⟩, hD⟩
    exact congrArg (Sigma.mk (φ.unop ≫ g))
      (supportedFamilyEquiv_pullback (f := f) (r := r) (U := U) (y := g) ⟨D, hD⟩ φ.unop rfl))

section Chart

variable (V : S.Opens) (U : 𝒞.Opens) (hUV : U ≤ f ⁻¹ᵁ V)

/-- Extend a family over a pair of opens and remember the composite structure map. -/
noncomputable def extendChart (T : Scheme.{u}) :
    (functor (f.resLE V U hUV) r).obj (op T) → (supportedIn f r U).toFunctor.obj (op T) :=
  fun z => ⟨⟨z.1 ≫ V.ι, extendAlong f r V U hUV z.1 _ rfl z.2⟩,
    extendAlong_supportedIn f r V U hUV z.1 _ rfl z.2⟩

theorem extendChart_bijective (hr : 0 < r) (T : Scheme.{u}) :
    Function.Bijective (extendChart f r V U hUV T) := by
  constructor
  · rintro ⟨g, D⟩ ⟨g', E⟩ eq
    have fac : g ≫ V.ι = g' ≫ V.ι := congrArg (fun z => z.val.1) eq
    obtain rfl := (cancel_mono V.ι).mp fac
    have same : extendAlong f r V U hUV g _ rfl D = extendAlong f r V U hUV g _ rfl E :=
      eq_of_heq (Sigma.ext_iff.mp (congrArg Subtype.val eq)).2
    let restrict := fun z : {A : RelEffCartierDiv f r (g ≫ V.ι) // A.SupportedIn U} =>
      restrictAlong f r V U hUV g _ rfl z.val z.property
    have back : D = E :=
      (restrictAlong_extendAlong f r V U hUV g _ rfl D).symm.trans
        ((congrArg restrict (Subtype.ext same : (⟨_,
          extendAlong_supportedIn f r V U hUV g _ rfl D⟩ :
          {A : RelEffCartierDiv f r (g ≫ V.ι) // A.SupportedIn U}) =
          ⟨_, extendAlong_supportedIn f r V U hUV g _ rfl E⟩)).trans
          (restrictAlong_extendAlong f r V U hUV g _ rfl E))
    exact congrArg (Sigma.mk g) back
  · rintro ⟨⟨g, D⟩, hD⟩
    have inside := range_subset_of_supportedIn f r V U hUV D hD hr
    obtain ⟨b, rfl⟩ : ∃ b : T ⟶ V, b ≫ V.ι = g :=
      ⟨IsOpenImmersion.lift V.ι g inside, IsOpenImmersion.lift_fac _ _ _⟩
    exact ⟨⟨b, restrictAlong f r V U hUV b _ rfl D hD⟩, Subtype.ext
      (congrArg (Sigma.mk (b ≫ V.ι)) (extendAlong_restrictAlong f r V U hUV b _ rfl D hD))⟩

/-- Positive degree forces the base map into the chosen base open. -/
noncomputable def positiveChartIso (hr : 0 < r) :
    functor (f.resLE V U hUV) r ≅ (supportedIn f r U).toFunctor :=
  NatIso.ofComponents (fun T =>
    (Equiv.ofBijective _ (extendChart_bijective f r V U hUV hr T.unop)).toIso) (by
    intro T W φ
    apply ConcreteCategory.hom_ext
    rintro ⟨g, D⟩
    apply Subtype.ext
    exact (congrArg (Sigma.mk ((φ.unop ≫ g) ≫ V.ι))
      (extendAlong_pullbackAlong f r V U hUV (gV₁ := φ.unop ≫ g) (gV₂ := g) rfl rfl D φ.unop rfl
        (Category.assoc φ.unop g V.ι).symm)).trans
      (Stacks.Sites.totalPresheafMap_mk (sliceFunctor f r) φ (Category.assoc φ.unop g V.ι).symm
        (extendAlong f r V U hUV g _ rfl D)).symm)

end Chart

theorem isRepresentable_supportedIn
    {𝒞 S : Scheme.{u}} (f : 𝒞 ⟶ S) [IsSeparated f] [SmoothOfRelativeDimension 1 f] (r : ℕ)
    (V : S.affineOpens) (U : 𝒞.affineOpens) (hUV : (U : 𝒞.Opens) ≤ f ⁻¹ᵁ (V : S.Opens)) :
    ∃ X : Scheme.{u}, (0 < r → IsAffine X) ∧
      Nonempty ((RelEffCartierDiv.supportedIn f r U).toFunctor.RepresentableBy X) := by
  cases r with
  | zero =>
    exact ⟨S, fun h => (Nat.lt_irrefl 0 h).elim,
      ⟨(isUniversal_empty (U.val.ι ≫ f)).representableBy.ofIso (supportedInFunctorIso f 0 U).symm⟩⟩
  | succ n =>
    have : IsAffine U.val.toScheme := U.property
    have : IsAffine V.val.toScheme := V.property
    have := smoothOfRelativeDimension_isStableUnderBaseChange 1
    have : SmoothOfRelativeDimension 1 (f ∣_ V.val) :=
      MorphismProperty.of_isPullback
        (P := fun {A B : Scheme.{u}} (p : A ⟶ B) => SmoothOfRelativeDimension 1 p)
        (isPullback_morphismRestrict f V.val).flip inferInstance
    have : SmoothOfRelativeDimension 1 (f.resLE V.val U.val hUV) :=
      inferInstanceAs (SmoothOfRelativeDimension (0 + 1) (𝒞.homOfLE hUV ≫ f ∣_ V.val))
    obtain ⟨X, affine, _, _, h⟩ := exists_isUniversal_of_isAffine (f.resLE V.val U.val hUV) (n + 1)
    exact ⟨X, fun _ => affine, ⟨h.representableBy.ofIso
      (positiveChartIso f (n + 1) V U hUV (Nat.succ_pos n))⟩⟩

end AlgebraicGeometry.RelEffCartierDiv

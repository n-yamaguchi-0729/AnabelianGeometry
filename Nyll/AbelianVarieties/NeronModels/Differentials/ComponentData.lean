/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.RingTheory.Differentials.TopForms
public import Nyll.SchemeTheory.LocalGeometry.SmoothnessDefect
public import Nyll.AbelianVarieties.NeronModels.WeakModel
public import Nyll.SchemeTheory.Modules.KaehlerDifferentials
public import Nyll.SchemeTheory.Modules.Sections.SectionsAlgebra

/-!
# Comparing components using a differential form

Each reading records two ways to evaluate a differential in a fraction field.
Its order is the valuation of their ratio. Local comparison of readings uses
only the two maps to the fixed generic variety, independent of the chosen bases.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

namespace NeronModelInfra

attribute [local instance] AlgebraicGeometry.Scheme.Hom.kaehlerPresheafModule

section Reading

variable (R K : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
  [Algebra R K]
  {XK : Scheme.{u}} (gK : XK ⟶ Spec (CommRingCat.of K)) (d : ℕ) (ω : Γ(gK.topDifferentials d, ⊤))

/-- Coordinates for a top form near the generic point of a component.
The first group of fields describes the smooth model, the second the local
valuation ring with a frame, and the last the comparison on an affine open. -/
structure ComponentReading where
  /-- The model containing the chosen component. -/
  Y : Scheme.{u}
  /-- Structure morphism of the model. -/
  f : Y ⟶ Spec (CommRingCat.of R)
  /-- Smoothness over the base. -/
  smooth : Smooth f
  /-- The model is locally of finite type. -/
  locallyOfFiniteType : LocallyOfFiniteType f
  /-- The map from the generic fibre to the given scheme. -/
  e : SchemeHomOver (pullback.snd f (specGenericFibreInclusion R K)) gK
  /-- The generic fibre embeds as an open subscheme. -/
  isOpenImmersion : IsOpenImmersion e.val

  /-- Generic point of the component. -/
  y : Y
  /-- The point lies over the closed point. -/
  hy : f.base y = IsLocalRing.closedPoint R
  /-- No proper generalization stays in the special fibre. -/
  hmax : ∀ y' : Y, y' ⤳ y → f.base y' = IsLocalRing.closedPoint R → y' = y
  /-- The local ring at the chosen point is a domain. -/
  isDomain : IsDomain (Y.presheaf.stalk y)
  /-- This local ring is a discrete valuation ring. -/
  isDiscreteValuationRing : IsDiscreteValuationRing (Y.presheaf.stalk y)
  /-- Base algebra structure of the stalk. -/
  algebra : Algebra R (Y.presheaf.stalk y)
  /-- The algebra structure agrees with the structure morphism. -/
  halg : Y.fromSpecStalk y ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R (Y.presheaf.stalk y)))
  /-- The fraction field as an extension of the generic field. -/
  algebraK : Algebra K (FractionRing (Y.presheaf.stalk y))
  /-- Compatibility of the two base field maps. -/
  isScalarTower : IsScalarTower R K (FractionRing (Y.presheaf.stalk y))
  /-- A local basis of relative differentials. -/
  b : Module.Basis (Fin d) (Y.presheaf.stalk y) (Ω[Y.presheaf.stalk y⁄R])

  /-- An open chart of the generic scheme. -/
  U : XK.Opens
  /-- The chosen chart is affine. -/
  hU : IsAffineOpen U
  /-- Evaluation of chart functions in the fraction field. -/
  algebraU : Algebra Γ(XK, U) (FractionRing (Y.presheaf.stalk y))
  /-- Evaluation is compatible with the generic field. -/
  isScalarTowerU : let : Algebra K Γ(XK, U) := gK.sectionsAlgebra U
    IsScalarTower K Γ(XK, U) (FractionRing (Y.presheaf.stalk y))
  /-- Evaluation induces the specified generic point on the chart. -/
  hx : Spec.map (CommRingCat.ofHom
      (algebraMap Γ(XK, U) (FractionRing (Y.presheaf.stalk y)))) ≫ hU.fromSpec =
    (schemeHomOverComp
      (pointGenericFibre (K := K) (K' := FractionRing (Y.presheaf.stalk y))
        (⟨Y.fromSpecStalk y, halg⟩ :
          SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R (Y.presheaf.stalk y)))) f))
      e).val

  /-- An exterior form representing the given section on the chart. -/
  ωU : ⋀[Γ(XK, U)]^d (gK.kaehlerPresheaf.obj (op U))
  /-- The exterior form agrees with the restricted global form. -/
  hωU : gK.topToSections d U ωU = (gK.topDifferentials d).presheaf.map (homOfLE le_top).op ω
  /-- Coefficient of the form relative to the local basis. -/
  a : FractionRing (Y.presheaf.stalk y)
  /-- Comparison with the top exterior power of the chosen basis. -/
  ha : let : Algebra K Γ(XK, U) := gK.sectionsAlgebra U
    TopFormOrder.topFormMap K K Γ(XK, U) (FractionRing (Y.presheaf.stalk y)) d ωU =
      a • TopFormOrder.topFormMap R K (Y.presheaf.stalk y) (FractionRing (Y.presheaf.stalk y)) d
        (exteriorPower.ιMulti (Y.presheaf.stalk y) d b)
  /-- The comparison coefficient is nonzero. -/
  ha0 : a ≠ 0

attribute [instance] ComponentReading.isOpenImmersion ComponentReading.isDomain
  ComponentReading.isDiscreteValuationRing

variable {R K gK d ω}

/-- The valuation of the top-form coefficient along this component. -/
def ComponentReading.n (T : ComponentReading R K gK d ω) : ℤ :=
  TopFormOrder.addOrd (T.Y.presheaf.stalk T.y) (FractionRing (T.Y.presheaf.stalk T.y)) T.a

/-- Evaluate a morphism into a chart on the common generic variety. -/
abbrev ComponentReading.evaluateChart (T : ComponentReading R K gK d ω)
    {Z : Scheme.{u}} {z : Z ⟶ Spec (CommRingCat.of R)} (u : SchemeHomOver z T.f) :
    pullback z (specGenericFibreInclusion R K) ⟶ XK :=
  (genericFibreRestrict R K T.f z u).val ≫ T.e.val

/-- A local comparison must give the same generic map as the open inclusion. -/
abbrev ComponentReading.agreesOn (T S : ComponentReading R K gK d ω)
    (W : T.Y.Opens) (u : SchemeHomOver (W.ι ≫ T.f) S.f) : Prop :=
  S.evaluateChart u = T.evaluateChart (z := W.ι ≫ T.f) ⟨W.ι, rfl⟩

end Reading

section Minimal

variable (R K : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
  [Algebra R K]
  {XK : Scheme.{u}} (gK : XK ⟶ Spec (CommRingCat.of K)) (d : ℕ) (ω : Γ(gK.topDifferentials d, ⊤))

/-- A finite list of representatives with no local comparison between distinct entries. -/
structure MinimalComponentData where
  /-- Index type of the components. -/
  ι : Type u
  /-- There are finitely many components. -/
  finite : Finite ι
  /-- At least one component exists. -/
  nonempty : Nonempty ι
  /-- The reading attached to each component. -/
  C : ι → ComponentReading R K gK d ω
  /-- Each model is separated. -/
  isSeparated (c : ι) : IsSeparated (C c).f
  /-- Each model is quasi-compact over the base. -/
  quasiCompact (c : ι) : QuasiCompact (C c).f
  /-- Each generic fibre identifies with the given scheme. -/
  isIso (c : ι) : IsIso (C c).e.val
  /-- The chosen point specializes to every point of its special fibre. -/
  hgen (c : ι) (y' : (C c).Y) : (C c).f.base y' = IsLocalRing.closedPoint R → (C c).y ⤳ y'
  /-- Distinct readings cannot agree near their generic points. -/
  inequiv (c c' : ι) : c ≠ c' → ∀ W : (C c).Y.Opens, (C c).y ∈ W →
    ∀ u : SchemeHomOver (W.ι ≫ (C c).f) (C c').f, ¬ (C c).agreesOn (C c') W u

variable {R K gK d ω}

/-- All selected readings have minimal order, and every minimizer maps locally to one of them. -/
def MinimalComponentData.IsOmegaMinimal (D : MinimalComponentData R K gK d ω) : Prop :=
  (∀ (c : D.ι) (T : ComponentReading R K gK d ω), (D.C c).n ≤ T.n) ∧
  (∀ T : ComponentReading R K gK d ω, (∃ c : D.ι, T.n = (D.C c).n) →
    ∃ (c : D.ι) (W : T.Y.Opens) (hyW : T.y ∈ W) (ε : SchemeHomOver (W.ι ≫ T.f) (D.C c).f),
      IsOpenImmersion ε.val ∧ ε.val.base ⟨T.y, hyW⟩ = (D.C c).y ∧
      T.agreesOn (D.C c) W ε)

end Minimal

section Gates

variable {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
  [Algebra R K]
  {XK : Scheme.{u}} {gK : XK ⟶ Spec (CommRingCat.of K)} {d : ℕ} {ω : Γ(gK.topDifferentials d, ⊤)}

/-- With coefficient a power of a local parameter the reading recovers its exponent. -/
theorem ComponentReading.n_eq_of_uniformizer_pow (T : ComponentReading R K gK d ω)
    (ϖ : T.Y.presheaf.stalk T.y)
    (hϖ : IsLocalRing.maximalIdeal (T.Y.presheaf.stalk T.y) = Ideal.span {ϖ})
    (k : ℕ)
    (h : T.a = algebraMap (T.Y.presheaf.stalk T.y) (FractionRing (T.Y.presheaf.stalk T.y)) ϖ ^ k) :
    T.n = (k : ℤ) := by
  have hv := TopFormOrder.addOrd_uniformizer (T.Y.presheaf.stalk T.y)
    (FractionRing (T.Y.presheaf.stalk T.y)) ϖ hϖ
  unfold TopFormOrder.addOrd at hv
  rw [ComponentReading.n, h, TopFormOrder.addOrd, map_pow, WithZero.log_pow,
    nsmul_eq_mul, ← mul_neg, hv, mul_one]

theorem ComponentReading.n_eq_one_of_a_eq_uniformizer (T : ComponentReading R K gK d ω)
    (ϖ : T.Y.presheaf.stalk T.y)
    (hϖ : IsLocalRing.maximalIdeal (T.Y.presheaf.stalk T.y) = Ideal.span {ϖ})
    (h : T.a = algebraMap (T.Y.presheaf.stalk T.y) (FractionRing (T.Y.presheaf.stalk T.y)) ϖ) :
    T.n = 1 := by
  exact T.n_eq_of_uniformizer_pow ϖ hϖ 1 (h.trans (pow_one _).symm)

theorem ComponentReading.n_eq_two_of_a_eq_uniformizer_sq (T : ComponentReading R K gK d ω)
    (ϖ : T.Y.presheaf.stalk T.y)
    (hϖ : IsLocalRing.maximalIdeal (T.Y.presheaf.stalk T.y) = Ideal.span {ϖ})
    (h : T.a = algebraMap (T.Y.presheaf.stalk T.y) (FractionRing (T.Y.presheaf.stalk T.y)) ϖ ^ 2) :
    T.n = 2 := by
  exact T.n_eq_of_uniformizer_pow ϖ hϖ 2 h

theorem MinimalComponentData.IsOmegaMinimal.n_eq (D : MinimalComponentData R K gK d ω)
    (hD : D.IsOmegaMinimal) (c c' : D.ι) : (D.C c).n = (D.C c').n :=
  le_antisymm (hD.1 c (D.C c')) (hD.1 c' (D.C c))

end Gates

end NeronModelInfra

end

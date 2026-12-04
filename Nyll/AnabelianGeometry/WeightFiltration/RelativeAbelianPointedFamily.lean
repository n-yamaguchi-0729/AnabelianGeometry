/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.RelativeAbelianProperSquare
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.OuterIsomorphisms.SchemeIsoGeometricArithmeticComparison

/-! # Naturality of relative abelian specialization for pointed families -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.PreGaloisCategory

namespace AlgebraicGeometry.FiniteEtale

universe u

/-- The image of a chosen path in a commuting square, with its source
transported using the actual equality of composite points. -/
def fiberPathOfCommutingSquare
    {U V X Y : Scheme.{u}} (p : U ⟶ X) (q : V ⟶ Y)
    (f : U ⟶ V) (g : X ⟶ Y) (h : f ≫ q = p ≫ g)
    {Ω Λ : Type u} [Field Ω] [Field Λ]
    (x : Spec (.of Ω) ⟶ U) (y : Spec (.of Λ) ⟶ V)
    (t : fiber (x ≫ f) ≅ fiber y) :
    fiber ((x ≫ p) ≫ g) ≅ fiber (y ≫ q) :=
  let hx : (x ≫ p) ≫ g = (x ≫ f) ≫ q := by
    simp only [Category.assoc, h]
  eqToIso (congrArg fiber hx) ≪≫ fiberIsoPushAlong q (x ≫ f) y t

/-- The two fundamental-group maps around the same square agree with the
literal image of the given path. -/
theorem fundamentalGroupHom_comp_conjAut_of_commuting_square
    {U V X Y : Scheme.{u}} (p : U ⟶ X) (q : V ⟶ Y)
    (f : U ⟶ V) (g : X ⟶ Y) (h : f ≫ q = p ≫ g)
    {Ω Λ : Type u} [Field Ω] [Field Λ]
    (x : Spec (.of Ω) ⟶ U) (y : Spec (.of Λ) ⟶ V)
    (t : fiber (x ≫ f) ≅ fiber y) (v : π₁ᵉᵗ(x)) :
    (fiberPathOfCommutingSquare p q f g h x y t).conjAut
        (fundamentalGroupHom g (x ≫ p) (fundamentalGroupHom p x v)) =
      fundamentalGroupHom q y (t.conjAut (fundamentalGroupHom f x v)) := by
  have hs :=
    AnabelianGeometry.ArithmeticIsomorphisms.conjugation_fundamentalGroupHom_commuting_square
      p q f g h x v
  dsimp only [fiberPathOfCommutingSquare] at *
  rw [Iso.trans_conjAut, hs]
  exact fundamentalGroupHom_conjAut q (x ≫ f) y t (fundamentalGroupHom f x v)

end AlgebraicGeometry.FiniteEtale

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale CategoryTheory CategoryTheory.PreGaloisCategory
open ProCGroups ProCGroups.ProC ProCGroups.Abelian

namespace AnabelianGeometry.WeightFiltration

universe u

/-- Naturality of relative abelian monodromy for the actual closed-open and
open-proper squares, using the successive images of one chosen fibre path. -/
theorem relativeAbelianLift_natural_of_pointed_family
    {Xₛ Yₛ X Y C D : Scheme.{u}} (s : Xₛ ⟶ X) (s' : Yₛ ⟶ Y)
    (i : X ⟶ C) (i' : Y ⟶ D)
    (fₛ : Xₛ ⟶ Yₛ) (f : X ⟶ Y) (F : C ⟶ D)
    (hsq : fₛ ≫ s' = s ≫ f) (hpq : f ≫ i' = i ≫ F)
    {Ω Λ : Type u} [Field Ω] [Field Λ]
    (x : Spec (.of Ω) ⟶ Xₛ) (y : Spec (.of Λ) ⟶ Yₛ)
    (tₛ : fiber (x ≫ fₛ) ≅ fiber y)
    {A A' : Type (u + 1)} [CommGroup A] [CommGroup A']
    [TopologicalSpace A] [TopologicalSpace A'] [IsTopologicalGroup A] [IsTopologicalGroup A']
    [CompactSpace A] [CompactSpace A'] [T2Space A] [T2Space A']
    [TotallyDisconnectedSpace A']
    (p : ℕ) [Fact p.Prime] (e : A →ₜ* A')
    (hProper : Function.Surjective
      ((fundamentalGroupHom i (x ≫ s)).comp (fundamentalGroupHom s x)))
    (hPrimeTo : Function.Surjective
      (AbelianProSigmaQuotient.map (Set.singleton p)ᶜ (fundamentalGroupHom s x)))
    (r : π₁ᵉᵗ(x ≫ s) →ₜ* A) (r' : π₁ᵉᵗ(y ≫ s') →ₜ* A')
    (hClosed : ∀ z : π₁ᵉᵗ(x), r' (fundamentalGroupHom s' y
      (tₛ.conjAut (fundamentalGroupHom fₛ x z))) = e (r (fundamentalGroupHom s x z)))
    (rₚ : π₁ᵉᵗ((x ≫ s) ≫ i) →ₜ* A ⧸ proCResidualCore (FiniteGroupClass.pGroup p) A)
    (rₚ' : π₁ᵉᵗ((y ≫ s') ≫ i') →ₜ* A' ⧸ proCResidualCore (FiniteGroupClass.pGroup p) A')
    (hr : ∀ z, (primaryQuotientPair p A (r z)).1 = rₚ (fundamentalGroupHom i (x ≫ s) z))
    (hr' : ∀ z, (primaryQuotientPair p A' (r' z)).1 = rₚ' (fundamentalGroupHom i' (y ≫ s') z)) :
    let t := fiberPathOfCommutingSquare s s' fₛ f hsq x y tₛ
    ∀ z : π₁ᵉᵗ(x ≫ s), r' (t.conjAut (fundamentalGroupHom f (x ≫ s) z)) = e (r z) := by
  intro t
  let u := fiberPathOfCommutingSquare i i' f F hpq (x ≫ s) (y ≫ s') t
  let a := (ContinuousMonoidHom.toContinuousMonoidHom (continuousConjAut tₛ)).comp
    (fundamentalGroupHom fₛ x)
  let b := (ContinuousMonoidHom.toContinuousMonoidHom (continuousConjAut t)).comp
    (fundamentalGroupHom f (x ≫ s))
  let d := (ContinuousMonoidHom.toContinuousMonoidHom (continuousConjAut u)).comp
    (fundamentalGroupHom F ((x ≫ s) ≫ i))
  have h₁ := fundamentalGroupHom_comp_conjAut_of_commuting_square s s' fₛ f hsq x y tₛ
  have h₂ := fundamentalGroupHom_comp_conjAut_of_commuting_square i i' f F hpq (x ≫ s) (y ≫ s') t
  exact relativeAbelianLift_natural_of_proper_square p
    (fundamentalGroupHom s x) (fundamentalGroupHom s' y)
    (fundamentalGroupHom i (x ≫ s)) (fundamentalGroupHom i' (y ≫ s'))
    a b d e h₁ (fun z => (h₂ z).symm) hProper hPrimeTo r r' hClosed rₚ rₚ' hr hr'

end AnabelianGeometry.WeightFiltration

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.MarkedConstantCover
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.OriginalSectionConstantCover
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.CanonicalConstantCoverQuotients

/-!
# Geometricity in the canonical first quotient of a constant cover

The original section over an open arithmetic subgroup becomes a full section
of the actual finite constant cover's first quotient. The chosen generic
embedding reconstructs its original pointed lift. Geometricity is preserved
using the original normalization point, including points above the boundary.
-/

@[expose] public section

universe uGeom uField₁ uField₂

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open CategoryTheory.PreGaloisCategory
open EtaleFundamentalGroups
open ProCGroups.Abelian

namespace AlgebraicGeometry.FiniteEtale

universe u v w

/-- Simultaneously transporting two values indexed by a geometric point
preserves their original relation. -/
theorem geometricPoint_transport_property₂
    {X : Scheme.{u}} {Ω : Type u} [Field Ω]
    {B : (Spec (.of Ω) ⟶ X) → Sort v}
    {C : (Spec (.of Ω) ⟶ X) → Sort w}
    (R : ∀ p, B p → C p → Prop)
    {p p' : Spec (.of Ω) ⟶ X} (h : p = p') (b : B p) (c : C p)
    (hbc : R p b c) : R p' (h ▸ b) (h ▸ c) := by
  cases h
  exact hbc

end AlgebraicGeometry.FiniteEtale

namespace AnabelianGeometry.FiniteField.ArithmeticSection

private local instance connectedLeftIntegral
    {U : Scheme.{uGeom}} [IsIntegral U] [IsNormalIntegral U]
    (W : FiniteEtale U) [IsConnected W] : IsIntegral W.left :=
  isIntegral_left_of_isConnected_finiteEtale W

variable (k κ Ω : Type uGeom) [Field k] [Finite k] [Field κ] [Field Ω]
  [Algebra k κ] [IsSepClosure k κ] [IsSepClosed κ]
  {X U : Scheme.{uGeom}} [IsIntegral X] [IsNormalIntegral X]
  [IsIntegral U] [IsNormalIntegral U] [IsLocallyNoetherian U]
  [Algebra U.functionField Ω] [IsSepClosure U.functionField Ω] [IsSepClosed Ω]
  (c : X ⟶ Spec (.of k)) [GeometricallyConnected c]
  (j : U ⟶ X) [IsOpenImmersion j] [GeometricallyConnected (j ≫ c)]
  (E : IntermediateField k κ) [IsSepClosure E κ]
  [IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E)))]
  (G : OpenSubgroup Gal(κ/k)) (hfix : E.fixingSubgroup = G.toSubgroup)
  (a : G ≃ₜ* Gal(κ/E))
  (ha : ∀ (σ : G) (x : κ), a σ x = (σ : Gal(κ/k)) x)

local notation "π" => arithmeticFundamentalGroupHom k κ (j ≫ c)
  (U.genericExtensionMorphism Ω)
local notation "W" => Functor.obj (pullback (j ≫ c)) (originalConstantFieldCover k E)
local notation "fE" => Limits.pullback.fst
  (Spec.map (CommRingCat.ofHom (algebraMap k E))) (j ≫ c)

variable (s : ArithmeticSection
  (arithmeticFirstProjection (arithmeticFundamentalGroupHom k κ (j ≫ c)
    (U.genericExtensionMorphism Ω))) G)

/-- The canonical full section on the actual constant cover, based at its
original generic point under the chosen function-field embedding. -/
def constantCoverGenericSection :
    let := constantCoverGenericFieldAlgebra k κ Ω (j ≫ c) E
    let := constantCover_isSepClosure k κ Ω (j ≫ c) E
    ArithmeticSection (arithmeticFirstProjection (arithmeticFundamentalGroupHom E κ fE
      ((W).left.genericExtensionMorphism Ω))) (⊤ : OpenSubgroup Gal(κ/E)) := by
  intro instLΩ instSep
  have hp := constantCover_genericPoint k κ Ω (j ≫ c) E
  exact hp.symm ▸ constantCoverCanonicalSection k κ E (j ≫ c)
    (U.genericExtensionMorphism Ω) G hfix a ha s

include hfix ha in
/-- The first-quotient section on the actual constant cover is geometric
exactly when the original section is geometric. No geometricity comparison
or replacement decomposition group is assumed. -/
theorem isGeometric_iff_canonicalConstantCover :
    let := constantCoverGenericFieldAlgebra k κ Ω (j ≫ c) E
    let := constantCover_isSepClosure k κ Ω (j ≫ c) E
    s.IsGeometric j Ω (arithmeticFirstMk (π).toMonoidHom.ker) ↔
      (constantCoverGenericSection k κ Ω c j E G hfix a ha s).IsGeometric
        (constantBaseChangeOpen k E c j) Ω
        (arithmeticFirstMk (arithmeticFundamentalGroupHom E κ fE
          ((W).left.genericExtensionMorphism Ω)).toMonoidHom.ker) := by
  intro instLΩ instSep
  let πE := arithmeticFundamentalGroupHom E κ fE ((W).left.genericExtensionMorphism Ω)
  let ρ := arithmeticFirstMk (π).toMonoidHom.ker
  let ρE := arithmeticFirstMk πE.toMonoidHom.ker
  have hp := constantCover_genericPoint k κ Ω (j ≫ c) E
  let FirstEquiv (p : Spec (.of Ω) ⟶ (W).left) :=
    ArithmeticFirstQuotient (arithmeticFundamentalGroupHom E κ fE p).toMonoidHom.ker ≃ₜ*
      arithmeticPreimage (arithmeticFirstProjection π) G
  let φ : FirstEquiv ((W).left.genericExtensionMorphism Ω) :=
    constantCoverGenericFirstQuotientEquiv k κ Ω (j ≫ c) E G hfix a ha
  have hφ (x : ArithmeticFirstQuotient πE.toMonoidHom.ker) :
      reparametrizedArithmetic (arithmeticFirstProjection π) G a (φ x) =
        arithmeticFirstProjection πE x :=
    constantCoverGenericFirstQuotientEquiv_arithmetic k κ Ω (j ≫ c) E G hfix a ha x
  let ρ' := (ContinuousMonoidHom.toContinuousMonoidHom φ).comp ρE
  have hinclude (γ : π₁ᵉᵗ((W).left.genericExtensionMorphism Ω)) :
      (ρ' γ : ArithmeticFirstQuotient (π).toMonoidHom.ker) =
        ρ (pointedFundamentalGroupHom (W).hom ((W).left.genericExtensionMorphism Ω)
          (U.genericExtensionMorphism Ω)
          (constantCover_genericPoint_comp k κ Ω (j ≫ c) E) γ) :=
    constantCoverGenericFirstQuotientEquiv_apply_mk k κ Ω (j ≫ c) E G hfix a ha γ
  let sE := constantCoverGenericSection k κ Ω c j E G hfix a ha s
  have hs : sE.transport φ hφ = s.reparametrizedSection a := by
    apply ArithmeticSection.ext
    apply ContinuousMonoidHom.ext
    intro g
    have ht := geometricPoint_transport_property₂
      (B := FirstEquiv)
      (C := fun p : Spec (.of Ω) ⟶ (W).left =>
        ArithmeticSection (arithmeticFirstProjection (arithmeticFundamentalGroupHom E κ fE p))
          (⊤ : OpenSubgroup Gal(κ/E)))
      (R := fun _ e t => ∀ g, e (t.hom g) = (s.reparametrizedSection a).hom g)
      hp.symm
      (constantCoverFirstQuotientEquiv k κ E (j ≫ c)
        (U.genericExtensionMorphism Ω) G hfix a ha)
      (constantCoverCanonicalSection k κ E (j ≫ c)
        (U.genericExtensionMorphism Ω) G hfix a ha s)
      (constantCoverCanonicalSection_image k κ E (j ≫ c)
        (U.genericExtensionMorphism Ω) G hfix a ha s)
    exact ht g
  have hgeom := s.isGeometric_iff_constantCover k κ Ω c j E ρ (fun _ => rfl) hfix a
    ρ' hinclude
  have ht := isGeometric_transport_iff (constantBaseChangeOpen k E c j) Ω φ hφ sE ρE
  rw [hs] at ht
  exact hgeom.trans ht

end AnabelianGeometry.FiniteField.ArithmeticSection

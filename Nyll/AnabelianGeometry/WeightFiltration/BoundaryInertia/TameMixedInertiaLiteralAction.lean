module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.FiniteField.TameMixedInertiaLiteralBoundary
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.TameMixedInertiaMarkedAction
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.TameMixedInertiaActionProjection

/-! # Absolute Galois equivariance of the literal tame cusp inertia family -/

public section

noncomputable section

open AlgebraicCurve AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open CategoryTheory CategoryTheory.Limits NeronModelInfra SchemeTheory
open CategoryTheory.PreGaloisCategory
open EtaleFundamentalGroups EtaleFundamentalGroups.Inertia
open AnabelianGeometry.FiniteField ProCGroups ProCGroups.Abelian
open ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.WeightFiltration

section OnePair

/-- The geometric open obtained by extending the constant field. -/
abbrev geometricOpen {k κ : Type} [Field k] [Field κ] [Algebra k κ]
    {X : Scheme} (f : X ⟶ Spec (.of k)) : Scheme :=
  pullback (Spec.algebraMap k κ) f

variable (k κ : Type) [Field k] [Field κ] [Algebra k κ]
  [IsAlgClosed κ] [IsAlgClosure k κ] [IsSepClosure k κ]
  {C X : Scheme} [IsIntegral C] [IsIntegral X] [CompactSpace X] [QuasiSeparatedSpace X]
  (c : C ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c] (j : X ⟶ C) [IsOpenImmersion j]

local notation "b" => Spec.algebraMap k κ
local notation "f" => j ≫ c
local notation "Y" => geometricOpen (κ := κ) (j ≫ c)
local notation "p" => pullback.snd (Spec.algebraMap k κ) (j ≫ c)

variable [IsIntegral (geometricOpen (κ := κ) (j ≫ c))]
  [ConnectedSpace (geometricOpen (κ := κ) (j ≫ c))]
  [Algebra κ (geometricOpen (κ := κ) (j ≫ c)).functionField]
  (M : CurveModel κ (geometricOpen (κ := κ) (j ≫ c)).functionField)
  (eC : M.C ≅ pullback c (Spec.algebraMap k κ))
  (heC : eC.hom ≫ pullback.snd c (Spec.algebraMap k κ) = M.toBase)
  (i : geometricOpen (κ := κ) (j ≫ c) ⟶ M.C) [IsOpenImmersion i] (hi : DenseRange i)
  (hproj : i ≫ eC.hom ≫ pullback.fst c (Spec.algebraMap k κ) =
     pullback.snd (Spec.algebraMap k κ) (j ≫ c) ≫ j)
  (hbase : i ≫ M.toBase = pullback.fst (Spec.algebraMap k κ) (j ≫ c))
  (hboundary : Set.range i = (eC.hom ≫ pullback.fst c (Spec.algebraMap k κ)) ⁻¹' Set.range j)
  (hfield : ∀ z : (geometricOpen (κ := κ) (j ≫ c)).functionField,
    i.denseFieldMap hi (M.ffEquiv z) = z)
  (Ω : Type) [Field Ω] [Algebra (geometricOpen (κ := κ) (j ≫ c)).functionField Ω]
  [IsSepClosure (geometricOpen (κ := κ) (j ≫ c)).functionField Ω]
  [IsSepClosed Ω] [Algebra κ Ω] [Algebra k Ω] [IsScalarTower k κ Ω]
  [∀ v : M.openBoundaryPlaces i, Algebra v.val.toValuationSubring Ω]
  [∀ v : M.openBoundaryPlaces i,
    IsScalarTower v.val.toValuationSubring (geometricOpen (κ := κ) (j ≫ c)).functionField Ω]
  (Q : ∀ v : M.openBoundaryPlaces i, Ideal (normalizationCommAlgCat v.val.toValuationSubring Ω))
  [hmax : ∀ v, (Q v).IsMaximal]

include hproj hbase hfield hmax in
/-- The original tame-profinite inertia family follows the literal Galois
action on the geometric cusp points, with conjugation by any original tame
arithmetic lift of the indicated Galois element. -/
theorem literalBoundaryInertia_tameProSigma_galois (sigma' : Set ℕ) :
    let xi := Scheme.genericExtensionMorphism Y Ω
    let z := xi ≫ p
    let πt := Tame.tameArithmeticProjection k κ c j z
    let D := πt.toMonoidHom.ker
    let : CompactSpace D :=
      (ContinuousMonoidHom.isClosed_ker πt).isClosedEmbedding_subtypeVal.compactSpace
    let q := (AbelianProSigmaQuotient.mk sigma' D).comp
      (Tame.geometricTameArithmeticProjection k κ c j xi)
    let E := geometricBoundaryPointEquiv_openBoundaryPlaces c M eC heC j i hboundary
    let I := fun s : GeometricBoundaryPoint k κ c j =>
      (genericPlaceInertia Y (E s).val (Q (E s))).map q.toMonoidHom
    let : MulAction Gal(κ/k) (GeometricBoundaryPoint k κ c j) := geometricBoundaryAction k κ c j
    ∀ (_hcoef : xi ≫ pullback.fst b f = ξ κ Ω) (hactual : z ≫ f = ξ k Ω)
      (_halign : fieldFiberExtensionIso k κ Ω ≪≫ (eqToIso (congrArg fiber hactual)).symm =
        ((nonempty_fiber_iso (z ≫ f) (ξ k κ)).some).symm)
      (g : π₁ᵗ(c, j, z)) (s : GeometricBoundaryPoint k κ c j),
      (I s).map (abelianConjugation sigma' D g).toMonoidHom = I (πt g • s) := by
  intro xi z πt D compactD q E I action hcoef hactual halign g s
  let σ := πt g
  obtain ⟨θ, a, hθproj, hθbase, _, hpoint, hS, hI⟩ :=
    boundaryInertia_abelianImage_galois_of_alignedComparison k κ c j M eC heC i hi
      hproj hbase hfield Q hcoef hactual halign σ
  let v := E s
  let w : M.openBoundaryPlaces i := ⟨a • v.val, (hS v.val).mp v.property⟩
  have hw : E (σ • s) = w := Subtype.ext
    (geometricBoundaryPointEquiv_place_smul c M eC heC j i hboundary σ θ a
      hθproj hθbase hpoint s)
  let J (u : M.openBoundaryPlaces i) : Subgroup π₁ᵉᵗ(xi) := genericPlaceInertia Y u.val (Q u)
  let m := TopologicalAbelianization.mk (π₁ᵉᵗ(xi))
  let A := TopologicalAbelianization.lift q
  let t := (geometricAbelianGaloisAction k κ X f xi σ).toMonoidHom
  let u := (abelianConjugation sigma' D g).toMonoidHom
  have hfac : A.toMonoidHom.comp m = q.toMonoidHom :=
    MonoidHom.ext (TopologicalAbelianization.lift_apply_mk q)
  obtain ⟨g₀, hg₀⟩ := Tame.tameProjection_surjective c j z g
  have hlabel : arithmeticFundamentalGroupHom k κ f z g₀ = σ :=
    (Tame.tameArithmeticProjection_apply_projection k κ c j z g₀).symm.trans
      (congrArg πt hg₀)
  have hcomm : u.comp A.toMonoidHom = A.toMonoidHom.comp t := by
    ext x
    have hx := Tame.tameAbelianProSigmaProjection_intertwines_arithmetic
      k κ c j xi sigma' g₀ x
    change A (geometricAbelianGaloisAction k κ X f xi
      (arithmeticFundamentalGroupHom k κ f z g₀) x) =
        abelianConjugation sigma' D (Tame.tameProjection c j z g₀) (A x) at hx
    rw [hlabel, hg₀] at hx
    exact hx.symm
  have hJ : ((J v).map m).map t = (J w).map m := hI v
  change ((J v).map q.toMonoidHom).map u = (J (E (σ • s))).map q.toMonoidHom
  rw [hw]
  let a₀ := A.toMonoidHom
  have hm (s : M.openBoundaryPlaces i) : (J s).map q.toMonoidHom = ((J s).map m).map a₀ :=
    (congrArg (Subgroup.map · (J s)) hfac.symm).trans (Subgroup.map_map (J s) a₀ m).symm
  calc
    ((J v).map q.toMonoidHom).map u = (((J v).map m).map a₀).map u :=
      congrArg (Subgroup.map u) (hm v)
    _ = ((J v).map m).map (u.comp a₀) := Subgroup.map_map ((J v).map m) u a₀
    _ = ((J v).map m).map (a₀.comp t) := congrArg (Subgroup.map · ((J v).map m)) hcomm
    _ = (((J v).map m).map t).map a₀ := (Subgroup.map_map ((J v).map m) a₀ t).symm
    _ = ((J w).map m).map a₀ := congrArg (Subgroup.map a₀) hJ
    _ = (J w).map q.toMonoidHom := (hm w).symm

end OnePair

end AnabelianGeometry.WeightFiltration

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.AlignedBoundaryGeometricGaloisAction
public import Nyll.EtaleFundamentalGroups.GeometricFiber.AbelianActionTransport
public import Nyll.EtaleFundamentalGroups.GeometricFiber.SourceIsoConjugation

/-! # Coefficient action on the geometric abelianization of the original open curve -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicGeometry.SmoothProperCurve
open AlgebraicCurve SchemeTheory EtaleFundamentalGroups.Inertia ProCGroups.Abelian
open AnabelianGeometry.WeightFiltration

namespace AnabelianGeometry.ArithmeticIsomorphisms

/-- The actual fundamental-group map on full geometric abelianizations,
expressed at the given geometric fiber comparison. -/
def geometricAbelianMap {U V : Scheme} {Ω Λ : Type} [Field Ω] [Field Λ]
    (x : Spec (.of Ω) ⟶ U) (y : Spec (.of Λ) ⟶ V) (f : U ⟶ V)
    (t : fiber (x ≫ f) ≅ fiber y) :
    TopologicalAbelianization (Aut (fiber x)) →ₜ*
      TopologicalAbelianization (Aut (fiber y)) :=
  TopologicalAbelianization.map
    ((ContinuousMonoidHom.toContinuousMonoidHom (continuousConjAut t)).comp
      (fundamentalGroupHom f x))

theorem geometricAbelianMap_changeTarget
    {U V : Scheme} {Ω Λ Ξ : Type} [Field Ω] [Field Λ] [Field Ξ]
    (x : Spec (.of Ω) ⟶ U) (y : Spec (.of Λ) ⟶ V) (z : Spec (.of Ξ) ⟶ V)
    (f : U ⟶ V) (s : fiber (x ≫ f) ≅ fiber y) (t : fiber y ≅ fiber z) :
    geometricAbelianMap x z f (s ≪≫ t) =
      (TopologicalAbelianization.map
        (ContinuousMonoidHom.toContinuousMonoidHom (continuousConjAut t))).comp
        (geometricAbelianMap x y f s) := by
  apply TopologicalAbelianization.hom_ext
  intro a
  change TopologicalAbelianization.mk _ ((s ≪≫ t).conjAut (fundamentalGroupHom f x a)) =
    TopologicalAbelianization.mk _ (t.conjAut (s.conjAut (fundamentalGroupHom f x a)))
  rw [Iso.trans_conjAut]

section CoefficientAction

variable (k K : Type) [Field k] [Field K] [Algebra k K] [IsSepClosure k K]
    {X : Scheme} [CompactSpace X] [QuasiSeparatedSpace X]
    (f : X ⟶ Spec (.of k)) [IsIntegral (pullback (specMap k K) f)]
    {Ω : Type} [Field Ω] [IsSepClosed Ω]

local notation "Ubar" => (pullback (specMap k K) f : Scheme)
local notation "pX" => pullback.snd (specMap k K) f

omit [CompactSpace X] [QuasiSeparatedSpace X] [IsIntegral Ubar] in
/-- The coefficient automorphism is induced by actual conjugation by
a lift with the inverse arithmetic label, using the source-induced path. -/
theorem exists_coefficientPath_realizes_arithmeticConjugation
    (x : Spec (.of Ω) ⟶ Ubar) (σ : K ≃ₐ[k] K)
    (e : Spec (.of Ω) ≅ Spec (.of Ω))
    (hx : e.hom ≫ x = x ≫ (coefficientBaseChangeIso k K f σ).hom)
    (hp : e.hom ≫ (x ≫ pX) = x ≫ pX)
    (hlabel : arithmeticFundamentalGroupHom k K f (x ≫ pX)
        (Aut.of (fiberSourceIso (x ≫ pX) e ≪≫ eqToIso (congrArg fiber hp))) = σ) :
    ∃ g : π₁ᵉᵗ(x ≫ pX),
      arithmeticFundamentalGroupHom k K f (x ≫ pX) g = σ⁻¹ ∧
      ∃ t : fiber (x ≫ (coefficientBaseChangeIso k K f σ).hom) ≅ fiber x,
        ∀ a : π₁ᵉᵗ(x), fundamentalGroupHom pX x
            (t.conjAut (fundamentalGroupHom (coefficientBaseChangeIso k K f σ).hom x a)) =
          g * fundamentalGroupHom pX x a * g⁻¹ := by
  let θ := (coefficientBaseChangeIso k K f σ).hom
  let g : Aut (fiber (x ≫ pX)) :=
    Aut.of (fiberSourceIso (x ≫ pX) e ≪≫ eqToIso (congrArg fiber hp))
  let s := fiberSourceIso x e
  let t₀ : fiber (x ≫ θ) ≅ fiber x := (eqToIso (congrArg fiber hx.symm)) ≪≫ s.symm
  have hl : arithmeticFundamentalGroupHom k K f (x ≫ pX) g = σ := hlabel
  have hlinv : arithmeticFundamentalGroupHom k K f (x ≫ pX) g⁻¹ = σ⁻¹ := by
    rw [map_inv, hl]
  refine ⟨g⁻¹, hlinv, t₀, fun a => ?_⟩
  have hcomp (y : Spec (.of Ω) ⟶ Ubar) (h : x ≫ θ = y) :
      pointedFundamentalGroupHom θ x y h a =
        (eqToIso (congrArg fiber h)).conjAut (fundamentalGroupHom θ x a) := by
    subst y
    rfl
  have hn := fundamentalGroupHom_sourceDeck_conjugate x e pX θ
    (coefficientBaseChangeIso_hom_snd k K f σ) hx a
  change fundamentalGroupHom pX x
      (s.symm.conjAut (pointedFundamentalGroupHom θ x (e.hom ≫ x) hx.symm a)) =
        g⁻¹ * fundamentalGroupHom pX x a * g at hn
  have hn₀ : fundamentalGroupHom pX x (t₀.conjAut (fundamentalGroupHom θ x a)) =
      g⁻¹ * fundamentalGroupHom pX x a * g := by
    simpa only [t₀, Iso.trans_conjAut, hcomp _ hx.symm] using hn
  simpa only [inv_inv] using hn₀

/-- The actual coefficient morphism gives inverse arithmetic conjugation on the
geometric abelianization. The label is calculated in the original exact sequence. -/
private theorem coefficientAbelianMap_of_sourceLabel
    (x : Spec (.of Ω) ⟶ Ubar) (σ : K ≃ₐ[k] K)
    (e : Spec (.of Ω) ≅ Spec (.of Ω))
    (hx : e.hom ≫ x = x ≫ (coefficientBaseChangeIso k K f σ).hom)
    (hp : e.hom ≫ (x ≫ pX) = x ≫ pX)
    (hlabel : arithmeticFundamentalGroupHom k K f (x ≫ pX)
        (Aut.of (fiberSourceIso (x ≫ pX) e ≪≫ eqToIso (congrArg fiber hp))) = σ)
    (t : fiber (x ≫ (coefficientBaseChangeIso k K f σ).hom) ≅ fiber x)
    (v : TopologicalAbelianization (Aut (fiber x))) :
    geometricAbelianMap x x (coefficientBaseChangeIso k K f σ).hom t v =
      geometricAbelianGaloisAction k K X f x σ⁻¹ v := by
  let θ := (coefficientBaseChangeIso k K f σ).hom
  obtain ⟨g, hg, t₀, hconj⟩ :=
    exists_coefficientPath_realizes_arithmeticConjugation k K f x σ e hx hp hlabel
  obtain ⟨a, rfl⟩ := TopologicalAbelianization.surjective_mk (Aut (fiber x)) v
  have ha := geometricAbelianGaloisAction_mk_of_conjugate k K X f x g a
    (t₀.conjAut (fundamentalGroupHom θ x a)) (hconj a)
  rw [hg] at ha
  change TopologicalAbelianization.mk _ (t.conjAut (fundamentalGroupHom θ x a)) = _
  exact (abelianization_mk_conjAut_eq t₀ t (fundamentalGroupHom θ x a)).trans ha.symm

/-- At a geometric generic point whose coefficients were arithmetically aligned,
the comparison uses the specified coefficient automorphism. -/
theorem coefficientAbelianMap_of_alignedGenericPoint
    [IsSepClosed K]
    [Algebra (Scheme.functionField (Limits.pullback (Spec.algebraMap k K) f)) Ω]
    [IsSepClosure (Scheme.functionField (Limits.pullback (Spec.algebraMap k K) f)) Ω]
    [Algebra K Ω] [Algebra k Ω] [IsScalarTower k K Ω]
    (x : Spec (.of Ω) ⟶ Ubar) (hx : x = Scheme.genericExtensionMorphism Ubar Ω)
    (hcoef : x ≫ pullback.fst (specMap k K) f = ξ K Ω)
    (hbase : (x ≫ pX) ≫ f = ξ k Ω)
    (halign : fieldFiberExtensionIso k K Ω ≪≫
        (eqToIso (congrArg (fun z : Spec (.of Ω) ⟶ Spec (.of k) => fiber z) hbase)).symm =
        ((nonempty_fiber_iso ((x ≫ pX) ≫ f) (ξ k K)).some).symm)
    (σ : K ≃ₐ[k] K)
    (t : fiber (x ≫ (coefficientBaseChangeIso k K f σ).hom) ≅ fiber x)
    (v : TopologicalAbelianization (Aut (fiber x))) :
    geometricAbelianMap x x (coefficientBaseChangeIso k K f σ).hom t v =
      geometricAbelianGaloisAction k K X f x σ⁻¹ v := by
  obtain ⟨a, _, hpoint, hlabel⟩ :=
    genericCoefficient_sourceAction_of_alignedComparison k K X f Ω x hx hcoef hbase halign σ
  let e := Scheme.Spec.mapIso a.toCommRingCatIso.op
  have hpoint' : e.hom ≫ x = x ≫ (coefficientBaseChangeIso k K f σ).hom := hpoint
  have hp : e.hom ≫ (x ≫ pX) = x ≫ pX := by
    rw [← Category.assoc, hpoint', Category.assoc, coefficientBaseChangeIso_hom_snd]
  exact coefficientAbelianMap_of_sourceLabel k K f x σ e hpoint' hp hlabel t v

end CoefficientAction

end AnabelianGeometry.ArithmeticIsomorphisms

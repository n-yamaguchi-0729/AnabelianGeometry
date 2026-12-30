/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.PointSections.AffineFirstOpenRigidity
public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveBase
public import Nyll.EtaleFundamentalGroups.GeometricFiber.CommutativeSquare
public import Nyll.EtaleFundamentalGroups.GeometricFiber.PointedCover
public import Nyll.ProCGroups.Abelian.FirstQuotientFunctoriality

/-!
# Extending the first realization of an actual descended cover isomorphism

The actual cover square supplies its original group-map comparison. A weak
first realization upstairs then gives a first-inner comparison on the open
cover subgroup. Positive Frobenius fixed vanishing extends this same
correction to the entire original base group. Thus a descended scheme
isomorphism retains the first realization of the original full group map;
compatibility with an independently reconstructed base is not an assumption.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale ProCGroups.Abelian
open AlgebraicGeometry.SmoothProperCurve
open scoped FintypeCatDiscrete

namespace AnabelianGeometry.FiniteField

variable {k κ : Type} [Field k] [Finite k] [Field κ] [Algebra k κ]
  [IsSepClosure k κ] [IsAlgClosure k κ] [IsAlgClosed κ]
  {C X : Scheme} (c : C ⟶ Spec (.of k))
  [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
  (i : X ⟶ C) [IsOpenImmersion i]
  [IsIntegral X] [IsNormalIntegral X] [CompactSpace X] [QuasiSeparatedSpace X]
  [QuasiCompact (i ≫ c)] [QuasiSeparated (i ≫ c)]
  [IsAffine (Limits.pullback (specMap k κ) (i ≫ c) : Scheme)]
  [IsIntegral (Limits.pullback (specMap k κ) (i ≫ c) : Scheme)]
  [IsNormalIntegral (Limits.pullback (specMap k κ) (i ≫ c) : Scheme)]
  [CompactSpace (Limits.pullback (specMap k κ) (i ≫ c) : Scheme)]
  (p : ℕ) [Fact p.Prime] [CharP κ p]
  (K Ω : Type) [Field K] [Field Ω]
  [Algebra k K] [Algebra k Ω] [Algebra K Ω] [Algebra κ Ω]
  [IsScalarTower k K Ω] [IsScalarTower k κ Ω]
  [IsSepClosure K Ω] [IsSepClosed Ω]
  (g : Spec (.of K) ⟶ X) [IsDominant g] [IsPreimmersion g]
  (hg : g ≫ (i ≫ c) = ξ k K)

local notation "t" => ξ K Ω ≫ g
local notation "πT" => arithmeticFundamentalGroupHom k κ (i ≫ c) t
local notation "QT" => ArithmeticFirstQuotient
  (MonoidHom.ker (ContinuousMonoidHom.toMonoidHom πT))

include p hg in
/-- An actual descended cover isomorphism realizes the original base first
map up to one full inner correction. The group comparison on the cover is
proved from the scheme square; its weak first realization is the one supplied
by mixed reconstruction. The arithmetic marking of the specified native base
map is the usual finite-field scheme-isomorphism marking. -/
theorem exists_descended_first_realization_of_cover
    {S : Scheme} [ConnectedSpace S]
    (cS : S ⟶ Spec (.of k)) [GeometricallyConnected cS]
    {ΩS ΩA ΩB : Type} [Field ΩS] [Field ΩA] [Field ΩB]
    [IsSepClosed ΩS] [IsSepClosed ΩA] [IsSepClosed ΩB]
    (s : Spec (.of ΩS) ⟶ S)
    (A : FiniteEtale S) (B : FiniteEtale X)
    (x : Spec (.of ΩA) ⟶ A.left) (y : Spec (.of ΩB) ⟶ B.left)
    (sA : fiber (x ≫ A.hom) ≅ fiber s) (sB : fiber (y ≫ B.hom) ≅ fiber t)
    (f : A.left ≅ B.left) (I : S ≅ X) (hsquare : A.hom ≫ I.hom = f.hom ≫ B.hom)
    (tf : pullback f.hom ⋙ fiber x ≅ fiber y)
    (tI : pullback I.hom ⋙ fiber s ≅ fiber t)
    (e : π₁ᵉᵗ(s) →ₜ* π₁ᵉᵗ(t))
    (he : ∀ z, πT (e z) = arithmeticFundamentalGroupHom k κ cS s z)
    (hI : ∀ z, πT (autHomOfCompIso (pullback I.hom) tI z) =
      arithmeticFundamentalGroupHom k κ cS s z)
    (r : π₁ᵉᵗ(x) →ₜ* π₁ᵉᵗ(y))
    (hr : ∀ z, autHomOfCompIso (pullback B.hom) (pullbackFiberIso B.hom y ≪≫ sB) (r z) =
      e (autHomOfCompIso (pullback A.hom) (pullbackFiberIso A.hom x ≪≫ sA) z))
    (b : ArithmeticFirstQuotient
      (ContinuousMonoidHom.comp πT
        (autHomOfCompIso (pullback B.hom) (pullbackFiberIso B.hom y ≪≫ sB))).toMonoidHom.ker)
    (hrealization : ∀ z : π₁ᵉᵗ(x),
      arithmeticFirstMk
          (ContinuousMonoidHom.comp πT
            (autHomOfCompIso (pullback B.hom)
              (pullbackFiberIso B.hom y ≪≫ sB))).toMonoidHom.ker
          (autHomOfCompIso (pullback f.hom) tf z) =
        b * arithmeticFirstMk
          (ContinuousMonoidHom.comp πT
            (autHomOfCompIso (pullback B.hom)
              (pullbackFiberIso B.hom y ≪≫ sB))).toMonoidHom.ker
          (r z) * b⁻¹) :
    ∃ d : QT, ∀ z : π₁ᵉᵗ(s),
      arithmeticFirstMk (MonoidHom.ker (ContinuousMonoidHom.toMonoidHom πT))
          (autHomOfCompIso (pullback I.hom) tI z) =
        d * arithmeticFirstMk (MonoidHom.ker (ContinuousMonoidHom.toMonoidHom πT)) (e z) * d⁻¹ := by
  let jA := autHomOfCompIso (pullback A.hom) (pullbackFiberIso A.hom x ≪≫ sA)
  let jB := autHomOfCompIso (pullback B.hom) (pullbackFiberIso B.hom y ≪≫ sB)
  let πB := ContinuousMonoidHom.comp πT jB
  let L := arithmeticFirstMap πB.toMonoidHom.ker
    (MonoidHom.ker (ContinuousMonoidHom.toMonoidHom πT)) jB (fun _ hz => hz)
  let m := arithmeticFirstMk (MonoidHom.ker (ContinuousMonoidHom.toMonoidHom πT))
  obtain ⟨δ, hδ⟩ := fundamentalGroupHom_square_inner A.hom B.hom f.hom I.hom hsquare
    x y s t (pullbackFiberIso A.hom x ≪≫ sA) (pullbackFiberIso B.hom y ≪≫ sB) tf tI
  let d : QT := m δ * L b
  have hcover (z : π₁ᵉᵗ(x)) :
      m (autHomOfCompIso (pullback I.hom) tI (jA z)) = d * m (e (jA z)) * d⁻¹ := by
    rw [show autHomOfCompIso (pullback I.hom) tI (jA z) = _ from hδ z,
      map_mul, map_mul, map_inv]
    change m δ * L (arithmeticFirstMk πB.toMonoidHom.ker
        (autHomOfCompIso (pullback f.hom) tf z)) * (m δ)⁻¹ = _
    have hmap : L (arithmeticFirstMk πB.toMonoidHom.ker (r z)) = m (e (jA z)) :=
      (arithmeticFirstMap_apply_mk πB.toMonoidHom.ker
        (MonoidHom.ker (ContinuousMonoidHom.toMonoidHom πT)) jB
        (fun _ hz => hz) (r z)).trans (congrArg m (hr z))
    erw [hrealization, map_mul, map_mul, map_inv]
    exact (congrArg (fun a : QT => m δ * (L b * a * (L b)⁻¹) * (m δ)⁻¹) hmap).trans
      (by simp only [d, mul_inv_rev, mul_assoc])
  let H : OpenSubgroup π₁ᵉᵗ(x ≫ A.hom) :=
    ⟨MulAction.stabilizer π₁ᵉᵗ(x ≫ A.hom) (liftedFiberPoint A x),
      stabilizer_isOpen π₁ᵉᵗ(x ≫ A.hom) (liftedFiberPoint A x)⟩
  let β := continuousConjAut sA
  let U : OpenSubgroup π₁ᵉᵗ(s) := H.comap β.symm.toMonoidHom β.symm.continuous_toFun
  have hU (z : π₁ᵉᵗ(s)) (hz : z ∈ U) : ∃ a : π₁ᵉᵗ(x), jA a = z := by
    obtain ⟨a, ha⟩ := (fundamentalGroupEquivStabilizerOfLift A x).surjective
      ⟨β.symm z, hz⟩
    have ha' : fundamentalGroupHom A.hom x a = β.symm z :=
      (fundamentalGroupEquivStabilizerOfLift_coe A x a).symm.trans (congrArg Subtype.val ha)
    refine ⟨a, ?_⟩
    change autHomOfCompIso (pullback A.hom) (pullbackFiberIso A.hom x ≪≫ sA) a = z
    rw [autHomOfCompIso_apply, Iso.trans_conjAut]
    change β (fundamentalGroupHom A.hom x a) = z
    rw [ha', β.apply_symm_apply]
  refine ⟨d, ?_⟩
  exact originalAffineFirstHoms_inner_of_agreeOnOpen c i p K Ω g hg
    (arithmeticFundamentalGroupHom k κ cS s).toMonoidHom
    (arithmeticFundamentalGroupHom_surjective k κ cS s)
    (m.comp e).toMonoidHom
    (m.comp (autHomOfCompIso (pullback I.hom) tI)).toMonoidHom he hI U d
    (fun z hz => by obtain ⟨a, rfl⟩ := hU z hz; exact hcover a)

end AnabelianGeometry.FiniteField

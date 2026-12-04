/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Models.Construction.OfSmoothProperCurve
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.AbelianActions.TameAbelianProPComparison
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.CoverComparison.CharacteristicPrimaryAtPoint
public import Nyll.AnabelianGeometry.WeightFiltration.PrimaryCompactificationSquare
public import Nyll.EtaleFundamentalGroups.GeometricFiber.PointedCoverGeometricSquare
public import Nyll.ProCGroups.Abelian.AbelianPrimaryRepresentativeComparison
public import Nyll.SchemeTheory.LocalGeometry.SmoothGenericNormal

/-! # Native tame abelian quotients of isomorphic pointed open pairs -/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicCurve CategoryTheory
open ProCGroups ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace EtaleFundamentalGroups.Tame

/-- At an invertible prime, the tame primary comparison follows the actual
pointed isomorphism of the open schemes. -/
theorem exists_tameAbelianProPEquiv_of_openIso_of_isUnit
    {k k' Ω : Type} [Field k] [Field k'] [Field Ω] [IsSepClosed Ω]
    {C C' U V : Scheme} [IsIntegral C] [IsIntegral C'] [IsIntegral U] [IsIntegral V]
    (c : C ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c]
    (d : C' ⟶ Spec (.of k')) [SmoothOfRelativeDimension 1 d]
    (j : U ⟶ C) [IsOpenImmersion j] (i : V ⟶ C') [IsOpenImmersion i]
    (I : U ≅ V) (x : Spec (.of Ω) ⟶ U) (y : Spec (.of Ω) ⟶ V) (hxy : x ≫ I.hom = y)
    (p : ℕ) [Fact p.Prime] (hp : IsUnit (p : k)) (hp' : IsUnit (p : k')) :
    ∃ A : AbelianProPQuotient p (π₁ᵗ(c, j, x)) ≃ₜ* AbelianProPQuotient p (π₁ᵗ(d, i, y)),
      ∀ g, A (AbelianProPQuotient.mk p _ (tameProjection c j x g)) =
        AbelianProPQuotient.mk p _
          (tameProjection d i y (pointedFundamentalGroupHom I.hom x y hxy g)) := by
  let E := pointedFundamentalGroupEquivOfIso I x y hxy
  let T := TwoPrimeSet.primaryCongr p E
  let A := tameAbelianProPEquivOfIsUnit c j p hp x
  let B := tameAbelianProPEquivOfIsUnit d i p hp' y
  refine ⟨A.symm.trans (T.trans B), fun g => ?_⟩
  have hA : A.symm (AbelianProPQuotient.mk p _ (tameProjection c j x g)) =
      AbelianProPQuotient.mk p _ g :=
    A.symm_apply_eq.mpr (tameAbelianProPEquivOfIsUnit_apply_mk c j p hp x g).symm
  change B (T (A.symm (AbelianProPQuotient.mk p _ (tameProjection c j x g)))) = _
  calc
    _ = B (T (AbelianProPQuotient.mk p _ g)) := congrArg (fun t => B (T t)) hA
    _ = B (AbelianProPQuotient.mk p _ (E g)) :=
      congrArg B (TwoPrimeSet.primaryCongr_apply_mk p E g)
    _ = _ := (tameAbelianProPEquivOfIsUnit_apply_mk d i p hp' y (E g)).trans
      (congrArg (fun t => AbelianProPQuotient.mk p _ (tameProjection d i y t))
        (pointedFundamentalGroupEquivOfIso_apply I x y hxy g))

attribute [local instance] CurveModel.isIntegral CurveModel.isProper CurveModel.smooth

section ProperPair

variable {k k' F E Ω : Type} [Field k] [Field k'] [Field F] [Field E] [Field Ω]
    [IsAlgClosed k] [IsAlgClosed k'] [IsSepClosed Ω] [Algebra k F] [Algebra k' E]
    (M : CurveModel k F) (N : CurveModel k' E) [IsNormalIntegral M.C] [IsNormalIntegral N.C]
    {U V : Scheme} [IsIntegral U] [IsNormalIntegral U] [IsLocallyNoetherian U]
    [IsIntegral V] [IsNormalIntegral V] [IsLocallyNoetherian V]
    (j : U ⟶ M.C) [IsOpenImmersion j] [QuasiCompact j] [QuasiSeparated j]
    (i : V ⟶ N.C) [IsOpenImmersion i] [QuasiCompact i] [QuasiSeparated i]
    (I : U ≅ V) (J : M.C ≅ N.C) (hIJ : I.hom ≫ i = j ≫ J.hom)
    (x : Spec (.of Ω) ⟶ U) (y : Spec (.of Ω) ⟶ V) (hxy : x ≫ I.hom = y)

include hIJ in
/-- At the residue prime, transport through the actual proper-fibre
isomorphism compares the two tame primary quotients. -/
theorem exists_tameCharacteristicPrimaryEquiv_of_openPairIso
    (p : ℕ) [Fact p.Prime] [CharP k p] [CharP k' p] :
    ∃ A : AbelianProPQuotient p (π₁ᵗ(M.toBase, j, x)) ≃ₜ*
      AbelianProPQuotient p (π₁ᵗ(N.toBase, i, y)),
      ∀ g, A (AbelianProPQuotient.mk p _ (tameProjection M.toBase j x g)) =
        AbelianProPQuotient.mk p _
          (tameProjection N.toBase i y (pointedFundamentalGroupHom I.hom x y hxy g)) := by
  obtain ⟨A, hA⟩ := exists_tameCharacteristicPrimaryCompactificationEquiv_at M j x p
  obtain ⟨B, hB⟩ := exists_tameCharacteristicPrimaryCompactificationEquiv_at N i y p
  have hpoint : (x ≫ j) ≫ J.hom = y ≫ i := by
    rw [Category.assoc, ← hIJ, ← Category.assoc, hxy]
  let E := pointedFundamentalGroupEquivOfIso J (x ≫ j) (y ≫ i) hpoint
  let T := TwoPrimeSet.primaryCongr p E
  refine ⟨A.trans (T.trans B.symm), fun g => ?_⟩
  let g' := pointedFundamentalGroupHom I.hom x y hxy g
  have he (g : π₁ᵉᵗ(x)) : E (fundamentalGroupHom j x g) =
      fundamentalGroupHom i y (pointedFundamentalGroupHom I.hom x y hxy g) := by
    have h := DFunLike.congr_fun
      (pointedFundamentalGroupHom_cover_commutes J.hom I.hom j i hIJ
        x (x ≫ j) y (y ≫ i) rfl hxy rfl hpoint) g
    exact (pointedFundamentalGroupEquivOfIso_apply J (x ≫ j) (y ≫ i) hpoint _).trans h.symm
  change B.symm (T (A (AbelianProPQuotient.mk p _ (tameProjection M.toBase j x g)))) = _
  apply B.injective
  rw [B.apply_symm_apply]
  calc
    _ = T (AbelianProPQuotient.mk p _ (fundamentalGroupHom j x g)) := congrArg T (hA g)
    _ = AbelianProPQuotient.mk p _ (E (fundamentalGroupHom j x g)) :=
      TwoPrimeSet.primaryCongr_apply_mk p E _
    _ = AbelianProPQuotient.mk p _ (fundamentalGroupHom i y g') :=
      congrArg (AbelianProPQuotient.mk p _) (he g)
    _ = _ := (hB g').symm

include hIJ in
/-- The full native abelian tame comparison for an actual isomorphic open
pair preserves every pointed étale representative. -/
theorem exists_tameAbelianizationEquiv_of_openPairIso
    (e : k ≃+* k') :
    ∃ A : TopologicalAbelianization (π₁ᵗ(M.toBase, j, x)) ≃ₜ*
      TopologicalAbelianization (π₁ᵗ(N.toBase, i, y)),
      ∀ g, A (TopologicalAbelianization.mk _ (tameProjection M.toBase j x g)) =
        TopologicalAbelianization.mk _
          (tameProjection N.toBase i y (pointedFundamentalGroupHom I.hom x y hxy g)) := by
  let f := tameProjection M.toBase j x
  let b := pointedFundamentalGroupHom I.hom x y hxy
  let t := tameProjection N.toBase i y
  let E := pointedFundamentalGroupEquivOfIso I x y hxy
  have hb : Function.Surjective b := by
    intro v
    obtain ⟨g, hg⟩ := E.surjective v
    exact ⟨g, (pointedFundamentalGroupEquivOfIso_apply I x y hxy g).symm.trans hg⟩
  have hprime (p : ℕ) [Fact p.Prime] (hp : (p : k) ≠ 0) :
      ∃ A : AbelianProPQuotient p (π₁ᵗ(M.toBase, j, x)) ≃ₜ*
        AbelianProPQuotient p (π₁ᵗ(N.toBase, i, y)),
        ∀ g, A (AbelianProPQuotient.mk p _ (f g)) = AbelianProPQuotient.mk p _ (t (b g)) := by
    have hp' : (p : k') ≠ 0 := by
      intro hzero
      apply hp
      apply e.injective
      rw [map_natCast, map_zero, hzero]
    exact exists_tameAbelianProPEquiv_of_openIso_of_isUnit M.toBase N.toBase j i I x y hxy p
      (isUnit_iff_ne_zero.mpr hp) (isUnit_iff_ne_zero.mpr hp')
  refine exists_abelianEquiv_of_primaryRepresentativeComparison f (t.comp b)
    (tameProjection_surjective M.toBase j x) ((tameProjection_surjective N.toBase i y).comp hb) ?_
  intro p hp
  rcases CharP.exists' k with hzero | ⟨r, hr, hchar⟩
  · let : CharZero k := hzero
    exact hprime p (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  · let : CharP k r := hchar
    by_cases hpr : p = r
    · subst p
      let : Fact r.Prime := hr
      let : CharP k' r := charP_of_injective_ringHom (f := e.toRingHom) e.injective r
      exact exists_tameCharacteristicPrimaryEquiv_of_openPairIso M N j i I J hIJ x y hxy r
    · apply hprime p
      intro heq
      exact hpr ((hp.out.dvd_iff_eq hr.out.ne_one).mp ((CharP.cast_eq_zero_iff k r p).mp heq))

end ProperPair

/-- A comparison on the literal smooth proper schemes uses their own
function fields. The result depends on the given open and proper isomorphisms. -/
theorem exists_tameAbelianizationEquiv_of_smoothProperOpenPairIso
    {k k' Ω : Type} [Field k] [Field k'] [Field Ω] [IsSepClosed Ω]
    [IsAlgClosed k] [IsAlgClosed k'] {C C' U V : Scheme}
    [IsIntegral C] [IsIntegral C'] [IsIntegral U] [IsIntegral V]
    (c : C ⟶ Spec (.of k)) [IsProper c] [SmoothOfRelativeDimension 1 c]
    (d : C' ⟶ Spec (.of k')) [IsProper d] [SmoothOfRelativeDimension 1 d]
    (j : U ⟶ C) [IsOpenImmersion j] [QuasiCompact j] [QuasiSeparated j]
    (i : V ⟶ C') [IsOpenImmersion i] [QuasiCompact i] [QuasiSeparated i]
    (I : U ≅ V) (J : C ≅ C') (hIJ : I.hom ≫ i = j ≫ J.hom)
    (x : Spec (.of Ω) ⟶ U) (y : Spec (.of Ω) ⟶ V) (hxy : x ≫ I.hom = y)
    (e : k ≃+* k') :
    ∃ A : TopologicalAbelianization (π₁ᵗ(c, j, x)) ≃ₜ*
      TopologicalAbelianization (π₁ᵗ(d, i, y)),
      ∀ g, A (TopologicalAbelianization.mk _ (tameProjection c j x g)) =
        TopologicalAbelianization.mk _
          (tameProjection d i y (pointedFundamentalGroupHom I.hom x y hxy g)) := by
  let : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  let : Smooth d := SmoothOfRelativeDimension.smooth 1 d
  let : Smooth (j ≫ c) := inferInstance
  let : Smooth (i ≫ d) := inferInstance
  let : IsNormalIntegral C := Smooth.isNormalIntegral_of_isIntegral c
  let : IsNormalIntegral C' := Smooth.isNormalIntegral_of_isIntegral d
  let : IsNormalIntegral U := Smooth.isNormalIntegral_of_isIntegral (j ≫ c)
  let : IsNormalIntegral V := Smooth.isNormalIntegral_of_isIntegral (i ≫ d)
  let : IsLocallyNoetherian U := LocallyOfFiniteType.isLocallyNoetherian (j ≫ c)
  let : IsLocallyNoetherian V := LocallyOfFiniteType.isLocallyNoetherian (i ≫ d)
  let : Algebra k C.functionField := (baseToFunctionField c).toAlgebra
  let : Algebra k' C'.functionField := (baseToFunctionField d).toAlgebra
  let M := CurveModel.ofSmoothProperCurve c
  let N := CurveModel.ofSmoothProperCurve d
  let : IsNormalIntegral M.C := inferInstanceAs (IsNormalIntegral C)
  let : IsNormalIntegral N.C := inferInstanceAs (IsNormalIntegral C')
  let jM : U ⟶ M.C := j
  let iN : V ⟶ N.C := i
  let : IsOpenImmersion jM := inferInstanceAs (IsOpenImmersion j)
  let : IsOpenImmersion iN := inferInstanceAs (IsOpenImmersion i)
  let : QuasiCompact jM := inferInstanceAs (QuasiCompact j)
  let : QuasiCompact iN := inferInstanceAs (QuasiCompact i)
  let : QuasiSeparated jM := inferInstanceAs (QuasiSeparated j)
  let : QuasiSeparated iN := inferInstanceAs (QuasiSeparated i)
  exact exists_tameAbelianizationEquiv_of_openPairIso M N jM iN I J hIJ x y hxy e

end EtaleFundamentalGroups.Tame

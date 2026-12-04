module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MarkedQuotients.MixedGeometricAction
public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.CurveProPCharacters
public import Nyll.AnabelianGeometry.FiniteField.OpenCurves.CompactificationH1FromOpenCurve
public import Nyll.EtaleFundamentalGroups.Cohomology.AdicPullback
public import Nyll.AnabelianGeometry.WeightFiltration.LiteralArithmeticBoundaryWeight

/-!
# The specified mixed arithmetic map preserves the actual boundary weight

The existing literal intrinsic-weight theorem already applies to fields finitely generated
over Q. The only new input here is the equivariance proved for the geometric abelian map
induced by the given mixed isomorphism. No full arithmetic-group isomorphism, boundary
matching, or weight-preservation hypothesis is introduced. This stage retains rational
compactification sections; passing to a finite field extension and descending remains a
separate step. Over a finite field the primary compactification kernel is the annihilator of
the proper Frobenius core. The identification uses rational continuous characters of the
actual geometric fundamental groups.
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits AlgebraicGeometry.FiniteEtale
open AlgebraicCurve EtaleCohomology.Classical EtaleFundamentalGroups.Cohomology
open AlgebraicGeometry.SmoothProperCurve EtaleFundamentalGroups
open EtaleFundamentalGroups.Inertia ProCGroups.Abelian NeronModelInfra
open ProCGroups.Abelian.MixedAbelianProSigma
open AnabelianGeometry.ArithmeticIsomorphisms

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] CurveModel.isIntegral CurveModel.isProper CurveModel.smooth

/-- Over a finitely generated characteristic-zero field, the original marked
mixed isomorphism preserves the actual compactification kernel on geometric
abelianization. The original arithmetic marking supplies equivariance. -/
theorem markedMixed_preserves_compactification_kernel_of_sections
    (k κ : Type) [Field k] [CharZero k] [Field.FG k]
    [Field κ] [CharZero κ] [IsAlgClosed κ] [Algebra k κ] [IsSepClosure k κ]
    {C₁ C₂ U₁ U₂ : Scheme}
    [CompactSpace U₁] [QuasiSeparatedSpace U₁]
    [CompactSpace U₂] [QuasiSeparatedSpace U₂]
    (c₁ : C₁ ⟶ Spec (.of k)) (c₂ : C₂ ⟶ Spec (.of k))
    [IsProper c₁] [SmoothOfRelativeDimension 1 c₁] [GeometricallyIntegral c₁]
    [IsProper c₂] [SmoothOfRelativeDimension 1 c₂] [GeometricallyIntegral c₂]
    (i₁ : U₁ ⟶ C₁) (i₂ : U₂ ⟶ C₂) [IsOpenImmersion i₁] [IsOpenImmersion i₂]
    [IsIntegral (Limits.pullback (specMap k κ) (i₁ ≫ c₁))]
    [IsIntegral (Limits.pullback (specMap k κ) (i₂ ≫ c₂))]
    {Ω₁ Ω₂ : Type} [Field Ω₁] [Field Ω₂] [IsSepClosed Ω₁] [IsSepClosed Ω₂]
    [Algebra (Limits.pullback (specMap k κ) (i₁ ≫ c₁)).functionField Ω₁]
    [Algebra (Limits.pullback (specMap k κ) (i₂ ≫ c₂)).functionField Ω₂]
    [IsSepClosure (Limits.pullback (specMap k κ) (i₁ ≫ c₁)).functionField Ω₁]
    [IsSepClosure (Limits.pullback (specMap k κ) (i₂ ≫ c₂)).functionField Ω₂]
    (ε₁ : SchemeHomOver (𝟙 (Spec (.of k))) c₁)
    (ε₂ : SchemeHomOver (𝟙 (Spec (.of k))) c₂)
    (sigma : Set ℕ) :
    let x₁ := (Limits.pullback (specMap k κ) (i₁ ≫ c₁)).genericExtensionMorphism Ω₁
    let x₂ := (Limits.pullback (specMap k κ) (i₂ ≫ c₂)).genericExtensionMorphism Ω₂
    let p₁ := arithmeticFundamentalGroupHom k κ (i₁ ≫ c₁)
      (x₁ ≫ Limits.pullback.snd (specMap k κ) (i₁ ≫ c₁))
    let p₂ := arithmeticFundamentalGroupHom k κ (i₂ ≫ c₂)
      (x₂ ≫ Limits.pullback.snd (specMap k κ) (i₂ ≫ c₂))
    ∀ (e : ArithmeticQuotient sigma p₁.toMonoidHom.ker ≃ₜ*
        ArithmeticQuotient sigma p₂.toMonoidHom.ker)
      (he : ∀ γ, arithmeticProjection sigma p₂ (e γ) = arithmeticProjection sigma p₁ γ),
    let E := geometricAbelianEquivOfMixed k κ (i₁ ≫ c₁) (i₂ ≫ c₂) x₁ x₂ sigma e he
    ((compactificationAbelianizationMap (coefficientModelMap (specMap k κ) c₁ i₁)
        x₁).toMonoidHom.ker).map E.toMonoidHom =
      (compactificationAbelianizationMap (coefficientModelMap (specMap k κ) c₂ i₂)
        x₂).toMonoidHom.ker := by
  intro x₁ x₂ p₁ p₂ e he E
  rw [literalArithmetic_compactification_kernel_eq_openCyclotomicSpan k κ c₁ i₁ ε₁,
    literalArithmetic_compactification_kernel_eq_openCyclotomicSpan k κ c₂ i₂ ε₂]
  exact openCyclotomicSpan_map_equiv
    (fun σ : κ ≃ₐ[k] κ => primeToRootsCoefficientMap κ κ σ.toRingHom)
    (fun σ => geometricAbelianGaloisAction k κ U₁ (i₁ ≫ c₁) x₁ σ)
    (fun σ => geometricAbelianGaloisAction k κ U₂ (i₂ ≫ c₂) x₂ σ)
    E.toMulEquiv
    (geometricAbelianEquivOfMixed_equivariant k κ (i₁ ≫ c₁) (i₂ ≫ c₂) x₁ x₂ sigma e he)

private theorem integralCharacter_eq_one_of_primary_mk_eq_one
    {C : Scheme} {Ω : Type} [Field Ω] (x : Spec (.of Ω) ⟶ C)
    (p : ℕ) [Fact p.Prime] (g : Aut (fiber x))
    (hg : AbelianProPQuotient.mk p _ g = 1)
    (χ : Aut (fiber x) →ₜ* Multiplicative ℤ_[p]) : χ g = 1 := by
  change Multiplicative.ofAdd ((χ g).toAdd) = Multiplicative.ofAdd (0 : ℤ_[p])
  apply congrArg Multiplicative.ofAdd
  apply PadicInt.ext_of_toZModPow.mp
  intro n
  let r : Multiplicative ℤ_[p] →ₜ* Multiplicative (ZMod (p ^ n)) :=
    ⟨(PadicInt.toZModPow n).toAddMonoidHom.toMultiplicative,
      continuous_ofAdd.comp ((PadicInt.continuous_toZModPow n).comp continuous_toAdd)⟩
  let ψ := r.comp χ
  have hψ : ψ g = 1 := by
    rw [← AbelianProPQuotient.liftPrimePowerCharacter_apply_mk p n ψ g, hg, map_one]
  change PadicInt.toZModPow n ((χ g).toAdd) = PadicInt.toZModPow n 0
  rw [map_zero]
  exact congrArg (fun y : Multiplicative (ZMod (p ^ n)) => y.toAdd) hψ

/-- Rational characters distinguish elements of the primary abelian group of
an actual smooth proper curve. The primary group has its proved finite
p-adic product presentation. -/
theorem properCurve_primary_mk_eq_one_iff_rational_characters
    {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    (M : CurveModel K F) (p : ℕ) [Fact p.Prime] (hp : IsUnit (p : K))
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ M.C) (g : Aut (fiber x)) :
    AbelianProPQuotient.mk p _ g = 1 ↔
      ∀ χ : rationalPadicCharacters x p, χ.toMul g = 1 := by
  constructor
  · intro hg χ
    obtain ⟨n, ψ, hψ⟩ := rationalCharacter_has_integral_multiple x p χ
    have hψg := integralCharacter_eq_one_of_primary_mk_eq_one x p g hg ψ.toMul
    have he := congrArg (fun η : rationalPadicCharacters x p => (η.toMul g).toAdd) hψ
    change (((p : ℤ_[p]) ^ n : ℤ_[p]) : ℚ_[p]) * (χ.toMul g).toAdd =
      ((ψ.toMul g).toAdd : ℚ_[p]) at he
    rw [hψg] at he
    have hp0 : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    have hn0 : (((p : ℤ_[p]) ^ n : ℤ_[p]) : ℚ_[p]) ≠ 0 := by
      intro hzero
      exact (pow_ne_zero n hp0) (PadicInt.ext hzero)
    exact congrArg Multiplicative.ofAdd ((mul_eq_zero.mp he).resolve_left hn0)
  · intro h
    have : CompactSpace M.C := QuasiCompact.compactSpace_of_compactSpace M.toBase
    obtain ⟨s, _, ⟨e⟩⟩ :=
      AnabelianGeometry.GeometricFundamentalGroup.exists_padicProductEquiv_abelianProP_curve
        M (𝟙 M.C) p hp x
    apply e.injective
    funext v
    let m := AbelianProPQuotient.mk p (Aut (fiber x))
    let f := (ContinuousMonoidHom.toContinuousMonoidHom e).comp m
    let χ : Aut (fiber x) →ₜ* Multiplicative ℤ_[p] :=
      { toFun := fun a => (f a v).down
        map_one' := congrArg (fun a : s → ULift.{1} (Multiplicative ℤ_[p]) => (a v).down)
          f.map_one
        map_mul' := fun a b =>
          congrArg (fun z : s → ULift.{1} (Multiplicative ℤ_[p]) => (z v).down)
            (f.map_mul a b)
        continuous_toFun := continuous_uliftDown.comp
          ((continuous_apply v).comp f.continuous) }
    have hχ := h (integralCharacterInclusion x p (Additive.ofMul χ))
    change Multiplicative.ofAdd ((χ g).toAdd : ℚ_[p]) = 1 at hχ
    have he := congrArg Multiplicative.toAdd hχ
    have he' : (χ g).toAdd = 0 := PadicInt.ext he
    change ULift.up (χ g) = e 1 v
    rw [map_one]
    exact congrArg (fun a : ℤ_[p] => ULift.up (Multiplicative.ofAdd a)) he'

/-- For the actual geometric fiber of a curve over a finite field,
the primary abelianized compactification kernel is the annihilator of the
intrinsic Frobenius core of open cohomology. -/
theorem finiteField_primary_compactification_eq_one_iff_frobeniusCore
    {k K F : Type} [Field k] [Fintype k] [Field K] [IsAlgClosed K]
    [Algebra k K] [Algebra.IsAlgebraic k K] [Field F] [Algebra K F]
    [Algebra.EssFiniteType K F] [IsCurveOver K F]
    {C U : Scheme} (c : C ⟶ Spec (.of k))
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (i : U ⟶ C)
    [IsIntegral (pullback (specMap k K) (i ≫ c))]
    [CompactSpace (pullback (specMap k K) (i ≫ c) : Scheme)]
    (M : CurveModel K F) (eC : M.C ≅ pullback c (specMap k K))
    (heC : eC.hom ≫ pullback.snd c (specMap k K) = M.toBase)
    (j : pullback (specMap k K) (i ≫ c) ⟶ M.C) [IsOpenImmersion j]
    (hj : DenseRange j)
    (hproj : j ≫ eC.hom ≫ pullback.fst c (specMap k K) =
      pullback.snd (specMap k K) (i ≫ c) ≫ i)
    (hbase : j ≫ M.toBase = pullback.fst (specMap k K) (i ≫ c))
    {Ω : Type} [Field Ω] [Algebra (pullback (specMap k K) (i ≫ c)).functionField Ω]
    [IsSepClosed Ω] [IsSepClosure (pullback (specMap k K) (i ≫ c)).functionField Ω]
    {Ψ : Type} [Field Ψ] [IsSepClosed Ψ]
    (x : Spec (.of Ψ) ⟶ pullback (specMap k K) (i ≫ c))
    (p : ℕ+) [Fact (p : ℕ).Prime] (hp : IsUnit ((p : ℕ) : K)) :
    let θ := coefficientBaseChangeIso k K (i ≫ c)
      (FiniteField.frobeniusAlgEquivOfAlgebraic k K)
    ∀ g : Aut (fiber x),
      AbelianProPQuotient.mk (p : ℕ) _ (fundamentalGroupHom j x g) = 1 ↔
        ∀ a ∈ LinearMap.scalarPowerCore (rationalEllAdicPullback θ.inv (p : ℕ) 1)
          (Fintype.card k : ℚ_[p]),
          (rationalEllAdicH1CharacterEquiv x (p : ℕ) a).toMul g = 1 := by
  intro θ g
  have hproper := AnabelianGeometry.FiniteField.properH1_range_eq_scalarPowerCore
    c i M eC heC j hj hproj hbase (Ω := Ω) p hp
  change LinearMap.range (rationalEllAdicPullback j (p : ℕ) 1) =
    LinearMap.scalarPowerCore (rationalEllAdicPullback θ.inv (p : ℕ) 1)
      (Fintype.card k : ℚ_[p]) at hproper
  rw [← hproper, properCurve_primary_mk_eq_one_iff_rational_characters M (p : ℕ) hp]
  have hpull (b : rationalEllAdicCohomology (p : ℕ) M.C 1) :
      (rationalEllAdicH1CharacterEquiv x (p : ℕ)
          (rationalEllAdicPullback j (p : ℕ) 1 b)).toMul g =
        (rationalEllAdicH1CharacterEquiv (x ≫ j) (p : ℕ) b).toMul
          (fundamentalGroupHom j x g) :=
    congrArg (fun χ : rationalPadicCharacters x (p : ℕ) => χ.toMul g)
      (LinearMap.congr_fun (rationalEllAdicH1Character_schemePullback j x (p : ℕ)) b)
  constructor
  · rintro h a ⟨b, rfl⟩
    rw [hpull]
    exact h _
  · intro h χ
    let E := rationalEllAdicH1CharacterEquiv (x ≫ j) (p : ℕ)
    obtain ⟨b, rfl⟩ := E.surjective χ
    exact (hpull b).symm.trans (h _ ⟨b, rfl⟩)

end AnabelianGeometry.WeightFiltration

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.DescendedOpenAbelianSpecializationInertia
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.OriginalMixedSpecializationTransport

/-! # The original inertia kernel of the literal completed specialization -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicGeometry.SmoothProperCurve
open AlgebraicCurve IsLocalRing
open EtaleFundamentalGroups EtaleFundamentalGroups.Tame
open AnabelianGeometry.GeometricFundamentalGroup
open ProCGroups ProCGroups.ProC ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.WeightFiltration

section

variable {R E L : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [IsNoetherianRing R] [CharZero R] [HenselianLocalRing R]
  [IsAdicComplete (maximalIdeal R) R] [IsAlgClosed (ResidueField R)]
  [Field E] [Field L] [CharZero E] [CharZero L] [IsAlgClosed L]
  [Algebra R E] [IsFractionRing R E] [Algebra E L] [Algebra R L] [IsScalarTower R E L]
  [IsSepClosure E L] {C U : Scheme} (c : C ⟶ Spec (.of R)) [IsProper c]
  [SmoothOfRelativeDimension 1 c] [GeometricallyConnected c]

local notation "κ" => ResidueField R

local notation "bRE" => Spec.algebraMap R E
local notation "bEL" => Spec.algebraMap E L
local notation "bRL" => Spec.algebraMap R L
local notation "s" => Spec.map (CommRingCat.ofHom (residue R))
local notation "cE" => pullback.snd c bRE
local notation "cL" => pullback.snd c bRL

variable (i : U ⟶ Limits.pullback c (Spec.algebraMap R E)) [IsOpenImmersion i]
  [IsIntegral U] [CompactSpace U] [QuasiSeparatedSpace U]
  [IsIntegral (Limits.pullback c (Spec.algebraMap R L))]
  [IsNormalIntegral (Limits.pullback c (Spec.algebraMap R L))]

local notation "g" => i ≫ cE
local notation "W" => (pullback bEL g : Scheme)

variable [IsIntegral (Limits.pullback (Spec.algebraMap E L)
    (i ≫ Limits.pullback.snd c (Spec.algebraMap R E)))]
  [CompactSpace (Limits.pullback (Spec.algebraMap E L)
    (i ≫ Limits.pullback.snd c (Spec.algebraMap R E)) : Scheme)]
  (V : ValuationSubring L) [Algebra R V] [IsScalarTower R V L]
  [IsLocalHom (algebraMap R V)] [Algebra R (ResidueField V)]
  [IsScalarTower R V (ResidueField V)] [Algebra (ResidueField R) (ResidueField V)]
  [IsScalarTower R (ResidueField R) (ResidueField V)]
  (p : ℕ) [Fact p.Prime] [CharP (ResidueField R) p] (Q : C.Opens)

local notation "S₀" => (pullback s (Q.ι ≫ c) : Scheme)
local notation "b" => pullback.snd s (Q.ι ≫ c)

variable [IsIntegral (Limits.pullback (Spec.map (CommRingCat.ofHom (residue R))) (Q.ι ≫ c))]
  [IsNormalIntegral (Limits.pullback (Spec.map (CommRingCat.ofHom (residue R))) (Q.ι ≫ c))]
  [IsLocallyNoetherian (Limits.pullback (Spec.map (CommRingCat.ofHom (residue R))) (Q.ι ≫ c))]
attribute [local instance] AlgebraicGeometry.SmoothOfRelativeDimension.pullback_snd
  CurveModel.isIntegral CurveModel.isProper CurveModel.smooth

/-- Transfer the pointwise completed kernel directly to the original geometric
open. Both relative maps are held fixed in this application. -/
theorem originalMarkedPrimaryKernel_of_literalCompletedLift
    {F : Type} [Field F] [Algebra κ F] (M : CurveModel κ F) [IsNormalIntegral M.C]
    (e : M.C ≅ pullback c s) (j : S₀ ⟶ M.C)
    [IsOpenImmersion j] [QuasiCompact j] [QuasiSeparated j]
    (hSquare : b ≫ Q.ι = (j ≫ e.hom) ≫ pullback.fst c s)
    (B : C.IdealSheafData) [IsFiniteEtale (B.subschemeι ≫ c)] [Nonempty B.subscheme]
    (h : bRL = bEL ≫ bRE) {T : Type} (m : T → (Spec (.of E) ⟶ pullback c bRE))
    (hm : ∀ k, m k ≫ cE = 𝟙 _)
    (hDisj : ∀ k l, k ≠ l → Disjoint (Set.range (m k)) (Set.range (m l)))
    (hMarks : (Set.range i)ᶜ = ⋃ k, Set.range (m k))
    (a : W ⟶ (Q : Scheme))
    (ha : a ≫ Q.ι = descendedOpenEtaInclusion c bRE bRL h i ≫ pullback.fst c bRL)
    (marking : TameGenericMarking E L g)
    (k K : Type) [Field k] [Field K] [Algebra k K] [IsSepClosure k K]
    {X : Scheme} [CompactSpace X] [QuasiSeparatedSpace X]
    (f₀ : X ⟶ Spec (.of k))
    [ConnectedSpace (pullback (Spec.algebraMap k K) f₀ : Scheme)]
    {Λ : Type} [Field Λ] [IsSepClosed Λ]
    (x₀ : Spec (.of Λ) ⟶ pullback (Spec.algebraMap k K) f₀)
    {J : Type} [Monoid J] (l₀ : J →* Gal(K/k)) (lη : J →* Gal(L/E))
    (hlη : Function.Surjective lη)
    (hInertia : Function.Surjective ((V.decompositionSubgroup E).subtype.comp
      (V.inertiaSubgroup E).subtype)) :
    let Ω := SeparableClosure U.functionField
    let _ : Algebra (Scheme.functionField W) Ω := marking.fieldAlgebra
    let x := Scheme.genericExtensionMorphism W Ω
    let y := characteristicPrimaryGenericPoint S₀
    let G := π₁ᵗ(M.toBase, j, y)
    let A := TopologicalAbelianization G
    let _ : TotallyDisconnectedSpace A :=
      totallyDisconnectedSpace_quotient_closedNormal (Subgroup.closedCommutator G)
        (Subgroup.isClosed_closedCommutator G)
    ∀ (Aη : TopologicalAbelianization (π₁ᵉᵗ(x)) ≃ₜ* TopologicalAbelianization (π₁ᵉᵗ(x₀))),
      (∀ q z, Aη (geometricAbelianGaloisAction E L U g x (lη q) z) =
        geometricAbelianGaloisAction k K X f₀ x₀ (l₀ q) (Aη z)) →
    ∀ (t : fiber (x ≫ a) ≅ fiber (y ≫ b)),
    let α := (ContinuousMonoidHom.toContinuousMonoidHom (continuousConjAut t)).comp
      (fundamentalGroupHom a x)
    ∀ (r : π₁ᵉᵗ(y ≫ b) →ₜ* A)
      (rₚ : π₁ᵉᵗ((y ≫ b) ≫ Q.ι) →ₜ* AbelianProPQuotient p G),
      (∀ z, r (fundamentalGroupHom b y z) =
        TopologicalAbelianization.mk G (tameProjection M.toBase j y z)) →
      (∀ z, (primaryQuotientPair p A (r z)).1 =
        rₚ (fundamentalGroupHom Q.ι (y ≫ b) z)) →
    let f := TopologicalAbelianization.lift (r.comp α)
    let f₀' := f.comp (ContinuousMonoidHom.toContinuousMonoidHom Aη.symm)
    let jη := descendedOpenEtaInclusion c bRE bRL h i
    let _ : IsOpenImmersion jη := descendedOpen_isOpenImmersion c bRE bRL h i
    let Gη := π₁ᵗ(cL, jη, x)
    ∃ dₚ : AbelianProPQuotient p (π₁ᵉᵗ(x₀)) ≃ₜ* AbelianProPQuotient p Gη,
      ∀ z : π₁ᵉᵗ(x₀), primaryQuotientMap p f₀' (AbelianProPQuotient.mk p (π₁ᵉᵗ(x₀)) z) = 1 ↔
        inertiaTorsionFreeProjection p
          ((geometricPrimaryGaloisRepresentation k K f₀ x₀ p dₚ).comp l₀)
          (Additive.ofMul (dₚ (AbelianProPQuotient.mk p (π₁ᵉᵗ(x₀)) z))) = 0 := by
  intro Ω hAlg x y G A hDisc Aη hAη t α r rₚ hr hp f f₀' jη hJη Gη
  let eₚ := TwoPrimeSet.primaryCongr p (tameProjectionEquivOfCharZero cL jη x)
  let l := (V.decompositionSubgroup E).subtype.comp (V.inertiaSubgroup E).subtype
  have hK := completedMarkedPrimaryKernel_iff_inertiaProjection
    (R := R) (E := E) (L := L) c i V p Q M e j hSquare B h m hm hDisj hMarks a ha marking
  have hPointwise := hK t r rₚ hr hp
  have hTransport := exists_originalPrimaryKernel_of_completed_inertia E L k K g f₀ x x₀ p
    l hInertia lη hlη l₀ Aη hAη (T := Gη) (B := A) eₚ f
  exact hTransport hPointwise

end

end AnabelianGeometry.WeightFiltration

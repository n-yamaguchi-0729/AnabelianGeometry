/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.DescendedNativePrimaryInertiaKernel
public import Nyll.AnabelianGeometry.WeightFiltration.RelativePrimarySpecializationComparison
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.TameGenericMarking
public import Nyll.ProCGroups.Abelian.RelativeAbelianSpecialization

/-! # Inertia and the relative abelian specialization of a descended open -/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicCurve CategoryTheory Limits
open AlgebraicGeometry.RelPicard EtaleFundamentalGroups EtaleFundamentalGroups.Tame
open ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma
open GoodReductionJacobian GoodReductionJacobian.RelativeGroupLaw
open GoodReductionJacobian.RelativeGroupLaw.UnitMultiplication
open AnabelianGeometry.ArithmeticIsomorphisms AnabelianGeometry.GeometricFundamentalGroup

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale CategoryTheory Limits
open CategoryTheory.PreGaloisCategory CategoryTheory.MonoidalCategory
open AlgebraicGeometry.RelPicard EtaleFundamentalGroups.Tame
open GoodReductionJacobian NeronModelInfra
open GoodReductionJacobian.RelativeGroupLaw
open GoodReductionJacobian.RelativeGroupLaw.UnitMultiplication
open ProCGroups ProCGroups.Abelian ProCGroups.ProC JacobianVarieties.Kummer

namespace AnabelianGeometry.WeightFiltration

variable {R E K Ω : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [CharZero R]
  [HenselianLocalRing R] [IsNoetherianRing R] [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
  [IsAlgClosed (IsLocalRing.ResidueField R)]
  [Field E] [Field K] [CharZero E] [CharZero K] [IsAlgClosed K]
  [Algebra R E] [IsFractionRing R E] [Algebra E K] [Algebra R K] [IsScalarTower R E K]
  [IsSepClosure E K] [Field Ω] [IsSepClosed Ω]
  [Algebra E Ω] [Algebra K Ω] [IsScalarTower E K Ω]
  {C U : Scheme} (c : C ⟶ Spec (.of R)) [IsProper c] [SmoothOfRelativeDimension 1 c]
  [GeometricallyConnected c]
  (i : U ⟶ Limits.pullback c (Spec.algebraMap R E)) [IsOpenImmersion i]
  [CompactSpace U] [QuasiSeparatedSpace U]
  [IsIntegral (Limits.pullback c (Spec.algebraMap R K))]
  [IsNormalIntegral (Limits.pullback c (Spec.algebraMap R K))]

local notation "bRE" => Spec.algebraMap R E
local notation "bRK" => Spec.algebraMap R K
local notation "bEK" => Spec.algebraMap E K
local notation "cE" => pullback.snd c bRE
local notation "cK" => pullback.snd c bRK
local notation "sE" => i ≫ cE
local notation "Ubar" => Limits.pullback bEK sE

variable [IsIntegral (Limits.pullback (Spec.algebraMap E K)
  (i ≫ Limits.pullback.snd c (Spec.algebraMap R E)))]
variable [CompactSpace (Limits.pullback (Spec.algebraMap E K)
  (i ≫ Limits.pullback.snd c (Spec.algebraMap R E)) : Scheme)]
variable [Algebra (Limits.pullback (Spec.algebraMap E K)
  (i ≫ Limits.pullback.snd c (Spec.algebraMap R E))).functionField Ω]
variable [IsSepClosure (Limits.pullback (Spec.algebraMap E K)
  (i ≫ Limits.pullback.snd c (Spec.algebraMap R E))).functionField Ω]
variable (V : ValuationSubring K) [Algebra R V] [IsScalarTower R V K]
  [IsLocalHom (algebraMap R V)]
  [Algebra R (IsLocalRing.ResidueField V)] [IsScalarTower R V (IsLocalRing.ResidueField V)]
  [Algebra (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField V)]
  [IsScalarTower R (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField V)]
variable (p : ℕ) [Fact p.Prime] [CharP (IsLocalRing.ResidueField R) p]
variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [CharP k p]
  (s : Spec (.of k) ⟶ Spec (.of R)) (ι : IsLocalRing.ResidueField R →+* k)
  (hs : s = Spec.map (CommRingCat.ofHom ι) ≫ Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))
  (O : C.Opens)
  [IsIntegral (pullback s (O.ι ≫ c))] [IsNormalIntegral (pullback s (O.ι ≫ c))]
  [IsLocallyNoetherian (pullback s (O.ι ≫ c))]

local notation "Us" => pullback s (O.ι ≫ c)
local notation "b" => pullback.snd s (O.ι ≫ c)
local notation "y" => characteristicPrimaryGenericPoint Us
local notation "ks" => pullback.fst c s
local notation "kη" => pullback.fst c bRK

variable (M : CurveModel k F) [IsNormalIntegral M.C] (es : M.C ≅ pullback c s)
  (js : pullback s (O.ι ≫ c) ⟶ M.C)
  [IsOpenImmersion js] [QuasiCompact js] [QuasiSeparated js]
  (hSquare : pullback.snd s (O.ι ≫ c) ≫ O.ι = (js ≫ es.hom) ≫ pullback.fst c s)

attribute [local instance] AlgebraicGeometry.SmoothOfRelativeDimension.pullback_snd
  CurveModel.isIntegral CurveModel.isProper CurveModel.smooth

include ι hs hSquare in
/-- The original proper relative primary lift detects the torsion-free
inertia projection on actual representatives of the descended open. -/
theorem relativePrimaryLift_eq_one_iff_inertiaProjection
    (B : C.IdealSheafData) [IsFiniteEtale (B.subschemeι ≫ c)] [Nonempty B.subscheme]
    (h : bRK = bEK ≫ bRE) {I : Type} (m : I → (Spec (.of E) ⟶ pullback c bRE))
    (hm : ∀ k, m k ≫ cE = 𝟙 _)
    (hdisj : ∀ k l, k ≠ l → Disjoint (Set.range (m k)) (Set.range (m l)))
    (hmarks : (Set.range i)ᶜ = ⋃ k, Set.range (m k))
    (hp : (p : R) ∈ IsLocalRing.maximalIdeal R)
    (a : Ubar ⟶ (O : Scheme))
    (ha : a ≫ O.ι = descendedOpenEtaInclusion c bRE bRK h i ≫ kη) :
    let x := (Ubar).genericExtensionMorphism Ω
    let jη := descendedOpenEtaInclusion c bRE bRK h i
    let _ : IsOpenImmersion jη := descendedOpen_isOpenImmersion c bRE bRK h i
    ∀ (_hcoef : x ≫ pullback.fst bEK sE = ξ K Ω)
      (_hbase : (x ≫ pullback.snd bEK sE) ≫ sE = ξ E Ω)
      (t : fiber (x ≫ a) ≅ fiber (y ≫ b)),
    let G := π₁ᵗ(M.toBase, js, y)
    let α := (ContinuousMonoidHom.toContinuousMonoidHom (continuousConjAut t)).comp
      (fundamentalGroupHom a x)
    let e := tameProjectionEquivOfCharZero cK jη x
    let l := (V.decompositionSubgroup E).subtype.comp (V.inertiaSubgroup E).subtype
    let ρ := (geometricPrimaryGaloisRepresentation E K sE x p (TwoPrimeSet.primaryCongr p e)).comp l
    ∀ (rₚ : π₁ᵉᵗ((y ≫ b) ≫ O.ι) →ₜ* AbelianProPQuotient p G),
      (∀ w : π₁ᵉᵗ(y), rₚ (fundamentalGroupHom O.ι (y ≫ b) (fundamentalGroupHom b y w)) =
        AbelianProPQuotient.mk p G (tameProjection M.toBase js y w)) →
      ∀ v : π₁ᵉᵗ(x), rₚ (fundamentalGroupHom O.ι (y ≫ b) (α v)) = 1 ↔
        inertiaTorsionFreeProjection p ρ (Additive.ofMul
          (AbelianProPQuotient.mk p _ (tameProjection cK jη x v))) = 0 := by
  intro x jη hj hcoef hbase t G α e l ρ rₚ hClosed
  let : IsOpenImmersion jη := hj
  let yη := x ≫ jη
  let yₛ := y ≫ (js ≫ es.hom)
  have hys : (y ≫ js) ≫ es.hom = yₛ := Category.assoc y js es.hom
  obtain ⟨T, hT⟩ := exists_characteristicPrimarySpecialization_matches_relativeLift
    R c O bRK s ι hs p M es js hSquare a jη ha x t rₚ hClosed
  intro v
  change rₚ (fundamentalGroupHom O.ι (y ≫ b)
    (continuousConjAut t (fundamentalGroupHom a x v))) = 1 ↔ _
  rw [hT v]
  exact characteristicPrimarySpecialization_descendedOpen_eq_one_iff_inertiaProjection
    (R := R) (E := E) (K := K) (Ω := Ω)
    c i V p s ι hs M es js yₛ hys B h m hm hdisj hmarks hp hcoef hbase T
    (AbelianProPQuotient.mk p _ (tameProjection cK jη x v))

include ι hs hSquare in
/-- For the actual descended open, the primary coordinate of the full
abelian specialization has the kernel of the torsion-free inertia projection. -/
theorem primaryKernel_relativeAbelianSpecialization_iff_inertiaProjection
    (B : C.IdealSheafData) [IsFiniteEtale (B.subschemeι ≫ c)] [Nonempty B.subscheme]
    (h : bRK = bEK ≫ bRE) {I : Type} (m : I → (Spec (.of E) ⟶ pullback c bRE))
    (hm : ∀ k, m k ≫ cE = 𝟙 _)
    (hdisj : ∀ k l, k ≠ l → Disjoint (Set.range (m k)) (Set.range (m l)))
    (hmarks : (Set.range i)ᶜ = ⋃ k, Set.range (m k))
    (hp : (p : R) ∈ IsLocalRing.maximalIdeal R)
    (a : Ubar ⟶ (O : Scheme))
    (ha : a ≫ O.ι = descendedOpenEtaInclusion c bRE bRK h i ≫ kη) :
    let x := (Ubar).genericExtensionMorphism Ω
    let jη := descendedOpenEtaInclusion c bRE bRK h i
    let _ : IsOpenImmersion jη := descendedOpen_isOpenImmersion c bRE bRK h i
    ∀ (_hcoef : x ≫ pullback.fst bEK sE = ξ K Ω)
      (_hbase : (x ≫ pullback.snd bEK sE) ≫ sE = ξ E Ω)
      (t : fiber (x ≫ a) ≅ fiber (y ≫ b)),
    let G := π₁ᵗ(M.toBase, js, y)
    let A := TopologicalAbelianization G
    let _ : TotallyDisconnectedSpace A :=
      totallyDisconnectedSpace_quotient_closedNormal (Subgroup.closedCommutator G)
        (Subgroup.isClosed_closedCommutator G)
    let α := (ContinuousMonoidHom.toContinuousMonoidHom (continuousConjAut t)).comp
      (fundamentalGroupHom a x)
    let e := tameProjectionEquivOfCharZero cK jη x
    let l := (V.decompositionSubgroup E).subtype.comp (V.inertiaSubgroup E).subtype
    let ρ := (geometricPrimaryGaloisRepresentation E K sE x p (TwoPrimeSet.primaryCongr p e)).comp l
    ∀ (r : π₁ᵉᵗ(y ≫ b) →ₜ* A)
      (rₚ : π₁ᵉᵗ((y ≫ b) ≫ O.ι) →ₜ* AbelianProPQuotient p G),
      (∀ v, r (fundamentalGroupHom b y v) =
        TopologicalAbelianization.mk G (tameProjection M.toBase js y v)) →
      (∀ v, (primaryQuotientPair p A (r v)).1 =
        rₚ (fundamentalGroupHom O.ι (y ≫ b) v)) →
      let f := TopologicalAbelianization.lift (r.comp α)
      ∀ v : π₁ᵉᵗ(x), primaryQuotientMap p f (AbelianProPQuotient.mk p (π₁ᵉᵗ(x)) v) = 1 ↔
        inertiaTorsionFreeProjection p ρ (Additive.ofMul
          (AbelianProPQuotient.mk p _ (tameProjection cK jη x v))) = 0 := by
  intro x jη hj hcoef hbase t G A hA α e l ρ r rₚ hr hrₚ f
  let : IsOpenImmersion jη := hj
  let : TotallyDisconnectedSpace A := hA
  let yη := x ≫ jη
  let yₛ := y ≫ (js ≫ es.hom)
  have hys : (y ≫ js) ≫ es.hom = yₛ := Category.assoc y js es.hom
  obtain ⟨T, hT⟩ := exists_characteristicPrimarySpecialization_eq_abelianSpecialization_primary
    R c O bRK s ι hs p M es js hSquare a jη ha x t r rₚ hr hrₚ
  intro v
  rw [hT v]
  exact characteristicPrimarySpecialization_descendedOpen_eq_one_iff_inertiaProjection
    (R := R) (E := E) (K := K) (Ω := Ω)
    c i V p s ι hs M es js yₛ hys B h m hm hdisj hmarks hp hcoef hbase T
    (AbelianProPQuotient.mk p _ (tameProjection cK jη x v))

end AnabelianGeometry.WeightFiltration

open IsLocalRing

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

/-- For the exact marked completed model, the local inertia projection
describes the primary kernel of the specified full abelian specialization
at its marked geometric generic point. -/
theorem completedMarkedPrimaryKernel_iff_inertiaProjection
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
    (marking : TameGenericMarking E L g) :
    let Ω := SeparableClosure U.functionField
    let _ : Algebra (Scheme.functionField W) Ω := marking.fieldAlgebra
    let x := Scheme.genericExtensionMorphism W Ω
    let y := characteristicPrimaryGenericPoint S₀
    let jη := descendedOpenEtaInclusion c bRE bRL h i
    let _ : IsOpenImmersion jη := descendedOpen_isOpenImmersion c bRE bRL h i
    let J := tameProjectionEquivOfCharZero cL jη x
    let G := π₁ᵗ(M.toBase, j, y)
    let A := TopologicalAbelianization G
    let _ : TotallyDisconnectedSpace A :=
      totallyDisconnectedSpace_quotient_closedNormal (Subgroup.closedCommutator G)
        (Subgroup.isClosed_closedCommutator G)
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
    let l := (V.decompositionSubgroup E).subtype.comp (V.inertiaSubgroup E).subtype
    let eₚ := TwoPrimeSet.primaryCongr p J
    let ρ := (geometricPrimaryGaloisRepresentation E L g x p eₚ).comp l
    ∀ z : π₁ᵉᵗ(x), primaryQuotientMap p f (AbelianProPQuotient.mk p (π₁ᵉᵗ(x)) z) = 1 ↔
      inertiaTorsionFreeProjection p ρ (Additive.ofMul
        (eₚ (AbelianProPQuotient.mk p (π₁ᵉᵗ(x)) z))) = 0 := by
  intro Ω hAlg x y jη hOpen J G A hDisc t α r rₚ hr hp f l eₚ ρ z
  let _ : IsSepClosure (Scheme.functionField W) Ω := marking.geometricClosure
  let _ : Algebra E Ω := marking.baseAlgebra
  let _ : Algebra L Ω := marking.geometricAlgebra
  let _ : IsScalarTower E L Ω := marking.coefficientTower
  have hs : s = Spec.map (CommRingCat.ofHom (RingHom.id κ)) ≫ s := by
    rw [CommRingCat.ofHom_id, Spec.map_id, Category.id_comp]
  have hpR : (p : R) ∈ maximalIdeal R := (residue_eq_zero_iff _).mp (by
    rw [map_natCast, CharP.cast_eq_zero κ p])
  have hx : x ≫ pullback.fst bEL g = Spec.algebraMap L Ω := marking.overCoefficient
  have hx' : (x ≫ pullback.snd bEL g) ≫ g = Spec.algebraMap E Ω :=
    (congrArg (· ≫ g) marking.overOriginal).trans marking.overBase
  have hPrim := primaryKernel_relativeAbelianSpecialization_iff_inertiaProjection
    (R := R) (E := E) (K := L) (Ω := Ω) c i V p s (RingHom.id κ) hs Q M e j hSquare
  have hGeom := hPrim B h m hm hDisj hMarks hpR a ha
  have hKernel := hGeom hx hx' t r rₚ hr hp z
  simpa only [eₚ, J, TwoPrimeSet.primaryCongr_apply_mk, tameProjectionEquivOfCharZero_apply]
    using hKernel

end

end AnabelianGeometry.WeightFiltration

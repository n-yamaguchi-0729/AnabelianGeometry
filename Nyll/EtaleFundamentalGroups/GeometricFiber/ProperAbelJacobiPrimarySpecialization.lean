/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.OriginalPrimaryReductionMonodromy
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ProperCompleteGeometricSpecializationBaseChange
public import Nyll.EtaleFundamentalGroups.GeometricFiber.UnitSectionFiberComparison

/-! # Proper curve specialization and the Abel–Jacobi map -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.FiniteEtale GoodReductionJacobian NeronModelInfra
open GoodReductionJacobian.RelativeGroupLaw
open GoodReductionJacobian.RelativeGroupLaw.UnitMultiplication

universe u

namespace AnabelianGeometry.GeometricFundamentalGroup

section MarkedPoint

variable {R A : Type u} [CommRing R] [CommRing A] {C J : Scheme.{u}}
  (c : C ⟶ Spec (.of R)) {j : J ⟶ Spec (.of R)}
  (mark : SchemeHomOver (𝟙 (Spec (.of R))) c)
  (v : Spec (.of A) ⟶ Spec (.of R))

/-- The literal point of the actual fibre supplied by the original section. -/
def markedProperFiberPoint : Spec (.of A) ⟶ pullback c v :=
  pullback.lift (v ≫ mark.val) (𝟙 _) ((Category.assoc v mark.val c).trans
    ((congrArg (v ≫ ·) mark.property).trans ((Category.comp_id v).trans (Category.id_comp v).symm)))

theorem markedProperFiberPoint_fst :
    markedProperFiberPoint c mark v ≫ pullback.fst c v = v ≫ mark.val :=
  pullback.lift_fst _ _ _

theorem markedProperFiberPoint_snd :
    markedProperFiberPoint c mark v ≫ pullback.snd c v = 𝟙 _ :=
  pullback.lift_snd _ _ _

/-- A relative Abel–Jacobi map carrying the original mark to zero sends the
literal point of every fibre to the original base-changed unit. -/
theorem markedProperFiberPoint_abelJacobi_eq_unit
    (G : RelativeGroupLaw R j) (aj : SchemeHomOver c j)
    (haj : mark.val ≫ aj.val = (G.one (𝟙 (Spec (.of R)))).val) :
    markedProperFiberPoint c mark v ≫ properFamilyFiberMap c j aj.val aj.property v =
      ((G.baseChange v).one (𝟙 (Spec (.of A)))).val := by
  let x := markedProperFiberPoint c mark v
  let q := properFamilyFiberMap c j aj.val aj.property v
  let y := (G.baseChange v).one (𝟙 (Spec (.of A)))
  let e := (G.one (𝟙 (Spec (.of R)))).val
  change x ≫ q = y.val
  apply pullback.hom_ext
  · calc
      (x ≫ q) ≫ pullback.fst j v = x ≫ (q ≫ pullback.fst j v) := Category.assoc _ _ _
      _ = x ≫ (pullback.fst c v ≫ aj.val) :=
        congrArg (x ≫ ·) (properFamilyFiberMap_fst c j aj.val aj.property v)
      _ = (x ≫ pullback.fst c v) ≫ aj.val := (Category.assoc _ _ _).symm
      _ = (v ≫ mark.val) ≫ aj.val := congrArg (· ≫ aj.val) (markedProperFiberPoint_fst c mark v)
      _ = v ≫ (mark.val ≫ aj.val) := Category.assoc _ _ _
      _ = v ≫ e := congrArg (v ≫ ·) haj
      _ = (𝟙 (Spec (.of A)) ≫ v) ≫ e := congrArg (· ≫ e) (Category.id_comp v).symm
      _ = y.val ≫ pullback.fst j v := (baseChange_unit_point_fst G v (𝟙 _)).symm
  · calc
      (x ≫ q) ≫ pullback.snd j v = x ≫ (q ≫ pullback.snd j v) := Category.assoc _ _ _
      _ = x ≫ pullback.snd c v :=
        congrArg (x ≫ ·) (properFamilyFiberMap_snd c j aj.val aj.property v)
      _ = 𝟙 _ := markedProperFiberPoint_snd c mark v
      _ = y.val ≫ pullback.snd j v := y.property.symm

end MarkedPoint

section ProperSpecialization

variable {R Ω : Type u} [CommRing R] [IsDomain R] [HenselianLocalRing R]
  [IsNoetherianRing R] [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
  [IsAlgClosed (IsLocalRing.ResidueField R)] [Field Ω] [IsSepClosed Ω] [Algebra R Ω]
  {C J : Scheme.{u}} (c : C ⟶ Spec (.of R)) [IsProper c]
  {j : J ⟶ Spec (.of R)} [IsProper j] [Smooth j] [GeometricallyConnected j]
  (G : RelativeGroupLaw R j) (hc : G.IsCommutative)
  (V : ValuationSubring Ω) [Algebra R V] [IsScalarTower R V Ω]
  [Algebra R (IsLocalRing.ResidueField V)] [IsScalarTower R V (IsLocalRing.ResidueField V)]
  [Algebra (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField V)]
  [IsScalarTower R (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField V)]
  (mark : SchemeHomOver (𝟙 (Spec (.of R))) c)
  (aj : SchemeHomOver c j) (haj : mark.val ≫ aj.val = (G.one (𝟙 (Spec (.of R)))).val)

local notation "η" => Spec.algebraMap R Ω
local notation "xη" => markedProperFiberPoint c mark (Spec.algebraMap R Ω)
local notation "yη" => Subtype.val (RelativeGroupLaw.one (RelativeGroupLaw.baseChange η G)
  (𝟙 (Spec (CommRingCat.of Ω))))
local notation "qη" => properFamilyFiberMap c j (Subtype.val aj) (Subtype.property aj) η

include haj in
/-- The actual proper curve specialization kernel maps, under the actual
generic Abel–Jacobi morphism, to zero under the original Jacobian Tate reduction. -/
theorem valuationTateSpecialization_markedAbelJacobi_of_curve_specialization_eq_one
    (hA : AbelianSchemePropertyBundle R j) (p : ℕ) [Fact p.Prime] (hp : IsUnit (p : Ω))
    {L : Type u} [Field L] [IsSepClosed L]
    (s : Spec (.of L) ⟶ Spec (.of R)) (ι : IsLocalRing.ResidueField R →+* L)
    (hs : s = Spec.map (CommRingCat.ofHom ι) ≫ Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))
    (path : fiber (xη ≫ pullback.fst c η) ≅
      fiber (markedProperFiberPoint c mark s ≫ pullback.fst c s))
    (γ : π₁ᵉᵗ(xη))
    (hγ : properCompleteGeometricSpecializationHom R c s ι hs η xη
      (markedProperFiberPoint c mark s) path γ = 1) :
    valuationTateSpecialization V G hc p (genericPrimePowerMonodromy G hc p hp
      (pointedFundamentalGroupHom qη xη yη
        (markedProperFiberPoint_abelJacobi_eq_unit c mark η G aj haj) γ)) = 0 := by
  let xs := markedProperFiberPoint c mark s
  let qs := properFamilyFiberMap c j aj.val aj.property s
  let ys := xs ≫ qs
  have hg : (xη ≫ qη) ≫ pullback.fst j η = (xη ≫ pullback.fst c η) ≫ aj.val :=
    (Category.assoc _ _ _).trans
      ((congrArg (xη ≫ ·) (properFamilyFiberMap_fst c j aj.val aj.property η)).trans
        (Category.assoc _ _ _).symm)
  have hs' : ys ≫ pullback.fst j s = (xs ≫ pullback.fst c s) ≫ aj.val :=
    (Category.assoc _ _ _).trans
      ((congrArg (xs ≫ ·) (properFamilyFiberMap_fst c j aj.val aj.property s)).trans
        (Category.assoc _ _ _).symm)
  let pa := (pullbackFiberIso aj.val (xη ≫ pullback.fst c η)).symm ≪≫
    Functor.isoWhiskerLeft (FiniteEtale.pullback aj.val) path ≪≫
    pullbackFiberIso aj.val (xs ≫ pullback.fst c s)
  let pJ : fiber ((xη ≫ qη) ≫ pullback.fst j η) ≅ fiber (ys ≫ pullback.fst j s) :=
    eqToIso (congrArg fiber hg) ≪≫ pa ≪≫ (eqToIso (congrArg fiber hs')).symm
  let b := fundamentalGroupHom qη xη γ
  have hnat : fundamentalGroupHom qs xs
      (properCompleteGeometricSpecializationHom R c s ι hs η xη xs path γ) =
      properCompleteGeometricSpecializationHom R j s ι hs η (xη ≫ qη) ys pJ b :=
    properCompleteGeometricSpecializationHom_naturality_of_fiberSquares
      R R c j aj.val s ι hs s ι hs η η qη qs
      (properFamilyFiberMap_fst c j aj.val aj.property η)
      (properFamilyFiberMap_fst c j aj.val aj.property s) xη xs path γ
  have hJ : properCompleteGeometricSpecializationHom R j s ι hs η (xη ≫ qη) ys pJ b = 1 :=
    hnat.symm.trans ((congrArg (fundamentalGroupHom qs xs) hγ).trans (map_one _))
  have hTransport {z : Spec (.of Ω) ⟶ pullback j η} (h : z = yη)
      (tz : fiber (z ≫ pullback.fst j η) ≅ fiber (ys ≫ pullback.fst j s))
      (b' : π₁ᵉᵗ(z))
      (hb' : properCompleteGeometricSpecializationHom R j s ι hs η z ys tz b' = 1) :
      valuationTateSpecialization V G hc p (genericPrimePowerMonodromy G hc p hp (h ▸ b')) = 0 := by
    subst z
    exact valuationTateSpecialization_genericPrimePowerMonodromy_kernel G hc V p hA hp
      s ι hs ys tz b' hb'
  rw [pointedFundamentalGroupHom_apply]
  exact hTransport (markedProperFiberPoint_abelJacobi_eq_unit c mark η G aj haj) pJ b hJ

end ProperSpecialization

end AnabelianGeometry.GeometricFundamentalGroup

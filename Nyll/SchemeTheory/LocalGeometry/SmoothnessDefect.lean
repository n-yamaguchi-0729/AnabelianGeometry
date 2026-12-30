/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Tactic.Set
public import Nyll.SchemeTheory.Modules.Sections.SectionsAlgebra
public import Nyll.SchemeTheory.RingTheory.Smooth.Charts

/-!
# Smoothness defect along a discrete valuation ring point

The length of torsion in pulled-back differentials measures the smoothness defect. If the
image of the generic point is smooth, this length vanishes exactly when the closed point
is smooth. Stalk and section maps connect the invariant to affine cotangent ranks.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry TensorProduct

universe u

namespace NeronModelInfra

variable {R : Type u} [CommRing R] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))

/-- The map from the base ring to the stalk at a point. -/
def stalkAlgebraMap (x : X) : R →+* X.presheaf.stalk x :=
  ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop ≫ X.presheaf.germ ⊤ x trivial).hom

theorem stalkAlgebraMap_apply (x : X) (r : R) :
    stalkAlgebraMap f x r = (X.presheaf.germ ⊤ x trivial).hom
      (f.appTop.hom ((Scheme.ΓSpecIso (.of R)).inv.hom r)) := rfl

/-- The stalk as an algebra over the base. -/
abbrev stalkAlgebra (x : X) : Algebra R (X.presheaf.stalk x) :=
  (stalkAlgebraMap f x).toAlgebra

section

variable {Y : Scheme.{u}} (f : Y ⟶ Spec (CommRingCat.of R)) (y : Y)

theorem ofHom_stalkAlgebraMap_eq :
    CommRingCat.ofHom (stalkAlgebraMap f y) =
      ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫
        (Spec (CommRingCat.of R)).presheaf.germ ⊤ (f.base y) trivial) ≫ f.stalkMap y := by
  erw [Category.assoc, Scheme.Hom.germ_stalkMap]
  rfl

theorem fromSpecStalk_comp_eq_specMap_algebraMap_stalkAlgebra :
    let : Algebra R (Y.presheaf.stalk y) := stalkAlgebra f y
    Y.fromSpecStalk y ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R (Y.presheaf.stalk y))) := by
  intro base
  rw [← Scheme.SpecMap_stalkMap_fromSpecStalk, Spec.fromSpecStalk_eq, ← Spec.map_comp]
  exact congrArg Spec.map (ofHom_stalkAlgebraMap_eq f y).symm

end

/-- Length measured after extending the cotangent module along the specified point. -/
def differentialTorsionLength (A B C : Type u) [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra B C] : ℕ∞ :=
  Module.length C (Submodule.torsion C (C ⊗[B] Ω[B⁄A]))

theorem differentialTorsionLength_zero (A B C : Type u) [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra B C] [Algebra.FormallySmooth A B] :
    differentialTorsionLength A B C = 0 := by
  have flat : Module.Flat C (C ⊗[B] Ω[B⁄A]) := inferInstance
  have free : Module.IsTorsionFree C (C ⊗[B] Ω[B⁄A]) := inferInstance
  unfold differentialTorsionLength
  have eq : Submodule.torsion C (C ⊗[B] Ω[B⁄A]) = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff x).mp hx
    exact (isRegular_iff_mem_nonZeroDivisors.mpr a.property).smul_eq_zero_iff_right.mp ha
  rw [eq]
  exact Module.length_eq_zero

variable {R' : Type u} [CommRing R'] [IsLocalRing R'] (a : Spec (.of R') ⟶ X)

/-- The local test algebra over the stalk of its closed point. -/
abbrev pointAlgebra : Algebra (X.presheaf.stalk (a (IsLocalRing.closedPoint R'))) R' :=
  (Scheme.stalkClosedPointTo a).hom.toAlgebra

/-- Length of the torsion in differentials along the test point. -/
def smoothnessDefect : ℕ∞ :=
  let x := a (IsLocalRing.closedPoint R')
  let : Algebra R (X.presheaf.stalk x) := stalkAlgebra f x
  let : Algebra (X.presheaf.stalk x) R' := pointAlgebra a
  differentialTorsionLength R (X.presheaf.stalk x) R'

theorem smoothnessDefect_def :
    smoothnessDefect f a =
      (let : Algebra R (X.presheaf.stalk (a (IsLocalRing.closedPoint R'))) :=
        stalkAlgebra f (a (IsLocalRing.closedPoint R'))
      let : Algebra (X.presheaf.stalk (a (IsLocalRing.closedPoint R'))) R' := pointAlgebra a
      Module.length R'
        (Submodule.torsion R'
          (R' ⊗[X.presheaf.stalk (a (IsLocalRing.closedPoint R'))]
            Ω[X.presheaf.stalk (a (IsLocalRing.closedPoint R'))⁄R]))) :=
  rfl

variable (R) in
theorem stalkAlgebraMap_id (p : PrimeSpectrum R) :
    stalkAlgebraMap (𝟙 (Spec (.of R))) p = (StructureSheaf.toStalk R p).hom := by
  unfold stalkAlgebraMap
  rw [Scheme.Hom.id_appTop, Category.id_comp, Scheme.ΓSpecIso_inv]
  rfl

variable (R) in
theorem smoothnessDefect_id (a : Spec (.of R') ⟶ Spec (.of R)) :
    smoothnessDefect (𝟙 (Spec (.of R))) a = 0 := by
  let p := a (IsLocalRing.closedPoint R')
  let base : Algebra R ((Spec (.of R)).presheaf.stalk p) := stalkAlgebra (𝟙 (Spec (.of R))) p
  let : Algebra ((Spec (.of R)).presheaf.stalk p) R' := pointAlgebra a
  have : p.asIdeal.IsPrime := p.isPrime
  have loc : IsLocalization.AtPrime ((Spec (.of R)).presheaf.stalk p) p.asIdeal := by
    unfold base stalkAlgebra
    erw [stalkAlgebraMap_id R p]
    exact StructureSheaf.IsLocalization.to_stalk R p
  have : Algebra.FormallySmooth R ((Spec (.of R)).presheaf.stalk p) :=
    Algebra.FormallySmooth.of_isLocalization p.asIdeal.primeCompl
  exact differentialTorsionLength_zero R ((Spec (.of R)).presheaf.stalk p) R'

end NeronModelInfra

end

namespace SchemeTheory.LocalGeometry.SmoothnessDefect

open CategoryTheory AlgebraicGeometry TensorProduct NeronModelInfra

universe u

section

variable {R : Type u} [CommRing R] {X : Scheme.{u}} (f : X ⟶ Spec (.of R))

theorem stalkMap_toStalk (x : X) (r : R) :
    (f.stalkMap x).hom ((StructureSheaf.toStalk R (f x)).hom r) = stalkAlgebraMap f x r :=
  congrArg (fun g : CommRingCat.of R ⟶ X.presheaf.stalk x => g.hom r)
    (ofHom_stalkAlgebraMap_eq f x).symm

theorem mem_smoothLocus_iff [LocallyOfFinitePresentation f] (x : X) :
    x ∈ f.smoothLocus ↔
      @Algebra.FormallySmooth R (X.presheaf.stalk x) _ _ (stalkAlgebra f x) := by
  let B := (Spec (.of R)).presheaf.stalk (f x)
  let : Algebra R B := StructureSheaf.stalkAlgebra R (f x)
  let : Algebra R (X.presheaf.stalk x) := stalkAlgebra f x
  let : Algebra B (X.presheaf.stalk x) := (f.stalkMap x).hom.toAlgebra
  have : (f x).asIdeal.IsPrime := (f x).isPrime
  have : IsLocalization (f x).asIdeal.primeCompl B := StructureSheaf.IsLocalization.to_stalk R (f x)
  have : Algebra.FormallyEtale R B :=
    Algebra.FormallyEtale.of_isLocalization (M := (f x).asIdeal.primeCompl)
  have : IsScalarTower R B (X.presheaf.stalk x) :=
    IsScalarTower.of_algebraMap_eq (fun r => (stalkMap_toStalk f x r).symm)
  exact (Algebra.FormallySmooth.iff_restrictScalars (R := R) (A := B)
    (B := X.presheaf.stalk x)).symm

theorem sectionsAlgebra_isScalarTower (V : X.Opens) (x : X) (hxV : x ∈ V) :
    let : Algebra R Γ(X, V) := f.sectionsAlgebra V
    let : Algebra R (X.presheaf.stalk x) := stalkAlgebra f x
    let : Algebra Γ(X, V) (X.presheaf.stalk x) :=
      X.presheaf.algebra_section_stalk (⟨x, hxV⟩ : V)
    IsScalarTower R Γ(X, V) (X.presheaf.stalk x) := by
  intro av ax vx
  have compatible : f.sectionsRingMap V ≫ X.presheaf.germ V x hxV =
      CommRingCat.ofHom (stalkAlgebraMap f x) := by
    unfold Scheme.Hom.sectionsRingMap Scheme.Hom.appLE
    rw [Category.assoc, Category.assoc, X.presheaf.germ_res]
    rfl
  exact IsScalarTower.of_algebraMap_eq fun r =>
    congrArg (fun g : CommRingCat.of R ⟶ X.presheaf.stalk x => g.hom r) compatible.symm

theorem finiteType_sectionsAlgebra [LocallyOfFiniteType f] (V : X.Opens) (hV : IsAffineOpen V) :
    let : Algebra R Γ(X, V) := f.sectionsAlgebra V
    Algebra.FiniteType R Γ(X, V) :=
  (f.finiteType_appLE (isAffineOpen_top _) hV le_top).comp
    (RingHom.FiniteType.of_surjective (Scheme.ΓSpecIso (.of R)).inv.hom
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of R)).inv).surjective)

private theorem chart_smooth [LocallyOfFinitePresentation f]
    {V : X.Opens} (hV : IsAffineOpen V) (x : V) :
    let : Algebra R Γ(X, V) := f.sectionsAlgebra V
    x.val ∈ f.smoothLocus ↔ Algebra.IsSmoothAt R (hV.primeIdealOf x).asIdeal := by
  intro base
  let : Algebra R (X.presheaf.stalk x.val) := stalkAlgebra f x.val
  let : Algebra Γ(X, V) (X.presheaf.stalk x.val) := X.presheaf.algebra_section_stalk x
  have : IsScalarTower R Γ(X, V) (X.presheaf.stalk x.val) :=
    sectionsAlgebra_isScalarTower f V x.val x.property
  let P := (hV.primeIdealOf x).asIdeal
  have : IsLocalization.AtPrime (X.presheaf.stalk x.val) P := hV.isLocalization_stalk x
  let e := (IsLocalization.algEquiv P.primeCompl (X.presheaf.stalk x.val)
    (Localization.AtPrime P)).restrictScalars R
  rw [mem_smoothLocus_iff]
  change Algebra.FormallySmooth R (X.presheaf.stalk x.val) ↔
    Algebra.FormallySmooth R (Localization.AtPrime P)
  exact ⟨fun h => Algebra.FormallySmooth.of_equiv e,
    fun h => Algebra.FormallySmooth.of_equiv e.symm⟩

end

attribute [local instance 2000] Algebra.toSMul Algebra.toModule in
/-- The rank of a module made free by a test algebra is constant along the image
of that algebra on spectra. -/
private theorem rank_along {A D : Type u} [CommRing A] [CommRing D] [Nontrivial D]
    [Algebra A D] (M : Type u) [AddCommGroup M] [Module A M] [Module.Free D (D ⊗[A] M)]
    (P : Ideal D) [P.IsPrime] (I : Ideal A) [I.IsPrime] (h : I = P.comap (algebraMap A D)) :
    Module.finrank I.ResidueField (I.ResidueField ⊗[A] M) = Module.finrank D (D ⊗[A] M) := by
  let K := P.ResidueField
  let : Algebra A K := ((algebraMap D K).comp (algebraMap A D)).toAlgebra
  let : Algebra I.ResidueField K := (Ideal.ResidueField.map I P (algebraMap A D) h).toAlgebra
  have towerI : IsScalarTower A I.ResidueField K := IsScalarTower.of_algebraMap_eq
    fun r => (Ideal.ResidueField.map_algebraMap I P (algebraMap A D) h r).symm
  have towerD : IsScalarTower A D K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower A K K := IsScalarTower.right
  let viaResidue := AlgebraTensorModule.cancelBaseChange A I.ResidueField K K M
  let viaTest := AlgebraTensorModule.cancelBaseChange A D K K M
  have same := (viaResidue ≪≫ₗ viaTest.symm).finrank_eq
  simpa only [Module.finrank_baseChange] using same

theorem _root_.NeronModelInfra.smoothnessDefect_eq_zero_iff_apply_closedPoint_mem_smoothLocus
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [LocallyOfFiniteType f]
    {R' : Type u} [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R']
    (a : Spec (CommRingCat.of R') ⟶ X)
    (hgen : a (⊥ : PrimeSpectrum R') ∈ f.smoothLocus) :
    smoothnessDefect f a = 0 ↔ a (IsLocalRing.closedPoint R') ∈ f.smoothLocus := by
  let x := a (IsLocalRing.closedPoint R')
  let B := X.presheaf.stalk x
  let : Algebra R B := stalkAlgebra f x
  let : Algebra B R' := pointAlgebra a
  constructor
  · intro vanishes
    obtain ⟨V, affine, mem, -⟩ := exists_isAffineOpen_mem_and_subset
      (X := X) (x := x) (U := ⊤) trivial
    let A := Γ(X, V)
    let : Algebra R A := f.sectionsAlgebra V
    let : Algebra A B := X.presheaf.algebra_section_stalk (⟨x, mem⟩ : V)
    let : Algebra A R' := ((algebraMap B R').comp (algebraMap A B)).toAlgebra
    have : IsScalarTower A B R' := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have : IsScalarTower R A B := sectionsAlgebra_isScalarTower f V x mem
    have : Algebra.FiniteType R A := finiteType_sectionsAlgebra f V affine
    have factor : Spec.map (CommRingCat.ofHom (algebraMap A R')) ≫ affine.fromSpec = a := by
      change Spec.map (X.presheaf.germ V x mem ≫ Scheme.stalkClosedPointTo a) ≫ affine.fromSpec = a
      rw [Spec.map_comp, Category.assoc]
      change Spec.map (Scheme.stalkClosedPointTo a) ≫ affine.fromSpecStalk mem = a
      rw [IsAffineOpen.fromSpecStalk_eq_fromSpecStalk, Scheme.Spec_stalkClosedPointTo_fromSpecStalk]
    let image := PrimeSpectrum.comap (algebraMap A R')
    have centre (z : PrimeSpectrum R') (hz : a z ∈ V) :
        affine.primeIdealOf ⟨a z, hz⟩ = image z := by
      apply affine.fromSpec.isOpenEmbedding.injective
      rw [IsAffineOpen.fromSpec_primeIdealOf]
      exact congrArg (fun g : Spec (.of R') ⟶ X => g z) factor.symm
    have special := centre (IsLocalRing.closedPoint R') mem
    have loc : IsLocalization.AtPrime B (image (IsLocalRing.closedPoint R')).asIdeal := by
      rw [← special]
      exact affine.isLocalization_stalk ⟨x, mem⟩
    have : Algebra.FormallyEtale A B := Algebra.FormallyEtale.of_isLocalization
      (M := (image (IsLocalRing.closedPoint R')).asIdeal.primeCompl)
    let e : B ⊗[A] Ω[A⁄R] ≃ₗ[B] Ω[B⁄R] :=
      KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R A B
    have : Module.Finite B Ω[B⁄R] := Module.Finite.equiv e
    have : Module.IsTorsionFree R' (R' ⊗[B] Ω[B⁄R]) := by
      rw [Submodule.isTorsionFree_iff_torsion_eq_bot, ← Submodule.subsingleton_iff_eq_bot]
      exact Module.length_eq_zero_iff.mp
        (show Module.length R' (Submodule.torsion R' (R' ⊗[B] Ω[B⁄R])) = 0 from vanishes)
    have : Module.Free R' (R' ⊗[B] Ω[B⁄R]) := Module.free_of_finite_type_torsion_free'
    have : Module.Free R' (R' ⊗[A] Ω[A⁄R]) := Module.Free.of_equiv
      ((e.symm.baseChange B R' _ _) ≪≫ₗ AlgebraTensorModule.cancelBaseChange A B R' R' Ω[A⁄R])
    have genMem : a (⊥ : PrimeSpectrum R') ∈ V :=
      (((PrimeSpectrum.le_iff_specializes ⊥ (IsLocalRing.closedPoint R')).mp bot_le).map
        a.continuous).mem_open V.isOpen mem
    have generic : Algebra.IsSmoothAt R (image ⊥).asIdeal := by
      rw [← centre ⊥ genMem]
      exact (chart_smooth f affine ⟨_, genMem⟩).mp hgen
    apply (chart_smooth f affine ⟨x, mem⟩).mpr
    change Algebra.IsSmoothAt R (affine.primeIdealOf ⟨a (IsLocalRing.closedPoint R'), mem⟩).asIdeal
    rw [special]
    have rank (z : PrimeSpectrum R') :=
      rank_along Ω[A⁄R] z.asIdeal (image z).asIdeal rfl
    exact Algebra.isSmoothAt_of_le_of_finrank_tensorProduct_kaehlerDifferential_eq
      _ (image ⊥).asIdeal (Ideal.comap_mono bot_le)
      ((rank (IsLocalRing.closedPoint R')).trans (rank ⊥).symm)
  · intro smooth
    have : Algebra.FormallySmooth R B := (mem_smoothLocus_iff f x).mp smooth
    exact differentialTorsionLength_zero R B R'

end SchemeTheory.LocalGeometry.SmoothnessDefect

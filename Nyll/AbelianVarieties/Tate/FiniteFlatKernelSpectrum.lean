/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Group.Affine
public import Nyll.AbelianVarieties.Tate.FiniteFlatKernelCoordinates
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.KernelPair

/-! # Affine Hopf coordinates of the actual multiplication kernel -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra GoodReductionJacobian
open scoped CategoryTheory.MonObj

universe u

namespace GoodReductionJacobian.RelativeGroupLaw

section AffineTestPoints

variable {R : Type u} [CommRing R] {A C : Scheme.{u}}
  {f : A ⟶ Spec (.of R)} {g : C ⟶ Spec (.of R)}

/-- The universal pair for an affine group is itself affine. Multiplicativity
on algebra-valued points therefore gives multiplicativity on all schemes. -/
private theorem isHom_of_specPoints [IsAffineHom f]
    (L : RelativeGroupLaw R f) (M : RelativeGroupLaw R g) (q : SchemeHomOver f g)
    (hq : ∀ (T : Type u) [CommRing T] [Algebra R T]
      (x y : SchemeHomOver (Spec.algebraMap R T) f),
      NeronModelInfra.schemeHomOverComp (L.mul (Spec.algebraMap R T) x y) q =
        M.mul (Spec.algebraMap R T) (NeronModelInfra.schemeHomOverComp x q)
          (NeronModelInfra.schemeHomOverComp y q)) : L.IsHom M q := by
  intro T t x y
  let X := pullback f f
  let p₁ : X ⟶ A := pullback.fst f f
  let p₂ : X ⟶ A := pullback.snd f f
  let s := p₁ ≫ f
  have : IsAffineHom p₁ :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsAffineHom)
      (IsPullback.of_hasPullback f f).flip (inferInstance : IsAffineHom f)
  have : IsAffineHom s := show IsAffineHom (p₁ ≫ f) from inferInstance
  let : IsAffine X := isAffine_of_isAffineHom s
  let U := Γ(X, ⊤)
  let j := X.isoSpec.inv
  obtain ⟨ψ, hψ⟩ := Spec.map_surjective (j ≫ s)
  let : Algebra R U := ψ.hom.toAlgebra
  let a := Spec.algebraMap R U
  have ha : j ≫ s = a := by
    change j ≫ s = Spec.map (CommRingCat.ofHom (algebraMap R U))
    rw [RingHom.algebraMap_toAlgebra, CommRingCat.ofHom_hom]
    exact hψ.symm
  let x₀ : SchemeHomOver a f := ⟨j ≫ p₁, (Category.assoc j p₁ f).trans ha⟩
  let y₀ : SchemeHomOver a f := ⟨j ≫ p₂, (Category.assoc j p₂ f).trans
    ((congrArg (j ≫ ·) (pullback.condition (f := f) (g := f)).symm).trans ha)⟩
  let p : T ⟶ X := pullback.lift x.val y.val (x.property.trans y.property.symm)
  let δ := p ≫ X.isoSpec.hom
  have hδj : δ ≫ j = p := by
    change (p ≫ X.isoSpec.hom) ≫ X.isoSpec.inv = p
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hp₁ : p ≫ p₁ = x.val := pullback.lift_fst _ _ _
  have hp₂ : p ≫ p₂ = y.val := pullback.lift_snd _ _ _
  have hδ : δ ≫ a = t := by
    calc
      δ ≫ a = δ ≫ (j ≫ s) := congrArg (δ ≫ ·) ha.symm
      _ = (δ ≫ j) ≫ s := (Category.assoc δ j s).symm
      _ = p ≫ (p₁ ≫ f) := congrArg (· ≫ s) hδj
      _ = (p ≫ p₁) ≫ f := (Category.assoc p p₁ f).symm
      _ = x.val ≫ f := congrArg (· ≫ f) hp₁
      _ = t := x.property
  let d : SchemeHomOver t a := ⟨δ, hδ⟩
  have hx : NeronModelInfra.schemeHomOverComp d x₀ = x := Subtype.ext
    ((Category.assoc δ j p₁).symm.trans ((congrArg (· ≫ p₁) hδj).trans hp₁))
  have hy : NeronModelInfra.schemeHomOverComp d y₀ = y := Subtype.ext
    ((Category.assoc δ j p₂).symm.trans ((congrArg (· ≫ p₂) hδj).trans hp₂))
  let x₁ := NeronModelInfra.schemeHomOverComp x₀ q
  let y₁ := NeronModelInfra.schemeHomOverComp y₀ q
  have hL : NeronModelInfra.schemeHomOverComp d (L.mul a x₀ y₀) = L.mul t x y :=
    (L.mul_natural a t δ hδ x₀ y₀).trans (congrArg₂ (L.mul t) hx hy)
  have hMx : NeronModelInfra.schemeHomOverComp d x₁ = NeronModelInfra.schemeHomOverComp x q :=
    (NeronModelInfra.schemeHomOverComp_assoc d x₀ q).symm.trans
      (congrArg (fun z => NeronModelInfra.schemeHomOverComp z q) hx)
  have hMy : NeronModelInfra.schemeHomOverComp d y₁ = NeronModelInfra.schemeHomOverComp y q :=
    (NeronModelInfra.schemeHomOverComp_assoc d y₀ q).symm.trans
      (congrArg (fun z => NeronModelInfra.schemeHomOverComp z q) hy)
  calc
    NeronModelInfra.schemeHomOverComp (L.mul t x y) q =
        NeronModelInfra.schemeHomOverComp
          (NeronModelInfra.schemeHomOverComp d (L.mul a x₀ y₀)) q :=
      congrArg (fun z => NeronModelInfra.schemeHomOverComp z q) hL.symm
    _ = NeronModelInfra.schemeHomOverComp d
          (NeronModelInfra.schemeHomOverComp (L.mul a x₀ y₀) q) :=
      NeronModelInfra.schemeHomOverComp_assoc d _ q
    _ = NeronModelInfra.schemeHomOverComp d (M.mul a x₁ y₁) :=
      congrArg (NeronModelInfra.schemeHomOverComp d) (hq U x₀ y₀)
    _ = _ := (M.mul_natural a t δ hδ x₁ y₁).trans (congrArg₂ (M.mul t) hMx hMy)

end AffineTestPoints

section CoordinateIso

variable {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
  {A : Scheme.{u}} [IsAffine A] [Algebra R Γ(A, ⊤)]
  (α : B ≃ₐ[R] Γ(A, ⊤))

/-- The spectrum comparison from the original affine Hopf coordinates. -/
def affineHopfCoordinateIso : A ≅ Spec (.of B) :=
  A.isoSpec ≪≫ Scheme.Spec.mapIso α.toRingEquiv.toCommRingCatIso.op

theorem affineHopfCoordinateIso_over
    (f : A ⟶ Spec (.of R)) (hf : A.isoSpec.hom ≫ Spec.algebraMap R Γ(A, ⊤) = f) :
    (affineHopfCoordinateIso α).hom ≫ Spec.algebraMap R B = f := by
  have hα : CommRingCat.ofHom (algebraMap R B) ≫
      CommRingCat.ofHom α.toRingEquiv.toRingHom =
      CommRingCat.ofHom (algebraMap R Γ(A, ⊤)) :=
    CommRingCat.hom_ext α.toAlgHom.comp_algebraMap
  have h : Spec.map (CommRingCat.ofHom α.toRingEquiv.toRingHom) ≫ Spec.algebraMap R B =
      Spec.algebraMap R Γ(A, ⊤) :=
    (Spec.map_comp _ _).symm.trans (congrArg Spec.map hα)
  change (A.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom α.toRingEquiv.toRingHom)) ≫
    Spec.algebraMap R B = f
  exact ((Category.assoc _ _ _).trans (congrArg (A.isoSpec.hom ≫ ·) h)).trans hf

/-- Rewriting a point using the canonical affine Hopf presentation keeps
its literal coordinate homomorphism. -/
theorem affineHopfCoordinateIso_point
    {T : Type u} [CommRing T] [Algebra R T] (φ : B →ₐ[R] T)
    (z : Spec (.of T) ⟶ A)
    (hz : z = Spec.map (CommRingCat.ofHom (φ.comp α.symm.toAlgHom).toRingHom) ≫ A.isoSpec.inv) :
    z ≫ (affineHopfCoordinateIso α).hom = Spec.map (CommRingCat.ofHom φ.toRingHom) := by
  let β := CommRingCat.ofHom (φ.comp α.symm.toAlgHom).toRingHom
  let coordMap := CommRingCat.ofHom α.toRingEquiv.toRingHom
  have hcoord : coordMap ≫ β = CommRingCat.ofHom φ.toRingHom := by
    apply CommRingCat.hom_ext
    ext b
    change φ (α.symm (α b)) = φ b
    exact congrArg φ (α.symm_apply_apply b)
  calc
    z ≫ (affineHopfCoordinateIso α).hom = (Spec.map β ≫ A.isoSpec.inv) ≫
        (A.isoSpec.hom ≫ Spec.map coordMap) :=
      congrArg (· ≫ (affineHopfCoordinateIso α).hom) hz
    _ = Spec.map β ≫ Spec.map coordMap := by rw [Category.assoc, Iso.inv_hom_id_assoc]
    _ = Spec.map (coordMap ≫ β) := (Spec.map_comp coordMap β).symm
    _ = _ := congrArg Spec.map hcoord

end CoordinateIso

section HopfPoints

variable {R B F : Type u} [CommRing R] [CommRing B] [CommRing F]
  [HopfAlgebra R B] [HopfAlgebra R F]

/-- The relative group law on an actual Hopf spectrum. -/
def specHopfRelativeGroupLaw : RelativeGroupLaw R (Spec.algebraMap R F) := by
  let : GrpObj (Over.mk (Spec.algebraMap R F)) :=
    inferInstanceAs (GrpObj ((Spec (.of F)).asOver (Spec (.of R))))
  exact relativeGroupLawOfGrpObj R (Spec.algebraMap R F)

private def specHopfPoint {T : Type u} [CommRing T] [Algebra R T]
    (φ : WithConv (F →ₐ[R] T)) :
    SchemeHomOver (Spec.algebraMap R T) (Spec.algebraMap R F) :=
  overHomToSchemeHomOver ((Spec.mapMulEquiv (R := R) (S := F) (T := T)) φ)

private theorem specHopfPoint_mul {T : Type u} [CommRing T] [Algebra R T]
    (φ ψ : WithConv (F →ₐ[R] T)) :
    specHopfPoint (φ * ψ) = (specHopfRelativeGroupLaw (R := R) (F := F)).mul
      (Spec.algebraMap R T) (specHopfPoint φ) (specHopfPoint ψ) := by
  let : GrpObj (Over.mk (Spec.algebraMap R F)) :=
    inferInstanceAs (GrpObj ((Spec (.of F)).asOver (Spec (.of R))))
  let E := Spec.mapMulEquiv (R := R) (S := F) (T := T)
  have hφ : schemeHomOverToOverHom (specHopfPoint φ) = E φ :=
    schemeHomOverToOverHom_overHomToSchemeHomOver (E φ)
  have hψ : schemeHomOverToOverHom (specHopfPoint ψ) = E ψ :=
    schemeHomOverToOverHom_overHomToSchemeHomOver (E ψ)
  change overHomToSchemeHomOver (E (φ * ψ)) = overHomToSchemeHomOver
    (schemeHomOverToOverHom (specHopfPoint φ) * schemeHomOverToOverHom (specHopfPoint ψ))
  exact (congrArg overHomToSchemeHomOver (map_mul E φ ψ)).trans
    (congrArg₂ (fun a b => overHomToSchemeHomOver (a * b)) hφ.symm hψ.symm)

variable {A : Scheme.{u}} {f : A ⟶ Spec (.of R)}

/-- A lifted Hopf map gives a homomorphism on the original affine relative
group, with the actual map on spectra retained. The hypotheses on `points`
are the affine Hopf-coordinate comparison. -/
theorem hopfCoordinateSpecMap_isHom [IsAffineHom f]
    (L : RelativeGroupLaw R f) (E : A ≅ Spec (.of B)) (χ : F →ₐc[R] B)
    (q : SchemeHomOver f (Spec.algebraMap R F))
    (hq : q.val = E.hom ≫ Spec.map (CommRingCat.ofHom (χ : F →ₐ[R] B).toRingHom))
    (points : ∀ (T : Type u) [CommRing T] [Algebra R T],
      WithConv (B →ₐ[R] T) ≃ SchemeHomOver (Spec.algebraMap R T) f)
    (hpoint : ∀ (T : Type u) [CommRing T] [Algebra R T] (φ : WithConv (B →ₐ[R] T)),
      (points T φ).val ≫ E.hom = Spec.map (CommRingCat.ofHom φ.ofConv.toRingHom))
    (hmul : ∀ (T : Type u) [CommRing T] [Algebra R T] (φ ψ : WithConv (B →ₐ[R] T)),
      points T (φ * ψ) = L.mul (Spec.algebraMap R T) (points T φ) (points T ψ)) :
    L.IsHom (specHopfRelativeGroupLaw (R := R) (F := F)) q := by
  apply isHom_of_specPoints L (specHopfRelativeGroupLaw (R := R) (F := F)) q
  intro T _ _ x y
  obtain ⟨φ, rfl⟩ := (points T).surjective x
  obtain ⟨ψ, rfl⟩ := (points T).surjective y
  let v (a : WithConv (B →ₐ[R] T)) : WithConv (F →ₐ[R] T) :=
    WithConv.toConv (a.ofConv.comp χ)
  have hv (a : WithConv (B →ₐ[R] T)) :
      NeronModelInfra.schemeHomOverComp (points T a) q = specHopfPoint (v a) := by
    apply Subtype.ext
    change (points T a).val ≫ q.val = Spec.map (CommRingCat.ofHom (a.ofConv.comp χ).toRingHom)
    let p := Spec.map (CommRingCat.ofHom (χ : F →ₐ[R] B).toRingHom)
    calc
      _ = (points T a).val ≫ (E.hom ≫ p) := congrArg ((points T a).val ≫ ·) hq
      _ = ((points T a).val ≫ E.hom) ≫ p := (Category.assoc _ _ _).symm
      _ = Spec.map (CommRingCat.ofHom a.ofConv.toRingHom) ≫ p := congrArg (· ≫ p) (hpoint T a)
      _ = _ := (Spec.map_comp _ _).symm
  have hprod : v (φ * ψ) = v φ * v ψ :=
    WithConv.ofConv_injective (AlgHom.convMul_comp_bialgHom_distrib φ ψ χ)
  let M := specHopfRelativeGroupLaw (R := R) (F := F)
  calc
    NeronModelInfra.schemeHomOverComp (L.mul (Spec.algebraMap R T) (points T φ) (points T ψ)) q =
        NeronModelInfra.schemeHomOverComp (points T (φ * ψ)) q :=
      congrArg (fun z => NeronModelInfra.schemeHomOverComp z q) (hmul T φ ψ).symm
    _ = specHopfPoint (v (φ * ψ)) := hv (φ * ψ)
    _ = specHopfPoint (v φ * v ψ) := congrArg specHopfPoint hprod
    _ = M.mul (Spec.algebraMap R T) (specHopfPoint (v φ)) (specHopfPoint (v ψ)) :=
      specHopfPoint_mul _ _
    _ = _ := congrArg₂ (M.mul (Spec.algebraMap R T)) (hv φ).symm (hv ψ).symm

end HopfPoints

section MultiplicationKernel

open AbelianVarieties.NOSProofs.AffineHopf.Coordinates

variable {R : Type u} [CommRing R] [IsNoetherianRing R] {J : Scheme.{u}}
  {f : J ⟶ Spec (.of R)} (G : RelativeGroupLaw R f) (hc : G.IsCommutative)

/-- Keep the affine Hopf spectrum, the actual isomorphism of the multiplication
kernel, and the same pointwise multiplicative and scalar-natural identifications. -/
theorem exists_finiteFlatHopf_originalMultiplicationKernel
    (hA : AbelianSchemePropertyBundle R f) (n : ℕ+) :
    ∃ (B : Type u) (_ : CommRing B) (_ : HopfAlgebra R B),
      Module.Finite R B ∧ Module.Flat R B ∧ Coalgebra.IsCocomm R B ∧
      ∃ (E : G.schemeKer n ≅ Spec (.of B))
        (points : ∀ (T : Type u) [CommRing T] [Algebra R T],
          WithConv (B →ₐ[R] T) ≃ SchemeHomOver (Spec.algebraMap R T) (G.schemeKerStr n)),
        E.hom ≫ Spec.algebraMap R B = G.schemeKerStr n ∧
        (∀ (T : Type u) [CommRing T] [Algebra R T] (φ : WithConv (B →ₐ[R] T)),
          (points T φ).val ≫ E.hom = Spec.map (CommRingCat.ofHom φ.ofConv.toRingHom)) ∧
        (∀ (T : Type u) [CommRing T] [Algebra R T] (φ ψ : WithConv (B →ₐ[R] T)),
          points T (φ * ψ) =
            (G.schemeKerLaw hc n).mul (Spec.algebraMap R T) (points T φ) (points T ψ)) ∧
        ∀ (T T' : Type u) [CommRing T] [Algebra R T] [CommRing T'] [Algebra R T']
          (σ : T →ₐ[R] T') (φ : WithConv (B →ₐ[R] T)),
          (points T' (WithConv.toConv (σ.comp φ.ofConv))).val =
            Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ (points T φ).val := by
  let q := G.schemeKerStr n
  let K := G.schemeKer n
  have hq := G.isFinite_and_flat_schemeKerStr_of_ne_zero hc hA n n.ne_zero
  have : IsFinite q := hq.1
  have : Flat q := hq.2
  let : IsAffine K := isAffine_of_isAffineHom q
  let : Algebra R Γ(K, ⊤) := ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ q.appTop).hom.toAlgebra
  let L := G.schemeKerLaw hc n
  have hL : L.IsCommutative := IsCommutative.schemeKerLaw G hc n
  obtain ⟨B, hB, hHopf, _, hFlat, hCocomm, α, pts, hpts, hmul, hnat⟩ :=
    exists_hopfAlgebra_algEquiv_globalSections_of_isAffineHom L hL.mul_comm
  let : CommRing B := hB
  let : HopfAlgebra R B := hHopf
  have hBFin : Module.Finite R B := by
    have hFinite := RingHom.finite_algebraMap.mpr
      (inferInstance : Module.Finite R (SchemeTheory.Affine.FiniteScheme.coordinateAlgebra q))
    rw [SchemeTheory.Affine.FiniteScheme.coordinateAlgebra_algebraMap] at hFinite
    let : Module.Finite R Γ(K, ⊤) := RingHom.finite_algebraMap.mp hFinite
    exact Module.Finite.of_surjective α.symm.toLinearMap α.symm.surjective
  let : IsAffine (Over.mk q).left := inferInstanceAs (IsAffine K)
  have hqSpec : K.isoSpec.hom ≫ Spec.algebraMap R Γ(K, ⊤) = q :=
    isoSpec_hom_comp_specMap_algebraMap (Over.mk q)
  exact ⟨B, hB, hHopf, hBFin, hFlat, hCocomm, affineHopfCoordinateIso α, pts,
    affineHopfCoordinateIso_over α q hqSpec,
    fun T _ _ φ => affineHopfCoordinateIso_point α φ.ofConv (pts T φ).val (hpts T φ), hmul, hnat⟩

end MultiplicationKernel

end GoodReductionJacobian.RelativeGroupLaw

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Category.CommHopfAlgCat
public import Mathlib.AlgebraicGeometry.Group.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.CategoryTheory.Iso
public import Mathlib.RingTheory.Bialgebra.Convolution
public import Nyll.AlgebraicCurves.Geometry.Picard.GroupLaw.RelativeGroupLawGrpObj
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver

public import Nyll.SchemeTheory.GroupSchemes.SplitTorusPoints

/-! # Recovering Hopf coordinates from the affine point functor -/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.CartesianMonoidalCategory
open NeronModelInfra Opposite
open scoped CategoryTheory.MonObj TensorProduct

namespace AbelianVarieties.NOSProofs.AffineHopf.Coordinates

variable {R : Type u} [CommRing R]

/-- The affine chart is a morphism over the given base. -/
theorem isoSpec_hom_comp_specMap_algebraMap (G : Over (Spec (.of R))) [IsAffine G.left] :
    let _ := ((Scheme.ΓSpecIso (.of R)).inv ≫ G.hom.appTop).hom.toAlgebra
    G.left.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R Γ(G.left, ⊤))) = G.hom := by
  intro scalars
  change G.left.isoSpec.hom ≫ Spec.map
    ((Scheme.ΓSpecIso (.of R)).inv ≫ G.hom.appTop) = G.hom
  rw [Spec.map_comp, ← Category.assoc, Scheme.isoSpec_hom_naturality,
    Category.assoc, ← Scheme.isoSpec_Spec_inv, Iso.hom_inv_id, Category.comp_id]

/-- Read both ring properties from the very same affine presentation. -/
theorem properties {X : Scheme.{u}} {g : X ⟶ Spec (.of R)} [Flat g] [LocallyOfFiniteType g]
    (B : Type u) [CommRing B] [Algebra R B] (e : X ≅ Spec (.of B))
    (over : e.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R B)) = g) :
    Algebra.FiniteType R B ∧ Module.Flat R B := by
  let f := CommRingCat.ofHom (algebraMap R B)
  have triangle : Spec.map f = e.inv ≫ g := e.eq_inv_comp.mpr over
  have finite : LocallyOfFiniteType (Spec.map f) := triangle.symm ▸
    (inferInstance : LocallyOfFiniteType (e.inv ≫ g))
  have flat : Flat (Spec.map f) := triangle.symm ▸ (inferInstance : Flat (e.inv ≫ g))
  exact ⟨RingHom.finiteType_algebraMap.mp
      ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp finite),
    RingHom.flat_algebraMap_iff.mp ((Flat.SpecMap_iff (f := f)).mp flat)⟩

/-- It suffices to test commutativity at the two universal points valued in
the tensor square. Their two products evaluate the coproduct and its flip. -/
theorem cocommutative (B : Type u) [CommRing B] [HopfAlgebra R B]
    (comm : ∀ x y : WithConv (B →ₐ[R] B ⊗[R] B), x * y = y * x) :
    Coalgebra.IsCocomm R B := by
  let i : B →ₐ[R] B ⊗[R] B := Algebra.TensorProduct.includeLeft
  let j : B →ₐ[R] B ⊗[R] B := Algebra.TensorProduct.includeRight
  let pair (p q : B →ₐ[R] B ⊗[R] B) :=
    Algebra.TensorProduct.lift p q (fun _ _ => Commute.all _ _)
  have straight : (pair i j).toLinearMap = LinearMap.id := by
    apply TensorProduct.ext'
    intro x y
    change pair i j (x ⊗ₜ[R] y) = _
    unfold pair
    rw [Algebra.TensorProduct.lift_tmul]
    change (x ⊗ₜ[R] (1 : B)) * ((1 : B) ⊗ₜ[R] y) = x ⊗ₜ[R] y
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  have crossed : (pair j i).toLinearMap = (TensorProduct.comm R B B).toLinearMap := by
    apply TensorProduct.ext'
    intro x y
    change pair j i (x ⊗ₜ[R] y) = _
    unfold pair
    rw [Algebra.TensorProduct.lift_tmul]
    change ((1 : B) ⊗ₜ[R] x) * (y ⊗ₜ[R] (1 : B)) = y ⊗ₜ[R] x
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  constructor
  apply LinearMap.ext
  intro x
  have equal := congrArg (fun a : WithConv (B →ₐ[R] B ⊗[R] B) => a.ofConv x)
    (comm (.toConv j) (.toConv i))
  rw [AlgHom.convMul_apply, AlgHom.convMul_apply] at equal
  exact (LinearMap.congr_fun crossed (Coalgebra.comul x)).symm.trans
    (equal.trans (LinearMap.congr_fun straight (Coalgebra.comul x)))

local instance : (algSpec (CommRingCat.of R)).Braided :=
  braidedAlgSpec (R := CommRingCat.of R)

/-- On affine tests the opposite-algebra equivalence sends convolution
to multiplication of arrows into the group object. -/
def convolution (Y : (CommAlgCat.{u} R)ᵒᵖ) [GrpObj Y] (T : Type u)
    [CommRing T] [Algebra R T] :
    WithConv (Y.unop →ₐ[R] T) ≃* (op (CommAlgCat.of R T) ⟶ Y) where
  toEquiv := (WithConv.equiv _).trans
    (GroupSchemes.oppositeAlgHomEquiv R (CommAlgCat.of R T) Y.unop).symm
  map_mul' x y := by
    apply Quiver.Hom.unop_inj
    apply CommAlgCat.hom_ext
    exact AlgHom.ext (fun z => AlgHom.convMul_apply x y z)

/-- Transport the group structure just once, to a chosen affine presentation.
The equality of arrows keeps track of the underlying map of spectra. -/
theorem represent (G : Over (Spec (.of R))) [GrpObj G] (B : CommAlgCat.{u} R)
    (e : G ≅ (algSpec (.of R)).obj (op B)) :
    ∃ (hopf : HopfAlgebra R B),
      hopf.toAlgebra = B.algebra ∧
      let := hopf.toBialgebra.toAlgebra
      ∃ points : ∀ (T : Type u) [CommRing T] [Algebra R T],
        WithConv (B →ₐ[R] T) ≃* ((algSpec (.of R)).obj (op (CommAlgCat.of R T)) ⟶ G),
        ∀ (T : Type u) [CommRing T] [Algebra R T] (x : WithConv (B →ₐ[R] T)),
          (points T x).left = Spec.map (CommRingCat.ofHom x.ofConv.toRingHom) ≫ e.inv.left := by
  let F := algSpec (.of R)
  let ff := algSpec.fullyFaithful (R := CommRingCat.of R)
  let target : GrpObj (F.obj (op B)) := GrpObj.ofIso e
  have monoidal : IsMonHom e.hom := isMonHom_ofIso e
  let source : GrpObj (op B) := ff.grpObj (op B)
  have preserves {X : (CommAlgCat.{u} R)ᵒᵖ} (a b : X ⟶ op B) :
      F.map (a * b) ≫ e.inv = (F.map a ≫ e.inv) * (F.map b ≫ e.inv) := by
    rw [← MonObj.mul_comp]
    congr 1
    simp only [Hom.mul_def, Functor.map_comp, Functor.FullyFaithful.monObj_mul,
      Functor.FullyFaithful.map_preimage]
    erw [Functor.OplaxMonoidal.lift_δ_assoc]
  let identify (T : Type u) [CommRing T] [Algebra R T] :
      (op (CommAlgCat.of R T) ⟶ op B) ≃* (F.obj (op (CommAlgCat.of R T)) ⟶ G) :=
    { toEquiv := ff.homEquiv.trans e.symm.homToEquiv
      map_mul' := preserves }
  let hopf := (fun (Y : (CommAlgCat.{u} R)ᵒᵖ) [GrpObj Y] =>
    (inferInstance : HopfAlgebra R Y.unop)) (op B)
  let := hopf.toBialgebra.toAlgebra
  exact ⟨hopf, rfl,
    fun T _ _ => (convolution (op B) T).trans (identify T),
    fun _ _ _ _ => rfl⟩

end AbelianVarieties.NOSProofs.AffineHopf.Coordinates

open AbelianVarieties.NOSProofs.AffineHopf.Coordinates

namespace GoodReductionJacobian.RelativeGroupLaw

theorem exists_hopfAlgebra_algEquiv_globalSections_of_isAffineHom
    {R : Type u} [CommRing R] {A : Scheme.{u}} {g : A ⟶ Spec (CommRingCat.of R)}
    (L : RelativeGroupLaw R g)
    (hcomm : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver t g),
      L.mul t x y = L.mul t y x)
    [IsAffineHom g] [Flat g] [LocallyOfFiniteType g] :
    let : Algebra R Γ(A, ⊤) := ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ g.appTop).hom.toAlgebra
    let : IsAffine A := isAffine_of_isAffineHom g
    ∃ (H : Type u) (_ : CommRing H) (_ : HopfAlgebra R H),
      Algebra.FiniteType R H ∧ Module.Flat R H ∧ Coalgebra.IsCocomm R H ∧
      ∃ (iso : H ≃ₐ[R] Γ(A, ⊤))
        (e : ∀ (T : Type u) [CommRing T] [Algebra R T],
          WithConv (H →ₐ[R] T) ≃ SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R T))) g),
        (∀ (T : Type u) [CommRing T] [Algebra R T] (φ : WithConv (H →ₐ[R] T)),
          (e T φ).val =
            Spec.map (CommRingCat.ofHom ((φ.ofConv.comp (iso.symm : Γ(A, ⊤) →ₐ[R] H)).toRingHom)) ≫
              A.isoSpec.inv) ∧
        (∀ (T : Type u) [CommRing T] [Algebra R T] (φ ψ : WithConv (H →ₐ[R] T)),
          e T (φ * ψ) = L.mul _ (e T φ) (e T ψ)) ∧
        (∀ (T T' : Type u) [CommRing T] [Algebra R T] [CommRing T'] [Algebra R T']
            (σ : T →ₐ[R] T') (φ : WithConv (H →ₐ[R] T)),
          (e T' (.toConv (σ.comp φ.ofConv))).val =
            Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ (e T φ).val) := by
  intro scalars affine
  let group : GrpObj (Over.mk g) := L.grpObjOverMk
  let B := CommAlgCat.of R Γ(A, ⊤)
  have affineOver : IsAffine (Over.mk g).left := affine
  have over := isoSpec_hom_comp_specMap_algebraMap (Over.mk g)
  let chart : Over.mk g ≅ (algSpec (.of R)).obj (op B) := Over.isoMk A.isoSpec over
  obtain ⟨finite, flat⟩ := properties (g := g) Γ(A, ⊤) A.isoSpec over
  obtain ⟨hopf, halg, points, formula⟩ := represent (Over.mk g) B chart
  let := hopf.toBialgebra
  let := hopf.toCoalgebra
  let := hopf.toAlgebra
  let test (T : Type u) [CommRing T] [Algebra R T] :=
    (points T).toEquiv.trans (triangleEquiv
      (Spec.map (CommRingCat.ofHom (algebraMap R T))) g).symm
  have prod (T : Type u) [CommRing T] [Algebra R T] (x y : WithConv (B →ₐ[R] T)) :
      test T (x * y) = L.mul _ (test T x) (test T y) :=
    (congrArg overHomToSchemeHomOver (map_mul (points T) x y)).trans
      (L.overHomToSchemeHomOver_mul _ _ _)
  have swap : Coalgebra.IsCocomm R B := by
    apply cocommutative
    intro x y
    apply (test (B ⊗[R] B)).injective
    rw [prod, prod]
    exact hcomm _ _ _
  let identify (a b : Algebra R B) (h : a = b) :
      @AlgEquiv R B B _ _ _ _ a.toSMul b.toSMul :=
    @AlgEquiv.ofCommutes R B B _ _ _ a b (RingEquiv.refl B) fun x =>
      congrArg (fun c : Algebra R B => c.algebraMap x) h
  let iso := identify _ _ halg
  refine ⟨B, inferInstance, hopf, ?_, ?_, swap, iso, test, ?_, prod, ?_⟩
  · rw [halg]
    exact finite
  · rw [halg]
    exact flat
  · exact fun T _ _ x => formula T x
  · intro T S _ _ _ _ σ x
    change (points S (.toConv (σ.comp x.ofConv))).left =
      Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ (points T x).left
    erw [formula, formula, ← Category.assoc, ← Spec.map_comp]
    rfl

end GoodReductionJacobian.RelativeGroupLaw

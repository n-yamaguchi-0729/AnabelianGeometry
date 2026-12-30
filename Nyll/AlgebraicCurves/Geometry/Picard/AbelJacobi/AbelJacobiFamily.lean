/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgEquivZeroCut
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.IdealSheafModule
public import Nyll.AlgebraicCurves.RelativeDivisors.PointSums.RelEffCartierDivOfPoint
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.Cartier
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.SchemeTheory.Modules.Tensor.PullbackMonoidal
public import Nyll.AlgebraicCurves.RelativeDivisors.LineBundles.InvertibleI
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealInvertibleModule
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealInvertibleInvModule
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Tensor.InvertibleDual
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Tensor.InvertibleTensor

public import Nyll.AlgebraicCurves.Geometry.AbelianSchemes.GroupLaw.Product
public import Nyll.SchemeTheory.Modules.Functoriality.IsoPullbackPullback

/-! # The point difference family and its specialisations -/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry
  AlgebraicGeometry.RelPicard
  NeronModelInfra GoodReductionJacobian

noncomputable section

namespace AlgebraicGeometry.RelPicard

variable {k : Type u} [Field k] {A : Scheme.{u}} (a : A ⟶ Spec (CommRingCat.of k))

/-- The canonical map to the pullback of the structure morphism along the identity. -/
def toProdSpec : A ⟶ Limits.pullback a (𝟙 (Spec (CommRingCat.of k))) :=
  (prodPairPt (schemeHomOverId a)
    (⟨a, Category.comp_id a⟩ : SchemeHomOver a (𝟙 _))).val

@[reassoc (attr := simp)]
theorem toProdSpec_fst : toProdSpec a ≫ pullback.fst a (𝟙 _) = 𝟙 A := pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem fst_toProdSpec : pullback.fst a (𝟙 _) ≫ toProdSpec a = 𝟙 _ := by
  apply (cancel_mono (pullback.fst a (𝟙 _))).mp
  rw [Category.assoc, toProdSpec_fst, Category.comp_id, Category.id_comp]

/-- Pulling a module along the canonical map and then the first projection recovers it. -/
def fstPullbackToProdSpecPullbackIso (N : (Limits.pullback a (𝟙 (Spec
  (CommRingCat.of k)))).Modules) :
    (Scheme.Modules.pullback (pullback.fst a (𝟙 _))).obj ((Scheme.Modules.pullback
      (toProdSpec a)).obj N) ≅ N :=
  (Scheme.Modules.pullbackAlongFactorizationIso _ _ _ (fst_toProdSpec a) N).symm ≪≫
    (Scheme.Modules.pullbackId _).app N

variable {a}

theorem IsAlgEquivZero.tensorUnit (a : A ⟶ Spec (.of k)) : IsAlgEquivZero a (𝟙_ A.Modules) :=
  IsAlgEquivZero.of_trivial a (Iso.refl _)

theorem IsAlgEquivZero.of_fst_pullback_iso {L : A.Modules}
    {N : (Limits.pullback a (𝟙 (Spec (CommRingCat.of k)))).Modules}
    (e : (Scheme.Modules.pullback (pullback.fst a (𝟙 _))).obj L ≅ N)
    (hN : IsAlgEquivZero a ((Scheme.Modules.pullback (toProdSpec a)).obj N)) :
    IsAlgEquivZero a L := by
  let projection : Limits.pullback a (𝟙 (Spec (.of k))) ≅ A :=
    ⟨pullback.fst a (𝟙 (Spec (.of k))), toProdSpec a, fst_toProdSpec a, toProdSpec_fst a⟩
  have iso := Scheme.Modules.isoPullbackInvOfIso projection e.symm
  exact hN.of_iso iso.symm

theorem RelEffCartierDiv.ofPoint_congr {𝒞 S : Scheme.{u}} (f : 𝒞 ⟶ S) [IsSeparated f] {T :
  Scheme.{u}}
    {g : T ⟶ S} {x y : T ⟶ 𝒞} (h : x = y) (hx : x ≫ f = g) (hy : y ≫ f = g) :
    RelEffCartierDiv.ofPoint f x hx = RelEffCartierDiv.ofPoint f y hy := by
  cases h
  exact rfl

theorem Scheme.IdealSheafData.IsInvertible.nonempty_invModule_tensor_module_iso {X : Scheme.{u}}
    {I : X.IdealSheafData} (hI : I.IsInvertible) : Nonempty
      (I.invModule ⊗ I.module ≅ 𝟙_ X.Modules) :=
  hI.isInvertible_module.dual.2.map fun i => β_ _ _ ≪≫ i

section
variable [IsSeparated a]

/-- Relative difference of the two section divisors, for any test scheme. -/
def sectionDifference {T : Scheme.{u}} {t : T ⟶ Spec (.of k)} (x y : SchemeHomOver t a) :
    (pullback a t).Modules :=
  let D (z : SchemeHomOver t a) := RelEffCartierDiv.ofPoint a z.val z.property
  (D x).lineBundle ⊗ (D y).idealModule

/-- The section difference for a point and the basepoint. -/
abbrev pointSubBasepointModule (t ε : SchemeHomOver (𝟙 (Spec (.of k))) a) :
    (pullback a (𝟙 _)).Modules :=
  sectionDifference t ε

/-- The tensor product of the point-minus-base-point modules associated to a list of points. -/
def pointsSubBasepointModule (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) a) :
    List (SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) a) → (Limits.pullback a (𝟙 (Spec
      (CommRingCat.of k)))).Modules :=
  List.foldr (fun x F => pointSubBasepointModule x ε ⊗ F) (𝟙_ _)

@[simp] theorem pointsSubBasepointModule_nil (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) a) :
    pointsSubBasepointModule (a := a) ε [] = 𝟙_ _ := rfl

@[simp] theorem pointsSubBasepointModule_cons (ε P : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) a)
    (Ps : List (SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) a)) :
    pointsSubBasepointModule (a := a) ε (P :: Ps) = pointSubBasepointModule (a :=
      a) P ε ⊗ pointsSubBasepointModule ε Ps :=
  rfl

/-- The relative effective Cartier divisor defined by the diagonal section. -/
abbrev diagDiv : RelEffCartierDiv a 1 a := RelEffCartierDiv.ofPoint a (𝟙 A) (Category.id_comp a)

omit [IsSeparated a] in
theorem comp_point_comp (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) a) : (a ≫ ε.val) ≫ a =
  a :=
  (NeronModelInfra.schemeHomOverComp
    (⟨a, Category.comp_id a⟩ : SchemeHomOver a (𝟙 _)) ε).property

/-- The relative effective Cartier divisor defined by the constant base-point section. -/
abbrev constDiv (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) a) : RelEffCartierDiv a 1 a :=
  RelEffCartierDiv.ofPoint a (a ≫ ε.val) (comp_point_comp ε)

/-- The Abel–Jacobi family obtained from the diagonal divisor and the constant base-point
  divisor. -/
def ajFamily (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) a) : (Limits.pullback a a).Modules :=
  sectionDifference (schemeHomOverId a) ⟨a ≫ ε.val, comp_point_comp ε⟩

theorem isInvertible_ajFamily [SmoothOfRelativeDimension 1 a] (ε : SchemeHomOver (𝟙 (Spec
  (CommRingCat.of k))) a) :
    Scheme.Modules.IsInvertible (ajFamily (a := a) ε) :=
  let moving := RelEffCartierDiv.isInvertible_I (diagDiv (a := a))
  let fixed := RelEffCartierDiv.isInvertible_I (constDiv ε)
  moving.isInvertible_invModule.tensor fixed.isInvertible_module

end

end AlgebraicGeometry.RelPicard

end

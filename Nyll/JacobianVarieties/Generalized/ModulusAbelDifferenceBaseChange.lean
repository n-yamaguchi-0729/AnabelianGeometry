/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JacobianVarieties.Generalized.CoefficientClassTower
public import Nyll.JacobianVarieties.Generalized.ModulusTwoPointDifference
public import Nyll.JacobianVarieties.Generalized.ModulusIdentityPointComparison

/-! # The actual Abel point difference under coefficient change -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite NeronModelInfra
open AlgebraicGeometry.RelPicard AlgebraicGeometry.RelPicard.BaseChange
open AlgebraicGeometry.SmoothProperCurve
open scoped CategoryTheory.MonObj

namespace AlgebraicGeometry.GeneralizedJacobian

section Pullback

variable {K L : Type u} [Field K] [Field L] {X Y A B : Scheme.{u}}
  (c : X ⟶ Spec (.of K)) (c' : Y ⟶ Spec (.of L))
  (i : A ⟶ X) (i' : B ⟶ Y) [IsClosedImmersion i] [IsClosedImmersion i']
  [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
  [IsProper c'] [SmoothOfRelativeDimension 1 c'] [GeometricallyIntegral c']
  {T : Over (Spec (.of K))} {T' : Over (Spec (.of L))}
  (P : T ⟶ Over.mk ((modulusComplement i).ι ≫ c))
  (P' : T' ⟶ Over.mk ((modulusComplement i').ι ≫ c'))

/-- A Cartesian square of the actual point graphs pulls back the canonically
rigidified Abel class, for any commuting square of the full moduli. -/
theorem classesPullback_modulusAbelPointClass
    (f : pullback c' T'.hom ⟶ pullback c T.hom)
    (g : pullback (i' ≫ c') T'.hom ⟶ pullback (i ≫ c) T.hom)
    (w : modulusBaseChange c' i' T'.hom ≫ f = g ≫ modulusBaseChange c i T.hom)
    (a : T'.left ⟶ T.left)
    (h :
      IsPullback
        (graphOver c' (P'.left ≫ (modulusComplement i').ι)
          ((Category.assoc _ _ _).trans (Over.w P')))
        a f
        (graphOver c (P.left ≫ (modulusComplement i).ι)
          ((Category.assoc _ _ _).trans (Over.w P)))) :
    RigidifiedLineBundle.classesPullback f g w (modulusAbelPointClass c i P) =
      modulusAbelPointClass c' i' P' := by
  let p := P.left ≫ (modulusComplement i).ι
  let p' := P'.left ≫ (modulusComplement i').ι
  have hp : p ≫ c = T.hom := (Category.assoc _ _ _).trans (Over.w P)
  have hp' : p' ≫ c' = T'.hom := (Category.assoc _ _ _).trans (Over.w P')
  let E := RelEffCartierDiv.ofPoint c p hp
  let E' := RelEffCartierDiv.ofPoint c' p' hp'
  have hI : E.I.comap f = E'.I := by
    change (graphOver c p hp).ker.comap f = (graphOver c' p' hp').ker
    calc
      _ = (pullback.fst f (graphOver c p hp)).ker :=
        (Scheme.IdealSheafData.ker_fst_of_isClosedImmersion (graphOver c p hp) f).symm
      _ = (h.isoPullback.hom ≫ pullback.fst f (graphOver c p hp)).ker :=
        (Scheme.Hom.ker_comp_of_isIso h.isoPullback.hom _).symm
      _ = _ := congrArg Scheme.Hom.ker h.isoPullback_hom_fst
  rw [modulusAbelPointClass_eq_canonical, modulusAbelPointClass_eq_canonical]
  exact (RigidifiedLineBundle.classOf_eq_iff _ _).mpr
    ⟨RigidifiedLineBundle.ofInvertibleIdealPullbackIsoOfEq f g w
      E.I (RelEffCartierDiv.isInvertible_I E) (modulusPointDivisor_avoids c i ⟨P.left, Over.w P⟩)
      E'.I (RelEffCartierDiv.isInvertible_I E')
      (modulusPointDivisor_avoids c' i' ⟨P'.left, Over.w P'⟩)
      hI⟩

end Pullback

section Difference

variable {K : Type u} [Field K] {X : Scheme.{u}}
  (c : X ⟶ Spec (.of K)) [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
  {d : ℕ} (D : RelEffCartierDiv c d (𝟙 (Spec (.of K))))

local notation "i" => modulusCurveMap D
local notation "U" => Over.mk (Scheme.Opens.ι (modulusComplement (modulusCurveMap D)) ≫ c)

/-- The degree-zero class of two points on the same coefficient test. -/
def modulusAbelDifferenceClass {T : Over (Spec (.of K))} (P Q : T ⟶ U) :
    modulusPicardZeroSubgroup c i T :=
  ⟨modulusAbelPointClass c i P / modulusAbelPointClass c i Q,
    modulusAbelPointClass_div_mem_zero c i P Q⟩

/-- The value of the Abel–Jacobi map based at the second point of the same test. -/
def modulusAbelDifferencePoint {T : Over (Spec (.of K))} (P Q : T ⟶ U) :
    T ⟶ CommGrp.X (groupScheme c D) :=
  pointOfRawClass c D (modulusAbelDifferenceClass c D P Q)

/-- Restriction of an Abel point precomposes both of its arguments. -/
theorem modulusAbelDifferencePoint_comp {T T' : Over (Spec (.of K))}
    (a : T' ⟶ T) (P Q : T ⟶ U) :
    a ≫ modulusAbelDifferencePoint c D P Q =
      modulusAbelDifferencePoint c D (a ≫ P) (a ≫ Q) := by
  refine (pointOfRawClass_comp c D a _).trans (congrArg (pointOfRawClass c D) ?_)
  apply Subtype.ext
  let m := ((modulusPicardGroupPresheaf c i).map a.op).hom
  change m (modulusAbelPointClass c i P / modulusAbelPointClass c i Q) = _
  exact (map_div m _ _).trans (congrArg₂ (· / ·)
    (modulusAbelPointClass_naturality c i a P) (modulusAbelPointClass_naturality c i a Q))

/-- At the ground field the difference of two points is evaluation of the
original scheme Abel map with the second point as its basepoint. -/
theorem modulusAbelDifferencePoint_eq_modulusAbelMap
    (P Q : Over.mk (𝟙 (Spec (.of K))) ⟶ U) :
    modulusAbelDifferencePoint c D P Q = P ≫ modulusAbelMap c D Q := by
  let S := Over.mk (𝟙 (Spec (.of K)))
  have hQ : modulusGroundClass c i (modulusAbelPointClass c i Q) S =
      modulusAbelPointClass c i Q := by
    let a : S ⟶ S := Over.homMk (𝟙 (Spec (.of K))) (Category.comp_id _)
    have ha : a = 𝟙 S := Over.OverMorphism.ext rfl
    let z : (modulusPicardGroupPresheaf c i).obj (op S) := modulusAbelPointClass c i Q
    change (modulusPicardGroupPresheaf c i).map a.op z = z
    rw [ha, op_id, CategoryTheory.Functor.map_id]
    rfl
  have h : modulusAbelDifferenceClass c D P Q = modulusAbelZeroClass c i Q P :=
    Subtype.ext (congrArg (fun z => modulusAbelPointClass c i P / z) hQ.symm)
  have hRaw : (groupRepresentable c D).homEquiv
      (pointOfRawClass c D (modulusAbelZeroClass c i Q P)) =
        modulusAbelZeroSheafClass c D Q P := by
    cases d <;> exact Equiv.apply_symm_apply _ _
  calc
    _ = pointOfRawClass c D (modulusAbelZeroClass c i Q P) :=
      congrArg (pointOfRawClass c D) h
    _ = _ := (groupRepresentable c D).homEquiv.injective
      (hRaw.trans (modulusAbelMap_classifies c D Q P).symm)

end Difference

section NativePoint

variable {K L : Type u} [Field K] [Field L] [Algebra K L] {X Y : Scheme.{u}}
  (c : X ⟶ Spec (.of K)) (c' : Y ⟶ Spec (.of L))
  [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
  [IsProper c'] [SmoothOfRelativeDimension 1 c'] [GeometricallyIntegral c']
  {d d' : ℕ} (D : RelEffCartierDiv c d (𝟙 (Spec (.of K))))
  (D' : RelEffCartierDiv c' d' (𝟙 (Spec (.of L))))

local notation "s" => specMap K L
local notation "t" => 𝟙 (Spec (CommRingCat.of L))
local notation "S" => Over.mk s
local notation "T" => Over.mk t
local notation "i" => modulusCurveMap D
local notation "i'" => modulusCurveMap D'
local notation "U" => Over.mk (Scheme.Opens.ι (modulusComplement (modulusCurveMap D)) ≫ c)
local notation "U'" => Over.mk (Scheme.Opens.ι (modulusComplement (modulusCurveMap D')) ≫ c')

variable (e : Y ≅ pullback c (specMap K L)) (he : e.hom ≫ baseChange K c L = c')
  (b : D'.I.subscheme ≅ (D.changeBaseOfIdentity (specMap K L)).I.subscheme)
  (w : modulusCurveMap D' ≫ e.hom =
    b.hom ≫ modulusCurveMap (D.changeBaseOfIdentity (specMap K L)))

include he in
omit [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
  [IsProper c'] [SmoothOfRelativeDimension 1 c'] [GeometricallyIntegral c'] in
private theorem compareAbelPointGraphs
    (P : T ⟶ U') (P₀ : S ⟶ U)
    (hP : P.left ≫ (modulusComplement i').ι ≫ e.hom ≫ pullback.fst c s =
      P₀.left ≫ (modulusComplement i).ι) :
    IsPullback
      (graphOver c (P₀.left ≫ (modulusComplement i).ι)
        ((Category.assoc _ _ _).trans (Over.w P₀)))
      (𝟙 (Spec (CommRingCat.of L))) (e.inv ≫ inv (pullback.fst c' t))
      (graphOver c' (P.left ≫ (modulusComplement i').ι)
        ((Category.assoc _ _ _).trans (Over.w P))) := by
  let p := P.left ≫ (modulusComplement i').ι
  let p₀ := P₀.left ≫ (modulusComplement i).ι
  have hp : p ≫ c' = t := (Category.assoc _ _ _).trans (Over.w P)
  have hp₀ : p₀ ≫ c = s := (Category.assoc _ _ _).trans (Over.w P₀)
  let graph₀ := graphOver c p₀ hp₀
  let graph₁ := graphOver c' p hp
  have hgraph₀ : p ≫ e.hom = graph₀ := by
    apply pullback.hom_ext
    · exact (Category.assoc _ _ _).trans
        ((Category.assoc _ _ _).trans (hP.trans (graphOver_fst c p₀ hp₀).symm))
    · exact (Category.assoc _ _ _).trans
        ((congrArg (p ≫ ·) he).trans (hp.trans (graphOver_snd c p₀ hp₀).symm))
  have hgraph₀₁ : graph₀ ≫ e.inv = p := e.comp_inv_eq.mpr hgraph₀.symm
  let f := e.inv ≫ inv (pullback.fst c' t)
  let a := 𝟙 (Spec (CommRingCat.of L))
  have : IsIso f := inferInstanceAs (IsIso (e.inv ≫ inv (pullback.fst c' t)))
  have : IsIso a := inferInstanceAs (IsIso (𝟙 (Spec (CommRingCat.of L))))
  change IsPullback graph₀ a f graph₁
  refine IsPullback.of_vert_isIso ⟨?_⟩
  apply (cancel_mono (pullback.fst c' t)).mp
  exact (by
    change (graph₀ ≫ (e.inv ≫ inv (pullback.fst c' t))) ≫ pullback.fst c' t =
      (𝟙 _ ≫ graph₁) ≫ pullback.fst c' t
    simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id, Category.id_comp]
    exact hgraph₀₁.trans (graphOver_fst c' p hp).symm)

include he b w in
/-- The original coefficient comparison preserves the rigidified Abel
difference of two points with the same projection to the original curve. -/
theorem originalCoefficientZeroClass_abelDifference
    (P Q : T ⟶ U') (P₀ Q₀ : S ⟶ U)
    (hP : P.left ≫ (modulusComplement i').ι ≫ e.hom ≫ pullback.fst c s =
      P₀.left ≫ (modulusComplement i).ι)
    (hQ : Q.left ≫ (modulusComplement i').ι ≫ e.hom ≫ pullback.fst c s =
      Q₀.left ≫ (modulusComplement i).ι) :
    originalCoefficientZeroClass c c' D D' e he b w (modulusAbelDifferenceClass c' D' P Q) =
      modulusAbelDifferenceClass c D P₀ Q₀ := by
  let z := modulusAbelDifferenceClass c' D' P Q
  let z₀ := originalCoefficientZeroClass c c' D D' e he b w z
  let f := e.inv ≫ inv (pullback.fst c' t)
  have hz : RigidifiedLineBundle.IsPulledBack f z.val z₀.val :=
    originalCoefficientZeroClass_isPulledBack c c' D D' e he b w z
  obtain ⟨g, wg, h⟩ := hz
  have hP' := classesPullback_modulusAbelPointClass c' c i' i P P₀ f g wg (𝟙 _)
    (compareAbelPointGraphs c c' D D' e he P P₀ hP)
  have hQ' := classesPullback_modulusAbelPointClass c' c i' i Q Q₀ f g wg (𝟙 _)
    (compareAbelPointGraphs c c' D D' e he Q Q₀ hQ)
  apply Subtype.ext
  refine h.symm.trans ?_
  let m := RigidifiedLineBundle.classesPullbackHom f g wg
  change m (modulusAbelPointClass c' i' P / modulusAbelPointClass c' i' Q) =
    modulusAbelPointClass c i P₀ / modulusAbelPointClass c i Q₀
  exact (map_div m _ _).trans (congrArg₂ (· / ·) hP' hQ')

end NativePoint

end AlgebraicGeometry.GeneralizedJacobian

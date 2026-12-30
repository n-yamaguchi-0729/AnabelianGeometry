/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.AlgebraicGeometry.Geometrically.Irreducible
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Topology.Category.TopCat.EpiMono
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.Kernel
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.BaseChange
public import Nyll.AlgebraicCurves.Geometry.Picard.CompEqOpenImmersion
public import Nyll.AlgebraicCurves.Geometry.Schemes.Morphisms.EqSndCompCompEqConst
public import Nyll.AlgebraicCurves.Geometry.AbelianSchemes.Theorems.GeometricallyConnectedIdentityComponent
public import Nyll.AbelianVarieties.Geometry.AbelianSchemeBaseChange
public import Nyll.AlgebraicCurves.Geometry.Schemes.Points.SchemeHomOverExtAlgebraicClosurePoint
public import Nyll.SchemeTheory.LocalGeometry.SmoothStalks
public import StacksFrontier.RingTheory.Smooth.GeometricallyReducedFibres
public import Nyll.AlgebraicCurves.Geometry.Curves.MemSeparated
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.KernelPair

import StacksFrontier.AlgebraicGeometry.GroupScheme.OverField.GeometricallyIrreducibleOfConnected

/-! # Rigidity of pointed maps into abelian varieties -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open NeronModelInfra (SchemeHomOver)

universe u

namespace GoodReductionJacobian.RelativeGroupLaw

local infixl:80 " ⊚ " => NeronModelInfra.schemeHomOverComp

/-- The two axes suffice for the multiplication law whenever they determine
maps into the target that are trivial there. -/
theorem multiplicative_of_axes {R : Type u} [CommRing R]
    {A B : Scheme.{u}} {f : A ⟶ Spec (.of R)} {g : B ⟶ Spec (.of R)}
    (L : RelativeGroupLaw R f) (M : RelativeGroupLaw R g) (φ : SchemeHomOver f g)
    (hφ : L.one (𝟙 _) ⊚ φ = M.one (𝟙 _))
    (rigid : ∀ (d : pullback f f ⟶ B), d ≫ g = pullback.fst f f ≫ f →
      (∀ {T : Scheme.{u}} (i : T ⟶ pullback f f),
        (i ≫ pullback.fst f f = (i ≫ pullback.fst f f ≫ f) ≫ (L.one (𝟙 _)).val ∨
        i ≫ pullback.snd f f = (i ≫ pullback.fst f f ≫ f) ≫ (L.one (𝟙 _)).val) →
        i ≫ d = (i ≫ pullback.fst f f ≫ f) ≫ (M.one (𝟙 _)).val) →
      d = (pullback.fst f f ≫ f) ≫ (M.one (𝟙 _)).val) :
    ∀ {T : Scheme.{u}} (t : T ⟶ Spec (.of R)) (x y : SchemeHomOver t f),
      L.mul t x y ⊚ φ = M.mul t (x ⊚ φ) (y ⊚ φ) := by
  let s := pullback.fst f f ≫ f
  let a : SchemeHomOver s f := ⟨pullback.fst f f, rfl⟩
  let b : SchemeHomOver s f := ⟨pullback.snd f f, pullback.condition.symm⟩
  let _ := M.pointGroup s
  let d := (L.mul s a b ⊚ φ) / M.mul s (a ⊚ φ) (b ⊚ φ)
  let e := (L.one (𝟙 _)).val
  let u := (M.one (𝟙 _)).val
  have test {T : Scheme.{u}} (t : T ⟶ Spec (.of R)) (i : T ⟶ pullback f f)
      (hi : i ≫ s = t) (x y : SchemeHomOver t f)
      (hx : i ≫ pullback.fst f f = x.val) (hy : i ≫ pullback.snd f f = y.val) :
      i ≫ d.val = t ≫ u ↔ L.mul t x y ⊚ φ = M.mul t (x ⊚ φ) (y ⊚ φ) := by
    let _ := M.pointGroup t
    let ρ := M.restrictionHom s t i hi
    have post (z : SchemeHomOver s f) :
        ρ (z ⊚ φ) = schemeHomOverComp i hi z ⊚ φ :=
      Subtype.ext (Category.assoc _ _ _).symm
    have mul (x y : SchemeHomOver s g) :
        ρ (M.mul s x y) = M.mul t (ρ x) (ρ y) := map_mul ρ x y
    have ha : schemeHomOverComp i hi a = x := Subtype.ext hx
    have hb : schemeHomOverComp i hi b = y := Subtype.ext hy
    have eq : i ≫ d.val = t ≫ u ↔ ρ d = 1 := by
      rw [← M.one_coe_eq t]
      exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
    rw [eq]
    unfold d
    rw [map_div, div_eq_one, post, mul, post, post, L.mul_natural, ha, hb]
  have unit (T : Scheme.{u}) (t : T ⟶ Spec (.of R)) : L.one t ⊚ φ = M.one t := by
    apply Subtype.ext
    rw [NeronModelInfra.schemeHomOverComp_coe, L.one_coe_eq, M.one_coe_eq, Category.assoc]
    exact congrArg (t ≫ ·) (congrArg Subtype.val hφ)
  have trivial : d.val = s ≫ u := by
    apply rigid d.val d.property
    intro T i h
    let x : SchemeHomOver (i ≫ s) f := schemeHomOverComp i rfl a
    let y : SchemeHomOver (i ≫ s) f := schemeHomOverComp i rfl b
    apply (test _ i rfl x y rfl rfl).mpr
    rcases h with h | h
    · have eq : x = L.one (i ≫ s) := Subtype.ext (h.trans (L.one_coe_eq _).symm)
      rw [eq, L.one_mul, unit, M.one_mul]
    · have eq : y = L.one (i ≫ s) := Subtype.ext (h.trans (L.one_coe_eq _).symm)
      rw [eq, L.mul_one, unit, M.mul_one]
  intro T t x y
  let i := pullback.lift x.val y.val (x.property.trans y.property.symm)
  have hi : i ≫ s = t := (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ f) (pullback.lift_fst _ _ _)).trans x.property)
  apply (test t i hi x y (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)).mp
  rw [trivial, ← Category.assoc, hi]

/-- At a fixed geometric second coordinate, the restrictions of a map
constant on the axes agree at any two points joined by an open curve. -/
private theorem geometric_axes
    {k K : Type u} [Field k] [Field K] [IsAlgClosed K] (σ : Spec (.of K) ⟶ Spec (.of k))
    {G A : Scheme.{u}} (f : G ⟶ Spec (.of k)) [Smooth f] [IsSeparated f]
    [QuasiCompact f] [GeometricallyIrreducible f] (g : A ⟶ Spec (.of k))
    (hA : AbelianSchemePropertyBundle k g)
    (e : Spec (.of k) ⟶ G) (he : e ≫ f = 𝟙 _) (u : Spec (.of k) ⟶ A) (hu : u ≫ g = 𝟙 _)
    (d : pullback f f ⟶ A) (hd : d ≫ g = pullback.fst f f ≫ f)
    (axis : ∀ {T : Scheme.{u}} (i : T ⟶ pullback f f),
      (i ≫ pullback.fst f f = (i ≫ pullback.fst f f ≫ f) ≫ e ∨
       i ≫ pullback.snd f f = (i ≫ pullback.fst f f ≫ f) ≫ e) →
      i ≫ d = (i ≫ pullback.fst f f ≫ f) ≫ u)
    (z : Spec (.of K) ⟶ pullback f f) (hz : z ≫ pullback.fst f f ≫ f = σ) :
    z ≫ d = σ ≫ u := by
  let y := pullback.snd f σ
  let b := pullback.fst f σ
  have hb : b ≫ f = y ≫ σ := pullback.condition
  have : IrreducibleSpace ↥(pullback f σ) :=
    GeometricallyIrreducible.geometrically_irreducibleSpace (f := f) _ _ _ (.of_hasPullback f σ)
  have : IsReduced (pullback f σ) := isReduced_of_smooth_of_isAffine y
  have : IsIntegral (pullback f σ) := isIntegral_of_irreducibleSpace_of_isReduced _
  have hK := hA.baseChange_of_field σ
  have : IsProper (pullback.snd g σ) := hK.proper
  let o : Spec (.of K) ⟶ pullback f σ := pullback.lift (σ ≫ e) (𝟙 _)
    (by rw [Category.assoc, he, Category.comp_id, Category.id_comp])
  have oy : o ≫ y = 𝟙 _ := pullback.lift_snd _ _ _
  have ob : o ≫ b = σ ≫ e := pullback.lift_fst _ _ _
  let v := pullback.lift (σ ≫ u) (𝟙 _)
    (by rw [Category.assoc, hu, Category.comp_id, Category.id_comp] : (σ ≫ u) ≫ g = 𝟙 _ ≫ σ)
  have vx : v ≫ pullback.fst g σ = σ ≫ u := pullback.lift_fst _ _ _
  have vy : v ≫ pullback.snd g σ = 𝟙 _ := pullback.lift_snd _ _ _
  let a : Spec (.of K) ⟶ pullback f σ :=
    pullback.lift (z ≫ pullback.fst f f) (𝟙 _) (by rw [Category.assoc, hz, Category.id_comp])
  let t : Spec (.of K) ⟶ pullback f σ :=
    pullback.lift (z ≫ pullback.snd f f) (𝟙 _)
      (by rw [Category.assoc, ← pullback.condition, hz, Category.id_comp])
  have ty : t ≫ y = 𝟙 _ := pullback.lift_snd _ _ _
  have tb : t ≫ b = z ≫ pullback.snd f f := pullback.lift_fst _ _ _
  let S : Set (Spec (.of K) ⟶ pullback f σ) :=
    {r | ∀ i : Spec (.of K) ⟶ pullback f f, i ≫ pullback.fst f f = r ≫ b →
      i ≫ pullback.snd f f = t ≫ b → i ≫ d = σ ≫ u}
  have ho : o ∈ S := by
    intro i hi _
    have key : i ≫ pullback.fst f f ≫ f = σ := by
      rw [← Category.assoc, hi, ob, Category.assoc, he, Category.comp_id]
    exact (axis i (Or.inl (by rw [key, hi, ob]))).trans (congrArg (· ≫ u) key)
  suffices a ∈ S from this z (pullback.lift_fst _ _ _).symm tb.symm
  refine mem_of_isSeparated_of_forall_smoothProperCurve_opens_mem y S o oy ho ?_ a
    (pullback.lift_snd _ _ _)
  intro C c _ _ _ U ψ hψ p q hp hq good i hi hi'
  have : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  let m := U.ι ≫ c
  let l := pullback.fst m y
  let r := pullback.snd m y
  have lr : l ≫ m = r ≫ y := pullback.condition
  let j : pullback m y ⟶ pullback c y :=
    pullback.lift (l ≫ U.ι) r (by rw [Category.assoc]; exact lr)
  have jl : j ≫ pullback.fst c y = l ≫ U.ι := pullback.lift_fst _ _ _
  have jr : j ≫ pullback.snd c y = r := pullback.lift_snd _ _ _
  have sq : IsPullback j l (pullback.fst c y) U.ι := by
    apply IsPullback.of_right _ jl (IsPullback.of_hasPullback c y).flip
    rw [jr]
    exact (IsPullback.of_hasPullback m y).flip
  have : IsOpenImmersion j := MorphismProperty.of_isPullback sq.flip
    (inferInstance : IsOpenImmersion U.ι)
  have left : (l ≫ ψ ≫ b) ≫ f = l ≫ m ≫ σ := by
    rw [Category.assoc, Category.assoc, hb, ← Category.assoc ψ, hψ]
  have right : (r ≫ b) ≫ f = l ≫ m ≫ σ := by
    rw [Category.assoc, hb, ← Category.assoc l, lr, Category.assoc]
  let k' : pullback m y ⟶ pullback f f :=
    pullback.lift (l ≫ ψ ≫ b) (r ≫ b) (left.trans right.symm)
  have kl : k' ≫ pullback.fst f f = l ≫ ψ ≫ b := pullback.lift_fst _ _ _
  have kr : k' ≫ pullback.snd f f = r ≫ b := pullback.lift_snd _ _ _
  have ks : k' ≫ pullback.fst f f ≫ f = l ≫ m ≫ σ := by
    rw [← Category.assoc, kl, left]
  let D : pullback m y ⟶ pullback g σ :=
    pullback.lift (k' ≫ d) (l ≫ m) (by rw [Category.assoc, hd, ks, Category.assoc l])
  have Dx : D ≫ pullback.fst g σ = k' ≫ d := pullback.lift_fst _ _ _
  have Dy : D ≫ pullback.snd g σ = l ≫ m := pullback.lift_snd _ _ _
  let slice : ∀ w : Spec (.of K) ⟶ U.toScheme, w ≫ m = 𝟙 _ →
      (Spec (.of K) ⟶ pullback m y) :=
    fun w hw ↦ pullback.lift w t (hw.trans ty.symm)
  have : Nonempty ↥(pullback m y) := ⟨slice p hp (IsLocalRing.closedPoint K)⟩
  obtain ⟨F, baseEq, extendsD⟩ :=
    exists_comp_eq_of_isOpenImmersion_of_abelianSchemePropertyBundle
      (pullback.fst c y ≫ c) hK j D (by rw [Dy, ← Category.assoc j, jl, Category.assoc])
  let α : C ⟶ pullback c y := pullback.lift (𝟙 _) (c ≫ o)
    (by rw [Category.id_comp, Category.assoc, oy, Category.comp_id])
  let β : U.toScheme ⟶ pullback m y := pullback.lift (𝟙 _) (m ≫ o)
    (by rw [Category.id_comp, Category.assoc, oy, Category.comp_id])
  have bl : β ≫ l = 𝟙 _ := pullback.lift_fst _ _ _
  have br : β ≫ r = m ≫ o := pullback.lift_snd _ _ _
  have al : α ≫ pullback.fst c y = 𝟙 _ := pullback.lift_fst _ _ _
  have ar : α ≫ pullback.snd c y = c ≫ o := pullback.lift_snd _ _ _
  have compare : U.ι ≫ α = β ≫ j := by
    apply pullback.hom_ext
    · rw [Category.assoc, al, Category.comp_id, Category.assoc, jl, ← Category.assoc, bl,
        Category.id_comp]
    · rw [Category.assoc, ar, Category.assoc, jr, br]
      exact (Category.assoc _ _ _).symm
  have const : α ≫ F = c ≫ v := by
    have : IsDominant U.ι := Opens.isDominant_ι
      (U.isOpen.dense ⟨_, (p (IsLocalRing.closedPoint K)).property⟩)
    refine ext_of_isDominant_of_isSeparated (pullback.snd g σ) ?_ U.ι ?_
    · rw [Category.assoc, baseEq, ← Category.assoc, al, Category.id_comp, Category.assoc, vy,
        Category.comp_id]
    rw [← Category.assoc, compare, Category.assoc, extendsD, ← Category.assoc U.ι c v]
    change β ≫ D = m ≫ v
    have key : (β ≫ k') ≫ pullback.fst f f ≫ f = m ≫ σ := by
      rw [Category.assoc, ks, ← Category.assoc, bl, Category.id_comp]
    have eq := axis (β ≫ k') (Or.inr (by
      rw [key, Category.assoc, kr, ← Category.assoc β r b, br, Category.assoc, ob,
        Category.assoc m]))
    apply pullback.hom_ext
    · rw [Category.assoc, Dx, ← Category.assoc, eq, key, Category.assoc m, Category.assoc m, vx]
    · rw [Category.assoc, Dy, ← Category.assoc, bl, Category.id_comp, Category.assoc, vy,
        Category.comp_id]
  have rigid := exists_eq_snd_comp_of_comp_eq_const_of_isProper K c y inferInstance
    (pullback.snd g σ) (p ≫ U.ι) (by rw [Category.assoc, hp]) o oy F baseEq v const
  have eval (w : Spec (.of K) ⟶ U.toScheme) (hw : w ≫ m = 𝟙 _) :
      (slice w hw ≫ k') ≫ pullback.fst f f = (w ≫ ψ) ≫ b ∧
      (slice w hw ≫ k') ≫ pullback.snd f f = t ≫ b := by
    have sl : slice w hw ≫ l = w := pullback.lift_fst _ _ _
    have sr : slice w hw ≫ r = t := pullback.lift_snd _ _ _
    constructor
    · rw [Category.assoc, kl, ← Category.assoc, sl, Category.assoc]
    · rw [Category.assoc, kr, ← Category.assoc, sr]
  have pair : i = slice q hq ≫ k' :=
    pullback.hom_ext (hi.trans (eval q hq).1.symm) (hi'.trans (eval q hq).2.symm)
  have same : slice q hq ≫ D = slice p hp ≫ D := by
    have eq : slice q hq ≫ r = slice p hp ≫ r :=
      (show slice q hq ≫ r = t from pullback.lift_snd _ _ _).trans
        (show slice p hp ≫ r = t from pullback.lift_snd _ _ _).symm
    rw [← extendsD, rigid, ← Category.assoc j, jr, ← Category.assoc, eq, Category.assoc]
  rw [pair, Category.assoc, ← Dx, ← Category.assoc, same, Category.assoc, Dx,
    ← Category.assoc]
  exact good _ (eval p hp).1 (eval p hp).2

open AlgebraicCurves.Geometry.Schemes.Proofs in
open SchemeHomOver_ext_of_forall_algebraicClosure_point_of_isReduced_of_flat in
theorem comp_mul_eq_mul_comp_of_comp_one_eq_one_of_abelianSchemePropertyBundle
    (k : Type u) [Field k] {G : Scheme.{u}} {f : G ⟶ Spec (CommRingCat.of k)}
    [IsSeparated f] [QuasiCompact f] [Smooth f] [ConnectedSpace G] (L : RelativeGroupLaw k f)
    {A : Scheme.{u}} {fA : A ⟶ Spec (CommRingCat.of k)} (LA : RelativeGroupLaw k fA)
    (hA : AbelianSchemePropertyBundle k fA) (φ : SchemeHomOver f fA)
    (hφ : NeronModelInfra.schemeHomOverComp (L.one (𝟙 (Spec (CommRingCat.of k)))) φ =
      LA.one (𝟙 (Spec (CommRingCat.of k)))) :
    ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t f),
      NeronModelInfra.schemeHomOverComp (L.mul t x y) φ =
        LA.mul t (NeronModelInfra.schemeHomOverComp x φ)
          (NeronModelInfra.schemeHomOverComp y φ) := by
  let _ := L.grpObjOverMk
  have : ConnectedSpace ↥(Over.mk f).left := inferInstanceAs (ConnectedSpace G)
  have : GeometricallyIrreducible f :=
    AlgebraicGeometry.geometricallyIrreducible_of_connectedSpace (Over.mk f)
  have : IsProper fA := hA.proper
  let s := pullback.fst f f ≫ f
  have : IsReduced (pullback f f) := isReduced_of_smooth_of_isAffine s
  apply multiplicative_of_axes L LA φ hφ
  intro d hd axis
  let v := LA.one (𝟙 (Spec (.of k)))
  have right : (s ≫ v.val) ≫ fA = s := by rw [Category.assoc, v.property, Category.comp_id]
  apply RigKerGeomPoints.ext_of_forall_geometric_point
    (algebraMap k (AlgebraicClosure k)).injective s fA d (s ≫ v.val) hd right
  intro z hz
  rw [← Category.assoc, hz]
  exact geometric_axes _ f fA hA _ (L.one (𝟙 _)).property _ v.property d hd axis z hz

end GoodReductionJacobian.RelativeGroupLaw

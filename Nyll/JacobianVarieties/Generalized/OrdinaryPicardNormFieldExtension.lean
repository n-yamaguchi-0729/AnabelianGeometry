/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.CategoryTheory.Sites.CoverLifting
public import Nyll.AlgebraicCurves.Geometry.Picard.Rigidification.RigidifiedDescentData
public import Nyll.AlgebraicCurves.Geometry.Picard.Rigidification.UnrigidifiedBaseChange
public import Nyll.AlgebraicCurves.Geometry.Picard.Rigidification.UnrigidifiedBaseTwist
public import Nyll.AlgebraicCurves.Geometry.Picard.Rigidification.UnrigidifiedFibrewiseZeroDetection
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Norm.InvertibleNorm
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Norm.NormPullbackIsoTensorPow
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Norm.PullbackNormIso
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Pullback.InvertibleTrivialityFiniteFieldScheme
public import Nyll.JacobianVarieties.Generalized.OrdinaryZeroRepresentation
public import Nyll.JacobianVarieties.Generalized.PointedConstruction

/-! # Norms of ordinary Picard classes from an extension with a curve point -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite NeronModelInfra
open AlgebraicGeometry.SmoothProperCurve

attribute [local instance] filteredCommGrpHasColimitsOfShape

namespace AlgebraicGeometry.RelPicard.Unrigidified

section Pointed

variable {K : Type u} [Field K] {X : Scheme.{u}} (c : X ⟶ Spec (.of K))
  [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
  (L : Type u) [Field L] [Algebra K L]

/-- On the slice where the curve acquires a section, the original ordinary Picard-zero
sheafification is already represented by the relative classes of actual line bundles. -/
private theorem isIso_whisker_zeroPresheaf_toSheafify_of_section
    (ε : SchemeHomOver (𝟙 (Spec (.of L))) (baseChange K c L)) :
    IsIso (Functor.whiskerLeft (Over.map (specMap K L)).op
      (toSheafify (Scheme.fppfTopology.over (Spec (.of K))) (zeroPresheaf c))) := by
  let J := Scheme.fppfTopology.over (Spec (.of L))
  let H := Scheme.fppfTopology.over (Spec (.of K))
  let G := Over.map (specMap K L)
  let Q := zeroPresheaf c
  let e := zeroBaseChangeIso c L
  have hsheaf : Presheaf.IsSheaf J (G.op ⋙ Q) :=
    (Presheaf.isSheaf_of_iso_iff e).mp
      (GeneralizedJacobian.ordinaryZeroPresheaf_isSheaf
        (GeneralizedJacobian.Pointed.ordinaryRepresentation _ ε))
  have : IsIso (toSheafify J (G.op ⋙ Q)) := isIso_toSheafify J hsheaf
  let eS := (G.pushforwardContinuousSheafificationCompatibility (Type (u + 1)) J H).app Q
  have : IsIso eS.hom.hom := inferInstanceAs
    (IsIso ((sheafToPresheaf J (Type (u + 1))).map eS.hom))
  rw [← Functor.toSheafify_pullbackSheafificationCompatibility G (Type (u + 1)) J H Q]
  exact inferInstanceAs (IsIso (toSheafify J (G.op ⋙ Q) ≫ eS.hom.hom))

/-- The same comparison is bijective on the actual Picard-zero tensor groups. -/
theorem zeroCommGrpPresheaf_toSheafify_bijective_of_section
    (ε : SchemeHomOver (𝟙 (Spec (.of L))) (baseChange K c L)) (T : Over (Spec (.of L))) :
    Function.Bijective ((toSheafify (Scheme.fppfTopology.over (Spec (.of K)))
      (zeroCommGrpPresheaf c)).app (op ((Over.map (specMap K L)).obj T))).hom := by
  let J := Scheme.fppfTopology.over (Spec (.of K))
  let G := Over.map (specMap K L)
  let U := op (G.obj T)
  let P := zeroCommGrpPresheaf c
  let e := (sheafifyComposeIso J (_root_.CategoryTheory.forget CommGrpCat.{u + 1}) P).symm
  have h := NatTrans.congr_app
    (sheafComposeIso_inv_fac J (_root_.CategoryTheory.forget CommGrpCat.{u + 1}) P) U
  have : IsIso (Functor.whiskerLeft G.op (toSheafify J (zeroPresheaf c))) :=
    isIso_whisker_zeroPresheaf_toSheafify_of_section c L ε
  have hT := ConcreteCategory.bijective_of_isIso
    ((Functor.whiskerLeft G.op (toSheafify J (zeroPresheaf c))).app (op T))
  change Function.Bijective ((toSheafify J (zeroPresheaf c)).app U) at hT
  have hm : (e.hom.app U) ∘ ((toSheafify J P).app U).hom =
      (toSheafify J (zeroPresheaf c)).app U :=
    funext (fun x => ConcreteCategory.congr_hom h x)
  rw [← hm] at hT
  exact (Function.Bijective.of_comp_iff' (ConcreteCategory.bijective_of_isIso
    (e.hom.app U)) _).mp hT

end Pointed

/-- Over a test scheme finite over a field, relative class equality gives an actual isomorphism. -/
private theorem nonempty_iso_of_class_eq_of_finite_over_field
    {R K : Type u} [CommRing R] [Field K] {C T : Scheme.{u}}
    (c : C ⟶ Spec (.of R)) (t : T ⟶ Spec (.of R))
    (a : T ⟶ Spec (.of K)) [IsFinite a] (M N : LineBundle c t)
    (h : (Quot.mk _ M : Classes c t) = Quot.mk _ N) : Nonempty (M.val ≅ N.val) := by
  obtain ⟨Q, hQ, ⟨e⟩⟩ := (classes_eq_iff_baseTwist c t N M).mp h.symm
  obtain ⟨eQ⟩ := hQ.nonempty_iso_unit_of_finite_over_field a
  exact ⟨e ≪≫ whiskerRightIso
    (((Scheme.Modules.pullback (pullback.snd c t)).mapIso eQ) ≪≫
      Scheme.Modules.pullbackUnitIso (pullback.snd c t)) _ ≪≫ λ_ _⟩

/-- A line bundle with isomorphic pullbacks on the double overlap pulls the norm
back to its tensor power, by norm base change. -/
private theorem nonempty_pullback_normModule_iso_tensorPow_of_overlap
    {Y Z W : Scheme.{u}} (q : Y ⟶ Z) [IsFinite q] [Flat q] [LocallyOfFinitePresentation q]
    (d : ℕ) (hd : ∀ z, q.finrank z = d) {a b : W ⟶ Y} (sq : IsPullback a b q q)
    {M : Y.Modules} (hM : Scheme.Modules.IsInvertible M)
    (e : (Scheme.Modules.pullback a).obj M ≅ (Scheme.Modules.pullback b).obj M) :
    Nonempty ((Scheme.Modules.pullback q).obj (Scheme.Modules.normModule q d M) ≅
      M.tensorPow d) := by
  have hbFin : IsFinite b := MorphismProperty.of_isPullback sq inferInstance
  have hbFlat : Flat b := MorphismProperty.of_isPullback sq inferInstance
  have hbLfp : LocallyOfFinitePresentation b := MorphismProperty.of_isPullback sq inferInstance
  have hb (x : Y) : b.finrank x = d :=
    (Scheme.Hom.finrank_of_isPullback a b q q sq x).trans (hd (q x))
  obtain ⟨e₁⟩ := Scheme.Modules.nonempty_pullback_normModule_iso q d hd q b a sq hM
  obtain ⟨e₂⟩ := Scheme.Modules.nonempty_normModule_pullback_iso_tensorPow b d hb hM
  exact ⟨e₁ ≪≫ Scheme.Modules.normModuleMapIso b d e ≪≫ e₂⟩

private theorem exists_pow_bundle {R : Type u} [CommRing R] {C T : Scheme.{u}}
    {c : C ⟶ Spec (.of R)} {t : T ⟶ Spec (.of R)} (M : LineBundle c t)
    (hM : FibrewiseZero M) (n : ℕ) :
    let Q := zeroCommGrpPresheaf c
    let X := op (Over.mk t)
    let x : Q.obj X := ⟨Quot.mk _ M, hM⟩
    ∃ N : LineBundle c t, N.val = M.val.tensorPow n ∧
      (Quot.mk _ N : Classes c t) = (x ^ n).val := by
  dsimp only
  let Q := zeroCommGrpPresheaf c
  let U := op (Over.mk t)
  let x : Q.obj U := ⟨Quot.mk _ M, hM⟩
  change ∃ N : LineBundle c t, N.val = M.val.tensorPow n ∧
    (Quot.mk _ N : Classes c t) = (x ^ n).val
  induction n with
  | zero =>
    exact ⟨⟨𝟙_ _, Scheme.Modules.isInvertible_unit _⟩, rfl,
      congrArg (fun z : Q.obj U => z.val) (pow_zero x).symm⟩
  | succ n ih =>
    obtain ⟨N, hN, h⟩ := ih
    refine ⟨tensorBundle N M, ?_, ?_⟩
    · change N.val ⊗ M.val = (M.val.tensorPow n).tensor _
      rw [hN]
    · have hp : (x ^ (n + 1)).val = classesMul t (x ^ n).val (Quot.mk _ M) :=
        congrArg (fun z : Q.obj U => z.val) (pow_succ x n)
      exact (congrArg (fun z => classesMul t z (Quot.mk _ M)) h).trans hp.symm

private theorem sheaf_restrict_injective_of_fppf
    {B : Scheme.{u}} {T U : Over B} (g : U ⟶ T)
    [Flat g.left] [Surjective g.left] [LocallyOfFinitePresentation g.left]
    (F : (Over B)ᵒᵖ ⥤ Type (u + 1)) (hF : Presheaf.IsSheaf (Scheme.fppfTopology.over B) F) :
    Function.Injective (F.map g.op) := by
  apply Presieve.isSeparatedFor_singleton.mp
  apply Presieve.IsSheafFor.isSeparatedFor
  apply ((isSheaf_iff_isSheaf_of_type _ F).mp hF).isSheafFor
  rw [← Presieve.ofArrows_pUnit.{0}, ← Sieve.ofArrows,
    GrothendieckTopology.mem_over_iff, Sieve.overEquiv_ofArrows,
    Sieve.ofArrows, Presieve.ofArrows_pUnit.{0}]
  exact Precoverage.generate_mem_toGrothendieck g.left.singleton_mem_fppfPrecoverage

variable {K : Type u} [Field K] {X : Scheme.{u}} (c : X ⟶ Spec (.of K))
  [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
  (L : Type u) [Field L] [Algebra K L] [Module.Finite K L]

/-- The extension-degree power of an ordinary Picard-zero point is represented by an
actual line bundle whenever the curve acquires a point over that extension. -/
theorem zeroCommGrpPresheaf_toSheafify_mem_range_pow_of_section
    (ε : SchemeHomOver (𝟙 (Spec (.of L))) (baseChange K c L))
    (y : (GeneralizedJacobian.ordinaryRelativePicardZeroGroupSheaf c).obj.obj
      (op (Over.mk (𝟙 (Spec (.of K)))))) :
    y ^ Module.finrank K L ∈ Set.range ((toSheafify (Scheme.fppfTopology.over (Spec (.of K)))
      (zeroCommGrpPresheaf c)).app (op (Over.mk (𝟙 (Spec (.of K)))))).hom := by
  let s := specMap K L
  let t := 𝟙 (Spec (.of K))
  let t₁ := 𝟙 (Spec (.of L)) ≫ s
  let t₂ := pullback.fst s s ≫ s
  let T := Over.mk t
  let T₁ := Over.mk t₁
  let T₂ := Over.mk t₂
  let ψ : SchemeHomOver t₁ t := ⟨s, by simp only [t, t₁, Category.comp_id, Category.id_comp]⟩
  let a : SchemeHomOver t₂ t₁ := ⟨pullback.fst s s, by
    change pullback.fst s s ≫ (𝟙 _ ≫ s) = pullback.fst s s ≫ s
    rw [Category.id_comp]⟩
  let b : SchemeHomOver t₂ t₁ := ⟨pullback.snd s s, by
    change pullback.snd s s ≫ (𝟙 _ ≫ s) = pullback.fst s s ≫ s
    rw [Category.id_comp]
    exact pullback.condition.symm⟩
  let g : T₁ ⟶ T := schemeHomOverToOverHom ψ
  let ga : T₂ ⟶ T₁ := schemeHomOverToOverHom a
  let gb : T₂ ⟶ T₁ := schemeHomOverToOverHom b
  let J := Scheme.fppfTopology.over (Spec (.of K))
  let Q := zeroCommGrpPresheaf c
  let H := (GeneralizedJacobian.ordinaryRelativePicardZeroGroupSheaf c).obj
  let η : Q ⟶ H := toSheafify J Q
  have hη := zeroCommGrpPresheaf_toSheafify_bijective_of_section c L ε
  obtain ⟨x, hx⟩ := (hη (Over.mk (𝟙 (Spec (.of L))))).surjective ((H.map g.op).hom y)
  change (η.app (op T₁)).hom x = (H.map g.op).hom y at hx
  have hnat (p : T₂ ⟶ T₁) : (η.app (op T₂)).hom ((Q.map p.op).hom x) =
      (H.map (p ≫ g).op).hom y := by
    have hn := ConcreteCategory.congr_hom (η.naturality p.op) x
    change (η.app (op T₂)).hom ((Q.map p.op).hom x) =
      (H.map p.op).hom ((η.app (op T₁)).hom x) at hn
    exact hn.trans ((congrArg (H.map p.op).hom hx).trans
      (ConcreteCategory.congr_hom (H.map_comp g.op p.op).symm y))
  have hcomp : ga ≫ g = gb ≫ g := by
    ext
    exact pullback.condition
  have heq : (Q.map ga.op).hom x = (Q.map gb.op).hom x :=
    (hη (Over.mk (pullback.fst s s))).injective ((hnat ga).trans (hcomp ▸ (hnat gb).symm))
  obtain ⟨M, hM⟩ := Quot.exists_rep x.val
  have hM' : (Quot.mk _ M : Classes c t₁) = x.val := hM
  have hMzero : FibrewiseZero M := by
    change classesZero t₁ (Quot.mk _ M)
    rw [hM']; exact x.property
  have hxp : (⟨Quot.mk _ M, hMzero⟩ : Q.obj (op T₁)) = x := Subtype.ext hM'
  have hclass : (Quot.mk _ (pullbackAlong a M) : Classes c t₂) =
      Quot.mk _ (pullbackAlong b M) := by
    exact congrArg Subtype.val ((congrArg (Q.map ga.op).hom hxp).trans
      (heq.trans (congrArg (Q.map gb.op).hom hxp.symm)))
  have : IsFinite s := (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  have : Flat s := Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
  have : LocallyOfFinitePresentation s := inferInstanceAs (LocallyOfFinitePresentation
    (Spec.map (CommRingCat.ofHom (algebraMap K L))))
  have : IsFinite (pullback.fst s s) := inferInstance
  obtain ⟨e⟩ := nonempty_iso_of_class_eq_of_finite_over_field c t₂ (pullback.fst s s)
    (pullbackAlong a M) (pullbackAlong b M) hclass
  let q := baseChangeSnd c ψ
  have hsq := RigidifiedDescent.isPullback_baseChangeSnd_snd c ψ
  have : IsFinite q := MorphismProperty.of_isPullback hsq.flip inferInstance
  have : Flat q := MorphismProperty.of_isPullback hsq.flip inferInstance
  have : LocallyOfFinitePresentation q := MorphismProperty.of_isPullback hsq.flip inferInstance
  let d := Module.finrank K L
  have hd (p : (pullback c t : Scheme)) : q.finrank p = d := by
    change (baseChangeSnd c ψ).finrank p = d
    rw [Scheme.Hom.finrank_of_isPullback _ _ _ _ hsq.flip]
    change (Spec.map (CommRingCat.ofHom (algebraMap K L))).finrank _ = d
    let z : PrimeSpectrum K := (pullback.snd c t) p
    exact (Scheme.Hom.finrank_SpecMap_algebraMap K L z).trans
      (congrFun (Module.rankAtStalk_eq_finrank_of_free (R := K) (M := L)) z)
  have hsq₂ : IsPullback (baseChangeSnd c a) (baseChangeSnd c b) q q :=
    RigidifiedDescent.isPullback_baseChangeSnd c ψ ψ a b (IsPullback.of_hasPullback s s)
  obtain ⟨en⟩ := nonempty_pullback_normModule_iso_tensorPow_of_overlap q d hd hsq₂ M.property e
  let N : LineBundle c t := ⟨Scheme.Modules.normModule q d M.val, M.property.normModule q d hd⟩
  obtain ⟨B, hB, hBclass⟩ := exists_pow_bundle M hMzero d
  have hB' : (Quot.mk _ B : Classes c t₁) = (x ^ d).val :=
    hBclass.trans (congrArg (fun z : Q.obj (op T₁) => (z ^ d).val) hxp)
  have hBzero : FibrewiseZero B := by
    change classesZero t₁ (Quot.mk _ B)
    rw [hB']; exact (x ^ d).property
  have eNB : (pullbackAlong ψ N).val ≅ B.val := en ≪≫ eqToIso hB.symm
  have hNzero : FibrewiseZero N := fibrewiseZero_of_pullback_fieldExtension ψ rfl
    ((fibrewiseZero_baseTwist_iff (baseTwist_of_iso eNB)).mpr hBzero)
  let z : Q.obj (op T) := ⟨Quot.mk _ N, hNzero⟩
  have hz : (Q.map g.op).hom z = x ^ d := by
    apply Subtype.ext
    change (Quot.mk _ (pullbackAlong ψ N) : Classes c t₁) = _
    exact (Quot.sound (baseTwist_of_iso eNB)).trans hB'
  have : Flat g.left := inferInstanceAs (Flat s)
  have : Surjective s := ⟨Function.surjective_to_subsingleton s⟩
  have : Surjective g.left := inferInstanceAs (Surjective s)
  have : LocallyOfFinitePresentation g.left := inferInstanceAs (LocallyOfFinitePresentation s)
  let eH := GeneralizedJacobian.ordinaryRelativePicardZeroGroupSheafForgetIso c
  have hInj : Function.Injective (H.map g.op).hom := sheaf_restrict_injective_of_fppf g
    (H ⋙ _root_.CategoryTheory.forget CommGrpCat.{u + 1}) ((Presheaf.isSheaf_of_iso_iff eH).mpr
      (GeneralizedJacobian.ordinaryRelativePicardZeroSheaf c).property)
  refine ⟨z, hInj ?_⟩
  have hn := ConcreteCategory.congr_hom (η.naturality g.op) z
  change (η.app (op T₁)).hom ((Q.map g.op).hom z) =
    (H.map g.op).hom ((η.app (op T)).hom z) at hn
  exact hn.symm.trans (by rw [hz, map_pow, hx, map_pow])

end AlgebraicGeometry.RelPicard.Unrigidified

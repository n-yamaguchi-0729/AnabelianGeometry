module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AlgebraicCurves.Geometry.Picard.Rigidification.RigidifiedDescentData
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Descent.InvertibleToDescentDataMapBijective
public import Nyll.SchemeTheory.Modules.Functoriality.CanonicalPullbackLegRelation
public import Mathlib.CategoryTheory.Sites.Descent.DescentDataPrime
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.ChosenPullback
public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.CategoryTheory.Functor.FullyFaithful

public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap

/-! # Reflection of isomorphisms of rigidified bundles

Compare restrictions against a single isomorphism on the section. Naturality
of the canonical descent legs then gives both paths around each overlap
square the same restriction. Rigidity lifts this equality to the curve.
-/

@[expose] public section

noncomputable section

universe u w

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pseudofunctor NeronModelInfra
open AlgebraicCurves.Geometry.Sheaves.DescentComparison

namespace AlgebraicGeometry.RelPicard.RigidifiedDescent

open ModuleDescent

variable {R : Type u} [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (.of R))
  (ε : SchemeHomOver (𝟙 (Spec (.of R))) c)
  {T : Scheme.{u}} {t : T ⟶ Spec (.of R)}
  {ι : Type w} {U : ι → Scheme.{u}} {u : ∀ i, U i ⟶ Spec (.of R)}
  (f : ∀ i, SchemeHomOver (u i) t)

theorem coversCurve (hf : ∀ x : T, ∃ i, x ∈ Set.range (f i).val.base)
    (y : ↥(pullback c t)) : ∃ i, y ∈ Set.range (fF c f i).base := by
  obtain ⟨i, x, eq⟩ := hf (pullback.snd c t y)
  have sq := RigidifiedDescent.isPullback_baseChangeSnd_snd c (f i)
  have mem : y ∈ Set.range (pullback.fst (pullback.snd c t) (f i).val).base := by
    rw [Scheme.Pullback.range_fst]
    exact ⟨x, eq⟩
  obtain ⟨z, hz⟩ := mem
  refine ⟨i, sq.isoPullback.inv z, ?_⟩
  change (sq.isoPullback.inv ≫ baseChangeSnd c (f i)) z = y
  rwa [sq.isoPullback_inv_fst]

variable (A B : RigidifiedLineBundle c ε t)

private def alongSection (i : ι) :=
  (sqIso (rigSection_baseChangeSnd c ε (f i))).app A.L

private def leg (i : ι) {Z : Scheme.{u}} {z : Z ⟶ Spec (.of R)}
    (p : SchemeHomOver z (u i)) (m : Z ⟶ T) (h : p.val ≫ (f i).val = m) :=
  (sqIso (rigSection_baseChangeSnd c ε p)).app ((Scheme.Modules.pullback (fF c f i)).obj A.L) ≪≫
    (Scheme.Modules.pullback p.val).mapIso (alongSection c ε f A i) ≪≫
    (τ p.val (f i).val m h).app ((Scheme.Modules.pullback (rigSection c t ε)).obj A.L)

private theorem compareLeg (i : ι) {Z : Scheme.{u}} {z : Z ⟶ Spec (.of R)}
    (p : SchemeHomOver z (u i)) (m : Z ⟶ T) (h : p.val ≫ (f i).val = m)
    (a : (Scheme.Modules.pullback (fF c f i)).obj A.L ≅
      (Scheme.Modules.pullback (fF c f i)).obj B.L)
    (b : (Scheme.Modules.pullback (rigSection c t ε)).obj A.L ≅
      (Scheme.Modules.pullback (rigSection c t ε)).obj B.L)
    (ha : (Scheme.Modules.pullback (rigSection c (u i) ε)).map a.hom ≫
        (alongSection c ε f B i).hom =
      (alongSection c ε f A i).hom ≫ (Scheme.Modules.pullback (f i).val).map b.hom) :
    (Scheme.Modules.pullback (rigSection c z ε)).map
        ((Scheme.Modules.pullback (baseChangeSnd c p)).map a.hom) ≫
      (leg c ε f B i p m h).hom =
    (leg c ε f A i p m h).hom ≫ (Scheme.Modules.pullback m).map b.hom := by
  have left := (sqIso (rigSection_baseChangeSnd c ε p)).hom.naturality a.hom
  have right := (τ p.val (f i).val m h).hom.naturality b.hom
  simp only [Functor.comp_map] at left right
  unfold leg
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ _) left).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine congrArg (_ ≫ ·) ?_
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom]
  rw [← Category.assoc, ← CategoryTheory.Functor.map_comp, ha,
    CategoryTheory.Functor.map_comp, Category.assoc]
  exact (congrArg (_ ≫ ·) right).trans (Category.assoc _ _ _).symm

private def step {S X Y : Scheme.{u}} {a : X ⟶ S} {b : Y ⟶ S}
    (D : ChosenPullback a b) (L : S.Modules) :=
  canonicalTransition a b D.p D.p₁ D.p₂ D.hp₁ D.hp₂ L

private abbrev transition (i j : ι) :=
  step (sqF c f i j) A.L

private theorem transitionIso (i j : ι) : IsIso (transition c ε f A i j) := by
  unfold transition step
  rw [canonicalTransition_eq_fourfold]
  infer_instance

private theorem transitionLeg (i j : ι) :
    (Scheme.Modules.pullback (rigSection c (strMap₁₂ (f i) (f j)) ε)).map
      (transition c ε f A i j) ≫
      (leg c ε f A j (pr₂ (f i) (f j)) (wT f i j) (pr₂_comp_eq_wT f i j)).hom =
      (leg c ε f A i (pr₁ (f i) (f j)) (wT f i j) rfl).hom :=
  canonical_pullback_native_leg_relation (fF c f) (fun k => (f k).val)
    (rigSection c t ε) (fun k => rigSection c (u k) ε)
    (fun k => rigSection_baseChangeSnd c ε (f k)) A.L (sqF c f i j).p (wT f i j)
    (rigSection c (strMap₁₂ (f i) (f j)) ε) i j (sqF c f i j).p₁ (sqF c f i j).p₂
    (pr₁ (f i) (f j)).val (pr₂ (f i) (f j)).val (sqF c f i j).hp₁ (sqF c f i j).hp₂
    rfl (pr₂_comp_eq_wT f i j) (rigSection_baseChangeSnd c ε (pr₁ (f i) (f j)))
    (rigSection_baseChangeSnd c ε (pr₂ (f i) (f j)))
    (rigSection_baseChangeSnd c ε (postComp (f i) (pr₁ (f i) (f j))))

private def CommutesAt {S X Y : Scheme.{u}} {a : X ⟶ S} {b : Y ⟶ S}
    (D : ChosenPullback a b) (L N : S.Modules)
    (x : (Scheme.Modules.pullback a).obj L ≅ (Scheme.Modules.pullback a).obj N)
    (y : (Scheme.Modules.pullback b).obj L ≅ (Scheme.Modules.pullback b).obj N) : Prop :=
  (Scheme.Modules.pullback D.p₁).map x.hom ≫ step D N =
    step D L ≫ (Scheme.Modules.pullback D.p₂).map y.hom

private theorem overlapAt (hH0 : sectionsBijective c)
    (b : (Scheme.Modules.pullback (rigSection c t ε)).obj A.L ≅
      (Scheme.Modules.pullback (rigSection c t ε)).obj B.L)
    (e : ∀ i, (Scheme.Modules.pullback (fF c f i)).obj A.L ≅
      (Scheme.Modules.pullback (fF c f i)).obj B.L)
    (he : ∀ i, (Scheme.Modules.pullback (rigSection c (u i) ε)).map (e i).hom ≫
        (alongSection c ε f B i).hom =
      (alongSection c ε f A i).hom ≫ (Scheme.Modules.pullback (f i).val).map b.hom)
    (i j : ι) : CommutesAt (sqF c f i j) A.L B.L (e i) (e j) := by
  unfold CommutesAt
  let p := pr₁ (f i) (f j)
  let q := pr₂ (f i) (f j)
  let z := strMap₁₂ (f i) (f j)
  have : IsIso (transition c ε f A i j) := transitionIso c ε f A i j
  have : IsIso (transition c ε f B i j) := transitionIso c ε f B i j
  refine hom_eq_of_map_rigSection_eq c ε z hH0
    ((A.isInvertible.pullback (fF c f i)).pullback (sqF c f i j).p₁)
    ((B.isInvertible.pullback (fF c f j)).pullback (sqF c f i j).p₂)
    ((B.pullbackAlong (f j)).pullbackAlong q).rigidified _ _
    (IsIso.comp_isIso' (Iso.isIso_hom ((Scheme.Modules.pullback (baseChangeSnd c p)).mapIso (e i)))
      (transitionIso c ε f B i j))
    (IsIso.comp_isIso' (transitionIso c ε f A i j)
      (Iso.isIso_hom ((Scheme.Modules.pullback (baseChangeSnd c q)).mapIso (e j)))) ?_
  apply (cancel_mono (leg c ε f B j q (wT f i j) (pr₂_comp_eq_wT f i j)).hom).mp
  rw [(Scheme.Modules.pullback (rigSection c z ε)).map_comp,
    (Scheme.Modules.pullback (rigSection c z ε)).map_comp, Category.assoc, transitionLeg,
    compareLeg c ε f A B i p _ rfl (e i) b (he i), Category.assoc,
    compareLeg c ε f A B j q _ (pr₂_comp_eq_wT f i j) (e j) b (he j),
    ← Category.assoc, transitionLeg]

private theorem liftCompatible {S : Scheme.{u}} {I : Type w} {X : I → Scheme.{u}}
    (g : ∀ i, X i ⟶ S) (sq : ∀ i j, ChosenPullback (g i) (g j))
    (sq₃ : ∀ i j k, ChosenPullback₃ (sq i j) (sq j k) (sq i k))
    (L N : S.Modules)
    (e : ∀ i, (Scheme.Modules.pullback (g i)).obj L ≅ (Scheme.Modules.pullback (g i)).obj N)
    (comm : ∀ i j, CommutesAt (sq i j) L N (e i) (e j)) :
    Nonempty ((MOD.toDescentData g).obj L ≅ (MOD.toDescentData g).obj N) := by
  unfold CommutesAt step at comm
  let comparison := DescentData'.descentDataEquivalence MOD sq sq₃
  refine ⟨comparison.fullyFaithfulInverse.preimageIso
    (X := (MOD.toDescentData g).obj L) (Y := (MOD.toDescentData g).obj N) ?_⟩
  exact DescentData'.isoMk (F := MOD) (sq := sq) (sq₃ := sq₃) e comm

theorem descentIsoOfLocal
    (hH0 : ∀ (A : Type u) [CommRing A] [Algebra R A],
      let : Algebra A
          Γ(Limits.pullback c (Scheme.TwoAffineOpenCover.specMap R A), ⊤) :=
        Scheme.TwoAffineOpenCover.algebraOfHom
        (Limits.pullback.snd c (Scheme.TwoAffineOpenCover.specMap R A)) ⊤
      Function.Bijective (algebraMap A
          Γ(Limits.pullback c (Scheme.TwoAffineOpenCover.specMap R A), ⊤)))
    {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)}
    {ι : Type w} {U : ι → Scheme.{u}} {u : ∀ i, U i ⟶ Spec (CommRingCat.of R)}
    (f : ∀ i, SchemeHomOver (u i) t)
    (M₁ M₂ : RigidifiedLineBundle c ε t)
    (h : ∀ i, Nonempty ((Scheme.Modules.pullback (fF c f i)).obj M₁.L ≅
      (Scheme.Modules.pullback (fF c f i)).obj M₂.L)) :
    Nonempty ((MOD.toDescentData (fun i => baseChangeSnd c (f i))).obj M₁.L ≅
      (MOD.toDescentData (fun i => baseChangeSnd c (f i))).obj M₂.L) := by
  let b := M₁.rigidified.some ≪≫ M₂.rigidified.some.symm
  have localChoice (i : ι) : ∃ a : (Scheme.Modules.pullback (fF c f i)).obj M₁.L ≅
      (Scheme.Modules.pullback (fF c f i)).obj M₂.L,
      (Scheme.Modules.pullback (rigSection c (u i) ε)).map a.hom ≫
        (alongSection c ε f M₂ i).hom =
      (alongSection c ε f M₁ i).hom ≫ (Scheme.Modules.pullback (f i).val).map b.hom := by
    obtain ⟨a, ha⟩ := exists_iso_map_rigSection_eq c ε (u i)
      (M₁.isInvertible.pullback _) (M₂.isInvertible.pullback _)
      (alongSection c ε f M₁ i ≪≫ (Scheme.Modules.pullback (f i).val).mapIso b)
      (alongSection c ε f M₂ i)
      ((Scheme.Modules.pullback (f i).val).mapIso M₂.rigidified.some ≪≫
        Scheme.Modules.pullbackUnitIso (f i).val) (h i)
    exact ⟨a, (Iso.eq_comp_inv _).mp ha⟩
  choose e he using localChoice
  exact liftCompatible (fF c f) (sqF c f) (sq₃F c f) M₁.L M₂.L e
    (overlapAt c ε f M₁ M₂ hH0 b e he)

end AlgebraicGeometry.RelPicard.RigidifiedDescent

open AlgebraicGeometry
namespace JacobianVarieties.Picard.Proofs.NativeDescentReflection

/-- Lift the two arrows of an actual descent isomorphism using the existing
invertible-sheaf hom descent theorem, then reflect both inverse equations. -/
theorem nonempty_iso_of_descent_iso
    {Y Y' : Scheme.{u}} (q : Y' ⟶ Y) [IsAffineHom q] [Flat q] [Surjective q]
    (L₁ L₂ : Y.Modules)
    (h₁ : Scheme.Modules.IsInvertible L₁) (h₂ : Scheme.Modules.IsInvertible L₂)
    (e : ((((Scheme.Modules.pseudofunctor.{u}).comp Bicategory.Adj.forget₁).toDescentData
      (fun _ : Unit => q)).obj L₁) ≅
      ((((Scheme.Modules.pseudofunctor.{u}).comp Bicategory.Adj.forget₁).toDescentData
        (fun _ : Unit => q)).obj L₂)) :
    Nonempty (L₁ ≅ L₂) := by
  let F : Y.Modules ⥤
      ((Scheme.Modules.pseudofunctor.{u}).comp Bicategory.Adj.forget₁).DescentData
        (fun _ : Unit => q) :=
    ((Scheme.Modules.pseudofunctor.{u}).comp Bicategory.Adj.forget₁).toDescentData
      (fun _ : Unit => q)
  have hbij (L M : Y.Modules)
      (hL : Scheme.Modules.IsInvertible L) (hM : Scheme.Modules.IsInvertible M) :
      Function.Bijective (F.map : (L ⟶ M) → (F.obj L ⟶ F.obj M)) :=
    Scheme.Modules.IsInvertible.toDescentData_map_bijective_of_isAffineHom_of_flat_of_surjective
      q L M hL hM
  obtain ⟨f, hf⟩ := (hbij L₁ L₂ h₁ h₂).2 e.hom
  obtain ⟨g, hg⟩ := (hbij L₂ L₁ h₂ h₁).2 e.inv
  refine ⟨⟨f, g, (hbij L₁ L₁ h₁ h₁).1 ?_, (hbij L₂ L₂ h₂ h₂).1 ?_⟩⟩
  · exact (F.map_comp f g).trans
      ((congrArg₂ (fun a b => a ≫ b) hf hg).trans
        (e.hom_inv_id.trans (F.map_id L₁).symm))
  · exact (F.map_comp g f).trans
      ((congrArg₂ (fun a b => a ≫ b) hg hf).trans
        (e.inv_hom_id.trans (F.map_id L₂).symm))

end JacobianVarieties.Picard.Proofs.NativeDescentReflection

namespace AlgebraicGeometry.RelPicard.RigidifiedLineBundle

open RigidifiedDescent

theorem nonempty_iso_of_pullback_of_isAffineHom_of_flat_of_surjective_of_bijective_sections
    (R : Type u) [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R))
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (hH0 : ∀ (A : Type u) [CommRing A] [Algebra R A],
      let : Algebra A
          Γ(Limits.pullback c (Scheme.TwoAffineOpenCover.specMap R A), ⊤) :=
        Scheme.TwoAffineOpenCover.algebraOfHom
        (Limits.pullback.snd c (Scheme.TwoAffineOpenCover.specMap R A)) ⊤
      Function.Bijective (algebraMap A
          Γ(Limits.pullback c (Scheme.TwoAffineOpenCover.specMap R A), ⊤)))
    {T T' : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (t' : T' ⟶ Spec (CommRingCat.of R))
    (π : SchemeHomOver t' t) [IsAffineHom π.val] [Flat π.val] [Surjective π.val]
    (M₁ M₂ : RigidifiedLineBundle c ε t)
    (h : Nonempty ((M₁.pullbackAlong π).L ≅ (M₂.pullbackAlong π).L)) :
    Nonempty (M₁.L ≅ M₂.L) := by
  have sq := (isPullback_baseChangeSnd_snd c π).flip
  have : IsAffineHom (baseChangeSnd c π) :=
    MorphismProperty.of_isPullback sq (inferInstance : IsAffineHom π.val)
  have : Flat (baseChangeSnd c π) :=
    MorphismProperty.of_isPullback sq (inferInstance : Flat π.val)
  have : Surjective (baseChangeSnd c π) :=
    MorphismProperty.of_isPullback sq (inferInstance : Surjective π.val)
  obtain ⟨E⟩ := descentIsoOfLocal c ε hH0 (U := fun _ : Unit => T') (u := fun _ => t')
    (fun _ => π) M₁ M₂ (fun _ => h)
  exact JacobianVarieties.Picard.Proofs.NativeDescentReflection.nonempty_iso_of_descent_iso
    (baseChangeSnd c π) M₁.L M₂.L M₁.isInvertible M₂.isInvertible E

end AlgebraicGeometry.RelPicard.RigidifiedLineBundle

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.SubPicCondition
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Nyll.SchemeTheory.Modules.Functoriality.IsoPullbackPullback

/-! # Algebraic equivalence via pairs of sections -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits NeronModelInfra Opposite

universe u

namespace AlgebraicGeometry.RelPicard

variable {R : Type u} [CommRing R] {C C' : Scheme.{u}}
  {c : C ⟶ Spec (.of R)} {c' : C' ⟶ Spec (.of R)}

/-- Relations on the identity test scheme, with both endpoints allowed to vary. -/
def JoinedByFamily (c : C ⟶ Spec (.of R)) (U V : (pullback c (𝟙 _)).Modules) : Prop :=
  ∃ (B : Scheme.{u}) (b : B ⟶ Spec (.of R)) (_ : LocallyOfFiniteType b)
    (_ : GeometricallyIntegral b) (F : (pullback c b).Modules) (_ : Scheme.Modules.IsInvertible F)
    (x y : SchemeHomOver (𝟙 _) b),
    Nonempty ((Scheme.Modules.pullback (baseChangeSnd c x)).obj F ≅ U) ∧
    Nonempty ((Scheme.Modules.pullback (baseChangeSnd c y)).obj F ≅ V)

theorem JoinedByFamily.rename {U V U' V' : (pullback c (𝟙 _)).Modules}
    (h : JoinedByFamily c U V) (i : U ≅ U') (j : V ≅ V') : JoinedByFamily c U' V' := by
  obtain ⟨B, b, ft, gi, F, inv, x, y, hx, hy⟩ := h
  exact ⟨B, b, ft, gi, F, inv, x, y, hx.map (· ≪≫ i), hy.map (· ≪≫ j)⟩

theorem JoinedByFamily.changeCurve {U V : (pullback c (𝟙 _)).Modules}
    (h : JoinedByFamily c U V) (f : C' ⟶ C) (hf : f ≫ c = c') :
    JoinedByFamily c' ((Scheme.Modules.pullback (curveChange f hf (𝟙 _))).obj U)
      ((Scheme.Modules.pullback (curveChange f hf (𝟙 _))).obj V) := by
  obtain ⟨B, b, ft, gi, F, inv, x, y, hx, hy⟩ := h
  let p := curveChange f hf b
  let q := curveChange f hf (𝟙 _)
  have transport (s : SchemeHomOver (𝟙 _) b) {W : (pullback c (𝟙 _)).Modules}
      (e : Nonempty ((Scheme.Modules.pullback (baseChangeSnd c s)).obj F ≅ W)) :
      Nonempty ((Scheme.Modules.pullback (baseChangeSnd c' s)).obj
        ((Scheme.Modules.pullback p).obj F) ≅ (Scheme.Modules.pullback q).obj W) :=
    e.map fun i => Stacks.Cech.pullbackSquareIso _ p q _
      (curveChange_baseChangeSnd f hf s).symm F ≪≫ (Scheme.Modules.pullback q).mapIso i
  exact ⟨B, b, ft, gi, _, inv.pullback p, x, y, transport x hx, transport y hy⟩

section Field

variable {k : Type u} [Field k] {A A' : Scheme.{u}}
  {a : A ⟶ Spec (.of k)} {a' : A' ⟶ Spec (.of k)} {L L' : A.Modules}

/-- Algebraic equivalence to the trivial line bundle. -/
def IsAlgEquivZero (a : A ⟶ Spec (.of k)) (L : A.Modules) : Prop :=
  JoinedByFamily a (SheafOfModules.unit (pullback a (𝟙 _)).ringCatSheaf)
    ((Scheme.Modules.pullback (pullback.fst a (𝟙 _))).obj L)

theorem IsAlgEquivZero.of_iso (e : L ≅ L') (hL : IsAlgEquivZero a L) : IsAlgEquivZero a L' :=
  JoinedByFamily.rename hL (Iso.refl _) ((Scheme.Modules.pullback _).mapIso e)

theorem IsAlgEquivZero.pullback (e : A' ⟶ A) (he : e ≫ a = a') (hL : IsAlgEquivZero a L) :
    IsAlgEquivZero a' ((Scheme.Modules.pullback e).obj L) :=
  (JoinedByFamily.changeCurve hL e he).rename (Scheme.Modules.pullbackUnitIso _)
    (Stacks.Cech.pullbackSquareIso _ _ _ _ (curveChange_to_curve e he (𝟙 _)) L)

theorem geometricallyIntegral_id_Spec (k : Type u) [Field k] :
    GeometricallyIntegral (𝟙 (Spec (.of k))) := by
  rw [geometricallyIntegral_iff]
  intro K _ s P u v sq
  exact IsIntegral.of_isIso (inv (sq.isoPullback.hom ≫ pullback.snd (𝟙 _) s))

theorem IsAlgEquivZero.of_trivial (a : A ⟶ Spec (.of k))
    (e : L ≅ SheafOfModules.unit A.ringCatSheaf) : IsAlgEquivZero a L := by
  let id : SchemeHomOver (𝟙 (Spec (.of k))) (𝟙 (Spec (.of k))) := ⟨𝟙 _, Category.id_comp _⟩
  let i := Scheme.Modules.pullbackUnitIso (baseChangeSnd a id)
  let j := (Scheme.Modules.pullback (pullback.fst a (𝟙 _))).mapIso e ≪≫
    Scheme.Modules.pullbackUnitIso _
  exact ⟨_, 𝟙 _, inferInstance, geometricallyIntegral_id_Spec k, _,
    Scheme.Modules.IsInvertible.unit _, id, id, ⟨i⟩, ⟨i ≪≫ j.symm⟩⟩

end Field

variable {ε : SchemeHomOver (𝟙 (Spec (.of R))) c} {T T' : Scheme.{u}}
  {t : T ⟶ Spec (.of R)} {t' : T' ⟶ Spec (.of R)}
  {M M' : RigidifiedLineBundle c ε t}

/-- Algebraic triviality on every geometric fibre. -/
def FibrewiseAlgEquivZero (M : RigidifiedLineBundle c ε t) : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] (s : Spec (.of k) ⟶ T),
    IsAlgEquivZero (fibreAt c t s) ((Scheme.Modules.pullback (pullback.fst
      (pullback.snd c t) s)).obj M.L)

theorem fibrewiseAlgEquivZero_unit (t : T ⟶ Spec (.of R)) :
    FibrewiseAlgEquivZero (RigidifiedLineBundle.unit (c := c) (ε := ε) t) :=
  fun _ _ _ _ => IsAlgEquivZero.of_trivial _ (Scheme.Modules.pullbackUnitIso _)

theorem FibrewiseAlgEquivZero.congr (h : Nonempty (M.L ≅ M'.L)) (hM : FibrewiseAlgEquivZero M) :
    FibrewiseAlgEquivZero M' := by
  obtain ⟨i⟩ := h
  exact fun k _ _ s => (hM k s).of_iso ((Scheme.Modules.pullback _).mapIso i)

theorem FibrewiseAlgEquivZero.pullback (ψ : SchemeHomOver t' t) (hM : FibrewiseAlgEquivZero M) :
    FibrewiseAlgEquivZero (M.pullbackAlong ψ) := by
  intro K _ _ s
  let u := pullback.fst (pullback.snd c t') s
  let g : Limits.pullback (pullback.snd c t') s ⟶ Limits.pullback (pullback.snd c t) (s ≫ ψ.val) :=
    pullback.lift (u ≫ baseChangeSnd c ψ) (fibreAt c t' s) (by
      rw [Category.assoc, baseChangeSnd_over_test, ← Category.assoc]
      exact (congrArg (· ≫ ψ.val) pullback.condition).trans (Category.assoc _ _ _))
  have eq : g ≫ fibreAt c t (s ≫ ψ.val) = fibreAt c t' s := pullback.lift_snd _ _ _
  exact ((hM K (s ≫ ψ.val)).pullback g eq).of_iso
    (Stacks.Cech.pullbackSquareIso (baseChangeSnd c ψ) _ u g (pullback.lift_fst _ _ _) M.L)

/-- Over a geometric point the fibre test applies to the original bundle,
by inverting the projection from the fibre over the identity. -/
theorem FibrewiseAlgEquivZero.overField {k : Type u} [Field k] [IsAlgClosed k]
    {s : Spec (.of k) ⟶ Spec (.of R)} {M : RigidifiedLineBundle c ε s}
    (h : FibrewiseAlgEquivZero M) : IsAlgEquivZero (pullback.snd c s) M.L := by
  let p := pullback.snd c s
  let e := asIso (pullback.fst p (𝟙 (Spec (.of k))))
  have over : e.inv ≫ fibreAt c s (𝟙 _) = p := by
    apply (cancel_epi e.hom).mp
    rw [e.hom_inv_id_assoc]
    exact ((pullback.condition (f := p) (g := 𝟙 _)).trans (Category.comp_id _)).symm
  have test := (h k (𝟙 _)).pullback e.inv over
  exact test.of_iso (Scheme.Modules.isoPullbackInvOfIso e (N := M.L) (Iso.refl _)).symm

/-- The Picard subfunctor of fibrewise algebraically trivial bundles. -/
def algEquivZeroCut (c : C ⟶ Spec (.of R)) (ε : SchemeHomOver (𝟙 _) c) : SubPicCondition c ε :=
  SubPicCondition.ofPredicate (fun _ N => FibrewiseAlgEquivZero N)
    (fun x => fibrewiseAlgEquivZero_unit x) (fun _ _ _ h hN => hN.congr h)
    (fun ψ _ hN => hN.pullback ψ)

end AlgebraicGeometry.RelPicard

end

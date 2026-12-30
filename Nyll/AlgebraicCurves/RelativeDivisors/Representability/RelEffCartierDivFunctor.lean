/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.RelEffCartierDiv
public import StacksFrontier.AlgebraicGeometry.Topologies.FpqcQuasicoherentReduction

/-! # Classification of relative divisors by evaluation -/

@[expose] public section

open CategoryTheory Opposite Stacks.Sites

universe u

namespace AlgebraicGeometry.RelEffCartierDiv

variable {𝒞 S : Scheme.{u}} (f : 𝒞 ⟶ S) (r : ℕ)

/-- The divisor functor on the slice, with the structure map already fixed. -/
noncomputable def sliceFunctor : (Over S)ᵒᵖ ⥤ Type u where
  obj T := RelEffCartierDiv f r T.unop.hom
  map φ := TypeCat.ofHom fun D => D.pullbackAlong φ.unop.left (Over.w φ.unop)
  map_id _ := ConcreteCategory.hom_ext _ _ fun D => D.pullbackAlong_id
  map_comp φ ψ := ConcreteCategory.hom_ext _ _ fun D =>
    (D.pullbackAlong_comp φ.unop.left (Over.w φ.unop) ψ.unop.left (Over.w ψ.unop)).symm

/-- A test section now includes its structure map to the base. -/
noncomputable def functor : Scheme.{u}ᵒᵖ ⥤ Type u := totalPresheaf (sliceFunctor f r)

@[simp] lemma functor_map_fst {T T' : Scheme.{u}ᵒᵖ} (φ : T ⟶ T') (D : (RelEffCartierDiv.functor
    f r).obj T) :
    ((RelEffCartierDiv.functor f r).map φ D).1 = φ.unop ≫ D.1 := rfl

lemma functor_map_snd {T T' : Scheme.{u}ᵒᵖ} (φ : T ⟶ T') (D : (RelEffCartierDiv.functor f r).obj
    T) :
    ((RelEffCartierDiv.functor f r).map φ D).2 = D.2.pullbackAlong φ.unop rfl := rfl

variable {f r}

lemma pullbackAlong_heq {T T' : Scheme.{u}} {g' : T' ⟶ S} (D : RelEffCartierDiv f r g')
    (φ : T ⟶ T') {g₁ g₂ : T ⟶ S} (h₁ : φ ≫ g' = g₁) (h₂ : φ ≫ g' = g₂) :
    HEq (D.pullbackAlong φ h₁) (D.pullbackAlong φ h₂) := by
  subst g₁
  subst g₂
  rfl

variable {Y : Scheme.{u}} {y : Y ⟶ S}

/-- Universality on a fixed fibre of the total presheaf. -/
def IsUniversal (Duniv : RelEffCartierDiv f r y) : Prop :=
  ∀ ⦃T : Scheme.{u}⦄ (g : T ⟶ S) (D : RelEffCartierDiv f r g),
    ∃! a : {φ : T ⟶ Y // φ ≫ y = g}, PullsBackOver Duniv a.val a.property D

/-- Evaluation at a parameter, retaining the induced structure map. -/
noncomputable def evaluateFamily (Duniv : RelEffCartierDiv f r y) {T : Scheme.{u}} (φ : T ⟶ Y) :
    Σ g : T ⟶ S, RelEffCartierDiv f r g :=
  (functor f r).map φ.op ⟨y, Duniv⟩

variable {Duniv : RelEffCartierDiv f r y}

/-- A fibre of evaluation consists precisely of the classifying arrows. -/
theorem evaluateFamily_eq_iff {T : Scheme.{u}} {g : T ⟶ S} {D : RelEffCartierDiv f r g}
    {φ : T ⟶ Y} :
    Duniv.evaluateFamily φ = ⟨g, D⟩ ↔ ∃ hφ : φ ≫ y = g, PullsBackOver Duniv φ hφ D := by
  constructor
  · intro eq
    have base : φ ≫ y = g := congrArg Sigma.fst eq
    subst g
    exact ⟨rfl, congrArg RelEffCartierDiv.I (eq_of_heq (Sigma.ext_iff.mp eq).2)⟩
  · rintro ⟨hφ, hD⟩
    exact (totalPresheafMap_mk (sliceFunctor f r) φ.op hφ Duniv).trans
      (congrArg (Sigma.mk g) hD.eq_pullbackAlong.symm)

/-- Universality is equivalent to pointwise bijectivity of evaluation on the total presheaf. -/
theorem isUniversal_iff_bijective :
    Duniv.IsUniversal ↔ ∀ T : Scheme.{u}, Function.Bijective (Duniv.evaluateFamily (T := T)) := by
  constructor
  · intro h T
    apply (Function.bijective_iff_existsUnique _).mpr
    rintro ⟨g, D⟩
    obtain ⟨a, ha, uniq⟩ := h g D
    refine ⟨a.val, evaluateFamily_eq_iff.mpr ⟨a.property, ha⟩, ?_⟩
    intro φ eq
    obtain ⟨hφ, hb⟩ := evaluateFamily_eq_iff.mp eq
    exact congrArg Subtype.val (uniq ⟨φ, hφ⟩ hb)
  · intro h T g D
    obtain ⟨φ, eq⟩ := (h T).surjective ⟨g, D⟩
    obtain ⟨hφ, hb⟩ := evaluateFamily_eq_iff.mp eq
    refine ⟨⟨φ, hφ⟩, hb, ?_⟩
    intro a ha
    exact Subtype.ext ((h T).injective
      ((evaluateFamily_eq_iff.mpr ⟨a.property, ha⟩).trans eq.symm))

/-- The inverse of evaluation selects the unique classifying arrow. -/
noncomputable def IsUniversal.homEquiv (hU : Duniv.IsUniversal) (T : Scheme.{u}) :
    (T ⟶ Y) ≃ Σ g : T ⟶ S, RelEffCartierDiv f r g :=
  Equiv.ofBijective Duniv.evaluateFamily (isUniversal_iff_bijective.mp hU T)

/-- Morphism classifying the given family. -/
noncomputable def IsUniversal.lift (hU : Duniv.IsUniversal) {T : Scheme.{u}} {g : T ⟶ S}
    (D : RelEffCartierDiv f r g) : T ⟶ Y := (hU.homEquiv T).symm ⟨g, D⟩

@[simp] lemma IsUniversal.homEquiv_apply (hU : Duniv.IsUniversal) {T : Scheme.{u}} (φ : T ⟶ Y) :
    hU.homEquiv T φ = ⟨φ ≫ y, Duniv.pullbackAlong φ rfl⟩ := rfl

@[simp] lemma IsUniversal.homEquiv_symm_apply (hU : Duniv.IsUniversal) {T : Scheme.{u}}
    (D : Σ g : T ⟶ S, RelEffCartierDiv f r g) : (hU.homEquiv T).symm D = hU.lift D.2 := rfl

@[reassoc (attr := simp)]
lemma IsUniversal.lift_comp (hU : Duniv.IsUniversal) {T : Scheme.{u}} {g : T ⟶ S}
    (D : RelEffCartierDiv f r g) : hU.lift D ≫ y = g :=
  congrArg Sigma.fst ((hU.homEquiv T).apply_symm_apply ⟨g, D⟩)

lemma IsUniversal.pullsBackOver_lift (hU : Duniv.IsUniversal) {T : Scheme.{u}} {g : T ⟶ S}
    (D : RelEffCartierDiv f r g) : PullsBackOver Duniv (hU.lift D) (hU.lift_comp D) D :=
  (evaluateFamily_eq_iff.mp (show Duniv.evaluateFamily (hU.lift D) = ⟨g, D⟩ from
    (hU.homEquiv T).apply_symm_apply ⟨g, D⟩)).choose_spec

lemma IsUniversal.pullbackAlong_lift (hU : Duniv.IsUniversal) {T : Scheme.{u}} {g : T ⟶ S}
    (D : RelEffCartierDiv f r g) : Duniv.pullbackAlong (hU.lift D) (hU.lift_comp D) = D :=
  RelEffCartierDiv.ext (hU.pullsBackOver_lift D)

lemma IsUniversal.eq_lift (hU : Duniv.IsUniversal) {T : Scheme.{u}} {g : T ⟶ S}
    {D : RelEffCartierDiv f r g} {φ : T ⟶ Y} (hφ : φ ≫ y = g) (h : PullsBackOver Duniv φ hφ D) :
    φ = hU.lift D :=
  (hU.homEquiv T).injective ((evaluateFamily_eq_iff.mpr ⟨hφ, h⟩).trans
    ((hU.homEquiv T).apply_symm_apply ⟨g, D⟩).symm)

@[simp] lemma IsUniversal.lift_pullbackAlong (hU : Duniv.IsUniversal) {T : Scheme.{u}}
    (φ : T ⟶ Y) : hU.lift (Duniv.pullbackAlong φ rfl) = φ :=
  (hU.homEquiv T).symm_apply_apply φ

lemma IsUniversal.hom_ext (hU : Duniv.IsUniversal) {T : Scheme.{u}} {φ ψ : T ⟶ Y}
    (hy : φ ≫ y = ψ ≫ y)
    (h : Duniv.I.comap (mapOnProdOver f φ rfl) = Duniv.I.comap (mapOnProdOver f ψ hy.symm)) :
    φ = ψ :=
  ((hU.homEquiv T).injective
    ((evaluateFamily_eq_iff (Duniv := Duniv) (φ := ψ) (D := Duniv.pullbackAlong φ rfl)).mpr
      ⟨hy.symm, h.symm⟩)).symm

theorem IsUniversal.of_iso {Y'' : Scheme.{u}} {y'' : Y'' ⟶ S} (hU : Duniv.IsUniversal) (e : Y'' ≅ Y)
    (he : e.hom ≫ y = y'') : (Duniv.pullbackAlong e.hom he).IsUniversal := by
  apply isUniversal_iff_bijective.mpr
  intro T
  have eq : (Duniv.pullbackAlong e.hom he).evaluateFamily (T := T) =
      Duniv.evaluateFamily ∘ (Iso.homCongr (Iso.refl T) e) := by
    subst y''
    funext φ
    simp only [Function.comp_apply, Iso.homCongr_apply, Iso.refl_inv, Category.id_comp]
    change (functor f r).map φ.op ((functor f r).map e.hom.op ⟨y, Duniv⟩) =
      (functor f r).map (φ ≫ e.hom).op ⟨y, Duniv⟩
    rw [op_comp, Functor.map_comp]
    rfl
  rw [eq]
  exact (isUniversal_iff_bijective.mp hU T).comp (Iso.homCongr (Iso.refl T) e).bijective

/-- Yoneda representation from evaluation. -/
noncomputable def IsUniversal.representableBy (hU : Duniv.IsUniversal) :
    (functor f r).RepresentableBy Y where
  homEquiv {T} := hU.homEquiv T
  homEquiv_comp {T T'} φ ψ := by
    change (functor f r).map (φ ≫ ψ).op ⟨y, Duniv⟩ =
      (functor f r).map φ.op ((functor f r).map ψ.op ⟨y, Duniv⟩)
    rw [op_comp, Functor.map_comp]
    rfl

theorem isUniversal_of_representableBy (e : (RelEffCartierDiv.functor f r).RepresentableBy Y) :
    (e.homEquiv (𝟙 Y)).2.IsUniversal := by
  apply isUniversal_iff_bijective.mpr
  intro T
  have eval : (e.homEquiv (𝟙 Y)).2.evaluateFamily (T := T) = (fun φ : T ⟶ Y => e.homEquiv φ) := by
    funext φ
    exact (e.homEquiv_comp φ (𝟙 Y)).symm.trans (congrArg e.homEquiv (Category.comp_id φ))
  rw [eval]
  exact (e.homEquiv (X := T)).bijective

variable (f r) in
theorem isRepresentable_functor_iff :
    (RelEffCartierDiv.functor f r).IsRepresentable ↔
      ∃ (Y : Scheme.{u}) (y : Y ⟶ S) (Duniv : RelEffCartierDiv f r y), Duniv.IsUniversal := by
  refine ⟨?_, ?_⟩
  · rintro ⟨W, ⟨repr⟩⟩
    exact ⟨W, (repr.homEquiv (𝟙 W)).1, (repr.homEquiv (𝟙 W)).2, isUniversal_of_representableBy repr⟩
  · rintro ⟨_, _, _, universal⟩
    exact universal.representableBy.isRepresentable

open Stacks.Hilbert in
/-- Translate representation in the slice into the universal property over the base scheme. -/
theorem isUniversal_of_hilbertFamily {𝒞 S : Scheme.{u}} {f : 𝒞 ⟶ S} {r : ℕ}
    {H : Over S} (rep : RepresentsHilbertFunctorOfRank (Over.mk f) H r) :
    ((hilbertEquiv f H.hom r).symm (rep.family (𝟙 H))).IsUniversal := by
  intro T g D
  let Z := hilbertEquiv f g r D
  let U := (hilbertEquiv f H.hom r).symm (rep.family (𝟙 H))
  have classify (a : Over.mk g ⟶ H) :
      PullsBackOver U a.left (Over.w a) D ↔ rep.family a = Z := by
    have nat := rep.naturality a (𝟙 H)
    rw [Category.comp_id] at nat
    constructor
    · intro h
      exact HilbertFamily.ext (nat.trans h)
    · intro h
      exact nat.symm.trans (congrArg HilbertFamily.ideal h)
  let a : Over.mk g ⟶ H := rep.family.symm Z
  refine ⟨⟨a.left, Over.w a⟩, (classify a).mpr (rep.family.apply_symm_apply Z), ?_⟩
  rintro ⟨φ, hφ⟩ hD
  let b : Over.mk g ⟶ H := Over.homMk φ hφ
  have eq : b = a :=
    rep.family.injective (((classify b).mp hD).trans (rep.family.apply_symm_apply Z).symm)
  exact Subtype.ext (congrArg (fun e : Over.mk g ⟶ H => e.left) eq)

end AlgebraicGeometry.RelEffCartierDiv

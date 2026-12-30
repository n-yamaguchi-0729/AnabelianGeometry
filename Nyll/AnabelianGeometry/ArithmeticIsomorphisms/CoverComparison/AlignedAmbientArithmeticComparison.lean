module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.OverQuotient.CoefficientProjection
public import Nyll.AnabelianGeometry.WeightFiltration.ArithmeticAlignedCoefficientEmbedding
public import Nyll.EtaleFundamentalGroups.GeometricFiber.SourceIsoConjugation

/-!
# A coefficient-linear path preserves the aligned arithmetic marking

The source isomorphism acts on the actual finite étale fibers. When its
coefficient map is linear, the paths from the original coefficient fiber
commute. The comparison therefore preserves each arithmetic label.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicGeometry

namespace AlgebraicGeometry.FiniteEtale

universe u

variable {Ω Λ : Type u} [Field Ω] [Field Λ] [IsSepClosed Ω] [IsSepClosed Λ]

omit [IsSepClosed Ω] in
private theorem fundamentalGroupHom_eqToIso_conj
    {X Y : Scheme.{u}} (f : X ⟶ Y) {x y : Spec (.of Ω) ⟶ X}
    (h : x = y) (g : Aut (fiber x)) :
    (eqToIso (congrArg (fun z => fiber (z ≫ f)) h)).conjAut
        (fundamentalGroupHom f x g) =
      fundamentalGroupHom f y ((eqToIso (congrArg fiber h)).conjAut g) := by
  subst y
  rfl

/-- The group homomorphism of a scheme map intertwines the paths arising
from the same source isomorphism and the corresponding target equalities. -/
theorem fundamentalGroupHom_source_path_conj
    {X Y : Scheme.{u}} (f : X ⟶ Y) (x : Spec (.of Ω) ⟶ X) (y : Spec (.of Λ) ⟶ X)
    (e : Spec (.of Λ) ≅ Spec (.of Ω)) (h : e.hom ≫ x = y)
    (hf : e.hom ≫ (x ≫ f) = y ≫ f) (g : Aut (fiber x)) :
    (fiberSourceIso (x ≫ f) e ≪≫ eqToIso (congrArg fiber hf)).conjAut
        (fundamentalGroupHom f x g) =
      fundamentalGroupHom f y ((fiberSourceIso x e ≪≫ eqToIso (congrArg fiber h)).conjAut g) := by
  let a := Category.assoc e.hom x f
  let c := eqToIso (congrArg fiber a)
  let d := eqToIso (congrArg fiber hf)
  let z := (fiberSourceIso x e).conjAut g
  let w := fundamentalGroupHom f (e.hom ≫ x) z
  have h₁ : c.conjAut w =
      (fiberSourceIso (x ≫ f) e).conjAut (fundamentalGroupHom f x g) :=
    fundamentalGroupHom_sourceIso x e f g
  have h₂ : c ≪≫ d = eqToIso (congrArg (fun q => fiber (q ≫ f)) h) :=
    eqToIso_trans (congrArg fiber a) (congrArg fiber hf)
  have h₃ := fundamentalGroupHom_eqToIso_conj f h z
  rw [Iso.trans_conjAut, Iso.trans_conjAut, ← h₁, ← Iso.trans_conjAut, h₂]
  exact h₃

private theorem eqToIso_hom_fiberPoint
    {S : Scheme.{u}} {s t : Spec (.of Ω) ⟶ S} (h : s = t)
    (A : FiniteEtale S) (z : (fiber s).obj A) :
    (fiberObjEquivHom t A ((eqToIso (congrArg fiber h)).hom.app A z)).left =
      (fiberObjEquivHom s A z).left := by
  subst t
  rfl

omit [IsSepClosed Ω] in
private theorem fiberIso_ext_on_point
    {S : Scheme.{u}} {s : Spec (.of Ω) ⟶ S} {t : Spec (.of Λ) ⟶ S}
    (e f : fiber s ≅ fiber t)
    (h : ∀ (A : FiniteEtale S) (v : (fiber s).obj A),
      (fiberObjEquivHom t A (e.hom.app A v)).left =
        (fiberObjEquivHom t A (f.hom.app A v)).left) : e = f := by
  apply Iso.ext
  apply NatTrans.ext
  funext A
  apply FintypeCat.hom_ext
  intro v
  apply (fiberObjEquivHom t A).injective
  apply Over.OverMorphism.ext
  exact h A v

private theorem functorIso_trans_apply
    {C : Type*} [Category C] {F G H : C ⥤ FintypeCat}
    (f : F ≅ G) (g : G ≅ H) (A : C) (v : F.obj A) :
    (f ≪≫ g).hom.app A v = g.hom.app A (f.hom.app A v) := rfl

private theorem fieldFiberExtensionIso_source_path_point
    (k κ : Type u) [Field k] [Field κ] [Algebra k κ] [IsSepClosed κ]
    [Algebra k Ω] [Algebra k Λ] [Algebra κ Ω] [Algebra κ Λ]
    [IsScalarTower k κ Ω] [IsScalarTower k κ Λ]
    (e : Spec (.of Λ) ≅ Spec (.of Ω)) (ha : e.hom ≫ ξ κ Ω = ξ κ Λ)
    (h : e.hom ≫ ξ k Ω = ξ k Λ) (A : FiniteEtale (Spec (.of k)))
    (v : (fiber (ξ k κ)).obj A) :
    (fiberObjEquivHom (ξ k Λ) A
      ((fieldFiberExtensionIso k κ Ω ≪≫ fiberSourceIso (ξ k Ω) e ≪≫
        eqToIso (congrArg fiber h)).hom.app A v)).left =
      (fiberObjEquivHom (ξ k Λ) A ((fieldFiberExtensionIso k κ Λ).hom.app A v)).left := by
  rw [functorIso_trans_apply, functorIso_trans_apply]
  let vΩ := (fieldFiberExtensionIso k κ Ω).hom.app A v
  have hΩ := fieldFiberExtensionIso_point k κ Ω A v
  have hΛ := fieldFiberExtensionIso_point k κ Λ A v
  have h₁ := eqToIso_hom_fiberPoint h A ((fiberSourceIso (ξ k Ω) e).hom.app A vΩ)
  have h₂ := fiberSourceIso_point (ξ k Ω) e A vΩ
  have h₃ := congrArg (e.hom ≫ ·) hΩ
  have h₄ := (Category.assoc e.hom (ξ κ Ω) (fiberObjEquivHom (ξ k κ) A v).left).symm
  have h₅ := congrArg (· ≫ (fiberObjEquivHom (ξ k κ) A v).left) ha
  exact h₁.trans (h₂.trans (h₃.trans (h₄.trans (h₅.trans hΛ.symm))))

omit [IsSepClosed Ω] [IsSepClosed Λ] in
private theorem specMap_algEquiv_comp_coefficient
    (κ : Type u) [Field κ] [Algebra κ Ω] [Algebra κ Λ] (a : Ω ≃ₐ[κ] Λ) :
    Spec.map (CommRingCat.ofHom a.toRingEquiv.toRingHom) ≫ ξ κ Ω = ξ κ Λ := by
  have h : a.toRingEquiv.toRingHom.comp (algebraMap κ Ω) = algebraMap κ Λ :=
    RingHom.ext a.commutes
  change Spec.map (CommRingCat.ofHom a.toRingEquiv.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap κ Ω)) = _
  rw [← Spec.map_comp]
  exact congrArg (fun q : κ →+* Λ => Spec.map (CommRingCat.ofHom q)) h

private theorem fieldFiberExtensionIso_comp_source_path_at_standard_points
    (k κ : Type u) [Field k] [Field κ] [Algebra k κ] [IsSepClosed κ]
    [Algebra k Ω] [Algebra k Λ] [Algebra κ Ω] [Algebra κ Λ]
    [IsScalarTower k κ Ω] [IsScalarTower k κ Λ]
    (a : Ω ≃ₐ[κ] Λ) (e : Spec (.of Λ) ≅ Spec (.of Ω))
    (he : e.hom = Spec.map (CommRingCat.ofHom a.toRingEquiv.toRingHom))
    (h : e.hom ≫ ξ k Ω = ξ k Λ) :
    fieldFiberExtensionIso k κ Ω ≪≫ fiberSourceIso (ξ k Ω) e ≪≫ eqToIso (congrArg fiber h) =
      fieldFiberExtensionIso k κ Λ := by
  have ha : e.hom ≫ ξ κ Ω = ξ κ Λ :=
    (congrArg (· ≫ ξ κ Ω) he).trans (specMap_algEquiv_comp_coefficient κ a)
  exact fiberIso_ext_on_point _ _ (fieldFiberExtensionIso_source_path_point k κ e ha h)

private theorem fieldFiberExtensionIso_comp_source_path
    (k κ : Type u) [Field k] [Field κ] [Algebra k κ] [IsSepClosed κ]
    [Algebra k Ω] [Algebra k Λ] [Algebra κ Ω] [Algebra κ Λ]
    [IsScalarTower k κ Ω] [IsScalarTower k κ Λ]
    (a : Ω ≃ₐ[κ] Λ) (e : Spec (.of Λ) ≅ Spec (.of Ω))
    (he : e.hom = Spec.map (CommRingCat.ofHom a.toRingEquiv.toRingHom))
    (z : Spec (.of Ω) ⟶ Spec (.of k)) (w : Spec (.of Λ) ⟶ Spec (.of k))
    (hz : z = ξ k Ω) (hw : w = ξ k Λ) (h : e.hom ≫ z = w) :
    (fieldFiberExtensionIso k κ Ω ≪≫ (eqToIso (congrArg fiber hz)).symm) ≪≫
        fiberSourceIso z e ≪≫ eqToIso (congrArg fiber h) =
      fieldFiberExtensionIso k κ Λ ≪≫ (eqToIso (congrArg fiber hw)).symm := by
  subst z
  subst w
  simpa only [eqToIso_refl, Iso.refl_symm, Iso.trans_refl] using
    fieldFiberExtensionIso_comp_source_path_at_standard_points k κ a e he h

private theorem source_path_comp_arithmetic_fiber_eq
    {C : Type*} [Category C] {A B D : C}
    (t : A ≅ D) (u : B ≅ D) (v : A ≅ B) (h : t.symm ≪≫ v = u.symm) :
    v ≪≫ u = t := by
  calc
    v ≪≫ u = (t ≪≫ t.symm) ≪≫ (v ≪≫ u) := by rw [Iso.self_symm_id, Iso.refl_trans]
    _ = t ≪≫ (t.symm ≪≫ v) ≪≫ u := by simp only [Iso.trans_assoc]
    _ = t ≪≫ u.symm ≪≫ u := congrArg (fun s => t ≪≫ s ≪≫ u) h
    _ = t := by rw [Iso.symm_self_id, Iso.trans_refl]

/-- A comparison coming from a coefficient-linear ambient equivalence
preserves the original arithmetic labels at aligned geometric points. -/
theorem arithmeticFundamentalGroupHom_aligned_source_path
    (k κ : Type u) [Field k] [Field κ] [Algebra k κ] [IsSepClosure k κ] [IsSepClosed κ]
    [Algebra k Ω] [Algebra k Λ] [Algebra κ Ω] [Algebra κ Λ]
    [IsScalarTower k κ Ω] [IsScalarTower k κ Λ]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
    (x : Spec (.of Ω) ⟶ X) (y : Spec (.of Λ) ⟶ X)
    (a : Ω ≃ₐ[κ] Λ)
    (h : Spec.map (CommRingCat.ofHom a.toRingEquiv.toRingHom) ≫ x = y)
    (hx : x ≫ f = ξ k Ω) (hy : y ≫ f = ξ k Λ)
    (hxAlign : fieldFiberExtensionIso k κ Ω ≪≫ (eqToIso (congrArg fiber hx)).symm =
      ((nonempty_fiber_iso (x ≫ f) (ξ k κ)).some).symm)
    (hyAlign : fieldFiberExtensionIso k κ Λ ≪≫ (eqToIso (congrArg fiber hy)).symm =
      ((nonempty_fiber_iso (y ≫ f) (ξ k κ)).some).symm)
    (g : Aut (fiber x)) :
    let e := Scheme.Spec.mapIso a.toRingEquiv.toCommRingCatIso.op
    let path := fiberSourceIso x e ≪≫ eqToIso (congrArg fiber h)
    arithmeticFundamentalGroupHom k κ f y (continuousConjAut path g) =
      arithmeticFundamentalGroupHom k κ f x g := by
  intro e path
  let t := (nonempty_fiber_iso (x ≫ f) (ξ k κ)).some
  let u := (nonempty_fiber_iso (y ≫ f) (ξ k κ)).some
  have hbase : e.hom ≫ (x ≫ f) = y ≫ f :=
    (Category.assoc e.hom x f).symm.trans (congrArg (· ≫ f) h)
  let v := fiberSourceIso (x ≫ f) e ≪≫ eqToIso (congrArg fiber hbase)
  have hv : t.symm ≪≫ v = u.symm := by
    change ((nonempty_fiber_iso (x ≫ f) (ξ k κ)).some).symm ≪≫ v =
      ((nonempty_fiber_iso (y ≫ f) (ξ k κ)).some).symm
    rw [← hxAlign, ← hyAlign]
    exact fieldFiberExtensionIso_comp_source_path k κ a e rfl (x ≫ f) (y ≫ f) hx hy hbase
  have hcomp : v ≪≫ u = t := source_path_comp_arithmetic_fiber_eq t u v hv
  have hmon : v.conjAut (fundamentalGroupHom f x g) =
      fundamentalGroupHom f y (path.conjAut g) :=
    fundamentalGroupHom_source_path_conj f x y e h hbase g
  let ε := toAutHomeo (fib k κ) (κ ≃ₐ[k] κ)
  change ε.symm (u.conjAut (fundamentalGroupHom f y (path.conjAut g))) =
    ε.symm (t.conjAut (fundamentalGroupHom f x g))
  apply congrArg ε.symm
  rw [← hmon, ← Iso.trans_conjAut, hcomp]

end AlgebraicGeometry.FiniteEtale

namespace AnabelianGeometry.ArithmeticIsomorphisms

open AlgebraicGeometry.FiniteEtale

universe u

/-- A coefficient-linear source comparison preserves the coefficient
projection before the two possibly different chosen arithmetic markings. -/
theorem coefficientProjection_source_path
    (k κ Ω Λ : Type u) [Field k] [Field κ] [Field Ω] [Field Λ]
    [Algebra k κ] [IsSepClosure k κ] [IsSepClosed κ] [IsSepClosed Ω] [IsSepClosed Λ]
    [Algebra k Ω] [Algebra k Λ] [Algebra κ Ω] [Algebra κ Λ]
    [IsScalarTower k κ Ω] [IsScalarTower k κ Λ]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
    (x : Spec (.of Ω) ⟶ X) (y : Spec (.of Λ) ⟶ X)
    (a : Ω ≃ₐ[κ] Λ)
    (h : Spec.map (CommRingCat.ofHom a.toRingEquiv.toRingHom) ≫ x = y)
    (hx : x ≫ f = ξ k Ω) (hy : y ≫ f = ξ k Λ) (g : Aut (fiber x)) :
    let e := Scheme.Spec.mapIso a.toRingEquiv.toCommRingCatIso.op
    let path := fiberSourceIso x e ≪≫ eqToIso (congrArg fiber h)
    coefficientProjection k κ Λ f y hy (continuousConjAut path g) =
      coefficientProjection k κ Ω f x hx g := by
  intro e path
  let t := coefficientFiberComparison k κ Ω f x hx
  let u := coefficientFiberComparison k κ Λ f y hy
  have hbase : e.hom ≫ (x ≫ f) = y ≫ f :=
    (Category.assoc e.hom x f).symm.trans (congrArg (· ≫ f) h)
  let v := fiberSourceIso (x ≫ f) e ≪≫ eqToIso (congrArg fiber hbase)
  have ht : t.symm = fieldFiberExtensionIso k κ Ω ≪≫
      (eqToIso (congrArg fiber hx)).symm := by
    change (eqToIso (congrArg fiber hx) ≪≫ (fieldFiberExtensionIso k κ Ω).symm).symm = _
    rw [Iso.trans_symm, Iso.symm_symm_eq]
  have hu : u.symm = fieldFiberExtensionIso k κ Λ ≪≫
      (eqToIso (congrArg fiber hy)).symm := by
    change (eqToIso (congrArg fiber hy) ≪≫ (fieldFiberExtensionIso k κ Λ).symm).symm = _
    rw [Iso.trans_symm, Iso.symm_symm_eq]
  have hv : t.symm ≪≫ v = u.symm := by
    rw [ht, hu]
    exact fieldFiberExtensionIso_comp_source_path k κ a e rfl (x ≫ f) (y ≫ f) hx hy hbase
  have hcomp : v ≪≫ u = t := source_path_comp_arithmetic_fiber_eq t u v hv
  have hmon : v.conjAut (fundamentalGroupHom f x g) =
      fundamentalGroupHom f y (path.conjAut g) :=
    fundamentalGroupHom_source_path_conj f x y e h hbase g
  let ε := suppliedGaloisEquivFundamentalGroup k κ
  change ε.symm (u.conjAut (fundamentalGroupHom f y (path.conjAut g))) =
    ε.symm (t.conjAut (fundamentalGroupHom f x g))
  apply congrArg ε.symm
  rw [← hmon, ← Iso.trans_conjAut, hcomp]

end AnabelianGeometry.ArithmeticIsomorphisms

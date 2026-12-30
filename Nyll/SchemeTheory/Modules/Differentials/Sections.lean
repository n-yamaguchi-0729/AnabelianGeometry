/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.CategoryTheory.Sites.LocallyInjective
public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.Topology.Sheaves.LocallySurjective
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
public import Mathlib.Tactic.Choose
public import Nyll.SchemeTheory.RingTheory.Differentials.Basic
public import Nyll.SchemeTheory.Modules.ExteriorPower.Det
public import Nyll.SchemeTheory.Modules.ExteriorPower.PresheafExteriorPower
public import Nyll.SchemeTheory.Modules.KaehlerDifferentials
public import Nyll.SchemeTheory.Modules.Sections.SectionsAlgebra

public import StacksFrontier.AlgebraicGeometry.Modules.BasisSectionExtension

/-! # Affine sections of differential forms

A presheaf with localized restrictions satisfies descent on principal covers.
Apply this local criterion to differentials, then to the exterior power of
their sheafification.
-/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

attribute [local instance] AlgebraicGeometry.Scheme.Hom.kaehlerPresheafModule

namespace AlgebraicGeometry.Scheme.PrincipalDescent

variable {X : Scheme.{u}} (P : X.PresheafOfModules)

/-- Restriction to the basic open defined by a section. -/
abbrev away {U : X.Opens} (a : Γ(X, U)) :=
  (P.map (homOfLE (X.basicOpen_le a)).op).hom

/-- Test localization only on the principal basis of each affine open. -/
def Localizes : Prop :=
  ∀ {U : X.Opens}, IsAffineOpen U → ∀ a : Γ(X, U),
    IsLocalizedModule (Submonoid.powers a) (away P a)

private abbrev target {U : X.Opens} (a : Γ(X, U)) :=
  (ModuleCat.restrictScalars (X.presheaf.map (homOfLE (X.basicOpen_le a)).op).hom).obj
    (P.obj (op (X.basicOpen a)))

private def overlap {U : X.Opens} {a b : Γ(X, U)} (i : X.basicOpen b ≤ X.basicOpen a) :
    target P a →ₗ[Γ(X, U)] target P b where
  toFun x := (P.map (homOfLE i).op).hom x
  map_add' := fun x y => map_add (P.map (homOfLE i).op).hom x y
  map_smul' r x := by
    refine (P.map_smul (homOfLE i).op (X.presheaf.map (homOfLE (X.basicOpen_le a)).op r) x).trans ?_
    have e : (homOfLE (X.basicOpen_le a)).op ≫ (homOfLE i).op =
        (homOfLE (X.basicOpen_le b)).op := rfl
    have rings := (X.presheaf.map_comp (homOfLE (X.basicOpen_le a)).op (homOfLE i).op).symm.trans
      (congrArg X.presheaf.map e)
    exact congrArg (fun g : Γ(X, U) ⟶ Γ(X, X.basicOpen b) =>
      g.hom r • (show P.obj (op (X.basicOpen b)) from (P.map (homOfLE i).op).hom x)) rings

private theorem compose {U : X.Opens} {a b : Γ(X, U)} (i : X.basicOpen b ≤ X.basicOpen a) :
    (overlap P i).comp (away P a) = away P b :=
  LinearMap.ext fun x =>
    (P.map_comp_apply (homOfLE (X.basicOpen_le a)).op (homOfLE i).op x).symm

private abbrev left {U : X.Opens} (a b : Γ(X, U)) : X.basicOpen (a * b) ≤ X.basicOpen a :=
  (X.basicOpen_mul a b).le.trans inf_le_left

private abbrev right {U : X.Opens} (a b : Γ(X, U)) : X.basicOpen (a * b) ≤ X.basicOpen b :=
  (X.basicOpen_mul a b).le.trans inf_le_right

private theorem glue (loc : Localizes P) {U : X.Opens} (aff : IsAffineOpen U)
    {I : Type u} [Finite I] (a : I → Γ(X, U)) (span : Ideal.span (Set.range a) = ⊤)
    (s : ∀ i, target P (a i))
    (eq : ∀ i j, overlap P (left (a i) (a j)) (s i) = overlap P (right (a i) (a j)) (s j)) :
    ∃! x : P.obj (op U), ∀ i, away P (a i) x = s i := by
  have : ∀ g : Γ(X, U), IsLocalizedModule (Submonoid.powers g) (away P g) := loc aff
  exact IsLocalizedModule.existsUnique_forall_eq_of_span_range_eq_top a span
    (fun i => away P (a i)) (fun i j => away P (a i * a j))
    (fun i j => overlap P (left (a i) (a j))) (fun i j => overlap P (right (a i) (a j)))
    (fun i j => compose P (left (a i) (a j))) (fun i j => compose P (right (a i) (a j))) s eq

private theorem refineCover {U : X.Opens} (aff : IsAffineOpen U) (B : Γ(X, U) → Prop)
    (basis : ∀ x ∈ U, ∃ a : Γ(X, U), x ∈ X.basicOpen a ∧ B a) :
    ∃ I : Finset U, ∃ a : I → Γ(X, U), Ideal.span (Set.range a) = ⊤ ∧
      U ≤ ⨆ i, X.basicOpen (a i) ∧ ∀ i, B (a i) := by
  choose f mem prop using fun x : U => basis x x.property
  obtain ⟨I, cover⟩ := aff.isCompact.elim_finite_subcover
    (fun x : U => (X.basicOpen (f x) : Set X)) (fun x => (X.basicOpen (f x)).is_open')
    (fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, mem ⟨x, hx⟩⟩)
  let a := fun i : I => f i
  have covers : U ≤ ⨆ i, X.basicOpen (a i) := by
    intro x hx
    obtain ⟨y, h⟩ := Set.mem_iUnion.mp (cover hx)
    obtain ⟨hy, hxy⟩ := Set.mem_iUnion.mp h
    exact Opens.mem_iSup.mpr ⟨⟨y, hy⟩, hxy⟩
  refine ⟨I, a, aff.iSup_basicOpen_eq_self_iff.mp ?_, covers, fun i => prop i.val⟩
  refine le_antisymm (iSup_le fun i => X.basicOpen_le _) (covers.trans ?_)
  exact iSup_le fun i => le_iSup (fun b : Set.range a => X.basicOpen b.val) ⟨a i, i, rfl⟩

/-- The unit of module sheafification at the given presheaf. -/
abbrev η := (SheafOfModules.sheafifyAdj X.sheaf.obj X.ringCatSheaf.property).unit.app P

private theorem separated (loc : Localizes P) {U : X.Opens} (aff : IsAffineOpen U) :
    Function.Injective ((η P).app (op U)).hom := by
  intro s t eq
  let m := CategoryTheory.toSheafify (Opens.grothendieckTopology X) P.presheaf
  have localEq := Presheaf.equalizerSieve_mem (Opens.grothendieckTopology X) m (X := op U)
    (show P.presheaf.obj (op U) from s) (show P.presheaf.obj (op U) from t) eq
  obtain ⟨I, a, span, _, agree⟩ := refineCover aff (fun g => away P g s = away P g t) (by
    intro x hx
    obtain ⟨V, j, e, hxV⟩ := localEq x hx
    obtain ⟨g, i, mem⟩ := aff.exists_basicOpen_le ⟨x, hxV⟩ hx
    refine ⟨g, mem, ?_⟩
    have h : P.map j.op s = P.map j.op t := e
    exact (P.map_comp_apply j.op (homOfLE i).op s).trans
      ((congrArg (P.map (homOfLE i).op) h).trans (P.map_comp_apply j.op (homOfLE i).op t).symm))
  have uniq := glue P loc aff a span (fun i => away P (a i) t) (by
    intro i j
    exact (LinearMap.congr_fun (compose P (left (a i) (a j))) t).trans
      (LinearMap.congr_fun (compose P (right (a i) (a j))) t).symm)
  exact uniq.unique agree (fun _ => rfl)

private abbrev sh := (Scheme.Modules.sheafify X).obj P

private theorem convertRes {U V : X.Opens} (i : V ≤ U) (s : P.obj (op U)) :
    ((η P).app (op V)).hom ((P.map (homOfLE i).op).hom s) =
      (sh P).presheaf.map (homOfLE i).op (((η P).app (op U)).hom s) :=
  PresheafOfModules.naturality_apply (η P) (homOfLE i).op s

/-- Sheafification changes no affine sections if restrictions are localizations. -/
theorem comparison (loc : Localizes P) {U : X.Opens} (aff : IsAffineOpen U) :
    Function.Bijective ((η P).app (op U)).hom := by
  refine ⟨separated P loc aff, ?_⟩
  intro c
  let m := CategoryTheory.toSheafify (Opens.grothendieckTopology X) P.presheaf
  have lift : TopCat.Presheaf.IsLocallySurjective m :=
    (inferInstance : CategoryTheory.Presheaf.IsLocallySurjective (Opens.grothendieckTopology X) m)
  obtain ⟨I, a, span, cover, data⟩ := refineCover aff
    (fun g => ∃ z : P.obj (op (X.basicOpen g)), ((η P).app (op (X.basicOpen g))).hom z =
      (sh P).presheaf.map (homOfLE (X.basicOpen_le g)).op c) (by
        intro x hx
        obtain ⟨V, j, ⟨v, hv⟩, hV⟩ := (TopCat.Presheaf.isLocallySurjective_iff m).mp lift U c x hx
        obtain ⟨g, i, mem⟩ := aff.exists_basicOpen_le ⟨x, hV⟩ hx
        refine ⟨g, mem, (P.map (homOfLE i).op).hom v, ?_⟩
        have e : ((η P).app (op V)).hom v = (sh P).presheaf.map (homOfLE j).op c := hv
        erw [convertRes, e]
        exact Stacks.Modules.res_comp (sh P) _ _ _ c)
  choose z hz using data
  obtain ⟨w, hw, _⟩ := glue P loc aff a span z (by
    intro i j
    apply separated P loc (aff.basicOpen (a i * a j))
    refine (convertRes P (left (a i) (a j)) (z i)).trans
      (Eq.trans ?_ (convertRes P (right (a i) (a j)) (z j)).symm)
    rw [hz, hz]
    let inc := homOfLE (X.basicOpen_le (a i * a j))
    exact (Stacks.Modules.res_comp (sh P) (homOfLE (left (a i) (a j)))
      (homOfLE (X.basicOpen_le (a i))) inc c).trans
      (Stacks.Modules.res_comp (sh P) (homOfLE (right (a i) (a j)))
        (homOfLE (X.basicOpen_le (a j))) inc c).symm)
  refine ⟨w, ?_⟩
  refine TopCat.Sheaf.eq_of_locally_eq' (⟨(sh P).presheaf, (sh P).isSheaf⟩ : TopCat.Sheaf Ab X)
    (fun i => X.basicOpen (a i)) U (fun i => homOfLE (X.basicOpen_le (a i))) cover _ _ ?_
  intro i
  exact (convertRes P (X.basicOpen_le (a i)) w).symm.trans
    ((congrArg ((η P).app (op (X.basicOpen (a i)))).hom (hw i)).trans (hz i))

/-- Localization survives passage to the underlying presheaf of the sheafification. -/
theorem localizes_sheaf (loc : Localizes P) :
    Localizes ((Scheme.Modules.sheafify X).obj P).val := by
  intro U aff a
  let j := (homOfLE (X.basicOpen_le a)).op
  let e := (ModuleCat.restrictScalars (X.presheaf.map j).hom).map
    ((η P).app (op (X.basicOpen a)))
  have he : Function.Bijective e.hom := comparison P loc (aff.basicOpen a)
  apply (IsLocalizedModule.comp_iff_of_bijective_right (Submonoid.powers a)
    ((η P).app (op U)).hom (comparison P loc aff)).mp
  have eq : (away (sh P).val a).comp ((η P).app (op U)).hom = e.hom.comp (away P a) :=
    LinearMap.ext fun x => (convertRes P (X.basicOpen_le a) x).symm
  erw [eq]
  exact (IsLocalizedModule.comp_iff_of_bijective_left _ e.hom he).mpr (loc aff a)

/-- Principal restriction on the exterior presheaf is determined by the pure wedges. -/
theorem localizes_exterior (loc : Localizes P) (d : ℕ) :
    Localizes ((Scheme.Modules.presheafExteriorPower X d).obj P) := by
  intro U aff a
  let V := X.basicOpen a
  let j := (homOfLE (X.basicOpen_le a)).op
  let Q := (Scheme.Modules.presheafExteriorPower X d).obj P
  have : IsLocalization.Away a Γ(X, V) := aff.isLocalization_basicOpen a
  let : Module Γ(X, U) (P.obj (op V)) := Module.compHom _ (X.presheaf.map j).hom
  have tower : IsScalarTower Γ(X, U) Γ(X, V) (P.obj (op V)) :=
    IsScalarTower.of_compHom Γ(X, U) Γ(X, V) (P.obj (op V))
  let cast : target Q a →ₗ[Γ(X, U)] ⋀[Γ(X, V)]^d (P.obj (op V)) :=
    { toFun := fun x => x
      map_add' := fun _ _ => rfl
      map_smul' := fun r x => algebraMap_smul Γ(X, V) r (show ⋀[Γ(X, V)]^d (P.obj (op V)) from x) }
  have hcast : Function.Bijective cast := Function.bijective_id
  have hloc : IsLocalizedModule (Submonoid.powers a) (away P a) := loc aff a
  apply (IsLocalizedModule.comp_iff_of_bijective_left _ cast hcast).mp
  exact @IsLocalizedModule.of_forall_apply_iotaMulti_eq Γ(X, U) _ (Submonoid.powers a)
    Γ(X, V) _ _ _ (P.obj (op U)) _ _ (P.obj (op V)) _ _ _ tower (away P a) hloc d
    (cast.comp (away Q a))
    (PresheafOfModules.exteriorPower_map_ιMulti d P j)

end AlgebraicGeometry.Scheme.PrincipalDescent

open AlgebraicGeometry.Scheme.PrincipalDescent

namespace AlgebraicGeometry.Scheme.Hom

variable {A : Type u} [CommRing A] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of A))

theorem kaehler_localizes : Localizes f.kaehlerPresheaf := by
  intro U aff a
  let V := X.basicOpen a
  let : Algebra A Γ(X, U) := f.sectionsAlgebra U
  let : Algebra A Γ(X, V) := f.sectionsAlgebra V
  have : IsScalarTower A Γ(X, U) Γ(X, V) := by
    apply IsScalarTower.of_algebraMap_eq
    intro r
    exact (congrArg (fun g : CommRingCat.of A ⟶ Γ(X, V) => g.hom r)
      (f.sectionsRingMap_comp_map (homOfLE (X.basicOpen_le a)).op)).symm
  have : IsLocalization.Away a Γ(X, V) := aff.isLocalization_basicOpen a
  exact KaehlerDifferential.isLocalizedModule_map A Γ(X, U) Γ(X, V) (Submonoid.powers a)

theorem kaehlerToSections_bijective_of_isAffineOpen {U : X.Opens} (hU : IsAffineOpen U) :
    Function.Bijective (f.kaehlerToSections U) :=
  comparison f.kaehlerPresheaf f.kaehler_localizes hU

theorem topToSections_bijective_of_isAffineOpen (d : ℕ) {U : X.Opens} (hU : IsAffineOpen U) :
    Function.Bijective (f.topToSections d U) := by
  let e := LinearEquiv.ofBijective (f.kaehlerToSectionsₗ U)
    (f.kaehlerToSections_bijective_of_isAffineOpen hU)
  let E := LinearEquiv.ofLinearMap (re₁₂ := inferInstance) (re₂₁ := inferInstance)
    (exteriorPower.map d e.toLinearMap)
    (exteriorPower.map d e.symm.toLinearMap)
    (by rw [← exteriorPower.map_comp, LinearEquiv.comp_symm, exteriorPower.map_id])
    (by rw [← exteriorPower.map_comp, LinearEquiv.symm_comp, exteriorPower.map_id])
  have loc : Localizes f.kaehler.val := localizes_sheaf f.kaehlerPresheaf f.kaehler_localizes
  exact (comparison _ (localizes_exterior f.kaehler.val loc d) hU).comp E.bijective

end AlgebraicGeometry.Scheme.Hom

namespace AbelianVarieties.NOSProofs

variable {A : Type u} [CommRing A] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of A))

namespace AffineDifferentialSections.KaehlerSections

/-- Restriction of presheaf differentials. -/
abbrev pmap {W W' : X.Opens} (i : W' ≤ W) (s : f.kaehlerPresheaf.obj (op W)) :
    f.kaehlerPresheaf.obj (op W') :=
  (f.kaehlerPresheaf.map (homOfLE i).op).hom s

/-- Restriction of sections of the sheaf of differentials. -/
abbrev res {W' W : X.Opens} (i : W' ≤ W) (s : Γ(f.kaehler, W)) : Γ(f.kaehler, W') :=
  f.kaehler.presheaf.map (homOfLE i).op s

lemma res_toSh {W' W : X.Opens} (i : W' ≤ W) (w : f.kaehlerPresheaf.obj (op W)) :
    res f i (f.kaehlerToSections W w) = f.kaehlerToSections W' (pmap f i w) :=
  (PresheafOfModules.naturality_apply (η f.kaehlerPresheaf) (homOfLE i).op w).symm

end AffineDifferentialSections.KaehlerSections

namespace AffineExteriorSections.ExteriorSections

open AffineDifferentialSections.KaehlerSections

variable (d : ℕ)

/-- Exterior products of sections of the sheaf of differentials. -/
abbrev pre := (Scheme.Modules.presheafExteriorPower X d).obj f.kaehler.val

/-- Exterior products of presheaf differentials. -/
abbrev preK := f.topPresheaf d

/-- The comparison from exterior products of sections to sections of top forms. -/
def unitD (W : X.Opens) : (⋀[Γ(X, W)]^d Γ(f.kaehler, W)) → Γ(f.topDifferentials d, W) :=
  Scheme.Modules.exteriorToSections d f.kaehler W

lemma unitD_add (W : X.Opens) (w w' : ⋀[Γ(X, W)]^d Γ(f.kaehler, W)) :
    unitD f d W (w + w') = unitD f d W w + unitD f d W w' :=
  map_add (Scheme.Modules.exteriorToSections d f.kaehler W) w w'

lemma unitD_smul (W : X.Opens) (r : Γ(X, W)) (w : ⋀[Γ(X, W)]^d Γ(f.kaehler, W)) :
    unitD f d W (r • w) = r • unitD f d W w :=
  map_smul (Scheme.Modules.exteriorToSections d f.kaehler W) r w

lemma topToSections_eq (W : X.Opens) (s : ⋀[Γ(X, W)]^d (f.kaehlerPresheaf.obj (op W))) :
    f.topToSections d W s = unitD f d W (exteriorPower.map d (f.kaehlerToSectionsₗ W) s) :=
  rfl

/-- Restriction of sections of top forms. -/
abbrev resD {W' W : X.Opens} (h : W' ≤ W) (s : Γ(f.topDifferentials d, W)) :
      Γ(f.topDifferentials d, W') :=
    (f.topDifferentials d).presheaf.map (homOfLE h).op s

/-- Restriction on exterior powers of presheaf differentials. -/
abbrev emap {W W' : X.Opens} (h : W' ≤ W) (s : ⋀[Γ(X, W)]^d (f.kaehlerPresheaf.obj (op W))) :
    ⋀[Γ(X, W')]^d (f.kaehlerPresheaf.obj (op W')) :=
  PresheafOfModules.ExteriorPower.mapₗ d f.kaehlerPresheaf (homOfLE h).op s

lemma emap_ιMulti {W W' : X.Opens} (h : W' ≤ W) (m : Fin d →
  (f.kaehlerPresheaf.obj (op W) : Type u)) :
    emap f d h (exteriorPower.ιMulti _ d m) = exteriorPower.ιMulti _ d (fun k => pmap f h (m k)) :=
  PresheafOfModules.ExteriorPower.mapₗ_ιMulti d f.kaehlerPresheaf (homOfLE h).op m

lemma emap_smul {W W' : X.Opens} (h : W' ≤ W) (r : Γ(X, W)) (s : ⋀[Γ(X, W)]^d
    (f.kaehlerPresheaf.obj (op W))) :
    emap f d h (r • s) = X.presheaf.map (homOfLE h).op r • emap f d h s :=
  PresheafOfModules.ExteriorPower.mapₗ_smul d f.kaehlerPresheaf (homOfLE h).op r s

lemma resD_top {W W' : X.Opens} (h : W' ≤ W) (s : ⋀[Γ(X, W)]^d (f.kaehlerPresheaf.obj (op W))) :
    resD f d h (f.topToSections d W s) = f.topToSections d W' (emap f d h s) := by
  let cmp : preK f d ⟶ (f.topDifferentials d).val :=
    PresheafOfModules.exteriorPowerMap (R := X.sheaf.obj) d (η f.kaehlerPresheaf) ≫ η (pre f d)
  exact (PresheafOfModules.naturality_apply cmp (homOfLE h).op
    (show (preK f d).obj (op W) from s)).symm

end AffineExteriorSections.ExteriorSections
end AbelianVarieties.NOSProofs

end

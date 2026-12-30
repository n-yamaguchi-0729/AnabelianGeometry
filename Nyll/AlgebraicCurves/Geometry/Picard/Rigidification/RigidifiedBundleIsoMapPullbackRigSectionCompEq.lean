/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.SchemeTheory.Modules.Invertible.UnitAutomorphisms
public import StacksFrontier.AlgebraicGeometry.Perfect.SupportClosedSubset.FractionClassMap

/-! # Normalizing a line bundle isomorphism at the section -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules NeronModelInfra

namespace AlgebraicGeometry.GeneralizedJacobian.Scalars

/-- Multiplication by global functions, as actual sheaf endomorphisms. -/
def scalarEndHom {X : Scheme.{u}} (M : X.Modules) : Γ(X, ⊤) →* End M where
  toFun s := End.of (Stacks.Perfect.FractionClass.smulHom s M)
  map_one' := End.ext (Stacks.Perfect.FractionClass.smulHom_one M)
  map_mul' s t := End.ext ((Stacks.Perfect.FractionClass.smulHom_mul s t M).trans
    (Stacks.Perfect.FractionClass.smulHom_naturality s _))

end AlgebraicGeometry.GeneralizedJacobian.Scalars

namespace AlgebraicCurves.Geometry.Picard.Proofs
namespace RigidifiedLineBundle_exists_iso_map_pullback_rigSection_comp_eq
namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}}

/-- The tensor unit of the module category. -/
abbrev unitModule (X : Scheme.{u}) := 𝟙_ X.Modules

/-- Section of the unit module corresponding to one. -/
def unitOne (U : X.Opens) : Γ(unitModule X, U) := (1 : Γ(X, U))

/-- View a unit module section as a regular function. -/
def toΓ {U : X.Opens} (x : Γ(unitModule X, U)) : Γ(X, U) := x

/-- Restrict a global section to an open. -/
abbrev resTop (s : Γ(X, ⊤)) (U : X.Opens) : Γ(X, U) :=
  X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op s

@[scoped simp] theorem resTop_top (s : Γ(X, ⊤)) : resTop s ⊤ = s := by
  unfold resTop
  rw [Subsingleton.elim (homOfLE (le_top : (⊤ : X.Opens) ≤ ⊤)) (𝟙 _),
    op_id, CategoryTheory.Functor.map_id, CategoryTheory.id_apply]

export Stacks.Perfect.FractionClass (smulHom smulHom_one)

/-- A global unit acts through the units of the endomorphism monoid. -/
def smulIso (s : Γ(X, ⊤)ˣ) (M : X.Modules) : M ≅ M :=
  (Aut.unitsEndEquivAut M (Units.map
    (_root_.AlgebraicGeometry.GeneralizedJacobian.Scalars.scalarEndHom M) s)).asIso

/-- Move a scalar through the adjunction, using the pushforward formula on its mate. -/
theorem pullback_map_smulHom (f : X ⟶ Y) (s : Γ(Y, ⊤)) (M : Y.Modules) :
    (Scheme.Modules.pullback f).map (smulHom s M) =
      smulHom (f.appTop s) ((Scheme.Modules.pullback f).obj M) := by
  let adj := pullbackPushforwardAdjunction f
  let N := (Scheme.Modules.pullback f).obj M
  apply (adj.homEquiv M N).injective
  let a := smulHom s M
  let b := smulHom (f.appTop s) N
  calc
    _ = adj.homEquiv M N ((Scheme.Modules.pullback f).map a ≫ 𝟙 N) :=
      congrArg (adj.homEquiv M N) (Category.comp_id _).symm
    _ = a ≫ adj.homEquiv M N (𝟙 N) := adj.homEquiv_naturality_left a (𝟙 N)
    _ = adj.homEquiv M N (𝟙 N) ≫ smulHom s ((Scheme.Modules.pushforward f).obj N) :=
      Stacks.Perfect.FractionClass.smulHom_naturality s _
    _ = adj.homEquiv M N (𝟙 N) ≫ (Scheme.Modules.pushforward f).map b :=
      congrArg (adj.homEquiv M N (𝟙 N) ≫ ·)
        (Stacks.Perfect.FractionClass.smulHom_pushforward f N s)
    _ = adj.homEquiv M N (𝟙 N ≫ b) := (adj.homEquiv_naturality_right (𝟙 N) b).symm
    _ = _ := congrArg (adj.homEquiv M N) (Category.id_comp b)

theorem pullback_mapIso_smulIso (f : X ⟶ Y) (s : Γ(Y, ⊤)ˣ) (M : Y.Modules) :
    (Scheme.Modules.pullback f).mapIso (smulIso s M) =
      smulIso (Units.map f.appTop.hom.toMonoidHom s) ((Scheme.Modules.pullback f).obj M) :=
  Iso.ext (pullback_map_smulHom f s M)

theorem appTop_appTop_of_comp_eq_id {T P : Scheme.{u}} (e : T ⟶ P) (p : P ⟶ T)
    (h : e ≫ p = 𝟙 T) (d : Γ(T, ⊤)) : e.appTop (p.appTop d) = d := by
  have top := congrArg (fun q : T ⟶ T => q.appTop) h
  rw [Scheme.Hom.comp_appTop, Scheme.Hom.id_appTop] at top
  exact ConcreteCategory.congr_hom top d

/-- Express the difference of two frames as a scalar on their common domain. -/
theorem frameCorrection {M : X.Modules} (a b : M ≅ unitModule X) :
    ∃ u : Γ(X, ⊤)ˣ, smulHom u.val M ≫ b.hom = a.hom := by
  let δ := Aut.of (b.symm ≪≫ a)
  let u := unitAutEquivUnits X δ
  have coord : Aut.of (smulIso u (unitModule X)) = δ := by
    apply (unitAutEquivUnits X).injective
    apply Units.ext
    change resTop u.val ⊤ * (1 : Γ(X, ⊤)) = u.val
    rw [resTop_top, mul_one]
  have endomorphism := congrArg (fun d : Aut (unitModule X) => d.asIso.hom) coord
  change smulHom u.val (unitModule X) = b.inv ≫ a.hom at endomorphism
  exact ⟨u, (Stacks.Perfect.FractionClass.smulHom_naturality u.val b.hom).trans
    ((congrArg (b.hom ≫ ·) endomorphism).trans (b.hom_inv_id_assoc _))⟩

end AlgebraicGeometry.Scheme.Modules
end RigidifiedLineBundle_exists_iso_map_pullback_rigSection_comp_eq
end AlgebraicCurves.Geometry.Picard.Proofs

open AlgebraicCurves.Geometry.Picard.Proofs
open
  RigidifiedLineBundle_exists_iso_map_pullback_rigSection_comp_eq.AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.RelPicard.RigidifiedLineBundle

theorem exists_iso_map_pullback_rigSection_comp_eq
    (R : Type u) [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R))
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (M M' : RigidifiedLineBundle c ε t)
    (α : (Scheme.Modules.pullback (rigSection c t ε)).obj M.L ≅ SheafOfModules.unit T.ringCatSheaf)
    (α' : (Scheme.Modules.pullback (rigSection c t ε)).obj M'.L ≅ SheafOfModules.unit
      T.ringCatSheaf)
    (φ : M.L ≅ M'.L) :
    ∃ φ' : M.L ≅ M'.L, (Scheme.Modules.pullback (rigSection c t ε)).mapIso φ' ≪≫ α' = α := by
  let p := Limits.pullback.snd c t
  let σ := rigSection c t ε
  let F := Scheme.Modules.pullback σ
  obtain ⟨u, correction⟩ := frameCorrection α (F.mapIso φ ≪≫ α')
  let v := Units.map p.appTop.hom.toMonoidHom u
  have restrict : σ.appTop v.val = u.val :=
    appTop_appTop_of_comp_eq_id σ p (Limits.pullback.lift_snd _ _ _) _
  refine ⟨smulIso v M.L ≪≫ φ, Iso.ext ?_⟩
  change F.map (smulHom v.val M.L ≫ φ.hom) ≫ α'.hom = α.hom
  erw [CategoryTheory.Functor.map_comp, Category.assoc]
  unfold F
  rw [pullback_map_smulHom, restrict]
  exact correction

end AlgebraicGeometry.RelPicard.RigidifiedLineBundle

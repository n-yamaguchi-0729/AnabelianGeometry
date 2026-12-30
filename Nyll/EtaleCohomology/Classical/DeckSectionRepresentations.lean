/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Classical.FieldGaloisAction
public import Nyll.EtaleCohomology.Classical.RepresentableCechTerms
public import Nyll.EtaleCohomology.Sites.GaloisPowerSections
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Basic
public import Mathlib.Algebra.Module.Equiv.Basic

/-!
# Actual opposite-deck section representations

The established contravariant deck action is bundled as an integer-linear
representation. The same coefficients occur in the actual geometric
Cech complex and the standard group-cohomology resolution.
-/

@[expose] public section

noncomputable section
universe u
open CategoryTheory Limits Opposite AlgebraicGeometry
open CategoryTheory.PreGaloisCategory
open scoped Simplicial

namespace EtaleCohomology

/-- The actual representation of the opposite deck group on abelian
sheaf sections over a finite etale object. -/
def finiteEtaleDeckSectionsRep (X : Scheme.{u})
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (Y : FiniteEtale X) :
    Rep.{u} ℤ (Aut Y)ᵐᵒᵖ :=
  Rep.of
    { toFun := fun σ => ((finiteEtaleSheafDeckAction X F Y σ).asIso.hom).hom.toIntLinearMap
      map_one' := by
        apply LinearMap.ext
        intro s
        change (finiteEtaleSheafDeckAction X F Y 1).asIso.hom s = s
        rw [map_one]
        rfl
      map_mul' σ τ := by
        apply LinearMap.ext
        intro s
        exact congrArg (fun a => a.asIso.hom s) (map_mul (finiteEtaleSheafDeckAction X F Y) σ τ) }

/-- Evaluation of an actual geometric section on a tuple of actual
deck transformations, in homogeneous coordinates. -/
def homogeneousDeckSection (X : Scheme.{u}) [ConnectedSpace X]
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    (Y : FiniteEtale X) (n : ℕ)
    (z : F.obj.obj (op ((finiteEtaleInclusion X).obj
      (∏ᶜ fun _ : Fin (n + 1) => Y))))
    (g : Fin (n + 1) → (Aut Y)ᵐᵒᵖ) :
    F.obj.obj (op ((finiteEtaleInclusion X).obj Y)) :=
  F.obj.map ((finiteEtaleInclusion X).map
    (Pi.lift fun i => (MulOpposite.unop (g i)).asIso.hom)).op z

/-- Homogeneous geometric evaluation is equivariant for the actual
opposite-deck action, as required by the standard group resolution. -/
theorem homogeneousDeckSection_equivariant (X : Scheme.{u}) [ConnectedSpace X]
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    (Y : FiniteEtale X) (n : ℕ)
    (z : F.obj.obj (op ((finiteEtaleInclusion X).obj
      (∏ᶜ fun _ : Fin (n + 1) => Y))))
    (σ : (Aut Y)ᵐᵒᵖ) (g : Fin (n + 1) → (Aut Y)ᵐᵒᵖ) :
    homogeneousDeckSection X F Y n z (fun i => σ * g i) =
      (finiteEtaleDeckSectionsRep X F Y).ρ σ
        (homogeneousDeckSection X F Y n z g) := by
  have hg :
      (Pi.lift fun i => (MulOpposite.unop (σ * g i)).asIso.hom) =
        (MulOpposite.unop σ).asIso.hom ≫
          (Pi.lift fun i => (MulOpposite.unop (g i)).asIso.hom) := by
    apply Pi.hom_ext
    intro i
    rw [Pi.lift_comp_π, Category.assoc, Pi.lift_comp_π]
    rfl
  change F.obj.map ((finiteEtaleInclusion X).map
      (Pi.lift fun i => (MulOpposite.unop (σ * g i)).asIso.hom)).op z =
    F.obj.map ((finiteEtaleInclusion X).map (MulOpposite.unop σ).asIso.hom).op
      (F.obj.map ((finiteEtaleInclusion X).map
        (Pi.lift fun i => (MulOpposite.unop (g i)).asIso.hom)).op z)
  rw [hg, Functor.map_comp, op_comp, F.obj.map_comp]
  rfl

/-- Homogeneous evaluation at a tuple with first coordinate one is
the established actual deck-coordinate equivalence. -/
theorem homogeneousDeckSection_normalized (X : Scheme.{u}) [ConnectedSpace X]
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    (Y : FiniteEtale X) [IsGalois Y] (n : ℕ)
    (z : F.obj.obj (op ((finiteEtaleInclusion X).obj
      (∏ᶜ fun _ : Fin (n + 1) => Y)))) (σ : Fin n → Aut Y) :
    homogeneousDeckSection X F Y n z (Fin.cases 1 (fun i => MulOpposite.op (σ i))) =
      galoisPowerSectionsAddEquiv X F Y n z σ := by
  let g : Fin (n + 1) → (Aut Y)ᵐᵒᵖ := Fin.cases 1 (fun i => MulOpposite.op (σ i))
  have hg : (Pi.lift fun i => (MulOpposite.unop (g i)).asIso.hom) =
      galoisPowerGraph Y n σ := by
    apply Pi.hom_ext
    intro i
    dsimp only [galoisPowerGraph]
    erw [Pi.lift_comp_π, Pi.lift_comp_π]
    exact Fin.cases rfl (fun _ => rfl) i
  change F.obj.map ((finiteEtaleInclusion X).map
    (Pi.lift fun i => (MulOpposite.unop (g i)).asIso.hom)).op z = _
  rw [hg, galoisPowerSectionsAddEquiv_apply]

/-- Actual geometric sections are determined by homogeneous deck
coordinates. -/
theorem homogeneousDeckSection_injective (X : Scheme.{u}) [ConnectedSpace X]
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    (Y : FiniteEtale X) [IsGalois Y] (n : ℕ) :
    Function.Injective (homogeneousDeckSection X F Y n) := by
  intro s t h
  let E := galoisPowerSectionsAddEquiv X F Y n
  have he : E s = E t := by
    funext σ
    have hs := homogeneousDeckSection_normalized X F Y n s σ
    have ht := homogeneousDeckSection_normalized X F Y n t σ
    have hm := congrFun h (Fin.cases 1 (fun i => MulOpposite.op (σ i)))
    exact hs.symm.trans (hm.trans ht)
  exact E.injective he

/-- Every equivariant homogeneous cochain is represented by an
actual geometric section, using the proved deck decomposition. -/
theorem exists_homogeneousDeckSection (X : Scheme.{u}) [ConnectedSpace X]
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    (Y : FiniteEtale X) [IsGalois Y] (n : ℕ)
    (f : (Fin (n + 1) → (Aut Y)ᵐᵒᵖ) →
      F.obj.obj (op ((finiteEtaleInclusion X).obj Y)))
    (hf : ∀ (σ : (Aut Y)ᵐᵒᵖ) (g : Fin (n + 1) → (Aut Y)ᵐᵒᵖ),
      f (fun i => σ * g i) = (finiteEtaleDeckSectionsRep X F Y).ρ σ (f g)) :
    ∃ z, homogeneousDeckSection X F Y n z = f := by
  let c : (Fin n → Aut Y) → F.obj.obj (op ((finiteEtaleInclusion X).obj Y)) :=
    fun σ => f (Fin.cases 1 (fun i => MulOpposite.op (σ i)))
  let z := (galoisPowerSectionsAddEquiv X F Y n).symm c
  refine ⟨z, ?_⟩
  funext g
  let σ : Fin n → Aut Y := fun i => MulOpposite.unop ((g 0)⁻¹ * g i.succ)
  let v : Fin (n + 1) → (Aut Y)ᵐᵒᵖ := Fin.cases 1 (fun i => MulOpposite.op (σ i))
  have hv : homogeneousDeckSection X F Y n z v = f v := by
    rw [homogeneousDeckSection_normalized]
    exact congrFun ((galoisPowerSectionsAddEquiv X F Y n).apply_symm_apply c) σ
  have hg : (fun i => g 0 * v i) = g := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact mul_one (g 0)
    · change g 0 * ((g 0)⁻¹ * g j.succ) = g j.succ
      exact mul_inv_cancel_left _ _
  have hact :
      homogeneousDeckSection X F Y n z (fun i => g 0 * v i) =
        (finiteEtaleDeckSectionsRep X F Y).ρ (g 0)
          (homogeneousDeckSection X F Y n z v) :=
    homogeneousDeckSection_equivariant X F Y n z (g 0) v
  have hvalue := congrArg
    (fun a : F.obj.obj (op ((finiteEtaleInclusion X).obj Y)) =>
      (finiteEtaleDeckSectionsRep X F Y).ρ (g 0) a) hv
  exact (congrArg (homogeneousDeckSection X F Y n z) hg).symm.trans
    (hact.trans (hvalue.trans ((hf (g 0) v).symm.trans (congrArg f hg))))

/-- Homogeneous evaluation commutes with every actual geometric face. -/
theorem homogeneousDeckSection_face (X : Scheme.{u}) [ConnectedSpace X]
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    (Y : FiniteEtale X) (n : ℕ) (i : Fin (n + 2))
    (z : F.obj.obj (op ((finiteEtaleInclusion X).obj
      (∏ᶜ fun _ : Fin (n + 1) => Y))))
    (g : Fin (n + 2) → (Aut Y)ᵐᵒᵖ) :
    homogeneousDeckSection X F Y (n + 1)
      (F.obj.map ((finiteEtaleInclusion X).map (geometricCechFace Y n i)).op z) g =
        homogeneousDeckSection X F Y n z (fun j => g (i.succAbove j)) := by
  have hg :
      (Pi.lift fun j => (MulOpposite.unop (g j)).asIso.hom) ≫ geometricCechFace Y n i =
        Pi.lift (fun j => (MulOpposite.unop (g (i.succAbove j))).asIso.hom) := by
    apply Pi.hom_ext
    intro j
    dsimp only [geometricCechFace]
    erw [Category.assoc, Pi.lift_comp_π, Pi.lift_comp_π, Pi.lift_comp_π]
  change F.obj.map ((finiteEtaleInclusion X).map
      (Pi.lift fun j => (MulOpposite.unop (g j)).asIso.hom)).op
      (F.obj.map ((finiteEtaleInclusion X).map (geometricCechFace Y n i)).op z) =
    F.obj.map ((finiteEtaleInclusion X).map
      (Pi.lift fun j => (MulOpposite.unop (g (i.succAbove j))).asIso.hom)).op z
  rw [← ConcreteCategory.comp_apply, ← F.obj.map_comp, ← op_comp,
    ← Functor.map_comp, hg]

end EtaleCohomology

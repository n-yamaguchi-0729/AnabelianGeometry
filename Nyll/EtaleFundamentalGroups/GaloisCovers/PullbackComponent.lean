/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GaloisCovers.Basic
public import Nyll.EtaleFundamentalGroups.GaloisCategories.ConnectedActions
public import Nyll.EtaleFundamentalGroups.GeometricFiber.Functoriality
public import Nyll.EtaleFundamentalGroups.FiniteEtale.Connected
import StacksFrontier.CategoryTheory.Galois.GaloisOfNormalStabilizer

/-!
# Galois components of pulled-back covers

Pullback of a connected Galois cover need not remain connected.  Nevertheless,
the connected component containing the pullback of a chosen geometric-fiber
point is again Galois.  This is the componentwise form that is valid for an
arbitrary morphism of connected base schemes.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open CategoryTheory.PreGaloisCategory

namespace AlgebraicGeometry.FiniteEtale

universe u u₁ u₂ w

variable {X Y : Scheme.{u}} [ConnectedSpace X] [ConnectedSpace Y]
variable {Omega : Type u} [Field Omega] [IsSepClosed Omega]

/-- A connected object whose original point stabilizer is normal is Galois. -/
theorem isGalois_of_stabilizer_normal
    {C : Type u₁} [Category.{u₂} C] [GaloisCategory C]
    (F : C ⥤ FintypeCat.{w}) [FiberFunctor F]
    (A : C) [IsConnected A] (a : F.obj A)
    (ha : (MulAction.stabilizer (Aut F) a).Normal) :
    IsGalois A := by
  refine isGalois_of_stabilizer_conj_mem F A a
    (fun y => MulAction.exists_smul_eq (Aut F) a y) ?_
  intro g h hg
  exact Subgroup.Normal.conj_mem' ha g hg h

/-- Inclusion in the ambient cover preserves the stabilizer of a marked point. -/
theorem stabilizer_eq_of_mono
    (xi : Spec (.of Omega) ⟶ X) {Z P : FiniteEtale X} (i : Z ⟶ P) [Mono i]
    (z : (fiber xi).obj Z) (y : (fiber xi).obj P) (h : (fiber xi).map i z = y) :
    MulAction.stabilizer (Aut (fiber xi)) z = MulAction.stabilizer (Aut (fiber xi)) y := by
  subst y
  have : Mono ((fiber xi).map i) := Functor.map_mono (fiber xi) i
  have inj := ConcreteCategory.injective_of_mono_of_preservesPullback ((fiber xi).map i)
  ext a
  rw [MulAction.mem_stabilizer_iff, MulAction.mem_stabilizer_iff, mulAction_naturality]
  exact inj.eq_iff.symm

/-- The stabilizer of a point of the pullback is the inverse image of the
original normal stabilizer. This also applies to the graph of a cover map. -/
theorem isGalois_of_mono_pullback
    (f : X ⟶ Y) (xi : Spec (.of Omega) ⟶ X)
    (W : FiniteEtale Y) [IsGalois W] (Z : FiniteEtale X) [IsConnected Z]
    (i : Z ⟶ (pullback f).obj W) [Mono i] (z : (fiber xi).obj Z) :
    IsGalois Z := by
  let t := pullbackFiberIso f xi
  let w := (t.app W).hom ((fiber xi).map i z)
  have hw : (fiber xi).map i z = transportedPointOfCompIso (pullback f) t W w :=
    (FintypeCat.hom_inv_id_apply (t.app W) _).symm
  apply isGalois_of_stabilizer_normal (fiber xi) Z z
  rw [stabilizer_eq_of_mono xi i z _ hw, stabilizer_transportedPointOfCompIso]
  have : (MulAction.stabilizer (Aut (fiber (xi ≫ f))) w).Normal :=
    stabilizer_normal_of_isGalois (fiber (xi ≫ f)) W w
  infer_instance

/-- A chosen geometric-fiber point of a pulled-back Galois cover lies in a
connected component which is itself a Galois cover. -/
theorem exists_galoisComponent_pullback
    (f : X ⟶ Y) (xi : Spec (.of Omega) ⟶ X)
    (W : FiniteEtale Y) (hW : IsGalois W)
    (w : (fiber (xi ≫ f)).obj W) :
    ∃ (Z : FiniteEtale X)
      (i : Z ⟶ (pullback f).obj W)
      (z : (fiber xi).obj Z),
      (fiber xi).map i z =
          transportedPointOfCompIso
            (pullback f) (pullbackFiberIso f xi) W w ∧
        IsGalois Z ∧ Mono i := by
  let : IsGalois W := hW
  let F := fiber (xi ≫ f)
  let F' := fiber xi
  let H := pullback f
  let t := pullbackFiberIso f xi
  let y : F'.obj (H.obj W) :=
    transportedPointOfCompIso H t W w
  obtain ⟨Z, i, z, hiz, hZconnected, hi⟩ :=
    fiber_in_connected_component F' (H.obj W) y
  let : IsConnected Z := hZconnected
  let : Mono i := hi
  exact ⟨Z, i, z, hiz, isGalois_of_mono_pullback f xi W Z i z, hi⟩

end AlgebraicGeometry.FiniteEtale

end

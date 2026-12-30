/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.Kernel
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.KernelPair
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.EndDegree
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver

public import Mathlib.Algebra.Group.TypeTags.Hom

/-! # Algebra-valued points

Restriction and postcomposition are group homomorphisms. Apply the additive
type tag to these homomorphisms, and restrict the tag equivalence to torsion.
-/

@[expose] public section

universe u

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra

namespace GoodReductionJacobian
namespace RelativeGroupLaw

variable {R : Type u} [CommRing R] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}

/-- Use additive notation for the represented functor on affine tests. -/
def AlgPoints (L : RelativeGroupLaw R f) (_hc : L.IsCommutative) (T : Type u) [CommRing T]
    [Algebra R T] : Type u :=
  Additive (SchemeHomOver (Spec.algebraMap R T) f)

namespace AlgPoints

variable {L : RelativeGroupLaw R f} {hc : L.IsCommutative}
variable {T : Type u} [CommRing T] [Algebra R T]

instance instAddCommGroup : AddCommGroup (L.AlgPoints hc T) :=
  let _ := L.pointCommGroup hc (Spec.algebraMap R T)
  inferInstanceAs (AddCommGroup (Additive (SchemeHomOver (Spec.algebraMap R T) f)))

instance instInhabited : Inhabited (L.AlgPoints hc T) := ⟨0⟩

/-- Forget the additive type tag. -/
def equivPoint : L.AlgPoints hc T ≃ SchemeHomOver (Spec.map (CommRingCat.ofHom
  (algebraMap R T))) f :=
  Additive.toMul

/-- View a scheme point as an element of the additive group. -/
def ofPoint (x : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R T))) f) :
    L.AlgPoints hc T :=
  equivPoint.symm x

/-- Recover the underlying scheme point. -/
def toPoint (x : L.AlgPoints hc T) :
    SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R T))) f :=
  equivPoint x

@[simp] theorem toPoint_ofPoint (x : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R T)))
  f) :
    toPoint (ofPoint x : L.AlgPoints hc T) = x := rfl

@[simp] theorem ofPoint_toPoint (x : L.AlgPoints hc T) : ofPoint (toPoint x) = x := rfl

theorem toPoint_injective : Function.Injective (toPoint : L.AlgPoints hc T → _) :=
  (equivPoint (L := L) (hc := hc) (T := T)).injective

theorem ofPoint_injective :
    Function.Injective (ofPoint : _ → L.AlgPoints hc T) :=
  (equivPoint (L := L) (hc := hc) (T := T)).symm.injective

@[ext] theorem ext {x y : L.AlgPoints hc T} (h : toPoint x = toPoint y) : x = y :=
  toPoint_injective h

@[simp] theorem equivPoint_apply (x : L.AlgPoints hc T) : equivPoint x = toPoint x := rfl

@[simp] theorem equivPoint_symm_apply
    (x : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R T))) f) :
    (equivPoint.symm x : L.AlgPoints hc T) = ofPoint x := rfl

theorem toPoint_add (x y : L.AlgPoints hc T) :
    toPoint (x + y) = L.mul _ (toPoint x) (toPoint y) := rfl

theorem toPoint_zero : toPoint (0 : L.AlgPoints hc T) = L.one _ := rfl

theorem toPoint_neg (x : L.AlgPoints hc T) : toPoint (-x) = L.inv _ (toPoint x) := rfl

theorem ofPoint_mul (x y : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R T))) f) :
    (ofPoint (L.mul _ x y) : L.AlgPoints hc T) = ofPoint x + ofPoint y := rfl

theorem ofPoint_one : (ofPoint (L.one _) : L.AlgPoints hc T) = 0 := rfl

theorem ofPoint_inv (x : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R T))) f) :
    (ofPoint (L.inv _ x) : L.AlgPoints hc T) = -ofPoint x := rfl

theorem toPoint_nsmul (n : ℕ) (x : L.AlgPoints hc T) :
    toPoint (n • x) = L.nsmul _ n (toPoint x) := by
  let _ := L.pointCommGroup hc (Spec.algebraMap R T)
  exact _root_.toMul_nsmul n (show Additive (SchemeHomOver (Spec.algebraMap R T) f) from x)

theorem ofPoint_nsmul (n : ℕ) (x : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R T))) f)
  :
    (ofPoint (L.nsmul _ n x) : L.AlgPoints hc T) = n • ofPoint x :=
  let _ := L.pointCommGroup hc (Spec.map (CommRingCat.ofHom (algebraMap R T)))
  _root_.ofMul_pow n x

theorem toPoint_natCast_zsmul (n : ℕ) (x : L.AlgPoints hc T) :
    toPoint ((n : ℤ) • x) = L.nsmul _ n (toPoint x) :=
  by simpa only [natCast_zsmul] using toPoint_nsmul n x

theorem nsmul_eq_zero_iff (n : ℕ) (x : L.AlgPoints hc T) :
    n • x = 0 ↔ L.IsTorsionPoint _ n (toPoint x) := by
  have eq : n • x = 0 ↔ toPoint (n • x) = toPoint (0 : L.AlgPoints hc T) :=
    toPoint_injective.eq_iff.symm
  rw [toPoint_nsmul, toPoint_zero] at eq
  exact eq

theorem natCast_zsmul_eq_zero_iff (n : ℕ) (x : L.AlgPoints hc T) :
    (n : ℤ) • x = 0 ↔ L.IsTorsionPoint _ n (toPoint x) := by
  simpa only [natCast_zsmul] using nsmul_eq_zero_iff n x

theorem toPoint_mem_torsionSubset_iff (n : ℕ) (x : L.AlgPoints hc T) :
    toPoint x ∈ L.torsionSubset _ n ↔ n • x = 0 :=
  (nsmul_eq_zero_iff n x).symm

theorem mem_torsionBy_iff (n : ℕ) (x : L.AlgPoints hc T) :
    x ∈ Submodule.torsionBy ℤ (L.AlgPoints hc T) (n : ℤ) ↔ L.IsTorsionPoint _ n (toPoint x) :=
  by simpa only [Submodule.mem_torsionBy_iff] using natCast_zsmul_eq_zero_iff n x

/-- The point equivalence restricted to the two kernels. -/
def torsionByEquiv (n : ℕ) :
    Submodule.torsionBy ℤ (L.AlgPoints hc T) (n : ℤ) ≃
      L.torsionSubset (Spec.map (CommRingCat.ofHom (algebraMap R T))) n :=
  (equivPoint (L := L) (hc := hc) (T := T)).subtypeEquiv fun x => mem_torsionBy_iff n x

@[simp] theorem torsionByEquiv_apply_coe (n : ℕ)
    (x : Submodule.torsionBy ℤ (L.AlgPoints hc T) (n : ℤ)) :
    ((torsionByEquiv n x : L.torsionSubset _ n) : SchemeHomOver _ f) =
      toPoint (x : L.AlgPoints hc T) := rfl

@[simp] theorem torsionByEquiv_symm_apply_coe (n : ℕ)
    (y : L.torsionSubset (Spec.map (CommRingCat.ofHom (algebraMap R T))) n) :
    (((torsionByEquiv n).symm y : Submodule.torsionBy ℤ (L.AlgPoints hc T) (n : ℤ)) :
      L.AlgPoints hc T) = ofPoint y.val := rfl

theorem natCard_torsionBy (n : ℕ) :
    Nat.card (Submodule.torsionBy ℤ (L.AlgPoints hc T) (n : ℤ)) =
      Nat.card (L.torsionSubset (Spec.map (CommRingCat.ofHom (algebraMap R T))) n) :=
  Nat.card_congr (torsionByEquiv n)

section Map

variable {T' : Type u} [CommRing T'] [Algebra R T'] {T'' : Type u} [CommRing T''] [Algebra R T'']

theorem specMap_comp_algebraMap (a : T →ₐ[R] T') :
    Spec.map (CommRingCat.ofHom a.toRingHom) ≫ Spec.map (CommRingCat.ofHom (algebraMap R T)) =
      Spec.map (CommRingCat.ofHom (algebraMap R T')) := by
  rw [← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext a.comp_algebraMap)

/-- The triangle induced by the algebra homomorphism. -/
def mapPoint (a : T →ₐ[R] T')
    (x : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R T))) f) :
    SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R T'))) f :=
  NeronModelInfra.schemeHomOverComp ⟨_, specMap_comp_algebraMap a⟩ x

@[simp] theorem mapPoint_coe (a : T →ₐ[R] T')
    (x : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R T))) f) :
    (mapPoint a x).val = Spec.map (CommRingCat.ofHom a.toRingHom) ≫ x.val := rfl

/-- Additive form of restriction to the new affine test object. -/
def map (a : T →ₐ[R] T') : L.AlgPoints hc T →+ L.AlgPoints hc T' :=
  let _ := L.pointCommGroup hc (Spec.map (CommRingCat.ofHom (algebraMap R T)))
  let _ := L.pointCommGroup hc (Spec.map (CommRingCat.ofHom (algebraMap R T')))
  MonoidHom.toAdditive (L.restrictionHom _ _ _ (specMap_comp_algebraMap a))

theorem mapPoint_mul (a : T →ₐ[R] T')
    (x y : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R T))) f) :
    mapPoint a (L.mul _ x y) = L.mul _ (mapPoint a x) (mapPoint a y) :=
  let _ := L.pointGroup (Spec.map (CommRingCat.ofHom (algebraMap R T)))
  let _ := L.pointGroup (Spec.map (CommRingCat.ofHom (algebraMap R T')))
  (L.restrictionHom _ _ _ (specMap_comp_algebraMap a)).map_mul x y

theorem mapPoint_one (a : T →ₐ[R] T') :
    mapPoint (f := f) a (L.one _) = L.one _ :=
  let _ := L.pointGroup (Spec.map (CommRingCat.ofHom (algebraMap R T)))
  let _ := L.pointGroup (Spec.map (CommRingCat.ofHom (algebraMap R T')))
  (L.restrictionHom _ _ _ (specMap_comp_algebraMap a)).map_one

@[simp] theorem toPoint_map_coe (a : T →ₐ[R] T') (x : L.AlgPoints hc T) :
    (toPoint (map a x)).val = Spec.map (CommRingCat.ofHom a.toRingHom) ≫ (toPoint x).val := rfl

theorem map_ofPoint (a : T →ₐ[R] T')
    (x : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R T))) f) :
    map a (ofPoint x : L.AlgPoints hc T) = ofPoint (mapPoint a x) := rfl

theorem map_id : map (AlgHom.id R T) = AddMonoidHom.id (L.AlgPoints hc T) := by
  refine AddMonoidHom.ext fun x => toPoint_injective ?_
  apply Subtype.ext
  have e : Spec.map (CommRingCat.ofHom (RingHom.id T)) = 𝟙 (Spec (CommRingCat.of T)) := by
    rw [CommRingCat.ofHom_id]
    exact Spec.map_id _
  exact (congrArg (· ≫ (toPoint x).val) e).trans (Category.id_comp _)

theorem map_comp (a : T →ₐ[R] T') (b : T' →ₐ[R] T'') :
    map (b.comp a) = (map b).comp (map a : L.AlgPoints hc T →+ L.AlgPoints hc T') := by
  refine AddMonoidHom.ext fun x => toPoint_injective (Subtype.ext ?_)
  let u := CommRingCat.ofHom a.toRingHom
  let v := CommRingCat.ofHom b.toRingHom
  change Spec.map (u ≫ v) ≫ (toPoint x).val = _
  rw [Spec.map_comp, Category.assoc]
  rfl

theorem isTorsionPoint_toPoint_map (a : T →ₐ[R] T') (n : ℕ) {x : L.AlgPoints hc T}
    (hx : L.IsTorsionPoint _ n (toPoint x)) : L.IsTorsionPoint _ n (toPoint (map a x)) :=
  L.isTorsionPoint_schemeHomOverComp _ _ _ (specMap_comp_algebraMap a) n hx

end Map

/-- The endomorphism of the point group attached to a change of coordinates. -/
def actionHom : (T ≃ₐ[R] T) →* AddMonoid.End (L.AlgPoints hc T) where
  toFun σ := map (σ : T →ₐ[R] T)
  map_one' := map_id (hc := hc) (T := T)
  map_mul' σ τ := map_comp (hc := hc) (τ : T →ₐ[R] T) (σ : T →ₐ[R] T)

instance instDistribMulAction : DistribMulAction (T ≃ₐ[R] T) (L.AlgPoints hc T) where
  smul σ x := actionHom (hc := hc) σ x
  one_smul x := congrArg (fun e : AddMonoid.End (L.AlgPoints hc T) => e x)
    (map_one (actionHom (T := T) (hc := hc)))
  mul_smul σ τ x := congrArg (fun e : AddMonoid.End (L.AlgPoints hc T) => e x)
    (map_mul (actionHom (T := T) (hc := hc)) σ τ)
  smul_zero σ := map_zero (actionHom (hc := hc) σ)
  smul_add σ x y := map_add (actionHom (hc := hc) σ) x y

theorem smul_def (σ : T ≃ₐ[R] T) (x : L.AlgPoints hc T) : σ • x = map (σ : T →ₐ[R] T) x := rfl

@[simp] theorem toPoint_smul_coe (σ : T ≃ₐ[R] T) (x : L.AlgPoints hc T) :
    (toPoint (σ • x)).val =
      Spec.map (CommRingCat.ofHom (σ : T →ₐ[R] T).toRingHom) ≫ (toPoint x).val :=
  rfl

theorem smul_ofPoint (σ : T ≃ₐ[R] T)
    (x : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R T))) f) :
    σ • (ofPoint x : L.AlgPoints hc T) = ofPoint (mapPoint (σ : T →ₐ[R] T) x) := rfl

theorem nsmul_smul_eq_zero (σ : T ≃ₐ[R] T) (n : ℕ) {x : L.AlgPoints hc T} (hx : n • x = 0) :
    n • (σ • x) = 0 :=
  (nsmul_eq_zero_iff n _).mpr
    (isTorsionPoint_toPoint_map (σ : T →ₐ[R] T) n ((nsmul_eq_zero_iff n x).mp hx))

section Postcomposition

variable {A' : Scheme.{u}} {f' : A' ⟶ Spec (CommRingCat.of R)}
  {L' : RelativeGroupLaw R f'} {hc' : L'.IsCommutative}

/-- Apply the additive tag to the induced map of point groups. -/
def postcomp (φ : SchemeHomOver f f') (hφ : L.IsHom L' φ)
    (S : Type u) [CommRing S] [Algebra R S] :
    L.AlgPoints hc S →+ L'.AlgPoints hc' S :=
  let _ := L.pointCommGroup hc (Spec.algebraMap R S)
  let _ := L'.pointCommGroup hc' (Spec.algebraMap R S)
  MonoidHom.toAdditive (hφ.pointMap (Spec.algebraMap R S))

@[simp] theorem toPoint_postcomp_coe (φ : SchemeHomOver f f') (hφ : L.IsHom L' φ)
    (x : L.AlgPoints hc T) :
    (toPoint (postcomp (hc' := hc') φ hφ T x)).val = (toPoint x).val ≫ φ.val := rfl

theorem postcomp_map (φ : SchemeHomOver f f') (hφ : L.IsHom L' φ)
    {T' : Type u} [CommRing T'] [Algebra R T'] (a : T →ₐ[R] T')
    (x : L.AlgPoints hc T) :
    postcomp (hc' := hc') φ hφ T' (map a x) = map a (postcomp φ hφ T x) :=
  toPoint_injective (NeronModelInfra.schemeHomOverComp_assoc
    ⟨_, specMap_comp_algebraMap a⟩ (toPoint x) φ)

end Postcomposition

end AlgPoints

end RelativeGroupLaw
end GoodReductionJacobian

end

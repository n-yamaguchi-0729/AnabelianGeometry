/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Descent.AlgebraDescentCofaces
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import StacksFrontier.AlgebraicGeometry.PicardBaseChange.Basic
public import StacksFrontier.RingTheory.Descent.FaithfullyFlatModules
public import StacksFrontier.RingTheory.Descent.EqualizerDescent

/-!
# Descent of a module with a Čech isomorphism

Reordering tensor factors identifies the last projection on each overlap with
a free extension. Under these identifications the cocycle gives coassociativity.
Injectivity recovers the counit, so the Stacks module descent theorem applies.
-/

@[expose] public section

noncomputable section

open TensorProduct CategoryTheory Algebra.DescentCofaces
open scoped ChangeOfRings

universe u

namespace AlgebraicCurves.Foundations.Algebra.Proofs.FaithfullyFlatDescent.S17C1

section Extensions

variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
  (f : R →+* S) (g : S →+* T) (M : ModuleCat.{u} R)

/-- Express any generator as a scalar multiple of a unit tensor. -/
theorem scalar_unit (x : S) (m : M) :
    SMul.smul (M := S) (α := (ModuleCat.extendScalars f).obj M) x
        ((1 : S) ⊗ₜ[R, f] m) = x ⊗ₜ[R, f] m :=
  (ModuleCat.ExtendScalars.smul_tmul f (M := M) x 1 m).trans
    (congrArg (fun a : S => a ⊗ₜ[R, f] m) (mul_one x))

theorem es_one_tmul_smul (r : R) (m : M) :
    ((1 : S) ⊗ₜ[R, f] (r • m) : (ModuleCat.extendScalars f).obj M) =
      SMul.smul (M := S) (α := (ModuleCat.extendScalars f).obj M) (f r)
        ((1 : S) ⊗ₜ[R, f] m) := by
  let D := (ModuleCat.restrictScalars f).obj (ModuleCat.of S S)
  let v : D := (1 : S)
  have h := (TensorProduct.mk R D M v).map_smul r m
  have k := LinearMap.congr_fun ((TensorProduct.mk R D M).map_smul r v) m
  exact h.trans k.symm

theorem esComp_hom_tmul (s : T) (m : M) :
    (ModuleCat.extendScalarsComp f g).hom.app M ((s ⊗ₜ[R, g.comp f] m : (ModuleCat.extendScalars
      (g.comp f)).obj M)) =
      SMul.smul (M := T)
        (α := (ModuleCat.extendScalars g).obj ((ModuleCat.extendScalars f).obj M)) s
        ((1 : T) ⊗ₜ[S, g] ((1 : S) ⊗ₜ[R, f] m : (ModuleCat.extendScalars f).obj M) :
        (ModuleCat.extendScalars g).obj ((ModuleCat.extendScalars f).obj M)) := by
  let H := (ModuleCat.extendScalarsComp f g).hom.app M
  refine (congrArg H (scalar_unit (g.comp f) M s m).symm).trans ?_
  exact (H.hom.map_smul s _).trans
    (congrArg (s • ·) (ModuleCat.extendScalarsComp_hom_app_one_tmul f g M m))

private theorem inv_eq {U V : ModuleCat.{u} T} (e : U ≅ V) (x : U) (y : V)
    (h : y = e.hom x) : e.inv y = x := by
  rw [h, ← ConcreteCategory.comp_apply, e.hom_inv_id]
  rfl

theorem esComp_inv_one_tmul_tmul (x : S) (m : M) :
    (ModuleCat.extendScalarsComp f g).inv.app M
      ((1 : T) ⊗ₜ[S, g] ((x ⊗ₜ[R, f] m : (ModuleCat.extendScalars f).obj M)) :
        (ModuleCat.extendScalars g).obj ((ModuleCat.extendScalars f).obj M)) =
      ((g x) ⊗ₜ[R, g.comp f] m : (ModuleCat.extendScalars (g.comp f)).obj M) := by
  let e := (ModuleCat.extendScalarsComp f g).app M
  let z : (ModuleCat.extendScalars f).obj M := x ⊗ₜ[R, f] m
  refine inv_eq e _ ((1 : T) ⊗ₜ[S, g] z) ?_
  refine Eq.trans ?_ (esComp_hom_tmul f g M (g x) m).symm
  exact (congrArg (fun v : (ModuleCat.extendScalars f).obj M => (1 : T) ⊗ₜ[S, g] v)
    (scalar_unit f M x m).symm).trans (es_one_tmul_smul g _ x _)

theorem eqToHom_extendScalars_tmul {f f' : R →+* S} (h : f = f') (s : S) (m : M) :
    eqToHom (congrArg (fun f : R →+* S => (ModuleCat.extendScalars f).obj M) h)
      (s ⊗ₜ[R, f] m : (ModuleCat.extendScalars f).obj M) = (s ⊗ₜ[R, f'] m :
        (ModuleCat.extendScalars f').obj M) := by
  cases h
  rfl

theorem compareScalarExtensions_one_tmul_tmul
    (f : R →+* S) (g₁ g₂ : S →+* T) (h : g₁.comp f = g₂.comp f)
    (M : ModuleCat.{u} R) (x : S) (m : M) :
    compareScalarExtensions f g₁ g₂ h M
      ((1 : T) ⊗ₜ[S, g₁] (x ⊗ₜ[R, f] m : (ModuleCat.extendScalars f).obj M)) =
      ((g₁ x) ⊗ₜ[S, g₂] ((1 : S) ⊗ₜ[R, f] m : (ModuleCat.extendScalars f).obj M) :
        (ModuleCat.extendScalars g₂).obj ((ModuleCat.extendScalars f).obj M)) := by
  let j := eqToHom (congrArg (fun p : R →+* T => (ModuleCat.extendScalars p).obj M) h)
  let q := (ModuleCat.extendScalarsComp f g₂).hom.app M
  have transport := (congrArg j (esComp_inv_one_tmul_tmul f g₁ M x m)).trans
    (eqToHom_extendScalars_tmul M h (g₁ x) m)
  exact (congrArg q transport).trans
    ((esComp_hom_tmul f g₂ M (g₁ x) m).trans (scalar_unit g₂ _ _ _))

theorem comparison_square (f : R →+* S) (g₁ g₂ : S →+* T)
    (h : g₁.comp f = g₂.comp f) (P : ModuleCat.{u} R) (Q : ModuleCat.{u} S)
    (θ : (ModuleCat.extendScalars f).obj P ⟶ Q)
    (φ : (ModuleCat.extendScalars g₁).obj Q ⟶ (ModuleCat.extendScalars g₂).obj Q)
    (hunit : ∀ m : P,
      φ ((1 : T) ⊗ₜ[S, g₁] θ ((1 : S) ⊗ₜ[R, f] m)) =
        ((1 : T) ⊗ₜ[S, g₂] θ ((1 : S) ⊗ₜ[R, f] m) :
          (ModuleCat.extendScalars g₂).obj Q)) :
    (ModuleCat.extendScalars g₁).map θ ≫ φ =
      compareScalarExtensions f g₁ g₂ h P ≫ (ModuleCat.extendScalars g₂).map θ := by
  let e := (ModuleCat.extendScalarsComp f g₁).app P
  apply (cancel_epi e.hom).mp
  apply ModuleCat.ExtendScalars.hom_ext
  intro m
  let u : (ModuleCat.extendScalars f).obj P := (1 : S) ⊗ₜ[R, f] m
  let v : (ModuleCat.extendScalars g₁).obj ((ModuleCat.extendScalars f).obj P) :=
    (1 : T) ⊗ₜ[S, g₁] u
  have transport : compareScalarExtensions f g₁ g₂ h P v = (1 : T) ⊗ₜ[S, g₂] u := by
    refine (compareScalarExtensions_one_tmul_tmul f g₁ g₂ h P 1 m).trans ?_
    exact congrArg (fun x : T => x ⊗ₜ[S, g₂] u) (map_one g₁)
  let L := (ModuleCat.extendScalars g₁).map θ ≫ φ
  let J := (ModuleCat.extendScalars g₂).map θ
  let K := compareScalarExtensions f g₁ g₂ h P ≫ J
  have gen := ModuleCat.extendScalarsComp_hom_app_one_tmul f g₁ P m
  refine (congrArg L gen).trans (Eq.trans ?_ (congrArg K gen).symm)
  exact (congrArg φ (ModuleCat.ExtendScalars.map_tmul g₁ θ 1 u)).trans
    ((hunit m).trans ((congrArg J transport).trans
      (ModuleCat.ExtendScalars.map_tmul g₂ θ 1 u)).symm)

end Extensions

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
  (N : Type u) [AddCommGroup N] [Module B N] [Module A N] [IsScalarTower A B N]

/-- Bundle the module over the extension ring. -/
abbrev Nc := ModuleCat.of B N
/-- Extend along the first projection. -/
abbrev E₁ := (ModuleCat.extendScalars (i₁ A B).hom).obj (Nc (B := B) N)
/-- Extend along the second projection. -/
abbrev E₂ := (ModuleCat.extendScalars (i₂ A B).hom).obj (Nc (B := B) N)
/-- Extend to the triple overlap. -/
abbrev F₃ := (ModuleCat.extendScalars (i₂ A B ≫ c₂₃ A B).hom).obj (Nc (B := B) N)

section Coordinates

variable {D S : Type u} [CommRing D] [Algebra A D] [CommRing S] [Algebra A S]
  (i : B →+* S) (e : S ≃ₐ[A] B ⊗[A] D)

/-- Linearize the chosen ordering of the factors over the distinguished copy of B. -/
def reorder (h : ∀ b, e (i b) = b ⊗ₜ[A] (1 : D)) :
    (ModuleCat.restrictScalars i).obj (ModuleCat.of S S) ≃ₗ[B] B ⊗[A] D where
  toFun := e
  invFun := e.symm
  left_inv := e.symm_apply_apply
  right_inv := e.apply_symm_apply
  map_add' := map_add e
  map_smul' b s := by
    change e (i b * (show S from s)) = b • e (show S from s)
    rw [map_mul, h, Algebra.smul_def b]
    rfl

/-- Put the coefficient next to the module, then absorb it by tensor cancellation. -/
def encode (h : ∀ b, e (i b) = b ⊗ₜ[A] (1 : D)) :
    D ⊗[A] N ≃+ (ModuleCat.extendScalars i).obj (Nc (B := B) N) :=
  ((TensorProduct.comm A D N).toAddEquiv.trans
    (AlgebraTensorModule.cancelBaseChange A B B N D).symm.toAddEquiv).trans
    (((TensorProduct.comm B N (B ⊗[A] D)).trans
      (TensorProduct.congr (reorder i e h).symm (LinearEquiv.refl B N))).toAddEquiv)

end Coordinates

/-- The twofold overlap in ring-first order. -/
def pair : B ⊗[A] N ≃+ E₂ (A := A) (B := B) N :=
  encode N (i₂ A B).hom (Algebra.TensorProduct.comm A B B) (fun _ => rfl)

/-- The threefold overlap in ring-first order. -/
def triple : B ⊗[A] (B ⊗[A] N) ≃+ F₃ (A := A) (B := B) N :=
  (TensorProduct.assoc A B B N).symm.toAddEquiv.trans
    (encode N (i₂ A B ≫ c₂₃ A B).hom
      ((Algebra.TensorProduct.assoc A A A B B B).symm.trans
        (Algebra.TensorProduct.comm A (B ⊗[A] B) B)) (fun _ => rfl))

theorem pair_tmul (b : B) (n : N) :
    pair (A := A) N (b ⊗ₜ[A] n) = (b ⊗ₜ[A] (1 : B)) ⊗ₜ[B,(i₂ A B).hom] n := rfl

theorem triple_tmul (b d : B) (n : N) :
    triple (A := A) N (b ⊗ₜ[A] (d ⊗ₜ[A] n)) =
      (b ⊗ₜ[A] (d ⊗ₜ[A] (1 : B))) ⊗ₜ[B,(i₂ A B ≫ c₂₃ A B).hom] n := rfl

theorem pair_smul (b : B) (x : B ⊗[A] N) :
    pair N (b • x) = (i₁ A B).hom b • pair N x := by
  induction x using TensorProduct.inductionOn with
  | add _ _ h k => simp only [smul_add, map_add, h, k]
  | tmul d n =>
    rw [TensorProduct.smul_tmul', smul_eq_mul, pair_tmul, pair_tmul]
    refine Eq.trans ?_ (ModuleCat.ExtendScalars.smul_tmul (i₂ A B).hom
      (M := Nc (B := B) N) ((i₁ A B).hom b) (d ⊗ₜ[A] (1 : B)) n).symm
    rw [i₁_apply, Algebra.TensorProduct.tmul_mul_tmul, one_mul]

/-- Extension along a coface, flattened back to a single tensor. -/
def push (c : R₂ A B ⟶ R₃ A B) :
    E₂ (A := A) (B := B) N →+ (ModuleCat.extendScalars (i₂ A B ≫ c).hom).obj (Nc (B := B) N) :=
  let M := E₂ (A := A) (B := B) N
  let j := (ModuleCat.extendScalarsComp (i₂ A B).hom c.hom).inv.app (Nc (B := B) N)
  j.hom.toAddMonoidHom.comp
    (TensorProduct.mk (R₂ A B)
      ((ModuleCat.restrictScalars c.hom).obj (ModuleCat.of (R₃ A B) (R₃ A B))) M
      (1 : R₃ A B)).toAddMonoidHom

theorem push_pair (c : R₂ A B ⟶ R₃ A B) (b : B) (n : N) :
    push N c (pair N (b ⊗ₜ[A] n)) =
      c.hom (b ⊗ₜ[A] (1 : B)) ⊗ₜ[B,(i₂ A B ≫ c).hom] n :=
  esComp_inv_one_tmul_tmul (i₂ A B).hom c.hom (Nc (B := B) N) _ _

variable (φ' : E₁ (A := A) (B := B) N ⟶ E₂ (A := A) (B := B) N)

/-- The first projection written in the coordinates of the second. -/
def δ (n : N) := φ' ((1 : R₂ A B) ⊗ₜ[B,(i₁ A B).hom] n : E₁ (A := A) (B := B) N)

/-- Read the descent map as a coaction. -/
def coaction : N →ₗ[B] B ⊗[A] N where
  toFun n := (pair (A := A) N).symm (δ N φ' n)
  map_add' n m := by
    have add := TensorProduct.tmul_add (R := B)
      (show (ModuleCat.restrictScalars (i₁ A B).hom).obj
        (ModuleCat.of (R₂ A B) (R₂ A B)) from (1 : R₂ A B))
      (show Nc (B := B) N from n) (show Nc (B := B) N from m)
    exact (congrArg (pair (A := A) N).symm
      ((congrArg φ' add).trans (φ'.hom.map_add _ _))).trans (map_add _ _ _)
  map_smul' b n := by
    apply (pair (A := A) N).injective
    change pair N ((pair (A := A) N).symm (δ N φ' (b • n))) =
      pair N (b • (pair (A := A) N).symm (δ N φ' n))
    rw [pair_smul, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
    exact (congrArg φ' (es_one_tmul_smul (i₁ A B).hom (Nc (B := B) N) b n)).trans
      (φ'.hom.map_smul _ _)

theorem pair_coaction (n : N) : pair N (coaction N φ' n) = δ N φ' n :=
  (pair (A := A) N).apply_symm_apply _

omit [Module A N] [IsScalarTower A B N] in
theorem T_one_tmul (c : R₂ A B ⟶ R₃ A B) (n : N) :
    T (Nc (B := B) N) c φ' ((1 : R₃ A B) ⊗ₜ[B,(i₁ A B ≫ c).hom] n) = push N c (δ N φ' n) :=
  let j := (ModuleCat.extendScalarsComp (i₂ A B).hom c.hom).inv.app (Nc (B := B) N)
  congrArg j ((congrArg ((ModuleCat.extendScalars c.hom).map φ')
      (ModuleCat.extendScalarsComp_hom_app_one_tmul (i₁ A B).hom c.hom (Nc (B := B) N) n)).trans
    (ModuleCat.ExtendScalars.map_tmul c.hom φ' 1 _))

/-- The third projection keeps the first coordinate as an external scalar. -/
theorem triple_push (b : B) (x : B ⊗[A] N) :
    triple N (b ⊗ₜ[A] x) =
      (b ⊗ₜ[A] ((1 : B) ⊗ₜ[A] (1 : B))) • push N (c₂₃ A B) (pair N x) := by
  induction x using TensorProduct.inductionOn with
  | add _ _ h k => simp only [tmul_add, map_add, smul_add, h, k]
  | tmul d n =>
    rw [triple_tmul, push_pair, c₂₃_tmul]
    refine Eq.trans ?_ (ModuleCat.ExtendScalars.smul_tmul (i₂ A B ≫ c₂₃ A B).hom
      (M := Nc (B := B) N) (b ⊗ₜ[A] ((1 : B) ⊗ₜ[A] (1 : B)))
      ((1 : B) ⊗ₜ[A] (d ⊗ₜ[A] (1 : B))) n).symm
    simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rfl

theorem along₂₃ (x : B ⊗[A] N) :
    triple N (AlgebraTensorModule.lTensor B B ((coaction N φ').restrictScalars A) x) =
      T (Nc (B := B) N) (c₂₃ A B) φ' (push N (c₁₂ A B) (pair N x)) := by
  induction x using TensorProduct.inductionOn with
  | add _ _ h k =>
    let j := T (Nc (B := B) N) (c₂₃ A B) φ'
    rw [map_add, map_add, h, k, map_add, map_add]
    exact (j.hom.map_add _ _).symm
  | tmul b n =>
    let j := T (Nc (B := B) N) (c₂₃ A B) φ'
    let t : R₃ A B := b ⊗ₜ[A] ((1 : B) ⊗ₜ[A] (1 : B))
    rw [AlgebraTensorModule.lTensor_tmul, LinearMap.restrictScalars_apply,
      triple_push, pair_coaction, push_pair, c₁₂_tmul]
    refine Eq.trans ?_ (congrArg j (scalar_unit (i₁ A B ≫ c₂₃ A B).hom (Nc (B := B) N) t n))
    exact (congrArg (t • ·) (T_one_tmul N φ' (c₂₃ A B) n).symm).trans
      (j.hom.map_smul t _).symm

theorem along₁₃ (x : B ⊗[A] N) :
    triple N (AlgebraTensorModule.lTensor B B (TensorProduct.mk A B N 1) x) =
      push N (c₁₃ A B) (pair N x) := by
  induction x using TensorProduct.inductionOn with
  | add _ _ h k => simp only [map_add, h, k]; rfl
  | tmul b n => exact (push_pair N (c₁₃ A B) b n).symm

private theorem compose_apply {R : Type u} [CommRing R] {U V W : ModuleCat.{u} R}
    {f : U ⟶ V} {g : V ⟶ W} {h : U ⟶ W} (e : f ≫ g = h) (x : U) :
    g (f x) = h x := ConcreteCategory.congr_hom e x

omit [Module A N] [IsScalarTower A B N] in
private theorem cocycle_apply (hcoc : Cocycle (Nc (B := B) N) φ') (n : N) :
    T (Nc (B := B) N) (c₂₃ A B) φ' (push N (c₁₂ A B) (δ N φ' n)) =
      push N (c₁₃ A B) (δ N φ' n) := by
  unfold Cocycle at hcoc
  have h := compose_apply hcoc
    ((1 : R₃ A B) ⊗ₜ[B,(i₁ A B ≫ c₁₂ A B).hom] n)
  refine (congrArg (T (Nc (B := B) N) (c₂₃ A B) φ')
    (T_one_tmul N φ' (c₁₂ A B) n).symm).trans ?_
  refine h.trans ?_
  exact T_one_tmul N φ' (c₁₃ A B) n

theorem coassociative (hcoc : Cocycle (Nc (B := B) N) φ') (n : N) :
    AlgebraTensorModule.lTensor B B ((coaction N φ').restrictScalars A) (coaction N φ' n) =
      AlgebraTensorModule.lTensor B B (TensorProduct.mk A B N 1) (coaction N φ' n) := by
  apply (triple (A := A) N).injective
  rw [along₂₃, along₁₃, pair_coaction]
  exact cocycle_apply N φ' hcoc n

/-- The submodule that satisfies the gluing equation before any flatness assumption. -/
def Msub : Submodule A N :=
  LinearMap.eqLocus ((coaction N φ').restrictScalars A) (TensorProduct.mk A B N 1)

theorem mem_Msub_iff (n : N) :
    n ∈ Msub N φ' ↔ φ' ((1 : R₂ A B) ⊗ₜ[B,(i₁ A B).hom] n : E₁ (A := A) (B := B) N) = ((1 : R₂ A
      B) ⊗ₜ[B,(i₂ A B).hom] n : E₂ (A := A) (B := B) N) := by
  change coaction N φ' n = (1 : B) ⊗ₜ[A] n ↔ _
  refine (pair (A := A) N).injective.eq_iff.symm.trans ?_
  rw [pair_coaction, pair_tmul]
  rfl

variable [Module.FaithfullyFlat A B]

theorem coaction_injective (hφ : Function.Injective φ') : Function.Injective (coaction N φ') := by
  let e := encode N (i₁ A B).hom (AlgEquiv.refl : B ⊗[A] B ≃ₐ[A] B ⊗[A] B) (fun _ => rfl)
  intro n m eq
  apply Module.FaithfullyFlat.tensorProduct_mk_injective (A := A) (B := B) N
  apply e.injective
  apply hφ
  exact (pair_coaction N φ' n).symm.trans
    ((congrArg (pair (A := A) N) eq).trans (pair_coaction N φ' m))

open Module.Descent

/-- Naturality of the counit recovers normalization from an injective cocycle. -/
def datum (hφ : Function.Injective φ') (hcoc : Cocycle (Nc (B := B) N) φ') : Datum A B N where
  coaction := coaction N φ'
  coassoc := coassociative N φ' hcoc
  counit_coaction n := by
    let d := coaction N φ'
    have natural (x : B ⊗[A] N) : d (counit A B N x) =
        counit A B (B ⊗[A] N) (AlgebraTensorModule.lTensor B B (d.restrictScalars A) x) := by
      induction x using TensorProduct.inductionOn with
      | add _ _ h k => simp only [map_add, h, k]
      | tmul b m => exact map_smul d b m
    apply coaction_injective N φ' hφ
    exact (natural (d n)).trans
      ((congrArg (counit A B (B ⊗[A] N)) (coassociative N φ' hcoc n)).trans
        (LinearMap.congr_fun (counit_comp_lTensor_mk_one A B N) (d n)))

/-- Base change holds for every injective cocycle. -/
theorem isBaseChange_Msub (hφ : Function.Injective φ') (hcoc : Cocycle (Nc (B := B) N) φ') :
    IsBaseChange B (Msub N φ').subtype :=
  (datum N φ' hφ hcoc).isBaseChange

theorem liftBaseChange_bijective (hφ : Function.Injective φ') (hcoc : Cocycle (Nc (B := B) N) φ') :
    Function.Bijective ((Msub N φ').subtype.liftBaseChange B) :=
  (isBaseChange_Msub N φ' hφ hcoc).bijective_liftBaseChange

end AlgebraicCurves.Foundations.Algebra.Proofs.FaithfullyFlatDescent.S17C1

namespace AlgebraicCurves.Foundations.Algebra.Proofs.FaithfullyFlatDescent

open S17C1

/-- Compare native scalar extension with the algebra tensor for an existing algebra. -/
def nativeTensor (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] (M : Type u)
    [AddCommGroup M] [Module A M] :
    (ModuleCat.extendScalars (algebraMap A B)).obj (ModuleCat.of A M) ≃ₗ[B] B ⊗[A] M :=
  let D := (ModuleCat.restrictScalars (algebraMap A B)).obj (ModuleCat.of B B)
  let e : D ≃ₗ[A] B :=
    { toFun := fun b => b
      invFun := fun b => b
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun a b => (Algebra.smul_def a (show B from b)).symm }
  let t := TensorProduct.congr e (LinearEquiv.refl A M)
  { t.toAddEquiv with
    map_smul' := fun b z => by
      induction z using TensorProduct.inductionOn with
      | add x y hx hy =>
        change t (SMul.smul (M := B) (α := (ModuleCat.extendScalars (algebraMap A B)).obj
          (ModuleCat.of A M)) b (x + y)) = b • (t (x + y))
        have hm (C : ModuleCat.{u} B) (z w : C) : b • (z + w) = b • z + b • w :=
          smul_add b z w
        refine (congrArg t (hm ((ModuleCat.extendScalars (algebraMap A B)).obj
          (ModuleCat.of A M)) x y)).trans ?_
        erw [map_add, map_add, smul_add]
        exact congrArg₂ (· + ·) hx hy
      | tmul x m =>
        refine (congrArg t (ModuleCat.ExtendScalars.smul_tmul (algebraMap A B)
          (M := ModuleCat.of A M) b x m)).trans ?_
        exact (TensorProduct.smul_tmul' (R := A) b (show B from x) (show M from m)).symm }

theorem _root_.Module.FaithfullyFlat.exists_submodule_isBaseChange_of_cocycle
    {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] [Module.FaithfullyFlat A B]
    (N : Type u) [AddCommGroup N] [Module B N] [Module A N] [IsScalarTower A B N]
    (φ' : (ModuleCat.extendScalars (i₁ A B).hom).obj (ModuleCat.of B N) ≅
      (ModuleCat.extendScalars (i₂ A B).hom).obj (ModuleCat.of B N))
    (hcocycle : Cocycle (ModuleCat.of B N) φ'.hom) :
    ∃ M : Submodule A N,
      (∀ n : N, n ∈ M ↔
        φ'.hom (((1 : B ⊗[A] B) ⊗ₜ[B] n : (ModuleCat.extendScalars (i₁ A B).hom).obj (ModuleCat.of
          B N))) =
          ((1 : B ⊗[A] B) ⊗ₜ[B] n : (ModuleCat.extendScalars (i₂ A B).hom).obj (ModuleCat.of B N)))
            ∧
      IsBaseChange B M.subtype ∧
      (∃ θ : (ModuleCat.extendScalars (algebraMap A B)).obj (ModuleCat.of A M) ≅ ModuleCat.of B N,
        (∀ (b : B) (m : M),
          θ.hom ((b ⊗ₜ[A] m : (ModuleCat.extendScalars (algebraMap A B)).obj (ModuleCat.of A M))) =
            b • (m : N)) ∧
        (ModuleCat.extendScalars (i₁ A B).hom).map θ.hom ≫ φ'.hom =
          canonical A B (ModuleCat.of A M) ≫ (ModuleCat.extendScalars (i₂ A B).hom).map θ.hom) ∧
      (Module.Invertible B N → Module.Invertible A M) := by
  have inj := (ConcreteCategory.bijective_of_isIso φ'.hom).injective
  let d := datum N φ'.hom inj hcocycle
  let M := d.descended
  let e := (nativeTensor A B M).trans d.equivBaseChange
  have mem := mem_Msub_iff N φ'.hom
  have formula (b : B) (m : M) :
      e.toModuleIso.hom (b ⊗ₜ[A,algebraMap A B] m) = b • (m : N) :=
    d.equivBaseChange_tmul b m
  refine ⟨M, mem, d.isBaseChange, ⟨e.toModuleIso, formula, ?_⟩, ?_⟩
  · apply comparison_square (algebraMap A B) (i₁ A B).hom (i₂ A B).hom
      (i₁_comp_algebraMap_eq A B) (ModuleCat.of A M) (Nc (B := B) N) e.toModuleIso.hom φ'.hom
    intro m
    have unit := (formula 1 m).trans (one_smul B (m : N))
    erw [unit]
    exact (mem _).mp m.property
  · intro h
    exact Module.Invertible.of_isBaseChange_of_faithfullyFlat M.subtype d.isBaseChange

end AlgebraicCurves.Foundations.Algebra.Proofs.FaithfullyFlatDescent

end

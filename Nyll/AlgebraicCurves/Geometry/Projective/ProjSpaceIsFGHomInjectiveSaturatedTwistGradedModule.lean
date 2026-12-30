/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Projective.ProjSpaceSecShiftTwistGradedModuleEquiv
public import Nyll.AlgebraicCurves.Geometry.Projective.HomogeneousChartSections
public import Nyll.SchemeTheory.Cohomology.Cech.ProjSpaceCechGradedFreeHom
import Mathlib.Tactic.Choose

/-! # Finite homogeneous generators after chart localization

On each affine chart of a finite morphism, lift a finite system of module
generators to homogeneous numerators. The functions represented by their
graded span are closed under multiplication by coordinate ratios, hence under
the entire chart algebra. Equality of chart values then clears after a power
of the denominator coordinate.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry.Scheme.Modules.GlueOfCocycle (rO rO_refl rO_rO)

universe u

namespace AlgebraicGeometry.ProjSpace

open CategoryTheory MvPolynomial HomogeneousLocalization HomogeneousChartSections
open ProjSpaceCech ProjSpaceCech.GradedModule
open TwistLocalization
open Stacks.AlgebraicGeometry.ProjPolyChart (X_mem_one)

attribute [local instance] MvPolynomial.gradedAlgebra

namespace FiniteChartSpan

variable {A : Type u} [CommRing A] {n : ℕ}

/-- Keep the ambient module and replace each piece by its homogeneous image. -/
private abbrev imagePieces {D E : GradedModule A n} (u : GradedModule.Hom D E) :
    GradedModule A n where
  M := E.M
  grade e := (D.grade e).map u.toLinearMap
  xMul := E.xMul
  xMul_comm := E.xMul_comm
  xMul_mem_grade j e x hx := by
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hx
    exact Submodule.mem_map.mpr
      ⟨_, D.xMul_mem_grade j e y hy, LinearMap.congr_fun (u.xMul_comm j) y⟩

private def embed {D E : GradedModule A n} (u : GradedModule.Hom D E) :
    GradedModule.Hom (imagePieces u) E where
  toLinearMap := LinearMap.id
  xMul_comm _ := rfl
  mem_grade e x hx := by
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hx
    exact u.mem_grade e y hy

private theorem presented {J : Type} [Fintype J] (δ : J → ℤ) {E : GradedModule A n}
    (u : GradedModule.Hom (GradedModule.pi (fun k => FD A n (δ k))) E) :
    IsFG (imagePieces u) := by
  refine ⟨{ J := J, d₀ := δ, hom := ?_, surj := ?_ }⟩
  · exact { toLinearMap := u.toLinearMap
            mem_grade := fun _ _ hx => Submodule.mem_map_of_mem hx
            xMul_comm := u.xMul_comm }
  intro e x hx
  obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hx
  exact ⟨y, hy, rfl⟩

private theorem included {J : Type} [Fintype J]
    (E : GradedModule A n) (d : J → ℤ) (v : J → E.M)
    (hv : ∀ k, v k ∈ E.grade (- -d k)) (j : J) :
    v j ∈ (imagePieces (fromHomogeneousFamily (fun k => -d k) E v hv)).grade (d j) := by
  classical
  let a := freeSummandInclusion (R := A) (n := n) (fun k => -d k) j
  have one : (1 : MvPolynomial (Fin (n + 1)) A) ∈ (FD A n (-d j)).grade (d j) := by
    change (1 : MvPolynomial (Fin (n + 1)) A) ∈ freeGrade A n (d j + -d j)
    rw [add_neg_cancel, freeGrade_of_nonneg A n le_rfl, Int.toNat_zero]
    exact isHomogeneous_one _ _
  refine Submodule.mem_map.mpr ⟨_, a.mem_grade (d j) _ one, ?_⟩
  change (∑ k, freeLinear E (v k)
    ((Pi.single j (1 : MvPolynomial (Fin (n + 1)) A) : J → _) k)) = v j
  rw [Finset.sum_eq_single j, Pi.single_eq_same, freeLinear_one]
  · intro k _ h
    rw [Pi.single_eq_of_ne h, map_zero]
  · exact fun h => (h (Finset.mem_univ j)).elim

variable {Z : Scheme.{u}} (φ : Z ⟶ Proj (homogeneousSubmodule (Fin (n + 1)) A))

local notation "𝒜" => homogeneousSubmodule (Fin (n + 1)) A
local notation "B" => (φ ≫ ProjSpace.π A n)
local notation "T" => twistGradedModule φ B

private theorem sameChart [IsFinite φ] (j : Fin (n + 1)) (d : ℤ) (hd : 0 ≤ d)
    (x y : twistFam B φ) (hx : x ∈ (T).grade d) (hy : y ∈ (T).grade d)
    (eq : x d j = y d j) : ∃ r : ℕ, ((T).xMul j ^ r) x = ((T).xMul j ^ r) y := by
  have diff : (x - y) d j = 0 := sub_eq_zero.mpr eq
  obtain ⟨k, zero⟩ := killChart φ B j d hd (x - y) (Submodule.sub_mem _ hx hy) diff
  erw [map_sub, sub_eq_zero] at zero
  exact ⟨k, zero⟩




private def represents {D : GradedModule A n} (u : GradedModule.Hom D T)
    (j : Fin (n + 1)) (s : Γ(Z, pullbackChart φ j)) : Prop :=
  ∃ d : ℤ, ∃ x : twistFam B φ, x ∈ (imagePieces u).grade d ∧
    x d j = rO (inf_le_right : (⊤ : Z.Opens) ⊓ pullbackChart φ j ≤ _) s

private theorem raiseDegree {D : GradedModule A n} (u : GradedModule.Hom D T) (j : Fin (n +
  1)) {d b : ℤ} (h : d ≤ b) (x : twistFam B φ)
    (hx : x ∈ (imagePieces u).grade d) : ∃ y ∈ (imagePieces u).grade b, y b j = x d j := by
  let k := (b - d).toNat
  have hk : (k : ℤ) = b - d := Int.toNat_of_nonneg (sub_nonneg.mpr h)
  refine ⟨((T).xMul j ^ k) x, ?_, ?_⟩
  · have mem := xMul_pow_mem_grade (imagePieces u) j k d x hx
    rw [show d + k = b by omega] at mem
    exact mem
  rw [xMul_pow_apply, frameUnit_self, map_one, one_pow, one_mul, show b - k = d by omega]

private theorem addRep {D : GradedModule A n} (u : GradedModule.Hom D T) (j : Fin (n +
  1)) {s t : Γ(Z, pullbackChart φ j)}
    (hs : represents φ u j s) (ht : represents φ u j t) : represents φ u j (s + t) := by
  obtain ⟨a, x, hx, ex⟩ := hs
  obtain ⟨b, y, hy, ey⟩ := ht
  obtain ⟨x', hx', ex'⟩ := raiseDegree φ u j (le_max_left a b) x hx
  obtain ⟨y', hy', ey'⟩ := raiseDegree φ u j (le_max_right a b) y hy
  refine ⟨_, x' + y', Submodule.add_mem _ hx' hy', ?_⟩
  rw [map_add]
  exact congrArg₂ (· + ·) (ex'.trans ex) (ey'.trans ey)

private theorem coefficient {D : GradedModule A n} (u : GradedModule.Hom D T)
    (j : Fin (n + 1)) (t : Γ(Proj 𝒜, standardOpen A n j))
    {s : Γ(Z, pullbackChart φ j)} (hs : represents φ u j s) :
    represents φ u j ((show Γ(Z, pullbackChart φ j) from
      (φ.app (standardOpen A n j)).hom t) * s) := by
  let e := Proj.basicOpenIsoAway 𝒜 (X j) (X_mem_one A n j) one_pos
  have surj := adjoin_range_ratio A n j
  rw [Algebra.adjoin_range_eq_range_aeval, AlgHom.range_eq_top] at surj
  obtain ⟨p, hp⟩ := surj (e.inv.hom t)
  have eq : pullAway φ j (aeval (ratio A n j) p) = (φ.app (standardOpen A n j)).hom t := by
    rw [hp, pullAway_eq]
    exact congrArg (φ.app (standardOpen A n j)).hom
      (congrArg (fun ψ => CommRingCat.Hom.hom ψ t) e.inv_hom_id)
  rw [← eq]
  clear hp eq
  induction p using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨d, x, hx, ex⟩ := hs
    refine ⟨d, a • x, Submodule.smul_mem _ a hx, ?_⟩
    rw [twistFam.smul_apply, ex, aeval_C, map_mul, pullAway_algebraMap]
  | add p q ih ih' =>
    rw [map_add, pullAway_add, add_mul]
    exact addRep φ u j ih ih'
  | mul_X p k ih =>
    obtain ⟨d, x, hx, ex⟩ := ih
    refine ⟨d + 1, _, (imagePieces u).xMul_mem_grade k d x hx, ?_⟩
    change twistXMul φ B k x (d + 1) j = _
    rw [twistXMul_apply, add_sub_cancel_right, ex, map_mul (aeval _) p (X k),
      aeval_X, pullAway_mul, map_mul, map_mul, frameUnit_eq_pullAway]
    erw [map_mul]
    dsimp only
    rw [mul_assoc]
    erw [mul_left_comm]

private theorem saturated [IsFinite φ] {D : GradedModule A n} (u : GradedModule.Hom D T)
    (j : Fin (n + 1))
    (all : ∀ s : Γ(Z, pullbackChart φ j), represents φ u j s) (e : ℤ)
    (x : twistFam B φ) (hx : x ∈ (T).grade e) :
    ∃ k : ℕ, ((T).xMul j ^ k) x ∈ (imagePieces u).grade (e + k) := by
  let back : pullbackChart φ j ≤ (⊤ : Z.Opens) ⊓ pullbackChart φ j := le_inf le_top le_rfl
  obtain ⟨d, y, hy, ey⟩ := all (rO back (x e j))
  rw [rO_rO, rO_refl] at ey
  let b := max 0 (max d e)
  have he : e ≤ b := (le_max_right _ _).trans (le_max_right _ _)
  have hd : d ≤ b := (le_max_left _ _).trans (le_max_right _ _)
  obtain ⟨z, hz, ez⟩ := raiseDegree φ u j hd y hy
  let k := (b - e).toNat
  have hk : (k : ℤ) = b - e := Int.toNat_of_nonneg (sub_nonneg.mpr he)
  have mem := xMul_pow_mem_grade T j k e x hx
  rw [show e + k = b by omega] at mem
  have agree : (((T).xMul j ^ k) x) b j = z b j := by
    rw [xMul_pow_apply, frameUnit_self, map_one, one_pow, one_mul, show b - k = e by omega,
      ez, ey]
  obtain ⟨r, hr⟩ := sameChart φ j b (le_max_left _ _) _ z mem ((embed u).mem_grade b z hz) agree
  refine ⟨r + k, ?_⟩
  rw [pow_add]
  change ((T).xMul j ^ r) (((T).xMul j ^ k) x) ∈ _
  rw [hr, show e + ((r + k : ℕ) : ℤ) = b + r by omega]
  exact xMul_pow_mem_grade (imagePieces u) j r b z hz

private theorem generators [IsFinite φ] (j : Fin (n + 1)) :
    ∃ S : Finset Γ(Z, pullbackChart φ j),
      ∀ {F : GradedModule A n} (w : GradedModule.Hom F T),
        (∀ s ∈ S, represents φ w j s) → ∀ s : Γ(Z, pullbackChart φ j), represents φ w j s := by
  let R : CommRingCat.{u} := Γ(Proj 𝒜, standardOpen A n j)
  let : Algebra R Γ(Z, pullbackChart φ j) := (φ.app (standardOpen A n j)).hom.toAlgebra
  have : Module.Finite R Γ(Z, pullbackChart φ j) :=
    IsFinite.finite_app φ _ ((stdCover A n).isAffineOpen ⟨j⟩)
  obtain ⟨S, span⟩ := Module.Finite.fg_top (R := R) (M := (Γ(Z, pullbackChart φ j) : Type u))
  refine ⟨S, ?_⟩
  intro F w gen s
  have mem : s ∈ Submodule.span R (S : Set Γ(Z, pullbackChart φ j)) := by
    rw [span]
    exact Submodule.mem_top
  induction mem using Submodule.span_induction with
  | mem x hx => exact gen x hx
  | zero => exact ⟨0, 0, Submodule.zero_mem _, (map_zero _).symm⟩
  | add x y _ _ ix iy => exact addRep φ w j ix iy
  | smul t x _ ix => exact coefficient φ w j t ix

end FiniteChartSpan

open FiniteChartSpan in
theorem exists_isFG_hom_injective_saturated_twistGradedModule
    {A : Type u} [CommRing A] {N : ℕ} {X : Scheme.{u}}
    (φ : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) A)) [IsFinite φ]
    (π : X ⟶ Spec (.of A)) (hπ : φ ≫ ProjSpace.π A N = π) :
    ∃ (M' : ProjSpaceCech.GradedModule A N) (ψ : ProjSpaceCech.GradedModule.Hom M'
      (ProjSpace.twistGradedModule φ π)),
      M'.IsFG ∧ Function.Injective ψ.toLinearMap ∧
      ∀ (j : Fin (N + 1)) (e : ℤ), ∀ x ∈ (ProjSpace.twistGradedModule φ π).grade e,
        ∃ k : ℕ, ∃ x' ∈ M'.grade (e + k), ψ.toLinearMap x' = ((ProjSpace.twistGradedModule φ
          π).xMul j ^ k) x := by
  classical
  subst π
  let E := twistGradedModule φ (φ ≫ ProjSpace.π A N)
  choose S span using generators φ
  let G := Σ j : Fin (N + 1), ↥(S j)
  let J := Fin (Fintype.card G)
  let idx : J ≃ G := (Fintype.equivFin G).symm
  choose d v hv ev using fun k : J => liftChart φ (φ ≫ ProjSpace.π A N) (idx k).1 (idx k).2.val
  have degree (k : J) : v k ∈ E.grade (- -d k) := by
    rw [neg_neg]
    exact hv k
  let w := fromHomogeneousFamily (fun k => -d k) E v degree
  have all (j : Fin (N + 1)) : ∀ s : Γ(X, pullbackChart φ j), represents φ w j s := by
    apply span j w
    intro s hs
    obtain ⟨k, hk⟩ := idx.surjective (⟨j, ⟨s, hs⟩⟩ : G)
    refine ⟨d k, v k, included E d v degree k, ?_⟩
    have eq := ev k
    rw [hk] at eq
    exact eq
  refine ⟨imagePieces w, embed w, presented _ w, fun _ _ eq => eq, ?_⟩
  intro j e x hx
  obtain ⟨k, mem⟩ := saturated φ w j (all j) e x hx
  exact ⟨k, _, mem, rfl⟩

end AlgebraicGeometry.ProjSpace

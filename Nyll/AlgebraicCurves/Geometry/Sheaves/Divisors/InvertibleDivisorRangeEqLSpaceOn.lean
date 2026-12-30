/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.UnitRangeEqLSpaceOnZero
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Invertible.InvertibleRationalFrames
public import Nyll.AlgebraicCurves.Models.LocalGeometry.EqRangeStalkEq
public import Nyll.AlgebraicCurves.Models.Charts.FiniteComplIsOpen
public import Nyll.SchemeTheory.Modules.Frames.FrameGeneration

/-! # Recovering a divisor from the greatest values of local sections -/

@[expose] public section

universe u

open CategoryTheory TopologicalSpace AlgebraicCurve

namespace AlgebraicGeometry.Scheme.Modules

namespace RationalCoordinates

variable {X : Scheme.{u}} [IsIntegral X]

/-- A compatible family of embeddings into the function field. -/
structure Chart (M : X.Modules) where
  /-- Read a section as a rational function. -/
  read (U : X.Opens) : Γ(M, U) →+ (X.functionField : Type u)
  /-- Restriction preserves the rational function. -/
  res {U V : X.Opens} [Nonempty V] (i : V ≤ U) (s : Γ(M, U)) :
    read V (M.presheaf.map (homOfLE i).op s) = read U s
  /-- Scaling by a regular function acts by multiplication. -/
  scale (U : X.Opens) [Nonempty U] (a : Γ(X, U)) (s : Γ(M, U)) :
    read U (a • s) = algebraMap Γ(X, U) X.functionField a * read U s
  /-- Reading is injective on nonempty opens. -/
  inj (U : X.Opens) [Nonempty U] : Function.Injective (read U)

variable {M : X.Modules}

theorem normalized (line : IsInvertible M) :
    ∃ (C : Chart M) (U : X.Opens) (s : Γ(M, U)), Nonempty U ∧ IsFrameOn s U ∧ C.read U s = 1 := by
  obtain ⟨U, s, hz, h⟩ := line.exists_frameSection (genericPoint X)
  have : Nonempty U := ⟨⟨_, hz⟩⟩
  let c := (line.frameRationalUnit U s h).val
  have nz : c ≠ 0 := (line.frameRationalUnit U s h).ne_zero
  let F (V : X.Opens) := (AddMonoidHom.mulLeft c⁻¹).comp (line.functionFieldHom V)
  refine ⟨⟨F, ?_, ?_, ?_⟩, U, s, inferInstance, h, ?_⟩
  · intro V W _ i m
    exact congrArg (c⁻¹ * ·) (line.functionFieldHom_restrict i m)
  · intro V _ a m
    change c⁻¹ * line.functionFieldHom V (a • m) = _ * (c⁻¹ * line.functionFieldHom V m)
    rw [line.functionFieldHom_smul, mul_left_comm]
  · intro V _
    exact (mul_right_injective₀ (inv_ne_zero nz)).comp (line.functionFieldHom_injective V)
  · exact inv_mul_cancel₀ nz

variable (C : Chart M)

theorem lift (U : X.Opens) [Nonempty U] (f : X.functionField)
    (localLift : ∀ y : U, ∃ (V : X.Opens) (m : Γ(M, V)), y.val ∈ V ∧ V ≤ U ∧ C.read V m = f) :
    f ∈ Set.range (C.read U) := by
  choose V s mem sub val using localLift
  have ne (y : U) : Nonempty (V y) := ⟨⟨_, mem y⟩⟩
  let F : TopCat.Sheaf Ab X := ⟨M.presheaf, M.isSheaf⟩
  have compatible : TopCat.Presheaf.IsCompatible F.obj V s := by
    intro i j
    have := ne i
    have := ne j
    have := genericOverlap (V i) (V j)
    rw [show Opens.infLELeft (V i) (V j) = homOfLE inf_le_left from Subsingleton.elim _ _,
      show Opens.infLERight (V i) (V j) = homOfLE inf_le_right from Subsingleton.elim _ _]
    apply C.inj (V i ⊓ V j)
    exact (C.res inf_le_left (s i)).trans ((val i).trans ((val j).symm.trans
      (C.res inf_le_right (s j)).symm))
  obtain ⟨m, hm, _⟩ := TopCat.Sheaf.existsUnique_gluing' F V U (fun y => homOfLE (sub y))
    (fun y hy => Opens.mem_iSup.mpr ⟨⟨y, hy⟩, mem ⟨y, hy⟩⟩) s compatible
  obtain ⟨z⟩ := ‹Nonempty U›
  have := ne z
  exact ⟨m, (C.res (sub z) m).symm.trans ((congrArg (C.read (V z)) (hm z)).trans (val z))⟩

variable {K : Type u} [Field K] (x : X ⟶ Spec (.of K)) [IsSeparated x]
  [SmoothOfRelativeDimension 1 x]

/-- Valuations of local sections around a place. -/
noncomputable def values :
    let _ := (baseToFunctionField x).toAlgebra
    Place K X.functionField → Set (WithZero (Multiplicative ℤ)) :=
  let _ := (baseToFunctionField x).toAlgebra
  fun v => {b | ∃ (U : X.Opens) (s : Γ(M, U)), v ∈ placesOf x U ∧ v.adicValuation (C.read U s) = b}

theorem greatest (U : X.Opens) (s : Γ(M, U)) (y : X) (hy : y ∈ U)
    (gen : ∀ (W : X.Opens) (h : W ≤ U), y ∈ W → ∀ m : Γ(M, W),
      ∃ a : Γ(X, W), m = a • M.presheaf.map (homOfLE h).op s) :
    let _ := (baseToFunctionField x).toAlgebra
    ∀ v : Place K X.functionField, y ∈ placeCentres x v →
      IsGreatest (values C x v) (v.adicValuation (C.read U s)) := by
  intro alg v hv
  refine ⟨⟨U, s, ⟨y, hy, hv⟩, rfl⟩, ?_⟩
  rintro _ ⟨V, t, ⟨z, hz, h⟩, rfl⟩
  have same := eq_of_range_stalk_eq x y z (hv.2.trans h.2.symm)
  subst z
  obtain ⟨W, aff, mem, sub⟩ := exists_isAffineOpen_mem_and_subset
    (show y ∈ (U ⊓ V : X.Opens) from ⟨hy, hz⟩)
  have : Nonempty W := ⟨⟨_, mem⟩⟩
  have i : W ≤ U := sub.trans inf_le_left
  have j : W ≤ V := sub.trans inf_le_right
  obtain ⟨a, eq⟩ := gen W i mem (M.presheaf.map (homOfLE j).op t)
  have reg : algebraMap Γ(X, W) X.functionField a ∈ Set.range
      (algebraMap Γ(X, W) X.functionField) := Set.mem_range_self a
  rw [regularFunctions x W aff] at reg
  have bound := mem_lSpaceOn_iff.mp reg v ⟨y, mem, hv⟩
  rw [zero_apply, WithZero.exp_zero] at bound
  rw [← C.res j t, eq, C.scale, C.res, Valuation.map_mul]
  exact (mul_le_mul_left bound _).trans_eq (one_mul _)

theorem maximum (U : X.Opens) (s : Γ(M, U)) (hs : IsFrameOn s U) :
    let _ := (baseToFunctionField x).toAlgebra
    ∀ v ∈ placesOf x U, IsGreatest (values C x v) (v.adicValuation (C.read U s)) := by
  rintro alg v ⟨y, hy, hv⟩
  refine greatest C x U s y hy (fun W i _ m => ?_) v hv
  obtain ⟨a, eq⟩ := (hs i i).surjective m
  exact ⟨a, eq.symm⟩

theorem divisorOfMaxima [QuasiCompact x] (line : IsInvertible M)
    (U : X.Opens) [Nonempty U] (s : Γ(M, U)) (hs : IsFrameOn s U) (one : C.read U s = 1) :
    let _ := (baseToFunctionField x).toAlgebra
    ∃ D : Divisor K X.functionField, ∀ v ∈ placesOf x ⊤,
      IsGreatest (values C x v) (WithZero.exp (D v)) := by
  classical
  intro alg
  have coeff (v : Place K X.functionField) : ∃ d : ℤ,
      (v ∈ placesOf x ⊤ → IsGreatest (values C x v) (WithZero.exp d)) ∧
      (d ≠ 0 → ∃ z ∈ (U : Set X)ᶜ, z ∈ placeCentres x v) := by
    by_cases inside : v ∈ placesOf x U
    · have good := maximum C x U s hs v inside
      rw [one, map_one] at good
      exact ⟨0, fun _ => by rw [WithZero.exp_zero]; exact good, fun h => (h rfl).elim⟩
    by_cases onX : v ∈ placesOf x ⊤
    · obtain ⟨z, _, hv⟩ := onX
      obtain ⟨V, a, mem, ha⟩ := line.exists_frameSection z
      have : Nonempty V := ⟨⟨z, mem⟩⟩
      have nz : C.read V a ≠ 0 :=
        fun e => frameSection_ne_zero ha (C.inj V (e.trans (map_zero _).symm))
      refine ⟨-v.ord (C.read V a), fun _ => ?_, fun _ =>
        ⟨z, fun hz => inside ⟨z, hz, hv⟩, hv⟩⟩
      rw [← v.adicValuation_eq_exp_neg_ord nz]
      exact maximum C x V a ha v ⟨z, mem, hv⟩
    exact ⟨0, fun h => (onX h).elim, fun h => (h rfl).elim⟩
  choose d best centre using coeff
  obtain ⟨u⟩ := ‹Nonempty U›
  have finite := finite_compl_of_isOpen x U ⟨u.val, u.property⟩
  have fibres (z : X) (_ : z ∈ (U : Set X)ᶜ) :
      {v : Place K X.functionField | z ∈ placeCentres x v}.Finite := by
    apply Set.Subsingleton.finite
    intro a ha b hb
    exact Place.ext (ValuationSubring.toSubring_injective (ha.2.symm.trans hb.2))
  have support : (Function.support d).Finite := by
    refine (finite.biUnion fibres).subset ?_
    intro v nz
    obtain ⟨z, out, hv⟩ := centre v nz
    exact Set.mem_biUnion out hv
  exact ⟨Finsupp.ofSupportFinite d support, best⟩

theorem imageOfMaxima (line : IsInvertible M) (U : X.Opens) [Nonempty U] :
    let _ := (baseToFunctionField x).toAlgebra
    ∀ D : Divisor K X.functionField,
      (∀ v ∈ placesOf x ⊤, IsGreatest (values C x v) (WithZero.exp (D v))) →
      Set.range (C.read U) = (lSpaceOn (placesOf x U) D : Set X.functionField) := by
  intro alg D best
  apply Set.Subset.antisymm
  · rintro _ ⟨s, rfl⟩
    exact mem_lSpaceOn_iff.mpr fun v hv =>
      (best v (placesOf_mono x (le_top : U ≤ ⊤) hv)).2 ⟨U, s, hv, rfl⟩
  intro f hf
  apply lift C U f
  intro y
  obtain ⟨V, t, mem, frame⟩ := line.exists_frameSection y.val
  obtain ⟨W, aff, here, sub⟩ := exists_isAffineOpen_mem_and_subset
    (show y.val ∈ (U ⊓ V : X.Opens) from ⟨y.property, mem⟩)
  have : Nonempty W := ⟨⟨y.val, here⟩⟩
  have i : W ≤ U := sub.trans inf_le_left
  have j : W ≤ V := sub.trans inf_le_right
  let a := M.presheaf.map (homOfLE j).op t
  have basis : IsFrameOn a W := (frame.map (homOfLE j)).mono j
  have nz : C.read W a ≠ 0 := fun eq =>
    frameSection_ne_zero basis (C.inj W (eq.trans (map_zero _).symm))
  have ratio : f / C.read W a ∈ Set.range (algebraMap Γ(X, W) X.functionField) := by
    rw [regularFunctions x W aff]
    apply mem_lSpaceOn_iff.mpr
    intro v hv
    have eq := (maximum C x W a basis v hv).unique (best v (placesOf_mono x le_top hv))
    rw [zero_apply, WithZero.exp_zero, map_div₀]
    apply (div_le_one₀ (pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr nz))).mpr
    rw [eq]
    exact mem_lSpaceOn_iff.mp hf v (placesOf_mono x i hv)
  obtain ⟨b, hb⟩ := ratio
  exact ⟨W, b • a, here, i, by rw [C.scale, hb, div_mul_cancel₀ _ nz]⟩

end RationalCoordinates

open RationalCoordinates

theorem IsInvertible.exists_divisor_range_eq_lSpaceOn
    {K : Type u} [Field K] {X : Scheme.{u}} (x : X ⟶ Spec (CommRingCat.of K))
    [IsIntegral X] [IsSeparated x] [QuasiCompact x] [SmoothOfRelativeDimension 1 x]
    (M : X.Modules) (hM : Scheme.Modules.IsInvertible M) :
    let _ := (AlgebraicCurve.baseToFunctionField x).toAlgebra
    ∃ (D : AlgebraicCurve.Divisor K X.functionField) (φ : ∀ U : X.Opens, Γ(M, U) →+ (X.functionField
        : Type u)),
      (∀ (U V : X.Opens) (h : V ≤ U), Nonempty V →
          ∀ m : Γ(M, U), φ V (M.presheaf.map (homOfLE h).op m) = φ U m) ∧
      (∀ (U : X.Opens) [Nonempty U] (a : Γ(X, U)) (m : Γ(M, U)),
          φ U (a • m) = algebraMap Γ(X, U) X.functionField a * φ U m) ∧
      (∀ U : X.Opens, Nonempty U → Function.Injective (φ U)) ∧
      (∀ U : X.Opens, IsAffineOpen U → Nonempty U →
          Set.range (φ U) = (AlgebraicCurve.lSpaceOn (AlgebraicCurve.placesOf x U) D : Set
              X.functionField)) ∧
      (∀ (U : X.Opens) (s : Γ(M, U)) (y : X), y ∈ U → IsClosed ({y} : Set X) →
          (∀ (W : X.Opens) (h : W ≤ U), y ∈ W → ∀ m : Γ(M, W), ∃ a : Γ(X, W), m = a • M.presheaf.map
              (homOfLE h).op s) →
          ∀ v : AlgebraicCurve.Place K X.functionField,
            (algebraMap (X.presheaf.stalk y) X.functionField).range = v.toValuationSubring.toSubring
                →
            WithZero.exp (D v) = v.adicValuation (φ U s)) :=
  by
    intro alg
    obtain ⟨C, U, s, ne, hs, one⟩ := normalized hM
    obtain ⟨D, best⟩ := divisorOfMaxima C x hM U s hs one
    refine ⟨D, C.read, fun _ _ i _ m => C.res i m, fun W _ => C.scale W,
      fun W _ => C.inj W, fun W _ _ => imageOfMaxima C x hM W D best, ?_⟩
    intro W t y mem closed gen v hv
    exact (best v ⟨y, trivial, closed, hv⟩).unique (greatest C x W t y mem gen v ⟨closed, hv⟩)

end AlgebraicGeometry.Scheme.Modules

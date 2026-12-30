/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.PointedPicard
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelTwoKernels

/-! # Two affine alternatives on the Abel image of a compact curve -/

public section

universe u

namespace AlgebraicCurve.Pic0

open Divisor

variable {K F : Type u} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
  [IsCurveOver K F] {A B : Type*} [AddCommGroup A] [AddCommGroup B]
  (p : Place K F)

local notation "d" => IsCurveOver.deg_eq_one_of_isAlgClosed p
local notation "a" => placeDifference p d

private noncomputable def affinePicardHom (f : Pic0 K F →+ A) (c : A) : Pic K F →+ A where
  toFun z := f (pointedClass p d z) - H1Gm.degree K F z • c
  map_zero' := by rw [map_zero, map_zero, map_zero, zero_smul, sub_zero]
  map_add' x y := by rw [map_add, map_add, map_add, add_smul, add_sub_add_comm]

private theorem affinePicardHom_point (f : Pic0 K F →+ A) (c : A) (v : Place K F) :
    affinePicardHom p f c (H1Gm.mk (Finsupp.single v 1)) = 0 ↔ f (a v) = c := by
  change f (a v) - H1Gm.degree K F (H1Gm.mk (Finsupp.single v 1)) • c = 0 ↔ _
  rw [H1Gm.degree_mk, degree_single, IsCurveOver.deg_eq_one_of_isAlgClosed, Nat.cast_one,
    mul_one, one_smul, sub_eq_zero]

variable [Algebra.EssFiniteType K F]

private theorem affinePicardHom_zero_of_infinite
    (f : Pic0 K F →+ A) (g : Pic0 K F →+ B) (c : A) (b : B)
    (hker : Set.Finite {z : Pic0 K F | f z = 0 ∧ g z = 0})
    (S : Set (Place K F)) (hs : S.Finite) (h : ∀ v ∉ S, f (a v) = c ∨ g (a v) = b)
    (hi : Set.Infinite {v | f (a v) = c}) : f = 0 ∧ c = 0 := by
  let u := affinePicardHom p f c
  let w := affinePicardHom p g b
  have hj : Set.Finite {z : Pic K F | u z = 0 ∧ w z = 0 ∧ H1Gm.degree K F z = 0} := by
    refine (hker.image (H1Gm.ofPic0 K F)).subset ?_
    rintro z ⟨hu, hw, hz⟩
    obtain ⟨x, rfl, -⟩ := H1Gm.uniqueLift K F z hz
    refine ⟨x, ⟨?_, ?_⟩, rfl⟩
    · change f (pointedClass p d (H1Gm.ofPic0 K F x)) - H1Gm.degree K F _ • c = 0 at hu
      rwa [pointedClass_ofPic0, hz, zero_smul, sub_zero] at hu
    · change g (pointedClass p d (H1Gm.ofPic0 K F x)) - H1Gm.degree K F _ • b = 0 at hw
      rwa [pointedClass_ofPic0, hz, zero_smul, sub_zero] at hw
  have hz := vanishes_of_infinite_kernel_and_alternative u w hj S hs
    (hi.mono fun v hv => (affinePicardHom_point p f c v).mpr hv)
    (fun v hv => (h v hv).imp (affinePicardHom_point p f c v).mpr
      (affinePicardHom_point p g b v).mpr)
  have hf : f = 0 := by
    apply AddMonoidHom.ext
    intro z
    have ht := hz (H1Gm.ofPic0 K F z) (H1Gm.degree_ofPic0 K F z)
    change f (pointedClass p d (H1Gm.ofPic0 K F z)) - H1Gm.degree K F _ • c = 0 at ht
    rw [pointedClass_ofPic0, H1Gm.degree_ofPic0, zero_smul, sub_zero] at ht
    exact ht
  obtain ⟨v, hv⟩ := hi.nonempty
  exact ⟨hf, (show f (a v) = c from hv).symm.trans (DFunLike.congr_fun hf _)⟩

/-- If the entire Abel image except finitely many points lies in the
union of two cosets with finite kernel intersection, one of the two
cosets is the whole group. -/
theorem eq_zero_or_eq_zero_of_abel_alternative
    (f : Pic0 K F →+ A) (g : Pic0 K F →+ B) (c : A) (b : B)
    (hker : Set.Finite {z : Pic0 K F | f z = 0 ∧ g z = 0})
    (S : Set (Place K F)) (hs : S.Finite) (h : ∀ v ∉ S, f (a v) = c ∨ g (a v) = b) :
    f = 0 ∧ c = 0 ∨ g = 0 ∧ b = 0 := by
  have : Infinite (Place K F) := IsCurveOver.infinite_places p
  have hi : Set.Infinite ({v | f (a v) = c} ∪ {v | g (a v) = b}) := by
    refine hs.infinite_compl.mono fun v hv => h v hv
  rcases Set.infinite_union.mp hi with h₁ | h₂
  · exact .inl (affinePicardHom_zero_of_infinite p f g c b hker S hs h h₁)
  · exact .inr (affinePicardHom_zero_of_infinite p g f b c
      (hker.subset fun _ e => And.symm e) S hs (fun v hv => (h v hv).symm) h₂)

end AlgebraicCurve.Pic0

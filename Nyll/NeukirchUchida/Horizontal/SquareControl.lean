/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Horizontal.SquareKernel
public import Nyll.NeukirchUchida.Horizontal.SquareDescent

/-!
# The square-class reduction for a transcendence-degree step

The classes surviving geometric extension are bounded on the relative curve.
The other classes come from the relative constants. Their images can be
controlled after a single finite extension of the constant field.
-/

public section

namespace Nyll.NeukirchUchida.Horizontal

open IntermediateField KummerMap

variable {K F E A : Type*} [Field K] [Field F] [Field E] [Field A]

private theorem finite_square_extend (F : Type*) [Field F] [Algebra K F]
    {s : Set Kˣ} (h : (classOf 2 '' s).Finite) : (squareExtend F '' s).Finite := by
  let f := Units.map (algebraMap K F).toMonoidHom
  let g : Classes 2 K →* Classes 2 F := QuotientGroup.map _ _ f (by
    rintro _ ⟨x, rfl⟩
    exact ⟨f x, (map_pow f x 2).symm⟩)
  exact (h.image g).subset (by rintro _ ⟨x, hx, rfl⟩; exact ⟨_, ⟨x, hx, rfl⟩, rfl⟩)

/-- Extending a square class through a tower agrees with direct extension. -/
theorem squareExtend_tower (F E : Type*) [Field F] [Field E]
    [Algebra K F] [Algebra K E] [Algebra F E] [IsScalarTower K F E] (x : Kˣ) :
    squareExtend E (Units.map (algebraMap K F).toMonoidHom x) = squareExtend E x := by
  apply congrArg (classOf 2)
  exact Units.ext (IsScalarTower.algebraMap_apply K F E (x : K)).symm

variable (K F E)

/-- To bound square classes in an extension of `K`, it suffices to bound
their images in a single finite extension of `K`. -/
theorem finite_constant_squares [CharZero K] [Algebra K E] [FiniteDimensional K E]
    [Algebra K F] {s : Set Kˣ} (hs : ∀ x ∈ s, ∀ y ∈ s, x / y ∈ s)
    (h : (squareExtend E '' s).Finite) :
    (squareExtend F '' s).Finite := by
  apply finite_image_of_kernel (squareExtend E) (squareExtend F) hs h
  exact (finite_square_extend F (finite_square_kernel E K)).subset
    (Set.image_mono fun _ hx ↦ hx.2)

variable (A) [Algebra K F] [Algebra F A] [Algebra K A] [IsScalarTower K F A] [IsGalois F A]
    [CharZero F]

/-- Separate a square class into a geometric part and a relative constant
part. Each part requires only a finite bound. -/
theorem finite_squares_of_relative (T : Type*) [Field T] [Algebra F T]
    (P : Fˣ → Prop) (hd : ∀ {x y}, P x → P y → P (x / y))
    (hm : ∀ {x}, P x → ∀ y : Fˣ, P (x * y ^ 2))
    (hg : (squareExtend (adjoin F (algebraicClosure K A : Set A)) '' {x : Fˣ | P x}).Finite)
    (hc : (squareExtend T '' (Units.map (algebraMap (algebraicClosure K F) F).toMonoidHom ''
      {x : (algebraicClosure K F)ˣ |
        P (Units.map (algebraMap (algebraicClosure K F) F).toMonoidHom x)})).Finite) :
    (squareExtend T '' {x : Fˣ | P x}).Finite := by
  apply finite_image_of_kernel _ _ (fun _ hx _ hy ↦ hd hx hy) hg
  refine hc.subset ?_
  rintro _ ⟨x, ⟨hx, hx'⟩, rfl⟩
  obtain ⟨y, hy⟩ := (squareExtend_eq_one_iff _ _).mp hx'
  obtain ⟨b, hb, hc⟩ := square_descent K x.ne_zero
    (show (y : A) ^ 2 = algebraMap F A (x : F) from congrArg Subtype.val hy) y.property
  let c : algebraicClosure K F := ⟨(x : F) / b ^ 2, mem_algebraicClosure_iff.mpr hc⟩
  let u := Units.mk0 c (show c ≠ 0 from fun h ↦
    div_ne_zero x.ne_zero (pow_ne_zero _ hb) (congrArg Subtype.val h))
  have he : Units.map (algebraMap (algebraicClosure K F) F).toMonoidHom u =
      x * (Units.mk0 b hb)⁻¹ ^ 2 := by
    apply Units.ext
    change (x : F) / b ^ 2 = _
    rw [div_eq_mul_inv, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val,
      Units.val_mk0, inv_pow]
  refine ⟨_, ⟨u, ?_, rfl⟩, ?_⟩
  · change P _
    rw [he]
    exact hm hx _
  rw [he, map_mul]
  have h₀ : squareExtend T ((Units.mk0 b hb)⁻¹ ^ 2) = 1 := by
    refine (squareExtend_eq_one_iff _ _).mpr ⟨algebraMap F T (((Units.mk0 b hb)⁻¹ : Fˣ) : F), ?_⟩
    rw [Units.val_pow_eq_pow_val, map_pow]
  rw [h₀]
  exact mul_one (squareExtend T x)

end Nyll.NeukirchUchida.Horizontal

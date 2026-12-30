/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Horizontal.UnramifiedFinite
public import Nyll.NeukirchUchida.Horizontal.FlagInertia
public import Nyll.NeukirchUchida.Horizontal.GeometricTests

/-!
# Recognizing the geometric kernel by horizontal quadratic characters

An arithmetic image nontrivial on the geometric kernel creates infinitely
many distinct restrictions of characters at a single open level. Inertia
forces each such character to come from one of finitely many geometric
square classes, and that class determines the restriction.
-/

public section

namespace Nyll.NeukirchUchida.Horizontal

open IntermediateField KummerMap

variable {Ω : Type*} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω]
    {K A : Type*} [Field K] [CharZero K] [Field A] [CharZero A] [Algebra K A]
    (i : Ω →+* A) (U : OpenSubgroup Gal(A/K))

local notation "D" => fixedField U.toSubgroup
local notation "R" => adjoin D (algebraicClosure ℚ A : Set A)
local notation "N" => MonoidHom.ker (constantsAction K i)

private theorem fixed_constants [IsAlgClosed A] (g : Gal(A/K)) (hg : g ∈ N)
    {z : A} (hz : z ∈ algebraicClosure ℚ A) : g z = z := by
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed ℚ
  let : Algebra Ω A := i.toAlgebra
  have hz' : z ∈ algebraicClosure Ω A :=
    mem_algebraicClosure_iff'.mpr (mem_algebraicClosure_iff'.mp hz).tower_top
  rw [(IsAlgClosed.algebraicClosure_eq_bot_iff Ω A).mpr inferInstance] at hz'
  obtain ⟨x, rfl⟩ := mem_bot.mp hz'
  change g (i x) = i x
  rw [← constantsAction_apply, show constantsAction K i g = 1 from hg, AlgEquiv.one_apply]

private theorem fixed_compositum [IsAlgClosed A] (g : (N).subgroupOf U.toSubgroup)
    (z : R) : g.val.val z = z := by
  let σ := g.val.val
  refine adjoin_induction D (s := (algebraicClosure ℚ A : Set A))
    (motive := fun z _ ↦ σ z = z) (fun _ h ↦ fixed_constants i σ g.property h)
    (fun d ↦ (mem_fixedField_iff _ _).mp d.property _ g.val.property)
    (fun x y _ _ hx hy ↦ ?_) (fun x _ hx ↦ ?_) (fun x y _ _ hx hy ↦ ?_) z.property
  · rw [map_add, hx, hy]
  · rw [map_inv₀, hx]
  rw [map_mul, hx, hy]

private theorem same_radical [IsAlgClosed A] {x x' : Dˣ} {y y' : A}
    (hy : y ≠ 0) (hy' : y' ≠ 0)
    (hx : y ^ 2 = algebraMap D A (x : D)) (hx' : y' ^ 2 = algebraMap D A (x' : D))
    (he : squareExtend R x = squareExtend R x') (g : (N).subgroupOf U.toSubgroup) :
    g.val.val y = y ↔ g.val.val y' = y' := by
  obtain ⟨z, hz⟩ := class_eq_iff.mp he
  have hs : (y / y') ^ 2 = (z : A) ^ 2 := by rw [div_pow, hx, hx']; exact hz.symm
  have hf : g.val.val (y / y') = y / y' := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h | h
    · rw [h, fixed_compositum i U g z]
    rw [h, map_neg, fixed_compositum i U g z]
  rw [map_div₀] at hf
  constructor
  · intro h
    rw [h, div_eq_mul_inv, div_eq_mul_inv] at hf
    exact inv_injective (mul_left_cancel₀ hy hf)
  intro h
  rw [h] at hf
  exact (div_left_inj₀ hy').mp hf

variable [IsAlgClosure K A] [Algebra.EssFiniteType ℚ K]

/-- Characters of a fixed open level unramified at flags have only
finitely many restrictions to the geometric kernel. -/
theorem finite_quadraticRestrictions (M : Subgroup Gal(A/K))
    (h : ∀ χ : U → ZMod 2, Continuous χ → (∀ g t, χ (g * t) = χ g + χ t) →
      (∀ g : U, g.val ∈ M → χ g = 0) → VanishesOnFlags i U χ) :
    (quadraticRestrictions N M U).Finite := by
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed K
  have : FiniteDimensional K D :=
    finiteDimensional_fixedField_of_isOpen U.toSubgroup U.isOpen
  have : Algebra.EssFiniteType ℚ D := Algebra.EssFiniteType.comp ℚ K D
  let S := quadraticRestrictions N M U
  let T := squareExtend R '' {x : Dˣ | FlagEven x}
  have : Finite T := Set.finite_coe_iff.mpr (finite_unramified D A)
  have data (χ : S) : ∃ x : Dˣ, FlagEven x ∧ ∃ y : A, y ≠ 0 ∧
      y ^ 2 = algebraMap D A (x : D) ∧
      ∀ g : (N).subgroupOf U.toSubgroup, χ.val g = 0 ↔ g.val.val y = y := by
    obtain ⟨ψ, hc, ha, hf, he⟩ := χ.property
    obtain ⟨x, hx, y, hy, hsq, hfix⟩ := flag_radical U ψ hc ha (h ψ hc ha hf)
    exact ⟨x, hx, y, hy, hsq, fun g ↦ by rw [he]; exact hfix _⟩
  choose x hx y hy hsq hfix using data
  let p : S → T := fun χ ↦ ⟨_, x χ, hx χ, rfl⟩
  apply Set.finite_coe_iff.mp
  apply Finite.of_injective p
  intro χ ψ he
  apply Subtype.ext
  funext g
  apply (show ∀ a b : ZMod 2, (a = 0 ↔ b = 0) → a = b by decide)
  rw [hfix, hfix]
  exact same_radical i U (hy χ) (hy ψ) (hsq χ) (hsq ψ) (congrArg Subtype.val he) g

omit [CharZero A] in
/-- An open arithmetic projection factors through the constants if the
associated quadratic characters vanish on inertia at all the flags. -/
theorem le_arithmetic_kernel_of_characters (K : Type*) [Field K] [CharZero K]
    [Algebra K A] [IsAlgClosure K A] [Algebra.EssFiniteType ℚ K]
    (i : Ω →+* A) (f : Gal(A/K) →* Gal(Ω/ℚ)) (hf : Continuous f) (ho : IsOpen (Set.range f))
    (h : ∀ (U : OpenSubgroup Gal(A/K)) (χ : U → ZMod 2), Continuous χ →
      (∀ g t, χ (g * t) = χ g + χ t) →
      (∀ g : U, g.val ∈ f.ker → χ g = 0) → VanishesOnFlags i U χ) :
    (constantsAction K i).ker ≤ f.ker := by
  have : CharZero A := charZero_of_injective_ringHom i.injective
  by_contra hn
  obtain ⟨U, hU⟩ := infinite_quadraticRestrictions f _ hf ho hn
  exact hU (finite_quadraticRestrictions i U f.ker (h U))

end Nyll.NeukirchUchida.Horizontal

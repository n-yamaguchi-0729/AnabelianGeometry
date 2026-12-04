/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.AffineCurves.MultiplicativeLine.LaurentKummerArithmeticAction
public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.AffineCurves.MultiplicativeLine.LaurentKummerArithmeticFiber
public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.AffineCurves.MultiplicativeLine.LaurentKummerFiberGalois
public import Nyll.GaloisCohomology.Kummer.Concrete.RootCharacters
public import Mathlib.Algebra.Polynomial.Monomial
public import Mathlib.FieldTheory.IsSepClosed

/-!
# Laurent evaluation at a normalized cusp and at an affine puncture

The coordinate u = 1 - z/b gives an actual rational point of the Laurent
chart at z = a when a ≠ b. At z = 0 the distinguished radical one is fixed.
At z = a the Galois quotient of the radical of the actual arithmetic fibre
is the root cocycle of the complement scalar.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open _root_.KummerTheory

namespace AnabelianGeometry.GeometricFundamentalGroup

universe u

variable {K : Type u} [Field K] {L : Type u} [Field L] [Algebra K L]

/-- The map from the Laurent chart with coordinate u to the affine line
with coordinate z = b(1-u). -/
noncomputable def laurentAffineComplementChart (b : Kˣ) :
    Spec (.of (LaurentPolynomial K)) ⟶ Spec (.of (Polynomial K)) :=
  Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom LaurentPolynomial.C
    (LaurentPolynomial.C (b : K) * (1 - LaurentPolynomial.T 1))))

/-- The actual Laurent point of complement scalar 1-a/b maps to the
affine rational point with coordinate a. -/
theorem laurentKummerPoint_comp_affineComplementChart
    (b : Kˣ) (a : K) (q : Kˣ) (hq : (q : K) = 1 - a / (b : K)) :
    laurentKummerPoint (L := K) q ≫ laurentAffineComplementChart b =
      Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom a)) := by
  dsimp only [laurentKummerPoint, laurentAffineComplementChart]
  rw [← Spec.map_comp]
  apply congrArg (fun f : Polynomial K →+* K => Spec.map (CommRingCat.ofHom f))
  apply Polynomial.ringHom_ext
  · intro c
    change laurentScalarEvaluation (L := K) q
        (Polynomial.eval₂ LaurentPolynomial.C
          (LaurentPolynomial.C (b : K) * (1 - LaurentPolynomial.T 1)) (Polynomial.C c)) =
      Polynomial.eval a (Polynomial.C c)
    simp only [Polynomial.eval₂_C, Polynomial.eval_C, laurentScalarEvaluation,
      LaurentPolynomial.eval₂_C, Algebra.algebraMap_self_apply]
  · change laurentScalarEvaluation (L := K) q
        (Polynomial.eval₂ LaurentPolynomial.C
          (LaurentPolynomial.C (b : K) * (1 - LaurentPolynomial.T 1)) Polynomial.X) =
      Polynomial.eval a Polynomial.X
    have hc : laurentScalarEvaluation (L := K) q (LaurentPolynomial.C (b : K)) = (b : K) := by
      simp only [laurentScalarEvaluation, LaurentPolynomial.eval₂_C, Algebra.algebraMap_self_apply]
    rw [Polynomial.eval₂_X, Polynomial.eval_X, map_mul, map_sub, map_one, hc,
      laurentScalarEvaluation_coordinate, Algebra.algebraMap_self_apply, hq]
    rw [sub_sub_self, mul_comm, div_mul_cancel₀ _ b.ne_zero]

/-- The Laurent point of value one is the normalized affine point z=0. -/
theorem laurentKummerPoint_one_comp_affineComplementChart (b : Kˣ) :
    laurentKummerPoint (L := K) (1 : Kˣ) ≫ laurentAffineComplementChart b =
      Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : K))) :=
  laurentKummerPoint_comp_affineComplementChart b 0 1
    (by simp only [Units.val_one, zero_div, sub_zero])

section ArithmeticRoot

variable [CharZero K] [IsSepClosed L]

/-- The radical coordinate of an actual arithmetic Laurent fibre point,
viewed as a unit. -/
noncomputable def laurentKummerArithmeticRoot
    (n : ℕ) (hn : 0 < n) (q : Kˣ)
    (x : (fib K L).obj (laurentKummerArithmeticFiber n hn q)) : Lˣ :=
  let f := laurentKummerArithmeticFiberEquiv n hn q x
  Units.mk0 (f.val (AdjoinRoot.root _)) (laurentKummerFiber_root_ne_zero hn.ne' q f)

/-- The actual radical coordinate satisfies the specialized Kummer equation. -/
theorem laurentKummerArithmeticRoot_pow
    (n : ℕ) (hn : 0 < n) (q : Kˣ)
    (x : (fib K L).obj (laurentKummerArithmeticFiber n hn q)) :
    laurentKummerArithmeticRoot n hn q x ^ n =
      Units.map (algebraMap K L).toMonoidHom q := by
  apply Units.ext
  exact laurentKummerFiberHom_root_pow n q (laurentKummerArithmeticFiberEquiv n hn q x)

/-- The Galois action on the radical coordinate is its literal action
on the arithmetic fibre. -/
theorem laurentKummerArithmeticRoot_smul
    (n : ℕ) (hn : 0 < n) (q : Kˣ) (σ : L ≃ₐ[K] L)
    (x : (fib K L).obj (laurentKummerArithmeticFiber n hn q)) :
    laurentKummerArithmeticRoot n hn q (σ • x) =
      σ • laurentKummerArithmeticRoot n hn q x := by
  apply Units.ext
  change (laurentKummerArithmeticFiberEquiv n hn q (σ • x)).val (AdjoinRoot.root _) =
    σ ((laurentKummerArithmeticFiberEquiv n hn q x).val (AdjoinRoot.root _))
  exact congrArg (fun f : LaurentKummerFiberHom (L := L) n q => f.val (AdjoinRoot.root _))
    (laurentKummerArithmeticFiberEquiv_smul n hn q σ x)

/-- An actual Laurent fibre point is determined by its radical coordinate. -/
theorem laurentKummerArithmeticRoot_injective
    (n : ℕ) (hn : 0 < n) (q : Kˣ) :
    Function.Injective (laurentKummerArithmeticRoot (L := L) n hn q) := by
  intro x y h
  apply (laurentKummerArithmeticFiberEquiv n hn q).injective
  apply (laurentKummerFiberEquivRoots n q).injective
  apply Subtype.ext
  exact congrArg Units.val h

/-- A specified radical gives an actual arithmetic fibre point. -/
theorem exists_laurentKummerArithmeticFiber_point_of_root
    (n : ℕ) (hn : 0 < n) (q : Kˣ) (r : Lˣ)
    (hr : r ^ n = Units.map (algebraMap K L).toMonoidHom q) :
    ∃ x : (fib K L).obj (laurentKummerArithmeticFiber n hn q),
      laurentKummerArithmeticRoot n hn q x = r := by
  let f : LaurentKummerFiberHom (L := L) n q :=
    laurentKummerFiberHomOfRoot n q (r : L) (congrArg Units.val hr)
  let e := laurentKummerArithmeticFiberEquiv (L := L) n hn q
  refine ⟨e.symm f, Units.ext ?_⟩
  change (e (e.symm f)).val (AdjoinRoot.root _) = (r : L)
  rw [e.apply_symm_apply]
  simp only [f, laurentKummerFiberHomOfRoot, AdjoinRoot.lift_root]

/-- The actual Laurent fibre over the normalized point has a
Galois-fixed point of radical one. -/
theorem exists_laurentKummerArithmeticFiber_one_fixed
    (n : ℕ) (hn : 0 < n) :
    ∃ x : (fib K L).obj (laurentKummerArithmeticFiber n hn (1 : Kˣ)),
      laurentKummerArithmeticRoot n hn (1 : Kˣ) x = 1 ∧
        ∀ σ : L ≃ₐ[K] L, σ • x = x := by
  obtain ⟨x, hx⟩ := exists_laurentKummerArithmeticFiber_point_of_root
    (K := K) n hn (1 : Kˣ) (1 : Lˣ) (by simp only [one_pow, map_one])
  refine ⟨x, hx, ?_⟩
  intro σ
  apply laurentKummerArithmeticRoot_injective n hn (1 : Kˣ)
  rw [laurentKummerArithmeticRoot_smul, hx, smul_one]

/-- The ratio measured on the actual arithmetic Laurent fibre is the
finite Kummer root cocycle of the specialized Laurent scalar. -/
theorem laurentKummerArithmeticRoot_quotient
    (n : ℕ) (hn : 0 < n) (q : Kˣ) (σ : L ≃ₐ[K] L)
    (x : (fib K L).obj (laurentKummerArithmeticFiber n hn q)) :
    laurentKummerArithmeticRoot n hn q (σ • x) /
        laurentKummerArithmeticRoot n hn q x =
      rootQuotient (laurentKummerArithmeticRoot n hn q x) σ := by
  exact congrArg (fun r : Lˣ => r / laurentKummerArithmeticRoot n hn q x)
    (laurentKummerArithmeticRoot_smul n hn q σ x)

end ArithmeticRoot

end AnabelianGeometry.GeometricFundamentalGroup

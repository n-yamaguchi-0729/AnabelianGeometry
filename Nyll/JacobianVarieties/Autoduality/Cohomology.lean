/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.AlgebraicCurves.Divisors.ClassGroup.PicardDegree
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.Algebra.Group.AddChar

/-!
# Characters of Picard torsion

Use the character in each variable to derive the scalar rules. A change
of coordinates acts on the domain by the inverse equivalence and on the
character group by precomposition. Both maps are invertible, so this
transport preserves the given perfect pairing.
-/

@[expose] public section

noncomputable section

namespace AlgebraicCurve

variable (K F : Type*) [Field K] [Field F] [Algebra K F]

/-- The Picard torsion model of first cohomology with roots of unity as coefficients. -/
abbrev H1mu (n : ℕ) : Type _ := Pic0.torsion K F n

/-- Characters of the torsion subgroup of the degree-zero Picard group. -/
abbrev HomPic0Gm (n : ℕ) : Type _ := AddChar (H1mu K F n) K

/-- A choice of perfect pairing with its nondegeneracy proof. -/
structure WeilPairingData (n : ℕ) where
  /-- The homomorphism sending a torsion class to its character. -/
  toHom : Pic0.torsion K F n →+ Additive (HomPic0Gm K F n)
  /-- Every character comes from exactly one class. -/
  bijective : Function.Bijective toHom

namespace H1mu

variable {K F}

theorem mem_iff {n : ℕ} {x : Pic0 K F} :
    x ∈ Pic0.torsion K F n ↔ (n : ℤ) • x = 0 :=
  Pic0.mem_torsion

variable (K F)

theorem ofPic0_nsmul_eq_zero_iff {n : ℕ} (x : Pic0 K F) :
    (n : ℤ) • H1Gm.ofPic0 K F x = 0 ↔ (n : ℤ) • x = 0 := by
  have reflect : H1Gm.ofPic0 K F ((n : ℤ) • x) = H1Gm.ofPic0 K F 0 ↔ (n : ℤ) • x = 0 :=
    (H1Gm.ofPic0_injective K F).eq_iff
  rw [map_zsmul, map_zero] at reflect
  exact reflect

end H1mu

namespace HomPic0Gm

variable {K F}

theorem nsmul_eq_zero {n : ℕ} (x : Pic0.torsion K F n) : n • x = 0 := by
  apply Subtype.ext
  exact (natCast_zsmul x.val n).symm.trans (Pic0.mem_torsion.mp x.property)

theorem apply_pow_eq_one {n : ℕ} (χ : HomPic0Gm K F n) (x : Pic0.torsion K F n) :
    χ x ^ n = 1 :=
  (χ.map_nsmul_eq_pow n x).symm.trans
    ((congrArg χ (nsmul_eq_zero x)).trans χ.map_zero_eq_one)

/-- Restriction of characters is multiplicative. -/
def restriction {F' : Type*} [Field F'] [Algebra K F'] {n : ℕ}
    (f : Pic0.torsion K F n →+ Pic0.torsion K F' n) :
    HomPic0Gm K F' n →* HomPic0Gm K F n where
  toFun χ := χ.compAddMonoidHom f
  map_one' := by ext x; rfl
  map_mul' _ _ := by ext x; rfl

/-- Restrict characters along a homomorphism on torsion. -/
def map {F' : Type*} [Field F'] [Algebra K F'] {n : ℕ}
    (f : Pic0.torsion K F n →+ Pic0.torsion K F' n) :
    HomPic0Gm K F' n → HomPic0Gm K F n :=
  restriction f

@[simp]
theorem map_apply {F' : Type*} [Field F'] [Algebra K F'] {n : ℕ}
    (f : Pic0.torsion K F n →+ Pic0.torsion K F' n) (χ : HomPic0Gm K F' n)
    (x : Pic0.torsion K F n) :
    map f χ x = χ (f x) := rfl

@[simp]
theorem map_one {F' : Type*} [Field F'] [Algebra K F'] {n : ℕ}
    (f : Pic0.torsion K F n →+ Pic0.torsion K F' n) :
    map f (1 : HomPic0Gm K F' n) = 1 :=
  (restriction f).map_one

theorem map_mul {F' : Type*} [Field F'] [Algebra K F'] {n : ℕ}
    (f : Pic0.torsion K F n →+ Pic0.torsion K F' n) (χ χ' : HomPic0Gm K F' n) :
    map f (χ * χ') = map f χ * map f χ' :=
  (restriction f).map_mul χ χ'

@[simp]
theorem map_id {n : ℕ} (χ : HomPic0Gm K F n) :
    map (AddMonoidHom.id (Pic0.torsion K F n)) χ = χ := by
  ext x
  rfl

theorem map_comp {F' F'' : Type*} [Field F'] [Field F''] [Algebra K F'] [Algebra K F''] {n : ℕ}
    (f : Pic0.torsion K F n →+ Pic0.torsion K F' n)
    (g : Pic0.torsion K F' n →+ Pic0.torsion K F'' n) (χ : HomPic0Gm K F'' n) :
    map (g.comp f) χ = map f (map (F := F') g χ) := by
  ext x
  rfl

/-- Change of coordinates on characters, in additive notation. -/
def changeCoordinates {F' : Type*} [Field F'] [Algebra K F'] {n : ℕ}
    (φ : Pic0.torsion K F n ≃+ Pic0.torsion K F' n) :
    Additive (HomPic0Gm K F n) ≃+ Additive (HomPic0Gm K F' n) where
  toFun χ := Additive.ofMul (map φ.symm.toAddMonoidHom χ.toMul)
  invFun χ := Additive.ofMul (map φ.toAddMonoidHom χ.toMul)
  left_inv χ := by
    apply Additive.toMul.injective
    ext x
    exact congrArg χ.toMul (φ.symm_apply_apply x)
  right_inv χ := by
    apply Additive.toMul.injective
    ext x
    exact congrArg χ.toMul (φ.apply_symm_apply x)
  map_add' χ ψ := congrArg Additive.ofMul (map_mul φ.symm.toAddMonoidHom χ.toMul ψ.toMul)

end HomPic0Gm

namespace WeilPairingData

variable {K F} {n : ℕ} (e : WeilPairingData K F n)

/-- The identification of Picard torsion with its character group. -/
def autodualityEquiv : Pic0.torsion K F n ≃+ Additive (HomPic0Gm K F n) :=
  AddEquiv.ofBijective e.toHom e.bijective

/-- Evaluate the character of the first class at the second class. -/
def eval (x y : Pic0.torsion K F n) : K :=
  (e.autodualityEquiv x).toMul y

@[simp]
theorem autodualityEquiv_apply (x : Pic0.torsion K F n) :
    e.autodualityEquiv x = e.toHom x := rfl

/-- The character in the first argument with the second argument fixed. -/
@[simps]
def evalAddChar (y : Pic0.torsion K F n) : AddChar (Pic0.torsion K F n) K where
  toFun x := e.eval x y
  map_zero_eq_one' := by
    change (e.autodualityEquiv 0).toMul y = 1
    rw [map_zero]
    rfl
  map_add_eq_mul' x z := by
    change (e.autodualityEquiv (x + z)).toMul y =
      (e.autodualityEquiv x).toMul y * (e.autodualityEquiv z).toMul y
    rw [map_add, toMul_add, mul_apply]

theorem eval_pow_eq_one {n : ℕ} (e : WeilPairingData K F n) (x y : Pic0.torsion K F n) :
    e.eval x y ^ n = 1 :=
  HomPic0Gm.apply_pow_eq_one (e.evalAddChar y) x

theorem eval_add_left {n : ℕ} (e : WeilPairingData K F n) (x x' y : Pic0.torsion K F n) :
    e.eval (x + x') y = e.eval x y * e.eval x' y :=
  (e.evalAddChar y).map_add_eq_mul x x'

theorem eval_add_right {n : ℕ} (e : WeilPairingData K F n) (x y y' : Pic0.torsion K F n) :
    e.eval x (y + y') = e.eval x y * e.eval x y' :=
  (e.autodualityEquiv x).toMul.map_add_eq_mul y y'

theorem eq_zero_of_forall_eval_eq_one {n : ℕ} (e : WeilPairingData K F n)
    {x : Pic0.torsion K F n} (h : ∀ y, e.eval x y = 1) : x = 0 := by
  apply e.autodualityEquiv.injective
  rw [map_zero]
  apply Additive.toMul.injective
  ext y
  exact h y

@[simp]
theorem eval_zero_left (y : Pic0.torsion K F n) : e.eval 0 y = 1 :=
  (e.evalAddChar y).map_zero_eq_one

@[simp]
theorem eval_zero_right (x : Pic0.torsion K F n) : e.eval x 0 = 1 :=
  (e.autodualityEquiv x).toMul.map_zero_eq_one

@[simp]
theorem eval_neg_left (x y : Pic0.torsion K F n) :
    e.eval (-x) y = (e.eval x y)⁻¹ :=
  (e.evalAddChar y).map_neg_eq_inv x

@[simp]
theorem eval_neg_right (x y : Pic0.torsion K F n) :
    e.eval x (-y) = (e.eval x y)⁻¹ :=
  (e.autodualityEquiv x).toMul.map_neg_eq_inv y

theorem eval_nsmul_left (k : ℕ) (x y : Pic0.torsion K F n) :
    e.eval (k • x) y = e.eval x y ^ k :=
  (e.evalAddChar y).map_nsmul_eq_pow k x

theorem eval_nsmul_right (k : ℕ) (x y : Pic0.torsion K F n) :
    e.eval x (k • y) = e.eval x y ^ k :=
  (e.autodualityEquiv x).toMul.map_nsmul_eq_pow k y

theorem eval_zsmul_left (k : ℤ) (x y : Pic0.torsion K F n) :
    e.eval (k • x) y = e.eval x y ^ k :=
  (e.evalAddChar y).map_zsmul_eq_zpow k x

theorem eval_zsmul_right (k : ℤ) (x y : Pic0.torsion K F n) :
    e.eval x (k • y) = e.eval x y ^ k :=
  (e.autodualityEquiv x).toMul.map_zsmul_eq_zpow k y

theorem evalAddChar_add (y y' : Pic0.torsion K F n) :
    e.evalAddChar (y + y') = e.evalAddChar y * e.evalAddChar y' := by
  ext x
  exact e.eval_add_right x y y'

@[simp]
theorem evalAddChar_zero : e.evalAddChar 0 = 1 := by
  ext x
  exact e.eval_zero_right x

/-- Transport the duality equivalence along an isomorphism on torsion. -/
def transported {F' : Type*} [Field F'] [Algebra K F']
    (φ : Pic0.torsion K F n ≃+ Pic0.torsion K F' n) :
    Pic0.torsion K F' n ≃+ Additive (HomPic0Gm K F' n) :=
  φ.symm.trans (e.autodualityEquiv.trans (HomPic0Gm.changeCoordinates φ))

/-- The underlying homomorphism of the transported equivalence. -/
def congrHom {F' : Type*} [Field F'] [Algebra K F']
    (φ : Pic0.torsion K F n ≃+ Pic0.torsion K F' n) :
    Pic0.torsion K F' n →+ Additive (HomPic0Gm K F' n) :=
  (e.transported φ).toAddMonoidHom

/-- Transport perfect pairing data along an isomorphism on torsion. -/
def congr {F' : Type*} [Field F'] [Algebra K F']
    (φ : Pic0.torsion K F n ≃+ Pic0.torsion K F' n) :
    WeilPairingData K F' n :=
  ⟨e.congrHom φ, (e.transported φ).bijective⟩

@[simp]
theorem congr_eval {F' : Type*} [Field F'] [Algebra K F']
    (φ : Pic0.torsion K F n ≃+ Pic0.torsion K F' n)
    (x y : Pic0.torsion K F n) :
    (e.congr φ).eval (φ x) (φ y) = e.eval x y :=
  congrArg₂ e.eval (φ.symm_apply_apply x) (φ.symm_apply_apply y)

end WeilPairingData

/-- Alternating perfect pairings on Picard torsion. -/
structure PrincipalPolarization (K F : Type*) [Field K] [Field F] [Algebra K F]
    (n : ℕ) extends WeilPairingData K F n where
  /-- The pairing is trivial on the diagonal. -/
  alternating : ∀ x : Pic0.torsion K F n, toWeilPairingData.eval x x = 1

end AlgebraicCurve

/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Curve.SeparableMultiplication
public import Nyll.NeukirchUchida.Positive.Curve.LevelAddition
public import Nyll.NeukirchUchida.Positive.Curve.LiftSeparables
public import Nyll.NeukirchUchida.Positive.Curve.PointedUniqueness
public import Nyll.NeukirchUchida.Positive.Criterion
public import Nyll.NeukirchUchida.AlgebraicOuter
public import Nyll.NeukirchUchida.Positive.Rank.DetectCurve

/-! # Pointed and outer Neukirch–Uchida for global function fields -/

@[expose] public section

noncomputable section

namespace Nyll.NeukirchUchida.Positive

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] [IsAlgClosure K A] [IsAlgClosure L B]
    (k l : Type*) [Field k] [Field l] [Finite k] [Finite l]
    [Algebra k K] [Algebra l L] [Algebra (RatFunc k) K] [Algebra (RatFunc l) L]
    [IsScalarTower k (RatFunc k) K] [IsScalarTower l (RatFunc l) L]
    [FunctionField k K] [FunctionField l L]
    (φ : Gal(A/K) ≃ₜ* Gal(B/L))

local notation "S₀" => separableClosure K A
local notation "T₀" => separableClosure L B

/-- The reconstructed separable multiplication is additive. -/
theorem separableMultiplication_add (x y : S₀) :
    separableMultiplication k l φ (x + y) =
      separableMultiplication k l φ x + separableMultiplication k l φ y := by
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed K
  have : IsAlgClosed B := IsAlgClosure.isAlgClosed L
  have : IsSepClosed S₀ := IsSepClosure.sep_closed K
  have : IsSepClosed T₀ := IsSepClosure.sep_closed L
  have : Algebra.IsAlgebraic S₀ A := Algebra.IsAlgebraic.tower_top (K := K) S₀
  have : Algebra.IsAlgebraic T₀ B := Algebra.IsAlgebraic.tower_top (K := L) T₀
  exact map_add_levels (K := K) (L := L) (S := S₀) (T := T₀) (A := A) (B := B)
    k l (onSeparables φ) (separableMultiplication k l φ)
    (separableMultiplication_action k l φ) (separableMultiplication_preserves k l φ) x y

/-- The equivariant isomorphism of the original separable closures. -/
def separableIsom : S₀ ≃+* T₀ :=
  { separableMultiplication k l φ with
    map_add' := separableMultiplication_add k l φ }

include k l in
/-- The pointed theorem for global function fields. Each continuous
isomorphism is induced by a unique closure isomorphism carrying the
original base fields onto each other. The finite fields of definition
need not coincide or be algebraically closed in the function fields.
Apply `Pointed.algebraicOuterEquiv` for the correspondence on the
original fields up to inner automorphism. -/
theorem curvePointed : Pointed K L A B := by
  intro ψ
  obtain ⟨e, hb, he⟩ := liftSeparables ψ (separableIsom k l ψ)
    (separableMultiplication_action k l ψ)
  exact ⟨e, ⟨hb, he⟩, fun _ h ↦ pointed_unique k ψ h.1 hb h.2 he⟩

include k l in
/-- In particular, the finite Galois criterion over the perfections
holds for every isomorphism of these absolute groups. -/
theorem curveFiniteTest : FiniteTest φ := by
  obtain ⟨e, ⟨_, he⟩, _⟩ := curvePointed (K := K) (L := L) (A := A) (B := B) k l φ
  exact finiteTest_of_realization e he

include k l in
/-- The outer correspondence, with integral Frobenius powers divided
out on the perfections, is a bijection. -/
theorem curve_outerMap_bijective (p : ℕ) [Fact p.Prime] [CharP K p] :
    Function.Bijective (outerMap (K := K) (L := L) (A := A) (B := B) p) := by
  have : CharP k p := (algebraMap k K).charP (algebraMap k K).injective p
  have : Infinite (RatFunc k) := Infinite.of_injective _ (RatFunc.algebraMap_injective k)
  have : Infinite K := Infinite.of_injective _ (algebraMap (RatFunc k) K).injective
  have : Algebra.EssFiniteType k K := FunctionField.essFiniteType k K
  exact ⟨outerMap_injective (k := k), (surjective_iff_finite (k := k) (p := p)).mpr
    (curveFiniteTest k l)⟩

section TranscendenceDegree

variable {E F : Type*} [Field E] [Field F]
    [Algebra E A] [Algebra F B] [IsAlgClosure E A] [IsAlgClosure F B]
    [Algebra k E] [Algebra l F] [Algebra.EssFiniteType k E] [Algebra.EssFiniteType l F]

include k in
/-- It suffices to know that the target has transcendence degree one.
A specified isomorphism detects the dimension of the source and is
then realized uniquely, without choices of transcendental parameters. -/
theorem curvePointed_of_trdeg_eq_one (hf : Algebra.trdeg l F = 1) : Pointed E F A B := by
  obtain ⟨b, h₃, h₄⟩ := ClassFieldTheory.FunctionField.exists_ratFuncAlgebra_of_trdeg_eq_one hf
  intro ψ
  have he := trdeg_eq_one_of_curve_iso k l ψ
  obtain ⟨a, h₁, h₂⟩ := ClassFieldTheory.FunctionField.exists_ratFuncAlgebra_of_trdeg_eq_one he
  exact curvePointed k l ψ

end TranscendenceDegree

end Nyll.NeukirchUchida.Positive

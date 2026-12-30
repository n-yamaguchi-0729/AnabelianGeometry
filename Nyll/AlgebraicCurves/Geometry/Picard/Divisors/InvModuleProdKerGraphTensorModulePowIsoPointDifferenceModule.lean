/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.AbelJacobi.AbelJacobiFamily
public import Nyll.AlgebraicCurves.RelativeDivisors.PointSums.RelEffCartierDivSum
public import Nyll.AlgebraicCurves.RelativeDivisors.LineBundles.InvertibleI
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.SignedProduct

/-! # The normalized point sum as a quotient of two products -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits NeronModelInfra Opposite

universe u

namespace AlgebraicGeometry.RelPicard

open MonoidalCategory

variable {k : Type u} [Field k] {A : Scheme.{u}} {a : A ⟶ Spec (.of k)}
  [IsSeparated a] [SmoothOfRelativeDimension 1 a]

theorem normalizedPointProduct (ε : SchemeHomOver (𝟙 _) a) (P : List (SchemeHomOver (𝟙 _) a)) :
    Nonempty (pointsSubBasepointModule ε P ≅
      (P.map fun z => (RelEffCartierDiv.ofPoint a z.val z.property).I).prod.invModule ⊗
      ((RelEffCartierDiv.ofPoint a ε.val ε.property).I ^ P.length).module) := by
  let A₀ := SchemeHomOver (𝟙 _) a
  let I := fun z : A₀ => (RelEffCartierDiv.ofPoint a z.val z.property).I
  let step := fun z : A₀ => fun M : (pullback a (𝟙 _)).Modules => pointSubBasepointModule z ε ⊗ M
  have fold : pointsSubBasepointModule ε P = P.foldr step (𝟙_ _) := by
    induction P with
    | nil => rfl
    | cons z P ih => rw [pointsSubBasepointModule_cons, ih]; rfl
  have neg : (P.map fun _ => I ε).prod = I ε ^ P.length := by
    clear fold
    induction P with
    | nil => rw [List.map_nil, List.prod_nil, List.length_nil, pow_zero]
    | cons z P ih => rw [List.map_cons, List.prod_cons, List.length_cons, pow_succ', ih]
  rw [fold]
  obtain ⟨_, _, iso⟩ := Scheme.IdealSheafData.signedProductIso I (fun _ => I ε)
    step (fun _ _ => Iso.refl _) P (fun z _ =>
      ⟨(RelEffCartierDiv.ofPoint a z.val z.property).isInvertible_I,
       (RelEffCartierDiv.ofPoint a ε.val ε.property).isInvertible_I⟩)
  rw [neg] at iso
  exact iso

theorem nonempty_invModule_prodKerGraph_tensor_module_pow_iso_pointsSubBasepointModule
    (ε : SchemeHomOver (𝟙 _) a) {r : ℕ}
    (P : Fin r → (Spec (.of k) ⟶ A)) (hP : ∀ i, P i ≫ a = 𝟙 _) :
    Nonempty ((prodKerGraph a P hP).invModule ⊗
      ((RelEffCartierDiv.ofPoint a ε.val ε.property).I ^ r).module ≅
      pointsSubBasepointModule ε (List.ofFn fun i => ⟨P i, hP i⟩)) := by
  have e := normalizedPointProduct ε (List.ofFn fun i => ⟨P i, hP i⟩)
  rw [List.map_ofFn, List.prod_ofFn, List.length_ofFn] at e
  exact e.map Iso.symm

end AlgebraicGeometry.RelPicard

end

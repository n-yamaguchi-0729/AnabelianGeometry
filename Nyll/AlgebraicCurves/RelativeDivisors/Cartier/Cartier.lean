/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.EffectiveCartierInvertibility
public import Nyll.SchemeTheory.Sheaves.IdealSheafComap

/-! # Base change of maps between Cartier ideals -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData.IdealHom

variable {X X' : Scheme.{u}} (f : X' ⟶ X) {I J : X.IdealSheafData}

/-- Pull an equation back to an affine chart of the source. -/
noncomputable def pullEquation (U : X.affineOpens) (V : X'.affineOpens)
    (h : (V : X'.Opens) ≤ f ⁻¹ᵁ U) (x : I.ideal U) : (I.comap f).ideal V :=
  ⟨f.appLE U V h x, by
    rw [Stacks.IdealSheaf.ideal_comap_appLE I f U V h]
    exact Ideal.mem_map_of_mem _ x.property⟩

/-- The square of maps on local equations commutes on every pair of charts. -/
def IsBaseChangeAlong (φ : IdealHom I J) (φ' : IdealHom (I.comap f) (J.comap f)) : Prop :=
  ∀ (U : X.affineOpens) (V : X'.affineOpens) (h : (V : X'.Opens) ≤ f ⁻¹ᵁ U) (x : I.ideal U),
    (φ'.app V (pullEquation f U V h x)).val = (pullEquation f U V h (φ.app U x)).val

end AlgebraicGeometry.Scheme.IdealSheafData.IdealHom

namespace AlgebraicCurve

open AlgebraicGeometry Scheme.IdealSheafData

variable {k : Type u} [Field k] {C : Scheme.{u}} {c : C ⟶ Spec (.of k)}

/-- Test the defining ideal of the corresponding Hilbert family. -/
def RelEffDivisor.IsCartier {d : ℕ} {T : Scheme.{u}} {t : T ⟶ Spec (.of k)}
    (Z : RelEffDivisor C c d T t) : Prop :=
  ((RelEffDivisor.relativeEquiv c d t) Z).I.IsInvertible

/-- Extend a rational divisor to a constant family over a test scheme. -/
noncomputable def RelEffDivisor.const {r : ℕ}
    (D : RelEffDivisor C c r (Spec (.of k)) (𝟙 _)) {T : Scheme.{u}} (t : T ⟶ Spec (.of k)) :
    RelEffDivisor C c r T t :=
  (RelEffDivisor.relativeEquiv c r t).symm
    (((RelEffDivisor.relativeEquiv c r (𝟙 _)) D).pullbackAlong t (Category.comp_id t))

/-- Every residue-field restriction has a nonzero representative. -/
def IdealHom.FibrewiseNonvanishing (c : C ⟶ Spec (.of k)) {T : Scheme.{u}}
    (t : T ⟶ Spec (.of k)) {I J : (pullback c t).IdealSheafData} (φ : IdealHom I J) : Prop :=
  ∀ y : T,
    let a := mapOnProdOver c (T.fromSpecResidueField y) (g' := t) rfl
    ∃ ψ : IdealHom (I.comap a) (J.comap a), φ.IsBaseChangeAlong a ψ ∧ ψ ≠ 0

end AlgebraicCurve

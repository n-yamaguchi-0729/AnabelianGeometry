/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Classical.Adic
public import Nyll.EtaleCohomology.Classical.ConstantRootsOfUnityNaturality
public import Nyll.EtaleCohomology.Classical.FiniteLevelKummerKernel
public import Nyll.EtaleCohomology.Classical.KummerH1Kernel
public import Nyll.SchemeTheory.Morphisms.ProperIntegralGlobalSections
public import Mathlib.CategoryTheory.EqToHom
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic

/-!
# Native degree-one Kummer comparison for proper integral schemes

Properness makes the power map on global units surjective. The Kummer
sequence then identifies H¹(μn) with the n-torsion in H¹(Gm). Coherent
roots of unity identify the finite cyclic reductions with multiplication
by ℓ on these subgroups.
-/

@[expose] public section

noncomputable section

universe u

attribute [local instance] EtaleFundamentalGroups.Cohomology.smallEtaleHasExt

open AlgebraicGeometry CategoryTheory Limits Opposite
open EtaleCohomology.Classical

namespace EtaleCohomology

variable {K : Type u} [Field K] [IsAlgClosed K]
  {X : Scheme.{u}} [IsIntegral X]
  (c : X ⟶ Spec (CommRingCat.of K)) [IsProper c]

include c in
/-- Properness gives roots of all global units. -/
theorem properIntegralMultiplicativeGroupH0_nsmul_surjective
    {n : ℕ} (hn : 0 < n) :
    Function.Surjective
      (fun a : Sheaf.H.{u} (etaleMultiplicativeGroupSheaf X) 0 => n • a) := by
  let T : X.Etale := Scheme.Etale.mk (𝟙 X)
  let hT : IsTerminal T := MorphismProperty.Over.mkIdTerminal
    (show MorphismProperty Scheme.{u} from @Etale) X
  let e : Sheaf.H.{u} (etaleMultiplicativeGroupSheaf X) 0 ≃+
      Additive ((Γ(X, ⊤) : Type u)ˣ) :=
    (Sheaf.H.equiv₀ (etaleMultiplicativeGroupSheaf X) hT).trans
      (etaleMultiplicativeGroupSectionsEquiv X T)
  intro a
  obtain ⟨b, hb⟩ := properIntegralGlobalUnits_pow_surjective c hn (e a).toMul
  refine ⟨e.symm (Additive.ofMul b), ?_⟩
  apply e.injective
  rw [map_nsmul, e.apply_symm_apply]
  change Additive.ofMul (b ^ n) = e a
  exact congrArg Additive.ofMul hb

/-- The Kummer inclusion identifies H¹(μn) with the n-torsion in H¹(Gm). -/
def properIntegralKummerH1EquivPowerKernel
    {n : ℕ} (hn : 0 < n) (hnK : IsUnit (n : K)) :
    Sheaf.H.{u} (etaleRootsOfUnitySheaf X n) 1 ≃+
      (nsmulAddMonoidHom n : Sheaf.H.{u} (etaleMultiplicativeGroupSheaf X) 1 →+
        Sheaf.H.{u} (etaleMultiplicativeGroupSheaf X) 1).ker :=
  etaleKummerH1EquivPowerKernel X hn (etaleKummerExponentUnit_of_base c hnK)
    (properIntegralMultiplicativeGroupH0_nsmul_surjective c hn)

/-- This comparison retains the original Kummer-kernel inclusion. -/
theorem properIntegralKummerH1EquivPowerKernel_apply
    {n : ℕ} (hn : 0 < n) (hnK : IsUnit (n : K))
    (a : Sheaf.H.{u} (etaleRootsOfUnitySheaf X n) 1) :
    (properIntegralKummerH1EquivPowerKernel c hn hnK a).val =
      Sheaf.H.map (kernel.ι (etaleMultiplicativeGroupPower X n)) 1 a := rfl

omit [IsIntegral X] in
private theorem kummerH1_powerTransition_of_eq
    {n m N : ℕ} (hN : N = n * m)
    (a : Sheaf.H.{u} (etaleRootsOfUnitySheaf X N) 1) :
    etaleRootsOfUnityH1ToMultiplicativeGroup X n
        (Sheaf.H.map (eqToHom (congrArg (etaleRootsOfUnitySheaf X) hN) ≫
          etaleKummerPowerTransition X n m) 1 a) =
      m • etaleRootsOfUnityH1ToMultiplicativeGroup X N a := by
  subst N
  rw [eqToHom_refl, Category.id_comp]
  exact etaleRootsOfUnityH1ToMultiplicativeGroup_power_transition X n m a

/-- Multiplication by ℓ carries the kernel of ℓ^(n+2) into that of ℓ^(n+1). -/
def successivePowerKernelMap {A : Type u} [AddCommGroup A] (ℓ n : ℕ) :
    (nsmulAddMonoidHom (α := A) (ℓ ^ ((n + 1) + 1))).ker →+
      (nsmulAddMonoidHom (α := A) (ℓ ^ (n + 1))).ker where
  toFun a := ⟨ℓ • a.val, by
    change (ℓ ^ (n + 1)) • (ℓ • a.val) = 0
    rw [← mul_smul, ← pow_succ]
    exact a.property⟩
  map_zero' := Subtype.ext (smul_zero ℓ)
  map_add' a b := Subtype.ext (smul_add ℓ a.val b.val)

/-- The transition on successive torsion subgroups of H¹(Gm). -/
def ellPowerKummerH1PowerKernelTransition (X : Scheme.{u}) (ℓ n : ℕ) :
    (nsmulAddMonoidHom (α := Sheaf.H.{u} (etaleMultiplicativeGroupSheaf X) 1)
      (ℓ ^ ((n + 1) + 1))).ker →+
    (nsmulAddMonoidHom (α := Sheaf.H.{u} (etaleMultiplicativeGroupSheaf X) 1)
      (ℓ ^ (n + 1))).ker :=
  successivePowerKernelMap ℓ n

/-- The transition multiplies the ambient H¹ class by ℓ. -/
theorem ellPowerKummerH1PowerKernelTransition_val (X : Scheme.{u}) (ℓ n : ℕ)
    (a : (nsmulAddMonoidHom
      (α := Sheaf.H.{u} (etaleMultiplicativeGroupSheaf X) 1)
      (ℓ ^ ((n + 1) + 1))).ker) :
    (ellPowerKummerH1PowerKernelTransition X ℓ n a).val = ℓ • a.val := rfl

variable (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : K))

/-- Coherent primitive roots identify finite cyclic H¹ with the power kernel of H¹(Gm). -/
def properIntegralFiniteLevelH1EquivPowerKernel (n : ℕ) :
    finiteLevelCohomology X ℓ n 1 ≃+
      (nsmulAddMonoidHom (α := Sheaf.H.{u} (etaleMultiplicativeGroupSheaf X) 1)
        (ℓ ^ (n + 1))).ker :=
  (finiteLevelKummerCohomologyEquiv c ℓ hℓ n 1).trans
    (properIntegralKummerH1EquivPowerKernel c
      (pow_pos (Fact.out : ℓ.Prime).pos (n + 1))
      (by simpa only [Nat.cast_pow] using hℓ.pow (n + 1)))

/-- The equivalence applies the coefficient comparison followed by the Kummer inclusion. -/
theorem properIntegralFiniteLevelH1EquivPowerKernel_apply (n : ℕ)
    (a : finiteLevelCohomology X ℓ n 1) :
    (properIntegralFiniteLevelH1EquivPowerKernel c ℓ hℓ n a).val =
      etaleRootsOfUnityH1ToMultiplicativeGroup X (ℓ ^ (n + 1))
        (finiteLevelKummerCohomologyEquiv c ℓ hℓ n 1 a) := rfl

/-- Reduction of coefficients corresponds to multiplication by ℓ on H¹(Gm). -/
theorem properIntegralFiniteLevelH1EquivPowerKernel_reduction (n : ℕ)
    (a : finiteLevelCohomology X ℓ (n + 1) 1) :
    properIntegralFiniteLevelH1EquivPowerKernel c ℓ hℓ n
        (finiteLevelReduction X ℓ n 1 a) =
      ellPowerKummerH1PowerKernelTransition X ℓ n
        (properIntegralFiniteLevelH1EquivPowerKernel c ℓ hℓ (n + 1) a) := by
  have h := finiteLevelKummerCohomologyEquiv_reduction c ℓ hℓ n 1 a
  have ht := kummerH1_powerTransition_of_eq (pow_succ ℓ (n + 1))
    (finiteLevelKummerCohomologyEquiv c ℓ hℓ (n + 1) 1 a)
  exact Subtype.ext ((congrArg
    (etaleRootsOfUnityH1ToMultiplicativeGroup X (ℓ ^ (n + 1))) h).trans ht)

end EtaleCohomology

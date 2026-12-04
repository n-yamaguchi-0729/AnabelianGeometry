/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.NativeKummerFiber
public import Nyll.AnabelianGeometry.FiniteField.KummerPointSeparation
public import Nyll.ProCGroups.Abelian.FirstAbelianCovers
public import Nyll.EtaleFundamentalGroups.Cohomology.TorsorCharacter
public import Nyll.EtaleFundamentalGroups.Cohomology.TorsorFirstQuotient
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticSurjective
public import Nyll.ValuedFieldTheory.Ramification.HilbertRamification.RootsOfUnityFieldEmbedding

/-!
# The finite-field Kummer action factors through the first quotient

At degree `|kˣ|` all root scalings are defined over the original finite field.
They act simply transitively on the native fiber of the original affine root
cover and commute with its full arithmetic monodromy. The resulting actual
action therefore kills the closed commutator, and in particular the kernel
of the first geometric quotient.
-/

@[expose] public section

universe u

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicGeometry
open EtaleFundamentalGroups.Cohomology ProCGroups.Abelian
open scoped CategoryTheory.PreGaloisCategory

namespace AnabelianGeometry.FiniteField.NativeKummer

variable (k : Type u) [Field k] [Finite k]

/-- The single positive Kummer level detecting finite-field units. -/
def finiteDegree : ℕ+ := ⟨Nat.card kˣ, Nat.card_pos⟩

/-- Two nonzero roots at the finite-field detection level differ by a
unique scalar from the original field. -/
theorem finiteField_rootScale {Ω : Type u} [Field Ω]
    (ι : k →+* Ω) (x y : Ω) (hx : x ≠ 0)
    (hxy : x ^ Nat.card kˣ = y ^ Nat.card kˣ) :
    ∃! u : kˣ, ι (u : k) * x = y := by
  have : NeZero (Nat.card kˣ) := ⟨Nat.card_pos.ne'⟩
  obtain ⟨u, hu⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := kˣ)
  have hroot : ∃ z : k, IsPrimitiveRoot z (Nat.card kˣ) :=
    ⟨u, IsPrimitiveRoot.coe_units_iff.mpr (IsPrimitiveRoot.iff_orderOf.mpr hu)⟩
  have hratio : (y / x) ^ Nat.card kˣ = 1 := by
    rw [div_pow, ← hxy, div_self (pow_ne_zero _ hx)]
  let η : rootsOfUnity (Nat.card kˣ) Ω := rootsOfUnity.mkOfPowEq (y / x) hratio
  obtain ⟨ζ, hζ⟩ :=
    (RamificationTheory.HilbertRamification.restrictRootsOfUnity_bijective_of_primitiveRoot
      ι (Nat.card kˣ) hroot).2 η
  have hval : ι (ζ.val : k) = y / x :=
    congrArg (fun r : rootsOfUnity (Nat.card kˣ) Ω => (r.val : Ω)) hζ
  have hscale : ι (ζ.val : k) * x = y :=
    (congrArg (· * x) hval).trans (div_mul_cancel₀ _ hx)
  refine ⟨ζ.val, hscale, ?_⟩
  intro v hv
  apply Units.ext
  exact ι.injective (mul_right_cancel₀ hx (hv.trans hscale.symm))

variable (R : Type u) [CommRing R] [Algebra k R]

/-- This degree is invertible in every algebra over the original finite field. -/
theorem finiteDegree_isUnit : IsUnit (((finiteDegree k : ℕ+) : ℕ) : R) := by
  change IsUnit (Nat.card kˣ : R)
  have h := (AnabelianGeometry.KummerTheory.finiteField_unitsCard_isUnit k).map
    (algebraMap k R)
  simpa only [map_natCast] using h

/-- The actual original-field scalars acting on the affine root algebra. -/
def finiteScalarRoot : kˣ →* rootsOfUnity (finiteDegree k : ℕ) R :=
  (restrictRootsOfUnity (algebraMap k R) (Nat.card kˣ)).comp
    { toFun := fun u => ⟨u, (mem_rootsOfUnity _ _).mpr (pow_card_eq_one' (x := u))⟩
      map_one' := Subtype.ext rfl
      map_mul' := fun _ _ => Subtype.ext rfl }

variable (a : Rˣ) (Ω : Type u) [Field Ω] [Algebra R Ω] [Algebra k Ω]
  [IsScalarTower k R Ω] [IsSepClosed Ω]

local notation "n" => finiteDegree k
local notation "hn" => finiteDegree_isUnit k R
local notation "xi" => Spec.algebraMap R Ω
local notation "P" => ObjectProperty.FullSubcategory.obj
  (Functor.obj (FiniteEtale.fiber (Spec.algebraMap R Ω))
    (cover (finiteDegree k) a (finiteDegree_isUnit k R)) : FintypeCat)

/-- Multiplying the original root coordinate by a base-field unit. -/
def finiteAct (u : kˣ) (z : P) : P :=
  (rootEquiv n a hn Ω).symm
    ⟨algebraMap k Ω (u : k) * coordinate n a hn Ω z, by
      rw [mul_pow, ← map_pow]
      have hu : (u : k) ^ Nat.card kˣ = 1 :=
        congrArg Units.val (pow_card_eq_one' (x := u))
      change algebraMap k Ω ((u : k) ^ Nat.card kˣ) *
        coordinate n a hn Ω z ^ Nat.card kˣ = _
      rw [hu, map_one, one_mul]
      exact coordinate_pow n a hn Ω z⟩

omit [IsScalarTower k R Ω] in
private theorem coordinate_finiteAct (u : kˣ) (z : P) :
    coordinate n a hn Ω (finiteAct k R a Ω u z) =
      algebraMap k Ω (u : k) * coordinate n a hn Ω z :=
  congrArg Subtype.val ((rootEquiv n a hn Ω).apply_symm_apply _)

/-- The finite-field unit action on the original native Kummer fiber. -/
@[instance_reducible]
def finiteAction : MulAction kˣ P where
  smul := finiteAct k R a Ω
  one_smul z := by
    apply coordinate_injective n a hn Ω
    exact (coordinate_finiteAct k R a Ω 1 z).trans
      ((congrArg (· * coordinate n a hn Ω z) (map_one (algebraMap k Ω))).trans
        (one_mul _))
  mul_smul u v z := by
    apply coordinate_injective n a hn Ω
    change coordinate n a hn Ω (finiteAct k R a Ω (u * v) z) =
      coordinate n a hn Ω (finiteAct k R a Ω u (finiteAct k R a Ω v z))
    rw [coordinate_finiteAct, coordinate_finiteAct, coordinate_finiteAct]
    change algebraMap k Ω ((u : k) * (v : k)) * _ = _
    rw [map_mul, mul_assoc]

local instance : MulAction kˣ P := finiteAction k R a Ω

/-- The constructed scalar action is the original root-cover deck map. -/
theorem finite_smul_eq_deck (u : kˣ) (z : P) :
    u • z = (FiniteEtale.fiber xi).map (deck n a hn (finiteScalarRoot k R u)).asIso.hom z := by
  apply coordinate_injective n a hn Ω
  refine (coordinate_finiteAct k R a Ω u z).trans ?_
  refine (congrArg (· * coordinate n a hn Ω z) ?_).trans
    (coordinate_deck n a hn Ω (finiteScalarRoot k R u) z).symm
  exact IsScalarTower.algebraMap_apply k R Ω (u : k)

omit [IsScalarTower k R Ω] in
/-- The original finite-field unit action carries any root to any other in a unique way. -/
theorem finiteAction_existsUnique (x y : P) : ∃! u : kˣ, u • x = y := by
  obtain ⟨u, hu, huniq⟩ := finiteField_rootScale k (algebraMap k Ω)
    (coordinate n a hn Ω x) (coordinate n a hn Ω y) (coordinate_ne_zero n a hn Ω x)
    ((coordinate_pow n a hn Ω x).trans (coordinate_pow n a hn Ω y).symm)
  refine ⟨u, coordinate_injective n a hn Ω
    ((coordinate_finiteAct k R a Ω u x).trans hu), ?_⟩
  intro v hv
  exact huniq v ((coordinate_finiteAct k R a Ω v x).symm.trans
    (congrArg (coordinate n a hn Ω) hv))

/-- At this original finite-field level the actual fiber is a torsor under
the base-field units; no extension of the covering or its action is needed. -/
@[instance_reducible]
def finiteTorsor : Torsor kˣ P := by
  let d (x y : P) : kˣ := (finiteAction_existsUnique k R a Ω y x).exists.choose
  have hd (x y : P) : d x y • y = x :=
    (finiteAction_existsUnique k R a Ω y x).exists.choose_spec
  exact
    { toMulAction := finiteAction k R a Ω
      sdiv := d
      nonempty := fiber_nonempty n a hn Ω
      sdiv_smul' := hd
      smul_sdiv' := fun u z =>
        (finiteAction_existsUnique k R a Ω z (u • z)).unique (hd (u • z) z) rfl }

/-- Full arithmetic monodromy commutes with the original finite-field scalings. -/
theorem finiteAction_commutes : SMulCommClass π₁ᵉᵗ(xi) kˣ P where
  smul_comm γ u z := by
    rw [finite_smul_eq_deck, finite_smul_eq_deck]
    exact monodromy_deck n a hn Ω γ (finiteScalarRoot k R u) z

/-- The closed commutator of the full original arithmetic fundamental group
fixes the native Kummer fiber at the finite-field detection level. -/
theorem closedCommutator_smul_eq (γ : π₁ᵉᵗ(xi))
    (hγ : γ ∈ Subgroup.closedCommutator π₁ᵉᵗ(xi)) (z : P) : γ • z = z := by
  let : TopologicalSpace kˣ := ⊥
  have : DiscreteTopology kˣ := ⟨rfl⟩
  let : Torsor kˣ P := finiteTorsor k R a Ω
  have : SMulCommClass π₁ᵉᵗ(xi) kˣ P := finiteAction_commutes k R a Ω
  exact torsor_closedCommutator_smul_eq (A := kˣ) γ hγ z

/-- The native Kummer action factors through the first quotient of every
original arithmetic projection. The geometric-point field may be a
separable closure of the curve's function field; it need not be algebraic
over the finite constant field. -/
theorem smul_eq_of_arithmeticFirstMk_eq
    {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
    (π : π₁ᵉᵗ(xi) →ₜ* Γ) (g h : π₁ᵉᵗ(xi))
    (heq : arithmeticFirstMk π.toMonoidHom.ker g =
      arithmeticFirstMk π.toMonoidHom.ker h) (z : P) : g • z = h • z := by
  let : TopologicalSpace kˣ := ⊥
  have : DiscreteTopology kˣ := ⟨rfl⟩
  let : Torsor kˣ P := finiteTorsor k R a Ω
  have : SMulCommClass π₁ᵉᵗ(xi) kˣ P := finiteAction_commutes k R a Ω
  exact torsor_smul_eq_of_arithmeticFirstMk_eq (A := kˣ) π g h heq z

variable [IsSepClosure k Ω]

local notation "π" =>
  FiniteEtale.arithmeticFundamentalGroupHom k Ω (Spec.algebraMap k R) (Spec.algebraMap R Ω)

/-- The specialization at the geometric-point field used as a constant
closure retains the original arithmetic projection and its native action. -/
theorem smul_eq_of_firstMk_eq (g h : π₁ᵉᵗ(xi))
    (heq : arithmeticFirstMk (π).toMonoidHom.ker g =
      arithmeticFirstMk (π).toMonoidHom.ker h) (z : P) : g • z = h • z :=
  smul_eq_of_arithmeticFirstMk_eq k R a Ω π g h heq z

end AnabelianGeometry.FiniteField.NativeKummer

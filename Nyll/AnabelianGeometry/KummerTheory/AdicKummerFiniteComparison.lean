/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AbelianVarieties.Tate.Representation
public import Nyll.AnabelianGeometry.KummerTheory.AdicKummerComparison

/-!
# Continuous Kummer comparison from finite power classes

The finite sets of principal witnesses form an inverse system under
multiplication by the prime. Its sections give an actual Tate-valued
principal witness, with no prior compatibility assumption on the finite data.
-/

@[expose] public section

noncomputable section

open CategoryTheory TopRep ContRepresentation

namespace AnabelianGeometry.KummerTheory

open _root_.KummerTheory

private theorem exists_principal_tate_witness
    (p : ℕ) [Fact p.Prime] {G M : Type} [Monoid G] [AddCommGroup M]
    [DistribMulAction G M] (c : G → TateModule p M)
    (hf : ∀ n : ℕ, Finite (Submodule.torsionBy ℤ M ((p ^ n : ℕ) : ℤ)))
    (h : ∀ n : ℕ, ∃ x : M, ((p ^ n : ℕ) : ℤ) • x = 0 ∧
      ∀ g : G, (c g).val n = g • x - x) :
    ∃ t : TateModule p M, ∀ g : G, c g = TateModule.rep p M G g t - t := by
  let D (n : ℕ) := {x : M // ((p ^ n : ℕ) : ℤ) • x = 0 ∧
    ∀ g : G, (c g).val n = g • x - x}
  have finiteLevel (n : ℕ) : Finite (D n) := by
    have := hf n
    apply Finite.of_injective (fun x : D n =>
      (⟨x.val, (Submodule.mem_torsionBy_iff _ _).mpr x.property.1⟩ :
        Submodule.torsionBy ℤ M ((p ^ n : ℕ) : ℤ)))
    intro x y hxy
    exact Subtype.ext (congrArg
      (fun z : Submodule.torsionBy ℤ M ((p ^ n : ℕ) : ℤ) => (z : M)) hxy)
  have nonemptyLevel (n : ℕ) : Nonempty (D n) := by
    obtain ⟨x, hx⟩ := h n
    exact ⟨⟨x, hx⟩⟩
  let step (n : ℕ) : D (n + 1) → D n := fun x =>
    ⟨((p : ℕ) : ℤ) • x.val, by
      rw [smul_smul, ← Nat.cast_mul, ← pow_succ]
      exact x.property.1, by
      intro g
      rw [← TateModule.compat (c g) n, x.property.2 g, smul_sub]
      have hg := (DistribSMul.toAddMonoidHom M g).map_zsmul ((p : ℕ) : ℤ) x.val
      change g • (((p : ℕ) : ℤ) • x.val) = ((p : ℕ) : ℤ) • (g • x.val) at hg
      rw [hg]⟩
  let F : CategoryTheory.Functor (Opposite ℕ) (Type 0) :=
    CategoryTheory.Functor.ofOpSequence (fun n => TypeCat.ofHom (step n))
  have : ∀ j : Opposite ℕ, Finite (F.obj j) := fun j => finiteLevel j.unop
  have : ∀ j : Opposite ℕ, Nonempty (F.obj j) := fun j => nonemptyLevel j.unop
  obtain ⟨s, hs⟩ := _root_.nonempty_sections_of_finite_inverse_system F
  let t : TateModule p M := ⟨fun n => (s (Opposite.op n)).val, fun n => ⟨
    (s (Opposite.op n)).property.1, by
      have hstep := hs (CategoryTheory.homOfLE (Nat.le_add_right n 1)).op
      have hm : F.map (CategoryTheory.homOfLE (Nat.le_add_right n 1)).op =
          TypeCat.ofHom (step n) :=
        CategoryTheory.Functor.ofOpSequence_map_homOfLE_succ _ n
      rw [hm] at hstep
      exact congrArg Subtype.val hstep⟩⟩
  refine ⟨t, fun g => Subtype.ext (funext fun n => ?_)⟩
  exact (s (Opposite.op n)).property.2 g

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K]

private theorem finite_unit_torsion_level (n : ℕ) :
    Finite (Submodule.torsionBy ℤ (Additive (AlgebraicClosure K)ˣ) ((p ^ n : ℕ) : ℤ)) := by
  let : NeZero (p ^ n) := ⟨pow_ne_zero n (Fact.out : p.Prime).ne_zero⟩
  let toRoots (x : Submodule.torsionBy ℤ (Additive (AlgebraicClosure K)ˣ)
      ((p ^ n : ℕ) : ℤ)) : rootsOfUnity (p ^ n) (AlgebraicClosure K) :=
    ⟨x.val.toMul, (mem_rootsOfUnity _ _).mpr (by
      have hx := congrArg Additive.toMul ((Submodule.mem_torsionBy_iff _ _).mp x.property)
      simpa only [toMul_zsmul, zpow_natCast, toMul_zero] using hx)⟩
  apply Finite.of_injective toRoots
  intro x y hxy
  exact Subtype.ext (Additive.toMul.injective (congrArg Subtype.val hxy))

private theorem exists_finite_rootQuotient_witness
    (a b : Kˣ) (u : ℤ_[p]) (n : ℕ)
    (h : finitePowerClass (p ^ n) a =
      finitePowerClass (p ^ n) b ^ (PadicInt.toZModPow n u).val) :
    ∃ ζ : (AlgebraicClosure K)ˣ, ζ ^ (p ^ n) = 1 ∧
      ∀ g : Gal(AlgebraicClosure K/K),
        rootQuotient (adicKummerRoots p K a n) g /
          rootQuotient (adicKummerRoots p K b n) g ^ u.appr n = rootQuotient ζ g := by
  have hres : (PadicInt.toZModPow n u).val = u.appr n := by
    rw [TateModule.toZModPow_eq_appr]
    exact ZMod.val_natCast_of_lt (u.appr_lt n)
  have hpow : finitePowerClass (p ^ n) a = finitePowerClass (p ^ n) (b ^ u.appr n) := by
    rw [map_pow, ← hres]
    exact h
  obtain ⟨d, hd⟩ := QuotientGroup.eq_iff_div_mem.mp hpow
  change d ^ (p ^ n) = a / b ^ u.appr n at hd
  let f := Units.map (algebraMap K (AlgebraicClosure K)).toMonoidHom
  let ζ := (adicKummerRoots p K a n / adicKummerRoots p K b n ^ u.appr n) / f d
  have hb : (adicKummerRoots p K b n ^ u.appr n) ^ (p ^ n) = f (b ^ u.appr n) := by
    rw [pow_right_comm, adicKummerRoots_pow, map_pow]
  refine ⟨ζ, ?_, ?_⟩
  · change (adicKummerRoots p K a n / adicKummerRoots p K b n ^ u.appr n / f d) ^
      (p ^ n) = 1
    rw [div_pow, div_pow, adicKummerRoots_pow, hb, ← map_pow, hd, map_div, div_self']
  · intro g
    change _ = rootQuotient
      (adicKummerRoots p K a n / adicKummerRoots p K b n ^ u.appr n / f d) g
    rw [rootQuotient_div, rootQuotient_div, rootQuotient_pow,
      rootQuotient_algebraMap_unit, div_one]

/-- Agreement of all finite prime-power classes gives equality in the original
continuous Kummer cohomology. The finite exponents are the reductions of the
same p-adic scalar. -/
theorem adicKummerClass_eq_smul_of_finitePowerClasses [CharZero K] (a b : Kˣ) (u : ℤ_[p])
    (h : ∀ n : ℕ, finitePowerClass (p ^ n) a =
      finitePowerClass (p ^ n) b ^ (PadicInt.toZModPow n u).val) :
    adicKummerClass p K a = u • adicKummerClass p K b := by
  let M := Additive (AlgebraicClosure K)ˣ
  let G := Gal(AlgebraicClosure K/K)
  let c (g : G) := adicKummerCocycle p K a g - u • adicKummerCocycle p K b g
  have hlocal (n : ℕ) : ∃ x : M, ((p ^ n : ℕ) : ℤ) • x = 0 ∧
      ∀ g : G, (c g).val n = g • x - x := by
    obtain ⟨ζ, hζ, hquot⟩ := exists_finite_rootQuotient_witness p K a b u n (h n)
    refine ⟨Additive.ofMul ζ, ?_, ?_⟩
    · apply Additive.toMul.injective
      rw [toMul_zsmul, zpow_natCast]
      exact hζ
    · intro g
      apply Additive.toMul.injective
      change rootQuotient (adicKummerRoots p K a n) g /
        rootQuotient (adicKummerRoots p K b n) g ^ (u.appr n : ℤ) = rootQuotient ζ g
      rw [zpow_natCast]
      exact hquot g
  obtain ⟨t, ht⟩ := exists_principal_tate_witness p c (finite_unit_torsion_level p K) hlocal
  exact adicKummerClass_eq_smul_of_principal p K a b u t ht

end AnabelianGeometry.KummerTheory

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.Topology.PrincipalCocycleCriterion
public import Nyll.AbelianVarieties.Tate.ContinuousRepresentation
public import Nyll.AnabelianGeometry.KummerTheory.KummerRecovery
public import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity

/-!
# The actual continuous adic Kummer class and its finite power classes

Compatible radicals in the algebraic closure give the original continuous cocycle with
values in its prime-power Tate module, namely ℤ_p(1). A principal-cochain witness for an
equality in actual continuous H¹ yields its finite power-class comparison at every
coordinate. No roots of unity are assumed to lie in the base field at those finite levels.
-/

@[expose] public section

noncomputable section

open CategoryTheory TopRep ContRepresentation
open scoped Topology

namespace ContinuousCohomology

/-- A cycle in the actual continuous cochain complex gives an actual cohomological cycle. -/
def cocycleOfElement
    {R G : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (A : TopRep.{0} R G) (n : ℕ) (x : (homogeneousCochains A).X n)
    (hx : ((homogeneousCochains A).d n (n + 1)).hom x = 0) : cocycles A n := by
  let C := homogeneousCochains A
  let line : TopModuleCat.of R R ⟶ C.X n :=
    TopModuleCat.ofHom ((ContinuousLinearMap.id R R).smulRight x)
  have hline : line ≫ C.d n (n + 1) = 0 := by
    apply ConcreteCategory.ext_apply
    intro a
    change ((C.d n (n + 1)).hom) (a • x) = 0
    rw [map_smul, hx, smul_zero]
  exact C.liftCycles line (n + 1) (CochainComplex.next ℕ n) hline 1

/-- The cycle constructor retains the original cochain. -/
theorem iCycles_cocycleOfElement
    {R G : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (A : TopRep.{0} R G) (n : ℕ) (x : (homogeneousCochains A).X n)
    (hx : ((homogeneousCochains A).d n (n + 1)).hom x = 0) :
    (homogeneousCochains A).iCycles n (cocycleOfElement A n x hx) = x := by
  unfold cocycleOfElement
  rw [← ConcreteCategory.comp_apply, HomologicalComplex.liftCycles_i]
  exact one_smul R x

end ContinuousCohomology

namespace AnabelianGeometry.KummerTheory

open _root_.KummerTheory

variable (p : ℕ) [Fact p.Prime]

/-- Every unit in an algebraically closed field has a prime root. -/
theorem exists_primeRoot {Ω : Type} [Field Ω] [IsAlgClosed Ω] (b : Ωˣ) :
    ∃ c : Ωˣ, c ^ p = b := by
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (b : Ω) (Fact.out : p.Prime).pos
  have hc0 : c ≠ 0 := by
    intro h
    rw [h, zero_pow (Fact.out : p.Prime).ne_zero] at hc
    exact b.ne_zero hc.symm
  exact ⟨Units.mk0 c hc0, Units.ext hc⟩

/-- A chosen prime root in an algebraically closed field. -/
def primeRoot {Ω : Type} [Field Ω] [IsAlgClosed Ω] (b : Ωˣ) : Ωˣ :=
  (exists_primeRoot p b).choose

/-- The chosen root has its original prescribed power. -/
theorem primeRoot_pow {Ω : Type} [Field Ω] [IsAlgClosed Ω] (b : Ωˣ) :
    primeRoot p b ^ p = b := (exists_primeRoot p b).choose_spec

variable (K : Type) [Field K]

/-- Successive prime roots of the original unit in its algebraic closure. -/
def adicKummerRoots (a : Kˣ) : ℕ → (AlgebraicClosure K)ˣ
  | 0 => Units.map (algebraMap K (AlgebraicClosure K)).toMonoidHom a
  | n + 1 => primeRoot p (adicKummerRoots a n)

/-- Successive chosen radicals satisfy the actual transition equation. -/
theorem adicKummerRoots_succ_pow (a : Kˣ) (n : ℕ) :
    adicKummerRoots p K a (n + 1) ^ p = adicKummerRoots p K a n :=
  primeRoot_pow p _

/-- Every chosen radical has the original unit as its full prime-power power. -/
theorem adicKummerRoots_pow (a : Kˣ) (n : ℕ) :
    adicKummerRoots p K a n ^ (p ^ n) =
      Units.map (algebraMap K (AlgebraicClosure K)).toMonoidHom a := by
  induction n with
  | zero => rw [pow_zero, pow_one]; rfl
  | succ n ih => rw [pow_succ, mul_comm (p ^ n) p, pow_mul, adicKummerRoots_succ_pow, ih]

/-- Taking a power of a radical takes the same power of its actual root quotient. -/
theorem rootQuotient_pow {Ω : Type} [Field Ω] [Algebra K Ω]
    (r : Ωˣ) (g : Gal(Ω/K)) (n : ℕ) :
    rootQuotient (K := K) (r ^ n) g = rootQuotient (K := K) r g ^ n := by
  change (g • r ^ n) / r ^ n = (g • r / r) ^ n
  rw [div_pow]
  exact congrArg (fun x : Ωˣ => x / r ^ n)
    ((MulDistribMulAction.toMonoidHom Ωˣ g).map_pow r n)

/-- The natural Galois action on units, expressed on their additive presentation. -/
instance galoisUnitsAdditiveAction {Ω : Type} [Field Ω] [Algebra K Ω] :
    DistribMulAction Gal(Ω/K) (Additive Ωˣ) where
  smul g a := Additive.ofMul (g • a.toMul)
  one_smul a := congrArg Additive.ofMul (one_smul Gal(Ω/K) a.toMul)
  mul_smul g h a := congrArg Additive.ofMul (mul_smul g h a.toMul)
  smul_zero g := congrArg Additive.ofMul (smul_one g : g • (1 : Ωˣ) = 1)
  smul_add g a b := congrArg Additive.ofMul (smul_mul' g a.toMul b.toMul)

/-- The actual compatible radical quotients form a point of ℤ_p(1). -/
def adicKummerCocycle (a : Kˣ) (g : Gal(AlgebraicClosure K/K)) :
    TateModule p (Additive (AlgebraicClosure K)ˣ) :=
  ⟨fun n => Additive.ofMul (rootQuotient (adicKummerRoots p K a n) g), by
    intro n
    constructor
    · apply Additive.toMul.injective
      rw [toMul_zsmul, zpow_natCast]
      change rootQuotient (adicKummerRoots p K a n) g ^ (p ^ n) = 1
      apply rootQuotient_pow_eq_one_of_pow_fixed
      intro σ
      rw [adicKummerRoots_pow]
      apply Units.ext
      exact σ.commutes (a : K)
    · apply Additive.toMul.injective
      rw [toMul_zsmul, zpow_natCast]
      change rootQuotient (adicKummerRoots p K a (n + 1)) g ^ p =
        rootQuotient (adicKummerRoots p K a n) g
      rw [← rootQuotient_pow, adicKummerRoots_succ_pow]⟩

variable [CharZero K]

local instance : IsGalois K (AlgebraicClosure K) where
  to_isSeparable := inferInstance
  to_normal := inferInstance

/-- Continuity of the original Kummer cocycle follows from its finite radical coordinates. -/
theorem adicKummerCocycle_continuous (a : Kˣ) : Continuous (adicKummerCocycle p K a) := by
  apply TateModule.continuous_of_locallyConstant_coordinates
  intro n
  exact (isLocallyConstant_rootQuotient (K := K) (adicKummerRoots p K a n)).comp Additive.ofMul

omit [CharZero K] in
/-- The original compatible radicals satisfy the continuous crossed-cocycle identity. -/
theorem adicKummerCocycle_mul (a : Kˣ) (g h : Gal(AlgebraicClosure K/K)) :
    adicKummerCocycle p K a (g * h) =
      adicKummerCocycle p K a g +
        (TateModule.topRep p (Additive (AlgebraicClosure K)ˣ)
          Gal(AlgebraicClosure K/K)).ρ g (adicKummerCocycle p K a h) := by
  apply Subtype.ext
  funext n
  change rootQuotient (adicKummerRoots p K a n) (g * h) =
    rootQuotient (adicKummerRoots p K a n) g *
      (g • rootQuotient (adicKummerRoots p K a n) h)
  exact (rootQuotient_mul _ g h).trans (mul_comm _ _)

omit [CharZero K] in
/-- The compatible root quotient at the identity is zero. -/
theorem adicKummerCocycle_one (a : Kˣ) : adicKummerCocycle p K a 1 = 0 := by
  apply Subtype.ext
  funext n
  change rootQuotient (adicKummerRoots p K a n) 1 = 1
  exact rootQuotient_one _

/-- The actual homogeneous continuous cochain associated with the chosen compatible radicals. -/
def adicKummerCochain (a : Kˣ) :
    (homogeneousCochains (TateModule.topRep p (Additive (AlgebraicClosure K)ˣ)
      Gal(AlgebraicClosure K/K))).X 1 := by
  let A := TateModule.topRep p (Additive (AlgebraicClosure K)ˣ) Gal(AlgebraicClosure K/K)
  let c : Gal(AlgebraicClosure K/K) → A := adicKummerCocycle p K a
  let z : C(Gal(AlgebraicClosure K/K), C(Gal(AlgebraicClosure K/K), A)) :=
    ContinuousMap.curry ⟨fun x => c x.2 - c x.1,
      ((adicKummerCocycle_continuous p K a).comp continuous_snd).sub
        ((adicKummerCocycle_continuous p K a).comp continuous_fst)⟩
  refine ⟨z, ?_⟩
  intro g
  apply ContinuousMap.ext
  intro h
  apply ContinuousMap.ext
  intro k
  change A.ρ g (c (g⁻¹ * k) - c (g⁻¹ * h)) = c k - c h
  rw [map_sub]
  have hh := adicKummerCocycle_mul p K a g (g⁻¹ * h)
  have hk := adicKummerCocycle_mul p K a g (g⁻¹ * k)
  rw [mul_inv_cancel_left] at hh hk
  change c h = c g + A.ρ g (c (g⁻¹ * h)) at hh
  change c k = c g + A.ρ g (c (g⁻¹ * k)) at hk
  rw [hh, hk]
  abel

/-- The homogeneous radical cochain is an actual cycle. -/
theorem adicKummerCochain_mem_cycles (a : Kˣ) :
    ((homogeneousCochains (TateModule.topRep p (Additive (AlgebraicClosure K)ˣ)
      Gal(AlgebraicClosure K/K))).d 1 2).hom (adicKummerCochain p K a) = 0 := by
  apply Subtype.ext
  apply ContinuousMap.ext
  intro g
  apply ContinuousMap.ext
  intro h
  apply ContinuousMap.ext
  intro k
  have hd := congrArg (fun τ => τ g h k)
    (homogeneousCochains.d_apply
      (TateModule.topRep p (Additive (AlgebraicClosure K)ˣ) Gal(AlgebraicClosure K/K))
      1 (adicKummerCochain p K a))
  rw [hd]
  simp only [d_succ, d_zero, TopRep.hom_sub, ContIntertwiningMap.sub_apply,
    coind₁ι_toFun, coind₁Map_toFun, ConcreteCategory.hom_ofHom,
    ContinuousMap.sub_apply]
  change (adicKummerCocycle p K a k - adicKummerCocycle p K a h) -
    ((adicKummerCocycle p K a k - adicKummerCocycle p K a g) -
      (adicKummerCocycle p K a h - adicKummerCocycle p K a g)) = 0
  abel

/-- The original compatible Kummer radicals as an actual continuous homogeneous one-cycle. -/
def adicKummerCycle (a : Kˣ) :=
  ContinuousCohomology.cocycleOfElement
    (TateModule.topRep p (Additive (AlgebraicClosure K)ˣ) Gal(AlgebraicClosure K/K))
    1 (adicKummerCochain p K a) (adicKummerCochain_mem_cycles p K a)

/-- The adic Kummer map into actual continuous H¹ with coefficient ℤ_p(1). -/
def adicKummerClass (a : Kˣ) :
    continuousCohomology 1
      (TateModule.topRep p (Additive (AlgebraicClosure K)ˣ) Gal(AlgebraicClosure K/K)) :=
  ContinuousCohomology.π _ 1 (adicKummerCycle p K a)

/-- Actual continuous adic Kummer equality reduces to the actual finite power classes. -/
theorem finitePowerClass_of_adicKummerClass_eq_smul (a b : Kˣ) (u : ℤ_[p])
    (h : adicKummerClass p K b = u • adicKummerClass p K a) (n : ℕ) :
    finitePowerClass (p ^ n) b = finitePowerClass (p ^ n) a ^
      ((PadicInt.toZModPow n u).val : ℤ) := by
  obtain ⟨t, ht⟩ := ContinuousCohomology.exists_principal_of_class_eq_smul
    (TateModule.topRep p (Additive (AlgebraicClosure K)ˣ) Gal(AlgebraicClosure K/K))
    (adicKummerCycle p K b) (adicKummerCycle p K a) u h
  have hpoint (g : Gal(AlgebraicClosure K/K)) :
      adicKummerCocycle p K b g - u • adicKummerCocycle p K a g =
        (TateModule.topRep p (Additive (AlgebraicClosure K)ˣ)
          Gal(AlgebraicClosure K/K)).ρ g t - t := by
    have H := ht g
    simp only [adicKummerCycle, ContinuousCohomology.iCycles_cocycleOfElement] at H
    change (adicKummerCocycle p K b g - adicKummerCocycle p K b 1) -
      u • (adicKummerCocycle p K a g - adicKummerCocycle p K a 1) = _ at H
    rw [adicKummerCocycle_one, adicKummerCocycle_one, sub_zero, sub_zero] at H
    exact H
  have hfinite : finitePowerClass (p ^ n) b =
      finitePowerClass (p ^ n) (a ^ u.appr n) := by
    apply finitePowerClass_eq_of_cohomologous_rootQuotients
      (p ^ n) b (a ^ u.appr n) (adicKummerRoots p K b n)
      (adicKummerRoots p K a n ^ u.appr n) (t.val n).toMul
      (adicKummerRoots_pow p K b n)
    · rw [pow_right_comm, adicKummerRoots_pow, map_pow]
    · have H := congrArg Additive.toMul (TateModule.torsion t n)
      simpa only [toMul_zsmul, zpow_natCast, toMul_zero] using H
    · intro g
      rw [rootQuotient_pow]
      have H := congrArg
        (fun x : TateModule p (Additive (AlgebraicClosure K)ˣ) => (x.val n).toMul)
        (hpoint g)
      exact H
  rw [map_pow, ← zpow_natCast] at hfinite
  refine hfinite.trans (finitePowerClass_zpow_eq_of_zmod_eq _ _ ?_)
  rw [Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val]
  rfl

/-- Cyclotomic recovery from the original continuous H¹ hypothesis. -/
theorem coordinate_recovery_of_adicKummerClass
    (hfg : Field.FG K) (n : ℕ) (hm : 2 < p ^ n)
    {ζ : K} (hζ : IsPrimitiveRoot ζ (p ^ n))
    (E : Set K) (hE : ∀ z : K, z ^ (p ^ n) = 1 → z ∈ E)
    (f : K → K) (hf : Set.InjOn f E) (u : ℤ_[p])
    (hroot : ∀ z : K, z ^ (p ^ n) = 1 →
      f z = z ^ (PadicInt.toZModPow n u).val)
    (hclass : ∀ (a : K) (_ : a ∈ E) (z : K) (_ : z ^ (p ^ n) = 1)
      (haz : a ≠ z) (hz0 : z ≠ 0) (hfz0 : f z ≠ 0) (hfaz : f a ≠ f z),
      adicKummerClass p K (affineComplementUnit (f a) (f z) hfz0 hfaz) =
        u • adicKummerClass p K (affineComplementUnit a z hz0 haz)) :
    u = 1 ∧ ∀ a ∈ E, f a = a := by
  apply coordinate_recovery_of_finitePowerClasses hfg n hm hζ E hE f hf u hroot
  intro a ha z hz haz hz0 hfz0 hfaz j
  exact finitePowerClass_of_adicKummerClass_eq_smul p K _ _ u
    (hclass a ha z hz haz hz0 hfz0 hfaz) j

/-- The original finite configuration, injection, unit coefficient and continuous Kummer H¹
hypotheses determine every point. -/
theorem eq_one_and_embedding_eq_val_of_adicKummerClass
    (hfg : Field.FG K) (n : ℕ) (hm : 2 < p ^ n)
    [HasEnoughRootsOfUnity K (p ^ n)]
    (E : Finset K) (hE : ∀ z : K, z ^ (p ^ n) = 1 → z ∈ E)
    (h : E ↪ K) (u : ℤ_[p]ˣ)
    (hroot : ∀ z : E, z.val ^ (p ^ n) = 1 →
      h z = z.val ^ (PadicInt.toZModPow n (u : ℤ_[p])).val)
    (hclass : ∀ (a z : E) (_ : z.val ^ (p ^ n) = 1)
      (haz : a.val ≠ z.val) (hz0 : z.val ≠ 0) (hhz0 : h z ≠ 0) (hhaz : h a ≠ h z),
      adicKummerClass p K (affineComplementUnit (h a) (h z) hhz0 hhaz) =
        (u : ℤ_[p]) • adicKummerClass p K
          (affineComplementUnit a.val z.val hz0 haz)) :
    u = 1 ∧ ∀ a : E, h a = a.val := by
  classical
  let f : K → K := Function.extend Subtype.val h id
  have hfe (a : E) : f a.val = h a :=
    Subtype.val_injective.extend_apply h id a
  have hf : Set.InjOn f (E : Set K) := by
    intro a ha b hb heq
    have hh : h ⟨a, ha⟩ = h ⟨b, hb⟩ :=
      (hfe ⟨a, ha⟩).symm.trans (heq.trans (hfe ⟨b, hb⟩))
    exact congrArg Subtype.val (h.injective hh)
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K (p ^ n)
  have hfr (z : K) (hz : z ^ (p ^ n) = 1) :
      f z = z ^ (PadicInt.toZModPow n (u : ℤ_[p])).val :=
    (hfe ⟨z, hE z hz⟩).trans (hroot ⟨z, hE z hz⟩ hz)
  have hfc (a : K) (ha : a ∈ (E : Set K)) (z : K) (hz : z ^ (p ^ n) = 1)
      (haz : a ≠ z) (hz0 : z ≠ 0) (hfz0 : f z ≠ 0) (hfaz : f a ≠ f z) :
      adicKummerClass p K (affineComplementUnit (f a) (f z) hfz0 hfaz) =
        (u : ℤ_[p]) • adicKummerClass p K (affineComplementUnit a z hz0 haz) := by
    let aE : E := ⟨a, ha⟩
    let zE : E := ⟨z, hE z hz⟩
    have hh0 : h zE ≠ 0 := fun hh => hfz0 ((hfe zE).trans hh)
    have hha : h aE ≠ h zE := fun hh =>
      hfaz ((hfe aE).trans (hh.trans (hfe zE).symm))
    have heq : affineComplementUnit (f a) (f z) hfz0 hfaz =
        affineComplementUnit (h aE) (h zE) hh0 hha := by
      apply Units.ext
      change 1 - f a / f z = 1 - h aE / h zE
      rw [hfe aE, hfe zE]
    rw [heq]
    exact hclass aE zE hz haz hz0 hh0 hha
  obtain ⟨hu, hpoints⟩ := coordinate_recovery_of_adicKummerClass p K hfg n hm hζ
    (E : Set K) hE f hf (u : ℤ_[p]) hfr hfc
  refine ⟨Units.ext hu, ?_⟩
  intro a
  exact (hfe a).symm.trans (hpoints a.val a.property)

end AnabelianGeometry.KummerTheory
